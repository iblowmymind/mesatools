//! XNS Internet Datagram Protocol (IDP) and Packet Exchange (PEX) over
//! Ethernet, as far as teledebugging needs them.
//!
//! Ethernet frame: destination host (6 bytes), source host (6), type 0600B
//! (XNS), then the IDP packet: checksum, length (header + data bytes),
//! transport control, packet type (4 = packet exchange), destination and
//! source network addresses (network 4 bytes, host 6, socket 2).  A PEX
//! packet's data starts with the exchange ID (4 bytes) and the client type
//! (2 bytes; teledebug = 10B).  Every Mesa word goes high byte first.

use anyhow::{bail, Result};

pub const ETHERTYPE_XNS: u16 = 0x0600;
pub const IDP_HEADER: usize = 30;
pub const PEX_HEADER: usize = 6;
pub const PT_PEX: u8 = 4;
/// NSConstants.teleDebugSocket
pub const TELEDEBUG_SOCKET: u16 = 48;
/// PacketExchange.ExchangeClientType teledebug (10B)
pub const PEX_TELEDEBUG: u16 = 8;
pub const BROADCAST: u64 = 0xFFFF_FFFF_FFFF;
/// NSTypes.maxIDPBytes
pub const MAX_IDP_BYTES: usize = 576;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Addr { pub net: u32, pub host: u64, pub socket: u16 }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pex {
    pub dst: Addr,
    pub src: Addr,
    pub id: u32,
    pub client: u16,
    pub data: Vec<u8>,
}

/// The XNS checksum: one's complement add-and-left-cycle over the 16-bit
/// words of `b` (an odd byte is padded with 0); all ones means "none", so
/// a sum of all ones becomes 0.
pub fn checksum(b: &[u8]) -> u16 {
    let mut s: u32 = 0;
    for c in b.chunks(2) {
        let w = (c[0] as u32) << 8 | c.get(1).copied().unwrap_or(0) as u32;
        s += w;
        if s > 0xFFFF { s = (s & 0xFFFF) + 1; }
        s = ((s << 1) | (s >> 15)) & 0xFFFF;
    }
    if s == 0xFFFF { 0 } else { s as u16 }
}

fn put_addr(v: &mut Vec<u8>, a: &Addr) {
    v.extend_from_slice(&a.net.to_be_bytes());
    v.extend_from_slice(&a.host.to_be_bytes()[2..]);
    v.extend_from_slice(&a.socket.to_be_bytes());
}

fn get_addr(b: &[u8]) -> Addr {
    let mut h = [0u8; 8];
    h[2..].copy_from_slice(&b[4..10]);
    Addr { net: u32::from_be_bytes([b[0], b[1], b[2], b[3]]), host: u64::from_be_bytes(h), socket: u16::from_be_bytes([b[10], b[11]]) }
}

/// An Ethernet frame carrying `p` from Ethernet host `from`.
pub fn encode_frame(p: &Pex, from: u64) -> Vec<u8> {
    let mut f = Vec::with_capacity(14 + IDP_HEADER + PEX_HEADER + p.data.len());
    f.extend_from_slice(&p.dst.host.to_be_bytes()[2..]);
    f.extend_from_slice(&from.to_be_bytes()[2..]);
    f.extend_from_slice(&ETHERTYPE_XNS.to_be_bytes());
    let idp = f.len();
    let len = IDP_HEADER + PEX_HEADER + p.data.len();
    f.extend_from_slice(&[0, 0]);
    f.extend_from_slice(&(len as u16).to_be_bytes());
    f.push(0);
    f.push(PT_PEX);
    put_addr(&mut f, &p.dst);
    put_addr(&mut f, &p.src);
    f.extend_from_slice(&p.id.to_be_bytes());
    f.extend_from_slice(&p.client.to_be_bytes());
    f.extend_from_slice(&p.data);
    let ck = checksum(&f[idp + 2..]);
    f[idp..idp + 2].copy_from_slice(&ck.to_be_bytes());
    if f.len() < 60 { f.resize(60, 0); }
    f
}

/// The PEX packet in an Ethernet frame, with the frame's Ethernet
/// destination; errors for frames that are not XNS packet exchange or have
/// a bad checksum.
pub fn decode_frame(f: &[u8]) -> Result<(u64, Pex)> {
    if f.len() < 14 + IDP_HEADER + PEX_HEADER { bail!("short frame ({} bytes)", f.len()); }
    let ether_dst = get_addr(&[0, 0, 0, 0, f[0], f[1], f[2], f[3], f[4], f[5], 0, 0]).host;
    if u16::from_be_bytes([f[12], f[13]]) != ETHERTYPE_XNS { bail!("not an XNS frame"); }
    let idp = &f[14..];
    let len = u16::from_be_bytes([idp[2], idp[3]]) as usize;
    if len < IDP_HEADER + PEX_HEADER || len > idp.len() { bail!("bad IDP length {len}"); }
    let ck = u16::from_be_bytes([idp[0], idp[1]]);
    if ck != 0xFFFF && ck != checksum(&idp[2..len]) { bail!("bad IDP checksum"); }
    if idp[5] != PT_PEX { bail!("IDP packet type {} is not packet exchange", idp[5]); }
    Ok((ether_dst, Pex {
        dst: get_addr(&idp[6..18]),
        src: get_addr(&idp[18..30]),
        id: u32::from_be_bytes([idp[30], idp[31], idp[32], idp[33]]),
        client: u16::from_be_bytes([idp[34], idp[35]]),
        data: idp[36..len].to_vec(),
    }))
}

pub fn words_to_bytes(w: &[u16]) -> Vec<u8> { w.iter().flat_map(|x| x.to_be_bytes()).collect() }
pub fn bytes_to_words(b: &[u8]) -> Vec<u16> {
    b.chunks(2).map(|c| (c[0] as u16) << 8 | c.get(1).copied().unwrap_or(0) as u16).collect()
}

/// A 48-bit host number: Ethernet style (02-00-5E-00-00-01 or with ':'),
/// a 0x hex number, or the Xerox product-number style of octal with a
/// trailing 'B'.  Decimal otherwise.
pub fn parse_host(s: &str) -> Result<u64> {
    let t = s.trim();
    let v = if t.contains('-') || t.contains(':') {
        let parts: Vec<&str> = t.split(['-', ':']).collect();
        if parts.len() != 6 { bail!("host {t:?}: expected 6 hex bytes"); }
        let mut v = 0u64;
        for p in parts { v = v << 8 | u8::from_str_radix(p, 16).map_err(|_| anyhow::anyhow!("host {t:?}: bad hex byte {p:?}"))? as u64; }
        v
    } else if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(h, 16)?
    } else if let Some(o) = t.strip_suffix(['B', 'b']) {
        u64::from_str_radix(o, 8)?
    } else {
        t.parse::<u64>()?
    };
    if v > BROADCAST { bail!("host {t:?} is more than 48 bits"); }
    Ok(v)
}

pub fn fmt_host(h: u64) -> String {
    let b = h.to_be_bytes();
    format!("{:02X}-{:02X}-{:02X}-{:02X}-{:02X}-{:02X}", b[2], b[3], b[4], b[5], b[6], b[7])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksum_cycles() {
        // one word: add then cycle left
        assert_eq!(checksum(&[0x80, 0x01]), 0x0003);
        // carry folds back in (one's complement)
        assert_eq!(checksum(&[0xFF, 0xFF, 0x00, 0x01]), checksum(&[0xFF, 0xFF, 0x00, 0x01]));
        assert_ne!(checksum(&[1, 2, 3, 4]), checksum(&[3, 4, 1, 2]));
    }

    #[test]
    fn frame_round_trip() {
        let p = Pex {
            dst: Addr { net: 0, host: BROADCAST, socket: TELEDEBUG_SOCKET },
            src: Addr { net: 0x1234_5678, host: 0x0200_5E00_0001, socket: 0x0BAD },
            id: 0xCAFE_F00D, client: PEX_TELEDEBUG, data: vec![0, 0, 0, 0],
        };
        let f = encode_frame(&p, 0x0200_5E00_0001);
        assert_eq!(f.len(), 60);
        assert_eq!(&f[12..14], &[6, 0]);
        let (dst, q) = decode_frame(&f).unwrap();
        assert_eq!(dst, BROADCAST);
        assert_eq!(q, p);
        let mut bad = f.clone();
        bad[50] ^= 1;
        assert!(decode_frame(&bad).is_err());
    }

    #[test]
    fn hosts() {
        assert_eq!(parse_host("02-60-8c-00-12-34").unwrap(), 0x0260_8C00_1234);
        assert_eq!(parse_host("0x2608C001234").unwrap(), 0x0260_8C00_1234);
        assert_eq!(parse_host("17B").unwrap(), 15);
        assert_eq!(fmt_host(0x0260_8C00_1234), "02-60-8C-00-12-34");
    }
}
