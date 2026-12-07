//! PeepholeZ: convert to real instructions (ie from qXXX to zXXX).

use super::*;
use super::opparams::*;
use super::optable::{esc::*, mop, mop::*};
use super::peepholeu::*;
use crate::mesac::log::ec;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Md { Read, Write, Swrite, Sput, Readlong, Writelong, Swritelong, Sputlong }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mt { Single, Double, Partial }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mvd { Load, Store, Put }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mvt { Single, Double }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mvc { Global, Local }

fn in_byte(x: u32) -> bool { x <= 255 }

impl Compiler {
    pub fn p5_peep_z(&mut self, start: CodeCCIndex) {
        use super::optable::fop::*;
        let mut next = start;
        let mut recent_source: u32 = 0;
        while next != CC_NULL {
            let ci = next;
            next = self.cc_flink(ci);
            match self.cc_tag(ci) {
                cct::CODE => {
                    if self.cc_realinst(ci) { continue }
                    let state = self.p5_init_parameters(ci, StateExtent::C);
                    let c = state.c.index;
                    let cp = state.c.p;
                    macro_rules! dc { () => { self.p5_delete_cell(c) } }
                    macro_rules! mr { ($z:expr) => { self.p5pz_make_real($z, c) } }
                    macro_rules! esc { ($a:expr) => {{ self.p5_c1(zESC, $a); dc!() }} }
                    macro_rules! escl { ($b:expr) => {{ self.p5_c2(zESCL, $b, cp[1]); dc!() }} }
                    match state.c.inst {
                        qACD => mr!(zACD),
                        qADC => mr!(zADC),
                        qADD => mr!(zADD),
                        qADDSB => mr!(zADDSB),
                        qAF => esc!(aAF),
                        qAL0IB => mr!(zAL0IB),
                        qAND => mr!(zAND),
                        qBC => esc!(aBC),
                        qBITBLT => esc!(aBITBLT),
                        qBLTEL => esc!(aBLEL),
                        qBLTECL => esc!(aBLECL),
                        qBLT => mr!(zBLT),
                        qBLTC => mr!(zBLTC),
                        qBLTL => mr!(zBLTL),
                        qBLTCL => mr!(zBLTCL),
                        qBNDCK => mr!(zBNDCK),
                        qCATCH => mr!(zCATCH),
                        qCATCHFSI => { self.set_cc_inst(ci, zJ2); self.set_cc_isize(ci, 2); self.set_cc_realinst(ci, true) } // strange but true
                        qDADD => mr!(zDADD),
                        qDBL => mr!(zDBL),
                        qDCMP => mr!(zDCMP),
                        qDDBL => mr!(zDDBL),
                        qDDIV => esc!(aSDDIV),
                        qDDUP => mr!(zDDUP),
                        qDEC => mr!(zDEC),
                        qDESC => { self.p5_c1w(mop::zDESC, cp[1]); dc!() }
                        qDEXCH => mr!(zDEXCH),
                        qDI => esc!(aDI),
                        qDINC => mr!(zDINC),
                        qDIS => mr!(zDIS),
                        qDIS2 => mr!(zDIS2),
                        qDMOD | qDUMOD => {
                            self.p5_c1(zESC, if state.c.inst == qDMOD { aSDDIV } else { aUDDIV });
                            self.p5_c0(zREC2); self.p5_c0(zDEXCH); self.p5_c0(zDIS2); dc!()
                        }
                        qDMUL => esc!(aDMUL),
                        qDSHIFT => esc!(aDSHIFT),
                        qDSK => escl!(bDSK),
                        qDSUB => mr!(zDSUB),
                        qDUDIV => esc!(aUDDIV),
                        qDUP => mr!(zDUP),
                        qEFC => if external_proc_slots(cp[1]) { self.p5_c0(zEFCn + cp[1] - EXTERNAL_PROC_BASE); dc!() } else { mr!(zEFCB) },
                        qEI => esc!(aEI),
                        qEXCH => mr!(zEXCH),
                        qEXDIS => mr!(zEXDIS),
                        qFADD => esc!(aFADD),
                        qFCOMP => esc!(aFCOMP),
                        qFDIV => esc!(aFDIV),
                        qFF => esc!(aFF),
                        qFLOAT => esc!(aFLOAT),
                        qFMUL => esc!(aFMUL),
                        qFSUB => esc!(aFSUB),
                        qGA => if global_address_slots(cp[1]) { self.p5_c0(zGAn + cp[1] - GLOBAL_BASE); dc!() }
                            else if in_byte(cp[1]) { mr!(zGAB) }
                            else { self.p5_c1w(zGAW, cp[1]); dc!() },
                        qLGA => if long_global_address_slots(cp[1]) { self.p5_c0(zLGAn + cp[1] - GLOBAL_BASE); dc!() }
                            else if in_byte(cp[1]) { mr!(mop::zLGAB) }
                            else { self.p5_c1w(mop::zLGAW, cp[1]); dc!() },
                        qINC => mr!(zINC),
                        qKFCB => if self.data.switch('y') {
                            self.data.text_index = recent_source;
                            self.log_error(ec::IMPLICIT_CALL);
                        } else { mr!(zKFCB) },
                        qLA => if local_address_slots(cp[1]) { self.p5_c0(zLAn + cp[1] - LOCAL_BASE); dc!() }
                            else if cp[1] == LOCAL_BASE + 6 { self.p5_c0(zLA6); dc!() }
                            else if cp[1] == LOCAL_BASE + 8 { self.p5_c0(zLA8); dc!() }
                            else if in_byte(cp[1]) { mr!(zLAB) }
                            else { self.p5_c1w(zLAW, cp[1]); dc!() },
                        qLCO => {
                            self.p5_c1w(zLIW, cp[1]);
                            let p = self.p5.codeptr;
                            if self.cc_tag(p) != cct::CODE { panic!("PeepZ: LCO") }
                            self.set_cc_lco(p, true);
                            dc!()
                        }
                        qLSK => escl!(bLSK),
                        qLUDIV => esc!(aLUDIV),
                        qLG => { self.p5pz_move_var(Mvc::Global, Mvd::Load, Mvt::Single, cp[1]); dc!() }
                        qLGD => { self.p5pz_move_var(Mvc::Global, Mvd::Load, Mvt::Double, cp[1]); dc!() }
                        qLI => { self.p5_load_constant(cp[1]); dc!() }
                        qLID => if cp[1] == 0 { self.p5_c0(zLID0); dc!() } else { self.p5_load_constant(cp[1]); self.p5_c0(zLI0); dc!() },
                        qLINT => esc!(aLINT),
                        qLKB => mr!(zLKB),
                        qLL => { self.p5pz_move_var(Mvc::Local, Mvd::Load, Mvt::Single, cp[1]); dc!() }
                        qLLD => { self.p5pz_move_var(Mvc::Local, Mvd::Load, Mvt::Double, cp[1]); dc!() }
                        qLLK => mr!(zLLKB),
                        qLP => mr!(zLP),
                        qXE => escl!(bXE),
                        qXF => escl!(bXF),
                        qME => mr!(zME),
                        qMR => esc!(aMR),
                        qMUL | qAMUL => mr!(zMUL),
                        qMW => esc!(aMW),
                        qMX => mr!(zMX),
                        qNC => esc!(aNC),
                        qNEG => mr!(zNEG),
                        qIOR => mr!(zIOR),
                        qPI => esc!(aPI),
                        qPL => { self.p5pz_move_var(Mvc::Local, Mvd::Put, Mvt::Single, cp[1]); dc!() }
                        qPLD => { self.p5pz_move_var(Mvc::Local, Mvd::Put, Mvt::Double, cp[1]); dc!() }
                        qPO => esc!(aPO),
                        qPS => { self.p5pz_move(Md::Sput, Mt::Single, cp[1], 0); dc!() }
                        qPSD => { self.p5pz_move(Md::Sput, Mt::Double, cp[1], 0); dc!() }
                        qPSDL => { self.p5pz_move(Md::Sputlong, Mt::Double, cp[1], 0); dc!() }
                        qPSF => { self.p5pz_move(Md::Sput, Mt::Partial, cp[1], cp[2]); dc!() }
                        qPSL => { self.p5pz_move(Md::Sputlong, Mt::Single, cp[1], 0); dc!() }
                        qPSLF => { self.p5pz_move(Md::Sputlong, Mt::Partial, cp[1], cp[2]); dc!() }
                        qR => { self.p5pz_move(Md::Read, Mt::Single, cp[1], 0); dc!() }
                        qRC => escl!(bRC),
                        qRD => { self.p5pz_move(Md::Read, Mt::Double, cp[1], 0); dc!() }
                        qRDL => { self.p5pz_move(Md::Readlong, Mt::Double, cp[1], 0); dc!() }
                        qREC => mr!(zREC),
                        qREC2 => mr!(zREC2),
                        qREQ => esc!(aREQ),
                        qRET => mr!(zRET),
                        qRF => { self.p5pz_move(Md::Read, Mt::Partial, cp[1], cp[2]); dc!() }
                        qRCFS => esc!(aRCFS),
                        qRLFS => mr!(zRLFS),
                        qRGI => self.p5pz_make_gp_real(zRGIP, c),
                        qRGIL => self.p5pz_make_gp_real(zRGILP, c),
                        qRKDI => mr!(zRKDIB),
                        qRKI => mr!(zRKIB),
                        qRL => { self.p5pz_move(Md::Readlong, Mt::Single, cp[1], 0); dc!() }
                        qRLDI => if cp[1] == LOCAL_BASE && cp[2] == 0 { self.p5_c0(zRLDI00); dc!() } else { self.p5pz_make_lp_real(zRLDIP, c) },
                        qRLDIL => self.p5pz_make_lp_real(zRLDILP, c),
                        qRLF => { self.p5pz_move(Md::Readlong, Mt::Partial, cp[1], cp[2]); dc!() }
                        qRLI => if cp[1] == LOCAL_BASE && read_local_indirect0_slots(cp[2]) { self.p5_c0(zRLI0n + cp[2]); dc!() } else { self.p5pz_make_lp_real(zRLIP, c) },
                        qRLIF => self.p5pz_make_lpf_real(zRLIPF, c),
                        qRLIL => self.p5pz_make_lp_real(zRLILP, c),
                        qRLILF => self.p5pz_make_lpf_real(zRLILPF, c),
                        qROB => escl!(bROB),
                        qRSTR => mr!(zRS),
                        qRSTRL => mr!(zRLS),
                        qSDIV => esc!(aSDIV),
                        qSFC => mr!(zSFC),
                        qSG => { self.p5pz_move_var(Mvc::Global, Mvd::Store, Mvt::Single, cp[1]); dc!() }
                        qSGD => { self.p5pz_move_var(Mvc::Global, Mvd::Store, Mvt::Double, cp[1]); dc!() }
                        qSHIFT => mr!(zSHIFT),
                        qSHIFTSB => match cp[1] as u16 as i16 {
                            0 => dc!(),
                            1 => { self.p5_c0(zDBL); dc!() }
                            -15..=15 => mr!(zSHIFTSB),
                            _ => { self.p5_load_constant(cp[1]); self.p5_c0(zSHIFT); dc!() }
                        },
                        qSL => { self.p5pz_move_var(Mvc::Local, Mvd::Store, Mvt::Single, cp[1]); dc!() }
                        qSLD => { self.p5pz_move_var(Mvc::Local, Mvd::Store, Mvt::Double, cp[1]); dc!() }
                        qSUB => mr!(zSUB),
                        qTRPL => mr!(zTRPL),
                        qUDCMP => mr!(zUDCMP),
                        qUDIV => esc!(aUDIV),
                        qW => { self.p5pz_move(Md::Write, Mt::Single, cp[1], 0); dc!() }
                        qWD => { self.p5pz_move(Md::Write, Mt::Double, cp[1], 0); dc!() }
                        qWDL => { self.p5pz_move(Md::Writelong, Mt::Double, cp[1], 0); dc!() }
                        qWF => { self.p5pz_move(Md::Write, Mt::Partial, cp[1], cp[2]); dc!() }
                        qWLFS => mr!(zWLFS),
                        qWL => { self.p5pz_move(Md::Writelong, Mt::Single, cp[1], 0); dc!() }
                        qWLDIL => self.p5pz_make_lp_real(zWLDILP, c),
                        qWLF => { self.p5pz_move(Md::Writelong, Mt::Partial, cp[1], cp[2]); dc!() }
                        qWLI => self.p5pz_make_lp_real(zWLIP, c),
                        qWLIL => self.p5pz_make_lp_real(zWLILP, c),
                        qWS => { self.p5pz_move(Md::Swrite, Mt::Single, cp[1], 0); dc!() }
                        qWSD => { self.p5pz_move(Md::Swrite, Mt::Double, cp[1], 0); dc!() }
                        qWSDL => { self.p5pz_move(Md::Swritelong, Mt::Double, cp[1], 0); dc!() }
                        qWSF => { self.p5pz_move(Md::Swrite, Mt::Partial, cp[1], cp[2]); dc!() }
                        qWSL => { self.p5pz_move(Md::Swritelong, Mt::Single, cp[1], 0); dc!() }
                        qWSLF => { self.p5pz_move(Md::Swritelong, Mt::Partial, cp[1], cp[2]); dc!() }
                        qWSTR => mr!(zWS),
                        qWSTRL => mr!(zWLS),
                        qXOR => esc!(aXOR),
                        op => panic!("UnconvertedInstruction[{op:o}]"),
                    }
                }
                cct::OTHER => if self.cc_otag(ci) == ot::SOURCE { recent_source = self.cc_oindex(ci) },
                _ => {}
            }
        }
    }

    fn p5pz_make_real(&mut self, i: Byte, c: CodeCCIndex) {
        if self.cc_realinst(c) || p5_number_of_params(self.cc_inst(c)) != p5_inst_length(i) - 1 { self.p5_error(1025) }
        self.set_cc_inst(c, i);
        self.set_cc_realinst(c, true);
    }

    fn p5pz_check_p(&mut self, i: Byte, c: CodeCCIndex, err: u32) {
        if self.cc_realinst(c) || p5_number_of_params(self.cc_inst(c)) != p5_inst_length(i) - 1 + 1 { self.p5_error(err) }
    }

    fn p5pz_make_lp_real(&mut self, i: Byte, c: CodeCCIndex) {
        self.p5pz_check_p(i, c, 1027);
        let pp = pack_pair(self.cc_param(c, 1).wrapping_sub(LOCAL_BASE), self.cc_param(c, 2));
        self.p5_c1(i, pp);
        self.p5_delete_cell(c);
    }

    fn p5pz_make_gp_real(&mut self, i: Byte, c: CodeCCIndex) {
        self.p5pz_check_p(i, c, 1028);
        let pp = pack_pair(self.cc_param(c, 1).wrapping_sub(GLOBAL_BASE), self.cc_param(c, 2));
        self.p5_c1(i, pp);
        self.p5_delete_cell(c);
    }

    fn p5pz_make_lpf_real(&mut self, i: Byte, c: CodeCCIndex) {
        self.p5pz_check_p(i, c, 1027);
        let pp = pack_pair(self.cc_param(c, 1).wrapping_sub(LOCAL_BASE), self.cc_param(c, 2));
        let p3 = self.cc_param(c, 3);
        self.p5_c2(i, pp, p3);
        self.p5_delete_cell(c);
    }

    /// MoveVar: handles LG, SG, LL, SL, LGD, SGD, LLD, SLD, PL class instructions.
    fn p5pz_move_var(&mut self, c: Mvc, d: Mvd, t: Mvt, offset: u32) {
        let o = self.data.switch('o');
        match c {
            Mvc::Local => match t {
                Mvt::Single => match d {
                    Mvd::Load => if local_load_slots(offset) { self.p5_c0(zLLn + offset - LOCAL_BASE); return },
                    Mvd::Store => if local_store_slots(offset) { self.p5_c0(zSLn + offset - LOCAL_BASE); return },
                    Mvd::Put => if local_put_slots(offset) { self.p5_c0(zPLn + offset - LOCAL_BASE); return },
                },
                Mvt::Double => match d {
                    Mvd::Load => {
                        if local_double_load_slots(offset) { self.p5_c0(zLLDn + offset - LOCAL_BASE); return }
                        if offset == LOCAL_BASE + 10 { self.p5_c0(zLLD10); return }
                    }
                    Mvd::Store => {
                        if local_double_store_slots(offset) { self.p5_c0(zSLDn + offset - LOCAL_BASE); return }
                        if offset == LOCAL_BASE + 8 { self.p5_c0(zSLD8); return }
                    }
                    Mvd::Put => if local_double_put_slots(offset) { self.p5_c0(zPLDn + offset - LOCAL_BASE); return },
                },
            },
            Mvc::Global => match t {
                Mvt::Single => match d {
                    Mvd::Load => {
                        if global_load_slots(offset) { self.p5_c0(zLGn + offset - GLOBAL_BASE); return }
                        if !in_byte(offset) {
                            self.p5_c1w(if o { zGAW } else { mop::zLGAW }, offset);
                            self.p5_c0(if o { zR0 } else { zRL0 });
                            return;
                        }
                    }
                    Mvd::Store => {
                        if in_byte(offset) { self.p5_c1(zSGB, offset) }
                        else if o { self.p5_c1w(zGAW, offset); self.p5_c0(zW0) }
                        else { self.p5_c1w(mop::zLGAW, offset); self.p5_c1(zWLB, 0) }
                        return;
                    }
                    _ => {}
                },
                Mvt::Double => match d {
                    Mvd::Load => {
                        if global_double_load_slots(offset) { self.p5_c0(zLGDn + offset - GLOBAL_BASE); return }
                        if offset == GLOBAL_BASE + 2 { self.p5_c0(zLGD2); return }
                        if !in_byte(offset) {
                            self.p5_c1w(if o { zGAW } else { mop::zLGAW }, offset);
                            self.p5_c0(if o { zRD0 } else { zRDL0 });
                            return;
                        }
                    }
                    Mvd::Store => {
                        if in_byte(offset) { self.p5_c1(zSGDB, offset) }
                        else if o { self.p5_c1w(zGAW, offset); self.p5_c1(zWDB, 0) }
                        else { self.p5_c1w(mop::zLGAW, offset); self.p5_c1(zWDLB, 0) }
                        return;
                    }
                    _ => {}
                },
            },
        }
        // MoveB[class][type][direction]
        const MOVE_B: [[[Byte; 3]; 2]; 2] = [
            [[zLGB, zSGB, zNOOP], [zLGDB, zSGDB, zNOOP]],
            [[zLLB, zSLB, zPLB], [zLLDB, zSLDB, zPLDB]]];
        // NFS: RW0 only used for local var. moves.
        const RW0: [[Byte; 2]; 2] = [[zR0, zRD0], [zW0, zNOOP]];
        let (ci, ti, di) = (c as usize, t as usize, d as usize);
        if !in_byte(offset) {
            // NFS: Only gets here for local. Global cases all handled above.
            self.p5_c1w(if c == Mvc::Global { if o { zGAW } else { mop::zLGAW } } else { zLAW }, offset);
            if d == Mvd::Store && t == Mvt::Double { self.p5_c1(zWDB, 0) } else { self.p5_c0(RW0[di][ti]) }
            return;
        }
        self.p5_c1(MOVE_B[ci][ti][di], offset);
    }

    /// Move: handles R, W, RF, WF, WS, WSF, PS, PSF class instructions.
    fn p5pz_move(&mut self, d: Md, t: Mt, offset: u32, field: u32) {
        let mut offset = offset;
        if d == Md::Read && t == Mt::Single && read_slots(offset) { self.p5_c0(zRn + offset); return }
        if !in_byte(offset) {
            self.p5_load_constant(offset);
            if d >= Md::Readlong {
                if (offset as u16 as i16) > 0 { self.p5_c0(zADC) }
                else { self.p5_load_constant(0o177777); self.p5_c0(zDADD) }
            } else { self.p5_c0(zADD) }
            offset = 0;
        }
        if offset == 0 {
            match (d, t) {
                (Md::Read, Mt::Single) => self.p5_c0(zR0),
                (Md::Read, Mt::Double) => self.p5_c0(zRD0),
                (Md::Read, Mt::Partial) => self.p5_c1(zR0F, field),
                (Md::Write, Mt::Single) => self.p5_c0(zW0),
                (Md::Write, Mt::Double) => self.p5_c1(zWDB, offset),
                (Md::Write, Mt::Partial) => self.p5_c1(zW0F, field),
                (Md::Readlong, Mt::Single) => self.p5_c0(zRL0),
                (Md::Readlong, Mt::Double) => self.p5_c0(zRDL0),
                (Md::Readlong, Mt::Partial) => self.p5_c1(zRL0F, field),
                (Md::Writelong, Mt::Single) => self.p5_c1(zWLB, offset),
                (Md::Writelong, Mt::Double) => self.p5_c1(zWDLB, offset),
                (Md::Writelong, Mt::Partial) => self.p5_c1(zWL0F, field),
                (Md::Sput, Mt::Single) => self.p5_c1(zPSB, offset),
                (Md::Sput, Mt::Double) => self.p5_c0(zPSD0),
                (Md::Sput, Mt::Partial) => self.p5_c1(zPS0F, field),
                (Md::Swrite, Mt::Single) => { self.p5_c1(zPSB, offset); self.p5_c0(zDIS) }
                (Md::Swrite, Mt::Double) => { self.p5_c0(zPSD0); self.p5_c0(zDIS) }
                (Md::Swrite, Mt::Partial) => self.p5_c1(zWS0F, field),
                (Md::Sputlong, Mt::Single) => self.p5_c1(zPSLB, offset),
                (Md::Sputlong, Mt::Double) => self.p5_c1(zPSDLB, offset),
                (Md::Sputlong, Mt::Partial) => self.p5_c2(zPSLF, offset, field),
                (Md::Swritelong, Mt::Single) => { self.p5_c1(zPSLB, offset); self.p5_c0(zDIS2) }
                (Md::Swritelong, Mt::Double) => { self.p5_c1(zPSDLB, offset); self.p5_c0(zDIS2) }
                (Md::Swritelong, Mt::Partial) => { self.p5_c2(zPSLF, offset, field); self.p5_c0(zDIS2) }
            }
        } else {
            match (d, t) {
                (Md::Read, Mt::Single) => self.p5_c1(zRB, offset),
                (Md::Read, Mt::Double) => self.p5_c1(zRDB, offset),
                (Md::Read, Mt::Partial) => self.p5_c2(zRF, offset, field),
                (Md::Write, Mt::Single) => self.p5_c1(zWB, offset),
                (Md::Write, Mt::Double) => self.p5_c1(zWDB, offset),
                (Md::Write, Mt::Partial) => self.p5_c2(zWF, offset, field),
                (Md::Sput, Mt::Single) => self.p5_c1(zPSB, offset),
                (Md::Sput, Mt::Double) => self.p5_c1(zPSDB, offset),
                (Md::Sput, Mt::Partial) => self.p5_c2(zPSF, offset, field),
                (Md::Swrite, Mt::Single) => { self.p5_c1(zPSB, offset); self.p5_c0(zDIS) }
                (Md::Swrite, Mt::Double) => { self.p5_c1(zPSDB, offset); self.p5_c0(zDIS) }
                (Md::Swrite, Mt::Partial) => { self.p5_c2(zPSF, offset, field); self.p5_c0(zDIS) }
                (Md::Readlong, Mt::Single) => self.p5_c1(zRLB, offset),
                (Md::Readlong, Mt::Double) => self.p5_c1(zRDLB, offset),
                (Md::Readlong, Mt::Partial) => self.p5_c2(zRLF, offset, field),
                (Md::Writelong, Mt::Single) => self.p5_c1(zWLB, offset),
                (Md::Writelong, Mt::Double) => self.p5_c1(zWDLB, offset),
                (Md::Writelong, Mt::Partial) => self.p5_c2(zWLF, offset, field),
                (Md::Sputlong, Mt::Single) => self.p5_c1(zPSLB, offset),
                (Md::Sputlong, Mt::Double) => self.p5_c1(zPSDLB, offset),
                (Md::Sputlong, Mt::Partial) => self.p5_c2(zPSLF, offset, field),
                (Md::Swritelong, Mt::Single) => { self.p5_c1(zPSLB, offset); self.p5_c0(zDIS2) }
                (Md::Swritelong, Mt::Double) => { self.p5_c1(zPSDLB, offset); self.p5_c0(zDIS2) }
                (Md::Swritelong, Mt::Partial) => { self.p5_c2(zPSLF, offset, field); self.p5_c0(zDIS2) }
            }
        }
    }
}
