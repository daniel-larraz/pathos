//! Generated functions, module 10 of 14.
#[allow(unused_imports)]
use super::*;
use crate::*;
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, v38: Term, v40: Term, v39: Term, a1: Term, v36: Term, a2: Term, v18: Term, a5: Term, v11: Term, a0: Term, v4: Term, a3: Term, a4: Term, a6: Term) -> CheckResult<Option<Term>> {
if v38 != v40 { return Ok(None); }
if v39 != a1 { return Ok(None); }
if v36 != a2 { return Ok(None); }
let v41 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v42, v43)) = v41 else { return Ok(None); }
;
let v44 = match s.unapply(v42) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v45, v46)) = v44 else { return Ok(None); }
;
let v47 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v45 != v47 { return Ok(None); }
if v46 != a5 { return Ok(None); }
let v48 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v43 != v48 { return Ok(None); }
let v49 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v50, v51)) = v49 else { return Ok(None); }
;
let v52 = match s.unapply(v50) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v53, v54)) = v52 else { return Ok(None); }
;
more_2_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, v53, v54, a0, v51, a1, v4, a3, a4, a5, a2, a6)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, v20: Term, v22: Term, v21: Term, a1: Term, a2: Term, v18: Term, a5: Term, v11: Term, a0: Term, v4: Term, a3: Term, a4: Term, a6: Term) -> CheckResult<Option<Term>> {
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v26 { return Ok(None); }
let v27 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v33 { return Ok(None); }
if v32 != a1 { return Ok(None); }
let v34 = match s.unapply(v29) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v35, v36)) = v34 else { return Ok(None); }
;
let v37 = match s.unapply(v35) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, v38, v40, v39, a1, v36, a2, v18, a5, v11, a0, v4, a3, a4, a6)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a7) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, v20, v22, v21, a1, a2, v18, a5, v11, a0, v4, a3, a4, a6)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a7) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, a0, a1, a2, a3, a4, a5, a6, a7) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
let stuck5 = match s.is_stuck(a5) { Ok(v) => v, Err(e) => return Err(e) };
if stuck5 { return Ok(s.stuck()); }
let stuck6 = match s.is_stuck(a6) { Ok(v) => v, Err(e) => return Err(e) };
if stuck6 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, a0, a1, a2, a3, a4, a5, a6, a7) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-substr-idx"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, a0, a1, a2, a3, a4, a5, a6, a7);
s.leave();
result
}
pub(super) fn more_142_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v25: Term, a0: Term, v24: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term, v17: Term, v20: Term) -> CheckResult<Option<Term>> {
let v26 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v25 != v26 { return Ok(None); }
let v27 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.construct(Constructor::eo__24eo_5fpf, &[v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx(s, v2, v5, v8, v11, v14, v17, v20, v28) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v29))
}
pub(super) fn case_474_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fsubstr_5fidx) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v16 else { return Ok(None); }
;
let v17 = fields[0];
let v18 = fields[1];
let v19 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v19 else { return Ok(None); }
;
let v20 = fields[0];
let v21 = fields[1];
let v22 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v22 { return Ok(None); }
let v23 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v23 else { return Ok(None); }
;
let v24 = fields[0];
let v25 = fields[1];
more_142_eo__24eo_5fcmd_5fstep_5fproven(s, v25, a0, v24, v2, v5, v8, v11, v14, v17, v20)
}
#[inline(always)]
pub(super) fn try_474_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fsubstr_5fidx) { case_474_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, v56: Term, v55: Term, v51: Term, v48: Term, a4: Term, v46: Term) -> CheckResult<Option<Term>> {
let v57 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v56, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v58, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v55, v60) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v51, v61) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v48, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v63, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.apply(v46, v64) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v65))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, v44: Term, a4: Term, v37: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v45 = match s.apply(v44, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v37, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v47, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v49, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v50, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v52, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, v56, v55, v51, v48, a4, v46)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, v29: Term, v4: Term, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v35 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v29 != v35 { return Ok(None); }
let v36 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v36 { return Ok(None); }
let v37 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v39, v43) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, v44, a4, v37, a0, a1, a2)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, v20: Term, v21: Term, a0: Term, v18: Term, v4: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v22 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v26 { return Ok(None); }
if v25 != a0 { return Ok(None); }
let v27 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v33 { return Ok(None); }
let v34 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v32 != v34 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, v29, v4, a0, a1, a2, a3, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a3 { return Ok(None); }
let v16 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, v20, v21, a0, v18, v4, a1, a2, a3, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-substr-idx-single"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_143_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fprog_5fstr_2dreplace_2dsubstr_2didx_2dsingle(s, v2, v5, v8, v11, v14, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_475_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fsubstr_5fidx_5fsingle) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_143_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v18, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_475_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fsubstr_5fidx_5fsingle) { case_475_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, v45: Term, v62: Term, v32: Term) -> CheckResult<Option<Term>> {
let v63 = match s.apply(v45, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v32, v63) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v64))
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a4: Term, a3: Term, v50: Term, v49: Term, a1: Term, a2: Term, v48: Term, v47: Term, v45: Term, v32: Term) -> CheckResult<Option<Term>> {
let v51 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.apply(v52, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.builtin_list(EvalOp::ListConcat, &[v51, a3, v54]) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_list(EvalOp::ListSingletonElim, &[v50, v55]) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v49, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v57, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v58, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match eo__24eo_5ftypeof(s, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match eo__24eo_5fnil(s, v48, v60) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v47, v61) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, v45, v62, v32)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, v38: Term, a4: Term, v36: Term, a3: Term, v35: Term, v34: Term, a1: Term, a2: Term, v33: Term, a0: Term, v32: Term) -> CheckResult<Option<Term>> {
let v39 = match s.apply(v38, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.builtin_list(EvalOp::ListConcat, &[v36, a3, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.builtin_list(EvalOp::ListSingletonElim, &[v35, v40]) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v34, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v43, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v33, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v46, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, a0, a4, a3, v50, v49, a1, a2, v48, v47, v45, v32)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, v18: Term, v26: Term, v16: Term, a3: Term, v15: Term, a1: Term, a2: Term, v14: Term, a0: Term, a4: Term) -> CheckResult<Option<Term>> {
let v27 = match s.apply(v18, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListConcat, &[v16, a3, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v15, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v30, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v14, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, v38, a4, v36, a3, v35, v34, a1, a2, v33, a0, v32)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a3: Term, a4: Term, a1: Term, a2: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5ftypeof(s, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5fnil(s, v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v21, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_list(EvalOp::ListConcat, &[v19, a4, v25]) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, v18, v26, v16, a3, v15, a1, a2, v14, a0, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, a0, a3, a4, a1, a2, v14)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-one-pre"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_144_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fprog_5fstr_2dreplace_2done_2dpre(s, v2, v5, v8, v11, v14, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_476_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fone_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_144_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v18, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_476_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fone_5fpre) { case_476_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s: &mut Store, v13: Term, v23: Term, a0: Term, a1: Term, v12: Term, a3: Term, v11: Term, v10: Term) -> CheckResult<Option<Term>> {
let v24 = match s.apply(v13, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v12, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_list(EvalOp::ListSingletonElim, &[v11, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v10, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s: &mut Store, a0: Term, a2: Term, a1: Term, a3: Term, v11: Term, v10: Term) -> CheckResult<Option<Term>> {
let v12 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match eo__24eo_5ftypeof(s, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fnil(s, v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v17, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_list(EvalOp::ListConcat, &[v15, a2, v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.builtin_list(EvalOp::ListSingletonElim, &[v14, v22]) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s, v13, v23, a0, a1, v12, a3, v11, v10)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_list(EvalOp::ListConcat, &[v2, a2, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v1, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v0, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s, a0, a2, a1, a3, v11, v10)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-find-pre"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_477_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5ffind_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fprog_5fstr_2dreplace_2dfind_2dpre(s, v2, v5, v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
#[inline(always)]
pub(super) fn try_477_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5ffind_5fpre) { case_477_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s: &mut Store, v4: Term, v16: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v17, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s, v4, v16, a0, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-no-contains"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_145_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2dno_2dcontains(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_478_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fno_5fcontains) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_145_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_478_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fno_5fcontains) { case_478_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_5_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v75: Term, v88: Term) -> CheckResult<Option<Term>> {
let v89 = match s.apply(v75, v88) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v89))
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v76: Term, a2: Term, a3: Term, a1: Term, v75: Term) -> CheckResult<Option<Term>> {
let v77 = match s.apply(v76, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.apply(v79, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.apply(v80, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.apply(v81, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.apply(v78, v82) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match eo__24eo_5ftypeof(s, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match eo__24eo_5fnil(s, v84, v85) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match s.apply(v83, v86) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.apply(v77, v87) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v75, v88)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v64: Term, a1: Term, v54: Term, a0: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if v64 != a1 { return Ok(None); }
let v66 = match s.unapply(v54) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v67, v68)) = v66 else { return Ok(None); }
;
let v69 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v67 != v69 { return Ok(None); }
if v68 != a0 { return Ok(None); }
let v70 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match s.apply(v71, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.apply(v72, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match s.apply(v73, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.apply(v70, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v76, a2, a3, a1, v75)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v49: Term, v50: Term, a3: Term, v47: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v51 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v49 != v51 { return Ok(None); }
if v50 != a3 { return Ok(None); }
let v52 = match s.unapply(v47) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v53, v54)) = v52 else { return Ok(None); }
;
let v55 = match s.unapply(v53) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v56, v57)) = v55 else { return Ok(None); }
;
let v58 = match s.unapply(v56) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v59, v60)) = v58 else { return Ok(None); }
;
let v61 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v59 != v61 { return Ok(None); }
if v60 != a0 { return Ok(None); }
let v62 = match s.unapply(v57) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v63, v64)) = v62 else { return Ok(None); }
;
let v65 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v63 != v65 { return Ok(None); }
more_3_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v64, a1, v54, a0, a2, a3)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v34: Term, v36: Term, v35: Term, a1: Term, v32: Term, v25: Term, a6: Term, a3: Term, a0: Term, a2: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
let v37 = match s.unapply(v35) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v38 != v40 { return Ok(None); }
if v39 != a1 { return Ok(None); }
let v41 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v32 != v41 { return Ok(None); }
let v42 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v25 != v42 { return Ok(None); }
let v43 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v43 else { return Ok(None); }
;
let v44 = fields[0];
let v45 = match s.unapply(v44) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v46, v47)) = v45 else { return Ok(None); }
;
let v48 = match s.unapply(v46) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v49, v50)) = v48 else { return Ok(None); }
;
more_2_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v49, v50, a3, v47, a0, a1, a2)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, v11: Term, v4: Term, a5: Term, a1: Term, a6: Term, a3: Term, a0: Term, a2: Term) -> CheckResult<Option<Term>> {
let v19 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v19 { return Ok(None); }
let v20 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v20 { return Ok(None); }
let v21 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v21 else { return Ok(None); }
;
let v22 = fields[0];
let v23 = match s.unapply(v22) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v34, v36, v35, a1, v32, v25, a6, a3, a0, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.unapply(v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v16, v17)) = v15 else { return Ok(None); }
;
let v18 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v18 { return Ok(None); }
if v17 != a0 { return Ok(None); }
if v14 != a1 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v11, v4, a5, a1, a6, a3, a0, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-find-pre"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_146_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v15: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.construct(Constructor::eo__24eo_5fpf, &[v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind_2dpre(s, v2, v5, v8, v11, v25, v27, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn case_479_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5ffind_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_146_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v15, v18, v21, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_479_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5ffind_5fpre) { case_479_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_59_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_472_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_473_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_474_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_475_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_476_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_477_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_478_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_479_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_9_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v150: Term, v153: Term, v144: Term, v142: Term, v140: Term) -> CheckResult<Option<Term>> {
let v154 = match s.apply(v150, v153) { Ok(v) => v, Err(e) => return Err(e) };
let v155 = match s.apply(v144, v154) { Ok(v) => v, Err(e) => return Err(e) };
let v156 = match s.apply(v142, v155) { Ok(v) => v, Err(e) => return Err(e) };
let v157 = match s.apply(v140, v156) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v157))
}
pub(super) fn more_8_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v141: Term, a3: Term, a2: Term, a4: Term, a1: Term, v140: Term) -> CheckResult<Option<Term>> {
let v142 = match s.apply(v141, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v143 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v144 = match s.apply(v143, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v145 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v146 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v147 = match s.apply(v146, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v148 = match s.apply(v147, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v149 = match s.apply(v148, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v150 = match s.apply(v145, v149) { Ok(v) => v, Err(e) => return Err(e) };
let v151 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v152 = match eo__24eo_5ftypeof(s, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v153 = match eo__24eo_5fnil(s, v151, v152) { Ok(v) => v, Err(e) => return Err(e) };
more_9_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v150, v153, v144, v142, v140)
}
pub(super) fn more_7_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v121: Term, v130: Term, v93: Term, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v121 != v130 { return Ok(None); }
let v131 = match s.unapply(v93) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v132, v133)) = v131 else { return Ok(None); }
;
let v134 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v132 != v134 { return Ok(None); }
if v133 != a0 { return Ok(None); }
let v135 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v136 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v137 = match s.apply(v136, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v138 = match s.apply(v137, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v139 = match s.apply(v138, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v140 = match s.apply(v135, v139) { Ok(v) => v, Err(e) => return Err(e) };
let v141 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_8_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v141, a3, a2, a4, a1, v140)
}
pub(super) fn more_6_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v113: Term, a1: Term, v110: Term, v103: Term, v93: Term, a0: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v113 != a1 { return Ok(None); }
let v118 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v110 != v118 { return Ok(None); }
let v119 = match s.unapply(v103) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v120, v121)) = v119 else { return Ok(None); }
;
let v122 = match s.unapply(v120) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v123, v124)) = v122 else { return Ok(None); }
;
let v125 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v123 != v125 { return Ok(None); }
let v126 = match s.unapply(v124) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v127, v128)) = v126 else { return Ok(None); }
;
let v129 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v127 != v129 { return Ok(None); }
if v128 != a1 { return Ok(None); }
let v130 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_7_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v121, v130, v93, a0, a1, a2, a3, a4)
}
pub(super) fn more_5_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v98: Term, v100: Term, v99: Term, a0: Term, v96: Term, a1: Term, v93: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v98 != v100 { return Ok(None); }
if v99 != a0 { return Ok(None); }
let v101 = match s.unapply(v96) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v102, v103)) = v101 else { return Ok(None); }
;
let v104 = match s.unapply(v102) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v105, v106)) = v104 else { return Ok(None); }
;
let v107 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v105 != v107 { return Ok(None); }
let v108 = match s.unapply(v106) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v109, v110)) = v108 else { return Ok(None); }
;
let v111 = match s.unapply(v109) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v112, v113)) = v111 else { return Ok(None); }
;
let v114 = match s.unapply(v112) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v115, v116)) = v114 else { return Ok(None); }
;
let v117 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
if v115 != v117 { return Ok(None); }
if v116 != a0 { return Ok(None); }
more_6_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v113, a1, v110, v103, v93, a0, a2, a3, a4)
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v73: Term, a8: Term, a4: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v81 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v73 != v81 { return Ok(None); }
let v82 = match s.destruct(Constructor::eo__24eo_5fpf, a8) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v82 else { return Ok(None); }
;
let v83 = fields[0];
let v84 = match s.unapply(v83) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v85, v86)) = v84 else { return Ok(None); }
;
let v87 = match s.unapply(v85) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v88, v89)) = v87 else { return Ok(None); }
;
let v90 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v88 != v90 { return Ok(None); }
if v89 != a4 { return Ok(None); }
let v91 = match s.unapply(v86) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v92, v93)) = v91 else { return Ok(None); }
;
let v94 = match s.unapply(v92) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v95, v96)) = v94 else { return Ok(None); }
;
let v97 = match s.unapply(v95) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v98, v99)) = v97 else { return Ok(None); }
;
let v100 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v98, v100, v99, a0, v96, a1, v93, a2, a3, a4)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v67: Term, v68: Term, a0: Term, v65: Term, v62: Term, a1: Term, a8: Term, a4: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v69 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v67 != v69 { return Ok(None); }
if v68 != a0 { return Ok(None); }
let v70 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v65 != v70 { return Ok(None); }
let v71 = match s.unapply(v62) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v72, v73)) = v71 else { return Ok(None); }
;
let v74 = match s.unapply(v72) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v75, v76)) = v74 else { return Ok(None); }
;
let v77 = match s.unapply(v75) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v78, v79)) = v77 else { return Ok(None); }
;
let v80 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
if v78 != v80 { return Ok(None); }
if v79 != a0 { return Ok(None); }
if v76 != a1 { return Ok(None); }
more_4_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v73, a8, a4, a0, a1, a2, a3)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v40: Term, v49: Term, v33: Term, a7: Term, a3: Term, a0: Term, a1: Term, a8: Term, a4: Term, a2: Term) -> CheckResult<Option<Term>> {
if v40 != v49 { return Ok(None); }
let v50 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v33 != v50 { return Ok(None); }
let v51 = match s.destruct(Constructor::eo__24eo_5fpf, a7) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v51 else { return Ok(None); }
;
let v52 = fields[0];
let v53 = match s.unapply(v52) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v54, v55)) = v53 else { return Ok(None); }
;
let v56 = match s.unapply(v54) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v57, v58)) = v56 else { return Ok(None); }
;
let v59 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v57 != v59 { return Ok(None); }
if v58 != a3 { return Ok(None); }
let v60 = match s.unapply(v55) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v61, v62)) = v60 else { return Ok(None); }
;
let v63 = match s.unapply(v61) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v64, v65)) = v63 else { return Ok(None); }
;
let v66 = match s.unapply(v64) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v67, v68)) = v66 else { return Ok(None); }
;
more_3_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v67, v68, a0, v65, v62, a1, a8, a4, a2, a3)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v32: Term, a1: Term, v33: Term, a7: Term, a3: Term, a0: Term, a8: Term, a4: Term, a2: Term) -> CheckResult<Option<Term>> {
let v34 = match s.unapply(v32) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v35, v36)) = v34 else { return Ok(None); }
;
let v37 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v35 != v37 { return Ok(None); }
let v38 = match s.unapply(v36) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v39, v40)) = v38 else { return Ok(None); }
;
let v41 = match s.unapply(v39) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v42, v43)) = v41 else { return Ok(None); }
;
let v44 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v42 != v44 { return Ok(None); }
let v45 = match s.unapply(v43) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v46, v47)) = v45 else { return Ok(None); }
;
let v48 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v46 != v48 { return Ok(None); }
if v47 != a1 { return Ok(None); }
let v49 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v40, v49, v33, a7, a3, a0, a1, a8, a4, a2)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, v23: Term, v24: Term, a0: Term, v21: Term, a1: Term, v18: Term, v11: Term, v4: Term, a6: Term, a7: Term, a3: Term, a8: Term, a4: Term, a2: Term) -> CheckResult<Option<Term>> {
let v25 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
if v24 != a0 { return Ok(None); }
if v21 != a1 { return Ok(None); }
let v26 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v26 { return Ok(None); }
let v27 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v27 { return Ok(None); }
let v28 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v28 { return Ok(None); }
let v29 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v29 else { return Ok(None); }
;
let v30 = fields[0];
let v31 = match s.unapply(v30) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v32, v33)) = v31 else { return Ok(None); }
;
more_1_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v32, a1, v33, a7, a3, a0, a8, a4, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v23, v24, a0, v21, a1, v18, v11, v4, a6, a7, a3, a8, a4, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, a0, a1, a2, a3, a4, a5, a6, a7, a8) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, a0, a1, a2, a3, a4, a5, a6, a7, a8) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-find"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, a0, a1, a2, a3, a4, a5, a6, a7, a8);
s.leave();
result
}
pub(super) fn more_147_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v25: Term, a0: Term, v18: Term, v21: Term, v24: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
let v26 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v26 else { return Ok(None); }
;
let v27 = fields[0];
let v28 = fields[1];
let v29 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v29 { return Ok(None); }
let v30 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.construct(Constructor::eo__24eo_5fpf, &[v30]) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.construct(Constructor::eo__24eo_5fpf, &[v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.construct(Constructor::eo__24eo_5fpf, &[v34]) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.construct(Constructor::eo__24eo_5fpf, &[v36]) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2dfind(s, v2, v5, v8, v11, v14, v31, v33, v35, v37) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v38))
}
pub(super) fn case_480_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5ffind) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v22) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v23 else { return Ok(None); }
;
let v24 = fields[0];
let v25 = fields[1];
more_147_eo__24eo_5fcmd_5fstep_5fproven(s, v25, a0, v18, v21, v24, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_480_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5ffind) { case_480_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s: &mut Store, a0: Term, a1: Term, a2: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v14, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s, a0, a1, a2, v14)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-empty"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_148_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2dempty(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_481_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fempty) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_148_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_481_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fempty) { case_481_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-id"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s, a0, a1);
s.leave();
result
}
pub(super) fn case_482_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fid) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2did(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_482_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fid) { case_482_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s: &mut Store, v18: Term, a0: Term, v11: Term, v4: Term, a1: Term) -> CheckResult<Option<Term>> {
if v18 != a0 { return Ok(None); }
let v20 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v20 { return Ok(None); }
let v21 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v21 { return Ok(None); }
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v22, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s, v18, a0, v11, v4, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a2) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-all-self"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_483_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v8 else { return Ok(None); }
;
let v9 = fields[0];
let v10 = fields[1];
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.construct(Constructor::eo__24eo_5fpf, &[v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5fprog_5fstr_2dreplace_2dall_2dself(s, v2, v5, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
#[inline(always)]
pub(super) fn try_483_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fall_5fself) { case_483_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v2, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-re-none"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s, a0, a1);
s.leave();
result
}
pub(super) fn case_484_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fre_5fnone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dreplace_2dre_2dnone(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_484_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fre_5fnone) { case_484_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace_5fre_5fall) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v2, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-re-all-none"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s, a0, a1);
s.leave();
result
}
pub(super) fn case_485_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fre_5fall_5fnone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dreplace_2dre_2dall_2dnone(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_485_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fre_5fall_5fnone) { case_485_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s: &mut Store, v22: Term, v23: Term, v13: Term, v9: Term) -> CheckResult<Option<Term>> {
let v24 = match s.apply(v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v13, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v9, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v26))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s: &mut Store, v11: Term, a0: Term, v10: Term, a1: Term, a2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v11, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_list(EvalOp::ListSingletonElim, &[v16, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v15, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s, v22, v23, v13, v9)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v3, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v1, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s, v11, a0, v10, a1, a2, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-len-concat-rec"
pub fn eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_486_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5fconcat_5frec) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dlen_2dconcat_2drec(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_486_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5flen_5fconcat_5frec) { case_486_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, v35: Term, v36: Term, v26: Term, v25: Term, v17: Term) -> CheckResult<Option<Term>> {
let v37 = match s.apply(v35, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v26, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v38, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v25, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v17, v41) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v42))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, v18: Term, v24: Term, a1: Term, a2: Term, v17: Term) -> CheckResult<Option<Term>> {
let v25 = match s.apply(v18, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v30, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.builtin_list(EvalOp::ListSingletonElim, &[v29, v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v28, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v27, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, v35, v36, v26, v25, v17)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, v6: Term, v12: Term, v5: Term, v4: Term, a0: Term, v2: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v6, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v5, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v4, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24seq_5fempty(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v20, v23) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, v18, v24, a1, a2, v17)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, v6, v12, v5, v4, a0, v2, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a3, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-len-eq-zero-concat-rec"
pub fn eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_487_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dconcat_2drec(s, v2, v5, v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
#[inline(always)]
pub(super) fn try_487_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) { case_487_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_60_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_480_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_481_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_482_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_483_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_484_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_485_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_486_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_487_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s: &mut Store, v12: Term, a0: Term, v2: Term, v11: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v12, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24seq_5fempty(s, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v13, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v11, v17) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v18))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v4, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s, v12, a0, v2, v11)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-len-eq-zero-base"
pub fn eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s, a0, a1);
s.leave();
result
}
pub(super) fn case_488_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dlen_2deq_2dzero_2dbase(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_488_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) { case_488_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s: &mut Store, v12: Term, v10: Term, v2: Term, a1: Term, v9: Term) -> CheckResult<Option<Term>> {
let v13 = match eo__24seq_5fempty(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v10, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24seq_5fempty(s, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v14, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v9, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v4, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s, v12, v10, v2, a1, v9)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dself(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-self"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dself(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_489_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dindexof_2dself(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_489_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fself) { case_489_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, v31: Term) -> CheckResult<Option<Term>> {
let v32 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v33, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v31, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v36, v37) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v38))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, v23: Term, v24: Term, a0: Term, v21: Term, a2: Term, v18: Term, v11: Term, a1: Term, v4: Term) -> CheckResult<Option<Term>> {
let v25 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
if v24 != a0 { return Ok(None); }
if v21 != a2 { return Ok(None); }
let v26 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
if v28 != a0 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v30 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v30 { return Ok(None); }
let v31 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, a0, a1, a2, v31)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, v23, v24, a0, v21, a2, v18, v11, a1, v4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-no-contains"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_149_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2dno_2dcontains(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_490_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fno_5fcontains) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_149_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_490_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fno_5fcontains) { case_490_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s: &mut Store, v17: Term, v19: Term, v18: Term, a0: Term, v4: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v17 != v19 { return Ok(None); }
if v18 != a0 { return Ok(None); }
let v20 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v20 { return Ok(None); }
let v21 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v21, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v26, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
let v16 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s, v17, v19, v18, a0, v4, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2doob(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-oob"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2doob(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_150_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2doob(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_491_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5foob) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_150_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_491_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5foob) { case_491_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s: &mut Store, v4: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v18, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v23, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
if v11 != a2 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s, v4, a0, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-oob2"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2doob2(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_151_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2doob2(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_492_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5foob2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_151_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_492_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5foob2) { case_492_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v32 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v33, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v32, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v37, v38) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v39))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, v18: Term, a1: Term, v11: Term, a0: Term, a2: Term, v4: Term) -> CheckResult<Option<Term>> {
if v18 != a1 { return Ok(None); }
let v20 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v21, v22)) = v20 else { return Ok(None); }
;
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v26 { return Ok(None); }
let v27 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v30 { return Ok(None); }
if v29 != a0 { return Ok(None); }
if v22 != a2 { return Ok(None); }
let v31 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v31 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, a0, a1, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, v18, a1, v11, a0, a2, v4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-len"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_152_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2dlen(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_493_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_152_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_493_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5flen) { case_493_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_6_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v92: Term, v102: Term, v91: Term, v88: Term) -> CheckResult<Option<Term>> {
let v103 = match s.apply(v92, v102) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.apply(v103, v104) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.apply(v91, v105) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match s.apply(v88, v106) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v107))
}
pub(super) fn more_5_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v89: Term, v90: Term, a1: Term, a2: Term, a3: Term, v88: Term) -> CheckResult<Option<Term>> {
let v91 = match s.apply(v89, v90) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v94 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v95 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match s.apply(v95, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match s.apply(v96, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.builtin_list(EvalOp::ListSingletonElim, &[v94, v97]) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match s.apply(v93, v98) { Ok(v) => v, Err(e) => return Err(e) };
let v100 = match s.apply(v99, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match s.apply(v100, v101) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v92, v102, v91, v88)
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v78: Term, a0: Term, a1: Term, a2: Term, v77: Term, a3: Term, v76: Term) -> CheckResult<Option<Term>> {
let v79 = match s.apply(v78, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.apply(v80, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.apply(v81, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.apply(v79, v82) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match s.apply(v77, v83) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match s.apply(v84, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match s.apply(v85, v86) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.apply(v76, v87) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v89, v90, a1, a2, a3, v88)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v63: Term, a1: Term, a2: Term, v56: Term, a3: Term, v49: Term, a0: Term) -> CheckResult<Option<Term>> {
let v68 = match s.unapply(v63) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v69, v70)) = v68 else { return Ok(None); }
;
let v71 = match s.unapply(v69) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v72, v73)) = v71 else { return Ok(None); }
;
let v74 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v72 != v74 { return Ok(None); }
if v73 != a1 { return Ok(None); }
if v70 != a2 { return Ok(None); }
if v56 != a3 { return Ok(None); }
let v75 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v49 != v75 { return Ok(None); }
let v76 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v78, a0, a1, a2, v77, a3, v76)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v48: Term, a0: Term, a1: Term, a2: Term, a3: Term, v49: Term) -> CheckResult<Option<Term>> {
let v50 = match s.unapply(v48) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v51, v52)) = v50 else { return Ok(None); }
;
let v53 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v51 != v53 { return Ok(None); }
let v54 = match s.unapply(v52) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v55, v56)) = v54 else { return Ok(None); }
;
let v57 = match s.unapply(v55) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v58, v59)) = v57 else { return Ok(None); }
;
let v60 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v58 != v60 { return Ok(None); }
let v61 = match s.unapply(v59) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v62, v63)) = v61 else { return Ok(None); }
;
let v64 = match s.unapply(v62) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v65, v66)) = v64 else { return Ok(None); }
;
let v67 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v65 != v67 { return Ok(None); }
if v66 != a0 { return Ok(None); }
more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v63, a1, a2, v56, a3, v49, a0)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v34: Term, v36: Term, v35: Term, a0: Term, v32: Term, a1: Term, a2: Term, v18: Term, a6: Term, a3: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
if v35 != a0 { return Ok(None); }
let v37 = match s.unapply(v32) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.unapply(v38) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v41, v42)) = v40 else { return Ok(None); }
;
let v43 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v41 != v43 { return Ok(None); }
if v42 != a1 { return Ok(None); }
if v39 != a2 { return Ok(None); }
let v44 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v44 { return Ok(None); }
let v45 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v45 else { return Ok(None); }
;
let v46 = fields[0];
let v47 = match s.unapply(v46) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v48, v49)) = v47 else { return Ok(None); }
;
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v48, a0, a1, a2, a3, v49)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, v15: Term, a3: Term, a0: Term, a1: Term, a2: Term, a6: Term) -> CheckResult<Option<Term>> {
let v16 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo_str_2eprefixof) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
if v28 != a3 { return Ok(None); }
let v30 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v34, v36, v35, a0, v32, a1, a2, v18, a6, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v15, a3, a0, a1, a2, a6)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-strip-char-pre"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_153_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v15: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.construct(Constructor::eo__24eo_5fpf, &[v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dchar_2dpre(s, v2, v5, v8, v11, v25, v27, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn case_494_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fchar_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_153_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v15, v18, v21, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_494_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fchar_5fpre) { case_494_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, v49: Term, v54: Term, v48: Term, v44: Term) -> CheckResult<Option<Term>> {
let v55 = match s.apply(v49, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v55, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v48, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v44, v58) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v59))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, v42: Term, a3: Term, v30: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v43 = match s.apply(v42, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v30, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v46, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v45, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v50, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v51, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v52, v53) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, v49, v54, v48, v44)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, v30: Term) -> CheckResult<Option<Term>> {
let v31 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match eo__24eo_5fnil(s, v36, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v35, v38) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v33, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v31, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, v42, a3, v30, a0, a1, a2)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, v16: Term, a1: Term, a2: Term, v17: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
let v18 = match s.unapply(v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v19, v20)) = v18 else { return Ok(None); }
;
let v21 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v21 { return Ok(None); }
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.unapply(v23) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v26, v27)) = v25 else { return Ok(None); }
;
let v28 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v26 != v28 { return Ok(None); }
if v27 != a1 { return Ok(None); }
if v24 != a2 { return Ok(None); }
let v29 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v29 { return Ok(None); }
let v30 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, a0, a1, a2, a3, v30)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
if v4 != a3 { return Ok(None); }
let v13 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v16, v17)) = v15 else { return Ok(None); }
;
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, v16, a1, a2, v17, a0, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-strip-prefix-len"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_154_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dprefix_2dlen(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_495_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fprefix_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_154_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_495_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fprefix_5flen) { case_495_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_61_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_488_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_489_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_490_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_491_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_492_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_493_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_494_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_495_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_7_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v104: Term, v117: Term) -> CheckResult<Option<Term>> {
let v118 = match s.apply(v104, v117) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v118))
}
pub(super) fn more_6_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a0: Term, v105: Term, a1: Term, a2: Term, a4: Term, v104: Term) -> CheckResult<Option<Term>> {
let v106 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match s.apply(v106, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match s.apply(v105, v107) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match s.apply(v110, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match s.apply(v111, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match s.apply(v112, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match s.apply(v109, v113) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v116 = match s.apply(v114, v115) { Ok(v) => v, Err(e) => return Err(e) };
let v117 = match s.apply(v108, v116) { Ok(v) => v, Err(e) => return Err(e) };
more_7_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v104, v117)
}
pub(super) fn more_5_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a1: Term, a0: Term, v93: Term, v91: Term, a2: Term, a3: Term, v90: Term, a4: Term) -> CheckResult<Option<Term>> {
let v94 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v95 = match s.apply(v94, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match eo__24eo_5fnil(s, v96, v97) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match s.apply(v95, v98) { Ok(v) => v, Err(e) => return Err(e) };
let v100 = match s.apply(v93, v99) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match s.apply(v91, v100) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match s.apply(v101, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.apply(v102, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match s.apply(v90, v103) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, a0, v105, a1, a2, a4, v104)
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v80: Term, a4: Term, v77: Term, a1: Term, v70: Term, a2: Term, v63: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
if v80 != a4 { return Ok(None); }
let v85 = match s.unapply(v77) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v86, v87)) = v85 else { return Ok(None); }
;
let v88 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v86 != v88 { return Ok(None); }
if v87 != a1 { return Ok(None); }
if v70 != a2 { return Ok(None); }
let v89 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v63 != v89 { return Ok(None); }
let v90 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v91 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.apply(v92, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, a1, a0, v93, v91, a2, a3, v90, a4)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v65: Term, v66: Term, a1: Term, a4: Term, a2: Term, v63: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
let v67 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v65 != v67 { return Ok(None); }
let v68 = match s.unapply(v66) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v69, v70)) = v68 else { return Ok(None); }
;
let v71 = match s.unapply(v69) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v72, v73)) = v71 else { return Ok(None); }
;
let v74 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v72 != v74 { return Ok(None); }
let v75 = match s.unapply(v73) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v76, v77)) = v75 else { return Ok(None); }
;
let v78 = match s.unapply(v76) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v79, v80)) = v78 else { return Ok(None); }
;
let v81 = match s.unapply(v79) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v82, v83)) = v81 else { return Ok(None); }
;
let v84 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v82 != v84 { return Ok(None); }
if v83 != a1 { return Ok(None); }
more_4_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v80, a4, v77, a1, v70, a2, v63, a0, a3)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v51: Term, v52: Term, a1: Term, v49: Term, a4: Term, v42: Term, a8: Term, a2: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
let v53 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v51 != v53 { return Ok(None); }
let v54 = match s.unapply(v52) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v55, v56)) = v54 else { return Ok(None); }
;
let v57 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v55 != v57 { return Ok(None); }
if v56 != a1 { return Ok(None); }
if v49 != a4 { return Ok(None); }
let v58 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v42 != v58 { return Ok(None); }
let v59 = match s.destruct(Constructor::eo__24eo_5fpf, a8) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v59 else { return Ok(None); }
;
let v60 = fields[0];
let v61 = match s.unapply(v60) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v62, v63)) = v61 else { return Ok(None); }
;
let v64 = match s.unapply(v62) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v65, v66)) = v64 else { return Ok(None); }
;
more_3_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v65, v66, a1, a4, a2, v63, a0, a3)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v34: Term, a4: Term, v31: Term, v24: Term, a7: Term, a1: Term, a8: Term, a2: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
if v34 != a4 { return Ok(None); }
let v36 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v36 { return Ok(None); }
let v37 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v37 { return Ok(None); }
let v38 = match s.destruct(Constructor::eo__24eo_5fpf, a7) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v38 else { return Ok(None); }
;
let v39 = fields[0];
let v40 = match s.unapply(v39) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v41, v42)) = v40 else { return Ok(None); }
;
let v43 = match s.unapply(v41) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v44, v45)) = v43 else { return Ok(None); }
;
let v46 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v44 != v46 { return Ok(None); }
let v47 = match s.unapply(v45) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v48, v49)) = v47 else { return Ok(None); }
;
let v50 = match s.unapply(v48) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v51, v52)) = v50 else { return Ok(None); }
;
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v51, v52, a1, v49, a4, v42, a8, a2, a0, a3)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, v17: Term, v18: Term, a0: Term, a6: Term, a4: Term, a7: Term, a1: Term, a8: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
if v18 != a0 { return Ok(None); }
let v20 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.unapply(v23) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v26, v27)) = v25 else { return Ok(None); }
;
let v28 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v26 != v28 { return Ok(None); }
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.unapply(v30) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v33, v34)) = v32 else { return Ok(None); }
;
let v35 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v33 != v35 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v34, a4, v31, v24, a7, a1, a8, a2, a0, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
if v7 != a4 { return Ok(None); }
let v9 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a3 { return Ok(None); }
let v16 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v17, v18, a0, a6, a4, a7, a1, a8, a2, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, a0, a1, a2, a3, a4, a5, a6, a7, a8) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, a0, a1, a2, a3, a4, a5, a6, a7, a8) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-strip-sym-len"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term, a8: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, a0, a1, a2, a3, a4, a5, a6, a7, a8);
s.leave();
result
}
pub(super) fn more_155_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v25: Term, a0: Term, v18: Term, v21: Term, v24: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
let v26 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v26 else { return Ok(None); }
;
let v27 = fields[0];
let v28 = fields[1];
let v29 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v29 { return Ok(None); }
let v30 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.construct(Constructor::eo__24eo_5fpf, &[v30]) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.construct(Constructor::eo__24eo_5fpf, &[v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.construct(Constructor::eo__24eo_5fpf, &[v34]) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.construct(Constructor::eo__24eo_5fpf, &[v36]) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match eo__24eo_5fprog_5fstr_2dindexof_2dstrip_2dsym_2dlen(s, v2, v5, v8, v11, v14, v31, v33, v35, v37) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v38))
}
pub(super) fn case_496_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fsym_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v22) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v23 else { return Ok(None); }
;
let v24 = fields[0];
let v25 = fields[1];
more_155_eo__24eo_5fcmd_5fstep_5fproven(s, v25, a0, v18, v21, v24, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_496_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fstrip_5fsym_5flen) { case_496_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, v53: Term, v60: Term, a0: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v61 = match s.apply(v53, v60) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v62, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v63, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.apply(v64, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.apply(v61, v65) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v66))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, v50: Term, a0: Term, v33: Term, a2: Term, v26: Term, a1: Term, a3: Term) -> CheckResult<Option<Term>> {
if v50 != a0 { return Ok(None); }
if v33 != a2 { return Ok(None); }
let v52 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v26 != v52 { return Ok(None); }
let v53 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v55, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v56, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v54, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v58, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v59, a3) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, v53, v60, a0, a2, a3)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, v35: Term, v36: Term, a0: Term, a3: Term, v33: Term, a2: Term, v26: Term, a1: Term) -> CheckResult<Option<Term>> {
let v37 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v35 != v37 { return Ok(None); }
let v38 = match s.unapply(v36) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v39, v40)) = v38 else { return Ok(None); }
;
let v41 = match s.unapply(v39) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v42, v43)) = v41 else { return Ok(None); }
;
let v44 = match s.unapply(v42) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v45, v46)) = v44 else { return Ok(None); }
;
let v47 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v45 != v47 { return Ok(None); }
if v46 != a0 { return Ok(None); }
if v43 != a3 { return Ok(None); }
let v48 = match s.unapply(v40) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v49, v50)) = v48 else { return Ok(None); }
;
let v51 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v49 != v51 { return Ok(None); }
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, v50, a0, v33, a2, v26, a1, a3)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, v18: Term, a2: Term, v11: Term, v4: Term, a5: Term, a0: Term, a3: Term, a1: Term) -> CheckResult<Option<Term>> {
if v18 != a2 { return Ok(None); }
let v20 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v20 { return Ok(None); }
let v21 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v21 { return Ok(None); }
let v22 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v22 else { return Ok(None); }
;
let v23 = fields[0];
let v24 = match s.unapply(v23) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v25, v26)) = v24 else { return Ok(None); }
;
let v27 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v30 { return Ok(None); }
let v31 = match s.unapply(v29) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v32, v33)) = v31 else { return Ok(None); }
;
let v34 = match s.unapply(v32) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v35, v36)) = v34 else { return Ok(None); }
;
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, v35, v36, a0, a3, v33, a2, v26, a1)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, v18, a2, v11, v4, a5, a0, a3, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-contains-pre"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_156_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dpre(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_497_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fcontains_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_156_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_497_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fcontains_5fpre) { case_497_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s: &mut Store, v17: Term, a0: Term, v23: Term, v16: Term, v15: Term, a1: Term, v14: Term) -> CheckResult<Option<Term>> {
let v24 = match s.builtin_list(EvalOp::ListConcat, &[v17, a0, v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.builtin_list(EvalOp::ListSingletonElim, &[v16, v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v15, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v27, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v14, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s: &mut Store, v11: Term, v0: Term, a1: Term, a0: Term) -> CheckResult<Option<Term>> {
let v12 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v0, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5fnil(s, v20, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v19, v22) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s, v17, a0, v23, v16, v15, a1, v14)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v4, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_list(EvalOp::ListConcat, &[v2, a0, v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v1, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a1) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s, v11, v0, a1, a0)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-contains-concat-pre"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_498_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fcontains_5fconcat_5fpre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fprog_5fstr_2dindexof_2dcontains_2dconcat_2dpre(s, v2, v5, v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
#[inline(always)]
pub(super) fn try_498_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fcontains_5fconcat_5fpre) { case_498_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s: &mut Store, v11: Term, v0: Term) -> CheckResult<Option<Term>> {
let v12 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v0, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_list(EvalOp::ListConcat, &[v4, a1, a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v3, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v1, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s, v11, v0)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-prefix-concat"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_499_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fprefix_5fconcat) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dindexof_2dprefix_2dconcat(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_499_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fprefix_5fconcat) { case_499_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, v44: Term, a2: Term, a3: Term, v43: Term, v41: Term, a4: Term, v39: Term) -> CheckResult<Option<Term>> {
let v45 = match s.apply(v44, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v43, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v41, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v39, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v50, v51) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v52))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, v34: Term, v36: Term, v35: Term, a2: Term, v28: Term, v21: Term, a0: Term, a1: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
if v35 != a2 { return Ok(None); }
let v37 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v37 { return Ok(None); }
let v38 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v38 { return Ok(None); }
let v39 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, v44, a2, a3, v43, v41, a4, v39)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, v15: Term, a1: Term, a6: Term, a2: Term, a0: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v15 != a1 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, v34, v36, v35, a2, v28, v21, a0, a1, a3, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, v15, a1, a6, a2, a0, a3, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-len-oob"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_157_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob(s, v2, v5, v8, v11, v14, v25, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_500_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5flen_5foob) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_157_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v18, v21, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_500_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5flen_5foob) { case_500_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, v44: Term, a1: Term, a3: Term, v43: Term, v41: Term, a4: Term, v39: Term) -> CheckResult<Option<Term>> {
let v45 = match s.apply(v44, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v43, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v41, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v39, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v50, v51) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v52))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, v34: Term, v36: Term, v35: Term, a2: Term, v28: Term, v21: Term, a0: Term, a1: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
if v35 != a2 { return Ok(None); }
let v37 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v37 { return Ok(None); }
let v38 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v38 { return Ok(None); }
let v39 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, v44, a1, a3, v43, v41, a4, v39)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, v15: Term, a1: Term, a6: Term, a2: Term, a0: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if v15 != a1 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, v34, v36, v35, a2, v28, v21, a0, a1, a3, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, v15, a1, a6, a2, a0, a3, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-len-oob2"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_158_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fprog_5fstr_2dindexof_2dlen_2doob2(s, v2, v5, v8, v11, v14, v25, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_501_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5flen_5foob2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_158_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v18, v21, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_501_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5flen_5foob2) { case_501_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, v49: Term, a2: Term, v46: Term, v39: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v49 != a2 { return Ok(None); }
let v51 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v46 != v51 { return Ok(None); }
let v52 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v39 != v52 { return Ok(None); }
let v53 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v54, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v55, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v56, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v53, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v58, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v59))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, v25: Term, a2: Term, v18: Term, a5: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v25 != a2 { return Ok(None); }
let v34 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v34 { return Ok(None); }
let v35 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v35 else { return Ok(None); }
;
let v36 = fields[0];
let v37 = match s.unapply(v36) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.unapply(v38) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v41, v42)) = v40 else { return Ok(None); }
;
let v43 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v41 != v43 { return Ok(None); }
let v44 = match s.unapply(v42) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v45, v46)) = v44 else { return Ok(None); }
;
let v47 = match s.unapply(v45) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v48, v49)) = v47 else { return Ok(None); }
;
let v50 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v48 != v50 { return Ok(None); }
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, v49, a2, v46, v39, a0, a1)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, v15: Term, a0: Term, a2: Term, a5: Term, a1: Term) -> CheckResult<Option<Term>> {
let v16 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v33 { return Ok(None); }
if v32 != a0 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, v25, a2, v18, a5, a0, a1)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, v15, a0, a2, a5, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-find-emp"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_159_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v12: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.construct(Constructor::eo__24eo_5fpf, &[v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match eo__24eo_5fprog_5fstr_2dindexof_2dfind_2demp(s, v2, v5, v8, v22, v24, v26) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v27))
}
pub(super) fn case_502_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5ffind_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_159_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v12, v15, v18, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_502_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5ffind_5femp) { case_502_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_5_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, v91: Term) -> CheckResult<Option<Term>> {
let v92 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.apply(v91, v92) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v93))
}
pub(super) fn more_4_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, a0: Term, a1: Term, a3: Term, a2: Term, v79: Term) -> CheckResult<Option<Term>> {
let v80 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.apply(v81, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.apply(v82, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match s.apply(v83, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match s.apply(v80, v84) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match s.apply(v86, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.apply(v87, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match s.apply(v88, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.apply(v85, v89) { Ok(v) => v, Err(e) => return Err(e) };
let v91 = match s.apply(v79, v90) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v91)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, v46: Term, a2: Term, a3: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v65 = match s.unapply(v46) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v66, v67)) = v65 else { return Ok(None); }
;
let v68 = match s.unapply(v66) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v69, v70)) = v68 else { return Ok(None); }
;
let v71 = match s.unapply(v69) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v72, v73)) = v71 else { return Ok(None); }
;
let v74 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v72 != v74 { return Ok(None); }
if v73 != a2 { return Ok(None); }
if v70 != a3 { return Ok(None); }
let v75 = match s.unapply(v67) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v76, v77)) = v75 else { return Ok(None); }
;
let v78 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v76 != v78 { return Ok(None); }
if v77 != a2 { return Ok(None); }
let v79 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, a0, a1, a3, a2, v79)
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, v48: Term, v50: Term, v49: Term, a0: Term, a3: Term, v46: Term, a2: Term, a1: Term) -> CheckResult<Option<Term>> {
if v48 != v50 { return Ok(None); }
let v51 = match s.unapply(v49) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v52, v53)) = v51 else { return Ok(None); }
;
let v54 = match s.unapply(v52) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v55, v56)) = v54 else { return Ok(None); }
;
let v57 = match s.unapply(v55) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v58, v59)) = v57 else { return Ok(None); }
;
let v60 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v58 != v60 { return Ok(None); }
if v59 != a0 { return Ok(None); }
if v56 != a3 { return Ok(None); }
let v61 = match s.unapply(v53) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v62, v63)) = v61 else { return Ok(None); }
;
let v64 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v62 != v64 { return Ok(None); }
if v63 != a0 { return Ok(None); }
more_3_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v46, a2, a3, a0, a1)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, v34: Term, v36: Term, v35: Term, a3: Term, v32: Term, a2: Term, v25: Term, a6: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
if v35 != a3 { return Ok(None); }
let v37 = match s.unapply(v32) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v38 != v40 { return Ok(None); }
if v39 != a2 { return Ok(None); }
let v41 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v25 != v41 { return Ok(None); }
let v42 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v42 else { return Ok(None); }
;
let v43 = fields[0];
let v44 = match s.unapply(v43) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v45, v46)) = v44 else { return Ok(None); }
;
let v47 = match s.unapply(v45) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v48, v49)) = v47 else { return Ok(None); }
;
let v50 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v48, v50, v49, a0, a3, v46, a2, a1)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, v17: Term, v19: Term, v18: Term, a0: Term, v4: Term, a5: Term, a3: Term, a2: Term, a6: Term, a1: Term) -> CheckResult<Option<Term>> {
if v17 != v19 { return Ok(None); }
if v18 != a0 { return Ok(None); }
let v20 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v20 { return Ok(None); }
let v21 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v21 else { return Ok(None); }
;
let v22 = fields[0];
let v23 = match s.unapply(v22) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v34, v36, v35, a3, v32, a2, v25, a6, a0, a1)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a3 { return Ok(None); }
let v16 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v17, v19, v18, a0, v4, a5, a3, a2, a6, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-eq-irr"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_160_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v15: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.construct(Constructor::eo__24eo_5fpf, &[v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24eo_5fprog_5fstr_2dindexof_2deq_2dirr(s, v2, v5, v8, v11, v25, v27, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn case_503_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5feq_5firr) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_160_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v15, v18, v21, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_503_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5feq_5firr) { case_503_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_62_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_496_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_497_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_498_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_499_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_500_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_501_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_502_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_503_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s: &mut Store, v17: Term, v19: Term, v18: Term, a0: Term, v4: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v17 != v19 { return Ok(None); }
if v18 != a0 { return Ok(None); }
let v20 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v20 { return Ok(None); }
let v21 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_str_2eindexof_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v21, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v26, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
let v16 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s, v17, v19, v18, a0, v4, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-re-oob"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_161_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_504_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5foob) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_161_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_504_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5foob) { case_504_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s: &mut Store, v4: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2eindexof_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v18, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v23, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
if v11 != a2 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s, v4, a0, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-re-oob2"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_162_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dindexof_2dre_2doob2(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_505_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5foob2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_162_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_505_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5foob2) { case_505_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eindexof_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v2, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v6, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-re-none"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s, a0, a1);
s.leave();
result
}
pub(super) fn case_506_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5fnone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dindexof_2dre_2dnone(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_506_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5fnone) { case_506_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, v60: Term, a2: Term, v57: Term) -> CheckResult<Option<Term>> {
let v61 = match s.apply(v60, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v57, v61) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v62, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v63))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, v49: Term, a2: Term, v50: Term, v43: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v51 = match s.unapply(v49) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v52, v53)) = v51 else { return Ok(None); }
;
let v54 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v52 != v54 { return Ok(None); }
if v53 != a2 { return Ok(None); }
let v55 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
if v50 != v55 { return Ok(None); }
let v56 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v43 != v56 { return Ok(None); }
let v57 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.constant(Constructor::eo_str_2eindexof_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v58, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v59, a1) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, v60, a2, v57)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, v35: Term, v36: Term, a0: Term, v29: Term, a2: Term, v22: Term, a5: Term, a1: Term) -> CheckResult<Option<Term>> {
let v37 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v35 != v37 { return Ok(None); }
if v36 != a0 { return Ok(None); }
if v29 != a2 { return Ok(None); }
let v38 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v22 != v38 { return Ok(None); }
let v39 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v39 else { return Ok(None); }
;
let v40 = fields[0];
let v41 = match s.unapply(v40) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v42, v43)) = v41 else { return Ok(None); }
;
let v44 = match s.unapply(v42) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v45, v46)) = v44 else { return Ok(None); }
;
let v47 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v45 != v47 { return Ok(None); }
let v48 = match s.unapply(v46) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v49, v50)) = v48 else { return Ok(None); }
;
more_2_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, v49, a2, v50, v43, a0, a1)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, v4: Term, a4: Term, a0: Term, a2: Term, a5: Term, a1: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v18 else { return Ok(None); }
;
let v19 = fields[0];
let v20 = match s.unapply(v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v21, v22)) = v20 else { return Ok(None); }
;
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v26 { return Ok(None); }
let v27 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v33 { return Ok(None); }
let v34 = match s.unapply(v32) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v35, v36)) = v34 else { return Ok(None); }
;
more_1_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, v35, v36, a0, v29, a2, v22, a5, a1)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
if v11 != a1 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, v4, a4, a0, a2, a5, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-indexof-re-emp-re"
pub fn eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_163_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v12: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.construct(Constructor::eo__24eo_5fpf, &[v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match eo__24eo_5fprog_5fstr_2dindexof_2dre_2demp_2dre(s, v2, v5, v8, v22, v24, v26) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v27))
}
pub(super) fn case_507_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5femp_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_163_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v12, v15, v18, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_507_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fre_5femp_5fre) { case_507_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s: &mut Store, v22: Term, v23: Term, v13: Term, v9: Term) -> CheckResult<Option<Term>> {
let v24 = match s.apply(v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v13, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v9, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v26))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s: &mut Store, v11: Term, a0: Term, v10: Term, a1: Term, a2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v11, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_list(EvalOp::ListSingletonElim, &[v16, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v15, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s, v22, v23, v13, v9)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v3, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v1, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s, v11, a0, v10, a1, a2, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-lower-concat"
pub fn eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_508_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fconcat) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dto_2dlower_2dconcat(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_508_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fconcat) { case_508_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s: &mut Store, v22: Term, v23: Term, v13: Term, v9: Term) -> CheckResult<Option<Term>> {
let v24 = match s.apply(v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v13, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v9, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v26))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s: &mut Store, v11: Term, a0: Term, v10: Term, a1: Term, a2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v11, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_list(EvalOp::ListSingletonElim, &[v16, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v15, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s, v22, v23, v13, v9)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v3, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v1, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s, v11, a0, v10, a1, a2, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-upper-concat"
pub fn eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_509_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5fconcat) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dto_2dupper_2dconcat(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_509_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5fconcat) { case_509_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-lower-upper"
pub fn eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s, a0);
s.leave();
result
}
pub(super) fn case_510_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dlower_2dupper(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_510_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fupper) { case_510_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-lower-idem"
pub fn eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s, a0);
s.leave();
result
}
pub(super) fn case_511_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fidem) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dlower_2didem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_511_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5flower_5fidem) { case_511_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_63_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_504_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_505_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_506_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_507_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_508_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_509_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_510_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_511_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_7_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_56_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_57_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_58_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_59_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_60_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_61_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_62_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_63_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_2_0_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_1_0_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_1_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_2_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_3_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_4_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_5_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_6_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_1_7_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-upper-lower"
pub fn eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s, a0);
s.leave();
result
}
pub(super) fn case_512_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5flower) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dupper_2dlower(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_512_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5flower) { case_512_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-upper-idem"
pub fn eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s, a0);
s.leave();
result
}
pub(super) fn case_513_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5fidem) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dupper_2didem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_513_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5fidem) { case_513_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-lower-len"
pub fn eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s, a0);
s.leave();
result
}
pub(super) fn case_514_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5flower_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dlower_2dlen(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_514_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5flower_5flen) { case_514_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-upper-len"
pub fn eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s, a0);
s.leave();
result
}
pub(super) fn case_515_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dupper_2dlen(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_515_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5flen) { case_515_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-lower-from-int"
pub fn eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s, a0);
s.leave();
result
}
pub(super) fn case_516_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5flower_5ffrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dlower_2dfrom_2dint(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_516_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5flower_5ffrom_5fint) { case_516_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-upper-from-int"
pub fn eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s, a0);
s.leave();
result
}
pub(super) fn case_517_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5ffrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dto_2dupper_2dfrom_2dint(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_517_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fupper_5ffrom_5fint) { case_517_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, v36: Term, v43: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v36, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v44, v45) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v46))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, v25: Term, v18: Term, a1: Term, a2: Term, a0: Term) -> CheckResult<Option<Term>> {
let v34 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v25 != v34 { return Ok(None); }
let v35 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v35 { return Ok(None); }
let v36 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2eto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.builtin_list(EvalOp::ListConcat, &[v38, a0, v41]) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v37, v42) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, v36, v43)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, v15: Term, a1: Term, a2: Term, a0: Term) -> CheckResult<Option<Term>> {
let v16 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
let v30 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v31, v32)) = v30 else { return Ok(None); }
;
let v33 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v31 != v33 { return Ok(None); }
if v32 != a1 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, v25, v18, a1, a2, a0)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2eto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
more_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, v15, a1, a2, a0)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-to-int-concat-neg-one"
pub fn eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_164_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, a0: Term, v15: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.construct(Constructor::eo__24eo_5fpf, &[v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5fprog_5fstr_2dto_2dint_2dconcat_2dneg_2done(s, v2, v5, v8, v19, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_518_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fto_5fint_5fconcat_5fneg_5fone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
more_164_eo__24eo_5fcmd_5fstep_5fproven(s, v18, a0, v15, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_518_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fto_5fint_5fconcat_5fneg_5fone) { case_518_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s: &mut Store, a0: Term, v11: Term, v3: Term) -> CheckResult<Option<Term>> {
let v12 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_str_2eto_5fcode) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v13, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(57u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v16, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v12, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v19, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v11, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v3, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2eis_5fdigit) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Numeral(Integer::from(48u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_str_2eto_5fcode) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v7, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v4, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s, a0, v11, v3)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-is-digit-elim"
pub fn eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s, a0);
s.leave();
result
}
pub(super) fn case_519_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fis_5fdigit_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dis_2ddigit_2delim(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_519_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fis_5fdigit_5felim) { case_519_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_64_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_512_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_513_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_514_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_515_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_516_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_517_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_518_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_519_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-empty"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dempty(s, a0);
s.leave();
result
}
pub(super) fn case_520_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fempty) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dleq_2dempty(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_520_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fempty) { case_520_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v2, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v5, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-empty-eq"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s, a0);
s.leave();
result
}
pub(super) fn case_521_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fempty_5feq) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dleq_2dempty_2deq(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_521_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fempty_5feq) { case_521_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2did(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v0, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2did(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dleq_2did(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-id"
pub fn eo__24eo_5fprog_5fstr_2dleq_2did(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2did(s, a0);
s.leave();
result
}
pub(super) fn case_522_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fid) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fstr_2dleq_2did(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_522_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fid) { case_522_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, v43: Term, a2: Term, a4: Term, v42: Term, a0: Term, v41: Term, v34: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v43, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v44, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.builtin_list(EvalOp::ListConcat, &[v42, a0, v45]) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v41, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v34, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v48, v49) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v50))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, v21: Term, a1: Term, a3: Term, a0: Term, a2: Term, a4: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.builtin_list(EvalOp::ListConcat, &[v36, a0, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v35, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, v43, a2, a4, v42, a0, v41, v34)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, v15: Term, a2: Term, a6: Term, a1: Term, a3: Term, a0: Term, a4: Term) -> CheckResult<Option<Term>> {
if v15 != a2 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a1 { return Ok(None); }
if v28 != a2 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, v21, a1, a3, a0, a2, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, v15, a2, a6, a1, a3, a0, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-concat-false"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_165_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dfalse(s, v2, v5, v8, v11, v14, v25, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_523_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5ffalse) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_165_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v18, v21, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_523_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5ffalse) { case_523_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, a2: Term, a4: Term, v59: Term, a0: Term, v58: Term, v51: Term) -> CheckResult<Option<Term>> {
let v60 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v60, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v61, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.builtin_list(EvalOp::ListConcat, &[v59, a0, v62]) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v58, v63) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.apply(v51, v64) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.apply(v65, v66) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v67))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, v45: Term, a2: Term, v38: Term, a1: Term, a3: Term, a0: Term, a4: Term) -> CheckResult<Option<Term>> {
if v45 != a2 { return Ok(None); }
let v50 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v38 != v50 { return Ok(None); }
let v51 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v54, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v55, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.builtin_list(EvalOp::ListConcat, &[v53, a0, v56]) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v52, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, a2, a4, v59, a0, v58, v51)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, v21: Term, a7: Term, a1: Term, a2: Term, a3: Term, a0: Term, a4: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.destruct(Constructor::eo__24eo_5fpf, a7) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v34 else { return Ok(None); }
;
let v35 = fields[0];
let v36 = match s.unapply(v35) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v37, v38)) = v36 else { return Ok(None); }
;
let v39 = match s.unapply(v37) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v40, v41)) = v39 else { return Ok(None); }
;
let v42 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v40 != v42 { return Ok(None); }
let v43 = match s.unapply(v41) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v44, v45)) = v43 else { return Ok(None); }
;
let v46 = match s.unapply(v44) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v47, v48)) = v46 else { return Ok(None); }
;
let v49 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v47 != v49 { return Ok(None); }
if v48 != a1 { return Ok(None); }
more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, v45, a2, v38, a1, a3, a0, a4)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, v15: Term, a2: Term, a6: Term, a1: Term, a7: Term, a3: Term, a0: Term, a4: Term) -> CheckResult<Option<Term>> {
if v15 != a2 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a1 { return Ok(None); }
if v28 != a2 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, v21, a7, a1, a2, a3, a0, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, v15, a2, a6, a1, a7, a3, a0, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, a0, a1, a2, a3, a4, a5, a6, a7) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, a0, a1, a2, a3, a4, a5, a6, a7) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-concat-true"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term, a7: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, a0, a1, a2, a3, a4, a5, a6, a7);
s.leave();
result
}
pub(super) fn more_166_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v25: Term, a0: Term, v18: Term, v21: Term, v24: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
let v26 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v25 != v26 { return Ok(None); }
let v27 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.construct(Constructor::eo__24eo_5fpf, &[v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.construct(Constructor::eo__24eo_5fpf, &[v29]) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.construct(Constructor::eo__24eo_5fpf, &[v31]) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dtrue(s, v2, v5, v8, v11, v14, v28, v30, v32) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v33))
}
pub(super) fn case_524_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5ftrue) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v22) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v23 else { return Ok(None); }
;
let v24 = fields[0];
let v25 = fields[1];
more_166_eo__24eo_5fcmd_5fstep_5fproven(s, v25, a0, v18, v21, v24, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_524_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5ftrue) { case_524_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, v43: Term, a2: Term, v41: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v43, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v41, v44) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v45))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v36, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v35, v38) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v34, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, v43, a2, v41)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, v15: Term, a2: Term, a4: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v15 != a2 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a0 { return Ok(None); }
if v28 != a2 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, v21, a0, a1, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, v15, a2, a4, a0, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-concat-base-1"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_167_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, a0: Term, v15: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.construct(Constructor::eo__24eo_5fpf, &[v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d1(s, v2, v5, v8, v19, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_525_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f1) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
more_167_eo__24eo_5fcmd_5fstep_5fproven(s, v18, a0, v15, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_525_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f1) { case_525_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, v43: Term, a1: Term, v41: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v43, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v41, v44) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v45))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v36, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v34, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, v43, a1, v41)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, v15: Term, a1: Term, a4: Term, a0: Term, a2: Term) -> CheckResult<Option<Term>> {
if v15 != a1 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a0 { return Ok(None); }
if v28 != a1 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, v21, a0, a1, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v13 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, v15, a1, a4, a0, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-leq-concat-base-2"
pub fn eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_168_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, a0: Term, v15: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.construct(Constructor::eo__24eo_5fpf, &[v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5fprog_5fstr_2dleq_2dconcat_2dbase_2d2(s, v2, v5, v8, v19, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_526_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
more_168_eo__24eo_5fcmd_5fstep_5fproven(s, v18, a0, v15, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_526_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fleq_5fconcat_5fbase_5f2) { case_526_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dlt_2delim(s: &mut Store, a0: Term, a1: Term, v11: Term, v4: Term) -> CheckResult<Option<Term>> {
let v12 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v12, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v16, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v11, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v4, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dlt_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2e_3c) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v0, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v6, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v5, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dlt_2delim(s, a0, a1, v11, v4)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dlt_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dlt_2delim(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-lt-elim"
pub fn eo__24eo_5fprog_5fstr_2dlt_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dlt_2delim(s, a0, a1);
s.leave();
result
}
pub(super) fn case_527_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flt_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dlt_2delim(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_527_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5flt_5felim) { case_527_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_65_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_520_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_521_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_522_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_523_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_524_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_525_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_526_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_527_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, v22: Term, v31: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v22 != v31 { return Ok(None); }
let v32 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v33, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v36, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v32, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v38, v39) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v40))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, v4: Term, a3: Term, a1: Term, a0: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v18 else { return Ok(None); }
;
let v19 = fields[0];
let v20 = match s.unapply(v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v21, v22)) = v20 else { return Ok(None); }
;
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v24 != v26 { return Ok(None); }
let v27 = match s.unapply(v25) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v28, v29)) = v27 else { return Ok(None); }
;
let v30 = match s.constant(Constructor::eo_str_2eto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v28 != v30 { return Ok(None); }
if v29 != a1 { return Ok(None); }
let v31 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, v22, v31, a0, a1)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a1 { return Ok(None); }
let v16 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v16 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, v4, a3, a1, a0)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a2) { case_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-from-int-no-ctn-nondigit"
pub fn eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_169_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v12: Term, v2: Term, v5: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.construct(Constructor::eo__24eo_5fpf, &[v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match eo__24eo_5fprog_5fstr_2dfrom_2dint_2dno_2dctn_2dnondigit(s, v2, v5, v16, v18) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v19))
}
pub(super) fn case_528_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5ffrom_5fint_5fno_5fctn_5fnondigit) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v8 else { return Ok(None); }
;
let v9 = fields[0];
let v10 = fields[1];
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_169_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v12, v2, v5, v16)
}
#[inline(always)]
pub(super) fn try_528_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5ffrom_5fint_5fno_5fctn_5fnondigit) { case_528_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s: &mut Store, v4: Term, v16: Term, a0: Term, a2: Term, a3: Term, a1: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v18, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v17, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v25, v26) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v27))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s, v4, v16, a0, a2, a3, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-substr-ctn-contra"
pub fn eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_170_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fprog_5fstr_2dsubstr_2dctn_2dcontra(s, v2, v5, v8, v11, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_529_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fctn_5fcontra) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
more_170_eo__24eo_5fcmd_5fstep_5fproven(s, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_529_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fctn_5fcontra) { case_529_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v0, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-substr-ctn"
pub fn eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_530_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fctn) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dsubstr_2dctn(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_530_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fctn) { case_530_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, v42: Term, v43: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v42, v43) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v44))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v36, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v35, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v34, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, v42, v43)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, v4: Term, v16: Term, a5: Term, a2: Term, a3: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a2 { return Ok(None); }
if v28 != a3 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, v21, a0, a1, a2, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a3 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, v4, v16, a5, a2, a3, a0, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-dual-ctn"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_171_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_531_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fdual_5fctn) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_171_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_531_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fdual_5fctn) { case_531_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, v42: Term, v43: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v42, v43) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v44))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v34, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, v42, v43)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, v4: Term, v16: Term, a5: Term, a0: Term, a3: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a0 { return Ok(None); }
if v28 != a3 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, v21, a0, a1, a2, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, v4, v16, a5, a0, a3, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-dual-ctn-false"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_172_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2dreplace_2ddual_2dctn_2dfalse(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_532_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fdual_5fctn_5ffalse) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_172_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_532_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fdual_5fctn_5ffalse) { case_532_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s: &mut Store, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v0, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a1) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s, v8, v11)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-self-ctn-simp"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s, a0, a1);
s.leave();
result
}
pub(super) fn case_533_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5fself_5fctn_5fsimp) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dreplace_2dself_2dctn_2dsimp(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_533_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5fself_5fctn_5fsimp) { case_533_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, v26: Term, a0: Term, a1: Term, v24: Term, v22: Term) -> CheckResult<Option<Term>> {
let v27 = match s.apply(v26, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v24, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v22, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, a0: Term, a2: Term, a1: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v16, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, v26, a0, a1, v24, v22)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, a0, a2, a1, v14)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-replace-emp-ctn-src"
pub fn eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_173_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dreplace_2demp_2dctn_2dsrc(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_534_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5freplace_5femp_5fctn_5fsrc) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_173_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_534_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5freplace_5femp_5fctn_5fsrc) { case_534_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, v29: Term, a1: Term, v26: Term, v2: Term) -> CheckResult<Option<Term>> {
let v30 = match s.apply(v29, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v26, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24seq_5fempty(s, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v31, v34) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v35))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, v18: Term, v15: Term, a0: Term, v8: Term, a1: Term, v2: Term) -> CheckResult<Option<Term>> {
let v20 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v20 { return Ok(None); }
let v21 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v22, v23)) = v21 else { return Ok(None); }
;
let v24 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v22 != v24 { return Ok(None); }
if v23 != a0 { return Ok(None); }
let v25 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v25 { return Ok(None); }
let v26 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a1) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, v29, a1, v26, v2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
let v13 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v14, v15)) = v13 else { return Ok(None); }
;
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, v18, v15, a0, v8, a1, v2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-substr-char-start-eq-len"
pub fn eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_174_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dsubstr_2dchar_2dstart_2deq_2dlen(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_535_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_174_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_535_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) { case_535_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_66_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_528_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_529_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_530_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_531_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_532_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_533_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_534_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_535_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, v51: Term, v54: Term, v50: Term, v45: Term, v44: Term, v39: Term) -> CheckResult<Option<Term>> {
let v55 = match s.apply(v51, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v55, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v50, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v45, v58) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v59, v60) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v44, v61) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v39, v62) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v63))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, v42: Term, a3: Term, v40: Term, a0: Term, a1: Term, a2: Term, v39: Term) -> CheckResult<Option<Term>> {
let v43 = match s.apply(v42, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v40, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v47, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v46, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.apply(v52, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, a3) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, v51, v54, v50, v45, v44, v39)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v31 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v33, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v32, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v31, v38) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, v42, a3, v40, a0, a1, a2, v39)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, v15: Term, a1: Term, a3: Term, a0: Term, a2: Term) -> CheckResult<Option<Term>> {
let v16 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.unapply(v17) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v20 != v22 { return Ok(None); }
let v23 = match s.unapply(v21) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v24, v25)) = v23 else { return Ok(None); }
;
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v27 != v29 { return Ok(None); }
if v28 != a1 { return Ok(None); }
if v25 != a3 { return Ok(None); }
let v30 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v30 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, a0, a1, a2, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a3 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, v15, a1, a3, a0, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-contains-repl-char"
pub fn eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_175_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dchar(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_536_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fchar) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_175_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_536_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fchar) { case_536_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v15, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v22, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v26))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v13 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s, a0, a1, a2, v14)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-contains-repl-self-tgt-char"
pub fn eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_176_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dchar(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_537_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fchar) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_176_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_537_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fchar) { case_537_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, v28: Term, a2: Term, v22: Term, a0: Term) -> CheckResult<Option<Term>> {
let v29 = match s.apply(v28, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v22, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v30, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v34))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, v18: Term, a2: Term, v11: Term, v4: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v18 != a2 { return Ok(None); }
let v20 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v20 { return Ok(None); }
let v21 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v21 { return Ok(None); }
let v22 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v23, v27) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, v28, a2, v22, a0)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, v18, a2, v11, v4, a0, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-contains-repl-self-tgt-leq-one"
pub fn eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_177_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself_2dtgt_2dleq_2done(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_538_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fleq_5fone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_177_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_538_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself_5ftgt_5fleq_5fone) { case_538_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s: &mut Store, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v1, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v0, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a1) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s, v8, v11)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-contains-repl-self"
pub fn eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s, a0, a1);
s.leave();
result
}
pub(super) fn case_539_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dself(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_539_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5fself) { case_539_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s: &mut Store, v11: Term, a1: Term, v9: Term, a0: Term, a2: Term, v8: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v11, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v14, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v13, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v8, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v1, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v0, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s, v11, a1, v9, a0, a2, v8)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-contains-repl-tgt"
pub fn eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_540_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5ftgt) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2dcontains_2drepl_2dtgt(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_540_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5frepl_5ftgt) { case_540_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, v25: Term, v29: Term, a0: Term) -> CheckResult<Option<Term>> {
let v30 = match s.apply(v25, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v30, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v31))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, v18: Term, a1: Term, v11: Term, a0: Term, v4: Term) -> CheckResult<Option<Term>> {
if v18 != a1 { return Ok(None); }
let v20 = match s.unapply(v11) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v21, v22)) = v20 else { return Ok(None); }
;
let v23 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v23 { return Ok(None); }
if v22 != a0 { return Ok(None); }
let v24 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v24 { return Ok(None); }
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, v25, v29, a0)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.unapply(v14) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v17, v18)) = v16 else { return Ok(None); }
;
let v19 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v17 != v19 { return Ok(None); }
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, v18, a1, v11, a0, v4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a2) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-len-id"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_541_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5flen_5fid) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v8 else { return Ok(None); }
;
let v9 = fields[0];
let v10 = fields[1];
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.construct(Constructor::eo__24eo_5fpf, &[v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlen_2did(s, v2, v5, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
#[inline(always)]
pub(super) fn try_541_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5flen_5fid) { case_541_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, v27: Term, a0: Term, a3: Term, a2: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.apply(v27, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v26, v30) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v31))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, v4: Term, v16: Term, a0: Term, a3: Term, a2: Term, a1: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v20, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, v27, a0, a3, a2, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
if v11 != a3 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, v4, v16, a0, a3, a2, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-src-tgt-no-ctn"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_178_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dtgt_2dno_2dctn(s, v2, v5, v8, v11, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_542_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5ftgt_5fno_5fctn) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
more_178_eo__24eo_5fcmd_5fstep_5fproven(s, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_542_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5ftgt_5fno_5fctn) { case_542_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v3, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-tgt-self"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s, a0, a1);
s.leave();
result
}
pub(super) fn case_543_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dself(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_543_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fself) { case_543_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_67_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_536_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_537_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_538_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_539_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_540_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_541_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_542_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_543_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s: &mut Store, v4: Term, v16: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v20, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v27))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s, v4, v16, a0, a1, a2, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-tgt-no-ctn"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_179_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dtgt_2dno_2dctn(s, v2, v5, v8, v11, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_544_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fno_5fctn) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
more_179_eo__24eo_5fcmd_5fstep_5fproven(s, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_544_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5ftgt_5fno_5fctn) { case_544_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s: &mut Store, v11: Term, a1: Term, a2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v11, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v12, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v9, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s, v11, a1, a2, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-src-self"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_545_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dself(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_545_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5fself) { case_545_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, v27: Term, a0: Term, a1: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.apply(v27, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v26, v30) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v31))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, v4: Term, v16: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v19, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, v27, a0, a1, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a1 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, v4, v16, a0, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-src-inv-no-ctn1"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_180_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn1(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_546_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn1) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_180_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_546_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn1) { case_546_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, v27: Term, a0: Term, a1: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.apply(v27, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v26, v30) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v31))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, v4: Term, v16: Term, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v19, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, v27, a0, a1, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a1 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, v4, v16, a0, a1, a2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-src-inv-no-ctn2"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_181_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn2(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_547_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_181_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_547_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn2) { case_547_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, a0: Term, a1: Term, a4: Term, v43: Term) -> CheckResult<Option<Term>> {
let v44 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v44, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v46, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v43, v47) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v48))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v34, v42) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, a0, a1, a4, v43)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, v4: Term, v16: Term, a6: Term, a0: Term, a3: Term, a1: Term, a2: Term, a4: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a0 { return Ok(None); }
if v28 != a3 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, v21, a0, a1, a2, a3, a4)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, v4, v16, a6, a0, a3, a1, a2, a4)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a5) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-src-inv-no-ctn3"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
result
}
pub(super) fn more_182_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v22: Term, v23: Term, a0: Term, v18: Term, v21: Term, v2: Term, v5: Term, v8: Term, v11: Term, v14: Term) -> CheckResult<Option<Term>> {
if v22 != v23 { return Ok(None); }
let v24 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.construct(Constructor::eo__24eo_5fpf, &[v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.construct(Constructor::eo__24eo_5fpf, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dsrc_2dinv_2dno_2dctn3(s, v2, v5, v8, v11, v14, v25, v27) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_548_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn3) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v13 else { return Ok(None); }
;
let v14 = fields[0];
let v15 = fields[1];
let v16 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v19) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v20 else { return Ok(None); }
;
let v21 = fields[0];
let v22 = fields[1];
let v23 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
more_182_eo__24eo_5fcmd_5fstep_5fproven(s, v22, v23, a0, v18, v21, v2, v5, v8, v11, v14)
}
#[inline(always)]
pub(super) fn try_548_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fsrc_5finv_5fno_5fctn3) { case_548_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-dual-self"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s, a0, a1);
s.leave();
result
}
pub(super) fn case_549_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dself(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_549_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fself) { case_549_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, a0: Term, a1: Term, v27: Term, a3: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v27, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v26, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v34))
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, v4: Term, v16: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v19, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, a0, a1, v27, a3, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a0 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, v4, v16, a0, a1, a2, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-dual-ite1"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_183_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite1(s, v2, v5, v8, v11, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_550_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite1) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
more_183_eo__24eo_5fcmd_5fstep_5fproven(s, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_550_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite1) { case_550_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, a0: Term, a1: Term, a3: Term, v43: Term) -> CheckResult<Option<Term>> {
let v44 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v46, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v44, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v49, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v43, v50) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v51))
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, v21: Term, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v33 { return Ok(None); }
let v34 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v34, v42) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, a0, a1, a3, v43)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, v4: Term, v16: Term, a5: Term, a2: Term, a1: Term, a0: Term, a3: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
if v31 != a2 { return Ok(None); }
if v28 != a1 { return Ok(None); }
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, v21, a0, a1, a2, a3)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a1 { return Ok(None); }
if v11 != a2 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, v4, v16, a5, a2, a1, a0, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a4) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-dual-ite2"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, a0, a1, a2, a3, a4, a5);
s.leave();
result
}
pub(super) fn more_184_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, v15: Term, v18: Term, v2: Term, v5: Term, v8: Term, v11: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.construct(Constructor::eo__24eo_5fpf, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo__24eo_5fpf, &[v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2ddual_2dite2(s, v2, v5, v8, v11, v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_551_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = fields[1];
let v20 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v20 { return Ok(None); }
more_184_eo__24eo_5fcmd_5fstep_5fproven(s, a0, v15, v18, v2, v5, v8, v11)
}
#[inline(always)]
pub(super) fn try_551_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5fdual_5fite2) { case_551_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_68_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_544_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_545_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_546_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_547_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_548_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_549_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_550_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_551_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_3_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, v57: Term, a0: Term, a1: Term, v51: Term) -> CheckResult<Option<Term>> {
let v58 = match s.apply(v57, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v58, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v51, v59) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v60))
}
pub(super) fn more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, v45: Term, a2: Term, a0: Term, v43: Term, a1: Term, v42: Term) -> CheckResult<Option<Term>> {
let v46 = match s.apply(v45, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v46, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v43, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v49, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v42, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v54, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v55, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v52, v56) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, v57, a0, a1, v51)
}
pub(super) fn more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, v34: Term, v36: Term, v35: Term, a2: Term, v28: Term, a1: Term, v21: Term, a0: Term) -> CheckResult<Option<Term>> {
if v34 != v36 { return Ok(None); }
if v35 != a2 { return Ok(None); }
let v37 = match s.unapply(v28) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v38, v39)) = v37 else { return Ok(None); }
;
let v40 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v38 != v40 { return Ok(None); }
if v39 != a1 { return Ok(None); }
let v41 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v21 != v41 { return Ok(None); }
let v42 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v44, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, v45, a2, a0, v43, a1, v42)
}
pub(super) fn more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, v4: Term, v16: Term, a4: Term, a2: Term, a1: Term, a0: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.destruct(Constructor::eo__24eo_5fpf, a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v17 else { return Ok(None); }
;
let v18 = fields[0];
let v19 = match s.unapply(v18) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v20, v21)) = v19 else { return Ok(None); }
;
let v22 = match s.unapply(v20) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v23, v24)) = v22 else { return Ok(None); }
;
let v25 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v23 != v25 { return Ok(None); }
let v26 = match s.unapply(v24) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v27, v28)) = v26 else { return Ok(None); }
;
let v29 = match s.unapply(v27) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v30, v31)) = v29 else { return Ok(None); }
;
let v32 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v30 != v32 { return Ok(None); }
let v33 = match s.unapply(v31) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v34, v35)) = v33 else { return Ok(None); }
;
let v36 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, v34, v36, v35, a2, v28, a1, v21, a0)
}
pub(super) fn case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
if v11 != a1 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, v4, v16, a4, a2, a1, a0)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_str-repl-repl-lookahead-id-simp"
pub fn eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn more_185_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v18: Term, a0: Term, v15: Term, v2: Term, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v19 = match s.construct(Constructor::eo__24eo_5fpf, &[v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.construct(Constructor::eo__24eo_5fpf, &[v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5fprog_5fstr_2drepl_2drepl_2dlookahead_2did_2dsimp(s, v2, v5, v8, v19, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_552_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5flookahead_5fid_5fsimp) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.destruct(Constructor::eo__24emb_5findl_2econs, v13) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v14 else { return Ok(None); }
;
let v15 = fields[0];
let v16 = fields[1];
let v17 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v16 != v17 { return Ok(None); }
let v18 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
more_185_eo__24eo_5fcmd_5fstep_5fproven(s, v18, a0, v15, v2, v5, v8)
}
#[inline(always)]
pub(super) fn try_552_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2estr_5frepl_5frepl_5flookahead_5fid_5fsimp) { case_552_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_186_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v5: Term, v8: Term) -> CheckResult<Option<Term>> {
let v9 = match s.apply(v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_553_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fall_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v2 { return Ok(None); }
let v3 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v6, v7) { Ok(v) => v, Err(e) => return Err(e) };
more_186_eo__24eo_5fcmd_5fstep_5fproven(s, v5, v8)
}
#[inline(always)]
pub(super) fn try_553_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fall_5felim) { case_553_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dopt_2delim(s: &mut Store, v10: Term, v11: Term, v8: Term, v3: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v8, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v3, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dopt_2delim(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2eopt) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v4, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dopt_2delim(s, v10, v11, v8, v3)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dopt_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dopt_2delim(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-opt-elim"
pub fn eo__24eo_5fprog_5fre_2dopt_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dopt_2delim(s, a0);
s.leave();
result
}
pub(super) fn case_554_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fopt_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fre_2dopt_2delim(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_554_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fopt_5felim) { case_554_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2ddiff_2delim(s: &mut Store, v10: Term, v11: Term, v6: Term, v4: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v6, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v4, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2ddiff_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2ediff) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v0, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_re_2ecomp) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v7, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2ddiff_2delim(s, v10, v11, v6, v4)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2ddiff_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2ddiff_2delim(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-diff-elim"
pub fn eo__24eo_5fprog_5fre_2ddiff_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2ddiff_2delim(s, a0, a1);
s.leave();
result
}
pub(super) fn case_555_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fdiff_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fre_2ddiff_2delim(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_555_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fdiff_5felim) { case_555_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dplus_2delim(s: &mut Store, v10: Term, v11: Term, v9: Term, v5: Term, v3: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v5, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v3, v14) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dplus_2delim(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2e_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v6, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dplus_2delim(s, v10, v11, v9, v5, v3)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dplus_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dplus_2delim(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-plus-elim"
pub fn eo__24eo_5fprog_5fre_2dplus_2delim(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dplus_2delim(s, a0);
s.leave();
result
}
pub(super) fn case_556_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fplus_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v5 { return Ok(None); }
let v6 = match eo__24eo_5fprog_5fre_2dplus_2delim(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_556_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fplus_5felim) { case_556_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2drepeat_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.construct(Constructor::eo_re_2e_5e, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.construct(Constructor::eo_re_2eloop, &[a0, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v3, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn body_eo__24eo_5fprog_5fre_2drepeat_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2drepeat_2delim(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-repeat-elim"
pub fn eo__24eo_5fprog_5fre_2drepeat_2delim(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2drepeat_2delim(s, a0, a1);
s.leave();
result
}
pub(super) fn case_557_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5frepeat_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fre_2drepeat_2delim(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_557_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5frepeat_5felim) { case_557_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s: &mut Store, a1: Term, a2: Term, a0: Term, v11: Term) -> CheckResult<Option<Term>> {
let v12 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v15, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v14, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_list(EvalOp::ListConcat, &[v12, a0, v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v11, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v2, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListConcat, &[v1, a0, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v0, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s, a1, a2, a0, v11)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-concat-star-swap"
pub fn eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_558_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fswap) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fre_2dconcat_2dstar_2dswap(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_558_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fswap) { case_558_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s: &mut Store, v1: Term, a0: Term, v11: Term, v0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v12 = match s.builtin_list(EvalOp::ListConcat, &[v1, a0, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v16, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_list(EvalOp::ListConcat, &[v15, a0, v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_list(EvalOp::ListSingletonElim, &[v14, v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v13, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v2, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v6, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v5, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s, v1, a0, v11, v0, a1, a2)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-concat-star-repeat"
pub fn eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_559_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5frepeat) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match eo__24eo_5fprog_5fre_2dconcat_2dstar_2drepeat(s, v2, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_559_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5frepeat) { case_559_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_69_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_552_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_553_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_554_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_555_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_556_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_557_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_558_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_559_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_2_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, v31: Term, v39: Term, v30: Term) -> CheckResult<Option<Term>> {
let v40 = match s.builtin_list(EvalOp::ListSingletonElim, &[v31, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v30, v40) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v41))
}
pub(super) fn more_1_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, v24: Term, v27: Term, v19: Term, a0: Term, v18: Term, a2: Term) -> CheckResult<Option<Term>> {
let v28 = match s.apply(v24, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_list(EvalOp::ListConcat, &[v19, a0, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v18, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v34, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v33, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.builtin_list(EvalOp::ListConcat, &[v32, a0, v38]) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, v31, v39, v30)
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, v4: Term, a1: Term, a2: Term, a0: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v21, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v20, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, v24, v27, v19, a0, v18, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
if v11 != a1 { return Ok(None); }
more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, v4, a1, a2, a0)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-concat-star-nullable1"
pub fn eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_187_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable1(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_560_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable1) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_187_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_560_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable1) { case_560_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, v31: Term, v39: Term, v30: Term) -> CheckResult<Option<Term>> {
let v40 = match s.builtin_list(EvalOp::ListSingletonElim, &[v31, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v30, v40) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v41))
}
pub(super) fn more_1_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, v21: Term, v27: Term, v19: Term, a0: Term, v18: Term, a2: Term) -> CheckResult<Option<Term>> {
let v28 = match s.apply(v21, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_list(EvalOp::ListConcat, &[v19, a0, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v18, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v34, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v33, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.builtin_list(EvalOp::ListConcat, &[v32, a0, v38]) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, v31, v39, v30)
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, v4: Term, a1: Term, a2: Term, a0: Term) -> CheckResult<Option<Term>> {
let v17 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v17 { return Ok(None); }
let v18 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v23, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v22, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, v21, v27, v19, a0, v18, a2)
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
let v16 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v14 != v16 { return Ok(None); }
if v11 != a1 { return Ok(None); }
more_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, v4, a1, a2, a0)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-concat-star-nullable2"
pub fn eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_188_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fre_2dconcat_2dstar_2dnullable2(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_561_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable2) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_188_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_561_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fconcat_5fstar_5fnullable2) { case_561_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s: &mut Store, v19: Term, v23: Term, v17: Term, v16: Term, a3: Term, v15: Term, a0: Term, v14: Term, v13: Term) -> CheckResult<Option<Term>> {
let v24 = match s.apply(v19, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v17, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v16, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListConcat, &[v15, a0, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_list(EvalOp::ListSingletonElim, &[v14, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v13, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s: &mut Store, v1: Term, a0: Term, v11: Term, v0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v12 = match s.builtin_list(EvalOp::ListConcat, &[v1, a0, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v21, v22) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s, v19, v23, v17, v16, a3, v15, a0, v14, v13)
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v2, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v6, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v5, v10) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s, v1, a0, v11, v0, a1, a2, a3)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-concat-merge"
pub fn eo__24eo_5fprog_5fre_2dconcat_2dmerge(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dconcat_2dmerge(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_562_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fconcat_5fmerge) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v10 else { return Ok(None); }
;
let v11 = fields[0];
let v12 = fields[1];
let v13 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fprog_5fre_2dconcat_2dmerge(s, v2, v5, v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
#[inline(always)]
pub(super) fn try_562_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fconcat_5fmerge) { case_562_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dunion_2dall(s: &mut Store, v10: Term, v11: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dunion_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListConcat, &[v1, a0, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dunion_2dall(s, v10, v11, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dunion_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dunion_2dall(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-union-all"
pub fn eo__24eo_5fprog_5fre_2dunion_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dunion_2dall(s, a0, a1);
s.leave();
result
}
pub(super) fn case_563_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5funion_5fall) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fre_2dunion_2dall(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_563_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5funion_5fall) { case_563_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, v27: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.builtin_list(EvalOp::ListSingletonElim, &[v27, v30]) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v26, v31) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v32))
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, v4: Term, v16: Term, a2: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v18, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v21, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, a0, a1, v27, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, v4, v16, a2, a0, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-union-const-elim"
pub fn eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_189_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fre_2dunion_2dconst_2delim(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_564_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5funion_5fconst_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_189_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_564_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5funion_5fconst_5felim) { case_564_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_1_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, a2: Term, a1: Term, v27: Term, v26: Term) -> CheckResult<Option<Term>> {
let v28 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v28, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.builtin_list(EvalOp::ListSingletonElim, &[v27, v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v26, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v34))
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, v4: Term, v16: Term, a2: Term, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if v4 != v16 { return Ok(None); }
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v18, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v21, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v17, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, a2, a1, v27, v26)
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24eo_5fpf, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.unapply(v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.unapply(v10) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v13, v14)) = v12 else { return Ok(None); }
;
let v15 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v15 { return Ok(None); }
if v14 != a2 { return Ok(None); }
if v11 != a0 { return Ok(None); }
let v16 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, v4, v16, a2, a0, a1)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24eo_5fpf, a3) { case_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-inter-const-elim"
pub fn eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_190_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v2: Term, v5: Term, v8: Term, v16: Term) -> CheckResult<Option<Term>> {
let v17 = match eo__24eo_5fprog_5fre_2dinter_2dconst_2delim(s, v2, v5, v8, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_565_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5finter_5fconst_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v10 { return Ok(None); }
let v11 = match s.destruct(Constructor::eo__24emb_5findl_2econs, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v11 else { return Ok(None); }
;
let v12 = fields[0];
let v13 = fields[1];
let v14 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v13 != v14 { return Ok(None); }
let v15 = match eo__24eo_5fstate_5fproven_5fnth(s, a0, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.construct(Constructor::eo__24eo_5fpf, &[v15]) { Ok(v) => v, Err(e) => return Err(e) };
more_190_eo__24eo_5fcmd_5fstep_5fproven(s, v2, v5, v8, v16)
}
#[inline(always)]
pub(super) fn try_565_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5finter_5fconst_5felim) { case_565_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_0_eo__24eo_5fprog_5fre_2dinter_2dall(s: &mut Store, v11: Term, a0: Term, a1: Term, v10: Term, v9: Term) -> CheckResult<Option<Term>> {
let v12 = match s.builtin_list(EvalOp::ListConcat, &[v11, a0, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_list(EvalOp::ListSingletonElim, &[v10, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v9, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5fprog_5fre_2dinter_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListConcat, &[v1, a0, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5fprog_5fre_2dinter_2dall(s, v11, a0, a1, v10, v9)
}
pub(super) fn body_eo__24eo_5fprog_5fre_2dinter_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fprog_5fre_2dinter_2dall(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_prog_re-inter-all"
pub fn eo__24eo_5fprog_5fre_2dinter_2dall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fprog_5fre_2dinter_2dall(s, a0, a1);
s.leave();
result
}
pub(super) fn case_566_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5finter_5fall) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.destruct(Constructor::eo__24emb_5fal_2econs, v3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = fields[1];
let v7 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v8 { return Ok(None); }
let v9 = match eo__24eo_5fprog_5fre_2dinter_2dall(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_566_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5finter_5fall) { case_566_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_191_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v8: Term, v7: Term) -> CheckResult<Option<Term>> {
let v9 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_567_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fstar_5fnone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v2 { return Ok(None); }
let v3 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v3, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
more_191_eo__24eo_5fcmd_5fstep_5fproven(s, v8, v7)
}
#[inline(always)]
pub(super) fn try_567_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fstar_5fnone) { case_567_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_70_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_560_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_561_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_562_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_563_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_564_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_565_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_566_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_567_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_192_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, v3: Term, v8: Term) -> CheckResult<Option<Term>> {
let v9 = match s.apply(v3, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_568_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ere_5fstar_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5findl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v2 { return Ok(None); }
let v3 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v4, v7) { Ok(v) => v, Err(e) => return Err(e) };
more_192_eo__24eo_5fcmd_5fstep_5fproven(s, v3, v8)
}
#[inline(always)]
pub(super) fn try_568_eo__24eo_5fcmd_5fstep_5fproven(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fr_2ere_5fstar_5femp) { case_568_eo__24eo_5fcmd_5fstep_5fproven(s, a0, a1, a2, a3) } else { Ok(None) }
}
