//! Generated functions, module 0 of 14.
#[allow(unused_imports)]
use super::*;
use crate::*;
pub(super) fn case_0_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, a1, a2) } else { Ok(None) }
}
// EO program "$abconv_int_to_bv_elim"
pub fn eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(0), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(0), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_mod_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v12, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24abconv_5fint_5fto_5fbv_5felim(s, v10, v13, a2, v9, v8, a0, v2)
}
pub(super) fn more_1_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, a0: Term, v2: Term, v25: Term, v23: Term) -> CheckResult<Option<Term>> {
let v26 = match eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, v2, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v23, v26) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v27))
}
pub(super) fn more_0_eo__24abconv_5fint_5fto_5fbv_5felim(s: &mut Store, v10: Term, v13: Term, a2: Term, v9: Term, v8: Term, a0: Term, v2: Term) -> CheckResult<Option<Term>> {
let v14 = match s.apply(v10, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_core(EvalOp::IntDiv, &[a2, v15]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v14, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v9, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(1u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v20, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v8, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.builtin_core(EvalOp::IntDiv, &[a2, v24]) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24abconv_5fint_5fto_5fbv_5felim(s, a0, v2, v25, v23)
}
pub(super) fn case_0_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, a1, a2) } else { Ok(None) }
}
// EO program "$abconv_ubv_to_int_elim"
pub fn eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(1), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(1), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.construct(Constructor::eo_extract, &[v5, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v9, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(1u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v12, v13) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24abconv_5fubv_5fto_5fint_5felim(s, v8, v14, a2, v7, a0, v2)
}
pub(super) fn more_0_eo__24abconv_5fubv_5fto_5fint_5felim(s: &mut Store, v8: Term, v14: Term, a2: Term, v7: Term, a0: Term, v2: Term) -> CheckResult<Option<Term>> {
let v15 = match s.apply(v8, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v16, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v7, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_core(EvalOp::Mul, &[a2, v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24abconv_5fubv_5fto_5fint_5felim(s, a0, v2, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v19, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn case_1_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40aci_5fsorted) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
if a1 != v2 { return Ok(None); }
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_1_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40aci_5fsorted) { case_1_eo__24aci_5fnorm_5feq(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_@@TypedList.cons"
pub fn eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5f_40_40TypedList_2econs(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40TypedList_2econs) { case_0_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_or) { case_1_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_and) { case_2_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::ToRat, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match Rational::from_integers(&Integer::from(0u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v2 = match s.literal(Lit::Rational(v1)) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v0, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5f_2b(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_+"
pub fn eo__24eo_5fis_5flist_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5f_2b(s, a0);
s.leave();
result
}
pub(super) fn case_3_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5f_2b(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_3_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__2b) { case_3_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::ToRat, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match Rational::from_integers(&Integer::from(1u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v2 = match s.literal(Lit::Rational(v1)) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v0, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5f_2a(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_*"
pub fn eo__24eo_5fis_5flist_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5f_2a(s, a0);
s.leave();
result
}
pub(super) fn case_4_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5f_2a(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_4_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__2a) { case_4_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_5_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_5_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_concat) { case_5_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::Not, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::ToInt, &[v0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5fbvand(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_bvand"
pub fn eo__24eo_5fis_5flist_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fbvand(s, a0);
s.leave();
result
}
pub(super) fn case_6_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fbvand(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_6_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvand) { case_6_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::IsBin, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::And, &[v0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5fbvor(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_bvor"
pub fn eo__24eo_5fis_5flist_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fbvor(s, a0);
s.leave();
result
}
pub(super) fn case_7_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fbvor(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_7_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvor) { case_7_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_0_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::IsBin, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::And, &[v0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5fbvxor(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_bvxor"
pub fn eo__24eo_5fis_5flist_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fbvxor(s, a0);
s.leave();
result
}
pub(super) fn case_8_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fbvxor(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_8_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvxor) { case_8_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::IsBin, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::And, &[v0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5fbvadd(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_bvadd"
pub fn eo__24eo_5fis_5flist_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fbvadd(s, a0);
s.leave();
result
}
pub(super) fn case_9_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvadd) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fbvadd(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_9_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvadd) { case_9_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::Length, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::ToBin, &[v0, v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::IsEq, &[a0, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5flist_5fnil_5fbvmul(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_bvmul"
pub fn eo__24eo_5fis_5flist_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fbvmul(s, a0);
s.leave();
result
}
pub(super) fn case_10_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvmul) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fbvmul(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_10_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvmul) { case_10_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_11_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_11_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40from_5fbools) { case_11_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_seq_2eempty, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_seq_2eempty, a0) { case_0_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::Eq, &[a0, v0]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil_str.++"
pub fn eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s, a0);
s.leave();
result
}
pub(super) fn case_12_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fis_5flist_5fnil_5fstr_2e_2b_2b(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_12_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_str_2e_2b_2b) { case_12_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_13_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v5 { return Ok(None); }
let v6 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_13_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2e_2b_2b) { case_13_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_14_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_14_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2einter) { case_14_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_15_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_15_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eunion) { case_15_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_10_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_11_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_12_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_13_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_14_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_15_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_16_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_16_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Tuple) { case_16_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_17_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_17_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_tuple) { case_17_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_18_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40poly) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__40_40poly_2ezero) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_18_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40poly) { case_18_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_19_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_19_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList_5fcons) { case_19_eo__24eo_5fis_5flist_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_20_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn cases_0_2_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_16_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_17_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_18_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_19_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_20_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_2_eo__24eo_5fis_5flist_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_list_nil"
pub fn eo__24eo_5fis_5flist_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(93), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fis_5flist_5fnil(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(93), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fnil_5f_40_40TypedList_2econs(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_@@TypedList.cons"
pub fn eo__24eo_5fnil_5f_40_40TypedList_2econs(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5f_40_40TypedList_2econs(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5f_40_40TypedList_2econs(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40TypedList_2econs) { case_0_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_or) { case_1_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_and) { case_2_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24arith_5fmk_5fzero(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match Rational::from_integers(&Integer::from(0u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v2 = match s.literal(Lit::Rational(v1)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_1_eo__24arith_5fmk_5fzero(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5fmk_5fzero(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5fmk_5fzero(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_mk_zero"
pub fn eo__24arith_5fmk_5fzero(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5fmk_5fzero(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24arith_5fmk_5fzero(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fnil_5f_2b(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_+"
pub fn eo__24eo_5fnil_5f_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5f_2b(s, a0);
s.leave();
result
}
pub(super) fn case_3_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5f_2b(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_3_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__2b) { case_3_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24arith_5fmk_5fone(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match Rational::from_integers(&Integer::from(1u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v2 = match s.literal(Lit::Rational(v1)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_1_eo__24arith_5fmk_5fone(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5fmk_5fone(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5fmk_5fone(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_mk_one"
pub fn eo__24arith_5fmk_5fone(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5fmk_5fone(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24arith_5fmk_5fone(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fnil_5f_2a(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_*"
pub fn eo__24eo_5fnil_5f_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5f_2a(s, a0);
s.leave();
result
}
pub(super) fn case_4_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5f_2a(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_4_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__2a) { case_4_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_5_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_5_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_concat) { case_5_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::ToBin, &[v2, v4]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Not, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5fnil_5fbvand(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fbvand(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_bvand"
pub fn eo__24eo_5fnil_5fbvand(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fbvand(s, a0);
s.leave();
result
}
pub(super) fn case_6_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fbvand(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_6_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvand) { case_6_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::ToBin, &[v2, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5fnil_5fbvor(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fbvor(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_bvor"
pub fn eo__24eo_5fnil_5fbvor(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fbvor(s, a0);
s.leave();
result
}
pub(super) fn case_7_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fbvor(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_7_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvor) { case_7_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_0_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24eo_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::ToBin, &[v2, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5fnil_5fbvxor(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fbvxor(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_bvxor"
pub fn eo__24eo_5fnil_5fbvxor(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fbvxor(s, a0);
s.leave();
result
}
pub(super) fn case_8_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fbvxor(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_8_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvxor) { case_8_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::ToBin, &[v2, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5fnil_5fbvadd(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fbvadd(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_bvadd"
pub fn eo__24eo_5fnil_5fbvadd(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fbvadd(s, a0);
s.leave();
result
}
pub(super) fn case_9_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvadd) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fbvadd(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_9_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvadd) { case_9_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::ToBin, &[v2, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5fnil_5fbvmul(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fbvmul(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_bvmul"
pub fn eo__24eo_5fnil_5fbvmul(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fbvmul(s, a0);
s.leave();
result
}
pub(super) fn case_10_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_bvmul) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fbvmul(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_10_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_bvmul) { case_10_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_11_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_11_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40from_5fbools) { case_11_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24seq_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24seq_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24seq_5fempty(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24seq_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.construct(Constructor::eo_seq_2eempty, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24seq_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24seq_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24seq_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$seq_empty"
pub fn eo__24seq_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24seq_5fempty(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24seq_5fempty(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fnil_5fstr_2e_2b_2b(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fnil_5fstr_2e_2b_2b(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil_str.++"
pub fn eo__24eo_5fnil_5fstr_2e_2b_2b(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil_5fstr_2e_2b_2b(s, a0);
s.leave();
result
}
pub(super) fn case_12_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fnil_5fstr_2e_2b_2b(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_12_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_str_2e_2b_2b) { case_12_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_13_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_13_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2e_2b_2b) { case_13_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_14_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_14_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2einter) { case_14_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_15_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_15_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eunion) { case_15_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_10_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_11_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_12_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_13_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_14_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_15_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_16_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_16_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Tuple) { case_16_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_17_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_17_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_tuple) { case_17_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_18_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40poly) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__40_40poly_2ezero) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_18_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40poly) { case_18_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_19_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_19_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList_5fcons) { case_19_eo__24eo_5fnil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_2_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_16_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_17_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_18_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_19_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_2_eo__24eo_5fnil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_nil"
pub fn eo__24eo_5fnil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fnil(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fBoolean, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fBoolean, a0) { case_0_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5flit_5ftype_5fNumeral(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5flit_5ftype_5fNumeral(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5flit_5ftype_5fNumeral(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_lit_type_Numeral"
pub fn eo__24eo_5flit_5ftype_5fNumeral(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5flit_5ftype_5fNumeral(s, a0);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fNumeral, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.construct(Constructor::eo__24emb_5fNumeral, &[v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5flit_5ftype_5fNumeral(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fNumeral, a0) { case_1_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5flit_5ftype_5fRational(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5flit_5ftype_5fRational(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5flit_5ftype_5fRational(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_lit_type_Rational"
pub fn eo__24eo_5flit_5ftype_5fRational(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5flit_5ftype_5fRational(s, a0);
s.leave();
result
}
pub(super) fn case_2_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fRational, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.construct(Constructor::eo__24emb_5fRational, &[v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5flit_5ftype_5fRational(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fRational, a0) { case_2_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5flit_5ftype_5fString(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v0, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5flit_5ftype_5fString(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5flit_5ftype_5fString(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_lit_type_String"
pub fn eo__24eo_5flit_5ftype_5fString(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5flit_5ftype_5fString(s, a0);
s.leave();
result
}
pub(super) fn case_3_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fString, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.construct(Constructor::eo__24emb_5fString, &[v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5flit_5ftype_5fString(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_3_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fString, a0) { case_3_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5flit_5ftype_5fBinary(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::Length, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v0, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5flit_5ftype_5fBinary(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5flit_5ftype_5fBinary(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_lit_type_Binary"
pub fn eo__24eo_5flit_5ftype_5fBinary(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5flit_5ftype_5fBinary(s, a0);
s.leave();
result
}
pub(super) fn case_4_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fBinary, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.construct(Constructor::eo__24emb_5fBinary, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5flit_5ftype_5fBinary(s, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_4_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fBinary, a0) { case_4_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_5_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fString, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_5_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_5_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_6_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDatatypeType, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_6_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDatatypeType, a0) { case_6_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fedd_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fedt_2enull) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fedd_2enil) { case_1_eo__24eo_5fdd_5flookup(s, a0, a1) } else { Ok(None) }
}
// EO program "$eo_dd_lookup"
pub fn eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(75), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fdd_5flookup(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(75), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fedd_2econs, a1) { case_0_eo__24eo_5fdd_5flookup(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5fdd_5flookup(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5fdd_5flookup(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5fdd_5flookup(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedd_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match s.native_op(NativeOp::Streq, &[a0, v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match if_0_eo__24eo_5fdd_5flookup(s, v4, v2, a0, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn if_0_eo__24eo_5fdd_5flookup(s: &mut Store, condition: Term, v2: Term, a0: Term, v3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, true) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
Ok(v2)
}
Some(false) => {
let v5 = match eo__24eo_5fdd_5flookup(s, a0, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v5)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_2_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fedtc_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fedtc_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fedtc_2eunit) { case_2_eo__24eo_5fdtc_5fresolve(s, a0, a1) } else { Ok(None) }
}
// EO program "$eo_dtc_resolve"
pub fn eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(84), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fdtc_5fresolve(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(84), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fedtc_2econs, a0) { case_0_eo__24eo_5fdtc_5fresolve(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fedtc_2econs, a0) { case_1_eo__24eo_5fdtc_5fresolve(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5fdtc_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5fdtc_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24eo_5fdtc_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fDatatypeTypeRef, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match s.construct(Constructor::eo__24emb_5fDatatypeType, &[v4, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5fdtc_5fresolve(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.construct(Constructor::eo__24emb_5fedtc_2econs, &[v5, v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_1_eo__24eo_5fdtc_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5fdtc_5fresolve(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.construct(Constructor::eo__24emb_5fedtc_2econs, &[v1, v3]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn case_1_eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fedt_2enull) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fedt_2enull) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fedt_2enull) { case_1_eo__24eo_5fdt_5fresolve(s, a0, a1) } else { Ok(None) }
}
// EO program "$eo_dt_resolve"
pub fn eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(81), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fdt_5fresolve(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(81), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a0) { case_0_eo__24eo_5fdt_5fresolve(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5fdt_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5fdt_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5fdt_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5fdtc_5fresolve(s, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5fdt_5fresolve(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.construct(Constructor::eo__24emb_5fedt_2esum, &[v3, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_0_eo__24eo_5fdd_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5fdd_5flookup(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24eo_5fdt_5fresolve(s, v0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5fdd_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5fdd_5fresolve(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_dd_resolve"
pub fn eo__24eo_5fdd_5fresolve(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdd_5fresolve(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24emb_5fedtc_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.native_pattern_nat_zero(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
Ok(Some(Next::Done(a0)))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a1) { case_0_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.native_pattern_succ(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
Ok(Some(Next::Again([a0, v2, v4])))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a1) { case_2_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) } else { Ok(None) }
}
// EO program "$eo_typeof_dt_cons_rec"
pub fn eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(844), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(844), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a1) { case_1_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_1_eo__24eo_5ftypeof_5fdt_5fcons_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match s.native_pattern_nat_zero(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = match s.construct(Constructor::eo__24emb_5fedt_2esum, &[v5, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.native_nat_zero() { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, a0, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.construct(Constructor::eo__24emb_5fDtcAppType, &[v4, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v10)))
}
pub(super) fn case_7_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDtCons, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match s.construct(Constructor::eo__24emb_5fDatatypeType, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5fdd_5fresolve(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof_5fdt_5fcons_5frec(s, v4, v5, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_7_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDtCons, a0) { case_7_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn cases_0_0_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match s.native_pattern_nat_zero(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = match s.native_pattern_nat_zero(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
Ok(Some(Next::Done(v4)))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a0) { case_0_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match s.native_pattern_nat_zero(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = match s.native_pattern_succ(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = match s.construct(Constructor::eo__24emb_5fedt_2esum, &[v5, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_nat_zero() { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v9, v10, v8])))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a0) { case_1_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.native_pattern_succ(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
Ok(Some(Next::Again([v2, v4, a2])))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a0) { case_2_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn step_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
}
Err(e) => return Err(e),
}
}
}
// EO program "$eo_typeof_dt_sel_return"
pub fn eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(845), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(845), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_8_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDtSel, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = fields[3];
let v5 = match eo__24eo_5fdd_5fresolve(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof_5fdt_5fsel_5freturn(s, v5, v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.construct(Constructor::eo__24emb_5fDatatypeType, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.construct(Constructor::eo__24emb_5fFunType, &[]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_8_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDtSel, a0) { case_8_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_9_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fUSort, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_9_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fUSort, a0) { case_9_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_10_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fUConst, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_10_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fUConst, a0) { case_10_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_11_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_11_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_11_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_13_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_13_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_13_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_14_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_14_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList) { case_14_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_15_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_15_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList_5fnil) { case_15_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5ffun_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5ffun_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5ffun_5ftype(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5ffun_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5ffun_5ftype(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_fun_type"
pub fn eo__24eo_5ftypeof_5ffun_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5ffun_5ftype(s, a0, a1);
s.leave();
result
}
pub(super) fn case_16_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.construct(Constructor::eo__24emb_5fFunType, &[]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_16_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__24eo_5fList_5fcons) { case_16_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_17_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_17_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_17_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_18_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_18_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_18_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fBitVec(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fBitVec(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fBitVec(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fBitVec(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fBitVec(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_BitVec"
pub fn eo__24eo_5ftypeof_5fBitVec(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fBitVec(s, a0);
s.leave();
result
}
pub(super) fn case_20_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_20_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Char) { case_20_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fSeq(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fSeq(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5fSeq(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fSeq(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fSeq(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_Seq"
pub fn eo__24eo_5ftypeof_5fSeq(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fSeq(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40Pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40_40Pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5f_40_40Pair(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40Pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40_40Pair(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@Pair"
pub fn eo__24eo_5ftypeof_5f_40_40Pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40Pair(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40Pair) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_40_40pair(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@pair"
pub fn eo__24eo_5ftypeof_5f_40_40pair(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40pair(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__40_40TypedList) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@TypedList.nil"
pub fn eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
if v2 != a0 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__40_40TypedList) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList) { case_0_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@TypedList.cons"
pub fn eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
if a2 != a1 { return Ok(None); }
Ok(Some(a1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24eo_5ftypeof_5fite(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_ite"
pub fn eo__24eo_5ftypeof_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fite(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fnot(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fnot(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24eo_5ftypeof_5fnot(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fnot(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fnot(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_not"
pub fn eo__24eo_5ftypeof_5fnot(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fnot(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5for(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5for(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24eo_5ftypeof_5for(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5for(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5for(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_or"
pub fn eo__24eo_5ftypeof_5for(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5for(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_3d(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_3d(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_3d(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_="
pub fn eo__24eo_5ftypeof_5f_3d(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_3d(s, a0, a1);
s.leave();
result
}
pub(super) fn case_1_eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
Ok(Some(a1))
}
#[inline(always)]
pub(super) fn try_1_eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList_5fnil) { case_1_eo__24get_5flambda_5ftype(s, a0, a1) } else { Ok(None) }
}
// EO program "$get_lambda_type"
pub fn eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(919), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24get_5flambda_5ftype(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(919), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__24eo_5fList_5fcons) { case_0_eo__24get_5flambda_5ftype(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24get_5flambda_5ftype(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24get_5flambda_5ftype(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24get_5flambda_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.destruct(Constructor::eo__24emb_5fVar, v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v7 else { return Ok(None); }
;
let v8 = fields[0];
let v9 = fields[1];
let v10 = match eo__24get_5flambda_5ftype(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.construct(Constructor::eo__24emb_5fFunType, &[]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v12, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5flambda(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24get_5flambda_5ftype(s, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5flambda(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList) { case_0_eo__24eo_5ftypeof_5flambda(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5flambda(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5flambda(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_lambda"
pub fn eo__24eo_5ftypeof_5flambda(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5flambda(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fdistinct(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fdistinct(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList) { case_0_eo__24eo_5ftypeof_5fdistinct(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fdistinct(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fdistinct(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_distinct"
pub fn eo__24eo_5ftypeof_5fdistinct(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fdistinct(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40purify(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
Ok(Some(a0))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40purify(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_40purify(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@purify"
pub fn eo__24eo_5ftypeof_5f_40purify(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40purify(s, a0);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5f_2b(s: &mut Store, v0: Term, v1: Term, a0: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a0)
}
pub(super) fn case_0_eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24is_5farith_5ftype(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_1_eo__24is_5farith_5ftype(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$is_arith_type"
pub fn eo__24is_5farith_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24is_5farith_5ftype(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
let v0 = match eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match requires_0_eo__24eo_5ftypeof_5f_2b(s, v0, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_2b(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_+"
pub fn eo__24eo_5ftypeof_5f_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_2b(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5f_3c(s: &mut Store, v0: Term, v1: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v2 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
let v0 = match eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match requires_0_eo__24eo_5ftypeof_5f_3c(s, v0, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_3c(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_<"
pub fn eo__24eo_5ftypeof_5f_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_3c(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fto_5freal(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fto_5freal(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fto_5freal(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fto_5freal(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fto_5freal(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_to_real"
pub fn eo__24eo_5ftypeof_5fto_5freal(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fto_5freal(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fto_5fint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fto_5fint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_0_eo__24eo_5ftypeof_5fto_5fint(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fto_5fint(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fto_5fint(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_to_int"
pub fn eo__24eo_5ftypeof_5fto_5fint(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fto_5fint(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fis_5fint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fis_5fint(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_0_eo__24eo_5ftypeof_5fis_5fint(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fis_5fint(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fis_5fint(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_is_int"
pub fn eo__24eo_5ftypeof_5fis_5fint(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fis_5fint(s, a0);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fabs(s: &mut Store, v0: Term, v1: Term, a0: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a0)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fabs(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match requires_0_eo__24eo_5ftypeof_5fabs(s, v0, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5ftypeof_5fabs(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fabs(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_abs"
pub fn eo__24eo_5ftypeof_5fabs(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fabs(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fdiv(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fdiv(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fdiv(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fdiv(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fdiv(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_div"
pub fn eo__24eo_5ftypeof_5fdiv(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fdiv(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fdivisible(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fdivisible(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fdivisible(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fdivisible(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fdivisible(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_divisible"
pub fn eo__24eo_5ftypeof_5fdivisible(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fdivisible(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fint_2epow2(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fint_2epow2(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fint_2epow2(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fint_2epow2(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fint_2epow2(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_int.pow2"
pub fn eo__24eo_5ftypeof_5fint_2epow2(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fint_2epow2(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fint_2eispow2(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fint_2eispow2(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fint_2eispow2(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fint_2eispow2(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fint_2eispow2(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_int.ispow2"
pub fn eo__24eo_5ftypeof_5fint_2eispow2(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fint_2eispow2(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fselect(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
if a1 != v5 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fselect(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Array) { case_0_eo__24eo_5ftypeof_5fselect(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fselect(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fselect(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_select"
pub fn eo__24eo_5ftypeof_5fselect(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fselect(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstore(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
if a1 != v5 { return Ok(None); }
if a2 != v2 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstore(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Array) { case_0_eo__24eo_5ftypeof_5fstore(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstore(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstore(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_store"
pub fn eo__24eo_5ftypeof_5fstore(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstore(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
if v12 != v5 { return Ok(None); }
if v9 != v2 { return Ok(None); }
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Array) { case_0_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@array_deq_diff"
pub fn eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40bvsize(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40bvsize(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5f_40bvsize(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40bvsize(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40bvsize(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@bvsize"
pub fn eo__24eo_5ftypeof_5f_40bvsize(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40bvsize(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Add, &[v2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fconcat(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fconcat(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_concat"
pub fn eo__24eo_5ftypeof_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fconcat(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvnot(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvnot(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvnot(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvnot(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvnot(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvnot"
pub fn eo__24eo_5ftypeof_5fbvnot(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvnot(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvand(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvand(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvand(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvand(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvand(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvand"
pub fn eo__24eo_5ftypeof_5fbvand(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvand(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fextract(s: &mut Store, v17: Term, v18: Term, a3: Term, a1: Term) -> CheckResult<Term> {
if v17 != v18 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v17) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v19 = match s.builtin_core(EvalOp::Neg, &[a3]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_core(EvalOp::Add, &[a1, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_core(EvalOp::Add, &[v20, v21]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v22)
}
pub(super) fn requires_1_eo__24eo_5ftypeof_5fextract(s: &mut Store, v10: Term, v11: Term, a3: Term, a1: Term) -> CheckResult<Term> {
if v10 != v11 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v10) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v12 = match s.builtin_core(EvalOp::Neg, &[a3]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Add, &[a1, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.builtin_core(EvalOp::Add, &[v13, v14]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::Gt, &[v15, v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match requires_0_eo__24eo_5ftypeof_5fextract(s, v17, v18, a3, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v23)
}
pub(super) fn requires_2_eo__24eo_5ftypeof_5fextract(s: &mut Store, v8: Term, v9: Term, v4: Term, a1: Term, a3: Term) -> CheckResult<Term> {
if v8 != v9 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v8) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v10 = match s.builtin_core(EvalOp::Gt, &[v4, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match requires_1_eo__24eo_5ftypeof_5fextract(s, v10, v11, a3, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v24)
}
pub(super) fn more_3_eo__24eo_5ftypeof_5fextract(s: &mut Store, v6: Term, v25: Term) -> CheckResult<Option<Term>> {
let v26 = match s.apply(v6, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v26))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fextract(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.unapply(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Gt, &[a3, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match requires_2_eo__24eo_5ftypeof_5fextract(s, v8, v9, v4, a1, a3) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5ftypeof_5fextract(s, v6, v25)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fextract(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fextract(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fextract(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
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
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fextract(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_extract"
pub fn eo__24eo_5ftypeof_5fextract(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fextract(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5frepeat(s: &mut Store, v6: Term, v7: Term, a1: Term, v3: Term) -> CheckResult<Term> {
if v6 != v7 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v6) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Mul, &[a1, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5frepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Gt, &[a1, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match requires_0_eo__24eo_5ftypeof_5frepeat(s, v6, v7, a1, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5frepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5frepeat(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5frepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5frepeat(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_repeat"
pub fn eo__24eo_5ftypeof_5frepeat(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5frepeat(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvcomp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvcomp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvcomp(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvcomp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvcomp(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvcomp"
pub fn eo__24eo_5ftypeof_5fbvcomp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvcomp(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvult(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvult(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvult"
pub fn eo__24eo_5ftypeof_5fbvult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvult(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fzero_5fextend(s: &mut Store, v6: Term, v7: Term, v3: Term, a1: Term) -> CheckResult<Term> {
if v6 != v7 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v6) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Add, &[v3, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fzero_5fextend(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Gt, &[a1, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match requires_0_eo__24eo_5ftypeof_5fzero_5fextend(s, v6, v7, v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fzero_5fextend(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fzero_5fextend(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fzero_5fextend(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fzero_5fextend(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_zero_extend"
pub fn eo__24eo_5ftypeof_5fzero_5fextend(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fzero_5fextend(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
if a2 != a1 { return Ok(None); }
Ok(Some(a1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvite(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvite"
pub fn eo__24eo_5ftypeof_5fbvite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvite(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvnego(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvnego(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvnego(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvnego(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvnego(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvnego"
pub fn eo__24eo_5ftypeof_5fbvnego(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvnego(s, a0);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5frotate_5fleft(s: &mut Store, v6: Term, v7: Term, v3: Term) -> CheckResult<Term> {
if v6 != v7 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v6) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v8 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5frotate_5fleft(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Gt, &[a1, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match requires_0_eo__24eo_5ftypeof_5frotate_5fleft(s, v6, v7, v3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5frotate_5fleft(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5frotate_5fleft(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5frotate_5fleft(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5frotate_5fleft(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_rotate_left"
pub fn eo__24eo_5ftypeof_5frotate_5fleft(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5frotate_5fleft(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fbvredand(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fbvredand(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24eo_5ftypeof_5fbvredand(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fbvredand(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fbvredand(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_bvredand"
pub fn eo__24eo_5ftypeof_5fbvredand(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fbvredand(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40from_5fbools(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Add, &[v6, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40from_5fbools(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24eo_5ftypeof_5f_40from_5fbools(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40from_5fbools(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40from_5fbools(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@from_bools"
pub fn eo__24eo_5ftypeof_5f_40from_5fbools(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40from_5fbools(s, a0, a1);
s.leave();
result
}
pub(super) fn case_114_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_114_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_RegLan) { case_114_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_disamb_type_seq.empty"
pub fn eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fseq_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fdisamb_5ftype_5fseq_2eempty(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fseq_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5fseq_2eempty(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fseq_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fseq_2eempty(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_seq.empty"
pub fn eo__24eo_5ftypeof_5fseq_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fseq_2eempty(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2elen(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2elen(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2elen(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2elen(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2elen(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.len"
pub fn eo__24eo_5ftypeof_5fstr_2elen(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2elen(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.++"
pub fn eo__24eo_5ftypeof_5fstr_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2e_2b_2b(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2esubstr(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2esubstr(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2esubstr(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2esubstr(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2esubstr(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.substr"
pub fn eo__24eo_5ftypeof_5fstr_2esubstr(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2esubstr(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2econtains(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2econtains(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2econtains(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2econtains(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2econtains(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.contains"
pub fn eo__24eo_5ftypeof_5fstr_2econtains(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2econtains(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40bit(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v2, v3)) = v1 else { return Ok(None); }
;
let v4 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40bit(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5f_40bit(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40bit(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40bit(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@bit"
pub fn eo__24eo_5ftypeof_5f_40bit(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40bit(s, a0, a1);
s.leave();
result
}
pub(super) fn more_0_eo__24eo_5ftypeof_5fstr_2ereplace(s: &mut Store, v12: Term, v2: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v12, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2ereplace(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v11 { return Ok(None); }
if v10 != v2 { return Ok(None); }
let v12 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5ftypeof_5fstr_2ereplace(s, v12, v2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2ereplace(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2ereplace(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2ereplace(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2ereplace(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.replace"
pub fn eo__24eo_5ftypeof_5fstr_2ereplace(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2ereplace(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eindexof(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v8 { return Ok(None); }
let v9 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eindexof(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eindexof(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eindexof(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eindexof(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.indexof"
pub fn eo__24eo_5ftypeof_5fstr_2eindexof(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eindexof(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eat(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eat(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.at"
pub fn eo__24eo_5ftypeof_5fstr_2eat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eat(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2erev(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2erev(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2erev(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2erev(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2erev(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.rev"
pub fn eo__24eo_5ftypeof_5fstr_2erev(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2erev(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v4 { return Ok(None); }
let v5 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
if v7 != v2 { return Ok(None); }
let v9 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eupdate(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eupdate(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.update"
pub fn eo__24eo_5ftypeof_5fstr_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eupdate(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eto_5flower(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eto_5flower(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eto_5flower(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eto_5flower(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.to_lower"
pub fn eo__24eo_5ftypeof_5fstr_2eto_5flower(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eto_5flower(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.to_code"
pub fn eo__24eo_5ftypeof_5fstr_2eto_5fcode(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.from_code"
pub fn eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.is_digit"
pub fn eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2e_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2e_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2e_3c(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2e_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2e_3c(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.<"
pub fn eo__24eo_5ftypeof_5fstr_2e_3c(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2e_3c(s, a0, a1);
s.leave();
result
}
pub(super) fn more_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s: &mut Store) -> CheckResult<Option<Term>> {
let v11 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
more_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.replace_re"
pub fn eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.indexof_re"
pub fn eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_140_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_140_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eallchar) { case_140_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_141_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_141_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2enone) { case_141_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_142_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_142_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eall) { case_142_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2eto_5fre(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2eto_5fre(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2eto_5fre(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2eto_5fre(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.to_re"
pub fn eo__24eo_5ftypeof_5fstr_2eto_5fre(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2eto_5fre(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fre_2e_2a(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fre_2e_2a(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_RegLan) { case_0_eo__24eo_5ftypeof_5fre_2e_2a(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fre_2e_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fre_2e_2a(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_re.*"
pub fn eo__24eo_5ftypeof_5fre_2e_2a(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fre_2e_2a(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fre_2erange(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v6, v7)) = v5 else { return Ok(None); }
;
let v8 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v6 != v8 { return Ok(None); }
let v9 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fre_2erange(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fre_2erange(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fre_2erange(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fre_2erange(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_re.range"
pub fn eo__24eo_5ftypeof_5fre_2erange(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fre_2erange(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fre_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fre_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_RegLan) { case_0_eo__24eo_5ftypeof_5fre_2e_2b_2b(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fre_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fre_2e_2b_2b(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_re.++"
pub fn eo__24eo_5ftypeof_5fre_2e_2b_2b(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fre_2e_2b_2b(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fre_2e_5e(s: &mut Store, v3: Term, v4: Term) -> CheckResult<Term> {
if v3 != v4 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v5)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fre_2e_5e(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::Gt, &[a1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match requires_0_eo__24eo_5ftypeof_5fre_2e_5e(s, v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fre_2e_5e(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fre_2e_5e(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fre_2e_5e(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fre_2e_5e(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_re.^"
pub fn eo__24eo_5ftypeof_5fre_2e_5e(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fre_2e_5e(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fstr_2ein_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fstr_2ein_5fre(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fstr_2ein_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fstr_2ein_5fre(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_str.in_re"
pub fn eo__24eo_5ftypeof_5fstr_2ein_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fstr_2ein_5fre(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fseq_2eunit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5ftypeof_5fseq_2eunit(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fseq_2eunit(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_seq.unit"
pub fn eo__24eo_5ftypeof_5fseq_2eunit(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fseq_2eunit(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fseq_2enth(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v4 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fseq_2enth(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5fseq_2enth(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fseq_2enth(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fseq_2enth(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_seq.nth"
pub fn eo__24eo_5ftypeof_5fseq_2enth(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fseq_2enth(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@re_unfold_pos_component"
pub fn eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@strings_deq_diff"
pub fn eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, v7: Term, v8: Term) -> CheckResult<Term> {
if v7 != v8 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v7) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v9 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
pub(super) fn requires_1_eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, v4: Term, v5: Term, a3: Term) -> CheckResult<Term> {
if v4 != v5 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v6 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Gt, &[a3, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match requires_0_eo__24eo_5ftypeof_5fre_2eloop(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a4 != v2 { return Ok(None); }
let v3 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::Gt, &[a1, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match requires_1_eo__24eo_5ftypeof_5fre_2eloop(s, v4, v5, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fre_2eloop(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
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
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fre_2eloop(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_re.loop"
pub fn eo__24eo_5ftypeof_5fre_2eloop(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fre_2eloop(s, a0, a1, a2, a3, a4);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@strings_stoi_result"
pub fn eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@strings_num_occur_re"
pub fn eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s, a0, a1);
s.leave();
result
}
pub(super) fn more_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s: &mut Store, a3: Term, v12: Term, v2: Term) -> CheckResult<Option<Term>> {
if a3 != v12 { return Ok(None); }
let v13 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v9 != v11 { return Ok(None); }
if v10 != v2 { return Ok(None); }
let v12 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s, a3, v12, v2)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@strings_replace_all_result"
pub fn eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn more_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s: &mut Store, a3: Term) -> CheckResult<Option<Term>> {
let v11 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v11 { return Ok(None); }
let v12 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v12, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v5 { return Ok(None); }
let v6 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
more_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s, a3)
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@strings_replace_re_all_result"
pub fn eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v2 { return Ok(None); }
Ok(Some(a1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@witness_string_length"
pub fn eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_172_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_172_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_UnitTuple) { case_172_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_174_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_174_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_tuple_2eunit) { case_174_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5ftuple(s: &mut Store, v2: Term, v3: Term, a0: Term, a1: Term) -> CheckResult<Term> {
if v2 != v3 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v4 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v6)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fis(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5ftypeof_5fis(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fis(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_is"
pub fn eo__24eo_5ftypeof_5fis(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fis(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
Ok(Some(a1))
}
pub(super) fn body_eo__24eo_5ftypeof_5fupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fupdate(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_update"
pub fn eo__24eo_5ftypeof_5fupdate(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fupdate(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_disamb_type_set.empty"
pub fn eo__24eo_5fdisamb_5ftype_5fset_2eempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdisamb_5ftype_5fset_2eempty(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match eo__24eo_5fdisamb_5ftype_5fset_2eempty(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fType) { case_0_eo__24eo_5ftypeof_5fset_2eempty(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2eempty(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.empty"
pub fn eo__24eo_5ftypeof_5fset_2eempty(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2eempty(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2esingleton(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2esingleton(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fset_2esingleton(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.singleton"
pub fn eo__24eo_5ftypeof_5fset_2esingleton(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2esingleton(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2eunion(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2eunion(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2eunion(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2eunion(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2eunion(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.union"
pub fn eo__24eo_5ftypeof_5fset_2eunion(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2eunion(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s: &mut Store, a3: Term, v2: Term, a2: Term) -> CheckResult<Term> {
if a3 != v2 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a2)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2emember(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
if v2 != a0 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2emember(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2emember(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2emember(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2emember(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.member"
pub fn eo__24eo_5ftypeof_5fset_2emember(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2emember(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2esubset(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2esubset(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2esubset(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2esubset(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2esubset(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.subset"
pub fn eo__24eo_5ftypeof_5fset_2esubset(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2esubset(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2echoose(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2echoose(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2echoose(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2echoose(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2echoose(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.choose"
pub fn eo__24eo_5ftypeof_5fset_2echoose(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2echoose(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2eis_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2eis_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2eis_5fempty(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2eis_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2eis_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.is_empty"
pub fn eo__24eo_5ftypeof_5fset_2eis_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2eis_5fempty(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fset_2einsert(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
if v2 != a0 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fset_2einsert(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5fset_2einsert(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fset_2einsert(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fset_2einsert(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_set.insert"
pub fn eo__24eo_5ftypeof_5fset_2einsert(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fset_2einsert(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
if v6 != v2 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_0_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@sets_deq_diff"
pub fn eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s, a0, a1);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5f_2f(s: &mut Store, v0: Term, v1: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v2 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_2f(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
let v0 = match eo__24is_5farith_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match requires_0_eo__24eo_5ftypeof_5f_2f(s, v0, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_2f(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_2f(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_/"
pub fn eo__24eo_5ftypeof_5f_2f(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_2f(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Real) { case_0_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@div_by_zero"
pub fn eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s, a0);
s.leave();
result
}
pub(super) fn case_194_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40Monomial) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_194_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40Monomial) { case_194_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40mon(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__40_40Monomial) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40_40mon(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList) { case_0_eo__24eo_5ftypeof_5f_40_40mon(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40mon(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40_40mon(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@mon"
pub fn eo__24eo_5ftypeof_5f_40_40mon(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40mon(s, a0, a1);
s.leave();
result
}
pub(super) fn case_196_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40Polynomial) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_196_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40Polynomial) { case_196_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_197_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40poly_2ezero) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__40_40Polynomial) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_197_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40poly_2ezero) { case_197_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40poly(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__40_40Monomial) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__40_40Polynomial) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__40_40Polynomial) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40_40poly(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__40_40Monomial) { case_0_eo__24eo_5ftypeof_5f_40_40poly(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40poly(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40_40poly(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@poly"
pub fn eo__24eo_5ftypeof_5f_40_40poly(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40poly(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fforall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fforall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24eo_5fList) { case_0_eo__24eo_5ftypeof_5fforall(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fforall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fforall(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_forall"
pub fn eo__24eo_5ftypeof_5fforall(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fforall(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24get_5fvar_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24get_5fvar_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_0_eo__24get_5fvar_5ftype(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24get_5fvar_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24get_5fvar_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$get_var_type"
pub fn eo__24get_5fvar_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24get_5fvar_5ftype(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
Ok(Some(a1))
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@@aci_sorted"
pub fn eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40const(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fType) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
Ok(Some(a2))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40const(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5f_40const(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40const(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40const(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_@const"
pub fn eo__24eo_5ftypeof_5f_40const(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5f_40const(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s: &mut Store, v3: Term, v4: Term, a1: Term) -> CheckResult<Term> {
if v3 != v4 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v5 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v6)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::Gt, &[a1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match requires_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s, v3, v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5fint_5fto_5fbv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5fint_5fto_5fbv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_int_to_bv"
pub fn eo__24eo_5ftypeof_5fint_5fto_5fbv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fint_5fto_5fbv(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn requires_1_eo__24eo_5ftypeof_5fapply(s: &mut Store, v1: Term, a1: Term, v2: Term) -> CheckResult<Term> {
if v1 != a1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(v2)
}
pub(super) fn case_1_eo__24eo_5ftypeof_5fapply(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDtcAppType, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match requires_1_eo__24eo_5ftypeof_5fapply(s, v1, a1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5ftypeof_5fapply(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDtcAppType, a0) { case_1_eo__24eo_5ftypeof_5fapply(s, a0, a1) } else { Ok(None) }
}
pub(super) fn requires_0_eo__24eo_5ftypeof_5fapply(s: &mut Store, v5: Term, a1: Term, v2: Term) -> CheckResult<Term> {
if v5 != a1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v5) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(v2)
}
pub(super) fn case_0_eo__24eo_5ftypeof_5fapply(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.is_node(v4, Some(Constructor::eo__24emb_5fFunType)) { Ok(v) => v, Err(e) => return Err(e) };
if !v6 { return Ok(None); }
let v7 = match requires_0_eo__24eo_5ftypeof_5fapply(s, v5, a1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn body_eo__24eo_5ftypeof_5fapply(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5fapply(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5ftypeof_5fapply(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_typeof_apply"
pub fn eo__24eo_5ftypeof_5fapply(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftypeof_5fapply(s, a0, a1);
s.leave();
result
}
// EO program "$eo_typeof"
pub fn eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_type(TypeCacheKind::Eunoia, cache_args[0]) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_type(TypeCacheKind::Eunoia, cache_args[0], value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_19_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_19_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_21_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Seq) { case_21_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_22_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40Pair) { case_22_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_23_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40pair) { case_23_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_24_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList) { case_24_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_25_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList_2enil) { case_25_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_26_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40TypedList_2econs) { case_26_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_27_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_ite) { case_27_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_28_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_not) { case_28_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_29_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_or) { case_29_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_30_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_and) { case_30_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_31_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3d_3e) { case_31_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_32_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_xor) { case_32_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_33_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3d) { case_33_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_34_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_lambda) { case_34_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_35_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_distinct) { case_35_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_36_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40purify) { case_36_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_37_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2b) { case_37_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_38_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2d) { case_38_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_39_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2a) { case_39_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_40_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3c) { case_40_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_41_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3c_3d) { case_41_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_42_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3e) { case_42_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_43_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3e_3d) { case_43_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_44_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_to_5freal) { case_44_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_45_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_to_5fint) { case_45_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_46_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_is_5fint) { case_46_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_47_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_abs) { case_47_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_48_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__24eoo_5f_2d_2e2) { case_48_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_49_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_div) { case_49_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_50_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_mod) { case_50_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_51_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_divisible) { case_51_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_52_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_int_2epow2) { case_52_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_53_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_int_2elog2) { case_53_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_54_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_int_2eispow2) { case_54_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_55_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_div_5ftotal) { case_55_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_56_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_mod_5ftotal) { case_56_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_57_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40int_5fdiv_5fby_5fzero) { case_57_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_58_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40mod_5fby_5fzero) { case_58_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_59_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Array) { case_59_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_60_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_select) { case_60_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_61_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_store) { case_61_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_62_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40array_5fdeq_5fdiff) { case_62_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_63_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40bvsize) { case_63_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_64_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_concat) { case_64_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_67_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvnot) { case_67_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_68_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvand) { case_68_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_69_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvor) { case_69_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_70_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvnand) { case_70_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_71_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvnor) { case_71_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_72_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvxor) { case_72_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_73_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvxnor) { case_73_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_74_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvcomp) { case_74_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_75_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvneg) { case_75_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_76_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvadd) { case_76_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_77_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvmul) { case_77_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_78_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvudiv) { case_78_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_79_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvurem) { case_79_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_80_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsub) { case_80_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_81_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsdiv) { case_81_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_82_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsrem) { case_82_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_83_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsmod) { case_83_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_84_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvult) { case_84_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_85_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvule) { case_85_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_86_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvugt) { case_86_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_87_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvuge) { case_87_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_88_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvslt) { case_88_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_89_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsle) { case_89_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_90_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsgt) { case_90_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_91_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsge) { case_91_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_92_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvshl) { case_92_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_93_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvlshr) { case_93_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_94_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvashr) { case_94_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_99_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_bvite) { case_99_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_100_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvuaddo) { case_100_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_101_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvnego) { case_101_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_102_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsaddo) { case_102_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_103_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvumulo) { case_103_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_104_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsmulo) { case_104_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_105_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvusubo) { case_105_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_106_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvssubo) { case_106_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_107_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsdivo) { case_107_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_108_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvultbv) { case_108_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_109_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsltbv) { case_109_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_110_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvredand) { case_110_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_111_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvredor) { case_111_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_113_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_113_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_115_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_seq_2eempty, a0) { case_115_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_116_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2elen) { case_116_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_117_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_2b_2b) { case_117_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_118_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2esubstr) { case_118_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_119_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2econtains) { case_119_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_120_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2ereplace) { case_120_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_121_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2eindexof) { case_121_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_122_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2eat) { case_122_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_123_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2eprefixof) { case_123_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_124_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2esuffixof) { case_124_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_125_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2erev) { case_125_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_126_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2eupdate) { case_126_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_127_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5flower) { case_127_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_128_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fupper) { case_128_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_129_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fcode) { case_129_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_130_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2efrom_5fcode) { case_130_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_131_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eis_5fdigit) { case_131_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_132_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fint) { case_132_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_133_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2efrom_5fint) { case_133_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_134_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_3c) { case_134_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_135_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_3c_3d) { case_135_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_136_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2ereplace_5fall) { case_136_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_137_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2ereplace_5fre) { case_137_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_138_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2ereplace_5fre_5fall) { case_138_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_139_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_str_2eindexof_5fre) { case_139_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_143_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fre) { case_143_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_144_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2e_2a) { case_144_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_145_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2e_2b) { case_145_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_147_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2eopt) { case_147_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_148_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2ecomp) { case_148_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_149_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2erange) { case_149_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_150_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2e_2b_2b) { case_150_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_151_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2einter) { case_151_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_152_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2eunion) { case_152_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_153_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2ediff) { case_153_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_155_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2ein_5fre) { case_155_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_156_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_seq_2eunit) { case_156_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_157_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_seq_2enth) { case_157_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_158_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__40re_5funfold_5fpos_5fcomponent, a0) { case_158_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_159_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40strings_5fdeq_5fdiff) { case_159_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_160_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40strings_5fstoi_5fresult) { case_160_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_161_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40strings_5fstoi_5fnon_5fdigit) { case_161_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_162_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40strings_5fitos_5fresult) { case_162_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_163_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40strings_5fnum_5foccur) { case_163_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_164_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40strings_5fnum_5foccur_5fre) { case_164_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_165_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo__40strings_5foccur_5findex) { case_165_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_166_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo__40strings_5foccur_5findex_5fre) { case_166_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_167_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 4, Constructor::eo__40strings_5freplace_5fall_5fresult) { case_167_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_168_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 4, Constructor::eo__40strings_5freplace_5fre_5fall_5fresult) { case_168_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_169_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__40witness_5fstring_5flength, a0) { case_169_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_173_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Tuple) { case_173_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_175_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_tuple) { case_175_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_178_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_Set) { case_178_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_179_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_set_2eempty, a0) { case_179_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_180_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2esingleton) { case_180_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_181_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2eunion) { case_181_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_182_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2einter) { case_182_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_183_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2eminus) { case_183_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_184_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2emember) { case_184_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_185_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2esubset) { case_185_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_186_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2echoose) { case_186_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_187_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2eis_5fempty) { case_187_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_188_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2eis_5fsingleton) { case_188_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_189_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2einsert) { case_189_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_190_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40sets_5fdeq_5fdiff) { case_190_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_191_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2f) { case_191_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_192_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2f_5ftotal) { case_192_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_193_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40div_5fby_5fzero) { case_193_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_195_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40mon) { case_195_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_198_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40poly) { case_198_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_199_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_forall) { case_199_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_200_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_exists) { case_200_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_201_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__40quantifiers_5fskolemize, a0) { case_201_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_203_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_ubv_5fto_5fint) { case_203_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_204_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_sbv_5fto_5fint) { case_204_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_205_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40aci_5fsorted) { case_205_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_206_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__40const, a0) { case_206_eo__24eo_5ftypeof(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match cases_1_0_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_1_1_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_1_2_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_1_3_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_12_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.is_node(v4, Some(Constructor::eo__24emb_5fFunType)) { Ok(v) => v, Err(e) => return Err(e) };
if !v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5ffun_5ftype(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_19_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fBitVec(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_21_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fSeq(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_22_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40Pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40Pair(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_23_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40pair(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_24_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fSeq(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_25_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40_40TypedList_2enil(s, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_26_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40TypedList_2econs(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_27_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fite(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_28_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fnot(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_29_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5for(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_30_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5for(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_31_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5for(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_32_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5for(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_33_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_3d(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_34_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_lambda) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5flambda(s, v7, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_35_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_distinct) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fdistinct(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_36_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40purify(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_37_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_38_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_39_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_40_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_41_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_42_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_43_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_44_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fto_5freal(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_45_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fto_5fint(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_46_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_is_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fis_5fint(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_47_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_abs) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fabs(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_48_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__24eoo_5f_2d_2e2) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fabs(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_49_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_div) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdiv(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_50_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_mod) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdiv(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_51_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_divisible) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdivisible(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_52_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fint_2epow2(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_53_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fint_2epow2(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_54_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_int_2eispow2) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fint_2eispow2(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_55_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdiv(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_56_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_mod_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdiv(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_57_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40int_5fdiv_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fint_2epow2(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_58_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40mod_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fint_2epow2(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_59_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Array) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40Pair(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_60_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_select) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fselect(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_61_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_store) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstore(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_62_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40array_5fdeq_5fdiff) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40array_5fdeq_5fdiff(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_63_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40bvsize) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40bvsize(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_64_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fconcat(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_65_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_extract, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fextract(s, v6, v4, v7, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_66_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_repeat, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5frepeat(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_67_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvnot) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fbvnot(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_68_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_69_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_70_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvnand) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_71_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvnor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_72_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_73_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvxnor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_74_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvcomp) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvcomp(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_75_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvneg) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fbvnot(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_76_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvadd) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_77_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvmul) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_78_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvudiv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_79_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvurem) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_80_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsub) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_81_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsdiv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_82_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsrem) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_83_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsmod) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_84_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvult) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_85_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvule) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_86_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvugt) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_87_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvuge) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_88_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvslt) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_89_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsle) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_90_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsgt) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_91_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsge) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_92_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvshl) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_93_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvlshr) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_94_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvashr) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvand(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_95_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_zero_5fextend, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5fzero_5fextend(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_96_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_sign_5fextend, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5fzero_5fextend(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_97_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_rotate_5fleft, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5frotate_5fleft(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_98_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_rotate_5fright, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5frotate_5fleft(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_99_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_bvite) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fbvite(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_100_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvuaddo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_101_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvnego) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fbvnego(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_102_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsaddo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_103_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvumulo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_104_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsmulo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_105_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvusubo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_106_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvssubo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_107_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsdivo) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_108_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvultbv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvcomp(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_109_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsltbv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fbvcomp(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_110_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvredand) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fbvredand(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_111_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvredor) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fbvredand(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_112_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo__40bit, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5f_40bit(s, v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_113_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40from_5fbools(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_115_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_seq_2eempty, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5ftypeof_5fseq_2eempty(s, v2, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn case_116_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2elen) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2elen(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_117_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2e_2b_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_118_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2esubstr) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2esubstr(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_119_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2econtains) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2econtains(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_120_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2ereplace) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2ereplace(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_121_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2eindexof) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2eindexof(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_122_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2eat) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2eat(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_123_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2eprefixof) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2econtains(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_124_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2esuffixof) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2econtains(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_125_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2erev) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2erev(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_126_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2eupdate) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2eupdate(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_127_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5flower) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5flower(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_128_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fupper) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5flower(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_129_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fcode) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_130_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2efrom_5fcode) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_131_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eis_5fdigit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eis_5fdigit(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_132_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_133_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2efrom_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2efrom_5fcode(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_134_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2e_3c) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2e_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_135_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2e_3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2e_3c(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_136_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2ereplace_5fall) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2ereplace(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_137_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2ereplace_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_138_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2ereplace_5fre_5fall) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2ereplace_5fre(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_139_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_str_2eindexof_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_143_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5fre(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_144_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fre_2e_2a(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_145_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2e_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fre_2e_2a(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_146_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_re_2e_5e, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5fre_2e_5e(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_147_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2eopt) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fre_2e_2a(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_148_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2ecomp) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fre_2e_2a(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_149_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2erange) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2erange(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_150_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2e_2b_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_151_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2e_2b_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_152_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2e_2b_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_153_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2ediff) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2e_2b_2b(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_154_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_re_2eloop, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fre_2eloop(s, v6, v4, v7, v5, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_155_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2ein_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fstr_2ein_5fre(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_156_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fseq_2eunit(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_157_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_seq_2enth) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fseq_2enth(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_158_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__40re_5funfold_5fpos_5fcomponent, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5f_40re_5funfold_5fpos_5fcomponent(s, v4, v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_159_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40strings_5fdeq_5fdiff) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_160_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40strings_5fstoi_5fresult) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40strings_5fstoi_5fresult(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_161_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40strings_5fstoi_5fnon_5fdigit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fstr_2eto_5fcode(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_162_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40strings_5fitos_5fresult) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fdiv(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_163_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40strings_5fnum_5foccur) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40strings_5fdeq_5fdiff(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_164_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40strings_5fnum_5foccur_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40strings_5fnum_5foccur_5fre(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_165_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo__40strings_5foccur_5findex) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2eindexof(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_166_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo__40strings_5foccur_5findex_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof_5fstr_2eindexof_5fre(s, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_167_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo__40strings_5freplace_5fall_5fresult) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
let v13 = match eo__24eo_5ftypeof(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftypeof_5f_40strings_5freplace_5fall_5fresult(s, v13, v14, v15, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_168_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo__40strings_5freplace_5fre_5fall_5fresult) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
let v13 = match eo__24eo_5ftypeof(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5ftypeof(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftypeof_5f_40strings_5freplace_5fre_5fall_5fresult(s, v13, v14, v15, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_169_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__40witness_5fstring_5flength, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5f_40witness_5fstring_5flength(s, v4, v1, v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_170_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_is, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5fis(s, v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_171_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.destruct(Constructor::eo_update, v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = fields[0];
let v8 = match eo__24eo_5ftypeof(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof_5fupdate(s, v8, v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_173_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40Pair(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_175_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5ftuple(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_176_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_tuple_2eselect, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5ftuple_2eselect(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_177_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.destruct(Constructor::eo_tuple_2eupdate, v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = fields[0];
let v8 = match eo__24eo_5ftypeof(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof_5ftuple_2eupdate(s, v8, v7, v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_178_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fSeq(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_179_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_set_2eempty, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5ftypeof_5fset_2eempty(s, v2, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn case_180_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fset_2esingleton(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_181_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2eunion(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_182_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2eunion(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_183_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2eminus) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2eunion(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_184_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2emember) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2emember(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_185_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2esubset) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2esubset(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_186_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2echoose) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fset_2echoose(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_187_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2eis_5fempty) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fset_2eis_5fempty(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_188_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2eis_5fsingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fset_2eis_5fempty(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_189_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2einsert) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fset_2einsert(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_190_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40sets_5fdeq_5fdiff) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40sets_5fdeq_5fdiff(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_191_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2f) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_2f(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_192_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_2f(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_193_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40div_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40div_5fby_5fzero(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_195_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40mon) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40mon(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_198_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40poly) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40poly(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_199_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_forall) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fforall(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_200_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_exists) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5fforall(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_201_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__40quantifiers_5fskolemize, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s, v3, v1, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_202_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_int_5fto_5fbv, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match eo__24eo_5ftypeof(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5ftypeof_5fint_5fto_5fbv(s, v5, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn case_203_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_ubv_5fto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40bvsize(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_204_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_sbv_5fto_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40bvsize(s, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_205_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40aci_5fsorted) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof_5f_40_40aci_5fsorted(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_206_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__40const, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5f_40const(s, v3, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_207_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match eo__24eo_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5ftypeof_5fapply(s, v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn cases_0_1_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_10_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_11_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_12_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_13_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_14_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_15_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_2_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_16_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_17_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_18_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_19_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_20_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_21_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_22_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_23_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_3_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_24_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_25_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_26_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_27_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_28_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_29_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_30_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_31_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_4_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_32_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_33_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_34_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_35_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_36_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_37_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_38_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_39_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_5_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_40_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_41_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_42_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_43_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_44_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_45_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_46_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_47_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_6_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_48_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_49_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_50_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_51_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_52_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_53_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_54_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_55_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_7_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_56_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_57_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_58_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_59_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_60_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_61_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_62_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_63_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_8_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_64_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_65_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_66_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_67_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_68_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_69_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_70_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_71_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_9_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_72_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_73_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_74_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_75_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_76_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_77_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_78_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_79_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_10_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_80_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_81_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_82_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_83_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_84_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_85_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_86_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_87_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_11_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_88_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_89_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_90_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_91_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_92_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_93_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_94_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_95_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_12_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_96_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_97_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_98_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_99_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_100_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_101_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_102_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_103_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_13_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_104_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_105_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_106_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_107_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_108_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_109_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_110_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_111_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_14_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_112_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_113_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_114_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_115_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_116_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_117_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_118_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_119_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_15_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_120_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_121_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_122_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_123_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_124_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_125_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_126_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_127_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_16_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_128_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_129_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_130_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_131_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_132_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_133_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_134_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_135_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_17_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_136_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_137_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_138_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_139_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_140_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_141_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_142_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_143_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_18_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_144_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_145_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_146_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_147_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_148_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_149_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_150_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_151_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_19_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_152_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_153_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_154_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_155_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_156_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_157_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_158_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_159_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_20_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_160_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_161_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_162_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_163_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_164_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_165_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_166_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_167_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_21_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_168_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_169_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_170_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_171_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_172_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_173_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_174_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_175_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_22_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_176_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_177_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_178_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_179_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_180_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_181_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_182_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_183_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_23_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_184_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_185_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_186_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_187_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_188_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_189_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_190_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_191_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_24_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_192_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_193_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_194_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_195_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_196_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_197_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_198_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_199_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_25_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_200_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_201_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_202_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_203_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_204_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_205_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_206_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_207_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_0_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_0_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_1_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_2_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_3_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_4_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_5_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_6_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_7_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_1_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_8_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_9_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_10_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_11_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_12_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_13_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_14_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_15_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_2_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_16_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_17_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_18_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_19_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_20_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_21_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_22_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_23_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_3_eo__24eo_5ftypeof(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_24_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_25_eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
// EO program "$eo_typeof_@quantifiers_skolemize"
pub fn eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(820), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(820), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5ftypeof_5f_40quantifiers_5fskolemize(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match eo__24get_5fnth_5fvar_5ftype(s, a1, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$eo_typeof_tuple"
pub fn eo__24eo_5ftypeof_5ftuple(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(898), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5ftuple(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(898), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24eo_5ftypeof_5ftuple(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5ftypeof_5ftuple(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5ftypeof_5ftuple(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_list(EvalOp::ListLength, &[v0, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::IsOk, &[v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match requires_0_eo__24eo_5ftypeof_5ftuple(s, v2, v3, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
// EO program "$eo_typeof_tuple.select"
pub fn eo__24eo_5ftypeof_5ftuple_2eselect(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(899), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5ftuple_2eselect(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(899), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5ftuple_2eselect(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5ftuple_2eselect(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5ftuple_2eselect(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5ftuple_2eselect(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5ftypeof_5ftuple_2eselect(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_list(EvalOp::ListNth, &[v1, a2, a1]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$eo_typeof_tuple.update"
pub fn eo__24eo_5ftypeof_5ftuple_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(900), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5ftypeof_5ftuple_2eupdate(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(900), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_Int) { case_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5ftypeof_5ftuple_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_list(EvalOp::ListNth, &[v1, a2, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match requires_0_eo__24eo_5ftypeof_5ftuple_2eupdate(s, a3, v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
// EO program "$get_nth_var_type"
pub fn eo__24get_5fnth_5fvar_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(920), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24get_5fnth_5fvar_5ftype(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(920), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24get_5fnth_5fvar_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24get_5fnth_5fvar_5ftype(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24get_5fnth_5fvar_5ftype(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_list(EvalOp::ListNth, &[v6, v5, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24get_5fvar_5ftype(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
// The list operators. They ask generated functions whether a term ends a
// list and for the empty list of a type (`$eo_is_list_nil`, `$eo_nil`,
// `$eo_typeof`), so this is not part of the runtime that the generated
// code rests on: the generator puts it among the generated functions,
// after those three and before the functions that use a list operator.
impl Store {
    /// Ethos-style primitive evaluation over already evaluated values:
    /// any operator. (Generated code calls `builtin_core` or
    /// `builtin_list`, whichever its operator needs.)
    pub fn builtin(&mut self, op: EvalOp, args: &[Term]) -> CheckResult<Term> {
        if op.is_list_op() {
            self.builtin_list(op, args)
        } else {
            self.builtin_core(op, args)
        }
    }
    /// A list operator.
    pub(crate) fn builtin_list(&mut self, op: EvalOp, args: &[Term]) -> CheckResult<Term> {
        if !Self::takes(op, args.len()) {
            return Ok(self.stuck());
        }
        self.check_handles(args)?;
        if self.any_stuck(args) {
            return Ok(self.stuck());
        }
        self.list_builtin(op, args)
    }
    /// Whether the list constructor `f` nests to the left.
    fn is_left_assoc(&self, f: Term) -> CheckResult<bool> {
        Ok(match self.view(f)? {
            TermData::Node(c, _) => c.is_left_assoc(),
            _ => false,
        })
    }
    /// The next element of a list of `f` and the rest of the list, or
    /// `None` where the list of applications of `f` ends. `count` is the
    /// number of elements taken so far.
    fn list_step(
        &self,
        f: Term,
        left: bool,
        list: Term,
        count: usize,
    ) -> CheckResult<Option<(Term, Term)>> {
        let Some((g, b)) = self.unapply(list)? else {
            return Ok(None);
        };
        let Some((head, a)) = self.unapply(g)? else {
            return Ok(None);
        };
        if f != head {
            return Ok(None);
        }
        if count as u64 >= self.limits.calls {
            return Err(CheckError::Limit);
        }
        Ok(Some(if left { (b, a) } else { (a, b) }))
    }
    /// The elements of a list of `f`, and where its applications of `f` end.
    fn list_elements(&self, f: Term, left: bool, list: Term) -> CheckResult<(Vec<Term>, Term)> {
        let mut out = Vec::new();
        let mut list = list;
        let mut more = true;
        while more {
            match self.list_step(f, left, list, out.len())? {
                Some((element, rest)) => {
                    out.push(element);
                    list = rest;
                }
                None => more = false,
            }
        }
        Ok((out, list))
    }
    fn list_parts(&mut self, f: Term, list: Term) -> CheckResult<Option<(Vec<Term>, Term)>> {
        let left = self.is_left_assoc(f)?;
        let (out, list) = self.list_elements(f, left, list)?;
        let is_nil = generated::eo__24eo_5fis_5flist_5fnil(self, f, list)?;
        match self.boolean_value(is_nil, false)? {
            Some(true) => {}
            _ => return Ok(None),
        }
        Ok(Some((out, list)))
    }
    /// The list of `f` with the element `e` before `tail`.
    fn list_cons(&mut self, f: Term, left: bool, e: Term, tail: Term) -> CheckResult<Term> {
        let first = self.apply(f, if left { tail } else { e })?;
        self.apply(first, if left { e } else { tail })
    }
    /// The list of `f` with the elements `elems` before those of `tail`.
    fn list_build(&mut self, f: Term, elems: &[Term], tail: Term) -> CheckResult<Term> {
        let left = self.is_left_assoc(f)?;
        let mut list = tail;
        let mut i = elems.len();
        while i > 0 {
            i -= 1;
            list = self.list_cons(f, left, elems[i], list)?;
        }
        Ok(list)
    }
    fn list_builtin(&mut self, op: EvalOp, a: &[Term]) -> CheckResult<Term> {
        let f = a[0];
        match op {
            EvalOp::Nil => generated::eo__24eo_5fnil(self, f, a[1]),
            EvalOp::ListRepeat => self.list_repeat(f, a[1], a[2]),
            EvalOp::Cons => self.list_cons_op(f, a[1], a[2]),
            EvalOp::ListConcat => self.list_concat(f, a[1], a[2]),
            EvalOp::ListMinclude | EvalOp::ListMeq => self.list_inclusion(op, f, a[1], a[2]),
            EvalOp::ListDiff | EvalOp::ListInter => self.list_selection(op, f, a[1], a[2]),
            _ => self.list_of_one(op, f, a),
        }
    }
    /// The list of `f` that is empty for elements of the type of `x`.
    fn list_nil_for(&mut self, f: Term, x: Term) -> CheckResult<Term> {
        let ty = generated::eo__24eo_5ftypeof(self, x)?;
        generated::eo__24eo_5fnil(self, f, ty)
    }
    fn list_repeat(&mut self, f: Term, x: Term, count: Term) -> CheckResult<Term> {
        let Some(n) = self.object_index(count)? else {
            return Ok(self.stuck());
        };
        if u64::from(n) > self.limits.calls {
            return Err(CheckError::Limit);
        }
        let nil = self.list_nil_for(f, x)?;
        let elems = vec![x; n as usize];
        self.list_build(f, &elems, nil)
    }
    /// Where the applications of `f` in a list of `f` end: the walk of
    /// `list_elements` without keeping the elements. A list of an operator
    /// that nests to the right is walked only as far as a handle whose end
    /// an earlier walk kept (`list_ends`): there its end and the number of
    /// elements from it to the end are known, and they are what the walk
    /// would find. That count is added up as the walk would, so the walk
    /// fails on the limit exactly when the full walk would. The end of the
    /// list from `list` is kept in turn, so a list built onto one walked
    /// before (by `eo::cons` or `eo::list_concat`) is walked only as far as
    /// the part that is new.
    fn list_end(&mut self, f: Term, left: bool, list: Term) -> CheckResult<Term> {
        let start = list;
        let mut list = list;
        let mut count: usize = 0;
        let mut more = true;
        while more {
            match self.list_step(f, left, list, count)? {
                Some((_, rest)) => match self.list_end_entry(left, list) {
                    Some((d, end)) => {
                        // `list` is an application of `f` (the step above),
                        // so its entry is about the list of `f` from it:
                        // `d` elements, of which the step took the first.
                        let total = count as u64 + u64::from(d);
                        if total > self.limits.calls {
                            return Err(CheckError::Limit);
                        }
                        list = end;
                        count = total as usize;
                        more = false;
                    }
                    None => {
                        list = rest;
                        count += 1;
                    }
                },
                None => more = false,
            }
        }
        if !left && count > 0 && count <= u32::MAX as usize {
            self.set_list_end(start, (count as u32, list));
        }
        Ok(list)
    }
    /// The entry of `t` in `list_ends`, if computed and `left` is false.
    fn list_end_entry(&self, left: bool, t: Term) -> Option<(u32, Term)> {
        let i = t.0 as usize;
        if !left && i < self.list_ends.len() {
            let entry = self.list_ends[i];
            if entry.0 > 0 { Some(entry) } else { None }
        } else {
            None
        }
    }
    fn set_list_end(&mut self, t: Term, entry: (u32, Term)) {
        let i = t.0 as usize;
        if self.list_ends.len() <= i {
            self.list_ends.resize(i + 1, (0, Term(0)));
        }
        self.list_ends[i] = entry;
    }
    /// The nil that `list` ends in, if it is a list of `f`: where its
    /// applications of `f` end, if that is a nil of `f`.
    fn list_nil_of(&mut self, f: Term, left: bool, list: Term) -> CheckResult<Option<Term>> {
        let end = self.list_end(f, left, list)?;
        let is_nil = generated::eo__24eo_5fis_5flist_5fnil(self, f, end)?;
        Ok(match self.boolean_value(is_nil, false)? {
            Some(true) => Some(end),
            _ => None,
        })
    }
    /// `eo::cons`: `x` before the elements of the list of `f` `list`. The
    /// element that a list of `f` starts with is the argument of its
    /// outermost application of `f` (the second for an operator that nests
    /// to the left), so the result is one application of `f` more, and the
    /// rest of `list` is not built again.
    fn list_cons_op(&mut self, f: Term, x: Term, list: Term) -> CheckResult<Term> {
        let left = self.is_left_assoc(f)?;
        let Some(_) = self.list_nil_of(f, left, list)? else {
            return Ok(self.stuck());
        };
        self.list_cons(f, left, x, list)
    }
    /// The elements of two lists of `f` that end in the same nil, with
    /// that nil; `None` if one is not a list or the ends differ.
    #[allow(clippy::type_complexity)]
    fn list_pair(
        &mut self,
        f: Term,
        x: Term,
        y: Term,
    ) -> CheckResult<Option<(Vec<Term>, Vec<Term>, Term)>> {
        let Some((xs, nil)) = self.list_parts(f, x)? else {
            return Ok(None);
        };
        let Some((ys, other_nil)) = self.list_parts(f, y)? else {
            return Ok(None);
        };
        if other_nil != nil {
            return Ok(None);
        }
        Ok(Some((xs, ys, nil)))
    }
    /// `eo::list_concat`: the list of `f` with the elements of `x` and then
    /// those of `y`, if both end in one nil. For an operator that nests to
    /// the right, that is the elements of `x` consed, in order, onto `y`
    /// itself, so `y` is walked to its nil but not built again. One that
    /// nests to the left has its first element innermost, `(f (f nil x1)
    /// x2)`, so there the elements of `y` are consed onto `x`.
    fn list_concat(&mut self, f: Term, x: Term, y: Term) -> CheckResult<Term> {
        let left = self.is_left_assoc(f)?;
        let Some(nil) = self.list_nil_of(f, left, x)? else {
            return Ok(self.stuck());
        };
        let Some(other_nil) = self.list_nil_of(f, left, y)? else {
            return Ok(self.stuck());
        };
        if other_nil != nil {
            return Ok(self.stuck());
        }
        let (front, back) = if left { (y, x) } else { (x, y) };
        let (elems, _) = self.list_elements(f, left, front)?;
        self.list_build(f, &elems, back)
    }
    /// `list_minclude` and `list_meq`: whether the second list is included
    /// in the first as a multiset, or equal to it.
    fn list_inclusion(&mut self, op: EvalOp, f: Term, x: Term, y: Term) -> CheckResult<Term> {
        let Some((xs, ys, _)) = self.list_pair(f, x, y)? else {
            return Ok(self.stuck());
        };
        let (foreign, contained) = multiset_inclusion(&xs, &ys);
        let equality = match op {
            EvalOp::ListMeq => true,
            _ => false,
        };
        if !equality {
            return self.boolean(contained);
        }
        if foreign {
            return self.boolean(false);
        }
        if !contained {
            return self.boolean(false);
        }
        let ys = match self.list_parts(f, y)? {
            Some((ys, _)) => ys,
            None => return Err(CheckError::InvalidConstructor),
        };
        self.boolean(xs.len() == ys.len())
    }
    /// The elements of a list of `f` that pair off with a term of the
    /// multiset `counts`, each of its terms pairing once, in the order of
    /// the list, and where its applications of `f` end: the walk of
    /// `list_elements`, keeping only those elements.
    fn list_matches(
        &self,
        f: Term,
        left: bool,
        list: Term,
        counts: TermCounts,
    ) -> CheckResult<(Vec<Term>, Term)> {
        let mut counts = counts;
        let mut out = Vec::new();
        let mut list = list;
        let mut count: usize = 0;
        let mut more = true;
        while more {
            match self.list_step(f, left, list, count)? {
                Some((element, rest)) => {
                    if take_one(&mut counts, element) {
                        out.push(element);
                    }
                    list = rest;
                    count += 1;
                }
                None => more = false,
            }
        }
        Ok((out, list))
    }
    /// `list_parts` of `list` for the elements that pair off with one of
    /// `xs` (`list_matches`): the elements that `multiset_select` with
    /// `xs` would find, in the same order, and the nil, where the list
    /// ends in a nil of `f`.
    fn list_parts_matching(
        &mut self,
        f: Term,
        list: Term,
        xs: &[Term],
    ) -> CheckResult<Option<(Vec<Term>, Term)>> {
        let left = self.is_left_assoc(f)?;
        let (out, list) = self.list_matches(f, left, list, multiset(xs))?;
        let is_nil = generated::eo__24eo_5fis_5flist_5fnil(self, f, list)?;
        match self.boolean_value(is_nil, false)? {
            Some(true) => {}
            _ => return Ok(None),
        }
        Ok(Some((out, list)))
    }
    /// `list_pair` for `list_diff` and `list_inter`: the elements of `x`,
    /// and of those of `y` only the ones that pair off with an element of
    /// `x`, which are all that the selection looks at. `y` is usually the
    /// longer list (the clause built up so far, in
    /// `$chain_m_resolve_rec_step`), so it is walked, its elements looked
    /// up among those of `x`, and neither kept nor counted.
    #[allow(clippy::type_complexity)]
    fn list_pair_matching(
        &mut self,
        f: Term,
        x: Term,
        y: Term,
    ) -> CheckResult<Option<(Vec<Term>, Vec<Term>, Term)>> {
        let Some((xs, nil)) = self.list_parts(f, x)? else {
            return Ok(None);
        };
        let Some((ys, other_nil)) = self.list_parts_matching(f, y, &xs)? else {
            return Ok(None);
        };
        if other_nil != nil {
            return Ok(None);
        }
        Ok(Some((xs, ys, nil)))
    }
    /// `list_inter` and `list_diff`. Which elements of `x` pair off with
    /// one of `y` depends only on the elements of `y` that pair off with
    /// one of `x`, so those are all that `list_pair_matching` keeps of `y`.
    fn list_selection(&mut self, op: EvalOp, f: Term, x: Term, y: Term) -> CheckResult<Term> {
        let Some((xs, ys, nil)) = self.list_pair_matching(f, x, y)? else {
            return Ok(self.stuck());
        };
        let paired = match op {
            EvalOp::ListInter => true,
            _ => false,
        };
        let kept = multiset_select(&xs, &ys, paired);
        self.list_build(f, &kept, nil)
    }
    /// The list operators on one list, `a[1]`.
    fn list_of_one(&mut self, op: EvalOp, f: Term, a: &[Term]) -> CheckResult<Term> {
        let Some((xs, nil)) = self.list_parts(f, a[1])? else {
            return match op {
                EvalOp::ListSingletonIntro => {
                    let nil = self.list_nil_for(f, a[1])?;
                    self.list_build(f, &[a[1]], nil)
                }
                _ => Ok(self.stuck()),
            };
        };
        match op {
            EvalOp::ListLength => self.numeral(Integer::from(xs.len())),
            EvalOp::ListNth => self.list_nth(&xs, a[2]),
            EvalOp::ListFind => self.numeral(match position(&xs, a[2]) {
                Some(i) => Integer::from(i),
                None => Integer::one().neg(),
            }),
            EvalOp::ListRev => self.list_build(f, &reversed(&xs), nil),
            EvalOp::ListSingletonElim => Ok(if xs.len() == 1 { xs[0] } else { a[1] }),
            EvalOp::ListSingletonIntro => Ok(a[1]),
            EvalOp::ListErase => self.list_build(f, &without_first(&xs, a[2]), nil),
            EvalOp::ListEraseAll => self.list_build(f, &without(&xs, a[2]), nil),
            EvalOp::ListSetof => {
                // As Ethos does: the argument itself when nothing repeats.
                let kept = first_occurrences(&xs);
                if kept.len() == xs.len() {
                    Ok(a[1])
                } else {
                    self.list_build(f, &kept, nil)
                }
            }
            _ => Ok(self.stuck()),
        }
    }
    fn list_nth(&mut self, xs: &[Term], index: Term) -> CheckResult<Term> {
        Ok(match self.object_index(index)? {
            Some(n) => {
                if (n as usize) < xs.len() {
                    xs[n as usize]
                } else {
                    self.stuck()
                }
            }
            None => self.stuck(),
        })
    }
}
pub(super) fn case_2_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40aci_5fsorted) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40_40aci_5fsorted) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
if v12 != v5 { return Ok(None); }
let v14 = match s.builtin_list(EvalOp::ListMeq, &[v5, v2, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
#[inline(always)]
pub(super) fn try_2_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40aci_5fsorted) { case_2_eo__24aci_5fnorm_5feq(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn case_3_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24aci_5fnorm_5feq(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24aci_5fnorm_5feq(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24aci_5fnorm_5feq(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_3_eo__24aci_5fnorm_5feq(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$aci_norm_eq"
pub fn eo__24aci_5fnorm_5feq(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24aci_5fnorm_5feq(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
if a1 != v2 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24are_5fdistinct_5fterms_5flist(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v0 { return Ok(None); }
let v1 = match s.builtin_core(EvalOp::IsZ, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::IsZ, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::And, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_0_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 0, Constructor::eo_Int) { case_0_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_Real) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v0 { return Ok(None); }
let v1 = match s.builtin_core(EvalOp::IsQ, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::IsQ, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::And, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_1_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 0, Constructor::eo_Real) { case_1_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Char) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.builtin_core(EvalOp::IsStr, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::IsStr, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::And, &[v5, v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_2_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_Seq) { case_2_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_3_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.builtin_core(EvalOp::IsBin, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::IsBin, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::And, &[v4, v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_3_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_BitVec) { case_3_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_4_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v0 { return Ok(None); }
let v1 = match s.builtin_core(EvalOp::IsBool, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::IsBool, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.builtin_core(EvalOp::And, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_4_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 0, Constructor::eo__24emb_5fBool) { case_4_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_0_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_set_2eempty, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v5 { return Ok(None); }
let v6 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_set_2eempty, a0) { case_0_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.destruct(Constructor::eo_set_2eempty, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = fields[0];
let v6 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_1_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2esingleton) { case_1_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_0_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
let v11 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
#[inline(always)]
pub(super) fn try_0_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_2b_2b) { case_0_eo__24seq_5fis_5fnon_5fempty(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_1_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_seq_2eunit) { case_1_eo__24seq_5fis_5fnon_5fempty(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24seq_5fis_5fnon_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24seq_5fis_5fnon_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24seq_5fis_5fnon_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$seq_is_non_empty"
pub fn eo__24seq_5fis_5fnon_5fempty(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24seq_5fis_5fnon_5fempty(s, a0);
s.leave();
result
}
pub(super) fn if_5_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v19 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v19)
}
Some(false) => {
let v20 = match eo__24seq_5fis_5fnon_5fempty(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v20)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_6_eo__24seq_5fdistinct_5fterms(s: &mut Store, v18: Term, v2: Term) -> CheckResult<Option<Term>> {
let v21 = match if_5_eo__24seq_5fdistinct_5fterms(s, v18, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v21))
}
pub(super) fn if_8_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v6: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v19 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v19)
}
Some(false) => {
let v20 = match eo__24seq_5fis_5fnon_5fempty(s, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v20)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_9_eo__24seq_5fdistinct_5fterms(s: &mut Store, v18: Term, v6: Term) -> CheckResult<Option<Term>> {
let v21 = match if_8_eo__24seq_5fdistinct_5fterms(s, v18, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v21))
}
pub(super) fn case_4_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_seq_2eempty, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v5 { return Ok(None); }
let v6 = match eo__24seq_5fis_5fnon_5fempty(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_4_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_seq_2eempty, a1) { case_4_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_5_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo_seq_2eempty, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v3, v4)) = v2 else { return Ok(None); }
;
let v5 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v5 { return Ok(None); }
let v6 = match eo__24seq_5fis_5fnon_5fempty(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_5_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo_seq_2eempty, a0) { case_5_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_6_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn case_1_eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([a0, v1])))
}
pub(super) fn case_2_eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([v1, a1])))
}
pub(super) fn case_0_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24emb_5fedtc_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.native_pattern_nat_zero(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v4 else { return Ok(None); }
;
let v5 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v5)))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a3) { case_0_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.native_pattern_succ(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
Ok(Some(Next::Again([a0, a1, a2, v2, v4, a5])))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a3) { case_2_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
// EO program "$eo_datatype_cons_selectors_rec"
pub fn eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4, a5];
match s.cached_program(ProgramId(73), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(73), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a3) { case_1_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term, mut a4: Term, mut a5: Term) -> CheckResult<Term> {
loop {
match step_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
a4 = next[4];
a5 = next[5];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Next<[Term; 6]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
if let Some(found) = match try_0_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_1_eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fedtc_2econs, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match s.native_pattern_nat_zero(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v6 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.construct(Constructor::eo__24emb_5fDtSel, &[a0, a1, a2, a5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.construct(Constructor::eo__24emb_5fedt_2esum, &[v5, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.native_nat_zero() { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.native_op(NativeOp::NatSucc, &[a5]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, a0, a1, a2, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v9, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v14)))
}
pub(super) fn case_0_eo__24eo_5fdt_5fselectors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDtCons, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24eo_5fdd_5fresolve(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.native_nat_zero() { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5fdatatype_5fcons_5fselectors_5frec(s, v1, v2, v3, v4, v3, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdt_5fselectors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDtCons, a0) { case_0_eo__24eo_5fdt_5fselectors(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdt_5fselectors_5fmain(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
Ok(s.stuck())
}
// EO program "$eo_dt_selectors_main"
pub fn eo__24eo_5fdt_5fselectors_5fmain(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdt_5fselectors_5fmain(s, a0);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5fdt_5fselectors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5fdt_5fselectors_5fmain(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fdt_5fselectors(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fdt_5fselectors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fdt_5fselectors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_dt_selectors"
pub fn eo__24eo_5fdt_5fselectors(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdt_5fselectors(s, a0);
s.leave();
result
}
pub(super) fn if_2_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v5)
}
Some(false) => {
let v6 = match eo__24eo_5fdt_5fselectors(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::IsOk, &[v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_3_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
Some(false) => {
let v3 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::IsEq, &[a0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match if_2_eo__24dt_5fdistinct_5fterms(s, v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_4_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v15 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
Some(false) => {
let v16 = match eo__24eo_5fdt_5fselectors(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::IsOk, &[v16]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v17)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_5_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v12 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_core(EvalOp::IsEq, &[a1, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match if_4_eo__24dt_5fdistinct_5fterms(s, v14, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v18)
}
None => Ok(s.stuck()),
}
}
pub(super) fn requires_6_eo__24dt_5fdistinct_5fterms(s: &mut Store, v20: Term, v21: Term, a0: Term, a1: Term) -> CheckResult<Term> {
if v20 != v21 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v20) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v22 = match s.builtin_core(EvalOp::Eq, &[a0, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.builtin_core(EvalOp::Not, &[v22]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v23)
}
pub(super) fn case_3_eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::IsEq, &[a0, v0]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match if_3_eo__24dt_5fdistinct_5fterms(s, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::IsEq, &[a1, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match if_5_eo__24dt_5fdistinct_5fterms(s, v11, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_core(EvalOp::And, &[v9, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match requires_6_eo__24dt_5fdistinct_5fterms(s, v20, v21, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v24)))
}
