//! Generated functions, module 1 of 14.
#[allow(unused_imports)]
use super::*;
use crate::*;
// EO program "$are_distinct_terms_type"
pub fn eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(5), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(5), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_5_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_Set) { case_5_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_6_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a2, 1, Constructor::eo_Seq) { case_6_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_5_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_6_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_7_eo__24are_5fdistinct_5fterms_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_5_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Set) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24set_5fis_5fnot_5fsubset(s, a0, a1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24set_5fis_5fnot_5fsubset(s, a1, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Or, &[v4, v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn case_6_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_Seq) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24seq_5fdistinct_5fterms(s, a0, a1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn case_7_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::IsOk, &[v0]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match if_0_eo__24are_5fdistinct_5fterms_5ftype(s, v1, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn if_0_eo__24are_5fdistinct_5fterms_5ftype(s: &mut Store, condition: Term, a0: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v2 = match eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
Some(false) => {
let v3 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v3)
}
None => Ok(s.stuck()),
}
}
// EO program "$dt_distinct_terms"
pub fn eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(62), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5fdistinct_5fterms(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(62), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24dt_5fdistinct_5fterms(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24dt_5fdistinct_5fterms(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_3_eo__24dt_5fdistinct_5fterms(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_0_eo__24dt_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match eo__24dt_5fdistinct_5fterms(s, v1, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match if_1_eo__24dt_5fdistinct_5fterms(s, v6, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v13)))
}
pub(super) fn if_0_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24are_5fdistinct_5fterms_5ftype(s, v2, v5, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24dt_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
Some(false) => {
let v8 = match s.builtin_core(EvalOp::Eq, &[v2, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match if_0_eo__24dt_5fdistinct_5fterms(s, v8, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
None => Ok(s.stuck()),
}
}
// EO program "$seq_distinct_terms"
pub fn eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(1006), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(1006), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_2b_2b) { case_0_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_1_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_seq_2eunit) { case_1_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_2_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_str_2e_2b_2b) { case_2_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_3_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_seq_2eunit) { case_3_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_5_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_6_eo__24seq_5fdistinct_5fterms(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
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
let v11 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.unapply(v12) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v15, v16)) = v14 else { return Ok(None); }
;
let v17 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v15 != v17 { return Ok(None); }
let v18 = match s.unapply(v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v19, v20)) = v18 else { return Ok(None); }
;
more_2_eo__24seq_5fdistinct_5fterms(s, v19, v9, v20, a2, v2, v13)
}
pub(super) fn case_1_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.builtin_core(EvalOp::Eq, &[v2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match if_3_eo__24seq_5fdistinct_5fterms(s, v8, v2, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_2_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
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
let v11 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.builtin_core(EvalOp::Eq, &[v9, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match if_4_eo__24seq_5fdistinct_5fterms(s, v15, v9, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24seq_5fdistinct_5fterms(s, v18, v2)
}
pub(super) fn case_3_eo__24seq_5fdistinct_5fterms(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.constant(Constructor::eo_str_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.builtin_core(EvalOp::Eq, &[v2, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match if_7_eo__24seq_5fdistinct_5fterms(s, v15, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_9_eo__24seq_5fdistinct_5fterms(s, v18, v6)
}
pub(super) fn if_0_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v9: Term, v20: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v23 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v23)
}
Some(false) => {
let v24 = match eo__24are_5fdistinct_5fterms_5ftype(s, v9, v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v24)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term, v13: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v26 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v26)
}
Some(false) => {
let v27 = match eo__24seq_5fdistinct_5fterms(s, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v27)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_2_eo__24seq_5fdistinct_5fterms(s: &mut Store, v19: Term, v9: Term, v20: Term, a2: Term, v2: Term, v13: Term) -> CheckResult<Option<Term>> {
let v21 = match s.constant(Constructor::eo_seq_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v21 { return Ok(None); }
let v22 = match s.builtin_core(EvalOp::Eq, &[v9, v20]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match if_0_eo__24seq_5fdistinct_5fterms(s, v22, v9, v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match if_1_eo__24seq_5fdistinct_5fterms(s, v25, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn if_3_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term, v6: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match eo__24are_5fdistinct_5fterms_5ftype(s, v2, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_4_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v9: Term, v13: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v16)
}
Some(false) => {
let v17 = match eo__24are_5fdistinct_5fterms_5ftype(s, v9, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v17)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_7_eo__24seq_5fdistinct_5fterms(s: &mut Store, condition: Term, v2: Term, v13: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v16)
}
Some(false) => {
let v17 = match eo__24are_5fdistinct_5fterms_5ftype(s, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v17)
}
None => Ok(s.stuck()),
}
}
// EO program "$set_is_not_subset"
pub fn eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(1015), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(1015), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_2_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2esingleton) { case_2_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_3_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_set_2esingleton) { case_3_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_4_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_set_2eunion) { case_4_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24set_5fis_5fnot_5fsubset(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_2_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.builtin_core(EvalOp::Eq, &[v2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match if_0_eo__24set_5fis_5fnot_5fsubset(s, v8, v2, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_3_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.constant(Constructor::eo_set_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.builtin_core(EvalOp::Eq, &[v2, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match if_1_eo__24set_5fis_5fnot_5fsubset(s, v15, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24set_5fis_5fnot_5fsubset(s, v18, v2, v6, a2)
}
pub(super) fn case_4_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_set_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
if v8 != v10 { return Ok(None); }
let v11 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24set_5fis_5fnot_5fsubset(s, v12, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match if_4_eo__24set_5fis_5fnot_5fsubset(s, v13, v2, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
pub(super) fn if_0_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, condition: Term, v2: Term, v6: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match eo__24are_5fdistinct_5fterms_5ftype(s, v2, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, condition: Term, v2: Term, v13: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v16)
}
Some(false) => {
let v17 = match eo__24are_5fdistinct_5fterms_5ftype(s, v2, v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v17)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_2_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, condition: Term, v2: Term, v6: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v19 = match s.constant(Constructor::eo_set_2esingleton) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match eo__24set_5fis_5fnot_5fsubset(s, v20, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v21)
}
Some(false) => {
let v22 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v22)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_3_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, v18: Term, v2: Term, v6: Term, a2: Term) -> CheckResult<Option<Term>> {
let v23 = match if_2_eo__24set_5fis_5fnot_5fsubset(s, v18, v2, v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn if_4_eo__24set_5fis_5fnot_5fsubset(s: &mut Store, condition: Term, v2: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v14 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
Some(false) => {
let v15 = match eo__24set_5fis_5fnot_5fsubset(s, v2, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, condition: Term, a0: Term, v5: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
Some(false) => {
let v9 = match eo__24are_5fdistinct_5fterms_5ftype(s, a0, v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
if a2 != v2 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList_2enil) { case_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, a1, a2) } else { Ok(None) }
}
// EO program "$are_distinct_terms_list_rec"
pub fn eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(4), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(4), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40TypedList_2econs) { case_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.builtin_core(EvalOp::Eq, &[a0, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match if_0_eo__24are_5fdistinct_5fterms_5flist_5frec(s, v7, a0, v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match if_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s, v10, a0, v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn if_1_eo__24are_5fdistinct_5fterms_5flist_5frec(s: &mut Store, condition: Term, a0: Term, v2: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v11 = match eo__24are_5fdistinct_5fterms_5flist_5frec(s, a0, v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
Some(false) => {
let v12 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
None => Ok(s.stuck()),
}
}
// EO program "$are_distinct_terms_list"
pub fn eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(3), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24are_5fdistinct_5fterms_5flist(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(3), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24are_5fdistinct_5fterms_5flist(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24are_5fdistinct_5fterms_5flist(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24are_5fdistinct_5fterms_5flist(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24are_5fdistinct_5fterms_5flist_5frec(s, v5, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match if_0_eo__24are_5fdistinct_5fterms_5flist(s, v7, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn if_0_eo__24are_5fdistinct_5fterms_5flist(s: &mut Store, condition: Term, v2: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match eo__24are_5fdistinct_5fterms_5flist(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
Some(false) => {
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(v2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.unapply(v6) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.apply(v12, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_not) { case_0_eo__24arith_5fnormalize_5flit(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_0_eo__24arith_5frel_5fneg(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c_3d) { case_1_eo__24arith_5frel_5fneg(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_2_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e) { case_2_eo__24arith_5frel_5fneg(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_3_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_3_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e_3d) { case_3_eo__24arith_5frel_5fneg(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5frel_5fneg(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5frel_5fneg(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24arith_5frel_5fneg(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24arith_5frel_5fneg(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_rel_neg"
pub fn eo__24arith_5frel_5fneg(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5frel_5fneg(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_1_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.unapply(v2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v5, v6)) = v4 else { return Ok(None); }
;
let v7 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match eo__24arith_5frel_5fneg(s, v8, v9, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_not) { case_1_eo__24arith_5fnormalize_5flit(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn body_eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5fnormalize_5flit(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5fnormalize_5flit(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24arith_5fnormalize_5flit(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_normalize_lit"
pub fn eo__24arith_5fnormalize_5flit(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5fnormalize_5flit(s, a0);
s.leave();
result
}
pub(super) fn more_3_eo__24arith_5freduction_5fpred(s: &mut Store, v48: Term, v50: Term, v37: Term, v36: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v51 = match s.apply(v48, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v37, v51) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v52, v53) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v36, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v20, v55) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v56, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v19, v58) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v59))
}
pub(super) fn more_2_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v37: Term, v36: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v38 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v43, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v42, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v41, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v40, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v38, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match Rational::from_integers(&Integer::from(1u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v50 = match s.literal(Lit::Rational(v49)) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24arith_5freduction_5fpred(s, v48, v50, v37, v36, v20, v19)
}
pub(super) fn more_1_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v25: Term, v21: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v26 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v30, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v29, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v28, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v27, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v25, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v21, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24arith_5freduction_5fpred(s, v2, v37, v36, v20, v19)
}
pub(super) fn more_0_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v12: Term, v11: Term, v10: Term, v8: Term, v4: Term) -> CheckResult<Option<Term>> {
let v13 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v12, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v11, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v10, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v8, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v4, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match Rational::from_integers(&Integer::from(0u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v24 = match s.literal(Lit::Rational(v23)) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24arith_5freduction_5fpred(s, v2, v25, v21, v20, v19)
}
pub(super) fn case_0_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_is_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_is_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24arith_5freduction_5fpred(s, v2, v12, v11, v10, v8, v4)
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_is_5fint) { case_0_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn more_7_eo__24arith_5freduction_5fpred(s: &mut Store, v15: Term, v50: Term, v14: Term) -> CheckResult<Option<Term>> {
let v51 = match s.apply(v15, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.apply(v51, v52) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v14, v53) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v54))
}
pub(super) fn more_6_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v37: Term, v36: Term, v35: Term, v33: Term, v32: Term, v31: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v38 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v37, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v35, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v33, v42) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match Rational::from_integers(&Integer::from(1u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v45 = match s.literal(Lit::Rational(v44)) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v43, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.apply(v32, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v47, v48) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v31, v49) { Ok(v) => v, Err(e) => return Err(e) };
more_7_eo__24arith_5freduction_5fpred(s, v15, v50, v14)
}
pub(super) fn more_5_eo__24arith_5freduction_5fpred(s: &mut Store, v25: Term, v2: Term, v24: Term, v23: Term, v22: Term, v20: Term, v16: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v26 = match s.apply(v25, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v24, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v23, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v22, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v20, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v16, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24arith_5freduction_5fpred(s, v2, v37, v36, v35, v33, v32, v31, v15, v14)
}
pub(super) fn more_4_eo__24arith_5freduction_5fpred(s: &mut Store, v8: Term, v12: Term, v4: Term, v2: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v8, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v4, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match Rational::from_integers(&Integer::from(0u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v19 = match s.literal(Lit::Rational(v18)) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v17, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24arith_5freduction_5fpred(s, v25, v2, v24, v23, v22, v20, v16, v15, v14)
}
pub(super) fn case_1_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_to_5fint) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v9, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24arith_5freduction_5fpred(s, v8, v12, v4, v2)
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_to_5fint) { case_1_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn if_8_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v23 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v23, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v24)
}
Some(false) => {
Ok(v5)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_10_eo__24arith_5freduction_5fpred(s: &mut Store, v28: Term, v5: Term, v2: Term, v27: Term, v11: Term) -> CheckResult<Option<Term>> {
let v29 = match s.apply(v28, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v29, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v27, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v11, v31) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v32))
}
pub(super) fn more_9_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v14: Term, v12: Term, v5: Term, v11: Term) -> CheckResult<Option<Term>> {
let v15 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24arith_5fmk_5fzero(s, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v14, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v12, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo__40div_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_core(EvalOp::Eq, &[v20, v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match if_8_eo__24arith_5freduction_5fpred(s, v22, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v19, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v18, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
more_10_eo__24arith_5freduction_5fpred(s, v28, v5, v2, v27, v11)
}
pub(super) fn case_2_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2f) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__2f) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_9_eo__24arith_5freduction_5fpred(s, v2, v14, v12, v5, v11)
}
#[inline(always)]
pub(super) fn try_2_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2f) { case_2_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn more_11_eo__24arith_5freduction_5fpred(s: &mut Store, v14: Term, v12: Term, v5: Term, v2: Term, v11: Term) -> CheckResult<Option<Term>> {
let v15 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v12, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo__40int_5fdiv_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v17, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v20, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v11, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_3_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_div) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_div) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_11_eo__24arith_5freduction_5fpred(s, v14, v12, v5, v2, v11)
}
#[inline(always)]
pub(super) fn try_3_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_div) { case_3_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn more_12_eo__24arith_5freduction_5fpred(s: &mut Store, v14: Term, v12: Term, v5: Term, v2: Term, v11: Term) -> CheckResult<Option<Term>> {
let v15 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v12, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo__40mod_5fby_5fzero) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v17, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_mod_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v20, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v11, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn case_4_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_mod) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_mod) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_12_eo__24arith_5freduction_5fpred(s, v14, v12, v5, v2, v11)
}
#[inline(always)]
pub(super) fn try_4_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_mod) { case_4_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn if_13_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v27 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v28)
}
Some(false) => {
Ok(v2)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_14_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v41 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v42)
}
Some(false) => {
Ok(v2)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_15_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v56 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v56, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v57)
}
Some(false) => {
Ok(v2)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_16_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v67 = match s.constant(Constructor::eo_to_5freal) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match s.apply(v67, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v68)
}
Some(false) => {
Ok(v5)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_21_eo__24arith_5freduction_5fpred(s: &mut Store, v20: Term, v71: Term, v19: Term) -> CheckResult<Option<Term>> {
let v72 = match s.apply(v20, v71) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match s.apply(v72, v73) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.apply(v19, v74) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v75))
}
pub(super) fn more_20_eo__24arith_5freduction_5fpred(s: &mut Store, v55: Term, v2: Term, v52: Term, v51: Term, v44: Term, v36: Term, v5: Term, v35: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v58 = match if_15_eo__24arith_5freduction_5fpred(s, v55, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24eo_5ftypeof(s, v58) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match eo__24eo_5fnil(s, v52, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v51, v60) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v44, v61) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v36, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.builtin_core(EvalOp::Eq, &[v64, v65]) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match if_16_eo__24arith_5freduction_5fpred(s, v66, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.apply(v63, v69) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.apply(v35, v70) { Ok(v) => v, Err(e) => return Err(e) };
more_21_eo__24arith_5freduction_5fpred(s, v20, v71, v19)
}
pub(super) fn more_19_eo__24arith_5freduction_5fpred(s: &mut Store, v37: Term, v43: Term, v5: Term, v2: Term, v36: Term, v35: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v37, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v47, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v48, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v46, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v45, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.builtin_core(EvalOp::Eq, &[v53, v54]) { Ok(v) => v, Err(e) => return Err(e) };
more_20_eo__24arith_5freduction_5fpred(s, v55, v2, v52, v51, v44, v36, v5, v35, v20, v19)
}
pub(super) fn more_18_eo__24arith_5freduction_5fpred(s: &mut Store, v26: Term, v2: Term, v23: Term, v22: Term, v21: Term, v5: Term, v20: Term, v19: Term) -> CheckResult<Option<Term>> {
let v29 = match if_13_eo__24arith_5freduction_5fpred(s, v26, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v23, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match Rational::from_integers(&Integer::from(0u32), &Integer::from(1u32)) { Some(q) => q, None => return Err(CheckError::InvalidNative) };
let v32 = match s.literal(Lit::Rational(v31)) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v30, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v22, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v21, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.builtin_core(EvalOp::Eq, &[v38, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match if_14_eo__24arith_5freduction_5fpred(s, v40, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_19_eo__24arith_5freduction_5fpred(s, v37, v43, v5, v2, v36, v35, v20, v19)
}
pub(super) fn more_17_eo__24arith_5freduction_5fpred(s: &mut Store, v14: Term, v5: Term, v2: Term, v13: Term, v12: Term, v7: Term) -> CheckResult<Option<Term>> {
let v15 = match s.apply(v14, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v13, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v12, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v7, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_core(EvalOp::Eq, &[v24, v25]) { Ok(v) => v, Err(e) => return Err(e) };
more_18_eo__24arith_5freduction_5fpred(s, v26, v2, v23, v22, v21, v5, v20, v19)
}
pub(super) fn case_5_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo__2f_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
more_17_eo__24arith_5freduction_5fpred(s, v14, v5, v2, v13, v12, v7)
}
#[inline(always)]
pub(super) fn try_5_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__2f_5ftotal) { case_5_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn if_22_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v57 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v57)
}
Some(false) => {
let v58 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v58)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_25_eo__24arith_5freduction_5fpred(s: &mut Store, v54: Term, v62: Term, v47: Term, v46: Term, v44: Term, v42: Term, v41: Term) -> CheckResult<Term> {
let v63 = match s.apply(v54, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v47, v63) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.apply(v64, v65) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.apply(v46, v66) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match s.apply(v44, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.apply(v42, v68) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.apply(v69, v70) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match s.apply(v41, v71) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v72)
}
pub(super) fn more_24_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v48: Term, v47: Term, v46: Term, v44: Term, v42: Term, v41: Term) -> CheckResult<Term> {
let v49 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v50, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v51, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.apply(v49, v52) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v48, v53) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_core(EvalOp::IsNeg, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match if_22_eo__24arith_5freduction_5fpred(s, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v55, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v60, v61) { Ok(v) => v, Err(e) => return Err(e) };
more_25_eo__24arith_5freduction_5fpred(s, v54, v62, v47, v46, v44, v42, v41)
}
pub(super) fn more_23_eo__24arith_5freduction_5fpred(s: &mut Store, v35: Term, v36: Term, v28: Term, v26: Term, v5: Term, v25: Term, v2: Term) -> CheckResult<Term> {
let v37 = match s.apply(v35, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v28, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v26, v38) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v25, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v43, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
more_24_eo__24arith_5freduction_5fpred(s, v5, v2, v48, v47, v46, v44, v42, v41)
}
pub(super) fn requires_26_eo__24arith_5freduction_5fpred(s: &mut Store, v23: Term, v24: Term, v2: Term, v5: Term) -> CheckResult<Term> {
if v23 != v24 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v23) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v25 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v30, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v29, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_23_eo__24arith_5freduction_5fpred(s, v35, v36, v28, v26, v5, v25, v2)
}
pub(super) fn more_35_eo__24arith_5freduction_5fpred(s: &mut Store, v181: Term, v127: Term) -> CheckResult<Term> {
let v182 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v183 = match s.apply(v181, v182) { Ok(v) => v, Err(e) => return Err(e) };
let v184 = match s.apply(v127, v183) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v184)
}
pub(super) fn more_34_eo__24arith_5freduction_5fpred(s: &mut Store, v164: Term, v169: Term, v157: Term, v156: Term, v154: Term, v152: Term, v151: Term, v134: Term, v128: Term, v127: Term) -> CheckResult<Term> {
let v170 = match s.apply(v164, v169) { Ok(v) => v, Err(e) => return Err(e) };
let v171 = match s.apply(v157, v170) { Ok(v) => v, Err(e) => return Err(e) };
let v172 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v173 = match s.apply(v171, v172) { Ok(v) => v, Err(e) => return Err(e) };
let v174 = match s.apply(v156, v173) { Ok(v) => v, Err(e) => return Err(e) };
let v175 = match s.apply(v154, v174) { Ok(v) => v, Err(e) => return Err(e) };
let v176 = match s.apply(v152, v175) { Ok(v) => v, Err(e) => return Err(e) };
let v177 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v178 = match s.apply(v176, v177) { Ok(v) => v, Err(e) => return Err(e) };
let v179 = match s.apply(v151, v178) { Ok(v) => v, Err(e) => return Err(e) };
let v180 = match s.apply(v134, v179) { Ok(v) => v, Err(e) => return Err(e) };
let v181 = match s.apply(v128, v180) { Ok(v) => v, Err(e) => return Err(e) };
more_35_eo__24arith_5freduction_5fpred(s, v181, v127)
}
pub(super) fn more_33_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v157: Term, v156: Term, v154: Term, v152: Term, v151: Term, v134: Term, v128: Term, v127: Term) -> CheckResult<Term> {
let v158 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v159 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v160 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v161 = match s.apply(v160, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v162 = match s.apply(v161, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v163 = match s.apply(v159, v162) { Ok(v) => v, Err(e) => return Err(e) };
let v164 = match s.apply(v158, v163) { Ok(v) => v, Err(e) => return Err(e) };
let v165 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v166 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v167 = match s.apply(v165, v166) { Ok(v) => v, Err(e) => return Err(e) };
let v168 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v169 = match s.apply(v167, v168) { Ok(v) => v, Err(e) => return Err(e) };
more_34_eo__24arith_5freduction_5fpred(s, v164, v169, v157, v156, v154, v152, v151, v134, v128, v127)
}
pub(super) fn more_32_eo__24arith_5freduction_5fpred(s: &mut Store, v145: Term, v138: Term, v136: Term, v5: Term, v135: Term, v2: Term, v134: Term, v128: Term, v127: Term) -> CheckResult<Term> {
let v146 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v147 = match s.apply(v145, v146) { Ok(v) => v, Err(e) => return Err(e) };
let v148 = match s.apply(v138, v147) { Ok(v) => v, Err(e) => return Err(e) };
let v149 = match s.apply(v136, v148) { Ok(v) => v, Err(e) => return Err(e) };
let v150 = match s.apply(v149, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v151 = match s.apply(v135, v150) { Ok(v) => v, Err(e) => return Err(e) };
let v152 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v153 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v154 = match s.apply(v153, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v155 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v156 = match s.apply(v155, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v157 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
more_33_eo__24arith_5freduction_5fpred(s, v5, v2, v157, v156, v154, v152, v151, v134, v128, v127)
}
pub(super) fn more_31_eo__24arith_5freduction_5fpred(s: &mut Store, v129: Term, v133: Term, v2: Term, v5: Term, v128: Term, v127: Term) -> CheckResult<Term> {
let v134 = match s.apply(v129, v133) { Ok(v) => v, Err(e) => return Err(e) };
let v135 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v136 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v137 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v138 = match s.apply(v137, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v139 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v140 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v141 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v142 = match s.apply(v141, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v143 = match s.apply(v142, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v144 = match s.apply(v140, v143) { Ok(v) => v, Err(e) => return Err(e) };
let v145 = match s.apply(v139, v144) { Ok(v) => v, Err(e) => return Err(e) };
more_32_eo__24arith_5freduction_5fpred(s, v145, v138, v136, v5, v135, v2, v134, v128, v127)
}
pub(super) fn more_30_eo__24arith_5freduction_5fpred(s: &mut Store, v98: Term, v121: Term, v97: Term, v80: Term, v74: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let v122 = match s.apply(v98, v121) { Ok(v) => v, Err(e) => return Err(e) };
let v123 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v124 = match s.apply(v122, v123) { Ok(v) => v, Err(e) => return Err(e) };
let v125 = match s.apply(v97, v124) { Ok(v) => v, Err(e) => return Err(e) };
let v126 = match s.apply(v80, v125) { Ok(v) => v, Err(e) => return Err(e) };
let v127 = match s.apply(v74, v126) { Ok(v) => v, Err(e) => return Err(e) };
let v128 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v129 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v130 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v131 = match s.apply(v130, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v132 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v133 = match s.apply(v131, v132) { Ok(v) => v, Err(e) => return Err(e) };
more_31_eo__24arith_5freduction_5fpred(s, v129, v133, v2, v5, v128, v127)
}
pub(super) fn more_29_eo__24arith_5freduction_5fpred(s: &mut Store, v104: Term, v109: Term, v103: Term, v102: Term, v100: Term, v98: Term, v97: Term, v80: Term, v74: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let v110 = match s.apply(v104, v109) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match s.apply(v111, v112) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match s.apply(v113, v114) { Ok(v) => v, Err(e) => return Err(e) };
let v116 = match s.apply(v110, v115) { Ok(v) => v, Err(e) => return Err(e) };
let v117 = match s.apply(v103, v116) { Ok(v) => v, Err(e) => return Err(e) };
let v118 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v119 = match s.apply(v117, v118) { Ok(v) => v, Err(e) => return Err(e) };
let v120 = match s.apply(v102, v119) { Ok(v) => v, Err(e) => return Err(e) };
let v121 = match s.apply(v100, v120) { Ok(v) => v, Err(e) => return Err(e) };
more_30_eo__24arith_5freduction_5fpred(s, v98, v121, v97, v80, v74, v2, v5)
}
pub(super) fn more_28_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v97: Term, v80: Term, v74: Term) -> CheckResult<Term> {
let v98 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v100 = match s.apply(v99, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match s.apply(v101, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match s.apply(v106, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match s.apply(v107, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.apply(v105, v108) { Ok(v) => v, Err(e) => return Err(e) };
more_29_eo__24arith_5freduction_5fpred(s, v104, v109, v103, v102, v100, v98, v97, v80, v74, v2, v5)
}
pub(super) fn more_27_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v85: Term, v84: Term, v82: Term, v81: Term, v80: Term, v74: Term) -> CheckResult<Term> {
let v86 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.apply(v87, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match s.apply(v88, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.apply(v86, v89) { Ok(v) => v, Err(e) => return Err(e) };
let v91 = match s.apply(v85, v90) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.apply(v91, v92) { Ok(v) => v, Err(e) => return Err(e) };
let v94 = match s.apply(v84, v93) { Ok(v) => v, Err(e) => return Err(e) };
let v95 = match s.apply(v82, v94) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match s.apply(v95, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match s.apply(v81, v96) { Ok(v) => v, Err(e) => return Err(e) };
more_28_eo__24arith_5freduction_5fpred(s, v5, v2, v97, v80, v74)
}
pub(super) fn if_36_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v22 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.builtin_core(EvalOp::Eq, &[v2, v22]) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match requires_26_eo__24arith_5freduction_5fpred(s, v23, v24, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v73)
}
Some(false) => {
let v74 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.apply(v76, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match s.apply(v77, v78) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.apply(v75, v79) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match s.apply(v83, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
more_27_eo__24arith_5freduction_5fpred(s, v5, v2, v85, v84, v82, v81, v80, v74)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_37_eo__24arith_5freduction_5fpred(s: &mut Store, v14: Term, v5: Term, v2: Term, v13: Term, v12: Term, v7: Term) -> CheckResult<Option<Term>> {
let v15 = match s.apply(v14, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v13, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v12, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v7, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_core(EvalOp::IsZ, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v185 = match if_36_eo__24arith_5freduction_5fpred(s, v21, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v186 = match s.apply(v20, v185) { Ok(v) => v, Err(e) => return Err(e) };
let v187 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v188 = match s.apply(v186, v187) { Ok(v) => v, Err(e) => return Err(e) };
let v189 = match s.apply(v19, v188) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v189))
}
pub(super) fn case_6_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
more_37_eo__24arith_5freduction_5fpred(s, v14, v5, v2, v13, v12, v7)
}
#[inline(always)]
pub(super) fn try_6_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_div_5ftotal) { case_6_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn if_38_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v67 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v67)
}
Some(false) => {
let v68 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v68)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_41_eo__24arith_5freduction_5fpred(s: &mut Store, v64: Term, v72: Term, v57: Term, v56: Term, v54: Term, v52: Term, v51: Term) -> CheckResult<Term> {
let v73 = match s.apply(v64, v72) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match s.apply(v57, v73) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.apply(v74, v75) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.apply(v56, v76) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.apply(v54, v77) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match s.apply(v52, v78) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.apply(v79, v80) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.apply(v51, v81) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v82)
}
pub(super) fn more_40_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v58: Term, v57: Term, v56: Term, v54: Term, v52: Term, v51: Term) -> CheckResult<Term> {
let v59 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v60, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v61, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v59, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v58, v63) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.builtin_core(EvalOp::IsNeg, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match if_38_eo__24arith_5freduction_5fpred(s, v66) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.apply(v65, v69) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match s.apply(v70, v71) { Ok(v) => v, Err(e) => return Err(e) };
more_41_eo__24arith_5freduction_5fpred(s, v64, v72, v57, v56, v54, v52, v51)
}
pub(super) fn more_39_eo__24arith_5freduction_5fpred(s: &mut Store, v45: Term, v46: Term, v38: Term, v36: Term, v5: Term, v35: Term, v2: Term) -> CheckResult<Term> {
let v47 = match s.apply(v45, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v38, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v36, v48) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v49, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v35, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v55, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
more_40_eo__24arith_5freduction_5fpred(s, v5, v2, v58, v57, v56, v54, v52, v51)
}
pub(super) fn requires_42_eo__24arith_5freduction_5fpred(s: &mut Store, v33: Term, v34: Term, v2: Term, v5: Term) -> CheckResult<Term> {
if v33 != v34 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v33) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v35 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v41, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v42, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v40, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v39, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_39_eo__24arith_5freduction_5fpred(s, v45, v46, v38, v36, v5, v35, v2)
}
pub(super) fn more_51_eo__24arith_5freduction_5fpred(s: &mut Store, v191: Term, v137: Term) -> CheckResult<Term> {
let v192 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v193 = match s.apply(v191, v192) { Ok(v) => v, Err(e) => return Err(e) };
let v194 = match s.apply(v137, v193) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v194)
}
pub(super) fn more_50_eo__24arith_5freduction_5fpred(s: &mut Store, v174: Term, v179: Term, v167: Term, v166: Term, v164: Term, v162: Term, v161: Term, v144: Term, v138: Term, v137: Term) -> CheckResult<Term> {
let v180 = match s.apply(v174, v179) { Ok(v) => v, Err(e) => return Err(e) };
let v181 = match s.apply(v167, v180) { Ok(v) => v, Err(e) => return Err(e) };
let v182 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v183 = match s.apply(v181, v182) { Ok(v) => v, Err(e) => return Err(e) };
let v184 = match s.apply(v166, v183) { Ok(v) => v, Err(e) => return Err(e) };
let v185 = match s.apply(v164, v184) { Ok(v) => v, Err(e) => return Err(e) };
let v186 = match s.apply(v162, v185) { Ok(v) => v, Err(e) => return Err(e) };
let v187 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v188 = match s.apply(v186, v187) { Ok(v) => v, Err(e) => return Err(e) };
let v189 = match s.apply(v161, v188) { Ok(v) => v, Err(e) => return Err(e) };
let v190 = match s.apply(v144, v189) { Ok(v) => v, Err(e) => return Err(e) };
let v191 = match s.apply(v138, v190) { Ok(v) => v, Err(e) => return Err(e) };
more_51_eo__24arith_5freduction_5fpred(s, v191, v137)
}
pub(super) fn more_49_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v167: Term, v166: Term, v164: Term, v162: Term, v161: Term, v144: Term, v138: Term, v137: Term) -> CheckResult<Term> {
let v168 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v169 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v170 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v171 = match s.apply(v170, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v172 = match s.apply(v171, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v173 = match s.apply(v169, v172) { Ok(v) => v, Err(e) => return Err(e) };
let v174 = match s.apply(v168, v173) { Ok(v) => v, Err(e) => return Err(e) };
let v175 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v176 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v177 = match s.apply(v175, v176) { Ok(v) => v, Err(e) => return Err(e) };
let v178 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v179 = match s.apply(v177, v178) { Ok(v) => v, Err(e) => return Err(e) };
more_50_eo__24arith_5freduction_5fpred(s, v174, v179, v167, v166, v164, v162, v161, v144, v138, v137)
}
pub(super) fn more_48_eo__24arith_5freduction_5fpred(s: &mut Store, v155: Term, v148: Term, v146: Term, v5: Term, v145: Term, v2: Term, v144: Term, v138: Term, v137: Term) -> CheckResult<Term> {
let v156 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v157 = match s.apply(v155, v156) { Ok(v) => v, Err(e) => return Err(e) };
let v158 = match s.apply(v148, v157) { Ok(v) => v, Err(e) => return Err(e) };
let v159 = match s.apply(v146, v158) { Ok(v) => v, Err(e) => return Err(e) };
let v160 = match s.apply(v159, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v161 = match s.apply(v145, v160) { Ok(v) => v, Err(e) => return Err(e) };
let v162 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v163 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v164 = match s.apply(v163, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v165 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v166 = match s.apply(v165, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v167 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
more_49_eo__24arith_5freduction_5fpred(s, v5, v2, v167, v166, v164, v162, v161, v144, v138, v137)
}
pub(super) fn more_47_eo__24arith_5freduction_5fpred(s: &mut Store, v139: Term, v143: Term, v2: Term, v5: Term, v138: Term, v137: Term) -> CheckResult<Term> {
let v144 = match s.apply(v139, v143) { Ok(v) => v, Err(e) => return Err(e) };
let v145 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v146 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v147 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v148 = match s.apply(v147, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v149 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v150 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v151 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v152 = match s.apply(v151, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v153 = match s.apply(v152, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v154 = match s.apply(v150, v153) { Ok(v) => v, Err(e) => return Err(e) };
let v155 = match s.apply(v149, v154) { Ok(v) => v, Err(e) => return Err(e) };
more_48_eo__24arith_5freduction_5fpred(s, v155, v148, v146, v5, v145, v2, v144, v138, v137)
}
pub(super) fn more_46_eo__24arith_5freduction_5fpred(s: &mut Store, v108: Term, v131: Term, v107: Term, v90: Term, v84: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let v132 = match s.apply(v108, v131) { Ok(v) => v, Err(e) => return Err(e) };
let v133 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v134 = match s.apply(v132, v133) { Ok(v) => v, Err(e) => return Err(e) };
let v135 = match s.apply(v107, v134) { Ok(v) => v, Err(e) => return Err(e) };
let v136 = match s.apply(v90, v135) { Ok(v) => v, Err(e) => return Err(e) };
let v137 = match s.apply(v84, v136) { Ok(v) => v, Err(e) => return Err(e) };
let v138 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v139 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v140 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v141 = match s.apply(v140, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v142 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v143 = match s.apply(v141, v142) { Ok(v) => v, Err(e) => return Err(e) };
more_47_eo__24arith_5freduction_5fpred(s, v139, v143, v2, v5, v138, v137)
}
pub(super) fn more_45_eo__24arith_5freduction_5fpred(s: &mut Store, v114: Term, v119: Term, v113: Term, v112: Term, v110: Term, v108: Term, v107: Term, v90: Term, v84: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let v120 = match s.apply(v114, v119) { Ok(v) => v, Err(e) => return Err(e) };
let v121 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v122 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v123 = match s.apply(v121, v122) { Ok(v) => v, Err(e) => return Err(e) };
let v124 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v125 = match s.apply(v123, v124) { Ok(v) => v, Err(e) => return Err(e) };
let v126 = match s.apply(v120, v125) { Ok(v) => v, Err(e) => return Err(e) };
let v127 = match s.apply(v113, v126) { Ok(v) => v, Err(e) => return Err(e) };
let v128 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v129 = match s.apply(v127, v128) { Ok(v) => v, Err(e) => return Err(e) };
let v130 = match s.apply(v112, v129) { Ok(v) => v, Err(e) => return Err(e) };
let v131 = match s.apply(v110, v130) { Ok(v) => v, Err(e) => return Err(e) };
more_46_eo__24arith_5freduction_5fpred(s, v108, v131, v107, v90, v84, v2, v5)
}
pub(super) fn more_44_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v107: Term, v90: Term, v84: Term) -> CheckResult<Term> {
let v108 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match s.apply(v109, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match s.apply(v111, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v116 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v117 = match s.apply(v116, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v118 = match s.apply(v117, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v119 = match s.apply(v115, v118) { Ok(v) => v, Err(e) => return Err(e) };
more_45_eo__24arith_5freduction_5fpred(s, v114, v119, v113, v112, v110, v108, v107, v90, v84, v2, v5)
}
pub(super) fn more_43_eo__24arith_5freduction_5fpred(s: &mut Store, v5: Term, v2: Term, v95: Term, v94: Term, v92: Term, v91: Term, v90: Term, v84: Term) -> CheckResult<Term> {
let v96 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.apply(v97, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match s.apply(v98, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v100 = match s.apply(v96, v99) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match s.apply(v95, v100) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.apply(v101, v102) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match s.apply(v94, v103) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.apply(v92, v104) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.apply(v105, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match s.apply(v91, v106) { Ok(v) => v, Err(e) => return Err(e) };
more_44_eo__24arith_5freduction_5fpred(s, v5, v2, v107, v90, v84)
}
pub(super) fn if_52_eo__24arith_5freduction_5fpred(s: &mut Store, condition: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v32 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.builtin_core(EvalOp::Eq, &[v2, v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match requires_42_eo__24arith_5freduction_5fpred(s, v33, v34, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v83)
}
Some(false) => {
let v84 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match s.apply(v86, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match s.apply(v87, v88) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.apply(v85, v89) { Ok(v) => v, Err(e) => return Err(e) };
let v91 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v94 = match s.apply(v93, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v95 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
more_43_eo__24arith_5freduction_5fpred(s, v5, v2, v95, v94, v92, v91, v90, v84)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_54_eo__24arith_5freduction_5fpred(s: &mut Store, v14: Term, v26: Term, v12: Term, v7: Term, v2: Term, v5: Term) -> CheckResult<Option<Term>> {
let v27 = match s.apply(v14, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v12, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v7, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.builtin_core(EvalOp::IsZ, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v195 = match if_52_eo__24arith_5freduction_5fpred(s, v31, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v196 = match s.apply(v30, v195) { Ok(v) => v, Err(e) => return Err(e) };
let v197 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v198 = match s.apply(v196, v197) { Ok(v) => v, Err(e) => return Err(e) };
let v199 = match s.apply(v29, v198) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v199))
}
pub(super) fn more_53_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v5: Term, v14: Term, v12: Term, v7: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo__2a) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_div_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v18, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v17, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v23, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v16, v25) { Ok(v) => v, Err(e) => return Err(e) };
more_54_eo__24arith_5freduction_5fpred(s, v14, v26, v12, v7, v2, v5)
}
pub(super) fn case_7_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_mod_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_mod_5ftotal) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo__2d) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_53_eo__24arith_5freduction_5fpred(s, v2, v5, v14, v12, v7)
}
#[inline(always)]
pub(super) fn try_7_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_mod_5ftotal) { case_7_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn cases_0_0_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_55_eo__24arith_5freduction_5fpred(s: &mut Store, v10: Term, v12: Term, v8: Term, v2: Term, v7: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v8, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo__24eoo_5f_2d_2e2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v14, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v7, v18) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v19))
}
pub(super) fn case_8_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_abs) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_abs) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24arith_5fmk_5fzero(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_55_eo__24arith_5freduction_5fpred(s, v10, v12, v8, v2, v7)
}
#[inline(always)]
pub(super) fn try_8_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_abs) { case_8_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn more_61_eo__24arith_5freduction_5fpred(s: &mut Store, v72: Term, v66: Term, v58: Term, v57: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v73 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match s.apply(v72, v73) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.apply(v66, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.apply(v58, v75) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.apply(v76, v77) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match s.apply(v57, v78) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.apply(v15, v79) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.apply(v80, v81) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.apply(v14, v82) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v83))
}
pub(super) fn more_60_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v60: Term, v59: Term, v58: Term, v57: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v61 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v61, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v63, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.apply(v60, v64) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.apply(v59, v65) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.apply(v69, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.apply(v68, v70) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match s.apply(v67, v71) { Ok(v) => v, Err(e) => return Err(e) };
more_61_eo__24arith_5freduction_5fpred(s, v72, v66, v58, v57, v15, v14)
}
pub(super) fn more_59_eo__24arith_5freduction_5fpred(s: &mut Store, v43: Term, v48: Term, v37: Term, v36: Term, v34: Term, v33: Term, v22: Term, v16: Term, v2: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v49 = match s.apply(v43, v48) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v37, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v36, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v34, v51) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v52, v53) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v33, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v22, v55) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v16, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
more_60_eo__24arith_5freduction_5fpred(s, v2, v60, v59, v58, v57, v15, v14)
}
pub(super) fn more_58_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v36: Term, v34: Term, v33: Term, v22: Term, v16: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v37 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v39, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v38, v42) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.constant(Constructor::eo__2b) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v44, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v46, v47) { Ok(v) => v, Err(e) => return Err(e) };
more_59_eo__24arith_5freduction_5fpred(s, v43, v48, v37, v36, v34, v33, v22, v16, v2, v15, v14)
}
pub(super) fn more_57_eo__24arith_5freduction_5fpred(s: &mut Store, v2: Term, v24: Term, v23: Term, v22: Term, v16: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v25 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v26, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v25, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v24, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v23, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_58_eo__24arith_5freduction_5fpred(s, v2, v36, v34, v33, v22, v16, v15, v14)
}
pub(super) fn more_56_eo__24arith_5freduction_5fpred(s: &mut Store, v8: Term, v12: Term, v4: Term, v2: Term) -> CheckResult<Option<Term>> {
let v13 = match s.apply(v8, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v4, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo__3d_3e) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v17, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
more_57_eo__24arith_5freduction_5fpred(s, v2, v24, v23, v22, v16, v15, v14)
}
pub(super) fn case_9_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__40purify) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v9, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_56_eo__24arith_5freduction_5fpred(s, v8, v12, v4, v2)
}
#[inline(always)]
pub(super) fn try_9_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_int_2elog2) { case_9_eo__24arith_5freduction_5fpred(s, a0) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24arith_5freduction_5fpred(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_reduction_pred"
pub fn eo__24arith_5freduction_5fpred(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5freduction_5fpred(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_0_eo__24arith_5frel_5finv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_1_eo__24arith_5frel_5finv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_2_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c_3d) { case_2_eo__24arith_5frel_5finv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_3_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_3_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e) { case_3_eo__24arith_5frel_5finv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_4_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_4_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e_3d) { case_4_eo__24arith_5frel_5finv(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5frel_5finv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5frel_5finv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24arith_5frel_5finv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24arith_5frel_5finv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24arith_5frel_5finv(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_rel_inv"
pub fn eo__24arith_5frel_5finv(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5frel_5finv(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_0_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_1_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_2_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_2_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_2_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_3_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_3_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c_3d) { case_3_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_4_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_4_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c_3d) { case_4_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_5_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_5_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c_3d) { case_5_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_6_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_6_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_6_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_7_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_7_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_7_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_0_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_8_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c_3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_8_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_8_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_rel_sum"
pub fn eo__24arith_5frel_5fsum(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5frel_5fsum(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_0_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_0_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_0_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_1_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_1_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_1_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_2_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_2_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e) { case_2_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_3_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_3_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_3_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_4_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_4_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3e) { case_4_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_5_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3c) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3e) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_5_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3c) { case_5_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_5_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$arith_rel_trichotomy"
pub fn eo__24arith_5frel_5ftrichotomy(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24arith_5frel_5ftrichotomy(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_0_eo__24assoc_5fnil_5fnth(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v6 { return Ok(None); }
Ok(Some(Next::Done(v5)))
}
pub(super) fn case_1_eo__24assoc_5fnil_5fnth(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Add, &[a2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([a0, v2, v7])))
}
pub(super) fn step_eo__24assoc_5fnil_5fnth(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24assoc_5fnil_5fnth(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24assoc_5fnil_5fnth(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24assoc_5fnil_5fnth(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24assoc_5fnil_5fnth(s, a0, a1, a2) {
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
// EO program "$assoc_nil_nth"
pub fn eo__24assoc_5fnil_5fnth(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(14), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24assoc_5fnil_5fnth(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(14), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24assoc_5fnil_5fnth_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v7)))
}
pub(super) fn case_1_eo__24assoc_5fnil_5fnth_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Add, &[a2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([a0, v2, v7])))
}
pub(super) fn step_eo__24assoc_5fnil_5fnth_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24assoc_5fnil_5fnth_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24assoc_5fnil_5fnth_5ftype(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24assoc_5fnil_5fnth_5ftype(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24assoc_5fnil_5fnth_5ftype(s, a0, a1, a2) {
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
// EO program "$assoc_nil_nth_type"
pub fn eo__24assoc_5fnil_5fnth_5ftype(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(15), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24assoc_5fnil_5fnth_5ftype(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(15), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn more_0_eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, v16: Term, v17: Term) -> CheckResult<Option<Term>> {
let v18 = match s.apply(v16, v17) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v18))
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_and) { case_0_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_or) { case_1_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_xor) { case_2_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_3_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_3_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__3d) { case_3_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitblast_binary_app"
pub fn eo__24bv_5fbitblast_5fbinary_5fapp(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$bv_bitblast_apply_binary"
pub fn eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(16), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fapply_5fbinary(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(16), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fbitblast_5fapply_5fbinary(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fapply_5fbinary(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fapply_5fbinary(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fapply_5fbinary(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24bv_5fbitblast_5fbinary_5fapp(s, a0, v5, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24bv_5fbitblast_5fapply_5fbinary(s, a0, v2, v9) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fbitblast_5fapply_5fbinary(s, v16, v17)
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$bv_bitblast_apply_ite"
pub fn eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(17), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fapply_5fite(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(17), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fbitblast_5fapply_5fite(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fapply_5fite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fapply_5fite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fbitblast_5fapply_5fite(s, v17, v12, v14, a0, v2, v9)
}
pub(super) fn more_0_eo__24bv_5fbitblast_5fapply_5fite(s: &mut Store, v17: Term, v12: Term, v14: Term, a0: Term, v2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v14, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24bv_5fbitblast_5fapply_5fite(s, a0, v2, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v19, v20) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v21))
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fapply_5funary(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
// EO program "$bv_bitblast_apply_unary"
pub fn eo__24bv_5fbitblast_5fapply_5funary(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(18), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fapply_5funary(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(18), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fapply_5funary(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fbitblast_5fapply_5funary(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fapply_5funary(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fapply_5funary(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fapply_5funary(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fapply_5funary(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitblast_5fapply_5funary(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v11))
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
Ok(Some(a1))
}
// EO program "$bv_bitblast_concat"
pub fn eo__24bv_5fbitblast_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(20), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fconcat(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(20), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fbitblast_5fconcat(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5fconcat(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fbitblast_5fconcat(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fconcat(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fbitblast_5fconcat(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fhead(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5fhead(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fbitblast_5fhead(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fhead(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5fhead(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitblast_head"
pub fn eo__24bv_5fbitblast_5fhead(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitblast_5fhead(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
// EO program "$bv_bitblast_prefix"
pub fn eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(22), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fprefix(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(22), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_2_eo__24bv_5fbitblast_5fprefix(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fprefix(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fbitblast_5fprefix(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fbitblast_5fprefix(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_2_eo__24bv_5fbitblast_5fprefix(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Add, &[a0, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fbitblast_5fprefix(s, v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
pub(super) fn more_0_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, v27: Term, v23: Term, v21: Term, v20: Term) -> CheckResult<Term> {
let v28 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v27, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v23, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v21, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v31, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v20, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v34)
}
pub(super) fn if_1_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, condition: Term, v5: Term, v13: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v16 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v16, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v22, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v24, v26) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fbitblast_5fslt_5fimpl(s, v27, v23, v21, v20)
}
Some(false) => {
let v35 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v37, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v40, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v36, v42) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v43)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_2_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a2: Term, v5: Term, v13: Term) -> CheckResult<Option<Term>> {
let v44 = match if_1_eo__24bv_5fbitblast_5fslt_5fimpl(s, a2, v5, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v44))
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v7 { return Ok(None); }
let v8 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v15 { return Ok(None); }
more_2_eo__24bv_5fbitblast_5fslt_5fimpl(s, a2, v5, v13)
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fbitblast_5fslt_5fimpl(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn more_5_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, v41: Term, v30: Term) -> CheckResult<Option<Term>> {
let v42 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v41, v42) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v30, v43) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v44))
}
pub(super) fn more_4_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, v14: Term, v29: Term, v5: Term, v12: Term) -> CheckResult<Option<Term>> {
let v30 = match s.apply(v14, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v34, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v37, v38) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v33, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v31, v40) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24bv_5fbitblast_5fslt_5fimpl(s, v41, v30)
}
pub(super) fn more_0_eo__24bv_5fbitblast_5fult(s: &mut Store, v5: Term, v12: Term, v25: Term, v24: Term) -> CheckResult<Term> {
let v26 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v25, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v29, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v24, v31) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v32)
}
pub(super) fn if_1_eo__24bv_5fbitblast_5fult(s: &mut Store, condition: Term, v5: Term, v12: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v14 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v15, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v20, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v18, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v14, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fbitblast_5fult(s, v5, v12, v25, v24)
}
Some(false) => {
let v33 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v33, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v38, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v41)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_1_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, v27: Term, v29: Term, v12: Term, v26: Term, v25: Term, v2: Term, v9: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v30 = match s.apply(v27, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v32, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v30, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v26, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v36, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v25, v38) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v9, v39])))
}
pub(super) fn more_0_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, v17: Term, v12: Term, v15: Term, a2: Term, v14: Term, v5: Term, v2: Term, v9: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v15, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v21, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v19, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v14, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fbitblast_5fult_5frec(s, v27, v29, v12, v26, v25, v2, v9)
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fbitblast_5fult_5frec(s, v17, v12, v15, a2, v14, v5, v2, v9)
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fbitblast_5fult_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
Ok(Some(Next::Done(a2)))
}
pub(super) fn step_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fult_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fult_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fbitblast_5fult_5frec(s, a0, a1, a2) {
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
// EO program "$bv_bitblast_ult_rec"
pub fn eo__24bv_5fbitblast_5fult_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(27), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fult_5frec(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(27), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fult(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v42 = match if_1_eo__24bv_5fbitblast_5fult(s, a2, v5, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match eo__24bv_5fbitblast_5fult_5frec(s, v2, v9, v42) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v43))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5fult(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fbitblast_5fult(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fult(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5fult(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitblast_ult"
pub fn eo__24bv_5fbitblast_5fult(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitblast_5fult(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn more_3_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, v17: Term, v12: Term, v15: Term, v2: Term, v9: Term, a2: Term, v14: Term, v5: Term) -> CheckResult<Option<Term>> {
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v15, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_list(EvalOp::ListRev, &[v21, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.builtin_list(EvalOp::ListRev, &[v23, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24bv_5fbitblast_5fult(s, v22, v24, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v20, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v26, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v19, v28) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24bv_5fbitblast_5fslt_5fimpl(s, v14, v29, v5, v12)
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fbitblast_5fslt_5fimpl(s, v17, v12, v15, v2, v9, a2, v14, v5)
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fbitblast_5fslt_5fimpl(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5fslt_5fimpl(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fbitblast_5fslt_5fimpl(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitblast_slt_impl"
pub fn eo__24bv_5fbitblast_5fslt_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitblast_5fslt_5fimpl(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_2_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Add, &[a0, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Add, &[a1, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v8, v10, v2])))
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.head_is(a2, 2, Constructor::eo__40from_5fbools) { case_2_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v1)))
}
pub(super) fn case_1_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::Add, &[a1, v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24bv_5fbitblast_5fprefix(s, v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v3)))
}
pub(super) fn step_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2) {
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
// EO program "$bv_bitblast_subsequence"
pub fn eo__24bv_5fbitblast_5fsubsequence(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(24), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fbitblast_5fsubsequence(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(24), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24bv_5fbitblast_5ftail(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitblast_5ftail(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fbitblast_5ftail(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitblast_5ftail(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitblast_5ftail(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitblast_tail"
pub fn eo__24bv_5fbitblast_5ftail(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitblast_5ftail(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fbitwidth(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fbitwidth(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_0_eo__24bv_5fbitwidth(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fbitwidth(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fbitwidth(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_bitwidth"
pub fn eo__24bv_5fbitwidth(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fbitwidth(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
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
pub(super) fn try_0_eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, a1) } else { Ok(None) }
}
// EO program "$bv_const_to_bitlist_rec"
pub fn eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(29), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(29), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fconst_5fto_5fbitlist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Extract, &[a0, v5, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(1u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Eq, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a3, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn more_2_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, v41: Term, v12: Term, v39: Term, a2: Term, v38: Term, a3: Term, v2: Term, v9: Term, v37: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v42 = match s.apply(v41, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v39, v42) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v43, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v38, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v9, v37, v46])))
}
pub(super) fn more_1_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, v29: Term, a2: Term, v28: Term, v23: Term, v22: Term, v5: Term, v12: Term, a3: Term, v2: Term, v9: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v30 = match s.apply(v29, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v30, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v28, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v23, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v34, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v22, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v40, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v41, v12, v39, a2, v38, a3, v2, v9, v37)
}
pub(super) fn more_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, v17: Term, v12: Term, v16: Term, v14: Term, v5: Term, a2: Term, a3: Term, v2: Term, v9: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v16, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v14, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v26, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v24, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v29, a2, v28, v23, v22, v5, v12, a3, v2, v9)
}
pub(super) fn case_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v17, v12, v16, v14, v5, a2, a3, v2, v9)
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_1_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_list(EvalOp::ListRev, &[v4, a3]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v3, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v6)))
}
pub(super) fn step_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Next<[Term; 4]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, a1, a2, a3) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_ripple_carry_adder_2"
pub fn eo__24bv_5fripple_5fcarry_5fadder_5f2(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(47), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(47), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24pair_5fsecond(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_0_eo__24pair_5fsecond(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40pair) { case_0_eo__24pair_5fsecond(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24pair_5fsecond(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24pair_5fsecond(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$pair_second"
pub fn eo__24pair_5fsecond(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24pair_5fsecond(s, a0);
s.leave();
result
}
pub(super) fn more_27_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v335: Term, v337: Term, v338: Term, v231: Term, v283: Term, v171: Term, a0: Term, v163: Term) -> CheckResult<Option<Term>> {
let v339 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v340 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v335, v337, v338, v339) { Ok(v) => v, Err(e) => return Err(e) };
let v341 = match eo__24pair_5fsecond(s, v340) { Ok(v) => v, Err(e) => return Err(e) };
let v342 = match eo__24bv_5fbitblast_5fapply_5fite(s, v231, v283, v341) { Ok(v) => v, Err(e) => return Err(e) };
let v343 = match eo__24bv_5fbitblast_5fapply_5fite(s, v171, a0, v342) { Ok(v) => v, Err(e) => return Err(e) };
let v344 = match s.apply(v163, v343) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v344))
}
pub(super) fn more_26_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v325: Term, v326: Term, v322: Term, v321: Term, a2: Term, a1: Term, v231: Term, v283: Term, v171: Term, a0: Term, v163: Term) -> CheckResult<Option<Term>> {
let v327 = match s.apply(v325, v326) { Ok(v) => v, Err(e) => return Err(e) };
let v328 = match s.apply(v322, v327) { Ok(v) => v, Err(e) => return Err(e) };
let v329 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v330 = match s.apply(v328, v329) { Ok(v) => v, Err(e) => return Err(e) };
let v331 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v332 = match s.apply(v330, v331) { Ok(v) => v, Err(e) => return Err(e) };
let v333 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v334 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v321, a2, v332, v333) { Ok(v) => v, Err(e) => return Err(e) };
let v335 = match eo__24pair_5fsecond(s, v334) { Ok(v) => v, Err(e) => return Err(e) };
let v336 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v337 = match eo__24bv_5fbitblast_5fapply_5funary(s, v336, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v338 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_27_eo__24bv_5fdiv_5fmod_5fimpl(s, v335, v337, v338, v231, v283, v171, a0, v163)
}
pub(super) fn case_0_eo__24pair_5ffirst(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24pair_5ffirst(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40pair) { case_0_eo__24pair_5ffirst(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24pair_5ffirst(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24pair_5ffirst(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$pair_first"
pub fn eo__24pair_5ffirst(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24pair_5ffirst(s, a0);
s.leave();
result
}
pub(super) fn case_1_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if a2 != a0 { return Ok(None); }
let v0 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.apply(v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$bv_div_mod_impl"
pub fn eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(30), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(30), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a3, 2, Constructor::eo__40_40TypedList_2econs) { case_2_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_2_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitblast_5fapply_5funary(s, v9, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24pair_5ffirst(s, v13) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fdiv_5fmod_5fimpl(s, v8, v14, a0, a1, a2, v2, v7)
}
pub(super) fn more_25_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v314: Term, v311: Term, a1: Term, a2: Term, v2: Term, v289: Term, v307: Term, v288: Term, a0: Term, v231: Term, v283: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v315 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v316 = match s.apply(v314, v315) { Ok(v) => v, Err(e) => return Err(e) };
let v317 = match eo__24bv_5fbitblast_5fconcat(s, v311, v316) { Ok(v) => v, Err(e) => return Err(e) };
let v318 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v317, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v319 = match eo__24pair_5fsecond(s, v318) { Ok(v) => v, Err(e) => return Err(e) };
let v320 = match eo__24bv_5fbitblast_5fsubsequence(s, v289, v307, v319) { Ok(v) => v, Err(e) => return Err(e) };
let v321 = match eo__24bv_5fbitblast_5fconcat(s, v288, v320) { Ok(v) => v, Err(e) => return Err(e) };
let v322 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v323 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v324 = match eo__24bv_5fbitblast_5fhead(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v325 = match s.apply(v323, v324) { Ok(v) => v, Err(e) => return Err(e) };
let v326 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_26_eo__24bv_5fdiv_5fmod_5fimpl(s, v325, v326, v322, v321, a2, a1, v231, v283, v171, a0, v163)
}
pub(super) fn more_24_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v290: Term, v302: Term, a0: Term, a1: Term, a2: Term, v2: Term, v289: Term, v288: Term, v231: Term, v283: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v303 = match s.builtin_list(EvalOp::ListLength, &[v290, v302]) { Ok(v) => v, Err(e) => return Err(e) };
let v304 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v305 = match s.builtin_core(EvalOp::Add, &[v303, v304]) { Ok(v) => v, Err(e) => return Err(e) };
let v306 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v307 = match s.builtin_core(EvalOp::Add, &[v305, v306]) { Ok(v) => v, Err(e) => return Err(e) };
let v308 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v309 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v310 = match s.builtin_list(EvalOp::ListLength, &[v309, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v311 = match eo__24bv_5fbitblast_5fsubsequence(s, v308, v310, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v312 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v313 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v314 = match s.apply(v312, v313) { Ok(v) => v, Err(e) => return Err(e) };
more_25_eo__24bv_5fdiv_5fmod_5fimpl(s, v314, v311, a1, a2, v2, v289, v307, v288, a0, v231, v283, v171, v163)
}
pub(super) fn more_23_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, a1: Term, a2: Term, v2: Term, v290: Term, v289: Term, v288: Term, v231: Term, v283: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v291 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v292 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v293 = match s.builtin_list(EvalOp::ListLength, &[v292, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v294 = match eo__24bv_5fbitblast_5fsubsequence(s, v291, v293, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v295 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v296 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v297 = match s.apply(v295, v296) { Ok(v) => v, Err(e) => return Err(e) };
let v298 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v299 = match s.apply(v297, v298) { Ok(v) => v, Err(e) => return Err(e) };
let v300 = match eo__24bv_5fbitblast_5fconcat(s, v294, v299) { Ok(v) => v, Err(e) => return Err(e) };
let v301 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v300, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v302 = match eo__24pair_5fsecond(s, v301) { Ok(v) => v, Err(e) => return Err(e) };
more_24_eo__24bv_5fdiv_5fmod_5fimpl(s, v290, v302, a0, a1, a2, v2, v289, v288, v231, v283, v171, v163)
}
pub(super) fn more_22_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v278: Term, v269: Term, a2: Term, a0: Term, a1: Term, v2: Term, v231: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v279 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v280 = match s.apply(v278, v279) { Ok(v) => v, Err(e) => return Err(e) };
let v281 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v282 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v269, a2, v280, v281) { Ok(v) => v, Err(e) => return Err(e) };
let v283 = match eo__24pair_5fsecond(s, v282) { Ok(v) => v, Err(e) => return Err(e) };
let v284 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v285 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v286 = match s.apply(v284, v285) { Ok(v) => v, Err(e) => return Err(e) };
let v287 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v288 = match s.apply(v286, v287) { Ok(v) => v, Err(e) => return Err(e) };
let v289 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v290 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
more_23_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, a1, a2, v2, v290, v289, v288, v231, v283, v171, v163)
}
pub(super) fn more_21_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v266: Term, v237: Term, v255: Term, v236: Term, a0: Term, a2: Term, a1: Term, v2: Term, v231: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v267 = match eo__24pair_5fsecond(s, v266) { Ok(v) => v, Err(e) => return Err(e) };
let v268 = match eo__24bv_5fbitblast_5fsubsequence(s, v237, v255, v267) { Ok(v) => v, Err(e) => return Err(e) };
let v269 = match eo__24bv_5fbitblast_5fconcat(s, v236, v268) { Ok(v) => v, Err(e) => return Err(e) };
let v270 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v271 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v272 = match eo__24bv_5fbitblast_5fhead(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v273 = match s.apply(v271, v272) { Ok(v) => v, Err(e) => return Err(e) };
let v274 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v275 = match s.apply(v273, v274) { Ok(v) => v, Err(e) => return Err(e) };
let v276 = match s.apply(v270, v275) { Ok(v) => v, Err(e) => return Err(e) };
let v277 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v278 = match s.apply(v276, v277) { Ok(v) => v, Err(e) => return Err(e) };
more_22_eo__24bv_5fdiv_5fmod_5fimpl(s, v278, v269, a2, a0, a1, v2, v231, v171, v163)
}
pub(super) fn more_20_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v253: Term, v254: Term, a0: Term, a1: Term, a2: Term, v2: Term, v237: Term, v236: Term, v231: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v255 = match s.builtin_core(EvalOp::Add, &[v253, v254]) { Ok(v) => v, Err(e) => return Err(e) };
let v256 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v257 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v258 = match s.builtin_list(EvalOp::ListLength, &[v257, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v259 = match eo__24bv_5fbitblast_5fsubsequence(s, v256, v258, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v260 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v261 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v262 = match s.apply(v260, v261) { Ok(v) => v, Err(e) => return Err(e) };
let v263 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v264 = match s.apply(v262, v263) { Ok(v) => v, Err(e) => return Err(e) };
let v265 = match eo__24bv_5fbitblast_5fconcat(s, v259, v264) { Ok(v) => v, Err(e) => return Err(e) };
let v266 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v265, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_21_eo__24bv_5fdiv_5fmod_5fimpl(s, v266, v237, v255, v236, a0, a2, a1, v2, v231, v171, v163)
}
pub(super) fn more_19_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v242: Term, a1: Term, a2: Term, v2: Term, v238: Term, a0: Term, v237: Term, v236: Term, v231: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v243 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v244 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v245 = match s.apply(v243, v244) { Ok(v) => v, Err(e) => return Err(e) };
let v246 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v247 = match s.apply(v245, v246) { Ok(v) => v, Err(e) => return Err(e) };
let v248 = match eo__24bv_5fbitblast_5fconcat(s, v242, v247) { Ok(v) => v, Err(e) => return Err(e) };
let v249 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v248, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v250 = match eo__24pair_5fsecond(s, v249) { Ok(v) => v, Err(e) => return Err(e) };
let v251 = match s.builtin_list(EvalOp::ListLength, &[v238, v250]) { Ok(v) => v, Err(e) => return Err(e) };
let v252 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v253 = match s.builtin_core(EvalOp::Add, &[v251, v252]) { Ok(v) => v, Err(e) => return Err(e) };
let v254 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
more_20_eo__24bv_5fdiv_5fmod_5fimpl(s, v253, v254, a0, a1, a2, v2, v237, v236, v231, v171, v163)
}
pub(super) fn more_18_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v172: Term, v230: Term, a0: Term, a1: Term, a2: Term, v2: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v231 = match s.apply(v172, v230) { Ok(v) => v, Err(e) => return Err(e) };
let v232 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v233 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v234 = match s.apply(v232, v233) { Ok(v) => v, Err(e) => return Err(e) };
let v235 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v236 = match s.apply(v234, v235) { Ok(v) => v, Err(e) => return Err(e) };
let v237 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v238 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v239 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v240 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v241 = match s.builtin_list(EvalOp::ListLength, &[v240, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v242 = match eo__24bv_5fbitblast_5fsubsequence(s, v239, v241, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_19_eo__24bv_5fdiv_5fmod_5fimpl(s, v242, a1, a2, v2, v238, a0, v237, v236, v231, v171, v163)
}
pub(super) fn more_17_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v217: Term, v218: Term, v210: Term, a2: Term, a1: Term, v172: Term, a0: Term, v2: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v219 = match s.apply(v217, v218) { Ok(v) => v, Err(e) => return Err(e) };
let v220 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v221 = match s.apply(v219, v220) { Ok(v) => v, Err(e) => return Err(e) };
let v222 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v223 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v210, a2, v221, v222) { Ok(v) => v, Err(e) => return Err(e) };
let v224 = match eo__24pair_5fsecond(s, v223) { Ok(v) => v, Err(e) => return Err(e) };
let v225 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v226 = match eo__24bv_5fbitblast_5fapply_5funary(s, v225, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v227 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v228 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v229 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v224, v226, v227, v228) { Ok(v) => v, Err(e) => return Err(e) };
let v230 = match eo__24pair_5ffirst(s, v229) { Ok(v) => v, Err(e) => return Err(e) };
more_18_eo__24bv_5fdiv_5fmod_5fimpl(s, v172, v230, a0, a1, a2, v2, v171, v163)
}
pub(super) fn more_16_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v206: Term, a1: Term, a2: Term, v2: Term, v178: Term, v196: Term, v177: Term, a0: Term, v172: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v207 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v206, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v208 = match eo__24pair_5fsecond(s, v207) { Ok(v) => v, Err(e) => return Err(e) };
let v209 = match eo__24bv_5fbitblast_5fsubsequence(s, v178, v196, v208) { Ok(v) => v, Err(e) => return Err(e) };
let v210 = match eo__24bv_5fbitblast_5fconcat(s, v177, v209) { Ok(v) => v, Err(e) => return Err(e) };
let v211 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v212 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v213 = match eo__24bv_5fbitblast_5fhead(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v214 = match s.apply(v212, v213) { Ok(v) => v, Err(e) => return Err(e) };
let v215 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v216 = match s.apply(v214, v215) { Ok(v) => v, Err(e) => return Err(e) };
let v217 = match s.apply(v211, v216) { Ok(v) => v, Err(e) => return Err(e) };
let v218 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_17_eo__24bv_5fdiv_5fmod_5fimpl(s, v217, v218, v210, a2, a1, v172, a0, v2, v171, v163)
}
pub(super) fn more_15_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v194: Term, a0: Term, a1: Term, a2: Term, v2: Term, v178: Term, v177: Term, v172: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v195 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v196 = match s.builtin_core(EvalOp::Add, &[v194, v195]) { Ok(v) => v, Err(e) => return Err(e) };
let v197 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v198 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v199 = match s.builtin_list(EvalOp::ListLength, &[v198, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v200 = match eo__24bv_5fbitblast_5fsubsequence(s, v197, v199, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v201 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v202 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v203 = match s.apply(v201, v202) { Ok(v) => v, Err(e) => return Err(e) };
let v204 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v205 = match s.apply(v203, v204) { Ok(v) => v, Err(e) => return Err(e) };
let v206 = match eo__24bv_5fbitblast_5fconcat(s, v200, v205) { Ok(v) => v, Err(e) => return Err(e) };
more_16_eo__24bv_5fdiv_5fmod_5fimpl(s, v206, a1, a2, v2, v178, v196, v177, a0, v172, v171, v163)
}
pub(super) fn more_14_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v180: Term, v182: Term, a0: Term, a1: Term, a2: Term, v2: Term, v179: Term, v178: Term, v177: Term, v172: Term, v171: Term, v163: Term) -> CheckResult<Option<Term>> {
let v183 = match eo__24bv_5fbitblast_5fsubsequence(s, v180, v182, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v184 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v185 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v186 = match s.apply(v184, v185) { Ok(v) => v, Err(e) => return Err(e) };
let v187 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v188 = match s.apply(v186, v187) { Ok(v) => v, Err(e) => return Err(e) };
let v189 = match eo__24bv_5fbitblast_5fconcat(s, v183, v188) { Ok(v) => v, Err(e) => return Err(e) };
let v190 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v189, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v191 = match eo__24pair_5fsecond(s, v190) { Ok(v) => v, Err(e) => return Err(e) };
let v192 = match s.builtin_list(EvalOp::ListLength, &[v179, v191]) { Ok(v) => v, Err(e) => return Err(e) };
let v193 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v194 = match s.builtin_core(EvalOp::Add, &[v192, v193]) { Ok(v) => v, Err(e) => return Err(e) };
more_15_eo__24bv_5fdiv_5fmod_5fimpl(s, v194, a0, a1, a2, v2, v178, v177, v172, v171, v163)
}
pub(super) fn more_13_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v164: Term, v170: Term, a0: Term, a1: Term, a2: Term, v2: Term, v163: Term) -> CheckResult<Option<Term>> {
let v171 = match s.apply(v164, v170) { Ok(v) => v, Err(e) => return Err(e) };
let v172 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v173 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v174 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v175 = match s.apply(v173, v174) { Ok(v) => v, Err(e) => return Err(e) };
let v176 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v177 = match s.apply(v175, v176) { Ok(v) => v, Err(e) => return Err(e) };
let v178 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v179 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v180 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v181 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v182 = match s.builtin_list(EvalOp::ListLength, &[v181, a0]) { Ok(v) => v, Err(e) => return Err(e) };
more_14_eo__24bv_5fdiv_5fmod_5fimpl(s, v180, v182, a0, a1, a2, v2, v179, v178, v177, v172, v171, v163)
}
pub(super) fn more_12_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v126: Term, v158: Term, v121: Term, v15: Term, a2: Term, v7: Term, a1: Term, a0: Term, v2: Term) -> CheckResult<Option<Term>> {
let v159 = match eo__24bv_5fbitblast_5fconcat(s, v126, v158) { Ok(v) => v, Err(e) => return Err(e) };
let v160 = match eo__24bv_5fbitblast_5ftail(s, v159) { Ok(v) => v, Err(e) => return Err(e) };
let v161 = match s.apply(v121, v160) { Ok(v) => v, Err(e) => return Err(e) };
let v162 = match eo__24bv_5fbitblast_5fapply_5fite(s, v15, a2, v161) { Ok(v) => v, Err(e) => return Err(e) };
let v163 = match s.apply(v7, v162) { Ok(v) => v, Err(e) => return Err(e) };
let v164 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v165 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v166 = match eo__24bv_5fbitblast_5fapply_5funary(s, v165, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v167 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v168 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v169 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a0, v166, v167, v168) { Ok(v) => v, Err(e) => return Err(e) };
let v170 = match eo__24pair_5ffirst(s, v169) { Ok(v) => v, Err(e) => return Err(e) };
more_13_eo__24bv_5fdiv_5fmod_5fimpl(s, v164, v170, a0, a1, a2, v2, v163)
}
pub(super) fn more_11_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, v146: Term, a1: Term, a2: Term, v2: Term, v127: Term, v145: Term, v126: Term, v121: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v147 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v148 = match s.builtin_list(EvalOp::ListLength, &[v147, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v149 = match eo__24bv_5fbitblast_5fsubsequence(s, v146, v148, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v150 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v151 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v152 = match s.apply(v150, v151) { Ok(v) => v, Err(e) => return Err(e) };
let v153 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v154 = match s.apply(v152, v153) { Ok(v) => v, Err(e) => return Err(e) };
let v155 = match eo__24bv_5fbitblast_5fconcat(s, v149, v154) { Ok(v) => v, Err(e) => return Err(e) };
let v156 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v155, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v157 = match eo__24pair_5ffirst(s, v156) { Ok(v) => v, Err(e) => return Err(e) };
let v158 = match eo__24bv_5fbitblast_5fsubsequence(s, v127, v145, v157) { Ok(v) => v, Err(e) => return Err(e) };
more_12_eo__24bv_5fdiv_5fmod_5fimpl(s, v126, v158, v121, v15, a2, v7, a1, a0, v2)
}
pub(super) fn more_10_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v133: Term, v134: Term, v132: Term, a1: Term, a2: Term, v2: Term, v128: Term, a0: Term, v127: Term, v126: Term, v121: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v135 = match s.apply(v133, v134) { Ok(v) => v, Err(e) => return Err(e) };
let v136 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v137 = match s.apply(v135, v136) { Ok(v) => v, Err(e) => return Err(e) };
let v138 = match eo__24bv_5fbitblast_5fconcat(s, v132, v137) { Ok(v) => v, Err(e) => return Err(e) };
let v139 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v138, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v140 = match eo__24pair_5ffirst(s, v139) { Ok(v) => v, Err(e) => return Err(e) };
let v141 = match s.builtin_list(EvalOp::ListLength, &[v128, v140]) { Ok(v) => v, Err(e) => return Err(e) };
let v142 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v143 = match s.builtin_core(EvalOp::Add, &[v141, v142]) { Ok(v) => v, Err(e) => return Err(e) };
let v144 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v145 = match s.builtin_core(EvalOp::Add, &[v143, v144]) { Ok(v) => v, Err(e) => return Err(e) };
let v146 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_11_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, v146, a1, a2, v2, v127, v145, v126, v121, v15, v7)
}
pub(super) fn more_9_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v122: Term, a0: Term, a1: Term, a2: Term, v2: Term, v121: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v123 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v124 = match s.apply(v122, v123) { Ok(v) => v, Err(e) => return Err(e) };
let v125 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v126 = match s.apply(v124, v125) { Ok(v) => v, Err(e) => return Err(e) };
let v127 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v128 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v129 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v130 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v131 = match s.builtin_list(EvalOp::ListLength, &[v130, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v132 = match eo__24bv_5fbitblast_5fsubsequence(s, v129, v131, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v133 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v134 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
more_10_eo__24bv_5fdiv_5fmod_5fimpl(s, v133, v134, v132, a1, a2, v2, v128, a0, v127, v126, v121, v15, v7)
}
pub(super) fn more_8_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v109: Term, v110: Term, v106: Term, a1: Term, a2: Term, v2: Term, v84: Term, v102: Term, v83: Term, v78: Term, v16: Term, a0: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v111 = match s.apply(v109, v110) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match eo__24bv_5fbitblast_5fconcat(s, v106, v111) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v112, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match eo__24pair_5ffirst(s, v113) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match eo__24bv_5fbitblast_5fsubsequence(s, v84, v102, v114) { Ok(v) => v, Err(e) => return Err(e) };
let v116 = match eo__24bv_5fbitblast_5fconcat(s, v83, v115) { Ok(v) => v, Err(e) => return Err(e) };
let v117 = match eo__24bv_5fbitblast_5fhead(s, v116) { Ok(v) => v, Err(e) => return Err(e) };
let v118 = match s.apply(v78, v117) { Ok(v) => v, Err(e) => return Err(e) };
let v119 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v120 = match s.apply(v118, v119) { Ok(v) => v, Err(e) => return Err(e) };
let v121 = match s.apply(v16, v120) { Ok(v) => v, Err(e) => return Err(e) };
let v122 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
more_9_eo__24bv_5fdiv_5fmod_5fimpl(s, v122, a0, a1, a2, v2, v121, v15, v7)
}
pub(super) fn more_7_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v98: Term, a0: Term, a1: Term, a2: Term, v2: Term, v84: Term, v83: Term, v78: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v99 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v100 = match s.builtin_core(EvalOp::Add, &[v98, v99]) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match s.builtin_core(EvalOp::Add, &[v100, v101]) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.builtin_list(EvalOp::ListLength, &[v104, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match eo__24bv_5fbitblast_5fsubsequence(s, v103, v105, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.apply(v107, v108) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
more_8_eo__24bv_5fdiv_5fmod_5fimpl(s, v109, v110, v106, a1, a2, v2, v84, v102, v83, v78, v16, a0, v15, v7)
}
pub(super) fn more_6_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, v86: Term, a1: Term, a2: Term, v2: Term, v85: Term, v84: Term, v83: Term, v78: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v87 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v88 = match s.builtin_list(EvalOp::ListLength, &[v87, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match eo__24bv_5fbitblast_5fsubsequence(s, v86, v88, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v91 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match s.apply(v90, v91) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v94 = match s.apply(v92, v93) { Ok(v) => v, Err(e) => return Err(e) };
let v95 = match eo__24bv_5fbitblast_5fconcat(s, v89, v94) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v95, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match eo__24pair_5ffirst(s, v96) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.builtin_list(EvalOp::ListLength, &[v85, v97]) { Ok(v) => v, Err(e) => return Err(e) };
more_7_eo__24bv_5fdiv_5fmod_5fimpl(s, v98, a0, a1, a2, v2, v84, v83, v78, v16, v15, v7)
}
pub(super) fn more_5_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v70: Term, v72: Term, v73: Term, v74: Term, v18: Term, v17: Term, a0: Term, a1: Term, a2: Term, v2: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v75 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v70, v72, v73, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match eo__24pair_5ffirst(s, v75) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.apply(v18, v76) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match s.apply(v17, v77) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.apply(v79, v80) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v83 = match s.apply(v81, v82) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, v86, a1, a2, v2, v85, v84, v83, v78, v16, v15, v7)
}
pub(super) fn more_4_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v57: Term, v62: Term, v56: Term, a2: Term, a1: Term, v18: Term, v17: Term, a0: Term, v2: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v63 = match s.apply(v57, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.apply(v63, v64) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.apply(v65, v66) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v56, a2, v67, v68) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match eo__24pair_5fsecond(s, v69) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match eo__24bv_5fbitblast_5fapply_5funary(s, v71, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24bv_5fdiv_5fmod_5fimpl(s, v70, v72, v73, v74, v18, v17, a0, a1, a2, v2, v16, v15, v7)
}
pub(super) fn more_3_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v49: Term, v50: Term, v46: Term, a1: Term, a2: Term, v2: Term, v24: Term, v42: Term, v23: Term, a0: Term, v18: Term, v17: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v51 = match s.apply(v49, v50) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match eo__24bv_5fbitblast_5fconcat(s, v46, v51) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v52, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match eo__24pair_5fsecond(s, v53) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match eo__24bv_5fbitblast_5fsubsequence(s, v24, v42, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match eo__24bv_5fbitblast_5fconcat(s, v23, v55) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24bv_5fbitblast_5fhead(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v58, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.apply(v60, v61) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24bv_5fdiv_5fmod_5fimpl(s, v57, v62, v56, a2, a1, v18, v17, a0, v2, v16, v15, v7)
}
pub(super) fn more_2_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v38: Term, a0: Term, a1: Term, a2: Term, v2: Term, v24: Term, v23: Term, v18: Term, v17: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v39 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.builtin_core(EvalOp::Add, &[v38, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.builtin_core(EvalOp::Add, &[v40, v41]) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.builtin_list(EvalOp::ListLength, &[v44, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match eo__24bv_5fbitblast_5fsubsequence(s, v43, v45, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v47, v48) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fdiv_5fmod_5fimpl(s, v49, v50, v46, a1, a2, v2, v24, v42, v23, a0, v18, v17, v16, v15, v7)
}
pub(super) fn more_1_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, a0: Term, v26: Term, a1: Term, a2: Term, v2: Term, v25: Term, v24: Term, v23: Term, v18: Term, v17: Term, v16: Term, v15: Term, v7: Term) -> CheckResult<Option<Term>> {
let v27 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListLength, &[v27, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match eo__24bv_5fbitblast_5fsubsequence(s, v26, v28, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v30, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v32, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match eo__24bv_5fbitblast_5fconcat(s, v29, v34) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v35, a1, a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24pair_5fsecond(s, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.builtin_list(EvalOp::ListLength, &[v25, v37]) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fdiv_5fmod_5fimpl(s, v38, a0, a1, a2, v2, v24, v23, v18, v17, v16, v15, v7)
}
pub(super) fn more_0_eo__24bv_5fdiv_5fmod_5fimpl(s: &mut Store, v8: Term, v14: Term, a0: Term, a1: Term, a2: Term, v2: Term, v7: Term) -> CheckResult<Option<Term>> {
let v15 = match s.apply(v8, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v19, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v21, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fdiv_5fmod_5fimpl(s, a0, v26, a1, a2, v2, v25, v24, v23, v18, v17, v16, v15, v7)
}
pub(super) fn case_1_eo__24bv_5feval_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
// EO program "$bv_eval_concat"
pub fn eo__24bv_5feval_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(31), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5feval_5fconcat(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(31), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5feval_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_concat) { case_0_eo__24bv_5feval_5fconcat(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5feval_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5feval_5fconcat(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5feval_5fconcat(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24bv_5feval_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24bv_5feval_5fconcat(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Concat, &[v5, v7]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
// EO program "$bv_get_first_const_child"
pub fn eo__24bv_5fget_5ffirst_5fconst_5fchild(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(32), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fget_5ffirst_5fconst_5fchild(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(32), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24bv_5fget_5ffirst_5fconst_5fchild(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fget_5ffirst_5fconst_5fchild(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24bv_5fget_5ffirst_5fconst_5fchild(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.builtin_core(EvalOp::IsBin, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match if_0_eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v6, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn if_0_eo__24bv_5fget_5ffirst_5fconst_5fchild(s: &mut Store, condition: Term, v5: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
Ok(v5)
}
Some(false) => {
let v7 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvnot) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24bv_5fbitblast_5fapply_5funary(s, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvnot) { case_0_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$bv_mk_bitblast_step_eq_rec"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(37), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(37), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v12) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v14, v17, v2, v9)
}
pub(super) fn more_0_eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s: &mut Store, v14: Term, v17: Term, v2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v18 = match s.apply(v14, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v2, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v18, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_list(EvalOp::ListSingletonElim, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__3d) { case_1_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvult) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fult(s, v5, v2, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvult) { case_2_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_3_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvule) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fult(s, v5, v2, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_3_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvule) { case_3_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_4_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvslt) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListRev, &[v7, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListRev, &[v9, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24bv_5fbitblast_5fslt_5fimpl(s, v8, v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_4_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvslt) { case_4_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_5_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsle) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListRev, &[v7, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListRev, &[v9, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24bv_5fbitblast_5fslt_5fimpl(s, v8, v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_5_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsle) { case_5_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
// EO program "$bv_mk_bitblast_step_concat"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(36), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(36), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_concat) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fconcat(s, v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn case_7_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fmk_5fbitblast_5fstep_5fconcat(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_7_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_concat) { case_7_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_6_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_extract, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = fields[1];
let v6 = match eo__24bv_5fbitblast_5fsubsequence(s, v5, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_6_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match eo__24bv_5fbitblast_5fapply_5fbinary(s, a1, a3, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([a0, a1, v2, v6])))
}
pub(super) fn requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, a2: Term, v1: Term, a3: Term) -> CheckResult<Term> {
if a2 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a3)
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match eo__24eo_5ftypeof(s, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24eo_5fnil(s, a0, v0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, a2, v1, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v2)))
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Next<[Term; 4]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, a0, a1, a2, a3) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_mk_bitblast_step_bitwise"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(35), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(35), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_8_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, v7, v8, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_8_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvor) { case_8_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_9_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, v7, v8, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_9_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvand) { case_9_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_10_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fmk_5fbitblast_5fstep_5fbitwise(s, v7, v8, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
#[inline(always)]
pub(super) fn try_10_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvxor) { case_10_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_11_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvxnor) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__3d) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fapply_5fbinary(s, v7, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_11_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvxnor) { case_11_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvadd) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, a1, v5, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24pair_5fsecond(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v10])))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a0, 2, Constructor::eo_bvadd) { case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, a0, a1) } else { Ok(None) }
}
pub(super) fn requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, v0: Term, v1: Term, a1: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a1)
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, v0, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v2)))
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_mk_bitblast_step_add"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(34), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(34), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_12_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvadd) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24bv_5fmk_5fbitblast_5fstep_5fadd(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_12_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvadd) { case_12_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v1 { return Ok(None); }
let v2 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
// EO program "$bv_shift_add_multiplier_rec_step"
pub fn eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4];
match s.cached_program(ProgramId(50), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(50), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
if s.head_is(a3, 2, Constructor::eo__40from_5fbools) { case_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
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
if let Some(found) = match case_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v7 { return Ok(None); }
let v8 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v13, a0, v5, v16, a4, v15, v2, v10)
}
pub(super) fn case_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Add, &[a2, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, a1, v10, v2, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
pub(super) fn more_4_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, v47: Term, v64: Term, v46: Term, a0: Term, v2: Term, v30: Term, v10: Term, v29: Term) -> CheckResult<Option<Term>> {
let v65 = match s.apply(v47, v64) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.apply(v65, v66) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match s.apply(v46, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, a0, v2, v30, v10, v68) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.apply(v29, v69) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v70))
}
pub(super) fn more_3_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, v5: Term, v52: Term, v50: Term, v48: Term, a4: Term, v47: Term, v46: Term, a0: Term, v2: Term, v30: Term, v10: Term, v29: Term) -> CheckResult<Option<Term>> {
let v53 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.apply(v53, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v54, v55) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v52, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v50, v57) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v48, v58) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v60, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.apply(v61, v62) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.apply(v59, v63) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v47, v64, v46, a0, v2, v30, v10, v29)
}
pub(super) fn more_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, v36: Term, v40: Term, v34: Term, v33: Term, v31: Term, v13: Term, a0: Term, v5: Term, a4: Term, v2: Term, v30: Term, v10: Term, v29: Term) -> CheckResult<Option<Term>> {
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v34, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v42, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v33, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v31, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v49, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v51, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v5, v52, v50, v48, a4, v47, v46, a0, v2, v30, v10, v29)
}
pub(super) fn more_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, v15: Term, v28: Term, v13: Term, a0: Term, v5: Term, a4: Term, v2: Term, v10: Term) -> CheckResult<Option<Term>> {
let v29 = match s.apply(v15, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v38, v39) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v36, v40, v34, v33, v31, v13, a0, v5, a4, v2, v30, v10, v29)
}
pub(super) fn more_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s: &mut Store, v13: Term, a0: Term, v5: Term, v16: Term, a4: Term, v15: Term, v2: Term, v10: Term) -> CheckResult<Option<Term>> {
let v17 = match s.constant(Constructor::eo_xor) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.apply(v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v20, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v18, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v16, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, a4) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v15, v28, v13, a0, v5, a4, v2, v10)
}
pub(super) fn case_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Add, &[a2, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fshift_5fadd_5fmultiplier_5frec_5fstep(s, v5, a1, a2, a3, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, a1, v8, v10])))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
Ok(Some(Next::Done(a3)))
}
pub(super) fn step_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Next<[Term; 4]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, a0, a1, a2, a3) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_shift_add_multiplier_rec"
pub fn eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(49), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(49), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24bv_5fshift_5fadd_5fmultiplier(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fbitwidth(s, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_list(EvalOp::ListRepeat, &[v9, v5, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitblast_5fapply_5fbinary(s, v8, v12, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24bv_5fshift_5fadd_5fmultiplier_5frec(s, v2, a0, v7, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fshift_5fadd_5fmultiplier(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fshift_5fadd_5fmultiplier(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fshift_5fadd_5fmultiplier(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fshift_5fadd_5fmultiplier(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_shift_add_multiplier"
pub fn eo__24bv_5fshift_5fadd_5fmultiplier(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fshift_5fadd_5fmultiplier(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvmul) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24bv_5fshift_5fadd_5fmultiplier(s, a1, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v7])))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a0, 2, Constructor::eo_bvmul) { case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, a0, a1) } else { Ok(None) }
}
pub(super) fn requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, v0: Term, v1: Term, a1: Term) -> CheckResult<Term> {
if v0 != v1 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
Ok(a1)
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match requires_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, v0, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v2)))
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_mk_bitblast_step_mul"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(39), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(39), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_13_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvmul) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24bv_5fmk_5fbitblast_5fstep_5fmul(s, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_13_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvmul) { case_13_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_0_eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24iota_5frec(s, a0, a1) } else { Ok(None) }
}
// EO program "$iota_rec"
pub fn eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(925), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24iota_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(925), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24iota_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24iota_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24iota_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24iota_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if v5 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Add, &[a1, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24iota_5frec(s, v2, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn requires_0_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v27: Term, v28: Term, v5: Term) -> CheckResult<Term> {
if v27 != v28 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v27) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v29 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fbitwidth(s, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.builtin_list(EvalOp::ListRepeat, &[v29, v30, v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match eo__24iota_5frec(s, v33, v34) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v35)
}
pub(super) fn more_2_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v26: Term, v5: Term, v2: Term, v24: Term, v14: Term, v19: Term) -> CheckResult<Option<Term>> {
let v27 = match s.builtin_core(EvalOp::IsNeg, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match requires_0_eo__24bv_5fmk_5fbitblast_5fstep(s, v27, v28, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v5, v2, v24, v36) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match eo__24pair_5ffirst(s, v37) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match eo__24bv_5fbitblast_5fapply_5fite(s, v14, v19, v38) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v39))
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v5: Term, v2: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match eo__24bv_5fbitwidth(s, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.builtin_list(EvalOp::ListRepeat, &[v15, v16, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24bv_5fbitwidth(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.builtin_list(EvalOp::ListRepeat, &[v20, v21, v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24bv_5fbitwidth(s, v25) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fmk_5fbitblast_5fstep(s, v26, v5, v2, v24, v14, v19)
}
pub(super) fn case_14_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvudiv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fbitwidth(s, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_list(EvalOp::ListRepeat, &[v8, v9, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v2, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_list(EvalOp::ListSingletonElim, &[v7, v13]) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitblast_5fstep(s, v5, v2, v14)
}
#[inline(always)]
pub(super) fn try_14_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvudiv) { case_14_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn requires_3_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v22: Term, v23: Term, v5: Term) -> CheckResult<Term> {
if v22 != v23 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v22) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v24 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match eo__24bv_5fbitwidth(s, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListRepeat, &[v24, v25, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24iota_5frec(s, v28, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v30)
}
pub(super) fn more_5_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term, v5: Term, v33: Term) -> CheckResult<Option<Term>> {
let v34 = match eo__24bv_5fbitblast_5fapply_5fite(s, v14, v5, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v34))
}
pub(super) fn more_4_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v5: Term, v2: Term, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match eo__24bv_5fbitwidth(s, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.builtin_list(EvalOp::ListRepeat, &[v15, v16, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match eo__24bv_5fbitwidth(s, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.builtin_core(EvalOp::IsNeg, &[v21]) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match requires_3_eo__24bv_5fmk_5fbitblast_5fstep(s, v22, v23, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fdiv_5fmod_5fimpl(s, v5, v2, v19, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match eo__24pair_5fsecond(s, v32) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24bv_5fmk_5fbitblast_5fstep(s, v14, v5, v33)
}
pub(super) fn case_15_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvurem) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fbitwidth(s, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_list(EvalOp::ListRepeat, &[v8, v9, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v2, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_list(EvalOp::ListSingletonElim, &[v7, v13]) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24bv_5fmk_5fbitblast_5fstep(s, v5, v2, v14)
}
#[inline(always)]
pub(super) fn try_15_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvurem) { case_15_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_10_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_11_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_12_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_13_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_14_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_15_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_16_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsub) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fapply_5funary(s, v7, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v5, v8, v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24pair_5fsecond(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_16_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsub) { case_16_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn more_6_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v5: Term, v10: Term, v11: Term, v12: Term) -> CheckResult<Option<Term>> {
let v13 = match eo__24bv_5fripple_5fcarry_5fadder_5f2(s, v5, v10, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24pair_5fsecond(s, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v14))
}
pub(super) fn case_17_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_bvneg) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24bv_5fbitblast_5fapply_5funary(s, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5ftypeof(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fbitwidth(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListRepeat, &[v6, v7, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24bv_5fmk_5fbitblast_5fstep(s, v5, v10, v11, v12)
}
#[inline(always)]
pub(super) fn try_17_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_bvneg) { case_17_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v7 { return Ok(None); }
let v8 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v8 { return Ok(None); }
let v9 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v9 { return Ok(None); }
let v10 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, a0, a1, a2) } else { Ok(None) }
}
// EO program "$bv_mk_bitblast_step_ite"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(38), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(38), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v7 { return Ok(None); }
let v8 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v16, v17)) = v15 else { return Ok(None); }
;
let v18 = match s.unapply(v16) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v19, v20)) = v18 else { return Ok(None); }
;
more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, v19, v5, v13, v20, v10, v17)
}
pub(super) fn more_2_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, v42: Term, v43: Term, v33: Term, v22: Term, v5: Term, v10: Term, v17: Term) -> CheckResult<Option<Term>> {
let v44 = match s.apply(v42, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v33, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v22, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v47, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v48, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, v50, v10, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v46, v51) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v52))
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, v27: Term, v31: Term, v23: Term, v5: Term, v20: Term, v22: Term, v10: Term, v17: Term) -> CheckResult<Option<Term>> {
let v32 = match s.apply(v27, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v23, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.apply(v35, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v37, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v38, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v36, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.apply(v34, v41) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, v42, v43, v33, v22, v5, v10, v17)
}
pub(super) fn more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s: &mut Store, v19: Term, v5: Term, v13: Term, v20: Term, v10: Term, v17: Term) -> CheckResult<Option<Term>> {
let v21 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v19 != v21 { return Ok(None); }
let v22 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v25, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v24, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v29, v30) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, v27, v31, v23, v5, v20, v22, v10, v17)
}
pub(super) fn case_18_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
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
let v10 = match eo__24bv_5fmk_5fbitblast_5fstep_5fite(s, v8, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_18_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 3, Constructor::eo_bvite) { case_18_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn requires_7_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v18: Term, v19: Term, v5: Term) -> CheckResult<Term> {
if v18 != v19 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v18) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v20 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24bv_5fbitwidth(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24bv_5fbitwidth(s, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_core(EvalOp::ToBin, &[v23, v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.builtin_core(EvalOp::Length, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListRepeat, &[v20, v21, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24iota_5frec(s, v28, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v30)
}
pub(super) fn if_8_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v52 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v52)
}
Some(false) => {
let v53 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match eo__24bv_5fbitwidth(s, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_core(EvalOp::Log, &[v53, v55]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v56)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_9_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v49 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match eo__24bv_5fbitwidth(s, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.builtin_core(EvalOp::IsNeg, &[v50]) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match if_8_eo__24bv_5fmk_5fbitblast_5fstep(s, v51, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v57)
}
Some(false) => {
let v58 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match eo__24bv_5fbitwidth(s, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v58, v60) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v61)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_10_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v42 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v42)
}
Some(false) => {
let v43 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match eo__24bv_5fbitwidth(s, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match eo__24bv_5fbitwidth(s, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.builtin_core(EvalOp::IsZ, &[v47]) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match if_9_eo__24bv_5fmk_5fbitblast_5fstep(s, v48, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.builtin_core(EvalOp::Pow, &[v45, v62]) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.builtin_core(EvalOp::Eq, &[v44, v63]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v64)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_11_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v39 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match eo__24bv_5fbitwidth(s, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.builtin_core(EvalOp::IsNeg, &[v40]) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match if_10_eo__24bv_5fmk_5fbitblast_5fstep(s, v41, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v65)
}
Some(false) => {
let v66 = match s.constant(Constructor::eo_int_2eispow2) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match eo__24bv_5fbitwidth(s, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.apply(v66, v68) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v69)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_12_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v77 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v77)
}
Some(false) => {
let v78 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match eo__24bv_5fbitwidth(s, v79) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.builtin_core(EvalOp::Log, &[v78, v80]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v81)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_13_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v74 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match eo__24bv_5fbitwidth(s, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.builtin_core(EvalOp::IsNeg, &[v75]) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match if_12_eo__24bv_5fmk_5fbitblast_5fstep(s, v76, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v82)
}
Some(false) => {
let v83 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match eo__24bv_5fbitwidth(s, v84) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.apply(v83, v85) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v86)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_14_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v94 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v94)
}
Some(false) => {
let v95 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match eo__24bv_5fbitwidth(s, v96) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.builtin_core(EvalOp::Log, &[v95, v97]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v98)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_15_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v91 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match eo__24bv_5fbitwidth(s, v91) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.builtin_core(EvalOp::IsNeg, &[v92]) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match if_14_eo__24bv_5fmk_5fbitblast_5fstep(s, v93, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v99)
}
Some(false) => {
let v100 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match eo__24bv_5fbitwidth(s, v101) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.apply(v100, v102) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v103)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_16_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v71 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match eo__24bv_5fbitwidth(s, v71) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.builtin_core(EvalOp::IsZ, &[v72]) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match if_13_eo__24bv_5fmk_5fbitblast_5fstep(s, v73, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v87)
}
Some(false) => {
let v88 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match eo__24bv_5fbitwidth(s, v88) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.builtin_core(EvalOp::IsZ, &[v89]) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match if_15_eo__24bv_5fmk_5fbitblast_5fstep(s, v90, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.builtin_core(EvalOp::Add, &[v104, v105]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v106)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_19_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v116: Term, v112: Term, v115: Term, v34: Term, v111: Term) -> CheckResult<Option<Term>> {
let v117 = match eo__24bv_5fbitwidth(s, v116) { Ok(v) => v, Err(e) => return Err(e) };
let v118 = match s.builtin_list(EvalOp::ListRepeat, &[v112, v115, v117]) { Ok(v) => v, Err(e) => return Err(e) };
let v119 = match eo__24bv_5fbitblast_5fapply_5fite(s, v34, v111, v118) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v119))
}
pub(super) fn if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, condition: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v9 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Pow, &[v10, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, condition: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.builtin_core(EvalOp::IsNeg, &[a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, v8, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_3_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Add, &[a2, v7]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([a0, v2, v8, a3, a4])))
}
#[inline(always)]
pub(super) fn try_3_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_3_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v1)))
}
// EO program "$bv_mk_bitblast_step_shr_rec_step"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4];
match s.cached_program(ProgramId(43), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(43), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term, mut a4: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
a4 = next[4];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Next<[Term; 5]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v14 { return Ok(None); }
let v15 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a3, v16, v5, v12, v15, v2, v9, a4)
}
pub(super) fn case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v7 { return Ok(None); }
let v8 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v8 { return Ok(None); }
let v9 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, a4) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, v12, v5, v9, v2, a3, a4)
}
pub(super) fn more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, a3: Term, v16: Term, v5: Term, v12: Term, v15: Term, v2: Term, v9: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v17 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v16, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v15, v21) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, v2, v9, v23, a3, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v22, v24) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v25)))
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s: &mut Store, v12: Term, v5: Term, v9: Term, v2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v13 = match s.apply(v12, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v9, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, v2, v15, v16, a3, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v14, v17) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v18)))
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.builtin_core(EvalOp::IsZ, &[a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec_5fstep(s, a0, a0, v15, v5, a4) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::Add, &[a2, v17]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v16, v2, v18, a3, a4])))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, a0, a1, a2, a3, a4) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Option<Next<[Term; 5]>>> {
if a3 != a2 { return Ok(None); }
Ok(Some(Next::Done(a0)))
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Next<[Term; 5]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, a0, a1, a2, a3, a4) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term, mut a4: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, a0, a1, a2, a3, a4) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
a4 = next[4];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_mk_bitblast_step_shr_rec"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4];
match s.cached_program(ProgramId(42), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, a0, a1, a2, a3, a4);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(42), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn more_18_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v37: Term, v5: Term, v2: Term, v35: Term, v34: Term) -> CheckResult<Option<Term>> {
let v38 = match s.builtin_core(EvalOp::IsZ, &[v37]) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match if_11_eo__24bv_5fmk_5fbitblast_5fstep(s, v38, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match if_16_eo__24bv_5fmk_5fbitblast_5fstep(s, v70, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.builtin_list(EvalOp::ListRev, &[v108, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match eo__24bv_5fbitblast_5fhead(s, v109) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, v5, v2, v35, v107, v110) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match s.builtin_list(EvalOp::ListRev, &[v113, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match eo__24bv_5fbitblast_5fhead(s, v114) { Ok(v) => v, Err(e) => return Err(e) };
let v116 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_19_eo__24bv_5fmk_5fbitblast_5fstep(s, v116, v112, v115, v34, v111)
}
pub(super) fn more_17_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term, v13: Term, v5: Term, v11: Term, v2: Term) -> CheckResult<Option<Term>> {
let v15 = match eo__24bv_5fbitwidth(s, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_core(EvalOp::ToBin, &[v13, v15]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::Length, &[v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::IsNeg, &[v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match requires_7_eo__24bv_5fmk_5fbitblast_5fstep(s, v18, v19, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, v11, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24bv_5fbitblast_5fult(s, v2, v32, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24bv_5fbitwidth(s, v36) { Ok(v) => v, Err(e) => return Err(e) };
more_18_eo__24bv_5fmk_5fbitblast_5fstep(s, v37, v5, v2, v35, v34)
}
pub(super) fn case_19_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvashr) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitwidth(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitwidth(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::ToBin, &[v8, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitwidth(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_17_eo__24bv_5fmk_5fbitblast_5fstep(s, v14, v13, v5, v11, v2)
}
#[inline(always)]
pub(super) fn try_19_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvashr) { case_19_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn requires_20_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v18: Term, v19: Term, v5: Term) -> CheckResult<Term> {
if v18 != v19 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v18) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v20 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24bv_5fbitwidth(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24bv_5fbitwidth(s, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_core(EvalOp::ToBin, &[v23, v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.builtin_core(EvalOp::Length, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListRepeat, &[v20, v21, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24iota_5frec(s, v28, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v30)
}
pub(super) fn if_21_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v52 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v52)
}
Some(false) => {
let v53 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match eo__24bv_5fbitwidth(s, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_core(EvalOp::Log, &[v53, v55]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v56)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_22_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v49 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match eo__24bv_5fbitwidth(s, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.builtin_core(EvalOp::IsNeg, &[v50]) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match if_21_eo__24bv_5fmk_5fbitblast_5fstep(s, v51, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v57)
}
Some(false) => {
let v58 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match eo__24bv_5fbitwidth(s, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v58, v60) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v61)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_23_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v42 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v42)
}
Some(false) => {
let v43 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match eo__24bv_5fbitwidth(s, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match eo__24bv_5fbitwidth(s, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.builtin_core(EvalOp::IsZ, &[v47]) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match if_22_eo__24bv_5fmk_5fbitblast_5fstep(s, v48, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.builtin_core(EvalOp::Pow, &[v45, v62]) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.builtin_core(EvalOp::Eq, &[v44, v63]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v64)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_24_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v39 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match eo__24bv_5fbitwidth(s, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.builtin_core(EvalOp::IsNeg, &[v40]) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match if_23_eo__24bv_5fmk_5fbitblast_5fstep(s, v41, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v65)
}
Some(false) => {
let v66 = match s.constant(Constructor::eo_int_2eispow2) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match eo__24bv_5fbitwidth(s, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.apply(v66, v68) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v69)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_25_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v77 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v77)
}
Some(false) => {
let v78 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match eo__24bv_5fbitwidth(s, v79) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.builtin_core(EvalOp::Log, &[v78, v80]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v81)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_26_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v74 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match eo__24bv_5fbitwidth(s, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.builtin_core(EvalOp::IsNeg, &[v75]) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match if_25_eo__24bv_5fmk_5fbitblast_5fstep(s, v76, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v82)
}
Some(false) => {
let v83 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match eo__24bv_5fbitwidth(s, v84) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.apply(v83, v85) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v86)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_27_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v94 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v94)
}
Some(false) => {
let v95 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match eo__24bv_5fbitwidth(s, v96) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.builtin_core(EvalOp::Log, &[v95, v97]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v98)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_28_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v91 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match eo__24bv_5fbitwidth(s, v91) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.builtin_core(EvalOp::IsNeg, &[v92]) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match if_27_eo__24bv_5fmk_5fbitblast_5fstep(s, v93, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v99)
}
Some(false) => {
let v100 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match eo__24bv_5fbitwidth(s, v101) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.apply(v100, v102) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v103)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_29_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v71 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match eo__24bv_5fbitwidth(s, v71) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.builtin_core(EvalOp::IsZ, &[v72]) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match if_26_eo__24bv_5fmk_5fbitblast_5fstep(s, v73, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v87)
}
Some(false) => {
let v88 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match eo__24bv_5fbitwidth(s, v88) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.builtin_core(EvalOp::IsZ, &[v89]) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match if_28_eo__24bv_5fmk_5fbitblast_5fstep(s, v90, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.builtin_core(EvalOp::Add, &[v104, v105]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v106)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_31_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v37: Term, v5: Term, v2: Term, v35: Term, v34: Term) -> CheckResult<Option<Term>> {
let v38 = match s.builtin_core(EvalOp::IsZ, &[v37]) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match if_24_eo__24bv_5fmk_5fbitblast_5fstep(s, v38, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match if_29_eo__24bv_5fmk_5fbitblast_5fstep(s, v70, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshr_5frec(s, v5, v2, v35, v107, v108) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match eo__24bv_5fbitwidth(s, v112) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match s.builtin_list(EvalOp::ListRepeat, &[v110, v111, v113]) { Ok(v) => v, Err(e) => return Err(e) };
let v115 = match eo__24bv_5fbitblast_5fapply_5fite(s, v34, v109, v114) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v115))
}
pub(super) fn more_30_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term, v13: Term, v5: Term, v11: Term, v2: Term) -> CheckResult<Option<Term>> {
let v15 = match eo__24bv_5fbitwidth(s, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_core(EvalOp::ToBin, &[v13, v15]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::Length, &[v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::IsNeg, &[v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match requires_20_eo__24bv_5fmk_5fbitblast_5fstep(s, v18, v19, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, v11, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24bv_5fbitblast_5fult(s, v2, v32, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24bv_5fbitwidth(s, v36) { Ok(v) => v, Err(e) => return Err(e) };
more_31_eo__24bv_5fmk_5fbitblast_5fstep(s, v37, v5, v2, v35, v34)
}
pub(super) fn case_20_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvlshr) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitwidth(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitwidth(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::ToBin, &[v8, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitwidth(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_30_eo__24bv_5fmk_5fbitblast_5fstep(s, v14, v13, v5, v11, v2)
}
#[inline(always)]
pub(super) fn try_20_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvlshr) { case_20_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn requires_32_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v18: Term, v19: Term, v5: Term) -> CheckResult<Term> {
if v18 != v19 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v18) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v20 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24bv_5fbitwidth(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24bv_5fbitwidth(s, v24) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_core(EvalOp::ToBin, &[v23, v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.builtin_core(EvalOp::Length, &[v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_list(EvalOp::ListRepeat, &[v20, v21, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match eo__24iota_5frec(s, v28, v29) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v30)
}
pub(super) fn if_33_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v52 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v52)
}
Some(false) => {
let v53 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match eo__24bv_5fbitwidth(s, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_core(EvalOp::Log, &[v53, v55]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v56)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_34_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v49 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match eo__24bv_5fbitwidth(s, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.builtin_core(EvalOp::IsNeg, &[v50]) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match if_33_eo__24bv_5fmk_5fbitblast_5fstep(s, v51, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v57)
}
Some(false) => {
let v58 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match eo__24bv_5fbitwidth(s, v59) { Ok(v) => v, Err(e) => return Err(e) };
let v61 = match s.apply(v58, v60) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v61)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_35_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v42 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v42)
}
Some(false) => {
let v43 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match eo__24bv_5fbitwidth(s, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match eo__24bv_5fbitwidth(s, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.builtin_core(EvalOp::IsZ, &[v47]) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match if_34_eo__24bv_5fmk_5fbitblast_5fstep(s, v48, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.builtin_core(EvalOp::Pow, &[v45, v62]) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.builtin_core(EvalOp::Eq, &[v44, v63]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v64)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_36_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v39 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match eo__24bv_5fbitwidth(s, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.builtin_core(EvalOp::IsNeg, &[v40]) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match if_35_eo__24bv_5fmk_5fbitblast_5fstep(s, v41, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v65)
}
Some(false) => {
let v66 = match s.constant(Constructor::eo_int_2eispow2) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match eo__24bv_5fbitwidth(s, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.apply(v66, v68) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v69)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_37_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v77 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v77)
}
Some(false) => {
let v78 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v79 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match eo__24bv_5fbitwidth(s, v79) { Ok(v) => v, Err(e) => return Err(e) };
let v81 = match s.builtin_core(EvalOp::Log, &[v78, v80]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v81)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_38_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v74 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match eo__24bv_5fbitwidth(s, v74) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.builtin_core(EvalOp::IsNeg, &[v75]) { Ok(v) => v, Err(e) => return Err(e) };
let v82 = match if_37_eo__24bv_5fmk_5fbitblast_5fstep(s, v76, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v82)
}
Some(false) => {
let v83 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v84 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v85 = match eo__24bv_5fbitwidth(s, v84) { Ok(v) => v, Err(e) => return Err(e) };
let v86 = match s.apply(v83, v85) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v86)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_39_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v94 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v94)
}
Some(false) => {
let v95 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v96 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v97 = match eo__24bv_5fbitwidth(s, v96) { Ok(v) => v, Err(e) => return Err(e) };
let v98 = match s.builtin_core(EvalOp::Log, &[v95, v97]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v98)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_40_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v91 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v92 = match eo__24bv_5fbitwidth(s, v91) { Ok(v) => v, Err(e) => return Err(e) };
let v93 = match s.builtin_core(EvalOp::IsNeg, &[v92]) { Ok(v) => v, Err(e) => return Err(e) };
let v99 = match if_39_eo__24bv_5fmk_5fbitblast_5fstep(s, v93, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v99)
}
Some(false) => {
let v100 = match s.constant(Constructor::eo_int_2elog2) { Ok(v) => v, Err(e) => return Err(e) };
let v101 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v102 = match eo__24bv_5fbitwidth(s, v101) { Ok(v) => v, Err(e) => return Err(e) };
let v103 = match s.apply(v100, v102) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v103)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_41_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v71 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match eo__24bv_5fbitwidth(s, v71) { Ok(v) => v, Err(e) => return Err(e) };
let v73 = match s.builtin_core(EvalOp::IsZ, &[v72]) { Ok(v) => v, Err(e) => return Err(e) };
let v87 = match if_38_eo__24bv_5fmk_5fbitblast_5fstep(s, v73, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v87)
}
Some(false) => {
let v88 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v89 = match eo__24bv_5fbitwidth(s, v88) { Ok(v) => v, Err(e) => return Err(e) };
let v90 = match s.builtin_core(EvalOp::IsZ, &[v89]) { Ok(v) => v, Err(e) => return Err(e) };
let v104 = match if_40_eo__24bv_5fmk_5fbitblast_5fstep(s, v90, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v105 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v106 = match s.builtin_core(EvalOp::Add, &[v104, v105]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v106)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, condition: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v9 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Pow, &[v10, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, condition: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.builtin_core(EvalOp::IsNeg, &[a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match if_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, v8, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v13, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
// EO program "$bv_mk_bitblast_step_shl_rec_step"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(41), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(41), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40from_5fbools) { case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v14 { return Ok(None); }
let v15 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, v16, a3, v12, v5, v15, v2, v9)
}
pub(super) fn case_2_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_ite) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v7, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a2, v14, v2, a1, a3, v13)
}
pub(super) fn more_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, v16: Term, a3: Term, v12: Term, v5: Term, v15: Term, v2: Term, v9: Term) -> CheckResult<Option<Term>> {
let v17 = match s.apply(v16, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v15, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, v2, v9, v21, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.apply(v20, v22) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v23))
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s: &mut Store, a2: Term, v14: Term, v2: Term, a1: Term, a3: Term, v13: Term) -> CheckResult<Option<Term>> {
let v15 = match s.builtin_core(EvalOp::Add, &[a2, v14]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, v2, a1, v15, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v13, v16) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v17))
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.builtin_core(EvalOp::IsZ, &[a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match if_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec_5fstep(s, a0, a0, v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::Add, &[a2, v17]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v16, v2, v18, a3])))
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
if s.head_is(a1, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Next<[Term; 4]>>> {
if a3 != a2 { return Ok(None); }
Ok(Some(Next::Done(a0)))
}
pub(super) fn step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Next<[Term; 4]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, a0, a1, a2, a3) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
a2 = next[2];
a3 = next[3];
}
Err(e) => return Err(e),
}
}
}
// EO program "$bv_mk_bitblast_step_shl_rec"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(40), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(40), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn more_43_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v37: Term, v5: Term, v2: Term, v35: Term, v34: Term) -> CheckResult<Option<Term>> {
let v38 = match s.builtin_core(EvalOp::IsZ, &[v37]) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match if_36_eo__24bv_5fmk_5fbitblast_5fstep(s, v38, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v107 = match if_41_eo__24bv_5fmk_5fbitblast_5fstep(s, v70, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v108 = match eo__24bv_5fmk_5fbitblast_5fstep_5fshl_5frec(s, v5, v2, v35, v107) { Ok(v) => v, Err(e) => return Err(e) };
let v109 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v110 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v111 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v112 = match eo__24bv_5fbitwidth(s, v111) { Ok(v) => v, Err(e) => return Err(e) };
let v113 = match s.builtin_list(EvalOp::ListRepeat, &[v109, v110, v112]) { Ok(v) => v, Err(e) => return Err(e) };
let v114 = match eo__24bv_5fbitblast_5fapply_5fite(s, v34, v108, v113) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v114))
}
pub(super) fn more_42_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term, v13: Term, v5: Term, v11: Term, v2: Term) -> CheckResult<Option<Term>> {
let v15 = match eo__24bv_5fbitwidth(s, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_core(EvalOp::ToBin, &[v13, v15]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::Length, &[v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::IsNeg, &[v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match requires_32_eo__24bv_5fmk_5fbitblast_5fstep(s, v18, v19, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, v11, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match eo__24bv_5fbitblast_5fult(s, v2, v32, v33) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match eo__24bv_5fbitwidth(s, v36) { Ok(v) => v, Err(e) => return Err(e) };
more_43_eo__24bv_5fmk_5fbitblast_5fstep(s, v37, v5, v2, v35, v34)
}
pub(super) fn case_21_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvshl) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitwidth(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitwidth(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::ToBin, &[v8, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitwidth(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5ftypeof(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_42_eo__24bv_5fmk_5fbitblast_5fstep(s, v14, v13, v5, v11, v2)
}
#[inline(always)]
pub(super) fn try_21_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvshl) { case_21_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_22_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvcomp) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fmk_5fbitblast_5fstep_5feq_5frec(s, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListSingletonElim, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v7, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
#[inline(always)]
pub(super) fn try_22_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvcomp) { case_22_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_23_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvultbv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24bv_5fbitblast_5fult(s, v5, v2, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v7, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_23_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvultbv) { case_23_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_16_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_17_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_18_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_19_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_20_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_21_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_22_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_23_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_44_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term) -> CheckResult<Option<Term>> {
let v15 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v14, v15) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
pub(super) fn case_24_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_bvsltbv) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_list(EvalOp::ListRev, &[v8, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_list(EvalOp::ListRev, &[v10, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitblast_5fslt_5fimpl(s, v9, v11, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v7, v13) { Ok(v) => v, Err(e) => return Err(e) };
more_44_eo__24bv_5fmk_5fbitblast_5fstep(s, v14)
}
#[inline(always)]
pub(super) fn try_24_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_bvsltbv) { case_24_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) } else { Ok(None) }
}
pub(super) fn case_25_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.destruct(Constructor::eo_sign_5fextend, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_list(EvalOp::ListRev, &[v6, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24bv_5fbitblast_5fhead(s, v7) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_list(EvalOp::ListRepeat, &[v5, v8, v4]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fbitblast_5fconcat(s, v2, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn requires_45_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v2: Term, v3: Term, a0: Term) -> CheckResult<Term> {
if v2 != v3 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v4 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Length, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_list(EvalOp::ListRepeat, &[v4, v5, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24iota_5frec(s, v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
pub(super) fn requires_46_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, v14: Term, v15: Term, a0: Term) -> CheckResult<Term> {
if v14 != v15 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v14) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v16 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match eo__24bv_5fbitwidth(s, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_list(EvalOp::ListRepeat, &[v16, v17, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24iota_5frec(s, v20, v21) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v22)
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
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
pub(super) fn try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, a1) } else { Ok(None) }
}
// EO program "$bv_mk_bitblast_step_var_rec"
pub fn eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(44), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(44), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.construct(Constructor::eo__40bit, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v7, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
pub(super) fn if_47_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v1 = match s.builtin_core(EvalOp::Length, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::IsNeg, &[v1]) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match requires_45_eo__24bv_5fmk_5fbitblast_5fstep(s, v2, v3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, a0, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
Some(false) => {
let v12 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24bv_5fbitwidth(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_core(EvalOp::IsNeg, &[v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match requires_46_eo__24bv_5fmk_5fbitblast_5fstep(s, v14, v15, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24bv_5fmk_5fbitblast_5fstep_5fvar_5frec(s, a0, v23) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v24)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_26_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.builtin_core(EvalOp::IsBin, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match if_47_eo__24bv_5fmk_5fbitblast_5fstep(s, v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v25))
}
pub(super) fn cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_24_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_25_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_26_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_2_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_3_eo__24bv_5fmk_5fbitblast_5fstep(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_mk_bitblast_step"
pub fn eo__24bv_5fmk_5fbitblast_5fstep(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fmk_5fbitblast_5fstep(s, a0);
s.leave();
result
}
pub(super) fn requires_0_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v34: Term, v35: Term, v4: Term, v5: Term, v2: Term) -> CheckResult<Term> {
if v34 != v35 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v34) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v36 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match s.apply(v38, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v39) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.builtin_core(EvalOp::Length, &[v40]) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.builtin_list(EvalOp::ListRepeat, &[v36, v37, v41]) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match eo__24iota_5frec(s, v42, v43) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v44)
}
pub(super) fn more_0_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a5: Term, v10: Term, a1: Term, a0: Term, v9: Term, v5: Term, v1: Term) -> CheckResult<Option<Term>> {
let v11 = match s.construct(Constructor::eo_extract, &[a5, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftypeof(s, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5fnil(s, a0, v13) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v9, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v5, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v1, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v17, v18) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v19))
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Binary(BitVec::new(0, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
if a3 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.construct(Constructor::eo_extract, &[a5, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(a0, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.construct(Constructor::eo_extract, &[a5, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(a0, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a5, v10, a1, a0, v9, v5, v1)
}
// EO program "$bv_mk_bitwise_slicing_rec"
pub fn eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4, a5, a6];
match s.cached_program(ProgramId(46), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, a3, a4, a5, a6);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(46), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
if s.head_is(a3, 2, Constructor::eo__40from_5fbools) { case_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, a3, a4, a5, a6) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Term> {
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
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, a3, a4, a5, a6) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term, a6: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a3) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.builtin_core(EvalOp::Eq, &[v5, a4]) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match if_2_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, v7, a6, a0, a1, a2, v2, v5, a5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v35))
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, a6: Term, v22: Term, a5: Term, a1: Term, a0: Term, v21: Term, v16: Term, v11: Term, a2: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let v23 = match s.builtin_core(EvalOp::Add, &[a6, v22]) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.construct(Constructor::eo_extract, &[a5, v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match eo__24eo_5ftypeof(s, v25) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match eo__24eo_5fnil(s, a0, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v21, v27) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v16, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v11, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.builtin_core(EvalOp::Add, &[a6, v31]) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, v2, v5, a6, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v30, v33) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v34)
}
pub(super) fn if_2_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s: &mut Store, condition: Term, a6: Term, a0: Term, a1: Term, a2: Term, v2: Term, v5: Term, a5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Add, &[a6, v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a0, a1, a2, v2, v5, a5, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
Some(false) => {
let v11 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Add, &[a6, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.construct(Constructor::eo_extract, &[a5, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(a0, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_core(EvalOp::Add, &[a6, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.construct(Constructor::eo_extract, &[a5, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(a0, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, a6, v22, a5, a1, a0, v21, v16, v11, a2, v2, v5)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_4_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v72: Term, v2: Term, v4: Term, v18: Term, v25: Term, v47: Term, v65: Term, v71: Term) -> CheckResult<Term> {
let v73 = match s.apply(v72, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v74 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v73) { Ok(v) => v, Err(e) => return Err(e) };
let v75 = match s.builtin_core(EvalOp::Length, &[v74]) { Ok(v) => v, Err(e) => return Err(e) };
let v76 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v77 = match s.builtin_core(EvalOp::Add, &[v75, v76]) { Ok(v) => v, Err(e) => return Err(e) };
let v78 = match eo__24bv_5fmk_5fbitwise_5fslicing_5frec(s, v4, v18, v25, v47, v65, v71, v77) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v78)
}
pub(super) fn more_3_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v60: Term, v50: Term, v56: Term, v4: Term, v5: Term, v2: Term, v18: Term, v25: Term, v47: Term) -> CheckResult<Term> {
let v61 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v62 = match s.builtin_core(EvalOp::Add, &[v60, v61]) { Ok(v) => v, Err(e) => return Err(e) };
let v63 = match s.builtin_core(EvalOp::Extract, &[v50, v56, v62]) { Ok(v) => v, Err(e) => return Err(e) };
let v64 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(1u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v65 = match s.builtin_core(EvalOp::Eq, &[v63, v64]) { Ok(v) => v, Err(e) => return Err(e) };
let v66 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v67 = match s.apply(v66, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v68 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v67) { Ok(v) => v, Err(e) => return Err(e) };
let v69 = match s.builtin_core(EvalOp::Length, &[v68]) { Ok(v) => v, Err(e) => return Err(e) };
let v70 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v71 = match s.builtin_core(EvalOp::Add, &[v69, v70]) { Ok(v) => v, Err(e) => return Err(e) };
let v72 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24bv_5fmk_5fbitwise_5fslicing(s, v72, v2, v4, v18, v25, v47, v65, v71)
}
pub(super) fn more_2_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v48: Term, v2: Term, v4: Term, v5: Term, v18: Term, v25: Term, v47: Term) -> CheckResult<Term> {
let v49 = match s.apply(v48, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v49) { Ok(v) => v, Err(e) => return Err(e) };
let v51 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v51, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v52) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match s.builtin_core(EvalOp::Length, &[v53]) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.builtin_core(EvalOp::Add, &[v54, v55]) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.apply(v57, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v58) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.builtin_core(EvalOp::Length, &[v59]) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fmk_5fbitwise_5fslicing(s, v60, v50, v56, v4, v5, v2, v18, v25, v47)
}
pub(super) fn more_1_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v27: Term, v2: Term, v4: Term, v5: Term, v26: Term, v18: Term, v25: Term) -> CheckResult<Term> {
let v28 = match s.apply(v27, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v28) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v30, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v31) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.builtin_core(EvalOp::Length, &[v32]) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.builtin_core(EvalOp::IsNeg, &[v33]) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match requires_0_eo__24bv_5fmk_5fbitwise_5fslicing(s, v34, v35, v4, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match eo__24bv_5fconst_5fto_5fbitlist_5frec(s, v29, v45) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.builtin_list(EvalOp::ListRev, &[v26, v46]) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fmk_5fbitwise_5fslicing(s, v48, v2, v4, v5, v18, v25, v47)
}
pub(super) fn requires_5_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v14: Term, v15: Term, v4: Term, v5: Term, v2: Term) -> CheckResult<Term> {
if v14 != v15 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v14) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v16 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.apply(v21, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24bv_5fget_5ffirst_5fconst_5fchild(s, v22) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.builtin_list(EvalOp::ListErase, &[v4, v20, v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.builtin_list(EvalOp::ListSingletonElim, &[v4, v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.constant(Constructor::eo__40from_5fbools) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fmk_5fbitwise_5fslicing(s, v27, v2, v4, v5, v26, v18, v25)
}
pub(super) fn more_6_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, v14: Term, v15: Term, v4: Term, v5: Term, v2: Term, v6: Term) -> CheckResult<Option<Term>> {
let v79 = match requires_5_eo__24bv_5fmk_5fbitwise_5fslicing(s, v14, v15, v4, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v80 = match s.builtin_list(EvalOp::ListSingletonElim, &[v6, v79]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v80))
}
pub(super) fn case_0_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_concat) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Eq, &[v4, v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Eq, &[v4, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Or, &[v8, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_bvxor) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Eq, &[v4, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_core(EvalOp::Or, &[v11, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24bv_5fmk_5fbitwise_5fslicing(s, v14, v15, v4, v5, v2, v6)
}
pub(super) fn body_eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24bv_5fmk_5fbitwise_5fslicing(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$bv_mk_bitwise_slicing"
pub fn eo__24bv_5fmk_5fbitwise_5fslicing(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24bv_5fmk_5fbitwise_5fslicing(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v0 = match s.unapply(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
Ok(Some(Next::Done(a3)))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
if s.head_is(a4, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn more_3_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, v48: Term, v50: Term, a1: Term, v46: Term, v45: Term, v30: Term, v22: Term, v21: Term, a0: Term, v19: Term, v2: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v51 = match s.construct(Constructor::eo_extract, &[v48, v50]) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v51, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v53 = match eo__24eo_5ftypeof(s, v52) { Ok(v) => v, Err(e) => return Err(e) };
let v54 = match eo__24eo_5fnil(s, v46, v53) { Ok(v) => v, Err(e) => return Err(e) };
let v55 = match s.apply(v45, v54) { Ok(v) => v, Err(e) => return Err(e) };
let v56 = match s.apply(v30, v55) { Ok(v) => v, Err(e) => return Err(e) };
let v57 = match s.apply(v22, v56) { Ok(v) => v, Err(e) => return Err(e) };
let v58 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v59 = match s.apply(v57, v58) { Ok(v) => v, Err(e) => return Err(e) };
let v60 = match s.apply(v21, v59) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([a0, a1, v19, v60, v2, a5])))
}
pub(super) fn more_2_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, v36: Term, v38: Term, a0: Term, v34: Term, v33: Term, v31: Term, v5: Term, a1: Term, v30: Term, v22: Term, v21: Term, v19: Term, v2: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v39 = match s.construct(Constructor::eo_extract, &[v36, v38]) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.apply(v39, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.apply(v34, v40) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.apply(v41, v42) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.apply(v33, v43) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.apply(v31, v44) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match s.builtin_core(EvalOp::Add, &[v5, v47]) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.builtin_core(EvalOp::Add, &[v5, v49]) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fsmulo_5felim_5frec(s, v48, v50, a1, v46, v45, v30, v22, v21, a0, v19, v2, a5)
}
pub(super) fn more_1_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, v5: Term, v26: Term, v25: Term, a1: Term, v23: Term, a2: Term, a5: Term, a0: Term, v22: Term, v21: Term, v19: Term, v2: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v27 = match s.builtin_core(EvalOp::Add, &[v5, v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.construct(Constructor::eo_extract, &[v25, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.apply(v28, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.apply(v23, v29) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v32, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.builtin_core(EvalOp::Add, &[a5, v35]) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.builtin_core(EvalOp::Add, &[a5, v37]) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fsmulo_5felim_5frec(s, v36, v38, a0, v34, v33, v31, v5, a1, v30, v22, v21, v19, v2, a5)
}
pub(super) fn more_0_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, v14: Term, a0: Term, v9: Term, v8: Term, a3: Term, v5: Term, a1: Term, a2: Term, a5: Term, v2: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v15 = match s.apply(v14, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v9, v15) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.literal(Lit::Binary(BitVec::new(1, &Integer::from(0u32)))) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v16, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v8, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v20, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.builtin_core(EvalOp::Add, &[v5, v24]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fsmulo_5felim_5frec(s, v5, v26, v25, a1, v23, a2, a5, a0, v22, v21, v19, v2)
}
pub(super) fn case_1_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
let v0 = match s.unapply(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Add, &[a5, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Add, &[a5, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.construct(Constructor::eo_extract, &[v11, v13]) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fsmulo_5felim_5frec(s, v14, a0, v9, v8, a3, v5, a1, a2, a5, v2)
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Next<[Term; 6]>>> {
if s.head_is(a4, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn step_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Next<[Term; 6]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(Next::Done(s.stuck())); }
let stuck4 = match s.is_stuck(a4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck4 { return Ok(Next::Done(s.stuck())); }
let stuck5 = match s.is_stuck(a5) { Ok(v) => v, Err(e) => return Err(e) };
if stuck5 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term, mut a3: Term, mut a4: Term, mut a5: Term) -> CheckResult<Term> {
loop {
match step_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) {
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
// EO program "$bv_smulo_elim_rec"
pub fn eo__24bv_5fsmulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4, a5];
match s.cached_program(ProgramId(51), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fsmulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(51), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__40_40TypedList_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_Int) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
Ok(Some(a3))
}
#[inline(always)]
pub(super) fn try_0_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.head_is(a4, 1, Constructor::eo__40_40TypedList_2enil) { case_0_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
// EO program "$bv_umulo_elim_rec"
pub fn eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3, a4, a5];
match s.cached_program(ProgramId(52), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(52), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
if s.head_is(a4, 2, Constructor::eo__40_40TypedList_2econs) { case_1_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) } else { Ok(None) }
}
pub(super) fn body_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Term> {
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
if let Some(found) = match try_0_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, a2, a3, a4, a5) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term, a4: Term, a5: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40TypedList_2econs) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.construct(Constructor::eo_extract, &[v5, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v8, v10) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v12, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo_bvand) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24bv_5fumulo_5felim_5frec(s, v5, a1, v14, v13, v11, v7, a5, a0, a2, a3, v2)
}
pub(super) fn more_3_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a0: Term, a1: Term, v50: Term, a3: Term, v2: Term, a5: Term, v21: Term) -> CheckResult<Option<Term>> {
let v51 = match eo__24bv_5fumulo_5felim_5frec(s, a0, a1, v50, a3, v2, a5) { Ok(v) => v, Err(e) => return Err(e) };
let v52 = match s.apply(v21, v51) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v52))
}
pub(super) fn more_2_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, v5: Term, v38: Term, a5: Term, a0: Term, v36: Term, v35: Term, v33: Term, a1: Term, a3: Term, v2: Term, v21: Term) -> CheckResult<Option<Term>> {
let v39 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v40 = match s.builtin_core(EvalOp::Add, &[v38, v39]) { Ok(v) => v, Err(e) => return Err(e) };
let v41 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v42 = match s.builtin_core(EvalOp::Add, &[a5, v41]) { Ok(v) => v, Err(e) => return Err(e) };
let v43 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v44 = match s.builtin_core(EvalOp::Add, &[v42, v43]) { Ok(v) => v, Err(e) => return Err(e) };
let v45 = match s.construct(Constructor::eo_extract, &[v40, v44]) { Ok(v) => v, Err(e) => return Err(e) };
let v46 = match s.apply(v45, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v47 = match eo__24eo_5ftypeof(s, v46) { Ok(v) => v, Err(e) => return Err(e) };
let v48 = match eo__24eo_5fnil(s, v36, v47) { Ok(v) => v, Err(e) => return Err(e) };
let v49 = match s.apply(v35, v48) { Ok(v) => v, Err(e) => return Err(e) };
let v50 = match s.apply(v33, v49) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24bv_5fumulo_5felim_5frec(s, a0, a1, v50, a3, v2, a5, v21)
}
pub(super) fn more_1_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, a5: Term, v5: Term, v26: Term, a0: Term, v22: Term, a2: Term, a1: Term, a3: Term, v2: Term, v21: Term) -> CheckResult<Option<Term>> {
let v27 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.builtin_core(EvalOp::Add, &[a5, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.builtin_core(EvalOp::Add, &[v28, v29]) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.construct(Constructor::eo_extract, &[v26, v30]) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.apply(v31, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v33 = match s.apply(v22, v32) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match s.apply(v34, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v36 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.builtin_core(EvalOp::Add, &[a5, v37]) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24bv_5fumulo_5felim_5frec(s, v5, v38, a5, a0, v36, v35, v33, a1, a3, v2, v21)
}
pub(super) fn more_0_eo__24bv_5fumulo_5felim_5frec(s: &mut Store, v5: Term, a1: Term, v14: Term, v13: Term, v11: Term, v7: Term, a5: Term, a0: Term, a2: Term, a3: Term, v2: Term) -> CheckResult<Option<Term>> {
let v15 = match s.construct(Constructor::eo_extract, &[v5, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftypeof(s, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match eo__24eo_5fnil(s, v14, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v13, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v11, v19) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.apply(v7, v20) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_bvor) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match s.builtin_core(EvalOp::Add, &[a5, v23]) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.builtin_core(EvalOp::Neg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.builtin_core(EvalOp::Add, &[v24, v25]) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24bv_5fumulo_5felim_5frec(s, a5, v5, v26, a0, v22, a2, a1, a3, v2, v21)
}
pub(super) fn if_0_eo__24chain_5fm_5fresolve_5ffinal(s: &mut Store, condition: Term, v5: Term, v12: Term, v9: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
Ok(v5)
}
Some(false) => {
let v15 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_list(EvalOp::ListDiff, &[v16, a0, v19]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_list(EvalOp::ListConcat, &[v15, v20, v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v21)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24chain_5fm_5fresolve_5ffinal(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(v2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.builtin_core(EvalOp::Eq, &[a0, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match if_0_eo__24chain_5fm_5fresolve_5ffinal(s, v14, v5, v12, v9, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
#[inline(always)]
pub(super) fn try_0_eo__24chain_5fm_5fresolve_5ffinal(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo__40_40pair) { case_0_eo__24chain_5fm_5fresolve_5ffinal(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24chain_5fm_5fresolve_5ffinal(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24chain_5fm_5fresolve_5ffinal(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$chain_m_resolve_final"
pub fn eo__24chain_5fm_5fresolve_5ffinal(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24chain_5fm_5fresolve_5ffinal(s, a0, a1);
s.leave();
result
}
pub(super) fn if_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, condition: Term, a3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v7 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
Some(false) => {
Ok(a3)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, condition: Term, a3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
Ok(a3)
}
Some(false) => {
let v14 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_2_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, condition: Term, a3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v24 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.apply(v24, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v25)
}
Some(false) => {
Ok(a3)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_3_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, condition: Term, a3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
Ok(a3)
}
Some(false) => {
let v33 = match s.constant(Constructor::eo_not) { Ok(v) => v, Err(e) => return Err(e) };
let v34 = match s.apply(v33, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v34)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_4_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, v32: Term, v35: Term, v2: Term, v31: Term) -> CheckResult<Term> {
let v36 = match s.apply(v32, v35) { Ok(v) => v, Err(e) => return Err(e) };
let v37 = match s.apply(v36, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v38 = match s.apply(v31, v37) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v38)
}
pub(super) fn if_5_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, condition: Term, v5: Term, a2: Term, a3: Term, v2: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v11 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match if_1_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a2, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v13, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v17, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v12, v18) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v19)
}
Some(false) => {
let v20 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match if_2_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a2, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.apply(v23, v26) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.apply(v27, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.builtin_list(EvalOp::ListDiff, &[v22, a1, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.builtin_list(EvalOp::ListConcat, &[v21, v29, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v31 = match s.apply(v20, v30) { Ok(v) => v, Err(e) => return Err(e) };
let v32 = match s.constant(Constructor::eo_or) { Ok(v) => v, Err(e) => return Err(e) };
let v35 = match if_3_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a2, a3) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24chain_5fm_5fresolve_5frec_5fstep(s, v32, v35, v2, v31)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v9 = match if_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a2, a3) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_core(EvalOp::Eq, &[v9, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v39 = match if_5_eo__24chain_5fm_5fresolve_5frec_5fstep(s, v10, v5, a2, a3, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v39))
}
#[inline(always)]
pub(super) fn try_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo__40_40pair) { case_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$chain_m_resolve_rec_step"
pub fn eo__24chain_5fm_5fresolve_5frec_5fstep(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24chain_5fm_5fresolve_5frec_5fstep(s, a0, a1, a2, a3);
s.leave();
result
}
pub(super) fn case_0_eo__24chain_5fm_5fresolve_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v2 { return Ok(None); }
let v3 = match s.constant(Constructor::eo__40_40pair) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v5, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
// EO program "$chain_m_resolve_rec"
pub fn eo__24chain_5fm_5fresolve_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(55), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24chain_5fm_5fresolve_5frec(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(55), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24chain_5fm_5fresolve_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_and) { case_1_eo__24chain_5fm_5fresolve_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24chain_5fm_5fresolve_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24chain_5fm_5fresolve_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24chain_5fm_5fresolve_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24chain_5fm_5fresolve_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v15, v16)) = v14 else { return Ok(None); }
;
let v17 = match s.unapply(v15) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v18, v19)) = v17 else { return Ok(None); }
;
let v20 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v20 { return Ok(None); }
more_0_eo__24chain_5fm_5fresolve_5frec(s, v2, v9, v16, v5, v12, v19)
}
pub(super) fn more_0_eo__24chain_5fm_5fresolve_5frec(s: &mut Store, v2: Term, v9: Term, v16: Term, v5: Term, v12: Term, v19: Term) -> CheckResult<Option<Term>> {
let v21 = match eo__24chain_5fm_5fresolve_5frec(s, v2, v9, v16) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match eo__24chain_5fm_5fresolve_5frec_5fstep(s, v21, v5, v12, v19) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v22))
}
pub(super) fn case_0_eo__24chain_5fm_5fresolve(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_and) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24chain_5fm_5fresolve_5frec(s, v2, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24chain_5fm_5fresolve_5ffinal(s, v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_0_eo__24chain_5fm_5fresolve(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_and) { case_0_eo__24chain_5fm_5fresolve(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn body_eo__24chain_5fm_5fresolve(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24chain_5fm_5fresolve(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$chain_m_resolve"
pub fn eo__24chain_5fm_5fresolve(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24chain_5fm_5fresolve(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fBool) { case_0_eo__24compute_5fcard(s, a0) } else { Ok(None) }
}
pub(super) fn if_0_eo__24compute_5fcard(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v6 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v6)
}
Some(false) => {
let v7 = match s.literal(Lit::Numeral(Integer::from(2u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::Pow, &[v7, v2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_1_eo__24compute_5fcard(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v5 = match s.builtin_core(EvalOp::IsNeg, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match if_0_eo__24compute_5fcard(s, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
Some(false) => {
let v10 = match s.constant(Constructor::eo_int_2epow2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_1_eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_BitVec) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.builtin_core(EvalOp::IsZ, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match if_1_eo__24compute_5fcard(s, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_1_eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_BitVec) { case_1_eo__24compute_5fcard(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24compute_5fcard(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24compute_5fcard(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$compute_card"
pub fn eo__24compute_5fcard(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24compute_5fcard(s, a0);
s.leave();
result
}
pub(super) fn if_1_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, condition: Term, v1: Term, v2: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v7 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
Some(false) => {
let v8 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.construct(Constructor::eo__24emb_5fVar, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.builtin_list(EvalOp::ListFind, &[v8, a2, v9]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::IsNeg, &[v10]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v11)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.construct(Constructor::eo__24emb_5fVar, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_list(EvalOp::ListFind, &[v3, a1, v4]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::IsNeg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match if_1_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, v6, v1, v2, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v12)))
}
#[inline(always)]
pub(super) fn try_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_0_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
let v13 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_list(EvalOp::ListConcat, &[v13, v16, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, a1, v17])))
}
pub(super) fn requires_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, v1: Term, v2: Term) -> CheckResult<Term> {
if v1 != v2 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v3 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v3)
}
pub(super) fn case_2_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.construct(Constructor::eo__24emb_5fVar, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_list(EvalOp::ListFind, &[v3, a1, v4]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::IsNeg, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Not, &[v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v7)))
}
#[inline(always)]
pub(super) fn try_2_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_2_eo__24is_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_3_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__40quantifiers_5fskolemize, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
Ok(Some(Next::Again([v1, a1])))
}
#[inline(always)]
pub(super) fn try_3_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__40quantifiers_5fskolemize, a0) { case_3_eo__24is_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_5_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v0)))
}
// EO program "$is_closed_rec"
pub fn eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(929), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24is_5fclosed_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(929), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_4_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__40re_5funfold_5fpos_5fcomponent, a0) { case_4_eo__24is_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24is_5fclosed_5frec(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24is_5fclosed_5frec(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_5_eo__24is_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_0_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v5) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
let v12 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v10 != v12 { return Ok(None); }
let v13 = match eo__24is_5fclosed_5frec(s, v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.builtin_list(EvalOp::ListConcat, &[v14, v17, a1]) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24is_5fclosed_5frec(s, v2, v18, v13)
}
pub(super) fn case_1_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match eo__24is_5fclosed_5frec(s, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24is_5fclosed_5frec(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::And, &[v3, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v5)))
}
pub(super) fn case_4_eo__24is_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__40re_5funfold_5fpos_5fcomponent, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24is_5fclosed_5frec(s, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24is_5fclosed_5frec(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::And, &[v4, v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v6)))
}
pub(super) fn more_0_eo__24is_5fclosed_5frec(s: &mut Store, v2: Term, v18: Term, v13: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v19 = match eo__24is_5fclosed_5frec(s, v2, v18) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_core(EvalOp::And, &[v13, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v20)))
}
pub(super) fn case_3_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24is_5fclosed_5frec(s, a0, v0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match requires_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v4)))
}
// EO program "$contains_atomic_term_list_free_rec"
pub fn eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(58), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(58), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) {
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
pub(super) fn step_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_3_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_1_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, v1, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match if_0_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, v3, v2, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v6)))
}
pub(super) fn if_0_eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s: &mut Store, condition: Term, v2: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v4)
}
Some(false) => {
let v5 = match eo__24contains_5fatomic_5fterm_5flist_5ffree_5frec(s, v2, a1, a2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v5)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
Ok(Some(a2))
}
#[inline(always)]
pub(super) fn try_0_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eunion) { case_0_eo__24re_5fac_5fmerge(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_1_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_1_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2einter) { case_1_eo__24re_5fac_5fmerge(s, a0, a1, a2) } else { Ok(None) }
}
pub(super) fn case_2_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
if a2 != a1 { return Ok(None); }
Ok(Some(a1))
}
pub(super) fn more_0_eo__24re_5fac_5fmerge(s: &mut Store, v17: Term, v8: Term, a0: Term, v16: Term) -> CheckResult<Option<Term>> {
let v18 = match s.apply(v17, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.builtin_list(EvalOp::ListConcat, &[a0, v16, v18]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v19))
}
pub(super) fn case_3_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.unapply(v7) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v10, v11)) = v9 else { return Ok(None); }
;
if v10 != a0 { return Ok(None); }
let v12 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v12, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(a0, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_list(EvalOp::ListDiff, &[a0, v13, v15]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(a0, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24re_5fac_5fmerge(s, v17, v8, a0, v16)
}
pub(super) fn if_1_eo__24re_5fac_5fmerge(s: &mut Store, condition: Term, a0: Term, a2: Term, v5: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v10 = match s.apply(a0, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v13)
}
Some(false) => {
let v14 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_4_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListFind, &[a0, v7, a2]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::IsNeg, &[v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match if_1_eo__24re_5fac_5fmerge(s, v9, a0, a2, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
pub(super) fn if_2_eo__24re_5fac_5fmerge(s: &mut Store, condition: Term, a0: Term, a1: Term, v5: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v10 = match s.apply(a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v11, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v10, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v13)
}
Some(false) => {
let v14 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.apply(v14, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_5_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
if v4 != a0 { return Ok(None); }
let v6 = match s.apply(a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v6, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListFind, &[a0, v7, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::IsNeg, &[v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match if_2_eo__24re_5fac_5fmerge(s, v9, a0, a1, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
pub(super) fn case_6_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.apply(a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(a0, a2) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_RegLan) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5fnil(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v1, v3) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v0, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn body_eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_3_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_4_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_5_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_6_eo__24re_5fac_5fmerge(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$re_ac_merge"
pub fn eo__24re_5fac_5fmerge(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24re_5fac_5fmerge(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn more_0_eo__24re_5fconcat_5fmerge(s: &mut Store, v12: Term, v9: Term, v14: Term, v17: Term) -> CheckResult<Option<Term>> {
let v18 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(v18, v12) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.apply(v19, v9) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_list(EvalOp::ListConcat, &[v14, v17, v20]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v21))
}
pub(super) fn case_0_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v8, v9)) = v7 else { return Ok(None); }
;
let v10 = match s.unapply(v8) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v11, v12)) = v10 else { return Ok(None); }
;
let v13 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v11 != v13 { return Ok(None); }
let v14 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v2) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24re_5fconcat_5fmerge(s, v12, v9, v14, v17)
}
#[inline(always)]
pub(super) fn try_0_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2e_2b_2b) { case_0_eo__24re_5fconcat_5fmerge(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_1_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2enone) { case_1_eo__24re_5fconcat_5fmerge(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_2_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.apply(v8, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_2_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo_re_2e_2b_2b) { case_2_eo__24re_5fconcat_5fmerge(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_3_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
Ok(Some(a1))
}
#[inline(always)]
pub(super) fn try_3_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fre) { case_3_eo__24re_5fconcat_5fmerge(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_4_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
Ok(Some(a0))
}
#[inline(always)]
pub(super) fn try_4_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_str_2eto_5fre) { case_4_eo__24re_5fconcat_5fmerge(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_5_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.apply(v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.apply(v3, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v1, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn body_eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_3_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_4_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_5_eo__24re_5fconcat_5fmerge(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$re_concat_merge"
pub fn eo__24re_5fconcat_5fmerge(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24re_5fconcat_5fmerge(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eall) { case_0_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2enone) { case_1_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_2_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_re_2eallchar) { case_2_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn requires_0_eo__24re_5fnullable(s: &mut Store, v4: Term, v5: Term, v2: Term) -> CheckResult<Term> {
if v4 != v5 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v4) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v6 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Eq, &[v2, v6]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
pub(super) fn case_3_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.builtin_core(EvalOp::IsStr, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match requires_0_eo__24re_5fnullable(s, v4, v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
#[inline(always)]
pub(super) fn try_3_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_str_2eto_5fre) { case_3_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn case_4_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
#[inline(always)]
pub(super) fn try_4_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2e_2a) { case_4_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn case_5_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2erange) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
#[inline(always)]
pub(super) fn try_5_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2erange) { case_5_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
// EO program "$re_nullable"
pub fn eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(997), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24re_5fnullable(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(997), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_6_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2eunion) { case_6_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_7_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2einter) { case_7_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_8_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_re_2e_2b_2b) { case_8_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_9_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 1, Constructor::eo_re_2ecomp) { case_9_eo__24re_5fnullable(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_6_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24re_5fnullable(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24re_5fnullable(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Or, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_7_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24re_5fnullable(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24re_5fnullable(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::And, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_8_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24re_5fnullable(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24re_5fnullable(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::And, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v9))
}
pub(super) fn case_9_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2ecomp) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24re_5fnullable(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::Not, &[v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn cases_0_0_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_1_eo__24re_5fnullable(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24re_5fnullable(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_5_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
if v2 != v4 { return Ok(None); }
let v5 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_5_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_str_2eto_5fre) { case_5_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn if_1_eo__24derivative(s: &mut Store, condition: Term, v2: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Length, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_core(EvalOp::Add, &[v10, v11]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Extract, &[v2, v9, v12]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.apply(v8, v13) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
Some(false) => {
let v15 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_6_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::Extract, &[v2, v4, v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::Eq, &[v6, a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match if_1_eo__24derivative(s, v7, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v16))
}
#[inline(always)]
pub(super) fn try_6_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_str_2eto_5fre) { case_6_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn if_2_eo__24derivative(s: &mut Store, condition: Term, a0: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v10 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v10)
}
Some(false) => {
let v11 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match s.builtin_core(EvalOp::ToInt, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.builtin_core(EvalOp::Gt, &[v11, v12]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v13)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_3_eo__24derivative(s: &mut Store, condition: Term, v2: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v18 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v18)
}
Some(false) => {
let v19 = match s.builtin_core(EvalOp::ToInt, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match s.builtin_core(EvalOp::Gt, &[v19, v20]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v21)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_4_eo__24derivative(s: &mut Store, condition: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v24 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.apply(v24, v25) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v26)
}
Some(false) => {
let v27 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v27)
}
None => Ok(s.stuck()),
}
}
pub(super) fn more_5_eo__24derivative(s: &mut Store, v14: Term, v22: Term) -> CheckResult<Option<Term>> {
let v23 = match s.builtin_core(EvalOp::And, &[v14, v22]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match if_4_eo__24derivative(s, v23) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v28))
}
pub(super) fn case_7_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2erange) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_core(EvalOp::ToInt, &[v5]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::Eq, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match if_2_eo__24derivative(s, v9, a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.builtin_core(EvalOp::ToInt, &[v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.builtin_core(EvalOp::ToInt, &[a0]) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::Eq, &[v15, v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match if_3_eo__24derivative(s, v17, v2, a0) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24derivative(s, v14, v22)
}
#[inline(always)]
pub(super) fn try_7_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo_re_2erange) { case_7_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_8_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2enone) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_8_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo_re_2enone) { case_8_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_9_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_re_2eall) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_9_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo_re_2eall) { case_9_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_10_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_re_2eallchar) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_str_2eto_5fre) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.literal(Lit::Str(EoString::from_code_points(vec![]))) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
#[inline(always)]
pub(super) fn try_10_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 0, Constructor::eo_re_2eallchar) { case_10_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn cases_0_1_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_8_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_9_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_10_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
// EO program "$derivative"
pub fn eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(59), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24derivative(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(59), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo_re_2eunion) { case_0_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_1_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo_re_2e_2b_2b) { case_1_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_2_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 2, Constructor::eo_re_2einter) { case_2_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_3_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_re_2ecomp) { case_3_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_4_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a1, 1, Constructor::eo_re_2e_2a) { case_4_eo__24derivative(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match cases_0_0_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24derivative(s, a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24derivative(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24re_5fac_5fmerge(s, v7, v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_1_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2e_2b_2b) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match eo__24re_5fnullable(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match if_0_eo__24derivative(s, v7, a0, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_2_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_re_2einter) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24derivative(s, a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24derivative(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24re_5fac_5fmerge(s, v7, v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_3_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2ecomp) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match s.constant(Constructor::eo_re_2ecomp) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24derivative(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn case_4_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
if v1 != v3 { return Ok(None); }
let v4 = match eo__24derivative(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.constant(Constructor::eo_re_2e_2a) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24re_5fconcat_5fmerge(s, v4, v6) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v7))
}
pub(super) fn cases_0_0_eo__24derivative(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match try_0_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_5_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24derivative(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn if_0_eo__24derivative(s: &mut Store, condition: Term, a0: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v8 = match s.constant(Constructor::eo_re_2eunion) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24derivative(s, a0, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24derivative(s, a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match eo__24re_5fconcat_5fmerge(s, v10, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24re_5fac_5fmerge(s, v8, v9, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match eo__24derivative(s, a0, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24re_5fconcat_5fmerge(s, v13, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_1_eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_tuple_2eunit) { case_1_eo__24tuple_5farg_5flist(s, a0) } else { Ok(None) }
}
// EO program "$tuple_arg_list"
pub fn eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(1129), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24tuple_5farg_5flist(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(1129), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_tuple) { case_0_eo__24tuple_5farg_5flist(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24tuple_5farg_5flist(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24tuple_5farg_5flist(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24tuple_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24tuple_5farg_5flist(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v8, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_0_eo__24dt_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v7, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match eo__24tuple_5farg_5flist(s, v9) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
#[inline(always)]
pub(super) fn try_0_eo__24dt_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_tuple) { case_0_eo__24dt_5farg_5flist(s, a0) } else { Ok(None) }
}
pub(super) fn case_0_eo__24get_5farg_5flist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.apply(v3, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v1, v5])))
}
pub(super) fn case_1_eo__24get_5farg_5flist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
Ok(Some(Next::Done(a1)))
}
pub(super) fn step_eo__24get_5farg_5flist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24get_5farg_5flist_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24get_5farg_5flist_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24get_5farg_5flist_5frec(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24get_5farg_5flist_5frec(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$get_arg_list_rec"
pub fn eo__24get_5farg_5flist_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(914), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24get_5farg_5flist_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(914), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_1_eo__24dt_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24get_5farg_5flist_5frec(s, a0, v0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24dt_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24dt_5farg_5flist(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5farg_5flist(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$dt_arg_list"
pub fn eo__24dt_5farg_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24dt_5farg_5flist(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24dt_5fcollapse_5fupdater_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v3 { return Ok(None); }
let v4 = match s.apply(v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
// EO program "$dt_collapse_updater_rhs"
pub fn eo__24dt_5fcollapse_5fupdater_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(61), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5fcollapse_5fupdater_5frhs(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(61), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24dt_5fcollapse_5fupdater_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24dt_5fcollapse_5fupdater_5frhs(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5fcollapse_5fupdater_5frhs(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24dt_5fcollapse_5fupdater_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.literal(Lit::Numeral(Integer::from(1u32).neg())) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::Add, &[a2, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24dt_5fcollapse_5fupdater_5frhs(s, v1, a1, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.apply(v5, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
pub(super) fn case_0_eo__24dt_5feq_5fcons(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([v1, a1])))
}
pub(super) fn case_1_eo__24dt_5feq_5fcons(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([a0, v1])))
}
pub(super) fn if_0_eo__24dt_5feq_5fcons(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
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
pub(super) fn if_1_eo__24dt_5feq_5fcons(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
Some(false) => {
let v3 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::IsEq, &[a0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match if_0_eo__24dt_5feq_5fcons(s, v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_2_eo__24dt_5feq_5fcons(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v18 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v18)
}
Some(false) => {
let v19 = match eo__24eo_5fdt_5fselectors(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.builtin_core(EvalOp::IsOk, &[v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v20)
}
None => Ok(s.stuck()),
}
}
pub(super) fn if_3_eo__24dt_5feq_5fcons(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v15 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v15)
}
Some(false) => {
let v16 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.builtin_core(EvalOp::IsEq, &[a1, v16]) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match if_2_eo__24dt_5feq_5fcons(s, v17, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v21)
}
None => Ok(s.stuck()),
}
}
pub(super) fn requires_4_eo__24dt_5feq_5fcons(s: &mut Store, v22: Term, v23: Term) -> CheckResult<Term> {
if v22 != v23 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v22) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v24 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v24)
}
pub(super) fn if_5_eo__24dt_5feq_5fcons(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v12 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.builtin_core(EvalOp::IsEq, &[a1, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v22 = match if_3_eo__24dt_5feq_5fcons(s, v14, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match requires_4_eo__24dt_5feq_5fcons(s, v22, v23) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v25)
}
None => Ok(s.stuck()),
}
}
pub(super) fn requires_6_eo__24dt_5feq_5fcons(s: &mut Store, v9: Term, v10: Term, a0: Term, a1: Term) -> CheckResult<Term> {
if v9 != v10 { return Ok(s.stuck()); }
let stuck = match s.is_stuck(v9) { Ok(v) => v, Err(e) => return Err(e) };
if stuck { return Ok(s.stuck()); }
let v11 = match s.builtin_core(EvalOp::Eq, &[a0, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match if_5_eo__24dt_5feq_5fcons(s, v11, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v26)
}
pub(super) fn case_2_eo__24dt_5feq_5fcons(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::IsEq, &[a0, v0]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match if_1_eo__24dt_5feq_5fcons(s, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match requires_6_eo__24dt_5feq_5fcons(s, v9, v10, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v27)))
}
pub(super) fn step_eo__24dt_5feq_5fcons(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24dt_5feq_5fcons(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5feq_5fcons(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5feq_5fcons(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24dt_5feq_5fcons(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24dt_5feq_5fcons(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$dt_eq_cons"
pub fn eo__24dt_5feq_5fcons(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(63), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5feq_5fcons(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(63), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24dt_5ffind_5fcycle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if a1 != a0 { return Ok(None); }
Ok(Some(a3))
}
pub(super) fn case_0_eo__24is_5fcons_5fapp(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([v1])))
}
pub(super) fn if_0_eo__24is_5fcons_5fapp(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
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
pub(super) fn if_1_eo__24is_5fcons_5fapp(s: &mut Store, condition: Term, a0: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v2 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
Some(false) => {
let v3 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::IsEq, &[a0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match if_0_eo__24is_5fcons_5fapp(s, v4, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v8)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_1_eo__24is_5fcons_5fapp(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.builtin_core(EvalOp::IsEq, &[a0, v0]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match if_1_eo__24is_5fcons_5fapp(s, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v9)))
}
pub(super) fn step_eo__24is_5fcons_5fapp(s: &mut Store, a0: Term) -> CheckResult<Next<[Term; 1]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24is_5fcons_5fapp(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24is_5fcons_5fapp(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24is_5fcons_5fapp(s: &mut Store, mut a0: Term) -> CheckResult<Term> {
loop {
match step_eo__24is_5fcons_5fapp(s, a0) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
}
Err(e) => return Err(e),
}
}
}
// EO program "$is_cons_app"
pub fn eo__24is_5fcons_5fapp(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(930), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24is_5fcons_5fapp(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(930), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_2_eo__24dt_5ffind_5fcycle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
// EO program "$dt_find_cycle"
pub fn eo__24dt_5ffind_5fcycle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(64), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5ffind_5fcycle(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(64), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn body_eo__24dt_5ffind_5fcycle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(s.stuck()); }
let stuck3 = match s.is_stuck(a3) { Ok(v) => v, Err(e) => return Err(e) };
if stuck3 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24dt_5ffind_5fcycle(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5ffind_5fcycle(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5ffind_5fcycle(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24dt_5ffind_5fcycle(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a2 != v3 { return Ok(None); }
let v4 = match eo__24is_5fcons_5fapp(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24dt_5ffind_5fcycle(s, v2, a1, v4, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match if_0_eo__24dt_5ffind_5fcycle(s, v6, v1, a1, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn if_0_eo__24dt_5ffind_5fcycle(s: &mut Store, condition: Term, v1: Term, a1: Term, a3: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v7 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v7)
}
Some(false) => {
let v8 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24dt_5ffind_5fcycle(s, v1, a1, v8, a3) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v9)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.apply(v9, v10) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v11)))
}
#[inline(always)]
pub(super) fn try_0_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
if s.head_is(a0, 2, Constructor::eo_Tuple) { case_0_eo__24dt_5fget_5fconstructors(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match s.apply(v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v5)))
}
#[inline(always)]
pub(super) fn try_1_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
if s.head_is(a0, 0, Constructor::eo_UnitTuple) { case_1_eo__24dt_5fget_5fconstructors(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([v1])))
}
pub(super) fn case_1_eo__24eo_5fdatatype_5fconstructors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
// EO program "$eo_datatype_constructors_rec"
pub fn eo__24eo_5fdatatype_5fconstructors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2, a3];
match s.cached_program(ProgramId(74), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fdatatype_5fconstructors_5frec(s, a0, a1, a2, a3);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(74), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdatatype_5fconstructors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fedt_2esum, a2) { case_0_eo__24eo_5fdatatype_5fconstructors_5frec(s, a0, a1, a2, a3) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdatatype_5fconstructors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5fdatatype_5fconstructors_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fdatatype_5fconstructors_5frec(s, a0, a1, a2, a3) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_0_eo__24eo_5fdatatype_5fconstructors_5frec(s: &mut Store, a0: Term, a1: Term, a2: Term, a3: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fedt_2esum, a2) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.construct(Constructor::eo__24emb_5fDtCons, &[a0, a1, a3]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.apply(v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.native_op(NativeOp::NatSucc, &[a3]) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match eo__24eo_5fdatatype_5fconstructors_5frec(s, a0, a1, v2, v6) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.apply(v5, v7) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v8))
}
pub(super) fn case_0_eo__24eo_5fdt_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fDatatypeType, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5fdd_5flookup(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.native_nat_zero() { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5fdatatype_5fconstructors_5frec(s, v1, v2, v3, v4) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fdt_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fDatatypeType, a0) { case_0_eo__24eo_5fdt_5fconstructors(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fdt_5fconstructors_5fmain(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
Ok(s.stuck())
}
// EO program "$eo_dt_constructors_main"
pub fn eo__24eo_5fdt_5fconstructors_5fmain(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdt_5fconstructors_5fmain(s, a0);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5fdt_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5fdt_5fconstructors_5fmain(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fdt_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24eo_5fdt_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fdt_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_dt_constructors"
pub fn eo__24eo_5fdt_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fdt_5fconstructors(s, a0);
s.leave();
result
}
pub(super) fn case_3_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Option<Next<[Term; 1]>>> {
let v0 = match eo__24eo_5fdt_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v0)))
}
pub(super) fn step_eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Next<[Term; 1]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match try_0_eo__24dt_5fget_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24dt_5fget_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5fget_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_3_eo__24dt_5fget_5fconstructors(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24dt_5fget_5fconstructors(s: &mut Store, mut a0: Term) -> CheckResult<Term> {
loop {
match step_eo__24dt_5fget_5fconstructors(s, a0) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
}
Err(e) => return Err(e),
}
}
}
// EO program "$dt_get_constructors"
pub fn eo__24dt_5fget_5fconstructors(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0];
match s.cached_program(ProgramId(65), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5fget_5fconstructors(s, a0);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(65), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_UnitTuple) { case_0_eo__24tuple_5fget_5fselectors_5frec(s, a0, a1) } else { Ok(None) }
}
// EO program "$tuple_get_selectors_rec"
pub fn eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(1131), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24tuple_5fget_5fselectors_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(1131), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Tuple) { case_1_eo__24tuple_5fget_5fselectors_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24tuple_5fget_5fselectors_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24tuple_5fget_5fselectors_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
pub(super) fn case_1_eo__24tuple_5fget_5fselectors_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.construct(Constructor::eo_tuple_2eselect, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v7, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.literal(Lit::Numeral(Integer::from(1u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Add, &[a1, v10]) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24tuple_5fget_5fselectors_5frec(s, v2, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match s.apply(v9, v12) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v13))
}
pub(super) fn case_0_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo_tuple) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v7 { return Ok(None); }
let v8 = match s.constant(Constructor::eo_Tuple) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.apply(v8, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.apply(v9, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.literal(Lit::Numeral(Integer::from(0u32))) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24tuple_5fget_5fselectors_5frec(s, v10, v11) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v12))
}
#[inline(always)]
pub(super) fn try_0_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 2, Constructor::eo_Tuple) { case_0_eo__24dt_5fget_5fselectors(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_1_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo_UnitTuple) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo_tuple_2eunit) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v1 { return Ok(None); }
let v2 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
#[inline(always)]
pub(super) fn try_1_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo_UnitTuple) { case_1_eo__24dt_5fget_5fselectors(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_2_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5fdt_5fselectors(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(s.stuck()); }
if let Some(found) = match try_0_eo__24dt_5fget_5fselectors(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24dt_5fget_5fselectors(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5fget_5fselectors(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$dt_get_selectors"
pub fn eo__24dt_5fget_5fselectors(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24dt_5fget_5fselectors(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24dt_5fget_5fselectors_5fof_5fapp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
Ok(Some(Next::Again([a0, v1])))
}
pub(super) fn case_1_eo__24dt_5fget_5fselectors_5fof_5fapp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match eo__24dt_5fget_5fselectors(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v0)))
}
pub(super) fn step_eo__24dt_5fget_5fselectors_5fof_5fapp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24dt_5fget_5fselectors_5fof_5fapp(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5fget_5fselectors_5fof_5fapp(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24dt_5fget_5fselectors_5fof_5fapp(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24dt_5fget_5fselectors_5fof_5fapp(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$dt_get_selectors_of_app"
pub fn eo__24dt_5fget_5fselectors_5fof_5fapp(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(67), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5fget_5fselectors_5fof_5fapp(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(67), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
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
let v8 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
if v13 != v7 { return Ok(None); }
let v15 = match s.construct(Constructor::eo_update, &[v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(a2, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v17, v10, v18])))
}
pub(super) fn case_1_eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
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
let v8 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v9, v10)) = v8 else { return Ok(None); }
;
let v11 = match s.unapply(v9) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v12, v13)) = v11 else { return Ok(None); }
;
let v14 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v12 != v14 { return Ok(None); }
let v15 = match s.construct(Constructor::eo_update, &[v7]) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match s.apply(v15, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match s.apply(v16, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v18 = match s.apply(v13, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.apply(a2, v18) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v17, v10, v19])))
}
pub(super) fn case_2_eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Next<[Term; 3]>>> {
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
let v8 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v8 { return Ok(None); }
Ok(Some(Next::Done(a2)))
}
pub(super) fn step_eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Next<[Term; 3]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
let stuck2 = match s.is_stuck(a2) { Ok(v) => v, Err(e) => return Err(e) };
if stuck2 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match case_0_eo__24dt_5fupdater_5felim_5frhs(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24dt_5fupdater_5felim_5frhs(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24dt_5fupdater_5felim_5frhs(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, mut a0: Term, mut a1: Term, mut a2: Term) -> CheckResult<Term> {
loop {
match step_eo__24dt_5fupdater_5felim_5frhs(s, a0, a1, a2) {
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
// EO program "$dt_updater_elim_rhs"
pub fn eo__24dt_5fupdater_5felim_5frhs(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1, a2];
match s.cached_program(ProgramId(68), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24dt_5fupdater_5felim_5frhs(s, a0, a1, a2);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(68), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
pub(super) fn case_0_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fso_2eassume, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fso_2eassume, a0) { case_0_eo__24eo_5fStateObj_5fproven(s, a0) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fso_2eassume_5fpush, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fso_2eassume_5fpush, a0) { case_1_eo__24eo_5fStateObj_5fproven(s, a0) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fso_2eproven, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fso_2eproven, a0) { case_2_eo__24eo_5fStateObj_5fproven(s, a0) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5fStateObj_5fproven(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_1_eo__24eo_5fStateObj_5fproven(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match try_2_eo__24eo_5fStateObj_5fproven(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_StateObj_proven"
pub fn eo__24eo_5fStateObj_5fproven(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fStateObj_5fproven(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<FoldStep>> {
let v0 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
Ok(Some(FoldStep::Done(a0)))
}
pub(super) fn case_0_eo__24eo_5fis_5fbool_5ftype(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5ftypeof(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match s.constant(Constructor::eo__24emb_5fBool) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.builtin_core(EvalOp::Eq, &[v0, v1]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5fis_5fbool_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5fbool_5ftype(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_bool_type"
pub fn eo__24eo_5fis_5fbool_5ftype(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5fbool_5ftype(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v3 { return Ok(None); }
let v4 = match s.literal(Lit::Boolean(false)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v4)))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_0_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_2_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_lambda) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListConcat, &[v7, v5, a1]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v8])))
}
#[inline(always)]
pub(super) fn try_2_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a0, 2, Constructor::eo_lambda) { case_2_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_3_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_forall) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListConcat, &[v7, v5, a1]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v8])))
}
#[inline(always)]
pub(super) fn try_3_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a0, 2, Constructor::eo_forall) { case_3_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_4_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match s.unapply(v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.constant(Constructor::eo_exists) { Ok(v) => v, Err(e) => return Err(e) };
if v4 != v6 { return Ok(None); }
let v7 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match s.builtin_list(EvalOp::ListConcat, &[v7, v5, a1]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v2, v8])))
}
#[inline(always)]
pub(super) fn try_4_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a0, 2, Constructor::eo_exists) { case_4_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_6_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fUOp1, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
Ok(Some(Next::Again([v2, a1])))
}
#[inline(always)]
pub(super) fn try_6_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fUOp1, a0) { case_6_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_9_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v0)))
}
// EO program "$eo_is_closed_rec"
pub fn eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let cache_args = [a0, a1];
match s.cached_program(ProgramId(92), &cache_args) {
Ok(Some(value)) => { s.leave(); return Ok(value); },
Ok(None) => {},
Err(error) => { s.leave(); return Err(error); },
}
let result = body_eo__24eo_5fis_5fclosed_5frec(s, a0, a1);
s.leave();
if let Ok(value) = result { match s.cache_program(ProgramId(92), &cache_args, value) { Ok(v) => v, Err(e) => return Err(e) }; }
result
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fVar, a0) { case_1_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_7_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fUOp2, a0) { case_7_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
#[inline(always)]
pub(super) fn try_8_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.may_destruct(Constructor::eo__24emb_5fUOp3, a0) { case_8_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) } else { Ok(None) }
}
pub(super) fn body_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
pub(super) fn step_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(Next::Done(s.stuck())); }
let stuck1 = match s.is_stuck(a1) { Ok(v) => v, Err(e) => return Err(e) };
if stuck1 { return Ok(Next::Done(s.stuck())); }
if let Some(found) = match cases_0_0_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_0_1_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn case_1_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fVar, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.unapply(a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v4, v5)) = v3 else { return Ok(None); }
;
let v6 = match s.unapply(v4) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v7, v8)) = v6 else { return Ok(None); }
;
let v9 = match s.constant(Constructor::eo__24eo_5fList_5fcons) { Ok(v) => v, Err(e) => return Err(e) };
if v7 != v9 { return Ok(None); }
let v10 = match s.construct(Constructor::eo__24emb_5fVar, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v11 = match s.builtin_core(EvalOp::Eq, &[v10, v8]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match if_0_eo__24eo_5fis_5fclosed_5frec(s, v11, v1, v2, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v15)))
}
pub(super) fn case_5_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.unapply(a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some((v1, v2)) = v0 else { return Ok(None); }
;
let v3 = match eo__24eo_5fis_5fclosed_5frec(s, v1, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5fis_5fclosed_5frec(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::And, &[v3, v4]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v5)))
}
pub(super) fn case_7_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fUOp2, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24eo_5fis_5fclosed_5frec(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5fis_5fclosed_5frec(s, v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match s.builtin_core(EvalOp::And, &[v4, v5]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v6)))
}
pub(super) fn case_8_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fUOp3, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = fields[3];
let v5 = match eo__24eo_5fis_5fclosed_5frec(s, v2, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5fis_5fclosed_5frec(s, v3, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v7 = match s.builtin_core(EvalOp::And, &[v5, v6]) { Ok(v) => v, Err(e) => return Err(e) };
let v8 = match eo__24eo_5fis_5fclosed_5frec(s, v4, a1) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match s.builtin_core(EvalOp::And, &[v7, v8]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Done(v9)))
}
pub(super) fn cases_0_0_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if let Some(found) = match try_0_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_1_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_2_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_3_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_4_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_5_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_6_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match try_7_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_0_1_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if let Some(found) = match try_8_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_9_eo__24eo_5fis_5fclosed_5frec(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn if_0_eo__24eo_5fis_5fclosed_5frec(s: &mut Store, condition: Term, v1: Term, v2: Term, v5: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, false) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v12 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v12)
}
Some(false) => {
let v13 = match s.construct(Constructor::eo__24emb_5fVar, &[v1, v2]) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match eo__24eo_5fis_5fclosed_5frec(s, v13, v5) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v14)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24eo_5fis_5fclosed(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24eo_5fList_5fnil) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24eo_5fis_5fclosed_5frec(s, a0, v0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5fis_5fclosed(s: &mut Store, a0: Term) -> CheckResult<Term> {
let stuck0 = match s.is_stuck(a0) { Ok(v) => v, Err(e) => return Err(e) };
if stuck0 { return Ok(s.stuck()); }
if let Some(found) = match case_0_eo__24eo_5fis_5fclosed(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_is_closed"
pub fn eo__24eo_5fis_5fclosed(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fis_5fclosed(s, a0);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<FoldStep>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match eo__24eo_5fis_5fbool_5ftype(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match eo__24eo_5fis_5fclosed(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match s.builtin_core(EvalOp::And, &[v3, v4]) { Ok(v) => v, Err(e) => return Err(e) };
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(FoldStep::Push(v5, v1, v2)))
}
pub(super) fn step_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<FoldStep> {
if let Some(step) = match case_0_eo__24eo_5finvoke_5fassume_5flist(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(step); }
if let Some(step) = match case_1_eo__24eo_5finvoke_5fassume_5flist(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(step); }
Ok(FoldStep::Done(s.stuck()))
}
pub(super) fn scan_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<(Term, Vec<(Term, Term)>)> {
let mut pending = Vec::new();
let mut args = a1;
loop {
match step_eo__24eo_5finvoke_5fassume_5flist(s, a0, args) {
Ok(FoldStep::Done(state)) => return Ok((state, pending)),
Ok(FoldStep::Push(guard, term, tail)) => {
pending.push((guard, term));
args = tail;
}
Err(e) => return Err(e),
}
}
}
pub(super) fn case_0_eo__24eo_5fpush_5finput_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.construct(Constructor::eo__24emb_5fso_2eassume, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.construct(Constructor::eo__24emb_5fs_2econs, &[v1, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn case_1_eo__24eo_5fpush_5finput_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fpush_5finput_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5fpush_5finput_5fassume_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fpush_5finput_5fassume_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_push_input_assume_check"
pub fn eo__24eo_5fpush_5finput_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fpush_5finput_5fassume_5fcheck(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn unwind_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, state: Term, pending: &[(Term, Term)]) -> CheckResult<Term> {
let mut state = state;
let mut i = pending.len();
while i > 0 {
i -= 1;
let (guard, term) = pending[i];
state = match eo__24eo_5fpush_5finput_5fassume_5fcheck(s, guard, term, state) { Ok(v) => v, Err(e) => return Err(e) };
}
Ok(state)
}
pub(super) fn body_eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
let scanned = match scan_eo__24eo_5finvoke_5fassume_5flist(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) };
unwind_eo__24eo_5finvoke_5fassume_5flist(s, scanned.0, &scanned.1)
}
// EO program "$eo_invoke_assume_list", compiled to an iterative guarded fold
pub fn eo__24eo_5finvoke_5fassume_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5finvoke_5fassume_5flist(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5finvoke_5fcmd_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.constant(Constructor::eo__24emb_5fcmdl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
Ok(Some(Next::Done(a0)))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5finvoke_5fcmd_5flist(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if s.head_is(a1, 0, Constructor::eo__24emb_5fcmdl_2enil) { case_0_eo__24eo_5finvoke_5fcmd_5flist(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5finvoke_5fcmd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5finvoke_5fcmd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.head_is(a0, 0, Constructor::eo__24emb_5fs_2eStuck) { case_0_eo__24eo_5finvoke_5fcmd(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fpush_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.construct(Constructor::eo__24emb_5fso_2eassume_5fpush, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.construct(Constructor::eo__24emb_5fs_2econs, &[v1, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn case_1_eo__24eo_5fpush_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fpush_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5fpush_5fassume_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fpush_5fassume_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_push_assume_check"
pub fn eo__24eo_5fpush_5fassume_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fpush_5fassume_5fcheck(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5finvoke_5fcmd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fcmd_2eassume_5fpush, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = match eo__24eo_5fis_5fbool_5ftype(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24eo_5fis_5fclosed(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.builtin_core(EvalOp::And, &[v2, v3]) { Ok(v) => v, Err(e) => return Err(e) };
let v5 = match eo__24eo_5fpush_5fassume_5fcheck(s, v4, v1, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
#[inline(always)]
pub(super) fn try_1_eo__24eo_5finvoke_5fcmd(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fcmd_2eassume_5fpush, a1) { case_1_eo__24eo_5finvoke_5fcmd(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_0_eo__24eo_5fpush_5fproven_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.literal(Lit::Boolean(true)) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.construct(Constructor::eo__24emb_5fso_2eproven, &[a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match s.construct(Constructor::eo__24emb_5fs_2econs, &[v1, a2]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn case_1_eo__24eo_5fpush_5fproven_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5fpush_5fproven_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5fpush_5fproven_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5fpush_5fproven_5fcheck(s, a0, a1, a2) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_push_proven_check"
pub fn eo__24eo_5fpush_5fproven_5fcheck(s: &mut Store, a0: Term, a1: Term, a2: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5fpush_5fproven_5fcheck(s, a0, a1, a2);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fs_2econs, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = match s.destruct(Constructor::eo__24emb_5fso_2eproven, v1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v3 else { return Ok(None); }
;
let v4 = fields[0];
let v5 = match s.builtin_core(EvalOp::Eq, &[v4, a1]) { Ok(v) => v, Err(e) => return Err(e) };
let v6 = match eo__24eo_5fpush_5fproven_5fcheck(s, v5, v4, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v6))
}
#[inline(always)]
pub(super) fn try_0_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if s.may_destruct(Constructor::eo__24emb_5fs_2econs, a0) { case_0_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s, a0, a1) } else { Ok(None) }
}
pub(super) fn case_1_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match s.constant(Constructor::eo__24emb_5fs_2eStuck) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match try_0_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_invoke_cmd_check_proven"
pub fn eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5finvoke_5fcmd_5fcheck_5fproven(s, a0, a1);
s.leave();
result
}
