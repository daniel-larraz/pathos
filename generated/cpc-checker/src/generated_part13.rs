//! Generated functions, module 13 of 14.
#[allow(unused_imports)]
use super::*;
use crate::*;
pub(super) fn case_4_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eexists_5fstring_5flength) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eexists_5fstring_5flength) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5ftype(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_5_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eexists_5fstring_5flength) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eexists_5fstring_5flength) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_6_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2einstantiate) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2einstantiate) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match eo__24eo_5ftranslatable_5flist(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_7_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2einstantiate) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2einstantiate) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_1_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_2_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_3_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_4_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_5_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_6_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_7_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_8_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2ealpha_5fequiv) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ealpha_5fequiv) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5flist(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5flist(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_9_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2ealpha_5fequiv) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2ealpha_5fequiv) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_10_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5feq_5fsingleton_5femp) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5feq_5fsingleton_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_11_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5feq_5fsingleton_5femp) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5feq_5fsingleton_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_0_eo__24eo_5ftranslatable_5fwf_5felem(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5fto_5fsmt(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24smtx_5ftypeof(s, v0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match eo__24smtx_5ftype_5fwf_5fcomponent(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v2))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fwf_5felem(s: &mut Store, a0: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fwf_5felem(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_wf_elem"
pub fn eo__24eo_5ftranslatable_5fwf_5felem(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fwf_5felem(s, a0);
s.leave();
result
}
pub(super) fn case_12_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fmember_5fsingleton) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fmember_5fsingleton) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v8 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftranslatable_5fwf_5felem(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_op(NativeOp::And, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_13_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fmember_5fsingleton) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fmember_5fsingleton) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_14_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fmember_5femp) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fmember_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_15_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fmember_5femp) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fmember_5femp) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_8_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_9_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_10_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_11_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_12_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_13_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_14_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_15_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_16_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5finter_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5finter_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_17_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5finter_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5finter_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_18_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5finter_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5finter_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_19_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5finter_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5finter_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_20_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_21_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_22_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_23_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_16_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_17_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_18_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_19_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_20_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_21_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_22_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_23_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_24_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5funion_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5funion_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_25_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5funion_5femp1) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5funion_5femp1) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_26_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5funion_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5funion_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_27_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5funion_5femp2) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5funion_5femp2) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_28_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fchoose_5fsingleton) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fchoose_5fsingleton) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match eo__24eo_5ftranslatable_5fwf_5felem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_29_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fchoose_5fsingleton) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fchoose_5fsingleton) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_30_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5fself) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v8 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftranslatable_5ftype(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_op(NativeOp::And, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_31_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fminus_5fself) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fminus_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_24_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_25_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_26_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_27_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_28_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_29_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_30_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_31_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_32_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fis_5fempty_5felim) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fis_5fempty_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v8 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftranslatable_5ftype(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_op(NativeOp::And, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_33_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2esets_5fis_5fempty_5felim) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2esets_5fis_5fempty_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn more_0_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_34_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_0_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_35_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5frange) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn more_1_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_36_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_1_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_37_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn more_2_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_38_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_2_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_39_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fempty_5fstart_5fneg) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_32_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_33_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_34_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_35_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_36_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_37_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_38_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_39_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_3_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v8: Term, v11: Term, v14: Term, v17: Term, v21: Term, v20: Term) -> CheckResult<Option<Term>> {
let v22 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v23 = match eo__24eo_5ftranslatable_5fterm(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
let v24 = match eo__24eo_5ftranslatable_5fterm(s, v14) { Ok(v) => v, Err(e) => return Err(e) };
let v25 = match eo__24eo_5ftranslatable_5ftype(s, v17) { Ok(v) => v, Err(e) => return Err(e) };
let v26 = match s.native_op(NativeOp::And, &[v24, v25]) { Ok(v) => v, Err(e) => return Err(e) };
let v27 = match s.native_op(NativeOp::And, &[v23, v26]) { Ok(v) => v, Err(e) => return Err(e) };
let v28 = match s.native_op(NativeOp::And, &[v22, v27]) { Ok(v) => v, Err(e) => return Err(e) };
let v29 = match s.native_op(NativeOp::And, &[v21, v28]) { Ok(v) => v, Err(e) => return Err(e) };
let v30 = match s.native_op(NativeOp::And, &[v20, v29]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v30))
}
pub(super) fn case_40_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v19 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v18 != v19 { return Ok(None); }
let v20 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v21 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
more_3_eo__24eo_5ftranslatable_5frule_5fargs(s, v8, v11, v14, v17, v21, v20)
}
pub(super) fn case_41_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fsubstr_5fstart_5fgeq_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn more_4_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_42_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_4_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_43_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn more_5_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_44_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_5_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_45_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fconcat_5funify_5fbase_5frev) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_46_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5fchar) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5fchar) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_47_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fcontains_5fchar) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fcontains_5fchar) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_40_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_41_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_42_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_43_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_44_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_45_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_46_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_47_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn more_6_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, v16: Term, v17: Term, v15: Term, v14: Term) -> CheckResult<Option<Term>> {
let v18 = match s.native_op(NativeOp::And, &[v16, v17]) { Ok(v) => v, Err(e) => return Err(e) };
let v19 = match s.native_op(NativeOp::And, &[v15, v18]) { Ok(v) => v, Err(e) => return Err(e) };
let v20 = match s.native_op(NativeOp::And, &[v14, v19]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v20))
}
pub(super) fn case_48_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v14 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v16 = match eo__24eo_5ftranslatable_5fterm(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v17 = match eo__24eo_5ftranslatable_5ftype(s, v11) { Ok(v) => v, Err(e) => return Err(e) };
more_6_eo__24eo_5ftranslatable_5frule_5fargs(s, v16, v17, v15, v14)
}
pub(super) fn case_49_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fconcat_5frec) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_50_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v8 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftranslatable_5ftype(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_op(NativeOp::And, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_51_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5flen_5feq_5fzero_5fbase) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_52_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fself) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_53_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5findexof_5fself) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5findexof_5fself) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_54_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v11 = match eo__24eo_5ftranslatable_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v12 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v13 = match eo__24eo_5ftranslatable_5ftype(s, v8) { Ok(v) => v, Err(e) => return Err(e) };
let v14 = match s.native_op(NativeOp::And, &[v12, v13]) { Ok(v) => v, Err(e) => return Err(e) };
let v15 = match s.native_op(NativeOp::And, &[v11, v14]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v15))
}
pub(super) fn case_55_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2estr_5fsubstr_5fchar_5fstart_5feq_5flen) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_48_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_49_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_50_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_51_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_52_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_53_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_54_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_55_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_56_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5flen_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5flen_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match eo__24eo_5ftranslatable_5fwf_5felem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_57_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5flen_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5flen_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_58_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5fnth_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5fnth_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match eo__24eo_5ftranslatable_5fwf_5felem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_59_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5fnth_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5fnth_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_60_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5frev_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5frev_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v1 else { return Ok(None); }
;
let v2 = fields[0];
let v3 = fields[1];
let v4 = match s.constant(Constructor::eo__24emb_5fal_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if v3 != v4 { return Ok(None); }
let v5 = match eo__24eo_5ftranslatable_5fwf_5felem(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v5))
}
pub(super) fn case_61_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2eseq_5frev_5funit) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2eseq_5frev_5funit) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn case_0_eo__24eo_5ftranslatable_5fwf_5fterm(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5ftranslatable_5fterm(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24eo_5fto_5fsmt(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v2 = match eo__24smtx_5ftypeof(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match eo__24smtx_5ftype_5fwf(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v4 = match s.native_op(NativeOp::And, &[v0, v3]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fwf_5fterm(s: &mut Store, a0: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fwf_5fterm(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_wf_term"
pub fn eo__24eo_5ftranslatable_5fwf_5fterm(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fwf_5fterm(s, a0);
s.leave();
result
}
pub(super) fn case_62_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2edistinct_5fbinary_5felim) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2edistinct_5fbinary_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.destruct(Constructor::eo__24emb_5fal_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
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
let v8 = match eo__24eo_5ftranslatable_5fwf_5fterm(s, v2) { Ok(v) => v, Err(e) => return Err(e) };
let v9 = match eo__24eo_5ftranslatable_5fterm(s, v5) { Ok(v) => v, Err(e) => return Err(e) };
let v10 = match s.native_op(NativeOp::And, &[v8, v9]) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v10))
}
pub(super) fn case_63_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if !s.head_is(a0, 0, Constructor::eo__24emb_5fr_2edistinct_5fbinary_5felim) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fr_2edistinct_5fbinary_5felim) { Ok(v) => v, Err(e) => return Err(e) };
if a0 != v0 { return Ok(None); }
let v1 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_56_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_57_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_58_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_59_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_60_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_61_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_62_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match case_63_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_0_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_1_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_2_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_3_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_4_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_5_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_6_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
if let Some(found) = match cases_0_7_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn case_64_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5ftranslatable_5fargs(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match case_64_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
if let Some(found) = match cases_0_8_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(Some(found)); }
Ok(None)
}
pub(super) fn body_eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match cases_1_0_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match cases_1_1_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_rule_args"
pub fn eo__24eo_5ftranslatable_5frule_5fargs(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5frule_5fargs(s, a0, a1);
s.leave();
result
}
pub(super) fn case_1_eo__24eo_5ftranslatable_5fcmd(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fcmd_2estep, a0) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v3 = fields[2];
let v4 = match eo__24eo_5ftranslatable_5frule_5fargs(s, v1, v2) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v4))
}
pub(super) fn case_2_eo__24eo_5ftranslatable_5fcmd(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.native_bool(true) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v0))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fcmd(s: &mut Store, a0: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fcmd(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5ftranslatable_5fcmd(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_2_eo__24eo_5ftranslatable_5fcmd(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_cmd"
pub fn eo__24eo_5ftranslatable_5fcmd(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fcmd(s, a0);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
if !s.head_is(a1, 0, Constructor::eo__24emb_5fcmdl_2enil) {
return Ok(None);
}
let v0 = match s.constant(Constructor::eo__24emb_5fcmdl_2enil) { Ok(v) => v, Err(e) => return Err(e) };
if a1 != v0 { return Ok(None); }
Ok(Some(Next::Done(a0)))
}
pub(super) fn if_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, condition: Term, v1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, true) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v3 = match eo__24eo_5ftranslatable_5fcmd(s, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v3)
}
Some(false) => {
let v4 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v4)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Next<[Term; 2]>>> {
let v0 = match s.destruct(Constructor::eo__24emb_5fcmdl_2econs, a1) { Ok(v) => v, Err(e) => return Err(e) };
let Some(fields) = v0 else { return Ok(None); }
;
let v1 = fields[0];
let v2 = fields[1];
let v5 = match if_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, a0, v1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(Next::Again([v5, v2])))
}
pub(super) fn step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Next<[Term; 2]>> {
match s.tick() { Ok(v) => v, Err(e) => return Err(e) };
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
if let Some(found) = match case_1_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(Next::Done(s.stuck()))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, mut a0: Term, mut a1: Term) -> CheckResult<Term> {
loop {
match step_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, a0, a1) {
Ok(Next::Done(value)) => return Ok(value),
Ok(Next::Again(next)) => {
a0 = next[0];
a1 = next[1];
}
Err(e) => return Err(e),
}
}
}
// EO program "$eo_translatable_cmd_list_from"
pub fn eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, a0, a1);
s.leave();
result
}
pub(super) fn case_0_eo__24eo_5ftranslatable_5fcmd_5flist(s: &mut Store, a0: Term) -> CheckResult<Option<Term>> {
let v0 = match s.native_bool(true) { Ok(v) => v, Err(e) => return Err(e) };
let v1 = match eo__24eo_5ftranslatable_5fcmd_5flist_5ffrom(s, v0, a0) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v1))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fcmd_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fcmd_5flist(s, a0) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_cmd_list"
pub fn eo__24eo_5ftranslatable_5fcmd_5flist(s: &mut Store, a0: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fcmd_5flist(s, a0);
s.leave();
result
}
pub(super) fn if_0_eo__24eo_5ftranslatable_5fproof(s: &mut Store, condition: Term, a1: Term) -> CheckResult<Term> {
let branch = match s.boolean_value(condition, true) { Ok(v) => v, Err(e) => return Err(e) };
match branch {
Some(true) => {
let v1 = match eo__24eo_5ftranslatable_5fcmd_5flist(s, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v1)
}
Some(false) => {
let v2 = match s.native_bool(false) { Ok(v) => v, Err(e) => return Err(e) };
Ok(v2)
}
None => Ok(s.stuck()),
}
}
pub(super) fn case_0_eo__24eo_5ftranslatable_5fproof(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Option<Term>> {
let v0 = match eo__24eo_5ftranslatable_5fargs(s, a0) { Ok(v) => v, Err(e) => return Err(e) };
let v3 = match if_0_eo__24eo_5ftranslatable_5fproof(s, v0, a1) { Ok(v) => v, Err(e) => return Err(e) };
Ok(Some(v3))
}
pub(super) fn body_eo__24eo_5ftranslatable_5fproof(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
if let Some(found) = match case_0_eo__24eo_5ftranslatable_5fproof(s, a0, a1) { Ok(v) => v, Err(e) => return Err(e) } { return Ok(found); }
Ok(s.stuck())
}
// EO program "$eo_translatable_proof"
pub fn eo__24eo_5ftranslatable_5fproof(s: &mut Store, a0: Term, a1: Term) -> CheckResult<Term> {
match s.enter() { Ok(v) => v, Err(e) => return Err(e) };
let result = body_eo__24eo_5ftranslatable_5fproof(s, a0, a1);
s.leave();
result
}
// The entry points of checking, to be called on the checker's stack (see
// front.rs): they call generated functions, and nothing generated calls
// them, so the generator puts them after all the generated functions.
impl Store {
    /// Check the entire proof state machine, including typing, assumptions,
    /// step-pop, premise lookup and the final closed refutation test. To be
    /// called on the checker's stack: see `Store::check_refutation`.
    pub(crate) fn check_refutation_inner(&mut self, assumptions: Term, commands: Term) -> CheckResult<bool> {
        self.calls = 0;
        let answer = generated::eo__24eo_5fchecker_5fis_5frefutation(self, assumptions, commands)?;
        self.is_native_true(answer)
    }
    /// The verdict on a proof. To be called on the checker's stack: see
    /// `Store::check_proof`.
    pub(crate) fn check_proof_inner(&mut self, assumptions: Term, commands: Term) -> CheckResult<Verdict> {
        if !self.check_refutation_inner(assumptions, commands)? {
            return Ok(Verdict::Incorrect);
        }
        // The side conditions are compiled from Eunoia like the checker is:
        // they are $eo_translatable_proof of
        // plugins/model_smt/translation_checks.eo, whose per-rule cases are
        // what the input's semantics says with `define-rule ... :args`. A
        // result that is not true, a stuck one included, is not a proof of
        // the translated formula.
        if !self.translatable(assumptions, commands)? {
            return Ok(Verdict::Incomplete);
        }
        Ok(Verdict::Correct)
    }

    fn translatable(&mut self, assumptions: Term, commands: Term) -> CheckResult<bool> {
        let b = generated::eo__24eo_5ftranslatable_5fproof(self, assumptions, commands)?; self.is_native_true(b)
    }
}
