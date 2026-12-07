module
public import $PROOFS$.Head
public import $PROOFS$.Part62
public import $CHECKER$
public import $CALC$.Logos
import all $CALC$.Logos
public import $CALC$.SmtTranslate
import all $CALC$.SmtTranslate
public import $CALC$.SmtModel
import all $CALC$.SmtModel
public import $CMD_TRANSLATION$
import all $CMD_TRANSLATION$
public import $CASES$
import all $CASES$
public import PathosProofs.Generated

/-!
# The proofs about the generated functions

Written by Ethos's rust-meta with the functions: for each program, that its
Rust computes what logos's function of the same name does. Do not edit.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 8000

@[expose] public section

namespace pathos_compiled_checker

open Aeneas Aeneas.Std Result
open Eo hiding Term
open Smtm
open generated generated.part0 generated.part1 generated.part2 generated.part3 generated.part4 generated.part5 generated.part6 generated.part7 generated.part8 generated.part9 generated.part10 generated.part11 generated.part12

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1438 (n : Nat) (ih : Specs n) (s281 : Store) (v1414 a0 v2 : Term) {x_v1414 x_a0 x_v2 : Eo.Term}
    (hinv281 : s281.Inv) (h64 : Platform64) (hrem : s281.remaining ≤ n) (h_v1414 : Represents.rep s281 v1414 x_v1414) (h_a0 : Represents.rep s281 a0 x_a0) (h_v2 : Represents.rep s281 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_97_eo__24str_5fre_5fconsume s281 v1414 a0 v2 ⦃ r s' => s'.Inv ∧ s281.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1414 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_97_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s281
  rcases Store.boolean_value_term h_v1414 with ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩ | ⟨hx_1415, hbv_1415⟩
  · ite_branch hbv_1415
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s281 hinv281 h64 as ⟨v1415, s282, hinv282, h_v1415⟩ growing hG carrying h_a0 h_v2 dropping h_v1414
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s282 hinv282 h64 as ⟨v1416, s283, hinv283, h_v1416⟩ growing hG carrying h_a0 h_v2 h_v1415 dropping
    step as ⟨e_v1417, he_v1417⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v1417 (by rw [he_v1417]; rfl) h_v1416 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1417, s284, hinv284, h_v1417⟩ growing hG carrying h_a0 h_v2 h_v1415 dropping h_v1416 he_v1417 e_v1417 v1416
    store_step with ih.eo__24str_5fflatten s284 v1417 _ hinv284 h64 (hG.rem hrem) h_v1417 as ⟨v1418, s285, hinv285, h_v1418⟩ growing hG carrying h_a0 h_v2 h_v1415 dropping h_v1417 v1417
    step as ⟨e_v1419, he_v1419⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v1419 (by rw [he_v1419]; rfl) h_v1415 h_v1418 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1419, s286, hinv286, h_v1419⟩ growing hG carrying h_a0 h_v2 dropping h_v1415 h_v1418 he_v1419 e_v1419 v1415 v1418
    ite_done hinv286 hG with (eo_ite_true_rep _ hx_1415 h_v1419)
  · ite_branch hbv_1415
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s281 hinv281 h64 as ⟨v1420, s282, hinv282, h_v1420⟩ growing hG carrying h_a0 h_v2 dropping h_v1414
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s282 hinv282 h64 as ⟨v1421, s283, hinv283, h_v1421⟩ growing hG carrying h_a0 h_v2 h_v1420 dropping hinv282 s282
    step as ⟨e_v1422, he_v1422⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s283 e_v1422 (by rw [he_v1422]; rfl) h_v1421 h_a0 hinv283 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1422, s284, hinv284, h_v1422⟩ growing hG carrying h_a0 h_v2 h_v1420 dropping h_v1421 he_v1422 hinv283 e_v1422 s283 v1421
    store_step with ih.eo__24str_5fflatten s284 v1422 _ hinv284 h64 (hG.rem hrem) h_v1422 as ⟨v1423, s285, hinv285, h_v1423⟩ growing hG carrying h_a0 h_v2 h_v1420 dropping h_v1422 hinv284 s284 v1422
    step as ⟨e_v1424, he_v1424⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s285 e_v1424 (by rw [he_v1424]; rfl) h_v1420 h_v1423 hinv285 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1424, s286, hinv286, h_v1424⟩ growing hG carrying h_a0 h_v2 dropping h_v1420 h_v1423 he_v1424 hinv285 e_v1424 s285 v1420 v1423
    store_step with Store.literal_boolean_spec s286 true hinv286 h64 as ⟨v1425, s287, hinv287, h_v1425⟩ growing hG carrying h_a0 h_v2 h_v1424 dropping hinv286 s286
    store_step with ih.eo__24re_5fflatten s287 v1425 v2 _ _ hinv287 h64 (hG.rem hrem) h_v1425 h_v2 as ⟨v1426, s288, hinv288, h_v1426⟩ growing hG carrying h_a0 h_v1424 dropping h_v1425 h_v2 hinv287 s287 v1425 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s288 hinv288 h64 as ⟨v1427, s289, hinv289, h_v1427⟩ growing hG carrying h_a0 h_v1424 h_v1426 dropping hinv288 s288
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s289 _ _ rfl hinv289 h64 as ⟨v1428, s290, hinv290, h_v1428⟩ growing hG carrying h_a0 h_v1424 h_v1426 h_v1427 dropping hinv289 s289
    store_step with Store.apply_rep s290 v1427 v1428 _ _ hinv290 h64 h_v1427 h_v1428 (by ns_tac) (by ns_tac) as ⟨v1429, s291, hinv291, h_v1429⟩ growing hG carrying h_a0 h_v1424 h_v1426 dropping h_v1427 h_v1428 hinv290 s290 v1427 v1428
    store_step with ih.eo__24re_5frev_5fmap_5frev s291 v1426 v1429 _ _ hinv291 h64 (hG.rem hrem) h_v1426 h_v1429 as ⟨v1430, s292, hinv292, h_v1430⟩ growing hG carrying h_a0 h_v1424 dropping h_v1426 h_v1429 hinv291 s291 v1426 v1429
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s292 hinv292 h64 as ⟨v1431, s293, hinv293, h_v1431⟩ growing hG carrying h_a0 h_v1424 h_v1430 dropping hinv292 s292
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s293 hinv293 h64 as ⟨v1432, s294, hinv294, h_v1432⟩ growing hG carrying h_a0 h_v1424 h_v1430 h_v1431 dropping hinv293 s293
    step as ⟨e_v1433, he_v1433⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s294 e_v1433 (by rw [he_v1433]; rfl) h_v1432 h_a0 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1433, s295, hinv295, h_v1433⟩ growing hG carrying h_v1424 h_v1430 h_v1431 dropping h_a0 h_v1432 he_v1433 hinv294 e_v1433 s294 v1432
    store_step with ih.eo__24str_5fflatten s295 v1433 _ hinv295 h64 (hG.rem hrem) h_v1433 as ⟨v1434, s296, hinv296, h_v1434⟩ growing hG carrying h_v1424 h_v1430 h_v1431 dropping h_v1433 hinv295 s295 v1433
    step as ⟨e_v1435, he_v1435⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s296 e_v1435 (by rw [he_v1435]; rfl) h_v1431 h_v1434 hinv296 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1435, s297, hinv297, h_v1435⟩ growing hG carrying h_v1424 h_v1430 dropping h_v1431 h_v1434 he_v1435 hinv296 e_v1435 s296 v1431 v1434
    store_step with ih.eo__24str_5fre_5fconsume_5frec s297 v1424 v1430 v1435 _ _ _ hinv297 h64 (hG.rem hrem) h_v1424 h_v1430 h_v1435 as ⟨v1436, s298, hinv298, h_v1436⟩ growing hG carrying dropping h_v1424 h_v1430 h_v1435 hinv297 s297 v1424 v1430 v1435
    store_step with ih.eo__24str_5fmembership_5fstr s298 v1436 _ hinv298 h64 (hG.rem hrem) h_v1436 as ⟨v1437, s299, hinv299, h_v1437⟩ growing hG carrying dropping h_v1436 hinv298 s298 v1436
    ite_done hinv299 hG with (eo_ite_false_rep _ hx_1415 h_v1437)
  · ite_branch hbv_1415
    ite_stuck hinv281 hG with hx_1415

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1490 (n : Nat) (ih : Specs n) (s309 : Store) (v1465 v2 a0 : Term) {x_v1465 x_v2 x_a0 : Eo.Term}
    (hinv309 : s309.Inv) (h64 : Platform64) (hrem : s309.remaining ≤ n) (h_v1465 : Represents.rep s309 v1465 x_v1465) (h_v2 : Represents.rep s309 v2 x_v2) (h_a0 : Represents.rep s309 a0 x_a0) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_99_eo__24str_5fre_5fconsume s309 v1465 v2 a0 ⦃ r s' => s'.Inv ∧ s309.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1465 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_99_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s309
  rcases Store.boolean_value_term h_v1465 with ⟨hx_1466, hbv_1466⟩ | ⟨hx_1466, hbv_1466⟩ | ⟨hx_1466, hbv_1466⟩
  · ite_branch hbv_1466
    store_step with Store.literal_boolean_spec s309 true hinv309 h64 as ⟨v1466, s310, hinv310, h_v1466⟩ growing hG carrying h_a0 h_v2 dropping h_v1465
    store_step with ih.eo__24re_5fflatten s310 v1466 v2 _ _ hinv310 h64 (hG.rem hrem) h_v1466 h_v2 as ⟨v1467, s311, hinv311, h_v1467⟩ growing hG carrying h_a0 h_v2 dropping h_v1466 v1466
    store_step with CtorSpec.eo_str_2eto_5fre.constant s311 hinv311 h64 as ⟨v1468, s312, hinv312, h_v1468⟩ growing hG carrying h_a0 h_v2 h_v1467 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s312 _ _ rfl hinv312 h64 as ⟨v1469, s313, hinv313, h_v1469⟩ growing hG carrying h_a0 h_v2 h_v1467 h_v1468 dropping
    store_step with Store.apply_rep s313 v1468 v1469 _ _ hinv313 h64 h_v1468 h_v1469 (by ns_tac) (by ns_tac) as ⟨v1470, s314, hinv314, h_v1470⟩ growing hG carrying h_a0 h_v2 h_v1467 dropping h_v1468 h_v1469 v1468 v1469
    store_step with ih.eo__24re_5frev_5fmap_5frev s314 v1467 v1470 _ _ hinv314 h64 (hG.rem hrem) h_v1467 h_v1470 as ⟨v1471, s315, hinv315, h_v1471⟩ growing hG carrying h_a0 h_v2 dropping h_v1467 h_v1470 v1467 v1470
    ite_done hinv315 hG with (eo_ite_true_rep _ hx_1466 h_v1471)
  · ite_branch hbv_1466
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s309 hinv309 h64 as ⟨v1472, s310, hinv310, h_v1472⟩ growing hG carrying h_a0 h_v2 dropping h_v1465
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s310 hinv310 h64 as ⟨v1473, s311, hinv311, h_v1473⟩ growing hG carrying h_a0 h_v2 h_v1472 dropping hinv310 s310
    step as ⟨e_v1474, he_v1474⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s311 e_v1474 (by rw [he_v1474]; rfl) h_v1473 h_a0 hinv311 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1474, s312, hinv312, h_v1474⟩ growing hG carrying h_a0 h_v2 h_v1472 dropping h_v1473 he_v1474 hinv311 e_v1474 s311 v1473
    store_step with ih.eo__24str_5fflatten s312 v1474 _ hinv312 h64 (hG.rem hrem) h_v1474 as ⟨v1475, s313, hinv313, h_v1475⟩ growing hG carrying h_a0 h_v2 h_v1472 dropping h_v1474 hinv312 s312 v1474
    step as ⟨e_v1476, he_v1476⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s313 e_v1476 (by rw [he_v1476]; rfl) h_v1472 h_v1475 hinv313 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1476, s314, hinv314, h_v1476⟩ growing hG carrying h_a0 h_v2 dropping h_v1472 h_v1475 he_v1476 hinv313 e_v1476 s313 v1472 v1475
    store_step with Store.literal_boolean_spec s314 true hinv314 h64 as ⟨v1477, s315, hinv315, h_v1477⟩ growing hG carrying h_a0 h_v2 h_v1476 dropping hinv314 s314
    store_step with ih.eo__24re_5fflatten s315 v1477 v2 _ _ hinv315 h64 (hG.rem hrem) h_v1477 h_v2 as ⟨v1478, s316, hinv316, h_v1478⟩ growing hG carrying h_a0 h_v1476 dropping h_v1477 h_v2 hinv315 s315 v1477 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s316 hinv316 h64 as ⟨v1479, s317, hinv317, h_v1479⟩ growing hG carrying h_a0 h_v1476 h_v1478 dropping hinv316 s316
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s317 _ _ rfl hinv317 h64 as ⟨v1480, s318, hinv318, h_v1480⟩ growing hG carrying h_a0 h_v1476 h_v1478 h_v1479 dropping hinv317 s317
    store_step with Store.apply_rep s318 v1479 v1480 _ _ hinv318 h64 h_v1479 h_v1480 (by ns_tac) (by ns_tac) as ⟨v1481, s319, hinv319, h_v1481⟩ growing hG carrying h_a0 h_v1476 h_v1478 dropping h_v1479 h_v1480 hinv318 s318 v1479 v1480
    store_step with ih.eo__24re_5frev_5fmap_5frev s319 v1478 v1481 _ _ hinv319 h64 (hG.rem hrem) h_v1478 h_v1481 as ⟨v1482, s320, hinv320, h_v1482⟩ growing hG carrying h_a0 h_v1476 dropping h_v1478 h_v1481 hinv319 s319 v1478 v1481
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s320 hinv320 h64 as ⟨v1483, s321, hinv321, h_v1483⟩ growing hG carrying h_a0 h_v1476 h_v1482 dropping hinv320 s320
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s321 hinv321 h64 as ⟨v1484, s322, hinv322, h_v1484⟩ growing hG carrying h_a0 h_v1476 h_v1482 h_v1483 dropping hinv321 s321
    step as ⟨e_v1485, he_v1485⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s322 e_v1485 (by rw [he_v1485]; rfl) h_v1484 h_a0 hinv322 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1485, s323, hinv323, h_v1485⟩ growing hG carrying h_v1476 h_v1482 h_v1483 dropping h_a0 h_v1484 he_v1485 hinv322 e_v1485 s322 v1484
    store_step with ih.eo__24str_5fflatten s323 v1485 _ hinv323 h64 (hG.rem hrem) h_v1485 as ⟨v1486, s324, hinv324, h_v1486⟩ growing hG carrying h_v1476 h_v1482 h_v1483 dropping h_v1485 hinv323 s323 v1485
    step as ⟨e_v1487, he_v1487⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s324 e_v1487 (by rw [he_v1487]; rfl) h_v1483 h_v1486 hinv324 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1487, s325, hinv325, h_v1487⟩ growing hG carrying h_v1476 h_v1482 dropping h_v1483 h_v1486 he_v1487 hinv324 e_v1487 s324 v1483 v1486
    store_step with ih.eo__24str_5fre_5fconsume_5frec s325 v1476 v1482 v1487 _ _ _ hinv325 h64 (hG.rem hrem) h_v1476 h_v1482 h_v1487 as ⟨v1488, s326, hinv326, h_v1488⟩ growing hG carrying dropping h_v1476 h_v1482 h_v1487 hinv325 s325 v1476 v1482 v1487
    store_step with ih.eo__24str_5fmembership_5fre s326 v1488 _ hinv326 h64 (hG.rem hrem) h_v1488 as ⟨v1489, s327, hinv327, h_v1489⟩ growing hG carrying dropping h_v1488 hinv326 s326 v1488
    ite_done hinv327 hG with (eo_ite_false_rep _ hx_1466 h_v1489)
  · ite_branch hbv_1466
    ite_stuck hinv309 hG with hx_1466

/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1545 (n : Nat) (ih : Specs n) (s341 : Store) (v1521 a0 v2 : Term) {x_v1521 x_a0 x_v2 : Eo.Term}
    (hinv341 : s341.Inv) (h64 : Platform64) (hrem : s341.remaining ≤ n) (h_v1521 : Represents.rep s341 v1521 x_v1521) (h_a0 : Represents.rep s341 a0 x_a0) (h_v2 : Represents.rep s341 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_101_eo__24str_5fre_5fconsume s341 v1521 a0 v2 ⦃ r s' => s'.Inv ∧ s341.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1521 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_101_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s341
  rcases Store.boolean_value_term h_v1521 with ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩ | ⟨hx_1522, hbv_1522⟩
  · ite_branch hbv_1522
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s341 hinv341 h64 as ⟨v1522, s342, hinv342, h_v1522⟩ growing hG carrying h_a0 h_v2 dropping h_v1521
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s342 hinv342 h64 as ⟨v1523, s343, hinv343, h_v1523⟩ growing hG carrying h_a0 h_v2 h_v1522 dropping
    step as ⟨e_v1524, he_v1524⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s343 e_v1524 (by rw [he_v1524]; rfl) h_v1523 h_a0 hinv343 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1524, s344, hinv344, h_v1524⟩ growing hG carrying h_a0 h_v2 h_v1522 dropping h_v1523 he_v1524 e_v1524 v1523
    store_step with ih.eo__24str_5fflatten s344 v1524 _ hinv344 h64 (hG.rem hrem) h_v1524 as ⟨v1525, s345, hinv345, h_v1525⟩ growing hG carrying h_a0 h_v2 h_v1522 dropping h_v1524 v1524
    step as ⟨e_v1526, he_v1526⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s345 e_v1526 (by rw [he_v1526]; rfl) h_v1522 h_v1525 hinv345 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1526, s346, hinv346, h_v1526⟩ growing hG carrying h_a0 h_v2 dropping h_v1522 h_v1525 he_v1526 e_v1526 v1522 v1525
    ite_done hinv346 hG with (eo_ite_true_rep _ hx_1522 h_v1526)
  · ite_branch hbv_1522
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s341 hinv341 h64 as ⟨v1527, s342, hinv342, h_v1527⟩ growing hG carrying h_a0 h_v2 dropping h_v1521
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s342 hinv342 h64 as ⟨v1528, s343, hinv343, h_v1528⟩ growing hG carrying h_a0 h_v2 h_v1527 dropping hinv342 s342
    step as ⟨e_v1529, he_v1529⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s343 e_v1529 (by rw [he_v1529]; rfl) h_v1528 h_a0 hinv343 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1529, s344, hinv344, h_v1529⟩ growing hG carrying h_a0 h_v2 h_v1527 dropping h_v1528 he_v1529 hinv343 e_v1529 s343 v1528
    store_step with ih.eo__24str_5fflatten s344 v1529 _ hinv344 h64 (hG.rem hrem) h_v1529 as ⟨v1530, s345, hinv345, h_v1530⟩ growing hG carrying h_a0 h_v2 h_v1527 dropping h_v1529 hinv344 s344 v1529
    step as ⟨e_v1531, he_v1531⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s345 e_v1531 (by rw [he_v1531]; rfl) h_v1527 h_v1530 hinv345 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1531, s346, hinv346, h_v1531⟩ growing hG carrying h_a0 h_v2 dropping h_v1527 h_v1530 he_v1531 hinv345 e_v1531 s345 v1527 v1530
    store_step with Store.literal_boolean_spec s346 true hinv346 h64 as ⟨v1532, s347, hinv347, h_v1532⟩ growing hG carrying h_a0 h_v2 h_v1531 dropping hinv346 s346
    store_step with ih.eo__24re_5fflatten s347 v1532 v2 _ _ hinv347 h64 (hG.rem hrem) h_v1532 h_v2 as ⟨v1533, s348, hinv348, h_v1533⟩ growing hG carrying h_a0 h_v1531 dropping h_v1532 h_v2 hinv347 s347 v1532 v2
    store_step with CtorSpec.eo_str_2eto_5fre.constant s348 hinv348 h64 as ⟨v1534, s349, hinv349, h_v1534⟩ growing hG carrying h_a0 h_v1531 h_v1533 dropping hinv348 s348
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s349 _ _ rfl hinv349 h64 as ⟨v1535, s350, hinv350, h_v1535⟩ growing hG carrying h_a0 h_v1531 h_v1533 h_v1534 dropping hinv349 s349
    store_step with Store.apply_rep s350 v1534 v1535 _ _ hinv350 h64 h_v1534 h_v1535 (by ns_tac) (by ns_tac) as ⟨v1536, s351, hinv351, h_v1536⟩ growing hG carrying h_a0 h_v1531 h_v1533 dropping h_v1534 h_v1535 hinv350 s350 v1534 v1535
    store_step with ih.eo__24re_5frev_5fmap_5frev s351 v1533 v1536 _ _ hinv351 h64 (hG.rem hrem) h_v1533 h_v1536 as ⟨v1537, s352, hinv352, h_v1537⟩ growing hG carrying h_a0 h_v1531 dropping h_v1533 h_v1536 hinv351 s351 v1533 v1536
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s352 hinv352 h64 as ⟨v1538, s353, hinv353, h_v1538⟩ growing hG carrying h_a0 h_v1531 h_v1537 dropping hinv352 s352
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s353 hinv353 h64 as ⟨v1539, s354, hinv354, h_v1539⟩ growing hG carrying h_a0 h_v1531 h_v1537 h_v1538 dropping hinv353 s353
    step as ⟨e_v1540, he_v1540⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s354 e_v1540 (by rw [he_v1540]; rfl) h_v1539 h_a0 hinv354 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1540, s355, hinv355, h_v1540⟩ growing hG carrying h_v1531 h_v1537 h_v1538 dropping h_a0 h_v1539 he_v1540 hinv354 e_v1540 s354 v1539
    store_step with ih.eo__24str_5fflatten s355 v1540 _ hinv355 h64 (hG.rem hrem) h_v1540 as ⟨v1541, s356, hinv356, h_v1541⟩ growing hG carrying h_v1531 h_v1537 h_v1538 dropping h_v1540 hinv355 s355 v1540
    step as ⟨e_v1542, he_v1542⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s356 e_v1542 (by rw [he_v1542]; rfl) h_v1538 h_v1541 hinv356 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1542, s357, hinv357, h_v1542⟩ growing hG carrying h_v1531 h_v1537 dropping h_v1538 h_v1541 he_v1542 hinv356 e_v1542 s356 v1538 v1541
    store_step with ih.eo__24str_5fre_5fconsume_5frec s357 v1531 v1537 v1542 _ _ _ hinv357 h64 (hG.rem hrem) h_v1531 h_v1537 h_v1542 as ⟨v1543, s358, hinv358, h_v1543⟩ growing hG carrying dropping h_v1531 h_v1537 h_v1542 hinv357 s357 v1531 v1537 v1542
    store_step with ih.eo__24str_5fmembership_5fstr s358 v1543 _ hinv358 h64 (hG.rem hrem) h_v1543 as ⟨v1544, s359, hinv359, h_v1544⟩ growing hG carrying dropping h_v1543 hinv358 s358 v1543
    ite_done hinv359 hG with (eo_ite_false_rep _ hx_1522 h_v1544)
  · ite_branch hbv_1522
    ite_stuck hinv341 hG with hx_1522

set_option maxHeartbeats 5730000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1552 (n : Nat) (ih : Specs n) (s158 : Store) (v1220 a0 v2 : Term) {x_v1220 x_a0 x_v2 : Eo.Term}
    (hinv158 : s158.Inv) (h64 : Platform64) (hrem : s158.remaining ≤ n) (h_v1220 : Represents.rep s158 v1220 x_v1220) (h_a0 : Represents.rep s158 a0 x_a0) (h_v2 : Represents.rep s158 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_117_eo__24str_5fre_5fconsume s158 v1220 a0 v2 ⦃ r s' => s'.Inv ∧ s158.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1220 (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_117_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s158
  rcases Store.boolean_value_term h_v1220 with ⟨hx_1221, hbv_1221⟩ | ⟨hx_1221, hbv_1221⟩ | ⟨hx_1221, hbv_1221⟩
  · ite_branch hbv_1221
    store_step with Store.literal_boolean_spec s158 false hinv158 h64 as ⟨v1221, s159, hinv159, h_v1221⟩ growing hG carrying h_a0 h_v2 dropping h_v1220
    ite_done hinv159 hG with (eo_ite_true_rep _ hx_1221 h_v1221)
  · ite_branch hbv_1221
    store_step with CtorSpec.eo_str_2ein_5fre.constant s158 hinv158 h64 as ⟨v1222, s159, hinv159, h_v1222⟩ growing hG carrying h_a0 h_v2 dropping h_v1220
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s159 hinv159 h64 as ⟨v1223, s160, hinv160, h_v1223⟩ growing hG carrying h_a0 h_v2 h_v1222 dropping hinv159 s159
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s160 hinv160 h64 as ⟨v1224, s161, hinv161, h_v1224⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 dropping hinv160 s160
    store_step with Store.literal_boolean_spec s161 true hinv161 h64 as ⟨v1225, s162, hinv162, h_v1225⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 dropping hinv161 s161
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s162 hinv162 h64 as ⟨v1226, s163, hinv163, h_v1226⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping hinv162 s162
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s163 hinv163 h64 as ⟨v1227, s164, hinv164, h_v1227⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping hinv163 s163
    step as ⟨e_v1228, he_v1228⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s164 e_v1228 (by rw [he_v1228]; rfl) h_v1227 h_a0 hinv164 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1228, s165, hinv165, h_v1228⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping h_v1227 he_v1228 hinv164 e_v1228 s164 v1227
    store_step with ih.eo__24str_5fflatten s165 v1228 _ hinv165 h64 (hG.rem hrem) h_v1228 as ⟨v1229, s166, hinv166, h_v1229⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1226 dropping h_v1228 hinv165 s165 v1228
    step as ⟨e_v1230, he_v1230⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s166 e_v1230 (by rw [he_v1230]; rfl) h_v1226 h_v1229 hinv166 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1230, s167, hinv167, h_v1230⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1226 h_v1229 he_v1230 hinv166 e_v1230 s166 v1226 v1229
    store_step with Store.literal_boolean_spec s167 true hinv167 h64 as ⟨v1231, s168, hinv168, h_v1231⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping hinv167 s167
    store_step with ih.eo__24re_5fflatten s168 v1231 v2 _ _ hinv168 h64 (hG.rem hrem) h_v1231 h_v2 as ⟨v1232, s169, hinv169, h_v1232⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping h_v1231 hinv168 s168 v1231
    store_step with CtorSpec.eo_str_2eto_5fre.constant s169 hinv169 h64 as ⟨v1233, s170, hinv170, h_v1233⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 dropping hinv169 s169
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s170 _ _ rfl hinv170 h64 as ⟨v1234, s171, hinv171, h_v1234⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 h_v1233 dropping hinv170 s170
    store_step with Store.apply_rep s171 v1233 v1234 _ _ hinv171 h64 h_v1233 h_v1234 (by ns_tac) (by ns_tac) as ⟨v1235, s172, hinv172, h_v1235⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1232 dropping h_v1233 h_v1234 hinv171 s171 v1233 v1234
    store_step with ih.eo__24re_5frev_5fmap_5frev s172 v1232 v1235 _ _ hinv172 h64 (hG.rem hrem) h_v1232 h_v1235 as ⟨v1236, s173, hinv173, h_v1236⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 dropping h_v1232 h_v1235 hinv172 s172 v1232 v1235
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s173 hinv173 h64 as ⟨v1237, s174, hinv174, h_v1237⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 dropping hinv173 s173
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s174 hinv174 h64 as ⟨v1238, s175, hinv175, h_v1238⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping hinv174 s174
    step as ⟨e_v1239, he_v1239⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s175 e_v1239 (by rw [he_v1239]; rfl) h_v1238 h_a0 hinv175 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1239, s176, hinv176, h_v1239⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping h_v1238 he_v1239 hinv175 e_v1239 s175 v1238
    store_step with ih.eo__24str_5fflatten s176 v1239 _ hinv176 h64 (hG.rem hrem) h_v1239 as ⟨v1240, s177, hinv177, h_v1240⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 h_v1237 dropping h_v1239 hinv176 s176 v1239
    step as ⟨e_v1241, he_v1241⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s177 e_v1241 (by rw [he_v1241]; rfl) h_v1237 h_v1240 hinv177 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1241, s178, hinv178, h_v1241⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1230 h_v1236 dropping h_v1237 h_v1240 he_v1241 hinv177 e_v1241 s177 v1237 v1240
    store_step with ih.eo__24str_5fre_5fconsume_5frec s178 v1230 v1236 v1241 _ _ _ hinv178 h64 (hG.rem hrem) h_v1230 h_v1236 h_v1241 as ⟨v1242, s179, hinv179, h_v1242⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1230 h_v1236 h_v1241 hinv178 s178 v1230 v1236 v1241
    store_step with ih.eo__24str_5fmembership_5fre s179 v1242 _ hinv179 h64 (hG.rem hrem) h_v1242 as ⟨v1243, s180, hinv180, h_v1243⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1242 hinv179 s179 v1242
    store_step with CtorSpec.eo_str_2eto_5fre.constant s180 hinv180 h64 as ⟨v1244, s181, hinv181, h_v1244⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 dropping hinv180 s180
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s181 _ _ rfl hinv181 h64 as ⟨v1245, s182, hinv182, h_v1245⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 h_v1244 dropping hinv181 s181
    store_step with Store.apply_rep s182 v1244 v1245 _ _ hinv182 h64 h_v1244 h_v1245 (by ns_tac) (by ns_tac) as ⟨v1246, s183, hinv183, h_v1246⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 h_v1243 dropping h_v1244 h_v1245 hinv182 s182 v1244 v1245
    step as ⟨e_v1247, he_v1247⟩
    store_step with Store.builtin_spec_eq s183 e_v1247 (by rw [he_v1247]; rfl) h_v1243 h_v1246 hinv183 h64 as ⟨v1247, s184, hinv184, h_v1247⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1243 h_v1246 he_v1247 hinv183 e_v1247 s183 v1243 v1246
    step as ⟨e_v1248, he_v1248⟩
    store_step with Store.builtin_spec_not s184 e_v1248 (by rw [he_v1248]; rfl) h_v1247 hinv184 h64 as ⟨v1248, s185, hinv185, h_v1248⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 h_v1225 dropping h_v1247 he_v1248 hinv184 e_v1248 s184 v1247
    step as ⟨e_v1249, he_v1249⟩
    store_step with Store.builtin_spec_and s185 e_v1249 (by rw [he_v1249]; rfl) h_v1225 h_v1248 hinv185 h64 as ⟨v1249, s186, hinv186, h_v1249⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 dropping h_v1225 h_v1248 he_v1249 hinv185 e_v1249 s185 v1225 v1248
    have h_ite_v1273 := case_0_eo__24str_5fre_5fconsume_ite_v1273 n ih s186 v1249 a0 v2 hinv186 h64 (hG.rem hrem) h_v1249 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1273 as ⟨v1273, s187, hinv187, h_v1273⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1224 dropping h_ite_v1273 h_v1249 hinv186 s186 v1249
    step as ⟨e_v1274, he_v1274⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s187 e_v1274 (by rw [he_v1274]; rfl) h_v1224 h_v1273 hinv187 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1274, s188, hinv188, h_v1274⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 dropping h_v1224 h_v1273 he_v1274 hinv187 e_v1274 s187 v1224 v1273
    store_step with Store.literal_boolean_spec s188 true hinv188 h64 as ⟨v1275, s189, hinv189, h_v1275⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 dropping hinv188 s188
    store_step with Store.literal_boolean_spec s189 true hinv189 h64 as ⟨v1276, s190, hinv190, h_v1276⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 dropping hinv189 s189
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s190 hinv190 h64 as ⟨v1277, s191, hinv191, h_v1277⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping hinv190 s190
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s191 hinv191 h64 as ⟨v1278, s192, hinv192, h_v1278⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping hinv191 s191
    step as ⟨e_v1279, he_v1279⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s192 e_v1279 (by rw [he_v1279]; rfl) h_v1278 h_a0 hinv192 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1279, s193, hinv193, h_v1279⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping h_v1278 he_v1279 hinv192 e_v1279 s192 v1278
    store_step with ih.eo__24str_5fflatten s193 v1279 _ hinv193 h64 (hG.rem hrem) h_v1279 as ⟨v1280, s194, hinv194, h_v1280⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1277 dropping h_v1279 hinv193 s193 v1279
    step as ⟨e_v1281, he_v1281⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s194 e_v1281 (by rw [he_v1281]; rfl) h_v1277 h_v1280 hinv194 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1281, s195, hinv195, h_v1281⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1277 h_v1280 he_v1281 hinv194 e_v1281 s194 v1277 v1280
    store_step with Store.literal_boolean_spec s195 true hinv195 h64 as ⟨v1282, s196, hinv196, h_v1282⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping hinv195 s195
    store_step with ih.eo__24re_5fflatten s196 v1282 v2 _ _ hinv196 h64 (hG.rem hrem) h_v1282 h_v2 as ⟨v1283, s197, hinv197, h_v1283⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping h_v1282 hinv196 s196 v1282
    store_step with CtorSpec.eo_str_2eto_5fre.constant s197 hinv197 h64 as ⟨v1284, s198, hinv198, h_v1284⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 dropping hinv197 s197
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s198 _ _ rfl hinv198 h64 as ⟨v1285, s199, hinv199, h_v1285⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 h_v1284 dropping hinv198 s198
    store_step with Store.apply_rep s199 v1284 v1285 _ _ hinv199 h64 h_v1284 h_v1285 (by ns_tac) (by ns_tac) as ⟨v1286, s200, hinv200, h_v1286⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1283 dropping h_v1284 h_v1285 hinv199 s199 v1284 v1285
    store_step with ih.eo__24re_5frev_5fmap_5frev s200 v1283 v1286 _ _ hinv200 h64 (hG.rem hrem) h_v1283 h_v1286 as ⟨v1287, s201, hinv201, h_v1287⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 dropping h_v1283 h_v1286 hinv200 s200 v1283 v1286
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s201 hinv201 h64 as ⟨v1288, s202, hinv202, h_v1288⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 dropping hinv201 s201
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s202 hinv202 h64 as ⟨v1289, s203, hinv203, h_v1289⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping hinv202 s202
    step as ⟨e_v1290, he_v1290⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s203 e_v1290 (by rw [he_v1290]; rfl) h_v1289 h_a0 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1290, s204, hinv204, h_v1290⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping h_v1289 he_v1290 hinv203 e_v1290 s203 v1289
    store_step with ih.eo__24str_5fflatten s204 v1290 _ hinv204 h64 (hG.rem hrem) h_v1290 as ⟨v1291, s205, hinv205, h_v1291⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 h_v1288 dropping h_v1290 hinv204 s204 v1290
    step as ⟨e_v1292, he_v1292⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s205 e_v1292 (by rw [he_v1292]; rfl) h_v1288 h_v1291 hinv205 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1292, s206, hinv206, h_v1292⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1281 h_v1287 dropping h_v1288 h_v1291 he_v1292 hinv205 e_v1292 s205 v1288 v1291
    store_step with ih.eo__24str_5fre_5fconsume_5frec s206 v1281 v1287 v1292 _ _ _ hinv206 h64 (hG.rem hrem) h_v1281 h_v1287 h_v1292 as ⟨v1293, s207, hinv207, h_v1293⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1281 h_v1287 h_v1292 hinv206 s206 v1281 v1287 v1292
    store_step with ih.eo__24str_5fmembership_5fre s207 v1293 _ hinv207 h64 (hG.rem hrem) h_v1293 as ⟨v1294, s208, hinv208, h_v1294⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1293 hinv207 s207 v1293
    store_step with CtorSpec.eo_str_2eto_5fre.constant s208 hinv208 h64 as ⟨v1295, s209, hinv209, h_v1295⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 dropping hinv208 s208
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s209 _ _ rfl hinv209 h64 as ⟨v1296, s210, hinv210, h_v1296⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 h_v1295 dropping hinv209 s209
    store_step with Store.apply_rep s210 v1295 v1296 _ _ hinv210 h64 h_v1295 h_v1296 (by ns_tac) (by ns_tac) as ⟨v1297, s211, hinv211, h_v1297⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 h_v1294 dropping h_v1295 h_v1296 hinv210 s210 v1295 v1296
    step as ⟨e_v1298, he_v1298⟩
    store_step with Store.builtin_spec_eq s211 e_v1298 (by rw [he_v1298]; rfl) h_v1294 h_v1297 hinv211 h64 as ⟨v1298, s212, hinv212, h_v1298⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1294 h_v1297 he_v1298 hinv211 e_v1298 s211 v1294 v1297
    step as ⟨e_v1299, he_v1299⟩
    store_step with Store.builtin_spec_not s212 e_v1299 (by rw [he_v1299]; rfl) h_v1298 hinv212 h64 as ⟨v1299, s213, hinv213, h_v1299⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 h_v1276 dropping h_v1298 he_v1299 hinv212 e_v1299 s212 v1298
    step as ⟨e_v1300, he_v1300⟩
    store_step with Store.builtin_spec_and s213 e_v1300 (by rw [he_v1300]; rfl) h_v1276 h_v1299 hinv213 h64 as ⟨v1300, s214, hinv214, h_v1300⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_v1276 h_v1299 he_v1300 hinv213 e_v1300 s213 v1276 v1299
    have h_ite_v1325 := case_0_eo__24str_5fre_5fconsume_ite_v1325 n ih s214 v1300 v2 a0 hinv214 h64 (hG.rem hrem) h_v1300 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v1325 as ⟨v1325, s215, hinv215, h_v1325⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1275 dropping h_ite_v1325 h_v1300 hinv214 s214 v1300
    store_step with ih.eo__24re_5fflatten s215 v1275 v1325 _ _ hinv215 h64 (hG.rem hrem) h_v1275 h_v1325 as ⟨v1326, s216, hinv216, h_v1326⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 dropping h_v1275 h_v1325 hinv215 s215 v1275 v1325
    store_step with CtorSpec.eo_str_2eto_5fre.constant s216 hinv216 h64 as ⟨v1327, s217, hinv217, h_v1327⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1326 dropping hinv216 s216
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v1328, s218, hinv218, h_v1328⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1326 h_v1327 dropping hinv217 s217
    store_step with Store.apply_rep s218 v1327 v1328 _ _ hinv218 h64 h_v1327 h_v1328 (by ns_tac) (by ns_tac) as ⟨v1329, s219, hinv219, h_v1329⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1326 dropping h_v1327 h_v1328 hinv218 s218 v1327 v1328
    store_step with ih.eo__24re_5frev_5fmap_5frev s219 v1326 v1329 _ _ hinv219 h64 (hG.rem hrem) h_v1326 h_v1329 as ⟨v1330, s220, hinv220, h_v1330⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 dropping h_v1326 h_v1329 hinv219 s219 v1326 v1329
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s220 hinv220 h64 as ⟨v1331, s221, hinv221, h_v1331⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 dropping hinv220 s220
    store_step with Store.literal_boolean_spec s221 true hinv221 h64 as ⟨v1332, s222, hinv222, h_v1332⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping hinv221 s221
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s222 hinv222 h64 as ⟨v1333, s223, hinv223, h_v1333⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping hinv222 s222
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s223 hinv223 h64 as ⟨v1334, s224, hinv224, h_v1334⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping hinv223 s223
    step as ⟨e_v1335, he_v1335⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s224 e_v1335 (by rw [he_v1335]; rfl) h_v1334 h_a0 hinv224 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1335, s225, hinv225, h_v1335⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping h_v1334 he_v1335 hinv224 e_v1335 s224 v1334
    store_step with ih.eo__24str_5fflatten s225 v1335 _ hinv225 h64 (hG.rem hrem) h_v1335 as ⟨v1336, s226, hinv226, h_v1336⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1333 dropping h_v1335 hinv225 s225 v1335
    step as ⟨e_v1337, he_v1337⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s226 e_v1337 (by rw [he_v1337]; rfl) h_v1333 h_v1336 hinv226 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1337, s227, hinv227, h_v1337⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1333 h_v1336 he_v1337 hinv226 e_v1337 s226 v1333 v1336
    store_step with Store.literal_boolean_spec s227 true hinv227 h64 as ⟨v1338, s228, hinv228, h_v1338⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping hinv227 s227
    store_step with ih.eo__24re_5fflatten s228 v1338 v2 _ _ hinv228 h64 (hG.rem hrem) h_v1338 h_v2 as ⟨v1339, s229, hinv229, h_v1339⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping h_v1338 hinv228 s228 v1338
    store_step with CtorSpec.eo_str_2eto_5fre.constant s229 hinv229 h64 as ⟨v1340, s230, hinv230, h_v1340⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 dropping hinv229 s229
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s230 _ _ rfl hinv230 h64 as ⟨v1341, s231, hinv231, h_v1341⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 h_v1340 dropping hinv230 s230
    store_step with Store.apply_rep s231 v1340 v1341 _ _ hinv231 h64 h_v1340 h_v1341 (by ns_tac) (by ns_tac) as ⟨v1342, s232, hinv232, h_v1342⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1339 dropping h_v1340 h_v1341 hinv231 s231 v1340 v1341
    store_step with ih.eo__24re_5frev_5fmap_5frev s232 v1339 v1342 _ _ hinv232 h64 (hG.rem hrem) h_v1339 h_v1342 as ⟨v1343, s233, hinv233, h_v1343⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 dropping h_v1339 h_v1342 hinv232 s232 v1339 v1342
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s233 hinv233 h64 as ⟨v1344, s234, hinv234, h_v1344⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 dropping hinv233 s233
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s234 hinv234 h64 as ⟨v1345, s235, hinv235, h_v1345⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping hinv234 s234
    step as ⟨e_v1346, he_v1346⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v1346 (by rw [he_v1346]; rfl) h_v1345 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1346, s236, hinv236, h_v1346⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping h_v1345 he_v1346 hinv235 e_v1346 s235 v1345
    store_step with ih.eo__24str_5fflatten s236 v1346 _ hinv236 h64 (hG.rem hrem) h_v1346 as ⟨v1347, s237, hinv237, h_v1347⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 h_v1344 dropping h_v1346 hinv236 s236 v1346
    step as ⟨e_v1348, he_v1348⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v1348 (by rw [he_v1348]; rfl) h_v1344 h_v1347 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1348, s238, hinv238, h_v1348⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1337 h_v1343 dropping h_v1344 h_v1347 he_v1348 hinv237 e_v1348 s237 v1344 v1347
    store_step with ih.eo__24str_5fre_5fconsume_5frec s238 v1337 v1343 v1348 _ _ _ hinv238 h64 (hG.rem hrem) h_v1337 h_v1343 h_v1348 as ⟨v1349, s239, hinv239, h_v1349⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1337 h_v1343 h_v1348 hinv238 s238 v1337 v1343 v1348
    store_step with ih.eo__24str_5fmembership_5fre s239 v1349 _ hinv239 h64 (hG.rem hrem) h_v1349 as ⟨v1350, s240, hinv240, h_v1350⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1349 hinv239 s239 v1349
    store_step with CtorSpec.eo_str_2eto_5fre.constant s240 hinv240 h64 as ⟨v1351, s241, hinv241, h_v1351⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 dropping hinv240 s240
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s241 _ _ rfl hinv241 h64 as ⟨v1352, s242, hinv242, h_v1352⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 h_v1351 dropping hinv241 s241
    store_step with Store.apply_rep s242 v1351 v1352 _ _ hinv242 h64 h_v1351 h_v1352 (by ns_tac) (by ns_tac) as ⟨v1353, s243, hinv243, h_v1353⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 h_v1350 dropping h_v1351 h_v1352 hinv242 s242 v1351 v1352
    step as ⟨e_v1354, he_v1354⟩
    store_step with Store.builtin_spec_eq s243 e_v1354 (by rw [he_v1354]; rfl) h_v1350 h_v1353 hinv243 h64 as ⟨v1354, s244, hinv244, h_v1354⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1350 h_v1353 he_v1354 hinv243 e_v1354 s243 v1350 v1353
    step as ⟨e_v1355, he_v1355⟩
    store_step with Store.builtin_spec_not s244 e_v1355 (by rw [he_v1355]; rfl) h_v1354 hinv244 h64 as ⟨v1355, s245, hinv245, h_v1355⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 h_v1332 dropping h_v1354 he_v1355 hinv244 e_v1355 s244 v1354
    step as ⟨e_v1356, he_v1356⟩
    store_step with Store.builtin_spec_and s245 e_v1356 (by rw [he_v1356]; rfl) h_v1332 h_v1355 hinv245 h64 as ⟨v1356, s246, hinv246, h_v1356⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_v1332 h_v1355 he_v1356 hinv245 e_v1356 s245 v1332 v1355
    have h_ite_v1380 := case_0_eo__24str_5fre_5fconsume_ite_v1380 n ih s246 v1356 a0 v2 hinv246 h64 (hG.rem hrem) h_v1356 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1380 as ⟨v1380, s247, hinv247, h_v1380⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 h_v1331 dropping h_ite_v1380 h_v1356 hinv246 s246 v1356
    step as ⟨e_v1381, he_v1381⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s247 e_v1381 (by rw [he_v1381]; rfl) h_v1331 h_v1380 hinv247 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1381, s248, hinv248, h_v1381⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 h_v1274 h_v1330 dropping h_v1331 h_v1380 he_v1381 hinv247 e_v1381 s247 v1331 v1380
    store_step with ih.eo__24str_5fre_5fconsume_5frec s248 v1274 v1330 v1381 _ _ _ hinv248 h64 (hG.rem hrem) h_v1274 h_v1330 h_v1381 as ⟨v1382, s249, hinv249, h_v1382⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 dropping h_v1274 h_v1330 h_v1381 hinv248 s248 v1274 v1330 v1381
    store_step with ih.eo__24str_5fmembership_5fstr s249 v1382 _ hinv249 h64 (hG.rem hrem) h_v1382 as ⟨v1383, s250, hinv250, h_v1383⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 dropping h_v1382 hinv249 s249 v1382
    store_step with ih.eo__24str_5fcollect s250 v1383 _ hinv250 h64 (hG.rem hrem) h_v1383 as ⟨v1384, s251, hinv251, h_v1384⟩ growing hG carrying h_a0 h_v2 h_v1222 h_v1223 dropping h_v1383 hinv250 s250 v1383
    step as ⟨e_v1385, he_v1385⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s251 e_v1385 (by rw [he_v1385]; rfl) h_v1223 h_v1384 hinv251 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v1385, s252, hinv252, h_v1385⟩ growing hG carrying h_a0 h_v2 h_v1222 dropping h_v1223 h_v1384 he_v1385 hinv251 e_v1385 s251 v1223 v1384
    store_step with Store.apply_mk_rep s252 v1222 v1385 _ _ hinv252 h64 h_v1222 h_v1385 as ⟨v1386, s253, hinv253, h_v1386⟩ growing hG carrying h_a0 h_v2 dropping h_v1222 h_v1385 hinv252 s252 v1222 v1385
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s253 hinv253 h64 as ⟨v1387, s254, hinv254, h_v1387⟩ growing hG carrying h_a0 h_v2 h_v1386 dropping hinv253 s253
    store_step with Store.literal_boolean_spec s254 true hinv254 h64 as ⟨v1388, s255, hinv255, h_v1388⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 dropping hinv254 s254
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s255 hinv255 h64 as ⟨v1389, s256, hinv256, h_v1389⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 dropping hinv255 s255
    store_step with Store.literal_boolean_spec s256 true hinv256 h64 as ⟨v1390, s257, hinv257, h_v1390⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 dropping hinv256 s256
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s257 hinv257 h64 as ⟨v1391, s258, hinv258, h_v1391⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping hinv257 s257
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s258 hinv258 h64 as ⟨v1392, s259, hinv259, h_v1392⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping hinv258 s258
    step as ⟨e_v1393, he_v1393⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s259 e_v1393 (by rw [he_v1393]; rfl) h_v1392 h_a0 hinv259 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1393, s260, hinv260, h_v1393⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping h_v1392 he_v1393 hinv259 e_v1393 s259 v1392
    store_step with ih.eo__24str_5fflatten s260 v1393 _ hinv260 h64 (hG.rem hrem) h_v1393 as ⟨v1394, s261, hinv261, h_v1394⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1391 dropping h_v1393 hinv260 s260 v1393
    step as ⟨e_v1395, he_v1395⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s261 e_v1395 (by rw [he_v1395]; rfl) h_v1391 h_v1394 hinv261 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1395, s262, hinv262, h_v1395⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1391 h_v1394 he_v1395 hinv261 e_v1395 s261 v1391 v1394
    store_step with Store.literal_boolean_spec s262 true hinv262 h64 as ⟨v1396, s263, hinv263, h_v1396⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping hinv262 s262
    store_step with ih.eo__24re_5fflatten s263 v1396 v2 _ _ hinv263 h64 (hG.rem hrem) h_v1396 h_v2 as ⟨v1397, s264, hinv264, h_v1397⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping h_v1396 hinv263 s263 v1396
    store_step with CtorSpec.eo_str_2eto_5fre.constant s264 hinv264 h64 as ⟨v1398, s265, hinv265, h_v1398⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 dropping hinv264 s264
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s265 _ _ rfl hinv265 h64 as ⟨v1399, s266, hinv266, h_v1399⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 h_v1398 dropping hinv265 s265
    store_step with Store.apply_rep s266 v1398 v1399 _ _ hinv266 h64 h_v1398 h_v1399 (by ns_tac) (by ns_tac) as ⟨v1400, s267, hinv267, h_v1400⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1397 dropping h_v1398 h_v1399 hinv266 s266 v1398 v1399
    store_step with ih.eo__24re_5frev_5fmap_5frev s267 v1397 v1400 _ _ hinv267 h64 (hG.rem hrem) h_v1397 h_v1400 as ⟨v1401, s268, hinv268, h_v1401⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 dropping h_v1397 h_v1400 hinv267 s267 v1397 v1400
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s268 hinv268 h64 as ⟨v1402, s269, hinv269, h_v1402⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 dropping hinv268 s268
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s269 hinv269 h64 as ⟨v1403, s270, hinv270, h_v1403⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping hinv269 s269
    step as ⟨e_v1404, he_v1404⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s270 e_v1404 (by rw [he_v1404]; rfl) h_v1403 h_a0 hinv270 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1404, s271, hinv271, h_v1404⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping h_v1403 he_v1404 hinv270 e_v1404 s270 v1403
    store_step with ih.eo__24str_5fflatten s271 v1404 _ hinv271 h64 (hG.rem hrem) h_v1404 as ⟨v1405, s272, hinv272, h_v1405⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 h_v1402 dropping h_v1404 hinv271 s271 v1404
    step as ⟨e_v1406, he_v1406⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s272 e_v1406 (by rw [he_v1406]; rfl) h_v1402 h_v1405 hinv272 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1406, s273, hinv273, h_v1406⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1395 h_v1401 dropping h_v1402 h_v1405 he_v1406 hinv272 e_v1406 s272 v1402 v1405
    store_step with ih.eo__24str_5fre_5fconsume_5frec s273 v1395 v1401 v1406 _ _ _ hinv273 h64 (hG.rem hrem) h_v1395 h_v1401 h_v1406 as ⟨v1407, s274, hinv274, h_v1407⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1395 h_v1401 h_v1406 hinv273 s273 v1395 v1401 v1406
    store_step with ih.eo__24str_5fmembership_5fre s274 v1407 _ hinv274 h64 (hG.rem hrem) h_v1407 as ⟨v1408, s275, hinv275, h_v1408⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1407 hinv274 s274 v1407
    store_step with CtorSpec.eo_str_2eto_5fre.constant s275 hinv275 h64 as ⟨v1409, s276, hinv276, h_v1409⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 dropping hinv275 s275
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s276 _ _ rfl hinv276 h64 as ⟨v1410, s277, hinv277, h_v1410⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 h_v1409 dropping hinv276 s276
    store_step with Store.apply_rep s277 v1409 v1410 _ _ hinv277 h64 h_v1409 h_v1410 (by ns_tac) (by ns_tac) as ⟨v1411, s278, hinv278, h_v1411⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 h_v1408 dropping h_v1409 h_v1410 hinv277 s277 v1409 v1410
    step as ⟨e_v1412, he_v1412⟩
    store_step with Store.builtin_spec_eq s278 e_v1412 (by rw [he_v1412]; rfl) h_v1408 h_v1411 hinv278 h64 as ⟨v1412, s279, hinv279, h_v1412⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1408 h_v1411 he_v1412 hinv278 e_v1412 s278 v1408 v1411
    step as ⟨e_v1413, he_v1413⟩
    store_step with Store.builtin_spec_not s279 e_v1413 (by rw [he_v1413]; rfl) h_v1412 hinv279 h64 as ⟨v1413, s280, hinv280, h_v1413⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 h_v1390 dropping h_v1412 he_v1413 hinv279 e_v1413 s279 v1412
    step as ⟨e_v1414, he_v1414⟩
    store_step with Store.builtin_spec_and s280 e_v1414 (by rw [he_v1414]; rfl) h_v1390 h_v1413 hinv280 h64 as ⟨v1414, s281, hinv281, h_v1414⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_v1390 h_v1413 he_v1414 hinv280 e_v1414 s280 v1390 v1413
    have h_ite_v1438 := case_0_eo__24str_5fre_5fconsume_ite_v1438 n ih s281 v1414 a0 v2 hinv281 h64 (hG.rem hrem) h_v1414 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1438 as ⟨v1438, s282, hinv282, h_v1438⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1389 dropping h_ite_v1438 h_v1414 hinv281 s281 v1414
    step as ⟨e_v1439, he_v1439⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s282 e_v1439 (by rw [he_v1439]; rfl) h_v1389 h_v1438 hinv282 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1439, s283, hinv283, h_v1439⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 dropping h_v1389 h_v1438 he_v1439 hinv282 e_v1439 s282 v1389 v1438
    store_step with Store.literal_boolean_spec s283 true hinv283 h64 as ⟨v1440, s284, hinv284, h_v1440⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 dropping hinv283 s283
    store_step with Store.literal_boolean_spec s284 true hinv284 h64 as ⟨v1441, s285, hinv285, h_v1441⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping hinv284 s284
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s285 hinv285 h64 as ⟨v1442, s286, hinv286, h_v1442⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping hinv285 s285
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s286 hinv286 h64 as ⟨v1443, s287, hinv287, h_v1443⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping hinv286 s286
    step as ⟨e_v1444, he_v1444⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s287 e_v1444 (by rw [he_v1444]; rfl) h_v1443 h_a0 hinv287 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1444, s288, hinv288, h_v1444⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping h_v1443 he_v1444 hinv287 e_v1444 s287 v1443
    store_step with ih.eo__24str_5fflatten s288 v1444 _ hinv288 h64 (hG.rem hrem) h_v1444 as ⟨v1445, s289, hinv289, h_v1445⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1442 dropping h_v1444 hinv288 s288 v1444
    step as ⟨e_v1446, he_v1446⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s289 e_v1446 (by rw [he_v1446]; rfl) h_v1442 h_v1445 hinv289 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1446, s290, hinv290, h_v1446⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1442 h_v1445 he_v1446 hinv289 e_v1446 s289 v1442 v1445
    store_step with Store.literal_boolean_spec s290 true hinv290 h64 as ⟨v1447, s291, hinv291, h_v1447⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping hinv290 s290
    store_step with ih.eo__24re_5fflatten s291 v1447 v2 _ _ hinv291 h64 (hG.rem hrem) h_v1447 h_v2 as ⟨v1448, s292, hinv292, h_v1448⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping h_v1447 hinv291 s291 v1447
    store_step with CtorSpec.eo_str_2eto_5fre.constant s292 hinv292 h64 as ⟨v1449, s293, hinv293, h_v1449⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 dropping hinv292 s292
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s293 _ _ rfl hinv293 h64 as ⟨v1450, s294, hinv294, h_v1450⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 h_v1449 dropping hinv293 s293
    store_step with Store.apply_rep s294 v1449 v1450 _ _ hinv294 h64 h_v1449 h_v1450 (by ns_tac) (by ns_tac) as ⟨v1451, s295, hinv295, h_v1451⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1448 dropping h_v1449 h_v1450 hinv294 s294 v1449 v1450
    store_step with ih.eo__24re_5frev_5fmap_5frev s295 v1448 v1451 _ _ hinv295 h64 (hG.rem hrem) h_v1448 h_v1451 as ⟨v1452, s296, hinv296, h_v1452⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 dropping h_v1448 h_v1451 hinv295 s295 v1448 v1451
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s296 hinv296 h64 as ⟨v1453, s297, hinv297, h_v1453⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 dropping hinv296 s296
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s297 hinv297 h64 as ⟨v1454, s298, hinv298, h_v1454⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping hinv297 s297
    step as ⟨e_v1455, he_v1455⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s298 e_v1455 (by rw [he_v1455]; rfl) h_v1454 h_a0 hinv298 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1455, s299, hinv299, h_v1455⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping h_v1454 he_v1455 hinv298 e_v1455 s298 v1454
    store_step with ih.eo__24str_5fflatten s299 v1455 _ hinv299 h64 (hG.rem hrem) h_v1455 as ⟨v1456, s300, hinv300, h_v1456⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 h_v1453 dropping h_v1455 hinv299 s299 v1455
    step as ⟨e_v1457, he_v1457⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s300 e_v1457 (by rw [he_v1457]; rfl) h_v1453 h_v1456 hinv300 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1457, s301, hinv301, h_v1457⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1446 h_v1452 dropping h_v1453 h_v1456 he_v1457 hinv300 e_v1457 s300 v1453 v1456
    store_step with ih.eo__24str_5fre_5fconsume_5frec s301 v1446 v1452 v1457 _ _ _ hinv301 h64 (hG.rem hrem) h_v1446 h_v1452 h_v1457 as ⟨v1458, s302, hinv302, h_v1458⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1446 h_v1452 h_v1457 hinv301 s301 v1446 v1452 v1457
    store_step with ih.eo__24str_5fmembership_5fre s302 v1458 _ hinv302 h64 (hG.rem hrem) h_v1458 as ⟨v1459, s303, hinv303, h_v1459⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1458 hinv302 s302 v1458
    store_step with CtorSpec.eo_str_2eto_5fre.constant s303 hinv303 h64 as ⟨v1460, s304, hinv304, h_v1460⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 dropping hinv303 s303
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s304 _ _ rfl hinv304 h64 as ⟨v1461, s305, hinv305, h_v1461⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 h_v1460 dropping hinv304 s304
    store_step with Store.apply_rep s305 v1460 v1461 _ _ hinv305 h64 h_v1460 h_v1461 (by ns_tac) (by ns_tac) as ⟨v1462, s306, hinv306, h_v1462⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 h_v1459 dropping h_v1460 h_v1461 hinv305 s305 v1460 v1461
    step as ⟨e_v1463, he_v1463⟩
    store_step with Store.builtin_spec_eq s306 e_v1463 (by rw [he_v1463]; rfl) h_v1459 h_v1462 hinv306 h64 as ⟨v1463, s307, hinv307, h_v1463⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1459 h_v1462 he_v1463 hinv306 e_v1463 s306 v1459 v1462
    step as ⟨e_v1464, he_v1464⟩
    store_step with Store.builtin_spec_not s307 e_v1464 (by rw [he_v1464]; rfl) h_v1463 hinv307 h64 as ⟨v1464, s308, hinv308, h_v1464⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 h_v1441 dropping h_v1463 he_v1464 hinv307 e_v1464 s307 v1463
    step as ⟨e_v1465, he_v1465⟩
    store_step with Store.builtin_spec_and s308 e_v1465 (by rw [he_v1465]; rfl) h_v1441 h_v1464 hinv308 h64 as ⟨v1465, s309, hinv309, h_v1465⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_v1441 h_v1464 he_v1465 hinv308 e_v1465 s308 v1441 v1464
    have h_ite_v1490 := case_0_eo__24str_5fre_5fconsume_ite_v1490 n ih s309 v1465 v2 a0 hinv309 h64 (hG.rem hrem) h_v1465 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v1490 as ⟨v1490, s310, hinv310, h_v1490⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1440 dropping h_ite_v1490 h_v1465 hinv309 s309 v1465
    store_step with ih.eo__24re_5fflatten s310 v1440 v1490 _ _ hinv310 h64 (hG.rem hrem) h_v1440 h_v1490 as ⟨v1491, s311, hinv311, h_v1491⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 dropping h_v1440 h_v1490 hinv310 s310 v1440 v1490
    store_step with CtorSpec.eo_str_2eto_5fre.constant s311 hinv311 h64 as ⟨v1492, s312, hinv312, h_v1492⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 dropping hinv311 s311
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s312 _ _ rfl hinv312 h64 as ⟨v1493, s313, hinv313, h_v1493⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 h_v1492 dropping hinv312 s312
    store_step with Store.apply_rep s313 v1492 v1493 _ _ hinv313 h64 h_v1492 h_v1493 (by ns_tac) (by ns_tac) as ⟨v1494, s314, hinv314, h_v1494⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1491 dropping h_v1492 h_v1493 hinv313 s313 v1492 v1493
    store_step with ih.eo__24re_5frev_5fmap_5frev s314 v1491 v1494 _ _ hinv314 h64 (hG.rem hrem) h_v1491 h_v1494 as ⟨v1495, s315, hinv315, h_v1495⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 dropping h_v1491 h_v1494 hinv314 s314 v1491 v1494
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s315 hinv315 h64 as ⟨v1496, s316, hinv316, h_v1496⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 dropping hinv315 s315
    store_step with Store.literal_boolean_spec s316 true hinv316 h64 as ⟨v1497, s317, hinv317, h_v1497⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping hinv316 s316
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s317 hinv317 h64 as ⟨v1498, s318, hinv318, h_v1498⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping hinv317 s317
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s318 hinv318 h64 as ⟨v1499, s319, hinv319, h_v1499⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping hinv318 s318
    step as ⟨e_v1500, he_v1500⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s319 e_v1500 (by rw [he_v1500]; rfl) h_v1499 h_a0 hinv319 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1500, s320, hinv320, h_v1500⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping h_v1499 he_v1500 hinv319 e_v1500 s319 v1499
    store_step with ih.eo__24str_5fflatten s320 v1500 _ hinv320 h64 (hG.rem hrem) h_v1500 as ⟨v1501, s321, hinv321, h_v1501⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1498 dropping h_v1500 hinv320 s320 v1500
    step as ⟨e_v1502, he_v1502⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s321 e_v1502 (by rw [he_v1502]; rfl) h_v1498 h_v1501 hinv321 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1502, s322, hinv322, h_v1502⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1498 h_v1501 he_v1502 hinv321 e_v1502 s321 v1498 v1501
    store_step with Store.literal_boolean_spec s322 true hinv322 h64 as ⟨v1503, s323, hinv323, h_v1503⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping hinv322 s322
    store_step with ih.eo__24re_5fflatten s323 v1503 v2 _ _ hinv323 h64 (hG.rem hrem) h_v1503 h_v2 as ⟨v1504, s324, hinv324, h_v1504⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping h_v1503 hinv323 s323 v1503
    store_step with CtorSpec.eo_str_2eto_5fre.constant s324 hinv324 h64 as ⟨v1505, s325, hinv325, h_v1505⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 dropping hinv324 s324
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s325 _ _ rfl hinv325 h64 as ⟨v1506, s326, hinv326, h_v1506⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 h_v1505 dropping hinv325 s325
    store_step with Store.apply_rep s326 v1505 v1506 _ _ hinv326 h64 h_v1505 h_v1506 (by ns_tac) (by ns_tac) as ⟨v1507, s327, hinv327, h_v1507⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1504 dropping h_v1505 h_v1506 hinv326 s326 v1505 v1506
    store_step with ih.eo__24re_5frev_5fmap_5frev s327 v1504 v1507 _ _ hinv327 h64 (hG.rem hrem) h_v1504 h_v1507 as ⟨v1508, s328, hinv328, h_v1508⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 dropping h_v1504 h_v1507 hinv327 s327 v1504 v1507
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s328 hinv328 h64 as ⟨v1509, s329, hinv329, h_v1509⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 dropping hinv328 s328
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s329 hinv329 h64 as ⟨v1510, s330, hinv330, h_v1510⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping hinv329 s329
    step as ⟨e_v1511, he_v1511⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s330 e_v1511 (by rw [he_v1511]; rfl) h_v1510 h_a0 hinv330 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1511, s331, hinv331, h_v1511⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping h_v1510 he_v1511 hinv330 e_v1511 s330 v1510
    store_step with ih.eo__24str_5fflatten s331 v1511 _ hinv331 h64 (hG.rem hrem) h_v1511 as ⟨v1512, s332, hinv332, h_v1512⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 h_v1509 dropping h_v1511 hinv331 s331 v1511
    step as ⟨e_v1513, he_v1513⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s332 e_v1513 (by rw [he_v1513]; rfl) h_v1509 h_v1512 hinv332 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1513, s333, hinv333, h_v1513⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1502 h_v1508 dropping h_v1509 h_v1512 he_v1513 hinv332 e_v1513 s332 v1509 v1512
    store_step with ih.eo__24str_5fre_5fconsume_5frec s333 v1502 v1508 v1513 _ _ _ hinv333 h64 (hG.rem hrem) h_v1502 h_v1508 h_v1513 as ⟨v1514, s334, hinv334, h_v1514⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1502 h_v1508 h_v1513 hinv333 s333 v1502 v1508 v1513
    store_step with ih.eo__24str_5fmembership_5fre s334 v1514 _ hinv334 h64 (hG.rem hrem) h_v1514 as ⟨v1515, s335, hinv335, h_v1515⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1514 hinv334 s334 v1514
    store_step with CtorSpec.eo_str_2eto_5fre.constant s335 hinv335 h64 as ⟨v1516, s336, hinv336, h_v1516⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 dropping hinv335 s335
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s336 _ _ rfl hinv336 h64 as ⟨v1517, s337, hinv337, h_v1517⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 h_v1516 dropping hinv336 s336
    store_step with Store.apply_rep s337 v1516 v1517 _ _ hinv337 h64 h_v1516 h_v1517 (by ns_tac) (by ns_tac) as ⟨v1518, s338, hinv338, h_v1518⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 h_v1515 dropping h_v1516 h_v1517 hinv337 s337 v1516 v1517
    step as ⟨e_v1519, he_v1519⟩
    store_step with Store.builtin_spec_eq s338 e_v1519 (by rw [he_v1519]; rfl) h_v1515 h_v1518 hinv338 h64 as ⟨v1519, s339, hinv339, h_v1519⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1515 h_v1518 he_v1519 hinv338 e_v1519 s338 v1515 v1518
    step as ⟨e_v1520, he_v1520⟩
    store_step with Store.builtin_spec_not s339 e_v1520 (by rw [he_v1520]; rfl) h_v1519 hinv339 h64 as ⟨v1520, s340, hinv340, h_v1520⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 h_v1497 dropping h_v1519 he_v1520 hinv339 e_v1520 s339 v1519
    step as ⟨e_v1521, he_v1521⟩
    store_step with Store.builtin_spec_and s340 e_v1521 (by rw [he_v1521]; rfl) h_v1497 h_v1520 hinv340 h64 as ⟨v1521, s341, hinv341, h_v1521⟩ growing hG carrying h_a0 h_v2 h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_v1497 h_v1520 he_v1521 hinv340 e_v1521 s340 v1497 v1520
    have h_ite_v1545 := case_0_eo__24str_5fre_5fconsume_ite_v1545 n ih s341 v1521 a0 v2 hinv341 h64 (hG.rem hrem) h_v1521 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1545 as ⟨v1545, s342, hinv342, h_v1545⟩ growing hG carrying h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 h_v1496 dropping h_a0 h_ite_v1545 h_v1521 h_v2 hinv341 s341 v1521 v2
    step as ⟨e_v1546, he_v1546⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s342 e_v1546 (by rw [he_v1546]; rfl) h_v1496 h_v1545 hinv342 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1546, s343, hinv343, h_v1546⟩ growing hG carrying h_v1386 h_v1387 h_v1388 h_v1439 h_v1495 dropping h_v1496 h_v1545 he_v1546 hinv342 e_v1546 s342 v1496 v1545
    store_step with ih.eo__24str_5fre_5fconsume_5frec s343 v1439 v1495 v1546 _ _ _ hinv343 h64 (hG.rem hrem) h_v1439 h_v1495 h_v1546 as ⟨v1547, s344, hinv344, h_v1547⟩ growing hG carrying h_v1386 h_v1387 h_v1388 dropping h_v1439 h_v1495 h_v1546 hinv343 s343 v1439 v1495 v1546
    store_step with ih.eo__24str_5fmembership_5fre s344 v1547 _ hinv344 h64 (hG.rem hrem) h_v1547 as ⟨v1548, s345, hinv345, h_v1548⟩ growing hG carrying h_v1386 h_v1387 h_v1388 dropping h_v1547 hinv344 s344 v1547
    store_step with ih.eo__24re_5funflatten s345 v1388 v1548 _ _ hinv345 h64 (hG.rem hrem) h_v1388 h_v1548 as ⟨v1549, s346, hinv346, h_v1549⟩ growing hG carrying h_v1386 h_v1387 dropping h_v1388 h_v1548 hinv345 s345 v1388 v1548
    step as ⟨e_v1550, he_v1550⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s346 e_v1550 (by rw [he_v1550]; rfl) h_v1387 h_v1549 hinv346 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v1550, s347, hinv347, h_v1550⟩ growing hG carrying h_v1386 dropping h_v1387 h_v1549 he_v1550 hinv346 e_v1550 s346 v1387 v1549
    store_step with Store.apply_mk_rep s347 v1386 v1550 _ _ hinv347 h64 h_v1386 h_v1550 as ⟨v1551, s348, hinv348, h_v1551⟩ growing hG carrying dropping h_v1386 h_v1550 hinv347 s347 v1386 v1550
    ite_done hinv348 hG with (eo_ite_false_rep _ hx_1221 h_v1551)
  · ite_branch hbv_1221
    ite_stuck hinv158 hG with hx_1221

set_option maxHeartbeats 4170000 in
/-- A statement of case 0 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_0_eo__24str_5fre_5fconsume_ite_v1553 (n : Nat) (ih : Specs n) (s67 : Store) (v1058 a0 v2 : Term) {x_v1058 x_a0 x_v2 : Eo.Term}
    (hinv67 : s67.Inv) (h64 : Platform64) (hrem : s67.remaining ≤ n) (h_v1058 : Represents.rep s67 v1058 x_v1058) (h_a0 : Represents.rep s67 a0 x_a0) (h_v2 : Represents.rep s67 v2 x_v2) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_v2 : x_v2 ≠ Eo.Term.Stuck) :
    if_125_eo__24str_5fre_5fconsume s67 v1058 a0 v2 ⦃ r s' => s'.Inv ∧ s67.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v1058 (Eo.Term.Boolean false) (Eo.__eo_ite (Eo.__eo_eq (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))) (Eo.Term.Boolean false)) (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean true) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_v2) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_125_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s67
  rcases Store.boolean_value_term h_v1058 with ⟨hx_1059, hbv_1059⟩ | ⟨hx_1059, hbv_1059⟩ | ⟨hx_1059, hbv_1059⟩
  · ite_branch hbv_1059
    store_step with Store.literal_boolean_spec s67 false hinv67 h64 as ⟨v1059, s68, hinv68, h_v1059⟩ growing hG carrying h_a0 h_v2 dropping h_v1058
    ite_done hinv68 hG with (eo_ite_true_rep _ hx_1059 h_v1059)
  · ite_branch hbv_1059
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s67 hinv67 h64 as ⟨v1060, s68, hinv68, h_v1060⟩ growing hG carrying h_a0 h_v2 dropping h_v1058
    store_step with Store.literal_boolean_spec s68 true hinv68 h64 as ⟨v1061, s69, hinv69, h_v1061⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping hinv68 s68
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s69 hinv69 h64 as ⟨v1062, s70, hinv70, h_v1062⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping hinv69 s69
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s70 hinv70 h64 as ⟨v1063, s71, hinv71, h_v1063⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1062 dropping hinv70 s70
    step as ⟨e_v1064, he_v1064⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s71 e_v1064 (by rw [he_v1064]; rfl) h_v1063 h_a0 hinv71 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1064, s72, hinv72, h_v1064⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1062 dropping h_v1063 he_v1064 hinv71 e_v1064 s71 v1063
    store_step with ih.eo__24str_5fflatten s72 v1064 _ hinv72 h64 (hG.rem hrem) h_v1064 as ⟨v1065, s73, hinv73, h_v1065⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1062 dropping h_v1064 hinv72 s72 v1064
    step as ⟨e_v1066, he_v1066⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s73 e_v1066 (by rw [he_v1066]; rfl) h_v1062 h_v1065 hinv73 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1066, s74, hinv74, h_v1066⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping h_v1062 h_v1065 he_v1066 hinv73 e_v1066 s73 v1062 v1065
    store_step with Store.literal_boolean_spec s74 true hinv74 h64 as ⟨v1067, s75, hinv75, h_v1067⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 dropping hinv74 s74
    store_step with ih.eo__24re_5fflatten s75 v1067 v2 _ _ hinv75 h64 (hG.rem hrem) h_v1067 h_v2 as ⟨v1068, s76, hinv76, h_v1068⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 dropping h_v1067 hinv75 s75 v1067
    store_step with CtorSpec.eo_str_2eto_5fre.constant s76 hinv76 h64 as ⟨v1069, s77, hinv77, h_v1069⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1068 dropping hinv76 s76
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s77 _ _ rfl hinv77 h64 as ⟨v1070, s78, hinv78, h_v1070⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1068 h_v1069 dropping hinv77 s77
    store_step with Store.apply_rep s78 v1069 v1070 _ _ hinv78 h64 h_v1069 h_v1070 (by ns_tac) (by ns_tac) as ⟨v1071, s79, hinv79, h_v1071⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1068 dropping h_v1069 h_v1070 hinv78 s78 v1069 v1070
    store_step with ih.eo__24re_5frev_5fmap_5frev s79 v1068 v1071 _ _ hinv79 h64 (hG.rem hrem) h_v1068 h_v1071 as ⟨v1072, s80, hinv80, h_v1072⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 dropping h_v1068 h_v1071 hinv79 s79 v1068 v1071
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s80 hinv80 h64 as ⟨v1073, s81, hinv81, h_v1073⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1072 dropping hinv80 s80
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v1074, s82, hinv82, h_v1074⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping hinv81 s81
    step as ⟨e_v1075, he_v1075⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s82 e_v1075 (by rw [he_v1075]; rfl) h_v1074 h_a0 hinv82 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1075, s83, hinv83, h_v1075⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping h_v1074 he_v1075 hinv82 e_v1075 s82 v1074
    store_step with ih.eo__24str_5fflatten s83 v1075 _ hinv83 h64 (hG.rem hrem) h_v1075 as ⟨v1076, s84, hinv84, h_v1076⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1072 h_v1073 dropping h_v1075 hinv83 s83 v1075
    step as ⟨e_v1077, he_v1077⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s84 e_v1077 (by rw [he_v1077]; rfl) h_v1073 h_v1076 hinv84 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1077, s85, hinv85, h_v1077⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1066 h_v1072 dropping h_v1073 h_v1076 he_v1077 hinv84 e_v1077 s84 v1073 v1076
    store_step with ih.eo__24str_5fre_5fconsume_5frec s85 v1066 v1072 v1077 _ _ _ hinv85 h64 (hG.rem hrem) h_v1066 h_v1072 h_v1077 as ⟨v1078, s86, hinv86, h_v1078⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping h_v1066 h_v1072 h_v1077 hinv85 s85 v1066 v1072 v1077
    store_step with ih.eo__24str_5fmembership_5fre s86 v1078 _ hinv86 h64 (hG.rem hrem) h_v1078 as ⟨v1079, s87, hinv87, h_v1079⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping h_v1078 hinv86 s86 v1078
    store_step with CtorSpec.eo_str_2eto_5fre.constant s87 hinv87 h64 as ⟨v1080, s88, hinv88, h_v1080⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1079 dropping hinv87 s87
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s88 _ _ rfl hinv88 h64 as ⟨v1081, s89, hinv89, h_v1081⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1079 h_v1080 dropping hinv88 s88
    store_step with Store.apply_rep s89 v1080 v1081 _ _ hinv89 h64 h_v1080 h_v1081 (by ns_tac) (by ns_tac) as ⟨v1082, s90, hinv90, h_v1082⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 h_v1079 dropping h_v1080 h_v1081 hinv89 s89 v1080 v1081
    step as ⟨e_v1083, he_v1083⟩
    store_step with Store.builtin_spec_eq s90 e_v1083 (by rw [he_v1083]; rfl) h_v1079 h_v1082 hinv90 h64 as ⟨v1083, s91, hinv91, h_v1083⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping h_v1079 h_v1082 he_v1083 hinv90 e_v1083 s90 v1079 v1082
    step as ⟨e_v1084, he_v1084⟩
    store_step with Store.builtin_spec_not s91 e_v1084 (by rw [he_v1084]; rfl) h_v1083 hinv91 h64 as ⟨v1084, s92, hinv92, h_v1084⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1061 dropping h_v1083 he_v1084 hinv91 e_v1084 s91 v1083
    step as ⟨e_v1085, he_v1085⟩
    store_step with Store.builtin_spec_and s92 e_v1085 (by rw [he_v1085]; rfl) h_v1061 h_v1084 hinv92 h64 as ⟨v1085, s93, hinv93, h_v1085⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1061 h_v1084 he_v1085 hinv92 e_v1085 s92 v1061 v1084
    have h_ite_v1109 := (show if_85_eo__24str_5fre_5fconsume s93 v1085 a0 v2 ⦃ r s' => s'.Inv ∧ s93.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_85_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s93
      rcases Store.boolean_value_term h_v1085 with ⟨hx_1086, hbv_1086⟩ | ⟨hx_1086, hbv_1086⟩ | ⟨hx_1086, hbv_1086⟩
      · ite_branch hbv_1086
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v1086, s94, hinv94, h_v1086⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1085 v1085
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s94 hinv94 h64 as ⟨v1087, s95, hinv95, h_v1087⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1086 dropping
        step as ⟨e_v1088, he_v1088⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v1088 (by rw [he_v1088]; rfl) h_v1087 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1088, s96, hinv96, h_v1088⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1086 dropping h_v1087 he_v1088 e_v1088 v1087
        store_step with ih.eo__24str_5fflatten s96 v1088 _ hinv96 h64 (hG.rem hrem) h_v1088 as ⟨v1089, s97, hinv97, h_v1089⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1086 dropping h_v1088 v1088
        step as ⟨e_v1090, he_v1090⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v1090 (by rw [he_v1090]; rfl) h_v1086 h_v1089 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1090, s98, hinv98, h_v1090⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1086 h_v1089 he_v1090 e_v1090 v1086 v1089
        ite_done hinv98 hG with (eo_ite_true_rep _ hx_1086 h_v1090)
      · ite_branch hbv_1086
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v1091, s94, hinv94, h_v1091⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1085 v1085
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s94 hinv94 h64 as ⟨v1092, s95, hinv95, h_v1092⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1091 dropping
        step as ⟨e_v1093, he_v1093⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s95 e_v1093 (by rw [he_v1093]; rfl) h_v1092 h_a0 hinv95 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1093, s96, hinv96, h_v1093⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1091 dropping h_v1092 he_v1093 e_v1093 v1092
        store_step with ih.eo__24str_5fflatten s96 v1093 _ hinv96 h64 (hG.rem hrem) h_v1093 as ⟨v1094, s97, hinv97, h_v1094⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1091 dropping h_v1093 v1093
        step as ⟨e_v1095, he_v1095⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s97 e_v1095 (by rw [he_v1095]; rfl) h_v1091 h_v1094 hinv97 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1095, s98, hinv98, h_v1095⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1091 h_v1094 he_v1095 e_v1095 v1091 v1094
        store_step with Store.literal_boolean_spec s98 true hinv98 h64 as ⟨v1096, s99, hinv99, h_v1096⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 dropping
        store_step with ih.eo__24re_5fflatten s99 v1096 v2 _ _ hinv99 h64 (hG.rem hrem) h_v1096 h_v2 as ⟨v1097, s100, hinv100, h_v1097⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 dropping h_v1096 v1096
        store_step with CtorSpec.eo_str_2eto_5fre.constant s100 hinv100 h64 as ⟨v1098, s101, hinv101, h_v1098⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1097 dropping
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s101 _ _ rfl hinv101 h64 as ⟨v1099, s102, hinv102, h_v1099⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1097 h_v1098 dropping
        store_step with Store.apply_rep s102 v1098 v1099 _ _ hinv102 h64 h_v1098 h_v1099 (by ns_tac) (by ns_tac) as ⟨v1100, s103, hinv103, h_v1100⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1097 dropping h_v1098 h_v1099 v1098 v1099
        store_step with ih.eo__24re_5frev_5fmap_5frev s103 v1097 v1100 _ _ hinv103 h64 (hG.rem hrem) h_v1097 h_v1100 as ⟨v1101, s104, hinv104, h_v1101⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 dropping h_v1097 h_v1100 v1097 v1100
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s104 hinv104 h64 as ⟨v1102, s105, hinv105, h_v1102⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1101 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v1103, s106, hinv106, h_v1103⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1101 h_v1102 dropping
        step as ⟨e_v1104, he_v1104⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s106 e_v1104 (by rw [he_v1104]; rfl) h_v1103 h_a0 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1104, s107, hinv107, h_v1104⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1101 h_v1102 dropping h_v1103 he_v1104 e_v1104 v1103
        store_step with ih.eo__24str_5fflatten s107 v1104 _ hinv107 h64 (hG.rem hrem) h_v1104 as ⟨v1105, s108, hinv108, h_v1105⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1101 h_v1102 dropping h_v1104 v1104
        step as ⟨e_v1106, he_v1106⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s108 e_v1106 (by rw [he_v1106]; rfl) h_v1102 h_v1105 hinv108 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1106, s109, hinv109, h_v1106⟩ growing hG carrying h_a0 h_v2 h_v1060 h_v1095 h_v1101 dropping h_v1102 h_v1105 he_v1106 e_v1106 v1102 v1105
        store_step with ih.eo__24str_5fre_5fconsume_5frec s109 v1095 v1101 v1106 _ _ _ hinv109 h64 (hG.rem hrem) h_v1095 h_v1101 h_v1106 as ⟨v1107, s110, hinv110, h_v1107⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1095 h_v1101 h_v1106 v1095 v1101 v1106
        store_step with ih.eo__24str_5fmembership_5fstr s110 v1107 _ hinv110 h64 (hG.rem hrem) h_v1107 as ⟨v1108, s111, hinv111, h_v1108⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_v1107 v1107
        ite_done hinv111 hG with (eo_ite_false_rep _ hx_1086 h_v1108)
      · ite_branch hbv_1086
        ite_stuck hinv93 hG with hx_1086)
    store_step with h_ite_v1109 as ⟨v1109, s94, hinv94, h_v1109⟩ growing hG carrying h_a0 h_v2 h_v1060 dropping h_ite_v1109 h_v1085 hinv93 s93 v1085
    step as ⟨e_v1110, he_v1110⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s94 e_v1110 (by rw [he_v1110]; rfl) h_v1060 h_v1109 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1110, s95, hinv95, h_v1110⟩ growing hG carrying h_a0 h_v2 dropping h_v1060 h_v1109 he_v1110 hinv94 e_v1110 s94 v1060 v1109
    store_step with Store.literal_boolean_spec s95 true hinv95 h64 as ⟨v1111, s96, hinv96, h_v1111⟩ growing hG carrying h_a0 h_v2 h_v1110 dropping hinv95 s95
    store_step with Store.literal_boolean_spec s96 true hinv96 h64 as ⟨v1112, s97, hinv97, h_v1112⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 dropping hinv96 s96
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s97 hinv97 h64 as ⟨v1113, s98, hinv98, h_v1113⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping hinv97 s97
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s98 hinv98 h64 as ⟨v1114, s99, hinv99, h_v1114⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1113 dropping hinv98 s98
    step as ⟨e_v1115, he_v1115⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s99 e_v1115 (by rw [he_v1115]; rfl) h_v1114 h_a0 hinv99 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1115, s100, hinv100, h_v1115⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1113 dropping h_v1114 he_v1115 hinv99 e_v1115 s99 v1114
    store_step with ih.eo__24str_5fflatten s100 v1115 _ hinv100 h64 (hG.rem hrem) h_v1115 as ⟨v1116, s101, hinv101, h_v1116⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1113 dropping h_v1115 hinv100 s100 v1115
    step as ⟨e_v1117, he_v1117⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s101 e_v1117 (by rw [he_v1117]; rfl) h_v1113 h_v1116 hinv101 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1117, s102, hinv102, h_v1117⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping h_v1113 h_v1116 he_v1117 hinv101 e_v1117 s101 v1113 v1116
    store_step with Store.literal_boolean_spec s102 true hinv102 h64 as ⟨v1118, s103, hinv103, h_v1118⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 dropping hinv102 s102
    store_step with ih.eo__24re_5fflatten s103 v1118 v2 _ _ hinv103 h64 (hG.rem hrem) h_v1118 h_v2 as ⟨v1119, s104, hinv104, h_v1119⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 dropping h_v1118 hinv103 s103 v1118
    store_step with CtorSpec.eo_str_2eto_5fre.constant s104 hinv104 h64 as ⟨v1120, s105, hinv105, h_v1120⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 dropping hinv104 s104
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s105 _ _ rfl hinv105 h64 as ⟨v1121, s106, hinv106, h_v1121⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 h_v1120 dropping hinv105 s105
    store_step with Store.apply_rep s106 v1120 v1121 _ _ hinv106 h64 h_v1120 h_v1121 (by ns_tac) (by ns_tac) as ⟨v1122, s107, hinv107, h_v1122⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1119 dropping h_v1120 h_v1121 hinv106 s106 v1120 v1121
    store_step with ih.eo__24re_5frev_5fmap_5frev s107 v1119 v1122 _ _ hinv107 h64 (hG.rem hrem) h_v1119 h_v1122 as ⟨v1123, s108, hinv108, h_v1123⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 dropping h_v1119 h_v1122 hinv107 s107 v1119 v1122
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s108 hinv108 h64 as ⟨v1124, s109, hinv109, h_v1124⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 dropping hinv108 s108
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s109 hinv109 h64 as ⟨v1125, s110, hinv110, h_v1125⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping hinv109 s109
    step as ⟨e_v1126, he_v1126⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s110 e_v1126 (by rw [he_v1126]; rfl) h_v1125 h_a0 hinv110 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1126, s111, hinv111, h_v1126⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping h_v1125 he_v1126 hinv110 e_v1126 s110 v1125
    store_step with ih.eo__24str_5fflatten s111 v1126 _ hinv111 h64 (hG.rem hrem) h_v1126 as ⟨v1127, s112, hinv112, h_v1127⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 h_v1124 dropping h_v1126 hinv111 s111 v1126
    step as ⟨e_v1128, he_v1128⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s112 e_v1128 (by rw [he_v1128]; rfl) h_v1124 h_v1127 hinv112 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1128, s113, hinv113, h_v1128⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1117 h_v1123 dropping h_v1124 h_v1127 he_v1128 hinv112 e_v1128 s112 v1124 v1127
    store_step with ih.eo__24str_5fre_5fconsume_5frec s113 v1117 v1123 v1128 _ _ _ hinv113 h64 (hG.rem hrem) h_v1117 h_v1123 h_v1128 as ⟨v1129, s114, hinv114, h_v1129⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping h_v1117 h_v1123 h_v1128 hinv113 s113 v1117 v1123 v1128
    store_step with ih.eo__24str_5fmembership_5fre s114 v1129 _ hinv114 h64 (hG.rem hrem) h_v1129 as ⟨v1130, s115, hinv115, h_v1130⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping h_v1129 hinv114 s114 v1129
    store_step with CtorSpec.eo_str_2eto_5fre.constant s115 hinv115 h64 as ⟨v1131, s116, hinv116, h_v1131⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1130 dropping hinv115 s115
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s116 _ _ rfl hinv116 h64 as ⟨v1132, s117, hinv117, h_v1132⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1130 h_v1131 dropping hinv116 s116
    store_step with Store.apply_rep s117 v1131 v1132 _ _ hinv117 h64 h_v1131 h_v1132 (by ns_tac) (by ns_tac) as ⟨v1133, s118, hinv118, h_v1133⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 h_v1130 dropping h_v1131 h_v1132 hinv117 s117 v1131 v1132
    step as ⟨e_v1134, he_v1134⟩
    store_step with Store.builtin_spec_eq s118 e_v1134 (by rw [he_v1134]; rfl) h_v1130 h_v1133 hinv118 h64 as ⟨v1134, s119, hinv119, h_v1134⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping h_v1130 h_v1133 he_v1134 hinv118 e_v1134 s118 v1130 v1133
    step as ⟨e_v1135, he_v1135⟩
    store_step with Store.builtin_spec_not s119 e_v1135 (by rw [he_v1135]; rfl) h_v1134 hinv119 h64 as ⟨v1135, s120, hinv120, h_v1135⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 h_v1112 dropping h_v1134 he_v1135 hinv119 e_v1135 s119 v1134
    step as ⟨e_v1136, he_v1136⟩
    store_step with Store.builtin_spec_and s120 e_v1136 (by rw [he_v1136]; rfl) h_v1112 h_v1135 hinv120 h64 as ⟨v1136, s121, hinv121, h_v1136⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 dropping h_v1112 h_v1135 he_v1136 hinv120 e_v1136 s120 v1112 v1135
    have h_ite_v1161 := case_0_eo__24str_5fre_5fconsume_ite_v1161 n ih s121 v1136 v2 a0 hinv121 h64 (hG.rem hrem) h_v1136 h_v2 h_a0 hn_v2 hn_a0
    store_step with h_ite_v1161 as ⟨v1161, s122, hinv122, h_v1161⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1111 dropping h_ite_v1161 h_v1136 hinv121 s121 v1136
    store_step with ih.eo__24re_5fflatten s122 v1111 v1161 _ _ hinv122 h64 (hG.rem hrem) h_v1111 h_v1161 as ⟨v1162, s123, hinv123, h_v1162⟩ growing hG carrying h_a0 h_v2 h_v1110 dropping h_v1111 h_v1161 hinv122 s122 v1111 v1161
    store_step with CtorSpec.eo_str_2eto_5fre.constant s123 hinv123 h64 as ⟨v1163, s124, hinv124, h_v1163⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1162 dropping hinv123 s123
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s124 _ _ rfl hinv124 h64 as ⟨v1164, s125, hinv125, h_v1164⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1162 h_v1163 dropping hinv124 s124
    store_step with Store.apply_rep s125 v1163 v1164 _ _ hinv125 h64 h_v1163 h_v1164 (by ns_tac) (by ns_tac) as ⟨v1165, s126, hinv126, h_v1165⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1162 dropping h_v1163 h_v1164 hinv125 s125 v1163 v1164
    store_step with ih.eo__24re_5frev_5fmap_5frev s126 v1162 v1165 _ _ hinv126 h64 (hG.rem hrem) h_v1162 h_v1165 as ⟨v1166, s127, hinv127, h_v1166⟩ growing hG carrying h_a0 h_v2 h_v1110 dropping h_v1162 h_v1165 hinv126 s126 v1162 v1165
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s127 hinv127 h64 as ⟨v1167, s128, hinv128, h_v1167⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 dropping hinv127 s127
    store_step with Store.literal_boolean_spec s128 true hinv128 h64 as ⟨v1168, s129, hinv129, h_v1168⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping hinv128 s128
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s129 hinv129 h64 as ⟨v1169, s130, hinv130, h_v1169⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping hinv129 s129
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s130 hinv130 h64 as ⟨v1170, s131, hinv131, h_v1170⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping hinv130 s130
    step as ⟨e_v1171, he_v1171⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s131 e_v1171 (by rw [he_v1171]; rfl) h_v1170 h_a0 hinv131 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1171, s132, hinv132, h_v1171⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping h_v1170 he_v1171 hinv131 e_v1171 s131 v1170
    store_step with ih.eo__24str_5fflatten s132 v1171 _ hinv132 h64 (hG.rem hrem) h_v1171 as ⟨v1172, s133, hinv133, h_v1172⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1169 dropping h_v1171 hinv132 s132 v1171
    step as ⟨e_v1173, he_v1173⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s133 e_v1173 (by rw [he_v1173]; rfl) h_v1169 h_v1172 hinv133 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1173, s134, hinv134, h_v1173⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1169 h_v1172 he_v1173 hinv133 e_v1173 s133 v1169 v1172
    store_step with Store.literal_boolean_spec s134 true hinv134 h64 as ⟨v1174, s135, hinv135, h_v1174⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping hinv134 s134
    store_step with ih.eo__24re_5fflatten s135 v1174 v2 _ _ hinv135 h64 (hG.rem hrem) h_v1174 h_v2 as ⟨v1175, s136, hinv136, h_v1175⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping h_v1174 hinv135 s135 v1174
    store_step with CtorSpec.eo_str_2eto_5fre.constant s136 hinv136 h64 as ⟨v1176, s137, hinv137, h_v1176⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 dropping hinv136 s136
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s137 _ _ rfl hinv137 h64 as ⟨v1177, s138, hinv138, h_v1177⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 h_v1176 dropping hinv137 s137
    store_step with Store.apply_rep s138 v1176 v1177 _ _ hinv138 h64 h_v1176 h_v1177 (by ns_tac) (by ns_tac) as ⟨v1178, s139, hinv139, h_v1178⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1175 dropping h_v1176 h_v1177 hinv138 s138 v1176 v1177
    store_step with ih.eo__24re_5frev_5fmap_5frev s139 v1175 v1178 _ _ hinv139 h64 (hG.rem hrem) h_v1175 h_v1178 as ⟨v1179, s140, hinv140, h_v1179⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 dropping h_v1175 h_v1178 hinv139 s139 v1175 v1178
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s140 hinv140 h64 as ⟨v1180, s141, hinv141, h_v1180⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 dropping hinv140 s140
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s141 hinv141 h64 as ⟨v1181, s142, hinv142, h_v1181⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping hinv141 s141
    step as ⟨e_v1182, he_v1182⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s142 e_v1182 (by rw [he_v1182]; rfl) h_v1181 h_a0 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1182, s143, hinv143, h_v1182⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping h_v1181 he_v1182 hinv142 e_v1182 s142 v1181
    store_step with ih.eo__24str_5fflatten s143 v1182 _ hinv143 h64 (hG.rem hrem) h_v1182 as ⟨v1183, s144, hinv144, h_v1183⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 h_v1180 dropping h_v1182 hinv143 s143 v1182
    step as ⟨e_v1184, he_v1184⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s144 e_v1184 (by rw [he_v1184]; rfl) h_v1180 h_v1183 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1184, s145, hinv145, h_v1184⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1173 h_v1179 dropping h_v1180 h_v1183 he_v1184 hinv144 e_v1184 s144 v1180 v1183
    store_step with ih.eo__24str_5fre_5fconsume_5frec s145 v1173 v1179 v1184 _ _ _ hinv145 h64 (hG.rem hrem) h_v1173 h_v1179 h_v1184 as ⟨v1185, s146, hinv146, h_v1185⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1173 h_v1179 h_v1184 hinv145 s145 v1173 v1179 v1184
    store_step with ih.eo__24str_5fmembership_5fre s146 v1185 _ hinv146 h64 (hG.rem hrem) h_v1185 as ⟨v1186, s147, hinv147, h_v1186⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1185 hinv146 s146 v1185
    store_step with CtorSpec.eo_str_2eto_5fre.constant s147 hinv147 h64 as ⟨v1187, s148, hinv148, h_v1187⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 dropping hinv147 s147
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s148 _ _ rfl hinv148 h64 as ⟨v1188, s149, hinv149, h_v1188⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 h_v1187 dropping hinv148 s148
    store_step with Store.apply_rep s149 v1187 v1188 _ _ hinv149 h64 h_v1187 h_v1188 (by ns_tac) (by ns_tac) as ⟨v1189, s150, hinv150, h_v1189⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 h_v1186 dropping h_v1187 h_v1188 hinv149 s149 v1187 v1188
    step as ⟨e_v1190, he_v1190⟩
    store_step with Store.builtin_spec_eq s150 e_v1190 (by rw [he_v1190]; rfl) h_v1186 h_v1189 hinv150 h64 as ⟨v1190, s151, hinv151, h_v1190⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1186 h_v1189 he_v1190 hinv150 e_v1190 s150 v1186 v1189
    step as ⟨e_v1191, he_v1191⟩
    store_step with Store.builtin_spec_not s151 e_v1191 (by rw [he_v1191]; rfl) h_v1190 hinv151 h64 as ⟨v1191, s152, hinv152, h_v1191⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1168 dropping h_v1190 he_v1191 hinv151 e_v1191 s151 v1190
    step as ⟨e_v1192, he_v1192⟩
    store_step with Store.builtin_spec_and s152 e_v1192 (by rw [he_v1192]; rfl) h_v1168 h_v1191 hinv152 h64 as ⟨v1192, s153, hinv153, h_v1192⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1168 h_v1191 he_v1192 hinv152 e_v1192 s152 v1168 v1191
    have h_ite_v1216 := (show if_89_eo__24str_5fre_5fconsume s153 v1192 a0 v2 ⦃ r s' => s'.Inv ∧ s153.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_89_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s153
      rcases Store.boolean_value_term h_v1192 with ⟨hx_1193, hbv_1193⟩ | ⟨hx_1193, hbv_1193⟩ | ⟨hx_1193, hbv_1193⟩
      · ite_branch hbv_1193
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s153 hinv153 h64 as ⟨v1193, s154, hinv154, h_v1193⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1192 v1192
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s154 hinv154 h64 as ⟨v1194, s155, hinv155, h_v1194⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1193 dropping
        step as ⟨e_v1195, he_v1195⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v1195 (by rw [he_v1195]; rfl) h_v1194 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1195, s156, hinv156, h_v1195⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1193 dropping h_v1194 he_v1195 e_v1195 v1194
        store_step with ih.eo__24str_5fflatten s156 v1195 _ hinv156 h64 (hG.rem hrem) h_v1195 as ⟨v1196, s157, hinv157, h_v1196⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1193 dropping h_v1195 v1195
        step as ⟨e_v1197, he_v1197⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v1197 (by rw [he_v1197]; rfl) h_v1193 h_v1196 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1197, s158, hinv158, h_v1197⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1193 h_v1196 he_v1197 e_v1197 v1193 v1196
        ite_done hinv158 hG with (eo_ite_true_rep _ hx_1193 h_v1197)
      · ite_branch hbv_1193
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s153 hinv153 h64 as ⟨v1198, s154, hinv154, h_v1198⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1192 v1192
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s154 hinv154 h64 as ⟨v1199, s155, hinv155, h_v1199⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1198 dropping
        step as ⟨e_v1200, he_v1200⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v1200 (by rw [he_v1200]; rfl) h_v1199 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1200, s156, hinv156, h_v1200⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1198 dropping h_v1199 he_v1200 e_v1200 v1199
        store_step with ih.eo__24str_5fflatten s156 v1200 _ hinv156 h64 (hG.rem hrem) h_v1200 as ⟨v1201, s157, hinv157, h_v1201⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1198 dropping h_v1200 v1200
        step as ⟨e_v1202, he_v1202⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v1202 (by rw [he_v1202]; rfl) h_v1198 h_v1201 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1202, s158, hinv158, h_v1202⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1198 h_v1201 he_v1202 e_v1202 v1198 v1201
        store_step with Store.literal_boolean_spec s158 true hinv158 h64 as ⟨v1203, s159, hinv159, h_v1203⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 dropping
        store_step with ih.eo__24re_5fflatten s159 v1203 v2 _ _ hinv159 h64 (hG.rem hrem) h_v1203 h_v2 as ⟨v1204, s160, hinv160, h_v1204⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 dropping h_v1203 v1203
        store_step with CtorSpec.eo_str_2eto_5fre.constant s160 hinv160 h64 as ⟨v1205, s161, hinv161, h_v1205⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 dropping hinv160 s160
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s161 _ _ rfl hinv161 h64 as ⟨v1206, s162, hinv162, h_v1206⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 h_v1205 dropping hinv161 s161
        store_step with Store.apply_rep s162 v1205 v1206 _ _ hinv162 h64 h_v1205 h_v1206 (by ns_tac) (by ns_tac) as ⟨v1207, s163, hinv163, h_v1207⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1204 dropping h_v1205 h_v1206 hinv162 s162 v1205 v1206
        store_step with ih.eo__24re_5frev_5fmap_5frev s163 v1204 v1207 _ _ hinv163 h64 (hG.rem hrem) h_v1204 h_v1207 as ⟨v1208, s164, hinv164, h_v1208⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 dropping h_v1204 h_v1207 hinv163 s163 v1204 v1207
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s164 hinv164 h64 as ⟨v1209, s165, hinv165, h_v1209⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 dropping hinv164 s164
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s165 hinv165 h64 as ⟨v1210, s166, hinv166, h_v1210⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping hinv165 s165
        step as ⟨e_v1211, he_v1211⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s166 e_v1211 (by rw [he_v1211]; rfl) h_v1210 h_a0 hinv166 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1211, s167, hinv167, h_v1211⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping h_v1210 he_v1211 hinv166 e_v1211 s166 v1210
        store_step with ih.eo__24str_5fflatten s167 v1211 _ hinv167 h64 (hG.rem hrem) h_v1211 as ⟨v1212, s168, hinv168, h_v1212⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 h_v1209 dropping h_v1211 hinv167 s167 v1211
        step as ⟨e_v1213, he_v1213⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s168 e_v1213 (by rw [he_v1213]; rfl) h_v1209 h_v1212 hinv168 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1213, s169, hinv169, h_v1213⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 h_v1202 h_v1208 dropping h_v1209 h_v1212 he_v1213 hinv168 e_v1213 s168 v1209 v1212
        store_step with ih.eo__24str_5fre_5fconsume_5frec s169 v1202 v1208 v1213 _ _ _ hinv169 h64 (hG.rem hrem) h_v1202 h_v1208 h_v1213 as ⟨v1214, s170, hinv170, h_v1214⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1202 h_v1208 h_v1213 hinv169 s169 v1202 v1208 v1213
        store_step with ih.eo__24str_5fmembership_5fstr s170 v1214 _ hinv170 h64 (hG.rem hrem) h_v1214 as ⟨v1215, s171, hinv171, h_v1215⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_v1214 hinv170 s170 v1214
        ite_done hinv171 hG with (eo_ite_false_rep _ hx_1193 h_v1215)
      · ite_branch hbv_1193
        ite_stuck hinv153 hG with hx_1193)
    store_step with h_ite_v1216 as ⟨v1216, s154, hinv154, h_v1216⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 h_v1167 dropping h_ite_v1216 h_v1192 hinv153 s153 v1192
    step as ⟨e_v1217, he_v1217⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s154 e_v1217 (by rw [he_v1217]; rfl) h_v1167 h_v1216 hinv154 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1217, s155, hinv155, h_v1217⟩ growing hG carrying h_a0 h_v2 h_v1110 h_v1166 dropping h_v1167 h_v1216 he_v1217 hinv154 e_v1217 s154 v1167 v1216
    store_step with ih.eo__24str_5fre_5fconsume_5frec s155 v1110 v1166 v1217 _ _ _ hinv155 h64 (hG.rem hrem) h_v1110 h_v1166 h_v1217 as ⟨v1218, s156, hinv156, h_v1218⟩ growing hG carrying h_a0 h_v2 dropping h_v1110 h_v1166 h_v1217 hinv155 s155 v1110 v1166 v1217
    store_step with Store.literal_boolean_spec s156 false hinv156 h64 as ⟨v1219, s157, hinv157, h_v1219⟩ growing hG carrying h_a0 h_v2 h_v1218 dropping hinv156 s156
    step as ⟨e_v1220, he_v1220⟩
    store_step with Store.builtin_spec_eq s157 e_v1220 (by rw [he_v1220]; rfl) h_v1218 h_v1219 hinv157 h64 as ⟨v1220, s158, hinv158, h_v1220⟩ growing hG carrying h_a0 h_v2 dropping h_v1218 h_v1219 he_v1220 hinv157 e_v1220 s157 v1218 v1219
    have h_ite_v1552 := case_0_eo__24str_5fre_5fconsume_ite_v1552 n ih s158 v1220 a0 v2 hinv158 h64 (hG.rem hrem) h_v1220 h_a0 h_v2 hn_a0 hn_v2
    store_step with h_ite_v1552 as ⟨v1552, s159, hinv159, h_v1552⟩ growing hG carrying dropping h_a0 h_ite_v1552 h_v1220 h_v2 hinv158 s158 v1220 v2
    ite_done hinv159 hG with (eo_ite_false_rep _ hx_1059 h_v1552)
  · ite_branch hbv_1059
    ite_stuck hinv67 hG with hx_1059

set_option maxHeartbeats 2280000 in
theorem case_0_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_0_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume.case_0 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume.case_0 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_0_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  pat_unapply h_a1 as ⟨v1, v2, x_v1, x_v2, h_v1, h_v2, hn_v1, hn_v2⟩ using hinv else hinv hG in EoCases.__str_re_consume.case_0
  store_step with CtorSpec.eo_re_2e_2a.constant s hinv h64 as ⟨v3, s1, hinv1, h_v3⟩ growing hG carrying h_a0 h_v1 h_v2 dropping h_a1
  pat_same v1 v3 with h_v1 h_v3 using hinv1 else hinv1 hG in EoCases.__str_re_consume.case_0
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v4, s2, hinv2, h_v4⟩ growing hG carrying h_a0 h_v2 dropping h_v1 h_v3 hinv1 s1 v1 v3
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s2 hinv2 h64 as ⟨v5, s3, hinv3, h_v5⟩ growing hG carrying h_a0 h_v2 h_v4 dropping hinv2 s2
  step as ⟨e_v6, he_v6⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s3 e_v6 (by rw [he_v6]; rfl) h_v5 h_a0 hinv3 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v6, s4, hinv4, h_v6⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v5 he_v6 hinv3 e_v6 s3 v5
  store_step with ih.eo__24str_5fflatten s4 v6 _ hinv4 h64 (hG.rem hrem) h_v6 as ⟨v7, s5, hinv5, h_v7⟩ growing hG carrying h_a0 h_v2 h_v4 dropping h_v6 hinv4 s4 v6
  step as ⟨e_v8, he_v8⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s5 e_v8 (by rw [he_v8]; rfl) h_v4 h_v7 hinv5 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v8, s6, hinv6, h_v8⟩ growing hG carrying h_a0 h_v2 dropping h_v4 h_v7 he_v8 hinv5 e_v8 s5 v4 v7
  store_step with Store.literal_boolean_spec s6 true hinv6 h64 as ⟨v9, s7, hinv7, h_v9⟩ growing hG carrying h_a0 h_v2 h_v8 dropping hinv6 s6
  store_step with ih.eo__24re_5fflatten s7 v9 v2 _ _ hinv7 h64 (hG.rem hrem) h_v9 h_v2 as ⟨v10, s8, hinv8, h_v10⟩ growing hG carrying h_a0 h_v2 h_v8 dropping h_v9 hinv7 s7 v9
  store_step with CtorSpec.eo_str_2eto_5fre.constant s8 hinv8 h64 as ⟨v11, s9, hinv9, h_v11⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 dropping hinv8 s8
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s9 _ _ rfl hinv9 h64 as ⟨v12, s10, hinv10, h_v12⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 h_v11 dropping hinv9 s9
  store_step with Store.apply_rep s10 v11 v12 _ _ hinv10 h64 h_v11 h_v12 (by ns_tac) (by ns_tac) as ⟨v13, s11, hinv11, h_v13⟩ growing hG carrying h_a0 h_v2 h_v8 h_v10 dropping h_v11 h_v12 hinv10 s10 v11 v12
  store_step with ih.eo__24re_5frev_5fmap_5frev s11 v10 v13 _ _ hinv11 h64 (hG.rem hrem) h_v10 h_v13 as ⟨v14, s12, hinv12, h_v14⟩ growing hG carrying h_a0 h_v2 h_v8 dropping h_v10 h_v13 hinv11 s11 v10 v13
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v15, s13, hinv13, h_v15⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 dropping hinv12 s12
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s13 hinv13 h64 as ⟨v16, s14, hinv14, h_v16⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping hinv13 s13
  step as ⟨e_v17, he_v17⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s14 e_v17 (by rw [he_v17]; rfl) h_v16 h_a0 hinv14 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v17, s15, hinv15, h_v17⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping h_v16 he_v17 hinv14 e_v17 s14 v16
  store_step with ih.eo__24str_5fflatten s15 v17 _ hinv15 h64 (hG.rem hrem) h_v17 as ⟨v18, s16, hinv16, h_v18⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 h_v15 dropping h_v17 hinv15 s15 v17
  step as ⟨e_v19, he_v19⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s16 e_v19 (by rw [he_v19]; rfl) h_v15 h_v18 hinv16 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v19, s17, hinv17, h_v19⟩ growing hG carrying h_a0 h_v2 h_v8 h_v14 dropping h_v15 h_v18 he_v19 hinv16 e_v19 s16 v15 v18
  store_step with ih.eo__24str_5fre_5fconsume_5frec s17 v8 v14 v19 _ _ _ hinv17 h64 (hG.rem hrem) h_v8 h_v14 h_v19 as ⟨v20, s18, hinv18, h_v20⟩ growing hG carrying h_a0 h_v2 dropping h_v14 h_v19 h_v8 hinv17 s17 v14 v19 v8
  store_step with Store.literal_boolean_spec s18 false hinv18 h64 as ⟨v21, s19, hinv19, h_v21⟩ growing hG carrying h_a0 h_v2 h_v20 dropping hinv18 s18
  step as ⟨e_v22, he_v22⟩
  store_step with Store.builtin_spec_eq s19 e_v22 (by rw [he_v22]; rfl) h_v20 h_v21 hinv19 h64 as ⟨v22, s20, hinv20, h_v22⟩ growing hG carrying h_a0 h_v2 dropping h_v20 h_v21 he_v22 hinv19 e_v22 s19 v20 v21
  have h_ite_v517 := case_0_eo__24str_5fre_5fconsume_ite_v517 n ih s20 v22 a0 v2 hinv20 h64 (hG.rem hrem) h_v22 h_a0 h_v2 hn_a0 hn_v2
  store_step with h_ite_v517 as ⟨v517, s21, hinv21, h_v517⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v517 h_v22 hinv20 s20 v22
  store_step with Store.literal_boolean_spec s21 false hinv21 h64 as ⟨v518, s22, hinv22, h_v518⟩ growing hG carrying h_a0 h_v2 h_v517 dropping hinv21 s21
  step as ⟨e_v519, he_v519⟩
  store_step with Store.builtin_spec_eq s22 e_v519 (by rw [he_v519]; rfl) h_v517 h_v518 hinv22 h64 as ⟨v519, s23, hinv23, h_v519⟩ growing hG carrying h_a0 h_v2 dropping h_v517 h_v518 he_v519 hinv22 e_v519 s22 v517 v518
  have h_ite_v1560 := (show if_131_eo__24str_5fre_5fconsume s23 v519 a0 v2 ⦃ r s' => s'.Inv ∧ s23.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
    unfold if_131_eo__24str_5fre_5fconsume
    have hrem := (hG.rem hrem)
    have hG := Store.Grows.refl s23
    rcases Store.boolean_value_term h_v519 with ⟨hx_520, hbv_520⟩ | ⟨hx_520, hbv_520⟩ | ⟨hx_520, hbv_520⟩
    · ite_branch hbv_520
      store_step with Store.literal_boolean_spec s23 false hinv23 h64 as ⟨v520, s24, hinv24, h_v520⟩ growing hG carrying h_a0 h_v2 dropping h_v519 v519
      ite_done hinv24 hG with (eo_ite_true_rep _ hx_520 h_v520)
    · ite_branch hbv_520
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s23 hinv23 h64 as ⟨v521, s24, hinv24, h_v521⟩ growing hG carrying h_a0 h_v2 dropping h_v519 v519
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s24 hinv24 h64 as ⟨v522, s25, hinv25, h_v522⟩ growing hG carrying h_a0 h_v2 h_v521 dropping
      step as ⟨e_v523, he_v523⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s25 e_v523 (by rw [he_v523]; rfl) h_v522 h_a0 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v523, s26, hinv26, h_v523⟩ growing hG carrying h_a0 h_v2 h_v521 dropping h_v522 he_v523 hinv25 e_v523 s25 v522
      store_step with ih.eo__24str_5fflatten s26 v523 _ hinv26 h64 (hG.rem hrem) h_v523 as ⟨v524, s27, hinv27, h_v524⟩ growing hG carrying h_a0 h_v2 h_v521 dropping h_v523 hinv26 s26 v523
      step as ⟨e_v525, he_v525⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s27 e_v525 (by rw [he_v525]; rfl) h_v521 h_v524 hinv27 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v525, s28, hinv28, h_v525⟩ growing hG carrying h_a0 h_v2 dropping h_v521 h_v524 he_v525 hinv27 e_v525 s27 v521 v524
      store_step with Store.literal_boolean_spec s28 true hinv28 h64 as ⟨v526, s29, hinv29, h_v526⟩ growing hG carrying h_a0 h_v2 h_v525 dropping hinv28 s28
      store_step with ih.eo__24re_5fflatten s29 v526 v2 _ _ hinv29 h64 (hG.rem hrem) h_v526 h_v2 as ⟨v527, s30, hinv30, h_v527⟩ growing hG carrying h_a0 h_v2 h_v525 dropping h_v526 hinv29 s29 v526
      store_step with CtorSpec.eo_str_2eto_5fre.constant s30 hinv30 h64 as ⟨v528, s31, hinv31, h_v528⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 dropping hinv30 s30
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s31 _ _ rfl hinv31 h64 as ⟨v529, s32, hinv32, h_v529⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 h_v528 dropping hinv31 s31
      store_step with Store.apply_rep s32 v528 v529 _ _ hinv32 h64 h_v528 h_v529 (by ns_tac) (by ns_tac) as ⟨v530, s33, hinv33, h_v530⟩ growing hG carrying h_a0 h_v2 h_v525 h_v527 dropping h_v528 h_v529 hinv32 s32 v528 v529
      store_step with ih.eo__24re_5frev_5fmap_5frev s33 v527 v530 _ _ hinv33 h64 (hG.rem hrem) h_v527 h_v530 as ⟨v531, s34, hinv34, h_v531⟩ growing hG carrying h_a0 h_v2 h_v525 dropping h_v527 h_v530 hinv33 s33 v527 v530
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s34 hinv34 h64 as ⟨v532, s35, hinv35, h_v532⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 dropping hinv34 s34
      store_step with CtorSpec.eo_str_2e_2b_2b.constant s35 hinv35 h64 as ⟨v533, s36, hinv36, h_v533⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping hinv35 s35
      step as ⟨e_v534, he_v534⟩
      store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s36 e_v534 (by rw [he_v534]; rfl) h_v533 h_a0 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v534, s37, hinv37, h_v534⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping h_v533 he_v534 hinv36 e_v534 s36 v533
      store_step with ih.eo__24str_5fflatten s37 v534 _ hinv37 h64 (hG.rem hrem) h_v534 as ⟨v535, s38, hinv38, h_v535⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 h_v532 dropping h_v534 hinv37 s37 v534
      step as ⟨e_v536, he_v536⟩
      store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s38 e_v536 (by rw [he_v536]; rfl) h_v532 h_v535 hinv38 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v536, s39, hinv39, h_v536⟩ growing hG carrying h_a0 h_v2 h_v525 h_v531 dropping h_v532 h_v535 he_v536 hinv38 e_v536 s38 v532 v535
      store_step with ih.eo__24str_5fre_5fconsume_5frec s39 v525 v531 v536 _ _ _ hinv39 h64 (hG.rem hrem) h_v525 h_v531 h_v536 as ⟨v537, s40, hinv40, h_v537⟩ growing hG carrying h_a0 h_v2 dropping h_v525 h_v531 h_v536 hinv39 s39 v525 v531 v536
      store_step with Store.literal_boolean_spec s40 false hinv40 h64 as ⟨v538, s41, hinv41, h_v538⟩ growing hG carrying h_a0 h_v2 h_v537 dropping hinv40 s40
      step as ⟨e_v539, he_v539⟩
      store_step with Store.builtin_spec_eq s41 e_v539 (by rw [he_v539]; rfl) h_v537 h_v538 hinv41 h64 as ⟨v539, s42, hinv42, h_v539⟩ growing hG carrying h_a0 h_v2 dropping h_v537 h_v538 he_v539 hinv41 e_v539 s41 v537 v538
      have h_ite_v1034 := case_0_eo__24str_5fre_5fconsume_ite_v1034 n ih s42 v539 a0 v2 hinv42 h64 (hG.rem hrem) h_v539 h_a0 h_v2 hn_a0 hn_v2
      store_step with h_ite_v1034 as ⟨v1034, s43, hinv43, h_v1034⟩ growing hG carrying h_a0 h_v2 dropping h_ite_v1034 h_v539 hinv42 s42 v539
      store_step with ih.eo__24str_5fmembership_5fre s43 v1034 _ hinv43 h64 (hG.rem hrem) h_v1034 as ⟨v1035, s44, hinv44, h_v1035⟩ growing hG carrying h_a0 h_v2 dropping h_v1034 hinv43 s43 v1034
      store_step with CtorSpec.eo_str_2eto_5fre.constant s44 hinv44 h64 as ⟨v1036, s45, hinv45, h_v1036⟩ growing hG carrying h_a0 h_v2 h_v1035 dropping hinv44 s44
      try simp only [eostring.EoString.from_code_points, Std.bind_ok]
      store_step with Store.literal_str_vec_spec s45 _ _ rfl hinv45 h64 as ⟨v1037, s46, hinv46, h_v1037⟩ growing hG carrying h_a0 h_v2 h_v1035 h_v1036 dropping hinv45 s45
      store_step with Store.apply_rep s46 v1036 v1037 _ _ hinv46 h64 h_v1036 h_v1037 (by ns_tac) (by ns_tac) as ⟨v1038, s47, hinv47, h_v1038⟩ growing hG carrying h_a0 h_v2 h_v1035 dropping h_v1036 h_v1037 hinv46 s46 v1036 v1037
      have h_req_v1559 := (show requires_128_eo__24str_5fre_5fconsume s47 v1035 v1038 a0 v2 ⦃ r s' => s'.Inv ∧ s47.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_requires _ _ _) | core.result.Result.Err _ => True ⦄div from by
        unfold requires_128_eo__24str_5fre_5fconsume
        have hrem := (hG.rem hrem)
        have hG := Store.Grows.refl s47
        req_same v1035 v1038 with h_v1035 h_v1038 using hinv47 hG
        req_stuck h_v1035 as hq_v1035 using hinv47 hG
        store_step with CtorSpec.eo_str_2ein_5fre.constant s47 hinv47 h64 as ⟨v1039, s48, hinv48, h_v1039⟩ growing hG carrying h_a0 h_v2 dropping h_v1035 h_v1038 hinv47 s47 v1035 v1038
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s48 hinv48 h64 as ⟨v1040, s49, hinv49, h_v1040⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping hinv48 s48
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v1041, s50, hinv50, h_v1041⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping hinv49 s49
        step as ⟨e_v1042, he_v1042⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s50 e_v1042 (by rw [he_v1042]; rfl) h_v1041 h_a0 hinv50 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1042, s51, hinv51, h_v1042⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping h_v1041 he_v1042 hinv50 e_v1042 s50 v1041
        store_step with ih.eo__24str_5fflatten s51 v1042 _ hinv51 h64 (hG.rem hrem) h_v1042 as ⟨v1043, s52, hinv52, h_v1043⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1040 dropping h_v1042 hinv51 s51 v1042
        step as ⟨e_v1044, he_v1044⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s52 e_v1044 (by rw [he_v1044]; rfl) h_v1040 h_v1043 hinv52 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1044, s53, hinv53, h_v1044⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1040 h_v1043 he_v1044 hinv52 e_v1044 s52 v1040 v1043
        store_step with Store.literal_boolean_spec s53 true hinv53 h64 as ⟨v1045, s54, hinv54, h_v1045⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping hinv53 s53
        store_step with ih.eo__24re_5fflatten s54 v1045 v2 _ _ hinv54 h64 (hG.rem hrem) h_v1045 h_v2 as ⟨v1046, s55, hinv55, h_v1046⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping h_v1045 hinv54 s54 v1045
        store_step with CtorSpec.eo_str_2eto_5fre.constant s55 hinv55 h64 as ⟨v1047, s56, hinv56, h_v1047⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 dropping hinv55 s55
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s56 _ _ rfl hinv56 h64 as ⟨v1048, s57, hinv57, h_v1048⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 h_v1047 dropping hinv56 s56
        store_step with Store.apply_rep s57 v1047 v1048 _ _ hinv57 h64 h_v1047 h_v1048 (by ns_tac) (by ns_tac) as ⟨v1049, s58, hinv58, h_v1049⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1046 dropping h_v1047 h_v1048 hinv57 s57 v1047 v1048
        store_step with ih.eo__24re_5frev_5fmap_5frev s58 v1046 v1049 _ _ hinv58 h64 (hG.rem hrem) h_v1046 h_v1049 as ⟨v1050, s59, hinv59, h_v1050⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 dropping h_v1046 h_v1049 hinv58 s58 v1046 v1049
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s59 hinv59 h64 as ⟨v1051, s60, hinv60, h_v1051⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 dropping hinv59 s59
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v1052, s61, hinv61, h_v1052⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping hinv60 s60
        step as ⟨e_v1053, he_v1053⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s61 e_v1053 (by rw [he_v1053]; rfl) h_v1052 h_a0 hinv61 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v1053, s62, hinv62, h_v1053⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping h_v1052 he_v1053 hinv61 e_v1053 s61 v1052
        store_step with ih.eo__24str_5fflatten s62 v1053 _ hinv62 h64 (hG.rem hrem) h_v1053 as ⟨v1054, s63, hinv63, h_v1054⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 h_v1051 dropping h_v1053 hinv62 s62 v1053
        step as ⟨e_v1055, he_v1055⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s63 e_v1055 (by rw [he_v1055]; rfl) h_v1051 h_v1054 hinv63 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v1055, s64, hinv64, h_v1055⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1044 h_v1050 dropping h_v1051 h_v1054 he_v1055 hinv63 e_v1055 s63 v1051 v1054
        store_step with ih.eo__24str_5fre_5fconsume_5frec s64 v1044 v1050 v1055 _ _ _ hinv64 h64 (hG.rem hrem) h_v1044 h_v1050 h_v1055 as ⟨v1056, s65, hinv65, h_v1056⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1044 h_v1050 h_v1055 hinv64 s64 v1044 v1050 v1055
        store_step with Store.literal_boolean_spec s65 false hinv65 h64 as ⟨v1057, s66, hinv66, h_v1057⟩ growing hG carrying h_a0 h_v2 h_v1039 h_v1056 dropping hinv65 s65
        step as ⟨e_v1058, he_v1058⟩
        store_step with Store.builtin_spec_eq s66 e_v1058 (by rw [he_v1058]; rfl) h_v1056 h_v1057 hinv66 h64 as ⟨v1058, s67, hinv67, h_v1058⟩ growing hG carrying h_a0 h_v2 h_v1039 dropping h_v1056 h_v1057 he_v1058 hinv66 e_v1058 s66 v1056 v1057
        have h_ite_v1553 := case_0_eo__24str_5fre_5fconsume_ite_v1553 n ih s67 v1058 a0 v2 hinv67 h64 (hG.rem hrem) h_v1058 h_a0 h_v2 hn_a0 hn_v2
        store_step with h_ite_v1553 as ⟨v1553, s68, hinv68, h_v1553⟩ growing hG carrying h_v2 h_v1039 dropping h_a0 h_ite_v1553 h_v1058 hinv67 s67 v1058
        store_step with ih.eo__24str_5fmembership_5fstr s68 v1553 _ hinv68 h64 (hG.rem hrem) h_v1553 as ⟨v1554, s69, hinv69, h_v1554⟩ growing hG carrying h_v2 h_v1039 dropping h_v1553 hinv68 s68 v1553
        store_step with Store.apply_mk_rep s69 v1039 v1554 _ _ hinv69 h64 h_v1039 h_v1554 as ⟨v1555, s70, hinv70, h_v1555⟩ growing hG carrying h_v2 dropping h_v1039 h_v1554 hinv69 s69 v1039 v1554
        store_step with CtorSpec.eo_re_2e_2a.constant s70 hinv70 h64 as ⟨v1556, s71, hinv71, h_v1556⟩ growing hG carrying h_v2 h_v1555 dropping hinv70 s70
        store_step with Store.apply_rep s71 v1556 v2 _ _ hinv71 h64 h_v1556 h_v2 (by ns_tac) (by ns_tac) as ⟨v1557, s72, hinv72, h_v1557⟩ growing hG carrying h_v1555 dropping h_v1556 h_v2 hinv71 s71 v1556 v2
        store_step with Store.apply_mk_rep s72 v1555 v1557 _ _ hinv72 h64 h_v1555 h_v1557 as ⟨v1558, s73, hinv73, h_v1558⟩ growing hG carrying dropping h_v1555 h_v1557 hinv72 s72 v1555 v1557
        req_done hinv73 hG with h_v1558 using hq_v1035)
      store_step with h_req_v1559 as ⟨v1559, s74, hinv74, h_v1559⟩ growing hG carrying dropping h_a0 h_req_v1559 h_v1035 h_v1038 h_v2 hinv47 s47 v1035 v1038 v2
      ite_done hinv74 hG with (eo_ite_false_rep _ hx_520 h_v1559)
    · ite_branch hbv_520
      ite_stuck hinv23 hG with hx_520)
  store_step with h_ite_v1560 as ⟨v1560, s24, hinv24, h_v1560⟩ growing hG carrying dropping h_a0 h_ite_v1560 h_v2 h_v519 hinv23 s23 v2 v519
  case_done hinv24 hG with h_v1560 in EoCases.__str_re_consume.case_0 using hn_a0 hn_a1 hn_v1 hn_v2

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v121 (n : Nat) (ih : Specs n) (s73 : Store) (v96 a1 a0 : Term) {x_v96 x_a1 x_a0 : Eo.Term}
    (hinv73 : s73.Inv) (h64 : Platform64) (hrem : s73.remaining ≤ n) (h_v96 : Represents.rep s73 v96 x_v96) (h_a1 : Represents.rep s73 a1 x_a1) (h_a0 : Represents.rep s73 a0 x_a0) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_137_eo__24str_5fre_5fconsume s73 v96 a1 a0 ⦃ r s' => s'.Inv ∧ s73.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v96 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_137_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s73
  rcases Store.boolean_value_term h_v96 with ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩ | ⟨hx_97, hbv_97⟩
  · ite_branch hbv_97
    store_step with Store.literal_boolean_spec s73 true hinv73 h64 as ⟨v97, s74, hinv74, h_v97⟩ growing hG carrying h_a0 h_a1 dropping h_v96
    store_step with ih.eo__24re_5fflatten s74 v97 a1 _ _ hinv74 h64 (hG.rem hrem) h_v97 h_a1 as ⟨v98, s75, hinv75, h_v98⟩ growing hG carrying h_a0 h_a1 dropping h_v97 v97
    store_step with CtorSpec.eo_str_2eto_5fre.constant s75 hinv75 h64 as ⟨v99, s76, hinv76, h_v99⟩ growing hG carrying h_a0 h_a1 h_v98 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v100, s77, hinv77, h_v100⟩ growing hG carrying h_a0 h_a1 h_v98 h_v99 dropping
    store_step with Store.apply_rep s77 v99 v100 _ _ hinv77 h64 h_v99 h_v100 (by ns_tac) (by ns_tac) as ⟨v101, s78, hinv78, h_v101⟩ growing hG carrying h_a0 h_a1 h_v98 dropping h_v100 h_v99 v100 v99
    store_step with ih.eo__24re_5frev_5fmap_5frev s78 v98 v101 _ _ hinv78 h64 (hG.rem hrem) h_v98 h_v101 as ⟨v102, s79, hinv79, h_v102⟩ growing hG carrying h_a0 h_a1 dropping h_v101 h_v98 v101 v98
    ite_done hinv79 hG with (eo_ite_true_rep _ hx_97 h_v102)
  · ite_branch hbv_97
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s73 hinv73 h64 as ⟨v103, s74, hinv74, h_v103⟩ growing hG carrying h_a0 h_a1 dropping h_v96
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s74 hinv74 h64 as ⟨v104, s75, hinv75, h_v104⟩ growing hG carrying h_a0 h_a1 h_v103 dropping hinv74 s74
    step as ⟨e_v105, he_v105⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s75 e_v105 (by rw [he_v105]; rfl) h_v104 h_a0 hinv75 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v105, s76, hinv76, h_v105⟩ growing hG carrying h_a0 h_a1 h_v103 dropping h_v104 he_v105 hinv75 e_v105 s75 v104
    store_step with ih.eo__24str_5fflatten s76 v105 _ hinv76 h64 (hG.rem hrem) h_v105 as ⟨v106, s77, hinv77, h_v106⟩ growing hG carrying h_a0 h_a1 h_v103 dropping h_v105 hinv76 s76 v105
    step as ⟨e_v107, he_v107⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s77 e_v107 (by rw [he_v107]; rfl) h_v103 h_v106 hinv77 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v107, s78, hinv78, h_v107⟩ growing hG carrying h_a0 h_a1 dropping h_v103 h_v106 he_v107 hinv77 e_v107 s77 v103 v106
    store_step with Store.literal_boolean_spec s78 true hinv78 h64 as ⟨v108, s79, hinv79, h_v108⟩ growing hG carrying h_a0 h_a1 h_v107 dropping hinv78 s78
    store_step with ih.eo__24re_5fflatten s79 v108 a1 _ _ hinv79 h64 (hG.rem hrem) h_v108 h_a1 as ⟨v109, s80, hinv80, h_v109⟩ growing hG carrying h_a0 h_v107 dropping h_a1 h_v108 hinv79 s79 v108
    store_step with CtorSpec.eo_str_2eto_5fre.constant s80 hinv80 h64 as ⟨v110, s81, hinv81, h_v110⟩ growing hG carrying h_a0 h_v107 h_v109 dropping hinv80 s80
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s81 _ _ rfl hinv81 h64 as ⟨v111, s82, hinv82, h_v111⟩ growing hG carrying h_a0 h_v107 h_v109 h_v110 dropping hinv81 s81
    store_step with Store.apply_rep s82 v110 v111 _ _ hinv82 h64 h_v110 h_v111 (by ns_tac) (by ns_tac) as ⟨v112, s83, hinv83, h_v112⟩ growing hG carrying h_a0 h_v107 h_v109 dropping h_v110 h_v111 hinv82 s82 v110 v111
    store_step with ih.eo__24re_5frev_5fmap_5frev s83 v109 v112 _ _ hinv83 h64 (hG.rem hrem) h_v109 h_v112 as ⟨v113, s84, hinv84, h_v113⟩ growing hG carrying h_a0 h_v107 dropping h_v109 h_v112 hinv83 s83 v109 v112
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s84 hinv84 h64 as ⟨v114, s85, hinv85, h_v114⟩ growing hG carrying h_a0 h_v107 h_v113 dropping hinv84 s84
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s85 hinv85 h64 as ⟨v115, s86, hinv86, h_v115⟩ growing hG carrying h_a0 h_v107 h_v113 h_v114 dropping hinv85 s85
    step as ⟨e_v116, he_v116⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s86 e_v116 (by rw [he_v116]; rfl) h_v115 h_a0 hinv86 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v116, s87, hinv87, h_v116⟩ growing hG carrying h_v107 h_v113 h_v114 dropping h_a0 h_v115 he_v116 hinv86 e_v116 s86 v115
    store_step with ih.eo__24str_5fflatten s87 v116 _ hinv87 h64 (hG.rem hrem) h_v116 as ⟨v117, s88, hinv88, h_v117⟩ growing hG carrying h_v107 h_v113 h_v114 dropping h_v116 hinv87 s87 v116
    step as ⟨e_v118, he_v118⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s88 e_v118 (by rw [he_v118]; rfl) h_v114 h_v117 hinv88 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v118, s89, hinv89, h_v118⟩ growing hG carrying h_v107 h_v113 dropping h_v114 h_v117 he_v118 hinv88 e_v118 s88 v114 v117
    store_step with ih.eo__24str_5fre_5fconsume_5frec s89 v107 v113 v118 _ _ _ hinv89 h64 (hG.rem hrem) h_v107 h_v113 h_v118 as ⟨v119, s90, hinv90, h_v119⟩ growing hG carrying dropping h_v107 h_v113 h_v118 hinv89 s89 v107 v113 v118
    store_step with ih.eo__24str_5fmembership_5fre s90 v119 _ hinv90 h64 (hG.rem hrem) h_v119 as ⟨v120, s91, hinv91, h_v120⟩ growing hG carrying dropping h_v119 hinv90 s90 v119
    ite_done hinv91 hG with (eo_ite_false_rep _ hx_97 h_v120)
  · ite_branch hbv_97
    ite_stuck hinv73 hG with hx_97

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v233 (n : Nat) (ih : Specs n) (s138 : Store) (v209 a0 a1 : Term) {x_v209 x_a0 x_a1 : Eo.Term}
    (hinv138 : s138.Inv) (h64 : Platform64) (hrem : s138.remaining ≤ n) (h_v209 : Represents.rep s138 v209 x_v209) (h_a0 : Represents.rep s138 a0 x_a0) (h_a1 : Represents.rep s138 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_141_eo__24str_5fre_5fconsume s138 v209 a0 a1 ⦃ r s' => s'.Inv ∧ s138.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v209 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_141_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s138
  rcases Store.boolean_value_term h_v209 with ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩ | ⟨hx_210, hbv_210⟩
  · ite_branch hbv_210
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v210, s139, hinv139, h_v210⟩ growing hG carrying h_a0 h_a1 dropping h_v209
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v211, s140, hinv140, h_v211⟩ growing hG carrying h_a0 h_a1 h_v210 dropping
    step as ⟨e_v212, he_v212⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v212 (by rw [he_v212]; rfl) h_v211 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v212, s141, hinv141, h_v212⟩ growing hG carrying h_a0 h_a1 h_v210 dropping h_v211 he_v212 e_v212 v211
    store_step with ih.eo__24str_5fflatten s141 v212 _ hinv141 h64 (hG.rem hrem) h_v212 as ⟨v213, s142, hinv142, h_v213⟩ growing hG carrying h_a0 h_a1 h_v210 dropping h_v212 v212
    step as ⟨e_v214, he_v214⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v214 (by rw [he_v214]; rfl) h_v210 h_v213 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v214, s143, hinv143, h_v214⟩ growing hG carrying h_a0 h_a1 dropping h_v210 h_v213 he_v214 e_v214 v210 v213
    ite_done hinv143 hG with (eo_ite_true_rep _ hx_210 h_v214)
  · ite_branch hbv_210
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s138 hinv138 h64 as ⟨v215, s139, hinv139, h_v215⟩ growing hG carrying h_a0 h_a1 dropping h_v209
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s139 hinv139 h64 as ⟨v216, s140, hinv140, h_v216⟩ growing hG carrying h_a0 h_a1 h_v215 dropping hinv139 s139
    step as ⟨e_v217, he_v217⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s140 e_v217 (by rw [he_v217]; rfl) h_v216 h_a0 hinv140 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v217, s141, hinv141, h_v217⟩ growing hG carrying h_a0 h_a1 h_v215 dropping h_v216 he_v217 hinv140 e_v217 s140 v216
    store_step with ih.eo__24str_5fflatten s141 v217 _ hinv141 h64 (hG.rem hrem) h_v217 as ⟨v218, s142, hinv142, h_v218⟩ growing hG carrying h_a0 h_a1 h_v215 dropping h_v217 hinv141 s141 v217
    step as ⟨e_v219, he_v219⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s142 e_v219 (by rw [he_v219]; rfl) h_v215 h_v218 hinv142 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v219, s143, hinv143, h_v219⟩ growing hG carrying h_a0 h_a1 dropping h_v215 h_v218 he_v219 hinv142 e_v219 s142 v215 v218
    store_step with Store.literal_boolean_spec s143 true hinv143 h64 as ⟨v220, s144, hinv144, h_v220⟩ growing hG carrying h_a0 h_a1 h_v219 dropping hinv143 s143
    store_step with ih.eo__24re_5fflatten s144 v220 a1 _ _ hinv144 h64 (hG.rem hrem) h_v220 h_a1 as ⟨v221, s145, hinv145, h_v221⟩ growing hG carrying h_a0 h_v219 dropping h_a1 h_v220 hinv144 s144 v220
    store_step with CtorSpec.eo_str_2eto_5fre.constant s145 hinv145 h64 as ⟨v222, s146, hinv146, h_v222⟩ growing hG carrying h_a0 h_v219 h_v221 dropping hinv145 s145
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s146 _ _ rfl hinv146 h64 as ⟨v223, s147, hinv147, h_v223⟩ growing hG carrying h_a0 h_v219 h_v221 h_v222 dropping hinv146 s146
    store_step with Store.apply_rep s147 v222 v223 _ _ hinv147 h64 h_v222 h_v223 (by ns_tac) (by ns_tac) as ⟨v224, s148, hinv148, h_v224⟩ growing hG carrying h_a0 h_v219 h_v221 dropping h_v222 h_v223 hinv147 s147 v222 v223
    store_step with ih.eo__24re_5frev_5fmap_5frev s148 v221 v224 _ _ hinv148 h64 (hG.rem hrem) h_v221 h_v224 as ⟨v225, s149, hinv149, h_v225⟩ growing hG carrying h_a0 h_v219 dropping h_v221 h_v224 hinv148 s148 v221 v224
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s149 hinv149 h64 as ⟨v226, s150, hinv150, h_v226⟩ growing hG carrying h_a0 h_v219 h_v225 dropping hinv149 s149
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s150 hinv150 h64 as ⟨v227, s151, hinv151, h_v227⟩ growing hG carrying h_a0 h_v219 h_v225 h_v226 dropping hinv150 s150
    step as ⟨e_v228, he_v228⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s151 e_v228 (by rw [he_v228]; rfl) h_v227 h_a0 hinv151 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v228, s152, hinv152, h_v228⟩ growing hG carrying h_v219 h_v225 h_v226 dropping h_a0 h_v227 he_v228 hinv151 e_v228 s151 v227
    store_step with ih.eo__24str_5fflatten s152 v228 _ hinv152 h64 (hG.rem hrem) h_v228 as ⟨v229, s153, hinv153, h_v229⟩ growing hG carrying h_v219 h_v225 h_v226 dropping h_v228 hinv152 s152 v228
    step as ⟨e_v230, he_v230⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s153 e_v230 (by rw [he_v230]; rfl) h_v226 h_v229 hinv153 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v230, s154, hinv154, h_v230⟩ growing hG carrying h_v219 h_v225 dropping h_v226 h_v229 he_v230 hinv153 e_v230 s153 v226 v229
    store_step with ih.eo__24str_5fre_5fconsume_5frec s154 v219 v225 v230 _ _ _ hinv154 h64 (hG.rem hrem) h_v219 h_v225 h_v230 as ⟨v231, s155, hinv155, h_v231⟩ growing hG carrying dropping h_v219 h_v225 h_v230 hinv154 s154 v219 v225 v230
    store_step with ih.eo__24str_5fmembership_5fstr s155 v231 _ hinv155 h64 (hG.rem hrem) h_v231 as ⟨v232, s156, hinv156, h_v232⟩ growing hG carrying dropping h_v231 hinv155 s155 v231
    ite_done hinv156 hG with (eo_ite_false_rep _ hx_210 h_v232)
  · ite_branch hbv_210
    ite_stuck hinv138 hG with hx_210

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v285 (n : Nat) (ih : Specs n) (s166 : Store) (v260 a1 a0 : Term) {x_v260 x_a1 x_a0 : Eo.Term}
    (hinv166 : s166.Inv) (h64 : Platform64) (hrem : s166.remaining ≤ n) (h_v260 : Represents.rep s166 v260 x_v260) (h_a1 : Represents.rep s166 a1 x_a1) (h_a0 : Represents.rep s166 a0 x_a0) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_143_eo__24str_5fre_5fconsume s166 v260 a1 a0 ⦃ r s' => s'.Inv ∧ s166.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v260 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_143_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s166
  rcases Store.boolean_value_term h_v260 with ⟨hx_261, hbv_261⟩ | ⟨hx_261, hbv_261⟩ | ⟨hx_261, hbv_261⟩
  · ite_branch hbv_261
    store_step with Store.literal_boolean_spec s166 true hinv166 h64 as ⟨v261, s167, hinv167, h_v261⟩ growing hG carrying h_a0 h_a1 dropping h_v260
    store_step with ih.eo__24re_5fflatten s167 v261 a1 _ _ hinv167 h64 (hG.rem hrem) h_v261 h_a1 as ⟨v262, s168, hinv168, h_v262⟩ growing hG carrying h_a0 h_a1 dropping h_v261 v261
    store_step with CtorSpec.eo_str_2eto_5fre.constant s168 hinv168 h64 as ⟨v263, s169, hinv169, h_v263⟩ growing hG carrying h_a0 h_a1 h_v262 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v264, s170, hinv170, h_v264⟩ growing hG carrying h_a0 h_a1 h_v262 h_v263 dropping
    store_step with Store.apply_rep s170 v263 v264 _ _ hinv170 h64 h_v263 h_v264 (by ns_tac) (by ns_tac) as ⟨v265, s171, hinv171, h_v265⟩ growing hG carrying h_a0 h_a1 h_v262 dropping h_v263 h_v264 v263 v264
    store_step with ih.eo__24re_5frev_5fmap_5frev s171 v262 v265 _ _ hinv171 h64 (hG.rem hrem) h_v262 h_v265 as ⟨v266, s172, hinv172, h_v266⟩ growing hG carrying h_a0 h_a1 dropping h_v262 h_v265 v262 v265
    ite_done hinv172 hG with (eo_ite_true_rep _ hx_261 h_v266)
  · ite_branch hbv_261
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s166 hinv166 h64 as ⟨v267, s167, hinv167, h_v267⟩ growing hG carrying h_a0 h_a1 dropping h_v260
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s167 hinv167 h64 as ⟨v268, s168, hinv168, h_v268⟩ growing hG carrying h_a0 h_a1 h_v267 dropping hinv167 s167
    step as ⟨e_v269, he_v269⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s168 e_v269 (by rw [he_v269]; rfl) h_v268 h_a0 hinv168 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v269, s169, hinv169, h_v269⟩ growing hG carrying h_a0 h_a1 h_v267 dropping h_v268 he_v269 hinv168 e_v269 s168 v268
    store_step with ih.eo__24str_5fflatten s169 v269 _ hinv169 h64 (hG.rem hrem) h_v269 as ⟨v270, s170, hinv170, h_v270⟩ growing hG carrying h_a0 h_a1 h_v267 dropping h_v269 hinv169 s169 v269
    step as ⟨e_v271, he_v271⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s170 e_v271 (by rw [he_v271]; rfl) h_v267 h_v270 hinv170 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v271, s171, hinv171, h_v271⟩ growing hG carrying h_a0 h_a1 dropping h_v267 h_v270 he_v271 hinv170 e_v271 s170 v267 v270
    store_step with Store.literal_boolean_spec s171 true hinv171 h64 as ⟨v272, s172, hinv172, h_v272⟩ growing hG carrying h_a0 h_a1 h_v271 dropping hinv171 s171
    store_step with ih.eo__24re_5fflatten s172 v272 a1 _ _ hinv172 h64 (hG.rem hrem) h_v272 h_a1 as ⟨v273, s173, hinv173, h_v273⟩ growing hG carrying h_a0 h_v271 dropping h_a1 h_v272 hinv172 s172 v272
    store_step with CtorSpec.eo_str_2eto_5fre.constant s173 hinv173 h64 as ⟨v274, s174, hinv174, h_v274⟩ growing hG carrying h_a0 h_v271 h_v273 dropping hinv173 s173
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s174 _ _ rfl hinv174 h64 as ⟨v275, s175, hinv175, h_v275⟩ growing hG carrying h_a0 h_v271 h_v273 h_v274 dropping hinv174 s174
    store_step with Store.apply_rep s175 v274 v275 _ _ hinv175 h64 h_v274 h_v275 (by ns_tac) (by ns_tac) as ⟨v276, s176, hinv176, h_v276⟩ growing hG carrying h_a0 h_v271 h_v273 dropping h_v274 h_v275 hinv175 s175 v274 v275
    store_step with ih.eo__24re_5frev_5fmap_5frev s176 v273 v276 _ _ hinv176 h64 (hG.rem hrem) h_v273 h_v276 as ⟨v277, s177, hinv177, h_v277⟩ growing hG carrying h_a0 h_v271 dropping h_v273 h_v276 hinv176 s176 v273 v276
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s177 hinv177 h64 as ⟨v278, s178, hinv178, h_v278⟩ growing hG carrying h_a0 h_v271 h_v277 dropping hinv177 s177
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s178 hinv178 h64 as ⟨v279, s179, hinv179, h_v279⟩ growing hG carrying h_a0 h_v271 h_v277 h_v278 dropping hinv178 s178
    step as ⟨e_v280, he_v280⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s179 e_v280 (by rw [he_v280]; rfl) h_v279 h_a0 hinv179 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v280, s180, hinv180, h_v280⟩ growing hG carrying h_v271 h_v277 h_v278 dropping h_a0 h_v279 he_v280 hinv179 e_v280 s179 v279
    store_step with ih.eo__24str_5fflatten s180 v280 _ hinv180 h64 (hG.rem hrem) h_v280 as ⟨v281, s181, hinv181, h_v281⟩ growing hG carrying h_v271 h_v277 h_v278 dropping h_v280 hinv180 s180 v280
    step as ⟨e_v282, he_v282⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s181 e_v282 (by rw [he_v282]; rfl) h_v278 h_v281 hinv181 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v282, s182, hinv182, h_v282⟩ growing hG carrying h_v271 h_v277 dropping h_v278 h_v281 he_v282 hinv181 e_v282 s181 v278 v281
    store_step with ih.eo__24str_5fre_5fconsume_5frec s182 v271 v277 v282 _ _ _ hinv182 h64 (hG.rem hrem) h_v271 h_v277 h_v282 as ⟨v283, s183, hinv183, h_v283⟩ growing hG carrying dropping h_v271 h_v277 h_v282 hinv182 s182 v271 v277 v282
    store_step with ih.eo__24str_5fmembership_5fre s183 v283 _ hinv183 h64 (hG.rem hrem) h_v283 as ⟨v284, s184, hinv184, h_v284⟩ growing hG carrying dropping h_v283 hinv183 s183 v283
    ite_done hinv184 hG with (eo_ite_false_rep _ hx_261 h_v284)
  · ite_branch hbv_261
    ite_stuck hinv166 hG with hx_261

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v340 (n : Nat) (ih : Specs n) (s198 : Store) (v316 a0 a1 : Term) {x_v316 x_a0 x_a1 : Eo.Term}
    (hinv198 : s198.Inv) (h64 : Platform64) (hrem : s198.remaining ≤ n) (h_v316 : Represents.rep s198 v316 x_v316) (h_a0 : Represents.rep s198 a0 x_a0) (h_a1 : Represents.rep s198 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_145_eo__24str_5fre_5fconsume s198 v316 a0 a1 ⦃ r s' => s'.Inv ∧ s198.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v316 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_145_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s198
  rcases Store.boolean_value_term h_v316 with ⟨hx_317, hbv_317⟩ | ⟨hx_317, hbv_317⟩ | ⟨hx_317, hbv_317⟩
  · ite_branch hbv_317
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s198 hinv198 h64 as ⟨v317, s199, hinv199, h_v317⟩ growing hG carrying h_a0 h_a1 dropping h_v316
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s199 hinv199 h64 as ⟨v318, s200, hinv200, h_v318⟩ growing hG carrying h_a0 h_a1 h_v317 dropping
    step as ⟨e_v319, he_v319⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s200 e_v319 (by rw [he_v319]; rfl) h_v318 h_a0 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v319, s201, hinv201, h_v319⟩ growing hG carrying h_a0 h_a1 h_v317 dropping h_v318 he_v319 e_v319 v318
    store_step with ih.eo__24str_5fflatten s201 v319 _ hinv201 h64 (hG.rem hrem) h_v319 as ⟨v320, s202, hinv202, h_v320⟩ growing hG carrying h_a0 h_a1 h_v317 dropping h_v319 v319
    step as ⟨e_v321, he_v321⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s202 e_v321 (by rw [he_v321]; rfl) h_v317 h_v320 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v321, s203, hinv203, h_v321⟩ growing hG carrying h_a0 h_a1 dropping h_v317 h_v320 he_v321 e_v321 v317 v320
    ite_done hinv203 hG with (eo_ite_true_rep _ hx_317 h_v321)
  · ite_branch hbv_317
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s198 hinv198 h64 as ⟨v322, s199, hinv199, h_v322⟩ growing hG carrying h_a0 h_a1 dropping h_v316
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s199 hinv199 h64 as ⟨v323, s200, hinv200, h_v323⟩ growing hG carrying h_a0 h_a1 h_v322 dropping hinv199 s199
    step as ⟨e_v324, he_v324⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s200 e_v324 (by rw [he_v324]; rfl) h_v323 h_a0 hinv200 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v324, s201, hinv201, h_v324⟩ growing hG carrying h_a0 h_a1 h_v322 dropping h_v323 he_v324 hinv200 e_v324 s200 v323
    store_step with ih.eo__24str_5fflatten s201 v324 _ hinv201 h64 (hG.rem hrem) h_v324 as ⟨v325, s202, hinv202, h_v325⟩ growing hG carrying h_a0 h_a1 h_v322 dropping h_v324 hinv201 s201 v324
    step as ⟨e_v326, he_v326⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s202 e_v326 (by rw [he_v326]; rfl) h_v322 h_v325 hinv202 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v326, s203, hinv203, h_v326⟩ growing hG carrying h_a0 h_a1 dropping h_v322 h_v325 he_v326 hinv202 e_v326 s202 v322 v325
    store_step with Store.literal_boolean_spec s203 true hinv203 h64 as ⟨v327, s204, hinv204, h_v327⟩ growing hG carrying h_a0 h_a1 h_v326 dropping hinv203 s203
    store_step with ih.eo__24re_5fflatten s204 v327 a1 _ _ hinv204 h64 (hG.rem hrem) h_v327 h_a1 as ⟨v328, s205, hinv205, h_v328⟩ growing hG carrying h_a0 h_v326 dropping h_a1 h_v327 hinv204 s204 v327
    store_step with CtorSpec.eo_str_2eto_5fre.constant s205 hinv205 h64 as ⟨v329, s206, hinv206, h_v329⟩ growing hG carrying h_a0 h_v326 h_v328 dropping hinv205 s205
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s206 _ _ rfl hinv206 h64 as ⟨v330, s207, hinv207, h_v330⟩ growing hG carrying h_a0 h_v326 h_v328 h_v329 dropping hinv206 s206
    store_step with Store.apply_rep s207 v329 v330 _ _ hinv207 h64 h_v329 h_v330 (by ns_tac) (by ns_tac) as ⟨v331, s208, hinv208, h_v331⟩ growing hG carrying h_a0 h_v326 h_v328 dropping h_v329 h_v330 hinv207 s207 v329 v330
    store_step with ih.eo__24re_5frev_5fmap_5frev s208 v328 v331 _ _ hinv208 h64 (hG.rem hrem) h_v328 h_v331 as ⟨v332, s209, hinv209, h_v332⟩ growing hG carrying h_a0 h_v326 dropping h_v328 h_v331 hinv208 s208 v328 v331
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s209 hinv209 h64 as ⟨v333, s210, hinv210, h_v333⟩ growing hG carrying h_a0 h_v326 h_v332 dropping hinv209 s209
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s210 hinv210 h64 as ⟨v334, s211, hinv211, h_v334⟩ growing hG carrying h_a0 h_v326 h_v332 h_v333 dropping hinv210 s210
    step as ⟨e_v335, he_v335⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s211 e_v335 (by rw [he_v335]; rfl) h_v334 h_a0 hinv211 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v335, s212, hinv212, h_v335⟩ growing hG carrying h_v326 h_v332 h_v333 dropping h_a0 h_v334 he_v335 hinv211 e_v335 s211 v334
    store_step with ih.eo__24str_5fflatten s212 v335 _ hinv212 h64 (hG.rem hrem) h_v335 as ⟨v336, s213, hinv213, h_v336⟩ growing hG carrying h_v326 h_v332 h_v333 dropping h_v335 hinv212 s212 v335
    step as ⟨e_v337, he_v337⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s213 e_v337 (by rw [he_v337]; rfl) h_v333 h_v336 hinv213 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v337, s214, hinv214, h_v337⟩ growing hG carrying h_v326 h_v332 dropping h_v333 h_v336 he_v337 hinv213 e_v337 s213 v333 v336
    store_step with ih.eo__24str_5fre_5fconsume_5frec s214 v326 v332 v337 _ _ _ hinv214 h64 (hG.rem hrem) h_v326 h_v332 h_v337 as ⟨v338, s215, hinv215, h_v338⟩ growing hG carrying dropping h_v326 h_v332 h_v337 hinv214 s214 v326 v332 v337
    store_step with ih.eo__24str_5fmembership_5fstr s215 v338 _ hinv215 h64 (hG.rem hrem) h_v338 as ⟨v339, s216, hinv216, h_v339⟩ growing hG carrying dropping h_v338 hinv215 s215 v338
    ite_done hinv216 hG with (eo_ite_false_rep _ hx_317 h_v339)
  · ite_branch hbv_317
    ite_stuck hinv198 hG with hx_317

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v398 (n : Nat) (ih : Specs n) (s233 : Store) (v374 a0 a1 : Term) {x_v374 x_a0 x_a1 : Eo.Term}
    (hinv233 : s233.Inv) (h64 : Platform64) (hrem : s233.remaining ≤ n) (h_v374 : Represents.rep s233 v374 x_v374) (h_a0 : Represents.rep s233 a0 x_a0) (h_a1 : Represents.rep s233 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_147_eo__24str_5fre_5fconsume s233 v374 a0 a1 ⦃ r s' => s'.Inv ∧ s233.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v374 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_147_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s233
  rcases Store.boolean_value_term h_v374 with ⟨hx_375, hbv_375⟩ | ⟨hx_375, hbv_375⟩ | ⟨hx_375, hbv_375⟩
  · ite_branch hbv_375
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s233 hinv233 h64 as ⟨v375, s234, hinv234, h_v375⟩ growing hG carrying h_a0 h_a1 dropping h_v374
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s234 hinv234 h64 as ⟨v376, s235, hinv235, h_v376⟩ growing hG carrying h_a0 h_a1 h_v375 dropping
    step as ⟨e_v377, he_v377⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v377 (by rw [he_v377]; rfl) h_v376 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v377, s236, hinv236, h_v377⟩ growing hG carrying h_a0 h_a1 h_v375 dropping h_v376 he_v377 e_v377 v376
    store_step with ih.eo__24str_5fflatten s236 v377 _ hinv236 h64 (hG.rem hrem) h_v377 as ⟨v378, s237, hinv237, h_v378⟩ growing hG carrying h_a0 h_a1 h_v375 dropping h_v377 v377
    step as ⟨e_v379, he_v379⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v379 (by rw [he_v379]; rfl) h_v375 h_v378 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v379, s238, hinv238, h_v379⟩ growing hG carrying h_a0 h_a1 dropping h_v375 h_v378 he_v379 e_v379 v375 v378
    ite_done hinv238 hG with (eo_ite_true_rep _ hx_375 h_v379)
  · ite_branch hbv_375
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s233 hinv233 h64 as ⟨v380, s234, hinv234, h_v380⟩ growing hG carrying h_a0 h_a1 dropping h_v374
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s234 hinv234 h64 as ⟨v381, s235, hinv235, h_v381⟩ growing hG carrying h_a0 h_a1 h_v380 dropping hinv234 s234
    step as ⟨e_v382, he_v382⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s235 e_v382 (by rw [he_v382]; rfl) h_v381 h_a0 hinv235 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v382, s236, hinv236, h_v382⟩ growing hG carrying h_a0 h_a1 h_v380 dropping h_v381 he_v382 hinv235 e_v382 s235 v381
    store_step with ih.eo__24str_5fflatten s236 v382 _ hinv236 h64 (hG.rem hrem) h_v382 as ⟨v383, s237, hinv237, h_v383⟩ growing hG carrying h_a0 h_a1 h_v380 dropping h_v382 hinv236 s236 v382
    step as ⟨e_v384, he_v384⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s237 e_v384 (by rw [he_v384]; rfl) h_v380 h_v383 hinv237 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v384, s238, hinv238, h_v384⟩ growing hG carrying h_a0 h_a1 dropping h_v380 h_v383 he_v384 hinv237 e_v384 s237 v380 v383
    store_step with Store.literal_boolean_spec s238 true hinv238 h64 as ⟨v385, s239, hinv239, h_v385⟩ growing hG carrying h_a0 h_a1 h_v384 dropping hinv238 s238
    store_step with ih.eo__24re_5fflatten s239 v385 a1 _ _ hinv239 h64 (hG.rem hrem) h_v385 h_a1 as ⟨v386, s240, hinv240, h_v386⟩ growing hG carrying h_a0 h_v384 dropping h_a1 h_v385 hinv239 s239 v385
    store_step with CtorSpec.eo_str_2eto_5fre.constant s240 hinv240 h64 as ⟨v387, s241, hinv241, h_v387⟩ growing hG carrying h_a0 h_v384 h_v386 dropping hinv240 s240
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s241 _ _ rfl hinv241 h64 as ⟨v388, s242, hinv242, h_v388⟩ growing hG carrying h_a0 h_v384 h_v386 h_v387 dropping hinv241 s241
    store_step with Store.apply_rep s242 v387 v388 _ _ hinv242 h64 h_v387 h_v388 (by ns_tac) (by ns_tac) as ⟨v389, s243, hinv243, h_v389⟩ growing hG carrying h_a0 h_v384 h_v386 dropping h_v387 h_v388 hinv242 s242 v387 v388
    store_step with ih.eo__24re_5frev_5fmap_5frev s243 v386 v389 _ _ hinv243 h64 (hG.rem hrem) h_v386 h_v389 as ⟨v390, s244, hinv244, h_v390⟩ growing hG carrying h_a0 h_v384 dropping h_v386 h_v389 hinv243 s243 v386 v389
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s244 hinv244 h64 as ⟨v391, s245, hinv245, h_v391⟩ growing hG carrying h_a0 h_v384 h_v390 dropping hinv244 s244
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s245 hinv245 h64 as ⟨v392, s246, hinv246, h_v392⟩ growing hG carrying h_a0 h_v384 h_v390 h_v391 dropping hinv245 s245
    step as ⟨e_v393, he_v393⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s246 e_v393 (by rw [he_v393]; rfl) h_v392 h_a0 hinv246 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v393, s247, hinv247, h_v393⟩ growing hG carrying h_v384 h_v390 h_v391 dropping h_a0 h_v392 he_v393 hinv246 e_v393 s246 v392
    store_step with ih.eo__24str_5fflatten s247 v393 _ hinv247 h64 (hG.rem hrem) h_v393 as ⟨v394, s248, hinv248, h_v394⟩ growing hG carrying h_v384 h_v390 h_v391 dropping h_v393 hinv247 s247 v393
    step as ⟨e_v395, he_v395⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s248 e_v395 (by rw [he_v395]; rfl) h_v391 h_v394 hinv248 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v395, s249, hinv249, h_v395⟩ growing hG carrying h_v384 h_v390 dropping h_v391 h_v394 he_v395 hinv248 e_v395 s248 v391 v394
    store_step with ih.eo__24str_5fre_5fconsume_5frec s249 v384 v390 v395 _ _ _ hinv249 h64 (hG.rem hrem) h_v384 h_v390 h_v395 as ⟨v396, s250, hinv250, h_v396⟩ growing hG carrying dropping h_v384 h_v390 h_v395 hinv249 s249 v384 v390 v395
    store_step with ih.eo__24str_5fmembership_5fstr s250 v396 _ hinv250 h64 (hG.rem hrem) h_v396 as ⟨v397, s251, hinv251, h_v397⟩ growing hG carrying dropping h_v396 hinv250 s250 v396
    ite_done hinv251 hG with (eo_ite_false_rep _ hx_375 h_v397)
  · ite_branch hbv_375
    ite_stuck hinv233 hG with hx_375

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v450 (n : Nat) (ih : Specs n) (s261 : Store) (v425 a1 a0 : Term) {x_v425 x_a1 x_a0 : Eo.Term}
    (hinv261 : s261.Inv) (h64 : Platform64) (hrem : s261.remaining ≤ n) (h_v425 : Represents.rep s261 v425 x_v425) (h_a1 : Represents.rep s261 a1 x_a1) (h_a0 : Represents.rep s261 a0 x_a0) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) :
    if_149_eo__24str_5fre_5fconsume s261 v425 a1 a0 ⦃ r s' => s'.Inv ∧ s261.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v425 (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_149_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s261
  rcases Store.boolean_value_term h_v425 with ⟨hx_426, hbv_426⟩ | ⟨hx_426, hbv_426⟩ | ⟨hx_426, hbv_426⟩
  · ite_branch hbv_426
    store_step with Store.literal_boolean_spec s261 true hinv261 h64 as ⟨v426, s262, hinv262, h_v426⟩ growing hG carrying h_a0 h_a1 dropping h_v425
    store_step with ih.eo__24re_5fflatten s262 v426 a1 _ _ hinv262 h64 (hG.rem hrem) h_v426 h_a1 as ⟨v427, s263, hinv263, h_v427⟩ growing hG carrying h_a0 h_a1 dropping h_v426 v426
    store_step with CtorSpec.eo_str_2eto_5fre.constant s263 hinv263 h64 as ⟨v428, s264, hinv264, h_v428⟩ growing hG carrying h_a0 h_a1 h_v427 dropping
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v429, s265, hinv265, h_v429⟩ growing hG carrying h_a0 h_a1 h_v427 h_v428 dropping
    store_step with Store.apply_rep s265 v428 v429 _ _ hinv265 h64 h_v428 h_v429 (by ns_tac) (by ns_tac) as ⟨v430, s266, hinv266, h_v430⟩ growing hG carrying h_a0 h_a1 h_v427 dropping h_v428 h_v429 v428 v429
    store_step with ih.eo__24re_5frev_5fmap_5frev s266 v427 v430 _ _ hinv266 h64 (hG.rem hrem) h_v427 h_v430 as ⟨v431, s267, hinv267, h_v431⟩ growing hG carrying h_a0 h_a1 dropping h_v427 h_v430 v427 v430
    ite_done hinv267 hG with (eo_ite_true_rep _ hx_426 h_v431)
  · ite_branch hbv_426
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s261 hinv261 h64 as ⟨v432, s262, hinv262, h_v432⟩ growing hG carrying h_a0 h_a1 dropping h_v425
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s262 hinv262 h64 as ⟨v433, s263, hinv263, h_v433⟩ growing hG carrying h_a0 h_a1 h_v432 dropping hinv262 s262
    step as ⟨e_v434, he_v434⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s263 e_v434 (by rw [he_v434]; rfl) h_v433 h_a0 hinv263 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v434, s264, hinv264, h_v434⟩ growing hG carrying h_a0 h_a1 h_v432 dropping h_v433 he_v434 hinv263 e_v434 s263 v433
    store_step with ih.eo__24str_5fflatten s264 v434 _ hinv264 h64 (hG.rem hrem) h_v434 as ⟨v435, s265, hinv265, h_v435⟩ growing hG carrying h_a0 h_a1 h_v432 dropping h_v434 hinv264 s264 v434
    step as ⟨e_v436, he_v436⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s265 e_v436 (by rw [he_v436]; rfl) h_v432 h_v435 hinv265 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v436, s266, hinv266, h_v436⟩ growing hG carrying h_a0 h_a1 dropping h_v432 h_v435 he_v436 hinv265 e_v436 s265 v432 v435
    store_step with Store.literal_boolean_spec s266 true hinv266 h64 as ⟨v437, s267, hinv267, h_v437⟩ growing hG carrying h_a0 h_a1 h_v436 dropping hinv266 s266
    store_step with ih.eo__24re_5fflatten s267 v437 a1 _ _ hinv267 h64 (hG.rem hrem) h_v437 h_a1 as ⟨v438, s268, hinv268, h_v438⟩ growing hG carrying h_a0 h_v436 dropping h_a1 h_v437 hinv267 s267 v437
    store_step with CtorSpec.eo_str_2eto_5fre.constant s268 hinv268 h64 as ⟨v439, s269, hinv269, h_v439⟩ growing hG carrying h_a0 h_v436 h_v438 dropping hinv268 s268
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s269 _ _ rfl hinv269 h64 as ⟨v440, s270, hinv270, h_v440⟩ growing hG carrying h_a0 h_v436 h_v438 h_v439 dropping hinv269 s269
    store_step with Store.apply_rep s270 v439 v440 _ _ hinv270 h64 h_v439 h_v440 (by ns_tac) (by ns_tac) as ⟨v441, s271, hinv271, h_v441⟩ growing hG carrying h_a0 h_v436 h_v438 dropping h_v439 h_v440 hinv270 s270 v439 v440
    store_step with ih.eo__24re_5frev_5fmap_5frev s271 v438 v441 _ _ hinv271 h64 (hG.rem hrem) h_v438 h_v441 as ⟨v442, s272, hinv272, h_v442⟩ growing hG carrying h_a0 h_v436 dropping h_v438 h_v441 hinv271 s271 v438 v441
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s272 hinv272 h64 as ⟨v443, s273, hinv273, h_v443⟩ growing hG carrying h_a0 h_v436 h_v442 dropping hinv272 s272
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s273 hinv273 h64 as ⟨v444, s274, hinv274, h_v444⟩ growing hG carrying h_a0 h_v436 h_v442 h_v443 dropping hinv273 s273
    step as ⟨e_v445, he_v445⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s274 e_v445 (by rw [he_v445]; rfl) h_v444 h_a0 hinv274 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v445, s275, hinv275, h_v445⟩ growing hG carrying h_v436 h_v442 h_v443 dropping h_a0 h_v444 he_v445 hinv274 e_v445 s274 v444
    store_step with ih.eo__24str_5fflatten s275 v445 _ hinv275 h64 (hG.rem hrem) h_v445 as ⟨v446, s276, hinv276, h_v446⟩ growing hG carrying h_v436 h_v442 h_v443 dropping h_v445 hinv275 s275 v445
    step as ⟨e_v447, he_v447⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s276 e_v447 (by rw [he_v447]; rfl) h_v443 h_v446 hinv276 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v447, s277, hinv277, h_v447⟩ growing hG carrying h_v436 h_v442 dropping h_v443 h_v446 he_v447 hinv276 e_v447 s276 v443 v446
    store_step with ih.eo__24str_5fre_5fconsume_5frec s277 v436 v442 v447 _ _ _ hinv277 h64 (hG.rem hrem) h_v436 h_v442 h_v447 as ⟨v448, s278, hinv278, h_v448⟩ growing hG carrying dropping h_v436 h_v442 h_v447 hinv277 s277 v436 v442 v447
    store_step with ih.eo__24str_5fmembership_5fre s278 v448 _ hinv278 h64 (hG.rem hrem) h_v448 as ⟨v449, s279, hinv279, h_v449⟩ growing hG carrying dropping h_v448 hinv278 s278 v448
    ite_done hinv279 hG with (eo_ite_false_rep _ hx_426 h_v449)
  · ite_branch hbv_426
    ite_stuck hinv261 hG with hx_426

/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v505 (n : Nat) (ih : Specs n) (s293 : Store) (v481 a0 a1 : Term) {x_v481 x_a0 x_a1 : Eo.Term}
    (hinv293 : s293.Inv) (h64 : Platform64) (hrem : s293.remaining ≤ n) (h_v481 : Represents.rep s293 v481 x_v481) (h_a0 : Represents.rep s293 a0 x_a0) (h_a1 : Represents.rep s293 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_151_eo__24str_5fre_5fconsume s293 v481 a0 a1 ⦃ r s' => s'.Inv ∧ s293.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v481 (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_151_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s293
  rcases Store.boolean_value_term h_v481 with ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩ | ⟨hx_482, hbv_482⟩
  · ite_branch hbv_482
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s293 hinv293 h64 as ⟨v482, s294, hinv294, h_v482⟩ growing hG carrying h_a0 h_a1 dropping h_v481
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s294 hinv294 h64 as ⟨v483, s295, hinv295, h_v483⟩ growing hG carrying h_a0 h_a1 h_v482 dropping
    step as ⟨e_v484, he_v484⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s295 e_v484 (by rw [he_v484]; rfl) h_v483 h_a0 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v484, s296, hinv296, h_v484⟩ growing hG carrying h_a0 h_a1 h_v482 dropping h_v483 he_v484 e_v484 v483
    store_step with ih.eo__24str_5fflatten s296 v484 _ hinv296 h64 (hG.rem hrem) h_v484 as ⟨v485, s297, hinv297, h_v485⟩ growing hG carrying h_a0 h_a1 h_v482 dropping h_v484 v484
    step as ⟨e_v486, he_v486⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s297 e_v486 (by rw [he_v486]; rfl) h_v482 h_v485 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v486, s298, hinv298, h_v486⟩ growing hG carrying h_a0 h_a1 dropping h_v482 h_v485 he_v486 e_v486 v482 v485
    ite_done hinv298 hG with (eo_ite_true_rep _ hx_482 h_v486)
  · ite_branch hbv_482
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s293 hinv293 h64 as ⟨v487, s294, hinv294, h_v487⟩ growing hG carrying h_a0 h_a1 dropping h_v481
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s294 hinv294 h64 as ⟨v488, s295, hinv295, h_v488⟩ growing hG carrying h_a0 h_a1 h_v487 dropping hinv294 s294
    step as ⟨e_v489, he_v489⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s295 e_v489 (by rw [he_v489]; rfl) h_v488 h_a0 hinv295 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v489, s296, hinv296, h_v489⟩ growing hG carrying h_a0 h_a1 h_v487 dropping h_v488 he_v489 hinv295 e_v489 s295 v488
    store_step with ih.eo__24str_5fflatten s296 v489 _ hinv296 h64 (hG.rem hrem) h_v489 as ⟨v490, s297, hinv297, h_v490⟩ growing hG carrying h_a0 h_a1 h_v487 dropping h_v489 hinv296 s296 v489
    step as ⟨e_v491, he_v491⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s297 e_v491 (by rw [he_v491]; rfl) h_v487 h_v490 hinv297 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v491, s298, hinv298, h_v491⟩ growing hG carrying h_a0 h_a1 dropping h_v487 h_v490 he_v491 hinv297 e_v491 s297 v487 v490
    store_step with Store.literal_boolean_spec s298 true hinv298 h64 as ⟨v492, s299, hinv299, h_v492⟩ growing hG carrying h_a0 h_a1 h_v491 dropping hinv298 s298
    store_step with ih.eo__24re_5fflatten s299 v492 a1 _ _ hinv299 h64 (hG.rem hrem) h_v492 h_a1 as ⟨v493, s300, hinv300, h_v493⟩ growing hG carrying h_a0 h_v491 dropping h_a1 h_v492 hinv299 s299 v492
    store_step with CtorSpec.eo_str_2eto_5fre.constant s300 hinv300 h64 as ⟨v494, s301, hinv301, h_v494⟩ growing hG carrying h_a0 h_v491 h_v493 dropping hinv300 s300
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s301 _ _ rfl hinv301 h64 as ⟨v495, s302, hinv302, h_v495⟩ growing hG carrying h_a0 h_v491 h_v493 h_v494 dropping hinv301 s301
    store_step with Store.apply_rep s302 v494 v495 _ _ hinv302 h64 h_v494 h_v495 (by ns_tac) (by ns_tac) as ⟨v496, s303, hinv303, h_v496⟩ growing hG carrying h_a0 h_v491 h_v493 dropping h_v494 h_v495 hinv302 s302 v494 v495
    store_step with ih.eo__24re_5frev_5fmap_5frev s303 v493 v496 _ _ hinv303 h64 (hG.rem hrem) h_v493 h_v496 as ⟨v497, s304, hinv304, h_v497⟩ growing hG carrying h_a0 h_v491 dropping h_v493 h_v496 hinv303 s303 v493 v496
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s304 hinv304 h64 as ⟨v498, s305, hinv305, h_v498⟩ growing hG carrying h_a0 h_v491 h_v497 dropping hinv304 s304
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s305 hinv305 h64 as ⟨v499, s306, hinv306, h_v499⟩ growing hG carrying h_a0 h_v491 h_v497 h_v498 dropping hinv305 s305
    step as ⟨e_v500, he_v500⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s306 e_v500 (by rw [he_v500]; rfl) h_v499 h_a0 hinv306 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v500, s307, hinv307, h_v500⟩ growing hG carrying h_v491 h_v497 h_v498 dropping h_a0 h_v499 he_v500 hinv306 e_v500 s306 v499
    store_step with ih.eo__24str_5fflatten s307 v500 _ hinv307 h64 (hG.rem hrem) h_v500 as ⟨v501, s308, hinv308, h_v501⟩ growing hG carrying h_v491 h_v497 h_v498 dropping h_v500 hinv307 s307 v500
    step as ⟨e_v502, he_v502⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s308 e_v502 (by rw [he_v502]; rfl) h_v498 h_v501 hinv308 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v502, s309, hinv309, h_v502⟩ growing hG carrying h_v491 h_v497 dropping h_v498 h_v501 he_v502 hinv308 e_v502 s308 v498 v501
    store_step with ih.eo__24str_5fre_5fconsume_5frec s309 v491 v497 v502 _ _ _ hinv309 h64 (hG.rem hrem) h_v491 h_v497 h_v502 as ⟨v503, s310, hinv310, h_v503⟩ growing hG carrying dropping h_v491 h_v497 h_v502 hinv309 s309 v491 v497 v502
    store_step with ih.eo__24str_5fmembership_5fstr s310 v503 _ hinv310 h64 (hG.rem hrem) h_v503 as ⟨v504, s311, hinv311, h_v504⟩ growing hG carrying dropping h_v503 hinv310 s310 v503
    ite_done hinv311 hG with (eo_ite_false_rep _ hx_482 h_v504)
  · ite_branch hbv_482
    ite_stuck hinv293 hG with hx_482

set_option maxHeartbeats 5730000 in
/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v512 (n : Nat) (ih : Specs n) (s110 : Store) (v180 a0 a1 : Term) {x_v180 x_a0 x_a1 : Eo.Term}
    (hinv110 : s110.Inv) (h64 : Platform64) (hrem : s110.remaining ≤ n) (h_v180 : Represents.rep s110 v180 x_v180) (h_a0 : Represents.rep s110 a0 x_a0) (h_a1 : Represents.rep s110 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_167_eo__24str_5fre_5fconsume s110 v180 a0 a1 ⦃ r s' => s'.Inv ∧ s110.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v180 (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_167_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s110
  rcases Store.boolean_value_term h_v180 with ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩ | ⟨hx_181, hbv_181⟩
  · ite_branch hbv_181
    store_step with Store.literal_boolean_spec s110 false hinv110 h64 as ⟨v181, s111, hinv111, h_v181⟩ growing hG carrying h_a0 h_a1 dropping h_v180
    ite_done hinv111 hG with (eo_ite_true_rep _ hx_181 h_v181)
  · ite_branch hbv_181
    store_step with CtorSpec.eo_str_2ein_5fre.constant s110 hinv110 h64 as ⟨v182, s111, hinv111, h_v182⟩ growing hG carrying h_a0 h_a1 dropping h_v180
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s111 hinv111 h64 as ⟨v183, s112, hinv112, h_v183⟩ growing hG carrying h_a0 h_a1 h_v182 dropping hinv111 s111
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s112 hinv112 h64 as ⟨v184, s113, hinv113, h_v184⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping hinv112 s112
    store_step with Store.literal_boolean_spec s113 false hinv113 h64 as ⟨v185, s114, hinv114, h_v185⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping hinv113 s113
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s114 hinv114 h64 as ⟨v186, s115, hinv115, h_v186⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping hinv114 s114
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s115 hinv115 h64 as ⟨v187, s116, hinv116, h_v187⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping hinv115 s115
    step as ⟨e_v188, he_v188⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s116 e_v188 (by rw [he_v188]; rfl) h_v187 h_a0 hinv116 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v188, s117, hinv117, h_v188⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v187 he_v188 hinv116 e_v188 s116 v187
    store_step with ih.eo__24str_5fflatten s117 v188 _ hinv117 h64 (hG.rem hrem) h_v188 as ⟨v189, s118, hinv118, h_v189⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v186 dropping h_v188 hinv117 s117 v188
    step as ⟨e_v190, he_v190⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s118 e_v190 (by rw [he_v190]; rfl) h_v186 h_v189 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v190, s119, hinv119, h_v190⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v186 h_v189 he_v190 hinv118 e_v190 s118 v186 v189
    store_step with Store.literal_boolean_spec s119 true hinv119 h64 as ⟨v191, s120, hinv120, h_v191⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping hinv119 s119
    store_step with ih.eo__24re_5fflatten s120 v191 a1 _ _ hinv120 h64 (hG.rem hrem) h_v191 h_a1 as ⟨v192, s121, hinv121, h_v192⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v191 hinv120 s120 v191
    store_step with CtorSpec.eo_str_2eto_5fre.constant s121 hinv121 h64 as ⟨v193, s122, hinv122, h_v193⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping hinv121 s121
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s122 _ _ rfl hinv122 h64 as ⟨v194, s123, hinv123, h_v194⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 h_v193 dropping hinv122 s122
    store_step with Store.apply_rep s123 v193 v194 _ _ hinv123 h64 h_v193 h_v194 (by ns_tac) (by ns_tac) as ⟨v195, s124, hinv124, h_v195⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v192 dropping h_v193 h_v194 hinv123 s123 v193 v194
    store_step with ih.eo__24re_5frev_5fmap_5frev s124 v192 v195 _ _ hinv124 h64 (hG.rem hrem) h_v192 h_v195 as ⟨v196, s125, hinv125, h_v196⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 dropping h_v192 h_v195 hinv124 s124 v192 v195
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s125 hinv125 h64 as ⟨v197, s126, hinv126, h_v197⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping hinv125 s125
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s126 hinv126 h64 as ⟨v198, s127, hinv127, h_v198⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping hinv126 s126
    step as ⟨e_v199, he_v199⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s127 e_v199 (by rw [he_v199]; rfl) h_v198 h_a0 hinv127 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v199, s128, hinv128, h_v199⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v198 he_v199 hinv127 e_v199 s127 v198
    store_step with ih.eo__24str_5fflatten s128 v199 _ hinv128 h64 (hG.rem hrem) h_v199 as ⟨v200, s129, hinv129, h_v200⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 h_v197 dropping h_v199 hinv128 s128 v199
    step as ⟨e_v201, he_v201⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s129 e_v201 (by rw [he_v201]; rfl) h_v197 h_v200 hinv129 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v201, s130, hinv130, h_v201⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v190 h_v196 dropping h_v197 h_v200 he_v201 hinv129 e_v201 s129 v197 v200
    store_step with ih.eo__24str_5fre_5fconsume_5frec s130 v190 v196 v201 _ _ _ hinv130 h64 (hG.rem hrem) h_v190 h_v196 h_v201 as ⟨v202, s131, hinv131, h_v202⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v190 h_v196 h_v201 hinv130 s130 v190 v196 v201
    store_step with ih.eo__24str_5fmembership_5fre s131 v202 _ hinv131 h64 (hG.rem hrem) h_v202 as ⟨v203, s132, hinv132, h_v203⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v202 hinv131 s131 v202
    store_step with CtorSpec.eo_str_2eto_5fre.constant s132 hinv132 h64 as ⟨v204, s133, hinv133, h_v204⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping hinv132 s132
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s133 _ _ rfl hinv133 h64 as ⟨v205, s134, hinv134, h_v205⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 h_v204 dropping hinv133 s133
    store_step with Store.apply_rep s134 v204 v205 _ _ hinv134 h64 h_v204 h_v205 (by ns_tac) (by ns_tac) as ⟨v206, s135, hinv135, h_v206⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 h_v203 dropping h_v204 h_v205 hinv134 s134 v204 v205
    step as ⟨e_v207, he_v207⟩
    store_step with Store.builtin_spec_eq s135 e_v207 (by rw [he_v207]; rfl) h_v203 h_v206 hinv135 h64 as ⟨v207, s136, hinv136, h_v207⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v203 h_v206 he_v207 hinv135 e_v207 s135 v203 v206
    step as ⟨e_v208, he_v208⟩
    store_step with Store.builtin_spec_not s136 e_v208 (by rw [he_v208]; rfl) h_v207 hinv136 h64 as ⟨v208, s137, hinv137, h_v208⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 h_v185 dropping h_v207 he_v208 hinv136 e_v208 s136 v207
    step as ⟨e_v209, he_v209⟩
    store_step with Store.builtin_spec_and s137 e_v209 (by rw [he_v209]; rfl) h_v185 h_v208 hinv137 h64 as ⟨v209, s138, hinv138, h_v209⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_v185 h_v208 he_v209 hinv137 e_v209 s137 v185 v208
    have h_ite_v233 := case_1_eo__24str_5fre_5fconsume_ite_v233 n ih s138 v209 a0 a1 hinv138 h64 (hG.rem hrem) h_v209 h_a0 h_a1 hn_a0 hn_a1
    store_step with h_ite_v233 as ⟨v233, s139, hinv139, h_v233⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v184 dropping h_ite_v233 h_v209 hinv138 s138 v209
    step as ⟨e_v234, he_v234⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s139 e_v234 (by rw [he_v234]; rfl) h_v184 h_v233 hinv139 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v234, s140, hinv140, h_v234⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v184 h_v233 he_v234 hinv139 e_v234 s139 v184 v233
    store_step with Store.literal_boolean_spec s140 true hinv140 h64 as ⟨v235, s141, hinv141, h_v235⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping hinv140 s140
    store_step with Store.literal_boolean_spec s141 false hinv141 h64 as ⟨v236, s142, hinv142, h_v236⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping hinv141 s141
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s142 hinv142 h64 as ⟨v237, s143, hinv143, h_v237⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping hinv142 s142
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s143 hinv143 h64 as ⟨v238, s144, hinv144, h_v238⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping hinv143 s143
    step as ⟨e_v239, he_v239⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s144 e_v239 (by rw [he_v239]; rfl) h_v238 h_a0 hinv144 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v239, s145, hinv145, h_v239⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v238 he_v239 hinv144 e_v239 s144 v238
    store_step with ih.eo__24str_5fflatten s145 v239 _ hinv145 h64 (hG.rem hrem) h_v239 as ⟨v240, s146, hinv146, h_v240⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v237 dropping h_v239 hinv145 s145 v239
    step as ⟨e_v241, he_v241⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s146 e_v241 (by rw [he_v241]; rfl) h_v237 h_v240 hinv146 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v241, s147, hinv147, h_v241⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v237 h_v240 he_v241 hinv146 e_v241 s146 v237 v240
    store_step with Store.literal_boolean_spec s147 true hinv147 h64 as ⟨v242, s148, hinv148, h_v242⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping hinv147 s147
    store_step with ih.eo__24re_5fflatten s148 v242 a1 _ _ hinv148 h64 (hG.rem hrem) h_v242 h_a1 as ⟨v243, s149, hinv149, h_v243⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping h_v242 hinv148 s148 v242
    store_step with CtorSpec.eo_str_2eto_5fre.constant s149 hinv149 h64 as ⟨v244, s150, hinv150, h_v244⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 dropping hinv149 s149
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s150 _ _ rfl hinv150 h64 as ⟨v245, s151, hinv151, h_v245⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 h_v244 dropping hinv150 s150
    store_step with Store.apply_rep s151 v244 v245 _ _ hinv151 h64 h_v244 h_v245 (by ns_tac) (by ns_tac) as ⟨v246, s152, hinv152, h_v246⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v243 dropping h_v244 h_v245 hinv151 s151 v244 v245
    store_step with ih.eo__24re_5frev_5fmap_5frev s152 v243 v246 _ _ hinv152 h64 (hG.rem hrem) h_v243 h_v246 as ⟨v247, s153, hinv153, h_v247⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 dropping h_v243 h_v246 hinv152 s152 v243 v246
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s153 hinv153 h64 as ⟨v248, s154, hinv154, h_v248⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 dropping hinv153 s153
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s154 hinv154 h64 as ⟨v249, s155, hinv155, h_v249⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping hinv154 s154
    step as ⟨e_v250, he_v250⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s155 e_v250 (by rw [he_v250]; rfl) h_v249 h_a0 hinv155 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v250, s156, hinv156, h_v250⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping h_v249 he_v250 hinv155 e_v250 s155 v249
    store_step with ih.eo__24str_5fflatten s156 v250 _ hinv156 h64 (hG.rem hrem) h_v250 as ⟨v251, s157, hinv157, h_v251⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 h_v248 dropping h_v250 hinv156 s156 v250
    step as ⟨e_v252, he_v252⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s157 e_v252 (by rw [he_v252]; rfl) h_v248 h_v251 hinv157 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v252, s158, hinv158, h_v252⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v241 h_v247 dropping h_v248 h_v251 he_v252 hinv157 e_v252 s157 v248 v251
    store_step with ih.eo__24str_5fre_5fconsume_5frec s158 v241 v247 v252 _ _ _ hinv158 h64 (hG.rem hrem) h_v241 h_v247 h_v252 as ⟨v253, s159, hinv159, h_v253⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v241 h_v247 h_v252 hinv158 s158 v241 v247 v252
    store_step with ih.eo__24str_5fmembership_5fre s159 v253 _ hinv159 h64 (hG.rem hrem) h_v253 as ⟨v254, s160, hinv160, h_v254⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v253 hinv159 s159 v253
    store_step with CtorSpec.eo_str_2eto_5fre.constant s160 hinv160 h64 as ⟨v255, s161, hinv161, h_v255⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 dropping hinv160 s160
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s161 _ _ rfl hinv161 h64 as ⟨v256, s162, hinv162, h_v256⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 h_v255 dropping hinv161 s161
    store_step with Store.apply_rep s162 v255 v256 _ _ hinv162 h64 h_v255 h_v256 (by ns_tac) (by ns_tac) as ⟨v257, s163, hinv163, h_v257⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 h_v254 dropping h_v255 h_v256 hinv162 s162 v255 v256
    step as ⟨e_v258, he_v258⟩
    store_step with Store.builtin_spec_eq s163 e_v258 (by rw [he_v258]; rfl) h_v254 h_v257 hinv163 h64 as ⟨v258, s164, hinv164, h_v258⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v254 h_v257 he_v258 hinv163 e_v258 s163 v254 v257
    step as ⟨e_v259, he_v259⟩
    store_step with Store.builtin_spec_not s164 e_v259 (by rw [he_v259]; rfl) h_v258 hinv164 h64 as ⟨v259, s165, hinv165, h_v259⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 h_v236 dropping h_v258 he_v259 hinv164 e_v259 s164 v258
    step as ⟨e_v260, he_v260⟩
    store_step with Store.builtin_spec_and s165 e_v260 (by rw [he_v260]; rfl) h_v236 h_v259 hinv165 h64 as ⟨v260, s166, hinv166, h_v260⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_v236 h_v259 he_v260 hinv165 e_v260 s165 v236 v259
    have h_ite_v285 := case_1_eo__24str_5fre_5fconsume_ite_v285 n ih s166 v260 a1 a0 hinv166 h64 (hG.rem hrem) h_v260 h_a1 h_a0 hn_a1 hn_a0
    store_step with h_ite_v285 as ⟨v285, s167, hinv167, h_v285⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v235 dropping h_ite_v285 h_v260 hinv166 s166 v260
    store_step with ih.eo__24re_5fflatten s167 v235 v285 _ _ hinv167 h64 (hG.rem hrem) h_v235 h_v285 as ⟨v286, s168, hinv168, h_v286⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping h_v235 h_v285 hinv167 s167 v235 v285
    store_step with CtorSpec.eo_str_2eto_5fre.constant s168 hinv168 h64 as ⟨v287, s169, hinv169, h_v287⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 dropping hinv168 s168
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s169 _ _ rfl hinv169 h64 as ⟨v288, s170, hinv170, h_v288⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 h_v287 dropping hinv169 s169
    store_step with Store.apply_rep s170 v287 v288 _ _ hinv170 h64 h_v287 h_v288 (by ns_tac) (by ns_tac) as ⟨v289, s171, hinv171, h_v289⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v286 dropping h_v287 h_v288 hinv170 s170 v287 v288
    store_step with ih.eo__24re_5frev_5fmap_5frev s171 v286 v289 _ _ hinv171 h64 (hG.rem hrem) h_v286 h_v289 as ⟨v290, s172, hinv172, h_v290⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 dropping h_v286 h_v289 hinv171 s171 v286 v289
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s172 hinv172 h64 as ⟨v291, s173, hinv173, h_v291⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 dropping hinv172 s172
    store_step with Store.literal_boolean_spec s173 false hinv173 h64 as ⟨v292, s174, hinv174, h_v292⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping hinv173 s173
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s174 hinv174 h64 as ⟨v293, s175, hinv175, h_v293⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping hinv174 s174
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s175 hinv175 h64 as ⟨v294, s176, hinv176, h_v294⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping hinv175 s175
    step as ⟨e_v295, he_v295⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s176 e_v295 (by rw [he_v295]; rfl) h_v294 h_a0 hinv176 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v295, s177, hinv177, h_v295⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping h_v294 he_v295 hinv176 e_v295 s176 v294
    store_step with ih.eo__24str_5fflatten s177 v295 _ hinv177 h64 (hG.rem hrem) h_v295 as ⟨v296, s178, hinv178, h_v296⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v293 dropping h_v295 hinv177 s177 v295
    step as ⟨e_v297, he_v297⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s178 e_v297 (by rw [he_v297]; rfl) h_v293 h_v296 hinv178 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v297, s179, hinv179, h_v297⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v293 h_v296 he_v297 hinv178 e_v297 s178 v293 v296
    store_step with Store.literal_boolean_spec s179 true hinv179 h64 as ⟨v298, s180, hinv180, h_v298⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping hinv179 s179
    store_step with ih.eo__24re_5fflatten s180 v298 a1 _ _ hinv180 h64 (hG.rem hrem) h_v298 h_a1 as ⟨v299, s181, hinv181, h_v299⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping h_v298 hinv180 s180 v298
    store_step with CtorSpec.eo_str_2eto_5fre.constant s181 hinv181 h64 as ⟨v300, s182, hinv182, h_v300⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 dropping hinv181 s181
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s182 _ _ rfl hinv182 h64 as ⟨v301, s183, hinv183, h_v301⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 h_v300 dropping hinv182 s182
    store_step with Store.apply_rep s183 v300 v301 _ _ hinv183 h64 h_v300 h_v301 (by ns_tac) (by ns_tac) as ⟨v302, s184, hinv184, h_v302⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v299 dropping h_v300 h_v301 hinv183 s183 v300 v301
    store_step with ih.eo__24re_5frev_5fmap_5frev s184 v299 v302 _ _ hinv184 h64 (hG.rem hrem) h_v299 h_v302 as ⟨v303, s185, hinv185, h_v303⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 dropping h_v299 h_v302 hinv184 s184 v299 v302
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s185 hinv185 h64 as ⟨v304, s186, hinv186, h_v304⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 dropping hinv185 s185
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s186 hinv186 h64 as ⟨v305, s187, hinv187, h_v305⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping hinv186 s186
    step as ⟨e_v306, he_v306⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s187 e_v306 (by rw [he_v306]; rfl) h_v305 h_a0 hinv187 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v306, s188, hinv188, h_v306⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping h_v305 he_v306 hinv187 e_v306 s187 v305
    store_step with ih.eo__24str_5fflatten s188 v306 _ hinv188 h64 (hG.rem hrem) h_v306 as ⟨v307, s189, hinv189, h_v307⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 h_v304 dropping h_v306 hinv188 s188 v306
    step as ⟨e_v308, he_v308⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s189 e_v308 (by rw [he_v308]; rfl) h_v304 h_v307 hinv189 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v308, s190, hinv190, h_v308⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v297 h_v303 dropping h_v304 h_v307 he_v308 hinv189 e_v308 s189 v304 v307
    store_step with ih.eo__24str_5fre_5fconsume_5frec s190 v297 v303 v308 _ _ _ hinv190 h64 (hG.rem hrem) h_v297 h_v303 h_v308 as ⟨v309, s191, hinv191, h_v309⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v297 h_v303 h_v308 hinv190 s190 v297 v303 v308
    store_step with ih.eo__24str_5fmembership_5fre s191 v309 _ hinv191 h64 (hG.rem hrem) h_v309 as ⟨v310, s192, hinv192, h_v310⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v309 hinv191 s191 v309
    store_step with CtorSpec.eo_str_2eto_5fre.constant s192 hinv192 h64 as ⟨v311, s193, hinv193, h_v311⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 dropping hinv192 s192
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s193 _ _ rfl hinv193 h64 as ⟨v312, s194, hinv194, h_v312⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 h_v311 dropping hinv193 s193
    store_step with Store.apply_rep s194 v311 v312 _ _ hinv194 h64 h_v311 h_v312 (by ns_tac) (by ns_tac) as ⟨v313, s195, hinv195, h_v313⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 h_v310 dropping h_v311 h_v312 hinv194 s194 v311 v312
    step as ⟨e_v314, he_v314⟩
    store_step with Store.builtin_spec_eq s195 e_v314 (by rw [he_v314]; rfl) h_v310 h_v313 hinv195 h64 as ⟨v314, s196, hinv196, h_v314⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v310 h_v313 he_v314 hinv195 e_v314 s195 v310 v313
    step as ⟨e_v315, he_v315⟩
    store_step with Store.builtin_spec_not s196 e_v315 (by rw [he_v315]; rfl) h_v314 hinv196 h64 as ⟨v315, s197, hinv197, h_v315⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 h_v292 dropping h_v314 he_v315 hinv196 e_v315 s196 v314
    step as ⟨e_v316, he_v316⟩
    store_step with Store.builtin_spec_and s197 e_v316 (by rw [he_v316]; rfl) h_v292 h_v315 hinv197 h64 as ⟨v316, s198, hinv198, h_v316⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_v292 h_v315 he_v316 hinv197 e_v316 s197 v292 v315
    have h_ite_v340 := case_1_eo__24str_5fre_5fconsume_ite_v340 n ih s198 v316 a0 a1 hinv198 h64 (hG.rem hrem) h_v316 h_a0 h_a1 hn_a0 hn_a1
    store_step with h_ite_v340 as ⟨v340, s199, hinv199, h_v340⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 h_v291 dropping h_ite_v340 h_v316 hinv198 s198 v316
    step as ⟨e_v341, he_v341⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s199 e_v341 (by rw [he_v341]; rfl) h_v291 h_v340 hinv199 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v341, s200, hinv200, h_v341⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 h_v234 h_v290 dropping h_v291 h_v340 he_v341 hinv199 e_v341 s199 v291 v340
    store_step with ih.eo__24str_5fre_5fconsume_5frec s200 v234 v290 v341 _ _ _ hinv200 h64 (hG.rem hrem) h_v234 h_v290 h_v341 as ⟨v342, s201, hinv201, h_v342⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v234 h_v290 h_v341 hinv200 s200 v234 v290 v341
    store_step with ih.eo__24str_5fmembership_5fstr s201 v342 _ hinv201 h64 (hG.rem hrem) h_v342 as ⟨v343, s202, hinv202, h_v343⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v342 hinv201 s201 v342
    store_step with ih.eo__24str_5fcollect s202 v343 _ hinv202 h64 (hG.rem hrem) h_v343 as ⟨v344, s203, hinv203, h_v344⟩ growing hG carrying h_a0 h_a1 h_v182 h_v183 dropping h_v343 hinv202 s202 v343
    step as ⟨e_v345, he_v345⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s203 e_v345 (by rw [he_v345]; rfl) h_v183 h_v344 hinv203 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_apply_eo_str_2e_2b_2b as ⟨v345, s204, hinv204, h_v345⟩ growing hG carrying h_a0 h_a1 h_v182 dropping h_v183 h_v344 he_v345 hinv203 e_v345 s203 v183 v344
    store_step with Store.apply_mk_rep s204 v182 v345 _ _ hinv204 h64 h_v182 h_v345 as ⟨v346, s205, hinv205, h_v346⟩ growing hG carrying h_a0 h_a1 dropping h_v182 h_v345 hinv204 s204 v182 v345
    store_step with CtorSpec.eo_re_2e_2b_2b.constant s205 hinv205 h64 as ⟨v347, s206, hinv206, h_v347⟩ growing hG carrying h_a0 h_a1 h_v346 dropping hinv205 s205
    store_step with Store.literal_boolean_spec s206 true hinv206 h64 as ⟨v348, s207, hinv207, h_v348⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 dropping hinv206 s206
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s207 hinv207 h64 as ⟨v349, s208, hinv208, h_v349⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 dropping hinv207 s207
    store_step with Store.literal_boolean_spec s208 false hinv208 h64 as ⟨v350, s209, hinv209, h_v350⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping hinv208 s208
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s209 hinv209 h64 as ⟨v351, s210, hinv210, h_v351⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping hinv209 s209
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s210 hinv210 h64 as ⟨v352, s211, hinv211, h_v352⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping hinv210 s210
    step as ⟨e_v353, he_v353⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s211 e_v353 (by rw [he_v353]; rfl) h_v352 h_a0 hinv211 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v353, s212, hinv212, h_v353⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping h_v352 he_v353 hinv211 e_v353 s211 v352
    store_step with ih.eo__24str_5fflatten s212 v353 _ hinv212 h64 (hG.rem hrem) h_v353 as ⟨v354, s213, hinv213, h_v354⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v351 dropping h_v353 hinv212 s212 v353
    step as ⟨e_v355, he_v355⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s213 e_v355 (by rw [he_v355]; rfl) h_v351 h_v354 hinv213 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v355, s214, hinv214, h_v355⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v351 h_v354 he_v355 hinv213 e_v355 s213 v351 v354
    store_step with Store.literal_boolean_spec s214 true hinv214 h64 as ⟨v356, s215, hinv215, h_v356⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping hinv214 s214
    store_step with ih.eo__24re_5fflatten s215 v356 a1 _ _ hinv215 h64 (hG.rem hrem) h_v356 h_a1 as ⟨v357, s216, hinv216, h_v357⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping h_v356 hinv215 s215 v356
    store_step with CtorSpec.eo_str_2eto_5fre.constant s216 hinv216 h64 as ⟨v358, s217, hinv217, h_v358⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 dropping hinv216 s216
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s217 _ _ rfl hinv217 h64 as ⟨v359, s218, hinv218, h_v359⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 h_v358 dropping hinv217 s217
    store_step with Store.apply_rep s218 v358 v359 _ _ hinv218 h64 h_v358 h_v359 (by ns_tac) (by ns_tac) as ⟨v360, s219, hinv219, h_v360⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v357 dropping h_v358 h_v359 hinv218 s218 v358 v359
    store_step with ih.eo__24re_5frev_5fmap_5frev s219 v357 v360 _ _ hinv219 h64 (hG.rem hrem) h_v357 h_v360 as ⟨v361, s220, hinv220, h_v361⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 dropping h_v357 h_v360 hinv219 s219 v357 v360
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s220 hinv220 h64 as ⟨v362, s221, hinv221, h_v362⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 dropping hinv220 s220
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s221 hinv221 h64 as ⟨v363, s222, hinv222, h_v363⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping hinv221 s221
    step as ⟨e_v364, he_v364⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s222 e_v364 (by rw [he_v364]; rfl) h_v363 h_a0 hinv222 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v364, s223, hinv223, h_v364⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping h_v363 he_v364 hinv222 e_v364 s222 v363
    store_step with ih.eo__24str_5fflatten s223 v364 _ hinv223 h64 (hG.rem hrem) h_v364 as ⟨v365, s224, hinv224, h_v365⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 h_v362 dropping h_v364 hinv223 s223 v364
    step as ⟨e_v366, he_v366⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s224 e_v366 (by rw [he_v366]; rfl) h_v362 h_v365 hinv224 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v366, s225, hinv225, h_v366⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v355 h_v361 dropping h_v362 h_v365 he_v366 hinv224 e_v366 s224 v362 v365
    store_step with ih.eo__24str_5fre_5fconsume_5frec s225 v355 v361 v366 _ _ _ hinv225 h64 (hG.rem hrem) h_v355 h_v361 h_v366 as ⟨v367, s226, hinv226, h_v367⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v355 h_v361 h_v366 hinv225 s225 v355 v361 v366
    store_step with ih.eo__24str_5fmembership_5fre s226 v367 _ hinv226 h64 (hG.rem hrem) h_v367 as ⟨v368, s227, hinv227, h_v368⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v367 hinv226 s226 v367
    store_step with CtorSpec.eo_str_2eto_5fre.constant s227 hinv227 h64 as ⟨v369, s228, hinv228, h_v369⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 dropping hinv227 s227
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s228 _ _ rfl hinv228 h64 as ⟨v370, s229, hinv229, h_v370⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 h_v369 dropping hinv228 s228
    store_step with Store.apply_rep s229 v369 v370 _ _ hinv229 h64 h_v369 h_v370 (by ns_tac) (by ns_tac) as ⟨v371, s230, hinv230, h_v371⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 h_v368 dropping h_v369 h_v370 hinv229 s229 v369 v370
    step as ⟨e_v372, he_v372⟩
    store_step with Store.builtin_spec_eq s230 e_v372 (by rw [he_v372]; rfl) h_v368 h_v371 hinv230 h64 as ⟨v372, s231, hinv231, h_v372⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v368 h_v371 he_v372 hinv230 e_v372 s230 v368 v371
    step as ⟨e_v373, he_v373⟩
    store_step with Store.builtin_spec_not s231 e_v373 (by rw [he_v373]; rfl) h_v372 hinv231 h64 as ⟨v373, s232, hinv232, h_v373⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 h_v350 dropping h_v372 he_v373 hinv231 e_v373 s231 v372
    step as ⟨e_v374, he_v374⟩
    store_step with Store.builtin_spec_and s232 e_v374 (by rw [he_v374]; rfl) h_v350 h_v373 hinv232 h64 as ⟨v374, s233, hinv233, h_v374⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_v350 h_v373 he_v374 hinv232 e_v374 s232 v350 v373
    have h_ite_v398 := case_1_eo__24str_5fre_5fconsume_ite_v398 n ih s233 v374 a0 a1 hinv233 h64 (hG.rem hrem) h_v374 h_a0 h_a1 hn_a0 hn_a1
    store_step with h_ite_v398 as ⟨v398, s234, hinv234, h_v398⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v349 dropping h_ite_v398 h_v374 hinv233 s233 v374
    step as ⟨e_v399, he_v399⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s234 e_v399 (by rw [he_v399]; rfl) h_v349 h_v398 hinv234 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v399, s235, hinv235, h_v399⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 dropping h_v349 h_v398 he_v399 hinv234 e_v399 s234 v349 v398
    store_step with Store.literal_boolean_spec s235 true hinv235 h64 as ⟨v400, s236, hinv236, h_v400⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping hinv235 s235
    store_step with Store.literal_boolean_spec s236 false hinv236 h64 as ⟨v401, s237, hinv237, h_v401⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping hinv236 s236
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s237 hinv237 h64 as ⟨v402, s238, hinv238, h_v402⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping hinv237 s237
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s238 hinv238 h64 as ⟨v403, s239, hinv239, h_v403⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping hinv238 s238
    step as ⟨e_v404, he_v404⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s239 e_v404 (by rw [he_v404]; rfl) h_v403 h_a0 hinv239 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v404, s240, hinv240, h_v404⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping h_v403 he_v404 hinv239 e_v404 s239 v403
    store_step with ih.eo__24str_5fflatten s240 v404 _ hinv240 h64 (hG.rem hrem) h_v404 as ⟨v405, s241, hinv241, h_v405⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v402 dropping h_v404 hinv240 s240 v404
    step as ⟨e_v406, he_v406⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s241 e_v406 (by rw [he_v406]; rfl) h_v402 h_v405 hinv241 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v406, s242, hinv242, h_v406⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v402 h_v405 he_v406 hinv241 e_v406 s241 v402 v405
    store_step with Store.literal_boolean_spec s242 true hinv242 h64 as ⟨v407, s243, hinv243, h_v407⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping hinv242 s242
    store_step with ih.eo__24re_5fflatten s243 v407 a1 _ _ hinv243 h64 (hG.rem hrem) h_v407 h_a1 as ⟨v408, s244, hinv244, h_v408⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping h_v407 hinv243 s243 v407
    store_step with CtorSpec.eo_str_2eto_5fre.constant s244 hinv244 h64 as ⟨v409, s245, hinv245, h_v409⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 dropping hinv244 s244
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s245 _ _ rfl hinv245 h64 as ⟨v410, s246, hinv246, h_v410⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 h_v409 dropping hinv245 s245
    store_step with Store.apply_rep s246 v409 v410 _ _ hinv246 h64 h_v409 h_v410 (by ns_tac) (by ns_tac) as ⟨v411, s247, hinv247, h_v411⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v408 dropping h_v409 h_v410 hinv246 s246 v409 v410
    store_step with ih.eo__24re_5frev_5fmap_5frev s247 v408 v411 _ _ hinv247 h64 (hG.rem hrem) h_v408 h_v411 as ⟨v412, s248, hinv248, h_v412⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 dropping h_v408 h_v411 hinv247 s247 v408 v411
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s248 hinv248 h64 as ⟨v413, s249, hinv249, h_v413⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 dropping hinv248 s248
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s249 hinv249 h64 as ⟨v414, s250, hinv250, h_v414⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping hinv249 s249
    step as ⟨e_v415, he_v415⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s250 e_v415 (by rw [he_v415]; rfl) h_v414 h_a0 hinv250 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v415, s251, hinv251, h_v415⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping h_v414 he_v415 hinv250 e_v415 s250 v414
    store_step with ih.eo__24str_5fflatten s251 v415 _ hinv251 h64 (hG.rem hrem) h_v415 as ⟨v416, s252, hinv252, h_v416⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 h_v413 dropping h_v415 hinv251 s251 v415
    step as ⟨e_v417, he_v417⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s252 e_v417 (by rw [he_v417]; rfl) h_v413 h_v416 hinv252 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v417, s253, hinv253, h_v417⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v406 h_v412 dropping h_v413 h_v416 he_v417 hinv252 e_v417 s252 v413 v416
    store_step with ih.eo__24str_5fre_5fconsume_5frec s253 v406 v412 v417 _ _ _ hinv253 h64 (hG.rem hrem) h_v406 h_v412 h_v417 as ⟨v418, s254, hinv254, h_v418⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v406 h_v412 h_v417 hinv253 s253 v406 v412 v417
    store_step with ih.eo__24str_5fmembership_5fre s254 v418 _ hinv254 h64 (hG.rem hrem) h_v418 as ⟨v419, s255, hinv255, h_v419⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v418 hinv254 s254 v418
    store_step with CtorSpec.eo_str_2eto_5fre.constant s255 hinv255 h64 as ⟨v420, s256, hinv256, h_v420⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 dropping hinv255 s255
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s256 _ _ rfl hinv256 h64 as ⟨v421, s257, hinv257, h_v421⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 h_v420 dropping hinv256 s256
    store_step with Store.apply_rep s257 v420 v421 _ _ hinv257 h64 h_v420 h_v421 (by ns_tac) (by ns_tac) as ⟨v422, s258, hinv258, h_v422⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 h_v419 dropping h_v420 h_v421 hinv257 s257 v420 v421
    step as ⟨e_v423, he_v423⟩
    store_step with Store.builtin_spec_eq s258 e_v423 (by rw [he_v423]; rfl) h_v419 h_v422 hinv258 h64 as ⟨v423, s259, hinv259, h_v423⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v419 h_v422 he_v423 hinv258 e_v423 s258 v419 v422
    step as ⟨e_v424, he_v424⟩
    store_step with Store.builtin_spec_not s259 e_v424 (by rw [he_v424]; rfl) h_v423 hinv259 h64 as ⟨v424, s260, hinv260, h_v424⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 h_v401 dropping h_v423 he_v424 hinv259 e_v424 s259 v423
    step as ⟨e_v425, he_v425⟩
    store_step with Store.builtin_spec_and s260 e_v425 (by rw [he_v425]; rfl) h_v401 h_v424 hinv260 h64 as ⟨v425, s261, hinv261, h_v425⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_v401 h_v424 he_v425 hinv260 e_v425 s260 v401 v424
    have h_ite_v450 := case_1_eo__24str_5fre_5fconsume_ite_v450 n ih s261 v425 a1 a0 hinv261 h64 (hG.rem hrem) h_v425 h_a1 h_a0 hn_a1 hn_a0
    store_step with h_ite_v450 as ⟨v450, s262, hinv262, h_v450⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v400 dropping h_ite_v450 h_v425 hinv261 s261 v425
    store_step with ih.eo__24re_5fflatten s262 v400 v450 _ _ hinv262 h64 (hG.rem hrem) h_v400 h_v450 as ⟨v451, s263, hinv263, h_v451⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping h_v400 h_v450 hinv262 s262 v400 v450
    store_step with CtorSpec.eo_str_2eto_5fre.constant s263 hinv263 h64 as ⟨v452, s264, hinv264, h_v452⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 dropping hinv263 s263
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s264 _ _ rfl hinv264 h64 as ⟨v453, s265, hinv265, h_v453⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 h_v452 dropping hinv264 s264
    store_step with Store.apply_rep s265 v452 v453 _ _ hinv265 h64 h_v452 h_v453 (by ns_tac) (by ns_tac) as ⟨v454, s266, hinv266, h_v454⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v451 dropping h_v452 h_v453 hinv265 s265 v452 v453
    store_step with ih.eo__24re_5frev_5fmap_5frev s266 v451 v454 _ _ hinv266 h64 (hG.rem hrem) h_v451 h_v454 as ⟨v455, s267, hinv267, h_v455⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 dropping h_v451 h_v454 hinv266 s266 v451 v454
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s267 hinv267 h64 as ⟨v456, s268, hinv268, h_v456⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 dropping hinv267 s267
    store_step with Store.literal_boolean_spec s268 false hinv268 h64 as ⟨v457, s269, hinv269, h_v457⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping hinv268 s268
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s269 hinv269 h64 as ⟨v458, s270, hinv270, h_v458⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping hinv269 s269
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s270 hinv270 h64 as ⟨v459, s271, hinv271, h_v459⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping hinv270 s270
    step as ⟨e_v460, he_v460⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s271 e_v460 (by rw [he_v460]; rfl) h_v459 h_a0 hinv271 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v460, s272, hinv272, h_v460⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping h_v459 he_v460 hinv271 e_v460 s271 v459
    store_step with ih.eo__24str_5fflatten s272 v460 _ hinv272 h64 (hG.rem hrem) h_v460 as ⟨v461, s273, hinv273, h_v461⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v458 dropping h_v460 hinv272 s272 v460
    step as ⟨e_v462, he_v462⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s273 e_v462 (by rw [he_v462]; rfl) h_v458 h_v461 hinv273 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v462, s274, hinv274, h_v462⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v458 h_v461 he_v462 hinv273 e_v462 s273 v458 v461
    store_step with Store.literal_boolean_spec s274 true hinv274 h64 as ⟨v463, s275, hinv275, h_v463⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping hinv274 s274
    store_step with ih.eo__24re_5fflatten s275 v463 a1 _ _ hinv275 h64 (hG.rem hrem) h_v463 h_a1 as ⟨v464, s276, hinv276, h_v464⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping h_v463 hinv275 s275 v463
    store_step with CtorSpec.eo_str_2eto_5fre.constant s276 hinv276 h64 as ⟨v465, s277, hinv277, h_v465⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 dropping hinv276 s276
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s277 _ _ rfl hinv277 h64 as ⟨v466, s278, hinv278, h_v466⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 h_v465 dropping hinv277 s277
    store_step with Store.apply_rep s278 v465 v466 _ _ hinv278 h64 h_v465 h_v466 (by ns_tac) (by ns_tac) as ⟨v467, s279, hinv279, h_v467⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v464 dropping h_v465 h_v466 hinv278 s278 v465 v466
    store_step with ih.eo__24re_5frev_5fmap_5frev s279 v464 v467 _ _ hinv279 h64 (hG.rem hrem) h_v464 h_v467 as ⟨v468, s280, hinv280, h_v468⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 dropping h_v464 h_v467 hinv279 s279 v464 v467
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s280 hinv280 h64 as ⟨v469, s281, hinv281, h_v469⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 dropping hinv280 s280
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s281 hinv281 h64 as ⟨v470, s282, hinv282, h_v470⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping hinv281 s281
    step as ⟨e_v471, he_v471⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s282 e_v471 (by rw [he_v471]; rfl) h_v470 h_a0 hinv282 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v471, s283, hinv283, h_v471⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping h_v470 he_v471 hinv282 e_v471 s282 v470
    store_step with ih.eo__24str_5fflatten s283 v471 _ hinv283 h64 (hG.rem hrem) h_v471 as ⟨v472, s284, hinv284, h_v472⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 h_v469 dropping h_v471 hinv283 s283 v471
    step as ⟨e_v473, he_v473⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s284 e_v473 (by rw [he_v473]; rfl) h_v469 h_v472 hinv284 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v473, s285, hinv285, h_v473⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v462 h_v468 dropping h_v469 h_v472 he_v473 hinv284 e_v473 s284 v469 v472
    store_step with ih.eo__24str_5fre_5fconsume_5frec s285 v462 v468 v473 _ _ _ hinv285 h64 (hG.rem hrem) h_v462 h_v468 h_v473 as ⟨v474, s286, hinv286, h_v474⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v462 h_v468 h_v473 hinv285 s285 v462 v468 v473
    store_step with ih.eo__24str_5fmembership_5fre s286 v474 _ hinv286 h64 (hG.rem hrem) h_v474 as ⟨v475, s287, hinv287, h_v475⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v474 hinv286 s286 v474
    store_step with CtorSpec.eo_str_2eto_5fre.constant s287 hinv287 h64 as ⟨v476, s288, hinv288, h_v476⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 dropping hinv287 s287
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s288 _ _ rfl hinv288 h64 as ⟨v477, s289, hinv289, h_v477⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 h_v476 dropping hinv288 s288
    store_step with Store.apply_rep s289 v476 v477 _ _ hinv289 h64 h_v476 h_v477 (by ns_tac) (by ns_tac) as ⟨v478, s290, hinv290, h_v478⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 h_v475 dropping h_v476 h_v477 hinv289 s289 v476 v477
    step as ⟨e_v479, he_v479⟩
    store_step with Store.builtin_spec_eq s290 e_v479 (by rw [he_v479]; rfl) h_v475 h_v478 hinv290 h64 as ⟨v479, s291, hinv291, h_v479⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v475 h_v478 he_v479 hinv290 e_v479 s290 v475 v478
    step as ⟨e_v480, he_v480⟩
    store_step with Store.builtin_spec_not s291 e_v480 (by rw [he_v480]; rfl) h_v479 hinv291 h64 as ⟨v480, s292, hinv292, h_v480⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 h_v457 dropping h_v479 he_v480 hinv291 e_v480 s291 v479
    step as ⟨e_v481, he_v481⟩
    store_step with Store.builtin_spec_and s292 e_v481 (by rw [he_v481]; rfl) h_v457 h_v480 hinv292 h64 as ⟨v481, s293, hinv293, h_v481⟩ growing hG carrying h_a0 h_a1 h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_v457 h_v480 he_v481 hinv292 e_v481 s292 v457 v480
    have h_ite_v505 := case_1_eo__24str_5fre_5fconsume_ite_v505 n ih s293 v481 a0 a1 hinv293 h64 (hG.rem hrem) h_v481 h_a0 h_a1 hn_a0 hn_a1
    store_step with h_ite_v505 as ⟨v505, s294, hinv294, h_v505⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 h_v456 dropping h_a0 h_a1 h_ite_v505 h_v481 hinv293 s293 v481
    step as ⟨e_v506, he_v506⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s294 e_v506 (by rw [he_v506]; rfl) h_v456 h_v505 hinv294 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v506, s295, hinv295, h_v506⟩ growing hG carrying h_v346 h_v347 h_v348 h_v399 h_v455 dropping h_v456 h_v505 he_v506 hinv294 e_v506 s294 v456 v505
    store_step with ih.eo__24str_5fre_5fconsume_5frec s295 v399 v455 v506 _ _ _ hinv295 h64 (hG.rem hrem) h_v399 h_v455 h_v506 as ⟨v507, s296, hinv296, h_v507⟩ growing hG carrying h_v346 h_v347 h_v348 dropping h_v399 h_v455 h_v506 hinv295 s295 v399 v455 v506
    store_step with ih.eo__24str_5fmembership_5fre s296 v507 _ hinv296 h64 (hG.rem hrem) h_v507 as ⟨v508, s297, hinv297, h_v508⟩ growing hG carrying h_v346 h_v347 h_v348 dropping h_v507 hinv296 s296 v507
    store_step with ih.eo__24re_5funflatten s297 v348 v508 _ _ hinv297 h64 (hG.rem hrem) h_v348 h_v508 as ⟨v509, s298, hinv298, h_v509⟩ growing hG carrying h_v346 h_v347 dropping h_v348 h_v508 hinv297 s297 v348 v508
    step as ⟨e_v510, he_v510⟩
    store_step with Store.builtin_spec_list_singleton_elim n ih.eo__24eo_5fis_5flist_5fnil s298 e_v510 (by rw [he_v510]; rfl) h_v347 h_v509 hinv298 h64 (hG.rem hrem) op_not_left_eo_re_2e_2b_2b op_nil_apply_eo_re_2e_2b_2b as ⟨v510, s299, hinv299, h_v510⟩ growing hG carrying h_v346 dropping h_v347 h_v509 he_v510 hinv298 e_v510 s298 v347 v509
    store_step with Store.apply_mk_rep s299 v346 v510 _ _ hinv299 h64 h_v346 h_v510 as ⟨v511, s300, hinv300, h_v511⟩ growing hG carrying dropping h_v346 h_v510 hinv299 s299 v346 v510
    ite_done hinv300 hG with (eo_ite_false_rep _ hx_181 h_v511)
  · ite_branch hbv_181
    ite_stuck hinv110 hG with hx_181

set_option maxHeartbeats 4170000 in
/-- A statement of case 1 of `$str_re_consume`, proved on its own (`lift_pass`). -/
theorem case_1_eo__24str_5fre_5fconsume_ite_v513 (n : Nat) (ih : Specs n) (s19 : Store) (v18 a0 a1 : Term) {x_v18 x_a0 x_a1 : Eo.Term}
    (hinv19 : s19.Inv) (h64 : Platform64) (hrem : s19.remaining ≤ n) (h_v18 : Represents.rep s19 v18 x_v18) (h_a0 : Represents.rep s19 a0 x_a0) (h_a1 : Represents.rep s19 a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    if_175_eo__24str_5fre_5fconsume s19 v18 a0 a1 ⦃ r s' => s'.Inv ∧ s19.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite x_v18 (Eo.Term.Boolean false) (Eo.__eo_ite (Eo.__eo_eq (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))) (Eo.Term.Boolean false)) (Eo.Term.Boolean false) (Eo.__eo_mk_apply (Eo.__eo_mk_apply (Eo.Term.UOp Eo.UserOp.str_in_re) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.str_concat) (__str_collect (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0)))))))))))) (Eo.__eo_list_singleton_elim (Eo.Term.UOp Eo.UserOp.re_concat) (__re_unflatten (Eo.Term.Boolean true) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (Eo.__eo_ite (Eo.__eo_and (Eo.Term.Boolean false) (Eo.__eo_not (Eo.__eo_eq (__str_membership_re (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__str_membership_str (__str_re_consume_rec (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))) (__re_rev_map_rev (__re_flatten (Eo.Term.Boolean true) x_a1) (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.str_to_re) (Eo.Term.String []))) (Eo.__eo_list_rev (Eo.Term.UOp Eo.UserOp.str_concat) (__str_flatten (Eo.__eo_list_singleton_intro (Eo.Term.UOp Eo.UserOp.str_concat) x_a0))))))))))))))
      | core.result.Result.Err _ => True ⦄div := by
  unfold if_175_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s19
  rcases Store.boolean_value_term h_v18 with ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩ | ⟨hx_19, hbv_19⟩
  · ite_branch hbv_19
    store_step with Store.literal_boolean_spec s19 false hinv19 h64 as ⟨v19, s20, hinv20, h_v19⟩ growing hG carrying h_a0 h_a1 dropping h_v18
    ite_done hinv20 hG with (eo_ite_true_rep _ hx_19 h_v19)
  · ite_branch hbv_19
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s19 hinv19 h64 as ⟨v20, s20, hinv20, h_v20⟩ growing hG carrying h_a0 h_a1 dropping h_v18
    store_step with Store.literal_boolean_spec s20 false hinv20 h64 as ⟨v21, s21, hinv21, h_v21⟩ growing hG carrying h_a0 h_a1 h_v20 dropping hinv20 s20
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s21 hinv21 h64 as ⟨v22, s22, hinv22, h_v22⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping hinv21 s21
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s22 hinv22 h64 as ⟨v23, s23, hinv23, h_v23⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping hinv22 s22
    step as ⟨e_v24, he_v24⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s23 e_v24 (by rw [he_v24]; rfl) h_v23 h_a0 hinv23 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v24, s24, hinv24, h_v24⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v23 he_v24 hinv23 e_v24 s23 v23
    store_step with ih.eo__24str_5fflatten s24 v24 _ hinv24 h64 (hG.rem hrem) h_v24 as ⟨v25, s25, hinv25, h_v25⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v22 dropping h_v24 hinv24 s24 v24
    step as ⟨e_v26, he_v26⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s25 e_v26 (by rw [he_v26]; rfl) h_v22 h_v25 hinv25 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v26, s26, hinv26, h_v26⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v22 h_v25 he_v26 hinv25 e_v26 s25 v22 v25
    store_step with Store.literal_boolean_spec s26 true hinv26 h64 as ⟨v27, s27, hinv27, h_v27⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping hinv26 s26
    store_step with ih.eo__24re_5fflatten s27 v27 a1 _ _ hinv27 h64 (hG.rem hrem) h_v27 h_a1 as ⟨v28, s28, hinv28, h_v28⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v27 hinv27 s27 v27
    store_step with CtorSpec.eo_str_2eto_5fre.constant s28 hinv28 h64 as ⟨v29, s29, hinv29, h_v29⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping hinv28 s28
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s29 _ _ rfl hinv29 h64 as ⟨v30, s30, hinv30, h_v30⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 h_v29 dropping hinv29 s29
    store_step with Store.apply_rep s30 v29 v30 _ _ hinv30 h64 h_v29 h_v30 (by ns_tac) (by ns_tac) as ⟨v31, s31, hinv31, h_v31⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v28 dropping h_v29 h_v30 hinv30 s30 v29 v30
    store_step with ih.eo__24re_5frev_5fmap_5frev s31 v28 v31 _ _ hinv31 h64 (hG.rem hrem) h_v28 h_v31 as ⟨v32, s32, hinv32, h_v32⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 dropping h_v28 h_v31 hinv31 s31 v28 v31
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s32 hinv32 h64 as ⟨v33, s33, hinv33, h_v33⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping hinv32 s32
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s33 hinv33 h64 as ⟨v34, s34, hinv34, h_v34⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping hinv33 s33
    step as ⟨e_v35, he_v35⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s34 e_v35 (by rw [he_v35]; rfl) h_v34 h_a0 hinv34 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v35, s35, hinv35, h_v35⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v34 he_v35 hinv34 e_v35 s34 v34
    store_step with ih.eo__24str_5fflatten s35 v35 _ hinv35 h64 (hG.rem hrem) h_v35 as ⟨v36, s36, hinv36, h_v36⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 h_v33 dropping h_v35 hinv35 s35 v35
    step as ⟨e_v37, he_v37⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s36 e_v37 (by rw [he_v37]; rfl) h_v33 h_v36 hinv36 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v37, s37, hinv37, h_v37⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v26 h_v32 dropping h_v33 h_v36 he_v37 hinv36 e_v37 s36 v33 v36
    store_step with ih.eo__24str_5fre_5fconsume_5frec s37 v26 v32 v37 _ _ _ hinv37 h64 (hG.rem hrem) h_v26 h_v32 h_v37 as ⟨v38, s38, hinv38, h_v38⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v26 h_v32 h_v37 hinv37 s37 v26 v32 v37
    store_step with ih.eo__24str_5fmembership_5fre s38 v38 _ hinv38 h64 (hG.rem hrem) h_v38 as ⟨v39, s39, hinv39, h_v39⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v38 hinv38 s38 v38
    store_step with CtorSpec.eo_str_2eto_5fre.constant s39 hinv39 h64 as ⟨v40, s40, hinv40, h_v40⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping hinv39 s39
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s40 _ _ rfl hinv40 h64 as ⟨v41, s41, hinv41, h_v41⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 h_v40 dropping hinv40 s40
    store_step with Store.apply_rep s41 v40 v41 _ _ hinv41 h64 h_v40 h_v41 (by ns_tac) (by ns_tac) as ⟨v42, s42, hinv42, h_v42⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 h_v39 dropping h_v40 h_v41 hinv41 s41 v40 v41
    step as ⟨e_v43, he_v43⟩
    store_step with Store.builtin_spec_eq s42 e_v43 (by rw [he_v43]; rfl) h_v39 h_v42 hinv42 h64 as ⟨v43, s43, hinv43, h_v43⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v39 h_v42 he_v43 hinv42 e_v43 s42 v39 v42
    step as ⟨e_v44, he_v44⟩
    store_step with Store.builtin_spec_not s43 e_v44 (by rw [he_v44]; rfl) h_v43 hinv43 h64 as ⟨v44, s44, hinv44, h_v44⟩ growing hG carrying h_a0 h_a1 h_v20 h_v21 dropping h_v43 he_v44 hinv43 e_v44 s43 v43
    step as ⟨e_v45, he_v45⟩
    store_step with Store.builtin_spec_and s44 e_v45 (by rw [he_v45]; rfl) h_v21 h_v44 hinv44 h64 as ⟨v45, s45, hinv45, h_v45⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v21 h_v44 he_v45 hinv44 e_v45 s44 v21 v44
    have h_ite_v69 := (show if_135_eo__24str_5fre_5fconsume s45 v45 a0 a1 ⦃ r s' => s'.Inv ∧ s45.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_135_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s45
      rcases Store.boolean_value_term h_v45 with ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩ | ⟨hx_46, hbv_46⟩
      · ite_branch hbv_46
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v46, s46, hinv46, h_v46⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 v45
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v47, s47, hinv47, h_v47⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping
        step as ⟨e_v48, he_v48⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v48 (by rw [he_v48]; rfl) h_v47 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v48, s48, hinv48, h_v48⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v47 he_v48 e_v48 v47
        store_step with ih.eo__24str_5fflatten s48 v48 _ hinv48 h64 (hG.rem hrem) h_v48 as ⟨v49, s49, hinv49, h_v49⟩ growing hG carrying h_a0 h_a1 h_v20 h_v46 dropping h_v48 v48
        step as ⟨e_v50, he_v50⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v50 (by rw [he_v50]; rfl) h_v46 h_v49 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v50, s50, hinv50, h_v50⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v46 h_v49 he_v50 e_v50 v46 v49
        ite_done hinv50 hG with (eo_ite_true_rep _ hx_46 h_v50)
      · ite_branch hbv_46
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s45 hinv45 h64 as ⟨v51, s46, hinv46, h_v51⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v45 v45
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s46 hinv46 h64 as ⟨v52, s47, hinv47, h_v52⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping
        step as ⟨e_v53, he_v53⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s47 e_v53 (by rw [he_v53]; rfl) h_v52 h_a0 hinv47 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v53, s48, hinv48, h_v53⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v52 he_v53 e_v53 v52
        store_step with ih.eo__24str_5fflatten s48 v53 _ hinv48 h64 (hG.rem hrem) h_v53 as ⟨v54, s49, hinv49, h_v54⟩ growing hG carrying h_a0 h_a1 h_v20 h_v51 dropping h_v53 v53
        step as ⟨e_v55, he_v55⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s49 e_v55 (by rw [he_v55]; rfl) h_v51 h_v54 hinv49 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v55, s50, hinv50, h_v55⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v51 h_v54 he_v55 e_v55 v51 v54
        store_step with Store.literal_boolean_spec s50 true hinv50 h64 as ⟨v56, s51, hinv51, h_v56⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping
        store_step with ih.eo__24re_5fflatten s51 v56 a1 _ _ hinv51 h64 (hG.rem hrem) h_v56 h_a1 as ⟨v57, s52, hinv52, h_v57⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v56 v56
        store_step with CtorSpec.eo_str_2eto_5fre.constant s52 hinv52 h64 as ⟨v58, s53, hinv53, h_v58⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s53 _ _ rfl hinv53 h64 as ⟨v59, s54, hinv54, h_v59⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 h_v58 dropping
        store_step with Store.apply_rep s54 v58 v59 _ _ hinv54 h64 h_v58 h_v59 (by ns_tac) (by ns_tac) as ⟨v60, s55, hinv55, h_v60⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v57 dropping h_v58 h_v59 v58 v59
        store_step with ih.eo__24re_5frev_5fmap_5frev s55 v57 v60 _ _ hinv55 h64 (hG.rem hrem) h_v57 h_v60 as ⟨v61, s56, hinv56, h_v61⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 dropping h_v57 h_v60 v57 v60
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s56 hinv56 h64 as ⟨v62, s57, hinv57, h_v62⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s57 hinv57 h64 as ⟨v63, s58, hinv58, h_v63⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping
        step as ⟨e_v64, he_v64⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s58 e_v64 (by rw [he_v64]; rfl) h_v63 h_a0 hinv58 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v64, s59, hinv59, h_v64⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v63 he_v64 e_v64 v63
        store_step with ih.eo__24str_5fflatten s59 v64 _ hinv59 h64 (hG.rem hrem) h_v64 as ⟨v65, s60, hinv60, h_v65⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 h_v62 dropping h_v64 v64
        step as ⟨e_v66, he_v66⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s60 e_v66 (by rw [he_v66]; rfl) h_v62 h_v65 hinv60 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v66, s61, hinv61, h_v66⟩ growing hG carrying h_a0 h_a1 h_v20 h_v55 h_v61 dropping h_v62 h_v65 he_v66 e_v66 v62 v65
        store_step with ih.eo__24str_5fre_5fconsume_5frec s61 v55 v61 v66 _ _ _ hinv61 h64 (hG.rem hrem) h_v55 h_v61 h_v66 as ⟨v67, s62, hinv62, h_v67⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v55 h_v61 h_v66 v55 v61 v66
        store_step with ih.eo__24str_5fmembership_5fstr s62 v67 _ hinv62 h64 (hG.rem hrem) h_v67 as ⟨v68, s63, hinv63, h_v68⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_v67 v67
        ite_done hinv63 hG with (eo_ite_false_rep _ hx_46 h_v68)
      · ite_branch hbv_46
        ite_stuck hinv45 hG with hx_46)
    store_step with h_ite_v69 as ⟨v69, s46, hinv46, h_v69⟩ growing hG carrying h_a0 h_a1 h_v20 dropping h_ite_v69 h_v45 hinv45 s45 v45
    step as ⟨e_v70, he_v70⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s46 e_v70 (by rw [he_v70]; rfl) h_v20 h_v69 hinv46 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v70, s47, hinv47, h_v70⟩ growing hG carrying h_a0 h_a1 dropping h_v20 h_v69 he_v70 hinv46 e_v70 s46 v20 v69
    store_step with Store.literal_boolean_spec s47 true hinv47 h64 as ⟨v71, s48, hinv48, h_v71⟩ growing hG carrying h_a0 h_a1 h_v70 dropping hinv47 s47
    store_step with Store.literal_boolean_spec s48 false hinv48 h64 as ⟨v72, s49, hinv49, h_v72⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping hinv48 s48
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s49 hinv49 h64 as ⟨v73, s50, hinv50, h_v73⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping hinv49 s49
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s50 hinv50 h64 as ⟨v74, s51, hinv51, h_v74⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping hinv50 s50
    step as ⟨e_v75, he_v75⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s51 e_v75 (by rw [he_v75]; rfl) h_v74 h_a0 hinv51 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v75, s52, hinv52, h_v75⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v74 he_v75 hinv51 e_v75 s51 v74
    store_step with ih.eo__24str_5fflatten s52 v75 _ hinv52 h64 (hG.rem hrem) h_v75 as ⟨v76, s53, hinv53, h_v76⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v73 dropping h_v75 hinv52 s52 v75
    step as ⟨e_v77, he_v77⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s53 e_v77 (by rw [he_v77]; rfl) h_v73 h_v76 hinv53 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v77, s54, hinv54, h_v77⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v73 h_v76 he_v77 hinv53 e_v77 s53 v73 v76
    store_step with Store.literal_boolean_spec s54 true hinv54 h64 as ⟨v78, s55, hinv55, h_v78⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping hinv54 s54
    store_step with ih.eo__24re_5fflatten s55 v78 a1 _ _ hinv55 h64 (hG.rem hrem) h_v78 h_a1 as ⟨v79, s56, hinv56, h_v79⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v78 hinv55 s55 v78
    store_step with CtorSpec.eo_str_2eto_5fre.constant s56 hinv56 h64 as ⟨v80, s57, hinv57, h_v80⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping hinv56 s56
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s57 _ _ rfl hinv57 h64 as ⟨v81, s58, hinv58, h_v81⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 h_v80 dropping hinv57 s57
    store_step with Store.apply_rep s58 v80 v81 _ _ hinv58 h64 h_v80 h_v81 (by ns_tac) (by ns_tac) as ⟨v82, s59, hinv59, h_v82⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v79 dropping h_v80 h_v81 hinv58 s58 v80 v81
    store_step with ih.eo__24re_5frev_5fmap_5frev s59 v79 v82 _ _ hinv59 h64 (hG.rem hrem) h_v79 h_v82 as ⟨v83, s60, hinv60, h_v83⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 dropping h_v79 h_v82 hinv59 s59 v79 v82
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s60 hinv60 h64 as ⟨v84, s61, hinv61, h_v84⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping hinv60 s60
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s61 hinv61 h64 as ⟨v85, s62, hinv62, h_v85⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping hinv61 s61
    step as ⟨e_v86, he_v86⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s62 e_v86 (by rw [he_v86]; rfl) h_v85 h_a0 hinv62 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v86, s63, hinv63, h_v86⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v85 he_v86 hinv62 e_v86 s62 v85
    store_step with ih.eo__24str_5fflatten s63 v86 _ hinv63 h64 (hG.rem hrem) h_v86 as ⟨v87, s64, hinv64, h_v87⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 h_v84 dropping h_v86 hinv63 s63 v86
    step as ⟨e_v88, he_v88⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s64 e_v88 (by rw [he_v88]; rfl) h_v84 h_v87 hinv64 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v88, s65, hinv65, h_v88⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v77 h_v83 dropping h_v84 h_v87 he_v88 hinv64 e_v88 s64 v84 v87
    store_step with ih.eo__24str_5fre_5fconsume_5frec s65 v77 v83 v88 _ _ _ hinv65 h64 (hG.rem hrem) h_v77 h_v83 h_v88 as ⟨v89, s66, hinv66, h_v89⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v77 h_v83 h_v88 hinv65 s65 v77 v83 v88
    store_step with ih.eo__24str_5fmembership_5fre s66 v89 _ hinv66 h64 (hG.rem hrem) h_v89 as ⟨v90, s67, hinv67, h_v90⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v89 hinv66 s66 v89
    store_step with CtorSpec.eo_str_2eto_5fre.constant s67 hinv67 h64 as ⟨v91, s68, hinv68, h_v91⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping hinv67 s67
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s68 _ _ rfl hinv68 h64 as ⟨v92, s69, hinv69, h_v92⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 h_v91 dropping hinv68 s68
    store_step with Store.apply_rep s69 v91 v92 _ _ hinv69 h64 h_v91 h_v92 (by ns_tac) (by ns_tac) as ⟨v93, s70, hinv70, h_v93⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 h_v90 dropping h_v91 h_v92 hinv69 s69 v91 v92
    step as ⟨e_v94, he_v94⟩
    store_step with Store.builtin_spec_eq s70 e_v94 (by rw [he_v94]; rfl) h_v90 h_v93 hinv70 h64 as ⟨v94, s71, hinv71, h_v94⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v90 h_v93 he_v94 hinv70 e_v94 s70 v90 v93
    step as ⟨e_v95, he_v95⟩
    store_step with Store.builtin_spec_not s71 e_v95 (by rw [he_v95]; rfl) h_v94 hinv71 h64 as ⟨v95, s72, hinv72, h_v95⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 h_v72 dropping h_v94 he_v95 hinv71 e_v95 s71 v94
    step as ⟨e_v96, he_v96⟩
    store_step with Store.builtin_spec_and s72 e_v96 (by rw [he_v96]; rfl) h_v72 h_v95 hinv72 h64 as ⟨v96, s73, hinv73, h_v96⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_v72 h_v95 he_v96 hinv72 e_v96 s72 v72 v95
    have h_ite_v121 := case_1_eo__24str_5fre_5fconsume_ite_v121 n ih s73 v96 a1 a0 hinv73 h64 (hG.rem hrem) h_v96 h_a1 h_a0 hn_a1 hn_a0
    store_step with h_ite_v121 as ⟨v121, s74, hinv74, h_v121⟩ growing hG carrying h_a0 h_a1 h_v70 h_v71 dropping h_ite_v121 h_v96 hinv73 s73 v96
    store_step with ih.eo__24re_5fflatten s74 v71 v121 _ _ hinv74 h64 (hG.rem hrem) h_v71 h_v121 as ⟨v122, s75, hinv75, h_v122⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v121 h_v71 hinv74 s74 v121 v71
    store_step with CtorSpec.eo_str_2eto_5fre.constant s75 hinv75 h64 as ⟨v123, s76, hinv76, h_v123⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping hinv75 s75
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s76 _ _ rfl hinv76 h64 as ⟨v124, s77, hinv77, h_v124⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 h_v123 dropping hinv76 s76
    store_step with Store.apply_rep s77 v123 v124 _ _ hinv77 h64 h_v123 h_v124 (by ns_tac) (by ns_tac) as ⟨v125, s78, hinv78, h_v125⟩ growing hG carrying h_a0 h_a1 h_v70 h_v122 dropping h_v123 h_v124 hinv77 s77 v123 v124
    store_step with ih.eo__24re_5frev_5fmap_5frev s78 v122 v125 _ _ hinv78 h64 (hG.rem hrem) h_v122 h_v125 as ⟨v126, s79, hinv79, h_v126⟩ growing hG carrying h_a0 h_a1 h_v70 dropping h_v122 h_v125 hinv78 s78 v122 v125
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s79 hinv79 h64 as ⟨v127, s80, hinv80, h_v127⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping hinv79 s79
    store_step with Store.literal_boolean_spec s80 false hinv80 h64 as ⟨v128, s81, hinv81, h_v128⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping hinv80 s80
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s81 hinv81 h64 as ⟨v129, s82, hinv82, h_v129⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping hinv81 s81
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s82 hinv82 h64 as ⟨v130, s83, hinv83, h_v130⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping hinv82 s82
    step as ⟨e_v131, he_v131⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s83 e_v131 (by rw [he_v131]; rfl) h_v130 h_a0 hinv83 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v131, s84, hinv84, h_v131⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v130 he_v131 hinv83 e_v131 s83 v130
    store_step with ih.eo__24str_5fflatten s84 v131 _ hinv84 h64 (hG.rem hrem) h_v131 as ⟨v132, s85, hinv85, h_v132⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v129 dropping h_v131 hinv84 s84 v131
    step as ⟨e_v133, he_v133⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s85 e_v133 (by rw [he_v133]; rfl) h_v129 h_v132 hinv85 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v133, s86, hinv86, h_v133⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v129 h_v132 he_v133 hinv85 e_v133 s85 v129 v132
    store_step with Store.literal_boolean_spec s86 true hinv86 h64 as ⟨v134, s87, hinv87, h_v134⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping hinv86 s86
    store_step with ih.eo__24re_5fflatten s87 v134 a1 _ _ hinv87 h64 (hG.rem hrem) h_v134 h_a1 as ⟨v135, s88, hinv88, h_v135⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v134 hinv87 s87 v134
    store_step with CtorSpec.eo_str_2eto_5fre.constant s88 hinv88 h64 as ⟨v136, s89, hinv89, h_v136⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping hinv88 s88
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s89 _ _ rfl hinv89 h64 as ⟨v137, s90, hinv90, h_v137⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 h_v136 dropping hinv89 s89
    store_step with Store.apply_rep s90 v136 v137 _ _ hinv90 h64 h_v136 h_v137 (by ns_tac) (by ns_tac) as ⟨v138, s91, hinv91, h_v138⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v135 dropping h_v136 h_v137 hinv90 s90 v136 v137
    store_step with ih.eo__24re_5frev_5fmap_5frev s91 v135 v138 _ _ hinv91 h64 (hG.rem hrem) h_v135 h_v138 as ⟨v139, s92, hinv92, h_v139⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 dropping h_v135 h_v138 hinv91 s91 v135 v138
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s92 hinv92 h64 as ⟨v140, s93, hinv93, h_v140⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping hinv92 s92
    store_step with CtorSpec.eo_str_2e_2b_2b.constant s93 hinv93 h64 as ⟨v141, s94, hinv94, h_v141⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping hinv93 s93
    step as ⟨e_v142, he_v142⟩
    store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s94 e_v142 (by rw [he_v142]; rfl) h_v141 h_a0 hinv94 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v142, s95, hinv95, h_v142⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v141 he_v142 hinv94 e_v142 s94 v141
    store_step with ih.eo__24str_5fflatten s95 v142 _ hinv95 h64 (hG.rem hrem) h_v142 as ⟨v143, s96, hinv96, h_v143⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 h_v140 dropping h_v142 hinv95 s95 v142
    step as ⟨e_v144, he_v144⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s96 e_v144 (by rw [he_v144]; rfl) h_v140 h_v143 hinv96 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v144, s97, hinv97, h_v144⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v133 h_v139 dropping h_v140 h_v143 he_v144 hinv96 e_v144 s96 v140 v143
    store_step with ih.eo__24str_5fre_5fconsume_5frec s97 v133 v139 v144 _ _ _ hinv97 h64 (hG.rem hrem) h_v133 h_v139 h_v144 as ⟨v145, s98, hinv98, h_v145⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v133 h_v139 h_v144 hinv97 s97 v133 v139 v144
    store_step with ih.eo__24str_5fmembership_5fre s98 v145 _ hinv98 h64 (hG.rem hrem) h_v145 as ⟨v146, s99, hinv99, h_v146⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v145 hinv98 s98 v145
    store_step with CtorSpec.eo_str_2eto_5fre.constant s99 hinv99 h64 as ⟨v147, s100, hinv100, h_v147⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping hinv99 s99
    try simp only [eostring.EoString.from_code_points, Std.bind_ok]
    store_step with Store.literal_str_vec_spec s100 _ _ rfl hinv100 h64 as ⟨v148, s101, hinv101, h_v148⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 h_v147 dropping hinv100 s100
    store_step with Store.apply_rep s101 v147 v148 _ _ hinv101 h64 h_v147 h_v148 (by ns_tac) (by ns_tac) as ⟨v149, s102, hinv102, h_v149⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 h_v146 dropping h_v147 h_v148 hinv101 s101 v147 v148
    step as ⟨e_v150, he_v150⟩
    store_step with Store.builtin_spec_eq s102 e_v150 (by rw [he_v150]; rfl) h_v146 h_v149 hinv102 h64 as ⟨v150, s103, hinv103, h_v150⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v146 h_v149 he_v150 hinv102 e_v150 s102 v146 v149
    step as ⟨e_v151, he_v151⟩
    store_step with Store.builtin_spec_not s103 e_v151 (by rw [he_v151]; rfl) h_v150 hinv103 h64 as ⟨v151, s104, hinv104, h_v151⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v128 dropping h_v150 he_v151 hinv103 e_v151 s103 v150
    step as ⟨e_v152, he_v152⟩
    store_step with Store.builtin_spec_and s104 e_v152 (by rw [he_v152]; rfl) h_v128 h_v151 hinv104 h64 as ⟨v152, s105, hinv105, h_v152⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v128 h_v151 he_v152 hinv104 e_v152 s104 v128 v151
    have h_ite_v176 := (show if_139_eo__24str_5fre_5fconsume s105 v152 a0 a1 ⦃ r s' => s'.Inv ∧ s105.Grows s' ∧ match r with | core.result.Result.Ok t => Represents.rep s' t (Eo.__eo_ite _ _ _) | core.result.Result.Err _ => True ⦄div from by
      unfold if_139_eo__24str_5fre_5fconsume
      have hrem := (hG.rem hrem)
      have hG := Store.Grows.refl s105
      rcases Store.boolean_value_term h_v152 with ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩ | ⟨hx_153, hbv_153⟩
      · ite_branch hbv_153
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v153, s106, hinv106, h_v153⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 v152
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v154, s107, hinv107, h_v154⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping
        step as ⟨e_v155, he_v155⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v155 (by rw [he_v155]; rfl) h_v154 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v155, s108, hinv108, h_v155⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v154 he_v155 e_v155 v154
        store_step with ih.eo__24str_5fflatten s108 v155 _ hinv108 h64 (hG.rem hrem) h_v155 as ⟨v156, s109, hinv109, h_v156⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v153 dropping h_v155 v155
        step as ⟨e_v157, he_v157⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v157 (by rw [he_v157]; rfl) h_v153 h_v156 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v157, s110, hinv110, h_v157⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v153 h_v156 he_v157 e_v157 v153 v156
        ite_done hinv110 hG with (eo_ite_true_rep _ hx_153 h_v157)
      · ite_branch hbv_153
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s105 hinv105 h64 as ⟨v158, s106, hinv106, h_v158⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v152 v152
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s106 hinv106 h64 as ⟨v159, s107, hinv107, h_v159⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping
        step as ⟨e_v160, he_v160⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s107 e_v160 (by rw [he_v160]; rfl) h_v159 h_a0 hinv107 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v160, s108, hinv108, h_v160⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v159 he_v160 e_v160 v159
        store_step with ih.eo__24str_5fflatten s108 v160 _ hinv108 h64 (hG.rem hrem) h_v160 as ⟨v161, s109, hinv109, h_v161⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v158 dropping h_v160 v160
        step as ⟨e_v162, he_v162⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s109 e_v162 (by rw [he_v162]; rfl) h_v158 h_v161 hinv109 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v162, s110, hinv110, h_v162⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v158 h_v161 he_v162 e_v162 v158 v161
        store_step with Store.literal_boolean_spec s110 true hinv110 h64 as ⟨v163, s111, hinv111, h_v163⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping
        store_step with ih.eo__24re_5fflatten s111 v163 a1 _ _ hinv111 h64 (hG.rem hrem) h_v163 h_a1 as ⟨v164, s112, hinv112, h_v164⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v163 v163
        store_step with CtorSpec.eo_str_2eto_5fre.constant s112 hinv112 h64 as ⟨v165, s113, hinv113, h_v165⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping hinv112 s112
        try simp only [eostring.EoString.from_code_points, Std.bind_ok]
        store_step with Store.literal_str_vec_spec s113 _ _ rfl hinv113 h64 as ⟨v166, s114, hinv114, h_v166⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 h_v165 dropping hinv113 s113
        store_step with Store.apply_rep s114 v165 v166 _ _ hinv114 h64 h_v165 h_v166 (by ns_tac) (by ns_tac) as ⟨v167, s115, hinv115, h_v167⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v164 dropping h_v165 h_v166 hinv114 s114 v165 v166
        store_step with ih.eo__24re_5frev_5fmap_5frev s115 v164 v167 _ _ hinv115 h64 (hG.rem hrem) h_v164 h_v167 as ⟨v168, s116, hinv116, h_v168⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 dropping h_v164 h_v167 hinv115 s115 v164 v167
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s116 hinv116 h64 as ⟨v169, s117, hinv117, h_v169⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping hinv116 s116
        store_step with CtorSpec.eo_str_2e_2b_2b.constant s117 hinv117 h64 as ⟨v170, s118, hinv118, h_v170⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping hinv117 s117
        step as ⟨e_v171, he_v171⟩
        store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s118 e_v171 (by rw [he_v171]; rfl) h_v170 h_a0 hinv118 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v171, s119, hinv119, h_v171⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v170 he_v171 hinv118 e_v171 s118 v170
        store_step with ih.eo__24str_5fflatten s119 v171 _ hinv119 h64 (hG.rem hrem) h_v171 as ⟨v172, s120, hinv120, h_v172⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 h_v169 dropping h_v171 hinv119 s119 v171
        step as ⟨e_v173, he_v173⟩
        store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s120 e_v173 (by rw [he_v173]; rfl) h_v169 h_v172 hinv120 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v173, s121, hinv121, h_v173⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 h_v162 h_v168 dropping h_v169 h_v172 he_v173 hinv120 e_v173 s120 v169 v172
        store_step with ih.eo__24str_5fre_5fconsume_5frec s121 v162 v168 v173 _ _ _ hinv121 h64 (hG.rem hrem) h_v162 h_v168 h_v173 as ⟨v174, s122, hinv122, h_v174⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v162 h_v168 h_v173 hinv121 s121 v162 v168 v173
        store_step with ih.eo__24str_5fmembership_5fstr s122 v174 _ hinv122 h64 (hG.rem hrem) h_v174 as ⟨v175, s123, hinv123, h_v175⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_v174 hinv122 s122 v174
        ite_done hinv123 hG with (eo_ite_false_rep _ hx_153 h_v175)
      · ite_branch hbv_153
        ite_stuck hinv105 hG with hx_153)
    store_step with h_ite_v176 as ⟨v176, s106, hinv106, h_v176⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 h_v127 dropping h_ite_v176 h_v152 hinv105 s105 v152
    step as ⟨e_v177, he_v177⟩
    store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s106 e_v177 (by rw [he_v177]; rfl) h_v127 h_v176 hinv106 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v177, s107, hinv107, h_v177⟩ growing hG carrying h_a0 h_a1 h_v70 h_v126 dropping h_v127 h_v176 he_v177 hinv106 e_v177 s106 v127 v176
    store_step with ih.eo__24str_5fre_5fconsume_5frec s107 v70 v126 v177 _ _ _ hinv107 h64 (hG.rem hrem) h_v70 h_v126 h_v177 as ⟨v178, s108, hinv108, h_v178⟩ growing hG carrying h_a0 h_a1 dropping h_v126 h_v177 h_v70 hinv107 s107 v126 v177 v70
    store_step with Store.literal_boolean_spec s108 false hinv108 h64 as ⟨v179, s109, hinv109, h_v179⟩ growing hG carrying h_a0 h_a1 h_v178 dropping hinv108 s108
    step as ⟨e_v180, he_v180⟩
    store_step with Store.builtin_spec_eq s109 e_v180 (by rw [he_v180]; rfl) h_v178 h_v179 hinv109 h64 as ⟨v180, s110, hinv110, h_v180⟩ growing hG carrying h_a0 h_a1 dropping h_v178 h_v179 he_v180 hinv109 e_v180 s109 v178 v179
    have h_ite_v512 := case_1_eo__24str_5fre_5fconsume_ite_v512 n ih s110 v180 a0 a1 hinv110 h64 (hG.rem hrem) h_v180 h_a0 h_a1 hn_a0 hn_a1
    store_step with h_ite_v512 as ⟨v512, s111, hinv111, h_v512⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v512 h_v180 hinv110 s110 v180
    ite_done hinv111 hG with (eo_ite_false_rep _ hx_19 h_v512)
  · ite_branch hbv_19
    ite_stuck hinv19 hG with hx_19

theorem case_1_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) (hn_a0 : x_a0 ≠ Eo.Term.Stuck) (hn_a1 : x_a1 ≠ Eo.Term.Stuck) :
    case_1_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok (some t) =>
        ∃ res, EoCases.__str_re_consume.case_1 x_a0 x_a1 = some res ∧ Represents.rep s' t res
      | core.result.Result.Ok none => EoCases.__str_re_consume.case_1 x_a0 x_a1 = none
      | core.result.Result.Err _ => True ⦄div := by
  unfold case_1_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s hinv h64 as ⟨v0, s1, hinv1, h_v0⟩ growing hG carrying h_a0 h_a1 dropping
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s1 hinv1 h64 as ⟨v1, s2, hinv2, h_v1⟩ growing hG carrying h_a0 h_a1 h_v0 dropping hinv1 s1
  step as ⟨e_v2, he_v2⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s2 e_v2 (by rw [he_v2]; rfl) h_v1 h_a0 hinv2 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v2, s3, hinv3, h_v2⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v1 he_v2 hinv2 e_v2 s2 v1
  store_step with ih.eo__24str_5fflatten s3 v2 _ hinv3 h64 (hG.rem hrem) h_v2 as ⟨v3, s4, hinv4, h_v3⟩ growing hG carrying h_a0 h_a1 h_v0 dropping h_v2 hinv3 s3 v2
  step as ⟨e_v4, he_v4⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s4 e_v4 (by rw [he_v4]; rfl) h_v0 h_v3 hinv4 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v4, s5, hinv5, h_v4⟩ growing hG carrying h_a0 h_a1 dropping h_v0 h_v3 he_v4 hinv4 e_v4 s4 v0 v3
  store_step with Store.literal_boolean_spec s5 true hinv5 h64 as ⟨v5, s6, hinv6, h_v5⟩ growing hG carrying h_a0 h_a1 h_v4 dropping hinv5 s5
  store_step with ih.eo__24re_5fflatten s6 v5 a1 _ _ hinv6 h64 (hG.rem hrem) h_v5 h_a1 as ⟨v6, s7, hinv7, h_v6⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v5 hinv6 s6 v5
  store_step with CtorSpec.eo_str_2eto_5fre.constant s7 hinv7 h64 as ⟨v7, s8, hinv8, h_v7⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping hinv7 s7
  try simp only [eostring.EoString.from_code_points, Std.bind_ok]
  store_step with Store.literal_str_vec_spec s8 _ _ rfl hinv8 h64 as ⟨v8, s9, hinv9, h_v8⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 h_v7 dropping hinv8 s8
  store_step with Store.apply_rep s9 v7 v8 _ _ hinv9 h64 h_v7 h_v8 (by ns_tac) (by ns_tac) as ⟨v9, s10, hinv10, h_v9⟩ growing hG carrying h_a0 h_a1 h_v4 h_v6 dropping h_v7 h_v8 hinv9 s9 v7 v8
  store_step with ih.eo__24re_5frev_5fmap_5frev s10 v6 v9 _ _ hinv10 h64 (hG.rem hrem) h_v6 h_v9 as ⟨v10, s11, hinv11, h_v10⟩ growing hG carrying h_a0 h_a1 h_v4 dropping h_v6 h_v9 hinv10 s10 v6 v9
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s11 hinv11 h64 as ⟨v11, s12, hinv12, h_v11⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping hinv11 s11
  store_step with CtorSpec.eo_str_2e_2b_2b.constant s12 hinv12 h64 as ⟨v12, s13, hinv13, h_v12⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping hinv12 s12
  step as ⟨e_v13, he_v13⟩
  store_step with Store.builtin_spec_list_singleton_intro n ih.eo__24eo_5fis_5flist_5fnil ih.eo__24eo_5ftypeof ih.eo__24eo_5fnil s13 e_v13 (by rw [he_v13]; rfl) h_v12 h_a0 hinv13 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b op_nil_self_eo_str_2e_2b_2b as ⟨v13, s14, hinv14, h_v13⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v12 he_v13 hinv13 e_v13 s13 v12
  store_step with ih.eo__24str_5fflatten s14 v13 _ hinv14 h64 (hG.rem hrem) h_v13 as ⟨v14, s15, hinv15, h_v14⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 h_v11 dropping h_v13 hinv14 s14 v13
  step as ⟨e_v15, he_v15⟩
  store_step with Store.builtin_spec_list_rev n ih.eo__24eo_5fis_5flist_5fnil s15 e_v15 (by rw [he_v15]; rfl) h_v11 h_v14 hinv15 h64 (hG.rem hrem) op_not_left_eo_str_2e_2b_2b as ⟨v15, s16, hinv16, h_v15⟩ growing hG carrying h_a0 h_a1 h_v4 h_v10 dropping h_v11 h_v14 he_v15 hinv15 e_v15 s15 v11 v14
  store_step with ih.eo__24str_5fre_5fconsume_5frec s16 v4 v10 v15 _ _ _ hinv16 h64 (hG.rem hrem) h_v4 h_v10 h_v15 as ⟨v16, s17, hinv17, h_v16⟩ growing hG carrying h_a0 h_a1 dropping h_v10 h_v15 h_v4 hinv16 s16 v10 v15 v4
  store_step with Store.literal_boolean_spec s17 false hinv17 h64 as ⟨v17, s18, hinv18, h_v17⟩ growing hG carrying h_a0 h_a1 h_v16 dropping hinv17 s17
  step as ⟨e_v18, he_v18⟩
  store_step with Store.builtin_spec_eq s18 e_v18 (by rw [he_v18]; rfl) h_v16 h_v17 hinv18 h64 as ⟨v18, s19, hinv19, h_v18⟩ growing hG carrying h_a0 h_a1 dropping h_v16 h_v17 he_v18 hinv18 e_v18 s18 v16 v17
  have h_ite_v513 := case_1_eo__24str_5fre_5fconsume_ite_v513 n ih s19 v18 a0 a1 hinv19 h64 (hG.rem hrem) h_v18 h_a0 h_a1 hn_a0 hn_a1
  store_step with h_ite_v513 as ⟨v513, s20, hinv20, h_v513⟩ growing hG carrying dropping h_a0 h_a1 h_ite_v513 h_v18 hinv19 s19 v18
  case_done hinv20 hG with h_v513 in EoCases.__str_re_consume.case_1 using hn_a0 hn_a1

/-- logos's `__str_re_consume` is what the generated body does: the tests for the stuck term,
then the first case that answers. -/
theorem eo__24str_5fre_5fconsume.rust_eq (x_a0 : _) (x_a1 : _) (hw_a0 : Valid.valid x_a0) (hw_a1 : Valid.valid x_a1) :
    __str_re_consume x_a0 x_a1 =
      (if x_a0 = Eo.Term.Stuck then HasStuck.stuck else if x_a1 = Eo.Term.Stuck then HasStuck.stuck else firstSome [EoCases.__str_re_consume.case_0 x_a0 x_a1, EoCases.__str_re_consume.case_1 x_a0 x_a1] HasStuck.stuck) := by
  conv => lhs; unfold __str_re_consume
  unfold EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1
  logos_eq

theorem body_eo__24str_5fre_5fconsume_spec (n : Nat) (ih : Specs n) (s : Store) (a0 a1 : Term) (x_a0 : _) (x_a1 : _)
    (hinv : s.Inv) (h64 : Platform64) (hrem : s.remaining ≤ n) (h_a0 : Represents.rep s a0 x_a0) (h_a1 : Represents.rep s a1 x_a1) :
    body_eo__24str_5fre_5fconsume s a0 a1 ⦃ r s' => s'.Inv ∧ s.Grows s' ∧
      match r with
      | core.result.Result.Ok t => Represents.rep s' t (__str_re_consume x_a0 x_a1)
      | core.result.Result.Err _ => True ⦄div := by
  rw [eo__24str_5fre_5fconsume.rust_eq x_a0 x_a1 (by valid_tac hinv h_a0) (by valid_tac hinv h_a1)]
  unfold body_eo__24str_5fre_5fconsume
  have hG := Store.Grows.refl s
  stuck_check h_a0 : x_a0 as hn_a0 else hinv hG
  stuck_check h_a1 : x_a1 as hn_a1 else hinv hG
  case_step with case_0_eo__24str_5fre_5fconsume_spec n ih s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1 hn_a0 hn_a1
    as ⟨s1, hinv1, hc0⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1
  case_step with case_1_eo__24str_5fre_5fconsume_spec n ih s1 a0 a1 x_a0 x_a1 hinv1 h64 (hG.rem hrem) h_a0 h_a1 hn_a0 hn_a1
    as ⟨s2, hinv2, hc1⟩ growing hG carrying h_a0 h_a1 using hn_a0 hn_a1 hc0
  body_stuck hinv2 hG using hn_a0 hn_a1 hc0 hc1 in EoCases.__str_re_consume.case_0 EoCases.__str_re_consume.case_1

theorem eo__24str_5fre_5fconsume_spec (n : Nat) (ih : ∀ m < n, Specs m) : eo__24str_5fre_5fconsume.Spec n := by
  intro s a0 a1 x_a0 x_a1 hinv h64 hrem h_a0 h_a1
  unfold eo__24str_5fre_5fconsume
  apply WP.dspec_mono (Store.framed s hinv hrem
    (fun s1 => body_eo__24str_5fre_5fconsume s1 a0 a1) (fun s' t => Represents.rep s' t (__str_re_consume x_a0 x_a1))
    (by intro _ _ _ hn h; congr_one h hn)
    (fun s1 m hinv1 hn hm hrem1 => by
      spec_exact body_eo__24str_5fre_5fconsume_spec m (ih m hm) s1 a0 a1 x_a0 x_a1 hinv1 h64 hrem1 (by congr_one h_a0 hn) (by congr_one h_a1 hn)))
  rintro ⟨r, s'⟩ h
  cases r <;> simpa [WP.uncurry'_pair] using h

end pathos_compiled_checker
