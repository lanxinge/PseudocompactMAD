import PseudocompactMAD.Orthogonal
import YesMetaZFC.SetTheory.Card.CantorBernstein

/-! # 小于界数的整列截断 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_events_d / md_events_m[𝒞] (ω f g) in M using I :=
  ⟪∃ k ∈ ω, ∀ n ∈ ω, k ∈ n → ∀ u v,
    Formula.satisfies_orderedPairMem_iff(n, u, f) →
    Formula.satisfies_orderedPairMem_iff(n, v, g) → u ⊆ v⟫

set_predicate Md_bbound_d / md_bbound_m[𝒞] (ω A) in M using I :=
  ⟪∃ g, Formula.satisfies_isFunctionFromTo_iff(g, ω, ω) ∧ ∀ f ∈ A, Md_events_d(ω, f, g)⟫

set_predicate Md_fam_fun_d / md_fam_fun_m[𝒞] (ω A) in M using I :=
  ⟪∀ f ∈ A, Formula.satisfies_isFunctionFromTo_iff(f, ω, ω)⟫

/-- 界数是所有无界函数族基数中的最小者。 -/
set_predicate Md_bnumber_d / md_bnumber_m[𝒞] (ω b) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(b) ∧
    (∃ A, Md_fam_fun_d(ω, A) ∧ ¬ Md_bbound_d(ω, A) ∧ Formula.satisfies_equinumerous_iff(b, A)) ∧
    ∀ A, Md_fam_fun_d(ω, A) → ¬ Md_bbound_d(ω, A) → Formula.satisfies_cardinalLessOrEqual_iff(b, A)⟫

/-- 界数以下的局部用法，适用于任何由 A 编号的实际函数族。 -/
set_predicate Md_lt_b_d / md_lt_b_m[𝒞] (ω A) in M using I :=
  ⟪∀ W, Formula.satisfies_cardinalLessOrEqual_iff(W, A) →
    Md_fam_fun_d(ω, W) → Md_bbound_d(ω, W)⟫

theorem md_lt_b_of_card_l (h : M.Models ZF) {ω b A : M.Domain}
    (bnum : Md_bnumber_d I ω b) (ab : M.CardinalLess I A b) : Md_lt_b_d I ω A := by
  intro W wa fw
  apply Classical.byContradiction
  intro no
  exact ab.2 (ZF.equinumerous_of_cardinalLessOrEqual h I ab.1
    (md_le_trans_l I h (bnum.2.2 W fw no) wa))

theorem md_lt_b_sub_l (h : M.Models ZF) {ω A B : M.Domain}
    (b : Md_lt_b_d I ω B) (ab : M.CardinalLessOrEqual I A B) : Md_lt_b_d I ω A :=
  fun W w fw => b W (md_le_trans_l I h w ab) fw

private set_predicate Md_row_bound_d / md_row_bound_m[𝒞] (R e j b) in M using I :=
  ⟪∀ Q, Formula.satisfies_orderedPairMem_iff(j, Q, R) →
    ∀ x ∈ Q, x ∈ e → x ∈ b⟫

private set_predicate Md_bound_if_d / md_bound_if_m[𝒞] (ω R e j b) in M using I :=
  ⟪(∃ v ∈ ω, Md_row_bound_d(R, e, j, v)) → Md_row_bound_d(R, e, j, b)⟫

private set_predicate Md_bound_column_d / md_bound_column_m[𝒞] (ω R e f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, ω, ω) ∧
    ∀ j b, Formula.satisfies_orderedPairMem_iff(j, b, f) → Md_bound_if_d(ω, R, e, j, b)⟫

/-- 同时支配每个成员的截断列。某行只有在交集有界时才参与截断。 -/
theorem md_row_sweep_l (Z : M.Models ZFC) {ω E R : M.Domain}
    (hω : M.IsOmega ω) (small : Md_lt_b_d I ω E) (r : M.IsSetFunction I R) :
    ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ e, M.mem e E → ∃ k, M.mem k ω ∧
      ∀ n Q b, M.mem k n → M.PairMember I n Q R → M.PairMember I n b g →
        Md_orth_d ω Q e → ∀ x, M.mem x Q → M.mem x e → M.mem x b := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 2 := {code := closedₛ md_bound_column_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push R
  have sat e f : φ.denote η e f ↔ Md_bound_column_d I ω R e f :=
    readₛ md_bound_column_sat_l I h.1 ..
  obtain ⟨_,F,f,ff⟩ := ZFC.collect_choice_l I Z φ η E (by
    intro e _
    let ψ : BinarySchema 3 := {
      code := closedₛ md_bound_if_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have read j b : ψ.denote (η.push e) j b ↔ Md_bound_if_d I ω R e j b :=
      readₛ md_bound_if_sat_l I ..
    obtain ⟨G,g,gg⟩ := ZFC.uniformize_formula_l I Z ψ (η.push e) (X := ω) (Y := ω) (by
      intro j _
      classical
      by_cases available : ∃ b, M.mem b ω ∧ Md_row_bound_d I R e j b
      · obtain ⟨b,bw,bd⟩ := available
        exact ⟨b,bw,(read j b).mpr (fun _ => bd)⟩
      · obtain ⟨z,_,zw⟩ := hω.1.1
        exact ⟨z,zw,(read j z).mpr (fun hd => (available hd).elim)⟩)
    exact ⟨G,(sat e G).mpr ⟨g,fun j b jb => (read j b).mp (gg j b jb)⟩⟩)
  obtain ⟨A,a⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have fa : M.IsSetFunctionFromTo I F E A := ⟨f.1,f.2.1,fun e ee =>
    (f.2.2 e ee).imp fun q hq => ⟨(a q).mpr ⟨e,hq.2⟩,hq.2⟩⟩
  have ae := ZFC.surjection_bound_l I Z fa
    (fun q qa => ((a q).mp qa).imp fun e eq => ⟨f.input_mem_of_pairMember eq,eq⟩)
  obtain ⟨g,gg,dom⟩ := small A ae (fun q qa => by
    obtain ⟨e,eq⟩ := (a q).mp qa
    exact ((sat e q).mp (ff e q eq)).1)
  refine ⟨g,gg,fun e ee => ?_⟩
  obtain ⟨q,qa,eq⟩ := fa.2.2 e ee
  obtain ⟨k,kw,kd⟩ := dom q qa
  refine ⟨k,kw,fun n Q b kn nq nb orth x xq xe => ?_⟩
  have nw := gg.input_mem_of_pairMember nb
  have column := (sat e q).mp (ff e q eq)
  obtain ⟨v,_,nv⟩ := column.1.2.2 n nw
  have avail : ∃ t, M.mem t ω ∧ Md_row_bound_d I R e n t := orth.imp fun t ht =>
    ⟨ht.1,fun X nx => r.2 n X Q nx nq ▸ ht.2⟩
  exact kd n nw kn v b nv nb x (column.2 n v nv avail Q nq x xq xe)

end PseudocompactMAD
