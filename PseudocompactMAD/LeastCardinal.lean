import PseudocompactMAD.LimitCard
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! # 可定义见证族的最小实际基数 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 在一个已有见证的基数以下分离所有见证大小，再取最小者。 -/
theorem md_least_card_l (Z : M.Models ZFC) {n} (φ : UnarySchema n) (η : Env M n)
    (some : ∃ A, φ.denote η A) :
    ∃ κ, M.IsCardinal I κ ∧ (∃ A, φ.denote η A ∧ M.Equinumerous I A κ) ∧
      ∀ A, φ.denote η A → M.CardinalLessOrEqual I κ A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨A,p⟩ := some
  obtain ⟨a₀,c,e⟩ := ZFC.cardinal_rep_l I Z A
  obtain ⟨β,b⟩ := KP.exists_successor K a₀
  let o := KP.successor_isOrdinal K c.1 b
  let r : Fin n → Term (n+2) := fun i => .bound ⟨i.val+2,by omega⟩
  have closed : ∀ i, (r i).freeSupport = [] := fun _ => rfl
  let ψ : UnarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, closed]]
      .existsE (.conj (pred_m φ r .newest) (Formula.equinumerous 𝒞 .newest (.bound 1))) }
  have env k A : (⟨fun i => (r i).eval ((η.push k).push A),((η.push k).push A).free⟩ : Env M n) = η := by
    rw [Env.mk.injEq]
    exact ⟨funext fun i => rfl,rfl⟩
  have sat k : ψ.denote η k ↔ ∃ A, φ.denote η A ∧ M.Equinumerous I A k := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_equinumerous_iff I h.1,pred_sat_l M,env]
    rfl
  obtain ⟨κ,kβ,⟨B,q,f⟩,least⟩ := md_least_by_l h o ψ η sat ⟨a₀,b.predecessor_mem,A,p,e.symm h I⟩
  have ko := o.mem kβ
  refine ⟨κ,⟨ko,fun i ik eq => least i ik ⟨B,q,f.trans h I (eq.symm h I)⟩⟩,⟨B,q,f⟩,fun A p => ?_⟩
  obtain ⟨μ,mc,e⟩ := ZFC.cardinal_rep_l I Z A
  have le : M.MemberSubset κ μ := by
    rcases ko.trichotomy h.1 mc.1 (KP.difference_exists_d K) (KP.intersection_exists_d K κ μ) with eq | lt | gt
    · exact fun x => (eq x).mp
    · exact mc.1.transitive κ lt
    · exact (least μ gt ⟨A,p,e.symm h I⟩).elim
  obtain ⟨F,f⟩ := ZF.exists_inclusionInjection h I le
  obtain ⟨G,g⟩ := e
  exact ZF.exists_compositionInjection h I f g.1

end PseudocompactMAD
