import PseudocompactMAD.Theorem2
import PseudocompactMAD.Homogeneous
import PseudocompactMAD.WholePositive
import PseudocompactMAD.PositiveUpgrade
import PseudocompactMAD.CardinalWitnesses
import PseudocompactMAD.DeltaNumber

/-! # 定理 1 的前两种基数假设 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Md_theorem1_result_d (ω c : M.Domain) : Prop :=
  ∃ A Y τ L ν z o Q R σ, Md_mad_d I ω A ∧ M.IsCardinalOf I c A ∧
    Md_psi_d ω A Y τ ∧ Md_vietoris_d I ω Y τ L ν ∧ Md_reals_d I ω z o Q R σ ∧
    (∀ V, M.mem V σ ↔ Md_cut_order_open_d R V) ∧ Md_pseudocompact_d I L ν R σ

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 第一种假设。整块正分裂及 Extraction H 均在 κ = s = b 下实例化。 -/
theorem md_theorem1_i_l {ω s b c P : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d Jp ω s) (bn : Md_bnumber_d Jp ω b)
    (sb : s = b) (bc : M.mem b c) (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf Jp c P) :
    Md_theorem1_result_d Jp ω c := by
  subst b
  let h := ZFC.models_zf_l Z
  obtain ⟨χ,cf,wc,sc⟩ := md_s_cofinality_l Jp Z hω sn
  obtain ⟨F,sf,eq⟩ := sn.2.1
  have size : M.CardinalLessOrEqual Jp F s := (eq.symm h Jp).imp fun _ f => f.1
  have refl : M.CardinalLessOrEqual Jp s s := ZF.exists_inclusionInjection h Jp (fun _ => id)
  obtain ⟨W,ws,w⟩ := md_whole_family_l Jp Z hω (md_infinite_card_l Jp h sc) sf size bn refl
  exact md_theorem2_l Z hω sc.1 cf wc bn refl bc power card ws (md_whole_positive_l Jp Z hω w)
    (fun C cb => md_directional_h_l Jp Z hω sn bn refl refl cb)

/-- 取 κ = s。Extraction B 同时供给单胖集分裂与定向稀化。 -/
theorem md_theorem1_ii_strict_l {ω s b c δ P : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d Jp ω s) (bn : Md_bnumber_d Jp ω b)
    (sb : M.mem s b) (bc : M.mem b c) (sd : M.mem s δ) (dn : Md_delta_number_d Jp ω δ)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf Jp c P) :
    Md_theorem1_result_d Jp ω c := by
  let h := ZFC.models_zf_l Z
  obtain ⟨χ,cf,wc,sc⟩ := md_s_cofinality_l Jp Z hω sn
  obtain ⟨F,sf,eq⟩ := sn.2.1
  obtain ⟨Δ,tri,cov⟩ := dn
  have size : M.CardinalLessOrEqual Jp F s := (eq.symm h Jp).imp fun _ f => f.1
  have uf := md_sfamily_uf_l Jp Z hω sf (md_small_by_l Jp h cov.1 sd size) tri cov
  have split := md_uf_positive_l Jp Z hω sc bn sb size sf uf
  exact md_theorem2_l Z hω sc.1 cf wc bn (ZF.exists_inclusionInjection h Jp (bn.1.1.transitive s sb))
    (card.1.1.transitive b bc s sb) power card size split
    (fun C cb => md_directional_ed_l Jp Z hω cb tri cov
      (ZF.exists_inclusionInjection h Jp (cov.1.1.transitive s sd)))

/-- 第二种假设。等号情形调用第一支，严格不等情形使用 Extraction B。 -/
theorem md_theorem1_ii_l {ω s b c δ P : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d Jp ω s) (bn : Md_bnumber_d Jp ω b)
    (sb : M.CardinalLessOrEqual Jp s b) (bc : M.mem b c)
    (sd : M.mem s δ) (dn : Md_delta_number_d Jp ω δ)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf Jp c P) :
    Md_theorem1_result_d Jp ω c := by
  rcases sn.1.eq_or_mem_of_cardinalLessOrEqual (ZFC.models_zf_l Z) Jp bn.1 sb with eq | lt
  · exact md_theorem1_i_l Z hω sn bn eq bc power card
  · exact md_theorem1_ii_strict_l Z hω sn bn lt bc sd dn power card

end
end PseudocompactMAD
