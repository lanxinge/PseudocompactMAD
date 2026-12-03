import PseudocompactMAD.FinalFamily
import PseudocompactMAD.Pseudocompactness

/-! # 定理 2：模型内连续统大小的伪紧 MAD 族 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 在满足 (H1)–(H3) 的 ZFC 模型中，同一个递归并族具有极大性、连续统基数和伪紧超空间。 -/
theorem md_theorem2_l {ω κ χ b c P ℱ : M.Domain}
    (hω : M.IsOmega ω) (kC : M.IsCardinal I κ) (cf : M.IsCofinality I χ κ) (wc : M.mem ω χ)
    (bound : Md_bnumber_d I ω b) (kb : M.CardinalLessOrEqual I κ b) (kc : M.mem κ c)
    (power : M.IsPowerSetOf P ω) (continuum : M.IsCardinalOf I c P)
    (size : M.CardinalLessOrEqual I ℱ κ) (split : Md_positive_split_d I ω ℱ)
    (thin : ∀ C, Md_blocks_d I ω C → Md_directional_d I ω κ C) :
    ∃ A Y τ L ν z o Q R σ, Md_mad_d I ω A ∧ M.IsCardinalOf I c A ∧
      Md_psi_d ω A Y τ ∧ Md_vietoris_d I ω Y τ L ν ∧ Md_reals_d I ω z o Q R σ ∧
      (∀ V, M.mem V σ ↔ Md_cut_order_open_d R V) ∧ Md_pseudocompact_d I L ν R σ := by
  let h := ZFC.models_zf_l Z
  obtain ⟨_,_,_,_,_,_,_,_,A,Y,τ,L,ν,cfg,sched,run,au,ad,ψ,v,clusters⟩ :=
    md_internal_vietoris_l Z hω kC cf wc bound kb kc power continuum size split thin
  obtain ⟨mad,card⟩ := md_history_mad_card_l I Z hω cfg.continuum cfg.distinct sched run au ad power continuum
  obtain ⟨z,o,Q,d⟩ := md_dyadic_l I h hω
  obtain ⟨R,σ,r⟩ := md_real_line_l I h hω d
  have block C (bc : Md_blocks_d I ω C) : ∃ K, Md_viet_cluster_d I ω C L ν K := by
    obtain ⟨J,K,_,_,cl,_⟩ := (clusters C ((md_blocks_read_l I).mpr bc)).2
    exact ⟨K,cl⟩
  exact ⟨A,Y,τ,L,ν,z,o,Q,R,σ,mad,card,ψ,v,r,fun _ => md_real_order_topology_l I h hω r,
    md_open_clusters_pseudocompact_l I Z hω r (fun S => md_viet_open_cluster_l I Z hω ψ v ad.1 block)⟩

end PseudocompactMAD
