import PseudocompactMAD.Recursion
import PseudocompactMAD.CoreHistory
import PseudocompactMAD.VietorisCluster

/-! # 论文 §4.8 的内部聚点结论 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_block_clusters_d / md_block_clusters_m[𝒞] (ω H A L ν) in M using I :=
  ⟪∀ C, Md_blocks_spec_d(ω,C) → Formula.satisfies_isFunctionFromTo_iff(C,ω,L) ∧
    ∃ J K, K ⊆ A ∧ Md_cof_d(ω,J) ∧ Md_viet_cluster_d(ω,C,L,ν,K) ∧
      ((Md_resolved_d(ω,C,A,J,K) ∧ Md_viet_converges_d(ω,C,J,L,ν,K)) ∨ Md_core_union_d(H,C,K))⟫

/-- 实际家族取整条递归的并。每个块序列的聚点由同一递归的核或账本给出。 -/
theorem md_history_vietoris_l (Z : M.Models ZFC) {ω κ c B z o F S s₀ H : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S) (hist : Md_stage_history_d I ω κ c B z F H c)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c) :
    ∃ A P τ L ν, Md_members_union_d I H A ∧ Co_ad_family0_d ω A ∧ Md_psi_d ω A P τ ∧
      Md_vietoris_d I ω P τ L ν ∧ Md_block_clusters_d I ω H A L ν := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨A,au⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_members_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_members_at_sat_l I ..) (fun i V => md_members_view_l I)
  have ad := md_history_ad_union_l I h.1 hist (f := Md_stage.A) (md_union_read_l I (fun _ _ => md_members_view_l I) au)
    (fun _ s => s.members.ad) (fun g => g.members)
  have aw r ra := (ad.1 r ra).1
  obtain ⟨P,τ,ψ⟩ := md_psi_l h hω aw
  obtain ⟨L,ν,v⟩ := md_vietoris_l I h hω ψ.topology
  refine ⟨A,P,τ,L,ν,au,ad,ψ,v,?_⟩
  intro C c
  have bc := (md_blocks_read_l I).mp c
  refine ⟨⟨bc.graph,bc.domain,?_⟩,?_⟩
  · intro n nw
    exact ((bc.domain n).mp nw).imp fun V nv => ⟨(v.closed V).mpr (md_block_closed_l I h hω ψ aw bc nv),nv⟩
  · obtain ⟨J,K,ka,nonempty,j,how⟩ := md_history_core_l I Z hω cc ne sched hist run au bc
    rcases how with done | ⟨ku,hits⟩
    · have conv := md_resolved_vietoris_l I Z hω ψ v ad.1 bc done
      exact ⟨J,K,ka,j,md_viet_converges_cluster_l I Kp hω bc.domain j conv,.inl ⟨done,conv⟩⟩
    · exact ⟨J,K,ka,j,md_core_vietoris_l I Z hω ψ v ad.1 bc j.1 ka nonempty hits,.inr ku⟩

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 从论文的三条假设构造实际超空间，并证明每个块序列具有聚点。 -/
theorem md_internal_vietoris_l {ω κ χ b c P ℱ : M.Domain}
    (hω : M.IsOmega ω) (kC : M.IsCardinal Jp κ) (cf : M.IsCofinality Jp χ κ) (wc : M.mem ω χ)
    (bound : Md_bnumber_d Jp ω b) (kb : M.CardinalLessOrEqual Jp κ b) (kc : M.mem κ c)
    (power : M.IsPowerSetOf P ω) (continuum : M.IsCardinalOf Jp c P)
    (size : M.CardinalLessOrEqual Jp ℱ κ) (split : Md_positive_split_d Jp ω ℱ)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C) :
    ∃ z o B U F S s₀ H A Y τ L ν, Md_stage_cfg_d Jp ω κ χ c b B z o F U ∧
      Md_task_schedule_d Jp ω c z o S ∧ M.IsRecursiveSequence Jp (Md_transition_d Jp ω κ c B z o F S s₀) H c ∧
      Md_members_union_d Jp H A ∧ Co_ad_family0_d ω A ∧ Md_psi_d ω A Y τ ∧
      Md_vietoris_d Jp ω Y τ L ν ∧ Md_block_clusters_d Jp ω H A L ν := by
  obtain ⟨z,o,B,U,F,S,s₀,H,_,_,cfg,_,sched,_,_,hist,run⟩ :=
    md_internal_recursion_l Z hω kC cf wc bound kb kc power continuum size split thin
  obtain ⟨A,Y,τ,L,ν,au,ad,ψ,v,clusters⟩ := md_history_vietoris_l Jp Z hω cfg.continuum cfg.distinct sched hist run
  exact ⟨z,o,B,U,F,S,s₀,H,A,Y,τ,L,ν,cfg,sched,run,au,ad,ψ,v,clusters⟩

end
end PseudocompactMAD
