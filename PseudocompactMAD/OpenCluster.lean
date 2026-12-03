import PseudocompactMAD.ClusterReduction

/-! # 超空间中有限自然数集的稠密性 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_psi_nat_dense_l (K : M.Models KP) {ω A P τ U : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (co : ∀ a, M.mem a A → Md_cof_d ω a)
    (ut : M.mem U τ) (nonempty : ∃ x, M.mem x U) : ∃ n, M.mem n ω ∧ M.mem n U := by
  obtain ⟨x,xu⟩ := nonempty
  have u := (ψ.opens U).mp ut
  rcases (ψ.carrier x).mp (u.1 x xu) with xw | xa
  · exact ⟨x,xw,xu⟩
  · obtain ⟨b,bw,tail⟩ := u.2 x xa xu
    obtain ⟨n,nx,bn⟩ := (co x xa).2 b bw
    have nw := (co x xa).1 n nx
    exact ⟨n,nw,tail n nx (md_nat_asymm_l K hω nw bn)⟩

/-- 在基本邻域的每个开集中选一个自然数。它们组成同一邻域中的有限闭集。 -/
theorem md_viet_nat_dense_l (Z : M.Models ZFC) {ω A P τ L ν W : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (v : Md_vietoris_d I ω P τ L ν)
    (co : ∀ a, M.mem a A → Md_cof_d ω a) (wn : M.mem W ν) (nonempty : ∃ F, M.mem F W) :
    ∃ D, M.mem D W ∧ M.MemberSubset D ω ∧ Finite_d I ω D := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨F,fw⟩ := nonempty
  obtain ⟨G,g,fg,into⟩ := ((v.opens W).mp wn).2 F fw
  let φ : BinarySchema 0 := {code := .mem 0 1}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  obtain ⟨R,r,values⟩ := ZFC.uniformize_formula_l I Z φ η (X := G) (Y := ω) (by
    intro U ug
    exact md_psi_nat_dense_l K hω ψ co (g.1 U ug) ((fg.2 U ug).imp fun x hx => hx.2))
  obtain ⟨D,fin,d⟩ := md_fin_image_l I h hω r.1 r.2.1 (fun _ => id) g.2.1
  have dw : M.MemberSubset D ω := fun x xd => ((d x).mp xd).elim fun U ux => r.output_mem_of_pairMember ux.2
  have neigh : Md_viet_neigh_d G D := ⟨fun x xd => ((d x).mp xd).imp fun U ux =>
      ⟨ux.1,values U x ux.2⟩,fun U ug => (r.2.2 U ug).imp fun x ux =>
      ⟨(d x).mpr ⟨U,ug,ux.2⟩,values U x ux.2⟩⟩
  obtain ⟨U,ug⟩ := g.2.2
  have ne := (neigh.2 U ug).imp fun x h => h.1
  obtain ⟨b,bw,bd⟩ := (md_bdd_finite_l I h hω dw).mpr fin
  have cl := md_psi_closed_bdd_l K ψ (fun a aa => (co a aa).1)
    (fun x xd => (ψ.carrier x).mpr (.inl (dw x xd))) ne bw (fun x xd _ => bd x xd)
  exact ⟨D,into D ((v.closed D).mpr cl) neigh,dw,fin⟩

set_predicate Md_open_seq_d / md_open_seq_m[𝒞] (ω ν S) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(S,ω,ν) ∧
    ∀ i U, Formula.satisfies_orderedPairMem_iff(i,U,S) → ∃ x, x ∈ U⟫

set_predicate Md_open_cluster_d / md_open_cluster_m[𝒞] (ω L ν S K) in M using I :=
  ⟪K ∈ L ∧ ∀ W ∈ ν, K ∈ W → ∀ b ∈ ω, ∃ n ∈ ω, ∃ U,
    b ∈ n ∧ Formula.satisfies_orderedPairMem_iff(n,U,S) ∧ ∃ x ∈ U, x ∈ W⟫

private set_predicate Md_nat_choice_d / md_nat_choice_m[𝒞] (ω S i D) in M using I :=
  ⟪∃ U, Formula.satisfies_orderedPairMem_iff(i,U,S) ∧ D ∈ U ∧ D ⊆ ω ∧ Finite_d(ω,D)⟫

theorem md_viet_open_cluster_l (Z : M.Models ZFC) {ω A P τ L ν S : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (v : Md_vietoris_d I ω P τ L ν)
    (co : ∀ a, M.mem a A → Md_cof_d ω a)
    (blocks : ∀ C, Md_blocks_d I ω C → ∃ K, Md_viet_cluster_d I ω C L ν K)
    (s : Md_open_seq_d I ω ν S) : ∃ K, Md_open_cluster_d I ω L ν S K := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 2 := {code := closedₛ md_nat_choice_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push S
  have sat n D : φ.denote η n D ↔ Md_nat_choice_d I ω S n D := readₛ md_nat_choice_sat_l I h.1 ..
  obtain ⟨_,C,c,read⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro n nw
    obtain ⟨U,un,nu⟩ := s.1.2.2 n nw
    obtain ⟨D,du,dw,fin⟩ := md_viet_nat_dense_l I Z hω ψ v co un (s.2 n U nu)
    exact ⟨D,(sat n D).mpr ⟨U,nu,du,dw,fin⟩⟩)
  have data n D (nd : M.PairMember I n D C) := (sat n D).mp (read n D nd)
  have seq : Md_finite_seq_d I ω C :=
    ⟨c.1,c.2.1,fun n D nd => (data n D nd).elim fun _ a => a.2.2⟩
  obtain ⟨K,k⟩ := md_finite_seq_cluster_l I Z hω ψ.topology v
    (fun x xw => (ψ.carrier x).mpr (.inl xw)) seq
    (fun n D nd => (data n D nd).elim fun U a =>
      v.topology.1 U (s.1.output_mem_of_pairMember a.1) D a.2.1) blocks
  refine ⟨K,k.1,fun W wn kw b bw => ?_⟩
  obtain ⟨n,nw,D,dw,bn,nd⟩ := k.2 W wn kw b bw
  obtain ⟨U,nu,du,_,_⟩ := data n D nd
  exact ⟨n,nw,U,bn,nu,D,du,dw⟩

end PseudocompactMAD
