import PseudocompactMAD.SingleExtract

/-! # 块候选的等宽编码与有限初段 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_in_block_d / md_in_block_m[𝒞] (C n A) in M using I :=
  ⟪∃ V, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ A ⊆ V⟫

set_predicate Md_candidate_d / md_candidate_m[𝒞] (ω C k B) in M using I :=
  ⟪∀ A ∈ B, Formula.satisfies_equinumerous_iff(k, A) ∧
    ∃ n ∈ ω, Md_in_block_d(C, n, A)⟫

set_predicate Md_avoids_d / md_avoids_m (H b A) in M :=
  ⟪∀ x ∈ A, x ∉ b ∧ ∀ e ∈ H, x ∉ e⟫

set_predicate Md_avoid_family_d / md_avoid_family_m[𝒞] (ω E B) in M using I :=
  ⟪∀ H, H ⊆ E → Finite_d(ω, H) →
    ∀ b ∈ ω, ∃ A ∈ B, Md_avoids_d(H, b, A)⟫

set_predicate Md_many_d / md_many_m[𝒞] (ω C B Q) in M using I :=
  ⟪∀ i ∈ ω, ∃ n ∈ ω, i ∈ n ∧
    ∃ A ∈ B, Md_in_block_d(C, n, A) ∧ A ⊆ Q⟫

set_predicate Md_eq_extract_d / md_eq_extract_m[𝒞] (ω C E k) in M using I :=
  ⟪(∃ t, t ∈ k) → ∀ B, Md_candidate_d(ω, C, k, B) → Md_avoid_family_d(ω, E, B) →
    ∃ Q, Q ⊆ ω ∧ Md_orth_family_d(ω, E, Q) ∧ Md_many_d(ω, C, B, Q)⟫

theorem md_in_block_sub_l {C n A B : M.Domain} (a : Md_in_block_d I C n A) (sub : M.MemberSubset B A) :
    Md_in_block_d I C n B := a.imp fun _ h => ⟨h.1,fun x hx => h.2 x (sub x hx)⟩

theorem md_block_early_l (Z : M.Models ZFC) {ω C b : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (bw : M.mem b ω) :
    ∃ m, M.mem m ω ∧ ∀ n V, M.mem n b → M.PairMember I n V C → M.MemberSubset V m := by
  let h := ZFC.models_zf_l Z
  obtain ⟨U,fin,u⟩ := md_finite_range_l I h hω bw c.graph c.domain
  obtain ⟨m,mw,max⟩ := md_finite_meet_bound_l I Z hω fin (X := ω) (by
    intro V v
    obtain ⟨n,_,nv⟩ := (u V).mp v
    obtain ⟨d,dw,vd⟩ := (md_bdd_finite_l I h hω (c.block n V nv).1).mpr (c.block n V nv).2.1
    exact ⟨d,dw,fun x _ xv => vd x xv⟩)
  exact ⟨m,mw,fun n V nb nv x xv => max V ((u V).mpr ⟨n,nb,nv⟩) x ((c.block n V nv).1 x xv) xv⟩

private set_predicate Md_block_touch_d / md_block_touch_m[𝒞] (C b n x) in M using I :=
  ⟪x ∈ b ∧ ∃ V, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ x ∈ V⟫
private set_predicate Md_block_hits_d / md_block_hits_m[𝒞] (C b n) in M using I :=
  ⟪∃ x, Md_block_touch_d(C, b, n, x)⟫

/-- 一个自然数初段只触及有界多个块。 -/
theorem md_block_hits_bound_l (Z : M.Models ZFC) {ω C b : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (bw : M.mem b ω) :
    ∃ m, M.mem m ω ∧ ∀ n V, M.PairMember I n V C → ¬ M.mem n m →
      ∀ x, M.mem x V → ¬ M.mem x b := by
  let h := ZFC.models_zf_l Z
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push b
  let φ : UnarySchema 2 := {code := closedₛ md_block_hits_m 𝒞 (.bound 2) (.bound 1) .newest}
  have sat n : φ.denote η n ↔ Md_block_hits_d I C b n := readₛ md_block_hits_sat_l I ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η ω
  have dd n : M.mem n D ↔ M.mem n ω ∧ Md_block_hits_d I C b n :=
    (d n).trans (and_congr_right fun _ => sat n)
  let ψ : BinarySchema 2 := {code := closedₛ md_block_touch_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  have read n x : ψ.denote η n x ↔ Md_block_touch_d I C b n x := readₛ md_block_touch_sat_l I ..
  obtain ⟨F,f,hf⟩ := ZFC.uniformize_formula_l I Z ψ η (X := D) (Y := b) (by
    intro n nd
    obtain ⟨x,xt⟩ := ((dd n).mp nd).2
    exact ⟨x,xt.1,(read n x).mpr xt⟩)
  have inj : M.IsSetInjective I F := by
    intro n m x nx mx
    obtain ⟨_,V,nv,xv⟩ := (read n x).mp (hf n x nx)
    obtain ⟨_,W,mw,xw⟩ := (read m x).mp (hf m x mx)
    exact Classical.byContradiction fun ne => c.disjoint n m V W ne nv mw x xv xw
  obtain ⟨m,mw,dm⟩ := (md_bdd_finite_l I h hω (fun n nd => ((dd n).mp nd).1)).mpr ⟨b,bw,F,f,inj⟩
  exact ⟨m,mw,fun n V nv nm x xv xb => nm (dm n ((dd n).mpr
    ⟨(c.domain n).mpr ⟨V,nv⟩,x,xb,V,nv,xv⟩))⟩

/-- 由实际无界的见证点读出任意晚的整块候选。 -/
theorem md_many_from_points_l (Z : M.Models ZFC) {ω C B Q X : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (co : Md_cof_d ω X)
    (read : ∀ x, M.mem x X → ∃ n V A, M.PairMember I n V C ∧ M.mem x V ∧
      M.mem A B ∧ M.MemberSubset A V ∧ M.MemberSubset A Q) :
    Md_many_d I ω C B Q := by
  let k := ZF.modelsKP (ZFC.models_zf_l Z)
  let o := hω.isOrdinal k
  intro b bw
  obtain ⟨b',bs,bw'⟩ := hω.1.2 b bw
  obtain ⟨m,mw,early⟩ := md_block_early_l I Z hω c bw'
  obtain ⟨x,xx,mx⟩ := co.2 m mw
  obtain ⟨n,V,A,nv,xv,ab,av,aq⟩ := read x xx
  have nw := (c.domain n).mpr ⟨V,nv⟩
  refine ⟨n,nw,?_,A,ab,⟨V,nv,av⟩,aq⟩
  rcases o.wellOrder.linear.compare n nw b bw with eq | lt | gt
  · exact (md_nat_asymm_l k hω (co.1 x xx) mx
      (early n V ((k.1.eq_of_same_members n b eq).symm ▸ bs.predecessor_mem) nv x xv)).elim
  · exact (md_nat_asymm_l k hω (co.1 x xx) mx (early n V ((bs n).mpr (.inl lt)) nv x xv)).elim
  · exact gt

/-- 有界删除后仍能取到任意晚的完整候选。 -/
theorem md_many_trim_l (Z : M.Models ZFC) {ω C B Q R : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C)
    (m : Md_many_d I ω C B Q) (a : Md_almost_d ω Q R) : Md_many_d I ω C B R := by
  let K := ZF.modelsKP (ZFC.models_zf_l Z)
  obtain ⟨b,bw,qr⟩ := a
  obtain ⟨k,kw,avoid⟩ := md_block_hits_bound_l I Z hω c bw
  intro i iw
  obtain ⟨j,jw,_,_,top⟩ := md_omega_max_l K hω iw kw
  obtain ⟨n,nw,jn,A,ab,⟨V,nv,av⟩,aq⟩ := m j jw
  have ine := top n nw jn
  exact ⟨n,nw,ine.1,A,ab,⟨V,nv,av⟩,fun x xa => qr x (aq x xa)
    (avoid n V nv (md_nat_asymm_l K hω nw ine.2) x (av x xa))⟩

/-- 有限集删除一个成员后，大小变成原有限基数的前驱。 -/
theorem md_delete_card_l (h : M.Models ZF) {ω k s A X a : M.Domain}
    (hω : M.IsOmega ω) (kw : M.mem k ω) (sk : M.SuccessorOf s k)
    (c : M.Equinumerous I s A) (aa : M.mem a A)
    (x : ∀ y, M.mem y X ↔ M.mem y A ∧ y ≠ a) : M.Equinumerous I k X := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨_,f⟩ := c.symm h I
  have le := ZF.delete_bound_l I h sk ⟨_,f.1⟩ aa x
  obtain ⟨n,F,nc,nX⟩ := ZF.bounded_cardinal_l I h (o.mem kw) le
  rcases nc.1.trichotomy h.1 (o.mem kw) (KP.difference_exists_d K) (KP.intersection_exists_d K n k) with eq | lt | gt
  · exact ⟨F,h.1.eq_of_same_members n k eq ▸ nX⟩
  · obtain ⟨b,bn,bw⟩ := hω.1.2 n (o.transitive k kw n lt)
    obtain ⟨G,g⟩ := (show M.Equinumerous I n X from ⟨F,nX⟩).symm h I
    have xb := ZF.insert_bound_l I h bn ⟨G,g.1⟩ (a := a) (Y := A) (by
        intro y
        classical
        exact ⟨fun ya => (Classical.em (y = a)).elim Or.inr (fun ne => .inl ((x y).mpr ⟨ya,ne⟩)),
          fun y => y.elim (fun t => ((x _).mp t).1) (fun e => e.symm ▸ aa)⟩)
    have bk : M.MemberSubset b k := fun y yb => ((bn y).mp yb).elim
      ((o.mem kw).transitive n lt y) (fun e => h.1.eq_of_same_members y n e ▸ lt)
    have sw : M.mem s ω := (hω.1.2 k kw).elim fun t ⟨tk,tw⟩ => tk.eq h.1 sk ▸ tw
    obtain ⟨J,j⟩ := c
    exact (md_nat_size_l I h hω s sw k sk.predecessor_mem
      (md_le_trans_l I h ⟨J,j.1⟩ (md_le_trans_l I h xb (ZF.exists_inclusionInjection h I bk)))).elim
  · exact (ZF.cardinal_not_le_member_l I h nc gt (md_le_trans_l I h ⟨F,nX.1⟩ le)).elim

end PseudocompactMAD
