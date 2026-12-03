import PseudocompactMAD.OrderedBlocks
import PseudocompactMAD.LeastCardinal

/-! # 弱二分测试用的递增等宽子块列 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_grow_piece_d / md_grow_piece_m[𝒞] (ω C Q i P) in M using I :=
  ⟪P ⊆ Q ∧ (∃ n ∈ ω, Md_in_block_d(C,n,P)) ∧
    ∃ s, Formula.satisfies_isSuccessor_iff(s,i) ∧ Formula.satisfies_equinumerous_iff(s,P)⟫

private set_predicate Md_grow_carrier_d / md_grow_carrier_m[𝒞] (ω C Q i V) in M using I :=
  ⟪∃ n ∈ ω, ∃ X s, Formula.satisfies_orderedPairMem_iff(n,V,C) ∧ Md_cell_d(Q,V,X) ∧
    Formula.satisfies_isSuccessor_iff(s,i) ∧ Formula.satisfies_cardinalLessOrEqual_iff(s,X)⟫

private set_predicate Md_grow_choice_d / md_grow_choice_m[𝒞] (ω C Q W i P) in M using I :=
  ⟪Md_grow_piece_d(ω,C,Q,i,P) ∧
    ∃ V, Formula.satisfies_orderedPairMem_iff(i,V,W) ∧ P ⊆ V⟫

/-- 第 i 个子块取 i+1 个点，其整个原块避开所有已经使用的点。 -/
theorem md_growing_blocks_l (Z : M.Models ZFC) {ω C Q : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (fat : Md_fat_d I ω C Q) :
    ∃ T A, Md_ordered_blocks_d I ω T ∧ (∀ i P, M.PairMember I i P T → Md_grow_piece_d I ω C Q i P) ∧
      Md_cof_d ω A ∧ M.MemberSubset A Q ∧ ∀ x, M.mem x A ↔ ∃ i P, M.PairMember I i P T ∧ M.mem x P := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨J,j,grow⟩ := md_fat_grow_l I Z hω c fat
  let φ : BinarySchema 3 := {
    code := closedₛ md_grow_carrier_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push Q
  have sat i V : φ.denote η i V ↔ Md_grow_carrier_d I ω C Q i V := readₛ md_grow_carrier_sat_l I h.1 ..
  obtain ⟨W,w,rw⟩ := md_ordered_select_l I Z hω φ η (by
    intro i b iw bw
    obtain ⟨s,is,sw⟩ := hω.1.2 i iw
    obtain ⟨d,bd,dw⟩ := hω.1.2 b bw
    obtain ⟨u,uw,avoid⟩ := md_block_hits_bound_l I Z hω c dw
    obtain ⟨v,vw,cut⟩ := grow s sw
    obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω uw vw
    obtain ⟨n,nj,mn⟩ := j.2 m mw
    have nw := j.1 n nj
    obtain ⟨un,vn⟩ := top n nw mn
    obtain ⟨V,X,nv,x,sx⟩ := cut n nj vn
    obtain ⟨vw,vf,ne⟩ := c.block n V nv
    exact ⟨V,(sat i V).mpr ⟨n,nw,X,s,nv,x,is,sx⟩,vw,vf,ne,fun y yv =>
      Classical.byContradiction fun by' => avoid n V nv (md_nat_asymm_l K hω nw un) y yv
        (md_mem_succ_l K hω (vw y yv) bw bd by')⟩)
  -- 先固定整列互异原块，再在每一块中取恰为后继大小的子集。
  let ψ : BinarySchema 4 := {
    code := closedₛ md_grow_choice_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have choice i P : ψ.denote (η.push W) i P ↔ Md_grow_choice_d I ω C Q W i P :=
    readₛ md_grow_choice_sat_l I h.1 ..
  obtain ⟨_,T,f,rf⟩ := ZFC.collect_choice_l I Z ψ (η.push W) ω (by
    intro i iw
    obtain ⟨V,iv⟩ := (w.blocks.domain i).mp iw
    obtain ⟨n,nw,X,s,nv,x,is,sx⟩ := (sat i V).mp (rw i V iv)
    obtain ⟨P,eq,⟨B,nb,pb⟩,pq⟩ := md_width_exact_l I h (show Md_width_d I C Q n s from ⟨V,X,nv,x,sx⟩)
    exact ⟨P,(choice i P).mpr ⟨⟨pq,⟨n,nw,B,nb,pb⟩,s,is,eq⟩,V,iv,c.graph.2 n B V nb nv ▸ pb⟩⟩)
  have data {i P} (ip : M.PairMember I i P T) := (choice i P).mp (rf i P ip)
  have read (i P : M.Domain) (ip : M.PairMember I i P T) : Md_grow_piece_d I ω C Q i P := (data ip).1
  have t : Md_ordered_blocks_d I ω T := by
    refine ⟨⟨f.1,f.2.1,?_,?_⟩,?_⟩
    · intro i P ip
      obtain ⟨V,iv,pv⟩ := (data ip).2
      obtain ⟨s,is,eq⟩ := (read i P ip).2.2
      have v := w.blocks.block i V iv
      exact ⟨fun x xp => v.1 x (pv x xp),ZF.finite_subset_l I h v.2.1 pv,
        eq.elim fun _ g => (g.1.1.2.2 i is.predecessor_mem).imp fun _ a => a.1⟩
    · intro i j P Q ne ip jq x xp xq
      obtain ⟨V,iv,pv⟩ := (data ip).2
      obtain ⟨U,ju,qu⟩ := (data jq).2
      exact w.blocks.disjoint i j V U ne iv ju x (pv x xp) (qu x xq)
    · intro i j P Q ij ip jq x xp y yq
      obtain ⟨V,iv,pv⟩ := (data ip).2
      obtain ⟨U,ju,qu⟩ := (data jq).2
      exact w.before i j V U ij iv ju x (pv x xp) y (qu y yq)
  obtain ⟨B,b⟩ := ZF.exists_range_of_setFunction h I t.blocks.graph t.blocks.domain
  obtain ⟨A,a⟩ := KP.exists_union K B
  have ra x : M.mem x A ↔ ∃ i P, M.PairMember I i P T ∧ M.mem x P := by
    refine (a x).trans ⟨?_,?_⟩
    · rintro ⟨P,pb,xp⟩
      exact ((b P).mp pb).imp fun i ip => ⟨P,ip,xp⟩
    · rintro ⟨i,P,ip,xp⟩
      exact ⟨P,(b P).mpr ⟨i,ip⟩,xp⟩
  have aw : M.MemberSubset A ω := fun x xa => ((ra x).mp xa).elim fun i ⟨P,ip,xp⟩ =>
    (t.blocks.block i P ip).1 x xp
  refine ⟨T,A,t,read,(md_cof_iff_l K hω aw).mpr ?_,fun x xa => ((ra x).mp xa).elim fun i ⟨P,ip,xp⟩ =>
    (read i P ip).1 x xp,ra⟩
  rintro ⟨k,kw,ak⟩
  obtain ⟨P,kp⟩ := (t.blocks.domain k).mp kw
  obtain ⟨s,ks,eq⟩ := (read k P kp).2.2
  obtain ⟨u,ku,uw⟩ := hω.1.2 k kw
  have sw := Structure.SuccessorOf.eq h.1 ku ks ▸ uw
  exact md_nat_size_l I h hω s sw k ks.predecessor_mem
    (md_le_trans_l I h (eq.imp fun _ f => f.1) (ZF.exists_inclusionInjection h I
      (fun x xp => ak x ((ra x).mpr ⟨k,P,kp,xp⟩))))

private set_predicate Md_piece_break_d / md_piece_break_m[𝒞] (T m i) in M using I :=
  ⟪∃ P, Formula.satisfies_orderedPairMem_iff(i,P,T) ∧ ¬ P ⊆ m⟫

/-- 找到未被初段 m 整块包含的第一行。后继各行与 m 不交。 -/
theorem md_ordered_prefix_l (h : M.Models ZF) {ω T A m : M.Domain} (hω : M.IsOmega ω)
    (t : Md_ordered_blocks_d I ω T) (a : Md_cof_d ω A)
    (ra : ∀ x, M.mem x A ↔ ∃ i P, M.PairMember I i P T ∧ M.mem x P) (mw : M.mem m ω) :
    ∃ k P, M.mem k ω ∧ M.PairMember I k P T ∧ ¬ M.MemberSubset P m ∧
      (∀ i V, M.mem i k → M.PairMember I i V T → M.MemberSubset V m) ∧
      ∀ i V x, M.PairMember I i V T → M.mem x V → M.mem x m → ¬ M.mem k i := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : UnarySchema 2 := {code := closedₛ md_piece_break_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push m
  have sat i : φ.denote η i ↔ Md_piece_break_d I T m i := readₛ md_piece_break_sat_l I ..
  obtain ⟨x,xa,mx⟩ := a.2 m mw
  obtain ⟨i,V,iv,xv⟩ := (ra x).mp xa
  obtain ⟨k,kw,⟨P,kp,npm⟩,first⟩ := md_least_by_l h o φ η sat
    ⟨i,(t.blocks.domain i).mpr ⟨V,iv⟩,V,iv,fun v => md_nat_asymm_l K hω (a.1 x xa) mx (v x xv)⟩
  refine ⟨k,P,kw,kp,npm,fun i V ik iv => Classical.byContradiction fun no =>
    first i ik ⟨V,iv,no⟩,fun i V y iv yv ym ki => ?_⟩
  apply npm
  exact fun z zp => (o.mem mw).transitive y ym z (t.before k i P V ki kp iv z zp y yv)

end PseudocompactMAD
