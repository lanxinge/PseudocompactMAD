import PseudocompactMAD.Directional
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 初始阶段的辅助分块 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_range_bij_l {f D B A : M.Domain} (b : M.IsSetInjectionFromTo I f D B)
    (a : M.IsRangeOf I A f) : M.IsSetBijectionFromTo I f D A :=
  ⟨⟨⟨b.1.1,b.1.2.1,fun i di => (b.1.2.2 i di).imp fun x hx =>
    ⟨(a x).mpr ⟨i,hx.2⟩,hx.2⟩⟩,b.2⟩,fun x ax => ((a x).mp ax).imp fun _ ix =>
      ⟨b.1.input_mem_of_pairMember ix,ix⟩⟩

private set_predicate Md_aux_diag_d / md_aux_diag_m[𝒞] (i p) in M using I :=
  ⟪OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, i)⟫

theorem md_triangle_count_l (h : M.Models ZF) {ω Δ : M.Domain} (hω : M.IsOmega ω)
    (d : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) : M.Equinumerous I Δ ω := by
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ω ω
  have sub : M.MemberSubset Δ P := by
    intro a aa
    obtain ⟨n,nw,s,ns,i,is,a⟩ := (d a).mp aa
    obtain ⟨t,nt,tw⟩ := hω.1.2 n nw
    have sw : M.mem s ω := nt.eq h.1 ns ▸ tw
    exact (p _).mpr ⟨n,nw,i,hω.transitive (ZF.modelsKP h) s sw i is,a⟩
  have ww := ZF.exists_inclusionInjection h I (source := ω) (target := ω) (fun _ => id)
  apply ZF.equinumerous_of_cardinalLessOrEqual h I
    (md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) (ZF.countable_product_l I h hω ww ww p))
  let φ : BinarySchema 0 := {code := closedₛ md_aux_diag_m 𝒞 (.bound 1) .newest}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat i p : φ.denote η i p ↔ I.Codes p i i := readₛ md_aux_diag_sat_l I ..
  apply ZF.exists_setInjectionFromTo_of_denote h I φ η
  · exact fun i _ => (I.total i i).imp fun p c => (sat i p).mpr c
  · exact fun i _ p q a b => I.unique ((sat i p).mp a) ((sat i q).mp b)
  · intro i p iw ip
    obtain ⟨s,is,_⟩ := hω.1.2 i iw
    exact (d p).mpr ⟨i,iw,s,is,i,is.predecessor_mem,(sat i p).mp ip⟩
  · exact fun i j p _ _ a b => (I.injective ((sat i p).mp a) ((sat j p).mp b)).1

private set_predicate Md_aux_cell_d / md_aux_cell_m[𝒞] (f n V) in M using I :=
  ⟪∃ s W g, Formula.satisfies_isSuccessor_iff(s,n) ∧
    (∀ p, p ∈ W ↔ ∃ i ∈ s, OrderedPairConvention.Interpretation.satisfies_code_iff(p,n,i)) ∧
    Formula.satisfies_isRestriction_iff(g,f,W) ∧ Formula.satisfies_isRange_iff(V,g)⟫

/-- 沿三角域到指定自然数子集的实际双射运送各行。第 n 块恰有 n+1 个点。 -/
theorem md_aux_blocks_on_l (Z : M.Models ZFC) {ω Y : M.Domain} (hω : M.IsOmega ω)
    (yw : M.MemberSubset Y ω) (eq : M.Equinumerous I ω Y) :
    ∃ C, Md_blocks_d I ω C ∧ Md_fat_d I ω C Y := by
  let h := ZFC.models_zf_l Z
  obtain ⟨Δ,d⟩ := md_triangle_l I h hω
  obtain ⟨a,ab⟩ := md_triangle_count_l I h hω d
  obtain ⟨g,gb⟩ := eq
  obtain ⟨f,b⟩ := ZF.exists_compositionBijection h I ab gb
  have row {n s W} (nw : M.mem n ω) (ns : M.SuccessorOf s n)
      (w : ∀ p, M.mem p W ↔ ∃ i, M.mem i s ∧ I.Codes p n i) : M.MemberSubset W Δ :=
    fun p pw => ((w p).mp pw).elim fun i hi => (d p).mpr ⟨n,nw,s,ns,i,hi.1,hi.2⟩
  let φ : BinarySchema 1 := {code := closedₛ md_aux_cell_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat n V : φ.denote η n V ↔ Md_aux_cell_d I f n V :=
    readₛ md_aux_cell_sat_l I ..
  obtain ⟨_,C,cf,pick⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro n nw
    obtain ⟨s,ns,_⟩ := hω.1.2 n nw
    obtain ⟨W,w⟩ := ZF.exists_cartesianRow h I n s
    obtain ⟨g,r⟩ := ZF.exists_restriction h I f W
    obtain ⟨V,v⟩ := ZF.exists_range_of_setFunction h I (r.isSetFunction b.1.1.1)
      (r.isDomainOf b.1.1.2.1 (row nw ns w))
    exact ⟨V,(sat n V).mpr ⟨s,W,g,ns,w,r,v⟩⟩)
  have data {n V} (nv : M.PairMember I n V C) := (sat n V).mp (pick n V nv)
  have inY {n V} (nv : M.PairMember I n V C) : M.MemberSubset V Y := by
    obtain ⟨s,W,g,ns,w,r,v⟩ := data nv
    exact fun x xv => ((v x).mp xv).elim fun p px => b.1.1.output_mem_of_pairMember ((r.2 p x).mp px).2
  have sub {n V} (nv : M.PairMember I n V C) : M.MemberSubset V ω := fun x xv => yw x (inY nv x xv)
  have size {n V} (nv : M.PairMember I n V C) :
      ∃ s, M.SuccessorOf s n ∧ M.mem s ω ∧ M.Equinumerous I s V := by
    obtain ⟨s,W,g,ns,w,r,v⟩ := data nv
    obtain ⟨t,nt,tw⟩ := hω.1.2 n (cf.input_mem_of_pairMember nv)
    have gf := r.isSetFunctionFromTo b.1.1 (row (cf.input_mem_of_pairMember nv) ns w)
    have gi : M.IsSetInjectionFromTo I g W Y := ⟨gf,fun p q x px qx =>
      b.1.2 p q x ((r.2 p x).mp px).2 ((r.2 q x).mp qx).2⟩
    exact ⟨s,ns,nt.eq h.1 ns ▸ tw,(ZF.equinumerous_cartesianRow h I w).trans h I ⟨g,md_range_bij_l I gi v⟩⟩
  refine ⟨C,⟨cf.1,cf.2.1,?_,?_⟩,?_,?_⟩
  · intro n V nv
    obtain ⟨s,ns,sw,f⟩ := size nv
    obtain ⟨g,gf⟩ := f
    exact ⟨sub nv,⟨s,sw,((show M.Equinumerous I s V from ⟨g,gf⟩).symm h I).imp fun _ b => b.1⟩,
      (gf.1.1.2.2 n ns.predecessor_mem).imp fun x hx => hx.1⟩
  · intro n m V U ne nv mu x xv xu
    obtain ⟨s,W,g,_,w,r,v⟩ := data nv
    obtain ⟨t,L,k,_,l,j,u⟩ := data mu
    obtain ⟨p,px⟩ := (v x).mp xv
    obtain ⟨q,qx⟩ := (u x).mp xu
    obtain ⟨pw,pf⟩ := (r.2 p x).mp px
    obtain ⟨ql,qf⟩ := (j.2 q x).mp qx
    have e := b.1.2 p q x pf qf
    obtain ⟨a,_,pa⟩ := (w p).mp pw
    obtain ⟨b,_,pb⟩ := (l p).mp (e.symm ▸ ql)
    exact ne (I.injective pa pb).1
  · intro x xw
    obtain ⟨p,pd,px⟩ := b.2 x xw
    obtain ⟨n,nw,s,ns,i,is,pi⟩ := (d p).mp pd
    obtain ⟨V,_,nv⟩ := cf.2.2 n nw
    obtain ⟨t,W,g,nt,w,r,v⟩ := data nv
    exact ⟨n,nw,V,nv,(v x).mpr ⟨p,(r.2 p x).mpr ⟨(w p).mpr ⟨i,ns.eq h.1 nt ▸ is,pi⟩,px⟩⟩⟩
  · intro k kw
    obtain ⟨V,_,kv⟩ := cf.2.2 k kw
    obtain ⟨s,ns,_,b⟩ := size kv
    exact ⟨k,kw,md_width_in_l I h kv (inY kv) (fun _ => id) (md_le_trans_l I h
      (ZF.exists_inclusionInjection h I (fun i hi => (ns i).mpr (.inl hi))) (b.imp fun _ f => f.1))⟩

/-- 自然数底集上的辅助分块，供初始阶段直接调用。 -/
theorem md_aux_blocks_l (Z : M.Models ZFC) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ C, Md_blocks_d I ω C ∧ Md_fat_d I ω C ω :=
  md_aux_blocks_on_l I Z hω (fun _ => id) (Structure.Equinumerous.refl (ZFC.models_zf_l Z) I ω)

end PseudocompactMAD
