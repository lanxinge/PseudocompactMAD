import PseudocompactMAD.Index
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointDiagonal
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 内部自然数的初段界与几乎不交 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_bdd_d / md_bdd_m (ω X) in M :=
  ⟪∃ b ∈ ω, X ⊆ b⟫

set_predicate Md_orth_d / md_orth_m (ω X Y) in M :=
  ⟪∃ b ∈ ω, ∀ x ∈ X, x ∈ Y → x ∈ b⟫

set_predicate Md_almost_d / md_almost_m (ω X Y) in M :=
  ⟪∃ b ∈ ω, ∀ x ∈ X, ¬ x ∈ b → x ∈ Y⟫

set_predicate Md_orth_family_d / md_orth_family_m (ω E X) in M :=
  ⟪∀ e ∈ E, Md_orth_d(ω, X, e)⟫

theorem md_ord_le_l {α i j : M.Domain} (o : M.IsOrdinal α)
    (ii : M.mem i α) (jj : M.mem j α) (n : ¬ M.mem j i) : M.MemberSubset i j := by
  rcases o.wellOrder.linear.compare i ii j jj with eq | lt | gt
  · exact fun x => (eq x).mp
  · exact (o.mem jj).transitive i lt
  · exact (n gt).elim

theorem md_omega_max_l (K : M.Models KP) {ω a b : M.Domain}
    (hω : M.IsOmega ω) (aw : M.mem a ω) (bw : M.mem b ω) :
    ∃ m, M.mem m ω ∧ M.MemberSubset a m ∧ M.MemberSubset b m ∧
      ∀ n, M.mem n ω → M.mem m n → M.mem a n ∧ M.mem b n := by
  let o := hω.isOrdinal K
  rcases o.wellOrder.linear.compare a aw b bw with eq | lt | gt
  · exact ⟨b,bw,fun x => (eq x).mp,fun _ => id,fun n nw bn =>
      ⟨(K.1.eq_of_same_members a b eq).symm ▸ bn,bn⟩⟩
  · exact ⟨b,bw,(o.mem bw).transitive a lt,fun _ => id,fun n nw bn =>
      ⟨(o.mem nw).transitive b bn a lt,bn⟩⟩
  · exact ⟨a,aw,fun _ => id,(o.mem aw).transitive b gt,fun n nw an =>
      ⟨an,(o.mem nw).transitive a an b gt⟩⟩

theorem md_orth_symm_l {ω X Y : M.Domain} (a : Md_orth_d ω X Y) : Md_orth_d ω Y X :=
  a.imp fun _ hb => ⟨hb.1,fun x xy xx => hb.2 x xx xy⟩

theorem md_orth_sub_l {ω X Y A B : M.Domain}
    (a : Md_orth_d ω X Y) (xa : M.MemberSubset A X) (yb : M.MemberSubset B Y) : Md_orth_d ω A B :=
  a.imp fun _ hb => ⟨hb.1,fun x t u => hb.2 x (xa x t) (yb x u)⟩

theorem md_orth_union_l (h : M.Models KP) {ω X Y U A : M.Domain} (hω : M.IsOmega ω)
    (xx : Md_orth_d ω X A) (yy : Md_orth_d ω Y A) (u : M.IsUnionOfTwo U X Y) : Md_orth_d ω U A := by
  obtain ⟨a,aw,xa⟩ := xx
  obtain ⟨b,bw,yb⟩ := yy
  obtain ⟨m,mw,am,bm,_⟩ := md_omega_max_l h hω aw bw
  exact ⟨m,mw,fun x xu xe => ((u x).mp xu).elim
    (fun xX => am x (xa x xX xe)) (fun xY => bm x (yb x xY xe))⟩

/-- 自然数子集的有界性恰为内部有限性。 -/
theorem md_bdd_finite_l (h : M.Models ZF) {ω X : M.Domain} (hω : M.IsOmega ω)
    (xw : M.MemberSubset X ω) : Md_bdd_d ω X ↔ Finite_d I ω X := by
  refine ⟨fun ⟨b,bw,xb⟩ => ⟨b,bw,ZF.exists_inclusionInjection h I xb⟩,?_⟩
  intro fin
  classical
  by_cases ne : ∃ x, M.mem x X
  · obtain ⟨m,mx,top⟩ := ZF.finite_max_l I h hω (hω.isOrdinal (ZF.modelsKP h)) fin xw ne
    obtain ⟨s,ms,sw⟩ := hω.1.2 m (xw m mx)
    refine ⟨s,sw,fun x xx => ?_⟩
    rcases top x xx with lt | e
    · exact (ms x).mpr (.inl lt)
    · exact e.symm ▸ ms.predecessor_mem
  · obtain ⟨z,_,zw⟩ := hω.1.1
    exact ⟨z,zw,fun x xx => (ne ⟨x,xx⟩).elim⟩

theorem md_cof_iff_l (K : M.Models KP) {ω X : M.Domain} (hω : M.IsOmega ω)
    (xw : M.MemberSubset X ω) : Md_cof_d ω X ↔ ¬ Md_bdd_d ω X := by
  have o := hω.isOrdinal K
  refine ⟨?_,?_⟩
  · rintro c ⟨b,bw,xb⟩
    obtain ⟨n,nx,bn⟩ := c.2 b bw
    exact KP.mem_irrefl_d K b ((o.mem bw).transitive n (xb n nx) b bn)
  · intro no
    refine ⟨xw,fun b bw => Classical.byContradiction fun nb => ?_⟩
    obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
    apply no
    refine ⟨s,sw,fun x xx => ?_⟩
    rcases o.wellOrder.linear.compare x (xw x xx) b bw with eq | lt | gt
    · exact (K.1.eq_of_same_members x b eq).symm ▸ bs.predecessor_mem
    · exact (bs x).mpr (.inl lt)
    · exact (nb ⟨x,xx,gt⟩).elim

/-- 内部无限集合可实际编号一列互异的成员。 -/
theorem md_omega_in_l (Z : M.Models ZFC) {ω X : M.Domain} (hω : M.IsOmega ω)
    (n : ¬ Finite_d I ω X) : M.CardinalLessOrEqual I ω X := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨κ,c,e⟩ := ZFC.cardinal_rep_l I Z X
  have et := e
  obtain ⟨F,f⟩ := e
  have sub : M.MemberSubset ω κ := by
    rcases o.trichotomy h.1 c.1 (KP.difference_exists_d K) (KP.intersection_exists_d K ω κ) with eq | lt | gt
    · exact fun x => (eq x).mp
    · exact c.1.transitive ω lt
    · obtain ⟨G,g⟩ := et.symm h I
      exact (n ⟨κ,gt,G,g.1⟩).elim
  exact md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) ⟨F,f.1⟩

private set_predicate Md_meet_bound_d / md_meet_bound_m (X e b) in M :=
  ⟪∀ x ∈ X, x ∈ e → x ∈ b⟫

/-- 对内部有限族统一取自然数截断。 -/
theorem md_finite_meet_bound_l (Z : M.Models ZFC) {ω A X : M.Domain}
    (hω : M.IsOmega ω) (fa : Finite_d I ω A)
    (ha : ∀ e, M.mem e A → Md_orth_d ω X e) :
    ∃ b, M.mem b ω ∧ ∀ e, M.mem e A → ∀ x, M.mem x X → M.mem x e → M.mem x b := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 1 := {code := closedₛ md_meet_bound_m (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => X,fun _ => X⟩
  have read e b : φ.denote η e b ↔ Md_meet_bound_d X e b :=
    readₛ md_meet_bound_sat_l ..
  obtain ⟨F,f,ff⟩ := ZFC.uniformize_formula_l I Z φ η (Y := ω) (fun e ea =>
    (ha e ea).imp fun b hb => ⟨hb.1,(read e b).mpr hb.2⟩)
  obtain ⟨V,v⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have fv : M.IsSetFunctionFromTo I F A V := ⟨f.1,f.2.1,fun e ea =>
    (f.2.2 e ea).imp fun b hb => ⟨(v b).mpr ⟨e,hb.2⟩,hb.2⟩⟩
  have vw : M.MemberSubset V ω := fun b bv => ((v b).mp bv).elim fun _ eb => f.output_mem_of_pairMember eb
  have fin := ZF.finite_image_l I h hω fa fv
    (fun b bv => ((v b).mp bv).imp fun e eb => ⟨f.input_mem_of_pairMember eb,eb⟩)
  obtain ⟨m,mw,vm⟩ := (md_bdd_finite_l I h hω vw).mpr fin
  refine ⟨m,mw,fun e ea x xx xe => ?_⟩
  obtain ⟨b,bv,eb⟩ := fv.2.2 e ea
  exact (hω.members_areOrdinals (ZF.modelsKP h) m mw).transitive b (vm b bv) x
    ((read e b).mp (ff e b eb) x xx xe)

/-- 模型内编号的有限段具有实际有限值域。 -/
theorem md_finite_range_l (h : M.Models ZF) {ω F b : M.Domain}
    (hω : M.IsOmega ω) (bw : M.mem b ω) (f : M.IsSetFunction I F) (d : M.IsDomainOf I ω F) :
    ∃ V, Finite_d I ω V ∧
      ∀ x, M.mem x V ↔ ∃ i, M.mem i b ∧ M.PairMember I i x F := by
  obtain ⟨G,g⟩ := ZF.exists_restriction h I F b
  have sg := hω.transitive (ZF.modelsKP h) b bw
  have fg := g.isSetFunction f
  have dg := g.isDomainOf d sg
  obtain ⟨V,v⟩ := ZF.exists_range_of_setFunction h I fg dg
  have gv : M.IsSetFunctionFromTo I G b V := ⟨fg,dg,fun i ib =>
    ((dg i).mp ib).imp fun x hx => ⟨(v x).mpr ⟨i,hx⟩,hx⟩⟩
  exact ⟨V,ZF.finite_image_l I h hω ⟨b,bw,ZF.exists_inclusionInjection h I (fun _ => id)⟩ gv
    (fun x xv => ((v x).mp xv).imp fun i ix => ⟨gv.input_mem_of_pairMember ix,ix⟩),
    fun x => (v x).trans (exists_congr fun i => g.2 i x)⟩

end PseudocompactMAD
