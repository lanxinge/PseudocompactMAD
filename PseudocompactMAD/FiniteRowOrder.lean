import PseudocompactMAD.Orthogonal

/-! # 自然数子集的内部递增枚举 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_ord_enum_l (h : M.Models ZF) {ω X : M.Domain}
    (hω : M.IsOmega ω) (xw : M.MemberSubset X ω) :
    ∃ k f, M.IsOrdinal k ∧ M.IsSetBijectionFromTo I f k X ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
  let o := hω.isOrdinal (ZF.modelsKP h)
  obtain ⟨R,k,rel,ord,tp⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal h I o xw
  have ko := tp.isOrdinal h I ord
  obtain ⟨g,gc,range⟩ := tp
  have gf : M.IsSetFunctionFromTo I g X k := ⟨gc.1,gc.2.1,fun x xx =>
    ((gc.2.1 x).mp xx).imp fun i xi => ⟨(range i).mpr ⟨x,xi⟩,xi⟩⟩
  obtain ⟨f,ff,pairs⟩ := ZF.exists_inverseBijectionWithPairs h I ⟨⟨gf,gc.isSetInjective h I ord⟩,
    fun i ik => ((range i).mp ik).imp fun x xi => ⟨gf.input_mem_of_pairMember xi,xi⟩⟩
  exact ⟨k,f,ko,ff,fun i j x y ij ix jy =>
    ((rel x y).mp ((gc.relation_iff_mem h I ord ((pairs i x).mp ix) ((pairs j y).mp jy)).mpr ij)).2.2⟩

/-- 有限自然数集沿成员序得到实际保序编号。 -/
theorem md_fin_ord_enum_l (h : M.Models ZF) {ω X : M.Domain}
    (hω : M.IsOmega ω) (xw : M.MemberSubset X ω) (fin : Finite_d I ω X) :
    ∃ k f, M.mem k ω ∧ M.IsSetBijectionFromTo I f k X ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨k,f,ko,ff,inc⟩ := md_ord_enum_l I h hω xw
  obtain ⟨b,bw,finit⟩ := fin
  have small (sub : M.MemberSubset ω k) : False := ZF.omega_not_le_finite_l I h hω b bw
    (md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) (md_le_trans_l I h ⟨f,ff.1⟩ finit))
  have kw : M.mem k ω := by
    rcases o.trichotomy h.1 ko (KP.difference_exists_d K) (KP.intersection_exists_d K ω k) with same | wk | kw
    · exact (small (fun x => (same x).mp)).elim
    · exact (small (ko.transitive ω wk)).elim
    · exact kw
  exact ⟨k,f,kw,ff,inc⟩

/-- 无限自然数子集的序型恰为 ω，编号遍及该集合。 -/
theorem md_cof_bij_l (h : M.Models ZF) {ω X : M.Domain} (hω : M.IsOmega ω) (x : Md_cof_d ω X) :
    ∃ f, M.IsSetBijectionFromTo I f ω X ∧
      ∀ i j a b, M.mem i j → M.PairMember I i a f → M.PairMember I j b f → M.mem a b := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨k,f,ko,b,inc⟩ := md_ord_enum_l I h hω x.1
  rcases o.trichotomy h.1 ko (KP.difference_exists_d K) (KP.intersection_exists_d K ω k) with eq | wk | kw
  · exact ⟨f,(h.1.eq_of_same_members ω k eq).symm ▸ b,inc⟩
  · obtain ⟨a,ax,wa⟩ := b.1.1.2.2 ω wk
    obtain ⟨g,r⟩ := ZF.exists_restriction h I f ω
    have sub := ko.transitive ω wk
    have d := r.isDomainOf b.1.1.2.1 sub
    exact (ZF.omega_not_le_finite_l I h hω a (x.1 a ax) ⟨g,⟨r.isSetFunction b.1.1.1,d,fun i iw =>
      ((d i).mp iw).imp fun z iz => ⟨inc i ω z a iw ((r.2 i z).mp iz).2 wa,iz⟩⟩,
      fun i j z iz jz => b.1.2 i j z ((r.2 i z).mp iz).2 ((r.2 j z).mp jz).2⟩).elim
  · exact ((md_cof_iff_l K hω x.1).mp x ((md_bdd_finite_l I h hω x.1).mpr
      ⟨k,kw,((show M.Equinumerous I k X from ⟨f,b⟩).symm h I).imp fun _ b => b.1⟩)).elim

end PseudocompactMAD
