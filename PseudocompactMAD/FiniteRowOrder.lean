import PseudocompactMAD.Orthogonal

/-! # 有限自然数集的内部递增枚举 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 有限自然数集沿成员序得到实际保序编号。 -/
theorem md_fin_ord_enum_l (h : M.Models ZF) {ω X : M.Domain}
    (hω : M.IsOmega ω) (xw : M.MemberSubset X ω) (fin : Finite_d I ω X) :
    ∃ k f, M.mem k ω ∧ M.IsSetBijectionFromTo I f k X ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨R,k,rel,ord,tp⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal h I o xw
  have ko := tp.isOrdinal h I ord
  obtain ⟨g,gc,range⟩ := tp
  have gf : M.IsSetFunctionFromTo I g X k := ⟨gc.1,gc.2.1,fun x xx =>
    ((gc.2.1 x).mp xx).imp fun i xi => ⟨(range i).mpr ⟨x,xi⟩,xi⟩⟩
  obtain ⟨f,ff,pairs⟩ := ZF.exists_inverseBijectionWithPairs h I ⟨⟨gf,gc.isSetInjective h I ord⟩,
    fun i ik => ((range i).mp ik).imp fun x xi => ⟨gf.input_mem_of_pairMember xi,xi⟩⟩
  obtain ⟨b,bw,finit⟩ := fin
  have small (sub : M.MemberSubset ω k) : False := ZF.omega_not_le_finite_l I h hω b bw
    (md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) (md_le_trans_l I h ⟨f,ff.1⟩ finit))
  have kw : M.mem k ω := by
    rcases o.trichotomy h.1 ko (KP.difference_exists_d K) (KP.intersection_exists_d K ω k) with same | wk | kw
    · exact (small (fun x => (same x).mp)).elim
    · exact (small (ko.transitive ω wk)).elim
    · exact kw
  exact ⟨k,f,kw,ff,fun i j x y ij ix jy =>
    ((rel x y).mp ((gc.relation_iff_mem h I ord ((pairs i x).mp ix) ((pairs j y).mp jy)).mpr ij)).2.2⟩

end PseudocompactMAD
