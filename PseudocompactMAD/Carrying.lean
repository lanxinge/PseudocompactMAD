import PseudocompactMAD.SmallTree

/-! # 逐坐标的有限例外与标签有效性 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 固定候补前缀所需的旧分裂及其有限例外界。 -/
set_predicate Md_old_label_d / md_old_label_m[𝒞] (ω z P ν Old) in M using I :=
  ⟪∀ α b p, Formula.satisfies_orderedPairMem_iff(α, b, ν) → Formula.satisfies_isRestriction_iff(p, ν, α) →
    ∃ U, Formula.satisfies_orderedPairMem_iff(p, U, Old) ∧ ∃ n ∈ ω,
      ∀ x ∈ P, x ∉ n → (x ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(b, z))⟫

/-- 新标签在旧前缀、固定层和可调层各自满足对应切分。 -/
def Md_carried_d (ω β z r l Old F S : M.Domain) : Prop :=
  ∀ α b p, M.PairMember I α b l → M.IsRestrictionOf I p l α →
    ∃ U, ((M.mem α β ∧ M.PairMember I p U Old) ∨
        (¬ M.mem α β ∧ Md_fixed_level_d I ω α ∧ M.PairMember I α U F) ∨
        (¬ M.mem α β ∧ ¬ Md_fixed_level_d I ω α ∧ M.PairMember I p U S)) ∧
      ∃ n, M.mem n ω ∧ ∀ x, M.mem x r → ¬ M.mem x n → (M.mem x U ↔ b = z)

theorem md_label_initial_l {ω γ ρ B ν L R H W f z o l : M.Domain}
    (s : Md_slots_d I ω γ ρ L R) (nv : M.IsSetFunctionFromTo I ν γ B)
    (a : Md_label_d I ρ B ν L R H W f z o l) : M.IsRestrictionOf I ν l γ := by
  refine ⟨nv.1.1,fun α b => ⟨fun nb => ⟨nv.input_mem_of_pairMember nb,(a.2 α b).mpr (.inl nb)⟩,?_⟩⟩
  rintro ⟨ag,lb⟩
  rcases (a.2 α b).mp lb with nb | ⟨i,il,ib⟩ | ⟨i,j,U,Q,ir,ij,iu,jq,c⟩
  · exact nb
  · exact (s.left_new i α il ag).elim
  · exact (s.right_new i α ir ag).elim

/-- 前 j 个选点的实际值域有限，去掉它们后所有点均落入第 j 层的储池。 -/
theorem md_sample_tail_l (h : M.Models ZF) {ω C N W G K f z o P H F r j Q : M.Domain}
    (hω : M.IsOmega ω) (a : Md_walk_d I ω W G K f z o P H)
    (data : Md_samples_d I ω C N H F r) (jw : M.mem j ω) (jq : M.PairMember I j Q H) :
    ∃ n, M.mem n ω ∧ ∀ x, M.mem x r → ¬ M.mem x n → M.mem x Q := by
  let kp := ZF.modelsKP h
  let o := hω.isOrdinal kp
  obtain ⟨G,g⟩ := ZF.exists_restriction h I F j
  have gf := g.isSetFunctionFromTo data.1 (o.transitive j jw)
  obtain ⟨Y,y⟩ := ZF.exists_range_of_setFunction h I gf.1 gf.2.1
  have sy : M.MemberSubset Y ω := fun x hx => ((y x).mp hx).elim fun i ix => gf.output_mem_of_pairMember ix
  have gy : M.IsSetFunctionFromTo I G j Y := ⟨gf.1,gf.2.1,fun i hi =>
    (gf.2.2 i hi).imp fun x hx => ⟨(y x).mpr ⟨i,hx.2⟩,hx.2⟩⟩
  have fin := ZF.finite_image_l I h hω ⟨j,jw,ZF.exists_inclusionInjection h I (fun _ => id)⟩ gy
    (fun x hx => ((y x).mp hx).imp fun i ix => ⟨gf.input_mem_of_pairMember ix,ix⟩)
  obtain ⟨n,nw,yn⟩ : ∃ n, M.mem n ω ∧ M.MemberSubset Y n := by
    classical
    by_cases ne : ∃ x, M.mem x Y
    · obtain ⟨m,my,top⟩ := ZF.finite_max_l I h hω o fin sy ne
      obtain ⟨s,ms,sw⟩ := hω.1.2 m (sy m my)
      refine ⟨s,sw,fun x xy => ?_⟩
      rcases top x xy with lt | eq
      · exact (ms x).mpr (.inl lt)
      · subst x
        exact ms.predecessor_mem
    · obtain ⟨e,_,ew⟩ := hω.1.1
      exact ⟨e,ew,fun x xy => (ne ⟨x,xy⟩).elim⟩
  refine ⟨n,nw,fun x xr xn => ?_⟩
  obtain ⟨i,ix⟩ := (data.2.1 x).mp xr
  obtain ⟨d,V,T,in₁,nv,it,xv,xt⟩ := data.2.2 i x ix
  have iw := data.1.input_mem_of_pairMember ix
  rcases o.wellOrder.linear.compare i iw j jw with eq | lt | gt
  · have e := h.1.eq_of_same_members i j eq
    subst i
    exact a.graph.2 j T Q it jq ▸ xt
  · exact (xn (yn x ((y x).mpr ⟨i,(g.2 i x).mpr ⟨lt,ix⟩⟩))).elim
  · have nest := md_nested_l I h hω a.graph a.domain
      (fun i j X Y ij ix jy => by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := a.edge i j X Y ij ix jy
        exact md_step_subset_l I (md_follow_step_l I s))
    exact nest i iw j gt Q T jq it x xt

/-- 固定侧的标签位与下一层整个储池一致。 -/
theorem md_fixed_bit_agree_l {P U S a Q z o b t : M.Domain} (ne : z ≠ o)
    (f : Md_follow_d I z o t U S a P Q) (bd : Md_fixed_bit_d Q U z o b) :
    ∀ x, M.mem x Q → (M.mem x U ↔ b = z) := by
  obtain ⟨V,X,pv,dir,q⟩ := f
  rcases bd with ⟨qu,bz⟩ | ⟨nqu,bo⟩
  · exact fun x xq => iff_of_true (qu x xq) bz
  · have nx : ¬ M.mem X a := fun xa => nqu fun x xq =>
      ((q x).mp xq).2.elim And.right (fun h => (h.1 xa).elim)
    exact fun x xq => iff_of_false (((q x).mp xq).2.elim (fun h => (nx h.1).elim) And.right)
      (fun bz => ne (bz.symm.trans bo))

end PseudocompactMAD
