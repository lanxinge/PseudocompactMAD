import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix

/-! # 候补标签的前沿与单支淘汰 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 候补全标签同长且在树外，所有真前缀已经在树内。 -/
structure Md_frontier_d (T L ρ B : M.Domain) : Prop where
  label : ∀ a, M.mem a L → M.IsSetFunctionFromTo I a ρ B
  outside : ∀ a, M.mem a L → ¬ M.mem a T
  initial : ∀ a, M.mem a L → ∀ β, M.mem β ρ →
    ∀ p, M.IsRestrictionOf I p a β → M.mem p T

/-- 同域实际函数嵌在同一个函数图中时相等。 -/
theorem md_common_graph_l (h : Extensional M) {a b X Y f : M.Domain}
    (ha : M.IsSetFunctionFromTo I a X Y) (hb : M.IsSetFunctionFromTo I b X Y)
    (hf : M.IsSetFunction I f) (hₐ : M.MemberSubset a f) (hᵦ : M.MemberSubset b f) :
    a = b := by
  apply h.eq_of_same_members
  have le {g k} (hg : M.IsSetFunctionFromTo I g X Y) (hk : M.IsSetFunctionFromTo I k X Y)
      (hgf : M.MemberSubset g f) (hkf : M.MemberSubset k f) : M.MemberSubset g k := by
    intro p hp
    obtain ⟨i,v,c⟩ := hg.1.1 p hp
    have gi : M.PairMember I i v g := ⟨p,c,hp⟩
    obtain ⟨w,_,kw⟩ := hk.2.2 i (hg.input_mem_of_pairMember gi)
    have e := hf.2 i v w ⟨p,c,hgf p hp⟩
      (kw.elim fun q hq => ⟨q,hq.1,hkf q hq.2⟩)
    obtain ⟨q,c',qk⟩ := e.symm ▸ kw
    exact I.unique c c' ▸ qk
  exact fun p => ⟨le ha hb hₐ hᵦ p, le hb ha hᵦ hₐ p⟩

/-- 树外标签若和候补全标签相容，必延伸这条候补全标签。 -/
theorem md_frontier_below_l (K : M.Models KP) {T L ρ B a f β : M.Domain}
    (H : Md_frontier_d I T L ρ B) (ha : M.mem a L) (hρ : M.IsOrdinal ρ)
    (hβ : M.IsOrdinal β) (hf : M.IsSetFunctionFromTo I f β B) (hout : ¬ M.mem f T)
    (hc : M.MemberSubset f a ∨ M.MemberSubset a f) : M.MemberSubset a f := by
  rcases hc with hfa | haf
  · have hsub : M.MemberSubset β ρ := by
      intro i hi
      obtain ⟨v,_,p,c,hp⟩ := hf.2.2 i hi
      exact (H.label a ha).input_mem_of_pairMember ⟨p,c,hfa p hp⟩
    by_cases hlt : M.mem β ρ
    · exact (hout (H.initial a ha β hlt f
        ((Descriptive.ds_restrict_iff_l I hf (H.label a ha).1).mpr hfa))).elim
    · have e : β = ρ := by
        rcases hβ.trichotomy K.1 hρ (KP.difference_exists_d K)
          (KP.intersection_exists_d K β ρ) with eq | lt | gt
        · exact K.1.eq_of_same_members β ρ eq
        · exact (hlt lt).elim
        · exact (KP.mem_irrefl_d K ρ (hsub ρ gt)).elim
      subst β
      have e := md_common_graph_l I K.1 hf (H.label a ha) (H.label a ha).1 hfa
        (fun _ hp => hp)
      exact e ▸ fun _ hp => hp
  · exact haf

/-- 一个树外标签至多与一条候补全标签可比。 -/
theorem md_retire_one_l (K : M.Models KP) {T L ρ B f β : M.Domain}
    (H : Md_frontier_d I T L ρ B) (hρ : M.IsOrdinal ρ) (hβ : M.IsOrdinal β)
    (hf : M.IsSetFunctionFromTo I f β B) (hout : ¬ M.mem f T) :
    ∀ a b, M.mem a L → M.mem b L →
      (M.MemberSubset f a ∨ M.MemberSubset a f) →
      (M.MemberSubset f b ∨ M.MemberSubset b f) → a = b := by
  intro a b ha hb hₐ hᵦ
  exact md_common_graph_l I K.1 (H.label a ha) (H.label b hb) hf.1
    (md_frontier_below_l I K H ha hρ hβ hf hout hₐ)
    (md_frontier_below_l I K H hb hρ hβ hf hout hᵦ)

end PseudocompactMAD
