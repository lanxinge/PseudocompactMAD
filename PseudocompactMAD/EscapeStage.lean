import PseudocompactMAD.FatEscape
import PseudocompactMAD.Start

/-! # 由固定层和旧树生成当前阶段的临时分裂函数 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_stage_node_d / md_stage_node_m[𝒞] (κ B p) in M using I :=
  ⟪∃ i ∈ κ, Formula.satisfies_isFunctionFromTo_iff(p, i, B)⟫

set_predicate Md_stage_split_d / md_stage_split_m[𝒞] (ω κ B F A T e p U) in M using I :=
  ⟪∃ i ∈ κ, Formula.satisfies_isFunctionFromTo_iff(p, i, B) ∧
    ((Md_fixed_level_d(ω, i) ∧ Formula.satisfies_orderedPairMem_iff(i, U, F)) ∨
      (¬ Md_fixed_level_d(ω, i) ∧
        ((p ∈ T ∧ Formula.satisfies_orderedPairMem_iff(p, U, A)) ∨
          (¬ p ∈ T ∧ Formula.satisfies_extensionalEq_iff_eq(U, e)))))⟫

/-- 固定层取预定分裂，旧的可调节点沿用记录，新遇到的可调节点临时取空集。 -/
theorem md_stage_splits_l (h : M.Models ZF) {ω κ B F A T : M.Domain}
    (ko : M.IsOrdinal κ) (f : Md_fixed_assignment_d I ω κ F) (a : M.IsSetFunction I A)
    (recorded : ∀ p i, M.mem p T → M.mem i κ → M.IsSetFunctionFromTo I p i B →
      ¬ Md_fixed_level_d I ω i → ∃ U, M.PairMember I p U A)
    (subsets : ∀ p U, M.PairMember I p U A → M.MemberSubset U ω) :
    ∃ e S, (∀ x, ¬ M.mem x e) ∧ M.IsSetFunction I S ∧
      ∀ p U, M.PairMember I p U S ↔ Md_stage_split_d I ω κ B F A T e p U := by
  classical
  let K := ZF.modelsKP h
  obtain ⟨e,ze⟩ := KP.exists_empty K
  obtain ⟨P,pp⟩ := ZF.exists_powerSet h ω
  obtain ⟨D,d⟩ := ZF.exists_cartesianProduct h I κ B
  obtain ⟨Q,q⟩ := ZF.exists_powerSet h D
  let φ : UnarySchema 2 := {code := closedₛ md_stage_node_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push B
  have sat p : φ.denote η p ↔ Md_stage_node_d I κ B p := readₛ md_stage_node_sat_l I h.1 ..
  obtain ⟨N,n⟩ := ZF.separation_exists_d h φ η Q
  have node p : M.mem p N ↔ Md_stage_node_d I κ B p := by
    refine (n p).trans ⟨fun np => (sat p).mp np.2,fun np => ⟨(q p).mpr ?_,(sat p).mpr np⟩⟩
    obtain ⟨i,ik,fp⟩ := np
    intro v vp
    obtain ⟨j,b,c⟩ := fp.1.1 v vp
    have jb : M.PairMember I j b p := ⟨v,c,vp⟩
    exact (d v).mpr ⟨j,ko.transitive i ik j (fp.input_mem_of_pairMember jb),b,fp.output_mem_of_pairMember jb,c⟩
  let ψ : BinarySchema 7 := {
    code := closedₛ md_stage_split_m 𝒞 (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push B |>.push F |>.push A |>.push T |>.push e
  have read p U : ψ.denote ξ p U ↔ Md_stage_split_d I ω κ B F A T e p U :=
    readₛ md_stage_split_sat_l I h.1 ..
  obtain ⟨S,s,ss⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ ξ (source := N) (target := P) (by
    intro p pn
    obtain ⟨i,ik,g⟩ := (node p).mp pn
    by_cases fixed : Md_fixed_level_d I ω i
    · obtain ⟨U,iu⟩ := f.fixed i ik fixed
      exact ⟨U,(read p U).mpr ⟨i,ik,g,.inl ⟨fixed,iu⟩⟩⟩
    · by_cases pt : M.mem p T
      · obtain ⟨U,pu⟩ := recorded p i pt ik g fixed
        exact ⟨U,(read p U).mpr ⟨i,ik,g,.inr ⟨fixed,.inl ⟨pt,pu⟩⟩⟩⟩
      · exact ⟨e,(read p e).mpr ⟨i,ik,g,.inr ⟨fixed,.inr ⟨pt,rfl⟩⟩⟩⟩)
    (fun p _ U V u v => by
      obtain ⟨i,_,g,l⟩ := (read p U).mp u
      obtain ⟨j,_,k,r⟩ := (read p V).mp v
      have ij := h.1.eq_of_same_members i j fun x => (g.2.1 x).trans (k.2.1 x).symm
      subst j
      rcases l with ⟨fi,iu⟩ | ⟨fi,(⟨pt,pu⟩ | ⟨pt,ue⟩)⟩ <;>
        rcases r with ⟨fj,iv⟩ | ⟨fj,(⟨qt,pv⟩ | ⟨qt,ve⟩)⟩
      · exact f.graph.2 i U V iu iv
      · exact (fj fi).elim
      · exact (fj fi).elim
      · exact (fi fj).elim
      · exact a.2 p U V pu pv
      · exact (qt pt).elim
      · exact (fi fj).elim
      · exact (pt qt).elim
      · exact ue.trans ve.symm)
    (fun p U _ hu => (pp U).mpr (by
      obtain ⟨i,_,_,l⟩ := (read p U).mp hu
      rcases l with ⟨_,iu⟩ | ⟨_,(⟨_,pu⟩ | ⟨_,rfl⟩)⟩
      · exact f.subsets i U iu
      · exact subsets p U pu
      · exact fun x xe => (ze x xe).elim))
  have seen p U : M.PairMember I p U S ↔ Md_stage_split_d I ω κ B F A T e p U :=
    (ss p U).trans ⟨fun v => (read p U).mp v.2,fun v => ⟨(node p).mpr (v.imp fun _ w => ⟨w.1,w.2.1⟩),
      (read p U).mpr v⟩⟩
  exact ⟨e,S,ze,s.1,seen⟩

theorem md_escape_stage_l (h : M.Models ZF) {ω κ B C E F A T : M.Domain}
    (ko : M.IsOrdinal κ) (f : Md_fixed_assignment_d I ω κ F) (a : M.IsSetFunction I A)
    (recorded : ∀ p i, M.mem p T → M.mem i κ → M.IsSetFunctionFromTo I p i B →
      ¬ Md_fixed_level_d I ω i → ∃ U, M.PairMember I p U A)
    (subsets : ∀ p U, M.PairMember I p U A → M.MemberSubset U ω)
    (repeat₀ : ∀ i U, M.PairMember I i U F → ∀ j, M.mem j κ →
      ∃ k, M.mem k κ ∧ M.mem j k ∧ Md_fixed_level_d I ω k ∧ M.PairMember I k U F)
    (positive : ∀ Y, Md_fat_pos_d I ω C E Y → ∃ i U L R, M.PairMember I i U F ∧
      Md_slice_d Y U L R ∧ Md_fat_pos_d I ω C E L ∧ Md_fat_pos_d I ω C E R) :
    ∃ e S, (∀ x, ¬ M.mem x e) ∧ Md_fat_splitting_d I ω κ C E B S ∧
      ∀ p U, M.PairMember I p U S ↔ Md_stage_split_d I ω κ B F A T e p U := by
  obtain ⟨e,S,ze,s,seen⟩ := md_stage_splits_l I h ko f a recorded subsets
  refine ⟨e,S,ze,⟨s,fun i ik p fp => ?_,?_⟩,seen⟩
  · classical
    by_cases fix : Md_fixed_level_d I ω i
    · obtain ⟨U,iu⟩ := f.fixed i ik fix
      exact ⟨U,(seen p U).mpr ⟨i,ik,fp,.inl ⟨fix,iu⟩⟩⟩
    · by_cases pt : M.mem p T
      · obtain ⟨U,pu⟩ := recorded p i pt ik fp fix
        exact ⟨U,(seen p U).mpr ⟨i,ik,fp,.inr ⟨fix,.inl ⟨pt,pu⟩⟩⟩⟩
      · exact ⟨e,(seen p e).mpr ⟨i,ik,fp,.inr ⟨fix,.inr ⟨pt,rfl⟩⟩⟩⟩
  · intro Y yp j jk
    obtain ⟨i,U,L,R,iu,lr,lp,rp⟩ := positive Y yp
    obtain ⟨k,kk,jk,fk,ku⟩ := repeat₀ i U iu j jk
    exact ⟨k,kk,jk,fun p fp => ⟨U,L,R,(seen p U).mpr ⟨k,kk,fp,.inl ⟨fk,ku⟩⟩,lr,lp,rp⟩⟩

end PseudocompactMAD
