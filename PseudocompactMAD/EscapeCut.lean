import PseudocompactMAD.EscapeBranch
import PseudocompactMAD.Carrying

/-! # 收集一条树外分支的有限覆盖见证 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_other_side_d / md_other_side_m (b z U Y A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ Y ∧
    ((Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ ¬ x ∈ U) ∨
      (¬ Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ x ∈ U))⟫

set_predicate Md_cover_row_d / md_cover_row_m[𝒞] (ω D E S ν z F ℓ j H) in M using I :=
  ⟪H ⊆ E ∧ Finite_d(ω, H) ∧
    (∀ e p, Formula.satisfies_orderedPairMem_iff(e, p, ℓ) →
      Formula.satisfies_isRestriction_iff(p, ν, j) → e ∈ H) ∧
    ∃ n Y A t b U Z, Formula.satisfies_orderedPairMem_iff(n, Y, F) ∧
      Formula.satisfies_isRestriction_iff(t, ν, j) ∧ Formula.satisfies_orderedPairMem_iff(j, b, ν) ∧
      Formula.satisfies_orderedPairMem_iff(t, U, S) ∧ Md_other_side_d(b, z, U, Y, A) ∧
      Z ∈ D ∧ ∀ x ∈ A, x ∈ Z ∨ ∃ e ∈ H, x ∈ e⟫

theorem md_other_side_exists_l (K : M.Models KP) (b z U Y : M.Domain) :
    ∃ A, Md_other_side_d (M := M) b z U Y A := by
  obtain ⟨L,R,lr⟩ := md_slice_exists_l K Y U
  classical
  by_cases bz : b = z
  · exact ⟨R,fun x => (lr.2 x).trans (and_congr_right fun _ =>
      ⟨fun nu => .inl ⟨bz,nu⟩,fun h => h.elim And.right (fun h => (h.1 bz).elim)⟩)⟩
  · exact ⟨L,fun x => (lr.1 x).trans (and_congr_right fun _ =>
      ⟨fun xu => .inr ⟨bz,xu⟩,fun h => h.elim (fun h => (bz h.1).elim) And.right⟩)⟩

theorem md_range_card_l (Z : M.Models ZFC) {F D : M.Domain}
    (f : M.IsSetFunction I F) (d : M.IsDomainOf I D F) :
    ∃ A, M.IsRangeOf I A F ∧ M.CardinalLessOrEqual I A D := by
  obtain ⟨A,r⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l Z) I f d
  have g : M.IsSetFunctionFromTo I F D A := ⟨f,d,fun i id₀ => ((d i).mp id₀).imp
    fun a ia => ⟨(r a).mpr ⟨i,ia⟩,ia⟩⟩
  exact ⟨A,r,ZFC.surjection_bound_l I Z g
    (fun x xa => ((r x).mp xa).imp fun i ix => ⟨g.input_mem_of_pairMember ix,ix⟩)⟩

theorem md_small_by_l (h : M.Models ZF) {κ μ A : M.Domain}
    (κc : M.IsCardinal I κ) (mk : M.mem μ κ) (le : M.CardinalLessOrEqual I A μ) :
    M.CardinalLess I A κ :=
  ⟨md_le_trans_l I h le (ZF.exists_inclusionInjection h I (κc.1.transitive μ mk)),
    fun eq => (ZF.cardinal_not_le_member_l I h κc mk) (md_le_trans_l I h
      ((eq.symm h I).imp fun _ hf => hf.1) le)⟩

/-- 每坐标添入至多一个旧前缀的主人，再对所有这些实际有限集取并。 -/
theorem md_escape_cover_l (Z : M.Models ZFC) {ω κ J D E B S z X T δ ν F ℓ : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (p : Md_escape_chain_d I ω κ J B S z X T δ ν F)
    (cover : ∀ A, M.mem A J → Md_covered_d I ω D E A)
    (inj : M.IsSetInjective I ℓ) (dom : M.IsDomainOf I E ℓ) :
    ∃ μ H, M.mem μ κ ∧ M.CardinalLessOrEqual I δ μ ∧ M.MemberSubset H E ∧
      M.CardinalLessOrEqual I H μ ∧ ∀ j, M.mem j δ →
        ∃ A, M.MemberSubset A H ∧ Md_cover_row_d I ω D E S ν z F ℓ j A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 8 := {
    code := closedₛ md_cover_row_m 𝒞 (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push D |>.push E |>.push S
    |>.push ν |>.push z |>.push F |>.push ℓ
  have sat j A : φ.denote η j A ↔ Md_cover_row_d I ω D E S ν z F ℓ j A :=
    readₛ md_cover_row_sat_l I h.1 ..
  obtain ⟨_,G,g,hg⟩ := ZFC.collect_choice_l I Z φ η δ (by
    intro j jd
    obtain ⟨b,_,jb⟩ := p.label.2.2 j jd
    obtain ⟨t,tn⟩ := ZF.exists_restriction h I ν j
    obtain ⟨n,Y,U,L,R,ny,tu,lr,rej⟩ := p.rejected j b t jb tn
    obtain ⟨A,side,cover₀⟩ : ∃ A, Md_other_side_d b z U Y A ∧ M.mem A J := by
      rcases rej with ⟨bz,r⟩ | ⟨bz,l⟩
      · exact ⟨R,fun x => (lr.2 x).trans (and_congr_right fun _ =>
          ⟨fun nu => .inl ⟨bz,nu⟩,fun h => h.elim And.right (fun h => (h.1 bz).elim)⟩),r⟩
      · exact ⟨L,fun x => (lr.1 x).trans (and_congr_right fun _ =>
          ⟨fun xu => .inr ⟨bz,xu⟩,fun h => h.elim (fun h => (bz h.1).elim) And.right⟩),l⟩
    obtain ⟨H,Z,he,hf,zt,cover⟩ := cover A cover₀
    obtain ⟨W,wh,we,wf,owners⟩ : ∃ W, M.MemberSubset H W ∧ M.MemberSubset W E ∧ Finite_d I ω W ∧
        ∀ e p, M.PairMember I e p ℓ → M.IsRestrictionOf I p ν j → M.mem e W := by
      classical
      by_cases old : ∃ e p, M.PairMember I e p ℓ ∧ M.IsRestrictionOf I p ν j
      · obtain ⟨e,p,ep,pn⟩ := old
        obtain ⟨W,w⟩ := KP.exists_insert K H e
        have ee := (dom e).mpr ⟨p,ep⟩
        refine ⟨W,fun x xh => (w x).mpr (.inl xh),fun x xw => ((w x).mp xw).elim (he x) (fun e => e.symm ▸ ee),
          ZF.finite_insert_l I h hω hf w,fun a q aq qn => ?_⟩
        have eq := pn.eq h.1 qn
        exact (w a).mpr (.inr (inj a e q aq (eq ▸ ep)))
      · exact ⟨H,fun _ => id,he,hf,fun e p ep pn => (old ⟨e,p,ep,pn⟩).elim⟩
    exact ⟨W,(sat j W).mpr ⟨we,wf,owners,n,Y,A,t,b,U,Z,ny,tn,jb,tu,side,zt,
      fun x xa => (cover x xa).imp_right fun ⟨e,eh,xe⟩ => ⟨e,wh e eh,xe⟩⟩⟩)
  have row j A (ja : M.PairMember I j A G) := (sat j A).mp (hg j A ja)
  obtain ⟨A,ar,ad⟩ := md_range_card_l I Z g.1 g.2.1
  obtain ⟨H,hr⟩ := KP.exists_union K A
  obtain ⟨μ,mk,inf,dm,wm⟩ := ZF.common_cardinal_l I h κc.1.1 κc.2 p.length κc.2
  have hm := ZFC.infinite_union_l I Z hω inf (md_le_trans_l I h ad dm) hr (by
    intro W wa
    obtain ⟨j,jw⟩ := (ar W).mp wa
    exact md_le_trans_l I h (ZF.finite_countable_l I h hω (row j W jw).2.1) wm)
  refine ⟨μ,H,mk,dm,fun e eh => ?_,hm,?_⟩
  · obtain ⟨W,wa,ew⟩ := (hr e).mp eh
    obtain ⟨j,jw⟩ := (ar W).mp wa
    exact (row j W jw).1 e ew
  · intro j jd
    obtain ⟨W,_,jw⟩ := g.2.2 j jd
    exact ⟨W,fun e ew => (hr e).mpr ⟨W,(ar W).mpr ⟨j,jw⟩,ew⟩,row j W jw⟩

end PseudocompactMAD
