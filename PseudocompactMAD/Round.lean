import PseudocompactMAD.Index

/-! # 一个同步候补层的完整后继步骤 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_union_fin_d / md_union_fin_m[𝒞] (ω A) in M using I :=
  ⟪(∀ P ∈ A, Finite_d(ω, P)) →
    ∀ V, Formula.satisfies_isUnion_iff(V, A) → Finite_d(ω, V)⟫

private theorem md_fin_union_l (h : M.Models ZF) {ω A V : M.Domain}
    (hω : M.IsOmega ω) (fin : Finite_d I ω A)
    (all : ∀ P, M.mem P A → Finite_d I ω P) (u : M.IsUnionOf V A) :
    Finite_d I ω V := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_union_fin_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat P : φ.denote η P ↔ Md_union_fin_d I ω P := readₛ md_union_fin_sat_l I h.1 _ _ _
  apply (sat A).mp (ZF.finite_ind_l I h hω φ η ?_ ?_ A fin) all V u
  · intro E e
    exact (sat E).mpr fun _ W w => ZF.finite_empty_l I h hω
      fun x hx => ((w x).mp hx).elim fun B hb => e B hb.1
  · intro E x F _ ih ins
    refine (sat F).mpr fun ff U u => ?_
    obtain ⟨W,w⟩ := KP.exists_union K E
    have fw := (sat E).mp ih (fun B be => ff B ((ins B).mpr (.inl be))) W w
    refine ZF.finite_union_l I h hω fw (ff x ((ins x).mpr (.inr rfl))) ?_
    intro a
    exact (u a).trans ⟨fun ⟨B,bf,ab⟩ => ((ins B).mp bf).elim
      (fun be => .inl ((w a).mpr ⟨B,be,ab⟩)) (fun e => .inr (e ▸ ab)),
      fun au => au.elim (fun aw => ((w a).mp aw).elim fun B hb =>
        ⟨B,(ins B).mpr (.inl hb.1),hb.2⟩) (fun ax => ⟨x,(ins x).mpr (.inr rfl),ax⟩)⟩

/-- 记录一次可调层产生的两侧子集。成员关系给出左右两个真实集合。 -/
set_predicate Md_child_d / md_child_m[𝒞] (S P X) in M using I :=
  ⟪∃ U, Formula.satisfies_orderedPairMem_iff(P, U, S) ∧
    (Md_cell_d(P, U, X) ∨ ∀ x, x ∈ X ↔ x ∈ P ∧ ¬ x ∈ U)⟫

private set_predicate Md_children_d / md_children_m[𝒞] (S P Y) in M using I :=
  ⟪∀ X, X ∈ Y ↔ Md_child_d(S, P, X)⟫

set_predicate Md_step_d / md_step_m[𝒞] (U S a P Q) in M using I :=
  ⟪∃ X, Md_child_d(S, P, X) ∧ Md_pick_d(X, U, a, Q)⟫

private set_predicate Md_adjust_choice_d / md_adjust_choice_m[𝒞] (ω C D P U) in M using I :=
  ⟪U ⊆ P ∧ Md_adjust_d(ω, C, P, D, U)⟫

/-- 在实际共同域 D 上，对有限层同时二分，随后用给定固定层分裂集 U 同步收缩。
返回的 E、层 B、可调分裂图 S 及固定侧向量 a 都是模型内的集合。 -/
theorem md_round_l (Z : M.Models ZFC) {ω C A D U : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (hD : Md_cof_d ω D)
    (hA : Finite_d I ω A) (hG : Md_joint_d I ω C A D) :
    ∃ E B S a, Md_cof_d ω E ∧ M.MemberSubset E D ∧ Finite_d I ω B ∧
      Md_joint_d I ω C B E ∧ M.IsSetFunction I S ∧ M.IsDomainOf I A S ∧
      (∀ P V, M.PairMember I P V S → M.MemberSubset V P) ∧
      ∀ Q, M.mem Q B ↔ ∃ P, M.mem P A ∧ Md_step_d I U S a P Q := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 3 := {
    code := closedₛ md_adjust_choice_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push D
  have sat P V : φ.denote η P V ↔ Md_adjust_choice_d I ω C D P V :=
    readₛ md_adjust_choice_sat_l I h.1 _ _ _ _ _ _
  obtain ⟨_,S,s,sv⟩ := ZFC.collect_choice_l I Z φ η A (fun P _ => by
    obtain ⟨V,v,a⟩ := md_adjust_exists_l I Z (P := P) hω hC hD.1
    exact ⟨V,(sat P V).mpr ⟨v,a⟩⟩)
  let ψ : BinarySchema 1 := {code := closedₛ md_children_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have pair P Y : ψ.denote ξ P Y ↔ Md_children_d I S P Y :=
    readₛ md_children_sat_l I _ _ _ _
  have cuts {P V L R} (pv : M.PairMember I P V S) (cut : Md_slice_d P V L R)
      (X : M.Domain) : Md_child_d I S P X ↔ X = L ∨ X = R := by
    constructor
    · rintro ⟨W,pw,t⟩
      have e := s.1.2 P W V pw pv
      subst W
      exact t.elim
        (fun a => .inl (h.1.eq_of_same_members X L fun x => (a x).trans (cut.1 x).symm))
        (fun b => .inr (h.1.eq_of_same_members X R fun x => (b x).trans (cut.2 x).symm))
    · exact fun w => w.elim (fun e => ⟨V,pv,.inl (e.symm ▸ cut.1)⟩)
        (fun e => ⟨V,pv,.inr (e.symm ▸ cut.2)⟩)

  have pair_exists P (pa : M.mem P A) : ∃ Y, ψ.denote ξ P Y := by
    obtain ⟨V,_,pv⟩ := s.2.2 P pa
    obtain ⟨L,R,cut⟩ := md_slice_exists_l K P V
    obtain ⟨Y,y⟩ := KP.exists_pair K L R
    exact ⟨Y,(pair P Y).mpr fun X => (y X).trans (cuts pv cut X).symm⟩
  have unique P (_ : M.mem P A) X Y (x : ψ.denote ξ P X) (y : ψ.denote ξ P Y) : X = Y :=
    h.1.eq_of_same_members X Y fun V => (((pair P X).mp x) V).trans ((((pair P Y).mp y) V).symm)
  obtain ⟨A',ap⟩ := ZF.exists_functionalImageOn h ψ ξ A pair_exists unique
  obtain ⟨H,hu⟩ := KP.exists_union K A'
  have AH X : M.mem X H ↔ ∃ P, M.mem P A ∧ Md_child_d I S P X := by
    constructor
    · rintro hx
      obtain ⟨Y,ya,xy⟩ := (hu X).mp hx
      obtain ⟨P,pa,py⟩ := (ap Y).mp ya
      exact ⟨P,pa,(((pair P Y).mp py) X).mp xy⟩
    · rintro ⟨P,pa,px⟩
      obtain ⟨Y,py⟩ := pair_exists P pa
      exact (hu X).mpr ⟨Y,(ap Y).mpr ⟨P,pa,py⟩,(((pair P Y).mp py) X).mpr px⟩
  have hf : Finite_d I ω H := by
    refine md_fin_union_l I h hω (ZF.finite_defined_image_l I h hω hA ψ ξ pair_exists unique ap) ?_ hu
    intro Y ya
    obtain ⟨P,pa,py⟩ := (ap Y).mp ya
    obtain ⟨V,_,pv⟩ := s.2.2 P pa
    obtain ⟨L,R,cut⟩ := md_slice_exists_l K P V
    exact md_fin_pair_l I h hω (fun X => (((pair P Y).mp py) X).trans (cuts pv cut X))
  have Hg : Md_joint_d I ω C H D := by
    intro k kw
    obtain ⟨d,dw,spl,_⟩ := md_width_threshold_l I h hω kw
    obtain ⟨b,bw,top⟩ := hG d dw
    refine ⟨b,bw,fun n nd bn X xh => ?_⟩
    obtain ⟨P,pa,V,pv,side⟩ := (AH X).mp xh
    obtain ⟨L,R,cut⟩ := md_slice_exists_l K P V
    have widths := md_adjust_width_l I h hC.graph ((sat P V).mp (sv P V pv)).2 cut nd kw
      (top n nd bn P pa) spl
    exact side.elim
      (fun a => (h.1.eq_of_same_members X L fun x => (a x).trans (cut.1 x).symm).symm ▸ widths.1)
      (fun b => (h.1.eq_of_same_members X R fun x => (b x).trans (cut.2 x).symm).symm ▸ widths.2)
  obtain ⟨E,a,ec,ed,_,ew⟩ := md_fixed_l I Z (U := U) hω hC hD hf Hg
  let χ : BinarySchema 2 := {code := closedₛ md_pick_m (.bound 1) (.bound 3) (.bound 2) .newest}
  let δ := (⟨fun _ => U,fun _ => U⟩ : Env M 1).push a
  have pick X Y : χ.denote δ X Y ↔ Md_pick_d X U a Y := readₛ md_pick_sat_l _ _ _ _ _
  have tot X (_ : M.mem X H) : ∃ Y, χ.denote δ X Y :=
    (md_pick_exists_l K X U a).imp fun Y hy => (pick X Y).mpr hy
  have un X (_ : M.mem X H) Y Q (y : χ.denote δ X Y) (q : χ.denote δ X Q) : Y = Q :=
    h.1.eq_of_same_members Y Q fun x => (((pick X Y).mp y) x).trans ((((pick X Q).mp q) x).symm)
  obtain ⟨B,b⟩ := ZF.exists_functionalImageOn h χ δ H tot un
  refine ⟨E,B,S,a,ec,ed,ZF.finite_defined_image_l I h hω hf χ δ tot un b,?_,s.1,s.2.1,
    fun P V pv => ((sat P V).mp (sv P V pv)).1,?_⟩
  · intro k kw
    obtain ⟨N,nw,hw⟩ := ew k kw
    refine ⟨N,nw,fun n ne nn Q qb => ?_⟩
    obtain ⟨X,xh,xq⟩ := (b Q).mp qb
    exact hw n ne nn X xh Q ((pick X Q).mp xq)
  · intro Q
    refine (b Q).trans ⟨?_,?_⟩
    · rintro ⟨X,xh,xq⟩
      obtain ⟨P,pa,px⟩ := (AH X).mp xh
      exact ⟨P,pa,X,px,(pick X Q).mp xq⟩
    · rintro ⟨P,pa,X,px,xq⟩
      exact ⟨X,(AH X).mpr ⟨P,pa,px⟩,(pick X Q).mpr xq⟩

end PseudocompactMAD
