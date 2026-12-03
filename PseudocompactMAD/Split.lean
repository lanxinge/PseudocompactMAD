import PseudocompactMAD.Width
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 可调层的均分与固定层的同步 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_slice_d / md_slice_m (P U A B) in M :=
  ⟪Md_cell_d(P, U, A) ∧ ∀ x, x ∈ B ↔ x ∈ P ∧ ¬ x ∈ U⟫

theorem md_slice_exists_l (K : M.Models KP) (P U : M.Domain) :
    ∃ A B, Md_slice_d (M := M) P U A B := by
  obtain ⟨A,a⟩ := KP.intersection_exists_d K P U
  obtain ⟨B,b⟩ := KP.difference_exists_d K U P
  exact ⟨A,B,a,b⟩

theorem md_width_cell_l {C P n k V X : M.Domain} (E : Extensional M)
    (f : M.IsSetFunction I C) (nv : M.PairMember I n V C) (c : Md_cell_d P V X) :
    Md_width_d I C P n k ↔ M.CardinalLessOrEqual I k X := by
  refine ⟨?_,fun h => ⟨V,X,nv,c,h⟩⟩
  rintro ⟨B,Y,nb,d,h⟩
  have e := f.2 n B V nb nv
  subst B
  exact (E.eq_of_same_members Y X fun x => (d x).trans (c x).symm) ▸ h

private set_predicate Md_double_ok_d / md_double_ok_m[𝒞] (X k) in M using I :=
  ⟪∃ A B, A ⊆ X ∧ B ⊆ X ∧ (∀ x ∈ A, ¬ x ∈ B) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(k, A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(k, B)⟫

private set_predicate Md_balance_d / md_balance_m[𝒞] (ω X A) in M using I :=
  ⟪A ⊆ X ∧ ∃ B, Md_slice_d(X, A, A, B) ∧ ∀ k ∈ ω, Md_double_ok_d(X, k) →
    Formula.satisfies_cardinalLessOrEqual_iff(k, A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(k, B)⟫

/-- 选择能同时容纳最大共同宽度的两侧。 -/
private theorem md_balance_exists_l (Z : M.Models ZF) {ω X : M.Domain}
    (hω : M.IsOmega ω) (hX : Finite_d I ω X) : ∃ A, Md_balance_d I ω X A := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  let φ : UnarySchema 1 := {code := closedₛ md_double_ok_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  obtain ⟨T,t⟩ := ZF.separation_exists_d Z φ η ω
  have ht k : M.mem k T ↔ M.mem k ω ∧ Md_double_ok_d I X k :=
    (t k).trans (and_congr_right fun _ => by
      simp only [φ,schema_read]
      exact md_double_ok_sat_l I Z.1 (η.push k) _ _)
  obtain ⟨b,bw,xb⟩ := hX
  obtain ⟨s,hs,sw⟩ := hω.1.2 b bw
  have ts : M.MemberSubset T s := by
    intro k kt
    obtain ⟨kw,A,_,ax,_,_,ka,_⟩ := (ht k).mp kt
    rcases o.wellOrder.linear.compare k kw b bw with e | kb | bk
    · exact (Z.1.eq_of_same_members k b e).symm ▸ hs.predecessor_mem
    · exact (hs k).mpr (.inl kb)
    · exact (md_nat_size_l I Z hω k kw b bk (md_le_trans_l I Z ka
        (md_le_trans_l I Z (ZF.exists_inclusionInjection Z I ax) xb))).elim
  have tf : Finite_d I ω T := ⟨s,sw,ZF.exists_inclusionInjection Z I ts⟩
  obtain ⟨z,hz,zw⟩ := hω.1.1
  have ez : M.MemberSubset z X := fun x hx => (hz x hx).elim
  have zt := (ht z).mpr ⟨zw,z,z,ez,ez,fun x hx => (hz x hx).elim,
    ZF.exists_inclusionInjection Z I (fun _ h => h),ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtain ⟨m,mt,top⟩ := ZF.finite_max_l I Z hω o tf (fun k kt => ((ht k).mp kt).1) ⟨z,zt⟩
  obtain ⟨_,A,B,ax,bx,dis,ma,mb⟩ := (ht m).mp mt
  obtain ⟨V,v⟩ := KP.difference_exists_d K A X
  refine ⟨A,ax,V,⟨fun x => ⟨fun h => ⟨ax x h,h⟩,And.right⟩,v⟩,?_⟩
  intro k kw ok
  have km : M.MemberSubset k m :=
    (top k ((ht k).mpr ⟨kw,ok⟩)).elim
      (fun h => (o.mem ((ht m).mp mt).1).transitive k h) (fun e => e ▸ fun _ h => h)
  have bv : M.MemberSubset B V := fun x hx => (v x).mpr ⟨bx x hx,fun h => dis x h hx⟩
  have le := ZF.exists_inclusionInjection Z I km
  exact ⟨md_le_trans_l I Z le ma,
    md_le_trans_l I Z le (md_le_trans_l I Z mb (ZF.exists_inclusionInjection Z I bv))⟩

private set_predicate Md_row_balance_d / md_row_balance_m[𝒞] (ω C P n A) in M using I :=
  ⟪∃ V X, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ Md_cell_d(P, V, X) ∧ Md_balance_d(ω, X, A)⟫

set_predicate Md_adjust_d / md_adjust_m[𝒞] (ω C P D U) in M using I :=
  ⟪∀ n ∈ D, ∃ V X A, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ Md_cell_d(P, V, X) ∧
    Md_cell_d(X, U, A) ∧ Md_balance_d(ω, X, A)⟫

/-- 在每个块内取均衡一侧，将这些实际子集并成一个可调分裂集。 -/
theorem md_adjust_exists_l (Z : M.Models ZFC) {ω C P D : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (hD : M.MemberSubset D ω) :
    ∃ U, M.MemberSubset U P ∧ Md_adjust_d I ω C P D U := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 3 := {
    code := closedₛ md_row_balance_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push P
  have sat n A : φ.denote η n A ↔ Md_row_balance_d I ω C P n A :=
    readₛ md_row_balance_sat_l I h.1 _ _ _ _ _ _
  obtain ⟨_,F,f,hf⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro n nd
    obtain ⟨V,nv⟩ := (hC.domain n).mp (hD n nd)
    obtain ⟨X,x⟩ := KP.intersection_exists_d K P V
    obtain ⟨A,a⟩ := md_balance_exists_l I h hω
      (ZF.finite_subset_l I h (hC.block n V nv).2.1 (fun y hy => ((x y).mp hy).2))
    exact ⟨A,(sat n A).mpr ⟨V,X,nv,x,a⟩⟩)
  obtain ⟨R,r⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  obtain ⟨U,u⟩ := KP.exists_union K R
  refine ⟨U,?_,?_⟩
  · intro x xu
    obtain ⟨A,ar,xa⟩ := (u x).mp xu
    obtain ⟨n,na⟩ := (r A).mp ar
    obtain ⟨V,X,nv,c,b⟩ := (sat n A).mp (hf n A na)
    exact ((c x).mp (b.1 x xa)).1
  intro n nd
  obtain ⟨A,_,na⟩ := f.2.2 n nd
  obtain ⟨V,X,nv,c,b⟩ := (sat n A).mp (hf n A na)
  refine ⟨V,X,A,nv,c,?_,b⟩
  intro x
  refine ⟨fun xa => ⟨b.1 x xa,(u x).mpr ⟨A,(r A).mpr ⟨n,na⟩,xa⟩⟩,?_⟩
  rintro ⟨xx,xu⟩
  obtain ⟨B,br,xb⟩ := (u x).mp xu
  obtain ⟨j,jb⟩ := (r B).mp br
  obtain ⟨W,Y,jw,c',b'⟩ := (sat j B).mp (hf j B jb)
  have eq : n = j := Classical.byContradiction fun ne =>
    hC.disjoint n j V W ne nv jw x ((c x).mp xx).2 ((c' x).mp (b'.1 x xb)).2
  subst j
  exact (f.1.2 n A B na jb).symm ▸ xb

/-- 可调分裂对所有达到共同阈值的块同时保留两侧的宽度。 -/
theorem md_adjust_width_l (h : M.Models ZF) {ω C P D U L R n k d : M.Domain}
    (hC : M.IsSetFunction I C) (u : Md_adjust_d I ω C P D U) (s : Md_slice_d P U L R)
    (nd : M.mem n D) (kw : M.mem k ω) (w : Md_width_d I C P n d)
    (split : ∀ X, M.CardinalLessOrEqual I d X → ∃ G H,
      M.MemberSubset G X ∧ M.MemberSubset H X ∧ M.IsDisjoint G H ∧
      M.CardinalLessOrEqual I k G ∧ M.CardinalLessOrEqual I k H) :
    Md_width_d I C L n k ∧ Md_width_d I C R n k := by
  obtain ⟨V,X,A,nv,c,a,bal⟩ := u n nd
  obtain ⟨B,ab,top⟩ := bal.2
  have dx := (md_width_cell_l I h.1 hC nv c).mp w
  obtain ⟨G,H,gx,hx,dis,kg,kh⟩ := split X dx
  have width := top k kw ⟨G,H,gx,hx,fun x xg xh => dis x ⟨xg,xh⟩,kg,kh⟩
  refine ⟨⟨V,A,nv,?_,width.1⟩,⟨V,B,nv,?_,width.2⟩⟩
  · intro x
    exact (a x).trans (and_congr (c x) Iff.rfl |>.trans
      ⟨fun ⟨⟨xp,xv⟩,xu⟩ => ⟨(s.1 x).mpr ⟨xp,xu⟩,xv⟩,
        fun ⟨xl,xv⟩ => ⟨⟨((s.1 x).mp xl).1,xv⟩,((s.1 x).mp xl).2⟩⟩)
  · intro x
    refine (ab.2 x).trans ⟨?_,?_⟩
    · rintro ⟨xx,na⟩
      obtain ⟨xp,xv⟩ := (c x).mp xx
      exact ⟨(s.2 x).mpr ⟨xp,fun xu => na ((a x).mpr ⟨xx,xu⟩)⟩,xv⟩
    · rintro ⟨xr,xv⟩
      obtain ⟨xp,nu⟩ := (s.2 x).mp xr
      exact ⟨(c x).mpr ⟨xp,xv⟩,fun xa => nu ((a x).mp xa).2⟩


/-- 共同尾段上的宽度界对整个有限层同时成立。 -/
set_predicate Md_joint_d / md_joint_m[𝒞] (ω C A D) in M using I :=
  ⟪∀ k ∈ ω, ∃ b ∈ ω, ∀ n ∈ D, b ∈ n → ∀ P ∈ A, Md_width_d(C, P, n, k)⟫

private set_predicate Md_major_d / md_major_m[𝒞] (C P U n) in M using I :=
  ⟪∃ V X L R, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ Md_cell_d(P, V, X) ∧
    Md_slice_d(X, U, L, R) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R, L)⟫

private set_predicate Md_profile_d / md_profile_m[𝒞] (C A U n a) in M using I :=
  ⟪∀ P, P ∈ a ↔ P ∈ A ∧ Md_major_d(C, P, U, n)⟫

set_predicate Md_pick_d / md_pick_m (P U a Q) in M :=
  ⟪∀ x, x ∈ Q ↔ x ∈ P ∧ ((P ∈ a ∧ x ∈ U) ∨ (¬ P ∈ a ∧ ¬ x ∈ U))⟫

theorem md_pick_exists_l (K : M.Models KP) (P U a : M.Domain) :
    ∃ Q, Md_pick_d (M := M) P U a Q := by
  classical
  obtain ⟨L,R,s⟩ := md_slice_exists_l K P U
  by_cases ha : M.mem P a
  · exact ⟨L,fun x => (s.1 x).trans (and_congr_right fun _ =>
      ⟨fun xu => .inl ⟨ha,xu⟩,fun h => h.elim And.right (fun h => (h.1 ha).elim)⟩)⟩
  · exact ⟨R,fun x => (s.2 x).trans (and_congr_right fun _ =>
      ⟨fun xu => .inr ⟨ha,xu⟩,fun h => h.elim (fun h => (ha h.1).elim) And.right⟩)⟩

/-- 固定层在共同无限子域上稳定整层的多数侧向量。 -/
theorem md_fixed_l (Z : M.Models ZFC) {ω C A D U : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (hD : Md_cof_d ω D)
    (hA : Finite_d I ω A) (hG : Md_joint_d I ω C A D) :
    ∃ E a, Md_cof_d ω E ∧ M.MemberSubset E D ∧ M.MemberSubset a A ∧
      ∀ k, M.mem k ω → ∃ b, M.mem b ω ∧ ∀ n, M.mem n E → M.mem b n →
        ∀ P, M.mem P A → ∀ Q, Md_pick_d P U a Q → Md_width_d I C Q n k := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨W,w⟩ := ZF.exists_powerSet h A
  have wf := ZF.finite_power_l h I hω hA w
  let φ : BinarySchema 3 := {
    code := closedₛ md_profile_m 𝒞 (.bound 4) (.bound 2) (.bound 3) (.bound 1) .newest }
  let η := ((⟨fun _ => C,fun _ => C⟩ : Env M 1).push U).push A
  have sat n a : φ.denote η n a ↔ Md_profile_d I C A U n a :=
    readₛ md_profile_sat_l I h.1 _ _ _ _ _ _
  obtain ⟨F,f,ff⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := D) (target := W) (by
    intro n _
    let ψ : UnarySchema 3 := {
      code := closedₛ md_major_m 𝒞 (.bound 3) .newest (.bound 2) (.bound 1) }
    let ξ := ((⟨fun _ => C,fun _ => C⟩ : Env M 1).push U).push n
    obtain ⟨a,e⟩ := ZF.separation_exists_d h ψ ξ A
    exact ⟨a,(sat n a).mpr fun P => (e P).trans (and_congr_right fun _ => by
      simp only [ψ,schema_read]
      exact md_major_sat_l I h.1 (ξ.push P) _ _ _ _)⟩)
    (fun n _ a b ha hb => h.1.eq_of_same_members a b fun P =>
      ((sat n a).mp ha P).trans (((sat n b).mp hb P).symm))
    (fun n a _ ha => (w a).mpr fun P pa => (((sat n a).mp ha P).mp pa).1)
  obtain ⟨a,E,aw,ec,ed,fa⟩ := md_finite_fiber_l I Z hω hD wf f
  refine ⟨E,a,ec,ed,(w a).mp aw,?_⟩
  intro k kw
  obtain ⟨d,dw,_,wide⟩ := md_width_threshold_l I h hω kw
  obtain ⟨b,bw,hb⟩ := hG d dw
  refine ⟨b,bw,fun n ne bn P pa Q q => ?_⟩
  have prof := (sat n a).mp ((ff n a).mp (fa n ne)).2
  have dx := hb n (ed n ne) bn P pa
  have count {V X A : M.Domain} (nv : M.PairMember I n V C)
      (c : Md_cell_d P V X) (sub : M.MemberSubset A X) : M.CardinalLessOrEqual I A ω :=
    ZF.exists_inclusionInjection h I (fun x hx => (hC.block n V nv).1 x ((c x).mp (sub x hx)).2)

  classical
  by_cases ap : M.mem P a
  · obtain ⟨V,X,L,R,nv,c,s,rl⟩ := ((prof P).mp ap).2
    have u : M.IsUnionOfTwo X R L := fun x => ⟨fun xx =>
      (Classical.em (M.mem x U)).elim
        (fun xu => .inr ((s.1 x).mpr ⟨xx,xu⟩)) (fun xu => .inl ((s.2 x).mpr ⟨xx,xu⟩)),
      fun w => w.elim (fun r => ((s.2 x).mp r).1) (fun l => ((s.1 x).mp l).1)⟩
    refine ⟨V,L,nv,?_,wide X R L u ((md_width_cell_l I h.1 hC.graph nv c).mp dx) rl
      (count nv c (fun x hx => ((s.1 x).mp hx).1))⟩
    intro x
    exact (s.1 x).trans ⟨fun ⟨xx,xu⟩ => ⟨(q x).mpr ⟨((c x).mp xx).1,.inl ⟨ap,xu⟩⟩,((c x).mp xx).2⟩,
      fun ⟨xq,xv⟩ => ⟨(c x).mpr ⟨((q x).mp xq).1,xv⟩,
        ((q x).mp xq).2.elim And.right (fun h => (h.1 ap).elim)⟩⟩
  · obtain ⟨V,nv⟩ := (hC.domain n).mp (hD.1 n (ed n ne))
    obtain ⟨X,c⟩ := KP.intersection_exists_d K P V
    obtain ⟨L,R,s⟩ := md_slice_exists_l K X U
    have lw := count nv c (fun x hx => ((s.1 x).mp hx).1)
    have rw := count nv c (fun x hx => ((s.2 x).mp hx).1)
    have lr := (ZF.bounded_compare_l I h (hω.isOrdinal K) lw rw).resolve_right (fun rl => ap ((prof P).mpr
      ⟨pa,V,X,L,R,nv,c,s,rl⟩))
    have u : M.IsUnionOfTwo X L R := fun x => ⟨fun xx =>
      (Classical.em (M.mem x U)).elim
        (fun xu => .inl ((s.1 x).mpr ⟨xx,xu⟩)) (fun xu => .inr ((s.2 x).mpr ⟨xx,xu⟩)),
      fun w => w.elim (fun l => ((s.1 x).mp l).1) (fun r => ((s.2 x).mp r).1)⟩
    refine ⟨V,R,nv,?_,wide X L R u ((md_width_cell_l I h.1 hC.graph nv c).mp dx) lr rw⟩
    intro x
    exact (s.2 x).trans ⟨fun ⟨xx,xu⟩ => ⟨(q x).mpr ⟨((c x).mp xx).1,.inr ⟨ap,xu⟩⟩,((c x).mp xx).2⟩,
      fun ⟨xq,xv⟩ => ⟨(c x).mpr ⟨((q x).mp xq).1,xv⟩,
        ((q x).mp xq).2.elim (fun h => (ap h.1).elim) And.right⟩⟩

end PseudocompactMAD
