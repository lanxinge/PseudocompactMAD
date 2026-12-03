import PseudocompactMAD.DeltaNumber
import PseudocompactMAD.CoverDiagonal
import PseudocompactMAD.CofinalityWitness
import PseudocompactMAD.InitialBlocks

/-! # 引理 3.3 的三角覆盖数部分 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_ed_fin_union_l (h : M.Models ZF) {ω Δ X Y U : M.Domain}
    (hω : M.IsOmega ω) (dω : M.CardinalLessOrEqual I Δ ω)
    (a : Md_ed_fin_d I ω Δ X) (b : Md_ed_fin_d I ω Δ Y) (u : M.IsUnionOfTwo U X Y) :
    Md_ed_fin_d I ω Δ U := by
  let K := ZF.modelsKP h
  obtain ⟨xd,k,kw,kx⟩ := a
  obtain ⟨yd,l,lw,ly⟩ := b
  obtain ⟨m,mw,km,lm,_⟩ := md_omega_max_l K hω kw lw
  obtain ⟨s,sw,_,large⟩ := md_width_threshold_l I h hω mw
  refine ⟨fun x xu => ((u x).mp xu).elim (xd x) (yd x),s,sw,fun j jw ⟨W,wu,row,sW⟩ => ?_⟩
  obtain ⟨A,B,v⟩ := md_slice_exists_l K W X
  have aw : M.MemberSubset A W := fun x xa => ((v.1 x).mp xa).1
  have bw : M.MemberSubset B W := fun x xb => ((v.2 x).mp xb).1
  have ax : M.MemberSubset A X := fun x xa => ((v.1 x).mp xa).2
  have by' : M.MemberSubset B Y := fun x xb => ((u x).mp (wu x (bw x xb))).resolve_left ((v.2 x).mp xb).2
  have aω := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xa => xd x (ax x xa))) dω
  have bω := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xb => yd x (by' x xb))) dω
  rcases ZF.bounded_compare_l I h (hω.isOrdinal K) aω bω with ab | ba
  · exact ly j jw ⟨B,by',fun x xb => row x (bw x xb),
      md_le_trans_l I h (ZF.exists_inclusionInjection h I lm) (large W A B (md_slice_union_l v) sW ab bω)⟩
  · have swap : M.IsUnionOfTwo W B A := fun x => ((md_slice_union_l v) x).trans or_comm
    exact kx j jw ⟨A,ax,fun x xa => row x (aw x xa),
      md_le_trans_l I h (ZF.exists_inclusionInjection h I km) (large W B A swap sW ba aω)⟩

private theorem md_ed_fin_of_finite_l (h : M.Models ZF) {ω Δ A : M.Domain}
    (hω : M.IsOmega ω) (ad : M.MemberSubset A Δ) (f : Finite_d I ω A) : Md_ed_fin_d I ω Δ A := by
  obtain ⟨k,kw,ak⟩ := f
  obtain ⟨s,ks,sw⟩ := hω.1.2 k kw
  exact ⟨ad,s,sw,fun _ _ ⟨W,wa,_,sW⟩ => md_nat_size_l I h hω s sw k ks.predecessor_mem
    (md_le_trans_l I h sW (md_le_trans_l I h (ZF.exists_inclusionInjection h I wa) ak))⟩

private set_predicate Md_ed_join_d / md_ed_join_m[𝒞] (ω Δ H) in M using I :=
  ⟪(∀ A ∈ H, Md_ed_fin_d(ω,Δ,A)) → ∃ U, Md_ed_fin_d(ω,Δ,U) ∧
    ∀ x, x ∈ U ↔ ∃ A ∈ H, x ∈ A⟫

/-- 有限族的并仍有统一的行宽上界，因此其补集是见证不覆盖的实际无限集。 -/
private theorem md_ed_cover_nonfinite_l (h : M.Models ZF) {ω Δ H : M.Domain}
    (hω : M.IsOmega ω) (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p)
    (dω : M.CardinalLessOrEqual I Δ ω) (cov : Md_ed_cover_d I ω Δ H) : ¬ Finite_d I ω H := by
  let K := ZF.modelsKP h
  have wide : ¬ Md_ed_fin_d I ω Δ Δ := by
    rintro ⟨_,k,kw,cut⟩
    obtain ⟨s,ks,sw⟩ := hω.1.2 k kw
    obtain ⟨A,a⟩ := ZF.exists_cartesianRow h I k s
    have ad : M.MemberSubset A Δ := fun p pa => ((a p).mp pa).elim fun i ⟨is,c⟩ =>
      (tri p).mpr ⟨k,kw,s,ks,i,is,c⟩
    have ka := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xk => (ks x).mpr (.inl xk)))
      ((ZF.equinumerous_cartesianRow h I a).imp fun _ f => f.1)
    exact cut k kw ⟨A,ad,fun p pa => ((a p).mp pa).imp fun i q => q.2,ka⟩
  let φ : UnarySchema 2 := {code := closedₛ md_ed_join_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push Δ
  have sat H : φ.denote η H ↔ Md_ed_join_d I ω Δ H := readₛ md_ed_join_sat_l I h.1 ..
  intro fin
  have join := (sat H).mp (ZF.finite_ind_l I h hω φ η (by
    intro E ee
    obtain ⟨U,u⟩ := KP.exists_empty K
    exact (sat E).mpr (fun _ => ⟨U,md_ed_fin_of_finite_l I h hω (fun p pu => (u p pu).elim)
      (ZF.finite_empty_l I h hω u),fun p => ⟨fun pu => (u p pu).elim,fun ⟨A,ae,_⟩ => (ee A ae).elim⟩⟩)) (by
    intro A x B _ ih ins
    apply (sat B).mpr
    intro all
    obtain ⟨U,u,uu⟩ := (sat A).mp ih (fun y ya => all y ((ins y).mpr (.inl ya)))
    obtain ⟨V,v⟩ := KP.exists_unionOfTwo K U x
    refine ⟨V,md_ed_fin_union_l I h hω dω u (all x ((ins x).mpr (.inr rfl))) v,fun p => ?_⟩
    exact (v p).trans ⟨fun hx => hx.elim
      (fun hu => ((uu p).mp hu).imp fun y a => ⟨(ins y).mpr (.inl a.1),a.2⟩)
      (fun px => ⟨x,(ins x).mpr (.inr rfl),px⟩),fun ⟨y,yb,py⟩ =>
        ((ins y).mp yb).elim (fun ya => .inl ((uu p).mpr ⟨y,ya,py⟩)) (fun e => .inr (e ▸ py))⟩) H fin)
  obtain ⟨U,u,hu⟩ := join cov.1
  obtain ⟨L,l⟩ := KP.difference_exists_d K U Δ
  have ld : M.MemberSubset L Δ := fun x xl => ((l x).mp xl).1
  have lf : ¬ Finite_d I ω L := fun f => wide (md_ed_fin_union_l I h hω dω u
    (md_ed_fin_of_finite_l I h hω ld f) (fun x => ⟨fun xd => (Classical.em (M.mem x U)).elim .inl
      (fun xu => .inr ((l x).mpr ⟨xd,xu⟩)),fun a => a.elim (u.1 x) (ld x)⟩))
  obtain ⟨A,ah,hit⟩ := cov.2 L ld lf
  obtain ⟨J,j⟩ := KP.intersection_exists_d K L A
  exact hit ⟨J,j,ZF.finite_empty_l I h hω (fun x xj =>
    ((l x).mp ((j x).mp xj).1).2 ((hu x).mpr ⟨A,ah,((j x).mp xj).2⟩))⟩

private set_predicate Md_ed_miss_d / md_ed_miss_m[𝒞] (ω Δ F g i X) in M using I :=
  ⟪X ⊆ Δ ∧ ¬ Finite_d(ω,X) ∧
    ∃ a, Formula.satisfies_orderedPairMem_iff(i,a,g) ∧
      ∀ j ∈ a, ∀ e, Formula.satisfies_orderedPairMem_iff(j,e,F) →
        ∃ J, Md_cell_d(X,e,J) ∧ Finite_d(ω,J)⟫

private theorem md_delta_no_omega_l (Z : M.Models ZFC) {ω Δ δ H f : M.Domain}
    (hω : M.IsOmega ω) (cov : Md_ed_cov_d I ω Δ δ)
    (rank : M.IsSetBijectionFromTo I f Δ ω) (hc : Md_ed_cover_d I ω Δ H)
    (eq : M.Equinumerous I H δ) (small : Md_lt_b_d I ω H) :
    ¬ M.HasCofinalOrdinalSequence I ω δ := by
  let h := ZFC.models_zf_l Z
  intro seq
  obtain ⟨g,co⟩ := seq
  have gf := co.isSetFunctionFromTo
  obtain ⟨F,ff⟩ := eq.symm h I
  let φ : BinarySchema 4 := {
    code := closedₛ md_ed_miss_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push Δ |>.push F |>.push g
  have sat i X : φ.denote η i X ↔ Md_ed_miss_d I ω Δ F g i X := readₛ md_ed_miss_sat_l I h.1 ..
  obtain ⟨_,R,r,rr⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro i iw
    obtain ⟨a,ad,ia⟩ := gf.2.2 i iw
    obtain ⟨G,gg⟩ := ZF.exists_restriction h I F a
    have sub := cov.1.1.transitive a ad
    have g' := gg.isSetFunctionFromTo ff.1.1 sub
    obtain ⟨A,Aa,as'⟩ := md_range_card_l I Z g'.1 g'.2.1
    have lt := md_small_by_l I h cov.1 ad as'
    have ac : ¬ Md_ed_cover_d I ω Δ A := fun c => lt.2
      (ZF.equinumerous_of_cardinalLessOrEqual h I lt.1 (cov.2.2 A c))
    obtain ⟨X,xd,xf,miss⟩ : ∃ X, M.MemberSubset X Δ ∧ ¬ Finite_d I ω X ∧
        ∀ e, M.mem e A → ∃ J, Md_cell_d X e J ∧ Finite_d I ω J := by
      apply Classical.byContradiction
      intro no
      refine ac ⟨fun e ea => ((Aa e).mp ea).elim fun j je => hc.1 e (g'.output_mem_of_pairMember je),
        fun X xd xf => Classical.byContradiction fun nx =>
          no ⟨X,xd,xf,fun e ea => Classical.byContradiction fun n => nx ⟨e,ea,n⟩⟩⟩
    exact ⟨X,(sat i X).mpr ⟨xd,xf,a,ia,fun j ja e je => miss e ((Aa e).mpr ⟨j,(gg.2 j e).mpr ⟨ja,je⟩⟩)⟩⟩)
  have row {i X} (ix : M.PairMember I i X R) := (sat i X).mp (rr i X ix)
  have late e (eh : M.mem e H) : ∃ k, M.mem k ω ∧ ∀ n X, M.mem k n → M.PairMember I n X R →
      ∃ J, Md_cell_d X e J ∧ Finite_d I ω J := by
    obtain ⟨j,jδ,je⟩ := ff.2 e eh
    obtain ⟨A,a,join⟩ := co.isLimit.2.2
    obtain ⟨b,ba,jb⟩ := (join j).mp jδ
    obtain ⟨k,kb⟩ := (a b).mp ba
    have kw := gf.input_mem_of_pairMember kb
    refine ⟨k,kw,fun n X kn nx => ?_⟩
    obtain ⟨_,_,c,nc,miss⟩ := row nx
    have nw := gf.input_mem_of_pairMember nc
    have bc := co.isIncreasing.2 k kw n nw kn b c kb nc
    exact miss j ((cov.1.1.mem (gf.output_mem_of_pairMember nc)).transitive b bc j jb) e je
  obtain ⟨L,ld,lf,miss⟩ := md_cover_rank_diag_l I Z hω rank small
    (fun e eh => (hc.1 e eh).1) r.2.1 (fun i X ix => ⟨(row ix).1,(row ix).2.1⟩) late
  obtain ⟨e,eh,hit⟩ := hc.2 L ld lf
  exact hit (miss e eh)

/-- δ 小于 b 时，既不是可数基数，也没有可数共尾度。 -/
theorem md_delta_cofinality_l (Z : M.Models ZFC) {ω b δ : M.Domain}
    (hω : M.IsOmega ω) (bn : Md_bnumber_d I ω b)
    (dn : Md_delta_number_d I ω δ) (db : M.mem δ b) :
    ∃ χ, M.IsCofinality I χ δ ∧ M.mem ω χ ∧ M.IsUncountableCardinal I ω δ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨Δ,tri,cov⟩ := dn
  obtain ⟨f,rank⟩ := md_triangle_count_l I h hω tri
  obtain ⟨H,hc,eq⟩ := cov.2.1
  have hs : M.CardinalLessOrEqual I H δ := eq.imp fun _ j => j.1
  have sub : M.MemberSubset ω δ := by
    rcases (hω.isOrdinal K).trichotomy h.1 cov.1.1 (KP.difference_exists_d K) (KP.intersection_exists_d K ω δ) with e | lt | gt
    · exact fun x => (e x).mp
    · exact cov.1.1.transitive ω lt
    · exact (md_ed_cover_nonfinite_l I h hω tri ⟨f,rank.1⟩ hc ⟨δ,gt,hs⟩).elim
  exact md_uncountable_cf_l I Z hω cov.1 sub (md_delta_no_omega_l I Z hω cov rank hc eq
    (md_lt_b_of_card_l I h bn (md_small_by_l I h bn.1 db hs)))

end PseudocompactMAD
