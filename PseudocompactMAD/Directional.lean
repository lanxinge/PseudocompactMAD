import PseudocompactMAD.FatEscape
import PseudocompactMAD.ThinPacking

/-! # 引理 2.3：由三角有限行理想导出定向稀化 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 三角域上每一行的大小受同一个自然数约束。 -/
set_predicate Md_ed_fin_d / md_ed_fin_m[𝒞] (ω Δ A) in M using I :=
  ⟪A ⊆ Δ ∧ ∃ k ∈ ω, ∀ j ∈ ω,
    ¬ ∃ W, W ⊆ A ∧ (∀ p ∈ W, ∃ i, OrderedPairConvention.Interpretation.satisfies_code_iff(p,j,i)) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(k,W)⟫

set_predicate Md_ed_cover_d / md_ed_cover_m[𝒞] (ω Δ H) in M using I :=
  ⟪(∀ A ∈ H, Md_ed_fin_d(ω,Δ,A)) ∧ ∀ L, L ⊆ Δ → ¬ Finite_d(ω,L) →
    ∃ A ∈ H, ¬ ∃ J, Md_cell_d(L,A,J) ∧ Finite_d(ω,J)⟫

/-- 覆盖数的定义以三角域上的所有无限子集作为测试集。 -/
def Md_ed_cov_d (ω Δ δ : M.Domain) : Prop :=
  M.IsCardinal I δ ∧
  (∃ H, Md_ed_cover_d I ω Δ H ∧ M.Equinumerous I H δ) ∧
  ∀ H, Md_ed_cover_d I ω Δ H → M.CardinalLessOrEqual I δ H

theorem md_triangle_l (h : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ Δ, ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p := by
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 1 := {code := closedₛ md_tri_entry_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat p : φ.denote η p ↔ Md_tri_entry_d I ω p := readₛ md_tri_entry_sat_l I ..
  obtain ⟨Δ,d⟩ := ZF.separation_exists_d h φ η P
  refine ⟨Δ,fun p => (d p).trans ⟨fun a => (sat p).mp a.2,fun hp => ⟨?_,(sat p).mpr hp⟩⟩⟩
  obtain ⟨j,jw,s,sj,i,is,pji⟩ := hp
  obtain ⟨t,tj,tw⟩ := hω.1.2 j jw
  have sw : M.mem s ω := Structure.SuccessorOf.eq h.1 tj sj ▸ tw
  exact (pp p).mpr ⟨j,jw,i,(hω.isOrdinal (ZF.modelsKP h)).transitive s sw i is,pji⟩

private set_predicate Md_pack_hit_d / md_pack_hit_m[𝒞] (G p x) in M using I :=
  ⟪∃ W, Formula.satisfies_orderedPairMem_iff(p, W, G) ∧ x ∈ W⟫

private set_predicate Md_pack_bad_d / md_pack_bad_m[𝒞] (G A p) in M using I :=
  ⟪∃ x ∈ A, Md_pack_hit_d(G, p, x)⟫

private set_predicate Md_pack_pullback_d / md_pack_pullback_m[𝒞] (G Δ A V) in M using I :=
  ⟪∀ p, p ∈ V ↔ p ∈ Δ ∧ ∃ x ∈ A, Md_pack_hit_d(G, p, x)⟫

private set_predicate Md_pack_union_d / md_pack_union_m[𝒞] (G L x) in M using I :=
  ⟪∃ p ∈ L, Md_pack_hit_d(G, p, x)⟫

private theorem md_pullback_thin_l (Z : M.Models ZFC) {ω C Q Δ G A V : M.Domain}
    (p : Md_packing_d I ω C Q Δ G) (t : Md_thin_d I ω C A)
    (v : Md_pack_pullback_d I G Δ A V) : Md_ed_fin_d I ω Δ V := by
  let h := ZFC.models_zf_l Z
  obtain ⟨k,kw,thin⟩ := t
  refine ⟨fun a av => ((v a).mp av).1,k,kw,fun j jw ⟨W,wv,row,kw₀⟩ => ?_⟩
  obtain ⟨n,B,nw,nb,block⟩ := p.width j jw
  obtain ⟨X,x⟩ := KP.intersection_exists_d (ZF.modelsKP h) A B
  let φ : BinarySchema 1 := {code := closedₛ md_pack_hit_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have sat a x : φ.denote η a x ↔ Md_pack_hit_d I G a x := readₛ md_pack_hit_sat_l I ..
  obtain ⟨F,f,ff⟩ := ZFC.uniformize_formula_l I Z φ η (X := W) (Y := X) (by
    intro a aw
    obtain ⟨_,z,za,U,aU,zu⟩ := (v a).mp (wv a aw)
    obtain ⟨i,c⟩ := row a aw
    exact ⟨z,(x z).mpr ⟨za,(block a i U c aU).1 z zu⟩,(sat a z).mpr ⟨U,aU,zu⟩⟩)
  have inj : M.IsSetInjective I F := by
    intro a b z az bz
    obtain ⟨i,aij⟩ := row a (f.input_mem_of_pairMember az)
    obtain ⟨i',bij⟩ := row b (f.input_mem_of_pairMember bz)
    obtain ⟨U,aU,zu⟩ := (sat a z).mp (ff a z az)
    obtain ⟨U',bU,zu'⟩ := (sat b z).mp (ff b z bz)
    exact p.disjoint j i i' a b U U' aij bij aU bU z zu zu'
  exact thin n nw ⟨B,X,nb,x,md_le_trans_l I h kw₀ ⟨F,f,inj⟩⟩

/-- 三角指标的一个无限子集必命中任意给定行之上的行。 -/
theorem md_tri_unbounded_l (h : M.Models ZF) {ω Δ L k : M.Domain}
    (hω : M.IsOmega ω) (kw : M.mem k ω) (lΔ : M.MemberSubset L Δ)
    (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) (lf : ¬ Finite_d I ω L) :
    ∃ p j i, M.mem p L ∧ M.mem j ω ∧ M.mem k j ∧ I.Codes p j i := by
  let o := hω.isOrdinal (ZF.modelsKP h)
  obtain ⟨s,ks,sw⟩ := hω.1.2 k kw
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct h I s s
  have fin : Finite_d I ω s := ⟨s,sw,ZF.exists_inclusionInjection h I (fun _ => id)⟩
  apply Classical.byContradiction
  intro no
  refine lf (ZF.finite_subset_l I h (ZF.finite_product_l I h hω fin fin pp) (fun p pl => ?_))
  obtain ⟨j,jw,t,tj,i,it,pji⟩ := (tri p).mp (lΔ p pl)
  have js : M.mem j s := by
    rcases o.wellOrder.linear.compare j jw k kw with eq | lt | gt
    · exact (ks j).mpr (.inr eq)
    · exact (ks j).mpr (.inl lt)
    · exact (no ⟨p,j,i,pl,jw,gt,pji⟩).elim
  exact (pp p).mpr ⟨j,js,i,((tj i).mp it).elim (fun ij => (o.mem sw).transitive j js i ij)
    (fun eq => (h.1.eq_of_same_members i j eq).symm ▸ js),pji⟩

/-- 将薄集拉回三角域，避开拉回族之后取对应子块的并。 -/
theorem md_thin_extract_l (Z : M.Models ZFC) {ω C Q H Δ δ : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C)
    (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) (cov : Md_ed_cov_d I ω Δ δ)
    (q : Md_fat_d I ω C Q) (small : M.CardinalLess I H δ)
    (thin : ∀ A, M.mem A H → Md_thin_d I ω C A) :
    ∃ R, M.MemberSubset R Q ∧ Md_fat_d I ω C R ∧ Md_orth_family_d ω H R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨G,p⟩ := md_packing_l I Z hω c q tri
  let φ : BinarySchema 2 := {
    code := closedₛ md_pack_pullback_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push Δ
  have sat A V : φ.denote η A V ↔ Md_pack_pullback_d I G Δ A V :=
    readₛ md_pack_pullback_sat_l I ..
  obtain ⟨_,F,f,ff⟩ := ZFC.collect_choice_l I Z φ η H (by
    intro A _
    let ξ := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push A
    let σ : UnarySchema 2 := {
      code := closedₛ md_pack_bad_m 𝒞 (.bound 2) (.bound 1) .newest }
    obtain ⟨V,v⟩ := ZF.separation_exists_d h σ ξ Δ
    have bad t : σ.denote ξ t ↔ ∃ x, M.mem x A ∧ Md_pack_hit_d I G t x :=
      readₛ md_pack_bad_sat_l I ..
    exact ⟨V,(sat A V).mpr fun t => (v t).trans (and_congr_right fun _ => bad t)⟩)
  have pull A V (av : M.PairMember I A V F) := (sat A V).mp (ff A V av)
  obtain ⟨D,d,dh⟩ := md_range_card_l I Z f.1 f.2.1
  have ed V (vd : M.mem V D) : Md_ed_fin_d I ω Δ V := by
    obtain ⟨A,av⟩ := (d V).mp vd
    exact md_pullback_thin_l I Z p (thin A (f.input_mem_of_pairMember av)) (pull A V av)
  obtain ⟨L,ld,lf,avoid⟩ : ∃ L, M.MemberSubset L Δ ∧ ¬ Finite_d I ω L ∧
      ∀ V, M.mem V D → ∃ J, Md_cell_d L V J ∧ Finite_d I ω J := by
    apply Classical.byContradiction
    intro no
    have cover : Md_ed_cover_d I ω Δ D := ⟨ed,fun L ld lf => Classical.byContradiction fun nc =>
      no ⟨L,ld,lf,fun V vd => Classical.byContradiction (fun h => nc ⟨V,vd,h⟩)⟩⟩
    exact small.2 (ZF.equinumerous_of_cardinalLessOrEqual h I small.1
      (md_le_trans_l I h (cov.2.2 D cover) dh))
  let ψ : UnarySchema 2 := {code := closedₛ md_pack_union_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push L
  have mems x : ψ.denote ξ x ↔ Md_pack_union_d I G L x := readₛ md_pack_union_sat_l I ..
  obtain ⟨R,r⟩ := ZF.separation_exists_d h ψ ξ Q
  have ru x := (r x).trans (and_congr_right fun _ => mems x)
  have rq : M.MemberSubset R Q := fun x xr => ((ru x).mp xr).1
  refine ⟨R,rq,⟨md_support_sub_l I q.1 rq,?_⟩,?_⟩
  · intro k kw
    obtain ⟨a,j,i,al,jw,kj,aji⟩ := md_tri_unbounded_l I h hω kw ld tri lf
    obtain ⟨W,aW⟩ := (p.domain a).mp (ld a al)
    obtain ⟨n,B,nw,nb,blocks⟩ := p.width j jw
    obtain ⟨s,js,_⟩ := hω.1.2 j jw
    obtain ⟨wb,wide⟩ := blocks a i W aji aW
    exact ⟨n,nw,md_width_in_l I h nb
      (fun x xw => (ru x).mpr ⟨(p.cell a W aW).2 x xw,a,al,W,aW,xw⟩) wb
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xk => (js x).mpr (.inl
        ((hω.isOrdinal K).mem jw |>.transitive k kj x xk)))) (wide s js))⟩
  · intro A ah
    obtain ⟨V,_,av⟩ := f.2.2 A ah
    obtain ⟨J,j,jf⟩ := avoid V ((d V).mpr ⟨A,av⟩)
    have jΔ : M.MemberSubset J Δ := fun a aj => ld a ((j a).mp aj).1
    obtain ⟨K₀,kg⟩ := ZF.exists_restriction h I G J
    have kf := kg.isSetFunction p.graph
    have kd := kg.isDomainOf p.domain jΔ
    obtain ⟨W,w⟩ := ZF.exists_range_of_setFunction h I kf kd
    have kw : M.IsSetFunctionFromTo I K₀ J W := ⟨kf,kd,fun a aj =>
      ((kd a).mp aj).imp fun B ab => ⟨(w B).mpr ⟨a,ab⟩,ab⟩⟩
    have wf := ZF.finite_image_l I h hω jf kw (fun B bw =>
      ((w B).mp bw).imp fun a ab => ⟨kw.input_mem_of_pairMember ab,ab⟩)
    obtain ⟨b,bw,bound⟩ := md_finite_meet_bound_l I Z hω wf (X := ω) (by
      intro B bw
      obtain ⟨a,ab⟩ := (w B).mp bw
      obtain ⟨fin,bq⟩ := p.cell a B ((kg.2 a B).mp ab).2
      obtain ⟨k,kw,bb⟩ := (md_bdd_finite_l I h hω (fun x xb => md_support_nat_l I c q.1 x (bq x xb))).mpr fin
      exact ⟨k,kw,fun x _ xb => bb x xb⟩)
    refine ⟨b,bw,fun x xr xa => ?_⟩
    obtain ⟨xq,a,al,B,ab,xb⟩ := (ru x).mp xr
    have aj := (j a).mpr ⟨al,((pull A V av) a).mpr ⟨ld a al,x,xa,B,ab,xb⟩⟩
    exact bound B ((w B).mpr ⟨a,(kg.2 a B).mpr ⟨aj,ab⟩⟩) x (md_support_nat_l I c q.1 x xq) xb

theorem md_directional_ed_l (Z : M.Models ZFC) {ω κ C Δ δ : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C)
    (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) (cov : Md_ed_cov_d I ω Δ δ)
    (le : M.CardinalLessOrEqual I κ δ) : Md_directional_d I ω κ C := by
  let h := ZFC.models_zf_l Z
  intro Q D fat small thin
  refine md_thin_extract_l I Z hω c tri cov fat ⟨md_le_trans_l I h small.1 le,fun eq => ?_⟩ thin
  exact small.2 (ZF.equinumerous_of_cardinalLessOrEqual h I small.1
    (md_le_trans_l I h le ((eq.symm h I).imp fun _ f => f.1)))

end PseudocompactMAD
