import PseudocompactMAD.OpenCluster
import PseudocompactMAD.CutOrder

/-! # 开集列具有聚点蕴含连续实值函数有界 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_top_cont_d / md_top_cont_m[𝒞] (X τ R σ f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,X,R) ∧
    ∀ U ∈ σ, ∃ V ∈ τ, ∀ x, x ∈ V ↔ ∃ y ∈ U, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

/-- 实数切割按包含排序，有界指同时有实际的实数下界和上界。 -/
set_predicate Md_pseudocompact_d / md_pseudocompact_m[𝒞] (X τ R σ) in M using I :=
  ⟪∀ f, Md_top_cont_d(X,τ,R,σ,f) →
    ∃ l u, l ∈ R ∧ u ∈ R ∧ ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,f) → l ⊆ y ∧ y ⊆ u⟫

private theorem md_top_union_two_l (K : M.Models KP) {P τ U V : M.Domain}
    (top : Top_d P τ) (ut : M.mem U τ) (vt : M.mem V τ) :
    ∃ W, M.mem W τ ∧ M.IsUnionOfTwo W U V := by
  obtain ⟨A,a⟩ := KP.exists_pair K U V
  obtain ⟨W,w,wt⟩ := top.2.2.2.2 A (fun s sa =>
    ((a s).mp sa).elim (fun e => e.symm ▸ ut) (fun e => e.symm ▸ vt))
  refine ⟨W,wt,fun x => (w x).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,sa,xs⟩
    rcases (a s).mp sa with rfl | rfl
    · exact .inl xs
    · exact .inr xs
  · exact fun hx => hx.elim (fun xu => ⟨U,(a U).mpr (.inl rfl),xu⟩) (fun xv => ⟨V,(a V).mpr (.inr rfl),xv⟩)

set_predicate Md_band_out_d / md_band_out_m[𝒞] (z Q f l u x) in M using I :=
  ⟪∃ y, Formula.satisfies_orderedPairMem_iff(x,y,f) ∧ (u ∈ y ∨ Md_below_d(z,Q,y,l))⟫

private set_predicate Md_band_row_d / md_band_row_m[𝒞] (z o Q f n W) in M using I :=
  ⟪∃ l u, l ∈ Q ∧ u ∈ Q ∧ Md_dy_band_d(z,o,n,l,u) ∧
    (∀ x, x ∈ W ↔ Md_band_out_d(z,Q,f,l,u,x)) ∧ ∃ x, x ∈ W⟫

/-- 若连续函数无界，逐个整数区间取其开外部的非空原像。
该序列的聚点有一个函数局部有界的邻域，和足够晚的原像不交。 -/
theorem md_open_clusters_pseudocompact_l (Z : M.Models ZFC) {ω z o Q R σ X τ : M.Domain}
    (hω : M.IsOmega ω) (r : Md_reals_d I ω z o Q R σ)
    (clusters : ∀ S, Md_open_seq_d I ω τ S → ∃ x, Md_open_cluster_d I ω X τ S x) :
    Md_pseudocompact_d I X τ R σ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  intro f cont
  apply Classical.byContradiction
  intro unbounded
  have row n (nw : M.mem n ω) : ∃ W, M.mem W τ ∧ Md_band_row_d I z o Q f n W := by
    obtain ⟨l,u,lq,uq,band⟩ := md_dy_band_l I h hω r.dyadic nw
    obtain ⟨_,L,_,ol,_,ll⟩ := md_real_rays_l I h hω r lq
    obtain ⟨U,_,ou,_,uu,_⟩ := md_real_rays_l I h hω r uq
    obtain ⟨V,ov,part⟩ := md_top_union_two_l K r.topology ou ol
    have alt y : M.mem y V ↔ M.mem y R ∧ (M.mem u y ∨ Md_below_d I z Q y l) := by
      rw [part y,uu y,ll y]
      exact ⟨fun e => e.elim (fun a => ⟨a.1,.inl a.2⟩) (fun b => ⟨b.1,.inr b.2⟩),
        fun e => e.2.elim (fun a => .inl ⟨e.1,a⟩) (fun b => .inr ⟨e.1,b⟩)⟩
    obtain ⟨W,wo,inv⟩ := cont.2 V ov
    have read x : M.mem x W ↔ Md_band_out_d I z Q f l u x := (inv x).trans
      ⟨fun ⟨y,yv,xy⟩ => ⟨y,xy,((alt y).mp yv).2⟩,fun ⟨y,xy,h⟩ =>
        ⟨y,(alt y).mpr ⟨cont.1.output_mem_of_pairMember xy,h⟩,xy⟩⟩
    refine ⟨W,wo,l,u,lq,uq,band,read,?_⟩
    apply Classical.byContradiction
    intro none
    have avoid x y (xy : M.PairMember I x y f) : ¬ (M.mem u y ∨ Md_below_d I z Q y l) :=
      fun bad => none ⟨x,(read x).mpr ⟨y,xy,bad⟩⟩
    obtain ⟨a,ac,al⟩ := md_cut_rational_l I h hω r.dyadic lq
    obtain ⟨b,bc,bu⟩ := md_cut_rational_l I h hω r.dyadic uq
    apply unbounded
    refine ⟨a,b,(r.cuts a).mpr ac,(r.cuts b).mpr bc,fun x y xy => ?_⟩
    have yc := (r.cuts y).mp (cont.1.output_mem_of_pairMember xy)
    exact ⟨(md_cut_bounds_l I h w r.dyadic lq yc al).1.mp (fun yl => avoid x y xy (.inr yl)),
      (md_cut_bounds_l I h w r.dyadic uq yc bu).2.mp (fun uy => avoid x y xy (.inl uy))⟩
  let φ : BinarySchema 4 := {code := closedₛ md_band_row_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push o |>.push Q |>.push f
  have sat n W : φ.denote η n W ↔ Md_band_row_d I z o Q f n W := readₛ md_band_row_sat_l I h.1 ..
  obtain ⟨S,s,read⟩ := ZFC.uniformize_formula_l I Z φ η (X := ω) (Y := τ)
    (fun n nw => (row n nw).imp fun W a => ⟨a.1,(sat n W).mpr a.2⟩)
  have seq : Md_open_seq_d I ω τ S := ⟨s,fun n W nw => ((sat n W).mp (read n W nw)).elim fun _ a =>
    a.elim fun _ b => b.2.2.2.2⟩
  obtain ⟨k,cluster⟩ := clusters S seq
  obtain ⟨y,yr,ky⟩ := cont.1.2.2 k cluster.1
  obtain ⟨l,u,lq,uq,ly,yu⟩ := md_cut_interval_l I h hω r.dyadic ((r.cuts y).mp yr)
  obtain ⟨L,_,lo,_,lr,_⟩ := md_real_rays_l I h hω r lq
  obtain ⟨_,U,_,uo,_,ur⟩ := md_real_rays_l I h hω r uq
  obtain ⟨V,v,vo⟩ := r.topology.2.2.2.1 L U lo uo
  obtain ⟨W,wo,inv⟩ := cont.2 V vo
  have kw := (inv k).mpr ⟨y,(v y).mpr ⟨(lr y).mpr ⟨yr,ly⟩,(ur y).mpr ⟨yr,yu⟩⟩,ky⟩
  obtain ⟨b,bw,outside⟩ := md_dy_band_large_l I K hω r.dyadic lq uq
  obtain ⟨n,nw,T,bn,nt,x,xt,xw⟩ := cluster.2 W wo kw b bw
  obtain ⟨L',U',l'q,u'q,ends,t,_⟩ := (sat n T).mp (read n T nt)
  obtain ⟨p,xp,bad⟩ := (t x).mp xt
  obtain ⟨q,qv,xq⟩ := (inv x).mp xw
  have pq := cont.1.1.2 x p q xp xq
  have lp : M.mem l p := ((lr q).mp ((v q).mp qv).1).2 |> fun lq => pq.symm ▸ lq
  have pu : Md_below_d I z Q p u := ((ur q).mp ((v q).mp qv).2).2 |> fun qu => pq.symm ▸ qu
  have cut := (r.cuts p).mp (cont.1.output_mem_of_pairMember xp)
  obtain ⟨ll',uu'⟩ := outside n L' U' nw bn ends
  rcases bad with up | ⟨a,aq,al,ap⟩
  · obtain ⟨a,aq,au,ap⟩ := pu
    exact ap (cut.2.2.2.1 a aq U' up (md_dy_trans_l I w h.1 r.dyadic aq uq u'q au uu'))
  · exact ap (cut.2.2.2.1 a aq l lp (md_dy_trans_l I w h.1 r.dyadic aq l'q lq al ll'))

end PseudocompactMAD
