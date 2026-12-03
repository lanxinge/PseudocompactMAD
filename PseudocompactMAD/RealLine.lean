import PseudocompactMAD.DyadicOrder
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 模型内二进有理数切割及其实数拓扑 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_cut_d / md_cut_m[𝒞] (z Q r) in M using I :=
  ⟪r ⊆ Q ∧ (∃ q, q ∈ r) ∧ (∃ q ∈ Q, q ∉ r) ∧
    (∀ p ∈ Q, ∀ q ∈ r, Md_dy_lt_d(z,p,q) → p ∈ r) ∧
    ∀ p ∈ r, ∃ q ∈ r, Md_dy_lt_d(z,p,q)⟫

/-- 切割 r 严格小于有理数 u 当且仅当有一个更小的有理数已在切割之外。 -/
set_predicate Md_below_d / md_below_m[𝒞] (z Q r u) in M using I :=
  ⟪∃ p ∈ Q, Md_dy_lt_d(z,p,u) ∧ p ∉ r⟫

set_predicate Md_real_open_d / md_real_open_m[𝒞] (z Q R U) in M using I :=
  ⟪U ⊆ R ∧ ∀ r ∈ U, ∃ l u, l ∈ Q ∧ u ∈ Q ∧ l ∈ r ∧ Md_below_d(z,Q,r,u) ∧
    ∀ y ∈ R, l ∈ y → Md_below_d(z,Q,y,u) → y ∈ U⟫

structure Md_reals_d (ω z o Q R σ : M.Domain) : Prop where
  dyadic : Md_dyadic_d I ω z o Q
  cuts : ∀ r, M.mem r R ↔ Md_cut_d I z Q r
  topology : Top_d R σ
  opens : ∀ U, M.mem U σ ↔ Md_real_open_d I z Q R U

private theorem md_dy_sides_l (h : M.Models ZF) {ω z o Q q : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) :
    ∃ l u, M.mem l Q ∧ M.mem u Q ∧ Md_dy_lt_d I z l q ∧ Md_dy_lt_d I z q u := by
  obtain ⟨b,bw,band⟩ := md_dy_band_large_l I (ZF.modelsKP h) hω d qq qq
  obtain ⟨n,bn,nw⟩ := hω.1.2 b bw
  obtain ⟨L,U,lq,uq,lu⟩ := md_dy_band_l I h hω d nw
  exact ⟨L,U,lq,uq,band n L U nw bn.predecessor_mem lu⟩

theorem md_cut_interval_l (h : M.Models ZF) {ω z o Q r : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (c : Md_cut_d I z Q r) :
    ∃ l u, M.mem l Q ∧ M.mem u Q ∧ M.mem l r ∧ Md_below_d I z Q r u := by
  obtain ⟨l,lr⟩ := c.2.1
  obtain ⟨p,pq,pr⟩ := c.2.2.1
  obtain ⟨_,u,_,uq,_,pu⟩ := md_dy_sides_l I h hω d pq
  exact ⟨l,u,c.1 l lr,uq,lr,p,pq,pu,pr⟩

theorem md_cut_rational_l (h : M.Models ZF) {ω z o Q q : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) :
    ∃ r, Md_cut_d I z Q r ∧ ∀ p, M.mem p r ↔ M.mem p Q ∧ Md_dy_lt_d I z p q := by
  let w := hω.isOrdinal (ZF.modelsKP h)
  let φ : UnarySchema 2 := {code := closedₛ md_dy_lt_m 𝒞 (.bound 2) .newest (.bound 1)}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push q
  have sat p : φ.denote η p ↔ Md_dy_lt_d I z p q := readₛ md_dy_lt_sat_l I h.1 ..
  obtain ⟨r,rr⟩ := ZF.separation_exists_d h φ η Q
  have read p := (rr p).trans (and_congr_right fun _ => sat p)
  obtain ⟨l,_,lq,_,lq',_⟩ := md_dy_sides_l I h hω d qq
  refine ⟨r,⟨fun p pr => ((read p).mp pr).1,⟨l,(read l).mpr ⟨lq,lq'⟩⟩,
    ⟨q,qq,fun qr => md_dy_irrefl_l I w d qq ((read q).mp qr).2⟩,?_,?_⟩,read⟩
  · intro p pq x xr px
    obtain ⟨xq,xlt⟩ := (read x).mp xr
    exact (read p).mpr ⟨pq,md_dy_trans_l I w h.1 d pq xq qq px xlt⟩
  · intro p pr
    obtain ⟨pq,plt⟩ := (read p).mp pr
    exact (md_dy_dense_l I h hω d pq qq plt).imp fun s hs => ⟨(read s).mpr ⟨hs.1,hs.2.2⟩,hs.2.1⟩

theorem md_below_mono_l {ω z o Q r a b : M.Domain} (ext : Extensional M) (w : M.IsOrdinal ω)
    (d : Md_dyadic_d I ω z o Q) (aq : M.mem a Q) (bq : M.mem b Q)
    (ab : Md_dy_lt_d I z a b) (ra : Md_below_d I z Q r a) : Md_below_d I z Q r b :=
  ra.imp fun _ hp => ⟨hp.1,md_dy_trans_l I w ext d hp.1 aq bq hp.2.1 ab,hp.2.2⟩

/-- 所有无最大元的非空真切割组成实数集，开集由有理端点的开区间给出。 -/
theorem md_real_line_l (h : M.Models ZF) {ω z o Q : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) :
    ∃ R σ, Md_reals_d I ω z o Q R σ := by
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  obtain ⟨P,p⟩ := ZF.exists_powerSet h Q
  let φ : UnarySchema 2 := {code := closedₛ md_cut_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push Q
  have sat r : φ.denote η r ↔ Md_cut_d I z Q r := readₛ md_cut_sat_l I h.1 ..
  obtain ⟨R,r⟩ := ZF.separation_exists_d h φ η P
  have cuts x : M.mem x R ↔ Md_cut_d I z Q x :=
    (r x).trans ⟨fun a => (sat x).mp a.2,fun a => ⟨(p x).mpr a.1,(sat x).mpr a⟩⟩
  obtain ⟨X,x⟩ := ZF.exists_powerSet h R
  let ψ : UnarySchema 3 := {code := closedₛ md_real_open_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := η.push R
  have holds U : ψ.denote ξ U ↔ Md_real_open_d I z Q R U := readₛ md_real_open_sat_l I h.1 ..
  obtain ⟨σ,s⟩ := ZF.separation_exists_d h ψ ξ X
  have op U : M.mem U σ ↔ Md_real_open_d I z Q R U :=
    (s U).trans ⟨fun a => (holds U).mp a.2,fun a => ⟨(x U).mpr a.1,(holds U).mpr a⟩⟩
  have nonempty_interval {r} (rr : M.mem r R) := md_cut_interval_l I h hω d ((cuts r).mp rr)
  refine ⟨R,σ,d,cuts,⟨fun U u => ((op U).mp u).1,?_,?_,?_,?_⟩,op⟩
  · exact (op R).mpr ⟨fun _ => id,fun r rr => (nonempty_interval rr).imp fun l ⟨u,lq,uq,lr,ru⟩ =>
      ⟨u,lq,uq,lr,ru,fun _ y _ _ => y⟩⟩
  · obtain ⟨e,empty⟩ := KP.exists_empty K
    exact ⟨e,empty,(op e).mpr ⟨fun x xe => (empty x xe).elim,fun x xe => (empty x xe).elim⟩⟩
  · intro U V uo vo
    obtain ⟨W,ww⟩ := KP.intersection_exists_d K U V
    have u := (op U).mp uo
    have v := (op V).mp vo
    refine ⟨W,ww,(op W).mpr ⟨fun y yw => u.1 y ((ww y).mp yw).1,?_⟩⟩
    intro y yw
    obtain ⟨a,b,aq,bq,ay,yb,u⟩ := u.2 y ((ww y).mp yw).1
    obtain ⟨c,d₀,cq,dq,cy,yd,v⟩ := v.2 y ((ww y).mp yw).2
    obtain ⟨l,lq,ly,low⟩ : ∃ l, M.mem l Q ∧ M.mem l y ∧
        ∀ r, M.mem r R → M.mem l r → M.mem a r ∧ M.mem c r := by
      rcases md_dy_cmp_l I h w d aq cq with e | lt | gt
      · exact ⟨a,aq,ay,fun r _ ar => ⟨ar,e ▸ ar⟩⟩
      · exact ⟨c,cq,cy,fun r rr cr => ⟨((cuts r).mp rr).2.2.2.1 a aq c cr lt,cr⟩⟩
      · exact ⟨a,aq,ay,fun r rr ar => ⟨ar,((cuts r).mp rr).2.2.2.1 c cq a ar gt⟩⟩
    obtain ⟨t,tq,yt,high⟩ : ∃ t, M.mem t Q ∧ Md_below_d I z Q y t ∧
        ∀ r, Md_below_d I z Q r t → Md_below_d I z Q r b ∧ Md_below_d I z Q r d₀ := by
      rcases md_dy_cmp_l I h w d bq dq with e | lt | gt
      · exact ⟨b,bq,yb,fun r rb => ⟨rb,e ▸ rb⟩⟩
      · exact ⟨b,bq,yb,fun r rb => ⟨rb,md_below_mono_l I h.1 w d bq dq lt rb⟩⟩
      · exact ⟨d₀,dq,yd,fun r rd => ⟨md_below_mono_l I h.1 w d dq bq gt rd,rd⟩⟩
    exact ⟨l,t,lq,tq,ly,yt,fun r rr lr rt =>
      (ww r).mpr ⟨u r rr (low r rr lr).1 (high r rt).1,v r rr (low r rr lr).2 (high r rt).2⟩⟩
  · intro D ds
    obtain ⟨U,u⟩ := KP.exists_union K D
    refine ⟨U,u,(op U).mpr ⟨fun x xu => ((u x).mp xu).elim fun V hv => ((op V).mp (ds V hv.1)).1 x hv.2,?_⟩⟩
    intro x xu
    obtain ⟨V,vd,xv⟩ := (u x).mp xu
    obtain ⟨l,t,lq,tq,lx,xt,inside⟩ := ((op V).mp (ds V vd)).2 x xv
    exact ⟨l,t,lq,tq,lx,xt,fun r rr lr rt => (u r).mpr ⟨V,vd,inside r rr lr rt⟩⟩

theorem md_real_rays_l (h : M.Models ZF) {ω z o Q R σ q : M.Domain}
    (hω : M.IsOmega ω) (r : Md_reals_d I ω z o Q R σ) (qq : M.mem q Q) :
    ∃ U V, M.mem U σ ∧ M.mem V σ ∧
      (∀ x, M.mem x U ↔ M.mem x R ∧ M.mem q x) ∧
      (∀ x, M.mem x V ↔ M.mem x R ∧ Md_below_d I z Q x q) := by
  let φ : UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest}
  obtain ⟨U,u⟩ := ZF.separation_exists_d h φ ⟨fun _ => q,fun _ => q⟩ R
  let ψ : UnarySchema 3 := {code := closedₛ md_below_m 𝒞 (.bound 3) (.bound 2) .newest (.bound 1)}
  let η := (⟨fun _ => z,fun _ => z⟩ : Env M 1).push Q |>.push q
  have sat x : ψ.denote η x ↔ Md_below_d I z Q x q := readₛ md_below_sat_l I h.1 ..
  obtain ⟨V,v⟩ := ZF.separation_exists_d h ψ η R
  have read x := (v x).trans (and_congr_right fun _ => sat x)
  have uu x : M.mem x U ↔ M.mem x R ∧ M.mem q x := u x
  refine ⟨U,V,(r.opens U).mpr ⟨fun x xu => ((uu x).mp xu).1,?_⟩,
    (r.opens V).mpr ⟨fun x xv => ((read x).mp xv).1,?_⟩,uu,read⟩
  · intro x xu
    obtain ⟨xr,qx⟩ := (uu x).mp xu
    obtain ⟨_,t,_,tq,_,xt⟩ := md_cut_interval_l I h hω r.dyadic ((r.cuts x).mp xr)
    exact ⟨q,t,qq,tq,qx,xt,fun y yr qy _ => (uu y).mpr ⟨yr,qy⟩⟩
  · intro x xv
    obtain ⟨xr,xq⟩ := (read x).mp xv
    have cut := (r.cuts x).mp xr
    obtain ⟨l,lx⟩ := cut.2.1
    exact ⟨l,q,cut.1 l lx,qq,lx,xq,fun y yr _ yq => (read y).mpr ⟨yr,yq⟩⟩

end PseudocompactMAD
