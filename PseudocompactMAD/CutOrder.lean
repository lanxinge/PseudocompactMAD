import PseudocompactMAD.RealLine

/-! # 有理开射线与切割包含序的对应 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_cut_less_d / md_cut_less_m (a b) in M :=
  ⟪a ⊆ b ∧ ∃ p ∈ b, p ∉ a⟫

private theorem md_cut_less_trans_l {a b c : M.Domain}
    (ab : Md_cut_less_d a b) (bc : Md_cut_less_d b c) : Md_cut_less_d a c :=
  ⟨fun p pa => bc.1 p (ab.1 p pa),bc.2.imp fun p h => ⟨h.1,fun pa => h.2 (ab.1 p pa)⟩⟩

theorem md_cut_bounds_l (h : M.Models ZF) {ω z o Q x q a : M.Domain}
    (w : M.IsOrdinal ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) (c : Md_cut_d I z Q x)
    (read : ∀ p, M.mem p a ↔ M.mem p Q ∧ Md_dy_lt_d I z p q) :
    ((¬ Md_below_d I z Q x q) ↔ M.MemberSubset a x) ∧ ((¬ M.mem q x) ↔ M.MemberSubset x a) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro no p pa
    exact Classical.byContradiction fun px => no ⟨p,((read p).mp pa).1,((read p).mp pa).2,px⟩
  · exact fun sub ⟨p,pq,lt,no⟩ => no (sub p ((read p).mpr ⟨pq,lt⟩))
  · intro no p px
    have pq := c.1 p px
    refine (read p).mpr ⟨pq,?_⟩
    rcases md_dy_cmp_l I h w d pq qq with eq | lt | gt
    · exact (no (eq ▸ px)).elim
    · exact lt
    · exact (no (c.2.2.2.1 q qq p px gt)).elim
  · exact fun sub qx => md_dy_irrefl_l I w d qq ((read q).mp (sub q qx)).2

/-- 有理端点的两条开射线正是其切割在真包含序下的两条开射线。 -/
private theorem md_cut_ray_l (h : M.Models ZF) {ω z o Q x q a : M.Domain}
    (w : M.IsOrdinal ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) (c : Md_cut_d I z Q x)
    (read : ∀ p, M.mem p a ↔ M.mem p Q ∧ Md_dy_lt_d I z p q) :
    (M.mem q x ↔ Md_cut_less_d a x) ∧ (Md_below_d I z Q x q ↔ Md_cut_less_d x a) := by
  have bounds := md_cut_bounds_l I h w d qq c read
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro qx
    exact ⟨fun p pa => c.2.2.2.1 p ((read p).mp pa).1 q qx ((read p).mp pa).2,
      q,qx,fun qa => md_dy_irrefl_l I w d qq ((read q).mp qa).2⟩
  · rintro ⟨_,p,px,pa⟩
    exact Classical.byContradiction fun no => pa (bounds.2.mp no p px)
  · rintro ⟨p,pq,lt,no⟩
    exact ⟨bounds.2.mp (fun qx => no (c.2.2.2.1 p pq q qx lt)),p,(read p).mpr ⟨pq,lt⟩,no⟩
  · exact fun ⟨_,p,pa,no⟩ => ⟨p,((read p).mp pa).1,((read p).mp pa).2,no⟩

private theorem md_cut_between_l (h : M.Models ZF) {ω z o Q a b : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q)
    (ac : Md_cut_d I z Q a) (bc : Md_cut_d I z Q b) (ab : Md_cut_less_d a b) :
    ∃ q r, M.mem q Q ∧ Md_cut_d I z Q r ∧ (∀ p, M.mem p r ↔ M.mem p Q ∧ Md_dy_lt_d I z p q) ∧
      Md_cut_less_d a r ∧ Md_cut_less_d r b := by
  let w := hω.isOrdinal (ZF.modelsKP h)
  obtain ⟨p,pb,pa⟩ := ab.2
  obtain ⟨q,qb,pq⟩ := bc.2.2.2.2 p pb
  have qq := bc.1 q qb
  obtain ⟨r,rc,read⟩ := md_cut_rational_l I h hω d qq
  exact ⟨q,r,qq,rc,read,(md_cut_ray_l I h w d qq ac read).2.mp ⟨p,bc.1 p pb,pq,pa⟩,
    (md_cut_ray_l I h w d qq bc read).1.mp qb⟩

set_predicate Md_cut_order_open_d / md_cut_order_open_m (R V) in M :=
  ⟪V ⊆ R ∧ ∀ x ∈ V, ∃ a b, a ∈ R ∧ b ∈ R ∧ Md_cut_less_d(a,x) ∧ Md_cut_less_d(x,b) ∧
    ∀ y ∈ R, Md_cut_less_d(a,y) → Md_cut_less_d(y,b) → y ∈ V⟫

/-- 任意切割区间都能在一点处缩成二进有理端点的区间，故两种开集判据相同。 -/
theorem md_real_order_topology_l (h : M.Models ZF) {ω z o Q R σ V : M.Domain}
    (hω : M.IsOmega ω) (r : Md_reals_d I ω z o Q R σ) :
    M.mem V σ ↔ Md_cut_order_open_d R V := by
  let w := hω.isOrdinal (ZF.modelsKP h)
  refine (r.opens V).trans ⟨?_,?_⟩
  · intro op
    refine ⟨op.1,?_⟩
    intro x xv
    obtain ⟨l,u,lq,uq,lx,xu,hx⟩ := op.2 x xv
    obtain ⟨a,ac,al⟩ := md_cut_rational_l I h hω r.dyadic lq
    obtain ⟨b,bc,bu⟩ := md_cut_rational_l I h hω r.dyadic uq
    have xc := (r.cuts x).mp (op.1 x xv)
    refine ⟨a,b,(r.cuts a).mpr ac,(r.cuts b).mpr bc,
      (md_cut_ray_l I h w r.dyadic lq xc al).1.mp lx,(md_cut_ray_l I h w r.dyadic uq xc bu).2.mp xu,?_⟩
    intro y yr ay yb
    have yc := (r.cuts y).mp yr
    exact hx y yr ((md_cut_ray_l I h w r.dyadic lq yc al).1.mpr ay)
      ((md_cut_ray_l I h w r.dyadic uq yc bu).2.mpr yb)
  · intro op
    refine ⟨op.1,?_⟩
    intro x xv
    obtain ⟨a,b,ar,br,ax,xb,hx⟩ := op.2 x xv
    have xc := (r.cuts x).mp (op.1 x xv)
    obtain ⟨l,L,lq,_,rl,aL,Lx⟩ := md_cut_between_l I h hω r.dyadic ((r.cuts a).mp ar) xc ax
    obtain ⟨u,U,uq,_,ru,xU,Ub⟩ := md_cut_between_l I h hω r.dyadic xc ((r.cuts b).mp br) xb
    refine ⟨l,u,lq,uq,(md_cut_ray_l I h w r.dyadic lq xc rl).1.mpr Lx,
      (md_cut_ray_l I h w r.dyadic uq xc ru).2.mpr xU,?_⟩
    intro y yr ly yu
    have yc := (r.cuts y).mp yr
    exact hx y yr (md_cut_less_trans_l aL ((md_cut_ray_l I h w r.dyadic lq yc rl).1.mp ly))
      (md_cut_less_trans_l ((md_cut_ray_l I h w r.dyadic uq yc ru).2.mp yu) Ub)

end PseudocompactMAD
