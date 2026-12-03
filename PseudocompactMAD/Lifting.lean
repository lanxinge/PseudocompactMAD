import PseudocompactMAD.Candidates

/-! # 等宽抽取的起步与投影提升 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_width_one_l (Z : M.Models ZFC) {ω C E z k : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (small : Md_lt_b_d I ω E) (ze : ∀ x, ¬ M.mem x z) (zk : M.SuccessorOf k z) :
    Md_eq_extract_d I ω C E k := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  intro _ B cb avoid
  obtain ⟨U,u⟩ := KP.exists_union K B
  have uw : M.MemberSubset U ω := fun x xu => by
    obtain ⟨A,ab,xa⟩ := (u x).mp xu
    obtain ⟨n,_,V,nv,av⟩ := (cb A ab).2
    exact (c.block n V nv).1 x (av x xa)
  have pos : Md_pos_d I ω E U := by
    intro H he fin b bw
    obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
    obtain ⟨A,ab,ah⟩ := avoid H he fin s sw
    obtain ⟨F,f⟩ := (cb A ab).1
    obtain ⟨x,xa,_⟩ := f.1.1.2.2 z zk.predecessor_mem
    have xu := (u x).mpr ⟨A,ab,xa⟩
    refine ⟨x,xu,?_,(ah x xa).2⟩
    rcases o.wellOrder.linear.compare x (uw x xu) b bw with eq | lt | gt
    · exact ((ah x xa).1 (h.1.eq_of_same_members x b eq ▸ bs.predecessor_mem)).elim
    · exact ((ah x xa).1 ((bs x).mpr (.inl lt))).elim
    · exact gt
  obtain ⟨Q,qu,qc,qo⟩ := md_orth_extract_l I Z hω ad small uw pos
  refine ⟨Q,qc.1,qo,md_many_from_points_l I Z hω c qc ?_⟩
  intro x xq
  obtain ⟨A,ab,xa⟩ := (u x).mp (qu x xq)
  obtain ⟨num,n,nw,V,nv,av⟩ := cb A ab
  have inv := num.symm h I
  obtain ⟨F,f⟩ := num
  obtain ⟨i,ik,ix⟩ := f.2 x xa
  have iz := h.1.eq_of_same_members i z (((zk i).mp ik).resolve_left (ze i))
  refine ⟨n,V,A,nv,av x xa,ab,av,fun y ya => ?_⟩
  obtain ⟨j,jk,jy⟩ := f.2 y ya
  have jz := h.1.eq_of_same_members j z (((zk j).mp jk).resolve_left (ze j))
  exact (f.1.1.1.2 z x y (iz ▸ ix) (jz ▸ jy)) ▸ xq

set_predicate Md_miss_d / md_miss_m (H A) in M :=
  ⟪∀ x ∈ A, ∀ e ∈ H, ¬ x ∈ e⟫

set_predicate Md_proj_d / md_proj_m (A X m) in M :=
  ⟪m ∈ A ∧ (∀ x ∈ A, x ∈ m ∨ Formula.satisfies_extensionalEq_iff_eq(x, m)) ∧
    ∀ x, x ∈ X ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, m)⟫

private set_predicate Md_proj_set_d / md_proj_set_m (B H X) in M :=
  ⟪∃ A ∈ B, Md_miss_d(H, A) ∧ ∃ m, Md_proj_d(A, X, m)⟫

private set_predicate Md_lift_point_d / md_lift_point_m (B H Q m) in M :=
  ⟪∃ A ∈ B, Md_miss_d(H, A) ∧ ∃ X, Md_proj_d(A, X, m) ∧ X ⊆ Q⟫

private theorem md_proj_exists_l (h : M.Models ZF) {ω n k A : M.Domain}
    (hω : M.IsOmega ω) (nw : M.mem n ω) (nk : M.SuccessorOf k n)
    (aw : M.MemberSubset A ω) (num : M.Equinumerous I k A) :
    ∃ X m, Md_proj_d A X m := by
  obtain ⟨k',k's,kw'⟩ := hω.1.2 n nw
  have kw := k's.eq h.1 nk ▸ kw'
  have inv := num.symm h I
  obtain ⟨F,f⟩ := num
  obtain ⟨a,aa,_⟩ := f.1.1.2.2 n nk.predecessor_mem
  obtain ⟨G,g⟩ := inv
  obtain ⟨m,ma,top⟩ := ZF.finite_max_l I h hω (hω.isOrdinal (ZF.modelsKP h))
    ⟨k,kw,G,g.1⟩ aw ⟨a,aa⟩
  obtain ⟨X,x⟩ := ZF.erase_set_l h m A
  exact ⟨X,m,ma,top,x⟩

/-- 对一份有限排除族同时投影和提升。
若末点不能全部正交，返回它们集中于一个新成员的实际行。 -/
theorem md_lift_row_l (Z : M.Models ZFC) {ω C E n k B H : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (nw : M.mem n ω) (nk : M.SuccessorOf k n) (ne : ∃ j, M.mem j n)
    (ih : Md_eq_extract_d I ω C E n)
    (cb : Md_candidate_d I ω C k B) (avoid : Md_avoid_family_d I ω E B)
    (he : M.MemberSubset H E) (hf : Finite_d I ω H) :
    (∃ Q, M.MemberSubset Q ω ∧ Md_orth_family_d ω E Q ∧ Md_many_d I ω C B Q) ∨
    (∃ e Q, M.mem e E ∧ ¬ M.mem e H ∧ M.MemberSubset Q ω ∧ Md_many_d I ω C B Q ∧
      ∀ a, M.mem a E → a ≠ e → Md_orth_d ω Q a) := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have aw {A} (ab : M.mem A B) : M.MemberSubset A ω := by
    obtain ⟨i,_,V,iv,av⟩ := (cb A ab).2
    exact fun x xa => (c.block i V iv).1 x (av x xa)
  obtain ⟨P,pw⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 2 := {code := closedₛ md_proj_set_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => B,fun _ => B⟩ : Env M 1).push H
  have sat X : φ.denote η X ↔ Md_proj_set_d B H X := readₛ md_proj_set_sat_l h.1 ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η P
  have dd X : M.mem X D ↔ M.MemberSubset X ω ∧ Md_proj_set_d B H X := by
    refine (d X).trans (and_congr (pw X) (sat X))
  have dv : Md_candidate_d I ω C n D := by
    intro X xd
    obtain ⟨xw,A,ab,_,m,pr⟩ := (dd X).mp xd
    obtain ⟨sz,j,jw,inside⟩ := cb A ab
    exact ⟨md_delete_card_l I h hω nw nk sz pr.1 pr.2.2,j,jw,
      md_in_block_sub_l I inside (fun x xx => ((pr.2.2 x).mp xx).1)⟩
  have da : Md_avoid_family_d I ω E D := by
    intro G ge gf b bw
    obtain ⟨HG,shg⟩ := KP.exists_unionOfTwo K H G
    obtain ⟨A,ab,ha⟩ := avoid HG (fun e ee => ((shg e).mp ee).elim (he e) (ge e))
      (ZF.finite_union_l I h hω hf gf shg) b bw
    obtain ⟨X,m,pr⟩ := md_proj_exists_l I h hω nw nk (aw ab) (cb A ab).1
    have xa : M.MemberSubset X A := fun x xx => ((pr.2.2 x).mp xx).1
    refine ⟨X,(dd X).mpr ⟨fun x xx => aw ab x (xa x xx),A,ab,
      fun x xx e eh => (ha x xx).2 e ((shg e).mpr (.inl eh)),m,pr⟩,?_⟩
    exact fun x xx => ⟨(ha x (xa x xx)).1,fun e eg => (ha x (xa x xx)).2 e ((shg e).mpr (.inr eg))⟩
  obtain ⟨Q,qw,qo,many⟩ := ih ne D dv da
  let ψ : UnarySchema 3 := {code := closedₛ md_lift_point_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have lift m : ψ.denote (η.push Q) m ↔ Md_lift_point_d B H Q m := readₛ md_lift_point_sat_l h.1 ..
  obtain ⟨Y,y⟩ := ZF.separation_exists_d h ψ (η.push Q) ω
  have yl m : M.mem m Y ↔ M.mem m ω ∧ Md_lift_point_d B H Q m :=
    (y m).trans (and_congr_right fun _ => lift m)
  have extend {i V X} (iv : M.PairMember I i V C) (xv : M.MemberSubset X V) (xd : M.mem X D)
      (xq : M.MemberSubset X Q) :
      ∃ A m, M.mem A B ∧ Md_proj_d A X m ∧ M.MemberSubset A V ∧ M.mem m Y := by
    obtain ⟨_,A,ab,ah,m,pr⟩ := (dd X).mp xd
    obtain ⟨_,j,_,W,jw,aw⟩ := cb A ab
    obtain ⟨F,f⟩ := (dv X xd).1
    obtain ⟨t,tn⟩ := ne
    obtain ⟨x,xx,_⟩ := f.1.1.2.2 t tn
    have ij : i = j := Classical.byContradiction fun ne =>
      c.disjoint i j V W ne iv jw x (xv x xx) (aw x ((pr.2.2 x).mp xx).1)
    subst j
    have eq := c.graph.2 i W V jw iv
    exact ⟨A,m,ab,pr,eq ▸ aw,(yl m).mpr ⟨((c.block i W jw).1 m (aw m pr.1)),A,ab,ah,X,pr,xq⟩⟩
  have yw : M.MemberSubset Y ω := fun x xy => ((yl x).mp xy).1
  by_cases all : Md_orth_family_d ω E Y
  · obtain ⟨U,u⟩ := KP.exists_unionOfTwo K Q Y
    refine .inl ⟨U,fun x xu => ((u x).mp xu).elim (qw x) (yw x),
      fun a ae => md_orth_union_l K hω (qo a ae) (all a ae) u,?_⟩
    intro b bw
    obtain ⟨i,iw,bi,X,xd,⟨V,iv,xv⟩,xq⟩ := many b bw
    obtain ⟨A,m,ab,pr,av,my⟩ := extend iv xv xd xq
    refine ⟨i,iw,bi,A,ab,⟨V,iv,av⟩,fun x xa => (u x).mpr ?_⟩
    exact (Classical.em (x = m)).elim (fun eq => .inr (eq.symm ▸ my))
      (fun ne => .inl (xq x ((pr.2.2 x).mpr ⟨xa,ne⟩)))
  · obtain ⟨e,ee,ec⟩ : ∃ e, M.mem e E ∧ Md_meet_cof_d ω Y e := by
      apply Classical.byContradiction
      intro no
      exact all (fun e ee => Classical.byContradiction fun ne =>
        no ⟨e,ee,(md_meet_cof_iff_l K hω yw).mpr ne⟩)
    obtain ⟨X,x⟩ := KP.intersection_exists_d K Y e
    have co : Md_cof_d ω X :=
      ⟨fun x' xx => yw x' ((x x').mp xx).1,
        fun b bw => (ec b bw).imp fun m hm => ⟨(x m).mpr ⟨hm.1,hm.2.1⟩,hm.2.2⟩⟩
    obtain ⟨U,u⟩ := KP.exists_unionOfTwo K Q X
    have ex : ¬ M.mem e H := by
      intro eh
      obtain ⟨z,_,zw⟩ := hω.1.1
      obtain ⟨m,my,me,_⟩ := ec z zw
      obtain ⟨A,ab,ah,W,pr,_⟩ := ((yl m).mp my).2
      exact ah m pr.1 e eh me
    refine .inr ⟨e,U,ee,ex,fun t tu => ((u t).mp tu).elim (qw t) (co.1 t),
      md_many_from_points_l I Z hω c co ?_,?_⟩
    · intro m mx
      obtain ⟨A,ab,ah,W,pr,wq⟩ := ((yl m).mp ((x m).mp mx).1).2
      obtain ⟨i,_,V,iv,av⟩ := (cb A ab).2
      refine ⟨i,V,A,iv,av m pr.1,ab,av,fun t ta => (u t).mpr ?_⟩
      exact (Classical.em (t = m)).elim (fun eq => .inr (eq.symm ▸ mx))
        (fun ne => .inl (wq t ((pr.2.2 t).mpr ⟨ta,ne⟩)))
    · intro a ae ne
      exact md_orth_union_l K hω (qo a ae)
        (md_orth_sub_l (ad.2 e ee a ae (fun eq => ne eq.symm)) (fun x' xx => ((x x').mp xx).2) (fun _ => id)) u

end PseudocompactMAD
