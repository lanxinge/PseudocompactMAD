import PseudocompactMAD.WidthExtract

/-! # 块薄理想及相对于几乎不交族的胖正性 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_support_d / md_support_m[𝒞] (ω C X) in M using I :=
  ⟪∀ x ∈ X, ∃ n ∈ ω, ∃ V, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ x ∈ V⟫

set_predicate Md_thin_d / md_thin_m[𝒞] (ω C X) in M using I :=
  ⟪∃ k ∈ ω, ∀ n ∈ ω, ¬ Md_width_d(C, X, n, k)⟫

set_predicate Md_fat_cover_d / md_fat_cover_m[𝒞] (ω C E X) in M using I :=
  ⟪∃ H Z, H ⊆ E ∧ Finite_d(ω, H) ∧ Md_thin_d(ω, C, Z) ∧
    ∀ x ∈ X, x ∈ Z ∨ ∃ e ∈ H, x ∈ e⟫

set_predicate Md_fat_pos_d / md_fat_pos_m[𝒞] (ω C E X) in M using I :=
  ⟪Md_support_d(ω, C, X) ∧ ¬ Md_fat_cover_d(ω, C, E, X)⟫

theorem md_support_nat_l {ω C X : M.Domain} (c : Md_blocks_d I ω C) (s : Md_support_d I ω C X) :
    M.MemberSubset X ω := fun x xx => by
  obtain ⟨n,_,V,nv,xv⟩ := s x xx
  exact (c.block n V nv).1 x xv

theorem md_support_sub_l {ω C X Y : M.Domain} (s : Md_support_d I ω C Y)
    (sub : M.MemberSubset X Y) : Md_support_d I ω C X :=
  fun x xx => s x (sub x xx)

theorem md_fat_iff_l {ω C X : M.Domain} (s : Md_support_d I ω C X) :
    Md_fat_d I ω C X ↔ ¬ Md_thin_d I ω C X :=
  ⟨fun f ⟨k,kw,hk⟩ => (f.2 k kw).elim fun n hn => hk n hn.1 hn.2,
    fun n => ⟨s,fun k kw => Classical.byContradiction fun no =>
      n ⟨k,kw,fun j jw h => no ⟨j,jw,h⟩⟩⟩⟩

theorem md_width_in_l (h : M.Models ZF) {C X n V A k : M.Domain}
    (nv : M.PairMember I n V C) (ax : M.MemberSubset A X) (av : M.MemberSubset A V)
    (le : M.CardinalLessOrEqual I k A) : Md_width_d I C X n k := by
  obtain ⟨L,l⟩ := KP.intersection_exists_d (ZF.modelsKP h) X V
  exact ⟨V,L,nv,l,md_le_trans_l I h le (ZF.exists_inclusionInjection h I
    (fun x xa => (l x).mpr ⟨ax x xa,av x xa⟩))⟩

theorem md_width_mono_set_l (h : M.Models ZF) {C X Y n k : M.Domain}
    (xy : M.MemberSubset X Y) (a : Md_width_d I C X n k) : Md_width_d I C Y n k := by
  obtain ⟨V,A,nv,ax,le⟩ := a
  exact md_width_in_l I h nv (fun x xa => xy x ((ax x).mp xa).1) (fun x xa => ((ax x).mp xa).2) le

/-- 从一块的宽度下界取得恰为 k 元的实际子集。 -/
theorem md_width_exact_l (h : M.Models ZF) {C X n k : M.Domain}
    (w : Md_width_d I C X n k) :
    ∃ A, M.Equinumerous I k A ∧ Md_in_block_d I C n A ∧ M.MemberSubset A X := by
  obtain ⟨V,U,nv,c,F,f⟩ := w
  obtain ⟨A,a⟩ := ZF.exists_range_of_setFunction h I f.1.1 f.1.2.1
  have sub : M.MemberSubset A U := fun x xa =>
    ((a x).mp xa).elim fun i ix => f.1.output_mem_of_pairMember ix
  have fn : M.IsSetFunctionFromTo I F k A := ⟨f.1.1,f.1.2.1,fun i ik =>
    (f.1.2.2 i ik).imp fun x ix => ⟨(a x).mpr ⟨i,ix.2⟩,ix.2⟩⟩
  exact ⟨A,⟨F,⟨fn,f.2⟩,fun x xa => ((a x).mp xa).imp fun i ix => ⟨f.1.input_mem_of_pairMember ix,ix⟩⟩,
    ⟨V,nv,fun x xa => ((c x).mp (sub x xa)).2⟩,fun x xa => ((c x).mp (sub x xa)).1⟩

theorem md_thin_bdd_l (h : M.Models ZF) {ω C X : M.Domain} (hω : M.IsOmega ω)
    (b : Md_bdd_d ω X) : Md_thin_d I ω C X := by
  obtain ⟨n,nw,nX⟩ := b
  obtain ⟨s,ns,sw⟩ := hω.1.2 n nw
  refine ⟨s,sw,fun i _ hi => ?_⟩
  obtain ⟨V,A,iv,c,w⟩ := hi
  exact md_nat_size_l I h hω s sw n ns.predecessor_mem (md_le_trans_l I h w
    (ZF.exists_inclusionInjection h I (fun x xa => nX x ((c x).mp xa).1)))

theorem md_thin_sub_l (h : M.Models ZF) {ω C X Y : M.Domain}
    (b : Md_thin_d I ω C Y) (s : M.MemberSubset X Y) : Md_thin_d I ω C X :=
  b.imp fun _ hk => ⟨hk.1,fun n nw nw' => hk.2 n nw (md_width_mono_set_l I h s nw')⟩

theorem md_thin_union_l (h : M.Models ZF) {ω C X Y U : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (t : Md_thin_d I ω C X) (u : Md_thin_d I ω C Y)
    (eq : M.IsUnionOfTwo U X Y) : Md_thin_d I ω C U := by
  let K := ZF.modelsKP h
  obtain ⟨a,aw,ax⟩ := t
  obtain ⟨b,bw,by₀⟩ := u
  obtain ⟨m,mw,am,bm,_⟩ := md_omega_max_l K hω aw bw
  obtain ⟨d,dw,_,le⟩ := md_width_threshold_l I h hω mw
  refine ⟨d,dw,fun n nw du => ?_⟩
  obtain ⟨V,A,nv,cell,da⟩ := du
  obtain ⟨L,R,s⟩ := md_slice_exists_l K A X
  have lv : M.MemberSubset L V := fun x xl => ((cell x).mp ((s.1 x).mp xl).1).2
  have rv : M.MemberSubset R V := fun x xr => ((cell x).mp ((s.2 x).mp xr).1).2
  have ly : M.MemberSubset L X := fun x xl => ((s.1 x).mp xl).2
  have ry : M.MemberSubset R Y := fun x xr => ((eq x).mp ((cell x).mp ((s.2 x).mp xr).1).1).resolve_left ((s.2 x).mp xr).2
  have both : M.IsUnionOfTwo A L R := fun x => ⟨fun xa =>
    (Classical.em (M.mem x X)).elim
      (fun h => .inl ((s.1 x).mpr ⟨xa,h⟩)) (fun h => .inr ((s.2 x).mpr ⟨xa,h⟩)),
    fun lr => lr.elim (fun h => ((s.1 x).mp h).1) (fun h => ((s.2 x).mp h).1)⟩
  have lw := ZF.exists_inclusionInjection h I (fun x xl => (c.block n V nv).1 x (lv x xl))
  have rw := ZF.exists_inclusionInjection h I (fun x xr => (c.block n V nv).1 x (rv x xr))
  rcases ZF.bounded_compare_l I h (hω.isOrdinal K) lw rw with lr | rl
  · exact by₀ n nw (md_width_in_l I h nv ry rv
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I bm) (le A L R both da lr rw)))
  · have swap : M.IsUnionOfTwo A R L := fun x => (both x).trans or_comm
    exact ax n nw (md_width_in_l I h nv ly lv
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I am) (le A R L swap da rl lw)))

theorem md_cover_sub_l {ω C E A B : M.Domain} (c : Md_fat_cover_d I ω C E B)
    (ab : M.MemberSubset A B) : Md_fat_cover_d I ω C E A := by
  obtain ⟨H,Z,h,fin,thin,all⟩ := c
  exact ⟨H,Z,h,fin,thin,fun x xa => all x (ab x xa)⟩

theorem md_cover_fam_mono_l {ω C E H A : M.Domain}
    (c : Md_fat_cover_d I ω C H A) (he : M.MemberSubset H E) : Md_fat_cover_d I ω C E A := by
  obtain ⟨G,Z,g,f,t,a⟩ := c
  exact ⟨G,Z,fun x xg => he x (g x xg),f,t,a⟩

theorem md_cover_union_l (h : M.Models ZF) {ω C E A B U : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C)
    (a : Md_fat_cover_d I ω C E A) (b : Md_fat_cover_d I ω C E B) (u : M.IsUnionOfTwo U A B) :
    Md_fat_cover_d I ω C E U := by
  let K := ZF.modelsKP h
  obtain ⟨H,Z,he,hf,zt,za⟩ := a
  obtain ⟨G,W,ge,gf,wt,wb⟩ := b
  obtain ⟨P,p⟩ := KP.exists_unionOfTwo K H G
  obtain ⟨R,r⟩ := KP.exists_unionOfTwo K Z W
  refine ⟨P,R,fun x xp => ((p x).mp xp).elim (he x) (ge x),
    ZF.finite_union_l I h hω hf gf p,md_thin_union_l I h hω c zt wt r,?_⟩
  intro x xu
  exact ((u x).mp xu).elim
    (fun xa => (za x xa).elim (fun xz => .inl ((r x).mpr (.inl xz)))
      (fun ⟨e,eh,xe⟩ => .inr ⟨e,(p e).mpr (.inl eh),xe⟩))
    (fun xb => (wb x xb).elim (fun xw => .inl ((r x).mpr (.inr xw)))
      (fun ⟨e,eg,xe⟩ => .inr ⟨e,(p e).mpr (.inr eg),xe⟩))

/-- 胖正集删去有限族及有限前缀后仍有任意所需的整候选。 -/
theorem md_fat_pos_pick_l (h : M.Models ZF) {ω C E X H b k : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (p : Md_fat_pos_d I ω C E X)
    (he : M.MemberSubset H E) (hf : Finite_d I ω H) (bw : M.mem b ω) (kw : M.mem k ω) :
    ∃ n, M.mem n ω ∧ ∃ A, M.Equinumerous I k A ∧ Md_in_block_d I C n A ∧
      M.MemberSubset A X ∧ Md_avoids_d H b A := by
  let K := ZF.modelsKP h
  obtain ⟨U,u⟩ := KP.exists_union K H
  obtain ⟨V,v⟩ := KP.exists_unionOfTwo K U b
  obtain ⟨Y,y⟩ := KP.difference_exists_d K V X
  have w : ∃ n, M.mem n ω ∧ Md_width_d I C Y n k := by
    apply Classical.byContradiction
    intro no
    have yt : Md_thin_d I ω C Y := ⟨k,kw,fun n nw yn => no ⟨n,nw,yn⟩⟩
    obtain ⟨Z,z⟩ := KP.exists_unionOfTwo K Y b
    have bt := md_thin_bdd_l I h hω (C := C) (X := b) ⟨b,bw,fun _ => id⟩
    apply p.2
    refine ⟨H,Z,he,hf,md_thin_union_l I h hω c yt bt z,?_⟩
    intro x xx
    classical
    by_cases xv : M.mem x V
    · exact ((v x).mp xv).elim
        (fun xu => .inr ((u x).mp xu)) (fun xb => .inl ((z x).mpr (.inr xb)))
    · exact .inl ((z x).mpr (.inl ((y x).mpr ⟨xx,xv⟩)))
  obtain ⟨n,nw,hn⟩ := w
  obtain ⟨A,sz,inb,ay⟩ := md_width_exact_l I h hn
  refine ⟨n,nw,A,sz,inb,fun x xa => ((y x).mp (ay x xa)).1,fun x xa => ?_⟩
  have no := ((y x).mp (ay x xa)).2
  exact ⟨fun xb => no ((v x).mpr (.inr xb)),
    fun e eh xe => no ((v x).mpr (.inl ((u x).mpr ⟨e,eh,xe⟩)))⟩

end PseudocompactMAD
