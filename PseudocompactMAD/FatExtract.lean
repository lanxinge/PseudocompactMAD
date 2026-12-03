import PseudocompactMAD.BlockIdeal

/-! # 正交理想的可数合并与胖伪交 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_amalg_pt_d / md_amalg_pt_m[𝒞] (R g x) in M using I :=
  ⟪∃ i A b, Formula.satisfies_orderedPairMem_iff(i, A, R) ∧
    Formula.satisfies_orderedPairMem_iff(i, b, g) ∧ x ∈ A ∧ x ∉ b⟫

/-- 支配每个正交交集的截断列，合并逐行删去有限前缀后的值。 -/
theorem md_orth_amalgam_l (Z : M.Models ZFC) {ω E R : M.Domain}
    (hω : M.IsOmega ω) (small : Md_lt_b_d I ω E)
    (f : M.IsSetFunction I R) (d : M.IsDomainOf I ω R)
    (rows : ∀ i A, M.PairMember I i A R → M.MemberSubset A ω ∧ Md_orth_family_d ω E A) :
    ∃ Q, M.MemberSubset Q ω ∧ Md_orth_family_d ω E Q ∧
      ∀ i A, M.PairMember I i A R → Md_almost_d ω A Q := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨g,gg,sw⟩ := md_row_sweep_l I Z hω small f
  let φ : UnarySchema 2 := {code := closedₛ md_amalg_pt_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push g
  have sat x : φ.denote η x ↔ Md_amalg_pt_d I R g x := readₛ md_amalg_pt_sat_l I ..
  obtain ⟨Q,q⟩ := ZF.separation_exists_d h φ η ω
  have qr x : M.mem x Q ↔ M.mem x ω ∧ Md_amalg_pt_d I R g x := (q x).trans (and_congr_right fun _ => sat x)
  refine ⟨Q,fun x xq => ((qr x).mp xq).1,?_,?_⟩
  · intro e ee
    obtain ⟨k,kw,sk⟩ := sw e ee
    obtain ⟨b,kb,bw⟩ := hω.1.2 k kw
    obtain ⟨Y,yf,yr⟩ := md_finite_range_l I h hω bw f d
    obtain ⟨m,mw,early⟩ := md_finite_meet_bound_l I Z hω yf (X := e) (by
      intro A ay
      obtain ⟨i,_,ia⟩ := (yr A).mp ay
      exact md_orth_symm_l ((rows i A ia).2 e ee))
    refine ⟨m,mw,fun x xq xe => ?_⟩
    obtain ⟨i,A,t,ia,it,xa,np⟩ := ((qr x).mp xq).2
    classical
    by_cases ki : M.mem k i
    · exact (np (sk i A t ki ia it ((rows i A ia).2 e ee) x xa xe)).elim
    · exact early A ((yr A).mpr ⟨i,md_mem_succ_l K hω ((d i).mpr ⟨A,ia⟩) kw kb ki,ia⟩) x xe xa
  · intro i A ia
    obtain ⟨b,bw,ib⟩ := gg.2.2 i ((d i).mpr ⟨A,ia⟩)
    exact ⟨b,bw,fun x xa np => (qr x).mpr ⟨(rows i A ia).1 x xa,i,A,b,ia,ib,xa,np⟩⟩

set_predicate Md_late_width_d / md_late_width_m[𝒞] (ω C Q k) in M using I :=
  ⟪∀ b ∈ ω, ∃ n ∈ ω, b ∈ n ∧ Md_width_d(C, Q, n, k)⟫

theorem md_late_width_trim_l (Z : M.Models ZFC) {ω C P Q k : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C)
    (wide : Md_late_width_d I ω C P k) (s : Md_almost_d ω P Q) :
    Md_late_width_d I ω C Q k := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨d,dw,pq⟩ := s
  obtain ⟨m,mw,away⟩ := md_block_hits_bound_l I Z hω c dw
  intro b bw
  obtain ⟨a,aw,_,_,top⟩ := md_omega_max_l K hω bw mw
  obtain ⟨n,nw,an,V,X,nv,cell,sz⟩ := wide a aw
  obtain ⟨bn,mn⟩ := top n nw an
  refine ⟨n,nw,bn,md_width_in_l I h nv ?_ (fun x xx => ((cell x).mp xx).2) sz⟩
  intro x xx
  obtain ⟨xp,xv⟩ := (cell x).mp xx
  exact pq x xp (away n V nv (md_nat_asymm_l K hω nw mn) x xv)

private set_predicate Md_in_candidate_d / md_in_candidate_m[𝒞] (ω C X k A) in M using I :=
  ⟪A ⊆ X ∧ Formula.satisfies_equinumerous_iff(k, A) ∧ ∃ n ∈ ω, Md_in_block_d(C, n, A)⟫

/-- 每个胖正集在任意晚的块里有整份正交候选。 -/
theorem md_fat_row_l (Z : M.Models ZFC) {ω C E X k : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (small : Md_lt_b_d I ω E) (p : Md_fat_pos_d I ω C E X)
    (kw : M.mem k ω) (ne : ∃ t, M.mem t k) :
    ∃ Y, M.MemberSubset Y X ∧ Md_orth_family_d ω E Y ∧ Md_late_width_d I ω C Y k := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,pw⟩ := ZF.exists_powerSet h X
  let φ : UnarySchema 4 := {
    code := closedₛ md_in_candidate_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push X).push k
  have sat A : φ.denote η A ↔ Md_in_candidate_d I ω C X k A := readₛ md_in_candidate_sat_l I h.1 ..
  obtain ⟨B,b⟩ := ZF.separation_exists_d h φ η P
  have cand A : M.mem A B ↔ Md_in_candidate_d I ω C X k A := by
    exact (b A).trans ⟨fun x => (sat A).mp x.2,fun x => ⟨(pw A).mpr x.1,(sat A).mpr x⟩⟩
  have cb : Md_candidate_d I ω C k B := fun A ab => ((cand A).mp ab).2
  have avoid : Md_avoid_family_d I ω E B := by
    intro H he hf b bw
    obtain ⟨n,nw,A,sz,ina,ax,cut⟩ := md_fat_pos_pick_l I h hω c p he hf bw kw
    exact ⟨A,(cand A).mpr ⟨ax,sz,n,nw,ina⟩,cut⟩
  obtain ⟨Q,_,qo,many⟩ := md_width_extract_l I Z hω c ad small k kw ne B cb avoid
  obtain ⟨Y,y⟩ := KP.intersection_exists_d K Q X
  refine ⟨Y,fun a ay => ((y a).mp ay).2,fun e ee =>
    md_orth_sub_l (qo e ee) (fun a ay => ((y a).mp ay).1) (fun _ => id),?_⟩
  intro j jw
  obtain ⟨n,nw,jn,A,ab,⟨V,nv,av⟩,aq⟩ := many j jw
  obtain ⟨F,f⟩ := ((cand A).mp ab).2.1
  exact ⟨n,nw,jn,md_width_in_l I h nv
    (fun a aa => (y a).mpr ⟨aq a aa,((cand A).mp ab).1 a aa⟩) av ⟨F,f.1⟩⟩

private set_predicate Md_fat_row_code_d / md_fat_row_code_m[𝒞] (ω C E F i Y) in M using I :=
  ⟪∃ X k, Formula.satisfies_orderedPairMem_iff(i, X, F) ∧
    Formula.satisfies_isSuccessor_iff(k, i) ∧ Y ⊆ X ∧
    Md_orth_family_d(ω, E, Y) ∧ Md_late_width_d(ω, C, Y, k)⟫

private set_predicate Md_fat_diag_d / md_fat_diag_m[𝒞] (ω C R Q i A) in M using I :=
  ⟪∃ Y k n, Formula.satisfies_orderedPairMem_iff(i, Y, R) ∧
    Formula.satisfies_isSuccessor_iff(k, i) ∧ n ∈ ω ∧
    Formula.satisfies_equinumerous_iff(k, A) ∧ Md_in_block_d(C, n, A) ∧ A ⊆ Y ∧ A ⊆ Q⟫

/-- 论文引理 2.1 的胖伪交。 -/
theorem md_fat_extract_l (Z : M.Models ZFC) {ω C E F : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (small : Md_lt_b_d I ω E) (f : M.IsSetFunction I F) (d : M.IsDomainOf I ω F)
    (pos : ∀ i X, M.PairMember I i X F → Md_fat_pos_d I ω C E X)
    (nested : ∀ i j X Y, M.mem i j → M.PairMember I i X F → M.PairMember I j Y F → M.MemberSubset Y X) :
    ∃ P, Md_fat_d I ω C P ∧ Md_orth_family_d ω E P ∧
      ∀ i X, M.PairMember I i X F → Md_almost_d ω P X := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 4 := {
    code := closedₛ md_fat_row_code_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push E).push F
  have sat i Y : φ.denote η i Y ↔ Md_fat_row_code_d I ω C E F i Y := readₛ md_fat_row_code_sat_l I h.1 ..
  obtain ⟨_,R,r,rr⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro i iw
    obtain ⟨X,ix⟩ := (d i).mp iw
    obtain ⟨k,ik,kw⟩ := hω.1.2 i iw
    obtain ⟨Y,y,orth,wide⟩ := md_fat_row_l I Z hω c ad small (pos i X ix) kw ⟨i,ik.predecessor_mem⟩
    exact ⟨Y,(sat i Y).mpr ⟨X,k,ix,ik,y,orth,wide⟩⟩)
  have row i Y (iy : M.PairMember I i Y R) := (sat i Y).mp (rr i Y iy)
  obtain ⟨Q,qw,qo,almost⟩ := md_orth_amalgam_l I Z hω small r.1 r.2.1 (by
    intro i Y iy
    obtain ⟨X,k,ix,ik,y,orth,wide⟩ := row i Y iy
    exact ⟨fun a ay => md_support_nat_l I c (pos i X ix).1 a (y a ay),orth⟩)
  let ψ : BinarySchema 4 := {
    code := closedₛ md_fat_diag_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let δ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push R).push Q
  have read i A : ψ.denote δ i A ↔ Md_fat_diag_d I ω C R Q i A := readₛ md_fat_diag_sat_l I h.1 ..
  obtain ⟨_,S,s,ss⟩ := ZFC.collect_choice_l I Z ψ δ ω (by
    intro i iw
    obtain ⟨Y,_,iy⟩ := r.2.2 i iw
    obtain ⟨X,k,ix,ik,y,orth,wide⟩ := row i Y iy
    obtain ⟨A,t⟩ := KP.intersection_exists_d K Y Q
    have sub : Md_almost_d ω Y A := (almost i Y iy).imp fun b hb =>
      ⟨hb.1,fun x xy nx => (t x).mpr ⟨xy,hb.2 x xy nx⟩⟩
    obtain ⟨n,nw,_,w⟩ := md_late_width_trim_l I Z hω c wide sub i iw
    obtain ⟨D,eq,inb,da⟩ := md_width_exact_l I h w
    exact ⟨D,(read i D).mpr ⟨Y,k,n,iy,ik,nw,eq,inb,
      fun x xd => ((t x).mp (da x xd)).1,fun x xd => ((t x).mp (da x xd)).2⟩⟩)
  have pick i A (ia : M.PairMember I i A S) := (read i A).mp (ss i A ia)
  obtain ⟨U,u⟩ := ZF.exists_range_of_setFunction h I s.1 s.2.1
  obtain ⟨P,p⟩ := KP.exists_union K U
  have pq : M.MemberSubset P Q := fun x xp => by
    obtain ⟨A,au,xa⟩ := (p x).mp xp
    obtain ⟨i,ia⟩ := (u A).mp au
    obtain ⟨_,_,_,_,_,_,_,_,_,aq⟩ := pick i A ia
    exact aq x xa
  refine ⟨P,⟨?_,?_⟩,fun e ee => md_orth_sub_l (qo e ee) pq (fun _ => id),?_⟩
  · intro x xp
    obtain ⟨A,au,xa⟩ := (p x).mp xp
    obtain ⟨i,ia⟩ := (u A).mp au
    obtain ⟨_,_,n,_,_,nw,_,⟨V,nv,av⟩,_,_⟩ := pick i A ia
    exact ⟨n,nw,V,nv,av x xa⟩
  · intro k kw
    obtain ⟨A,_,ka⟩ := s.2.2 k kw
    obtain ⟨_,j,n,_,kj,nw,eq,⟨V,nv,av⟩,_,_⟩ := pick k A ka
    obtain ⟨S',s'⟩ := eq
    exact ⟨n,nw,md_width_in_l I h nv (fun x xa => (p x).mpr ⟨A,(u A).mpr ⟨k,ka⟩,xa⟩) av
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xk => (kj x).mpr (.inl xk))) ⟨S',s'.1⟩)⟩
  · intro i X ix
    have iw := (d i).mpr ⟨X,ix⟩
    obtain ⟨D,df,early⟩ := md_finite_range_l I h hω iw s.1 s.2.1
    obtain ⟨n,nw,bd⟩ := md_finite_meet_bound_l I Z hω df (X := ω) (by
      intro A ad
      obtain ⟨j,_,ja⟩ := (early A).mp ad
      obtain ⟨_,_,m,_,_,_,_,⟨V,mv,av⟩,_,_⟩ := pick j A ja
      obtain ⟨n,nw,vn⟩ := (md_bdd_finite_l I h hω (c.block m V mv).1).mpr ((c.block m V mv).2.1)
      exact ⟨n,nw,fun x _ xa => vn x (av x xa)⟩)
    refine ⟨n,nw,fun x xp xn => ?_⟩
    obtain ⟨A,au,xa⟩ := (p x).mp xp
    obtain ⟨j,ja⟩ := (u A).mp au
    obtain ⟨Y,k,m,jy,jk,mw,_,_,ay,aq⟩ := pick j A ja
    obtain ⟨T,q,jt,_,yt,_,_⟩ := row j Y jy
    rcases o.wellOrder.linear.compare j (s.input_mem_of_pairMember ja) i iw with eq | lt | gt
    · have e := h.1.eq_of_same_members j i eq
      subst j
      exact f.2 i T X jt ix ▸ yt x (ay x xa)
    · exact (xn (bd A ((early A).mpr ⟨j,lt,ja⟩) x (qw x (aq x xa)) xa)).elim
    · exact nested i j X T gt ix jt x (yt x (ay x xa))

end PseudocompactMAD
