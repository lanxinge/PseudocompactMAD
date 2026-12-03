import PseudocompactMAD.Lifting

/-! # 模型内的等宽有限候选抽取 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_inc_sets_d / md_inc_sets_m[𝒞] (F j) in M using I :=
  ⟪∀ i ∈ j, ∀ X Y, Formula.satisfies_orderedPairMem_iff(i, X, F) →
    Formula.satisfies_orderedPairMem_iff(j, Y, F) → X ⊆ Y⟫

theorem md_inc_sets_l (h : M.Models ZF) {ω F : M.Domain}
    (hω : M.IsOmega ω) (f : M.IsSetFunction I F) (df : M.IsDomainOf I ω F)
    (step : ∀ i j X Y, M.SuccessorOf j i →
      M.PairMember I i X F → M.PairMember I j Y F → M.MemberSubset X Y) :
    ∀ j, M.mem j ω → Md_inc_sets_d I F j := by
  let φ : UnarySchema 1 := {code := closedₛ md_inc_sets_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have read j : φ.denote η j ↔ Md_inc_sets_d I F j := readₛ md_inc_sets_sat_l I ..
  apply hω.induction (Md_inc_sets_d I F)
  · obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨D,fun j => (d j).trans (and_congr_right fun _ => read j)⟩
  · exact fun z ze i iz => (ze i iz).elim
  · intro i iw ih j ij l lj X Y lx jy
    obtain ⟨U,iu⟩ := (df i).mp iw
    have uy := step i j U Y ij iu jy
    rcases (ij l).mp lj with lt | eq
    · exact fun x xx => uy x (ih l lt X U lx iu x xx)
    · have xu := f.2 i X U (h.1.eq_of_same_members l i eq ▸ lx) iu
      exact xu.symm ▸ uy

theorem md_mem_succ_l (K : M.Models KP) {ω i m b : M.Domain}
    (hω : M.IsOmega ω) (iw : M.mem i ω) (mw : M.mem m ω)
    (s : M.SuccessorOf b m) (n : ¬ M.mem m i) : M.mem i b := by
  rcases (hω.isOrdinal K).wellOrder.linear.compare i iw m mw with eq | lt | gt
  · exact (K.1.eq_of_same_members i m eq).symm ▸ s.predecessor_mem
  · exact (s i).mpr (.inl lt)
  · exact (n gt).elim

private set_predicate Md_width_row_d / md_width_row_m[𝒞] (ω C E B H H' Q) in M using I :=
  ⟪∃ e ∈ E, e ∉ H ∧ (∀ x, x ∈ H' ↔ x ∈ H ∨ Formula.satisfies_extensionalEq_iff_eq(x, e)) ∧
    Q ⊆ ω ∧ Md_many_d(ω, C, B, Q) ∧
    ∀ a ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(a, e) → Md_orth_d(ω, Q, a)⟫

private set_predicate Md_width_move_d / md_width_move_m[𝒞] (ω C E B H H') in M using I :=
  ⟪∃ Q, Md_width_row_d(ω, C, E, B, H, H', Q)⟫

private set_predicate Md_width_read_d / md_width_read_m[𝒞] (ω C E B F i Q) in M using I :=
  ⟪∃ j H H', Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_orderedPairMem_iff(i, H, F) ∧ Formula.satisfies_orderedPairMem_iff(j, H', F) ∧
    Md_width_row_d(ω, C, E, B, H, H', Q)⟫

private set_predicate Md_width_diag_d / md_width_diag_m[𝒞] (ω C B R g i A) in M using I :=
  ⟪A ∈ B ∧ (∃ n ∈ ω, i ∈ n ∧ Md_in_block_d(C, n, A)) ∧
    ∃ Q b, Formula.satisfies_orderedPairMem_iff(i, Q, R) ∧
      Formula.satisfies_orderedPairMem_iff(i, b, g) ∧ A ⊆ Q ∧ ∀ x ∈ A, x ∉ b⟫

/-- 若提升反复产生新异常成员，则对实际行序列同时截断，再逐行取完整候选。 -/
private theorem md_width_step_l (Z : M.Models ZFC) {ω C E n k B : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (small : Md_lt_b_d I ω E) (nw : M.mem n ω) (nk : M.SuccessorOf k n) (ne : ∃ j, M.mem j n)
    (ih : Md_eq_extract_d I ω C E n)
    (cb : Md_candidate_d I ω C k B) (avoid : Md_avoid_family_d I ω E B) :
    ∃ Q, M.MemberSubset Q ω ∧ Md_orth_family_d ω E Q ∧ Md_many_d I ω C B Q := by
  apply Classical.byContradiction
  intro no
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := ZF.exists_powerSet h E
  let η := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push E).push B
  let ψ : UnarySchema 1 := {code := closedₛ finite_m 𝒞 (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have finread H : ψ.denote ρ H ↔ Finite_d I ω H := readₛ finite_sat_l I h.1 ..
  obtain ⟨U,u⟩ := ZF.separation_exists_d h ψ ρ P
  have state H : M.mem H U ↔ M.MemberSubset H E ∧ Finite_d I ω H :=
    (u H).trans (and_congr (p H) (finread H))
  let φ : BinarySchema 4 := {
    code := closedₛ md_width_move_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat H H' : φ.denote η H H' ↔ Md_width_move_d I ω C E B H H' := readₛ md_width_move_sat_l I h.1 ..
  obtain ⟨M₀,m₀,ms⟩ := ZFC.uniformize_formula_l I Z φ η (X := U) (Y := U) (by
    intro H hu
    obtain ⟨he,hf⟩ := (state H).mp hu
    obtain ⟨e,Q,ee,eh,qw,qm,qa⟩ := (md_lift_row_l I Z hω c ad nw nk ne ih cb avoid he hf).resolve_left no
    obtain ⟨H',ins⟩ := KP.exists_insert K H e
    refine ⟨H',(state H').mpr ⟨?_,ZF.finite_insert_l I h hω hf ins⟩,
      (sat H H').mpr ⟨Q,e,ee,eh,ins,qw,qm,qa⟩⟩
    exact fun x hx => ((ins x).mp hx).elim (he x) (fun eq => eq.symm ▸ ee))
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨F,f,_,fs⟩ := ZFC.iterate_l I h hω m₀
    ((state z).mpr ⟨fun x xz => (ze x xz).elim,ZF.finite_empty_l I h hω ze⟩)
  have row {i j H H'} (ij : M.SuccessorOf j i) (ih : M.PairMember I i H F) (jh : M.PairMember I j H' F) :=
    (sat H H').mp (ms H H' (fs i j H H' ij ih jh))
  have inc := md_inc_sets_l I h hω f.1 f.2.1 (fun i j H H' ij ih jh => by
    obtain ⟨_,e,_,_,ins,_⟩ := row ij ih jh
    exact fun x hx => (ins x).mpr (.inl hx))
  let χ : BinarySchema 5 := {
    code := closedₛ md_width_read_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have saved i Q : χ.denote (η.push F) i Q ↔ Md_width_read_d I ω C E B F i Q :=
    readₛ md_width_read_sat_l I h.1 ..
  obtain ⟨_,R,r,rr⟩ := ZFC.collect_choice_l I Z χ (η.push F) ω (by
    intro i iw
    obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
    obtain ⟨H,_,ih⟩ := f.2.2 i iw
    obtain ⟨H',_,jh⟩ := f.2.2 j jw
    exact (row ij ih jh).imp fun Q hQ => (saved i Q).mpr ⟨j,H,H',ij,ih,jh,hQ⟩)
  have read i Q (iq : M.PairMember I i Q R) := (saved i Q).mp (rr i Q iq)
  have late e : ∃ j, M.mem j ω ∧ ∀ i Q, M.mem j i → M.PairMember I i Q R →
      M.mem e E → Md_orth_d ω Q e := by
    classical
    by_cases once : ∃ j H, M.PairMember I j H F ∧ M.mem e H
    · obtain ⟨j,S,js,es⟩ := once
      refine ⟨j,f.input_mem_of_pairMember js,fun i Q ji iq ee => ?_⟩
      obtain ⟨k,H,H',ik,ih,_,a,_,ah,_,_,_,orth⟩ := read i Q iq
      have eh := inc i (r.input_mem_of_pairMember iq) j ji S H js ih e es
      exact orth e ee (fun e => ah (e ▸ eh))
    · refine ⟨z,zw,fun i Q _ iq ee => ?_⟩
      obtain ⟨k,H,H',ik,ih,kh,a,_,ah,ins,_,_,orth⟩ := read i Q iq
      exact orth e ee (fun eq => once ⟨k,H',kh,(ins e).mpr (.inr eq)⟩)
  obtain ⟨g,gg,sweep⟩ := md_row_sweep_l I Z hω small r.1
  let θ : BinarySchema 5 := {
    code := closedₛ md_width_diag_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let τ := ((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push B).push R).push g
  have diag i A : θ.denote τ i A ↔ Md_width_diag_d I ω C B R g i A := readₛ md_width_diag_sat_l I ..
  obtain ⟨_,S,s,ss⟩ := ZFC.collect_choice_l I Z θ τ ω (by
    intro i iw
    obtain ⟨Q,_,iq⟩ := r.2.2 i iw
    obtain ⟨b,bw,ib⟩ := gg.2.2 i iw
    obtain ⟨m,mw,avoid⟩ := md_block_hits_bound_l I Z hω c bw
    obtain ⟨a,aw,_,_,max⟩ := md_omega_max_l K hω iw mw
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,many,_⟩ := read i Q iq
    obtain ⟨n,nw,an,A,ab,⟨V,nv,av⟩,aq⟩ := many a aw
    have hl := max n nw an
    exact ⟨A,(diag i A).mpr ⟨ab,⟨n,nw,hl.1,V,nv,av⟩,Q,b,iq,ib,aq,
      fun x xa => avoid n V nv (md_nat_asymm_l K hω nw hl.2) x (av x xa)⟩⟩)
  have chosen i A (ia : M.PairMember I i A S) := (diag i A).mp (ss i A ia)
  obtain ⟨Y,y⟩ := ZF.exists_range_of_setFunction h I s.1 s.2.1
  obtain ⟨Q,q⟩ := KP.exists_union K Y
  have sub {A} (ay : M.mem A Y) : M.MemberSubset A ω := by
    obtain ⟨i,ia⟩ := (y A).mp ay
    obtain ⟨n,_,_,V,nv,av⟩ := (chosen i A ia).2.1
    exact fun x xa => (c.block n V nv).1 x (av x xa)
  apply no
  refine ⟨Q,fun x xq => ((q x).mp xq).elim fun A a => sub a.1 x a.2,?_,?_⟩
  · intro e ee
    obtain ⟨j,jw,orth⟩ := late e
    obtain ⟨k,kw,sw⟩ := sweep e ee
    obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω jw kw
    obtain ⟨b,mb,bw⟩ := hω.1.2 m mw
    obtain ⟨D,df,dr⟩ := md_finite_range_l I h hω bw s.1 s.2.1
    obtain ⟨d,dw,db⟩ := md_finite_meet_bound_l I Z hω df (X := ω) (by
      intro A ad
      obtain ⟨i,_,ia⟩ := (dr A).mp ad
      obtain ⟨n,_,_,V,nv,av⟩ := (chosen i A ia).2.1
      obtain ⟨e,ew,ve⟩ := (md_bdd_finite_l I h hω (c.block n V nv).1).mpr (c.block n V nv).2.1
      exact ⟨e,ew,fun x _ xa => ve x (av x xa)⟩)
    refine ⟨d,dw,fun x xq xe => ?_⟩
    obtain ⟨A,ay,xa⟩ := (q x).mp xq
    obtain ⟨i,ia⟩ := (y A).mp ay
    have iw := s.input_mem_of_pairMember ia
    classical
    by_cases mi : M.mem m i
    · obtain ⟨ji,ki⟩ := top i iw mi
      obtain ⟨U,b,iu,ib,au,avoid⟩ := (chosen i A ia).2.2
      exact (avoid x xa (sw i U b ki iu ib (orth i U ji iu ee) x (au x xa) xe)).elim
    · exact db A ((dr A).mpr ⟨i,md_mem_succ_l K hω iw mw mb mi,ia⟩) x (sub ay x xa) xa
  · intro i iw
    obtain ⟨A,_,ia⟩ := s.2.2 i iw
    obtain ⟨ab,⟨n,nw,ni,inside⟩,_⟩ := chosen i A ia
    exact ⟨n,nw,ni,A,ab,inside,fun x xa => (q x).mpr ⟨A,(y A).mpr ⟨i,ia⟩,xa⟩⟩

/-- 论文引理 2.2，对所有内部正有限宽度同时成立。 -/
theorem md_width_extract_l (Z : M.Models ZFC) {ω C E : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (small : Md_lt_b_d I ω E) :
    ∀ k, M.mem k ω → Md_eq_extract_d I ω C E k := by
  let h := ZFC.models_zf_l Z
  let φ : UnarySchema 3 := {code := closedₛ md_eq_extract_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push E
  have sat k : φ.denote η k ↔ Md_eq_extract_d I ω C E k := readₛ md_eq_extract_sat_l I h.1 ..
  apply hω.induction (Md_eq_extract_d I ω C E)
  · obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨D,fun k => (d k).trans (and_congr_right fun _ => sat k)⟩
  · exact fun z ze ⟨t,tz⟩ => (ze t tz).elim
  · intro n nw ih k nk
    classical
    by_cases ne : ∃ j, M.mem j n
    · exact fun _ B cb avoid => md_width_step_l I Z hω c ad small nw nk ne ih cb avoid
    · exact md_width_one_l I Z hω c ad small (fun x hx => ne ⟨x,hx⟩) nk

end PseudocompactMAD
