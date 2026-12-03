import PseudocompactMAD.Bounding

/-! # 界数以下的单集正交抽取 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_meet_cof_d / md_meet_cof_m (ω X e) in M :=
  ⟪∀ b ∈ ω, ∃ x ∈ X, x ∈ e ∧ b ∈ x⟫

/-- 正集不能被有限个成员和一个自然数初段盖住。 -/
set_predicate Md_pos_d / md_pos_m[𝒞] (ω E X) in M using I :=
  ⟪∀ H, H ⊆ E → Finite_d(ω, H) → ∀ b ∈ ω,
    ∃ x ∈ X, b ∈ x ∧ (∀ e ∈ H, ¬ x ∈ e)⟫

theorem md_meet_cof_iff_l (K : M.Models KP) {ω X e : M.Domain}
    (hω : M.IsOmega ω) (xw : M.MemberSubset X ω) :
    Md_meet_cof_d ω X e ↔ ¬ Md_orth_d ω X e := by
  obtain ⟨V,v⟩ := KP.intersection_exists_d K X e
  have vw : M.MemberSubset V ω := fun x xv => xw x ((v x).mp xv).1
  have meet : Md_meet_cof_d ω X e ↔ Md_cof_d ω V :=
    ⟨fun a => ⟨vw,fun b bw => (a b bw).imp fun x hx => ⟨(v x).mpr ⟨hx.1,hx.2.1⟩,hx.2.2⟩⟩,
      fun a b bw => (a.2 b bw).imp fun x hx => ⟨((v x).mp hx.1).1,((v x).mp hx.1).2,hx.2⟩⟩
  have bound : Md_bdd_d ω V ↔ Md_orth_d ω X e :=
    ⟨fun ⟨b,bw,hb⟩ => ⟨b,bw,fun x xx xe => hb x ((v x).mpr ⟨xx,xe⟩)⟩,
      fun ⟨b,bw,hb⟩ => ⟨b,bw,fun x xv => hb x ((v x).mp xv).1 ((v x).mp xv).2⟩⟩
  exact meet.trans ((md_cof_iff_l K hω vw).trans (not_congr bound))

theorem md_nat_asymm_l (K : M.Models KP) {ω a b : M.Domain} (hω : M.IsOmega ω)
    (bw : M.mem b ω) (ab : M.mem a b) : ¬ M.mem b a :=
  fun ba => KP.mem_irrefl_d K b ((hω.members_areOrdinals K b bw).transitive a ab b ba)

/-- 单射编号中一个指定值至多在一个位置出现。 -/
theorem md_value_late_l (K : M.Models KP) {ω F e : M.Domain}
    (hω : M.IsOmega ω) (d : M.IsDomainOf I ω F) (inj : M.IsSetInjective I F) :
    ∃ k, M.mem k ω ∧ ∀ i, M.mem k i → ¬ M.PairMember I i e F := by
  classical
  by_cases hit : ∃ k, M.PairMember I k e F
  · obtain ⟨k,ke⟩ := hit
    exact ⟨k,(d k).mpr ⟨e,ke⟩,fun i ki ie => KP.mem_irrefl_d K k (inj i k e ie ke ▸ ki)⟩
  · obtain ⟨z,_,zw⟩ := hω.1.1
    exact ⟨z,zw,fun i _ ie => hit ⟨i,ie⟩⟩

private set_predicate Md_trim_pt_d / md_trim_pt_m[𝒞] (F i x) in M using I :=
  ⟪(∃ a, Formula.satisfies_orderedPairMem_iff(i, a, F) ∧ x ∈ a) ∧
    ∀ j ∈ i, ∀ a, Formula.satisfies_orderedPairMem_iff(j, a, F) → ¬ x ∈ a⟫

private set_predicate Md_trim_row_d / md_trim_row_m[𝒞] (F V i Q) in M using I :=
  ⟪∀ x, x ∈ Q ↔ x ∈ V ∧ Md_trim_pt_d(F, i, x)⟫

private set_predicate Md_trim_pick_d / md_trim_pick_m[𝒞] (R g n x) in M using I :=
  ⟪∃ Q b, Formula.satisfies_orderedPairMem_iff(n, Q, R) ∧
    Formula.satisfies_orderedPairMem_iff(n, b, g) ∧ x ∈ Q ∧ b ∈ x ∧ n ∈ x⟫

/-- 论文引理 2.2 的单集步骤。先去除有限个无限交，或从互异成员编号后按界数对角。 -/
theorem md_orth_extract_l (Z : M.Models ZFC) {ω E V : M.Domain}
    (hω : M.IsOmega ω) (ad : Co_ad_family0_d ω E) (small : Md_lt_b_d I ω E)
    (vw : M.MemberSubset V ω) (pos : Md_pos_d I ω E V) :
    ∃ Q, M.MemberSubset Q V ∧ Md_cof_d ω Q ∧ Md_orth_family_d ω E Q := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : UnarySchema 2 := {code := closedₛ md_meet_cof_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push V
  have sat a : φ.denote η a ↔ Md_meet_cof_d ω V a := readₛ md_meet_cof_sat_l ..
  obtain ⟨H,q⟩ := ZF.separation_exists_d h φ η E
  have meet a : M.mem a H ↔ M.mem a E ∧ Md_meet_cof_d ω V a :=
    (q a).trans (and_congr_right fun _ => sat a)
  by_cases fin : Finite_d I ω H
  · obtain ⟨U,u⟩ := KP.exists_union K H
    obtain ⟨Q,r⟩ := KP.difference_exists_d K U V
    have sub : M.MemberSubset Q V := fun x xq => ((r x).mp xq).1
    refine ⟨Q,sub,⟨fun x xq => vw x (sub x xq),?_⟩,?_⟩
    · intro b bw
      obtain ⟨x,xv,bx,away⟩ := pos H (fun a ah => ((meet a).mp ah).1) fin b bw
      exact ⟨x,(r x).mpr ⟨xv,fun xu => ((u x).mp xu).elim fun a ha => away a ha.1 ha.2⟩,bx⟩
    · intro e ee
      by_cases he : M.mem e H
      · obtain ⟨z,_,zw⟩ := hω.1.1
        exact ⟨z,zw,fun x xq xe => (((r x).mp xq).2 ((u x).mpr ⟨e,he,xe⟩)).elim⟩
      · have no : ¬ Md_meet_cof_d ω V e := fun me => he ((meet e).mpr ⟨ee,me⟩)
        exact md_orth_sub_l (Classical.byContradiction fun notOrth =>
          no ((md_meet_cof_iff_l K hω vw).mpr notOrth)) sub (fun _ => id)
  · obtain ⟨F,f⟩ := md_omega_in_l I Z hω fin
    obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
    let ψ : BinarySchema 2 := {code := closedₛ md_trim_row_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
    let ξ := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push V
    have read i Q : ψ.denote ξ i Q ↔ Md_trim_row_d I F V i Q := readₛ md_trim_row_sat_l I ..
    obtain ⟨R,r,rows⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ ξ (source := ω) (target := P)
      (fun i _ => by
        let ψ₀ : UnarySchema 2 := {code := closedₛ md_trim_pt_m 𝒞 (.bound 2) (.bound 1) .newest}
        let ξ₀ := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push i
        have sr x : ψ₀.denote ξ₀ x ↔ Md_trim_pt_d I F i x := readₛ md_trim_pt_sat_l I ..
        obtain ⟨T,t⟩ := ZF.separation_exists_d h ψ₀ ξ₀ V
        exact ⟨T,(read i T).mpr fun x => (t x).trans (and_congr_right fun _ => sr x)⟩)
      (fun i _ Q Q' a b => h.1.eq_of_same_members Q Q' fun x => ((read i Q).mp a x).trans (((read i Q').mp b x).symm))
      (fun i Q _ iq => (p Q).mpr fun x xq => vw x (((read i Q).mp iq x).mp xq).1)
    have row i Q (iq : M.PairMember I i Q R) := (read i Q).mp ((rows i Q).mp iq).2
    have rowcof {i Q} (iq : M.PairMember I i Q R) : Md_cof_d ω Q := by
      have iw := r.input_mem_of_pairMember iq
      obtain ⟨a,ah,ia⟩ := f.1.2.2 i iw
      obtain ⟨A,fin,old⟩ := md_finite_range_l I h hω iw f.1.1 f.1.2.1
      obtain ⟨d,dw,avoid⟩ := md_finite_meet_bound_l I Z hω fin (X := a) (by
        intro b ba
        obtain ⟨j,ji,jb⟩ := (old b).mp ba
        exact ad.2 a ((meet a).mp ah).1 b ((meet b).mp (f.1.output_mem_of_pairMember jb)).1
          (fun eq => KP.mem_irrefl_d K i (f.2 j i a (eq.symm ▸ jb) ia ▸ ji)))
      refine ⟨(p Q).mp (r.output_mem_of_pairMember iq),fun b bw => ?_⟩
      obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω dw bw
      obtain ⟨x,xv,xa,mx⟩ := ((meet a).mp ah).2 m mw
      obtain ⟨dx,bx⟩ := top x (vw x xv) mx
      refine ⟨x,(row i Q iq x).mpr ⟨xv,⟨a,ia,xa⟩,?_⟩,bx⟩
      exact fun j ji b jb xb => md_nat_asymm_l K hω (vw x xv) dx
        (avoid b ((old b).mpr ⟨j,ji,jb⟩) x xa xb)
    obtain ⟨g,gg,dom⟩ := md_row_sweep_l I Z hω small r.1
    let χ : BinarySchema 2 := {code := closedₛ md_trim_pick_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
    let δ := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push g
    have readpick i x : χ.denote δ i x ↔ Md_trim_pick_d I R g i x := readₛ md_trim_pick_sat_l I ..
    obtain ⟨S,s,sp⟩ := ZFC.uniformize_formula_l I Z χ δ (X := ω) (Y := ω) (by
      intro i iw
      obtain ⟨Q,_,iq⟩ := r.2.2 i iw
      obtain ⟨b,bw,ib⟩ := gg.2.2 i iw
      obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω bw iw
      obtain ⟨x,xq,mx⟩ := (rowcof iq).2 m mw
      have xw := (rowcof iq).1 x xq
      obtain ⟨bx,ix⟩ := top x xw mx
      exact ⟨x,xw,(readpick i x).mpr ⟨Q,b,iq,ib,xq,bx,ix⟩⟩)
    have pick i x (ix : M.PairMember I i x S) := (readpick i x).mp (sp i x ix)
    obtain ⟨Q,pq⟩ := ZF.exists_range_of_setFunction h I s.1 s.2.1
    have sub : M.MemberSubset Q V := fun x xq => by
      obtain ⟨i,ix⟩ := (pq x).mp xq
      obtain ⟨T,b,it,ib,xt,_,_⟩ := pick i x ix
      exact ((row i T it x).mp xt).1
    refine ⟨Q,sub,⟨fun x xq => vw x (sub x xq),fun i iw => ?_⟩,?_⟩
    · obtain ⟨x,_,ix⟩ := s.2.2 i iw
      obtain ⟨_,_,_,_,_,_,lt⟩ := pick i x ix
      exact ⟨x,(pq x).mpr ⟨i,ix⟩,lt⟩
    · intro e ee
      obtain ⟨k,kw,avoid⟩ := dom e ee
      obtain ⟨j,jw,late⟩ := md_value_late_l I K hω f.1.2.1 f.2 (e := e)
      obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω kw jw
      obtain ⟨m',mm,mw'⟩ := hω.1.2 m mw
      obtain ⟨A,fin,early⟩ := md_finite_range_l I h hω mw' s.1 s.2.1
      have aw : M.MemberSubset A ω := fun x xa => ((early x).mp xa).elim fun i hi => s.output_mem_of_pairMember hi.2
      obtain ⟨d,dw,dBound⟩ := (md_bdd_finite_l I h hω aw).mpr fin
      refine ⟨d,dw,fun x xq xe => ?_⟩
      obtain ⟨i,ix⟩ := (pq x).mp xq
      have iw := s.input_mem_of_pairMember ix
      by_cases mi : M.mem m i
      · obtain ⟨ki,ji⟩ := top i iw mi
        obtain ⟨T,b,it,ib,xt,bx,_⟩ := pick i x ix
        obtain ⟨a,ah,ia⟩ := f.1.2.2 i iw
        have ort := md_orth_sub_l (ad.2 a ((meet a).mp ah).1 e ee
          (fun eq => late i ji (eq ▸ ia))) (fun y yt => by
            obtain ⟨a',ia',ya'⟩ := ((row i T it y).mp yt).2.1
            exact f.1.1.2 i a' a ia' ia ▸ ya') (fun _ => id)
        exact (md_nat_asymm_l K hω (vw x (sub x xq)) bx (avoid i T b ki it ib ort x xt xe)).elim
      · have im : M.mem i m' := by
          rcases o.wellOrder.linear.compare i iw m mw with eq | lt | gt
          · exact (h.1.eq_of_same_members i m eq).symm ▸ mm.predecessor_mem
          · exact (mm i).mpr (.inl lt)
          · exact (mi gt).elim
        exact dBound x ((early x).mpr ⟨i,im,ix⟩)

end PseudocompactMAD
