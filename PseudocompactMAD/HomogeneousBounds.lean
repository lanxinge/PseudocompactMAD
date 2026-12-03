import PseudocompactMAD.HomogeneousRows
import PseudocompactMAD.IncreasingFamily

/-! # 有限位置前缀的同步截断 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_nat_add_l (h : M.Models ZF) {ω k t : M.Domain} (hω : M.IsOmega ω)
    (kw : M.mem k ω) (tw : M.mem t ω) :
    ∃ l, M.mem l ω ∧ M.IsOrdinalAddition I l k t :=
  (ZF.ordinalAddition_existsUnique h I k ((hω.isOrdinal (ZF.modelsKP h)).mem tw)).imp fun _ a =>
    ⟨ZF.ordinalAddition_mem_omega h I hω kw tw a.1,a.1⟩

set_predicate Md_window_cut_d / md_window_cut_m[𝒞] (ω A G E U d k b) in M using I :=
  ⟪∃ m, Formula.satisfies_isOrdinalAddition_iff(m,k,k) ∧
    ∀ r n l j, b ∈ r → Formula.satisfies_orderedPairMem_iff(r,n,U) →
      (l ∈ m ∨ Formula.satisfies_extensionalEq_iff_eq(l,m)) →
      Formula.satisfies_orderedPairMem_iff(l,j,E) →
      ∃ x, Md_chart_at_d(G,n,j,x) ∧ (x ∈ d ↔ Md_chart_eps_d(ω,A,G,d,j))⟫

private set_predicate Md_window_col_d / md_window_col_m[𝒞] (ω A G E U d f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,ω,ω) ∧
    ∀ k b, Formula.satisfies_orderedPairMem_iff(k,b,f) → Md_window_cut_d(ω,A,G,E,U,d,k,b)⟫

/-- 每个 d 在前 2k+1 个位置的稳定性归并为一个秩截断，再用 b 同时支配这族截断函数。 -/
theorem md_window_bounds_l (Z : M.Models ZFC) {ω A G E U D : M.Domain} (hω : M.IsOmega ω)
    (e : Md_nat_inc_d I ω E) (u : Md_nat_inc_d I ω U)
    (ua : ∀ r n, M.PairMember I r n U → M.mem n A)
    (stable : ∀ d, M.mem d D → ∀ j, M.mem j ω → ∃ b, M.mem b ω ∧ Md_chart_stable_d I ω A G d j b)
    (small : Md_lt_b_d I ω D) :
    ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ d, M.mem d D → ∃ f,
      Md_events_d I ω f g ∧ M.IsSetFunctionFromTo I f ω ω ∧
      ∀ k b, M.PairMember I k b f → Md_window_cut_d I ω A G E U d k b := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 5 := {
    code := closedₛ md_window_col_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A |>.push G |>.push E |>.push U
  have col d f : φ.denote η d f ↔ Md_window_col_d I ω A G E U d f := readₛ md_window_col_sat_l I h.1 ..
  obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro d dd
    let ψ : BinarySchema 4 := {
      code := closedₛ md_chart_stable_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    let ρ := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push G |>.push d
    have sat j b : ψ.denote ρ j b ↔ Md_chart_stable_d I ω A G d j b := readₛ md_chart_stable_sat_l I ..
    obtain ⟨W,w,rw⟩ := ZFC.uniformize_formula_l I Z ψ ρ (X := ω) (Y := ω) (fun j jw =>
      (stable d dd j jw).imp fun b a => ⟨a.1,(sat j b).mpr a.2⟩)
    obtain ⟨P,p,rp⟩ := ZF.exists_compositionFunction h I e.1 w
    let χ : BinarySchema 6 := {
      code := closedₛ md_window_cut_m 𝒞
        (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have cut k b : χ.denote (η.push d) k b ↔ Md_window_cut_d I ω A G E U d k b :=
      readₛ md_window_cut_sat_l I h.1 ..
    obtain ⟨F,f,rf⟩ := ZFC.uniformize_formula_l I Z χ (η.push d) (X := ω) (Y := ω) (by
      intro k kw
      obtain ⟨m,mw,km⟩ := md_nat_add_l I h hω kw kw
      obtain ⟨s,ms,sw⟩ := hω.1.2 m mw
      obtain ⟨H,fin,hH⟩ := md_finite_range_l I h hω sw p.1 p.2.1
      have hw : M.MemberSubset H ω := fun x xH => ((hH x).mp xH).elim fun l a =>
        p.output_mem_of_pairMember a.2
      obtain ⟨b,bw,hb⟩ := (md_bdd_finite_l I h hω hw).mpr fin
      obtain ⟨r₀,n₀,rn,bn⟩ := md_nat_inc_cof_l I h hω u bw
      refine ⟨r₀,u.1.input_mem_of_pairMember rn,(cut k r₀).mpr ⟨m,km,?_⟩⟩
      intro r n l j r₀r rN lm lj
      obtain ⟨a,_,ja⟩ := w.2.2 j (e.1.output_mem_of_pairMember lj)
      have ls : M.mem l s := by
        rcases lm with lm | rfl
        · exact (ms l).mpr (.inl lm)
        · exact ms.predecessor_mem
      have ab := hb a ((hH a).mpr ⟨l,ls,(rp l a).mpr ⟨e.1.input_mem_of_pairMember lj,j,lj,ja⟩⟩)
      have nw := u.1.output_mem_of_pairMember rN
      have bN := (o.mem nw).transitive n₀ (u.2 r₀ r n₀ n r₀r rn rN) b bn
      exact (sat j a).mp (rw j a ja) n (ua r n rN) ((o.mem nw).transitive b bN a ab))
    exact ⟨F,(col d F).mpr ⟨f,fun k b kb => (cut k b).mp (rf k b kb)⟩⟩)
  obtain ⟨S,s,sd⟩ := md_range_card_l I Z t.1 t.2.1
  obtain ⟨g,gf,dom⟩ := small S sd (fun f fs => ((s f).mp fs).elim fun d df => ((col d f).mp (rt d f df)).1)
  exact ⟨g,gf,fun d dd => (t.2.2 d dd).imp fun f a => ⟨dom f ((s f).mpr ⟨d,a.2⟩),(col d f).mp (rt d f a.2)⟩⟩

end PseudocompactMAD
