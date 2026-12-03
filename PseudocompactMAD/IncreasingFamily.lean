import PseudocompactMAD.SplittingNumber

/-! # 实际严格递增函数及界数见证的递增化 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_nat_inc_d / md_nat_inc_m[𝒞] (ω f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,ω,ω) ∧
    ∀ i j x y, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,x,f) →
      Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫

theorem md_nat_inc_le_l (K : M.Models KP) {ω f i j x y : M.Domain} (hω : M.IsOmega ω)
    (g : Md_nat_inc_d I ω f) (ij : M.MemberSubset i j)
    (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) : M.MemberSubset x y := by
  let o := hω.isOrdinal K
  have iw := g.1.input_mem_of_pairMember ix
  have jw := g.1.input_mem_of_pairMember jy
  rcases o.wellOrder.linear.compare i iw j jw with e | lt | gt
  · have e' := K.1.eq_of_same_members i j e
    exact (g.1.1.2 j x y (e' ▸ ix) jy) ▸ fun _ => id
  · exact (o.mem (g.1.output_mem_of_pairMember jy)).transitive x (g.2 i j x y lt ix jy)
  · exact (KP.mem_irrefl_d K j (ij j gt)).elim

theorem md_nat_inc_inj_l (K : M.Models KP) {ω f : M.Domain} (hω : M.IsOmega ω)
    (g : Md_nat_inc_d I ω f) : M.IsSetInjective I f := by
  intro i j x ix jx
  let o := hω.isOrdinal K
  rcases o.wellOrder.linear.compare i (g.1.input_mem_of_pairMember ix) j (g.1.input_mem_of_pairMember jx) with e | ij | ji
  · exact K.1.eq_of_same_members i j e
  · exact (KP.mem_irrefl_d K x (g.2 i j x x ij ix jx)).elim
  · exact (KP.mem_irrefl_d K x (g.2 j i x x ji jx ix)).elim

theorem md_nat_inc_cof_l (h : M.Models ZF) {ω f b : M.Domain} (hω : M.IsOmega ω)
    (g : Md_nat_inc_d I ω f) (bw : M.mem b ω) :
    ∃ i x, M.PairMember I i x f ∧ M.mem b x := by
  let K := ZF.modelsKP h
  apply Classical.byContradiction
  intro no
  obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
  apply ZF.omega_not_le_finite_l I h hω s sw
  refine ⟨f,⟨g.1.1,g.1.2.1,fun i iw => (g.1.2.2 i iw).imp fun x a => ⟨
    md_mem_succ_l K hω a.1 bw bs (fun bx => no ⟨i,x,a.2,bx⟩),a.2⟩⟩,?_⟩
  exact md_nat_inc_inj_l I K hω g

private set_predicate Md_major_edge_d / md_major_edge_m[𝒞] (f p) in M using I :=
  ⟪∃ i n, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,n) ∧ i ∈ n ∧
    ∃ x, Formula.satisfies_orderedPairMem_iff(i,x,f) ∧ x ∈ n⟫

set_predicate Md_nat_major_d / md_nat_major_m[𝒞] (ω f g) in M using I :=
  ⟪Md_nat_inc_d(ω,g) ∧ ∀ i x y,
    Formula.satisfies_orderedPairMem_iff(i,x,f) → Formula.satisfies_orderedPairMem_iff(i,y,g) → i ∈ y ∧ x ∈ y⟫

/-- 在共尾行上取递增对角，逐点严格支配原函数及自然数恒同函数。 -/
theorem md_nat_major_l (Z : M.Models ZFC) {ω f : M.Domain}
    (hω : M.IsOmega ω) (f₀ : M.IsSetFunctionFromTo I f ω ω) :
    ∃ g, Md_nat_major_d I ω f g := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 1 := {code := closedₛ md_major_edge_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat t : φ.denote η t ↔ Md_major_edge_d I f t := readₛ md_major_edge_sat_l I ..
  obtain ⟨R,r⟩ := ZF.separation_exists_d h φ η P
  obtain ⟨G,_,g,_,_,read,inc⟩ := md_diagonal_l I Z hω (R := R) (by
    intro i iw b bw
    obtain ⟨x,xw,ix⟩ := f₀.2.2 i iw
    obtain ⟨t,tw,_,_,cut⟩ := md_omega_max_l K hω iw xw
    obtain ⟨s,sw,_,_,top⟩ := md_omega_max_l K hω bw tw
    obtain ⟨n,sn,nw⟩ := hω.1.2 s sw
    obtain ⟨bn,tn⟩ := top n nw sn.predecessor_mem
    obtain ⟨in',xn⟩ := cut n nw tn
    obtain ⟨q,iq⟩ := I.total i n
    exact ⟨n,nw,bn,q,iq,(r q).mpr ⟨(p q).mpr ⟨i,iw,n,nw,iq⟩,(sat q).mpr ⟨i,n,iq,in',x,ix,xn⟩⟩⟩)
  refine ⟨G,⟨g,inc⟩,fun i x y ix iy => ?_⟩
  obtain ⟨p,c,pr⟩ := read i y iy
  obtain ⟨j,z,d,jz,u,ju,uz⟩ := (sat p).mp ((r p).mp pr).2
  obtain ⟨rfl,rfl⟩ := I.injective c d
  exact ⟨jz,(f₀.1.2 _ _ _ ju ix) ▸ uz⟩

/-- 用界数见证逐点递增化，所得实际像族仍然无界。 -/
theorem md_inc_unbounded_l (Z : M.Models ZFC) {ω b : M.Domain}
    (hω : M.IsOmega ω) (bn : Md_bnumber_d I ω b) :
    ∃ Q, M.CardinalLessOrEqual I Q b ∧ (∀ q, M.mem q Q → Md_nat_inc_d I ω q) ∧ ¬ Md_bbound_d I ω Q := by
  let h := ZFC.models_zf_l Z
  let o := hω.isOrdinal (ZF.modelsKP h)
  obtain ⟨A,a,no,card⟩ := bn.2.1
  let φ : BinarySchema 1 := {code := closedₛ md_nat_major_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat f g : φ.denote η f g ↔ Md_nat_major_d I ω f g := readₛ md_nat_major_sat_l I h.1 ..
  obtain ⟨_,F,f,read⟩ := ZFC.collect_choice_l I Z φ η A (fun g ga =>
    (md_nat_major_l I Z hω (a g ga)).imp fun p hp => (sat g p).mpr hp)
  obtain ⟨Q,q,qa⟩ := md_range_card_l I Z f.1 f.2.1
  refine ⟨Q,md_le_trans_l I h qa ((card.symm h I).imp fun _ b => b.1),
    fun p pq => ((q p).mp pq).elim fun g gp => ((sat g p).mp (read g p gp)).1,?_⟩
  rintro ⟨g,gg,bound⟩
  apply no
  refine ⟨g,gg,fun e ea => ?_⟩
  obtain ⟨p,_,ep⟩ := f.2.2 e ea
  have major := (sat e p).mp (read e p ep)
  obtain ⟨t,tw,cut⟩ := bound p ((q p).mpr ⟨e,ep⟩)
  refine ⟨t,tw,fun n nw tn x y nx ny z xz => ?_⟩
  obtain ⟨u,uw,nu⟩ := major.1.1.2.2 n nw
  exact cut n nw tn u y nu ny z ((o.mem uw).transitive x (major.2 n x u nx nu).2 z xz)

end PseudocompactMAD
