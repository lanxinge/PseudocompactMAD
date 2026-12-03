import PseudocompactMAD.Walk

/-! # 在共同块指标域上实际选点 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_nested_d / md_nested_m[𝒞] (H j) in M using I :=
  ⟪∀ i ∈ j, ∀ P Q, Formula.satisfies_orderedPairMem_iff(i, P, H) →
    Formula.satisfies_orderedPairMem_iff(j, Q, H) → Q ⊆ P⟫

/-- 后继层逐步收缩，因而模型内部任意后层的储池都包含在先前储池中。 -/
theorem md_nested_l (h : M.Models ZF) {ω H : M.Domain} (hω : M.IsOmega ω)
    (f : M.IsSetFunction I H) (d : M.IsDomainOf I ω H)
    (s : ∀ i j P Q, M.SuccessorOf j i →
      M.PairMember I i P H → M.PairMember I j Q H → M.MemberSubset Q P) :
    ∀ j, M.mem j ω → Md_nested_d I H j := by

  let φ : UnarySchema 1 := {code := closedₛ md_nested_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  have read j : φ.denote η j ↔ Md_nested_d I H j := readₛ md_nested_sat_l I _ _ _
  apply hω.induction (Md_nested_d I H)
  · obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨T,fun j => (t j).trans (and_congr_right fun _ => read j)⟩
  · exact fun z hz i iz => (hz i iz).elim
  · intro j jw ih k jk i ik P Q ip kq
    obtain ⟨R,jr⟩ := (d j).mp jw
    have qr := s j k R Q jk jr kq
    rcases (jk i).mp ik with ij | eq
    · exact fun x xq => ih i ij P R ip jr x (qr x xq)
    · have e := f.2 j P R ((h.1.eq_of_same_members i j eq) ▸ ip) jr
      exact e.symm ▸ qr

/-- 选择集在共同域的每块中恰有一点，在其余的块中没有点。 -/
set_predicate Md_selector_d / md_selector_m[𝒞] (ω C J R) in M using I, (Extensional M) :=
  ⟪R ⊆ ω ∧ ∀ n ∈ ω, ∀ B, Formula.satisfies_orderedPairMem_iff(n, B, C) →
    ((n ∈ J → ∃ x, x ∈ B ∧ x ∈ R ∧ ∀ y ∈ B, y ∈ R → Formula.satisfies_extensionalEq_iff_eq(y, x)) ∧
     (¬ n ∈ J → ∀ x ∈ B, ¬ x ∈ R))⟫

set_predicate Md_point_d / md_point_m[𝒞] (C N H k x) in M using I :=
  ⟪∃ n V Q, Formula.satisfies_orderedPairMem_iff(k, n, N) ∧
    Formula.satisfies_orderedPairMem_iff(n, V, C) ∧
    Formula.satisfies_orderedPairMem_iff(k, Q, H) ∧ x ∈ V ∧ x ∈ Q⟫

/-- 一条实际储池分支给出一张选点函数图，其值域是同一共同指标域上的选择集。 -/
theorem md_select_l (Z : M.Models ZFC) {ω C G N J H : M.Domain}
    (hC : Md_blocks_d I ω C)
    (nF : M.IsSetFunctionFromTo I N ω ω) (nInj : M.IsSetInjective I N) (rangeN : M.IsRangeOf I J N)
    (diagonal : ∀ k n p E B, M.PairMember I k n N → M.PairMember I k p G → KPair_d M p E B →
      M.mem n E ∧ ∀ P, M.mem P B → ∃ V x, M.PairMember I n V C ∧ M.mem x V ∧ M.mem x P)
    (dH : M.IsDomainOf I ω H)
    (ok : ∀ i, M.mem i ω → ∀ Q, M.PairMember I i Q H → Md_at_layer_d I G i Q) :
    ∃ F R, M.IsSetFunctionFromTo I F ω ω ∧ M.IsRangeOf I R F ∧ Md_selector_d I ω C J R ∧
      ∀ k x, M.PairMember I k x F → Md_point_d I C N H k x := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 3 := {
    code := closedₛ md_point_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := ((⟨fun _ => C,fun _ => C⟩ : Env M 1).push N).push H
  have sat k x : φ.denote η k x ↔ Md_point_d I C N H k x := readₛ md_point_sat_l I _ _ _ _ _ _
  obtain ⟨F,f,pick⟩ := ZFC.uniformize_formula_l I Z φ η (X := ω) (Y := ω) (by
    intro k kw
    obtain ⟨n,_,kn⟩ := nF.2.2 k kw
    obtain ⟨Q,kq⟩ := (dH k).mp kw
    obtain ⟨p,E,B,kp,pb,qb⟩ := ok k kw Q kq
    obtain ⟨V,x,nv,xv,xq⟩ := (diagonal k n p E B kn kp pb).2 Q qb
    exact ⟨x,(hC.block n V nv).1 x xv,(sat k x).mpr ⟨n,V,Q,kn,nv,kq,xv,xq⟩⟩)
  have chosen k x (kx : M.PairMember I k x F) := (sat k x).mp (pick k x kx)
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have seen {n B x} (nb : M.PairMember I n B C) (xb : M.mem x B) (xr : M.mem x R) :
      ∃ k, M.PairMember I k n N ∧ M.PairMember I k x F := by
    obtain ⟨k,kx⟩ := (rr x).mp xr
    obtain ⟨m,V,Q,km,mv,_,xv,_⟩ := chosen k x kx
    have eq : m = n := Classical.byContradiction fun ne => hC.disjoint m n V B ne mv nb x xv xb
    exact ⟨k,eq ▸ km,kx⟩
  refine ⟨F,R,f,rr,⟨fun x xr => ((rr x).mp xr).elim fun _ kx => f.output_mem_of_pairMember kx,?_⟩,chosen⟩
  intro n _ B nb
  refine ⟨?_,fun no x xb xr => ?_⟩
  · intro nn
    obtain ⟨k,kn⟩ := (rangeN n).mp nn
    obtain ⟨x,_,kx⟩ := f.2.2 k (nF.input_mem_of_pairMember kn)
    obtain ⟨m,V,Q,km,mv,_,xv,_⟩ := chosen k x kx
    have eq := nF.1.2 k m n km kn
    subst m
    have vb := hC.graph.2 n V B mv nb
    refine ⟨x,vb ▸ xv,(rr x).mpr ⟨k,kx⟩,?_⟩
    intro y yb yr
    obtain ⟨j,jn,jy⟩ := seen nb yb yr
    exact f.1.2 k y x (nInj j k n jn kn ▸ jy) kx
  · obtain ⟨k,kn,_⟩ := seen nb xb xr
    exact no ((rangeN n).mpr ⟨k,kn⟩)

end PseudocompactMAD
