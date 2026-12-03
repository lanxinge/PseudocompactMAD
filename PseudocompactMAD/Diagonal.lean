import PseudocompactMAD.History

/-! # 共同指标域的内部对角选择 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_diag_next_d / md_diag_next_m[𝒞] (R i x y) in M using I :=
  ⟪x ∈ y ∧ ∃ j, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_orderedPairMem_iff(j, y, R)⟫

private set_predicate Md_diag_inc_d / md_diag_inc_m[𝒞] (F j) in M using I :=
  ⟪∀ i ∈ j, ∀ x y, Formula.satisfies_orderedPairMem_iff(i, x, F) →
    Formula.satisfies_orderedPairMem_iff(j, y, F) → x ∈ y⟫

/-- 从每一行共尾的实际关系取严格递增的内部对角函数。 -/
theorem md_diagonal_l (Z : M.Models ZFC) {ω R : M.Domain} (hω : M.IsOmega ω)
    (r : ∀ i, M.mem i ω → ∀ b, M.mem b ω →
      ∃ n, M.mem n ω ∧ M.mem b n ∧ M.PairMember I i n R) :
    ∃ F D, M.IsSetFunctionFromTo I F ω ω ∧ M.IsRangeOf I D F ∧ Md_cof_d ω D ∧
      (∀ i n, M.PairMember I i n F → M.PairMember I i n R) ∧
      ∀ i j x y, M.mem i j → M.PairMember I i x F → M.PairMember I j y F → M.mem x y := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨a,aw,_,za⟩ := r z zw z zw
  let φ : UnarySchema (1+2) := {
    code := closedₛ md_diag_next_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let η : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  have sat i x y : φ.denote ((η.push i).push x) y ↔ Md_diag_next_d I R i x y :=
    readₛ md_diag_next_sat_l I _ _ _ _ _
  obtain ⟨F,f,f₀,fs⟩ := ZFC.indexed_choice_l I Z φ η hω aw (by
    intro i x iw xw
    obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
    obtain ⟨y,yw,xy,jy⟩ := r j jw x xw
    exact ⟨y,yw,(sat i x y).mpr ⟨xy,j,ij,jy⟩⟩)
  have succ {i j x y} (ij : M.SuccessorOf j i) (ix : M.PairMember I i x F)
      (jy : M.PairMember I j y F) : M.mem x y ∧ M.PairMember I j y R := by
    obtain ⟨xy,k,ik,ky⟩ := (sat i x y).mp (fs i j x y ij ix jy)
    exact ⟨xy,Structure.SuccessorOf.eq h.1 ik ij ▸ ky⟩
  have inc : ∀ j, M.mem j ω → Md_diag_inc_d I F j := by
    let ψ : UnarySchema 1 := {code := closedₛ md_diag_inc_m 𝒞 (.bound 1) .newest}
    let ξ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
    have read j : ψ.denote ξ j ↔ Md_diag_inc_d I F j := readₛ md_diag_inc_sat_l I _ _ _
    apply hω.induction (Md_diag_inc_d I F)
    · obtain ⟨P,p⟩ := ZF.separation_exists_d h ψ ξ ω
      exact ⟨P,fun j => (p j).trans (and_congr_right fun _ => read j)⟩
    · exact fun e he i ie => (he i ie).elim
    · intro j jw ih k jk i ik x y ix ky
      obtain ⟨u,_,ju⟩ := f.2.2 j jw
      have uy := (succ jk ju ky).1
      rcases (jk i).mp ik with lt | eq
      · exact (o.mem (f.output_mem_of_pairMember ky)).transitive u uy x (ih i lt x u ix ju)
      · exact (f.1.2 j x u ((h.1.eq_of_same_members i j eq) ▸ ix) ju).symm ▸ uy
  have strict i j x y (ij : M.mem i j) (ix : M.PairMember I i x F)
      (jy : M.PairMember I j y F) : M.mem x y :=
    inc j (f.input_mem_of_pairMember jy) i ij x y ix jy
  have inj : M.IsSetInjective I F := by
    intro i j x ix jx
    rcases o.wellOrder.linear.compare i (f.input_mem_of_pairMember ix) j (f.input_mem_of_pairMember jx) with e | lt | gt
    · exact h.1.eq_of_same_members i j e
    · exact (KP.mem_irrefl_d K x (strict i j x x lt ix jx)).elim
    · exact (KP.mem_irrefl_d K x (strict j i x x gt jx ix)).elim
  obtain ⟨D,d⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have dw : M.MemberSubset D ω := fun y hy => ((d y).mp hy).elim fun _ iy =>
    f.output_mem_of_pairMember iy
  have dc : Md_cof_d ω D := by
    refine ⟨dw,fun b bw => Classical.byContradiction fun no => ?_⟩
    obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
    have ds : M.MemberSubset D s := by
      intro x xd
      rcases o.wellOrder.linear.compare x (dw x xd) b bw with e | lt | gt
      · exact (h.1.eq_of_same_members x b e).symm ▸ bs.predecessor_mem
      · exact (bs x).mpr (.inl lt)
      · exact (no ⟨x,xd,gt⟩).elim
    apply ZF.omega_not_le_finite_l I h hω s sw
    exact ⟨F,⟨f.1,f.2.1,fun i iw => (f.2.2 i iw).imp fun x hx =>
      ⟨ds x ((d x).mpr ⟨i,hx.2⟩),hx.2⟩⟩,inj⟩
  refine ⟨F,D,f,d,dc,?_,strict⟩
  intro i n iₙ
  classical
  by_cases ne : ∃ j, M.mem j i
  · obtain ⟨j,jw,ji⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty h hω
      (f.input_mem_of_pairMember iₙ) ne
    obtain ⟨x,_,jx⟩ := f.2.2 j jw
    exact (succ ji jx iₙ).2
  · have iz : i = z := h.1.eq_of_same_members i z (fun x =>
      iff_of_false (fun xi => ne ⟨x,xi⟩) (ze x))
    subst i
    exact (f.1.2 z a n (f₀ z ze) iₙ) ▸ za

private set_predicate Md_ready_d / md_ready_m[𝒞] (C G k n) in M using I :=
  ⟪∃ p D A, Formula.satisfies_orderedPairMem_iff(k, p, G) ∧ KPair_d(p, D, A) ∧ n ∈ D ∧
    ∀ P ∈ A, ∃ V x, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ x ∈ V ∧ x ∈ P⟫

/-- 整条历史共享一张严格递增的块索引图。每一层的所有储池都命中选中的同一块。 -/
theorem md_history_diagonal_l (Z : M.Models ZFC) {ω C W G D A : M.Domain}
    (hω : M.IsOmega ω) (g : Md_history_d I ω C W G D A) :
    ∃ N J, M.IsSetFunctionFromTo I N ω ω ∧ M.IsRangeOf I J N ∧ Md_cof_d ω J ∧
      (∀ i j x y, M.mem i j → M.PairMember I i x N → M.PairMember I j y N → M.mem x y) ∧
      ∀ k n p E B, M.PairMember I k n N → M.PairMember I k p G → KPair_d M p E B →
        M.mem n E ∧ ∀ P, M.mem P B → ∃ V x, M.PairMember I n V C ∧ M.mem x V ∧ M.mem x P := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 2 := {code := closedₛ md_ready_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push G
  have sat k n : φ.denote η k n ↔ Md_ready_d I C G k n := readₛ md_ready_sat_l I h.1 _ _ _ _ _
  obtain ⟨R,_,r⟩ := ZF.exists_setRelationOn_of_denote h I φ η ω
  obtain ⟨z,_,zw⟩ := hω.1.1
  obtain ⟨a,za,aw⟩ := hω.1.2 z zw
  obtain ⟨N,J,f,d,j,sel,inc⟩ := md_diagonal_l I Z hω (R := R) (by
    intro k kw b bw
    obtain ⟨p,kp⟩ := (g.domain k).mp kw
    obtain ⟨E,B,c,hb⟩ := g.layer k p kp
    obtain ⟨t,tw,top⟩ := hb.2.2.1 a aw
    have meet : ∃ n, M.mem n E ∧ M.mem b n ∧ M.mem t n := by
      rcases o.wellOrder.linear.compare b bw t tw with e | lt | gt
      · obtain ⟨n,ne,tn⟩ := hb.1.2 t tw
        exact ⟨n,ne,(h.1.eq_of_same_members b t e).symm ▸ tn,tn⟩
      · obtain ⟨n,ne,tn⟩ := hb.1.2 t tw
        exact ⟨n,ne,(o.mem (hb.1.1 n ne)).transitive t tn b lt,tn⟩
      · obtain ⟨n,ne,bn⟩ := hb.1.2 b bw
        exact ⟨n,ne,bn,(o.mem (hb.1.1 n ne)).transitive b bn t gt⟩
    obtain ⟨n,ne,bn,tn⟩ := meet
    refine ⟨n,hb.1.1 n ne,bn,(r k n).mpr ⟨kw,hb.1.1 n ne,(sat k n).mpr
      ⟨p,E,B,kp,c,ne,?_⟩⟩⟩
    intro P pb
    obtain ⟨V,X,nv,x,_,f⟩ := top n ne tn P pb
    obtain ⟨y,yx,_⟩ := f.1.2.2 z za.predecessor_mem
    exact ⟨V,y,nv,((x y).mp yx).2,((x y).mp yx).1⟩)
  refine ⟨N,J,f,d,j,inc,?_⟩
  intro k n p E B kn kp pb
  obtain ⟨q,F,H,kq,qb,ready⟩ := (sat k n).mp ((r k n).mp (sel k n kn)).2.2
  have e := g.graph.2 k p q kp kq
  subst q
  obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective pb qb
  exact ready

end PseudocompactMAD
