import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.IndexedChoice

/-! # 内部块序列与有限颜色同步 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 每个块是模型内的非空有限自然数集，块序列是实际函数图。 -/
structure Md_blocks_d (ω C : M.Domain) : Prop where
  graph : M.IsSetFunction I C
  domain : M.IsDomainOf I ω C
  block : ∀ n B, M.PairMember I n B C →
    M.MemberSubset B ω ∧ Finite_d I ω B ∧ ∃ x, M.mem x B
  disjoint : ∀ n m A B, n ≠ m → M.PairMember I n A C → M.PairMember I m B C →
    ∀ x, M.mem x A → ¬ M.mem x B

set_predicate Md_cof_d / md_cof_m (ω D) in M :=
  ⟪D ⊆ ω ∧ ∀ b ∈ ω, ∃ n ∈ D, b ∈ n⟫

set_predicate Md_cell_d / md_cell_m (P B X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ x ∈ B⟫

/-- 与第 n 块的交至少有 k 个点。 -/
set_predicate Md_width_d / md_width_m[𝒞] (C P n k) in M using I :=
  ⟪∃ B X, Formula.satisfies_orderedPairMem_iff(n, B, C) ∧ Md_cell_d(P, B, X) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(k, X)⟫

/-- 这是模型内部的胖性，阈值量化遍及模型的整个 ω。 -/
set_predicate Md_fat_d / md_fat_m[𝒞] (ω C P) in M using I :=
  ⟪(∀ x ∈ P, ∃ n ∈ ω, ∃ B, Formula.satisfies_orderedPairMem_iff(n, B, C) ∧ x ∈ B) ∧
    ∀ k ∈ ω, ∃ n ∈ ω, Md_width_d(C, P, n, k)⟫

/-- 在一个共同指标域上，块宽沿尾段趋向无穷。 -/
set_predicate Md_grow_d / md_grow_m[𝒞] (ω C P D) in M using I :=
  ⟪∀ k ∈ ω, ∃ b ∈ ω, ∀ n ∈ D, b ∈ n → Md_width_d(C, P, n, k)⟫

theorem md_fin_pair_l (h : M.Models ZF) {ω A a b : M.Domain}
    (hω : M.IsOmega ω) (pair : ∀ x, M.mem x A ↔ x = a ∨ x = b) : Finite_d I ω A := by
  let K := ZF.modelsKP h
  obtain ⟨E,e⟩ := KP.exists_empty K
  obtain ⟨F,f⟩ := KP.exists_singleton K a
  have ff := ZF.finite_insert_l I h hω (ZF.finite_empty_l I h hω e)
    (fun x => (f x).trans ⟨Or.inr,fun h => h.elim (e x).elim id⟩)
  exact ZF.finite_insert_l I h hω ff (fun x => (pair x).trans (or_congr (f x).symm Iff.rfl))

private set_predicate Md_color_bound_d / md_color_bound_m[𝒞] (D F a b) in M using I :=
  ⟪∀ n ∈ D, Formula.satisfies_orderedPairMem_iff(n, a, F) → n ∈ b⟫

/-- 有限值域的内部着色在某个共尾子集上恒定。 -/
theorem md_finite_fiber_l (Z : M.Models ZFC) {ω D F A : M.Domain}
    (hω : M.IsOmega ω) (hD : Md_cof_d ω D) (hA : Finite_d I ω A)
    (hF : M.IsSetFunctionFromTo I F D A) :
    ∃ a E, M.mem a A ∧ Md_cof_d ω E ∧ M.MemberSubset E D ∧
      ∀ n, M.mem n E → M.PairMember I n a F := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2) }
  have fiber a : ∃ E, ∀ n, M.mem n E ↔ M.mem n D ∧ M.PairMember I n a F := by
    obtain ⟨E,e⟩ := ZF.separation_exists_d h φ ((⟨fun _ => F, fun _ => F⟩ : Env M 1).push a) D
    exact ⟨E,fun n => (e n).trans (and_congr_right fun _ => by
      simp only [φ, schema_read, Formula.satisfies_orderedPairMem_iff I]
      rfl)⟩
  apply Classical.byContradiction
  intro no
  let ψ : BinarySchema 2 := {code := closedₛ md_color_bound_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push F
  have read a b : ψ.denote η a b ↔ Md_color_bound_d I D F a b :=
    readₛ md_color_bound_sat_l I _ _ _ _ _
  obtain ⟨G,g,hg⟩ := ZFC.uniformize_formula_l I Z ψ η (X := A) (Y := ω) (by
    intro a ha
    obtain ⟨E,e⟩ := fiber a
    have sub : M.MemberSubset E D := fun n hn => ((e n).mp hn).1
    have co : ¬ Md_cof_d ω E := fun c =>
      no ⟨a,E,ha,c,sub,fun n hn => ((e n).mp hn).2⟩
    have bound : ∃ b, M.mem b ω ∧ ∀ n, M.mem n E → ¬ M.mem b n := by
      apply Classical.byContradiction
      intro nb
      exact co ⟨fun n hn => hD.1 n (sub n hn),fun b bw => by
        apply Classical.byContradiction
        intro nw
        exact nb ⟨b,bw,fun n ne bn => nw ⟨n,ne,bn⟩⟩⟩
    obtain ⟨b,bw,hb⟩ := bound
    obtain ⟨s,hs,sw⟩ := hω.1.2 b bw
    refine ⟨s,sw,(read a s).mpr ?_⟩
    intro n nd na
    have ne := (e n).mpr ⟨nd,na⟩
    rcases o.wellOrder.linear.compare n (hD.1 n nd) b bw with eq | lt | gt
    · have e' := h.1.eq_of_same_members n b eq
      exact e'.symm ▸ hs.predecessor_mem
    · exact (hs n).mpr (Or.inl lt)
    · exact (hb n ne gt).elim)
  obtain ⟨R,r⟩ := ZF.exists_range_of_setFunction h I g.1 g.2.1
  have g' : M.IsSetFunctionFromTo I G A R := ⟨g.1, g.2.1, fun a ha =>
    (g.2.2 a ha).imp fun t ht => ⟨(r t).mpr ⟨a, ht.2⟩, ht.2⟩⟩
  have fin := ZF.finite_image_l I h hω hA g'
    (fun t ht => (r t).mp ht |>.imp fun a ha => ⟨g.input_mem_of_pairMember ha,ha⟩)
  have sub : M.MemberSubset R ω := fun b br => ((r b).mp br).elim fun _ ab =>
    g.output_mem_of_pairMember ab
  obtain ⟨z,_,zw⟩ := hω.1.1
  obtain ⟨n,nd,_⟩ := hD.2 z zw
  obtain ⟨a,ha,na⟩ := hF.2.2 n nd
  obtain ⟨b,_,ab⟩ := g.2.2 a ha
  obtain ⟨m,mr,top⟩ := ZF.finite_max_l I h hω o fin sub ⟨b,(r b).mpr ⟨a,ab⟩⟩
  obtain ⟨j,jd,mj⟩ := hD.2 m (sub m mr)
  obtain ⟨c,ca,jc⟩ := hF.2.2 j jd
  obtain ⟨d,_,cd⟩ := g.2.2 c ca
  have jlt := ((read c d).mp (hg c d cd)) j jd jc
  have jm := (top d ((r d).mpr ⟨c,cd⟩)).elim
    (fun dm => (o.mem (sub m mr)).transitive d dm j jlt) (fun e => e ▸ jlt)
  exact KP.mem_irrefl_d K j ((o.mem (hD.1 j jd)).transitive m mj j jm)

end PseudocompactMAD
