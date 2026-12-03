import PseudocompactMAD.StageCases
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 有限覆盖时同步块的命中型和剩余宽度 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_in_union_d / md_in_union_m (H x) in M :=
  ⟪∃ a ∈ H, x ∈ a⟫

private set_predicate Md_hits_on_d / md_hits_on_m[𝒞] (C H n W) in M using I :=
  ⟪∀ a, a ∈ W ↔ a ∈ H ∧ Md_trace_d(C,a,n)⟫

set_predicate Md_res_enum_d / md_res_enum_m[𝒞] (C H n k f) in M using I :=
  ⟪∃ V L, Formula.satisfies_orderedPairMem_iff(n,V,C) ∧
    (∀ x, x ∈ L ↔ x ∈ V ∧ ¬ Md_in_union_d(H,x)) ∧ Formula.satisfies_isBijectionFromTo_iff(f,k,L) ∧
    ∀ i j x y, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,x,f) →
      Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫

private set_predicate Md_block_color_d / md_block_color_m[𝒞] (C H n p) in M using I :=
  ⟪∃ S k f, OrderedPairConvention.Interpretation.satisfies_code_iff(p,S,k) ∧
    Md_hits_on_d(C,H,n,S) ∧ Md_res_enum_d(C,H,n,k,f)⟫

private theorem md_res_enum_exists_l (h : M.Models ZF) {ω C H Z k n : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (kw : M.mem k ω) (nw : M.mem n ω)
    (small : ¬ Md_width_d I C Z n k)
    (cover : ∀ V, M.PairMember I n V C → ∀ x, M.mem x V → M.mem x Z ∨ Md_in_union_d H x) :
    ∃ l f, M.mem l k ∧ Md_res_enum_d I C H n l f := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨V,nv⟩ := (c.domain n).mp nw
  let φ : UnarySchema 1 := {code := closedₛ md_in_union_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => H,fun _ => H⟩
  have sat x : φ.denote η x ↔ Md_in_union_d H x := readₛ md_in_union_sat_l ..
  obtain ⟨L,l⟩ := ZF.separation_exists_d h φ.neg η V
  have read x : M.mem x L ↔ M.mem x V ∧ ¬ Md_in_union_d H x :=
    (l x).trans (and_congr_right fun _ => not_congr (sat x))
  have lv : M.MemberSubset L V := fun x xl => ((read x).mp xl).1
  obtain ⟨R,α,rel,ord,tp⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal h I o
    (fun x xl => (c.block n V nv).1 x (lv x xl))
  have ao := tp.isOrdinal h I ord
  obtain ⟨g,gc,range⟩ := tp
  have gF : M.IsSetFunctionFromTo I g L α := ⟨gc.1,gc.2.1,fun x xl =>
    ((gc.2.1 x).mp xl).imp fun i xi => ⟨(range i).mpr ⟨x,xi⟩,xi⟩⟩
  obtain ⟨f,ff,pairs⟩ := ZF.exists_inverseBijectionWithPairs h I ⟨⟨gF,gc.isSetInjective h I ord⟩,
    fun i ia => ((range i).mp ia).imp fun x xi => ⟨gF.input_mem_of_pairMember xi,xi⟩⟩
  have ak : M.mem α k := by
    have contra (le : M.MemberSubset k α) : False := small (md_width_in_l I h nv (fun x xl =>
      (cover V nv x (lv x xl)).resolve_right ((read x).mp xl).2) lv
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I le) ⟨f,ff.1⟩))
    rcases ao.trichotomy h.1 (o.mem kw) (KP.difference_exists_d K) (KP.intersection_exists_d K α k) with e | lt | gt
    · exact (contra (fun x => (e x).mpr)).elim
    · exact lt
    · exact (contra (ao.transitive k gt)).elim
  exact ⟨α,f,ak,V,L,nv,read,ff,fun i j x y ij ix jy =>
    ((rel x y).mp ((gc.relation_iff_mem h I ord ((pairs i x).mp ix) ((pairs j y).mp jy)).mpr ij)).2.2⟩

/-- 一个实际有限色类同步留下覆盖成员的命中型及剩余点的自然数序型。 -/
theorem md_covered_rows_l (Z : M.Models ZFC) {ω C H U : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (hf : Finite_d I ω H) (thin : Md_thin_d I ω C U)
    (cover : ∀ n V, M.PairMember I n V C → ∀ x, M.mem x V → M.mem x U ∨ Md_in_union_d H x) :
    ∃ J H₀ k G, Md_cof_d ω J ∧ M.MemberSubset H₀ H ∧ M.mem k ω ∧
      (∀ n, M.mem n J → ∀ a, M.mem a H₀ ↔ M.mem a H ∧ Md_trace_d I C a n) ∧
      M.IsSetFunction I G ∧ M.IsDomainOf I J G ∧
      ∀ n f, M.PairMember I n f G → Md_res_enum_d I C H n k f := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨k,kw,small⟩ := thin
  obtain ⟨P,p⟩ := ZF.exists_powerSet h H
  obtain ⟨D,d⟩ := ZF.exists_cartesianProduct h I P k
  have kf : Finite_d I ω k := ⟨k,kw,ZF.exists_inclusionInjection h I (fun _ => id)⟩
  have df := ZF.finite_product_l I h hω (ZF.finite_power_l h I hω hf p) kf d
  let φ : BinarySchema 2 := {code := closedₛ md_block_color_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push H
  have sat n q : φ.denote η n q ↔ Md_block_color_d I C H n q := readₛ md_block_color_sat_l I h.1 ..
  obtain ⟨F,f,ff⟩ := ZFC.uniformize_formula_l I Z φ η (X := ω) (Y := D) (by
    intro n nw
    let ψ : UnarySchema 2 := {code := closedₛ md_trace_m 𝒞 (.bound 2) .newest (.bound 1)}
    let ξ := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push n
    have seen a : ψ.denote ξ a ↔ Md_trace_d I C a n := readₛ md_trace_sat_l I ..
    obtain ⟨S,s⟩ := ZF.separation_exists_d h ψ ξ H
    obtain ⟨l,g,lk,lg⟩ := md_res_enum_exists_l I h hω c kw nw (small n nw) (cover n)
    obtain ⟨q,code⟩ := I.total S l
    exact ⟨q,(d q).mpr ⟨S,(p S).mpr (fun a asa => ((s a).mp asa).1),l,lk,code⟩,
      (sat n q).mpr ⟨S,l,g,code,fun a => (s a).trans (and_congr_right fun _ => seen a),lg⟩⟩)
  have wc : Md_cof_d ω ω := ⟨fun _ => id,fun b bw => (hω.1.2 b bw).imp fun s h => ⟨h.2,h.1.predecessor_mem⟩⟩
  obtain ⟨q,J,qd,j,_,jq⟩ := md_finite_fiber_l I Z hω wc df f
  obtain ⟨S,sp,l,lk,code⟩ := (d q).mp qd
  have val {n} (nj : M.mem n J) : Md_hits_on_d I C H n S ∧ ∃ g, Md_res_enum_d I C H n l g := by
    obtain ⟨T,m,g,c,t,gr⟩ := (sat n q).mp (ff n q (jq n nj))
    obtain ⟨rfl,rfl⟩ := I.injective code c
    exact ⟨t,g,gr⟩
  let ψ : BinarySchema 3 := {code := closedₛ md_res_enum_m 𝒞 (.bound 4) (.bound 3) (.bound 1) (.bound 2) .newest}
  let ξ := η.push l
  have read n g : ψ.denote ξ n g ↔ Md_res_enum_d I C H n l g := readₛ md_res_enum_sat_l I h.1 ..
  obtain ⟨_,G,g,gg⟩ := ZFC.collect_choice_l I Z ψ ξ J (fun n nj => (val nj).2.imp fun g h => (read n g).mpr h)
  exact ⟨J,S,l,G,j,(p S).mp sp,(hω.isOrdinal K).transitive k kw l lk,fun n nj => (val nj).1,g.1,g.2.1,
    fun n f nf => (read n f).mp (gg n f nf)⟩

end PseudocompactMAD
