import PseudocompactMAD.CoreScan

/-! # 新实际成员对整个活动核心表的同步测试 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_core_nonempty_d / md_core_nonempty_m[𝒞] (K) in M using I :=
  ⟪∀ C L, Formula.satisfies_orderedPairMem_iff(C,L,K) → ∃ r, r ∈ L⟫

structure Md_core_table_d (ω A D R K : M.Domain) : Prop where
  graph : M.IsSetFunction I K
  domain : M.IsDomainOf I D K
  core : ∀ C L, M.PairMember I C L K → ∃ J, Md_index_at_d I R C J ∧ Md_core_d I ω C J A L

private set_predicate Md_core_row_d / md_core_row_m[𝒞] (ω K R a C W) in M using I :=
  ⟪∃ L v J ρ U V, Formula.satisfies_orderedPairMem_iff(C, L, K) ∧
    Formula.satisfies_orderedPairMem_iff(C, v, R) ∧ Md_pool_code_d(v, J, ρ, U, V) ∧
    Md_core_test_d(ω, C, J, L, a, W)⟫

theorem md_core_table_step_l (Z : M.Models ZFC) {ω A A' D R R' K a : M.Domain}
    (rf : M.IsSetFunction I R) (k : Md_core_table_d I ω A D R K)
    (keep : Md_keep_indices_d I D R R') (ins : Md_insert_d A a A') :
    ∃ K', Md_core_table_d I ω A' D R' K' ∧
      ∀ C J L W, M.PairMember I C L K → M.PairMember I C W K' → Md_index_at_d I R C J →
        Md_core_test_d I ω C J L a W := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 4 := {code := closedₛ md_core_row_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push K |>.push R |>.push a
  have sat C W : φ.denote η C W ↔ Md_core_row_d I ω K R a C W := readₛ md_core_row_sat_l I h.1 ..
  obtain ⟨_,K',f,ff⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro C cd
    obtain ⟨L,cl⟩ := (k.domain C).mp cd
    obtain ⟨J,⟨v,ρ,U,V,cv,c⟩,_⟩ := k.core C L cl
    obtain ⟨W,w,_⟩ := md_core_choose_l I (ZF.modelsKP h) ω C J L a
    exact ⟨W,(sat C W).mpr ⟨L,v,J,ρ,U,V,cl,cv,c,w⟩⟩)
  have result C J L W (cl : M.PairMember I C L K) (cw : M.PairMember I C W K') (idx : Md_index_at_d I R C J) :
      Md_core_test_d I ω C J L a W := by
    obtain ⟨L',v,J',ρ,U,V,cl',cv,c,w⟩ := (sat C W).mp (ff C W cw)
    have l := k.graph.2 C L' L cl' cl
    have j := md_index_eq_l I rf ⟨v,ρ,U,V,cv,c⟩ idx
    exact l ▸ j ▸ w
  refine ⟨K',⟨f.1,f.2.1,fun C W cw => ?_⟩,result⟩
  have cd := f.input_mem_of_pairMember cw
  obtain ⟨L,cl⟩ := (k.domain C).mp cd
  obtain ⟨J,idx,core⟩ := k.core C L cl
  exact ⟨J,(keep C cd J).mp idx,md_core_test_ok_l I h core ins (result C J L W cl cw idx)⟩

theorem md_core_table_add_l (Kp : M.Models KP) {ω A D D' R R' K C J L : M.Domain}
    (k : Md_core_table_d I ω A D R K) (fresh : ¬ M.mem C D) (d : Md_insert_d D C D')
    (keep : Md_keep_indices_d I D R R') (idx : Md_index_at_d I R' C J)
    (core : Md_core_d I ω C J A L) :
    ∃ K', Md_core_table_d I ω A D' R' K' ∧ M.MemberSubset K K' ∧ M.PairMember I C L K' := by
  obtain ⟨K',f,dom,sub,read⟩ := md_fn_add_l I Kp k.graph k.domain fresh d (y := L)
  refine ⟨K',⟨f,dom,fun C' W cw => ?_⟩,sub,(read C L).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (read C' W).mp cw with cw | ⟨rfl,rfl⟩
  · obtain ⟨J',idx',c⟩ := k.core C' W cw
    exact ⟨J',(keep C' ((k.domain C').mpr ⟨W,cw⟩) J').mp idx',c⟩
  · exact ⟨J,idx,core⟩

end PseudocompactMAD
