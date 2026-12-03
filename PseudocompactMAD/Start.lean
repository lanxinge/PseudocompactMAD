import PseudocompactMAD.Frontier

/-! # 从给定前缀进入第一个可调层 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_fixed_assignment_d (ω κ F : M.Domain) : Prop where
  graph : M.IsSetFunction I F
  fixed : ∀ α, M.mem α κ → Md_fixed_level_d I ω α → ∃ U, M.PairMember I α U F
  subsets : ∀ α U, M.PairMember I α U F → M.MemberSubset U ω

/-- 前缀若停在固定层，先同步保留一侧，再把该位接到前缀末端。 -/
theorem md_start_l (Z : M.Models ZFC) {ω κ C P β ν F B z o : M.Domain}
    (hω : M.IsOmega ω) (κl : M.IsLimitOrdinal κ) (bk : M.mem β κ)
    (hC : Md_blocks_d I ω C) (fat : Md_fat_d I ω C P)
    (f : Md_fixed_assignment_d I ω κ F)
    (bits : ∀ x, M.mem x B ↔ x = z ∨ x = o) (ne : z ≠ o)
    (v : M.IsSetFunctionFromTo I ν β B) :
    ∃ γ p Q, M.mem γ κ ∧ M.MemberSubset β γ ∧ (¬ Md_fixed_level_d I ω γ) ∧
      M.IsSetFunctionFromTo I p γ B ∧ M.IsRestrictionOf I ν p β ∧
      M.MemberSubset Q P ∧ Md_fat_d I ω C Q ∧
      ∀ α b, M.mem α γ → ¬ M.mem α β → M.PairMember I α b p →
        ∃ U, M.PairMember I α U F ∧ Md_fixed_level_d I ω α ∧ ∀ x, M.mem x Q → (M.mem x U ↔ b = z) := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have ob := κl.1.mem bk
  by_cases fixed : Md_fixed_level_d I ω β
  · obtain ⟨U,bu⟩ := f.fixed β bk fixed
    obtain ⟨D,dc,dg⟩ := md_fat_grow_l I Z hω hC fat
    obtain ⟨A,a⟩ := KP.exists_singleton K P
    obtain ⟨E,e⟩ := KP.exists_empty K
    have af := ZF.finite_insert_l I h hω (ZF.finite_empty_l I h hω e)
      (fun x => (a x).trans ⟨Or.inr,fun k => k.elim (e x).elim id⟩)
    have aj : Md_joint_d I ω C A D := fun k kw => (dg k kw).imp fun b hb =>
      ⟨hb.1,fun n nd bn S sa => ((a S).mp sa).symm ▸ hb.2 n nd bn⟩
    obtain ⟨J,L,jc,jd,_,w⟩ := md_fixed_l I Z (U := U) hω hC dc af aj
    obtain ⟨Q,q⟩ := md_pick_exists_l K P U L
    have qp : M.MemberSubset Q P := fun x xq => ((q x).mp xq).1
    obtain ⟨bit,bb,cut⟩ : ∃ b, M.mem b B ∧ ∀ x, M.mem x Q → (M.mem x U ↔ b = z) := by
      by_cases pa : M.mem P L
      · exact ⟨z,(bits z).mpr (.inl rfl),fun x xq =>
          iff_of_true (((q x).mp xq).2.elim And.right (fun h => (h.1 pa).elim)) rfl⟩
      · exact ⟨o,(bits o).mpr (.inr rfl),fun x xq =>
          iff_of_false (((q x).mp xq).2.elim (fun h => (pa h.1).elim) And.right) ne.symm⟩
    obtain ⟨γ,bγ⟩ := KP.exists_successor K β
    have og := KP.successor_isOrdinal K ob bγ
    obtain ⟨d,dk,bd⟩ := κl.2.2 β bk
    have gk := ordinal_down_l K og κl.1 (b := d) (fun x xg =>
      ((bγ x).mp xg).elim ((κl.1.mem dk).transitive β bd x) (fun e => (h.1.eq_of_same_members x β e).symm ▸ bd)) dk
    obtain ⟨p,seq,pd⟩ := Structure.IsSequenceOfLength.exists_append K I
      (value := bit) ⟨ob,v.1,v.2.1⟩ og bγ
    have pb : M.IsSetFunctionFromTo I p γ B := ⟨seq.2.1,seq.2.2,fun α ag => by
      obtain ⟨x,ax⟩ := (seq.2.2 α).mp ag
      exact ⟨x,((pd α x).mp ax).elim (fun ax => v.output_mem_of_pairMember ax) (fun e => e.2.symm ▸ bb),ax⟩⟩
    have restr : M.IsRestrictionOf I ν p β := by
      refine ⟨v.1.1,fun α x => ⟨fun ax => ⟨v.input_mem_of_pairMember ax,(pd α x).mpr (.inl ax)⟩,?_⟩⟩
      rintro ⟨a,ax⟩
      exact ((pd α x).mp ax).elim id (fun e => (KP.mem_irrefl_d K β (e.1 ▸ a)).elim)
    refine ⟨γ,p,Q,gk,fun x xb => (bγ x).mpr (.inl xb),
      fun e => ((md_fixed_next_l I h hω ob bγ).mp e) fixed,pb,restr,qp,?_,?_⟩
    · refine ⟨fun x xq => fat.1 x (qp x xq),fun k kw => ?_⟩
      obtain ⟨b,bw,hb⟩ := w k kw
      obtain ⟨n,nj,bn⟩ := jc.2 b bw
      exact ⟨n,jc.1 n nj,hb n nj bn P ((a P).mpr rfl) Q q⟩
    · intro α b ag na ab
      have e : α = β := h.1.eq_of_same_members α β (((bγ α).mp ag).resolve_left na)
      subst α
      have be := (((pd β b).mp ab).resolve_left fun h => KP.mem_irrefl_d K β (v.input_mem_of_pairMember h)).2
      exact ⟨U,bu,fixed,be.symm ▸ cut⟩
  · exact ⟨β,ν,P,bk,fun _ => id,fixed,v,
      ⟨v.1.1,fun α x => ⟨fun h => ⟨v.input_mem_of_pairMember h,h⟩,And.right⟩⟩,
      fun _ => id,fat,fun _ _ a no _ => (no a).elim⟩

private set_predicate Md_schedule_value_d / md_schedule_value_m[𝒞] (R F i U) in M using I :=
  ⟪∃ β, Formula.satisfies_orderedPairMem_iff(i, β, R) ∧ Formula.satisfies_orderedPairMem_iff(β, U, F)⟫

theorem md_prescribed_schedule_l (h : M.Models ZF) {ω κ γ ρ L R F : M.Domain}
    (κo : M.IsOrdinal κ) (rk : M.mem ρ κ) (f : Md_fixed_assignment_d I ω κ F)
    (s : Md_slots_d I ω γ ρ L R) :
    ∃ W, M.IsSetFunction I W ∧ M.IsDomainOf I ω W ∧
      ∀ i U β, M.PairMember I i U W → M.PairMember I i β R → M.PairMember I β U F := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  let φ : BinarySchema 2 := {code := closedₛ md_schedule_value_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push F
  have sat i U : φ.denote η i U ↔ Md_schedule_value_d I R F i U := readₛ md_schedule_value_sat_l I ..
  obtain ⟨W,w,hw⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := ω) (target := P)
    (fun i iw => by
      obtain ⟨β,br,ib⟩ := s.right.2.2 i iw
      obtain ⟨U,bu⟩ := f.fixed β (κo.transitive ρ rk β br) (s.right_fixed i β ib)
      exact ⟨U,(sat i U).mpr ⟨β,ib,bu⟩⟩)
    (fun i _ U V u v => by
      obtain ⟨β,ib,bu⟩ := (sat i U).mp u
      obtain ⟨α,ia,av⟩ := (sat i V).mp v
      exact f.graph.2 β U V bu ((s.right.1.2 i α β ia ib) ▸ av))
    (fun i U _ w => (p U).mpr (((sat i U).mp w).elim fun β h => f.subsets β U h.2))
  refine ⟨W,w.1,w.2.1,fun i U β iu ib => ?_⟩
  obtain ⟨α,ia,au⟩ := (sat i U).mp ((hw i U).mp iu).2
  exact s.right.1.2 i α β ia ib ▸ au

end PseudocompactMAD
