import PseudocompactMAD.LimitCard

/-! # 论文 §4.1 的固定层分裂表 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_fixed_domain_l (h : M.Models ZF) {ω κ : M.Domain}
    (hω : M.IsOmega ω) (kc : M.IsUncountableCardinal I ω κ) :
    ∃ D, (∀ i, M.mem i D ↔ M.mem i κ ∧ Md_fixed_level_d I ω i) ∧ M.Equinumerous I κ D := by
  let K := ZF.modelsKP h
  let k := kc.1.1
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω) (md_infinite_card_l I h kc)
  let φ : UnarySchema 1 := {code := closedₛ md_fixed_level_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat i : φ.denote η i ↔ Md_fixed_level_d I ω i := readₛ md_fixed_level_sat_l I h.1 ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η κ
  have dd i : M.mem i D ↔ M.mem i κ ∧ Md_fixed_level_d I ω i := (d i).trans (and_congr_right fun _ => sat i)
  obtain ⟨A,a⟩ := KP.difference_exists_d K D κ
  have adjust {i} (ia : M.mem i A) : M.mem i κ ∧ ¬ Md_fixed_level_d I ω i := by
    obtain ⟨ik,nd⟩ := (a i).mp ia
    exact ⟨ik,fun fi => nd ((dd i).mpr ⟨ik,fi⟩)⟩
  -- 可调层的后继是固定层，且不同的可调层有不同后继。
  let ψ : BinarySchema 0 := {code := closedₛ Formula.isSuccessor .newest (.bound 1)}
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have succ i j : ψ.denote ξ i j ↔ M.SuccessorOf j i := readₛ Formula.satisfies_isSuccessor_iff ..
  have ad : M.CardinalLessOrEqual I A D := by
    apply ZF.exists_setInjectionFromTo_of_denote h I ψ ξ
    · exact fun i _ => (KP.exists_successor K i).imp fun j ij => (succ i j).mpr ij
    · exact fun i _ j l ij il => ((succ i j).mp ij).eq h.1 ((succ i l).mp il)
    · intro i j ia ij
      have s := (succ i j).mp ij
      have ik := (adjust ia).1
      obtain ⟨l,lk,il⟩ := lim.2.2 i ik
      have jk := ordinal_down_l K (KP.successor_isOrdinal K (k.mem ik) s) k (b := l)
        (fun x xj => ((s x).mp xj).elim ((k.mem lk).transitive i il x)
          (fun e => (h.1.eq_of_same_members x i e).symm ▸ il)) lk
      exact (dd j).mpr ⟨jk,(md_fixed_next_l I h hω (k.mem ik) s).mpr (adjust ia).2⟩
    · exact fun i j l ia _ il jl => ((succ i l).mp il).predecessor_eq h.1 (k.mem (adjust ia).1) ((succ j l).mp jl)
  refine ⟨D,dd,?_⟩
  apply Classical.byContradiction
  intro no
  have dk : M.CardinalLess I D κ := ⟨ZF.exists_inclusionInjection h I (fun i iD => ((dd i).mp iD).1),
    fun e => no (e.symm h I)⟩
  obtain ⟨β,bk,b⟩ := ZF.ordinal_small_bound_l I h k dk
  obtain ⟨μ,mk,inf,bm,_⟩ := ZF.common_cardinal_l I h k kc.2 bk kc.2
  have dm := md_le_trans_l I h b bm
  have u : M.IsUnionOfTwo κ D A := fun i => ⟨fun ik =>
    (Classical.em (M.mem i D)).elim Or.inl (fun ni => .inr ((a i).mpr ⟨ik,ni⟩)),
    fun x => x.elim (fun di => ((dd i).mp di).1) (fun ia => (adjust ia).1)⟩
  exact (ZF.cardinal_not_le_member_l I h kc.1 mk)
    (ZF.infinite_union_two_l I h hω inf dm (md_le_trans_l I h ad dm) u)

/-- 将每个分裂集的一整行 κ 个副本单射到固定层。每行的编号集必在 κ 中共尾。 -/
theorem md_fixed_schedule_l (h : M.Models ZF) {ω κ ℱ : M.Domain}
    (hω : M.IsOmega ω) (kc : M.IsUncountableCardinal I ω κ)
    (size : M.CardinalLessOrEqual I ℱ κ) (subsets : ∀ V, M.mem V ℱ → M.MemberSubset V ω)
    (nonempty : ∃ V, M.mem V ℱ) :
    ∃ F, Md_fixed_assignment_d I ω κ F ∧ (∀ i V, M.PairMember I i V F → M.mem V ℱ) ∧
      ∀ V, M.mem V ℱ → ∀ j, M.mem j κ →
        ∃ i, M.mem i κ ∧ M.mem j i ∧ Md_fixed_level_d I ω i ∧ M.PairMember I i V F := by
  let K := ZF.modelsKP h
  have inf := md_infinite_card_l I h kc
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω) inf
  obtain ⟨D,d,dsize⟩ := md_fixed_domain_l I h hω kc
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ℱ κ
  obtain ⟨_,g⟩ := ZF.infinite_product_l I h hω inf size
    (ZF.exists_inclusionInjection h I (fun _ => id)) p
  obtain ⟨_,b⟩ := dsize
  obtain ⟨J,j⟩ := ZF.exists_compositionInjection h I g b.1
  obtain ⟨V₀,v₀⟩ := nonempty
  obtain ⟨e,ek⟩ := lim.2.1
  obtain ⟨q,qv⟩ := I.total V₀ e
  obtain ⟨R,r,back⟩ := ZF.injection_retract_l I h j (fun _ => id) ((p q).mpr ⟨V₀,v₀,e,ek,qv⟩)
  let φ : BinarySchema 0 := {code := closedₛ .existsE (𝒞.code (.bound 2) (.bound 1) .newest)}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat t U : φ.denote η t U ↔ ∃ i, I.Codes t U i := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,I.realizes]
    rfl
  obtain ⟨L,l,left⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := P) (target := ℱ)
    (fun t tp => by obtain ⟨V,_,i,_,c⟩ := (p t).mp tp; exact ⟨V,(sat t V).mpr ⟨i,c⟩⟩)
    (fun t _ U V tu tv => by
      obtain ⟨i,ci⟩ := (sat t U).mp tu
      obtain ⟨j,cj⟩ := (sat t V).mp tv
      exact (I.injective ci cj).1)
    (fun t V tp tv => by
      obtain ⟨U,u,i,_,ci⟩ := (p t).mp tp
      obtain ⟨j,cj⟩ := (sat t V).mp tv
      exact (I.injective ci cj).1 ▸ u)
  obtain ⟨F,f,read⟩ := ZF.exists_compositionFunction h I r l
  refine ⟨F,⟨f.1,fun i ik fi => (f.2.1 i).mp ((d i).mpr ⟨ik,fi⟩),
    fun i V iv => subsets V (f.output_mem_of_pairMember iv)⟩,fun _ _ => f.output_mem_of_pairMember,?_⟩
  intro V v β bk
  obtain ⟨W,w⟩ := ZF.exists_cartesianRow h I V κ
  have wp : M.MemberSubset W P := fun t tw =>
    ((w t).mp tw).elim fun i hi => (p t).mpr ⟨V,v,i,hi.1,hi.2⟩
  have above : ∃ t i, M.mem t W ∧ M.PairMember I t i J ∧ M.mem β i := by
    apply Classical.byContradiction
    intro no
    obtain ⟨μ,mk,bm⟩ := lim.2.2 β bk
    obtain ⟨A,a⟩ := ZF.exists_restriction h I J W
    have af := a.isSetFunctionFromTo j.1 wp
    have small : M.IsSetInjectionFromTo I A W μ := by
      refine ⟨⟨af.1,af.2.1,?_⟩,fun t u i ti ui => j.2 t u i ((a.2 t i).mp ti).2 ((a.2 u i).mp ui).2⟩
      intro t tw
      obtain ⟨i,id,ti⟩ := af.2.2 t tw
      have ik := ((d i).mp id).1
      have im : M.mem i μ := by
        rcases kc.1.1.wellOrder.linear.compare i ik β bk with eq | ib | bi
        · exact (h.1.eq_of_same_members i β eq).symm ▸ bm
        · exact (kc.1.1.mem mk).transitive β bm i ib
        · exact (no ⟨t,i,tw,((a.2 t i).mp ti).2,bi⟩).elim
      exact ⟨i,im,ti⟩
    exact (ZF.cardinal_not_le_member_l I h kc.1 mk)
      (md_le_trans_l I h ((ZF.equinumerous_cartesianRow h I w).imp fun _ f => f.1) ⟨A,small⟩)
  obtain ⟨t,i,tw,ti,bi⟩ := above
  obtain ⟨_,c⟩ := (w t).mp tw
  obtain ⟨ik,fi⟩ := (d i).mp (j.1.output_mem_of_pairMember ti)
  exact ⟨i,ik,bi,fi,(read i V).mpr ⟨(d i).mpr ⟨ik,fi⟩,t,back t i ti,(left t V).mpr
    ⟨wp t tw,(sat t V).mpr ⟨_,c.2⟩⟩⟩⟩

end PseudocompactMAD
