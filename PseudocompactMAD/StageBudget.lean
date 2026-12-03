import PseudocompactMAD.StageSplit

/-! # 候补行与后继更新的局部基数界 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_pool_code_d / md_pool_code_m[𝒞] (a J ρ L V) in M using I :=
  ⟪∃ b c, OrderedPairConvention.Interpretation.satisfies_code_iff(a, J, b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(b, ρ, c) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(c, L, V)⟫

theorem md_pool_code_eq_l {a J ρ L V J' ρ' L' V' : M.Domain}
    (h : Md_pool_code_d I a J ρ L V) (g : Md_pool_code_d I a J' ρ' L' V') :
    J = J' ∧ ρ = ρ' ∧ L = L' ∧ V = V' := by
  obtain ⟨b,c,ab,bc,cv⟩ := h
  obtain ⟨b',c',ab',bc',cv'⟩ := g
  obtain ⟨e,rfl⟩ := I.injective ab ab'
  obtain ⟨f,rfl⟩ := I.injective bc bc'
  exact ⟨e,f,I.injective cv cv'⟩

theorem md_pool_code_exists_l (J ρ L V : M.Domain) : ∃ a, Md_pool_code_d I a J ρ L V := by
  obtain ⟨c,cv⟩ := I.total L V
  obtain ⟨b,bc⟩ := I.total ρ c
  obtain ⟨a,ab⟩ := I.total J b
  exact ⟨a,b,c,ab,bc,cv⟩

set_predicate Md_insert_d / md_insert_m (A a B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ A ∨ Formula.satisfies_extensionalEq_iff_eq(x, a)⟫

set_predicate Md_finite_add_d / md_finite_add_m[𝒞] (ω A B) in M using I :=
  ⟪∃ D, Finite_d(ω,D) ∧ ∀ x, x ∈ D ↔ x ∈ B ∧ x ∉ A⟫

theorem md_finite_add_refl_l (h : M.Models ZF) {ω A : M.Domain} (hω : M.IsOmega ω) :
    Md_finite_add_d I ω A A := by
  obtain ⟨D,e⟩ := KP.exists_empty (ZF.modelsKP h)
  exact ⟨D,ZF.finite_empty_l I h hω e,fun x => iff_of_false (e x) (fun a => a.2 a.1)⟩

theorem md_finite_add_insert_l (h : M.Models ZF) {ω A B e L : M.Domain}
    (hω : M.IsOmega ω) (f : Md_finite_add_d I ω A B) (ins : Md_insert_d B e L) : Md_finite_add_d I ω A L := by
  classical
  obtain ⟨D,df,d⟩ := f
  by_cases ea : M.mem e A
  · exact ⟨D,df,fun x => (d x).trans ⟨fun a => ⟨(ins x).mpr (.inl a.1),a.2⟩,fun a =>
      ⟨((ins x).mp a.1).resolve_right (fun e => a.2 (e.symm ▸ ea)),a.2⟩⟩⟩
  · obtain ⟨P,p⟩ := KP.exists_insert (ZF.modelsKP h) D e
    exact ⟨P,ZF.finite_insert_l I h hω df p,fun x => (p x).trans ⟨fun a => a.elim
      (fun xd => ⟨(ins x).mpr (.inl ((d x).mp xd).1),((d x).mp xd).2⟩)
      (fun eq => ⟨(ins x).mpr (.inr eq),eq.symm ▸ ea⟩),fun a => ((ins x).mp a.1).imp_left
        (fun xb => (d x).mpr ⟨xb,a.2⟩)⟩⟩

set_predicate Md_pool_labels_d / md_pool_labels_m[𝒞] (R C L) in M using I :=
  ⟪∃ a J ρ V, Formula.satisfies_orderedPairMem_iff(C,a,R) ∧ Md_pool_code_d(a,J,ρ,L,V)⟫

theorem md_pool_labels_eq_l {R C L L' : M.Domain} (f : M.IsSetFunction I R)
    (l : Md_pool_labels_d I R C L) (l' : Md_pool_labels_d I R C L') : L = L' := by
  obtain ⟨a,_,_,_,ca,ac⟩ := l
  obtain ⟨b,_,_,_,cb,bc⟩ := l'
  exact (md_pool_code_eq_l I (f.2 C a b ca cb ▸ ac) bc).2.2.1

set_predicate Md_each_loss_d / md_each_loss_m[𝒞] (ω D R R') in M using I :=
  ⟪∀ C ∈ D, ∀ L L', Md_pool_labels_d(R,C,L) → Md_pool_labels_d(R',C,L') → Md_finite_add_d(ω,L',L)⟫

set_predicate Md_delta_le_d / md_delta_le_m[𝒞] (A B κ) in M using I :=
  ⟪∃ P, Formula.satisfies_cardinalLessOrEqual_iff(P,κ) ∧ ∀ x ∈ B, x ∉ A → x ∈ P⟫

/-- 每次后继新增至多 κ 个树节点，且每个旧候补只退役有限个标签。 -/
set_predicate Md_cost_d / md_cost_m[𝒞] (ω κ D T R T' R') in M using I :=
  ⟪Md_delta_le_d(T,T',κ) ∧ Md_each_loss_d(ω,D,R,R')⟫

theorem md_infinite_card_l (h : M.Models ZF) {ω κ : M.Domain}
    (c : M.IsUncountableCardinal I ω κ) : M.IsInfiniteCardinal I ω κ :=
  ⟨c.1,ZF.exists_inclusionInjection h I (c.1.1.transitive ω c.2)⟩

theorem md_finite_add_trans_l (h : M.Models ZF) {ω A B C : M.Domain}
    (hω : M.IsOmega ω) (ab : Md_finite_add_d I ω A B) (bc : Md_finite_add_d I ω B C) :
    Md_finite_add_d I ω A C := by
  classical
  let K := ZF.modelsKP h
  obtain ⟨X,xf,x⟩ := ab
  obtain ⟨Y,yf,y⟩ := bc
  obtain ⟨U,u⟩ := KP.exists_unionOfTwo K X Y
  obtain ⟨D,d⟩ := KP.difference_exists_d K A C
  exact ⟨D,ZF.finite_subset_l I h (ZF.finite_union_l I h hω xf yf u) (fun z zd => by
    obtain ⟨zc,za⟩ := (d z).mp zd
    by_cases zb : M.mem z B
    · exact (u z).mpr (.inl ((x z).mpr ⟨zb,za⟩))
    · exact (u z).mpr (.inr ((y z).mpr ⟨zc,zb⟩))),d⟩

theorem md_cost_refl_l (h : M.Models ZF) {ω κ D T R : M.Domain}
    (hω : M.IsOmega ω) (r : M.IsSetFunction I R) : Md_cost_d I ω κ D T R T R := by
  obtain ⟨e,em⟩ := KP.exists_empty (ZF.modelsKP h)
  exact ⟨⟨e,ZF.exists_inclusionInjection h I (fun x xe => (em x xe).elim),fun x xt nx => (nx xt).elim⟩,
    fun C _ L L' l l' => md_pool_labels_eq_l I r l l' ▸ md_finite_add_refl_l I h (A := L) hω⟩

/-- 有限次操作的节点增量仍由 κ 界住，每个旧候补仅损失有限枝。 -/
theorem md_cost_comp_l (h : M.Models ZF) {ω κ D D' T T' W R R' V : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (dd : M.MemberSubset D D') (labels : ∀ C, M.mem C D → ∃ L, Md_pool_labels_d I R' C L)
    (a : Md_cost_d I ω κ D T R T' R') (b : Md_cost_d I ω κ D' T' R' W V) :
    Md_cost_d I ω κ D T R W V := by
  classical
  obtain ⟨⟨P,pk,tp⟩,ll⟩ := a
  obtain ⟨⟨Q,qk,wq⟩,rr⟩ := b
  obtain ⟨U,u⟩ := KP.exists_unionOfTwo (ZF.modelsKP h) P Q
  refine ⟨⟨U,ZF.infinite_union_two_l I h hω (md_infinite_card_l I h κc) pk qk u,fun p pw pt => ?_⟩,?_⟩
  · exact (u p).mpr ((Classical.em (M.mem p T')).elim (fun p' => .inl (tp p p' pt)) (fun p' => .inr (wq p pw p')))
  · intro C cd L M l m
    obtain ⟨N,n⟩ := labels C cd
    exact md_finite_add_trans_l I h hω (rr C (dd C cd) N M n m) (ll C cd L N l n)

end PseudocompactMAD
