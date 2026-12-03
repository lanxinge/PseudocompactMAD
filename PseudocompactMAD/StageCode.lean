import PseudocompactMAD.StageCases

/-! # 完成阶段的不变量可用于模型内的有限归纳 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_blocks_spec_d / md_blocks_spec_m[𝒞] (ω C) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(C) ∧ Formula.satisfies_isDomain_iff(ω, C) ∧
    (∀ n V, Formula.satisfies_orderedPairMem_iff(n, V, C) → V ⊆ ω ∧ Finite_d(ω, V) ∧ ∃ x, x ∈ V) ∧
    ∀ n m A B, ¬ Formula.satisfies_extensionalEq_iff_eq(n, m) →
      Formula.satisfies_orderedPairMem_iff(n, A, C) → Formula.satisfies_orderedPairMem_iff(m, B, C) →
      ∀ x ∈ A, x ∉ B⟫

set_predicate Md_pool_spec_d / md_pool_spec_m[𝒞] (ω κ c B z T G E C J ρ L V) in M using I :=
  ⟪Md_blocks_spec_d(ω, C) ∧ Md_cof_d(ω, J) ∧ ρ ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(ρ) ∧
    (∀ l ∈ L, Formula.satisfies_isFunctionFromTo_iff(l, ρ, B)) ∧
    (∀ l ∈ L, l ∉ T) ∧
    (∀ l ∈ L, ∀ i ∈ ρ, ∀ p, Formula.satisfies_isRestriction_iff(p, l, i) → p ∈ T) ∧
    Formula.satisfies_equinumerous_iff(L, c) ∧
    Formula.satisfies_isFunction_iff(V) ∧ Formula.satisfies_isDomain_iff(L, V) ∧
    ∀ l r, Formula.satisfies_orderedPairMem_iff(l, r, V) → Md_selector_d(ω, C, J, r) ∧
      Md_old_label_d(ω, z, r, l, G) ∧ Md_orth_family_d(ω, E, r)⟫

private set_predicate Md_table_spec_d / md_table_spec_m[𝒞] (ω κ c B z T G E D R) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(R) ∧ Formula.satisfies_isDomain_iff(D, R) ∧
    (∀ C a, Formula.satisfies_orderedPairMem_iff(C, a, R) → ∃ J ρ L V,
      Md_pool_code_d(a, J, ρ, L, V) ∧ Md_pool_spec_d(ω, κ, c, B, z, T, G, E, C, J, ρ, L, V)) ∧
    ∀ C C' a a' J ρ L V J' ρ' L' V' l l' r r', ¬ Formula.satisfies_extensionalEq_iff_eq(C, C') →
      Formula.satisfies_orderedPairMem_iff(C, a, R) → Formula.satisfies_orderedPairMem_iff(C', a', R) →
      Md_pool_code_d(a, J, ρ, L, V) → Md_pool_code_d(a', J', ρ', L', V') →
      Formula.satisfies_orderedPairMem_iff(l, r, V) → Formula.satisfies_orderedPairMem_iff(l', r', V') → Md_orth_d(ω, r, r')⟫

private set_predicate Md_owners_spec_d / md_owners_spec_m[𝒞] (ω A E O) in M using I :=
  ⟪Co_ad_family0_d(ω,A) ∧ ¬ Finite_d(ω, A) ∧
    Formula.satisfies_isFunction_iff(O) ∧ Formula.satisfies_isDomain_iff(A, O) ∧
    (∀ a P, Formula.satisfies_orderedPairMem_iff(a, P, O) →
      P ⊆ E ∧ Finite_d(ω, P) ∧ (∃ e, e ∈ P) ∧ Formula.satisfies_isUnion_iff(a, P)) ∧
    (∀ e ∈ E, ∃ a P, Formula.satisfies_orderedPairMem_iff(a, P, O) ∧ e ∈ P) ∧
    ∀ e a b P Q, Formula.satisfies_orderedPairMem_iff(a, P, O) → Formula.satisfies_orderedPairMem_iff(b, Q, O) →
      e ∈ P → e ∈ Q → Formula.satisfies_extensionalEq_iff_eq(a, b)⟫

set_predicate Md_completed_spec_d / md_completed_spec_m[𝒞] (ω κ c B z F A E O ℓ T G D R K) in M using I :=
  ⟪Md_tree_d(κ,B,T) ∧ Formula.satisfies_cardinalLess_iff(T,c) ∧
    (Formula.satisfies_isFunction_iff(G) ∧ Formula.satisfies_isDomain_iff(T,G) ∧
      (∀ p U, Formula.satisfies_orderedPairMem_iff(p,U,G) → U ⊆ ω) ∧
      ∀ i p U, Formula.satisfies_isFunctionFromTo_iff(p,i,B) → Md_fixed_level_d(ω,i) →
        Formula.satisfies_orderedPairMem_iff(p,U,G) → Formula.satisfies_orderedPairMem_iff(i,U,F)) ∧
    Co_ad_family0_d(ω,E) ∧ Formula.satisfies_isInjectionFromTo_iff(ℓ,E,T) ∧
    (∀ e l, Formula.satisfies_orderedPairMem_iff(e,l,ℓ) → ∃ i ∈ κ,
      Formula.satisfies_isFunctionFromTo_iff(l,i,B) ∧ Md_old_label_d(ω,z,e,l,G)) ∧
    Md_table_spec_d(ω,κ,c,B,z,T,G,E,D,R) ∧ Md_owners_spec_d(ω,A,E,O) ∧
    Formula.satisfies_isFunction_iff(K) ∧ Formula.satisfies_isDomain_iff(D,K) ∧
    ∀ C L, Formula.satisfies_orderedPairMem_iff(C,L,K) → ∃ J, Md_index_at_d(R,C,J) ∧ Md_core_d(ω,C,J,A,L)⟫

set_predicate Md_grow_spec_d / md_grow_spec_m[𝒞] (A E O ℓ T G D R K A' E' O' ℓ' T' G' D' R' K') in M using I :=
  ⟪A ⊆ A' ∧ E ⊆ E' ∧ O ⊆ O' ∧ ℓ ⊆ ℓ' ∧ T ⊆ T' ∧ G ⊆ G' ∧ D ⊆ D' ∧
    Md_keep_indices_d(D,R,R') ∧ Md_keep_choices_d(D,R,R') ∧ ∀ C L W, Formula.satisfies_orderedPairMem_iff(C,L,K) →
      Formula.satisfies_orderedPairMem_iff(C,W,K') → L ⊆ W⟫

theorem md_blocks_read_l {ω C : M.Domain} : Md_blocks_spec_d I ω C ↔ Md_blocks_d I ω C := by
  constructor <;> rintro ⟨f,d,b,p⟩ <;> exact ⟨f,d,b,p⟩

theorem md_pool_read_l {ω κ c B z T G E C J ρ L V : M.Domain} :
    Md_pool_spec_d I ω κ c B z T G E C J ρ L V ↔ Md_pool_d I ω κ c B z T G E C J ρ L V := by
  constructor
  · rintro ⟨c,j,rk,rl,la,lt,lp,sz,v,vd,b⟩
    exact ⟨(md_blocks_read_l I).mp c,j,rk,rl,⟨la,lt,lp⟩,sz,v,vd,b⟩
  · rintro ⟨c,j,rk,rl,⟨la,lt,lp⟩,sz,v,vd,b⟩
    exact ⟨(md_blocks_read_l I).mpr c,j,rk,rl,la,lt,lp,sz,v,vd,b⟩

theorem md_completed_read_l {ω κ c B z F : M.Domain} {a : Md_stage M} :
    Md_completed_spec_d I ω κ c B z F a.A a.E a.O a.label a.T a.split a.active a.pool a.core ↔
      Md_completed_d I ω κ c B z F a := by
  constructor
  · rintro ⟨t,sm,⟨g,d,n,f⟩,ad,l,carry,⟨r,rd,p,c⟩,⟨b,bi,o,od,row,n₀,u⟩,k,kd,kc⟩
    refine ⟨⟨t,sm,⟨g,d,n,f⟩,ad,l,carry,⟨r,rd,?_,c⟩⟩,⟨b,bi,o,od,row,n₀,u⟩,⟨k,kd,kc⟩⟩
    intro C a ca
    obtain ⟨J,ρ,L,V,code,pool⟩ := p C a ca
    exact ⟨J,ρ,L,V,code,(md_pool_read_l I).mp pool⟩
  · intro s
    obtain ⟨⟨t,sm,⟨g,d,n,f⟩,ad,l,carry,⟨r,rd,p,c⟩⟩,⟨b,bi,o,od,row,n₀,u⟩,⟨k,kd,kc⟩⟩ := s
    refine ⟨t,sm,⟨g,d,n,f⟩,ad,l,carry,⟨r,rd,?_,c⟩,⟨b,bi,o,od,row,n₀,u⟩,k,kd,kc⟩
    intro C a ca
    obtain ⟨J,ρ,L,V,code,pool⟩ := p C a ca
    exact ⟨J,ρ,L,V,code,(md_pool_read_l I).mpr pool⟩

theorem md_grow_read_l {a v : Md_stage M} :
    Md_grow_spec_d I a.A a.E a.O a.label a.T a.split a.active a.pool a.core
      v.A v.E v.O v.label v.T v.split v.active v.pool v.core ↔ Md_stage_grow_d I a v := by
  constructor <;> rintro ⟨a,e,o,l,t,g,d,r,b,k⟩ <;> exact ⟨a,e,o,l,t,g,d,r,b,k⟩

end PseudocompactMAD
