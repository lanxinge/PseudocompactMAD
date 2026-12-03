import PseudocompactMAD.Successor

/-! # 阶段记录与极限连续性的模型内公式 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_stage_record_d / md_stage_record_m[𝒞] (s A E O ℓ T S D R K Q) in M using I :=
  ⟪∃ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈,
    OrderedPairConvention.Interpretation.satisfies_code_iff(s,A,p₁) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₁,E,p₂) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₂,O,p₃) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₃,ℓ,p₄) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₄,T,p₅) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₅,S,p₆) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₆,D,p₇) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₇,R,p₈) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p₈,K,Q)⟫

def Md_stage_decode_d (s : M.Domain) (a : Md_stage M) (Q : M.Domain) : Prop :=
  Md_stage_record_d I s a.A a.E a.O a.label a.T a.split a.active a.pool a.core Q

theorem md_pack_stage_l (a : Md_stage M) (Q : M.Domain) : ∃ s, Md_stage_decode_d I s a Q := by
  obtain ⟨p₈,b₈⟩ := I.total a.core Q
  obtain ⟨p₇,b₇⟩ := I.total a.pool p₈
  obtain ⟨p₆,b₆⟩ := I.total a.active p₇
  obtain ⟨p₅,b₅⟩ := I.total a.split p₆
  obtain ⟨p₄,b₄⟩ := I.total a.T p₅
  obtain ⟨p₃,b₃⟩ := I.total a.label p₄
  obtain ⟨p₂,b₂⟩ := I.total a.O p₃
  obtain ⟨p₁,b₁⟩ := I.total a.E p₂
  obtain ⟨s,b₀⟩ := I.total a.A p₁
  exact ⟨s,p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,b₀,b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈⟩

theorem md_record_eq_l {s Q Q' : M.Domain} {a b : Md_stage M}
    (p : Md_stage_decode_d I s a Q) (q : Md_stage_decode_d I s b Q') : a = b ∧ Q = Q' := by
  rcases a with ⟨A,E,O,L,T,S,D,R,K⟩
  rcases b with ⟨A',E',O',L',T',S',D',R',K'⟩
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,b₀,b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈⟩ := p
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈⟩ := q
  obtain ⟨rfl,rfl⟩ := I.injective b₀ c₀
  obtain ⟨rfl,rfl⟩ := I.injective b₁ c₁
  obtain ⟨rfl,rfl⟩ := I.injective b₂ c₂
  obtain ⟨rfl,rfl⟩ := I.injective b₃ c₃
  obtain ⟨rfl,rfl⟩ := I.injective b₄ c₄
  obtain ⟨rfl,rfl⟩ := I.injective b₅ c₅
  obtain ⟨rfl,rfl⟩ := I.injective b₆ c₆
  obtain ⟨rfl,rfl⟩ := I.injective b₇ c₇
  obtain ⟨rfl,rfl⟩ := I.injective b₈ c₈
  exact ⟨rfl,rfl⟩

set_predicate Md_stage_at_d / md_stage_at_m[𝒞] (H i A E O ℓ T S D R K Q) in M using I :=
  ⟪∃ s, Formula.satisfies_orderedPairMem_iff(i,s,H) ∧ Md_stage_record_d(s,A,E,O,ℓ,T,S,D,R,K,Q)⟫

def Md_at_d (H i : M.Domain) (a : Md_stage M) (Q : M.Domain) : Prop :=
  Md_stage_at_d I H i a.A a.E a.O a.label a.T a.split a.active a.pool a.core Q

theorem md_at_eq_l {H i Q P : M.Domain} {a b : Md_stage M} (f : M.IsSetFunction I H)
    (ha : Md_at_d I H i a Q) (hb : Md_at_d I H i b P) : a = b ∧ Q = P := by
  obtain ⟨x,ix,p⟩ := ha
  obtain ⟨y,iy,q⟩ := hb
  exact md_record_eq_l I (f.2 i x y ix iy ▸ p) q

set_predicate Md_ledger_spec_d / md_ledger_spec_m[𝒞] (ω Q D A) in M using I :=
  ⟪∀ C ∈ Q, C ∉ D ∧ ∃ J K, Md_resolved_d(ω,C,A,J,K)⟫

set_predicate Md_ready_d / md_ready_m[𝒞] (ω κ c B z F s) in M using I :=
  ⟪∃ A E O ℓ T S D R K Q, Md_stage_record_d(s,A,E,O,ℓ,T,S,D,R,K,Q) ∧
    Md_completed_spec_d(ω,κ,c,B,z,F,A,E,O,ℓ,T,S,D,R,K) ∧ Md_ledger_spec_d(ω,Q,D,A) ∧ Md_core_nonempty_d(K)⟫

set_predicate Md_record_grow_d / md_record_grow_m[𝒞] (s t) in M using I :=
  ⟪∃ A E O ℓ T S D R K Q A' E' O' ℓ' T' S' D' R' K' Q',
    Md_stage_record_d(s,A,E,O,ℓ,T,S,D,R,K,Q) ∧ Md_stage_record_d(t,A',E',O',ℓ',T',S',D',R',K',Q') ∧
    Md_grow_spec_d(A,E,O,ℓ,T,S,D,R,K,A',E',O',ℓ',T',S',D',R',K') ∧ Q ⊆ Q'⟫

set_predicate Md_members_at_d / md_members_at_m[𝒞] (H i A) in M using I :=
  ⟪∃ E O ℓ T S D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_pieces_at_d / md_pieces_at_m[𝒞] (H i E) in M using I :=
  ⟪∃ A O ℓ T S D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_owners_at_d / md_owners_at_m[𝒞] (H i O) in M using I :=
  ⟪∃ A E ℓ T S D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_labels_at_d / md_labels_at_m[𝒞] (H i ℓ) in M using I :=
  ⟪∃ A E O T S D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_tree_at_d / md_tree_at_m[𝒞] (H i T) in M using I :=
  ⟪∃ A E O ℓ S D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_split_at_d / md_split_at_m[𝒞] (H i S) in M using I :=
  ⟪∃ A E O ℓ T D R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_active_at_d / md_active_at_m[𝒞] (H i D) in M using I :=
  ⟪∃ A E O ℓ T S R K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_pools_at_d / md_pools_at_m[𝒞] (H i R) in M using I :=
  ⟪∃ A E O ℓ T S D K Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_cores_at_d / md_cores_at_m[𝒞] (H i K) in M using I :=
  ⟪∃ A E O ℓ T S D R Q, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_ledger_at_d / md_ledger_at_m[𝒞] (H i Q) in M using I :=
  ⟪∃ A E O ℓ T S D R K, Md_stage_at_d(H,i,A,E,O,ℓ,T,S,D,R,K,Q)⟫

set_predicate Md_members_union_d / md_members_union_m[𝒞] (H A) in M using I :=
  ⟪∀ x, x ∈ A ↔ ∃ i U, Md_members_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_pieces_union_d / md_pieces_union_m[𝒞] (H E) in M using I :=
  ⟪∀ x, x ∈ E ↔ ∃ i U, Md_pieces_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_owners_union_d / md_owners_union_m[𝒞] (H O) in M using I :=
  ⟪∀ x, x ∈ O ↔ ∃ i U, Md_owners_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_labels_union_d / md_labels_union_m[𝒞] (H ℓ) in M using I :=
  ⟪∀ x, x ∈ ℓ ↔ ∃ i U, Md_labels_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_tree_union_d / md_tree_union_m[𝒞] (H T) in M using I :=
  ⟪∀ x, x ∈ T ↔ ∃ i U, Md_tree_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_split_union_d / md_split_union_m[𝒞] (H S) in M using I :=
  ⟪∀ x, x ∈ S ↔ ∃ i U, Md_split_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_active_union_d / md_active_union_m[𝒞] (H D) in M using I :=
  ⟪∀ x, x ∈ D ↔ ∃ i U, Md_active_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_ledger_union_d / md_ledger_union_m[𝒞] (H Q) in M using I :=
  ⟪∀ x, x ∈ Q ↔ ∃ i U, Md_ledger_at_d(H,i,U) ∧ x ∈ U⟫

set_predicate Md_core_at_d / md_core_at_m[𝒞] (H i C L) in M using I :=
  ⟪∃ K, Md_cores_at_d(H,i,K) ∧ Formula.satisfies_orderedPairMem_iff(C,L,K)⟫

set_predicate Md_core_union_d / md_core_union_m[𝒞] (H C U) in M using I :=
  ⟪∀ x, x ∈ U ↔ ∃ i L, Md_core_at_d(H,i,C,L) ∧ x ∈ L⟫

set_predicate Md_available_all_d / md_available_all_m[𝒞] (H C l r) in M using I :=
  ⟪(∃ i R, Md_pools_at_d(H,i,R) ∧ Md_choice_at_d(R,C,l,r)) ∧
    ∀ i R, Md_pools_at_d(H,i,R) → (∃ L, Md_pool_labels_d(R,C,L)) → Md_choice_at_d(R,C,l,r)⟫

/-- 永久数据和逐键核心取并。活动候补从该键启用起保留一直存活的分支。 -/
set_predicate Md_limit_fields_d / md_limit_fields_m[𝒞] (H A E O ℓ T S D R K Q) in M using I :=
  ⟪Md_members_union_d(H,A) ∧ Md_pieces_union_d(H,E) ∧ Md_owners_union_d(H,O) ∧ Md_labels_union_d(H,ℓ) ∧
    Md_tree_union_d(H,T) ∧ Md_split_union_d(H,S) ∧ Md_active_union_d(H,D) ∧ Md_ledger_union_d(H,Q) ∧
    (∀ C L, Formula.satisfies_orderedPairMem_iff(C,L,K) → Md_core_union_d(H,C,L)) ∧
    ∀ C ∈ D, ∀ l r, Md_choice_at_d(R,C,l,r) ↔ Md_available_all_d(H,C,l,r)⟫

def Md_limit_state_d (H : M.Domain) (a : Md_stage M) (Q : M.Domain) : Prop :=
  Md_limit_fields_d I H a.A a.E a.O a.label a.T a.split a.active a.pool a.core Q

structure Md_stage_history_d (ω κ c B z F H α : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength I H α
  ready : ∀ i, M.mem i α → ∃ a Q, Md_at_d I H i a Q ∧ Md_completed_d I ω κ c B z F a ∧ Md_ledger_d I ω Q a
  grows : ∀ {i j a v Q P}, M.mem i j → Md_at_d I H i a Q → Md_at_d I H j v P →
    Md_stage_grow_d I a v ∧ M.MemberSubset Q P
  costs : ∀ {i j a v Q P}, M.SuccessorOf j i → Md_at_d I H i a Q → Md_at_d I H j v P →
    Md_cost_d I ω κ a.active a.T a.pool v.T v.pool
  limits : ∀ {i a Q}, M.IsLimitOrdinal i → Md_at_d I H i a Q →
    ∃ G, M.IsRestrictionOf I G H i ∧ Md_limit_state_d I G a Q
  nonempty : ∀ i a Q, Md_at_d I H i a Q → Md_core_nonempty_d I a.core

theorem md_at_index_l {ω κ c B z F H α i Q : M.Domain} {a : Md_stage M}
    (h : Md_stage_history_d I ω κ c B z F H α) (x : Md_at_d I H i a Q) : M.mem i α :=
  (h.sequence.2.2 i).mpr (x.imp fun _ h => h.1)

theorem md_at_valid_l {ω κ c B z F H α i Q : M.Domain} {a : Md_stage M}
    (h : Md_stage_history_d I ω κ c B z F H α) (x : Md_at_d I H i a Q) :
    Md_completed_d I ω κ c B z F a ∧ Md_ledger_d I ω Q a := by
  obtain ⟨b,P,y,c,l⟩ := h.ready i (md_at_index_l I h x)
  obtain ⟨rfl,rfl⟩ := md_at_eq_l I h.sequence.2.1 x y
  exact ⟨c,l⟩

theorem md_at_grow_le_l (ext : Extensional M) {ω κ c B z F H α i j Q P : M.Domain} {a v : Md_stage M}
    (h : Md_stage_history_d I ω κ c B z F H α) (ij : ¬ M.mem j i)
    (ai : Md_at_d I H i a Q) (vj : Md_at_d I H j v P) : Md_stage_grow_d I a v ∧ M.MemberSubset Q P := by
  rcases h.sequence.1.wellOrder.linear.compare i (md_at_index_l I h ai) j (md_at_index_l I h vj) with eq | lt | gt
  · have e := ext.eq_of_same_members i j eq
    subst j
    obtain ⟨rfl,rfl⟩ := md_at_eq_l I h.sequence.2.1 ai vj
    exact ⟨md_stage_grow_refl_l I (md_at_valid_l I h ai).1.cores.graph,fun _ => id⟩
  · exact h.grows lt ai vj
  · exact (ij gt).elim

end PseudocompactMAD
