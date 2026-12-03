import PseudocompactMAD.LimitState
import PseudocompactMAD.TaskSchedule

/-! # 后继任务和极限规则是模型内的关系 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_receipt_spec_d / md_receipt_spec_m[𝒞] (ω C X Q D R E D' K) in M using I :=
  ⟪C ∈ Q ∨ (C ∉ D ∧ C ∈ D' ∧ ∃ U r, Formula.satisfies_orderedPairMem_iff(C,U,K) ∧ r ∈ U) ∨
    (C ∈ D ∧ ∃ J Y, Md_index_at_d(R,C,J) ∧
      (∀ x, x ∈ Y ↔ x ∈ ω ∧ Md_block_out_d(C,J,X,x)) ∧
      (¬ Md_pos_d(ω,E,Y) ∨ ∃ U a r, Formula.satisfies_orderedPairMem_iff(C,U,K) ∧ a ∈ U ∧
        Md_cof_d(ω,r) ∧ r ⊆ a ∧ ∀ x ∈ r, x ∉ X))⟫

set_predicate Md_task_effect_d / md_task_effect_m[𝒞] (ω z o p D R E A' D' K' Q') in M using I :=
  ⟪(∃ X, OrderedPairConvention.Interpretation.satisfies_code_iff(p,z,X) ∧ Md_cof_d(ω,X) ∧
      ∃ a ∈ A', Md_meet_cof_d(ω,X,a)) ∨
    ∃ t C X, OrderedPairConvention.Interpretation.satisfies_code_iff(p,o,t) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(t,C,X) ∧ Md_receipt_spec_d(ω,C,X,Q',D,R,E,D',K')⟫

set_predicate Md_jump_d / md_jump_m[𝒞] (ω κ z o p a b) in M using I :=
  ⟪∃ A E O ℓ T S D R K Q A' E' O' ℓ' T' S' D' R' K' Q',
    Md_stage_record_d(a,A,E,O,ℓ,T,S,D,R,K,Q) ∧ Md_stage_record_d(b,A',E',O',ℓ',T',S',D',R',K',Q') ∧
    Md_cost_d(ω,κ,D,T,R,T',R') ∧ Md_finite_add_d(ω,A,A') ∧ (∃ r ∈ A', r ∉ A) ∧
    Md_task_effect_d(ω,z,o,p,D,R,E,A',D',K',Q')⟫

set_predicate Md_limit_record_d / md_limit_record_m[𝒞] (H s) in M using I :=
  ⟪∃ A E O ℓ T S D R K Q, Md_stage_record_d(s,A,E,O,ℓ,T,S,D,R,K,Q) ∧
    Md_limit_fields_d(H,A,E,O,ℓ,T,S,D,R,K,Q)⟫

/-- 读出初段的长度，分别执行初值、既定后继任务或极限延拓。 -/
set_predicate Md_transition_d / md_transition_m[𝒞] (ω κ c B z o F S a₀ H s) in M using I :=
  ⟪Md_ready_d(ω,κ,c,B,z,F,s) ∧
    (∀ i a, Formula.satisfies_orderedPairMem_iff(i,a,H) → Md_record_grow_d(a,s)) ∧
    ∃ α, Formula.satisfies_isSequenceOfLength_iff(H,α) ∧
      ((∀ x, x ∉ α) → Formula.satisfies_extensionalEq_iff_eq(s,a₀)) ∧
      (∀ i, Formula.satisfies_isSuccessor_iff(α,i) → ∃ a p, Formula.satisfies_orderedPairMem_iff(i,a,H) ∧
        Formula.satisfies_orderedPairMem_iff(i,p,S) ∧ Md_jump_d(ω,κ,z,o,p,a,s)) ∧
      (Formula.satisfies_isLimitOrdinal_iff(α) → Md_limit_record_d(H,s))⟫

theorem md_receipt_grow_l {ω C X Q : M.Domain} {a v w : Md_stage M}
    (g : Md_stage_grow_d I v w) (d : M.IsDomainOf I v.active v.core) (d' : M.IsDomainOf I w.active w.core)
    (r : Md_pair_receipt_d I ω C X Q a v) : Md_pair_receipt_d I ω C X Q a w := by
  have keep {K m} (ck : M.PairMember I C K v.core) (mk : M.mem m K) :
      ∃ W, M.PairMember I C W w.core ∧ M.mem m W := by
    obtain ⟨W,cw⟩ := (d' C).mp (g.active C ((d C).mpr ⟨K,ck⟩))
    exact ⟨W,cw,g.cores C K W ck cw m mk⟩
  rcases r with cq | ⟨no,cd,K,r,ck,rk⟩ | ⟨cd,J,Y,idx,y,rep⟩
  · exact .inl cq
  · obtain ⟨L,cl,rl⟩ := keep ck rk
    exact .inr (.inl ⟨no,g.active C cd,L,r,cl,rl⟩)
  · refine .inr (.inr ⟨cd,J,Y,idx,y,rep.imp_right ?_⟩)
    rintro ⟨K,m,r,ck,mk,inf,rm,rx⟩
    obtain ⟨L,cl,ml⟩ := keep ck mk
    exact ⟨L,m,r,cl,ml,inf,rm,rx⟩

theorem md_succ_not_limit_l (ext : Extensional M) {α i : M.Domain}
    (s : M.SuccessorOf α i) (l : M.IsLimitOrdinal α) : False := by
  obtain ⟨j,ja,ij⟩ := l.2.2 i s.predecessor_mem
  rcases (s j).mp ja with ji | eq
  · exact l.1.wellOrder.linear.irrefl j ja ((l.1.mem ja).transitive i ij j ji)
  · exact l.1.wellOrder.linear.irrefl i s.predecessor_mem ((ext.eq_of_same_members j i eq) ▸ ij)

theorem md_transition_domain_l (ext : Extensional M) {ω κ c B z o F S a₀ H I₀ s : M.Domain}
    (len : M.IsSequenceOfLength I H I₀) (step : Md_transition_d I ω κ c B z o F S a₀ H s) :
    ((∀ x, ¬ M.mem x I₀) → s = a₀) ∧
    (∀ i, M.SuccessorOf I₀ i → ∃ a p, M.PairMember I i a H ∧ M.PairMember I i p S ∧ Md_jump_d I ω κ z o p a s) ∧
    (M.IsLimitOrdinal I₀ → Md_limit_record_d I H s) := by
  obtain ⟨α,l,h⟩ := step.2.2
  exact md_fn_domain_eq_l I ext l.2.2 len.2.2 ▸ h

/-- 逐行读取实际递归图，得到供极限步骤使用的内部历史。 -/
theorem md_read_recursion_l (ext : Extensional M) {ω κ c B z o F S a₀ H α : M.Domain}
    (r : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S a₀) H α) :
    Md_stage_history_d I ω κ c B z F H α := by
  refine ⟨r.1,?_,?_,?_,?_,?_⟩
  · intro i ia
    obtain ⟨s,is⟩ := (r.1.2.2 i).mp ia
    obtain ⟨R,rs,step⟩ := r.2 i ia s is
    obtain ⟨A,E,O,ℓ,T,G,D,P,K,Q,record,ok,ledger,_⟩ := step.1
    exact ⟨⟨A,E,O,ℓ,T,G,D,P,K⟩,Q,⟨s,is,record⟩,(md_completed_read_l I).mp ok,ledger⟩
  · intro i j a b Q P ij ia jb
    obtain ⟨s,is,sa⟩ := ia
    obtain ⟨t,jt,tb⟩ := jb
    obtain ⟨R,rs,step⟩ := r.2 j ((r.1.2.2 j).mpr ⟨t,jt⟩) t jt
    obtain ⟨A,E,O,ℓ,T,G,D,V,K,Q',A',E',O',ℓ',T',G',D',V',K',P',p,q,g,sub⟩ :=
      step.2.1 i s ((rs.2 i s).mpr ⟨ij,is⟩)
    obtain ⟨rfl,rfl⟩ := md_record_eq_l I (a := ⟨A,E,O,ℓ,T,G,D,V,K⟩) p sa
    obtain ⟨rfl,rfl⟩ := md_record_eq_l I (a := ⟨A',E',O',ℓ',T',G',D',V',K'⟩) q tb
    exact ⟨(md_grow_read_l I).mp g,sub⟩
  · intro i j a b Q P ij ia jb
    obtain ⟨s,is,sa⟩ := ia
    obtain ⟨t,jt,tb⟩ := jb
    have jα := (r.1.2.2 j).mpr ⟨t,jt⟩
    obtain ⟨R,rs,step⟩ := r.2 j jα t jt
    obtain ⟨u,p,iu,ip,move⟩ := (md_transition_domain_l I ext (r.1.restriction jα rs) step).2.1 i ij
    have us := r.1.2.1.2 i u s ((rs.2 i u).mp iu).2 is
    obtain ⟨A,E,O,ℓ,T,G,D,V,K,Q',A',E',O',ℓ',T',G',D',V',K',P',p,q,cost,_⟩ := move
    obtain ⟨rfl,rfl⟩ := md_record_eq_l I (a := ⟨A,E,O,ℓ,T,G,D,V,K⟩) (us ▸ p) sa
    obtain ⟨rfl,rfl⟩ := md_record_eq_l I (a := ⟨A',E',O',ℓ',T',G',D',V',K'⟩) q tb
    exact cost
  · intro i a Q lim ia
    obtain ⟨s,is,sa⟩ := ia
    have iα := (r.1.2.2 i).mpr ⟨s,is⟩
    obtain ⟨R,rs,step⟩ := r.2 i iα s is
    obtain ⟨A,E,O,ℓ,T,G,D,V,K,Q',p,q⟩ :=
      (md_transition_domain_l I ext (r.1.restriction iα rs) step).2.2 lim
    obtain ⟨rfl,rfl⟩ := md_record_eq_l I (a := ⟨A,E,O,ℓ,T,G,D,V,K⟩) p sa
    exact ⟨R,rs,q⟩
  · intro i a Q ia
    obtain ⟨s,is,sa⟩ := ia
    obtain ⟨_,_,step⟩ := r.2 i ((r.1.2.2 i).mpr ⟨s,is⟩) s is
    obtain ⟨A,E,O,ℓ,T,G,D,R,K,P,record,_,_,full⟩ := step.1
    exact (md_record_eq_l I (a := ⟨A,E,O,ℓ,T,G,D,R,K⟩) record sa).1 ▸ full

end PseudocompactMAD
