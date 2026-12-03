import PseudocompactMAD.StageMember

/-! # 核心的强有限交和永久拒绝见证 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_trace_d / md_trace_m[𝒞] (C a n) in M using I :=
  ⟪∃ V x, Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ x ∈ V ∧ x ∈ a⟫

set_predicate Md_sfip_d / md_sfip_m[𝒞] (ω C J K) in M using I :=
  ⟪∀ Q, Q ⊆ K → Finite_d(ω, Q) → ∀ b ∈ ω, ∃ n ∈ J, b ∈ n ∧ ∀ a ∈ Q, Md_trace_d(C, a, n)⟫

set_predicate Md_rejected_d / md_rejected_m[𝒞] (ω C J K a) in M using I :=
  ⟪∃ Q b, Q ⊆ K ∧ Finite_d(ω, Q) ∧ b ∈ ω ∧
    ∀ n ∈ J, b ∈ n → Md_trace_d(C, a, n) → ¬ (∀ e ∈ Q, Md_trace_d(C, e, n))⟫

set_predicate Md_insert_d / md_insert_m (A a B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ A ∨ Formula.satisfies_extensionalEq_iff_eq(x, a)⟫

set_predicate Md_core_test_d / md_core_test_m[𝒞] (ω C J K a L) in M using I :=
  ⟪(Md_insert_d(K, a, L) ∧ Md_sfip_d(ω, C, J, L)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(L, K) ∧ ¬ ∃ Q, Md_insert_d(K, a, Q) ∧ Md_sfip_d(ω, C, J, Q))⟫

set_predicate Md_core_d / md_core_m[𝒞] (ω C J A K) in M using I :=
  ⟪K ⊆ A ∧ Md_sfip_d(ω, C, J, K) ∧ ∀ a ∈ A, a ∉ K → Md_rejected_d(ω, C, J, K, a)⟫

theorem md_core_choose_l (Kp : M.Models KP) (ω C J K a : M.Domain) :
    ∃ L, Md_core_test_d I ω C J K a L ∧ ∀ L', Md_core_test_d I ω C J K a L' → L' = L := by
  classical
  by_cases good : ∃ L, Md_insert_d K a L ∧ Md_sfip_d I ω C J L
  · obtain ⟨L,l,f⟩ := good
    exact ⟨L,.inl ⟨l,f⟩,fun U h => h.elim (fun u => Kp.1.eq_of_same_members U L fun x =>
      (u.1 x).trans (l x).symm) (fun u => (u.2 ⟨L,l,f⟩).elim)⟩
  · exact ⟨K,.inr ⟨rfl,good⟩,fun U h => h.elim (fun u => (good ⟨U,u⟩).elim) And.left⟩

theorem md_core_test_sub_l {ω C J K a L : M.Domain} (t : Md_core_test_d I ω C J K a L) :
    M.MemberSubset K L := fun x xk => t.elim (fun u => (u.1 x).mpr (.inl xk)) (fun u => u.1.symm ▸ xk)

theorem md_core_reject_l (h : M.Models ZF) {ω C J K a : M.Domain}
    (ng : ¬ ∃ L, Md_insert_d K a L ∧ Md_sfip_d I ω C J L) :
    Md_rejected_d I ω C J K a := by
  let Kp := ZF.modelsKP h
  obtain ⟨L,l⟩ := KP.exists_insert Kp K a
  apply Classical.byContradiction
  intro no
  refine ng ⟨L,l,fun Q ql qf b bw => ?_⟩
  obtain ⟨S,s⟩ := KP.exists_singleton Kp a
  obtain ⟨P,p⟩ := KP.difference_exists_d Kp S Q
  have pk : M.MemberSubset P K := fun x xp =>
    (((l x).mp (ql x ((p x).mp xp).1)).resolve_right fun e => ((p x).mp xp).2 ((s x).mpr e))
  have pf := ZF.finite_subset_l I h qf (fun x xp => ((p x).mp xp).1)
  apply Classical.byContradiction
  intro miss
  refine no ⟨P,b,pk,pf,bw,fun n nj bn hit good => miss ⟨n,nj,bn,fun x xq => ?_⟩⟩
  by_cases e : x = a
  · exact e.symm ▸ hit
  · exact good x ((p x).mpr ⟨xq,fun xs => e ((s x).mp xs)⟩)

theorem md_reject_mono_l {ω C J K L a : M.Domain} (sub : M.MemberSubset K L)
    (bad : Md_rejected_d I ω C J K a) : Md_rejected_d I ω C J L a := by
  obtain ⟨P,b,pk,f,bw,hit⟩ := bad
  exact ⟨P,b,fun x xp => sub x (pk x xp),f,bw,hit⟩

/-- 新实际成员测试一次，旧的有限拒绝见证随核心增长继续有效。 -/
theorem md_core_test_ok_l (h : M.Models ZF) {ω C J A A' K a L : M.Domain}
    (k : Md_core_d I ω C J A K) (a' : Md_insert_d A a A')
    (t : Md_core_test_d I ω C J K a L) : Md_core_d I ω C J A' L := by
  have sub := md_core_test_sub_l I t
  refine ⟨fun x xl => (a' x).mpr ?_,t.elim And.right (fun e => e.1.symm ▸ k.2.1),?_⟩
  · exact t.elim (fun h => ((h.1 x).mp xl).imp_left (k.1 x)) (fun e => .inl (k.1 x (e.1 ▸ xl)))
  · intro x xa xn
    rcases (a' x).mp xa with xa | rfl
    · exact md_reject_mono_l I sub (k.2.2 x xa (fun xk => xn (sub x xk)))
    · rcases t with ⟨ins,_⟩ | ⟨e,ng⟩
      · exact (xn ((ins _).mpr (.inr rfl))).elim
      · exact e.symm ▸ md_core_reject_l I h ng

theorem md_core_test_forced_l (h : M.Models ZF) {ω C J K a L : M.Domain}
    (f : Md_sfip_d I ω C J K) (t : Md_core_test_d I ω C J K a L)
    (hit : ∀ n, M.mem n J → Md_trace_d I C a n) : M.mem a L := by
  rcases t with ⟨ins,_⟩ | ⟨_,no⟩
  · exact (ins a).mpr (.inr rfl)
  · obtain ⟨Q,b,qk,qf,bw,bad⟩ := md_core_reject_l I h no
    obtain ⟨n,nj,bn,meet⟩ := f Q qk qf b bw
    exact (bad n nj bn (hit n nj) meet).elim

end PseudocompactMAD
