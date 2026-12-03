import PseudocompactMAD.CoveredVisit

/-! # 核心强有限交与整块命中 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_upper_cover_d / md_upper_cover_m[𝒞] (ω C J A X) in M using I :=
  ⟪∃ H b, H ⊆ A ∧ Finite_d(ω,H) ∧ b ∈ ω ∧
    ∀ n ∈ J, ∀ V, Formula.satisfies_orderedPairMem_iff(n,V,C) →
      ∀ x ∈ V, x ∉ X → x ∈ b ∨ ∃ a ∈ H, x ∈ a⟫

set_predicate Md_core_hits_d / md_core_hits_m[𝒞] (ω C J K) in M using I :=
  ⟪∀ X, X ⊆ ω → (∀ a ∈ K, Md_almost_d(ω,a,X)) →
    ∀ G, G ⊆ K → Finite_d(ω,G) → ∀ b ∈ ω,
      ∃ n ∈ J, ∃ V, b ∈ n ∧ Formula.satisfies_orderedPairMem_iff(n,V,C) ∧
        V ⊆ X ∧ ∀ a ∈ G, Md_trace_d(C,a,n)⟫

set_predicate Md_core_trim_d / md_core_trim_m[𝒞] (ω C J K X H) in M using I :=
  ⟪∃ Q b, Q ⊆ K ∧ Finite_d(ω,Q) ∧ b ∈ ω ∧
    ∀ n ∈ J, b ∈ n → (∀ e ∈ Q, Md_trace_d(C,e,n)) →
      ∀ V, Formula.satisfies_orderedPairMem_iff(n,V,C) →
        ∀ x ∈ V, (∃ a ∈ H, x ∈ a) → x ∈ X⟫

private set_predicate Md_trim_test_d / md_trim_test_m[𝒞] (ω C J K X A H) in M using I :=
  ⟪H ⊆ A → Md_core_trim_d(ω,C,J,K,X,H)⟫

/-- 逐个处理有限覆盖族。核外成员添入拒绝见证，核内成员只需提高截断。 -/
theorem md_core_trim_l (Z : M.Models ZFC) {ω C J A K X H : M.Domain}
    (hω : M.IsOmega ω) (bc : Md_blocks_d I ω C) (jw : M.MemberSubset J ω)
    (rej : ∀ a, M.mem a A → ¬ M.mem a K → Md_rejected_d I ω C J K a)
    (almost : ∀ a, M.mem a K → Md_almost_d ω a X) (ha : M.MemberSubset H A) (hf : Finite_d I ω H) :
    Md_core_trim_d I ω C J K X H := by
  classical
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨e,empty⟩ := KP.exists_empty Kp
  obtain ⟨z,_,zw⟩ := hω.1.1
  have ef := ZF.finite_empty_l I h hω empty
  let φ : UnarySchema 6 := {code := closedₛ md_trim_test_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push J |>.push K |>.push X |>.push A
  have sat D : φ.denote η D ↔ Md_trim_test_d I ω C J K X A D := readₛ md_trim_test_sat_l I h.1 ..
  apply (sat H).mp (ZF.finite_ind_l I h hω φ η ?_ ?_ H hf) ha
  · intro D de
    exact (sat D).mpr (fun _ => ⟨e,z,fun x xe => (empty x xe).elim,ef,zw,
      fun _ _ _ _ _ _ _ _ h => h.elim fun x hx => (de x hx.1).elim⟩)
  · intro D a E _ ih ins
    apply (sat E).mpr
    intro ea
    obtain ⟨Q,b,qk,qf,bw,trim⟩ := (sat D).mp ih (fun x xd => ea x ((ins x).mpr (.inl xd)))
    have aa := ea a ((ins a).mpr (.inr rfl))
    obtain ⟨W,k,wk,wf,kw,one⟩ :
        ∃ W k, M.MemberSubset W K ∧ Finite_d I ω W ∧ M.mem k ω ∧
          ∀ n, M.mem n J → M.mem k n → (∀ d, M.mem d W → Md_trace_d I C d n) →
            ∀ V, M.PairMember I n V C → ∀ x, M.mem x V → M.mem x a → M.mem x X := by
      by_cases ak : M.mem a K
      · obtain ⟨l,lw,tail⟩ := almost a ak
        obtain ⟨m,mw,avoid⟩ := md_block_hits_bound_l I Z hω bc lw
        exact ⟨e,m,fun x xe => (empty x xe).elim,ef,mw,fun n nj mn _ V nv x xv xa =>
          tail x xa (avoid n V nv (md_nat_asymm_l Kp hω (jw n nj) mn) x xv)⟩
      · obtain ⟨W,k,wk,wf,kw,no⟩ := rej a aa ak
        exact ⟨W,k,wk,wf,kw,fun n nj kn hit V nv x xv xa => (no n nj kn ⟨V,x,nv,xv,xa⟩ hit).elim⟩
    obtain ⟨R,r⟩ := KP.exists_unionOfTwo Kp Q W
    obtain ⟨m,mw,_,_,above⟩ := md_omega_max_l Kp hω bw kw
    refine ⟨R,m,fun x xr => ((r x).mp xr).elim (qk x) (wk x),ZF.finite_union_l I h hω qf wf r,mw,?_⟩
    intro n nj mn hit V nv x xv hx
    obtain ⟨bn,kn⟩ := above n (jw n nj) mn
    obtain ⟨d,de,xd⟩ := hx
    rcases (ins d).mp de with dd | rfl
    · exact trim n nj bn (fun g gq => hit g ((r g).mpr (.inl gq))) V nv x xv ⟨d,dd,xd⟩
    · exact one n nj kn (fun g gw => hit g ((r g).mpr (.inr gw))) V nv x xv xd

/-- 把有限漏点覆盖转化为任意晚的整块，并同时保持指定的核内命中。 -/
theorem md_core_hits_l (Z : M.Models ZFC) {ω C J A K : M.Domain}
    (hω : M.IsOmega ω) (bc : Md_blocks_d I ω C) (jw : M.MemberSubset J ω)
    (sfip : Md_sfip_d I ω C J K)
    (reject : ∀ a, M.mem a A → ¬ M.mem a K → Md_rejected_d I ω C J K a)
    (upper : ∀ X, M.MemberSubset X ω → (∀ a, M.mem a K → Md_almost_d ω a X) →
      Md_upper_cover_d I ω C J A X) : Md_core_hits_d I ω C J K := by
  classical
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  intro X xw almost G gk gf b bw
  obtain ⟨H,l,ha,hf,lw,cover⟩ := upper X xw almost
  obtain ⟨Q,k,qk,qf,kw,trim⟩ := md_core_trim_l I Z hω bc jw reject almost ha hf
  obtain ⟨m,mw,avoid⟩ := md_block_hits_bound_l I Z hω bc lw
  obtain ⟨s,sw,_,_,sk⟩ := md_omega_max_l Kp hω kw mw
  obtain ⟨t,tw,_,_,tb⟩ := md_omega_max_l Kp hω sw bw
  obtain ⟨P,p⟩ := KP.exists_unionOfTwo Kp Q G
  obtain ⟨n,nj,tn,hit⟩ := sfip P (fun x xp => ((p x).mp xp).elim (qk x) (gk x))
    (ZF.finite_union_l I h hω qf gf p) t tw
  have nw := jw n nj
  obtain ⟨sn,bn⟩ := tb n nw tn
  obtain ⟨kn,mn⟩ := sk n nw sn
  obtain ⟨V,nv⟩ := (bc.domain n).mp nw
  refine ⟨n,nj,V,bn,nv,?_,fun a ag => hit a ((p a).mpr (.inr ag))⟩
  intro x xv
  apply Classical.byContradiction
  intro xx
  rcases cover n nj V nv x xv xx with xl | hx
  · exact avoid n V nv (md_nat_asymm_l Kp hω nw mn) x xv xl
  · exact xx (trim n nj kn (fun a aq => hit a ((p a).mpr (.inl aq))) V nv x xv hx)

end PseudocompactMAD
