import PseudocompactMAD.FiniteDiagonal
import PseudocompactMAD.PsiTopology

/-! # 递增部分的闭包和有限多个下邻域的共同尾段 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_closure_pt_d / md_closure_pt_m (τ A x) in M :=
  ⟪∀ U ∈ τ, x ∈ U → ∃ y ∈ A, y ∈ U⟫

set_predicate Md_closure_d / md_closure_m (P τ A K) in M :=
  ⟪∀ x, x ∈ K ↔ x ∈ P ∧ Md_closure_pt_d(τ,A,x)⟫

theorem md_closure_l (h : M.Models ZF) (P τ A : M.Domain) : ∃ K, Md_closure_d P τ A K := by
  let φ : UnarySchema 2 := {code := closedₛ md_closure_pt_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => τ,fun _ => τ⟩ : Env M 1).push A
  have sat x : φ.denote η x ↔ Md_closure_pt_d τ A x := readₛ md_closure_pt_sat_l ..
  obtain ⟨K,k⟩ := ZF.separation_exists_d h φ η P
  exact ⟨K,fun x => (k x).trans (and_congr_right fun _ => sat x)⟩

private set_predicate Md_closure_avoids_d / md_closure_avoids_m (A U) in M :=
  ⟪∀ x ∈ A, x ∉ U⟫

theorem md_closure_compl_l (h : M.Models ZF) {P τ A K : M.Domain}
    (top : Top_d P τ) (k : Md_closure_d P τ A K) :
    ∃ U, M.mem U τ ∧ ∀ x, M.mem x U ↔ M.mem x P ∧ ¬ M.mem x K := by
  let φ : UnarySchema 1 := {code := closedₛ md_closure_avoids_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have sat U : φ.denote η U ↔ Md_closure_avoids_d A U := readₛ md_closure_avoids_sat_l ..
  obtain ⟨J,j⟩ := ZF.separation_exists_d h φ η τ
  obtain ⟨U,u,ut⟩ := top.2.2.2.2 J (fun V vj => ((j V).mp vj).1)
  refine ⟨U,ut,fun x => ⟨?_,?_⟩⟩
  · rintro xu
    obtain ⟨V,vj,xv⟩ := (u x).mp xu
    obtain ⟨vt,av⟩ := (j V).mp vj
    exact ⟨top.1 V vt x xv,fun xk => (((k x).mp xk).2 V vt xv).elim fun y hy => (sat V).mp av y hy.1 hy.2⟩
  · rintro ⟨xp,xk⟩
    apply Classical.byContradiction
    intro no
    apply xk
    refine (k x).mpr ⟨xp,fun V vt xv => ?_⟩
    apply Classical.byContradiction
    intro meet
    exact no ((u x).mpr ⟨V,(j V).mpr ⟨vt,(sat V).mpr (fun y ya yv => meet ⟨y,ya,yv⟩)⟩,xv⟩)

set_predicate Md_delta_in_d / md_delta_in_m[𝒞] (S G x) in M using I :=
  ⟪∃ n i U V D, Md_delta_at_d(S,G,n,i,U,V,D) ∧ x ∈ U⟫

theorem md_delta_union_exists_l (h : M.Models ZF) {ω S G : M.Domain}
    (s : Md_finite_seq_d I ω S) (g : Md_delta_seq_d I ω S G) :
    ∃ A, M.MemberSubset A ω ∧ ∀ x, M.mem x A ↔ Md_delta_in_d I S G x := by
  let φ : UnarySchema 2 := {code := closedₛ md_delta_in_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => S,fun _ => S⟩ : Env M 1).push G
  have sat x : φ.denote η x ↔ Md_delta_in_d I S G x := readₛ md_delta_in_sat_l I ..
  obtain ⟨A,a⟩ := ZF.separation_exists_d h φ η ω
  refine ⟨A,fun x xa => ((a x).mp xa).1,fun x => (a x).trans ⟨fun h => (sat x).mp h.2,?_⟩⟩
  rintro ⟨n,i,U,V,D,r,xu⟩
  have v := (md_delta_union_l I s g r).1
  have row := r
  obtain ⟨_,_,_,_,iv,_⟩ := row
  exact ⟨(s.finite i V iv).1 x ((v x).mpr (.inl xu)),(sat x).mpr ⟨n,i,U,V,D,r,xu⟩⟩

set_predicate Md_delta_tail_d / md_delta_tail_m[𝒞] (S G K W b) in M using I :=
  ⟪∀ U ∈ W, (∃ x ∈ K, x ∈ U) →
    ∀ n i P V D, b ∈ n → Md_delta_at_d(S,G,n,i,P,V,D) → ∃ x ∈ P, x ∈ U⟫

private set_predicate Md_delta_hits_d / md_delta_hits_m[𝒞] (ω S G τ K W) in M using I :=
  ⟪W ⊆ τ → ∃ b ∈ ω, Md_delta_tail_d(S,G,K,W,b)⟫

/-- 有限多个与闭包相交的开集，从某一阶段起都命中递增部分。 -/
theorem md_delta_tail_l (h : M.Models ZF) {ω S G P τ K A W : M.Domain}
    (hω : M.IsOmega ω) (s : Md_finite_seq_d I ω S) (g : Md_delta_seq_d I ω S G)
    (cl : Md_closure_d P τ A K) (a : ∀ x, M.mem x A ↔ Md_delta_in_d I S G x)
    (wt : M.MemberSubset W τ) (wf : Finite_d I ω W) :
    ∃ b, M.mem b ω ∧ Md_delta_tail_d I S G K W b := by
  let Kp := ZF.modelsKP h
  let o := hω.isOrdinal Kp
  obtain ⟨e,_,ew⟩ := hω.1.1
  let φ : UnarySchema 5 := {code := closedₛ md_delta_hits_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push S |>.push G |>.push τ |>.push K
  have sat W : φ.denote η W ↔ Md_delta_hits_d I ω S G τ K W := readₛ md_delta_hits_sat_l I ..
  apply (sat W).mp (ZF.finite_ind_l I h hω φ η ?_ ?_ W wf) wt
  · exact fun E none => (sat E).mpr fun _ => ⟨e,ew,fun U ue => (none U ue).elim⟩
  · intro E U D _ ih ins
    apply (sat D).mpr
    intro dt
    obtain ⟨b,bw,tail⟩ := (sat E).mp ih (fun V ve => dt V ((ins V).mpr (.inl ve)))
    classical
    by_cases hit : ∃ x, M.mem x K ∧ M.mem x U
    · obtain ⟨x,xk,xu⟩ := hit
      obtain ⟨y,ya,yu⟩ := ((cl x).mp xk).2 U (dt U ((ins U).mpr (.inr rfl))) xu
      obtain ⟨n,i,Q,V,R,nd,yq⟩ := (a y).mp ya
      have nw : M.mem n ω := by
        obtain ⟨p,_,np,_⟩ := nd
        exact (g.domain n).mpr ⟨p,np⟩
      obtain ⟨m,mw,_,_,above⟩ := md_omega_max_l Kp hω bw nw
      refine ⟨m,mw,fun B bd hk j l H X Y mj jd => ?_⟩
      have jw : M.mem j ω := by
        obtain ⟨p,_,jp,_⟩ := jd
        exact (g.domain j).mpr ⟨p,jp⟩
      obtain ⟨bj,nj⟩ := above j jw mj
      rcases (ins B).mp bd with be | rfl
      · exact tail B be hk j l H X Y bj jd
      · exact ⟨y,(md_delta_order_l I s g nj nd jd).1 y yq,yu⟩
    · refine ⟨b,bw,fun B bd hk => ?_⟩
      rcases (ins B).mp bd with be | rfl
      · exact tail B be hk
      · exact (hit hk).elim

end PseudocompactMAD
