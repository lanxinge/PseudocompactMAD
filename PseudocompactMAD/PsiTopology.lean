import PseudocompactMAD.Orthogonal
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology

/-! # 模型内的 Ψ 空间与非空闭集 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}}

set_predicate Md_psi_open_d / md_psi_open_m (ω A P U) in M :=
  ⟪U ⊆ P ∧ ∀ a ∈ A, a ∈ U → Md_almost_d(ω,a,U)⟫

structure Md_psi_d (ω A P τ : M.Domain) : Prop where
  carrier : M.IsUnionOfTwo P ω A
  topology : Top_d P τ
  opens : ∀ U, M.mem U τ ↔ Md_psi_open_d ω A P U

/-- 自然数是孤立点，每个实际成员的邻域包含它的某条自然数尾段。 -/
theorem md_psi_l (h : M.Models ZF) {ω A : M.Domain}
    (hω : M.IsOmega ω) (aw : ∀ a, M.mem a A → M.MemberSubset a ω) :
    ∃ P τ, Md_psi_d ω A P τ := by
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := KP.exists_unionOfTwo K ω A
  obtain ⟨Q,q⟩ := ZF.exists_powerSet h P
  obtain ⟨z,_,zw⟩ := hω.1.1
  let φ : UnarySchema 3 := {code := closedₛ md_psi_open_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A |>.push P
  have sat U : φ.denote η U ↔ Md_psi_open_d ω A P U := readₛ md_psi_open_sat_l ..
  obtain ⟨τ,t⟩ := ZF.separation_exists_d h φ η Q
  have op U : M.mem U τ ↔ Md_psi_open_d ω A P U :=
    (t U).trans ⟨fun k => (sat U).mp k.2,fun u => ⟨(q U).mpr u.1,(sat U).mpr u⟩⟩
  refine ⟨P,τ,p,⟨fun U ut => ((op U).mp ut).1,?_,?_,?_,?_⟩,op⟩
  · exact (op P).mpr ⟨fun _ => id,fun r ra _ => ⟨z,zw,fun x xr _ => (p x).mpr (.inl (aw r ra x xr))⟩⟩
  · obtain ⟨e,empty⟩ := KP.exists_empty K
    exact ⟨e,empty,(op e).mpr ⟨fun x xe => (empty x xe).elim,fun r _ re => (empty r re).elim⟩⟩
  · intro U V ut vt
    obtain ⟨W,w⟩ := KP.intersection_exists_d K U V
    have u := (op U).mp ut
    have v := (op V).mp vt
    refine ⟨W,w,(op W).mpr ⟨fun x xw => u.1 x ((w x).mp xw).1,?_⟩⟩
    intro r ra rw
    obtain ⟨i,iw,tail₁⟩ := u.2 r ra ((w r).mp rw).1
    obtain ⟨j,jw,tail₂⟩ := v.2 r ra ((w r).mp rw).2
    obtain ⟨b,bw,ib,jb,_⟩ := md_omega_max_l K hω iw jw
    exact ⟨b,bw,fun x xr xb => (w x).mpr ⟨tail₁ x xr (fun xi => xb (ib x xi)),tail₂ x xr (fun xj => xb (jb x xj))⟩⟩
  · intro D dt
    obtain ⟨U,u⟩ := KP.exists_union K D
    refine ⟨U,u,(op U).mpr ⟨fun x xu => ((u x).mp xu).elim fun V hv => ((op V).mp (dt V hv.1)).1 x hv.2,?_⟩⟩
    intro r ra ru
    obtain ⟨V,vd,rv⟩ := (u r).mp ru
    exact (((op V).mp (dt V vd)).2 r ra rv).imp fun b hb => ⟨hb.1,fun x xr xb => (u x).mpr ⟨V,vd,hb.2 x xr xb⟩⟩

set_predicate Md_closed_point_d / md_closed_point_m (P τ F) in M :=
  ⟪F ⊆ P ∧ (∃ x, x ∈ F) ∧ ∃ U ∈ τ, ∀ x, x ∈ U ↔ x ∈ P ∧ x ∉ F⟫

/-- 由实际幂集分离出整个非空闭集空间，闭集大小不限。 -/
theorem md_closed_space_l (h : M.Models ZF) (P τ : M.Domain) :
    ∃ L, ∀ F, M.mem F L ↔ Md_closed_point_d P τ F := by
  obtain ⟨Q,q⟩ := ZF.exists_powerSet h P
  let φ : UnarySchema 2 := {code := closedₛ md_closed_point_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => P,fun _ => P⟩ : Env M 1).push τ
  have sat F : φ.denote η F ↔ Md_closed_point_d P τ F := readₛ md_closed_point_sat_l ..
  obtain ⟨L,l⟩ := ZF.separation_exists_d h φ η Q
  exact ⟨L,fun F => (l F).trans ⟨fun k => (sat F).mp k.2,fun f => ⟨(q F).mpr f.1,(sat F).mpr f⟩⟩⟩

/-- 自然数部分有界的非空子集是闭集。 -/
theorem md_psi_closed_bdd_l (K : M.Models KP) {ω A P τ F b : M.Domain}
    (ψ : Md_psi_d ω A P τ) (aw : ∀ a, M.mem a A → M.MemberSubset a ω)
    (fp : M.MemberSubset F P) (nonempty : ∃ x, M.mem x F) (bw : M.mem b ω)
    (cut : ∀ x, M.mem x F → M.mem x ω → M.mem x b) :
    Md_closed_point_d P τ F := by
  obtain ⟨U,u⟩ := KP.difference_exists_d K F P
  refine ⟨fp,nonempty,U,(ψ.opens U).mpr ⟨fun x xu => ((u x).mp xu).1,?_⟩,u⟩
  intro r ra _
  exact ⟨b,bw,fun x xr xb => (u x).mpr ⟨(ψ.carrier x).mpr (.inl (aw r ra x xr)),
    fun xf => xb (cut x xf (aw r ra x xr))⟩⟩

theorem md_psi_core_closed_l (K : M.Models KP) {ω A P τ F : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (a : ∀ r, M.mem r A → Md_cof_d ω r)
    (fa : M.MemberSubset F A) (nonempty : ∃ x, M.mem x F) : Md_closed_point_d P τ F := by
  obtain ⟨e,_,ew⟩ := hω.1.1
  exact md_psi_closed_bdd_l K ψ (fun r ra => (a r ra).1) (fun x xf => (ψ.carrier x).mpr (.inr (fa x xf))) nonempty ew
    (fun x xf xw => (((md_cof_iff_l K hω (a x (fa x xf)).1).mp (a x (fa x xf)))
      ⟨x,xw,fun _ => id⟩).elim)

end PseudocompactMAD
