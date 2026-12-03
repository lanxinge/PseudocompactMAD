import PseudocompactMAD.CoreBlocks
import PseudocompactMAD.VietorisTopology

/-! # 从整块命中到 Vietoris 聚点 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_viet_cluster_d / md_viet_cluster_m[𝒞] (ω C L ν K) in M using I :=
  ⟪K ∈ L ∧ ∀ W ∈ ν, K ∈ W → ∀ b ∈ ω, ∃ n ∈ ω, ∃ V ∈ W,
    b ∈ n ∧ Formula.satisfies_orderedPairMem_iff(n,V,C)⟫

set_predicate Md_viet_converges_d / md_viet_converges_m[𝒞] (ω C J L ν K) in M using I :=
  ⟪K ∈ L ∧ ∀ W ∈ ν, K ∈ W → ∃ b ∈ ω, ∀ n ∈ J, b ∈ n →
    ∀ V, Formula.satisfies_orderedPairMem_iff(n,V,C) → V ∈ W⟫

/-- 沿共尾指标的收敛给出原序列的聚点。 -/
theorem md_viet_converges_cluster_l (Kp : M.Models KP) {ω C J L ν K : M.Domain}
    (hω : M.IsOmega ω) (dom : M.IsDomainOf I ω C) (j : Md_cof_d ω J)
    (r : Md_viet_converges_d I ω C J L ν K) : Md_viet_cluster_d I ω C L ν K := by
  refine ⟨r.1,?_⟩
  intro W wn kw b bw
  obtain ⟨t,tw,tail⟩ := r.2 W wn kw
  obtain ⟨m,mw,_,_,past⟩ := md_omega_max_l Kp hω bw tw
  obtain ⟨n,nj,mn⟩ := j.2 m mw
  have nw := j.1 n nj
  obtain ⟨bn,tn⟩ := past n nw mn
  obtain ⟨V,nv⟩ := (dom n).mp nw
  exact ⟨n,nw,V,tail n nj tn V nv,bn,nv⟩

theorem md_viet_cluster_iff_l (h : M.Models ZF) {ω C P τ L ν K : M.Domain}
    (v : Md_vietoris_d I ω P τ L ν) :
    Md_viet_cluster_d I ω C L ν K ↔ M.mem K L ∧
      ∀ G, Md_viet_family_d I ω τ G → Md_viet_neigh_d G K → ∀ b, M.mem b ω →
        ∃ n V, M.mem n ω ∧ M.mem b n ∧ M.PairMember I n V C ∧ M.mem V L ∧ Md_viet_neigh_d G V := by
  refine ⟨fun k => ⟨k.1,?_⟩,fun k => ⟨k.1,?_⟩⟩
  · intro G g gk b bw
    obtain ⟨W,w,read⟩ := md_viet_basic_l I h v g
    obtain ⟨n,nw,V,vw,bn,nv⟩ := k.2 W w ((read K).mpr ⟨k.1,gk⟩) b bw
    exact ⟨n,V,nw,bn,nv,(read V).mp vw⟩
  · intro W w kw b bw
    obtain ⟨G,g,gk,sub⟩ := ((v.opens W).mp w).2 K kw
    obtain ⟨n,V,nw,bn,nv,vl,vg⟩ := k.2 G g gk b bw
    exact ⟨n,nw,V,sub V vl vg,bn,nv⟩

theorem md_block_closed_l (h : M.Models ZF) {ω C A P τ n V : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (aw : ∀ r, M.mem r A → M.MemberSubset r ω)
    (bc : Md_blocks_d I ω C) (nv : M.PairMember I n V C) : Md_closed_point_d P τ V := by
  obtain ⟨vw,fin,ne⟩ := bc.block n V nv
  obtain ⟨b,bw,cut⟩ := (md_bdd_finite_l I h hω vw).mpr fin
  exact md_psi_closed_bdd_l (ZF.modelsKP h) ψ aw (fun x xv => (ψ.carrier x).mpr (.inl (vw x xv)))
    ne bw (fun x xv _ => cut x xv)

private set_predicate Md_lower_test_d / md_lower_test_m[𝒞] (ω K W) in M using I :=
  ⟪(∀ U ∈ W, ∃ a ∈ K, a ∈ U ∧ Md_almost_d(ω,a,U)) →
    ∃ Q b, Q ⊆ K ∧ Finite_d(ω,Q) ∧ b ∈ ω ∧
      ∀ U ∈ W, ∃ a ∈ Q, ∀ x ∈ a, x ∉ b → x ∈ U⟫

private theorem md_lower_select_l (h : M.Models ZF) {ω K W : M.Domain}
    (hω : M.IsOmega ω) (fin : Finite_d I ω W) : Md_lower_test_d I ω K W := by
  let Kp := ZF.modelsKP h
  obtain ⟨e,empty⟩ := KP.exists_empty Kp
  obtain ⟨z,_,zw⟩ := hω.1.1
  let φ : UnarySchema 2 := {code := closedₛ md_lower_test_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push K
  have sat W : φ.denote η W ↔ Md_lower_test_d I ω K W := readₛ md_lower_test_sat_l I h.1 ..
  apply (sat W).mp (ZF.finite_ind_l I h hω φ η ?_ ?_ W fin)
  · intro D de
    exact (sat D).mpr (fun _ => ⟨e,z,fun x xe => (empty x xe).elim,ZF.finite_empty_l I h hω empty,zw,
      fun U ud => (de U ud).elim⟩)
  · intro D U E _ ih ins
    apply (sat E).mpr
    intro meet
    obtain ⟨Q,b,qk,qf,bw,old⟩ := (sat D).mp ih (fun V vd => meet V ((ins V).mpr (.inl vd)))
    obtain ⟨a,ak,au,t,tw,tail⟩ := meet U ((ins U).mpr (.inr rfl))
    obtain ⟨R,r⟩ := KP.exists_insert Kp Q a
    obtain ⟨m,mw,bm,tm,_⟩ := md_omega_max_l Kp hω bw tw
    refine ⟨R,m,fun x xr => ((r x).mp xr).elim (qk x) (fun e => e.symm ▸ ak),
      ZF.finite_insert_l I h hω qf r,mw,?_⟩
    intro V ve
    rcases (ins V).mp ve with vd | rfl
    · obtain ⟨p,pq,pu⟩ := old V vd
      exact ⟨p,(r p).mpr (.inl pq),fun x xp xm => pu x xp (fun xb => xm (bm x xb))⟩
    · exact ⟨a,(r a).mpr (.inr rfl),fun x xa xm => tail x xa (fun xt => xm (tm x xt))⟩

/-- 上邻域取自然数部分。下邻域选有限个实际代表，并统一越过它们的有限例外。 -/
private theorem md_viet_neigh_blocks_l (Z : M.Models ZFC) {ω A P τ C K W : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (aw : ∀ r, M.mem r A → M.MemberSubset r ω)
    (bc : Md_blocks_d I ω C) (ka : M.MemberSubset K A)
    (w : Md_viet_family_d I ω τ W) (kn : Md_viet_neigh_d W K) :
    ∃ X G b, M.MemberSubset X ω ∧ (∀ r, M.mem r K → Md_almost_d ω r X) ∧
      M.MemberSubset G K ∧ Finite_d I ω G ∧ M.mem b ω ∧
      ∀ n V, M.mem n ω → M.mem b n → M.PairMember I n V C →
        M.MemberSubset V X → (∀ r, M.mem r G → Md_trace_d I C r n) → Md_viet_neigh_d W V := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨U,u⟩ := KP.exists_union Kp W
  obtain ⟨X,x⟩ := KP.intersection_exists_d Kp ω U
  have tails V vw r rk rv : Md_almost_d ω r V := ((ψ.opens V).mp (w.1 V vw)).2 r (ka r rk) rv
  obtain ⟨G,t,gk,gf,tw,lower⟩ := md_lower_select_l I h hω w.2.1 (by
    intro V vw
    obtain ⟨r,rk,rv⟩ := kn.2 V vw
    exact ⟨r,rk,rv,tails V vw r rk rv⟩)
  obtain ⟨b,bw,avoid⟩ := md_block_hits_bound_l I Z hω bc tw
  refine ⟨X,G,b,fun n nx => ((x n).mp nx).1,?_,gk,gf,bw,?_⟩
  · intro r rk
    obtain ⟨V,vw,rv⟩ := kn.1 r rk
    obtain ⟨s,sw,tail⟩ := tails V vw r rk rv
    exact ⟨s,sw,fun y yr ys => (x y).mpr ⟨aw r (ka r rk) y yr,(u y).mpr ⟨V,vw,tail y yr ys⟩⟩⟩
  · intro n V nw bn nv vx hits
    refine ⟨fun y yv => (u y).mp (((x y).mp (vx y yv)).2),?_⟩
    intro O ow
    obtain ⟨r,rg,tail⟩ := lower O ow
    obtain ⟨B,y,nb,yb,yr⟩ := hits r rg
    have yv := bc.graph.2 n B V nb nv ▸ yb
    exact ⟨y,yv,tail y yr (avoid n V nv (md_nat_asymm_l Kp hω nw bn) y yv)⟩

/-- 核心属于完整闭集空间，且每个 Vietoris 邻域含任意晚的块。 -/
theorem md_core_vietoris_l (Z : M.Models ZFC) {ω A P τ L ν C J K : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (v : Md_vietoris_d I ω P τ L ν)
    (a : ∀ r, M.mem r A → Md_cof_d ω r) (bc : Md_blocks_d I ω C) (jw : M.MemberSubset J ω)
    (ka : M.MemberSubset K A) (nonempty : ∃ r, M.mem r K)
    (hits : Md_core_hits_d I ω C J K) : Md_viet_cluster_d I ω C L ν K := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  have kl := (v.closed K).mpr (md_psi_core_closed_l Kp hω ψ a ka nonempty)
  apply (md_viet_cluster_iff_l I h v).mpr
  refine ⟨kl,?_⟩
  intro W w kn t tw
  obtain ⟨X,G,b,xw,almost,gk,gf,bw,into⟩ := md_viet_neigh_blocks_l I Z hω ψ (fun r ra => (a r ra).1) bc ka w kn
  obtain ⟨s,sw,_,_,past⟩ := md_omega_max_l Kp hω bw tw
  obtain ⟨n,nj,V,sn,nv,vx,hit⟩ := hits X xw almost G gk gf s sw
  obtain ⟨bn,tn⟩ := past n (jw n nj) sn
  exact ⟨n,V,jw n nj,tn,nv,(v.closed V).mpr (md_block_closed_l I h hω ψ (fun r ra => (a r ra).1) bc nv),
    into n V (jw n nj) bn nv vx hit⟩

/-- 有限覆盖分支沿原共同指标集收敛。 -/
theorem md_resolved_vietoris_l (Z : M.Models ZFC) {ω A P τ L ν C J K : M.Domain}
    (hω : M.IsOmega ω) (ψ : Md_psi_d ω A P τ) (v : Md_vietoris_d I ω P τ L ν)
    (a : ∀ r, M.mem r A → Md_cof_d ω r) (bc : Md_blocks_d I ω C)
    (done : Md_resolved_d I ω C A J K) : Md_viet_converges_d I ω C J L ν K := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨j,ka,fin,ne,rows⟩ := done
  refine ⟨(v.closed K).mpr (md_psi_core_closed_l Kp hω ψ a ka ne),?_⟩
  intro W ww kw
  obtain ⟨U,u,ku,inW⟩ := ((v.opens W).mp ww).2 K kw
  obtain ⟨X,G,b,_,almost,gk,_,bw,into⟩ := md_viet_neigh_blocks_l I Z hω ψ (fun r ra => (a r ra).1) bc ka u ku
  obtain ⟨Q,s,qk,_,sw,trim⟩ := md_core_trim_l I Z hω bc j.1
    (A := K) (H := K) (fun _ rk no => (no rk).elim) almost (fun _ => id) fin
  obtain ⟨t,tw,_,_,past⟩ := md_omega_max_l Kp hω bw sw
  refine ⟨t,tw,fun n nj tn V nv => ?_⟩
  obtain ⟨bn,sn⟩ := past n (j.1 n nj) tn
  have row := rows n nj V nv
  have vx : M.MemberSubset V X := fun x xv =>
    trim n nj sn (fun r rq => row.2 r (qk r rq)) V nv x xv (row.1 x xv)
  exact inW V ((v.closed V).mpr (md_block_closed_l I h hω ψ (fun r ra => (a r ra).1) bc nv))
    (into n V (j.1 n nj) bn nv vx (fun r rg => row.2 r (gk r rg)))

end PseudocompactMAD
