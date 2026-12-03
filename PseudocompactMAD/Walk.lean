import PseudocompactMAD.Diagonal
import PseudocompactMAD.Labels

/-! # 冻结每层的分裂图并读取内部二叉分支 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_move_at_d / md_move_at_m[𝒞] (W G i t) in M using I :=
  ⟪∃ j p q D A E B U S a, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_orderedPairMem_iff(i, p, G) ∧ Formula.satisfies_orderedPairMem_iff(j, q, G) ∧
    KPair_d(p, D, A) ∧ KPair_d(q, E, B) ∧ Formula.satisfies_orderedPairMem_iff(i, U, W) ∧
    KPair_d(t, S, a) ∧ Md_update_d(A, D, U, E, B, S, a)⟫

/-- 对整条历史一次选定每层共同使用的可调分裂图和固定侧向量。 -/
theorem md_freeze_l (Z : M.Models ZFC) {ω C W G D A : M.Domain}
    (hω : M.IsOmega ω) (dw : M.IsDomainOf I ω W) (g : Md_history_d I ω C W G D A) :
    ∃ K, M.IsSetFunction I K ∧ M.IsDomainOf I ω K ∧
      ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t := by
  let h := ZFC.models_zf_l Z
  let J := kp_pair_l (ZF.modelsKP h)
  let φ : BinarySchema 2 := {code := closedₛ md_move_at_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => W,fun _ => W⟩ : Env M 1).push G
  have sat i t : φ.denote η i t ↔ Md_move_at_d I W G i t := readₛ md_move_at_sat_l I h.1 _ _ _ _ _
  obtain ⟨_,K,k,ht⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro i iw
    obtain ⟨j,s,jw⟩ := hω.1.2 i iw
    obtain ⟨p,ip⟩ := (g.domain i).mp iw
    obtain ⟨q,jq⟩ := (g.domain j).mp jw
    obtain ⟨D,A,pda,_⟩ := g.layer i p ip
    obtain ⟨E,B,qeb,_⟩ := g.layer j q jq
    obtain ⟨U,iu⟩ := (dw i).mp iw
    obtain ⟨S,a,e⟩ := g.step i j p q D A E B U s ip jq pda qeb iu
    obtain ⟨t,tcode⟩ := J.total S a
    exact ⟨t,(sat i t).mpr ⟨j,p,q,D,A,E,B,U,S,a,s,ip,jq,pda,qeb,iu,tcode,e⟩⟩)
  exact ⟨K,k.1,k.2.1,fun i t it => (sat i t).mp (ht i t it)⟩

set_predicate Md_at_layer_d / md_at_layer_m[𝒞] (G i P) in M using I :=
  ⟪∃ p D A, Formula.satisfies_orderedPairMem_iff(i, p, G) ∧ KPair_d(p, D, A) ∧ P ∈ A⟫

/-- 第一个位决定可调层方向，随后使用已同步的固定层方向。 -/
set_predicate Md_follow_d / md_follow_m[𝒞] (z o b U S a P Q) in M using I :=
  ⟪∃ V X, Formula.satisfies_orderedPairMem_iff(P, V, S) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ Md_cell_d(P, V, X)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(b, o) ∧ (∀ x, x ∈ X ↔ x ∈ P ∧ ¬ x ∈ V))) ∧
    Md_pick_d(X, U, a, Q)⟫

theorem md_follow_step_l {z o b U S a P Q : M.Domain} (h : Md_follow_d I z o b U S a P Q) :
    Md_step_d I U S a P Q := by
  obtain ⟨V,X,pv,side,cut⟩ := h
  exact ⟨X,⟨V,pv,side.elim (fun a => .inl a.2) (fun b => .inr b.2)⟩,cut⟩

set_predicate Md_walk_edge_d / md_walk_edge_m[𝒞] (W G K f z o i P Q) in M using I :=
  ⟪∃ t S a U b, Formula.satisfies_orderedPairMem_iff(i, t, K) ∧ KPair_d(t, S, a) ∧
    Formula.satisfies_orderedPairMem_iff(i, U, W) ∧ Formula.satisfies_orderedPairMem_iff(i, b, f) ∧
    Md_at_layer_d(G, i, P) ∧ Md_follow_d(z, o, b, U, S, a, P, Q)⟫

private set_predicate Md_walk_move_d / md_walk_move_m[𝒞] (W G K f z o i P Q) in M using I :=
  ⟪Md_walk_edge_d(W, G, K, f, z, o, i, P, Q) ∨
    (¬ Md_at_layer_d(G, i, P) ∧ Formula.satisfies_extensionalEq_iff_eq(P, Q))⟫

private set_predicate Md_walk_ok_d / md_walk_ok_m[𝒞] (G H i) in M using I :=
  ⟪∀ P, Formula.satisfies_orderedPairMem_iff(i, P, H) → Md_at_layer_d(G, i, P)⟫

set_predicate Md_walk_d / md_walk_m[𝒞] (ω W G K f z o P H) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(ω, H) ∧
    (∀ e, (∀ x, ¬ x ∈ e) → Formula.satisfies_orderedPairMem_iff(e, P, H)) ∧
    (∀ i ∈ ω, Md_walk_ok_d(G, H, i)) ∧
    ∀ i j X Y, Formula.satisfies_isSuccessor_iff(j, i) →
      Formula.satisfies_orderedPairMem_iff(i, X, H) → Formula.satisfies_orderedPairMem_iff(j, Y, H) →
      Md_walk_edge_d(W, G, K, f, z, o, i, X, Y)⟫

namespace Md_walk_d
variable {ω W G K f z o P H : M.Domain} {I}
    (a : Md_walk_d I ω W G K f z o P H)
include a

theorem graph : M.IsSetFunction I H := a.1

theorem domain : M.IsDomainOf I ω H := a.2.1

theorem initial : ∀ e, (∀ x, ¬ M.mem x e) → M.PairMember I e P H := a.2.2.1

theorem valid : ∀ i, M.mem i ω → ∀ Q, M.PairMember I i Q H → Md_at_layer_d I G i Q := a.2.2.2.1

theorem edge : ∀ i j X Y, M.SuccessorOf j i → M.PairMember I i X H →
    M.PairMember I j Y H → Md_walk_edge_d I W G K f z o i X Y := a.2.2.2.2

end Md_walk_d

/-- 任意实际内部二进制分支逐层走在被冻结的储池树中。 -/
theorem md_walk_l (Z : M.Models ZFC) {ω C W G K D A P f B z o : M.Domain}
    (hω : M.IsOmega ω) (g : Md_history_d I ω C W G D A) (w : M.IsSetFunction I W)
    (dk : M.IsDomainOf I ω K)
    (hk : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (b : ∀ x, M.mem x B ↔ x = z ∨ x = o)
    (hf : M.IsSetFunctionFromTo I f ω B) (pa : M.mem P A) :
    ∃ H, Md_walk_d I ω W G K f z o P H := by
  classical
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let J := kp_pair_l Kp
  obtain ⟨V,v⟩ := ZF.exists_powerSet h ω
  obtain ⟨e,he,ew⟩ := hω.1.1
  obtain ⟨p,pc,ep⟩ := g.initial e he
  obtain ⟨D',A',pc',va⟩ := g.layer e p ep
  obtain ⟨rfl,rfl⟩ := J.injective pc pc'
  have pv := (v P).mpr (va.2.2.2 P pa)
  have advance {i j X Y} (ij : M.SuccessorOf j i) (wi : Md_walk_edge_d I W G K f z o i X Y) :
      Md_at_layer_d I G j Y := by
    obtain ⟨t,S,a,U,b,it,ts,iu,_,⟨q,F,E,iq,qfe,xe⟩,xy⟩ := wi
    obtain ⟨j',l,r,F',E',F₁,E₁,U',S',a',ij',il,jr,lfe,rfe,iu',tc,up⟩ := hk i t it
    have eq := Structure.SuccessorOf.eq h.1 ij' ij
    subst j'
    have el := g.graph.2 i q l iq il
    subst l
    obtain ⟨rfl,rfl⟩ := J.injective qfe lfe
    obtain ⟨rfl,rfl⟩ := J.injective ts tc
    have eu := w.2 i U U' iu iu'
    subst U'
    exact ⟨r,F₁,E₁,jr,rfe,(up.2.2.2.2 Y).mpr ⟨X,xe,md_follow_step_l I xy⟩⟩
  let φ : UnarySchema (6+2) := {
    code := closedₛ md_walk_move_m 𝒞 (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((((⟨fun _ => W,fun _ => W⟩ : Env M 1).push G).push K).push f).push z).push o
  have sat i X Y : φ.denote ((η.push i).push X) Y ↔ Md_walk_move_d I W G K f z o i X Y :=
    readₛ md_walk_move_sat_l I h.1 _ _ _ _ _ _ _ _ _ _
  obtain ⟨H,hfH,h₀,hs⟩ := ZFC.indexed_choice_l I Z φ η hω pv (by
    intro i X iw xv
    by_cases cur : Md_at_layer_d I G i X
    · obtain ⟨t,it⟩ := (dk i).mp iw
      obtain ⟨j,l,r,D₀,A₀,D₁,A₁,U,S,a,ij,il,jr,lc,rc,iu,tc,up⟩ := hk i t it
      have here := cur
      obtain ⟨pCur,D',A',iq,qc,xa⟩ := cur
      have el := g.graph.2 i pCur l iq il
      subst l
      obtain ⟨rfl,rfl⟩ := J.injective qc lc
      obtain ⟨vSplit,xSplit⟩ := (up.2.2.1 X).mp xa
      obtain ⟨u,ub,iu'⟩ := hf.2.2 i iw
      obtain ⟨L,R,rr⟩ := md_slice_exists_l Kp X vSplit
      have out Q (q : Md_follow_d I z o u U S a X Q) : M.mem Q V ∧ φ.denote ((η.push i).push X) Q := by
        refine ⟨(v Q).mpr ?_,(sat i X Q).mpr (.inl ⟨t,S,a,U,u,it,tc,iu,iu',here,q⟩)⟩
        exact fun x xq => ((v X).mp xv) x (md_step_subset_l I (md_follow_step_l I q) x xq)
      rcases (b u).mp ub with ez | eo
      · obtain ⟨Q,cut⟩ := md_pick_exists_l Kp L U a
        exact ⟨Q,out Q ⟨vSplit,L,xSplit,.inl ⟨ez,rr.1⟩,cut⟩⟩
      · obtain ⟨Q,cut⟩ := md_pick_exists_l Kp R U a
        exact ⟨Q,out Q ⟨vSplit,R,xSplit,.inr ⟨eo,rr.2⟩,cut⟩⟩
    · exact ⟨X,xv,(sat i X X).mpr (.inr ⟨cur,rfl⟩)⟩)
  have ok : ∀ i, M.mem i ω → Md_walk_ok_d I G H i := by
    let ψ : UnarySchema 2 := {code := closedₛ md_walk_ok_m 𝒞 (.bound 2) (.bound 1) .newest}
    let ξ := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push H
    have read i : ψ.denote ξ i ↔ Md_walk_ok_d I G H i := readₛ md_walk_ok_sat_l I h.1 _ _ _ _
    apply hω.induction (Md_walk_ok_d I G H)
    · obtain ⟨T,s⟩ := ZF.separation_exists_d h ψ ξ ω
      exact ⟨T,fun i => (s i).trans (and_congr_right fun _ => read i)⟩
    · intro z hz Q zq
      have eq := hfH.1.2 z Q P zq (h₀ z hz)
      obtain ⟨r,rc,zr⟩ := g.initial z hz
      exact eq.symm ▸ ⟨r,D,A,zr,rc,pa⟩
    · intro i iw ih j ij Y jy
      obtain ⟨X,_,ix⟩ := hfH.2.2 i iw
      exact advance ij (((sat i X Y).mp (hs i j X Y ij ix jy)).resolve_right (fun b => b.1 (ih X ix)))
  exact ⟨H,⟨hfH.1,hfH.2.1,h₀,ok,fun i j X Y ij ix jy =>
    ((sat i X Y).mp (hs i j X Y ij ix jy)).resolve_right
      (fun b => b.1 (ok i (hfH.input_mem_of_pairMember ix) X ix))⟩⟩

end PseudocompactMAD
