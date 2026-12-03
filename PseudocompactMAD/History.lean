import PseudocompactMAD.Round

/-! # 同步候补的实际内部迭代 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 一层由共同指标域与有限储池族组成。 -/
set_predicate Md_layer_d / md_layer_m[𝒞] (ω C D A) in M using I :=
  ⟪Md_cof_d(ω, D) ∧ Finite_d(ω, A) ∧ Md_joint_d(ω, C, A, D) ∧ ∀ P ∈ A, P ⊆ ω⟫

set_predicate Md_update_d / md_update_m[𝒞] (A D U E B S a) in M using I :=
  ⟪E ⊆ D ∧ Formula.satisfies_isFunction_iff(S) ∧ Formula.satisfies_isDomain_iff(A, S) ∧
    (∀ P V, Formula.satisfies_orderedPairMem_iff(P, V, S) → V ⊆ P) ∧
    ∀ Q, Q ∈ B ↔ ∃ P ∈ A, Md_step_d(U, S, a, P, Q)⟫

private set_predicate Md_layer_code_d / md_layer_code_m[𝒞] (ω C p) in M using I :=
  ⟪∃ D A, KPair_d(p, D, A) ∧ Md_layer_d(ω, C, D, A)⟫

private set_predicate Md_move_d / md_move_m[𝒞] (W i p q) in M using I :=
  ⟪∃ D A E B U S a, KPair_d(p, D, A) ∧ KPair_d(q, E, B) ∧
    Formula.satisfies_orderedPairMem_iff(i, U, W) ∧ Md_update_d(A, D, U, E, B, S, a)⟫

structure Md_history_d (ω C W G D A : M.Domain) : Prop where
  graph : M.IsSetFunction I G
  domain : M.IsDomainOf I ω G
  initial : ∀ o, (∀ x, ¬ M.mem x o) → ∃ p, KPair_d M p D A ∧ M.PairMember I o p G
  layer : ∀ i p, M.PairMember I i p G → ∃ E B, KPair_d M p E B ∧ Md_layer_d I ω C E B
  step : ∀ i j p q E B F H U, M.SuccessorOf j i →
    M.PairMember I i p G → M.PairMember I j q G → KPair_d M p E B → KPair_d M q F H →
    M.PairMember I i U W → ∃ S a, Md_update_d I B E U F H S a

/-- 两侧可调切分和固定保留都只删去点。 -/
theorem md_step_subset_l {U S a P Q : M.Domain} (h : Md_step_d I U S a P Q) : M.MemberSubset Q P := by
  obtain ⟨X,⟨V,_,side⟩,q⟩ := h
  intro x xq
  exact side.elim (fun h => ((h x).mp ((q x).mp xq).1).1)
    (fun h => ((h x).mp ((q x).mp xq).1).1)

/-- 在模型自己的 ω 上迭代同步储池，不要求 ω 在外部标准。 -/
theorem md_history_l (Z : M.Models ZFC) {ω C W D A : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C)
    (w : M.IsSetFunction I W) (dw : M.IsDomainOf I ω W)
    (da : Md_layer_d I ω C D A) :
    ∃ G, Md_history_d I ω C W G D A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let J := InnerModel.kp_pair_l K
  obtain ⟨P,wp⟩ := ZF.exists_powerSet h ω
  obtain ⟨R,pr⟩ := ZF.exists_powerSet h P
  obtain ⟨V,v⟩ := ZF.exists_cartesianProduct h J P R
  let ψ : UnarySchema 2 := {code := closedₛ md_layer_code_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C
  have read p : ψ.denote η p ↔ Md_layer_code_d I ω C p :=
    readₛ md_layer_code_sat_l I h.1 _ _ _ _
  obtain ⟨Y,y⟩ := ZF.separation_exists_d h ψ η V
  have put {p E B} (pair : KPair_d M p E B) (valid : Md_layer_d I ω C E B) : M.mem p Y := by
    refine (y p).mpr ⟨(v p).mpr ⟨E,(wp E).mpr valid.1.1,B,?_,pair⟩,
      (read p).mpr ⟨E,B,pair,valid⟩⟩
    exact (pr B).mpr (fun X xb => (wp X).mpr (valid.2.2.2 X xb))
  obtain ⟨p₀,pd⟩ := J.total D A
  let φ : UnarySchema (1+2) := {
    code := closedₛ md_move_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => W,fun _ => W⟩
  have sat i p q : φ.denote ((ρ.push i).push p) q ↔ Md_move_d I W i p q :=
    readₛ md_move_sat_l I h.1 _ _ _ _ _
  obtain ⟨G,g,g₀,gs⟩ := ZFC.indexed_choice_l I Z φ ρ hω (put pd da) (by
    intro i p iw py
    obtain ⟨D,A,pair,valid⟩ := (read p).mp ((y p).mp py).2
    obtain ⟨U,iu⟩ := (dw i).mp iw
    obtain ⟨E,B,S,a,ec,ed,bf,bg,sf,sd,ss,st⟩ :=
      md_round_l I Z (U := U) hω hC valid.1 valid.2.1 valid.2.2.1
    obtain ⟨q,qc⟩ := J.total E B
    refine ⟨q,put qc ⟨ec,bf,bg,?_⟩,(sat i p q).mpr
      ⟨D,A,E,B,U,S,a,pair,qc,iu,ed,sf,sd,ss,st⟩⟩
    intro Q qb
    obtain ⟨P,pa,pq⟩ := (st Q).mp qb
    exact fun x xq => valid.2.2.2 P pa x (md_step_subset_l I pq x xq))
  refine ⟨G,g.1,g.2.1,fun o oz => ⟨p₀,pd,g₀ o oz⟩,
    fun i p e => (read p).mp ((y p).mp (g.output_mem_of_pairMember e)).2,?_⟩
  intro i j p q E B F H U s ip jq pb qh iu
  obtain ⟨E',B',F',H',U',S,a,pb',qh',iu',res⟩ := (sat i p q).mp (gs i j p q s ip jq)
  obtain ⟨rfl,rfl⟩ := J.injective pb pb'
  obtain ⟨rfl,rfl⟩ := J.injective qh qh'
  have eq := w.2 i U U' iu iu'
  exact ⟨S,a,eq.symm ▸ res⟩

/-- 从实际胖集初始化根储池，再迭代所有给定的固定层分裂。 -/
theorem md_history_fat_l (Z : M.Models ZFC) {ω C P W : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (hP : Md_fat_d I ω C P)
    (w : M.IsSetFunction I W) (dw : M.IsDomainOf I ω W) :
    ∃ D A G, (∀ Q, M.mem Q A ↔ Q = P) ∧ Md_history_d I ω C W G D A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨D,dc,dg⟩ := md_fat_grow_l I Z hω hC hP
  obtain ⟨A,a⟩ := KP.exists_singleton K P
  obtain ⟨E,e⟩ := KP.exists_empty K
  have f := ZF.finite_insert_l I h hω (ZF.finite_empty_l I h hω e)
    (fun x => (a x).trans ⟨Or.inr,fun z => z.elim (e x).elim id⟩)
  have layer : Md_layer_d I ω C D A := by
    refine ⟨dc,f,?_,?_⟩
    · intro k kw
      obtain ⟨b,bw,bd⟩ := dg k kw
      exact ⟨b,bw,fun n nd bn Q qa => ((a Q).mp qa).symm ▸ bd n nd bn⟩
    · intro Q qa x xq
      have xp := (a Q).mp qa ▸ xq
      obtain ⟨n,nw,B,nb,xb⟩ := hP.1 x xp
      exact (hC.block n B nb).1 x xb
  obtain ⟨G,g⟩ := md_history_l I Z hω hC w dw layer
  exact ⟨D,A,G,a,g⟩

end PseudocompactMAD
