import PseudocompactMAD.HistoryColumns

/-! # 用首次出现阶段计数，适用于奇异连续统 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_least_by_l (h : M.Models ZF) {n} {α : M.Domain} (o : M.IsOrdinal α)
    (φ : UnarySchema n) (η : Env M n) {p : M.Domain → Prop}
    (sat : ∀ i, φ.denote η i ↔ p i) (hit : ∃ i, M.mem i α ∧ p i) :
    ∃ i, M.mem i α ∧ p i ∧ ∀ j, M.mem j i → ¬ p j := by
  let K := ZF.modelsKP h
  obtain ⟨A,a⟩ := ZF.separation_exists_d h φ η α
  have read i := (a i).trans (and_congr_right fun _ => sat i)
  obtain ⟨i,ia,least⟩ := o.wellOrder.least A (fun i ia => ((read i).mp ia).1)
    (hit.imp fun i k => (read i).mpr k)
  obtain ⟨iα,ip⟩ := (read i).mp ia
  refine ⟨i,iα,ip,fun j ji jp => ?_⟩
  rcases least j ((read j).mpr ⟨o.transitive i iα j ji,jp⟩) with e | ij
  · exact KP.mem_irrefl_d K i ((h.1.eq_of_same_members i j e).symm ▸ ji)
  · exact KP.mem_irrefl_d K i ((o.mem iα).transitive j ji i ij)

set_predicate Md_seen_value_d / md_seen_value_m[𝒞] (F x i) in M using I :=
  ⟪∃ U, Formula.satisfies_orderedPairMem_iff(i,U,F) ∧ x ∈ U⟫

set_predicate Md_first_value_d / md_first_value_m[𝒞] (F i x) in M using I :=
  ⟪Md_seen_value_d(F,x,i) ∧ ∀ j ∈ i, ¬ Md_seen_value_d(F,x,j)⟫

/-- 给每个并集成员找它的最早阶段，再对这些小纤维计数。 -/
theorem md_first_cover_l (Z : M.Models ZFC) {ω α μ F U : M.Domain}
    (hω : M.IsOmega ω) (a : M.IsOrdinal α) (m : M.IsInfiniteCardinal I ω μ)
    (am : M.CardinalLessOrEqual I α μ)
    (union : ∀ x, M.mem x U ↔ ∃ i, M.mem i α ∧ Md_seen_value_d I F x i)
    (bound : ∀ i, M.mem i α → ∃ W, M.CardinalLessOrEqual I W μ ∧
      ∀ x, Md_first_value_d I F i x → M.mem x W) : M.CardinalLessOrEqual I U μ := by
  let h := ZFC.models_zf_l Z
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I μ μ
  let φ : BinarySchema 1 := {code := closedₛ md_first_value_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat i x : φ.denote η i x ↔ Md_first_value_d I F i x := readₛ md_first_value_sat_l I ..
  have up := ZFC.cover_bound_l I Z φ η am p (X := U) (by
    intro i ia D d
    obtain ⟨W,wm,cut⟩ := bound i ia
    exact md_le_trans_l I h (ZF.exists_inclusionInjection h I
      (fun x xd => cut x ((sat i x).mp ((d x).mp xd).2))) wm) (by
    intro x xu
    let ψ : UnarySchema 2 := {code := closedₛ md_seen_value_m 𝒞 (.bound 2) (.bound 1) .newest}
    have read i : ψ.denote (η.push x) i ↔ Md_seen_value_d I F x i := readₛ md_seen_value_sat_l I ..
    obtain ⟨i,ia,hit,least⟩ := md_least_by_l h a ψ (η.push x) read ((union x).mp xu)
    exact ⟨i,ia,(sat i x).mpr ⟨hit,least⟩⟩)
  obtain ⟨_,id⟩ := ZF.exists_identityBijection h I μ
  exact md_le_trans_l I h up (ZF.infinite_product_l I h hω m ⟨_,id.1⟩ ⟨_,id.1⟩ p)

/-- 初始树与每个后继的新增节点分开计数，统一上界取在 c 内。 -/
theorem md_limit_tree_small_l (Z : M.Models ZFC) {ω κ c B z F H α T : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c)
    (kc : M.mem κ c) (ac : M.mem α c) (lim : M.IsLimitOrdinal α)
    (hist : Md_stage_history_d I ω κ c B z F H α) (t : Md_tree_union_d I H T) :
    M.CardinalLess I T c := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let co := cc.1.1
  obtain ⟨e,zero,ew⟩ := hω.1.1
  obtain ⟨a,aa⟩ := lim.2.1
  have eα := ordinal_down_l K ((hω.isOrdinal K).mem ew) lim.1 (b := a) (fun x xe => (zero x xe).elim) aa
  obtain ⟨u,Q,eu,ok,_⟩ := hist.ready e eα
  obtain ⟨γ,gc,tg⟩ := ZF.ordinal_small_bound_l I h co ok.live.small
  obtain ⟨ν,nc,_,kn,an⟩ := ZF.common_cardinal_l I h co cc.2 kc ac
  obtain ⟨μ,mc,m,nu,gu⟩ := ZF.common_cardinal_l I h co cc.2 nc gc
  let φ : BinarySchema 1 := {code := closedₛ md_tree_at_m 𝒞 (.bound 2) (.bound 1) .newest}
  obtain ⟨G,g,dom,gg⟩ := md_history_column_l I Z hist φ (fun i T => readₛ md_tree_at_sat_l I ..)
    (fun i V => md_tree_view_l I)
  have val {i Q} {a : Md_stage M} (ah : Md_at_d I H i a Q) : M.PairMember I i a.T G :=
    (gg i a.T).mpr (md_tree_view_l I |>.mpr ⟨a,Q,ah,rfl⟩)
  have union x : M.mem x T ↔ ∃ i, M.mem i α ∧ Md_seen_value_d I G x i := (t x).trans
    ⟨fun ⟨i,W,p,xw⟩ => ⟨i,(dom i).mpr ⟨W,(gg i W).mpr p⟩,W,(gg i W).mpr p,xw⟩,
      fun ⟨i,_,W,iw,xw⟩ => ⟨i,W,(gg i W).mp iw,xw⟩⟩
  apply md_small_by_l I h cc.1 mc (md_first_cover_l I Z hω lim.1 m (md_le_trans_l I h an nu) union ?_)
  intro i ia
  obtain ⟨v,P,iv,_⟩ := hist.ready i ia
  have here {x} (q : Md_first_value_d I G i x) : M.mem x v.T := by
    obtain ⟨W,iw,xw⟩ := q.1
    exact g.2 i W v.T iw (val iv) ▸ xw
  rcases (lim.1.mem ia).classify h.1 with empty | ⟨j,_,ji⟩ | il
  · have ei := h.1.eq_of_same_members e i fun x => iff_of_false (zero x) (empty x)
    subst i
    have eq := (md_at_eq_l I hist.sequence.2.1 iv eu).1
    exact ⟨u.T,md_le_trans_l I h tg gu,fun x born => eq ▸ here born⟩
  · obtain ⟨a,R,ja,_⟩ := hist.ready j (lim.1.transitive i ia j ji.predecessor_mem)
    obtain ⟨W,w,cut⟩ := (hist.costs ji ja iv).1
    exact ⟨W,md_le_trans_l I h w (md_le_trans_l I h kn nu),fun x born =>
      cut x (here born) (fun ax => born.2 j ji.predecessor_mem ⟨a.T,val ja,ax⟩)⟩
  · obtain ⟨R,r,parts⟩ := hist.limits il iv
    exact ⟨u.T,md_le_trans_l I h tg gu,fun x born => by
      obtain ⟨j,a,Q,jr,xj⟩ := (md_union_read_l I (fun i V => md_tree_view_l I) parts.2.2.2.2.1 x).mp (here born)
      obtain ⟨ji,jh⟩ := (md_at_restrict_l I r).mp jr
      exact (born.2 j ji ⟨a.T,val jh,xj⟩).elim⟩

end PseudocompactMAD
