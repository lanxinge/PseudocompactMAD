import PseudocompactMAD.LimitCard

/-! # 极限候补的退役集按首次退役阶段分解 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_choice_read_l {C R a J ρ L V l r : M.Domain} (f : M.IsSetFunction I R)
    (ca : M.PairMember I C a R) (code : Md_pool_code_d I a J ρ L V) :
    Md_choice_at_d I R C l r ↔ M.PairMember I l r V := by
  refine ⟨?_,fun lr => ⟨a,J,ρ,L,V,ca,code,lr⟩⟩
  rintro ⟨b,j,i,W,U,cb,bw,lu⟩
  have eq := f.2 C b a cb ca
  exact (md_pool_code_eq_l I (eq ▸ bw) code).2.2.2 ▸ lu

theorem md_label_choice_l {ω κ c B z T S E D R C L l : M.Domain}
    (t : Md_table_d I ω κ c B z T S E D R) (p : Md_pool_labels_d I R C L) :
    M.mem l L ↔ ∃ r, Md_choice_at_d I R C l r := by
  obtain ⟨a,J,ρ,V,ca,code⟩ := p
  obtain ⟨j,i,W,U,code',q⟩ := t.pool C a ca
  obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I code code'
  exact (q.domain l).trans (exists_congr fun r => (md_choice_read_l I t.graph ca code).symm)

theorem md_labels_active_l {ω κ c B z T S E D R C L : M.Domain}
    (t : Md_table_d I ω κ c B z T S E D R) (p : Md_pool_labels_d I R C L) : M.mem C D :=
  (t.domain C).mpr (p.imp fun _ ⟨_,_,_,ca,_⟩ => ca)

private theorem md_choice_unique_l {ω κ c B z T S E D R C l r s : M.Domain}
    (t : Md_table_d I ω κ c B z T S E D R) (a : Md_choice_at_d I R C l r)
    (b : Md_choice_at_d I R C l s) : r = s := by
  obtain ⟨v,J,ρ,L,V,cv,code,lr⟩ := a
  obtain ⟨j,i,W,U,cd,p⟩ := t.pool C v cv
  obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I code cd
  exact p.graph.2 l r s lr ((md_choice_read_l I t.graph cv code).mp b)

theorem md_choice_agree_l (ext : Extensional M) {ω κ c B z F H α i j C l r s Q P : M.Domain}
    {a b : Md_stage M} (hist : Md_stage_history_d I ω κ c B z F H α)
    (ai : Md_at_d I H i a Q) (bj : Md_at_d I H j b P)
    (lr : Md_choice_at_d I a.pool C l r) (ls : Md_choice_at_d I b.pool C l s) : r = s := by
  have ta := (md_at_valid_l I hist ai).1.live.table
  have tb := (md_at_valid_l I hist bj).1.live.table
  have active {ω κ c B z T S E D R C l r : M.Domain} (t : Md_table_d I ω κ c B z T S E D R)
      (p : Md_choice_at_d I R C l r) : M.mem C D := by
    obtain ⟨a,_,_,_,_,ca,_,_⟩ := p
    exact (t.domain C).mpr ⟨a,ca⟩
  classical
  by_cases ij : M.mem i j
  · exact md_choice_unique_l I ta lr ((hist.grows ij ai bj).1.choices C (active ta lr) l s ls)
  · exact md_choice_unique_l I tb ((md_at_grow_le_l I ext hist ij bj ai).1.choices C (active tb ls) l r lr) ls

set_predicate Md_all_labels_d / md_all_labels_m[𝒞] (H C l) in M using I :=
  ⟪∀ i R L, Md_pools_at_d(H,i,R) → Md_pool_labels_d(R,C,L) → l ∈ L⟫

private set_predicate Md_missing_at_d / md_missing_at_m[𝒞] (H C i x) in M using I :=
  ⟪∃ R L, Md_pools_at_d(H,i,R) ∧ Md_pool_labels_d(R,C,L) ∧ x ∉ L⟫

private set_predicate Md_loss_column_d / md_loss_column_m[𝒞] (H C L i D) in M using I :=
  ⟪∀ x, x ∈ D ↔ x ∈ L ∧ Md_missing_at_d(H,C,i,x)⟫

/-- 首次退役只发生于后继。每次退役有限，故此前退役的总标签集小于 c。 -/
theorem md_limit_loss_l (Z : M.Models ZFC) {ω κ c B z F H α i C L L' Q : M.Domain} {a : Md_stage M}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ac : M.mem α c)
    (hist : Md_stage_history_d I ω κ c B z F H α) (ai : Md_at_d I H i a Q)
    (labels : Md_pool_labels_d I a.pool C L)
    (live : ∀ x, M.mem x L' ↔ M.mem x L ∧ Md_all_labels_d I H C x) :
    ∃ D, M.CardinalLess I D c ∧ ∀ x, M.mem x D ↔ M.mem x L ∧ ¬ M.mem x L' := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hist.sequence.1
  have tab := (md_at_valid_l I hist ai).1.live.table
  have ca := md_labels_active_l I tab labels
  obtain ⟨D,d⟩ := KP.difference_exists_d K L' L
  obtain ⟨μ,mc,m,am,wm⟩ := ZF.common_cardinal_l I h cc.1.1 cc.2 ac cc.2
  let φ : BinarySchema 3 := {code := closedₛ md_loss_column_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => H,fun _ => H⟩ : Env M 1).push C |>.push L
  have sat j A : φ.denote η j A ↔ Md_loss_column_d I H C L j A := readₛ md_loss_column_sat_l I ..
  obtain ⟨G,g,dom,gg⟩ := md_schema_graph_l I Z φ η α (by
    intro j _
    let ψ : UnarySchema 3 := {code := closedₛ md_missing_at_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
    let ξ := (⟨fun _ => H,fun _ => H⟩ : Env M 1).push C |>.push j
    obtain ⟨A,a⟩ := ZF.separation_exists_d h ψ ξ L
    exact ⟨A,(sat j A).mpr fun x => (a x).trans (and_congr_right fun _ => readₛ md_missing_at_sat_l I ..)⟩)
    (fun j _ A B a b => h.1.eq_of_same_members A B fun x => (((sat j A).mp a) x).trans (((sat j B).mp b) x).symm)
  have seen j (ja : M.mem j α) x : Md_seen_value_d I G x j ↔ M.mem x L ∧ Md_missing_at_d I H C j x := by
    refine ⟨fun ⟨A,ja,xa⟩ => ((sat j A).mp ((gg j A).mp ja).2 x).mp xa,fun k => ?_⟩
    obtain ⟨A,jA⟩ := (dom j).mp ja
    exact ⟨A,jA,((sat j A).mp ((gg j A).mp jA).2 x).mpr k⟩
  have union x : M.mem x D ↔ ∃ j, M.mem j α ∧ Md_seen_value_d I G x j := by
    refine (d x).trans ⟨fun ⟨xl,xd⟩ => Classical.byContradiction fun none => xd ((live x).mpr ⟨xl,?_⟩),?_⟩
    · intro j R W jr w
      obtain ⟨a,Q,hj,eq⟩ := (md_pools_view_l I).mp jr
      have ja := md_at_index_l I hist hj
      exact Classical.byContradiction fun xw => none ⟨j,ja,(seen j ja x).mpr ⟨xl,R,W,jr,w,xw⟩⟩
    · rintro ⟨j,jα,see⟩
      obtain ⟨xl,R,W,r,w,no⟩ := (seen j jα x).mp see
      exact ⟨xl,fun xd => no (((live x).mp xd).2 j R W r w)⟩
  refine ⟨D,md_small_by_l I h cc.1 mc (md_first_cover_l I Z hω o m am union ?_),d⟩
  intro j ja
  obtain ⟨b,P,bj,bs,_⟩ := hist.ready j ja
  let bt := bs.live.table
  have earlier {k v R W x} (ge : Md_first_value_d I G j x) (kj : M.mem k j)
      (ht : Md_at_d I H k v R) (wl : Md_pool_labels_d I v.pool C W) (xL : M.mem x L) : M.mem x W :=
    Classical.byContradiction fun nx => ge.2 k kj ((seen k (md_at_index_l I hist ht) x).mpr
      ⟨xL,v.pool,W,(md_pools_view_l I).mpr ⟨v,R,ht,rfl⟩,wl,nx⟩)
  have bad {x} (born : Md_first_value_d I G j x) : ∃ W, Md_pool_labels_d I b.pool C W ∧ M.mem x L ∧ ¬ M.mem x W := by
    obtain ⟨xl,R,W,jR,lab,xW⟩ := (seen j ja x).mp born.1
    have e := (md_col_read_l I hist.sequence.2.1 bj (md_pools_view_l I)).mp jR
    exact ⟨W,e ▸ lab,xl,xW⟩
  have past {x} (born : Md_first_value_d I G j x) : M.mem i j := by
    apply Classical.byContradiction
    intro no
    obtain ⟨W,w,xl,xw⟩ := bad born
    obtain ⟨r,lr⟩ := (md_label_choice_l I tab labels).mp xl
    exact xw ((md_label_choice_l I bt w).mpr ⟨r,
      (md_at_grow_le_l I h.1 hist no bj ai).1.choices C (md_labels_active_l I bt w) x r lr⟩)
  obtain ⟨e,empty⟩ := KP.exists_empty K
  have none (f : ∀ x, Md_first_value_d I G j x → False) :
      ∃ W, M.CardinalLessOrEqual I W μ ∧ ∀ x, Md_first_value_d I G j x → M.mem x W :=
    ⟨e,ZF.exists_inclusionInjection h I (fun x xe => (empty x xe).elim),fun x xj => (f x xj).elim⟩
  rcases (o.mem ja).classify h.1 with zero | ⟨k,_,kj⟩ | lim
  · exact none fun x born => zero i (past born)
  · obtain ⟨v,R,vk,vs,_⟩ := hist.ready k (o.transitive j ja k kj.predecessor_mem)
    by_cases cv : M.mem C v.active
    · obtain ⟨W,lw⟩ := md_table_labels_l I vs.live.table C cv
      obtain ⟨U,lu⟩ := md_table_labels_l I bt C (by
        have g := (hist.grows kj.predecessor_mem vk bj).1
        exact g.active C cv)
      obtain ⟨P,pf,pp⟩ := (hist.costs kj vk bj).2 C cv W U lw lu
      refine ⟨P,md_le_trans_l I h (ZF.finite_countable_l I h hω pf) wm,fun x born => ?_⟩
      obtain ⟨U',u',xl,no⟩ := bad born
      have eq := md_pool_labels_eq_l I bt.graph u' lu
      exact (pp x).mpr ⟨earlier born kj.predecessor_mem vk lw xl,eq ▸ no⟩
    · exact none fun x born => by
        have ik : ¬ M.mem k i := fun ki => (kj i).mp (past born) |>.elim
          (fun ik => KP.mem_irrefl_d K i ((o.mem (md_at_index_l I hist ai)).transitive k ki i ik))
          (fun eq => KP.mem_irrefl_d K i ((h.1.eq_of_same_members i k eq).symm ▸ ki))
        exact cv ((md_at_grow_le_l I h.1 hist ik ai vk).1.active C ca)
  · obtain ⟨S,s,ls⟩ := hist.limits lim bj
    obtain ⟨_,_,_,_,_,_,_,_,_,choices⟩ := ls
    refine none fun x born => ?_
    obtain ⟨W,w,xL,no⟩ := bad born
    obtain ⟨r,lr⟩ := (md_label_choice_l I tab labels).mp xL
    have si := (md_at_restrict_l I s).mpr ⟨past born,ai⟩
    have all : Md_available_all_d I S C x r := by
      refine ⟨⟨i,a.pool,(md_pools_view_l I).mpr ⟨a,Q,si,rfl⟩,lr⟩,?_⟩
      rintro k R sk ⟨U,u⟩
      obtain ⟨v,P,vk,rfl⟩ := (md_pools_view_l I).mp sk
      obtain ⟨ki,ht⟩ := (md_at_restrict_l I s).mp vk
      obtain ⟨r',lr'⟩ := (md_label_choice_l I (md_at_valid_l I hist ht).1.live.table u).mp (earlier born ki ht u xL)
      exact (md_choice_agree_l I h.1 hist ht ai lr' lr) ▸ lr'
    exact no ((md_label_choice_l I bt w).mpr
      ⟨r,(choices C (md_labels_active_l I bt w) x r).mpr all⟩)

end PseudocompactMAD
