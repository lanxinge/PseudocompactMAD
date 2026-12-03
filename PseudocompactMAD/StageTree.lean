import PseudocompactMAD.EscapeStage

/-! # 后继步的树和永久分裂图 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_tree_d / md_tree_m[𝒞] (κ B T) in M using I :=
  ⟪Md_down_d(T) ∧ ∀ p ∈ T, ∃ α ∈ κ, Formula.satisfies_isFunctionFromTo_iff(p, α, B)⟫

structure Md_perm_d (ω B F T G : M.Domain) : Prop where
  graph : M.IsSetFunction I G
  domain : M.IsDomainOf I T G
  natural : ∀ p U, M.PairMember I p U G → M.MemberSubset U ω
  fixed : ∀ α p U, M.IsSetFunctionFromTo I p α B → Md_fixed_level_d I ω α →
    M.PairMember I p U G → M.PairMember I α U F

structure Md_temp_d (ω κ B F G S : M.Domain) : Prop where
  graph : M.IsSetFunction I S
  total : ∀ α, M.mem α κ → ∀ p, M.IsSetFunctionFromTo I p α B → ∃ U, M.PairMember I p U S
  natural : ∀ p U, M.PairMember I p U S → M.MemberSubset U ω
  fixed : ∀ α p U, M.IsSetFunctionFromTo I p α B → Md_fixed_level_d I ω α →
    M.PairMember I p U S → M.PairMember I α U F
  sub : M.MemberSubset G S

theorem md_fn_domain_eq_l (h : Extensional M) {f α β : M.Domain}
    (a : M.IsDomainOf I α f) (b : M.IsDomainOf I β f) : α = β :=
  h.eq_of_same_members α β fun i => (a i).trans (b i).symm

/-- 临时图延拓永久图。以后只在树外的可调节点换用候补的自选分裂。 -/
theorem md_temp_l (h : M.Models ZF) {ω κ B F T G : M.Domain}
    (ko : M.IsOrdinal κ) (f : Md_fixed_assignment_d I ω κ F)
    (t : Md_tree_d I κ B T) (g : Md_perm_d I ω B F T G) : ∃ S, Md_temp_d I ω κ B F G S := by
  classical
  obtain ⟨e,S,empty,s,read⟩ := md_stage_splits_l I h ko f g.graph
    (fun p _ pt _ _ _ => (g.domain p).mp pt) g.natural
  refine ⟨S,s,?_,?_,?_,?_⟩
  · intro α ak p fp
    by_cases fix : Md_fixed_level_d I ω α
    · obtain ⟨U,au⟩ := f.fixed α ak fix
      exact ⟨U,(read p U).mpr ⟨α,ak,fp,.inl ⟨fix,au⟩⟩⟩
    · by_cases pt : M.mem p T
      · obtain ⟨U,pu⟩ := (g.domain p).mp pt
        exact ⟨U,(read p U).mpr ⟨α,ak,fp,.inr ⟨fix,.inl ⟨pt,pu⟩⟩⟩⟩
      · exact ⟨e,(read p e).mpr ⟨α,ak,fp,.inr ⟨fix,.inr ⟨pt,rfl⟩⟩⟩⟩
  · intro p U pu
    obtain ⟨α,_,_,val⟩ := (read p U).mp pu
    rcases val with ⟨_,au⟩ | ⟨_,(⟨_,pu⟩ | ⟨_,rfl⟩)⟩
    · exact f.subsets α U au
    · exact g.natural p U pu
    · exact fun x xe => (empty x xe).elim
  · intro α p U fp fix pu
    obtain ⟨β,_,fq,val⟩ := (read p U).mp pu
    have e := md_fn_domain_eq_l I h.1 fp.2.1 fq.2.1
    subst β
    exact val.elim And.right fun a => (a.1 fix).elim
  · intro x xg
    obtain ⟨p,U,code⟩ := g.graph.1 x xg
    have pu : M.PairMember I p U G := ⟨x,code,xg⟩
    have pt := (g.domain p).mpr ⟨U,pu⟩
    obtain ⟨α,ak,fp⟩ := t.2 p pt
    obtain ⟨y,c,ys⟩ := (read p U).mpr ⟨α,ak,fp,by
      by_cases a : Md_fixed_level_d I ω α
      · exact .inl ⟨a,g.fixed α p U fp a pu⟩
      · exact .inr ⟨a,.inl ⟨pt,pu⟩⟩⟩
    exact I.unique code c ▸ ys

theorem md_less_union_l (h : M.Models ZF) {ω κ A B C : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (al : M.CardinalLess I A κ) (bl : M.CardinalLess I B κ) (u : M.IsUnionOfTwo C A B) :
    M.CardinalLess I C κ := by
  obtain ⟨α,ak,a⟩ := ZF.ordinal_small_bound_l I h κc.1.1 al
  obtain ⟨β,bk,b⟩ := ZF.ordinal_small_bound_l I h κc.1.1 bl
  obtain ⟨μ,mk,mi,am,bm⟩ := ZF.common_cardinal_l I h κc.1.1 κc.2 ak bk
  exact md_small_by_l I h κc.1 mk (ZF.infinite_union_two_l I h hω mi
    (md_le_trans_l I h a am) (md_le_trans_l I h b bm) u)

theorem md_tree_union_l {κ B T D W : M.Domain} (t : Md_tree_d I κ B T)
    (d : Md_tree_d I κ B D) (u : M.IsUnionOfTwo W T D) : Md_tree_d I κ B W :=
  ⟨fun p pw α β dom ab q qp => (u q).mpr (((u p).mp pw).elim
    (fun pt => .inl (t.1 p pt α β dom ab q qp)) (fun pd => .inr (d.1 p pd α β dom ab q qp))),
   fun p pw => ((u p).mp pw).elim (t.2 p) (d.2 p)⟩

private set_predicate Md_prefix_len_d / md_prefix_len_m[𝒞] (p i) in M using I :=
  ⟪∀ j, j ∈ i ↔ ∃ b, Formula.satisfies_orderedPairMem_iff(j, b, p)⟫

/-- 一块实际片加入的节点恰为全标签及其真前缀，以长度单射编号。 -/
theorem md_piece_tree_l (h : M.Models ZF) {ω κ B β l : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (bk : M.mem β κ) (f : M.IsSetFunctionFromTo I l β B) :
    ∃ V, Md_tree_d I κ B V ∧ M.mem l V ∧ M.CardinalLess I V κ ∧
      ∀ p, M.mem p V → M.MemberSubset p l := by
  let K := ZF.modelsKP h
  let ko := κc.1.1
  let bo := ko.mem bk
  obtain ⟨L,single⟩ := KP.exists_singleton K l
  obtain ⟨P,front,_,pref⟩ := md_prefix_tree_l I h bo
    (fun p hp => (single p).mp hp |>.symm ▸ f)
  obtain ⟨V,v⟩ := KP.exists_insert K P l
  have ll := (single l).mpr rfl
  have read p : M.mem p V ↔ ∃ α, (M.mem α β ∨ α = β) ∧ M.IsRestrictionOf I p l α := by
    refine (v p).trans ⟨?_,?_⟩
    · rintro (pp | rfl)
      · obtain ⟨g,gl,α,ab,pf⟩ := (pref p).mp pp
        exact ⟨α,.inl ab,((single g).mp gl) ▸ pf⟩
      · exact ⟨β,.inr rfl,(Descriptive.ds_restrict_iff_l I f f.1).mpr (fun _ => id)⟩
    · rintro ⟨α,(ab | rfl),r⟩
      · exact .inl (front.initial l ll α ab p r)
      · exact .inr (r.eq h.1 ((Descriptive.ds_restrict_iff_l I f f.1).mpr (fun _ => id)))
  have dom {p α} (a : M.mem α β ∨ α = β) (r : M.IsRestrictionOf I p l α) :
      M.IsSetFunctionFromTo I p α B := r.isSetFunctionFromTo f
        (a.elim (bo.transitive α) (fun e => e ▸ fun _ => id))
  have tree : Md_tree_d I κ B V := by
    refine ⟨?_,?_⟩
    · intro p pv i j dp ij q qp
      obtain ⟨α,a,r⟩ := (read p).mp pv
      have e := md_fn_domain_eq_l I h.1 dp (dom a r).2.1
      subst j
      have ak := a.elim (ko.transitive β bk α) (fun e => e.symm ▸ bk)
      exact (read q).mpr ⟨i,.inl (a.elim (fun ab => bo.transitive α ab i ij) (fun e => e ▸ ij)),
        md_restrict_trans_l I qp r ((ko.mem ak).transitive i ij)⟩
    · intro p pv
      obtain ⟨α,a,r⟩ := (read p).mp pv
      exact ⟨α,a.elim (ko.transitive β bk α) (fun e => e.symm ▸ bk),dom a r⟩
  obtain ⟨s,so,bs⟩ := KP.ordinal_successor_l K bo
  have kl := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω)
    ⟨κc.1,ZF.exists_inclusionInjection h I (ko.transitive ω κc.2)⟩
  obtain ⟨d,dk,bd⟩ := kl.2.2 β bk
  have sk := ordinal_down_l K so ko (b := d) (fun x xs =>
    ((bs x).mp xs).elim ((ko.mem dk).transitive β bd x)
      (fun e => (h.1.eq_of_same_members x β e).symm ▸ bd)) dk
  let φ : BinarySchema 0 := {code := closedₛ md_prefix_len_m 𝒞 (.bound 1) .newest}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => β⟩
  have sat p α : φ.denote η p α ↔ M.IsDomainOf I α p := readₛ md_prefix_len_sat_l I ..
  obtain ⟨G,g⟩ := ZF.exists_setInjectionFromTo_of_denote h I φ η (source := V) (target := s)
    (fun p pv => by
      obtain ⟨α,a,r⟩ := (read p).mp pv
      exact ⟨α,(sat p α).mpr (dom a r).2.1⟩)
    (fun p _ α δ a b => md_fn_domain_eq_l I h.1 ((sat p α).mp a) ((sat p δ).mp b))
    (fun p α pv a => by
      obtain ⟨δ,d,r⟩ := (read p).mp pv
      have e := md_fn_domain_eq_l I h.1 ((sat p α).mp a) (dom d r).2.1
      exact e.symm ▸ d.elim (fun lt => (bs δ).mpr (.inl lt)) (fun e => e.symm ▸ bs.predecessor_mem))
    (fun p q α pv qv a b => by
      obtain ⟨δ,aδ,r⟩ := (read p).mp pv
      obtain ⟨γ,aγ,t⟩ := (read q).mp qv
      have e := md_fn_domain_eq_l I h.1 ((sat p α).mp a) (dom aδ r).2.1
      have e' := md_fn_domain_eq_l I h.1 ((sat q α).mp b) (dom aγ t).2.1
      exact (e ▸ r).eq h.1 (e' ▸ t))
  refine ⟨V,tree,(v l).mpr (.inr rfl),md_small_by_l I h κc.1 sk ⟨G,g⟩,fun p pv => ?_⟩
  obtain ⟨α,a,r⟩ := (read p).mp pv
  exact (Descriptive.ds_restrict_iff_l I (dom a r) f.1).mp r

theorem md_carry_mono_l {ω z P p S G : M.Domain} (sg : M.MemberSubset S G)
    (c : Md_old_label_d I ω z P p S) : Md_old_label_d I ω z P p G :=
  fun i b t ib tp => (c i b t ib tp).imp fun _ h => ⟨md_pair_mono_l I sg h.1,h.2⟩

end PseudocompactMAD
