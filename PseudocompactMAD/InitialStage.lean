import PseudocompactMAD.InitialBlocks
import PseudocompactMAD.Transfinite

/-! # 从空标签构造论文 §4.5 的初始阶段 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_restrict_image_l (h : M.Models ZF) {f D B W : M.Domain}
    (b : M.IsSetInjectionFromTo I f D B) (w : M.MemberSubset W D) :
    ∃ g V, M.IsRestrictionOf I g f W ∧ M.IsSetBijectionFromTo I g W V := by
  obtain ⟨g,r⟩ := ZF.exists_restriction h I f W
  have gf := r.isSetFunctionFromTo b.1 w
  have gi : M.IsSetInjectionFromTo I g W B := ⟨gf,fun p q x px qx =>
    b.2 p q x ((r.2 p x).mp px).2 ((r.2 q x).mp qx).2⟩
  obtain ⟨V,v⟩ := ZF.exists_range_of_setFunction h I gf.1 gf.2.1
  exact ⟨g,V,r,md_range_bij_l I gi v⟩

private set_predicate Md_seed_owner_d / md_seed_owner_m (a P) in M :=
  ⟪∀ e, e ∈ P ↔ Formula.satisfies_extensionalEq_iff_eq(e,a)⟫

/-- 初始实际成员本身就是唯一的片，所有者分解逐项取单集。 -/
private theorem md_seed_members_l (Z : M.Models ZFC) {ω A : M.Domain}
    (hω : M.IsOmega ω) (a : Co_ad_family0_d ω A) (w : M.Equinumerous I ω A) :
    ∃ O, Md_members_d I ω A A O := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 0 := {code := closedₛ md_seed_owner_m (.bound 1) .newest}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => A⟩
  have sat a P : φ.denote η a P ↔ Md_seed_owner_d a P := readₛ md_seed_owner_sat_l h.1 ..
  obtain ⟨O,f,d,read⟩ := md_schema_graph_l I Z φ η A
    (fun a _ => (KP.exists_singleton K a).imp fun P p => (sat a P).mpr p)
    (fun a _ P Q ap aq => h.1.eq_of_same_members P Q fun e => ((sat a P).mp ap e).trans ((sat a Q).mp aq e).symm)
  have row {a P} (ap : M.PairMember I a P O) := (sat a P).mp ((read a P).mp ap).2
  refine ⟨O,⟨a,fun ⟨n,nw,le⟩ => ZF.omega_not_le_finite_l I h hω n nw
    (md_le_trans_l I h (w.imp fun _ f => f.1) le),f,d,?_,?_,?_⟩⟩
  · intro a P ap
    obtain ⟨e,empty⟩ := KP.exists_empty K
    have p := row ap
    refine ⟨fun x xp => ((p x).mp xp).symm ▸ ((read a P).mp ap).1,
      ZF.finite_insert_l I h hω (ZF.finite_empty_l I h hω empty) (fun x => (p x).trans
        ⟨Or.inr,fun hx => hx.elim (empty x).elim id⟩),⟨a,(p a).mpr rfl⟩,?_⟩
    exact fun x => ⟨fun xa => ⟨a,(p a).mpr rfl,xa⟩,fun ⟨e,ep,xe⟩ => ((p e).mp ep) ▸ xe⟩
  · intro a aa
    obtain ⟨P,ap⟩ := (d a).mp aa
    exact ⟨a,P,ap,(row ap a).mpr rfl⟩
  · exact fun e a b P Q ap bq ep eq => ((row ap e).mp ep).symm.trans ((row bq e).mp eq)

structure Md_seed_d (ω κ c B z F : M.Domain) (a : Md_stage M) (Q : M.Domain) : Prop where
  completed : Md_completed_d I ω κ c B z F a
  countable : M.Equinumerous I ω a.A
  pieces : a.E = a.A
  inactive : a.active = Q
  pools : a.pool = Q
  cores : a.core = Q
  empty : ∀ x, ¬ M.mem x Q

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 从同步候补选出可数无限多个实际分支并登记全标签，活动表与核心表从空开始。 -/
theorem md_initial_stage_l {ω κ χ c B z o F U : M.Domain}
    (hω : M.IsOmega ω) (height : M.IsUncountableCardinal Jp ω κ)
    (cf : M.IsCofinality Jp χ κ) (wc : M.mem ω χ)
    (cC : M.IsCardinal Jp c) (kc : M.mem κ c)
    (reals : M.IsFunctionSpace Jp U ω B) (count : M.CardinalLessOrEqual Jp ω U)
    (bits : ∀ a, M.mem a B ↔ a = z ∨ a = o) (ne : z ≠ o)
    (fixed : Md_fixed_assignment_d Jp ω κ F) :
    ∃ a Q, Md_seed_d Jp ω κ c B z F a Q := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := height.1.1
  obtain ⟨e,en,ew⟩ := hω.1.1
  have ep {x y} (xy : M.PairMember Jp x y e) : False := xy.elim fun p c => en p c.2
  have ef := md_empty_fn_l Jp (B := B) en
  have et : Md_tree_d Jp κ B e := ⟨fun p pt => (en p pt).elim,fun p pt => (en p pt).elim⟩
  have eg : Md_perm_d Jp ω B F e e := ⟨ef.1,ef.2.1,fun _ _ pq => (ep pq).elim,fun _ _ _ _ _ pq => (ep pq).elim⟩
  obtain ⟨C,blocks,fat⟩ := md_aux_blocks_l Jp Z hω
  obtain ⟨J,ρ,X,R,Y,Pick,Label,W,N,r⟩ := md_synchronized_reserve_l Z hω height cf wc blocks fat (Old := e)
    (ko.transitive ω height.2 e ew) ef bits ne (fun _ _ _ xy => (ep xy).elim) fixed et.1 (en e)
  have xU := h.1.eq_of_same_members X U fun f => (r.branches f).trans (reals f).symm
  obtain ⟨i,iw⟩ := show M.CardinalLessOrEqual Jp ω X from xU.symm ▸ count
  obtain ⟨D,d⟩ := ZF.exists_range_of_setFunction h Jp iw.1.1 iw.1.2.1
  have dx : M.MemberSubset D X := fun f fd => ((d f).mp fd).elim fun n nf => iw.1.output_mem_of_pairMember nf
  have wD : M.Equinumerous Jp ω D := ⟨i,md_range_bij_l Jp iw d⟩
  obtain ⟨P,A,pr,p⟩ := md_restrict_image_l Jp h r.selectors.1 dx
  obtain ⟨L₀,L,lr,l⟩ := md_restrict_image_l Jp h r.labels.1 dx
  obtain ⟨P',pi,inv⟩ := ZF.exists_inverseBijectionWithPairs h Jp p
  obtain ⟨ℓ,af,link⟩ := ZF.exists_compositionFunction h Jp pi.1.1 l.1.1
  have aa : M.Equinumerous Jp ω A := wD.trans h Jp ⟨P,p⟩
  have ly {q} (qL : M.mem q L) : M.mem q Y :=
    (l.2 q qL).elim fun f fq => r.labels.1.1.output_mem_of_pairMember ((lr.2 f q).mp fq.2).2
  have pick {a} (aA : M.mem a A) : ∃ f, M.mem f D ∧ M.PairMember Jp f a Pick :=
    (p.2 a aA).imp fun f fa => ⟨fa.1,((pr.2 f a).mp fa.2).2⟩
  have ar : M.MemberSubset A R := fun a aA => (pick aA).elim fun f fa => r.selectors.1.1.output_mem_of_pairMember fa.2
  have ac {a} (aA : M.mem a A) : Md_cof_d ω a := by
    obtain ⟨f,fd,fa⟩ := pick aA
    obtain ⟨q,_,fq⟩ := r.labels.1.1.2.2 f (dx f fd)
    exact md_selector_cof_l Jp Z hω blocks r.indices (r.realizes f a q fa fq).1
  have ad : Co_ad_family0_d ω A := ⟨fun _ => ac,fun a aA b bA ne => by
    obtain ⟨V,v⟩ := KP.intersection_exists_d K a b
    obtain ⟨n,nw,bdd⟩ := (md_bdd_finite_l Jp h hω (fun x xv => (ac aA).1 x ((v x).mp xv).1)).mpr
      (r.almost_disjoint a b (ar a aA) (ar b bA) ne V v)
    exact ⟨n,nw,fun x xa xb => bdd x ((v x).mpr ⟨xa,xb⟩)⟩⟩
  obtain ⟨O,owners⟩ := md_seed_members_l Jp Z hω ad aa
  obtain ⟨T,t⟩ := KP.exists_unionOfTwo K W L
  have lab {q} (qL : M.mem q L) := r.frontier.label q (ly qL)
  have tree : Md_tree_d Jp κ B T := by
    refine ⟨?_,?_⟩
    · intro q qt i j jdom ij s sq
      exact (t s).mpr (.inl (((t q).mp qt).elim
        (fun qw => r.downward q qw i j jdom ij s sq)
        (fun qL => r.frontier.initial q (ly qL) i (md_fn_domain_eq_l Jp h.1 jdom (lab qL).2.1 ▸ ij) s sq)))
    · intro q qt
      rcases (t q).mp qt with qw | qL
      · obtain ⟨s,sy,i,ir,sq⟩ := (r.prefixes q).mp qw
        exact ⟨i,ko.transitive ρ r.length.1 i ir,sq.isSetFunctionFromTo (r.frontier.label s sy) (r.length.2.1.transitive i ir)⟩
      · exact ⟨ρ,r.length.1,lab qL⟩
  have wL : M.Equinumerous Jp ω L := wD.trans h Jp ⟨L₀,l⟩
  have small := md_less_union_l Jp h hω height r.small (md_small_by_l Jp h height.1 height.2
    ((wL.symm h Jp).imp fun _ f => f.1)) t
  obtain ⟨S,s⟩ := md_temp_l Jp h ko fixed et eg
  obtain ⟨G,g,_,read⟩ := md_perm_extend_l Jp h eg s (fun q qe => (en q qe).elim) tree r.new_splits
    (fun q V qv => ⟨(t q).mpr (.inl (r.fresh q V qv).1),(r.fresh q V qv).2.1,(r.fresh q V qv).2.2.2⟩)
  have labs : M.IsSetInjectionFromTo Jp ℓ A T := by
    refine ⟨⟨af.1,af.2.1,fun a aA => (af.2.2 a aA).imp fun q hq => ⟨(t q).mpr (.inr hq.1),hq.2⟩⟩,?_⟩
    intro a b q aq bq
    obtain ⟨_,f,fa,fq⟩ := (link a q).mp aq
    obtain ⟨_,v,vb,vq⟩ := (link b q).mp bq
    have e := l.1.2 f v q fq vq
    exact p.1.1.1.2 f a b ((inv a f).mp fa) (e.symm ▸ (inv b v).mp vb)
  refine ⟨⟨A,A,O,ℓ,T,G,e,e,e⟩,e,⟨⟨⟨tree,md_small_by_l Jp h cC kc small.1,g,ad,labs,?_,?_⟩,
    owners,⟨ef.1,ef.2.1,fun _ _ cq => (ep cq).elim⟩⟩,aa,rfl,rfl,rfl,rfl,en⟩⟩
  · intro a q aq
    obtain ⟨_,f,fa,fq⟩ := (link a q).mp aq
    have qL := l.1.1.output_mem_of_pairMember fq
    obtain ⟨_,_,_,carry⟩ := r.realizes f a q ((pr.2 f a).mp ((inv a f).mp fa)).2 ((lr.2 f q).mp fq).2
    refine ⟨ρ,r.length.1,lab qL,fun i b p ib pq => ?_⟩
    have ir := (lab qL).input_mem_of_pairMember ib
    obtain ⟨V,data,n,nw,tail⟩ := carry i b p ib pq
    refine ⟨V,(read p V).mpr ?_,n,nw,tail⟩
    rcases data with ⟨ie,_⟩ | ⟨_,fi,iV⟩ | ⟨_,_,pV⟩
    · exact (en i ie).elim
    · have pf := pq.isSetFunctionFromTo (lab qL) (r.length.2.1.transitive i ir)
      have pt := (t p).mpr (.inl (r.frontier.initial q (ly qL) i ir p pq))
      obtain ⟨U,pU⟩ := s.total i (ko.transitive ρ r.length.1 i ir) p pf
      have e := fixed.graph.2 i U V (s.fixed i p U pf fi pU) iV
      refine .inl ⟨pt,fun U pu => ?_,e ▸ pU⟩
      obtain ⟨j,pj,nj⟩ := (r.fresh p U pu).2.2.2.2
      exact nj (md_fn_domain_eq_l Jp h.1 pf.2.1 pj.2.1 ▸ fi)
    · exact .inr pV
  · refine ⟨ef.1,ef.2.1,fun _ _ cq => (ep cq).elim,?_⟩
    intro C₁ C₂ v₁ v₂ J₁ ρ₁ L₁ V₁ J₂ ρ₂ L₂ V₂ l₁ l₂ r₁ r₂ ne cv
    exact (ep cv).elim

/-- 在对象模型中从空标签出发，得到长度为 c 的完整阶段图和共尾任务表。 -/
theorem md_recursion_with_splits_l {ω κ χ c b B z o F U : M.Domain}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C) :
    ∃ S s₀ H a Q, Md_task_schedule_d Jp ω c z o S ∧ Md_stage_decode_d Jp s₀ a Q ∧
      Md_seed_d Jp ω κ c B z F a Q ∧ Md_stage_history_d Jp ω κ c B z F H c ∧
      M.IsRecursiveSequence Jp (Md_transition_d Jp ω κ c B z o F S s₀) H c := by
  let h := ZFC.models_zf_l Z
  have count := md_le_trans_l Jp h
    (ZF.exists_inclusionInjection h Jp (cfg.continuum.1.1.transitive ω cfg.continuum.2))
    ((cfg.cardinal.symm h Jp).imp fun _ f => f.1)
  obtain ⟨a,Q,seed⟩ := md_initial_stage_l Z cfg.omega cfg.height cfg.cofinality cfg.uncountable_cf
    cfg.continuum.1 cfg.height_lt cfg.reals count cfg.alphabet cfg.distinct cfg.fixed
  obtain ⟨S,s₀,H,sched,code,hist,run⟩ := md_recursion_from_l Z cfg ord fat thin seed.completed
    (fun C cq => (seed.empty C cq).elim)
    (fun C L cl => cl.elim fun p pp => (seed.empty p (seed.cores ▸ pp.2)).elim)
  exact ⟨S,s₀,H,a,Q,sched,code,seed,hist,run⟩

end
end PseudocompactMAD
