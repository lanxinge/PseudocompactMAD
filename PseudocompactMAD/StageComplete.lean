import PseudocompactMAD.CoreTable
import PseudocompactMAD.OrdinaryEscape
import PseudocompactMAD.StageActivate

/-! # 完成阶段的实际成员、活动核心和永久树 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_stage (M : Structure.{u}) where
  A : M.Domain
  E : M.Domain
  O : M.Domain
  label : M.Domain
  T : M.Domain
  split : M.Domain
  active : M.Domain
  pool : M.Domain
  core : M.Domain

structure Md_completed_d (ω κ c B z F : M.Domain) (a : Md_stage M) : Prop where
  live : Md_live_d I ω κ c B z F a.E a.label a.T a.split a.active a.pool
  members : Md_members_d I ω a.A a.E a.O
  cores : Md_core_table_d I ω a.A a.active a.pool a.core

structure Md_stage_grow_d (a v : Md_stage M) : Prop where
  members : M.MemberSubset a.A v.A
  pieces : M.MemberSubset a.E v.E
  owners : M.MemberSubset a.O v.O
  labels : M.MemberSubset a.label v.label
  tree : M.MemberSubset a.T v.T
  split : M.MemberSubset a.split v.split
  active : M.MemberSubset a.active v.active
  indices : Md_keep_indices_d I a.active a.pool v.pool
  choices : Md_keep_choices_d I a.active a.pool v.pool
  cores : ∀ C K W, M.PairMember I C K a.core → M.PairMember I C W v.core → M.MemberSubset K W

theorem md_stage_grow_refl_l {a : Md_stage M} (f : M.IsSetFunction I a.core) : Md_stage_grow_d I a a :=
  ⟨fun _ => id,fun _ => id,fun _ => id,fun _ => id,fun _ => id,fun _ => id,fun _ => id,
    fun _ _ _ => Iff.rfl,fun _ _ _ _ => id,fun C P Q cp cq => (f.2 C P Q cp cq) ▸ fun _ => id⟩

theorem md_stage_grow_trans_l {a v w : Md_stage M}
    (ad : M.IsDomainOf I a.active a.core) (vd : M.IsDomainOf I v.active v.core)
    (p : Md_stage_grow_d I a v) (q : Md_stage_grow_d I v w) :
    Md_stage_grow_d I a w := by
  refine ⟨fun x hx => q.members x (p.members x hx),fun x hx => q.pieces x (p.pieces x hx),
    fun x hx => q.owners x (p.owners x hx),fun x hx => q.labels x (p.labels x hx),
    fun x hx => q.tree x (p.tree x hx),fun x hx => q.split x (p.split x hx),
    fun x hx => q.active x (p.active x hx),fun C cd J => (p.indices C cd J).trans (q.indices C (p.active C cd) J),
    fun C cd l r lr => p.choices C cd l r (q.choices C (p.active C cd) l r lr),?_⟩
  intro C K W ck cw x xk
  have ca := (ad C).mpr ⟨K,ck⟩
  obtain ⟨L,cl⟩ := (vd C).mp (p.active C ca)
  exact q.cores C L W cl cw x (p.cores C K L ck cl x xk)

/-- 已活动的行从旧核继承非空性，新活动的行由启用时登记的成员见证。 -/
theorem md_core_nonempty_grow_l {a v : Md_stage M}
    (ad : M.IsDomainOf I a.active a.core) (g : Md_stage_grow_d I a v)
    (old : Md_core_nonempty_d I a.core)
    (new : ∀ C L, M.PairMember I C L v.core → ¬ M.mem C a.active → ∃ r, M.mem r L) :
    Md_core_nonempty_d I v.core := by
  classical
  intro C L cl
  by_cases ca : M.mem C a.active
  · obtain ⟨P,cp⟩ := (ad C).mp ca
    exact (old C P cp).imp fun r rp => g.cores C P L cp cl r rp
  · exact new C L cl ca

theorem md_core_nonempty_same_l {a v : Md_stage M}
    (ad : M.IsDomainOf I a.active a.core) (vd : M.IsDomainOf I v.active v.core)
    (g : Md_stage_grow_d I a v) (eq : v.active = a.active) :
    Md_core_nonempty_d I a.core → Md_core_nonempty_d I v.core :=
  fun old => md_core_nonempty_grow_l I ad g old
    (fun C L cl no => (no (eq ▸ (vd C).mpr ⟨L,cl⟩)).elim)

/-- 一次登记完所有新片，再让合并后的实际成员参加全部核心测试。 -/
theorem md_finish_parts_l (Z : M.Models ZFC) {ω κ c B z F : M.Domain} {a : Md_stage M}
    {E' ℓ W H R P : M.Domain} (hω : M.IsOmega ω) (s : Md_completed_d I ω κ c B z F a)
    (live : Md_live_d I ω κ c B z F E' ℓ W H a.active R)
    (labels : M.MemberSubset a.label ℓ) (tree : M.MemberSubset a.T W) (split : M.MemberSubset a.split H)
    (keep : Md_keep_indices_d I a.active a.pool R) (choices : Md_keep_choices_d I a.active a.pool R)
    (cost : Md_cost_d I ω κ a.active a.T a.pool W R)
    (u : M.IsUnionOfTwo E' a.E P) (fin : Finite_d I ω P) (somePart : ∃ e, M.mem e P)
    (fresh : ∀ e, M.mem e P → ¬ M.mem e a.E) :
    ∃ m v, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧
      Md_insert_d a.A m v.A ∧ ¬ M.mem m a.A ∧ M.IsUnionOf m P ∧ v.active = a.active ∧
      Md_cost_d I ω κ a.active a.T a.pool v.T v.pool ∧
      (∀ C J K L, M.PairMember I C K a.core → M.PairMember I C L v.core →
        Md_index_at_d I a.pool C J → Md_core_test_d I ω C J K m L) := by
  obtain ⟨m,A',O,members,mP,new,ins,owner,_⟩ := md_member_add_l I Z hω s.members live.ad u fin somePart fresh
  obtain ⟨K,cores,test⟩ := md_core_table_step_l I Z s.live.table.graph s.cores keep ins
  refine ⟨m,⟨A',E',O,ℓ,W,H,a.active,R,K⟩,⟨live,members,cores⟩,?_,ins,new,mP,rfl,cost,test⟩
  refine ⟨fun x hx => (ins x).mpr (.inl hx),fun x hx => (u x).mpr (.inl hx),owner,labels,tree,split,
    fun _ => id,keep,choices,?_⟩
  intro C Q L cq cl
  obtain ⟨J,idx,_⟩ := s.cores.core C Q cq
  exact md_core_test_sub_l I (test C J Q L cq cl idx)

theorem md_finish_one_l (Z : M.Models ZFC) {ω κ c B z F r E' ℓ W H R : M.Domain} {a : Md_stage M}
    (hω : M.IsOmega ω) (s : Md_completed_d I ω κ c B z F a)
    (p : Md_piece_step_d I ω κ c B z F a.active a.E a.label a.T a.split a.pool r E' ℓ W H R) :
    ∃ v, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧ Md_insert_d a.A r v.A ∧
      ¬ M.mem r a.A ∧ v.active = a.active ∧ Md_cost_d I ω κ a.active a.T a.pool v.T v.pool ∧
      ∀ C J K L, M.PairMember I C K a.core → M.PairMember I C L v.core →
        Md_index_at_d I a.pool C J → Md_core_test_d I ω C J K r L := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨P,single⟩ := KP.exists_singleton Kp r
  have union : M.IsUnionOfTwo E' a.E P := fun e => (p.pieces e).trans (or_congr Iff.rfl (single e).symm)
  obtain ⟨m,v,ok,q,ins,fresh,u,eqD,cost,test⟩ := md_finish_parts_l I Z hω s p.state p.labels p.tree p.splits p.indices p.choices p.cost
    union (md_fin_pair_l I h hω (fun e => (single e).trans ⟨Or.inl,fun e => e.elim id id⟩))
    ⟨r,(single r).mpr rfl⟩ (fun e ep => ((single e).mp ep).symm ▸ p.fresh)
  have mr : m = r := h.1.eq_of_same_members m r fun x => (u x).trans
    ⟨fun ⟨e,ep,xe⟩ => (single e).mp ep ▸ xe,fun xr => ⟨r,(single r).mpr rfl,xr⟩⟩
  subst m
  exact ⟨v,ok,q,ins,fresh,eqD,cost,test⟩

def Md_ord_hit_d (ω F : M.Domain) : Prop :=
  ∀ E, Co_ad_family0_d ω E → ∀ Y, M.MemberSubset Y ω → Md_pos_d I ω E Y →
    ∃ i V L R, M.PairMember I i V F ∧ Md_slice_d Y V L R ∧ Md_pos_d I ω E L ∧ Md_pos_d I ω E R

/-- 操作一：普通逃逸后立即登记该片，同时更新全部活动候补。 -/
theorem md_escape_add_l (Z : M.Models ZFC) {ω κ χ c b B z o F U E ℓ T G D R X : M.Domain}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (a : Md_live_d I ω κ c B z F E ℓ T G D R)
    (hit : Md_ord_hit_d I ω F) (xw : M.MemberSubset X ω) (pos : Md_pos_d I ω E X) :
    ∃ r E' ℓ' W H R', Md_piece_step_d I ω κ c B z F D E ℓ T G R r E' ℓ' W H R' ∧
      Md_cof_d ω r ∧ M.MemberSubset r X := by
  let h := ZFC.models_zf_l Z
  obtain ⟨S,s⟩ := md_temp_l I h cfg.height.1.1 cfg.fixed a.tree a.splits
  have splitting : Md_ord_splitting_d I ω κ E B S := ⟨s.graph,s.total,fun Y yw yp j jk => by
    obtain ⟨i,V,L,R,iv,lr,lp,rp⟩ := hit E a.ad Y yw yp
    obtain ⟨k,kk,jk,fk,kv⟩ := cfg.repeated i V iv j jk
    refine ⟨k,kk,jk,fun p fp => ?_⟩
    obtain ⟨W,pw⟩ := s.total k kk p fp
    have eq := cfg.fixed.graph.2 k W V (s.fixed k p W fp fk pw) kv
    exact ⟨V,L,R,eq ▸ pw,lr,lp,rp⟩⟩
  have small : ¬ M.CardinalLessOrEqual I U T := fun u => a.small.2
    (ZF.equinumerous_of_cardinalLessOrEqual h I a.small.1
      (md_le_trans_l I h ((cfg.cardinal.symm h I).imp fun _ f => f.1) u))
  obtain ⟨β,ν,r,bk,nt,nv,inf,rx,ort,car⟩ := md_ordinary_escape_l I Z cfg.omega cfg.height
    cfg.cofinality cfg.uncountable_cf cfg.bounding cfg.le_b a.ad splitting cfg.alphabet cfg.distinct
    xw pos cfg.reals small a.tree.1 a.labels
    (fun e l el => (a.carries e l el).imp fun _ h => ⟨h.1,h.2.1,md_carry_mono_l I s.sub h.2.2⟩)
  obtain ⟨E',ℓ',W,H,R',p⟩ := md_piece_add_l I Z cfg a s bk nv nt car inf ort
  exact ⟨r,E',ℓ',W,H,R',p,inf,rx⟩

end PseudocompactMAD
