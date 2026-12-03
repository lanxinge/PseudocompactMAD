import PseudocompactMAD.CoveredVisit

/-! # 论文 §4.7 的单个后继阶段 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_padding_pos_l (Z : M.Models ZFC) {ω A E O : M.Domain}
    (hω : M.IsOmega ω) (m : Md_members_d I ω A E O) (ad : Co_ad_family0_d ω E) :
    Md_pos_d I ω E ω := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨G,g,read⟩ := md_owner_fn_l I h m
  have inf : ¬ Finite_d I ω E := fun fin => m.infinite (ZF.finite_image_l I h hω fin g (by
    intro a aa
    obtain ⟨P,ap⟩ := (m.domain a).mp aa
    obtain ⟨e,ep⟩ := (m.row a P ap).2.2.1
    have ee := (m.row a P ap).1 e ep
    exact ⟨e,ee,(read e a).mpr ⟨ee,P,ap,ep⟩⟩))
  intro H he hf b bw
  obtain ⟨e,ee,eh⟩ : ∃ e, M.mem e E ∧ ¬ M.mem e H := Classical.byContradiction fun no =>
    inf (ZF.finite_subset_l I h hf (fun e ee => Classical.byContradiction fun eh => no ⟨e,ee,eh⟩))
  obtain ⟨t,tw,meet⟩ := md_finite_meet_bound_l I Z hω hf (fun f fh => ad.2 e ee f (he f fh) (fun eq => eh (eq.symm ▸ fh)))
  obtain ⟨k,kw,_,_,ab⟩ := md_omega_max_l K hω tw bw
  obtain ⟨x,xe,kx⟩ := (ad.1 e ee).2 k kw
  have xw := (ad.1 e ee).1 x xe
  obtain ⟨tx,bx⟩ := ab x xw kx
  exact ⟨x,xw,bx,fun f fh xf => md_nat_asymm_l K hω xw tx (meet f fh x xe xf)⟩

/-- 若任务本身没有增加实际成员，就从 ω 补入一片。 -/
theorem md_padding_l (Z : M.Models ZFC) {ω κ χ c b B z o F U : M.Domain} {a v : Md_stage M}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_completed_d I ω κ c B z F v)
    (hit : Md_ord_hit_d I ω F) (sub : M.MemberSubset a.A v.A) (fin : Md_finite_add_d I ω a.A v.A) :
    ∃ w, Md_completed_d I ω κ c B z F w ∧ Md_stage_grow_d I v w ∧ w.active = v.active ∧ Md_cost_d I ω κ v.active v.T v.pool w.T w.pool ∧
      Md_finite_add_d I ω a.A w.A ∧ ∃ m, M.mem m w.A ∧ ¬ M.mem m a.A := by
  classical
  by_cases changed : ∃ m, M.mem m v.A ∧ ¬ M.mem m a.A
  · exact ⟨v,s,md_stage_grow_refl_l I s.cores.graph,rfl,md_cost_refl_l I (ZFC.models_zf_l Z) cfg.omega s.live.table.graph,fin,changed⟩
  · obtain ⟨m,w,ok,gr,ins,fresh,_,_,eq,cost⟩ := md_stage_plain_l I Z cfg s hit (fun _ => id)
      (md_padding_pos_l I Z cfg.omega s.members s.live.ad)
    exact ⟨w,ok,gr,eq,cost,md_finite_add_insert_l I (ZFC.models_zf_l Z) cfg.omega fin ins,m,
      (ins m).mpr (.inr rfl),fun ma => fresh (sub m ma)⟩

def Md_ledger_d (ω Q : M.Domain) (a : Md_stage M) : Prop :=
  ∀ C, M.mem C Q → ¬ M.mem C a.active ∧ ∃ J K, Md_resolved_d I ω C a.A J K

private theorem md_ledger_mono_l {ω Q : M.Domain} {a v : Md_stage M}
    (l : Md_ledger_d I ω Q a) (sub : M.MemberSubset a.A v.A)
    (inactive : ∀ C, M.mem C Q → ¬ M.mem C v.active) : Md_ledger_d I ω Q v := by
  intro C cq
  obtain ⟨_,J,K,cof,ka,fin,ne,rows⟩ := l C cq
  exact ⟨inactive C cq,J,K,cof,fun x xk => sub x (ka x xk),fin,ne,rows⟩

def Md_pair_receipt_d (ω C X Q : M.Domain) (a v : Md_stage M) : Prop :=
  M.mem C Q ∨
  (¬ M.mem C a.active ∧ M.mem C v.active ∧ ∃ K r, M.PairMember I C K v.core ∧ M.mem r K) ∨
  (M.mem C a.active ∧ ∃ J Y, Md_index_at_d I a.pool C J ∧
    (∀ x, M.mem x Y ↔ M.mem x ω ∧ Md_block_out_d I C J X x) ∧
    (¬ Md_pos_d I ω a.E Y ∨ ∃ K m r, M.PairMember I C K v.core ∧ M.mem m K ∧
      Md_cof_d ω r ∧ M.MemberSubset r m ∧ ∀ x, M.mem x r → ¬ M.mem x X))

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 第一次访问按有限覆盖分流，已活动的任务实行两片修补。 -/
theorem md_pair_task_l {ω κ χ c b B z o F U C X Q : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U) (s : Md_completed_d Jp ω κ c B z F a)
    (l : Md_ledger_d Jp ω Q a) (cC : Md_blocks_d Jp ω C)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F) (thin : Md_directional_d Jp ω κ C) :
    ∃ v Q', Md_completed_d Jp ω κ c B z F v ∧ Md_stage_grow_d Jp a v ∧ Md_ledger_d Jp ω Q' v ∧
      M.MemberSubset Q Q' ∧ Md_finite_add_d Jp ω a.A v.A ∧
      Md_cost_d Jp ω κ a.active a.T a.pool v.T v.pool ∧ Md_pair_receipt_d Jp ω C X Q' a v ∧
      (Md_core_nonempty_d Jp a.core → Md_core_nonempty_d Jp v.core) := by
  classical
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have zero := md_finite_add_refl_l Jp h (A := a.A) cfg.omega
  have idle := md_cost_refl_l Jp h (κ := κ) (T := a.T) (D := a.active) cfg.omega s.live.table.graph
  by_cases active : M.mem C a.active
  · obtain ⟨p,cp⟩ := (s.live.table.domain C).mp active
    obtain ⟨J,ρ,L,V,code,_⟩ := s.live.table.pool C p cp
    have idx : Md_index_at_d Jp a.pool C J := ⟨p,ρ,L,V,cp,code⟩
    obtain ⟨Y,y⟩ := md_block_out_l Jp h ω C J X
    by_cases pos : Md_pos_d Jp ω a.E Y
    · obtain ⟨m,v,K,ok,g,ins,_,ck,mk,eq,cost,r,inf,rm,rx⟩ := md_repair_l Jp Z cfg s ord idx y pos
      exact ⟨v,Q,ok,g,md_ledger_mono_l Jp l g.members (fun B b => eq.symm ▸ (l B b).1),fun _ => id,
        md_finite_add_insert_l Jp h cfg.omega zero ins,cost,.inr (.inr ⟨active,J,Y,idx,y,.inr ⟨K,m,r,ck,mk,inf,rm,rx⟩⟩),
        md_core_nonempty_same_l Jp s.cores.domain ok.cores.domain g eq⟩
    · exact ⟨a,Q,s,md_stage_grow_refl_l Jp s.cores.graph,l,fun _ => id,zero,idle,
        .inr (.inr ⟨active,J,Y,idx,y,.inl pos⟩),id⟩
  · by_cases resolved : M.mem C Q
    · exact ⟨a,Q,s,md_stage_grow_refl_l Jp s.cores.graph,l,fun _ => id,zero,idle,.inl resolved,id⟩
    · obtain ⟨e,empty⟩ := KP.exists_empty K
      obtain ⟨Y,y⟩ := md_block_out_l Jp h ω C ω e
      have supp : Md_support_d Jp ω C Y := fun x xy => ((y x).mp xy).2.2
      by_cases pos : Md_fat_cover_d Jp ω C a.E Y
      · obtain ⟨D,_,d⟩ := md_thin_ideal_l Jp h cfg.omega cC
        have yw : M.MemberSubset Y ω := fun x xy => ((y x).mp xy).1
        obtain ⟨H,Z₀,ha,hf,zd,cov⟩ := (md_owner_cover_l Jp h cfg.omega s.members).mp
          ((md_fat_covered_l Jp h yw d).mp pos)
        obtain ⟨v,J,W,ok,g,eq,fin,cost,done⟩ := md_covered_visit_l Jp Z cfg s ord cC ha hf ((d Z₀).mp zd).2
          (fun n V nv x xv => cov x ((y x).mpr ⟨(cC.block n V nv).1 x xv,empty x,
            n,(cC.domain n).mpr ⟨V,nv⟩,V,nv,xv⟩))
        obtain ⟨Q',add⟩ := KP.exists_insert K Q C
        refine ⟨v,Q',ok,g,?_,fun C hc => (add C).mpr (.inl hc),fin,cost,.inl ((add C).mpr (.inr rfl)),
          md_core_nonempty_same_l Jp s.cores.domain ok.cores.domain g eq⟩
        intro B b
        rcases (add B).mp b with old | rfl
        · exact md_ledger_mono_l Jp l g.members (fun B b => eq.symm ▸ (l B b).1) B old
        · exact ⟨eq.symm ▸ active,J,W,done⟩
      · obtain ⟨r,v,K,ok,g,ins,_,ck,rk,add,cost⟩ := md_activate_complete_l Z cfg s cC ⟨supp,pos⟩ active fat thin
        refine ⟨v,Q,ok,g,md_ledger_mono_l Jp l g.members ?_,fun _ => id,
          md_finite_add_insert_l Jp h cfg.omega zero ins,cost,.inr (.inl ⟨active,(add C).mpr (.inr rfl),K,r,ck,rk⟩),?_⟩
        · exact fun B b ba => ((add B).mp ba).elim (l B b).1 (fun eq => resolved (eq ▸ b))
        · intro old
          apply md_core_nonempty_grow_l Jp s.cores.domain g old
          intro D W dw no
          have e := ((add D).mp ((ok.cores.domain D).mpr ⟨W,dw⟩)).resolve_left no
          subst D
          exact ⟨r,(ok.cores.graph.2 C K W ck dw) ▸ rk⟩

/-- 成对任务及其补足步骤，显式给出任务完成时和后继时的状态。 -/
theorem md_successor_pair_l {ω κ χ c b B z o F U C X Q : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U) (s : Md_completed_d Jp ω κ c B z F a)
    (l : Md_ledger_d Jp ω Q a) (cC : Md_blocks_d Jp ω C)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F) (thin : Md_directional_d Jp ω κ C) :
    ∃ v w Q', Md_completed_d Jp ω κ c B z F v ∧ Md_pair_receipt_d Jp ω C X Q' a v ∧
      Md_completed_d Jp ω κ c B z F w ∧ Md_stage_grow_d Jp a w ∧ Md_stage_grow_d Jp v w ∧ Md_ledger_d Jp ω Q' w ∧
      M.MemberSubset Q Q' ∧ Md_finite_add_d Jp ω a.A w.A ∧ Md_cost_d Jp ω κ a.active a.T a.pool w.T w.pool ∧ (∃ r, M.mem r w.A ∧ ¬ M.mem r a.A) ∧
      (Md_core_nonempty_d Jp a.core → Md_core_nonempty_d Jp w.core) := by
  obtain ⟨v,Q',ok,g,lv,sub,fin,cost,receipt,full⟩ := md_pair_task_l Z cfg s l cC ord fat thin (X := X)
  obtain ⟨w,done,vg,eq,spent,fin,nonzero⟩ := md_padding_l Jp Z cfg ok ord g.members fin
  exact ⟨v,w,Q',ok,receipt,done,md_stage_grow_trans_l Jp s.cores.domain ok.cores.domain g vg,vg,
    md_ledger_mono_l Jp lv vg.members (fun C c => eq.symm ▸ (lv C c).1),sub,fin,
    md_cost_comp_l Jp (ZFC.models_zf_l Z) cfg.omega cfg.height g.active
      (fun C cd => md_table_labels_l Jp ok.live.table C (g.active C cd)) cost spent,nonzero,
    fun old => md_core_nonempty_same_l Jp ok.cores.domain done.cores.domain vg eq (full old)⟩

end

/-- 极大性任务确保有实际成员和指定无限集无限相交，再按需补足。 -/
theorem md_successor_max_l (Z : M.Models ZFC) {ω κ χ c b B z o F U X Q : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_completed_d I ω κ c B z F a)
    (l : Md_ledger_d I ω Q a) (ord : Md_ord_hit_d I ω F) (inf : Md_cof_d ω X) :
    ∃ v, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧ Md_ledger_d I ω Q v ∧
      Md_finite_add_d I ω a.A v.A ∧ Md_cost_d I ω κ a.active a.T a.pool v.T v.pool ∧ (∃ r, M.mem r v.A ∧ ¬ M.mem r a.A) ∧
      (∃ e, M.mem e v.A ∧ Md_meet_cof_d ω X e) ∧
      (Md_core_nonempty_d I a.core → Md_core_nonempty_d I v.core) := by
  classical
  let h := ZFC.models_zf_l Z
  have zero := md_finite_add_refl_l I h (A := a.A) cfg.omega
  by_cases pos : Md_pos_d I ω a.E X
  · obtain ⟨r,v,ok,g,ins,na,ri,rx,eq,cost⟩ := md_stage_plain_l I Z cfg s ord inf.1 pos
    have rv := (ins r).mpr (.inr rfl)
    exact ⟨v,ok,g,md_ledger_mono_l I l g.members (fun C c => eq.symm ▸ (l C c).1),
      md_finite_add_insert_l I h cfg.omega zero ins,cost,⟨r,rv,na⟩,⟨r,rv,
      fun b bw => (ri.2 b bw).imp fun x a => ⟨rx x a.1,a.1,a.2⟩⟩,
      md_core_nonempty_same_l I s.cores.domain ok.cores.domain g eq⟩
  · obtain ⟨D,_,d⟩ := md_bound_ideal_l h cfg.omega
    have cover := (md_owner_cover_l I h cfg.omega s.members).mp (Classical.byContradiction fun no =>
      pos ((md_pos_covered_l I h (E := a.E) cfg.omega inf.1 d).mpr no))
    obtain ⟨e,ea,meet⟩ := md_cof_covered_hit_l I Z cfg.omega inf d cover
    obtain ⟨v,ok,g,eq,cost,fin,added⟩ := md_padding_l I Z cfg s ord (fun _ => id) zero
    exact ⟨v,ok,g,md_ledger_mono_l I l g.members (fun C c => eq.symm ▸ (l C c).1),fin,cost,added,⟨e,g.members e ea,meet⟩,
      md_core_nonempty_same_l I s.cores.domain ok.cores.domain g eq⟩

end PseudocompactMAD
