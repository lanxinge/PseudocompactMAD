import PseudocompactMAD.StageComplete

/-! # 新储备的初始化与活动任务的两片修补 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_block_out_d / md_block_out_m[𝒞] (C J X x) in M using I :=
  ⟪x ∉ X ∧ ∃ n ∈ J, ∃ V, Formula.satisfies_orderedPairMem_iff(n,V,C) ∧ x ∈ V⟫

theorem md_block_out_l (h : M.Models ZF) (ω C J X : M.Domain) :
    ∃ Y, ∀ x, M.mem x Y ↔ M.mem x ω ∧ Md_block_out_d I C J X x := by
  let φ : UnarySchema 3 := {code := closedₛ md_block_out_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push J |>.push X
  have sat x : φ.denote η x ↔ Md_block_out_d I C J X x := readₛ md_block_out_sat_l I ..
  obtain ⟨Y,y⟩ := ZF.separation_exists_d h φ η ω
  exact ⟨Y,fun x => (y x).trans (and_congr_right fun _ => sat x)⟩

theorem md_selector_trace_l {ω C J r a : M.Domain}
    (c : Md_blocks_d I ω C) (jw : M.MemberSubset J ω)
    (s : Md_selector_d I ω C J r) (sub : M.MemberSubset r a) :
    ∀ n, M.mem n J → Md_trace_d I C a n := by
  intro n nj
  obtain ⟨B,nb⟩ := (c.domain n).mp (jw n nj)
  obtain ⟨x,xb,xr,_⟩ := (s.2 n (jw n nj) B nb).1 nj
  exact ⟨B,x,nb,xb,sub x xr⟩

theorem md_stage_plain_l (Z : M.Models ZFC) {ω κ χ c b B z o F U X : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_completed_d I ω κ c B z F a)
    (hit : Md_ord_hit_d I ω F) (xw : M.MemberSubset X ω) (pos : Md_pos_d I ω a.E X) :
    ∃ r v, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧
      Md_insert_d a.A r v.A ∧ ¬ M.mem r a.A ∧ Md_cof_d ω r ∧ M.MemberSubset r X ∧ v.active = a.active ∧
        Md_cost_d I ω κ a.active a.T a.pool v.T v.pool := by
  obtain ⟨r,E,ℓ,T,G,R,p,inf,rx⟩ := md_escape_add_l I Z cfg s.live hit xw pos
  obtain ⟨v,s',g,ins,na,active,cost,_⟩ := md_finish_one_l I Z cfg.omega s p
  exact ⟨r,v,s',g,ins,na,inf,rx,active,cost⟩

/-- 先登记逃逸片并淘汰，再从同一指标域的当前候补晋升，合并后才测试核心。 -/
theorem md_repair_l (Z : M.Models ZFC) {ω κ χ c b B z o F U C J X Y : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_completed_d I ω κ c B z F a)
    (hit : Md_ord_hit_d I ω F) (idx : Md_index_at_d I a.pool C J)
    (y : ∀ x, M.mem x Y ↔ M.mem x ω ∧ Md_block_out_d I C J X x) (pos : Md_pos_d I ω a.E Y) :
    ∃ m v K, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧
      Md_insert_d a.A m v.A ∧ ¬ M.mem m a.A ∧ M.PairMember I C K v.core ∧ M.mem m K ∧ v.active = a.active ∧
      Md_cost_d I ω κ a.active a.T a.pool v.T v.pool ∧ ∃ u, Md_cof_d ω u ∧ M.MemberSubset u m ∧ ∀ x, M.mem x u → ¬ M.mem x X := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨u,E₁,ℓ₁,T₁,G₁,R₁,p,inf,uy⟩ := md_escape_add_l I Z cfg s.live hit (fun x xy => ((y x).mp xy).1) pos
  have cd : M.mem C a.active := idx.elim fun a₀ ⟨ρ,L,V,ca,code⟩ => (s.live.table.domain C).mpr ⟨a₀,ca⟩
  obtain ⟨a₁,ρ,L,V,ca,code⟩ := (p.indices C cd J).mp idx
  obtain ⟨J',ρ',L',V',cp,pool⟩ := p.state.table.pool C a₁ ca
  obtain ⟨eJ,eρ,eL,eV⟩ := md_pool_code_eq_l I cp code
  subst J'
  obtain ⟨r,E₂,ℓ₂,T₂,G₂,R₂,q,sel⟩ := md_promote_l I Z cfg p.state ca code
  obtain ⟨P,pair⟩ := KP.exists_pair Kp u r
  have union : M.IsUnionOfTwo E₂ a.E P := fun x => (q.pieces x).trans ((or_congr (p.pieces x) Iff.rfl).trans
    (or_assoc.trans (or_congr Iff.rfl (pair x).symm)))
  obtain ⟨m,v,done,g,ins,na,mP,eqD,cost,test⟩ := md_finish_parts_l I Z cfg.omega s q.state
    (fun x hx => q.labels x (p.labels x hx)) (fun x hx => q.tree x (p.tree x hx)) (fun x hx => q.splits x (p.splits x hx))
    (fun C cd J => (p.indices C cd J).trans (q.indices C cd J))
    (fun C cd l r lr => p.choices C cd l r (q.choices C cd l r lr))
    (md_cost_comp_l I h cfg.omega cfg.height (fun _ => id) (md_table_labels_l I p.state.table) p.cost q.cost) union
    (md_fin_pair_l I h cfg.omega pair) ⟨u,(pair u).mpr (.inl rfl)⟩
    (fun x xp => ((pair x).mp xp).elim (fun e => e.symm ▸ p.fresh)
      (fun e => e.symm ▸ fun re => q.fresh ((p.pieces r).mpr (.inl re))))
  obtain ⟨K,ck⟩ := (s.cores.domain C).mp cd
  obtain ⟨J₀,old,k⟩ := s.cores.core C K ck
  have e := md_index_eq_l I s.live.table.graph old idx
  subst J₀
  obtain ⟨W,cw⟩ := (done.cores.domain C).mp (g.active C cd)
  have contains {x e} (ep : M.mem e P) (xe : M.mem x e) : M.mem x m := (mP x).mpr ⟨e,ep,xe⟩
  have forced := md_core_test_forced_l I h k.2.1 (test C J K W ck cw idx)
    (md_selector_trace_l I pool.blocks pool.indices.1 sel (fun x xr => contains ((pair r).mpr (.inr rfl)) xr))
  exact ⟨m,v,W,done,g,ins,na,cw,forced,eqD,cost,u,inf,fun x xu => contains ((pair u).mpr (.inl rfl)) xu,
    fun x xu => ((y x).mp (uy x xu)).2.1⟩

def Md_fat_hit_d (ω F : M.Domain) : Prop :=
  ∀ C E, Md_blocks_d I ω C → Co_ad_family0_d ω E → ∀ Y, Md_fat_pos_d I ω C E Y →
    ∃ i V L R, M.PairMember I i V F ∧ Md_slice_d Y V L R ∧
      Md_fat_pos_d I ω C E L ∧ Md_fat_pos_d I ω C E R

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 初始化核心后立即晋升一条新候补，故完成阶段的目标核心非空。 -/
theorem md_activate_complete_l {ω κ χ c b B z o F U C X : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U) (s : Md_completed_d Jp ω κ c B z F a)
    (cC : Md_blocks_d Jp ω C) (pos : Md_fat_pos_d Jp ω C a.E X)
    (fresh : ¬ M.mem C a.active) (hit : Md_fat_hit_d Jp ω F) (thin : Md_directional_d Jp ω κ C) :
    ∃ r v K, Md_completed_d Jp ω κ c B z F v ∧ Md_stage_grow_d Jp a v ∧ Md_insert_d a.A r v.A ∧
      ¬ M.mem r a.A ∧ M.PairMember Jp C K v.core ∧ M.mem r K ∧ Md_insert_d a.active C v.active ∧
      Md_cost_d Jp ω κ a.active a.T a.pool v.T v.pool := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  obtain ⟨T,G,D,R,q,J,ρ,L,V,live,tree,split,d,cq,code,keep,choices,cost⟩ := md_activate_l Z cfg s.live cC pos fresh
    (hit C a.E cC s.live.ad) thin
  obtain ⟨J',ρ',L',V',qc,p⟩ := live.table.pool C q cq
  obtain ⟨j,_,_,_⟩ := md_pool_code_eq_l Jp qc code
  subst J'
  obtain ⟨α,enum,ao,ef⟩ := md_members_enum_l Jp Z cfg.continuum.1.1 s.members
    (md_le_trans_l Jp h ⟨a.label,s.live.labels⟩ s.live.small.1)
  obtain ⟨K,k⟩ := md_core_scan_l Jp Z cfg.omega p.indices ao ef
  have idx : Md_index_at_d Jp R C J := ⟨q,ρ,L,V,cq,code⟩
  obtain ⟨K₀,cores,k₀,ck⟩ := md_core_table_add_l Jp Kp s.cores fresh d keep idx k
  let u : Md_stage M := ⟨a.A,a.E,a.O,a.label,T,G,D,R,K₀⟩
  have ready : Md_completed_d Jp ω κ c B z F u := ⟨live,s.members,cores⟩
  have before : Md_stage_grow_d Jp a u := ⟨fun _ => id,fun _ => id,fun _ => id,fun _ => id,tree,split,
    fun C cd => (d C).mpr (.inl cd),keep,choices,fun C P Q cp cq => by
      have eq := cores.graph.2 C P Q (md_pair_mono_l Jp k₀ cp) cq
      exact eq ▸ fun _ => id⟩
  obtain ⟨r,E',ℓ',W,H,R',p',sel⟩ := md_promote_l Jp Z cfg live cq code
  obtain ⟨v,done,g,ins,nr,eqD,spent,test⟩ := md_finish_one_l Jp Z cfg.omega ready p'
  have cd := (d C).mpr (.inr rfl)
  obtain ⟨Q,cQ⟩ := (done.cores.domain C).mp (g.active C cd)
  have forced := md_core_test_forced_l Jp h k.2.1 (test C J K Q ck cQ idx)
    (md_selector_trace_l Jp cC p.indices.1 sel (fun _ => id))
  exact ⟨r,v,Q,done,md_stage_grow_trans_l Jp s.cores.domain cores.domain before g,ins,nr,cQ,forced,eqD.symm ▸ d,
    md_cost_comp_l Jp h cfg.omega cfg.height before.active (fun C cd => md_table_labels_l Jp live.table C (before.active C cd)) cost spent⟩

end
end PseudocompactMAD
