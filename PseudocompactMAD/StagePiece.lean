import PseudocompactMAD.StageLive

/-! # 登记实际片及从活动候补中晋升一条分支 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_cof_orth_fresh_l (K : M.Models KP) {ω E r : M.Domain}
    (hω : M.IsOmega ω) (inf : Md_cof_d ω r) (orth : Md_orth_family_d ω E r) : ¬ M.mem r E := by
  intro re
  obtain ⟨b,bw,rb⟩ := orth r re
  exact ((md_cof_iff_l K hω inf.1).mp inf) ⟨b,bw,fun x xr => rb x xr xr⟩

theorem md_ad_add_l {ω E E' r : M.Domain} (ad : Co_ad_family0_d ω E)
    (inf : Md_cof_d ω r) (orth : Md_orth_family_d ω E r)
    (ins : ∀ e, M.mem e E' ↔ M.mem e E ∨ e = r) : Co_ad_family0_d ω E' := by
  refine ⟨fun e ee => ((ins e).mp ee).elim (ad.1 e) (fun eq => eq.symm ▸ inf),?_⟩
  intro e ee f ff ne
  rcases (ins e).mp ee with u | u <;> rcases (ins f).mp ff with v | v
  · exact ad.2 e u f v ne
  · exact v.symm ▸ md_orth_symm_l (orth e u)
  · exact u.symm ▸ orth f v
  · exact (ne (u.trans v.symm)).elim

structure Md_piece_step_d (ω κ c B z F D E ℓ T G R r E' ℓ' W H R' : M.Domain) : Prop where
  state : Md_live_d I ω κ c B z F E' ℓ' W H D R'
  pieces : ∀ e, M.mem e E' ↔ M.mem e E ∨ e = r
  fresh : ¬ M.mem r E
  labels : M.MemberSubset ℓ ℓ'
  tree : M.MemberSubset T W
  splits : M.MemberSubset G H
  indices : Md_keep_indices_d I D R R'
  choices : Md_keep_choices_d I D R R'
  cost : Md_cost_d I ω κ D T R W R'

/-- 登记全标签和真前缀，留在候补表里的分支与新片正交。 -/
theorem md_piece_add_l (Z : M.Models ZFC) {ω κ χ c b B z o F U E ℓ T G D R S β ν r : M.Domain}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (a : Md_live_d I ω κ c B z F E ℓ T G D R)
    (s : Md_temp_d I ω κ B F G S) (bk : M.mem β κ) (nv : M.IsSetFunctionFromTo I ν β B)
    (nt : ¬ M.mem ν T) (pc : Md_old_label_d I ω z r ν S)
    (inf : Md_cof_d ω r) (orth : Md_orth_family_d ω E r) :
    ∃ E' ℓ' W H R', Md_piece_step_d I ω κ c B z F D E ℓ T G R r E' ℓ' W H R' := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,p,νp,small,sub⟩ := md_piece_tree_l I h cfg.omega cfg.height bk nv
  obtain ⟨N,n⟩ := KP.exists_empty K
  have nfun := (md_empty_fn_l I (B := B) n).1
  have no {p U} (pu : M.PairMember I p U N) : False := pu.elim fun v hv => n v hv.2
  obtain ⟨W,H,R',g⟩ := md_graft_l I Z cfg a s bk nv nt pc p small
    (fun p pp h => h (.inl (sub p pp))) nfun (fun p U pu => (no pu).elim)
  have νw := (g.tree ν).mpr (.inr νp)
  have re := md_cof_orth_fresh_l K cfg.omega inf orth
  obtain ⟨E',e⟩ := KP.exists_insert K E r
  obtain ⟨ℓ',l,dl,ls,lr⟩ := md_fn_add_l I K a.labels.1.1 a.labels.1.2.1 re e (y := ν)
  have inj : M.IsSetInjectionFromTo I ℓ' E' W := by
    refine ⟨⟨l,dl,fun x xe => ?_⟩,fun u v y uy vy => ?_⟩
    · rcases (e x).mp xe with xe | rfl
      · obtain ⟨b,bw,xb⟩ := g.state.labels.1.2.2 x xe
        exact ⟨b,bw,(lr x b).mpr (.inl xb)⟩
      · exact ⟨ν,νw,(lr _ ν).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rcases (lr u y).mp uy with uu | ⟨ur,yn⟩ <;> rcases (lr v y).mp vy with vv | ⟨vr,yn'⟩
      · exact a.labels.2 u v y uu vv
      · exact (nt (yn' ▸ a.labels.1.output_mem_of_pairMember uu)).elim
      · exact (nt (yn ▸ a.labels.1.output_mem_of_pairMember vv)).elim
      · exact ur.trans vr.symm
  have carry : Md_old_label_d I ω z r ν H := by
    intro i b t ib tr
    obtain ⟨V,tv,k,kw,v⟩ := pc i b t ib tr
    have tp := p.1 ν νp i β nv.2.1 (nv.input_mem_of_pairMember ib) t tr
    exact ⟨V,(g.splits t V).mpr (.inl ⟨(g.tree t).mpr (.inr tp),fun _ x => no x,tv⟩),k,kw,v⟩
  have table : Md_table_d I ω κ c B z W H E' D R' := by
    refine ⟨g.state.table.graph,g.state.table.domain,fun C v cv => ?_,g.state.table.cross⟩
    obtain ⟨J,ρ,L,V,code,p⟩ := g.state.table.pool C v cv
    refine ⟨J,ρ,L,V,code,p.blocks,p.indices,p.length,p.limit,p.frontier,p.size,p.graph,p.domain,fun l y ly => ?_⟩
    obtain ⟨sel,car,orth⟩ := p.branch l y ly
    exact ⟨sel,car,fun x xx => ((e x).mp xx).elim (orth x) (fun eq => eq.symm ▸ md_orth_symm_l
      (g.safe C v J ρ L V l y cv code ly))⟩
  refine ⟨E',ℓ',W,H,R',⟨g.state.tree,g.state.small,g.state.splits,md_ad_add_l a.ad inf orth e,inj,?_,table⟩,
    e,re,ls,fun p pt => (g.tree p).mpr (.inl pt),g.extend,g.indices,g.choices,g.cost⟩
  intro x l xl
  rcases (lr x l).mp xl with xl | ⟨rfl,rfl⟩
  · exact g.state.carries x l xl
  · exact ⟨β,bk,nv,carry⟩

theorem md_selector_cof_l (Z : M.Models ZFC) {ω C J r : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (j : Md_cof_d ω J)
    (sel : Md_selector_d I ω C J r) : Md_cof_d ω r := by
  let K := ZF.modelsKP (ZFC.models_zf_l Z)
  apply (md_cof_iff_l K hω sel.1).mpr
  rintro ⟨b,bw,cut⟩
  obtain ⟨m,mw,good⟩ := md_block_hits_bound_l I Z hω c bw
  obtain ⟨n,nj,mn⟩ := j.2 m mw
  have nw := j.1 n nj
  obtain ⟨V,nv⟩ := (c.domain n).mp nw
  obtain ⟨x,xv,xr,_⟩ := (sel.2 n nw V nv).1 nj
  exact good n V nv (md_nat_asymm_l K hω nw mn) x xv (cut x xr)

/-- 从指定的活动行取一条尚未退役的分支，然后在整个表中同步淘汰。 -/
theorem md_promote_l (Z : M.Models ZFC) {ω κ χ c b B z o F U E ℓ T G D R C a₀ J ρ L V : M.Domain}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (a : Md_live_d I ω κ c B z F E ℓ T G D R)
    (ca : M.PairMember I C a₀ R) (code : Md_pool_code_d I a₀ J ρ L V) :
    ∃ r E' ℓ' W H R', Md_piece_step_d I ω κ c B z F D E ℓ T G R r E' ℓ' W H R' ∧
      Md_selector_d I ω C J r := by
  let h := ZFC.models_zf_l Z
  obtain ⟨J',ρ',L',V',code',p⟩ := a.table.pool C a₀ ca
  obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I code' code
  obtain ⟨g,fn⟩ := p.size.symm h I
  obtain ⟨l,ll,_⟩ := fn.1.1.2.2 ω cfg.continuum.2
  obtain ⟨r,lr⟩ := (p.domain l).mp ll
  obtain ⟨sel,carry,orth⟩ := p.branch l r lr
  obtain ⟨S,s⟩ := md_temp_l I h cfg.height.1.1 cfg.fixed a.tree a.splits
  obtain ⟨E',ℓ',W,H,R',step⟩ := md_piece_add_l I Z cfg a s p.length (p.frontier.label l ll) (p.frontier.outside l ll)
    (md_carry_mono_l I s.sub carry) (md_selector_cof_l I Z cfg.omega p.blocks p.indices sel) orth
  exact ⟨r,E',ℓ',W,H,R',step,sel⟩

end PseudocompactMAD
