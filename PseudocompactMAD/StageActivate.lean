import PseudocompactMAD.StageLive
import PseudocompactMAD.Reserve

/-! # 操作二：胖逃逸后启用同步候补 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_restr_below_l {p q l α β B : M.Domain}
    (pf : M.IsSetFunctionFromTo I p α B) (qf : M.IsSetFunctionFromTo I q β B)
    (pl : M.IsRestrictionOf I p l α) (ql : M.IsRestrictionOf I q l β) (ab : M.MemberSubset α β) :
    M.MemberSubset p q := by
  refine (Descriptive.ds_restrict_iff_l I pf qf.1).mp ⟨pl.1,fun i b => ?_⟩
  exact (pl.2 i b).trans (and_congr_right fun ia => ⟨fun ib => (ql.2 i b).mpr ⟨ab i ia,ib⟩,
    fun iq => ((ql.2 i b).mp iq).2⟩)

/-- 新活动行的枝已与所有旧活动行正交，故可直接插入实际表。 -/
private theorem md_table_insert_l (K : M.Models KP) {ω κ c B z T G E D R C a' J ρ L V : M.Domain}
    (t : Md_table_d I ω κ c B z T G E D R) (fresh : ¬ M.mem C D)
    (code : Md_pool_code_d I a' J ρ L V) (p : Md_pool_d I ω κ c B z T G E C J ρ L V)
    (ort : ∀ C₀ a₀ J₀ ρ₀ L₀ V₀ l₀ r₀ l r, M.PairMember I C₀ a₀ R →
      Md_pool_code_d I a₀ J₀ ρ₀ L₀ V₀ → M.PairMember I l₀ r₀ V₀ → M.PairMember I l r V → Md_orth_d ω r r₀) :
    ∃ D' R', Md_table_d I ω κ c B z T G E D' R' ∧ M.MemberSubset R R' ∧
      (∀ C', M.mem C' D' ↔ M.mem C' D ∨ C' = C) ∧ M.PairMember I C a' R' := by
  obtain ⟨D',d⟩ := KP.exists_insert K D C
  obtain ⟨R',rg,rd,sub,rr⟩ := md_fn_add_l I K t.graph t.domain fresh d (y := a')
  refine ⟨D',R',⟨rg,rd,?_,?_⟩,sub,d,(rr C a').mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro C' b cb
    rcases (rr C' b).mp cb with old | ⟨rfl,rfl⟩
    · exact t.pool C' b old
    · exact ⟨J,ρ,L,V,code,p⟩
  · intro C₁ C₂ b₁ b₂ J₁ ρ₁ L₁ V₁ J₂ ρ₂ L₂ V₂ l₁ l₂ r₁ r₂ ne cb₁ cb₂ c₁ c₂ lr₁ lr₂
    rcases (rr C₁ b₁).mp cb₁ with q | ⟨rfl,rfl⟩ <;> rcases (rr _ _).mp cb₂ with s | ⟨rfl,rfl⟩
    · exact t.cross _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ne q s c₁ c₂ lr₁ lr₂
    · obtain ⟨_,_,_,e⟩ := md_pool_code_eq_l I c₂ code
      exact md_orth_symm_l (ort _ _ _ _ _ _ _ _ _ _ q c₁ lr₁ (e ▸ lr₂))
    · obtain ⟨_,_,_,e⟩ := md_pool_code_eq_l I c₁ code
      exact ort _ _ _ _ _ _ _ _ _ _ s c₂ lr₂ (e ▸ lr₁)
    · exact (ne rfl).elim

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 新候补以分支标签为键。旧候补先淘汰，再将新的一整行加入活动表。 -/
theorem md_activate_l {ω κ χ c b B z o F U E ℓ T G D R C X : M.Domain}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U)
    (a : Md_live_d Jp ω κ c B z F E ℓ T G D R)
    (hC : Md_blocks_d Jp ω C) (pos : Md_fat_pos_d Jp ω C E X)
    (fresh : ¬ M.mem C D)
    (hit : ∀ Y, Md_fat_pos_d Jp ω C E Y → ∃ i V L R, M.PairMember Jp i V F ∧
      Md_slice_d Y V L R ∧ Md_fat_pos_d Jp ω C E L ∧ Md_fat_pos_d Jp ω C E R)
    (thin : Md_directional_d Jp ω κ C) :
    ∃ W H D' R' a' J ρ L V, Md_live_d Jp ω κ c B z F E ℓ W H D' R' ∧
      M.MemberSubset T W ∧ M.MemberSubset G H ∧ (∀ C', M.mem C' D' ↔ M.mem C' D ∨ C' = C) ∧
      M.PairMember Jp C a' R' ∧ Md_pool_code_d Jp a' J ρ L V ∧ Md_keep_indices_d Jp D R R' ∧ Md_keep_choices_d Jp D R R' ∧
        Md_cost_d Jp ω κ D T R W R' := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := cfg.height.1.1
  obtain ⟨S,s⟩ := md_temp_l Jp h ko cfg.fixed a.tree a.splits
  have small : ¬ M.CardinalLessOrEqual Jp U T := fun ut => a.small.2
    (ZF.equinumerous_of_cardinalLessOrEqual h Jp a.small.1
      (md_le_trans_l Jp h ((cfg.cardinal.symm h Jp).imp fun _ f => f.1) ut))
  obtain ⟨β,ν,P,bk,nt,nv,fat,_,orth,pc⟩ := md_fat_escape_l Jp Z cfg.omega cfg.height
    cfg.cofinality cfg.uncountable_cf cfg.bounding cfg.le_b hC a.ad
    (md_live_fat_split_l Jp cfg s hit) thin cfg.alphabet cfg.distinct pos cfg.reals small a.tree.1 a.labels
    (fun e l el => (a.carries e l el).imp fun _ h => ⟨h.1,h.2.1,md_carry_mono_l Jp s.sub h.2.2⟩)
  obtain ⟨J,ρ,U',A,L,Pick,Label,T₀,N,res⟩ := md_synchronized_reserve_l Z cfg.omega cfg.height
    cfg.cofinality cfg.uncountable_cf hC fat bk nv cfg.alphabet cfg.distinct pc cfg.fixed a.tree.1 nt
  have rb := res.length.1
  have ro := res.length.2.1
  have pref {l p i} (ll : M.mem l L) (ir : M.mem i ρ) (pl : M.IsRestrictionOf Jp p l i) :=
    pl.isSetFunctionFromTo (res.frontier.label l ll) (ro.transitive i ir)
  have Tt : Md_tree_d Jp κ B T₀ := ⟨res.downward,fun p pt => by
    obtain ⟨l,ll,i,ir,pl⟩ := (res.prefixes p).mp pt
    exact ⟨i,ko.transitive ρ rb i ir,pref ll ir pl⟩⟩
  have comparable p (pt : M.mem p T₀) : ¬ Md_incomp_d p ν := by
    obtain ⟨l,ll,i,ir,pl⟩ := (res.prefixes p).mp pt
    obtain ⟨f,fu,fl⟩ := res.labels.2 l ll
    obtain ⟨r,_,fr⟩ := res.selectors.1.1.2.2 f fu
    have vl := (res.realizes f r l fr fl).2.2.1
    have pf := pref ll ir pl
    intro no
    apply no
    rcases ro.wellOrder.linear.compare i ir β res.anchor_length with eq | lt | gt
    · exact .inl (md_restr_below_l Jp pf nv pl vl (fun x => (eq x).mp))
    · exact .inl (md_restr_below_l Jp pf nv pl vl ((ro.mem res.anchor_length).transitive i lt))
    · exact .inr (md_restr_below_l Jp nv pf vl pl ((ro.mem ir).transitive β gt))
  obtain ⟨W,H,R₀,step⟩ := md_graft_l Jp Z cfg a s bk nv nt pc Tt res.small comparable res.new_splits
    (fun p U pu => ⟨(res.fresh p U pu).1,(res.fresh p U pu).2.1,(res.fresh p U pu).2.2.2⟩)
  obtain ⟨Linv,li,read⟩ := ZF.exists_inverseBijectionWithPairs h Jp res.labels
  obtain ⟨V,v,comp⟩ := ZF.exists_compositionFunction h Jp li.1.1 res.selectors.1.1
  have data {l r} (lr : M.PairMember Jp l r V) :
      Md_selector_d Jp ω C J r ∧ M.MemberSubset r P ∧ Md_old_label_d Jp ω z r l H := by
    obtain ⟨ll,f,lf,fr⟩ := (comp l r).mp lr
    obtain ⟨sel,sub,_,carry⟩ := res.realizes f r l fr ((read l f).mp lf)
    refine ⟨sel,sub,fun i d p id pi => ?_⟩
    have ir := (res.frontier.label l ll).input_mem_of_pairMember id
    have ik := ko.transitive ρ rb i ir
    have pf := pref ll ir pi
    have pw := (step.tree p).mpr (.inr (res.frontier.initial l ll i ir p pi))
    obtain ⟨Q,e,k,kw,q⟩ := carry i d p id pi
    refine ⟨Q,?_,k,kw,q⟩
    apply (step.splits p Q).mpr
    rcases e with ⟨ib,pq⟩ | ⟨_,fi,iq⟩ | ⟨_,_,pq⟩
    · refine .inl ⟨pw,fun V pv => ?_,pq⟩
      obtain ⟨d,_,id⟩ := nv.2.2 i ib
      exact KP.mem_irrefl_d K i (pf.input_mem_of_pairMember (md_pair_mono_l Jp (res.fresh p V pv).2.2.1 id))
    · obtain ⟨Q',pq⟩ := s.total i ik p pf
      have eq := cfg.fixed.graph.2 i Q' Q (s.fixed i p Q' pf fi pq) iq
      refine .inl ⟨pw,fun V pv => ?_,eq ▸ pq⟩
      obtain ⟨j,g,fix⟩ := (res.fresh p V pv).2.2.2.2
      exact fix (md_fn_domain_eq_l Jp h.1 pf.2.1 g.2.1 ▸ fi)
    · exact .inr pq
  have card : M.Equinumerous Jp L c := by
    have eq := h.1.eq_of_same_members U' U fun f => (res.branches f).trans (cfg.reals f).symm
    exact (show M.Equinumerous Jp L U' from ⟨Linv,li⟩).trans h Jp (eq.symm ▸ cfg.cardinal)
  have pool : Md_pool_d Jp ω κ c B z W H E C J ρ L V :=
    ⟨hC,res.indices,rb,res.length.2,⟨res.frontier.label,fun l ll lw =>
      ((step.tree l).mp lw).elim (res.full_outside l ll) (res.frontier.outside l ll),
      fun l ll i ir q ql => (step.tree q).mpr (.inr (res.frontier.initial l ll i ir q ql))⟩,
      card,v.1,v.2.1,fun l r lr =>
        ⟨(data lr).1,(data lr).2.2,fun e ee => md_orth_sub_l (orth e ee) (data lr).2.1 (fun _ => id)⟩⟩
  obtain ⟨a',code⟩ := md_pool_code_exists_l Jp J ρ L V
  obtain ⟨D',R',table,rs,d,ca⟩ := md_table_insert_l Jp K step.state.table fresh code pool
    (fun C a J ρ L V l r m t ca code lr mt =>
      md_orth_sub_l (step.safe C a J ρ L V l r ca code lr) (data mt).2.1 (fun _ => id))
  refine ⟨W,H,D',R',a',J,ρ,L,V,⟨step.state.tree,step.state.small,step.state.splits,step.state.ad,
    step.state.labels,step.state.carries,table⟩,fun p pt => (step.tree p).mpr (.inl pt),step.extend,d,ca,code,?_,?_,?_⟩
  · intro C' cd j
    refine ⟨fun a => md_index_mono_l Jp rs ((step.indices C' cd j).mp a),fun a => ?_⟩
    obtain ⟨i,ci⟩ := (step.state.table.domain C').mp cd
    obtain ⟨k,ρ,L,V,code,_⟩ := step.state.table.pool C' i ci
    have eq := md_index_eq_l Jp table.graph (md_index_mono_l Jp rs ⟨i,ρ,L,V,ci,code⟩) a
    exact (step.indices C' cd j).mpr (eq ▸ ⟨i,ρ,L,V,ci,code⟩)
  · rintro C' cd l r ⟨b,J,ρ,L,V,cb,p,lr⟩
    obtain ⟨i,ci⟩ := (step.state.table.domain C').mp cd
    have eq := table.graph.2 C' i b (md_pair_mono_l Jp rs ci) cb
    exact step.choices C' cd l r ⟨i,J,ρ,L,V,ci,eq.symm ▸ p,lr⟩
  · refine ⟨step.cost.1,?_⟩
    rintro C' cd A A' l ⟨b,J,ρ,V,cb,p⟩
    obtain ⟨i,ci⟩ := (step.state.table.domain C').mp cd
    have eq := table.graph.2 C' i b (md_pair_mono_l Jp rs ci) cb
    exact step.cost.2 C' cd A A' l ⟨i,J,ρ,V,ci,eq.symm ▸ p⟩

end
end PseudocompactMAD
