import PseudocompactMAD.StagePools

/-! # 树、实际片与活动候补的阶段不变量 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_stage_cfg_d (ω κ χ c b B z o F U : M.Domain) : Prop where
  omega : M.IsOmega ω
  height : M.IsUncountableCardinal I ω κ
  cofinality : M.IsCofinality I χ κ
  uncountable_cf : M.mem ω χ
  bounding : Md_bnumber_d I ω b
  le_b : M.CardinalLessOrEqual I κ b
  continuum : M.IsUncountableCardinal I ω c
  height_lt : M.mem κ c
  reals : M.IsFunctionSpace I U ω B
  cardinal : M.Equinumerous I U c
  alphabet : ∀ a, M.mem a B ↔ a = z ∨ a = o
  distinct : z ≠ o
  fixed : Md_fixed_assignment_d I ω κ F
  repeated : ∀ i U, M.PairMember I i U F → ∀ j, M.mem j κ →
    ∃ k, M.mem k κ ∧ M.mem j k ∧ Md_fixed_level_d I ω k ∧ M.PairMember I k U F

structure Md_live_d (ω κ c B z F E ℓ T G D R : M.Domain) : Prop where
  tree : Md_tree_d I κ B T
  small : M.CardinalLess I T c
  splits : Md_perm_d I ω B F T G
  ad : Co_ad_family0_d ω E
  labels : M.IsSetInjectionFromTo I ℓ E T
  carries : ∀ e l, M.PairMember I e l ℓ → ∃ α, M.mem α κ ∧ M.IsSetFunctionFromTo I l α B ∧
    Md_old_label_d I ω z e l G
  table : Md_table_d I ω κ c B z T G E D R

theorem md_live_fat_split_l {ω κ χ c b B z o F U C E G S : M.Domain}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_temp_d I ω κ B F G S)
    (hit : ∀ Y, Md_fat_pos_d I ω C E Y → ∃ i V L R, M.PairMember I i V F ∧
      Md_slice_d Y V L R ∧ Md_fat_pos_d I ω C E L ∧ Md_fat_pos_d I ω C E R) :
    Md_fat_splitting_d I ω κ C E B S := by
  refine ⟨s.graph,s.total,fun Y yp j jk => ?_⟩
  obtain ⟨i,V,L,R,iv,lr,lp,rp⟩ := hit Y yp
  obtain ⟨k,kk,jk,fk,kv⟩ := cfg.repeated i V iv j jk
  refine ⟨k,kk,jk,fun p fp => ?_⟩
  obtain ⟨W,pw⟩ := s.total k kk p fp
  have eq := cfg.fixed.graph.2 k W V (s.fixed k p W fp fk pw) kv
  exact ⟨V,L,R,eq ▸ pw,lr,lp,rp⟩

structure Md_graft_d (ω κ c B z F E ℓ T G D R₀ V N S P W H R : M.Domain) : Prop where
  state : Md_live_d I ω κ c B z F E ℓ W H D R
  tree : M.IsUnionOfTwo W T V
  extend : M.MemberSubset G H
  splits : ∀ p U, M.PairMember I p U H ↔
    (M.mem p W ∧ (∀ V, ¬ M.PairMember I p V N) ∧ M.PairMember I p U S) ∨ M.PairMember I p U N
  indices : Md_keep_indices_d I D R₀ R
  choices : Md_keep_choices_d I D R₀ R
  cost : Md_cost_d I ω κ D T R₀ W R
  safe : ∀ C a J ρ L V l r, M.PairMember I C a R → Md_pool_code_d I a J ρ L V →
    M.PairMember I l r V → Md_orth_d ω P r

/-- 添上一段树、登记分裂并同步淘汰。这一步仍保留原来的实际片族。 -/
theorem md_graft_l (Z : M.Models ZFC) {ω κ χ c b B z o F U E ℓ T G D R V N S P β ν : M.Domain}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (a : Md_live_d I ω κ c B z F E ℓ T G D R)
    (s : Md_temp_d I ω κ B F G S) (bk : M.mem β κ) (nv : M.IsSetFunctionFromTo I ν β B)
    (nt : ¬ M.mem ν T) (pc : Md_old_label_d I ω z P ν S)
    (v : Md_tree_d I κ B V) (small : M.CardinalLess I V κ)
    (comparable : ∀ p, M.mem p V → ¬ Md_incomp_d p ν) (n : M.IsSetFunction I N)
    (fresh : ∀ p U, M.PairMember I p U N → M.mem p V ∧ ¬ M.mem p T ∧ M.MemberSubset U ω ∧
      ∃ α, M.IsSetFunctionFromTo I p α B ∧ ¬ Md_fixed_level_d I ω α) :
    ∃ W H R', Md_graft_d I ω κ c B z F E ℓ T G D R V N S P W H R' := by
  let h := ZFC.models_zf_l Z
  obtain ⟨W,w⟩ := KP.exists_unionOfTwo (ZF.modelsKP h) T V
  have wt := md_tree_union_l I a.tree v w
  have tw : M.MemberSubset T W := fun p pt => (w p).mpr (.inl pt)
  obtain ⟨H,hp,gh,read⟩ := md_perm_extend_l I h a.splits s tw wt n
    (fun p U pu => ⟨(w p).mpr (.inr (fresh p U pu).1),(fresh p U pu).2⟩)
  obtain ⟨R',rr,back,loss,safe⟩ := md_table_prune_l I Z cfg.omega cfg.height.1.1 cfg.continuum a.table tw
    (fun p pw pt => comparable p (((w p).mp pw).resolve_left pt)) gh s.sub s.graph bk nv nt cfg.alphabet pc
  refine ⟨W,H,R',⟨wt,md_less_union_l I h cfg.omega cfg.continuum a.small
    (md_small_by_l I h cfg.continuum.1 cfg.height_lt small.1) w,hp,a.ad,?_,?_,rr⟩,w,gh,read,md_pruned_indices_l I a.table rr.domain back,md_pruned_choices_l I back,
    ⟨⟨V,small.1,fun p pw pt => ((w p).mp pw).resolve_left pt⟩,loss⟩,safe⟩
  · exact ⟨⟨a.labels.1.1,a.labels.1.2.1,fun e ee =>
      (a.labels.1.2.2 e ee).imp fun l a => ⟨tw l a.1,a.2⟩⟩,a.labels.2⟩
  · exact fun e l el => (a.carries e l el).imp fun α h => ⟨h.1,h.2.1,md_carry_mono_l I gh h.2.2⟩

end PseudocompactMAD
