import PseudocompactMAD.FixedSchedule
import PseudocompactMAD.InitialStage

/-! # 从论文假设 (H1)–(H3) 得到连续统长度的内部递归 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 论文 (H2) 的两个正分裂条件，分裂集直接取自给定的实际族。 -/
structure Md_positive_split_d (ω ℱ : M.Domain) : Prop where
  subsets : ∀ V, M.mem V ℱ → M.MemberSubset V ω
  ordinary : ∀ E, Co_ad_family0_d ω E → ∀ Y, M.MemberSubset Y ω → Md_pos_d I ω E Y →
    ∃ V L R, M.mem V ℱ ∧ Md_slice_d Y V L R ∧ Md_pos_d I ω E L ∧ Md_pos_d I ω E R
  fat : ∀ C E, Md_blocks_d I ω C → Co_ad_family0_d ω E → ∀ Y, Md_fat_pos_d I ω C E Y →
    ∃ V L R, M.mem V ℱ ∧ Md_slice_d Y V L R ∧ Md_fat_pos_d I ω C E L ∧ Md_fat_pos_d I ω C E R

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 论文 §4.1–§4.6。分裂表、初始阶段、任务表和阶段序列均为模型中的实际集合。 -/
theorem md_internal_recursion_l {ω κ χ b c P ℱ : M.Domain}
    (hω : M.IsOmega ω) (kC : M.IsCardinal Jp κ) (cf : M.IsCofinality Jp χ κ) (wc : M.mem ω χ)
    (bound : Md_bnumber_d Jp ω b) (kb : M.CardinalLessOrEqual Jp κ b) (kc : M.mem κ c)
    (power : M.IsPowerSetOf P ω) (continuum : M.IsCardinalOf Jp c P)
    (size : M.CardinalLessOrEqual Jp ℱ κ) (split : Md_positive_split_d Jp ω ℱ)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C) :
    ∃ z o B U F S s₀ H a Q, Md_stage_cfg_d Jp ω κ χ c b B z o F U ∧
      (∀ i V, M.PairMember Jp i V F → M.mem V ℱ) ∧
      Md_task_schedule_d Jp ω c z o S ∧ Md_stage_decode_d Jp s₀ a Q ∧ Md_seed_d Jp ω κ c B z F a Q ∧
      Md_stage_history_d Jp ω κ c B z F H c ∧
      M.IsRecursiveSequence Jp (Md_transition_d Jp ω κ c B z o F S s₀) H c := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨G,g⟩ := cf.hasCofinalSequence
  have wk : M.mem ω κ := (cf.minimal (g.isLimitOrdinal.hasCofinalOrdinalSequence_self h Jp)).elim
    (fun e => e ▸ wc) (fun m => kC.1.transitive χ m ω wc)
  have height : M.IsUncountableCardinal Jp ω κ := ⟨kC,wk⟩
  have cc : M.IsUncountableCardinal Jp ω c := ⟨continuum.1,continuum.1.1.transitive κ kc ω wk⟩
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨o,zo,_⟩ := hω.1.2 z zw
  have ne : z ≠ o := fun e => ze z (e.symm ▸ zo.predecessor_mem)
  obtain ⟨B,bits⟩ := KP.exists_pair K z o
  obtain ⟨U,u⟩ := ZF.exists_functionSpace h Jp ω B
  have uc := (ZF.equinumerous_powerSet_functionSpace h Jp power bits ne u).symm h Jp |>.trans h Jp
    (continuum.2.symm h Jp)
  have empty : Co_ad_family0_d ω z := ⟨fun x xz => (ze x xz).elim,fun x xz => (ze x xz).elim⟩
  have pos : Md_pos_d Jp ω z ω := fun A az _ n nw =>
    (hω.1.2 n nw).imp fun m nm => ⟨nm.2,nm.1.predecessor_mem,fun a aa => (ze a (az a aa)).elim⟩
  have nonempty : ∃ V, M.mem V ℱ := (split.ordinary z empty ω (fun _ => id) pos).imp fun V ⟨_,_,vm,_⟩ => vm
  obtain ⟨F,f,inFam,rep⟩ := md_fixed_schedule_l Jp h hω height size split.subsets nonempty
  have cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U := ⟨hω,height,cf,wc,bound,kb,cc,kc,u,uc,bits,ne,f,
    fun _ V iv j jk => rep V (inFam _ V iv) j jk⟩
  obtain ⟨S,s₀,H,a,Q,sched,code,seed,hist,run⟩ := md_recursion_with_splits_l Z cfg (by
    intro E ad Y yw pos
    obtain ⟨V,L,R,v,s,l,r⟩ := split.ordinary E ad Y yw pos
    obtain ⟨i,_,_,_,iv⟩ := rep V v z (kC.1.transitive ω wk z zw)
    exact ⟨i,V,L,R,iv,s,l,r⟩) (by
    intro C E bc ad Y pos
    obtain ⟨V,L,R,v,s,l,r⟩ := split.fat C E bc ad Y pos
    obtain ⟨i,_,_,_,iv⟩ := rep V v z (kC.1.transitive ω wk z zw)
    exact ⟨i,V,L,R,iv,s,l,r⟩) thin
  exact ⟨z,o,B,U,F,S,s₀,H,a,Q,cfg,inFam,sched,code,seed,hist,run⟩

end
end PseudocompactMAD
