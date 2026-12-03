import PseudocompactMAD.CoreBlocks
import PseudocompactMAD.Transfinite

/-! # 从递归图读出最终核心及其上邻域覆盖 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 从两个实际阶段之间的后继记录反读指定的成对任务。 -/
private theorem md_visit_pair_l (h : M.Models ZF) {ω κ c B z o F S s₀ H C X i : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (bc : Md_blocks_d I ω C) (xw : M.MemberSubset X ω) (ic : M.mem i c) :
    ∃ j k a v Q P, M.mem i j ∧ M.SuccessorOf k j ∧
      Md_at_d I H j a Q ∧ Md_at_d I H k v P ∧ Md_pair_receipt_d I ω C X P a v := by
  obtain ⟨p,cp⟩ := I.total C X
  obtain ⟨t,tp⟩ := I.total o p
  have task : Md_task_d I ω z o t := .inr ⟨p,C,X,tp,cp,(md_blocks_read_l I).mpr bc,xw⟩
  obtain ⟨j,k,s,v,ij,_,kj,_,js,kv,move⟩ := md_visit_cofinal_l I h hω cc sched run task ic
  obtain ⟨A,E,O,ℓ,T,G,D,R,K,Q,A',E',O',ℓ',T',G',D',R',K',P,s₁,s₂,_,_,_,eff⟩ := move
  rcases eff with ⟨Y,ty,_⟩ | ⟨q,C',X',tq,cq,rec⟩
  · exact (ne (I.injective ty tp).1).elim
  · have e := (I.injective tq tp).2
    obtain ⟨rfl,rfl⟩ := I.injective (e ▸ cq) cp
    exact ⟨j,k,⟨A,E,O,ℓ,T,G,D,R,K⟩,⟨A',E',O',ℓ',T',G',D',R',K'⟩,Q,P,ij,kj,⟨s,js,s₁⟩,⟨v,kv,s₂⟩,rec⟩

/-- 对最终核心几乎包含于 X 的情形，取启用后的修补回执。
回执若有修补成员，该成员就在最终核心中，且有无界的一片落在 X 外。 -/
theorem md_active_core_hits_l (Z : M.Models ZFC) {ω κ c B z o F S s₀ H C J A i Q : M.Domain}
    {a : Md_stage M} (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S) (hist : Md_stage_history_d I ω κ c B z F H c)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (au : Md_members_union_d I H A) (bc : Md_blocks_d I ω C)
    (ai : Md_at_d I H i a Q) (idx : Md_index_at_d I a.pool C J) (j : Md_cof_d ω J) :
    ∃ K, Md_core_union_d I H C K ∧ (∃ a, M.mem a K) ∧ Md_core_d I ω C J A K ∧ Md_core_hits_d I ω C J K := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  have u := md_union_read_l I (fun _ _ => md_members_view_l I) au
  have ic := md_at_index_l I hist ai
  have ok := (md_at_valid_l I hist ai).1
  have ca : M.mem C a.active := by
    obtain ⟨v,ρ,L,V,cv,code⟩ := idx
    exact (ok.live.table.domain C).mpr ⟨v,cv⟩
  obtain ⟨K,ku,core⟩ := md_limit_core_l I Z hω hist ai idx j au
  obtain ⟨P,cp⟩ := (ok.cores.domain C).mp ca
  have some : ∃ r, M.mem r K := (hist.nonempty i a Q ai C P cp).imp fun r rp =>
    (ku r).mpr ⟨i,P,(md_core_at_read_l I hist.sequence.2.1 ai).mpr cp,rp⟩
  refine ⟨K,ku,some,core,md_core_hits_l I Z hω bc j.1 core.2.1 core.2.2 ?_⟩
  intro X xw almost
  obtain ⟨l,k,b,v,R,V,il,kl,lb,kv,rec⟩ := md_visit_pair_l I h hω cc ne sched run bc xw ic
  have cb := (hist.grows il ai lb).1.active C ca
  have ledger := (md_at_valid_l I hist kv).2
  rcases rec with cv | ⟨no,_,_,_,_,_⟩ | ⟨_,J',Y,idx',y,out⟩
  · exact ((ledger C cv).1 ((hist.grows kl.predecessor_mem lb kv).1.active C cb)).elim
  · exact (no cb).elim
  · have e := md_index_history_agree_l I h.1 hist ai lb idx idx'
    subst J'
    rcases out with neg | ⟨L,m,r,cl,ml,inf,rm,rx⟩
    · have yw : M.MemberSubset Y ω := fun x xy => ((y x).mp xy).1
      obtain ⟨D,_,d⟩ := md_bound_ideal_l h hω
      have cov := (md_owner_cover_l I h hω (md_at_valid_l I hist lb).1.members).mp
        (Classical.byContradiction fun no => neg ((md_pos_covered_l I h hω yw d).mpr no))
      obtain ⟨U,E,ub,uf,ed,cover⟩ := cov
      obtain ⟨p,pw,ep⟩ := (d E).mp ed
      refine ⟨U,p,fun m mu => (u m).mpr ⟨l,b,R,lb,ub m mu⟩,uf,pw,?_⟩
      intro n nj B nb x xb xx
      have xy := (y x).mpr ⟨(bc.block n B nb).1 x xb,xx,n,nj,B,nb,xb⟩
      exact (cover x xy).imp_left (ep x)
    · have mk := (ku m).mpr ⟨k,L,(md_core_at_read_l I hist.sequence.2.1 kv).mpr cl,ml⟩
      obtain ⟨p,pw,tail⟩ := almost m mk
      obtain ⟨x,xr,px⟩ := inf.2 p pw
      exact (rx x xr (tail x (rm x xr) (md_nat_asymm_l Kp hω (inf.1 x xr) px))).elim

/-- 两条路都读出实际集合。已解决的块序列用其有限覆盖核心，活动的用最终核心之并。 -/
theorem md_history_core_l (Z : M.Models ZFC) {ω κ c B z o F S s₀ H C A : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S) (hist : Md_stage_history_d I ω κ c B z F H c)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (au : Md_members_union_d I H A) (bc : Md_blocks_d I ω C) :
    ∃ J K, M.MemberSubset K A ∧ (∃ a, M.mem a K) ∧ Md_cof_d ω J ∧
      (Md_resolved_d I ω C A J K ∨ (Md_core_union_d I H C K ∧ Md_core_hits_d I ω C J K)) := by
  let h := ZFC.models_zf_l Z
  have u := md_union_read_l I (fun _ _ => md_members_view_l I) au
  have active {i a Q} (ai : Md_at_d I H i a Q) (ca : M.mem C a.active) :
      ∃ J K, M.MemberSubset K A ∧ (∃ a, M.mem a K) ∧ Md_cof_d ω J ∧
        (Md_resolved_d I ω C A J K ∨ (Md_core_union_d I H C K ∧ Md_core_hits_d I ω C J K)) := by
    let tab := (md_at_valid_l I hist ai).1.live.table
    obtain ⟨v,cv⟩ := (tab.domain C).mp ca
    obtain ⟨J,ρ,L,V,d,p⟩ := tab.pool C v cv
    obtain ⟨K,ku,nonempty,core,hit⟩ := md_active_core_hits_l I Z hω cc ne sched hist run au bc ai
      ⟨v,ρ,L,V,cv,d⟩ p.indices
    exact ⟨J,K,core.1,nonempty,p.indices,.inr ⟨ku,hit⟩⟩
  obtain ⟨e,_,ew⟩ := hω.1.1
  obtain ⟨j,k,a,v,Q,P,_,_,ja,kv,rec⟩ := md_visit_pair_l I h hω cc ne sched run bc
    (X := ω) (fun _ => id) (cc.1.1.transitive ω cc.2 e ew)
  rcases rec with cq | ⟨_,cv,_,_,_,_⟩ | ⟨ca,_,_,_,_,_⟩
  · obtain ⟨_,J,K,j,ka,fin,nk,rows⟩ := (md_at_valid_l I hist kv).2 C cq
    have sub : M.MemberSubset K A := fun a ak => (u a).mpr ⟨k,v,P,kv,ka a ak⟩
    have done : Md_resolved_d I ω C A J K := ⟨j,sub,fin,nk,rows⟩
    exact ⟨J,K,sub,nk,j,.inl done⟩
  · exact active kv cv
  · exact active ja ca

end PseudocompactMAD
