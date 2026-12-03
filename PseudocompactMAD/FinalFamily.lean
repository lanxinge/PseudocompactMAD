import PseudocompactMAD.Vietoris

/-! # 递归并族的极大性和连续统基数 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_mad_d / md_mad_m[𝒞] (ω A) in M using I :=
  ⟪Co_ad_family0_d(ω,A) ∧ ¬ Finite_d(ω,A) ∧
    ∀ E, Co_ad_family0_d(ω,E) → A ⊆ E → E ⊆ A⟫

/-- 极大性任务的实际后继回执在并族中仍然有效。 -/
theorem md_history_maximal_l (h : M.Models ZF) {ω κ c B z o F S s₀ H A X : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (au : Md_members_union_d I H A) (x : Md_cof_d ω X) :
    ∃ a, M.mem a A ∧ Md_meet_cof_d ω X a := by
  obtain ⟨q,qx⟩ := I.total z X
  obtain ⟨e,_,ew⟩ := hω.1.1
  obtain ⟨j,k,p,t,_,_,_,_,jp,kt,move⟩ := md_visit_cofinal_l I h hω cc sched run
    (.inl ⟨X,qx,x⟩) (cc.1.1.transitive ω cc.2 e ew)
  obtain ⟨C,E,O,ℓ,T,G,D,R,K,Q,C',E',O',ℓ',T',G',D',R',K',Q',_,vt,_,_,_,effect⟩ := move
  rcases effect with ⟨Y,qy,_,b,bc,meet⟩ | ⟨d,_,_,qd,_⟩
  · have e := (I.injective qy qx).2
    let v : Md_stage M := ⟨C',E',O',ℓ',T',G',D',R',K'⟩
    have kv : Md_at_d I H k v Q' := ⟨t,kt,vt⟩
    exact ⟨b,(au b).mpr ⟨k,C',(md_members_view_l I).mpr ⟨v,Q',kv,rfl⟩,bc⟩,e ▸ meet⟩
  · exact (ne (I.injective qx qd).1).elim

private set_predicate Md_added_at_d / md_added_at_m[𝒞] (H i x) in M using I :=
  ⟪∃ j U V, Formula.satisfies_isSuccessor_iff(j,i) ∧ Md_members_at_d(H,i,U) ∧
    Md_members_at_d(H,j,V) ∧ x ∈ V ∧ x ∉ U⟫

/-- 每次后继的新增成员可以在模型内同时选出，首次出现阶段给出单射。 -/
theorem md_history_injection_l (Z : M.Models ZFC) {ω κ c B z o F S s₀ H A : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (au : Md_members_union_d I H A) : M.CardinalLessOrEqual I c A := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let o := cc.1.1
  have hist := md_read_recursion_l I h.1 run
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω) (md_infinite_card_l I h cc)
  let φ : BinarySchema 1 := {code := closedₛ md_added_at_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => H,fun _ => H⟩
  have sat i x : φ.denote η i x ↔ Md_added_at_d I H i x := readₛ md_added_at_sat_l I ..
  obtain ⟨f,fn,read⟩ := ZFC.uniformize_formula_l I Z φ η (X := c) (Y := A) (by
    intro i ic
    obtain ⟨j,ij⟩ := KP.exists_successor Kp i
    obtain ⟨k,kc,ik⟩ := lim.2.2 i ic
    have jc := ordinal_down_l Kp (KP.successor_isOrdinal Kp (o.mem ic) ij) o (b := k)
      (fun x xj => ((ij x).mp xj).elim ((o.mem kc).transitive i ik x)
        (fun e => (h.1.eq_of_same_members x i e).symm ▸ ik)) kc
    obtain ⟨t,jt⟩ := (run.1.2.2 j).mp jc
    obtain ⟨W,w,step⟩ := run.2 j jc t jt
    obtain ⟨p,q,ip,_,move⟩ := (md_transition_domain_l I h.1 (run.1.restriction jc w) step).2.1 i ij
    obtain ⟨U,E,O,ℓ,T,G,D,R,K,Q,V,E',O',ℓ',T',G',D',R',K',P,r,r',_,_,⟨a,av,nu⟩,_⟩ := move
    let u : Md_stage M := ⟨U,E,O,ℓ,T,G,D,R,K⟩
    let v : Md_stage M := ⟨V,E',O',ℓ',T',G',D',R',K'⟩
    have iu := (md_members_view_l I).mpr ⟨u,Q,⟨p,((w.2 i p).mp ip).2,r⟩,rfl⟩
    have jv := (md_members_view_l I).mpr ⟨v,P,⟨t,jt,r'⟩,rfl⟩
    exact ⟨a,(au a).mpr ⟨j,V,jv,av⟩,(sat i a).mpr ⟨j,U,V,ij,iu,jv,av,nu⟩⟩)
  have apart {i j x} (ic : M.mem i c) (ij : M.mem i j)
      (a : Md_added_at_d I H i x) (b : Md_added_at_d I H j x) : False := by
    obtain ⟨k,U,V,ik,_,kv,xv,_⟩ := a
    obtain ⟨l,W,Y,_,jw,_,_,xw⟩ := b
    obtain ⟨v,P,vk,rfl⟩ := (md_members_view_l I).mp kv
    obtain ⟨w,Q,wj,rfl⟩ := (md_members_view_l I).mp jw
    have no (jk : M.mem j k) : False := ((ik j).mp jk).elim
      (fun ji => o.wellOrder.linear.irrefl i ic ((o.mem ic).transitive j ji i ij))
      (fun eq => o.wellOrder.linear.irrefl i ic ((h.1.eq_of_same_members j i eq) ▸ ij))
    exact xw ((md_at_grow_le_l I h.1 hist no vk wj).1.members x xv)
  refine ⟨f,fn,fun i j x ix jx => ?_⟩
  have ic := fn.input_mem_of_pairMember ix
  have jc := fn.input_mem_of_pairMember jx
  have a := (sat i x).mp (read i x ix)
  have b := (sat j x).mp (read j x jx)
  rcases o.wellOrder.linear.compare i ic j jc with eq | ij | ji
  · exact h.1.eq_of_same_members i j eq
  · exact (apart ic ij a b).elim
  · exact (apart jc ji b a).elim

theorem md_history_mad_card_l (Z : M.Models ZFC) {ω κ c B z o F S s₀ H A P : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ne : z ≠ o)
    (sched : Md_task_schedule_d I ω c z o S)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (au : Md_members_union_d I H A) (ad : Co_ad_family0_d ω A)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I c P) :
    Md_mad_d I ω A ∧ M.IsCardinalOf I c A := by
  let h := ZFC.models_zf_l Z
  have ca := md_history_injection_l I Z hω cc run au
  have ac := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun a aa => (power a).mpr (ad.1 a aa).1))
    ((card.2.symm h I).imp fun _ f => f.1)
  have wa := md_le_trans_l I h
    (ZF.exists_inclusionInjection h I (cc.1.1.transitive ω cc.2)) ca
  refine ⟨⟨ad,fun ⟨n,nw,an⟩ => ZF.omega_not_le_finite_l I h hω n nw (md_le_trans_l I h wa an),?_⟩,
    cc.1,ZF.equinumerous_of_cardinalLessOrEqual h I ca ac⟩
  intro E e ae X xe
  apply Classical.byContradiction
  intro xa
  have inf := e.1 X xe
  obtain ⟨a,aa,meet⟩ := md_history_maximal_l I h hω cc ne sched run au inf
  obtain ⟨b,bw,cut⟩ := e.2 X xe a (ae a aa) (fun eq => xa (eq.symm ▸ aa))
  obtain ⟨x,xx,xa,bx⟩ := meet b bw
  exact md_nat_asymm_l (ZF.modelsKP h) hω (inf.1 x xx) bx (cut x xx xa)

end PseudocompactMAD
