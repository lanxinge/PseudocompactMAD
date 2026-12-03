import PseudocompactMAD.TimelineCode
import YesMetaZFC.SetTheory.Card.Cofinality.Schedule
import YesMetaZFC.SetTheory.Card.PowerFunction

/-! # 实际任务集与连续统长度的共尾重复表 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_task_d / md_task_m[𝒞] (ω z o t) in M using I :=
  ⟪(∃ X, OrderedPairConvention.Interpretation.satisfies_code_iff(t,z,X) ∧ Md_cof_d(ω,X)) ∨
    ∃ p C X, OrderedPairConvention.Interpretation.satisfies_code_iff(t,o,p) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(p,C,X) ∧ Md_blocks_spec_d(ω,C) ∧ X ⊆ ω⟫

structure Md_task_schedule_d (ω c z o S : M.Domain) : Prop where
  graph : M.IsSetFunction I S
  domain : M.IsDomainOf I c S
  typed : ∀ i t, M.PairMember I i t S → Md_task_d I ω z o t
  cofinal : ∀ t, Md_task_d I ω z o t → ∀ i, M.mem i c → ∃ j, M.mem j c ∧ M.mem i j ∧ M.PairMember I j t S

theorem md_task_schedule_l (h : M.Models ZF) {ω c B z o U : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c)
    (digits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (ne : z ≠ o)
    (u : M.IsFunctionSpace I U ω B) (uc : M.Equinumerous I U c) :
    ∃ S, Md_task_schedule_d I ω c z o S := by
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  have pc : M.CardinalLessOrEqual I P c :=
    ((ZF.equinumerous_powerSet_functionSpace h I p digits ne u).trans h I uc).imp fun _ f => f.1
  obtain ⟨A,a⟩ := ZF.exists_functionSpace h I ω P
  let φ : UnarySchema 1 := {code := closedₛ md_blocks_spec_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat C : φ.denote η C ↔ Md_blocks_spec_d I ω C := readₛ md_blocks_spec_sat_l I h.1 ..
  obtain ⟨C,c'⟩ := ZF.separation_exists_d h φ η A
  have blocks r : M.mem r C ↔ Md_blocks_spec_d I ω r := by
    refine (c' r).trans ⟨fun k => (sat r).mp k.2,fun k => ⟨(a r).mpr ?_,(sat r).mpr k⟩⟩
    have b := (md_blocks_read_l I).mp k
    exact ⟨b.graph,b.domain,fun n nw => ((b.domain n).mp nw).imp fun V nv => ⟨(p V).mpr (b.block n V nv).1,nv⟩⟩
  obtain ⟨_,ii⟩ := ZF.exists_identityBijection h I ω
  have wa : M.CardinalLessOrEqual I A P := ZF.power_function_bound_l I h hω
    ⟨ZF.omega_cardinal_l I h hω,_,ii.1⟩ ⟨_,ii.1⟩ p a
  have cc' := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xc => ((c' x).mp xc).1))
    (md_le_trans_l I h wa pc)
  let ψ : UnarySchema 1 := {code := closedₛ md_cof_m (.bound 1) .newest}
  have read X : ψ.denote η X ↔ Md_cof_d ω X := readₛ md_cof_sat_l ..
  obtain ⟨N,n⟩ := ZF.separation_exists_d h ψ η P
  have nat X : M.mem X N ↔ Md_cof_d ω X :=
    (n X).trans ⟨fun h => (read X).mp h.2,fun hx => ⟨(p X).mpr hx.1,(read X).mpr hx⟩⟩
  obtain ⟨D,d⟩ := ZF.exists_cartesianProduct h I C P
  obtain ⟨M₀,m₀⟩ := ZF.exists_cartesianRow h I z N
  obtain ⟨M₁,m₁⟩ := ZF.exists_cartesianRow h I o D
  obtain ⟨T,t⟩ := KP.exists_unionOfTwo K M₀ M₁
  have tasks k : M.mem k T ↔ Md_task_d I ω z o k := by
    refine (t k).trans ⟨?_,?_⟩
    · rintro (km | km)
      · obtain ⟨X,xn,kx⟩ := (m₀ k).mp km
        exact .inl ⟨X,kx,(nat X).mp xn⟩
      · obtain ⟨q,qd,kq⟩ := (m₁ k).mp km
        obtain ⟨C,cc,X,xp,cx⟩ := (d q).mp qd
        exact .inr ⟨q,C,X,kq,cx,(blocks C).mp cc,(p X).mp xp⟩
    · rintro (⟨X,kx,inf⟩ | ⟨q,C,X,kq,cx,bc,xw⟩)
      · exact .inl ((m₀ k).mpr ⟨X,(nat X).mpr inf,kx⟩)
      · exact .inr ((m₁ k).mpr ⟨q,(d q).mpr ⟨C,(blocks C).mpr bc,X,(p X).mpr xw,cx⟩,kq⟩)
  have inf := md_infinite_card_l I h cc
  have nC := md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun X xn => ((n X).mp xn).1)) pc
  obtain ⟨j,ji⟩ := ZF.infinite_union_two_l I h hω inf
    (md_le_trans_l I h ((ZF.equinumerous_cartesianRow h I m₀).symm h I |>.imp fun _ f => f.1) nC)
    (md_le_trans_l I h ((ZF.equinumerous_cartesianRow h I m₁).symm h I |>.imp fun _ f => f.1)
      (ZF.infinite_product_l I h hω inf cc' pc d)) t
  have ww : Md_cof_d ω ω := ⟨fun _ => id,fun b bw =>
    (hω.1.2 b bw).imp fun s h => ⟨h.2,h.1.predecessor_mem⟩⟩
  obtain ⟨r,rz⟩ := I.total z ω
  obtain ⟨G,g,back⟩ := ZF.injection_retract_l I h ji (fun _ => id) ((tasks r).mpr (.inl ⟨ω,rz,ww⟩))
  obtain ⟨L,l,rep⟩ := ZF.ord_repeat_l I h hω inf
  obtain ⟨S,s,ss⟩ := ZF.exists_compositionFunction h I l g
  refine ⟨S,s.1,s.2.1,fun i k ik => (tasks k).mp (s.output_mem_of_pairMember ik),fun k ht i ic => ?_⟩
  obtain ⟨m,mc,km⟩ := ji.1.2.2 k ((tasks k).mpr ht)
  obtain ⟨j,jc,ij,jm⟩ := rep m i mc ic
  exact ⟨j,jc,ij,(ss j k).mpr ⟨jc,m,jm,back k m km⟩⟩

end PseudocompactMAD
