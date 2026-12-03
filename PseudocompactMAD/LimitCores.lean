import PseudocompactMAD.LimitPools

/-! # 极限核心的并保留强有限交与拒绝见证 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_core_at_read_l {H i C L Q : M.Domain} {a : Md_stage M}
    (f : M.IsSetFunction I H) (ai : Md_at_d I H i a Q) :
    Md_core_at_d I H i C L ↔ M.PairMember I C L a.core := by
  have read K := md_col_read_l I f ai (md_cores_view_l I (X := K))
  exact ⟨fun ⟨K,hk,cl⟩ => (read K).mp hk ▸ cl,fun cl => ⟨a.core,(read a.core).mpr rfl,cl⟩⟩

private set_predicate Md_core_value_d / md_core_value_m[𝒞] (H C e i L) in M using I :=
  ⟪Md_core_at_d(H,i,C,L) ∨
    (¬ ∃ W, Md_core_at_d(H,i,C,W)) ∧ Formula.satisfies_extensionalEq_iff_eq(L,e)⟫

/-- 旧核心按同一指标域取并。未启用时的值为空集。 -/
theorem md_limit_core_l (Z : M.Models ZFC) {ω κ c B z F H α C J A i Q : M.Domain} {a : Md_stage M}
    (hω : M.IsOmega ω) (hist : Md_stage_history_d I ω κ c B z F H α)
    (ai : Md_at_d I H i a Q) (idx : Md_index_at_d I a.pool C J) (j : Md_cof_d ω J)
    (au : Md_members_union_d I H A) : ∃ U, Md_core_union_d I H C U ∧ Md_core_d I ω C J A U := by
  classical
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let af := (md_at_valid_l I hist ai).1
  have ca : M.mem C a.active := by
    obtain ⟨v,ρ,L,V,cv,code⟩ := idx
    exact (af.live.table.domain C).mpr ⟨v,cv⟩
  obtain ⟨e,empty⟩ := KP.exists_empty Kp
  let φ : BinarySchema 3 := {code := closedₛ md_core_value_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => H,fun _ => H⟩ : Env M 1).push C |>.push e
  have sat i L : φ.denote η i L ↔ Md_core_value_d I H C e i L := readₛ md_core_value_sat_l I h.1 ..
  obtain ⟨G,gf,gd,gg⟩ := md_schema_graph_l I Z φ η α (by
    intro i _
    by_cases hit : ∃ L, Md_core_at_d I H i C L
    · exact hit.imp fun L l => (sat i L).mpr (.inl l)
    · exact ⟨e,(sat i e).mpr (.inr ⟨hit,rfl⟩)⟩)
    (fun i ii L W l w => by
      obtain ⟨b,P,ib,ok,_⟩ := hist.ready i ii
      have read U := md_core_at_read_l I hist.sequence.2.1 ib (C := C) (L := U)
      rcases (sat i L).mp l with il | ⟨il,le⟩ <;> rcases (sat i W).mp w with iw | ⟨iw,we⟩
      · exact ok.cores.graph.2 C L W ((read L).mp il) ((read W).mp iw)
      · exact (iw ⟨L,il⟩).elim
      · exact (il ⟨W,iw⟩).elim
      · exact le.trans we.symm)
  have row {i U} (iu : M.PairMember I i U G) := (sat i U).mp ((gg i U).mp iu).2
  have val {k U} (p : Md_core_at_d I H k C U) : M.PairMember I k U G := by
    obtain ⟨L,kl,cu⟩ := p
    obtain ⟨b,Q,kb,eq⟩ := (md_cores_view_l I).mp kl
    exact (gg k U).mpr ⟨md_at_index_l I hist kb,(sat k U).mpr (.inl ⟨L,kl,cu⟩)⟩
  obtain ⟨P,p⟩ := ZF.exists_range_of_setFunction h I gf gd
  obtain ⟨U,u⟩ := KP.exists_union Kp P
  have read x : M.mem x U ↔ ∃ i L, M.PairMember I i L G ∧ M.mem x L :=
    (u x).trans ⟨fun ⟨L,lp,xl⟩ => ((p L).mp lp).imp fun i il => ⟨L,il,xl⟩,
      fun ⟨i,L,il,xl⟩ => ⟨L,(p L).mpr ⟨i,il⟩,xl⟩⟩
  have cu : Md_core_union_d I H C U := fun x => (read x).trans
    ⟨fun ⟨i,L,il,xl⟩ => (row il).elim (fun v => ⟨i,L,v,xl⟩) (fun w => (empty x (w.2 ▸ xl)).elim),
     fun ⟨i,L,il,xl⟩ => ⟨i,L,val il,xl⟩⟩
  have core {k L R} {b : Md_stage M} (kb : Md_at_d I H k b R) (cl : M.PairMember I C L b.core) :
      Md_core_d I ω C J b.A L := by
    obtain ⟨J',ij,f⟩ := (md_at_valid_l I hist kb).1.cores.core C L cl
    exact (md_index_history_agree_l I h.1 hist kb ai ij idx) ▸ f
  have inc {k l U V} (kl : M.mem k l) (ku : M.PairMember I k U G) (lv : M.PairMember I l V G) :
      M.MemberSubset U V := by
    intro x xu
    rcases row ku with u' | ⟨_,eq⟩
    · obtain ⟨a,Q,ka,ar,_⟩ := hist.ready k ((gd k).mpr ⟨U,ku⟩)
      obtain ⟨b,R,lb,br,_⟩ := hist.ready l ((gd l).mpr ⟨V,lv⟩)
      have cu := (md_core_at_read_l I hist.sequence.2.1 ka).mp u'
      have cd := (ar.cores.domain C).mpr ⟨U,cu⟩
      have grow := (hist.grows kl ka lb).1
      obtain ⟨W,cw⟩ := (br.cores.domain C).mp (grow.active C cd)
      have cv := (row lv).resolve_right (fun no => no.1 ⟨W,(md_core_at_read_l I hist.sequence.2.1 lb).mpr cw⟩)
      exact grow.cores C U V cu ((md_core_at_read_l I hist.sequence.2.1 lb).mp cv) x xu
    · exact (empty x (eq ▸ xu)).elim
  refine ⟨U,cu,?_,?_,?_⟩
  · intro x xu
    obtain ⟨k,L,kl,xl⟩ := (cu x).mp xu
    obtain ⟨F,kf,cl⟩ := kl
    obtain ⟨b,R,kb,rfl⟩ := (md_cores_view_l I).mp kf
    exact (au x).mpr ⟨k,b.A,(md_members_view_l I).mpr ⟨b,R,kb,rfl⟩, (core kb cl).1 x xl⟩
  · exact md_core_chain_sfip_l I Z hω j hist.sequence.1
      (fun x xu => ((read x).mp xu).imp fun i ⟨L,il,xl⟩ => ⟨(gd i).mpr ⟨L,il⟩,L,il,xl⟩)
      (fun i k L V ik _ il kv => inc ik il kv) gf (fun i ii L il => by
        obtain ⟨b,R,ib,ok,_⟩ := hist.ready i ii
        rcases row il with v | ⟨_,rfl⟩
        · exact (core ib ((md_core_at_read_l I hist.sequence.2.1 ib).mp v)).2.1
        · exact fun D de _ b bw => (j.2 b bw).imp fun n h => ⟨h.1,h.2,fun d dd => (empty d (de d dd)).elim⟩)
  · intro x xa xn
    obtain ⟨k,b,R,kb,xb⟩ := (md_union_read_l I (fun i A => md_members_view_l I) au x).mp xa
    obtain ⟨l,v,S,lv,av,bv⟩ := md_history_upper_l I h.1 hist ai kb
    obtain ⟨L,cl⟩ := ((md_at_valid_l I hist lv).1.cores.domain C).mp (av.active C ca)
    have sub : M.MemberSubset L U := fun x xl => (cu x).mpr ⟨l,L,(md_core_at_read_l I hist.sequence.2.1 lv).mpr cl,xl⟩
    exact md_reject_mono_l I sub ((core lv cl).2.2 x (bv.members x xb) (fun xl => xn (sub x xl)))

private set_predicate Md_limit_core_row_d / md_limit_core_row_m[𝒞] (ω H A R C L) in M using I :=
  ⟪∃ J, Md_index_at_d(R,C,J) ∧ Md_core_d(ω,C,J,A,L) ∧ Md_core_union_d(H,C,L)⟫

theorem md_limit_core_table_l (Z : M.Models ZFC) {ω κ c B z F H α T S E D A R : M.Domain}
    (hω : M.IsOmega ω) (hist : Md_stage_history_d I ω κ c B z F H α)
    (au : Md_members_union_d I H A) (r : Md_table_d I ω κ c B z T S E D R)
    (origin : ∀ C J, Md_index_at_d I R C J → ∃ i V, Md_pools_at_d I H i V ∧ Md_index_at_d I V C J) :
    ∃ K, Md_core_table_d I ω A D R K ∧ ∀ C L, M.PairMember I C L K → Md_core_union_d I H C L := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 4 := {code := closedₛ md_limit_core_row_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push H |>.push A |>.push R
  have sat C L : φ.denote η C L ↔ Md_limit_core_row_d I ω H A R C L := readₛ md_limit_core_row_sat_l I h.1 ..
  obtain ⟨_,K,f,ff⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro C cd
    obtain ⟨a,ca⟩ := (r.domain C).mp cd
    obtain ⟨J,ρ,L,V,code,p⟩ := r.pool C a ca
    have idx : Md_index_at_d I R C J := ⟨a,ρ,L,V,ca,code⟩
    obtain ⟨i,W,iw,jw⟩ := origin C J idx
    obtain ⟨b,Q,ib,rfl⟩ := (md_pools_view_l I).mp iw
    obtain ⟨U,u,c⟩ := md_limit_core_l I Z hω hist ib jw p.indices au
    exact ⟨U,(sat C U).mpr ⟨J,idx,c,u⟩⟩)
  have row C L (cl : M.PairMember I C L K) := (sat C L).mp (ff C L cl)
  exact ⟨K,⟨f.1,f.2.1,fun C L cl => (row C L cl).imp fun J h => ⟨h.1,h.2.1⟩⟩,
    fun C L cl => (row C L cl).elim fun _ a => a.2.2⟩

end PseudocompactMAD
