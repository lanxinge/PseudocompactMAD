import PseudocompactMAD.RecursionSpec
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 从初始阶段启动连续统长度的对象模型递归 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_ready_code_l {ω κ c B z F s Q : M.Domain} {a : Md_stage M}
    (code : Md_stage_decode_d I s a Q) (ok : Md_completed_d I ω κ c B z F a)
    (ledger : Md_ledger_d I ω Q a) (full : Md_core_nonempty_d I a.core) : Md_ready_d I ω κ c B z F s :=
  ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,Q,code,(md_completed_read_l I).mpr ok,ledger,full⟩

private theorem md_growth_code_l {s t Q P : M.Domain} {a b : Md_stage M}
    (r : Md_stage_decode_d I s a Q) (r' : Md_stage_decode_d I t b P)
    (g : Md_stage_grow_d I a b) (mn : M.MemberSubset Q P) : Md_record_grow_d I s t :=
  ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,Q,
    b.A,b.E,b.O,b.label,b.T,b.split,b.active,b.pool,b.core,P,r,r',(md_grow_read_l I).mpr g,mn⟩

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

private theorem md_apply_task_l {ω κ χ c b B z o F U Q p : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C)
    (ok : Md_completed_d Jp ω κ c B z F a) (ledger : Md_ledger_d Jp ω Q a)
    (full : Md_core_nonempty_d Jp a.core) (task : Md_task_d Jp ω z o p) :
    ∃ v Q', Md_completed_d Jp ω κ c B z F v ∧ Md_ledger_d Jp ω Q' v ∧ Md_stage_grow_d Jp a v ∧
      M.MemberSubset Q Q' ∧ Md_cost_d Jp ω κ a.active a.T a.pool v.T v.pool ∧ Md_finite_add_d Jp ω a.A v.A ∧
      (∃ r, M.mem r v.A ∧ ¬ M.mem r a.A) ∧ Md_task_effect_d Jp ω z o p a.active a.pool a.E v.A v.active v.core Q' ∧ Md_core_nonempty_d Jp v.core := by
  rcases task with ⟨X,px,x⟩ | ⟨t,C,X,pt,cx,bc,_⟩
  · obtain ⟨v,done,g,l,fin,cost,added,meet,keep⟩ := md_successor_max_l Jp Z cfg ok ledger ord x
    exact ⟨v,Q,done,l,g,fun _ => id,cost,fin,added,.inl ⟨X,px,x,meet⟩,keep full⟩
  · have cC := (md_blocks_read_l Jp).mp bc
    obtain ⟨v,w,Q',before,rec,done,g,step,l,sub,fin,cost,added,keep⟩ :=
      md_successor_pair_l Z cfg ok ledger cC ord fat (thin C cC) (X := X)
    exact ⟨w,Q',done,l,g,sub,cost,fin,added,.inr
      ⟨t,C,X,pt,cx,md_receipt_grow_l Jp step before.cores.domain done.cores.domain rec⟩,keep full⟩

/-- 一个真实的内部初段可以按零、后继或极限规则继续。 -/
theorem md_transition_extend_l {ω κ χ c b B z o F U S a₀ H α : M.Domain}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U)
    (sched : Md_task_schedule_d Jp ω c z o S) (base : Md_ready_d Jp ω κ c B z F a₀)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C) (ac : M.mem α c)
    (hist : Md_stage_history_d Jp ω κ c B z F H α) :
    ∃ s, Md_transition_d Jp ω κ c B z o F S a₀ H s := by
  let h := ZFC.models_zf_l Z
  let oα := hist.sequence.1
  have code {i s} (is : M.PairMember Jp i s H) :
      ∃ a Q, Md_at_d Jp H i a Q ∧ Md_stage_decode_d Jp s a Q ∧ Md_completed_d Jp ω κ c B z F a := by
    obtain ⟨a,Q,ia,ok,_⟩ := hist.ready i ((hist.sequence.2.2 i).mpr ⟨s,is⟩)
    obtain ⟨t,it,tc⟩ := ia
    exact ⟨a,Q,⟨t,it,tc⟩,hist.sequence.2.1.2 i t s it is ▸ tc,ok⟩
  rcases oα.classify h.1 with zero | ⟨i,oi,si⟩ | lim
  · exact ⟨a₀,base,fun i s is => (zero i ((hist.sequence.2.2 i).mpr ⟨s,is⟩)).elim,α,hist.sequence,
      fun _ => rfl,fun j sj => (zero j sj.predecessor_mem).elim,fun l => (l.2.1.elim zero).elim⟩
  · obtain ⟨a,Q,ai,ok,ledger⟩ := hist.ready i si.predecessor_mem
    obtain ⟨r,ir,ra⟩ := ai
    have iC := cfg.continuum.1.1.transitive α ac i si.predecessor_mem
    obtain ⟨p,ip⟩ := (sched.domain i).mp iC
    obtain ⟨v,P,done,l,g,mn,cost,fin,add,effect,full⟩ := md_apply_task_l Z cfg ord fat thin ok ledger
      (hist.nonempty i a Q ⟨r,ir,ra⟩) (sched.typed i p ip)
    obtain ⟨s,sv⟩ := md_pack_stage_l Jp v P
    have move : Md_jump_d Jp ω κ z o p r s :=
      ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,Q,v.A,v.E,v.O,v.label,v.T,v.split,v.active,v.pool,v.core,P,
        ra,sv,cost,fin,add,effect⟩
    refine ⟨s,md_ready_code_l Jp sv done l full,?_,α,hist.sequence,
      fun e => (e i si.predecessor_mem).elim,?_,fun lim => (md_succ_not_limit_l h.1 si lim).elim⟩
    · intro j t jt
      obtain ⟨u,R,ju,tu,uok⟩ := code jt
      have jα := (hist.sequence.2.2 j).mpr ⟨t,jt⟩
      have le : ¬ M.mem i j := by
        intro ij
        rcases (si j).mp jα with ji | e
        · exact oα.wellOrder.linear.irrefl i si.predecessor_mem ((oα.mem si.predecessor_mem).transitive j ji i ij)
        · exact oα.wellOrder.linear.irrefl i si.predecessor_mem ((h.1.eq_of_same_members j i e) ▸ ij)
      obtain ⟨ug,sub⟩ := md_at_grow_le_l Jp h.1 hist le ju ⟨r,ir,ra⟩
      exact md_growth_code_l Jp tu sv (md_stage_grow_trans_l Jp uok.cores.domain ok.cores.domain ug g)
        (fun x xr => mn x (sub x xr))
    · intro j sj
      have e := sj.predecessor_eq h.1 (oα.mem sj.predecessor_mem) si
      subst j
      exact ⟨r,p,ir,ip,move⟩
  · obtain ⟨v,P,done,l,cont,grow⟩ := md_limit_stage_l Jp Z cfg.omega cfg.continuum cfg.height_lt ac lim hist
    obtain ⟨s,sv⟩ := md_pack_stage_l Jp v P
    have full : Md_core_nonempty_d Jp v.core := by
      intro C L cl
      have cd := (done.cores.domain C).mpr ⟨L,cl⟩
      obtain ⟨_,_,_,_,_,_,du,_,_,_⟩ := cont
      obtain ⟨i,D,id,ci⟩ := (du C).mp cd
      obtain ⟨a,Q,ia,rfl⟩ := (md_active_view_l Jp).mp id
      obtain ⟨P,cp⟩ := ((md_at_valid_l Jp hist ia).1.cores.domain C).mp ci
      exact (hist.nonempty i a Q ia C P cp).imp fun r rp => (grow i a Q ia).1.cores C P L cp cl r rp
    refine ⟨s,md_ready_code_l Jp sv done l full,?_,α,hist.sequence,
      fun e => (lim.2.1.elim e).elim,fun i si => (md_succ_not_limit_l h.1 si lim).elim,?_⟩
    · intro j t jt
      obtain ⟨u,R,ju,tu,_⟩ := code jt
      exact md_growth_code_l Jp tu sv (grow j u R ju).1 (grow j u R ju).2
    · intro _
      exact ⟨v.A,v.E,v.O,v.label,v.T,v.split,v.active,v.pool,v.core,P,sv,cont⟩

/-- 在对象模型中构造任务表，并把给定的实际初始阶段递推到整个 c。 -/
theorem md_recursion_from_l {ω κ χ c b B z o F U Q : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d Jp ω κ χ c b B z o F U)
    (ord : Md_ord_hit_d Jp ω F) (fat : Md_fat_hit_d Jp ω F)
    (thin : ∀ C, Md_blocks_d Jp ω C → Md_directional_d Jp ω κ C)
    (initial : Md_completed_d Jp ω κ c B z F a) (ledger : Md_ledger_d Jp ω Q a)
    (full : Md_core_nonempty_d Jp a.core) :
    ∃ S a₀ H, Md_task_schedule_d Jp ω c z o S ∧ Md_stage_decode_d Jp a₀ a Q ∧
      Md_stage_history_d Jp ω κ c B z F H c ∧ M.IsRecursiveSequence Jp (Md_transition_d Jp ω κ c B z o F S a₀) H c := by
  let h := ZFC.models_zf_l Z
  obtain ⟨S,sched⟩ := md_task_schedule_l Jp h cfg.omega cfg.continuum cfg.alphabet cfg.distinct cfg.reals cfg.cardinal
  obtain ⟨a₀,record⟩ := md_pack_stage_l Jp a Q
  have ready := md_ready_code_l Jp record initial ledger full
  let φ : BinarySchema 9 := {
    code := closedₛ md_transition_m kpair_convention_l (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push c |>.push B |>.push z |>.push o
    |>.push F |>.push S |>.push a₀
  have sat G s : φ.denote η G s ↔ Md_transition_d Jp ω κ c B z o F S a₀ G s :=
    readₛ md_transition_sat_l Jp h.1 ..
  have unpack {G i} (r : M.IsRecursiveSequence Jp (φ.denote η) G i) :
      M.IsRecursiveSequence Jp (Md_transition_d Jp ω κ c B z o F S a₀) G i :=
    ⟨r.1,fun j ji s js => (r.2 j ji s js).imp fun R h => ⟨h.1,(sat R s).mp h.2⟩⟩
  obtain ⟨H,run⟩ := ZFC.transfinite_dependent_choice_l Jp Z cfg.omega cfg.continuum.1.1 φ η (by
    intro i G ic r
    obtain ⟨s,step⟩ := md_transition_extend_l Z cfg sched ready ord fat thin ic (md_read_recursion_l Jp h.1 (unpack r))
    exact ⟨s,(sat G s).mpr step⟩)
  exact ⟨S,a₀,H,sched,record,md_read_recursion_l Jp h.1 (unpack run),unpack run⟩

end

/-- 任务表中的共尾重复落实为递归图里的实际后继访问。 -/
theorem md_visit_cofinal_l (h : M.Models ZF) {ω κ c B z o F S s₀ H p i : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c)
    (sched : Md_task_schedule_d I ω c z o S)
    (run : M.IsRecursiveSequence I (Md_transition_d I ω κ c B z o F S s₀) H c)
    (task : Md_task_d I ω z o p) (ic : M.mem i c) :
    ∃ j k s t, M.mem i j ∧ M.mem k c ∧ M.SuccessorOf k j ∧ M.PairMember I j p S ∧
      M.PairMember I j s H ∧ M.PairMember I k t H ∧ Md_jump_d I ω κ z o p s t := by
  let K := ZF.modelsKP h
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω) (md_infinite_card_l I h cc)
  obtain ⟨j,jc,ij,jp⟩ := sched.cofinal p task i ic
  obtain ⟨k,kj⟩ := KP.exists_successor K j
  obtain ⟨l,lc,jl⟩ := lim.2.2 j jc
  have kc := ordinal_down_l K (KP.successor_isOrdinal K (lim.1.mem jc) kj) lim.1 (b := l)
    (fun x xk => ((kj x).mp xk).elim ((lim.1.mem lc).transitive j jl x)
      (fun e => (h.1.eq_of_same_members x j e).symm ▸ jl)) lc
  obtain ⟨t,kt⟩ := (run.1.2.2 k).mp kc
  obtain ⟨R,r,step⟩ := run.2 k kc t kt
  obtain ⟨s,q,js,jq,move⟩ := (md_transition_domain_l I h.1 (run.1.restriction kc r) step).2.1 j kj
  exact ⟨j,k,s,t,ij,kc,kj,jp,((r.2 j s).mp js).2,kt,(sched.graph.2 j q p jq jp) ▸ move⟩

end PseudocompactMAD
