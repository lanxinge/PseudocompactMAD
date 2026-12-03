import PseudocompactMAD.CoveredStep

/-! # 有限覆盖时逐个处理剩余选择集 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_finite_add_d / md_finite_add_m[𝒞] (ω A B) in M using I :=
  ⟪∃ D, Finite_d(ω,D) ∧ ∀ x, x ∈ D ↔ x ∈ B ∧ x ∉ A⟫

theorem md_finite_add_refl_l (h : M.Models ZF) {ω A : M.Domain} (hω : M.IsOmega ω) :
    Md_finite_add_d I ω A A := by
  obtain ⟨D,e⟩ := KP.exists_empty (ZF.modelsKP h)
  exact ⟨D,ZF.finite_empty_l I h hω e,fun x => iff_of_false (e x) (fun a => a.2 a.1)⟩

theorem md_finite_add_insert_l (h : M.Models ZF) {ω A B e L : M.Domain}
    (hω : M.IsOmega ω) (f : Md_finite_add_d I ω A B) (ins : Md_insert_d B e L) : Md_finite_add_d I ω A L := by
  classical
  obtain ⟨D,df,d⟩ := f
  by_cases ea : M.mem e A
  · exact ⟨D,df,fun x => (d x).trans ⟨fun a => ⟨(ins x).mpr (.inl a.1),a.2⟩,fun a =>
      ⟨((ins x).mp a.1).resolve_right (fun e => a.2 (e.symm ▸ ea)),a.2⟩⟩⟩
  · obtain ⟨P,p⟩ := KP.exists_insert (ZF.modelsKP h) D e
    exact ⟨P,ZF.finite_insert_l I h hω df p,fun x => (p x).trans ⟨fun a => a.elim
      (fun xd => ⟨(ins x).mpr (.inl ((d x).mp xd).1),((d x).mp xd).2⟩)
      (fun eq => ⟨(ins x).mpr (.inr eq),eq.symm ▸ ea⟩),fun a => ((ins x).mp a.1).imp_left
        (fun xb => (d x).mpr ⟨xb,a.2⟩)⟩⟩

def Md_resolved_d (ω C A J K : M.Domain) : Prop :=
  Md_cof_d ω J ∧ M.MemberSubset K A ∧ Finite_d I ω K ∧ (∃ a, M.mem a K) ∧
  ∀ n, M.mem n J → ∀ V, M.PairMember I n V C →
    (∀ x, M.mem x V → ∃ a, M.mem a K ∧ M.mem x a) ∧ ∀ a, M.mem a K → Md_trace_d I C a n

private set_predicate Md_cover_progress_d / md_cover_progress_m[𝒞]
    (ω κ c B z F C J G H₀ A E O ℓ T S D R K i) in M using I :=
  ⟪∃ A' E' O' ℓ' T' S' D' R' K' J' W,
    Md_completed_spec_d(ω,κ,c,B,z,F,A',E',O',ℓ',T',S',D',R',K') ∧
    Md_grow_spec_d(A,E,O,ℓ,T,S,D,R,K,A',E',O',ℓ',T',S',D',R',K') ∧
    Formula.satisfies_extensionalEq_iff_eq(D',D) ∧ Md_finite_add_d(ω,A,A') ∧
    Md_cof_d(ω,J') ∧ J' ⊆ J ∧ H₀ ⊆ W ∧ W ⊆ A' ∧ Finite_d(ω,W) ∧
    (∀ n ∈ J', ∀ a ∈ W, Md_trace_d(C,a,n)) ∧
    ∀ j ∈ i, ∀ n ∈ J', ∀ x, Md_res_at_d(G,n,j,x) → ∃ a ∈ W, x ∈ a⟫

/-- 论文 §4.5 的实际有限递推。每轮缩小指标域并记下承担这一列的成员。 -/
theorem md_covered_visit_l (Z : M.Models ZFC) {ω κ χ c b B z o F U C H Z₀ : M.Domain} {a : Md_stage M}
    (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U) (s : Md_completed_d I ω κ c B z F a)
    (hit : Md_ord_hit_d I ω F) (cC : Md_blocks_d I ω C)
    (ha : M.MemberSubset H a.A) (hf : Finite_d I ω H) (thin : Md_thin_d I ω C Z₀)
    (cover : ∀ n V, M.PairMember I n V C → ∀ x, M.mem x V →
      M.mem x Z₀ ∨ ∃ a, M.mem a H ∧ M.mem x a) :
    ∃ v J K, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I a v ∧ v.active = a.active ∧
      Md_finite_add_d I ω a.A v.A ∧ Md_resolved_d I ω C v.A J K := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let o := cfg.omega.isOrdinal Kp
  obtain ⟨J,H₀,k,G,j,hh,kw,hhit,g,dom,rows⟩ := md_covered_rows_l I Z cfg.omega cC hf thin cover
  let P := Md_cover_progress_d I ω κ c B z F C J G H₀ a.A a.E a.O a.label a.T a.split a.active a.pool a.core
  let φ : UnarySchema 19 := {
    code := closedₛ md_cover_progress_m 𝒞 (.bound 19) (.bound 18) (.bound 17) (.bound 16) (.bound 15) (.bound 14)
      (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push c |>.push B |>.push z |>.push F |>.push C
    |>.push J |>.push G |>.push H₀ |>.push a.A |>.push a.E |>.push a.O |>.push a.label |>.push a.T |>.push a.split
    |>.push a.active |>.push a.pool |>.push a.core
  have sat i : φ.denote η i ↔ P i := readₛ md_cover_progress_sat_l I h.1 ..
  have all : P k := by
    apply (o.mem kw).inductionWithin P
    · obtain ⟨D,d⟩ := ZF.separation_exists_d h φ.neg η k
      exact ⟨D,fun i => (d i).trans (and_congr_right fun _ => not_congr (sat i))⟩
    · intro i oi iK ih
      have iw := iK.elim (fun e => e.symm ▸ kw) (o.transitive k kw i)
      classical
      by_cases ne : ∃ d, M.mem d i
      · obtain ⟨p,pw,pi⟩ := cfg.omega.exists_predecessor_of_mem_of_nonempty h iw ne
        have pk := iK.elim (fun e => e ▸ pi.predecessor_mem) (fun ik => (o.mem kw).transitive i ik p pi.predecessor_mem)
        obtain ⟨A,E,O,ℓ,T,S,D,R,K,M₀,W,spec,gr,eqD,fin,cof,mj,h₀,wa,wf,trace,old⟩ := ih p pi.predecessor_mem
        let v : Md_stage M := ⟨A,E,O,ℓ,T,S,D,R,K⟩
        have vs : Md_completed_d I ω κ c B z F v := (md_completed_read_l I (a := v)).mp spec
        have vg := (md_grow_read_l I (a := a) (v := v)).mp gr
        obtain ⟨q,e,M₁,qs,qg,eq,ins,ev,mm,inf,added⟩ :=
          md_covered_take_l I Z cfg vs hit cC cof mj g dom rows pk
        obtain ⟨W',w⟩ := KP.exists_insert Kp W e
        refine ⟨q.A,q.E,q.O,q.label,q.T,q.split,q.active,q.pool,q.core,M₁,W',
          (md_completed_read_l I (a := q)).mpr qs,
          (md_grow_read_l I (a := a) (v := q)).mpr (md_stage_grow_trans_l I s.cores.domain vs.cores.domain vg qg),
          eq.trans eqD,ins.elim (fun eq => eq.symm ▸ fin) (md_finite_add_insert_l I h cfg.omega fin),inf,
          fun n hn => mj n (mm n hn),fun a ha => (w a).mpr (.inl (h₀ a ha)),
          fun a ha => ((w a).mp ha).elim (fun aw => qg.members a (wa a aw)) (fun eq => eq.symm ▸ ev),
          ZF.finite_insert_l I h cfg.omega wf w,?_,?_⟩
        · intro n nm a aw
          rcases (w a).mp aw with aw | rfl
          · exact trace n (mm n nm) a aw
          · obtain ⟨f,nf⟩ := (dom n).mp (mj n (mm n nm))
            obtain ⟨V,L,nv,l,b,_⟩ := rows n f nf
            obtain ⟨x,xl,px⟩ := b.1.1.2.2 p pk
            exact ⟨V,x,nv,((l x).mp xl).1,added n nm x ⟨f,nf,px⟩⟩
        · intro u ui n nm x xu
          rcases (pi u).mp ui with up | eq
          · obtain ⟨a,aw,xa⟩ := old u up n (mm n nm) x xu
            exact ⟨a,(w a).mpr (.inl aw),xa⟩
          · have e' := h.1.eq_of_same_members u p eq
            exact ⟨e,(w e).mpr (.inr rfl),added n nm x (e' ▸ xu)⟩
      · exact ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,J,H₀,
          (md_completed_read_l I (a := a)).mpr s,(md_grow_read_l I (a := a) (v := a)).mpr
            (md_stage_grow_refl_l I s.cores.graph),rfl,md_finite_add_refl_l I h cfg.omega,
          j,fun _ => id,fun _ => id,fun a aH => ha a (hh a aH),ZF.finite_subset_l I h hf hh,
          fun n nj a ah => ((hhit n nj a).mp ah).2,fun u ui => (ne ⟨u,ui⟩).elim⟩
  obtain ⟨A,E,O,ℓ,T,S,D,R,K,M₀,W,spec,gr,eqD,fin,cof,mj,h₀,wa,wf,trace,old⟩ := all
  let v : Md_stage M := ⟨A,E,O,ℓ,T,S,D,R,K⟩
  have covers n (nm : M.mem n M₀) V (nv : M.PairMember I n V C) x (xv : M.mem x V) :
      ∃ a, M.mem a W ∧ M.mem x a := by
    classical
    by_cases already : ∃ a, M.mem a H ∧ M.mem x a
    · obtain ⟨a,ah,xa⟩ := already
      exact ⟨a,h₀ a ((hhit n (mj n nm) a).mpr ⟨ah,V,x,nv,xv,xa⟩),xa⟩
    · obtain ⟨f,nf⟩ := (dom n).mp (mj n nm)
      obtain ⟨V',L,nv',l,b,_⟩ := rows n f nf
      obtain ⟨i,ik,ix⟩ := b.2 x ((l x).mpr ⟨cC.graph.2 n V V' nv nv' ▸ xv,already⟩)
      exact old i ik n nm x ⟨f,nf,ix⟩
  have nonempty : ∃ a, M.mem a W := by
    obtain ⟨e,_,ew⟩ := cfg.omega.1.1
    obtain ⟨n,nm,_⟩ := cof.2 e ew
    obtain ⟨V,nv⟩ := (cC.domain n).mp (cof.1 n nm)
    obtain ⟨x,xv⟩ := (cC.block n V nv).2.2
    exact (covers n nm V nv x xv).imp fun a h => h.1
  exact ⟨v,M₀,W,(md_completed_read_l I (a := v)).mp spec,(md_grow_read_l I (a := a) (v := v)).mp gr,
    eqD,fin,cof,wa,wf,nonempty,fun n nm V nv => ⟨covers n nm V nv,trace n nm⟩⟩

end PseudocompactMAD
