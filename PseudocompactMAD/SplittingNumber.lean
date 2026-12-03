import PseudocompactMAD.OrdinaryEscape
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 内部分裂数与小族的相对不分裂集 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_splits_d / md_splits_m (ω Y u) in M :=
  ⟪(∀ b ∈ ω, ∃ x ∈ Y, b ∈ x ∧ x ∈ u) ∧
    ∀ b ∈ ω, ∃ x ∈ Y, b ∈ x ∧ x ∉ u⟫

set_predicate Md_unsplit_d / md_unsplit_m (ω Y u) in M :=
  ⟪Md_almost_d(ω,Y,u) ∨ Md_orth_d(ω,Y,u)⟫

set_predicate Md_sfamily_d / md_sfamily_m (ω F) in M :=
  ⟪(∀ u ∈ F, Md_cof_d(ω,u)) ∧
    ∀ Y, Md_cof_d(ω,Y) → ∃ u ∈ F, Md_splits_d(ω,Y,u)⟫

set_predicate Md_snumber_d / md_snumber_m[𝒞] (ω s) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(s) ∧
    (∃ F, Md_sfamily_d(ω,F) ∧ Formula.satisfies_equinumerous_iff(s,F)) ∧
    ∀ F, Md_sfamily_d(ω,F) → Formula.satisfies_cardinalLessOrEqual_iff(s,F)⟫

theorem md_omega_cof_l {ω : M.Domain} (hω : M.IsOmega ω) : Md_cof_d ω ω :=
  ⟨fun _ => id,fun n nw => (hω.1.2 n nw).imp fun _ r => ⟨r.2,r.1.predecessor_mem⟩⟩

theorem md_unsplit_iff_l (K : M.Models KP) {ω Y u : M.Domain} (hω : M.IsOmega ω)
    (yw : M.MemberSubset Y ω) : Md_unsplit_d ω Y u ↔ ¬ Md_splits_d ω Y u := by
  refine ⟨?_,?_⟩
  · rintro (⟨b,bw,tail⟩ | ⟨b,bw,bd⟩) sp
    · obtain ⟨x,xy,bx,xu⟩ := sp.2 b bw
      exact xu (tail x xy (md_nat_asymm_l K hω (yw x xy) bx))
    · obtain ⟨x,xy,bx,xu⟩ := sp.1 b bw
      exact md_nat_asymm_l K hω (yw x xy) bx (bd x xy xu)
  · intro no
    classical
    by_cases ins : ∀ b, M.mem b ω → ∃ x, M.mem x Y ∧ M.mem b x ∧ M.mem x u
    · obtain ⟨b,bw,bad⟩ : ∃ b, M.mem b ω ∧ ¬ ∃ x, M.mem x Y ∧ M.mem b x ∧ ¬ M.mem x u := by
        exact Classical.byContradiction fun none => no ⟨ins,fun b bw => Classical.byContradiction
          fun bx => none ⟨b,bw,bx⟩⟩
      obtain ⟨j,bj,jw⟩ := hω.1.2 b bw
      exact .inl ⟨j,jw,fun x xy xj => Classical.byContradiction fun xu =>
        bad ⟨x,xy,Classical.byContradiction (fun nb => xj (md_mem_succ_l K hω (yw x xy) bw bj nb)),xu⟩⟩
    · obtain ⟨b,bw,bad⟩ : ∃ b, M.mem b ω ∧ ¬ ∃ x, M.mem x Y ∧ M.mem b x ∧ M.mem x u := by
        exact Classical.byContradiction fun none => ins (fun b bw => Classical.byContradiction
          fun bx => none ⟨b,bw,bx⟩)
      obtain ⟨j,bj,jw⟩ := hω.1.2 b bw
      exact .inr ⟨j,jw,fun x xy xu => md_mem_succ_l K hω (yw x xy) bw bj (fun bx => bad ⟨x,xy,bx,xu⟩)⟩

theorem md_unsplit_almost_l (K : M.Models KP) {ω X Y u : M.Domain} (hω : M.IsOmega ω)
    (sub : Md_almost_d ω Y X) (a : Md_unsplit_d ω X u) : Md_unsplit_d ω Y u := by
  obtain ⟨i,iw,si⟩ := sub
  rcases a with ⟨j,jw,sj⟩ | ⟨j,jw,sj⟩
  · obtain ⟨b,bw,ib,jb,_⟩ := md_omega_max_l K hω iw jw
    exact .inl ⟨b,bw,fun x xy xb => sj x (si x xy (fun xi => xb (ib x xi))) (fun xj => xb (jb x xj))⟩
  · obtain ⟨b,bw,ib,jb,_⟩ := md_omega_max_l K hω iw jw
    exact .inr ⟨b,bw,fun x xy xu => Classical.byContradiction
      fun xb => xb (jb x (sj x (si x xy (fun xi => xb (ib x xi))) xu))⟩

/-- 将自然数共尾集实际编号为严格递增的 ω 列。 -/
theorem md_cof_enum_l (h : M.Models ZF) {ω X : M.Domain}
    (hω : M.IsOmega ω) (x : Md_cof_d ω X) :
    ∃ e, M.IsSetFunctionFromTo I e ω X ∧ M.IsCofinalOrdinalSequence I e ω ω := by
  let o := hω.isOrdinal (ZF.modelsKP h)
  have lim : M.IsLimitOrdinal ω := ⟨o,hω.1.1.imp fun _ a => a.2,(md_omega_cof_l hω).2⟩
  exact ZF.cc_strict_cofinal_l I h hω ⟨lim,x.1,fun i => ⟨x.2 i,fun ⟨j,jx,ij⟩ =>
    o.transitive j (x.1 j jx) i ij⟩⟩ (ZF.exists_inclusionInjection h I x.1)

/-- 从实际集合中分离所有无限自然数子集。 -/
theorem md_cof_filter_l (h : M.Models ZF) (ω S : M.Domain) :
    ∃ F, ∀ X, M.mem X F ↔ M.mem X S ∧ Md_cof_d ω X := by
  let φ : UnarySchema 1 := {code := closedₛ md_cof_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat X : φ.denote η X ↔ Md_cof_d ω X := readₛ md_cof_sat_l ..
  obtain ⟨F,f⟩ := ZF.separation_exists_d h φ η S
  exact ⟨F,fun X => (f X).trans (and_congr_right fun _ => sat X)⟩

theorem md_small_unsplit_l (h : M.Models ZF) {ω s F : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) (small : M.CardinalLess I F s)
    (fw : ∀ u, M.mem u F → M.MemberSubset u ω) :
    ∃ Y, Md_cof_d ω Y ∧ ∀ u, M.mem u F → Md_unsplit_d ω Y u := by
  apply Classical.byContradiction
  intro none
  obtain ⟨G,g⟩ := md_cof_filter_l h ω F
  have gf : M.CardinalLessOrEqual I G F := ZF.exists_inclusionInjection h I (fun u ug => ((g u).mp ug).1)
  have sf : Md_sfamily_d ω G := ⟨fun u ug => ((g u).mp ug).2,fun Y co => by
    obtain ⟨u,uf,sp⟩ : ∃ u, M.mem u F ∧ Md_splits_d ω Y u := Classical.byContradiction fun no =>
      none ⟨Y,co,fun u uf => (md_unsplit_iff_l (ZF.modelsKP h) hω co.1).mpr (fun sp => no ⟨u,uf,sp⟩)⟩
    exact ⟨u,(g u).mpr ⟨uf,fw u uf,fun b bw => (sp.1 b bw).imp fun x a => ⟨a.2.2,a.2.1⟩⟩,sp⟩⟩
  exact small.2 (ZF.equinumerous_of_cardinalLessOrEqual h I small.1 (md_le_trans_l I h (sn.2.2 G sf) gf))

private set_predicate Md_pull_split_d / md_pull_split_m[𝒞] (e u V) in M using I :=
  ⟪∀ i, i ∈ V ↔ ∃ x ∈ u, Formula.satisfies_orderedPairMem_iff(i,x,e)⟫

/-- 沿 X 的严格递增枚举拉回分裂测试，再把共同不分裂集送回 X。 -/
theorem md_relative_unsplit_l (Z : M.Models ZFC) {ω s F X : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) (small : M.CardinalLess I F s) (x : Md_cof_d ω X) :
    ∃ Y, M.MemberSubset Y X ∧ Md_cof_d ω Y ∧ ∀ u, M.mem u F → Md_unsplit_d ω Y u := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨e,ef,ec⟩ := md_cof_enum_l I h hω x
  let φ : BinarySchema 1 := {code := closedₛ md_pull_split_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => e,fun _ => e⟩
  have sat u V : φ.denote η u V ↔ Md_pull_split_d I e u V := readₛ md_pull_split_sat_l I ..
  obtain ⟨_,G,g,read⟩ := ZFC.collect_choice_l I Z φ η F (by
    intro u _
    let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
      (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)))}
    obtain ⟨V,v⟩ := ZF.separation_exists_d h ψ (η.push u) ω
    have hit i : ψ.denote (η.push u) i ↔ ∃ x, M.mem x u ∧ M.PairMember I i x e := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff,Formula.satisfies_orderedPairMem_iff I]
      rfl
    exact ⟨V,(sat u V).mpr fun i => (v i).trans ⟨fun a => (hit i).mp a.2,
      fun a => ⟨a.elim fun _ b => ef.input_mem_of_pairMember b.2,(hit i).mpr a⟩⟩⟩)
  obtain ⟨A,ar,af⟩ := md_range_card_l I Z g.1 g.2.1
  have aa : M.CardinalLess I A s := ⟨md_le_trans_l I h af small.1,fun eq => small.2
    (ZF.equinumerous_of_cardinalLessOrEqual h I small.1 (md_le_trans_l I h ((eq.symm h I).imp fun _ b => b.1) af))⟩
  obtain ⟨J,j,unsplit⟩ := md_small_unsplit_l I h hω sn aa (fun V va =>
    ((ar V).mp va).elim fun u uv => fun i iv =>
      (((sat u V).mp (read u V uv) i).mp iv).elim fun x xx => ef.input_mem_of_pairMember xx.2)
  obtain ⟨P,pr⟩ := ZF.exists_restriction h I e J
  have fn := pr.isSetFunctionFromTo ef j.1
  obtain ⟨Y,yr⟩ := ZF.exists_range_of_setFunction h I fn.1 fn.2.1
  have yx : M.MemberSubset Y X := fun x xy => ((yr x).mp xy).elim fun _ ix => fn.output_mem_of_pairMember ix
  have above b (bw : M.mem b ω) : ∃ i t, M.PairMember I i t e ∧ M.mem b t := by
    obtain ⟨R,r,u⟩ := ec.isLimit.2.2
    obtain ⟨t,tr,bt⟩ := (u b).mp bw
    exact ((r t).mp tr).imp fun i it => ⟨t,it,bt⟩
  refine ⟨Y,yx,⟨fun y yy => x.1 y (yx y yy),?_⟩,?_⟩
  · intro b bw
    obtain ⟨i,t,it,bt⟩ := above b bw
    obtain ⟨k,kj,ik⟩ := j.2 i (ef.input_mem_of_pairMember it)
    obtain ⟨v,vx,kv⟩ := ef.2.2 k (j.1 k kj)
    have tv := ec.isIncreasing.2 i (ef.input_mem_of_pairMember it) k (j.1 k kj) ik t v it kv
    exact ⟨v,(yr v).mpr ⟨k,(pr.2 k v).mpr ⟨kj,kv⟩⟩,(o.mem (x.1 v vx)).transitive t tv b bt⟩
  · intro u uf
    obtain ⟨V,_,uv⟩ := g.2.2 u uf
    have pull := (sat u V).mp (read u V uv)
    have tail {k b y i} (kb : M.PairMember I k b e) (iy : M.PairMember I i y e) (notb : ¬ M.mem y b) : ¬ M.mem i k :=
      fun ik => notb (ec.isIncreasing.2 i (ef.input_mem_of_pairMember iy) k (ef.input_mem_of_pairMember kb) ik y b iy kb)
    rcases unsplit V ((ar V).mpr ⟨u,uv⟩) with ⟨k,kw,hk⟩ | ⟨k,kw,hk⟩
    · obtain ⟨b,bx,kb⟩ := ef.2.2 k kw
      refine .inl ⟨b,x.1 b bx,fun y yy notb => ?_⟩
      obtain ⟨i,ip⟩ := (yr y).mp yy
      obtain ⟨ij,iy⟩ := (pr.2 i y).mp ip
      obtain ⟨v,vu,iv⟩ := (pull i).mp (hk i ij (tail kb iy notb))
      exact (ef.1.2 i v y iv iy) ▸ vu
    · obtain ⟨b,bx,kb⟩ := ef.2.2 k kw
      refine .inr ⟨b,x.1 b bx,fun y yy yu => Classical.byContradiction fun notb => ?_⟩
      obtain ⟨i,ip⟩ := (yr y).mp yy
      obtain ⟨ij,iy⟩ := (pr.2 i y).mp ip
      exact tail kb iy notb (hk i ij ((pull i).mpr ⟨y,yu,iy⟩))

end PseudocompactMAD
