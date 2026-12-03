import PseudocompactMAD.Family
import YesMetaZFC.SetTheory.Ord.FiniteTail
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

/-! # 论文的固定层、可调层与有限尾段编号 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_fixed_level_d / md_fixed_level_m[𝒞] (ω α) in M using I :=
  ⟪∃ n, Ot_tail_d(ω, n, α) ∧ Gm_even_d(ω, n)⟫

private theorem md_tail_unique_l (h : M.Models ZF) {ω α n m : M.Domain}
    (hω : M.IsOmega ω) (f : Ot_tail_d I ω n α) (g : Ot_tail_d I ω m α) : n = m := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨nw,a,oa,la,fa⟩ := f
  obtain ⟨mw,b,ob,lb,fb⟩ := g
  have no {a b i j : M.Domain} (ob : M.IsOrdinal b) (ab : M.mem a b)
      (lim : (∀ x, ¬ M.mem x b) ∨ M.IsLimitOrdinal b) (iw : M.mem i ω) (jw : M.mem j ω)
      (x : M.IsOrdinalAddition I α a i) (y : M.IsOrdinalAddition I α b j) : False := by
    have hb : M.mem α b := lim.elim (fun e => (e a ab).elim) (fun l => ZF.oa_finite_bound_l h I hω l ab iw x)
    exact KP.mem_irrefl_d K α (ZF.ordinalAddition_left_member_mem_value h I ob (o.mem jw) hb y)
  have ab : a = b := by
    rcases oa.trichotomy h.1 ob (KP.difference_exists_d K) (KP.intersection_exists_d K a b) with eq | ab | ba
    · exact h.1.eq_of_same_members a b eq
    · exact (no ob ab lb nw mw fa fb).elim
    · exact (no oa ba la mw nw fb fa).elim
  subst b
  rcases o.wellOrder.linear.compare n nw m mw with eq | nm | mn
  · exact h.1.eq_of_same_members n m eq
  · exact (KP.mem_irrefl_d K α ((ZF.ordinalAddition_values_mem_iff h I oa (o.mem nw) (o.mem mw) fa fb).mpr nm)).elim
  · exact (KP.mem_irrefl_d K α ((ZF.ordinalAddition_values_mem_iff h I oa (o.mem mw) (o.mem nw) fb fa).mpr mn)).elim

theorem md_fixed_next_l (h : M.Models ZF) {ω α β : M.Domain}
    (hω : M.IsOmega ω) (oa : M.IsOrdinal α) (ab : M.SuccessorOf β α) :
    Md_fixed_level_d I ω β ↔ ¬ Md_fixed_level_d I ω α := by
  obtain ⟨n,t⟩ := ZF.ot_tail_exists_l I h hω oa
  obtain ⟨m,nm,mw⟩ := hω.1.2 n t.1
  have t' : Ot_tail_d I ω m β := by
    obtain ⟨nw,a,oa,la,u⟩ := t
    exact ⟨mw,a,oa,la,(ZF.ordinalAddition_successor_iff h I
      (hω.members_areOrdinals (ZF.modelsKP h) n nw) nm).mpr ⟨α,u,ab⟩⟩
  have read {a n} (t : Ot_tail_d I ω n a) : Md_fixed_level_d I ω a ↔ Descriptive.Gm_even_d I ω n :=
    ⟨fun ⟨k,hk,e⟩ => md_tail_unique_l I h hω hk t ▸ e,fun e => ⟨n,t,e⟩⟩
  exact (read t').trans ((Descriptive.gm_even_successor_l I h hω t.1 nm).trans
    (not_congr (read t)).symm)

structure Md_slots_d (ω γ ρ L R : M.Domain) : Prop where
  left : M.IsSetFunctionFromTo I L ω ρ
  right : M.IsSetFunctionFromTo I R ω ρ
  left_inj : M.IsSetInjective I L
  right_inj : M.IsSetInjective I R
  left_new : ∀ i a, M.PairMember I i a L → ¬ M.mem a γ
  right_new : ∀ i a, M.PairMember I i a R → ¬ M.mem a γ
  left_adjust : ∀ i a, M.PairMember I i a L → ¬ Md_fixed_level_d I ω a
  right_fixed : ∀ i a, M.PairMember I i a R → Md_fixed_level_d I ω a
  right_next : ∀ i a b, M.PairMember I i a L → M.PairMember I i b R → M.SuccessorOf b a
  left_order : ∀ i j a b, M.mem i j → M.PairMember I i a L → M.PairMember I j b L → M.mem a b
  between : ∀ i j b a, M.mem i j → M.PairMember I i b R → M.PairMember I j a L → M.mem b a
  covered : ∀ a, M.mem a ρ → ¬ M.mem a γ →
    ∃ i, M.mem i ω ∧ (M.PairMember I i a L ∨ M.PairMember I i a R)

private set_predicate Md_left_pos_d / md_left_pos_m[𝒞] (t γ i a) in M using I :=
  ⟪∃ n, Formula.satisfies_isOrdinalMultiplication_iff(n, t, i) ∧
    Formula.satisfies_isOrdinalAddition_iff(a, γ, n)⟫

private set_predicate Md_right_pos_d / md_right_pos_m[𝒞] (L i b) in M using I :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(i, a, L) ∧ Formula.satisfies_isSuccessor_iff(b, a)⟫

private set_predicate Md_adjust_row_d / md_adjust_row_m[𝒞] (ω L i) in M using I :=
  ⟪∀ a, Formula.satisfies_orderedPairMem_iff(i, a, L) → ¬ Md_fixed_level_d(ω, a)⟫

/-- 两张实际函数图编号 γ+2i 和 γ+2i+1，并穷尽 γ+ω 的新坐标。 -/
theorem md_slots_l (h : M.Models ZF) {ω γ ρ : M.Domain}
    (hω : M.IsOmega ω) (og : M.IsOrdinal γ) (r : M.IsLimitOrdinal ρ)
    (sum : M.IsOrdinalAddition I ρ γ ω) (adj : ¬ Md_fixed_level_d I ω γ) :
    ∃ L R, Md_slots_d I ω γ ρ L R := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨z,hz,zw⟩ := hω.1.1
  obtain ⟨e,ze,ew⟩ := hω.1.2 z zw
  obtain ⟨t,et,tw⟩ := hω.1.2 e ew
  have one : M.IsOrdinalOne e := ⟨z,hz,ze⟩
  let φ : BinarySchema 2 := {
    code := closedₛ md_left_pos_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => t,fun _ => t⟩ : Env M 1).push γ
  have sat i a : φ.denote η i a ↔ Md_left_pos_d I t γ i a :=
    readₛ md_left_pos_sat_l I h.1 _ _ _ _ _
  have num {i n} (iw : M.mem i ω) (m : M.IsOrdinalMultiplication I n t i) : M.mem n ω :=
    ZF.ordinalMultiplication_mem_omega h I hω tw iw m
  have lt {n a} (nw : M.mem n ω) (s : M.IsOrdinalAddition I a γ n) : M.mem a ρ :=
    (ZF.ordinalAddition_mem_iff h I o sum).mpr (.inr ⟨n,nw,s⟩)
  obtain ⟨L,l,lread⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := ω) (target := ρ) (by
    intro i iw
    obtain ⟨n,m,_⟩ := ZF.ordinalMultiplication_existsUnique h I t (o.mem iw)
    obtain ⟨a,s,_⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem (num iw m))
    exact ⟨a,(sat i a).mpr ⟨n,m,s⟩⟩)
    (fun i iw a b ha hb => by
      obtain ⟨n,m,sa⟩ := (sat i a).mp ha
      obtain ⟨n',m',sb⟩ := (sat i b).mp hb
      obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique h I t (o.mem iw)
      have eq := (un n m).trans (un n' m').symm
      subst n'
      obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem (num iw m))
      exact (un a sa).trans (un b sb).symm)
    (fun i a iw ha => by
      obtain ⟨n,m,s⟩ := (sat i a).mp ha
      exact lt (num iw m) s)
  have left {i a} (ia : M.PairMember I i a L) := (sat i a).mp ((lread i a).mp ia).2
  let ψ : BinarySchema 1 := {code := closedₛ md_right_pos_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  have read i b : ψ.denote ξ i b ↔ Md_right_pos_d I L i b :=
    readₛ md_right_pos_sat_l I _ _ _ _
  have succBound {i a b} (ia : M.PairMember I i a L) (ab : M.SuccessorOf b a) : M.mem b ρ := by
    obtain ⟨n,m,s⟩ := left ia
    have nw := num (l.input_mem_of_pairMember ia) m
    obtain ⟨q,nq,qw⟩ := hω.1.2 n nw
    exact lt qw ((ZF.ordinalAddition_successor_iff h I (o.mem nw) nq).mpr ⟨a,s,ab⟩)
  obtain ⟨R,f,rread⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ ξ (source := ω) (target := ρ) (by
    intro i iw
    obtain ⟨a,_,ia⟩ := l.2.2 i iw
    exact (KP.exists_successor K a).imp fun b ab => (read i b).mpr ⟨a,ia,ab⟩)
    (fun i _ a b ha hb => by
      obtain ⟨x,ix,xa⟩ := (read i a).mp ha
      obtain ⟨y,iy,yb⟩ := (read i b).mp hb
      have e := l.1.2 i x y ix iy
      exact xa.eq h.1 (e.symm ▸ yb))
    (fun i b _ hb => by
      obtain ⟨a,ia,ab⟩ := (read i b).mp hb
      exact succBound ia ab)
  have next {i a b} (ia : M.PairMember I i a L) (ib : M.PairMember I i b R) : M.SuccessorOf b a := by
    obtain ⟨d,id,db⟩ := (read i b).mp ((rread i b).mp ib).2
    exact l.1.2 i d a id ia ▸ db
  have ascend {i j a b} (ij : M.mem i j) (ia : M.PairMember I i a L) (jb : M.PairMember I j b L) : M.mem a b := by
    obtain ⟨n,m,sa⟩ := left ia
    obtain ⟨p,q,sb⟩ := left jb
    have iw := l.input_mem_of_pairMember ia
    have jw := l.input_mem_of_pairMember jb
    have np := ZF.ordinalMultiplication_isIncreasingOnOrdinals h I (o.mem tw) ⟨e,et.predecessor_mem⟩
      i j (o.mem iw) (o.mem jw) ij n p m q
    exact (ZF.ordinalAddition_values_mem_iff h I og (o.mem (num iw m)) (o.mem (num jw q)) sa sb).mpr np
  have linj : M.IsSetInjective I L := by
    intro i j a ia ja
    rcases o.wellOrder.linear.compare i (l.input_mem_of_pairMember ia) j (l.input_mem_of_pairMember ja) with eq | lt | gt
    · exact h.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d K a (ascend lt ia ja)).elim
    · exact (KP.mem_irrefl_d K a (ascend gt ja ia)).elim
  have ln {i a} (ia : M.PairMember I i a L) : ¬ M.mem a γ := by
    obtain ⟨n,m,s⟩ := left ia
    intro ag
    exact KP.mem_irrefl_d K a (ZF.ordinalAddition_left_member_mem_value h I og
      (o.mem (num (l.input_mem_of_pairMember ia) m)) ag s)
  have la : ∀ i, M.mem i ω → Md_adjust_row_d I ω L i := by
    let θ : UnarySchema 2 := {code := closedₛ md_adjust_row_m 𝒞 (.bound 2) (.bound 1) .newest}
    let ε := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push L
    have rs i : θ.denote ε i ↔ Md_adjust_row_d I ω L i := readₛ md_adjust_row_sat_l I h.1 _ _ _ _
    apply hω.induction (Md_adjust_row_d I ω L)
    · obtain ⟨T,s⟩ := ZF.separation_exists_d h θ ε ω
      exact ⟨T,fun i => (s i).trans (and_congr_right fun _ => rs i)⟩
    · intro j ej a ja
      obtain ⟨n,m,s⟩ := left ja
      have e := (ZF.ordinalAddition_zero_iff h I ((ZF.ordinalMultiplication_zero_iff h I (o.mem tw) ej).mp m)).mp s
      exact e.symm ▸ adj
    · intro i iw ih j ij b jb
      obtain ⟨a,ar,ia⟩ := l.2.2 i iw
      obtain ⟨c,cr,ic⟩ := f.2.2 i iw
      obtain ⟨n,m,sa⟩ := left ia
      obtain ⟨p,q,sb⟩ := left jb
      obtain ⟨n',m',ad⟩ := (ZF.ordinalMultiplication_successor_iff h I (o.mem tw) (o.mem iw) ij).mp q
      obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique h I t (o.mem iw)
      have eq := (un n m).trans (un n' m').symm
      subst n'
      obtain ⟨u,au,up⟩ := (ZF.ordinalAddition_successor_iff h I (o.mem ew) et).mp ad
      have nu : M.SuccessorOf u n := (ZF.ordinalAddition_one_iff h I one).mp au
      have nw := num iw m
      have uw : M.mem u ω := (hω.1.2 n nw).elim fun s ⟨ns,sw⟩ => ns.eq h.1 nu ▸ sw
      obtain ⟨v,sv,_⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem uw)
      obtain ⟨a',sa',av⟩ := (ZF.ordinalAddition_successor_iff h I (o.mem nw) nu).mp sv
      obtain ⟨_,_,ua⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem nw)
      have ea := (ua a sa).trans (ua a' sa').symm
      subst a'
      have vc := av.eq h.1 (next ia ic)
      obtain ⟨v',sv',vb⟩ := (ZF.ordinalAddition_successor_iff h I (o.mem uw) up).mp sb
      obtain ⟨_,_,uv⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem uw)
      have vq := (uv v sv).trans (uv v' sv').symm
      have cb : M.SuccessorOf b c := vc ▸ vq.symm ▸ vb
      exact fun hb => ((md_fixed_next_l I h hω (r.1.mem cr) cb).mp hb)
        ((md_fixed_next_l I h hω (r.1.mem ar) (next ia ic)).mpr (ih a ia))
  have rf {i b} (ib : M.PairMember I i b R) : Md_fixed_level_d I ω b := by
    obtain ⟨a,ia,ab⟩ := (read i b).mp ((rread i b).mp ib).2
    exact (md_fixed_next_l I h hω (r.1.mem (l.output_mem_of_pairMember ia)) ab).mpr
      (la i (f.input_mem_of_pairMember ib) a ia)
  refine ⟨L,R,⟨l,f,linj,?_,fun _ _ => ln,?_,fun i a ia => la i (l.input_mem_of_pairMember ia) a ia,fun _ _ => rf,fun _ _ _ => next,fun _ _ _ _ => ascend,?_,?_⟩⟩
  · intro i j b ib jb
    obtain ⟨a,ia,ab⟩ := (read i b).mp ((rread i b).mp ib).2
    obtain ⟨c,jc,cb⟩ := (read j b).mp ((rread j b).mp jb).2
    have eq := Structure.SuccessorOf.predecessor_eq h.1 (r.1.mem (l.output_mem_of_pairMember ia)) ab cb
    exact linj i j a ia (eq.symm ▸ jc)
  · intro i b ib bg
    obtain ⟨a,ia,ab⟩ := (read i b).mp ((rread i b).mp ib).2
    exact ln ia (og.transitive b bg a ab.predecessor_mem)
  · intro i j b a ij ib ja
    obtain ⟨d,id,db⟩ := (read i b).mp ((rread i b).mp ib).2
    have da := ascend ij id ja
    rcases r.1.wellOrder.linear.compare b (f.output_mem_of_pairMember ib) a (l.output_mem_of_pairMember ja) with eq | ba | ab
    · exact ((la j (l.input_mem_of_pairMember ja) a ja) (h.1.eq_of_same_members b a eq ▸ rf ib)).elim
    · exact ba
    · exact (((db a).mp ab).elim (fun ad => KP.mem_irrefl_d K d
        ((r.1.mem (l.output_mem_of_pairMember id)).transitive a ad d da))
        (fun e => KP.mem_irrefl_d K d (h.1.eq_of_same_members a d e ▸ da))).elim
  · intro a ar ng
    obtain ⟨n,nw,s⟩ := ((ZF.ordinalAddition_mem_iff h I o sum).mp ar).resolve_left ng
    obtain ⟨q,u,d,_⟩ := ZF.ordinalDivision_existsUnique_pair h I (o.mem nw) (o.mem tw) ⟨e,et.predecessor_mem⟩
    have qw := Structure.nat_div_quotient_mem_omega h I hω nw tw ⟨e,et.predecessor_mem⟩ d
    obtain ⟨_,ut,p,m,add⟩ := d
    have pw := num qw m
    obtain ⟨b,_,qb⟩ := l.2.2 q qw
    obtain ⟨p',m',s'⟩ := left qb
    obtain ⟨_,_,un⟩ := ZF.ordinalMultiplication_existsUnique h I t (o.mem qw)
    have ep := (un p m).trans (un p' m').symm
    subst p'
    refine ⟨q,qw,?_⟩
    rcases (et u).mp ut with ue | eq
    · have e' := ((ze u).mp ue).elim (fun uz => (hz u uz).elim) (h.1.eq_of_same_members u z)
      subst u
      have np := (ZF.ordinalAddition_zero_iff h I hz).mp add
      subst n
      obtain ⟨_,_,ua⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem pw)
      exact .inl ((ua b s').trans (ua a s).symm ▸ qb)
    · have e' := h.1.eq_of_same_members u e eq
      subst u
      have pn := (ZF.ordinalAddition_one_iff h I one).mp add
      obtain ⟨b',bs,bb'⟩ := (ZF.ordinalAddition_successor_iff h I (o.mem pw) pn).mp s
      obtain ⟨_,_,ua⟩ := ZF.ordinalAddition_existsUnique h I γ (o.mem pw)
      exact .inr ((rread q a).mpr ⟨qw,(read q a).mpr ⟨b,qb,(ua b' bs).trans (ua b s').symm ▸ bb'⟩⟩)

end PseudocompactMAD
