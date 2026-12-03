import PseudocompactMAD.EscapeIdeal
import PseudocompactMAD.Frontier

/-! # 相容前缀和真实的双侧正分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_compatible_d / md_compatible_m[𝒞] (J S z Y p) in M using I :=
  ⟪∀ i b, Formula.satisfies_orderedPairMem_iff(i, b, p) →
    ∀ t, Formula.satisfies_isRestriction_iff(t, p, i) →
      ∃ U L R, Formula.satisfies_orderedPairMem_iff(t, U, S) ∧ Md_slice_d(Y, U, L, R) ∧
        ((Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ R ∈ J) ∨
          (¬ Formula.satisfies_extensionalEq_iff_eq(b, z) ∧ L ∈ J))⟫

set_predicate Md_ideal_split_d / md_ideal_split_m[𝒞] (J X S Y p) in M using I :=
  ⟪∃ U L R, Formula.satisfies_orderedPairMem_iff(p, U, S) ∧ Md_slice_d(Y, U, L, R) ∧
    Md_pos_on_d(J, X, L) ∧ Md_pos_on_d(J, X, R)⟫

structure Md_split_search_d (κ J X B S : M.Domain) : Prop where
  function : M.IsSetFunction I S
  total : ∀ i, M.mem i κ → ∀ p, M.IsSetFunctionFromTo I p i B → ∃ U, M.PairMember I p U S
  cofinal : ∀ Y, Md_pos_on_d J X Y → ∀ i, M.mem i κ →
    ∃ j, M.mem j κ ∧ M.mem i j ∧
      ∀ p, M.IsSetFunctionFromTo I p j B → Md_ideal_split_d I J X S Y p

set_predicate Md_true_split_d / md_true_split_m[𝒞] (ω C E S Y p) in M using I :=
  ⟪∃ U L R, Formula.satisfies_orderedPairMem_iff(p, U, S) ∧ Md_slice_d(Y, U, L, R) ∧
    Md_fat_pos_d(ω, C, E, L) ∧ Md_fat_pos_d(ω, C, E, R)⟫

/-- 在当前块正理想上，固定分裂在任一高度之上实际出现。 -/
structure Md_fat_splitting_d (ω κ C E B S : M.Domain) : Prop where
  function : M.IsSetFunction I S
  total : ∀ i, M.mem i κ → ∀ p, M.IsSetFunctionFromTo I p i B → ∃ U, M.PairMember I p U S
  cofinal : ∀ Y, Md_fat_pos_d I ω C E Y → ∀ i, M.mem i κ →
    ∃ j, M.mem j κ ∧ M.mem i j ∧
      ∀ p, M.IsSetFunctionFromTo I p j B → Md_true_split_d I ω C E S Y p

theorem md_pair_mono_l {f g x y : M.Domain} (fg : M.MemberSubset f g)
    (xy : M.PairMember I x y f) : M.PairMember I x y g :=
  xy.elim fun p hp => ⟨p,hp.1,fg p hp.2⟩

theorem md_slice_eq_l (h : Extensional M) {Y U L R A B : M.Domain} (f : Md_slice_d Y U L R)
    (g : Md_slice_d Y U A B) : L = A ∧ R = B :=
  ⟨h.eq_of_same_members L A fun x => (f.1 x).trans (g.1 x).symm,
   h.eq_of_same_members R B fun x => (f.2 x).trans (g.2 x).symm⟩

theorem md_slice_union_l {Y U L R : M.Domain} (s : Md_slice_d Y U L R) : M.IsUnionOfTwo Y L R :=
  fun x => ⟨fun xy => (Classical.em (M.mem x U)).elim (fun xu => .inl ((s.1 x).mpr ⟨xy,xu⟩))
    (fun xu => .inr ((s.2 x).mpr ⟨xy,xu⟩)),fun a => a.elim (fun h => ((s.1 x).mp h).1)
      (fun h => ((s.2 x).mp h).1)⟩

theorem md_compat_restrict_l {J S z Y q p i : M.Domain}
    (oi : M.IsOrdinal i)
    (qp : M.IsRestrictionOf I q p i) (cp : Md_compatible_d I J S z Y p) :
    Md_compatible_d I J S z Y q := by
  intro j b jb t tj
  obtain ⟨ji,jp⟩ := (qp.2 j b).mp jb
  exact cp j b jp t (md_restrict_trans_l I tj qp (oi.transitive j ji))

theorem md_compat_subset_l (K : M.Models KP) {J S z Y X p : M.Domain}
    (cp : Md_compatible_d I J S z Y p) (ideal : Md_ideal_d (M := M) J) (sub : M.MemberSubset X Y) :
    Md_compatible_d I J S z X p := by
  intro i b ib t ti
  obtain ⟨U,L,R,tu,s,c⟩ := cp i b ib t ti
  obtain ⟨A,B,ab⟩ := md_slice_exists_l K X U
  refine ⟨U,A,B,tu,ab,?_⟩
  exact c.elim
    (fun ⟨bz,hr⟩ => .inl ⟨bz,ideal.sub _ _ hr fun x xx =>
      (s.2 x).mpr ⟨sub x ((ab.2 x).mp xx).1,((ab.2 x).mp xx).2⟩⟩)
    (fun ⟨bz,hl⟩ => .inr ⟨bz,ideal.sub _ _ hl fun x xx =>
      (s.1 x).mpr ⟨sub x ((ab.1 x).mp xx).1,((ab.1 x).mp xx).2⟩⟩)

theorem md_agree_restr_l (h : Extensional M) {i B p q f g : M.Domain}
    (fp : M.IsSetFunctionFromTo I p i B) (fq : M.IsSetFunctionFromTo I q i B)
    (pf : M.IsRestrictionOf I p f i) (qg : M.IsRestrictionOf I q g i)
    (a : Md_agree_d I f g i) : p = q := by
  refine md_common_graph_l I h fp fq fq.1 ?_ (fun _ => id)
  intro r rp
  obtain ⟨j,b,c⟩ := fp.1.1 r rp
  obtain ⟨ji,jf⟩ := (pf.2 j b).mp ⟨r,c,rp⟩
  obtain ⟨d,_,jd⟩ := fq.2.2 j ji
  have e := a j ji b d jf ((qg.2 j d).mp jd).2
  obtain ⟨s,e',sq⟩ := e.symm ▸ jd
  exact I.unique c e' ▸ sq

/-- 同一正集在给定长度至多有一条相容前缀。 -/
theorem md_compat_unique_l (h : M.Models ZF) {J X S z o B Y i p q : M.Domain}
    (ideal : Md_ideal_d (M := M) J)
    (s : M.IsSetFunction I S) (bits : ∀ x, M.mem x B ↔ x = z ∨ x = o)
    (oi : M.IsOrdinal i) (hp : M.IsSetFunctionFromTo I p i B) (hq : M.IsSetFunctionFromTo I q i B)
    (pos : Md_pos_on_d J X Y)
    (a : Md_compatible_d I J S z Y p) (b : Md_compatible_d I J S z Y q) : p = q := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,ji,agree,u,v,ju,jv,uv⟩ := md_first_diff_ord_l I h oi hp hq ne
  obtain ⟨f,pf⟩ := ZF.exists_restriction h I p j
  obtain ⟨g,qg⟩ := ZF.exists_restriction h I q j
  have eq := md_agree_restr_l I h.1 (pf.isSetFunctionFromTo hp (oi.transitive j ji))
    (qg.isSetFunctionFromTo hq (oi.transitive j ji)) pf qg agree
  subst g
  obtain ⟨U,L,R,fu,lr,ha⟩ := a j u ju f pf
  obtain ⟨V,A,B',fv,ab,hb⟩ := b j v jv f qg
  have eq := s.2 f U V fu fv
  subst V
  obtain ⟨rfl,rfl⟩ := md_slice_eq_l h.1 lr ab
  have ub := hp.output_mem_of_pairMember ju
  have vb := hq.output_mem_of_pairMember jv
  rcases ha with ⟨uz,r⟩ | ⟨uz,l⟩ <;> rcases hb with ⟨vz,r'⟩ | ⟨vz,l'⟩
  · exact uv (uz.trans vz.symm)
  · exact pos.2 (ideal.union _ _ _ l' r (md_slice_union_l lr))
  · exact pos.2 (ideal.union _ _ _ l r' (md_slice_union_l lr))
  · exact uv (((bits u).mp ub).resolve_left uz |>.trans (((bits v).mp vb).resolve_left vz).symm)

theorem md_split_reject_l (h : Extensional M) {J X S Y p U L R : M.Domain}
    (s : M.IsSetFunction I S) (pu : M.PairMember I p U S) (slice : Md_slice_d Y U L R)
    (bad : M.mem L J ∨ M.mem R J)
    (t : Md_ideal_split_d I J X S Y p) : False := by
  obtain ⟨U',L',R',pu',slice',l,r⟩ := t
  have eq := s.2 p U U' pu pu'
  subst U'
  obtain ⟨rfl,rfl⟩ := md_slice_eq_l h slice slice'
  exact bad.elim l.2 r.2

theorem md_append_fn_l (K : M.Models KP) {α β B p b : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (ab : M.SuccessorOf β α)
    (pf : M.IsSetFunctionFromTo I p α B) (bb : M.mem b B) :
    ∃ q, M.IsSetFunctionFromTo I q β B ∧ M.IsRestrictionOf I p q α ∧ M.PairMember I α b q := by
  obtain ⟨q,hq,read⟩ := Structure.IsSequenceOfLength.exists_append K I (value := b) ⟨oa,pf.1,pf.2.1⟩ ob ab
  have qf : M.IsSetFunctionFromTo I q β B := ⟨hq.2.1,hq.2.2,fun i ib => by
    obtain ⟨x,ix⟩ := (hq.2.2 i).mp ib
    exact ⟨x,((read i x).mp ix).elim pf.output_mem_of_pairMember (fun h => h.2.symm ▸ bb),ix⟩⟩
  refine ⟨q,qf,⟨pf.1.1,fun i x => ⟨fun px => ⟨pf.input_mem_of_pairMember px,(read i x).mpr (.inl px)⟩,?_⟩⟩,
    (read α b).mpr (.inr ⟨rfl,rfl⟩)⟩
  rintro ⟨ia,qx⟩
  exact ((read i x).mp qx).elim id (fun e => (KP.mem_irrefl_d K α (e.1 ▸ ia)).elim)

theorem md_compat_append_l (K : M.Models KP) {J S z Y p q α β B b : M.Domain}
    (oa : M.IsOrdinal α) (ab : M.SuccessorOf β α) (qf : M.IsSetFunctionFromTo I q β B)
    (pq : M.IsRestrictionOf I p q α) (zq : M.PairMember I α b q)
    (old : Md_compatible_d I J S z Y p)
    (step : ∃ U L R, M.PairMember I p U S ∧ Md_slice_d Y U L R ∧
      ((b = z ∧ M.mem R J) ∨ (b ≠ z ∧ M.mem L J))) :
    Md_compatible_d I J S z Y q := by
  intro i a ia t ti
  rcases (ab i).mp (qf.input_mem_of_pairMember ia) with lt | eq
  · have ip := (pq.2 i a).mpr ⟨lt,ia⟩
    exact old i a ip t ⟨ti.1,fun j c => (ti.2 j c).trans (and_congr_right fun ji =>
      ⟨fun e => (pq.2 j c).mpr ⟨oa.transitive i lt j ji,e⟩,fun e => ((pq.2 j c).mp e).2⟩)⟩
  · have ie := K.1.eq_of_same_members i α eq
    subst i
    have ta := ti.eq K.1 pq
    have e := qf.1.2 α a b ia zq
    exact ta.symm ▸ e.symm ▸ step

end PseudocompactMAD
