import PseudocompactMAD.Blocks
import YesMetaZFC.SetTheory.Card.Arithmetic.Equinumerosity
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 内部有限块的宽度与二分 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_le_trans_l (Z : M.Models ZF) {A B C : M.Domain}
    (h : M.CardinalLessOrEqual I A B) (k : M.CardinalLessOrEqual I B C) :
    M.CardinalLessOrEqual I A C :=
  h.elim fun _ f => k.elim fun _ g => ZF.exists_compositionInjection Z I f g

/-- 每个内部有限序数都不能单射到更小的序数。 -/
theorem md_nat_size_l (Z : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∀ n, M.mem n ω → ∀ m, M.mem m n → ¬ M.CardinalLessOrEqual I n m := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 0 := {
    code := closedₛ Formula.forallMem .newest (.neg (Formula.cardinalLessOrEqual 𝒞 (.bound 1) .newest))}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  have sat n : φ.denote ρ n ↔ ∀ m, M.mem m n → ¬ M.CardinalLessOrEqual I n m := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_cardinalLessOrEqual_iff I Z.1]
    rfl
  apply hω.induction (fun n => ∀ m, M.mem m n → ¬ M.CardinalLessOrEqual I n m)
  · obtain ⟨D,d⟩ := ZF.separation_exists_d Z φ ρ ω
    exact ⟨D, fun n => (d n).trans (and_congr_right fun _ => sat n)⟩
  · exact fun e he m hm => (he m hm).elim
  · intro n hn ih s hs m hm j
    have nOrd := hω.members_areOrdinals K n hn
    have mn : M.MemberSubset m n := ((hs m).mp hm).elim
      (fun h => nOrd.transitive m h) (fun e x h => (e x).mp h)
    have sn := md_le_trans_l I Z j (ZF.exists_inclusionInjection Z I mn)
    classical
    by_cases ne : ∃ k, M.mem k n
    · obtain ⟨k,_,kp⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty Z hω hn ne
      have erase x : M.mem x n ↔ M.mem x s ∧ x ≠ n := by
        refine ⟨fun h => ⟨(hs x).mpr (.inl h),fun e => KP.mem_irrefl_d K n (e ▸ h)⟩,?_⟩
        rintro ⟨hx,ne⟩
        exact ((hs x).mp hx).elim id (fun e => (ne (Z.1.eq_of_same_members x n e)).elim)
      exact ih k kp.predecessor_mem (ZF.delete_bound_l I Z kp sn hs.predecessor_mem erase)
    · obtain ⟨_,f⟩ := sn
      obtain ⟨a,an,_⟩ := f.1.2.2 n hs.predecessor_mem
      exact ne ⟨a,an⟩

/-- 分量单射拼成向同一个实际带标积的单射。 -/
private theorem md_tag_sum_l (Z : M.Models ZF) {X A B m t z o : M.Domain}
    (ho : ∀ x, M.mem x t ↔ x = z ∨ x = o) (ne : z ≠ o) {D : M.Domain}
    (hD : M.IsCartesianProduct I D t m) (hX : M.IsUnionOfTwo X A B)
    (hA : M.CardinalLessOrEqual I A m) (hB : M.CardinalLessOrEqual I B m) :
    M.CardinalLessOrEqual I X D := by
  obtain ⟨F,f⟩ := hA
  obtain ⟨G,g⟩ := hB
  let η : Env M 5 := ((((⟨fun _ => A,fun _ => A⟩ : Env M 1).push F).push G).push z).push o
  let φ : BinarySchema 5 := {
    code := closedₛ .disj
      (.conj (.mem (.bound 1) (.bound 6)) (.existsE (.conj
        (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 6)) (𝒞.code (.bound 1) (.bound 4) .newest))))
      (.conj (.neg (.mem (.bound 1) (.bound 6))) (.existsE (.conj
        (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 5)) (𝒞.code (.bound 1) (.bound 3) .newest)))) }
  have sat x y : φ.denote η x y ↔
      (M.mem x A ∧ ∃ v, M.PairMember I x v F ∧ I.Codes y z v) ∨
      (¬ M.mem x A ∧ ∃ v, M.PairMember I x v G ∧ I.Codes y o v) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_orderedPairMem_iff I,I.realizes]
    rfl
  classical
  apply ZF.exists_setInjectionFromTo_of_denote Z I φ η
  · intro x hx
    by_cases xa : M.mem x A
    · obtain ⟨v,_,xv⟩ := f.1.2.2 x xa
      obtain ⟨p,c⟩ := I.total z v
      exact ⟨p,(sat x p).mpr (.inl ⟨xa,v,xv,c⟩)⟩
    · obtain ⟨v,_,xv⟩ := g.1.2.2 x (((hX x).mp hx).resolve_left xa)
      obtain ⟨p,c⟩ := I.total o v
      exact ⟨p,(sat x p).mpr (.inr ⟨xa,v,xv,c⟩)⟩
  · intro x _ p q hp hq
    rcases (sat x p).mp hp with ⟨a,v,e,c⟩ | ⟨a,v,e,c⟩ <;>
      rcases (sat x q).mp hq with ⟨b,w,d,k⟩ | ⟨b,w,d,k⟩
    · exact I.unique c ((f.1.1.2 x v w e d).symm ▸ k)
    · exact (b a).elim
    · exact (a b).elim
    · exact I.unique c ((g.1.1.2 x v w e d).symm ▸ k)
  · intro x y _ hy
    exact ((sat x y).mp hy).elim
      (fun ⟨_,v,e,c⟩ => (hD y).mpr ⟨z,(ho z).mpr (.inl rfl),v,f.1.output_mem_of_pairMember e,c⟩)
      (fun ⟨_,v,e,c⟩ => (hD y).mpr ⟨o,(ho o).mpr (.inr rfl),v,g.1.output_mem_of_pairMember e,c⟩)
  · intro x y p _ _ hp hq
    rcases (sat x p).mp hp with ⟨_,v,e,c⟩ | ⟨_,v,e,c⟩ <;>
      rcases (sat y p).mp hq with ⟨_,w,d,k⟩ | ⟨_,w,d,k⟩
    · exact f.2 x y v e ((I.injective c k).2.symm ▸ d)
    · exact (ne (I.injective c k).1).elim
    · exact (ne (I.injective k c).1).elim
    · exact g.2 x y v e ((I.injective c k).2.symm ▸ d)

/-- 对任一宽度 k 取统一阈值。达到它可取两个不交 k 子集；
其中一侧若包含另一侧的单射，则该侧也达到 k。 -/
theorem md_width_threshold_l (h : M.Models ZF) {ω k : M.Domain}
    (hω : M.IsOmega ω) (hk : M.mem k ω) :
    ∃ d, M.mem d ω ∧
      (∀ X, M.CardinalLessOrEqual I d X → ∃ A B,
        M.MemberSubset A X ∧ M.MemberSubset B X ∧ M.IsDisjoint A B ∧
        M.CardinalLessOrEqual I k A ∧ M.CardinalLessOrEqual I k B) ∧
      ∀ X A B, M.IsUnionOfTwo X A B → M.CardinalLessOrEqual I d X →
        M.CardinalLessOrEqual I A B → M.CardinalLessOrEqual I B ω →
        M.CardinalLessOrEqual I k B := by
  let K := ZF.modelsKP h
  obtain ⟨z,hz,zw⟩ := hω.1.1
  obtain ⟨o,os,ow⟩ := hω.1.2 z zw
  have ne : z ≠ o := fun e => hz z (e.symm ▸ os.predecessor_mem)
  obtain ⟨t,ht⟩ := KP.exists_pair K z o
  have ft := md_fin_pair_l I h hω ht
  obtain ⟨D,dD⟩ := ZF.exists_cartesianProduct h I t k
  obtain ⟨n,nw,j⟩ := ZF.finite_product_l I h hω ft
    ⟨k,hk,ZF.exists_inclusionInjection h I (fun _ hx => hx)⟩ dD
  obtain ⟨d,ds,dw⟩ := hω.1.2 n nw
  refine ⟨d,dw,?_,?_⟩
  · intro X dx
    have inc := ZF.exists_inclusionInjection h I (fun x hx => (ds x).mpr (.inl hx))
    obtain ⟨F,f⟩ := md_le_trans_l I h (md_le_trans_l I h j inc) dx
    have row a (ha : M.mem a t) : ∃ S, M.MemberSubset S X ∧ M.CardinalLessOrEqual I k S ∧
        ∀ y, M.mem y S → ∃ p v, I.Codes p a v ∧ M.PairMember I p y F := by
      obtain ⟨R,r⟩ := ZF.exists_cartesianRow h I a k
      have sub : M.MemberSubset R D := fun p hp => by
        obtain ⟨v,vk,c⟩ := (r p).mp hp
        exact (dD p).mpr ⟨a,ha,v,vk,c⟩
      obtain ⟨G,g⟩ := ZF.exists_restriction h I F R
      have fn := g.isSetFunctionFromTo f.1 sub
      obtain ⟨S,s⟩ := ZF.exists_range_of_setFunction h I fn.1 fn.2.1
      have gh {x y} (xy : M.PairMember I x y G) := ((g.2 x y).mp xy).2
      have inj : M.IsSetInjectionFromTo I G R S := ⟨⟨fn.1,fn.2.1,fun x hx =>
        (fn.2.2 x hx).imp fun y hy => ⟨(s y).mpr ⟨x,hy.2⟩,hy.2⟩⟩,
        fun x y v hx hy => f.2 x y v (gh hx) (gh hy)⟩
      obtain ⟨_,b⟩ := ZF.equinumerous_cartesianRow h I r
      refine ⟨S,fun y hy => ((s y).mp hy).elim fun x xy => fn.output_mem_of_pairMember xy,
        md_le_trans_l I h ⟨_,b.1⟩ ⟨_,inj⟩,?_⟩
      intro y hy
      obtain ⟨p,py⟩ := (s y).mp hy
      obtain ⟨v,_,c⟩ := (r p).mp (fn.input_mem_of_pairMember py)
      exact ⟨p,v,c,gh py⟩
    obtain ⟨A,ax,ak,ar⟩ := row z ((ht z).mpr (.inl rfl))
    obtain ⟨B,bx,bk,br⟩ := row o ((ht o).mpr (.inr rfl))
    refine ⟨A,B,ax,bx,?_,ak,bk⟩
    rintro y ⟨ya,yb⟩
    obtain ⟨p,v,c,e⟩ := ar y ya
    obtain ⟨q,w,c',e'⟩ := br y yb
    exact ne (I.injective c ((f.2 p q y e e').symm ▸ c')).1
  · intro X A B u dx ab bw
    classical
    by_cases kb : M.CardinalLessOrEqual I k B
    · exact kb
    · have o := hω.isOrdinal K
      have kw := ZF.exists_inclusionInjection h I (o.transitive k hk)
      have bk := (ZF.bounded_compare_l I h o kw bw).resolve_left kb
      have xD := md_tag_sum_l I h ht ne dD u (md_le_trans_l I h ab bk) bk
      exact (md_nat_size_l I h hω d dw n ds.predecessor_mem
        (md_le_trans_l I h dx (md_le_trans_l I h xD j))).elim

end PseudocompactMAD
