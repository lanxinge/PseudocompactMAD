import PseudocompactMAD.StageTree

/-! # 把新节点上的分裂登记到永久图 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_pair_union_l {J F G x y : M.Domain} (u : M.IsUnionOfTwo J F G) :
    M.PairMember I x y J ↔ M.PairMember I x y F ∨ M.PairMember I x y G := by
  constructor
  · rintro ⟨p,c,pj⟩
    exact ((u p).mp pj).elim (fun h => .inl ⟨p,c,h⟩) (fun h => .inr ⟨p,c,h⟩)
  · rintro (⟨p,c,pf⟩ | ⟨p,c,pg⟩)
    · exact ⟨p,c,(u p).mpr (.inl pf)⟩
    · exact ⟨p,c,(u p).mpr (.inr pg)⟩

theorem md_fn_union_l {J F G : M.Domain} (u : M.IsUnionOfTwo J F G)
    (f : M.IsSetFunction I F) (g : M.IsSetFunction I G)
    (agree : ∀ x y z, M.PairMember I x y F → M.PairMember I x z G → y = z) :
    M.IsSetFunction I J := by
  refine ⟨fun p pp => ((u p).mp pp).elim (f.1 p) (g.1 p),fun x y z xy xz => ?_⟩
  rcases (md_pair_union_l I u).mp xy with a | a <;> rcases (md_pair_union_l I u).mp xz with b | b
  · exact f.2 x y z a b
  · exact agree x y z a b
  · exact (agree x z y b a).symm
  · exact g.2 x y z a b

/-- 在给定定义域以外添上一条边。 -/
theorem md_fn_add_l (K : M.Models KP) {F D A x y : M.Domain} (f : M.IsSetFunction I F)
    (d : M.IsDomainOf I D F) (xd : ¬ M.mem x D) (a : ∀ p, M.mem p A ↔ M.mem p D ∨ p = x) :
    ∃ G, M.IsSetFunction I G ∧ M.IsDomainOf I A G ∧ M.MemberSubset F G ∧
      ∀ p q, M.PairMember I p q G ↔ M.PairMember I p q F ∨ (p = x ∧ q = y) := by
  obtain ⟨e,c⟩ := I.total x y
  obtain ⟨G,g⟩ := KP.exists_insert K F e
  have read p q : M.PairMember I p q G ↔ M.PairMember I p q F ∨ (p = x ∧ q = y) := by
    constructor
    · rintro ⟨r,cc,rg⟩
      rcases (g r).mp rg with rf | eq
      · exact .inl ⟨r,cc,rf⟩
      · exact .inr (I.injective (eq ▸ cc) c)
    · rintro (⟨r,c,rf⟩ | ⟨rfl,rfl⟩)
      · exact ⟨r,c,(g r).mpr (.inl rf)⟩
      · exact ⟨e,c,(g e).mpr (.inr rfl)⟩
  refine ⟨G,⟨fun r rg => ((g r).mp rg).elim (f.1 r) (fun h => ⟨x,y,h.symm ▸ c⟩),?_⟩,
    ?_,fun r rf => (g r).mpr (.inl rf),read⟩
  · intro p q u pq pu
    rcases (read p q).mp pq with pq | ⟨rfl,rfl⟩ <;> rcases (read _ u).mp pu with pu | ⟨e,h⟩
    · exact f.2 p q u pq pu
    · exact (xd ((d x).mpr ⟨q,e ▸ pq⟩)).elim
    · exact (xd ((d _).mpr ⟨u,pu⟩)).elim
    · exact h.symm
  · intro p
    refine (a p).trans ⟨?_,?_⟩
    · rintro (pd | rfl)
      · exact ((d p).mp pd).imp fun q pq => (read p q).mpr (.inl pq)
      · exact ⟨y,(read _ y).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨q,pq⟩
      exact ((read p q).mp pq).elim (fun pq => .inl ((d p).mpr ⟨q,pq⟩)) (fun eq => .inr eq.1)

private set_predicate Md_split_free_d / md_split_free_m[𝒞] (N p) in M using I :=
  ⟪¬ ∃ U, Formula.satisfies_orderedPairMem_iff(p, U, N)⟫

/-- 在扩大后的树上沿用临时图，只对新可调节点采用已构造的自选分裂。 -/
theorem md_perm_extend_l (h : M.Models ZF) {ω κ B F T G S W N : M.Domain}
    (g : Md_perm_d I ω B F T G) (s : Md_temp_d I ω κ B F G S)
    (tw : M.MemberSubset T W) (w : Md_tree_d I κ B W) (n : M.IsSetFunction I N)
    (fresh : ∀ p U, M.PairMember I p U N → M.mem p W ∧ ¬ M.mem p T ∧ M.MemberSubset U ω ∧
      ∃ α, M.IsSetFunctionFromTo I p α B ∧ ¬ Md_fixed_level_d I ω α) :
    ∃ H, Md_perm_d I ω B F W H ∧ M.MemberSubset G H ∧
      ∀ p U, M.PairMember I p U H ↔
        (M.mem p W ∧ (∀ V, ¬ M.PairMember I p V N) ∧ M.PairMember I p U S) ∨ M.PairMember I p U N := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_split_free_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => N,fun _ => N⟩
  have sat p : φ.denote η p ↔ Md_split_free_d I N p := readₛ md_split_free_sat_l I ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η W
  have read p : M.mem p D ↔ M.mem p W ∧ (∀ U, ¬ M.PairMember I p U N) :=
    (d p).trans (and_congr_right fun _ => (sat p).trans
      ⟨fun no U pu => no ⟨U,pu⟩,fun a ⟨U,pu⟩ => a U pu⟩)
  obtain ⟨R,r⟩ := ZF.exists_restriction h I S D
  obtain ⟨H,u⟩ := KP.exists_unionOfTwo K R N
  have hr p U := (md_pair_union_l I u (x := p) (y := U)).trans
    (or_congr ((r.2 p U).trans ((and_congr_left fun _ => read p).trans and_assoc)) Iff.rfl)
  have hf := md_fn_union_l I u (r.isSetFunction s.graph) n (fun p U V pu pv =>
    (((read p).mp ((r.2 p U).mp pu).1).2 V pv).elim)
  refine ⟨H,⟨hf,?_,?_,?_⟩,?_,hr⟩
  · intro p
    constructor
    · intro pw
      classical
      by_cases hit : ∃ U, M.PairMember I p U N
      · exact hit.imp fun U pu => (hr p U).mpr (.inr pu)
      · obtain ⟨α,ak,fp⟩ := w.2 p pw
        exact (s.total α ak p fp).imp fun U pu => (hr p U).mpr (.inl ⟨pw,fun V pv => hit ⟨V,pv⟩,pu⟩)
    · rintro ⟨U,pu⟩
      exact ((hr p U).mp pu).elim And.left (fun h => (fresh p U h).1)
  · exact fun p U pu => ((hr p U).mp pu).elim (fun h => s.natural p U h.2.2) (fun h => (fresh p U h).2.2.1)
  · intro α p U fp fix pu
    rcases (hr p U).mp pu with ⟨_,_,a⟩ | a
    · exact s.fixed α p U fp fix a
    · obtain ⟨β,fq,nf⟩ := (fresh p U a).2.2.2
      exact (nf ((md_fn_domain_eq_l I h.1 fp.2.1 fq.2.1) ▸ fix)).elim
  · intro x xg
    obtain ⟨p,U,c⟩ := g.graph.1 x xg
    have pu : M.PairMember I p U G := ⟨x,c,xg⟩
    have pt := (g.domain p).mpr ⟨U,pu⟩
    obtain ⟨y,c',yh⟩ := (hr p U).mpr (.inl ⟨tw p pt,fun V pv => (fresh p V pv).2.1 pt,md_pair_mono_l I s.sub pu⟩)
    exact I.unique c c' ▸ yh

end PseudocompactMAD
