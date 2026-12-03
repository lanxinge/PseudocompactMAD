import PseudocompactMAD.SplittingCofinality
import PseudocompactMAD.FiniteRowOrder
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Extraction H 的块内位置表与两次共同不分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_chart_entry_d / md_chart_entry_m[𝒞] (ω C Q n f) in M using I :=
  ⟪∃ V X k, Formula.satisfies_orderedPairMem_iff(n,V,C) ∧ Md_cell_d(Q,V,X) ∧ k ∈ ω ∧
    Formula.satisfies_isBijectionFromTo_iff(f,k,X) ∧
    ∀ i j x y, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,x,f) →
      Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫

set_predicate Md_chart_at_d / md_chart_at_m[𝒞] (G n j x) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(n,f,G) ∧ Formula.satisfies_orderedPairMem_iff(j,x,f)⟫

structure Md_chart_d (ω C Q J G : M.Domain) : Prop where
  row : M.IsSetFunction I G
  read : ∀ n f, M.PairMember I n f G → Md_chart_entry_d I ω C Q n f
  grow : ∀ j, M.mem j ω → ∃ b, M.mem b ω ∧
    ∀ n, M.mem n J → M.mem b n → ∃ x, Md_chart_at_d I G n j x

theorem md_chart_point_l (K : M.Models KP) {ω C Q J G n j x : M.Domain}
    (hω : M.IsOmega ω) (g : Md_chart_d I ω C Q J G) (pos : Md_chart_at_d I G n j x) :
    M.mem j ω ∧ M.mem x Q ∧ ∃ V, M.PairMember I n V C ∧ M.mem x V := by
  obtain ⟨f,nf,jx⟩ := pos
  obtain ⟨V,X,k,nv,c,kw,b, _⟩ := g.read n f nf
  obtain ⟨xq,xv⟩ := (c x).mp (b.1.1.output_mem_of_pairMember jx)
  exact ⟨hω.transitive K k kw j (b.1.1.input_mem_of_pairMember jx),xq,V,nv,xv⟩

theorem md_chart_eq_l {ω C Q J G n i j x y : M.Domain}
    (g : Md_chart_d I ω C Q J G) (a : Md_chart_at_d I G n i x) (b : Md_chart_at_d I G n j y) :
    i = j ↔ x = y := by
  obtain ⟨f,nf,ix⟩ := a
  obtain ⟨p,np,jy⟩ := b
  have eq := g.row.2 n f p nf np
  subst p
  obtain ⟨_,_,_,_,_,_,f,_⟩ := g.read n f nf
  exact ⟨fun ij => f.1.1.1.2 j x y (ij ▸ ix) jy,fun xy => f.1.2 i j y (xy ▸ ix) jy⟩

theorem md_chart_l (Z : M.Models ZFC) {ω C Q : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (q : Md_fat_d I ω C Q) :
    ∃ J G, Md_cof_d ω J ∧ Md_chart_d I ω C Q J G := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨J,j,grow⟩ := md_fat_grow_l I Z hω c q
  let φ : BinarySchema 3 := {code := closedₛ md_chart_entry_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push Q
  have sat n f : φ.denote η n f ↔ Md_chart_entry_d I ω C Q n f := readₛ md_chart_entry_sat_l I h.1 ..
  obtain ⟨_,G,g,read⟩ := ZFC.collect_choice_l I Z φ η J (by
    intro n nj
    obtain ⟨V,nv⟩ := (c.domain n).mp (j.1 n nj)
    obtain ⟨X,x⟩ := KP.intersection_exists_d K Q V
    have xv : M.MemberSubset X V := fun t tx => ((x t).mp tx).2
    have v := c.block n V nv
    obtain ⟨k,f,kw,b,inc⟩ := md_fin_ord_enum_l I h hω (fun t tx => v.1 t (xv t tx))
      (ZF.finite_subset_l I h v.2.1 xv)
    exact ⟨f,(sat n f).mpr ⟨V,X,k,nv,x,kw,b,inc⟩⟩)
  refine ⟨J,G,j,⟨g.1,fun n f nf => (sat n f).mp (read n f nf),?_⟩⟩
  intro i iw
  obtain ⟨s,is,sw⟩ := hω.1.2 i iw
  obtain ⟨b,bw,tail⟩ := grow s sw
  refine ⟨b,bw,fun n nj bn => ?_⟩
  obtain ⟨f,_,nf⟩ := g.2.2 n nj
  obtain ⟨V,X,k,nv,x,kw,bij,_⟩ := (sat n f).mp (read n f nf)
  have wid := (md_width_cell_l I h.1 c.graph nv x).mp (tail n nj bn)
  have sk := md_le_trans_l I h wid ((show M.Equinumerous I k X from ⟨f,bij⟩).symm h I |>.imp fun _ a => a.1)
  have ik : M.mem i k := Classical.byContradiction fun no =>
    md_nat_size_l I h hω s sw i is.predecessor_mem
      (md_le_trans_l I h sk (ZF.exists_inclusionInjection h I (md_ord_le_l o kw iw no)))
  exact (bij.1.1.2.2 i ik).imp fun x a => ⟨f,nf,a.2⟩

private set_predicate Md_chart_test_d / md_chart_test_m[𝒞] (G d j n) in M using I :=
  ⟪∃ x ∈ d, Md_chart_at_d(G,n,j,x)⟫

private set_predicate Md_chart_test_set_d / md_chart_test_set_m[𝒞] (ω G p A) in M using I :=
  ⟪∃ d j, OrderedPairConvention.Interpretation.satisfies_code_iff(p,d,j) ∧
    ∀ n, n ∈ A ↔ n ∈ ω ∧ Md_chart_test_d(G,d,j,n)⟫

set_predicate Md_chart_eps_d / md_chart_eps_m[𝒞] (ω M₀ G d j) in M using I :=
  ⟪∃ b ∈ ω, ∀ n ∈ M₀, b ∈ n → Md_chart_test_d(G,d,j,n)⟫

set_predicate Md_chart_stable_d / md_chart_stable_m[𝒞] (ω M₀ G d j b) in M using I :=
  ⟪∀ n ∈ M₀, b ∈ n → ∃ x, Md_chart_at_d(G,n,j,x) ∧ (x ∈ d ↔ Md_chart_eps_d(ω,M₀,G,d,j))⟫

/-- 第一次共同不分裂固定每个 (集合, 位置) 的极限值；缺位只发生在各自的有限前段。 -/
private theorem md_chart_indices_l (Z : M.Models ZFC) {ω s C Q J G D : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) (ws : M.mem ω s)
    (small : M.CardinalLess I D s) (j : Md_cof_d ω J) (g : Md_chart_d I ω C Q J G) :
    ∃ A, Md_cof_d ω A ∧ M.MemberSubset A J ∧
      ∀ d, M.mem d D → ∀ i, M.mem i ω → ∃ b, M.mem b ω ∧ Md_chart_stable_d I ω A G d i b := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨μ,ms,dm⟩ := ZF.ordinal_small_bound_l I h sn.1.1 small
  obtain ⟨κ,ks,kc,mk,wk⟩ := ZF.common_cardinal_l I h sn.1.1 ws ms ws
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I D ω
  have ps : M.CardinalLessOrEqual I P κ :=
    ZF.infinite_product_l I h hω kc (md_le_trans_l I h dm mk) wk p
  let φ : BinarySchema 2 := {code := closedₛ md_chart_test_set_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push G
  have sat p A : φ.denote η p A ↔ Md_chart_test_set_d I ω G p A := readₛ md_chart_test_set_sat_l I ..
  obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z φ η P (by
    intro a ap
    obtain ⟨d,_,i,_,tag⟩ := (p a).mp ap
    let ψ : UnarySchema 3 := {code := closedₛ md_chart_test_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ := ((⟨fun _ => G,fun _ => G⟩ : Env M 1).push d).push i
    have test n : ψ.denote ρ n ↔ Md_chart_test_d I G d i n := readₛ md_chart_test_sat_l I ..
    obtain ⟨A,aA⟩ := ZF.separation_exists_d h ψ ρ ω
    exact ⟨A,(sat a A).mpr ⟨d,i,tag,fun n => (aA n).trans (and_congr_right fun _ => test n)⟩⟩)
  obtain ⟨F,f,fs⟩ := md_range_card_l I Z t.1 t.2.1
  obtain ⟨A,aj,co,unsplit⟩ := md_relative_unsplit_l I Z hω sn
    (md_small_by_l I h sn.1 ks (md_le_trans_l I h fs ps)) j
  refine ⟨A,co,aj,fun d dd i iw => ?_⟩
  obtain ⟨p',tag⟩ := I.total d i
  obtain ⟨B,_,pb⟩ := t.2.2 p' ((p p').mpr ⟨d,dd,i,iw,tag⟩)
  obtain ⟨d',i',tag',test⟩ := (sat p' B).mp (rt p' B pb)
  obtain ⟨rfl,rfl⟩ := I.injective tag tag'
  have un := unsplit B ((f B).mpr ⟨p',pb⟩)
  obtain ⟨w,ww,wide⟩ := g.grow i iw
  rcases un with ⟨a,aw,ins⟩ | ⟨a,aw,out⟩
  · have yes : ∀ n, M.mem n A → M.mem a n → Md_chart_test_d I G d i n := fun n na an =>
      ((test n).mp (ins n na (md_nat_asymm_l K hω (co.1 n na) an))).2
    exact ⟨a,aw,fun n na an => (yes n na an).imp fun x hx => ⟨hx.2,⟨fun _ => ⟨a,aw,yes⟩,fun _ => hx.1⟩⟩⟩
  · have eps : ¬ Md_chart_eps_d I ω A G d i := by
      rintro ⟨b,bw,yes⟩
      obtain ⟨m,mw,_,_,top⟩ := md_omega_max_l K hω aw bw
      obtain ⟨n,na,mn⟩ := co.2 m mw
      obtain ⟨an,bn⟩ := top n (co.1 n na) mn
      exact md_nat_asymm_l K hω (co.1 n na) an (out n na ((test n).mpr ⟨co.1 n na,yes n na bn⟩))
    obtain ⟨b,bw,_,_,top⟩ := md_omega_max_l K hω aw ww
    refine ⟨b,bw,fun n na bn => ?_⟩
    obtain ⟨an,wn⟩ := top n (co.1 n na) bn
    obtain ⟨x,nx⟩ := wide n (aj n na) wn
    exact ⟨x,nx,⟨fun xd => (md_nat_asymm_l K hω (co.1 n na) an
      (out n na ((test n).mpr ⟨co.1 n na,x,xd,nx⟩))).elim,fun yes => (eps yes).elim⟩⟩

private set_predicate Md_eps_set_d / md_eps_set_m[𝒞] (ω A G d B) in M using I :=
  ⟪∀ j, j ∈ B ↔ j ∈ ω ∧ Md_chart_eps_d(ω,A,G,d,j)⟫

/-- 第二次共同不分裂使每个集合的极限值沿同一位置子集最终恒定。 -/
theorem md_chart_hom_l (Z : M.Models ZFC) {ω s C Q J G D : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) (ws : M.mem ω s)
    (small : M.CardinalLess I D s) (j : Md_cof_d ω J) (g : Md_chart_d I ω C Q J G) :
    ∃ A L, Md_cof_d ω A ∧ M.MemberSubset A J ∧ Md_cof_d ω L ∧
      (∀ d, M.mem d D → ∀ i, M.mem i ω → ∃ b, M.mem b ω ∧ Md_chart_stable_d I ω A G d i b) ∧
      ∀ d, M.mem d D → ∃ b, M.mem b ω ∧
        ((∀ i, M.mem i L → M.mem b i → Md_chart_eps_d I ω A G d i) ∨
          ∀ i, M.mem i L → M.mem b i → ¬ Md_chart_eps_d I ω A G d i) := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨A,a,aj,stable⟩ := md_chart_indices_l I Z hω sn ws small j g
  let φ : BinarySchema 3 := {code := closedₛ md_eps_set_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push G
  have sat d B : φ.denote η d B ↔ Md_eps_set_d I ω A G d B := readₛ md_eps_set_sat_l I ..
  obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro d dd
    let ψ : UnarySchema 4 := {
      code := closedₛ md_chart_eps_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have eps i : ψ.denote (η.push d) i ↔ Md_chart_eps_d I ω A G d i := readₛ md_chart_eps_sat_l I ..
    obtain ⟨B,b⟩ := ZF.separation_exists_d h ψ (η.push d) ω
    exact ⟨B,(sat d B).mpr fun i => (b i).trans (and_congr_right fun _ => eps i)⟩)
  obtain ⟨F,f,fd⟩ := md_range_card_l I Z t.1 t.2.1
  have fs : M.CardinalLess I F s := ⟨md_le_trans_l I h fd small.1,fun eq => small.2
    (ZF.equinumerous_of_cardinalLessOrEqual h I small.1 (md_le_trans_l I h ((eq.symm h I).imp fun _ b => b.1) fd))⟩
  obtain ⟨L,l,un⟩ := md_small_unsplit_l I h hω sn fs (fun B bf => ((f B).mp bf).elim fun d db i ib =>
    (((sat d B).mp (rt d B db) i).mp ib).1)
  refine ⟨A,L,a,aj,l,stable,fun d dd => ?_⟩
  obtain ⟨B,_,db⟩ := t.2.2 d dd
  have b' := (sat d B).mp (rt d B db)
  rcases un B ((f B).mpr ⟨d,db⟩) with ⟨b,bw,yes⟩ | ⟨b,bw,no⟩
  · exact ⟨b,bw,.inl (fun i il bi => ((b' i).mp (yes i il (md_nat_asymm_l K hω (l.1 i il) bi))).2)⟩
  · exact ⟨b,bw,.inr (fun i il bi eps => md_nat_asymm_l K hω (l.1 i il) bi (no i il ((b' i).mpr ⟨l.1 i il,eps⟩)))⟩

end PseudocompactMAD
