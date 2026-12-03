import PseudocompactMAD.IncreasingFamily
import YesMetaZFC.SetTheory.RelationChain

/-! # 递增无界族的长间隙 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_nat_succ_le_l (K : M.Models KP) {ω i j n : M.Domain}
    (hω : M.IsOmega ω) (nw : M.mem n ω) (s : M.SuccessorOf j i)
    (in' : M.mem i n) : M.MemberSubset j n :=
  fun x xj => ((s x).mp xj).elim
    (fun xi => ((hω.isOrdinal K).mem nw).transitive i in' x xi)
    (fun e => (K.1.eq_of_same_members x i e).symm ▸ in')

set_predicate Md_nat_gap_d / md_nat_gap_m[𝒞] (f q i) in M using I :=
  ⟪∃ j x y v, Formula.satisfies_isSuccessor_iff(j,i) ∧
    Formula.satisfies_orderedPairMem_iff(i,x,q) ∧ Formula.satisfies_orderedPairMem_iff(j,y,q) ∧
    Formula.satisfies_orderedPairMem_iff(x,v,f) ∧ v ∈ y⟫

private set_predicate Md_iter_d / md_iter_m[𝒞] (ω e f a G) in M using I :=
  ⟪Md_nat_inc_d(ω,G) ∧ Formula.satisfies_orderedPairMem_iff(e,a,G) ∧
    ∀ i j x y, Formula.satisfies_isSuccessor_iff(j,i) → Formula.satisfies_orderedPairMem_iff(i,x,G) →
      Formula.satisfies_orderedPairMem_iff(j,y,G) → Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

private set_predicate Md_iter_diag_d / md_iter_diag_m[𝒞] (T i x) in M using I :=
  ⟪∃ G, Formula.satisfies_orderedPairMem_iff(i,G,T) ∧ Formula.satisfies_orderedPairMem_iff(i,x,G)⟫

private set_predicate Md_iter_le_d / md_iter_le_m[𝒞] (q G i) in M using I :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(i,x,q) →
      Formula.satisfies_orderedPairMem_iff(i,y,G) → x ⊆ y⟫

/-- 若每个 q 的长间隙都止于某个初段，实际对角迭代 n ↦ fⁿ(n) 就支配整个族。 -/
theorem md_gap_cof_l (Z : M.Models ZFC) {ω f Q : M.Domain} (hω : M.IsOmega ω)
    (f₀ : Md_nat_inc_d I ω f) (id_lt : ∀ i x, M.PairMember I i x f → M.mem i x)
    (q₀ : ∀ q, M.mem q Q → Md_nat_inc_d I ω q) (unbd : ¬ Md_bbound_d I ω Q) :
    ∃ q, M.mem q Q ∧ ∀ b, M.mem b ω → ∃ i, M.mem i ω ∧ M.mem b i ∧ Md_nat_gap_d I f q i := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨e,empty,ew⟩ := hω.1.1
  let φ : UnarySchema 3 := {code := closedₛ Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)}
  let η : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have read i x y : φ.denote ((η.push i).push x) y ↔ M.PairMember I x y f := by
    simp only [φ,schema_read,Formula.satisfies_orderedPairMem_iff I]
    rfl
  let ψ : BinarySchema 3 := {
    code := closedₛ md_iter_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push e).push f
  have it a G : ψ.denote ρ a G ↔ Md_iter_d I ω e f a G := readₛ md_iter_sat_l I h.1 ..
  obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z ψ ρ ω (by
    intro a aw
    obtain ⟨G,g,root,step⟩ := ZFC.indexed_choice_l I Z φ η hω aw (fun i x _ xw =>
      (f₀.1.2.2 x xw).imp fun y a => ⟨a.1,(read i x y).mpr a.2⟩)
    have next i j x y (ij : M.SuccessorOf j i) (ix : M.PairMember I i x G) (jy : M.PairMember I j y G) :=
      (read i x y).mp (step i j x y ij ix jy)
    let R : BinarySchema 0 := {code := closedₛ .mem (.bound 1) .newest}
    let σ : Env M 0 := ⟨Fin.elim0,fun _ => f⟩
    have sat x y : R.denote σ x y ↔ M.mem x y := by
      simp only [R,schema_read,Formula.satisfies_mem_iff]
      rfl
    have inc := ZF.rel_chain_l I h R σ hω g
      (fun x y z _ _ zw xy yz => (sat x z).mpr ((o.mem zw).transitive y ((sat y z).mp yz) x ((sat x y).mp xy)))
      (fun i j x y ij ix jy => (sat x y).mpr (id_lt x y (next i j x y ij ix jy)))
    exact ⟨G,(it a G).mpr ⟨⟨g,fun i j x y ij ix jy => (sat x y).mp (inc i j x y ij ix jy)⟩,
      root e empty,next⟩⟩)
  let ζ : BinarySchema 1 := {code := closedₛ md_iter_diag_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  have dg i x : ζ.denote ξ i x ↔ Md_iter_diag_d I T i x := readₛ md_iter_diag_sat_l I ..
  obtain ⟨H,Hf,rH⟩ := ZFC.uniformize_formula_l I Z ζ ξ (X := ω) (Y := ω) (by
    intro i iw
    obtain ⟨G,_,ig⟩ := t.2.2 i iw
    obtain ⟨x,xw,ix⟩ := ((it i G).mp (rt i G ig)).1.1.2.2 i iw
    exact ⟨x,xw,(dg i x).mpr ⟨G,ig,ix⟩⟩)
  apply Classical.byContradiction
  intro no
  apply unbd
  refine ⟨H,Hf,fun q qq => ?_⟩
  have qf := q₀ q qq
  obtain ⟨b,bw,cut⟩ : ∃ b, M.mem b ω ∧ ∀ i, M.mem i ω → M.mem b i → ¬ Md_nat_gap_d I f q i := by
    apply Classical.byContradiction
    intro hn
    exact no ⟨q,qq,fun b bw => by
      apply Classical.byContradiction
      intro hi
      exact hn ⟨b,bw,fun i iw bi gap => hi ⟨i,iw,bi,gap⟩⟩⟩
  obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
  obtain ⟨a,aw,sa⟩ := qf.1.2.2 s sw
  obtain ⟨m,mw,_,am,_⟩ := md_omega_max_l K hω sw aw
  refine ⟨m,mw,fun n nw mn x y nx ny => ?_⟩
  obtain ⟨G,ng,ny'⟩ := (dg n y).mp (rH n y ny)
  obtain ⟨g,en,step⟩ := (it n G).mp (rt n G ng)
  have an : M.MemberSubset a n := fun z za => (o.mem nw).transitive m mn z (am z za)
  let χ : UnarySchema 2 := {code := closedₛ md_iter_le_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ε := (⟨fun _ => q,fun _ => q⟩ : Env M 1).push G
  have cmp i : χ.denote ε i ↔ Md_iter_le_d I q G i := readₛ md_iter_le_sat_l I ..
  have all : ∀ i, M.mem i ω → Md_iter_le_d I q G i := by
    apply hω.induction
    · obtain ⟨A,aA⟩ := ZF.separation_exists_d h χ ε ω
      exact ⟨A,fun i => (aA i).trans (and_congr_right fun _ => cmp i)⟩
    · intro z hz u v zu zv
      have zv' := g.1.1.2 z n v ((K.1.eq_of_same_members e z (fun t => ⟨(empty t).elim,(hz t).elim⟩)) ▸ en) zv
      exact zv' ▸ fun t tu => an t (md_nat_inc_le_l I K hω qf (fun r rz => (hz r rz).elim) zu sa t tu)
    · intro i iw ih j ij u v ju jv
      by_cases is' : M.mem i s
      · have nv := md_nat_inc_le_l I K hω g (fun r re => (empty r re).elim) en jv
        exact fun r ru => nv r (an r (md_nat_inc_le_l I K hω qf
          (md_nat_succ_le_l K hω sw ij is') ju sa r ru))
      · obtain ⟨p,pw,ip⟩ := qf.1.2.2 i iw
        obtain ⟨r,_,ir⟩ := g.1.2.2 i iw
        obtain ⟨t,tw,pt⟩ := f₀.1.2.2 p pw
        have bi : M.mem b i := by
          apply Classical.byContradiction
          intro nbi
          exact is' (md_mem_succ_l K hω iw bw bs nbi)
        have ut := md_ord_le_l o (qf.1.output_mem_of_pairMember ju) tw
          (fun tu => cut i iw bi ⟨j,p,u,t,ij,ip,ju,pt,tu⟩)
        have tv := md_nat_inc_le_l I K hω f₀ (ih p r ip ir) pt (step i j r v ij ir jv)
        exact fun z zu => tv z (ut z zu)
  exact all n nw x y nx ny'

end PseudocompactMAD
