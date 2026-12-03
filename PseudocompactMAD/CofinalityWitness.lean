import PseudocompactMAD.Transfinite
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! # 从任意共尾函数的最小长度取得实际共尾度 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_cof_map_d / md_cof_map_m[𝒞] (α i) in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,i,α) ∧
    ∀ b ∈ α, ∃ j y, Formula.satisfies_orderedPairMem_iff(j,y,f) ∧ b ∈ y⟫

private set_predicate Md_cof_step_d / md_cof_step_m[𝒞] (α f H y) in M using I :=
  ⟪y ∈ α ∧ ∃ i x, Formula.satisfies_isSequenceOfLength_iff(H,i) ∧
    Formula.satisfies_orderedPairMem_iff(i,x,f) ∧ x ∈ y ∧
    ∀ j v, Formula.satisfies_orderedPairMem_iff(j,v,H) → v ∈ y⟫

theorem md_cofinality_exists_l (Z : M.Models ZFC) {ω α : M.Domain}
    (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal α) : ∃ χ, M.IsCofinality I χ α := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := lim.1
  have upto {i} (p : M.HasCofinalOrdinalSequence I i α) : Md_cof_map_d I α i := by
    obtain ⟨F,f⟩ := p
    exact ⟨F,f.isSetFunctionFromTo,fun b ba => by
      obtain ⟨R,r,u⟩ := f.isLimit.2.2
      obtain ⟨y,yr,by'⟩ := (u b).mp ba
      exact ((r y).mp yr).imp fun j jy => ⟨y,jy,by'⟩⟩
  obtain ⟨β,ab⟩ := KP.exists_successor K α
  have bo := KP.successor_isOrdinal K o ab
  let φ : UnarySchema 1 := {code := closedₛ md_cof_map_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => α,fun _ => α⟩
  have sat i : φ.denote η i ↔ Md_cof_map_d I α i := readₛ md_cof_map_sat_l I h.1 ..
  obtain ⟨χ,χb,⟨f,ff,fc⟩,least⟩ := md_least_by_l h bo φ η sat
    ⟨α,ab.predecessor_mem,upto (lim.hasCofinalOrdinalSequence_self h I)⟩
  have co := bo.mem χb
  have card : M.IsCardinal I χ := ⟨co,fun i ic ⟨g,gg⟩ => by
    obtain ⟨F,Ff,comp⟩ := ZF.exists_compositionFunction h I gg.1.1 ff
    refine least i ic ⟨F,Ff,fun b ba => ?_⟩
    obtain ⟨j,y,jy,by'⟩ := fc b ba
    obtain ⟨k,ki,kj⟩ := gg.2 j (ff.input_mem_of_pairMember jy)
    exact ⟨k,y,(comp k y).mpr ⟨ki,j,kj,jy⟩,by'⟩⟩
  let ψ : BinarySchema 2 := {code := closedₛ md_cof_step_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := η.push f
  have step H y : ψ.denote ξ H y ↔ Md_cof_step_d I α f H y := readₛ md_cof_step_sat_l I h.1 ..
  have value {H i j y} (r : M.IsRecursiveSequence I (ψ.denote ξ) H i) (jy : M.PairMember I j y H) : M.mem y α := by
    obtain ⟨G,_,v⟩ := r.2 j ((r.1.2.2 j).mpr ⟨y,jy⟩) y jy
    exact ((step G y).mp v).1
  obtain ⟨G,g⟩ := ZFC.transfinite_dependent_choice_l I Z hω co ψ ξ (by
    intro i H ic r
    have Hf : M.IsSetFunctionFromTo I H i α :=
      ⟨r.1.2.1,r.1.2.2,fun j ji => ((r.1.2.2 j).mp ji).imp fun y jy => ⟨value r jy,jy⟩⟩
    obtain ⟨b,ba,cut⟩ : ∃ b, M.mem b α ∧ ¬ ∃ j y, M.PairMember I j y H ∧ M.mem b y := by
      exact Classical.byContradiction fun none => least i ic ⟨H,Hf,fun b ba => Classical.byContradiction
        fun e => none ⟨b,ba,e⟩⟩
    obtain ⟨x,xa,ix⟩ := ff.2.2 i ic
    obtain ⟨y,ya,by',xy⟩ : ∃ y, M.mem y α ∧ M.mem b y ∧ M.mem x y := by
      rcases o.wellOrder.linear.compare b ba x xa with e | bx | xb
      · exact (lim.2.2 x xa).imp fun y a => ⟨a.1,(h.1.eq_of_same_members b x e).symm ▸ a.2,a.2⟩
      · exact (lim.2.2 x xa).imp fun y a => ⟨a.1,(o.mem a.1).transitive x a.2 b bx,a.2⟩
      · exact (lim.2.2 b ba).imp fun y a => ⟨a.1,a.2,(o.mem a.1).transitive b a.2 x xb⟩
    refine ⟨y,(step H y).mpr ⟨ya,i,x,r.1,ix,xy,fun j v jv => ?_⟩⟩
    rcases o.wellOrder.linear.compare v (value r jv) b ba with e | vb | bv
    · exact (h.1.eq_of_same_members v b e).symm ▸ by'
    · exact (o.mem ya).transitive b by' v vb
    · exact (cut ⟨j,v,jv,bv⟩).elim)
  have after {i y} (iy : M.PairMember I i y G) :
      (∀ x, M.PairMember I i x f → M.mem x y) ∧
      ∀ j v, M.mem j i → M.PairMember I j v G → M.mem v y := by
    have ic := (g.1.2.2 i).mpr ⟨y,iy⟩
    obtain ⟨H,r,hy⟩ := g.2 i ic y iy
    obtain ⟨_,j,x,hg,jx,xy,c⟩ := (step H y).mp hy
    have eq := hg.2.2.eq h.1 (g.1.restriction ic r).2.2
    subst j
    exact ⟨fun x' ix => (ff.1.2 i x x' jx ix) ▸ xy,fun j v ji jv => c j v ((r.2 j v).mpr ⟨ji,jv⟩)⟩
  have ord : M.IsOrdinalValuedSequence I G χ := ⟨g.1,fun _ _ y iy => o.mem (value g iy)⟩
  obtain ⟨R,r⟩ := ZF.exists_range_of_setFunction h I g.1.2.1 g.1.2.2
  refine ⟨χ,card,⟨G,lim,⟨ord,fun i _ j _ ij x y ix jy => (after jy).2 i x ij ix⟩,
    ⟨o,ord,R,r,?_⟩,fun _ _ _ iy => value g iy⟩,?_⟩
  · intro b
    refine ⟨?_,fun ⟨y,yr,by'⟩ => ((r y).mp yr).elim fun i iy => o.transitive y (value g iy) b by'⟩
    intro ba
    obtain ⟨i,x,ix,bx⟩ := fc b ba
    obtain ⟨y,iy⟩ := (g.1.2.2 i).mp (ff.input_mem_of_pairMember ix)
    exact ⟨y,(r y).mpr ⟨i,iy⟩,(o.mem (value g iy)).transitive x ((after iy).1 x ix) b bx⟩
  · intro i has
    obtain ⟨F,Ff⟩ := has
    rcases co.trichotomy h.1 Ff.isIncreasing.1.1.1 (KP.difference_exists_d K)
      (KP.intersection_exists_d K χ i) with eq | ci | ic
    · exact .inl (h.1.eq_of_same_members χ i eq)
    · exact .inr ci
    · exact (least i ic (upto ⟨F,Ff⟩)).elim

/-- 无限基数排除严格的 ω 共尾列后，其实际共尾度大于 ω。 -/
theorem md_uncountable_cf_l (Z : M.Models ZFC) {ω κ : M.Domain}
    (hω : M.IsOmega ω) (c : M.IsCardinal I κ) (wκ : M.MemberSubset ω κ)
    (no : ¬ M.HasCofinalOrdinalSequence I ω κ) :
    ∃ χ, M.IsCofinality I χ κ ∧ M.mem ω χ ∧ M.IsUncountableCardinal I ω κ := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω)
    ⟨c,ZF.exists_inclusionInjection h I wκ⟩
  obtain ⟨χ,cf⟩ := md_cofinality_exists_l I Z hω lim
  have wc : M.mem ω χ := by
    obtain ⟨G,g⟩ := cf.hasCofinalSequence
    have L := g.length_isLimitOrdinal h
    rcases o.trichotomy h.1 L.1 (KP.difference_exists_d K) (KP.intersection_exists_d K ω χ) with eq | wc | cw
    · exact (no ((h.1.eq_of_same_members ω χ eq).symm ▸ cf.hasCofinalSequence)).elim
    · exact wc
    · exact (KP.mem_irrefl_d K χ (hω.subset_limitOrdinal K L χ cw)).elim
  exact ⟨χ,cf,wc,c,(cf.minimal (lim.hasCofinalOrdinalSequence_self h I)).elim
    (fun e => e ▸ wc) (fun ck => c.1.transitive χ ck ω wc)⟩

end PseudocompactMAD
