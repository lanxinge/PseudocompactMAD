import PseudocompactMAD.LeastCardinal
import PseudocompactMAD.IncreasingFamily
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

/-! # 分裂数与界数的实际见证 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_even_range_d / md_even_range_m[𝒞] (ω e x) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(i,x,e) ∧ Gm_even_d(ω,i)⟫

include I in
/-- 每个共尾子集沿递增编号按奇偶分裂。 -/
private theorem md_cof_splits_l (h : M.Models ZF) {ω Y : M.Domain}
    (hω : M.IsOmega ω) (y : Md_cof_d ω Y) : ∃ U, Md_cof_d ω U ∧ Md_splits_d ω Y U := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨e,f,co⟩ := md_cof_enum_l I h hω y
  let φ : UnarySchema 2 := {code := closedₛ md_even_range_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push e
  have sat x : φ.denote η x ↔ Md_even_range_d I ω e x := readₛ md_even_range_sat_l I h.1 ..
  obtain ⟨U,u⟩ := ZF.separation_exists_d h φ η Y
  have read {i x} (ix : M.PairMember I i x e) : M.mem x U ↔ Gm_even_d I ω i := by
    refine ⟨fun xu => ?_,fun si => (u x).mpr ⟨f.output_mem_of_pairMember ix,(sat x).mpr ⟨i,ix,si⟩⟩⟩
    obtain ⟨j,jx,sj⟩ := (sat x).mp ((u x).mp xu).2
    exact ((co.isSetInjectionFromTo h I).2 j i x jx ix) ▸ sj
  have above (b : M.Domain) (bw : M.mem b ω) :
      (∃ x, M.mem x Y ∧ M.mem b x ∧ M.mem x U) ∧
      ∃ x, M.mem x Y ∧ M.mem b x ∧ ¬ M.mem x U := by
    obtain ⟨R,r,ur⟩ := co.isLimit.2.2
    obtain ⟨x,xr,bx⟩ := (ur b).mp bw
    obtain ⟨i,ix⟩ := (r x).mp xr
    have iw := f.input_mem_of_pairMember ix
    obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
    obtain ⟨z,zy,jz⟩ := f.2.2 j jw
    have xy := co.isIncreasing.2 i iw j jw ij.predecessor_mem x z ix jz
    have bz := (o.mem (y.1 z zy)).transitive x xy b bx
    have next := gm_even_successor_l I h hω iw ij
    classical
    by_cases si : Gm_even_d I ω i
    · exact ⟨⟨x,f.output_mem_of_pairMember ix,bx,(read ix).mpr si⟩,
        ⟨z,zy,bz,fun zu => (next.mp ((read jz).mp zu)) si⟩⟩
    · exact ⟨⟨z,zy,bz,(read jz).mpr (next.mpr si)⟩,
        ⟨x,f.output_mem_of_pairMember ix,bx,fun xu => si ((read ix).mp xu)⟩⟩
  exact ⟨U,⟨fun x xu => y.1 x ((u x).mp xu).1,fun b bw =>
      (above b bw).1.imp fun x a => ⟨a.2.2,a.2.1⟩⟩,
    ⟨fun b bw => (above b bw).1,fun b bw => (above b bw).2⟩⟩

theorem md_snumber_exists_l (Z : M.Models ZFC) {ω : M.Domain}
    (hω : M.IsOmega ω) : ∃ s, Md_snumber_d I ω s := by
  let h := ZFC.models_zf_l Z
  let φ : UnarySchema 1 := {code := closedₛ md_sfamily_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat F : φ.denote η F ↔ Md_sfamily_d ω F := readₛ md_sfamily_sat_l ..
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  obtain ⟨A,a⟩ := md_cof_filter_l h ω P
  have split : Md_sfamily_d ω A := ⟨fun U u => ((a U).mp u).2,fun Y y =>
    (md_cof_splits_l I h hω y).imp fun U h => ⟨(a U).mpr ⟨(p U).mpr h.1.1,h.1⟩,h.2⟩⟩
  obtain ⟨s,sc,⟨F,f,fs⟩,min⟩ := md_least_card_l I Z φ η ⟨A,(sat A).mpr split⟩
  exact ⟨s,sc,⟨F,(sat F).mp f,fs.symm h I⟩,fun G g => min G ((sat G).mpr g)⟩

private set_predicate Md_bfam_d / md_bfam_m[𝒞] (ω A) in M using I :=
  ⟪Md_fam_fun_d(ω,A) ∧ ¬ Md_bbound_d(ω,A)⟫

/-- 整个函数空间无界，故无界族的最小实际基数存在。 -/
theorem md_bnumber_exists_l (Z : M.Models ZFC) {ω : M.Domain}
    (hω : M.IsOmega ω) : ∃ b, Md_bnumber_d I ω b := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_bfam_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat A : φ.denote η A ↔ Md_bfam_d I ω A := readₛ md_bfam_sat_l I h.1 ..
  obtain ⟨P,p⟩ := ZF.exists_functionSpace h I ω ω
  have unbd : ¬ Md_bbound_d I ω P := by
    rintro ⟨g,gg,dom⟩
    obtain ⟨f,major⟩ := md_nat_major_l I Z hω gg
    obtain ⟨b,bw,bound⟩ := dom f ((p f).mpr major.1.1)
    obtain ⟨n,bn,nw⟩ := hω.1.2 b bw
    obtain ⟨x,_,nx⟩ := gg.2.2 n nw
    obtain ⟨y,_,ny⟩ := major.1.1.2.2 n nw
    exact KP.mem_irrefl_d K x (bound n nw bn.predecessor_mem y x ny nx x (major.2 n x y nx ny).2)
  obtain ⟨b,bc,⟨A,a,ab⟩,min⟩ := md_least_card_l I Z φ η
    ⟨P,(sat P).mpr ⟨fun f fp => (p f).mp fp,unbd⟩⟩
  exact ⟨b,bc,⟨A,((sat A).mp a).1,((sat A).mp a).2,ab.symm h I⟩,
    fun F f u => min F ((sat F).mpr ⟨f,u⟩)⟩

/-- 无界族的每张图都是可数积的子集，因此 b 不超过连续统。 -/
theorem md_b_le_cont_l (h : M.Models ZF) {ω b c P : M.Domain}
    (hω : M.IsOmega ω) (bn : Md_bnumber_d I ω b)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I c P) : M.CardinalLessOrEqual I b c := by
  obtain ⟨A,af,_,ba⟩ := bn.2.1
  obtain ⟨S,s⟩ := ZF.exists_cartesianProduct h I ω ω
  obtain ⟨U,u⟩ := ZF.exists_powerSet h S
  have ww : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection h I (fun _ => id)
  obtain ⟨f,fi⟩ := ZF.countable_product_l I h hω ww ww s
  have au : M.MemberSubset A U := by
    intro g ga
    have gg := af g ga
    apply (u g).mpr
    intro p pg
    obtain ⟨i,j,c⟩ := gg.1.1 p pg
    have ij : M.PairMember I i j g := ⟨p,c,pg⟩
    exact (s p).mpr ⟨i,gg.input_mem_of_pairMember ij,j,gg.output_mem_of_pairMember ij,c⟩
  exact md_le_trans_l I h (ba.imp fun _ j => j.1) (md_le_trans_l I h
    (ZF.exists_inclusionInjection h I au) (md_le_trans_l I h (ZF.power_injection_l I h u power fi)
      ((card.2.symm h I).imp fun _ j => j.1)))

end PseudocompactMAD
