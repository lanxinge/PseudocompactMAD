import PseudocompactMAD.Split

/-! # 胖集的共同块指标与内部对角选取 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_least_width_d / md_least_width_m[𝒞] (ω C P k n) in M using I :=
  ⟪n ∈ ω ∧ Md_width_d(C, P, n, k) ∧ ∀ j ∈ n, ¬ Md_width_d(C, P, j, k)⟫

theorem md_width_mono_l (Z : M.Models ZF) {C P n k m : M.Domain} (h : M.MemberSubset k m) :
    Md_width_d I C P n m → Md_width_d I C P n k := by
  rintro ⟨B,X,nb,c,w⟩
  exact ⟨B,X,nb,c,md_le_trans_l I Z (ZF.exists_inclusionInjection Z I h) w⟩

/-- 按阈值取最早达到该宽度的块，以这张实际函数图的值域作为初始指标域。 -/
theorem md_fat_grow_l (Z : M.Models ZFC) {ω C P : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (hP : Md_fat_d I ω C P) :
    ∃ D, Md_cof_d ω D ∧ Md_grow_d I ω C P D := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 3 := {
    code := closedₛ md_least_width_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push P
  have sat k n : φ.denote η k n ↔ Md_least_width_d I ω C P k n :=
    readₛ md_least_width_sat_l I h.1 _ _ _ _ _ _
  obtain ⟨F,f,hf⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := ω) (target := ω) (by
    intro k kw
    let ψ : UnarySchema 3 := {code := closedₛ md_width_m 𝒞 (.bound 3) (.bound 2) .newest (.bound 1)}
    let ξ := ((⟨fun _ => C,fun _ => C⟩ : Env M 1).push P).push k
    obtain ⟨D,d⟩ := ZF.separation_exists_d h ψ ξ ω
    have hd n : M.mem n D ↔ M.mem n ω ∧ Md_width_d I C P n k :=
      (d n).trans (and_congr_right fun _ => by
        simp only [ψ,schema_read]
        exact md_width_sat_l I h.1 (ξ.push n) _ _ _ _)
    obtain ⟨n,nd,least⟩ := o.wellOrder.least D (fun n hn => ((hd n).mp hn).1)
      ((hP.2 k kw).imp fun j hj => (hd j).mpr hj)
    obtain ⟨nw,nk⟩ := (hd n).mp nd
    refine ⟨n,(sat k n).mpr ⟨nw,nk,?_⟩⟩
    intro j jn w
    rcases least j ((hd j).mpr ⟨o.transitive n nw j jn,w⟩) with e | nj
    · exact KP.mem_irrefl_d K j ((h.1.eq_of_same_members n j e) ▸ jn)
    · exact KP.mem_irrefl_d K n ((o.mem nw).transitive j jn n nj))
    (fun k _ n m hn hm => by
      obtain ⟨nw,nk,nm⟩ := (sat k n).mp hn
      obtain ⟨mw,mk,mm⟩ := (sat k m).mp hm
      rcases o.wellOrder.linear.compare n nw m mw with e | lt | gt
      · exact h.1.eq_of_same_members n m e
      · exact (mm n lt nk).elim
      · exact (nm m gt mk).elim)
    (fun k n _ hn => ((sat k n).mp hn).1)
  obtain ⟨D,r⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have sub : M.MemberSubset D ω := fun n hn => ((r n).mp hn).elim fun _ kn =>
    f.output_mem_of_pairMember kn
  have cof : Md_cof_d ω D := by
    apply Classical.byContradiction
    intro no
    obtain ⟨b,bw,hb⟩ : ∃ b, M.mem b ω ∧ ∀ n, M.mem n D → ¬ M.mem b n := by
      apply Classical.byContradiction
      intro nb
      exact no ⟨sub,fun b bw => Classical.byContradiction fun n => nb ⟨b,bw,fun j jd bj => n ⟨j,jd,bj⟩⟩⟩
    obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
    have ds : M.MemberSubset D s := by
      intro n nd
      rcases o.wellOrder.linear.compare n (sub n nd) b bw with eq | lt | gt
      · exact (h.1.eq_of_same_members n b eq).symm ▸ bs.predecessor_mem
      · exact (bs n).mpr (.inl lt)
      · exact (hb n nd gt).elim
    have fr : M.IsSetFunctionFromTo I F ω D := ⟨f.1,f.2.1,fun k kw =>
      (f.2.2 k kw).imp fun n hn => ⟨(r n).mpr ⟨k,hn.2⟩,hn.2⟩⟩
    have wc : Md_cof_d ω ω := ⟨fun _ => id,fun b bw => by
      obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
      exact ⟨s,sw,bs.predecessor_mem⟩⟩
    obtain ⟨n,E,nd,ec,_,en⟩ := md_finite_fiber_l I Z hω wc
      ⟨s,sw,ZF.exists_inclusionInjection h I ds⟩ fr
    obtain ⟨B,nb⟩ := (hC.domain n).mp (sub n nd)
    obtain ⟨u,uw,bu⟩ := (hC.block n B nb).2.1
    obtain ⟨k,ke,uk⟩ := ec.2 u uw
    obtain ⟨X,x⟩ := KP.intersection_exists_d K P B
    have kx := (md_width_cell_l I h.1 hC.graph nb x).mp
      (((sat k n).mp ((hf k n).mp (en k ke)).2).2.1)
    exact md_nat_size_l I h hω k (ec.1 k ke) u uk
      (md_le_trans_l I h kx (md_le_trans_l I h
        (ZF.exists_inclusionInjection h I (fun t tx => ((x t).mp tx).2)) bu))
  refine ⟨D,cof,?_⟩
  intro k kw
  obtain ⟨b,bw,kb⟩ := f.2.2 k kw
  have wid := ((sat k b).mp ((hf k b).mp kb).2).2.1
  refine ⟨b,bw,fun n nd bn => ?_⟩
  obtain ⟨m,mn⟩ := (r n).mp nd
  obtain ⟨_,w,least⟩ := (sat m n).mp ((hf m n).mp mn).2
  rcases o.wellOrder.linear.compare k kw m (f.input_mem_of_pairMember mn) with eq | km | mk
  · exact h.1.eq_of_same_members k m eq ▸ w
  · exact md_width_mono_l I h ((o.mem (f.input_mem_of_pairMember mn)).transitive k km) w
  · exact (least b bn (md_width_mono_l I h ((o.mem kw).transitive m mk) wid)).elim

end PseudocompactMAD
