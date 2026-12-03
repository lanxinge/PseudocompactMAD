import PseudocompactMAD.FiniteRowOrder
import PseudocompactMAD.LeastCardinal
import PseudocompactMAD.BlockGaps
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

/-! # 弱二分与最小弱二分族 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_scale_d / md_scale_m[𝒞] (k X Y) in M using I :=
  ⟪∃ s P Q, Formula.satisfies_isSuccessor_iff(s,k) ∧
    Formula.satisfies_isCartesianProduct_iff(P,k,X) ∧ Formula.satisfies_isCartesianProduct_iff(Q,s,Y) ∧
    Formula.satisfies_cardinalLess_iff(P,Q)⟫

/-- 若两侧基数为 p,q，两个严格比较给出误差小于 1/(4k+2)。
    这些误差界趋于零，因而是论文的弱二分条件。 -/
set_predicate Md_wbisect_d / md_wbisect_m[𝒞] (ω A u) in M using I :=
  ⟪∀ k ∈ ω, ∀ b ∈ ω, ∃ m ∈ ω, b ∈ m ∧ ∃ P L R, Md_cell_d(A,m,P) ∧ Md_slice_d(P,u,L,R) ∧
    (∃ x, x ∈ P) ∧ Md_scale_d(k,L,R) ∧ Md_scale_d(k,R,L)⟫

set_predicate Md_wfamily_d / md_wfamily_m[𝒞] (ω F) in M using I :=
  ⟪(∀ u ∈ F, u ⊆ ω) ∧ ∀ A, Md_cof_d(ω,A) → ∃ u ∈ F, Md_wbisect_d(ω,A,u)⟫

set_predicate Md_wnumber_d / md_wnumber_m[𝒞] (ω w) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(w) ∧
    (∃ F, Md_wfamily_d(ω,F) ∧ Formula.satisfies_equinumerous_iff(w,F)) ∧
    ∀ F, Md_wfamily_d(ω,F) → Formula.satisfies_cardinalLessOrEqual_iff(w,F)⟫

/-- 当 2 乘较小的一侧已能单射进另一侧，另一侧不可能严格小于这个乘积。 -/
theorem md_scale_forbid_l (h : M.Models ZF) {z o t X Y P : M.Domain}
    (ze : ∀ x, ¬ M.mem x z) (zo : M.SuccessorOf o z) (ot : M.SuccessorOf t o)
    (p : M.IsCartesianProduct I P t Y) (px : M.CardinalLessOrEqual I P X) :
    ¬ Md_scale_d I o X Y := by
  rintro ⟨s,U,V,os,u,v,lt⟩
  have ev := h.1.eq_of_same_members V P (fun x => (v x).trans
    ((Structure.SuccessorOf.eq h.1 os ot).symm ▸ (p x).symm))
  have row : ∀ x, M.mem x U ↔ ∃ y, M.mem y X ∧ I.Codes x z y := fun x =>
    (u x).trans ⟨fun ⟨j,jo,y,yx,c⟩ => ⟨y,yx,((zo j).mp jo).elim (fun e => (ze j e).elim)
      (fun e => h.1.eq_of_same_members j z e ▸ c)⟩,
      fun ⟨y,yx,c⟩ => ⟨z,zo.predecessor_mem,y,yx,c⟩⟩
  exact lt.2 (ZF.equinumerous_of_cardinalLessOrEqual h I lt.1
    (md_le_trans_l I h (ev.symm ▸ px) ((ZF.equinumerous_cartesianRow h I row).imp fun _ f => f.1)))

private theorem md_fin_proper_l (Z : M.Models ZFC) {ω A B a : M.Domain}
    (hω : M.IsOmega ω) (bf : Finite_d I ω B) (ab : M.MemberSubset A B) (aB : M.mem a B) (na : ¬ M.mem a A) :
    M.CardinalLess I A B := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨n,nw,bn⟩ := bf
  obtain ⟨k,kc,e⟩ := ZFC.cardinal_rep_l I Z B
  have kb : M.CardinalLessOrEqual I k B := e.imp fun _ f => f.1
  have kw : M.mem k ω := by
    have no (sub : M.MemberSubset ω k) : False := ZF.omega_not_le_finite_l I h hω n nw
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) (md_le_trans_l I h kb bn))
    rcases (hω.isOrdinal K).trichotomy h.1 kc.1 (KP.difference_exists_d K) (KP.intersection_exists_d K ω k) with eq | wk | kw
    · exact (no (fun x => (eq x).mp)).elim
    · exact (no (kc.1.transitive ω wk)).elim
    · exact kw
  have ne : ∃ i, M.mem i k := e.elim fun _ f => (f.2 a aB).imp fun _ a => a.1
  obtain ⟨j,jw,jk⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty h hω kw ne
  obtain ⟨C,c⟩ := ZF.erase_set_l h a B
  have cj := ZF.delete_bound_l I h jk ((e.symm h I).imp fun _ f => f.1) aB c
  refine ⟨ZF.exists_inclusionInjection h I ab,fun eq => md_nat_size_l I h hω k kw j jk.predecessor_mem
    (md_le_trans_l I h kb (md_le_trans_l I h ((eq.symm h I).imp fun _ f => f.1)
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I (fun x xa => (c x).mpr
        ⟨ab x xa,fun e => na (e ▸ xa)⟩)) cj)))⟩

private theorem md_scale_equal_l (Z : M.Models ZFC) {ω k X Y : M.Domain}
    (hω : M.IsOmega ω) (kw : M.mem k ω) (eq : M.Equinumerous I X Y)
    (yf : Finite_d I ω Y) (yn : ∃ y, M.mem y Y) : Md_scale_d I k X Y := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨s,ks,sw⟩ := hω.1.2 k kw
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I k X
  obtain ⟨Q,q⟩ := ZF.exists_cartesianProduct h I s Y
  obtain ⟨V,v⟩ := ZF.exists_cartesianProduct h I k Y
  obtain ⟨y,yy⟩ := yn
  obtain ⟨a,ay⟩ := I.total k y
  have vq : M.MemberSubset V Q := fun r rv => ((v r).mp rv).elim fun i hi =>
    hi.2.elim fun y ⟨yy,c⟩ => (q r).mpr ⟨i,(ks i).mpr (.inl hi.1),y,yy,c⟩
  have nv : ¬ M.mem a V := by
    intro av
    obtain ⟨i,ik,y,yy,c⟩ := (v a).mp av
    exact KP.mem_irrefl_d K k ((I.injective ay c).1.symm ▸ ik)
  have vlt := md_fin_proper_l I Z hω (ZF.finite_product_l I h hω
    ⟨s,sw,ZF.exists_inclusionInjection h I (fun _ => id)⟩ yf q) vq
      ((q a).mpr ⟨k,ks.predecessor_mem,y,yy,ay⟩) nv
  obtain ⟨F,f⟩ := eq
  obtain ⟨J,j⟩ := ZF.exists_inclusionInjection h I (show M.MemberSubset k k from fun _ => id)
  have pv := ZF.exists_cartesianProductInjection h I p v j f.1
  exact ⟨s,P,Q,ks,p,q,md_le_trans_l I h pv vlt.1,fun e => vlt.2
    (ZF.equinumerous_of_cardinalLessOrEqual h I vlt.1 (md_le_trans_l I h
      ((e.symm h I).imp fun _ f => f.1) pv))⟩

private set_predicate Md_even_point_d / md_even_point_m[𝒞] (ω f x) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(i,x,f) ∧ Gm_even_d(ω,i)⟫

private set_predicate Md_even_mate_d / md_even_mate_m[𝒞] (f x y) in M using I :=
  ⟪∃ i j, Formula.satisfies_isSuccessor_iff(j,i) ∧
    Formula.satisfies_orderedPairMem_iff(i,x,f) ∧ Formula.satisfies_orderedPairMem_iff(j,y,f)⟫

/-- 取递增双射中的偶位。每个偶位截断的两侧由相邻位配成实际双射。 -/
theorem md_wbisect_exists_l (Z : M.Models ZFC) {ω A : M.Domain}
    (hω : M.IsOmega ω) (a : Md_cof_d ω A) : ∃ U, M.MemberSubset U A ∧ Md_wbisect_d I ω A U := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  obtain ⟨f,b,inc⟩ := md_cof_bij_l I h hω a
  let φ : UnarySchema 2 := {code := closedₛ md_even_point_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push f
  have sat x : φ.denote η x ↔ Md_even_point_d I ω f x := readₛ md_even_point_sat_l I h.1 ..
  obtain ⟨U,u⟩ := ZF.separation_exists_d h φ η A
  have parity {i x} (ix : M.PairMember I i x f) : M.mem x U ↔ Gm_even_d I ω i := by
    refine ⟨fun xu => ?_,fun e => (u x).mpr ⟨b.1.1.output_mem_of_pairMember ix,(sat x).mpr ⟨i,ix,e⟩⟩⟩
    obtain ⟨j,jx,e⟩ := (sat x).mp ((u x).mp xu).2
    exact b.1.2 j i x jx ix ▸ e
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨o,zo,ow⟩ := hω.1.2 z zw
  obtain ⟨y,ya,oy⟩ := b.1.1.2.2 o ow
  refine ⟨U,fun x xu => ((u x).mp xu).1,fun k kw l lw => ?_⟩
  obtain ⟨d,dw,_,_,max⟩ := md_omega_max_l K hω lw (a.1 y ya)
  obtain ⟨x,xa,dx⟩ := a.2 d dw
  obtain ⟨lx,yx⟩ := max x (a.1 x xa) dx
  obtain ⟨i,iw,ix⟩ := b.2 x xa
  have above {i j x y} (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) (xy : M.mem x y) :
      M.mem i j := by
    rcases w.wellOrder.linear.compare i (b.1.1.input_mem_of_pairMember ix) j (b.1.1.input_mem_of_pairMember jy) with e | ij | ji
    · have e' := h.1.eq_of_same_members i j e
      exact (KP.mem_irrefl_d K y (b.1.1.1.2 j x y (e' ▸ ix) jy ▸ xy)).elim
    · exact ij
    · exact (md_nat_asymm_l K hω (a.1 y (b.1.1.output_mem_of_pairMember jy)) xy (inc j i y x ji jy ix)).elim
  have oi := above oy ix yx
  obtain ⟨j,m,jw,ma,jm,oj,lm,even⟩ : ∃ j m, M.mem j ω ∧ M.mem m A ∧ M.PairMember I j m f ∧
      M.mem o j ∧ M.mem l m ∧ Gm_even_d I ω j := by
    classical
    by_cases e : Gm_even_d I ω i
    · exact ⟨i,x,iw,xa,ix,oi,lx,e⟩
    · obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
      obtain ⟨m,ma,jm⟩ := b.1.1.2.2 j jw
      exact ⟨j,m,jw,ma,jm,(w.mem jw).transitive i ij.predecessor_mem o oi,
        (w.mem (a.1 m ma)).transitive x (inc i j x m ij.predecessor_mem ix jm) l lx,
        (gm_even_successor_l I h hω iw ij).mpr e⟩
  have mw := a.1 m ma
  obtain ⟨P,p⟩ := KP.intersection_exists_d K A m
  obtain ⟨L,R,s⟩ := md_slice_exists_l K P U
  let ψ : BinarySchema 1 := {code := closedₛ md_even_mate_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have mate x y : ψ.denote ρ x y ↔ Md_even_mate_d I f x y := readₛ md_even_mate_sat_l I ..
  have right {i t x y} (xl : M.mem x L) (it : M.SuccessorOf t i)
      (ix : M.PairMember I i x f) (ty : M.PairMember I t y f) : M.mem y R := by
    have xm := (p x).mp ((s.1 x).mp xl).1
    have ij := above ix jm xm.2
    have iw := b.1.1.input_mem_of_pairMember ix
    have si := (parity ix).mp ((s.1 x).mp xl).2
    have nt : ¬ Gm_even_d I ω t := fun et => (gm_even_successor_l I h hω iw it).mp et si
    have tj : M.mem t j := by
      rcases w.wellOrder.linear.compare t (b.1.1.input_mem_of_pairMember ty) j jw with eq | lt | gt
      · exact (nt (h.1.eq_of_same_members t j eq |>.symm ▸ even)).elim
      · exact lt
      · exact (KP.mem_irrefl_d K j (md_nat_succ_le_l K hω jw it ij j gt)).elim
    exact (s.2 y).mpr ⟨(p y).mpr ⟨b.1.1.output_mem_of_pairMember ty,inc t j y m tj ty jm⟩,
      fun yu => nt ((parity ty).mp yu)⟩
  have onto : ∀ y, M.mem y R → ∃ x, M.mem x L ∧ ψ.denote ρ x y := by
    intro y yr
    obtain ⟨t,tw,ty⟩ := b.2 y ((p y).mp ((s.2 y).mp yr).1).1
    have tj := above ty jm ((p y).mp ((s.2 y).mp yr).1).2
    have nt : ¬ Gm_even_d I ω t := fun e => ((s.2 y).mp yr).2 ((parity ty).mpr e)
    have tne : ∃ n, M.mem n t := Classical.byContradiction fun no =>
      nt (gm_even_zero_l I h hω (fun n h => no ⟨n,h⟩))
    obtain ⟨i,iw,it⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty h hω tw tne
    obtain ⟨x,xa,ix⟩ := b.1.1.2.2 i iw
    have ij := (w.mem jw).transitive t tj i it.predecessor_mem
    have ei : Gm_even_d I ω i := Classical.byContradiction fun no => nt ((gm_even_successor_l I h hω iw it).mpr no)
    have xl := (s.1 x).mpr ⟨(p x).mpr ⟨xa,inc i j x m ij ix jm⟩,(parity ix).mpr ei⟩
    exact ⟨x,xl,(mate x y).mpr ⟨i,t,it,ix,ty⟩⟩
  obtain ⟨g,gi⟩ := ZF.exists_setBijectionFromTo_of_denote h I ψ ρ (source := L) (target := R) (by
    intro x xl
    obtain ⟨i,iw,ix⟩ := b.2 x ((p x).mp ((s.1 x).mp xl).1).1
    obtain ⟨t,it,tw⟩ := hω.1.2 i iw
    obtain ⟨y,_,ty⟩ := b.1.1.2.2 t tw
    exact ⟨y,(mate x y).mpr ⟨i,t,it,ix,ty⟩⟩) (by
    intro x _ y y' a a'
    obtain ⟨i,t,it,ix,ty⟩ := (mate x y).mp a
    obtain ⟨i',t',it',ix',ty'⟩ := (mate x y').mp a'
    obtain rfl := b.1.2 i i' x ix ix'
    exact b.1.1.1.2 t y y' ty ((Structure.SuccessorOf.eq h.1 it it').symm ▸ ty'))
    (fun x y xl xy => ((mate x y).mp xy).elim fun _ ⟨_,it,ix,ty⟩ => right xl it ix ty) (by
      intro x x' y _ _ a a'
      obtain ⟨i,t,it,ix,ty⟩ := (mate x y).mp a
      obtain ⟨i',t',it',ix',ty'⟩ := (mate x' y).mp a'
      obtain rfl := b.1.2 t t' y ty ty'
      have ii := it.predecessor_eq h.1 (w.mem (b.1.1.input_mem_of_pairMember ix)) it'
      exact b.1.1.1.2 i x x' ix (ii.symm ▸ ix')) onto
  have eq : M.Equinumerous I L R := ⟨g,gi⟩
  obtain ⟨x,xa,zx⟩ := b.1.1.2.2 z zw
  have zj := (w.mem jw).transitive o oj z zo.predecessor_mem
  have xp := (p x).mpr ⟨xa,inc z j x m zj zx jm⟩
  have xl := (s.1 x).mpr ⟨xp,(parity zx).mpr (gm_even_zero_l I h hω ze)⟩
  have rn : ∃ y, M.mem y R := (gi.1.1.2.2 x xl).imp fun _ a => a.1
  have lf : Finite_d I ω L := ⟨m,mw,ZF.exists_inclusionInjection h I (fun y yl => ((p y).mp ((s.1 y).mp yl).1).2)⟩
  have rf : Finite_d I ω R := ⟨m,mw,ZF.exists_inclusionInjection h I (fun y yr => ((p y).mp ((s.2 y).mp yr).1).2)⟩
  exact ⟨m,mw,lm,P,L,R,p,s,⟨x,xp⟩,md_scale_equal_l I Z hω kw eq rf rn,
    md_scale_equal_l I Z hω kw (eq.symm h I) lf ⟨x,xl⟩⟩

theorem md_wnumber_exists_l (Z : M.Models ZFC) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ w, Md_wnumber_d I ω w := by
  let h := ZFC.models_zf_l Z
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  let φ : UnarySchema 1 := {code := closedₛ md_wfamily_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat F : φ.denote η F ↔ Md_wfamily_d I ω F := readₛ md_wfamily_sat_l I h.1 ..
  have pw : Md_wfamily_d I ω P := ⟨fun u up => (p u).mp up,fun A a =>
    (md_wbisect_exists_l I Z hω a).imp fun u hu => ⟨(p u).mpr (fun x xu => a.1 x (hu.1 x xu)),hu.2⟩⟩
  obtain ⟨w,wc,⟨F,f,fw⟩,min⟩ := md_least_card_l I Z φ η ⟨P,(sat P).mpr pw⟩
  exact ⟨w,wc,⟨F,(sat F).mp f,fw.symm h I⟩,fun E e => min E ((sat E).mpr e)⟩

end PseudocompactMAD
