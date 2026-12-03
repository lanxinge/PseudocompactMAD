import PseudocompactMAD.SplittingNumber
import PseudocompactMAD.CofinalityWitness
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 分裂数的共尾度不可数，论文引理 3.3 的分裂数部分 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_s_color_d / md_s_color_m (F n A) in M :=
  ⟪∀ u, u ∈ A ↔ u ∈ F ∧ n ∈ u⟫

private theorem md_sfamily_nonfinite_l (Z : M.Models ZFC) {ω F : M.Domain}
    (hω : M.IsOmega ω) (f : Md_sfamily_d ω F) : ¬ Finite_d I ω F := by
  let h := ZFC.models_zf_l Z
  obtain ⟨e,empty,ew⟩ := hω.1.1
  obtain ⟨P,p⟩ := ZF.exists_powerSet h F
  let φ : BinarySchema 1 := {code := closedₛ md_s_color_m (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat n A : φ.denote η n A ↔ Md_s_color_d F n A := readₛ md_s_color_sat_l ..
  obtain ⟨G,g,read⟩ := ZFC.uniformize_formula_l I Z φ η (X := ω) (Y := P) (by
    intro n _
    let ψ : UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest}
    obtain ⟨A,a⟩ := ZF.separation_exists_d h ψ ⟨fun _ => n,fun _ => n⟩ F
    exact ⟨A,(p A).mpr (fun u ua => ((a u).mp ua).1),(sat n A).mpr a⟩)
  intro fin
  obtain ⟨A,J,_,j,_,color⟩ := md_finite_fiber_l I Z hω (md_omega_cof_l hω) (ZF.finite_power_l h I hω fin p) g
  obtain ⟨u,uf,sp⟩ := f.2 J j
  have same n nj : M.mem u A ↔ M.mem n u :=
    (((sat n A).mp (read n A (color n nj))) u).trans ⟨And.right,fun nu => ⟨uf,nu⟩⟩
  obtain ⟨n,nj,_,nu⟩ := sp.1 e ew
  obtain ⟨m,mj,_,mu⟩ := sp.2 e ew
  exact mu ((same m mj).mp ((same n nj).mpr nu))

private set_predicate Md_dchain_row_d / md_dchain_row_m[𝒞] (F p) in M using I :=
  ⟪∃ i x X, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,x) ∧
    Formula.satisfies_orderedPairMem_iff(i,X,F) ∧ x ∈ X⟫

/-- 在递减的内部无限集列上取递增对角。 -/
theorem md_cof_chain_l (Z : M.Models ZFC) {ω F : M.Domain}
    (hω : M.IsOmega ω) (f : M.IsSetFunction I F) (dom : M.IsDomainOf I ω F)
    (cof : ∀ i X, M.PairMember I i X F → Md_cof_d ω X)
    (nested : ∀ i j X Y, M.mem i j → M.PairMember I i X F → M.PairMember I j Y F → M.MemberSubset Y X) :
    ∃ R, Md_cof_d ω R ∧ ∀ i X, M.PairMember I i X F → Md_almost_d ω R X := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 1 := {code := closedₛ md_dchain_row_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat z : φ.denote η z ↔ Md_dchain_row_d I F z := readₛ md_dchain_row_sat_l I ..
  obtain ⟨A,a⟩ := ZF.separation_exists_d h φ η P
  obtain ⟨G,R,g,r,rc,read,inc⟩ := md_diagonal_l I Z hω (R := A) (by
    intro i iw b bw
    obtain ⟨X,ix⟩ := (dom i).mp iw
    obtain ⟨x,xx,bx⟩ := (cof i X ix).2 b bw
    have xw := (cof i X ix).1 x xx
    obtain ⟨z,iz⟩ := I.total i x
    exact ⟨x,xw,bx,z,iz,(a z).mpr ⟨(p z).mpr ⟨i,iw,x,xw,iz⟩,(sat z).mpr ⟨i,x,X,iz,ix,xx⟩⟩⟩)
  refine ⟨R,rc,fun i X ix => ?_⟩
  have iw := (dom i).mpr ⟨X,ix⟩
  obtain ⟨b,bw,ib⟩ := g.2.2 i iw
  refine ⟨b,bw,fun x xr xb => ?_⟩
  obtain ⟨j,jx⟩ := (r x).mp xr
  obtain ⟨p,c,pa⟩ := read j x jx
  obtain ⟨j',x',Y,c',jy,xy⟩ := (sat p).mp ((a p).mp pa).2
  obtain ⟨rfl,rfl⟩ := I.injective c c'
  rcases o.wellOrder.linear.compare i iw j (g.input_mem_of_pairMember jx) with eq | ij | ji
  · obtain rfl := h.1.eq_of_same_members i j eq
    exact (f.2 i Y X jy ix) ▸ xy
  · exact nested i j X Y ij ix jy x xy
  · exact (xb (inc j i x b ji jx ib)).elim

private set_predicate Md_s_chain_move_d / md_s_chain_move_m[𝒞] (ω g f i X Y) in M using I :=
  ⟪Y ⊆ X ∧ ∃ a, Formula.satisfies_orderedPairMem_iff(i,a,g) ∧
    ∀ j ∈ a, ∀ u, Formula.satisfies_orderedPairMem_iff(j,u,f) → Md_unsplit_d(ω,Y,u)⟫

private theorem md_s_no_omega_l (Z : M.Models ZFC) {ω s : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) : ¬ M.HasCofinalOrdinalSequence I ω s := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  intro hc
  obtain ⟨g,gc⟩ := hc
  have gf := gc.isSetFunctionFromTo
  obtain ⟨F,sf,f,ff⟩ := sn.2.1
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  obtain ⟨A,a⟩ := md_cof_filter_l h ω P
  have read X : M.mem X A ↔ Md_cof_d ω X :=
    (a X).trans ⟨And.right,fun v => ⟨(p X).mpr v.1,v⟩⟩
  let ψ : UnarySchema (3+2) := {code := closedₛ md_s_chain_move_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push g |>.push f
  have step i X Y : ψ.denote ((ξ.push i).push X) Y ↔ Md_s_chain_move_d I ω g f i X Y :=
    readₛ md_s_chain_move_sat_l I ..
  obtain ⟨H,hh,_,move⟩ := ZFC.indexed_choice_l I Z ψ ξ hω ((read ω).mpr (md_omega_cof_l hω)) (by
    intro i X iw xa
    obtain ⟨a,as',ia⟩ := gf.2.2 i iw
    obtain ⟨G,gg⟩ := ZF.exists_restriction h I f a
    have ga := gg.isSetFunctionFromTo ff.1.1 (sn.1.1.transitive a as')
    obtain ⟨B,b,ba⟩ := md_range_card_l I Z ga.1 ga.2.1
    obtain ⟨Y,yx,y,nos⟩ := md_relative_unsplit_l I Z hω sn (md_small_by_l I h sn.1 as' ba) ((read X).mp xa)
    exact ⟨Y,(read Y).mpr y,(step i X Y).mpr ⟨yx,a,ia,fun j ja u ju =>
      nos u ((b u).mpr ⟨j,(gg.2 j u).mpr ⟨ja,ju⟩⟩)⟩⟩)
  let θ : BinarySchema 0 := {code := closedₛ Formula.subset .newest (.bound 1)}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sub X Y : θ.denote ρ X Y ↔ M.MemberSubset Y X := readₛ Formula.satisfies_subset_iff ..
  have nested := ZF.rel_chain_l I h θ ρ hω hh
    (fun X Y V _ _ _ xy yv => (sub X V).mpr fun x xv => (sub X Y).mp xy x ((sub Y V).mp yv x xv))
    (fun i j X Y ij ix jy => (sub X Y).mpr ((step i X Y).mp (move i j X Y ij ix jy)).1)
  obtain ⟨R,rc,tail⟩ := md_cof_chain_l I Z hω hh.1 hh.2.1
    (fun _ X ix => (read X).mp (hh.output_mem_of_pairMember ix))
    (fun i j X Y ij ix jy => (sub X Y).mp (nested i j X Y ij ix jy))
  obtain ⟨u,uf,split⟩ := sf.2 R rc
  obtain ⟨a,as',au⟩ := ff.2 u uf
  obtain ⟨V,v,un⟩ := gc.isLimit.2.2
  obtain ⟨i,iv,ai⟩ := (un a).mp as'
  obtain ⟨j,ji⟩ := (v i).mp iv
  have jw := gf.input_mem_of_pairMember ji
  obtain ⟨k,jk,kw⟩ := hω.1.2 j jw
  obtain ⟨X,_,jx⟩ := hh.2.2 j jw
  obtain ⟨Y,_,ky⟩ := hh.2.2 k kw
  obtain ⟨_,b,jb,unsplit⟩ := (step j X Y).mp (move j k X Y jk jx ky)
  have eq := gf.1.2 j i b ji jb
  exact (md_unsplit_iff_l K hω rc.1).mp (md_unsplit_almost_l K hω (tail k Y ky) (unsplit a (eq ▸ ai) u au)) split

/-- 有限情形由有限颜色排除；共尾度为 ω 的情形由递减链的伪交排除。 -/
theorem md_s_cofinality_l (Z : M.Models ZFC) {ω s : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) :
    ∃ χ, M.IsCofinality I χ s ∧ M.mem ω χ ∧ M.IsUncountableCardinal I ω s := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  have sc := sn.1.1
  have ws : M.MemberSubset ω s := by
    rcases o.trichotomy h.1 sc (KP.difference_exists_d K) (KP.intersection_exists_d K ω s) with eq | ws | sw
    · exact fun x => (eq x).mp
    · exact sc.transitive ω ws
    · obtain ⟨F,sf,eq⟩ := sn.2.1
      exact (md_sfamily_nonfinite_l I Z hω sf ⟨s,sw,(eq.symm h I).imp fun _ f => f.1⟩).elim
  have lim := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω)
    ⟨sn.1,ZF.exists_inclusionInjection h I ws⟩
  obtain ⟨χ,cf⟩ := md_cofinality_exists_l I Z hω lim
  have wc : M.mem ω χ := by
    obtain ⟨G,g⟩ := cf.hasCofinalSequence
    have limχ := g.length_isLimitOrdinal h
    have sub := hω.subset_limitOrdinal K limχ
    rcases o.trichotomy h.1 limχ.1 (KP.difference_exists_d K) (KP.intersection_exists_d K ω χ) with eq | wc | cw
    · exact (md_s_no_omega_l I Z hω sn ((h.1.eq_of_same_members ω χ eq).symm ▸ cf.hasCofinalSequence)).elim
    · exact wc
    · exact (KP.mem_irrefl_d K χ (sub χ cw)).elim
  exact ⟨χ,cf,wc,sn.1,(cf.minimal (lim.hasCofinalOrdinalSequence_self h I)).elim
    (fun e => e ▸ wc) (fun cs => sc.transitive χ cs ω wc)⟩

end PseudocompactMAD
