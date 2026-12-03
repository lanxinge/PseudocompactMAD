import PseudocompactMAD.SplittingNumber
import PseudocompactMAD.InitialBlocks
import PseudocompactMAD.FiniteRowOrder

/-! # 普通分裂族在 δ 以下分裂单个胖集 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Md_uf_d (ω F : M.Domain) : Prop :=
  ∀ C, Md_blocks_d I ω C → ∀ Y, Md_fat_d I ω C Y → ∃ u L R, M.mem u F ∧
    Md_slice_d Y u L R ∧ Md_fat_d I ω C L ∧ Md_fat_d I ω C R

theorem md_fat_cof_l (h : M.Models ZF) {ω C Y : M.Domain}
    (hω : M.IsOmega ω) (bc : Md_blocks_d I ω C) (f : Md_fat_d I ω C Y) : Md_cof_d ω Y :=
  (md_cof_iff_l (ZF.modelsKP h) hω (md_support_nat_l I bc f.1)).mpr fun b =>
    ((md_fat_iff_l I f.1).mp f) (md_thin_bdd_l I h hω b)

/-- 在给定的无限集上运送三角分块，单胖集分裂同时给出普通分裂。 -/
theorem md_uf_splits_l (Z : M.Models ZFC) {ω F Y : M.Domain}
    (hω : M.IsOmega ω) (uf : Md_uf_d I ω F) (y : Md_cof_d ω Y) :
    ∃ u, M.mem u F ∧ Md_splits_d ω Y u := by
  let h := ZFC.models_zf_l Z
  obtain ⟨f,fb,_⟩ := md_cof_bij_l I h hω y
  obtain ⟨C,bc,yf⟩ := md_aux_blocks_on_l I Z hω y.1 ⟨f,fb⟩
  obtain ⟨u,L,R,fu,s,lf,rf⟩ := uf C bc Y yf
  have lc := md_fat_cof_l I h hω bc lf
  have rc := md_fat_cof_l I h hω bc rf
  exact ⟨u,fu,⟨fun b bw => (lc.2 b bw).imp fun x a =>
    ⟨((s.1 x).mp a.1).1,a.2,((s.1 x).mp a.1).2⟩,fun b bw => (rc.2 b bw).imp fun x a =>
    ⟨((s.2 x).mp a.1).1,a.2,((s.2 x).mp a.1).2⟩⟩⟩

private set_predicate Md_uf_bad_d / md_uf_bad_m[𝒞] (ω C Y u W) in M using I :=
  ⟪∃ L R, Md_slice_d(Y,u,L,R) ∧
    (Formula.satisfies_extensionalEq_iff_eq(W,L) ∨ Formula.satisfies_extensionalEq_iff_eq(W,R)) ∧
    Md_thin_d(ω,C,W)⟫

/-- 引理 3.2(2)。同时避开所有指定薄侧后，得到原分裂族无法分裂的实际无限集。 -/
theorem md_sfamily_uf_l (Z : M.Models ZFC) {ω F Δ δ : M.Domain}
    (hω : M.IsOmega ω) (sf : Md_sfamily_d ω F) (small : M.CardinalLess I F δ)
    (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) (cov : Md_ed_cov_d I ω Δ δ) :
    Md_uf_d I ω F := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  intro C bc Y y
  apply Classical.byContradiction
  intro no
  let φ : BinarySchema 3 := {code := closedₛ md_uf_bad_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push Y
  have sat u W : φ.denote η u W ↔ Md_uf_bad_d I ω C Y u W := readₛ md_uf_bad_sat_l I h.1 ..
  obtain ⟨_,G,g,read⟩ := ZFC.collect_choice_l I Z φ η F (by
    intro u uf
    obtain ⟨L,R,sl⟩ := md_slice_exists_l K Y u
    have ls := md_support_sub_l I y.1 (fun x xl => ((sl.1 x).mp xl).1)
    have rs := md_support_sub_l I y.1 (fun x xr => ((sl.2 x).mp xr).1)
    classical
    by_cases lt : Md_thin_d I ω C L
    · exact ⟨L,(sat u L).mpr ⟨L,R,sl,.inl rfl,lt⟩⟩
    · have rt : Md_thin_d I ω C R := Classical.byContradiction fun n =>
        no ⟨u,L,R,uf,sl,(md_fat_iff_l I ls).mpr lt,(md_fat_iff_l I rs).mpr n⟩
      exact ⟨R,(sat u R).mpr ⟨L,R,sl,.inr rfl,rt⟩⟩)
  obtain ⟨H,k,le⟩ := md_range_card_l I Z g.1 g.2.1
  have hd : M.CardinalLess I H δ := ⟨md_le_trans_l I h le small.1,fun eq => small.2
    (ZF.equinumerous_of_cardinalLessOrEqual h I small.1
      (md_le_trans_l I h ((eq.symm h I).imp fun _ b => b.1) le))⟩
  obtain ⟨Q,qy,q,orth⟩ := md_thin_extract_l I Z hω bc tri cov y hd (fun W wh => by
    obtain ⟨u,uw⟩ := (k W).mp wh
    obtain ⟨_,_,_,_,t⟩ := (sat u W).mp (read u W uw)
    exact t)
  have qc := md_fat_cof_l I h hω bc q
  obtain ⟨u,uf,sp⟩ := sf.2 Q qc
  obtain ⟨W,_,uw⟩ := g.2.2 u uf
  obtain ⟨L,R,sl,side,_⟩ := (sat u W).mp (read u W uw)
  obtain ⟨b,bw,bd⟩ := orth W ((k W).mpr ⟨u,uw⟩)
  rcases side with e | e
  · obtain ⟨x,xq,bx,xu⟩ := sp.1 b bw
    exact md_nat_asymm_l K hω (qc.1 x xq) bx (bd x xq (e.symm ▸ (sl.1 x).mpr ⟨qy x xq,xu⟩))
  · obtain ⟨x,xq,bx,xu⟩ := sp.2 b bw
    exact md_nat_asymm_l K hω (qc.1 x xq) bx (bd x xq (e.symm ▸ (sl.2 x).mpr ⟨qy x xq,xu⟩))

end PseudocompactMAD
