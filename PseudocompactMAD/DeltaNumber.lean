import PseudocompactMAD.LeastCardinal
import PseudocompactMAD.Directional

/-! # 三角有限行理想的覆盖数 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Md_delta_number_d (ω δ : M.Domain) : Prop :=
  ∃ Δ, (∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) ∧ Md_ed_cov_d I ω Δ δ

private set_predicate Md_tri_row_d / md_tri_row_m[𝒞] (L j p) in M using I :=
  ⟪p ∈ L ∧ ∃ i, OrderedPairConvention.Interpretation.satisfies_code_iff(p,j,i)⟫

/-- 附录 A.4：从每个非空行选一点，得到实际的无限 EDfin 子集。 -/
private theorem md_tri_selector_l (Z : M.Models ZFC) {ω Δ L : M.Domain}
    (hω : M.IsOmega ω) (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p)
    (lΔ : M.MemberSubset L Δ) (lf : ¬ Finite_d I ω L) :
    ∃ A, M.MemberSubset A L ∧ ¬ Finite_d I ω A ∧ Md_ed_fin_d I ω Δ A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ .existsE (md_tri_row_m 𝒞 (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => L,fun _ => L⟩
  have hit j : φ.denote η j ↔ ∃ p, Md_tri_row_d I L j p := by
    simp only [φ,schema_read,Formula.satisfies_exists_iff,md_tri_row_sat_l I]
    rfl
  obtain ⟨J,jJ⟩ := ZF.separation_exists_d h φ η ω
  have read j : M.mem j J ↔ M.mem j ω ∧ ∃ p, Md_tri_row_d I L j p :=
    (jJ j).trans (and_congr_right fun _ => hit j)
  have cof : Md_cof_d ω J := ⟨fun j jj => ((read j).mp jj).1,fun b bw => by
    obtain ⟨p,j,i,pl,jw,bj,c⟩ := md_tri_unbounded_l I h hω bw lΔ tri lf
    exact ⟨j,(read j).mpr ⟨jw,p,pl,i,c⟩,bj⟩⟩
  let ψ : BinarySchema 1 := {code := closedₛ md_tri_row_m 𝒞 (.bound 2) (.bound 1) .newest}
  have row j p : ψ.denote η j p ↔ Md_tri_row_d I L j p := readₛ md_tri_row_sat_l I ..
  obtain ⟨F,f,rf⟩ := ZFC.uniformize_formula_l I Z ψ η (X := J) (Y := L) (fun j jj =>
    ((read j).mp jj).2.imp fun p a => ⟨a.1,(row j p).mpr a⟩)
  obtain ⟨A,a⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have al : M.MemberSubset A L := fun p pa => ((a p).mp pa).elim fun _ jp =>
    f.output_mem_of_pairMember jp
  have atRow {p j i : M.Domain} (pa : M.mem p A) (tag : I.Codes p j i) : M.PairMember I j p F := by
    obtain ⟨k,kp⟩ := (a p).mp pa
    obtain ⟨_,m,c⟩ := (row k p).mp (rf k p kp)
    exact (I.injective tag c).1.symm ▸ kp
  have inj : M.CardinalLessOrEqual I J A := ⟨F,⟨f.1,f.2.1,fun j jj =>
    (f.2.2 j jj).imp fun p a' => ⟨(a p).mpr ⟨j,a'.2⟩,a'.2⟩⟩,fun j k p jp kp => by
      obtain ⟨_,i,c⟩ := (row j p).mp (rf j p jp)
      obtain ⟨_,l,d⟩ := (row k p).mp (rf k p kp)
      exact (I.injective c d).1⟩
  have infinite : ¬ Finite_d I ω A := fun ⟨k,kw,ak⟩ =>
    (md_cof_iff_l K hω cof.1).mp cof ((md_bdd_finite_l I h hω cof.1).mpr
      ⟨k,kw,md_le_trans_l I h inj ak⟩)
  obtain ⟨e,_,ew⟩ := hω.1.1
  obtain ⟨s,es,sw⟩ := hω.1.2 e ew
  obtain ⟨t,st,tw⟩ := hω.1.2 s sw
  refine ⟨A,al,infinite,fun p pa => lΔ p (al p pa),t,tw,fun j jw ⟨W,wa,tag,le⟩ => ?_⟩
  obtain ⟨G,g,_⟩ := ZF.exists_constantFunction h I (source := W) es.predecessor_mem
  have ws : M.CardinalLessOrEqual I W s := ⟨G,g,fun p q x px qx => by
    obtain ⟨i,pi⟩ := tag p (g.input_mem_of_pairMember px)
    obtain ⟨k,qk⟩ := tag q (g.input_mem_of_pairMember qx)
    exact f.1.2 j p q (atRow (wa p (g.input_mem_of_pairMember px)) pi)
      (atRow (wa q (g.input_mem_of_pairMember qx)) qk)⟩
  exact md_nat_size_l I h hω t tw s st.predecessor_mem (md_le_trans_l I h le ws)

/-- 三角域上所有 EDfin 成员组成实际覆盖族，取其覆盖族大小的最小者。 -/
theorem md_delta_number_exists_l (Z : M.Models ZFC) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ δ, Md_delta_number_d I ω δ := by
  let h := ZFC.models_zf_l Z
  obtain ⟨Δ,tri⟩ := md_triangle_l I h hω
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push Δ
  let φ : UnarySchema 2 := {code := closedₛ md_ed_fin_m 𝒞 (.bound 2) (.bound 1) .newest}
  have sat A : φ.denote η A ↔ Md_ed_fin_d I ω Δ A := readₛ md_ed_fin_sat_l I h.1 ..
  obtain ⟨P,p⟩ := ZF.exists_powerSet h Δ
  obtain ⟨E,e⟩ := ZF.separation_exists_d h φ η P
  have read A : M.mem A E ↔ Md_ed_fin_d I ω Δ A :=
    (e A).trans ⟨fun a => (sat A).mp a.2,fun a => ⟨(p A).mpr a.1,(sat A).mpr a⟩⟩
  have cov : Md_ed_cover_d I ω Δ E := ⟨fun A ae => (read A).mp ae,fun L lΔ lf => by
    obtain ⟨A,al,af,fin⟩ := md_tri_selector_l I Z hω tri lΔ lf
    exact ⟨A,(read A).mpr fin,fun ⟨J,j,jf⟩ => af (ZF.finite_subset_l I h jf
      (fun x xa => (j x).mpr ⟨al x xa,xa⟩))⟩⟩
  let ψ : UnarySchema 2 := {code := closedₛ md_ed_cover_m 𝒞 (.bound 2) (.bound 1) .newest}
  have test H : ψ.denote η H ↔ Md_ed_cover_d I ω Δ H := readₛ md_ed_cover_sat_l I h.1 ..
  obtain ⟨δ,c,⟨H,hH,hδ⟩,min⟩ := md_least_card_l I Z ψ η ⟨E,(test E).mpr cov⟩
  exact ⟨δ,Δ,tri,c,⟨H,(test H).mp hH,hδ⟩,fun A a => min A ((test A).mpr a)⟩

end PseudocompactMAD
