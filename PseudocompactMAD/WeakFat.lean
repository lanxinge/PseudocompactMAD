import PseudocompactMAD.WeakBisecting
import PseudocompactMAD.PrefixSparse
import PseudocompactMAD.FatSplitting

/-! # 引理 3.2(3)：弱二分给出单胖集分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_wfamily_uf_l (Z : M.Models ZFC) {ω F : M.Domain}
    (hω : M.IsOmega ω) (w : Md_wfamily_d I ω F) : Md_uf_d I ω F := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  intro C c Y y
  obtain ⟨T,A,t,rows,a,ay,read⟩ := md_growing_blocks_l I Z hω c y
  obtain ⟨u,uf,bs⟩ := w.2 A a
  obtain ⟨L,R,s⟩ := md_slice_exists_l K Y u
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨o,zo,ow⟩ := hω.1.2 z zw
  obtain ⟨d,od,dw⟩ := hω.1.2 o ow
  have df : Finite_d I ω d := ⟨d,dw,ZF.exists_inclusionInjection h I (fun _ => id)⟩
  have forbid {H : M.Domain} (thin : Md_thin_d I ω C H)
      (trace : ∀ P X W, M.MemberSubset P A → Md_slice_d P u X W →
        Md_slice_d P H X W ∨ Md_slice_d P H W X) : False := by
    obtain ⟨b,bw,sparse⟩ := md_prefix_sparse_l I Z hω t rows a read thin df
    obtain ⟨m,mw,bm,P,X,W,cell,sl,_,lo,hi⟩ := bs o ow b bw
    rcases trace P X W (fun x xp => ((cell x).mp xp).1) sl with left | right
    · obtain ⟨V,v⟩ := ZF.exists_cartesianProduct h I d X
      exact md_scale_forbid_l I h ze zo od v (sparse m mw bm P X W V cell left v) hi
    · obtain ⟨V,v⟩ := ZF.exists_cartesianProduct h I d W
      exact md_scale_forbid_l I h ze zo od v (sparse m mw bm P W X V cell right v) lo
  have ls := md_support_sub_l I y.1 (fun x xl => ((s.1 x).mp xl).1)
  have rs := md_support_sub_l I y.1 (fun x xr => ((s.2 x).mp xr).1)
  refine ⟨u,L,R,uf,s,(md_fat_iff_l I ls).mpr ?_,(md_fat_iff_l I rs).mpr ?_⟩
  · intro thin
    apply forbid thin
    intro P X W pa sl
    have e x (xp : M.mem x P) : M.mem x L ↔ M.mem x u :=
      ⟨fun xl => ((s.1 x).mp xl).2,fun xu => (s.1 x).mpr ⟨ay x (pa x xp),xu⟩⟩
    exact .inl ⟨fun x => (sl.1 x).trans (and_congr_right fun xp => (e x xp).symm),
      fun x => (sl.2 x).trans (and_congr_right fun xp => not_congr (e x xp).symm)⟩
  · intro thin
    apply forbid thin
    intro P X W pa sl
    have e x (xp : M.mem x P) : M.mem x R ↔ ¬ M.mem x u :=
      ⟨fun xr => ((s.2 x).mp xr).2,fun xu => (s.2 x).mpr ⟨ay x (pa x xp),xu⟩⟩
    have e' x (xp : M.mem x P) : M.mem x u ↔ ¬ M.mem x R :=
      ⟨fun xu xr => (e x xp).mp xr xu,fun nr => Classical.byContradiction fun nu => nr ((e x xp).mpr nu)⟩
    exact .inr ⟨fun x => (sl.2 x).trans (and_congr_right fun xp => (e x xp).symm),
      fun x => (sl.1 x).trans (and_congr_right fun xp => e' x xp)⟩

end PseudocompactMAD
