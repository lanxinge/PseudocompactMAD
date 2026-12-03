import PseudocompactMAD.FatSplitting
import PseudocompactMAD.Recursion
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 界数以下由分裂升级为正分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_side_cover_d / md_side_cover_m[𝒞] (ω D E Y u H) in M using I :=
  ⟪H ⊆ E ∧ Finite_d(ω,H) ∧ ∃ Z ∈ D, ∃ L R, Md_slice_d(Y,u,L,R) ∧
    ((∀ x ∈ L, x ∈ Z ∨ ∃ a ∈ H, x ∈ a) ∨ (∀ x ∈ R, x ∈ Z ∨ ∃ a ∈ H, x ∈ a))⟫

/-- 把各分裂集的坏侧覆盖中的有限成员汇合为 H，再在 Y 中取正交于 H 的好集。 -/
private theorem md_upgrade_l (Z : M.Models ZFC) {ω b s F E Y D : M.Domain}
    (hω : M.IsOmega ω) (sc : M.IsUncountableCardinal I ω s) (bc : M.IsCardinal I b)
    (sb : M.mem s b) (size : M.CardinalLessOrEqual I F s)
    (ideal : Md_ideal_d D) (bd : ∀ n, M.mem n ω → M.mem n D)
    (extract : ∀ H, M.MemberSubset H E → M.CardinalLess I H b →
      ∃ Q, M.MemberSubset Q Y ∧ ¬ M.mem Q D ∧ Md_orth_family_d ω H Q)
    (split : ∀ Q, M.MemberSubset Q Y → ¬ M.mem Q D →
      ∃ u L R, M.mem u F ∧ Md_slice_d Q u L R ∧ ¬ M.mem L D ∧ ¬ M.mem R D) :
    ∃ u L R, M.mem u F ∧ Md_slice_d Y u L R ∧ ¬ Md_covered_d I ω D E L ∧ ¬ Md_covered_d I ω D E R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  apply Classical.byContradiction
  intro no
  let φ : BinarySchema 4 := {
    code := closedₛ md_side_cover_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push D |>.push E |>.push Y
  have sat u H : φ.denote η u H ↔ Md_side_cover_d I ω D E Y u H := readₛ md_side_cover_sat_l I h.1 ..
  obtain ⟨_,G,g,existsCover⟩ := ZFC.collect_choice_l I Z φ η F (by
    intro u uf
    obtain ⟨L,R,sl⟩ := md_slice_exists_l K Y u
    have hit : Md_covered_d I ω D E L ∨ Md_covered_d I ω D E R :=
      Classical.byContradiction fun no' => no ⟨u,L,R,uf,sl,fun l => no' (.inl l),fun r => no' (.inr r)⟩
    rcases hit with ⟨H,W,he,hf,wd,s⟩ | ⟨H,W,he,hf,wd,s⟩
    · exact ⟨H,(sat u H).mpr ⟨he,hf,W,wd,L,R,sl,.inl s⟩⟩
    · exact ⟨H,(sat u H).mpr ⟨he,hf,W,wd,L,R,sl,.inr s⟩⟩)
  obtain ⟨P,p,ps⟩ := md_range_card_l I Z g.1 g.2.1
  obtain ⟨H,hu⟩ := KP.exists_union K P
  have witness {A} (ap : M.mem A P) : ∃ u, M.mem u F ∧ Md_side_cover_d I ω D E Y u A :=
    ((p A).mp ap).imp fun u ua => ⟨g.input_mem_of_pairMember ua,(sat u A).mp (existsCover u A ua)⟩
  have he : M.MemberSubset H E := fun x xh =>
    ((hu x).mp xh).elim fun A a => (witness a.1).elim fun u k => k.2.1 x a.2
  have hs := ZFC.infinite_union_l I Z hω (md_infinite_card_l I h sc) (md_le_trans_l I h ps size) hu
    (fun A ap => (witness ap).elim fun u k => md_le_trans_l I h (ZF.finite_countable_l I h hω k.2.2.1)
      (ZF.exists_inclusionInjection h I (sc.1.1.transitive ω sc.2)))
  obtain ⟨Q,qy,qd,orth⟩ := extract H he (md_small_by_l I h bc sb hs)
  obtain ⟨u,L,R,uf,q,ld,rd⟩ := split Q qy qd
  obtain ⟨A,_,ua⟩ := g.2.2 u uf
  obtain ⟨_,af,W,wd,L',R',s,bad⟩ := (sat u A).mp (existsCover u A ua)
  have ap := (p A).mpr ⟨u,ua⟩
  obtain ⟨n,nw,meet⟩ := md_finite_meet_bound_l I Z hω af (fun a aa => orth a ((hu a).mpr ⟨A,ap,aa⟩))
  obtain ⟨B,bb⟩ := KP.exists_unionOfTwo K W n
  have Bsmall := ideal.union W n B wd (bd n nw) bb
  have cover {V V'} (vQ : M.MemberSubset V Q) (vV : M.MemberSubset V V')
      (c : ∀ x, M.mem x V' → M.mem x W ∨ ∃ a, M.mem a A ∧ M.mem x a) :
      M.mem V D := ideal.sub V B Bsmall (fun x xv => (bb x).mpr ((c x (vV x xv)).imp_right
        (fun ⟨a,aa,xa⟩ => meet a aa x (vQ x xv) xa)))
  rcases bad with l | r
  · exact ld (cover (fun x xl => ((q.1 x).mp xl).1) (fun x xl => (s.1 x).mpr
      ⟨qy x ((q.1 x).mp xl).1,((q.1 x).mp xl).2⟩) l)
  · exact rd (cover (fun x xr => ((q.2 x).mp xr).1) (fun x xr => (s.2 x).mpr
      ⟨qy x ((q.2 x).mp xr).1,((q.2 x).mp xr).2⟩) r)

/-- 引理 3.2(1) 在原普通分裂族上的实例，两种理想共用同一个有限覆盖汇合。 -/
theorem md_uf_positive_l (Z : M.Models ZFC) {ω b s F : M.Domain}
    (hω : M.IsOmega ω) (sc : M.IsUncountableCardinal I ω s) (bn : Md_bnumber_d I ω b)
    (sb : M.mem s b) (size : M.CardinalLessOrEqual I F s)
    (sf : Md_sfamily_d ω F) (uf : Md_uf_d I ω F) : Md_positive_split_d I ω F := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  refine ⟨fun u uf => (sf.1 u uf).1,?_,?_⟩
  · intro E ad Y yw pos
    obtain ⟨D,d,read⟩ := md_bound_ideal_l h hω
    obtain ⟨u,L,R,fu,s,l,r⟩ := md_upgrade_l I Z hω sc bn.1 sb size d
      (fun n nw => (read n).mpr ⟨n,nw,fun _ => id⟩) (E := E) (Y := Y) (by
      intro H he hb
      have had : Co_ad_family0_d ω H := ⟨fun x xh => ad.1 x (he x xh),
        fun x xh y yh => ad.2 x (he x xh) y (he y yh)⟩
      have small := md_lt_b_of_card_l I h bn hb
      obtain ⟨Q,qy,co,orth⟩ := md_orth_extract_l I Z hω had small yw
        (fun A ah af => pos A (fun x xa => he x (ah x xa)) af)
      exact ⟨Q,qy,fun qd => (md_cof_iff_l K hω co.1).mp co ((read Q).mp qd),orth⟩) (by
      intro Q qy qd
      have qw : M.MemberSubset Q ω := fun x xq => yw x (qy x xq)
      have qc := (md_cof_iff_l K hω qw).mpr (fun b => qd ((read Q).mpr b))
      obtain ⟨u,fu,s⟩ := sf.2 Q qc
      obtain ⟨L,R,lr⟩ := md_slice_exists_l K Q u
      have lc : Md_cof_d ω L := ⟨fun x xl => qw x ((lr.1 x).mp xl).1,fun b bw =>
        (s.1 b bw).imp fun x hx => ⟨(lr.1 x).mpr ⟨hx.1,hx.2.2⟩,hx.2.1⟩⟩
      have rc : Md_cof_d ω R := ⟨fun x xr => qw x ((lr.2 x).mp xr).1,fun b bw =>
        (s.2 b bw).imp fun x hx => ⟨(lr.2 x).mpr ⟨hx.1,hx.2.2⟩,hx.2.1⟩⟩
      exact ⟨u,L,R,fu,lr,fun l => (md_cof_iff_l K hω lc.1).mp lc ((read L).mp l),
        fun r => (md_cof_iff_l K hω rc.1).mp rc ((read R).mp r)⟩)
    exact ⟨u,L,R,fu,s,(md_pos_covered_l I h hω (fun x xl => yw x ((s.1 x).mp xl).1) read).mpr l,
      (md_pos_covered_l I h hω (fun x xr => yw x ((s.2 x).mp xr).1) read).mpr r⟩
  · intro C E bc ad Y pos
    obtain ⟨D,d,read⟩ := md_thin_ideal_l I h hω bc
    have yw := md_support_nat_l I bc pos.1
    obtain ⟨u,L,R,fu,s,l,r⟩ := md_upgrade_l I Z hω sc bn.1 sb size d
      (fun n nw => (read n).mpr ⟨hω.transitive K n nw,md_thin_bdd_l I h hω ⟨n,nw,fun _ => id⟩⟩) (E := E) (Y := Y) (by
      intro H he hb
      have had : Co_ad_family0_d ω H := ⟨fun x xh => ad.1 x (he x xh),
        fun x xh y yh => ad.2 x (he x xh) y (he y yh)⟩
      have pY : Md_fat_pos_d I ω C H Y :=
        ⟨pos.1,fun ⟨A,W,ah,af,wt,cover⟩ => pos.2 ⟨A,W,fun x xa => he x (ah x xa),af,wt,cover⟩⟩
      obtain ⟨B,b⟩ := KP.exists_singleton K Y
      obtain ⟨G,g,rg⟩ := ZF.exists_constantFunction h I (source := ω) ((b Y).mpr rfl)
      obtain ⟨P,f,orth,almost⟩ := md_fat_extract_l I Z hω bc had (md_lt_b_of_card_l I h bn hb) g.1 g.2.1
        (fun i X ix => ((rg i X).mp ix).2.symm ▸ pY)
        (fun i j X W _ ix jw => ((rg j W).mp jw).2.trans (((rg i X).mp ix).2.symm) ▸ fun _ => id)
      obtain ⟨e,_,ew⟩ := hω.1.1
      obtain ⟨Q,W,q⟩ := md_slice_exists_l K P Y
      obtain ⟨k,kw,cut⟩ := almost e Y ((rg e Y).mpr ⟨ew,rfl⟩)
      have wt := md_thin_bdd_l I h hω (C := C) (X := W) ⟨k,kw,fun x xw => Classical.byContradiction fun nx =>
        ((q.2 x).mp xw).2 (cut x ((q.2 x).mp xw).1 nx)⟩
      have qf := md_fat_keep_l I h hω bc f (md_slice_union_l q) wt
      exact ⟨Q,fun x xq => ((q.1 x).mp xq).2,fun qd => (md_fat_iff_l I qf.1).mp qf ((read Q).mp qd).2,
        fun a ah => md_orth_sub_l (orth a ah) (fun x xq => ((q.1 x).mp xq).1) (fun _ => id)⟩) (by
      intro Q qy qd
      have qs := md_support_sub_l I pos.1 qy
      have qf := (md_fat_iff_l I qs).mpr (fun thin => qd ((read Q).mpr ⟨md_support_nat_l I bc qs,thin⟩))
      obtain ⟨u,L,R,fu,s,l,r⟩ := uf C bc Q qf
      exact ⟨u,L,R,fu,s,fun d => (md_fat_iff_l I l.1).mp l ((read L).mp d).2,
        fun d => (md_fat_iff_l I r.1).mp r ((read R).mp d).2⟩)
    have ls := md_support_sub_l I pos.1 (fun x xl => ((s.1 x).mp xl).1)
    have rs := md_support_sub_l I pos.1 (fun x xr => ((s.2 x).mp xr).1)
    exact ⟨u,L,R,fu,s,⟨ls,fun c => l ((md_fat_covered_l I h (md_support_nat_l I bc ls) read).mp c)⟩,
      ⟨rs,fun c => r ((md_fat_covered_l I h (md_support_nat_l I bc rs) read).mp c)⟩⟩

end PseudocompactMAD
