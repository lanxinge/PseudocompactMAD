import PseudocompactMAD.FatExtract

/-! # 普通逃逸与胖逃逸共用的实际小集理想 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_ideal_d (J : M.Domain) : Prop where
  empty : ∀ e, (∀ x, ¬ M.mem x e) → M.mem e J
  sub : ∀ A B, M.mem B J → M.MemberSubset A B → M.mem A J
  union : ∀ A B U, M.mem A J → M.mem B J → M.IsUnionOfTwo U A B → M.mem U J

set_predicate Md_pos_on_d / md_pos_on_m (J X Y) in M :=
  ⟪Y ⊆ X ∧ Y ∉ J⟫

set_predicate Md_covered_d / md_covered_m[𝒞] (ω D E Y) in M using I :=
  ⟪∃ H Z, H ⊆ E ∧ Finite_d(ω, H) ∧ Z ∈ D ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ e ∈ H, x ∈ e⟫

private theorem md_small_ideal_l (h : M.Models ZF) {ω : M.Domain} {n : Nat}
    (φ : UnarySchema n) (η : Env M n)
    (empty : ∀ e, (∀ x, ¬ M.mem x e) → φ.denote η e)
    (sub : ∀ A B, φ.denote η B → M.MemberSubset A B → φ.denote η A)
    (union : ∀ A B U, φ.denote η A → φ.denote η B → M.IsUnionOfTwo U A B → φ.denote η U) :
    ∃ J, Md_ideal_d (M := M) J ∧ ∀ A, M.mem A J ↔ M.MemberSubset A ω ∧ φ.denote η A := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  obtain ⟨J,j⟩ := ZF.separation_exists_d h φ η P
  have read A := (j A).trans (and_congr_left fun _ => p A)
  exact ⟨J,⟨fun e ee => (read e).mpr ⟨fun x xe => (ee x xe).elim,empty e ee⟩,
    fun A B b a => (read A).mpr ⟨fun x xa => ((read B).mp b).1 x (a x xa),sub A B ((read B).mp b).2 a⟩,
    fun A B U a b u => (read U).mpr ⟨fun x xu => ((u x).mp xu).elim (((read A).mp a).1 x) (((read B).mp b).1 x),
      union A B U ((read A).mp a).2 ((read B).mp b).2 u⟩⟩,read⟩

theorem md_bound_ideal_l (h : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ D, Md_ideal_d (M := M) D ∧ ∀ A, M.mem A D ↔ Md_bdd_d ω A := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_bdd_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat A : φ.denote η A ↔ Md_bdd_d ω A := readₛ md_bdd_sat_l ..
  obtain ⟨D,d,read⟩ := md_small_ideal_l h (ω := ω) φ η
    (fun e ee => (sat e).mpr ((hω.1.1).imp fun z hz => ⟨hz.2,fun x xe => (ee x xe).elim⟩))
    (fun A B b ab => (sat A).mpr (((sat B).mp b).imp fun k a => ⟨a.1,fun x xa => a.2 x (ab x xa)⟩))
    (fun A B U a b u => (sat U).mpr (by
      obtain ⟨i,iw,ia⟩ := (sat A).mp a
      obtain ⟨j,jw,jb⟩ := (sat B).mp b
      obtain ⟨k,kw,ik,jk,_⟩ := md_omega_max_l K hω iw jw
      exact ⟨k,kw,fun x xu => ((u x).mp xu).elim (fun xx => ik x (ia x xx)) (fun xx => jk x (jb x xx))⟩))
  exact ⟨D,d,fun A => (read A).trans ⟨fun a => (sat A).mp a.2,fun a => ⟨fun x xa => by
    obtain ⟨k,kw,cut⟩ := a
    exact (hω.isOrdinal K).transitive k kw x (cut x xa),(sat A).mpr a⟩⟩⟩

theorem md_thin_ideal_l (h : M.Models ZF) {ω C : M.Domain} (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) :
    ∃ D, Md_ideal_d (M := M) D ∧ ∀ A, M.mem A D ↔ M.MemberSubset A ω ∧ Md_thin_d I ω C A := by
  let φ : UnarySchema 2 := {code := closedₛ md_thin_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C
  have sat A : φ.denote η A ↔ Md_thin_d I ω C A := readₛ md_thin_sat_l I h.1 ..
  obtain ⟨D,d,s⟩ := md_small_ideal_l h (ω := ω) φ η
    (fun e ee => (sat e).mpr (md_thin_bdd_l I h hω ((hω.1.1).imp fun z hz => ⟨hz.2,fun x xe => (ee x xe).elim⟩)))
    (fun A B b ab => (sat A).mpr (md_thin_sub_l I h ((sat B).mp b) ab))
    (fun A B U a b u => (sat U).mpr (md_thin_union_l I h hω c ((sat A).mp a) ((sat B).mp b) u))
  exact ⟨D,d,fun A => (s A).trans (and_congr_right fun _ => sat A)⟩

theorem md_cover_ideal_l (h : M.Models ZF) {ω D E : M.Domain} (hω : M.IsOmega ω) (d : Md_ideal_d (M := M) D) :
    ∃ J, Md_ideal_d (M := M) J ∧ ∀ A, M.mem A J ↔ M.MemberSubset A ω ∧ Md_covered_d I ω D E A := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 3 := {code := closedₛ md_covered_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push D |>.push E
  have sat A : φ.denote η A ↔ Md_covered_d I ω D E A := readₛ md_covered_sat_l I h.1 ..
  obtain ⟨J,j,s⟩ := md_small_ideal_l h (ω := ω) φ η (fun e ee => (sat e).mpr
    ⟨e,e,fun x xe => (ee x xe).elim,ZF.finite_empty_l I h hω ee,d.empty e ee,fun x xe => (ee x xe).elim⟩)
    (fun A B b ab => (sat A).mpr (by
      obtain ⟨H,W,he,hf,wd,a⟩ := (sat B).mp b
      exact ⟨H,W,he,hf,wd,fun x xa => a x (ab x xa)⟩))
    (fun A B U a b u => (sat U).mpr (by
      obtain ⟨H,P,he,hf,pd,ah⟩ := (sat A).mp a
      obtain ⟨G,Q,ge,gf,qd,bg⟩ := (sat B).mp b
      obtain ⟨W,w⟩ := KP.exists_unionOfTwo K H G
      obtain ⟨V,v⟩ := KP.exists_unionOfTwo K P Q
      exact ⟨W,V,fun x xw => ((w x).mp xw).elim (he x) (ge x),
        ZF.finite_union_l I h hω hf gf w,d.union P Q V pd qd v,fun x xu => ((u x).mp xu).elim
          (fun xa => (ah x xa).imp (fun xp => (v x).mpr (.inl xp)) (fun ⟨e,eh,xe⟩ => ⟨e,(w e).mpr (.inl eh),xe⟩))
          (fun xb => (bg x xb).imp (fun xq => (v x).mpr (.inr xq)) (fun ⟨e,eg,xe⟩ => ⟨e,(w e).mpr (.inr eg),xe⟩))⟩))
  exact ⟨J,j,fun A => (s A).trans (and_congr_right fun _ => sat A)⟩

/-- 普通理想的两种写法：有限成员加一个有界集，或每个这样的覆盖都有遗漏。 -/
theorem md_pos_covered_l (h : M.Models ZF) {ω D E Y : M.Domain}
    (hω : M.IsOmega ω) (yw : M.MemberSubset Y ω) (d : ∀ A, M.mem A D ↔ Md_bdd_d ω A) :
    Md_pos_d I ω E Y ↔ ¬ Md_covered_d I ω D E Y := by
  let K := ZF.modelsKP h
  refine ⟨fun pos ⟨H,A,he,hf,ad,a⟩ => ?_,fun no H he hf b bw => ?_⟩
  · obtain ⟨k,kw,cut⟩ := (d A).mp ad
    obtain ⟨x,xy,kx,xH⟩ := pos H he hf k kw
    exact (a x xy).elim (fun xa => md_nat_asymm_l K hω (yw x xy) kx (cut x xa)) (fun ⟨e,eh,xe⟩ => xH e eh xe)
  · obtain ⟨s,bs,sw⟩ := hω.1.2 b bw
    apply Classical.byContradiction
    intro miss
    refine no ⟨H,s,he,hf,(d s).mpr ⟨s,sw,fun _ => id⟩,fun x xy => ?_⟩
    by_cases bx : M.mem b x
    · exact .inr (Classical.byContradiction fun none => miss ⟨x,xy,bx,fun e eh xe => none ⟨e,eh,xe⟩⟩)
    · exact .inl (md_mem_succ_l K hω (yw x xy) bw bs bx)

/-- 胖逃逸的错误集可先与 ω 相交，再进入实际薄理想。 -/
theorem md_fat_covered_l (h : M.Models ZF) {ω C D E Y : M.Domain}
    (yw : M.MemberSubset Y ω) (d : ∀ A, M.mem A D ↔ M.MemberSubset A ω ∧ Md_thin_d I ω C A) :
    Md_fat_cover_d I ω C E Y ↔ Md_covered_d I ω D E Y := by
  constructor
  · rintro ⟨H,Z,he,hf,zt,a⟩
    obtain ⟨V,v⟩ := KP.intersection_exists_d (ZF.modelsKP h) Z ω
    exact ⟨H,V,he,hf,(d V).mpr ⟨fun x xv => ((v x).mp xv).2,
      md_thin_sub_l I h zt (fun x xv => ((v x).mp xv).1)⟩,
        fun x xy => (a x xy).imp_left (fun xz => (v x).mpr ⟨xz,yw x xy⟩)⟩
  · rintro ⟨H,Z,he,hf,zd,a⟩
    exact ⟨H,Z,he,hf,((d Z).mp zd).2,a⟩

end PseudocompactMAD
