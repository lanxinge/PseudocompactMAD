import PseudocompactMAD.SplitPacking
import PseudocompactMAD.Recursion

/-! # 整块分裂对几乎不交理想的正分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_large_cell_d / md_large_cell_m (D Y e) in M :=
  ⟪∃ P, Md_cell_d(Y,e,P) ∧ P ∉ D⟫

private set_predicate Md_cells_bound_d / md_cells_bound_m (D Y H) in M :=
  ⟪(∀ e ∈ H, ¬ Md_large_cell_d(D,Y,e)) →
    ∃ A ∈ D, ∀ x ∈ Y, (∃ e ∈ H, x ∈ e) → x ∈ A⟫

private theorem md_cells_bound_l (h : M.Models ZF) {ω D Y H : M.Domain}
    (hω : M.IsOmega ω) (d : Md_ideal_d (M := M) D) (hf : Finite_d I ω H) :
    Md_cells_bound_d D Y H := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ md_cells_bound_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => D,fun _ => D⟩ : Env M 1).push Y
  have sat H : φ.denote η H ↔ Md_cells_bound_d D Y H := readₛ md_cells_bound_sat_l ..
  apply (sat H).mp
  apply ZF.finite_ind_l I h hω φ η _ _ H hf
  · intro H empty
    obtain ⟨A,a⟩ := KP.exists_empty K
    exact (sat H).mpr fun _ => ⟨A,d.empty A a,fun _ _ ⟨e,eh,_⟩ => (empty e eh).elim⟩
  · intro G e H _ ih hg
    apply (sat H).mpr
    intro bad
    obtain ⟨A,a,cut⟩ := (sat G).mp ih (fun t tg => bad t ((hg t).mpr (.inl tg)))
    obtain ⟨B,b⟩ := KP.intersection_exists_d K Y e
    have bd : M.mem B D := Classical.byContradiction fun n => bad e ((hg e).mpr (.inr rfl)) ⟨B,b,n⟩
    obtain ⟨U,u⟩ := KP.exists_unionOfTwo K A B
    refine ⟨U,d.union A B U a bd u,fun x xy ⟨t,th,xt⟩ => (u x).mpr ?_⟩
    rcases (hg t).mp th with tg | rfl
    · exact .inl (cut x xy ⟨t,tg,xt⟩)
    · exact .inr ((b x).mpr ⟨xy,xt⟩)

private set_predicate Md_follow_cell_d / md_follow_cell_m[𝒞] (G Y i P) in M using I :=
  ⟪∃ e, Formula.satisfies_orderedPairMem_iff(i,e,G) ∧ Md_cell_d(Y,e,P)⟫

/-- 有限多个大交时删去它们；无限多个时同时分裂一列互异的大交。 -/
private theorem md_joint_positive_l (Z : M.Models ZFC) {ω D E W Y : M.Domain}
    (hω : M.IsOmega ω) (d : Md_ideal_d (M := M) D) (bd : ∀ n, M.mem n ω → M.mem n D)
    (ad : Co_ad_family0_d ω E) (pos : ¬ Md_covered_d I ω D E Y)
    (joint : ∀ G, M.IsSetFunction I G → M.IsDomainOf I ω G →
      (∀ i X, M.PairMember I i X G → M.MemberSubset X Y ∧ ¬ M.mem X D) →
      ∃ u, M.mem u W ∧ ∀ i X, M.PairMember I i X G →
        ∃ L R, Md_slice_d X u L R ∧ ¬ M.mem L D ∧ ¬ M.mem R D) :
    ∃ u L R, M.mem u W ∧ Md_slice_d Y u L R ∧ ¬ Md_covered_d I ω D E L ∧ ¬ Md_covered_d I ω D E R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ md_large_cell_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => D,fun _ => D⟩ : Env M 1).push Y
  have sat e : φ.denote η e ↔ Md_large_cell_d D Y e := readₛ md_large_cell_sat_l ..
  obtain ⟨H,Hf⟩ := ZF.separation_exists_d h φ η E
  have read e : M.mem e H ↔ M.mem e E ∧ Md_large_cell_d D Y e :=
    (Hf e).trans (and_congr_right fun _ => sat e)
  classical
  by_cases hf : Finite_d I ω H
  · obtain ⟨U,u⟩ := KP.exists_union K H
    obtain ⟨X,x⟩ := KP.difference_exists_d K U Y
    have xy : M.MemberSubset X Y := fun t tx => ((x t).mp tx).1
    have xd : ¬ M.mem X D := fun small => pos ⟨H,X,fun e eh => ((read e).mp eh).1,hf,small,fun t ty =>
      (Classical.em (M.mem t U)).elim (fun tu => .inr ((u t).mp tu)) (fun tu => .inl ((x t).mpr ⟨ty,tu⟩))⟩
    have keep {P : M.Domain} (px : M.MemberSubset P X) (pd : ¬ M.mem P D) :
        ¬ Md_covered_d I ω D E P := by
      rintro ⟨G,B,ge,gf,bd',cover⟩
      have small e (eg : M.mem e G) : ¬ Md_large_cell_d D P e := by
        rintro ⟨A,a,no⟩
        by_cases eh : M.mem e H
        · exact no (d.empty A fun t ta => ((x t).mp (px t ((a t).mp ta).1)).2
            ((u t).mpr ⟨e,eh,((a t).mp ta).2⟩))
        · obtain ⟨V,v⟩ := KP.intersection_exists_d K Y e
          have vd : M.mem V D := Classical.byContradiction fun n => eh ((read e).mpr ⟨ge e eg,V,v,n⟩)
          exact no (d.sub A V vd (fun t ta => (v t).mpr ⟨xy t (px t ((a t).mp ta).1),((a t).mp ta).2⟩))
      obtain ⟨A,a,cut⟩ := md_cells_bound_l I h hω d gf small
      obtain ⟨V,v⟩ := KP.exists_unionOfTwo K B A
      exact pd (d.sub P V (d.union B A V bd' a v) fun t tp =>
        (v t).mpr ((cover t tp).imp_right (cut t tp)))
    obtain ⟨B,b⟩ := KP.exists_singleton K X
    obtain ⟨G,g,rg⟩ := ZF.exists_constantFunction h I (source := ω) ((b X).mpr rfl)
    obtain ⟨u,uw,split⟩ := joint G g.1 g.2.1 (fun i A ia => ((rg i A).mp ia).2.symm ▸ ⟨xy,xd⟩)
    obtain ⟨e,_,ew⟩ := hω.1.1
    obtain ⟨L,R,s,ld,rd⟩ := split e X ((rg e X).mpr ⟨ew,rfl⟩)
    obtain ⟨P,Q,p⟩ := md_slice_exists_l K Y u
    have extend {A B : M.Domain} (ab : M.MemberSubset A B) (nc : ¬ Md_covered_d I ω D E A) :
        ¬ Md_covered_d I ω D E B := by
      rintro ⟨G,V,ge,gf,vd,cut⟩
      exact nc ⟨G,V,ge,gf,vd,fun t ta => cut t (ab t ta)⟩
    exact ⟨u,P,Q,uw,p,
      extend (fun t tl => (p.1 t).mpr ⟨xy t ((s.1 t).mp tl).1,((s.1 t).mp tl).2⟩)
        (keep (fun t tl => ((s.1 t).mp tl).1) ld),
      extend (fun t tr => (p.2 t).mpr ⟨xy t ((s.2 t).mp tr).1,((s.2 t).mp tr).2⟩)
        (keep (fun t tr => ((s.2 t).mp tr).1) rd)⟩
  · obtain ⟨G,g⟩ := md_omega_in_l I Z hω hf
    let ψ : BinarySchema 2 := {code := closedₛ md_follow_cell_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push Y
    have cell i P : ψ.denote ρ i P ↔ Md_follow_cell_d I G Y i P := readₛ md_follow_cell_sat_l I ..
    obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z ψ ρ ω (by
      intro i iw
      obtain ⟨e,eh,ie⟩ := g.1.2.2 i iw
      obtain ⟨P,p,_⟩ := ((read e).mp eh).2
      exact ⟨P,(cell i P).mpr ⟨e,ie,p⟩⟩)
    obtain ⟨u,uw,split⟩ := joint T t.1 t.2.1 (by
      intro i P ip
      obtain ⟨e,ie,p⟩ := (cell i P).mp (rt i P ip)
      obtain ⟨A,a,no⟩ := ((read e).mp (g.1.output_mem_of_pairMember ie)).2
      exact ⟨fun x xp => ((p x).mp xp).1,fun pd => no ((h.1.eq_of_same_members P A
        (fun x => (p x).trans (a x).symm)) ▸ pd)⟩)
    obtain ⟨L,R,s⟩ := md_slice_exists_l K Y u
    have keep {P : M.Domain} {Side : M.Domain → Prop}
        (p : ∀ x, M.mem x P ↔ M.mem x Y ∧ Side x)
        (side : ∀ i X, M.PairMember I i X T →
          ∃ A, (∀ x, M.mem x A ↔ M.mem x X ∧ Side x) ∧ ¬ M.mem A D) :
        ¬ Md_covered_d I ω D E P := by
      rintro ⟨J,V,je,jf,vd,cover⟩
      obtain ⟨i,e,ie,ej⟩ : ∃ i e, M.PairMember I i e G ∧ ¬ M.mem e J := by
        apply Classical.byContradiction
        intro no
        have sub : ∀ i e, M.PairMember I i e G → M.mem e J :=
          fun i e ie => Classical.byContradiction (fun ej => no ⟨i,e,ie,ej⟩)
        obtain ⟨b,bw,jb⟩ := jf
        exact ZF.omega_not_le_finite_l I h hω b bw (md_le_trans_l I h
          ⟨G,⟨g.1.1,g.1.2.1,fun i iw => (g.1.2.2 i iw).imp fun e a => ⟨sub i e a.2,a.2⟩⟩,g.2⟩ jb)
      have ee := ((read e).mp (g.1.output_mem_of_pairMember ie)).1
      obtain ⟨b,bw,cut⟩ := md_finite_meet_bound_l I Z hω jf (X := e)
        (fun v vj => ad.2 e ee v (je v vj) (fun eq => ej (eq ▸ vj)))
      obtain ⟨X,_,ix⟩ := t.2.2 i (g.1.input_mem_of_pairMember ie)
      obtain ⟨a,ia,x⟩ := (cell i X).mp (rt i X ix)
      have ea := g.1.1.2 i e a ie ia
      obtain ⟨A,part,no⟩ := side i X ix
      obtain ⟨B,bB⟩ := KP.exists_unionOfTwo K V b
      apply no (d.sub A B (d.union V b B vd (bd b bw) bB) ?_)
      intro z za
      obtain ⟨zx,zs⟩ := (part z).mp za
      obtain ⟨zy,ze⟩ := (x z).mp zx
      exact (bB z).mpr ((cover z ((p z).mpr ⟨zy,zs⟩)).imp_right
        (fun ⟨v,vj,zv⟩ => cut v vj z (ea.symm ▸ ze) zv))
    exact ⟨u,L,R,uw,s,
      keep s.1 (fun i X ix => (split i X ix).elim fun A ⟨_,a,ad,_⟩ => ⟨A,a.1,ad⟩),
      keep s.2 (fun i X ix => (split i X ix).elim fun A ⟨B,a,_,bd⟩ => ⟨B,a.2,bd⟩)⟩

/-- 命题 3.1 的两种正分裂，共用有界或薄集理想上的有限／无限大交分类。 -/
theorem md_whole_positive_l (Z : M.Models ZFC) {ω W : M.Domain}
    (hω : M.IsOmega ω) (w : Md_whole_split_d I ω W) : Md_positive_split_d I ω W := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  refine ⟨w.1,?_,?_⟩
  · intro E ad Y yw pos
    obtain ⟨D,d,read⟩ := md_bound_ideal_l h hω
    obtain ⟨u,L,R,uw,s,l,r⟩ := md_joint_positive_l I Z hω d (fun n nw => (read n).mpr ⟨n,nw,fun _ => id⟩)
      ad ((md_pos_covered_l I h hω yw read).mp pos) (W := W) (by
        intro G g dom sub
        obtain ⟨u,uw,rs⟩ := md_whole_sim_cof_l I Z hω w g dom (fun i A ia =>
          (md_cof_iff_l K hω (fun x xa => yw x ((sub i A ia).1 x xa))).mpr
            (fun a => (sub i A ia).2 ((read A).mpr a)))
        exact ⟨u,uw,fun i A ia => (rs i A ia).imp fun L ⟨R,s,l,r⟩ => ⟨R,s,
          fun b => (md_cof_iff_l K hω l.1).mp l ((read L).mp b),
          fun b => (md_cof_iff_l K hω r.1).mp r ((read R).mp b)⟩⟩)
    exact ⟨u,L,R,uw,s,(md_pos_covered_l I h hω (fun x xl => yw x ((s.1 x).mp xl).1) read).mpr l,
      (md_pos_covered_l I h hω (fun x xr => yw x ((s.2 x).mp xr).1) read).mpr r⟩
  · intro C E c ad Y pos
    obtain ⟨D,d,read⟩ := md_thin_ideal_l I h hω c
    have yw := md_support_nat_l I c pos.1
    obtain ⟨u,L,R,uw,s,l,r⟩ := md_joint_positive_l I Z hω d
      (fun n nw => (read n).mpr ⟨hω.transitive K n nw,md_thin_bdd_l I h hω ⟨n,nw,fun _ => id⟩⟩)
      ad (fun a => pos.2 ((md_fat_covered_l I h yw read).mpr a)) (W := W) (by
        intro G g dom sub
        obtain ⟨u,uw,rs⟩ := md_whole_sim_fat_l I Z hω w c g dom (fun i A ia =>
          (md_fat_iff_l I (md_support_sub_l I pos.1 (sub i A ia).1)).mpr
            (fun a => (sub i A ia).2 ((read A).mpr ⟨fun x xa => yw x ((sub i A ia).1 x xa),a⟩)))
        exact ⟨u,uw,fun i A ia => (rs i A ia).imp fun L ⟨R,s,l,r⟩ => ⟨R,s,
          fun b => (md_fat_iff_l I l.1).mp l ((read L).mp b).2,
          fun b => (md_fat_iff_l I r.1).mp r ((read R).mp b).2⟩⟩)
    exact ⟨u,L,R,uw,s,
      ⟨md_support_sub_l I pos.1 (fun x xl => ((s.1 x).mp xl).1),
       fun b => l ((md_fat_covered_l I h (fun x xl => yw x ((s.1 x).mp xl).1) read).mp b)⟩,
      ⟨md_support_sub_l I pos.1 (fun x xr => ((s.2 x).mp xr).1),
       fun b => r ((md_fat_covered_l I h (fun x xr => yw x ((s.2 x).mp xr).1) read).mp b)⟩⟩

end PseudocompactMAD
