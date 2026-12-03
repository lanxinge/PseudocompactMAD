import PseudocompactMAD.FatEscape

/-! # 普通伪交与引理 4.1(1) -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_ord_splitting_d (ω κ E B S : M.Domain) : Prop where
  function : M.IsSetFunction I S
  total : ∀ i, M.mem i κ → ∀ p, M.IsSetFunctionFromTo I p i B → ∃ U, M.PairMember I p U S
  cofinal : ∀ Y, M.MemberSubset Y ω → Md_pos_d I ω E Y → ∀ i, M.mem i κ →
    ∃ j, M.mem j κ ∧ M.mem i j ∧ ∀ p, M.IsSetFunctionFromTo I p j B →
      ∃ U L R, M.PairMember I p U S ∧ Md_slice_d Y U L R ∧ Md_pos_d I ω E L ∧ Md_pos_d I ω E R

private set_predicate Md_ord_row_d / md_ord_row_m[𝒞] (ω H F i P) in M using I :=
  ⟪∃ Y, Formula.satisfies_orderedPairMem_iff(i, Y, F) ∧ P ⊆ Y ∧ Md_cof_d(ω, P) ∧ Md_orth_family_d(ω, H, P)⟫

private set_predicate Md_ord_pick_d / md_ord_pick_m[𝒞] (F Q p) in M using I :=
  ⟪∃ i x Y, OrderedPairConvention.Interpretation.satisfies_code_iff(p, i, x) ∧
    Formula.satisfies_orderedPairMem_iff(i, Y, F) ∧ x ∈ Y ∧ x ∈ Q⟫

/-- 合并各行的正交集以后，取递增对角得到正交伪交。 -/
theorem md_ord_extract_l (Z : M.Models ZFC) {ω H F X : M.Domain}
    (hω : M.IsOmega ω) (ad : Co_ad_family0_d ω H) (small : Md_lt_b_d I ω H)
    (xw : M.MemberSubset X ω) (f : M.IsSetFunction I F) (domain : M.IsDomainOf I ω F)
    (pos : ∀ i Y, M.PairMember I i Y F → M.MemberSubset Y X ∧ Md_pos_d I ω H Y)
    (nested : ∀ i j Y W, M.mem i j → M.PairMember I i Y F → M.PairMember I j W F → M.MemberSubset W Y) :
    ∃ R, M.MemberSubset R X ∧ Md_cof_d ω R ∧ Md_orth_family_d ω H R ∧
      ∀ i Y, M.PairMember I i Y F → Md_almost_d ω R Y := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 3 := {code := closedₛ md_ord_row_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push H |>.push F
  have sat i P : φ.denote η i P ↔ Md_ord_row_d I ω H F i P := readₛ md_ord_row_sat_l I ..
  obtain ⟨_,G,g,hg⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro i iw
    obtain ⟨Y,iy⟩ := (domain i).mp iw
    obtain ⟨P,py,cof,ort⟩ := md_orth_extract_l I Z hω ad small
      (fun x xy => xw x ((pos i Y iy).1 x xy)) (pos i Y iy).2
    exact ⟨P,(sat i P).mpr ⟨Y,iy,py,cof,ort⟩⟩)
  have row i P (ip : M.PairMember I i P G) := (sat i P).mp (hg i P ip)
  obtain ⟨Q,_,qo,almost⟩ := md_orth_amalgam_l I Z hω small g.1 g.2.1 (fun i P ip => by
    obtain ⟨_,_,_,inf,ort⟩ := row i P ip
    exact ⟨inf.1,ort⟩)
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct h I ω ω
  let ψ : UnarySchema 2 := {code := closedₛ md_ord_pick_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push Q
  have pick p : ψ.denote ξ p ↔ Md_ord_pick_d I F Q p := readₛ md_ord_pick_sat_l I ..
  obtain ⟨V,v⟩ := ZF.separation_exists_d h ψ ξ D
  obtain ⟨N,R,n,r,inf,rel,inc⟩ := md_diagonal_l I Z hω (R := V) (by
    intro i iw b bw
    obtain ⟨P,_,ip⟩ := g.2.2 i iw
    obtain ⟨Y,iy,py,cof,_⟩ := row i P ip
    obtain ⟨a,aw,pq⟩ := almost i P ip
    obtain ⟨m,mw,_,_,both⟩ := md_omega_max_l K hω aw bw
    obtain ⟨x,xp,mx⟩ := cof.2 m mw
    have xw := cof.1 x xp
    obtain ⟨ax,bx⟩ := both x xw mx
    obtain ⟨p,pix⟩ := I.total i x
    exact ⟨x,xw,bx,p,pix,(v p).mpr ⟨(dp p).mpr ⟨i,iw,x,xw,pix⟩,
      (pick p).mpr ⟨i,x,Y,pix,iy,py x xp,pq x xp (md_nat_asymm_l K hω xw ax)⟩⟩⟩)
  have entry {i x} (ix : M.PairMember I i x N) : ∃ Y, M.PairMember I i Y F ∧ M.mem x Y ∧ M.mem x Q := by
    obtain ⟨p,c,pv⟩ := rel i x ix
    obtain ⟨j,y,Y,c',jy,yY,yQ⟩ := (pick p).mp ((v p).mp pv).2
    obtain ⟨rfl,rfl⟩ := I.injective c c'
    exact ⟨Y,jy,yY,yQ⟩
  refine ⟨R,?_,inf,?_,?_⟩
  · intro x xr
    obtain ⟨i,ix⟩ := (r x).mp xr
    obtain ⟨Y,iy,xy,_⟩ := entry ix
    exact (pos i Y iy).1 x xy
  · exact fun e eh => md_orth_sub_l (qo e eh)
      (fun x xr => ((r x).mp xr).elim fun i ix => (entry ix).elim fun _ h => h.2.2) (fun _ => id)
  · intro i Y iy
    have iw := (domain i).mpr ⟨Y,iy⟩
    obtain ⟨b,bw,ib⟩ := n.2.2 i iw
    refine ⟨b,bw,fun x xr xb => ?_⟩
    obtain ⟨j,jx⟩ := (r x).mp xr
    obtain ⟨W,jw,xW,_⟩ := entry jx
    rcases o.wellOrder.linear.compare i iw j (n.input_mem_of_pairMember jx) with eq | ij | ji
    · have e := h.1.eq_of_same_members i j eq
      subst j
      exact f.2 i W Y jw iy ▸ xW
    · exact nested i j Y W ij iy jw x xW
    · exact (xb (inc j i x b ji jx ib)).elim

/-- 普通逃逸只用有界错误集，坏侧直接有界。 -/
theorem md_ordinary_escape_l (Z : M.Models ZFC) {ω κ χ b₀ E B S z o X T U ℓ : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (cf : M.IsCofinality I χ κ) (wc : M.mem ω χ)
    (bnum : Md_bnumber_d I ω b₀) (kb : M.CardinalLessOrEqual I κ b₀)
    (ad : Co_ad_family0_d ω E) (spl : Md_ord_splitting_d I ω κ E B S)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (ne : z ≠ o)
    (xw : M.MemberSubset X ω) (pos : Md_pos_d I ω E X) (u : M.IsFunctionSpace I U ω B)
    (small : ¬ M.CardinalLessOrEqual I U T) (down : Md_down_d I T)
    (old : M.IsSetInjectionFromTo I ℓ E T)
    (carried : ∀ e p, M.PairMember I e p ℓ → ∃ α, M.mem α κ ∧
      M.IsSetFunctionFromTo I p α B ∧ Md_old_label_d I ω z e p S) :
    ∃ δ ν r, M.mem δ κ ∧ ¬ M.mem ν T ∧ M.IsSetFunctionFromTo I ν δ B ∧
      Md_cof_d ω r ∧ M.MemberSubset r X ∧ Md_orth_family_d ω E r ∧ Md_old_label_d I ω z r ν S := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := κc.1.1
  have kl := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω)
    ⟨κc.1,ZF.exists_inclusionInjection h I (ko.transitive ω κc.2)⟩
  obtain ⟨D,di,d⟩ := md_bound_ideal_l h hω
  obtain ⟨J,ji,j⟩ := md_cover_ideal_l I h hω di (E := E)
  have sub {Y} (yx : M.MemberSubset Y X) : M.MemberSubset Y ω := fun x xy => xw x (yx x xy)
  have on {Y} (yx : M.MemberSubset Y X) : Md_pos_on_d J X Y ↔ Md_pos_d I ω E Y := by
    have eq := md_pos_covered_l I h (E := E) hω (sub yx) d
    exact ⟨fun a => eq.mpr fun b => a.2 ((j Y).mpr ⟨sub yx,b⟩),
      fun a => ⟨yx,fun yj => eq.mp a ((j Y).mp yj).2⟩⟩
  have search : Md_split_search_d I κ J X B S := ⟨spl.function,spl.total,fun Y y i ik => by
    obtain ⟨k,kk,ik,split⟩ := spl.cofinal Y (sub y.1) ((on y.1).mp y) i ik
    refine ⟨k,kk,ik,fun p fp => ?_⟩
    obtain ⟨V,L,R,pv,lr,l,r⟩ := split p fp
    exact ⟨V,L,R,pv,lr,(on (fun x xl => y.1 x ((lr.1 x).mp xl).1)).mpr l,
      (on (fun x xr => y.1 x ((lr.2 x).mp xr).1)).mpr r⟩⟩
  obtain ⟨δ,ν,F,p⟩ := md_escape_chain_l I Z hω kl κc.2 cf wc ji search bits ne ((on (fun _ => id)).mpr pos) u small
  obtain ⟨μ,H,mk,_,he,hm,rows⟩ := md_escape_cover_l I Z hω κc p (fun A aj => ((j A).mp aj).2) old.2 old.1.2.1
  obtain ⟨r,rx,inf,rh,almost⟩ := md_ord_extract_l I Z hω
    ⟨fun e eh => ad.1 e (he e eh),fun e eh f fh => ad.2 e (he e eh) f (he f fh)⟩
    (md_cover_lt_b_l I h κc.1 mk hm bnum kb) xw p.function p.domain (fun i Y iy => by
      obtain ⟨yx,yp⟩ := p.positive i Y iy
      exact ⟨yx,fun A ah => (on yx).mp ⟨yx,yp⟩ A (fun e ea => he e (ah e ea))⟩) p.decreasing
  have label : Md_old_label_d I ω z r ν S := by
    intro i b t ib tn
    obtain ⟨W,wh,_,wf,_,n,Y,A,t',b',V,Z₀,ny,tn',ib',tv,az,zd,cover⟩ :=
      rows i (p.label.input_mem_of_pairMember ib)
    have tt := tn.eq h.1 tn'
    have bb := p.label.1.2 i b b' ib ib'
    subst t'
    subst b'
    obtain ⟨a,aw,ry⟩ := almost n Y ny
    obtain ⟨g,gw,cut⟩ := md_finite_meet_bound_l I Z hω wf (fun e ew => rh e (wh e ew))
    obtain ⟨b₀,bw,zb⟩ := (d Z₀).mp zd
    obtain ⟨m,mw,am,gm,_⟩ := md_omega_max_l K hω aw gw
    obtain ⟨k,kw,mk,bk,_⟩ := md_omega_max_l K hω mw bw
    refine ⟨V,tv,k,kw,fun x xr xk => ?_⟩
    have xy := ry x xr (fun xa => xk (mk x (am x xa)))
    have bad : ¬ M.mem x A := fun xa => (cover x xa).elim (fun xz => xk (bk x (zb x xz)))
      (fun ⟨e,ew,xe⟩ => xk (mk x (gm x (cut e ew x xr xe))))
    exact ⟨fun xv => Classical.byContradiction fun bz => bad ((az x).mpr ⟨xy,.inr ⟨bz,xv⟩⟩),
      fun bz => Classical.byContradiction fun xv => bad ((az x).mpr ⟨xy,.inl ⟨bz,xv⟩⟩)⟩
  refine ⟨δ,ν,r,p.length,p.outside,p.label,inf,rx,?_,label⟩
  refine md_escape_orth_l I h hω ko p.length p.label p.outside down spl.function bits old carried ?_ rh label
  intro e l α el a ln
  obtain ⟨W,wh,_,_,owners,_⟩ := rows α a
  exact wh e (owners e l el ln)

end PseudocompactMAD
