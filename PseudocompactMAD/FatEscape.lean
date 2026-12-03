import PseudocompactMAD.EscapeCut

/-! # 引理 4.1(2)：胖逃逸 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- (H3) 的块内表述，每个指定坏侧以它和胖集的交集给出。 -/
def Md_directional_d (ω κ C : M.Domain) : Prop :=
  ∀ Q D, Md_fat_d I ω C Q → M.CardinalLess I D κ →
    (∀ A, M.mem A D → Md_thin_d I ω C A) →
    ∃ R, M.MemberSubset R Q ∧ Md_fat_d I ω C R ∧ Md_orth_family_d ω D R

/-- 去掉薄的一侧，剩下的一侧仍然胖。 -/
theorem md_fat_keep_l (h : M.Models ZF) {ω C X L R : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (x : Md_fat_d I ω C X)
    (u : M.IsUnionOfTwo X L R) (t : Md_thin_d I ω C R) : Md_fat_d I ω C L :=
  (md_fat_iff_l I (md_support_sub_l I x.1 (fun a al => (u a).mpr (.inl al)))).mpr
    fun l => (md_fat_iff_l I x.1).mp x (md_thin_union_l I h hω c l t u)

private set_predicate Md_thin_side_d / md_thin_side_m[𝒞] (ω C S z ν Q j A) in M using I :=
  ⟪∃ t b U, Formula.satisfies_isRestriction_iff(t, ν, j) ∧
    Formula.satisfies_orderedPairMem_iff(j, b, ν) ∧ Formula.satisfies_orderedPairMem_iff(t, U, S) ∧
    Md_other_side_d(b, z, U, Q, A) ∧ Md_thin_d(ω, C, A)⟫

/-- 覆盖中的薄集加上两段有界例外，仍然是薄集。 -/
private theorem md_escape_thin_l (Z : M.Models ZFC) {ω C Q Y A U b z W V : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (qy : Md_almost_d ω Q Y)
    (q : Md_orth_family_d ω W Q) (f : Finite_d I ω W) (v : Md_thin_d I ω C V)
    (side : Md_other_side_d b z U Q A)
    (cover : ∀ x, M.mem x Y → M.mem x A → M.mem x V ∨ ∃ e, M.mem e W ∧ M.mem x e) :
    Md_thin_d I ω C A := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨a,aw,qa⟩ := qy
  obtain ⟨d,dw,qd⟩ := md_finite_meet_bound_l I Z hω f q
  obtain ⟨m,mw,am,dm,_⟩ := md_omega_max_l K hω aw dw
  obtain ⟨L,l⟩ := KP.exists_unionOfTwo K V m
  refine md_thin_sub_l I h (md_thin_union_l I h hω c v
    (md_thin_bdd_l I h hω ⟨m,mw,fun _ => id⟩) l) (fun x xa => (l x).mpr ?_)
  by_cases xm : M.mem x m
  · exact .inr xm
  · have xq := ((side x).mp xa).1
    exact (cover x (qa x xq (fun xₐ => xm (am x xₐ))) xa).imp_right
      fun ⟨e,ew,xe⟩ => dm x (qd e ew x xq xe)

/-- 第一个不同位的两个标签共用一个分裂集，交集落在两个例外界的最大值以下。 -/
theorem md_label_orth_l (h : M.Models ZF) {ω α δ B z o S P Q p q : M.Domain}
    (hω : M.IsOmega ω) (oα : M.IsOrdinal α) (ad : M.MemberSubset α δ)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o)
    (sf : M.IsSetFunction I S) (pF : M.IsSetFunctionFromTo I p α B)
    (qF : M.IsSetFunctionFromTo I q δ B) (neq : ¬ M.MemberSubset p q)
    (pc : Md_old_label_d I ω z P p S) (qc : Md_old_label_d I ω z Q q S) : Md_orth_d ω P Q := by
  obtain ⟨s,sq⟩ := ZF.exists_restriction h I q α
  have sF := sq.isSetFunctionFromTo qF ad
  have sub := (Descriptive.ds_restrict_iff_l I sF qF.1).mp sq
  obtain ⟨j,ja,ag,b,d,jb,sd,bd⟩ := md_first_diff_ord_l I h oα pF sF (fun e => neq (e ▸ sub))
  obtain ⟨t,tp⟩ := ZF.exists_restriction h I p j
  obtain ⟨v,vs⟩ := ZF.exists_restriction h I s j
  have jd := oα.transitive j ja
  have e := md_agree_restr_l I h.1 (tp.isSetFunctionFromTo pF jd) (vs.isSetFunctionFromTo sF jd) tp vs ag
  subst v
  obtain ⟨U,tU,k,kw,px⟩ := pc j b t jb tp
  obtain ⟨V,tV,l,lw,qx⟩ := qc j d t ((sq.2 j d).mp sd).2 (md_restrict_trans_l I vs sq jd)
  have e := sf.2 t U V tU tV
  subst V
  obtain ⟨m,mw,km,lm,_⟩ := md_omega_max_l (ZF.modelsKP h) hω kw lw
  refine ⟨m,mw,fun x xp xq => Classical.byContradiction fun xm => ?_⟩
  have e := (px x xp (fun xk => xm (km x xk))).symm.trans (qx x xq (fun xl => xm (lm x xl)))
  apply bd
  rcases (bits b).mp (pF.output_mem_of_pairMember jb) with bz | bo
  · exact bz.trans (e.mp bz).symm
  rcases (bits d).mp (qF.output_mem_of_pairMember ((sq.2 j d).mp sd).2) with az | ao
  · exact (e.mpr az).trans az.symm
  · exact bo.trans ao.symm

/-- 同一条逃逸路径上的旧前缀主人已经收入 H，其余旧标签与新标签不相容。 -/
theorem md_escape_orth_l (h : M.Models ZF) {ω κ E B S z o T ℓ H r δ ν : M.Domain}
    (hω : M.IsOmega ω) (ko : M.IsOrdinal κ) (dk : M.mem δ κ)
    (nv : M.IsSetFunctionFromTo I ν δ B) (nt : ¬ M.mem ν T) (down : Md_down_d I T)
    (s : M.IsSetFunction I S) (bits : ∀ a, M.mem a B ↔ a = z ∨ a = o)
    (old : M.IsSetInjectionFromTo I ℓ E T)
    (carried : ∀ e p, M.PairMember I e p ℓ → ∃ α, M.mem α κ ∧
      M.IsSetFunctionFromTo I p α B ∧ Md_old_label_d I ω z e p S)
    (owners : ∀ e l α, M.PairMember I e l ℓ → M.mem α δ → M.IsRestrictionOf I l ν α → M.mem e H)
    (rH : Md_orth_family_d ω H r) (label : Md_old_label_d I ω z r ν S) :
    Md_orth_family_d ω E r := by
  let K := ZF.modelsKP h
  intro e ee
  obtain ⟨l,lt,el⟩ := old.1.2.2 e ee
  obtain ⟨α,ak,lf,lc⟩ := carried e l el

  -- 旧标签是 ν 的前缀时，其主人已被收入 H。
  have short (aδ : M.MemberSubset α δ) : Md_orth_d ω r e := by
    classical
    by_cases sub : M.MemberSubset l ν
    · have a : M.mem α δ := by
        rcases ko.wellOrder.linear.compare α ak δ dk with eq | a | a
        · have eq := h.1.eq_of_same_members α δ eq
          subst α
          exact (nt ((md_common_graph_l I h.1 lf nv nv.1 sub (fun _ => id)) ▸ lt)).elim
        · exact a
        · exact (KP.mem_irrefl_d K δ (aδ δ a)).elim
      exact rH e (owners e l α el a ((Descriptive.ds_restrict_iff_l I lf nv.1).mpr sub))
    · exact md_orth_symm_l (md_label_orth_l I h hω (ko.mem ak) aδ bits s lf nv sub lc label)
  rcases ko.wellOrder.linear.compare α ak δ dk with eq | a | a
  · exact short (fun x => (eq x).mp)
  · exact short ((ko.mem dk).transitive α a)
  · exact md_label_orth_l I h hω (ko.mem dk) ((ko.mem ak).transitive δ a) bits s
      nv lf (fun sub => nt (down l lt δ α lf.2.1 a ν
        ((Descriptive.ds_restrict_iff_l I nv lf.1).mpr sub))) label lc

theorem md_cover_lt_b_l (h : M.Models ZF) {ω κ b μ H : M.Domain}
    (κc : M.IsCardinal I κ) (mk : M.mem μ κ) (hm : M.CardinalLessOrEqual I H μ)
    (bnum : Md_bnumber_d I ω b) (kb : M.CardinalLessOrEqual I κ b) : Md_lt_b_d I ω H :=
  md_lt_b_of_card_l I h bnum ⟨md_le_trans_l I h (md_small_by_l I h κc mk hm).1 kb,
    fun eq => (ZF.cardinal_not_le_member_l I h κc mk) (md_le_trans_l I h kb
      (md_le_trans_l I h ((eq.symm h I).imp fun _ f => f.1) hm))⟩

/-- 模型内的胖逃逸。输出的逐坐标携带条件可直接交给同步候补引理。 -/
theorem md_fat_escape_l (Z : M.Models ZFC) {ω κ χ b₀ C E B S z o X T U ℓ : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal I ω κ)
    (cf : M.IsCofinality I χ κ) (wc : M.mem ω χ)
    (bnum : Md_bnumber_d I ω b₀) (kb : M.CardinalLessOrEqual I κ b₀)
    (c : Md_blocks_d I ω C) (ad : Co_ad_family0_d ω E)
    (spl : Md_fat_splitting_d I ω κ C E B S) (dir : Md_directional_d I ω κ C)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (ne : z ≠ o)
    (pos : Md_fat_pos_d I ω C E X) (u : M.IsFunctionSpace I U ω B)
    (small : ¬ M.CardinalLessOrEqual I U T) (down : Md_down_d I T)
    (old : M.IsSetInjectionFromTo I ℓ E T)
    (carried : ∀ e p, M.PairMember I e p ℓ → ∃ α, M.mem α κ ∧
      M.IsSetFunctionFromTo I p α B ∧ Md_old_label_d I ω z e p S) :
    ∃ δ ν r, M.mem δ κ ∧ ¬ M.mem ν T ∧ M.IsSetFunctionFromTo I ν δ B ∧
      Md_fat_d I ω C r ∧ M.MemberSubset r X ∧ Md_orth_family_d ω E r ∧ Md_old_label_d I ω z r ν S := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let ko := κc.1.1
  have kl := ZF.infiniteCardinal_isLimitOrdinal h I hω (ZF.omega_cardinal_l I h hω)
    ⟨κc.1,ZF.exists_inclusionInjection h I (ko.transitive ω κc.2)⟩
  obtain ⟨D,di,d⟩ := md_thin_ideal_l I h hω c
  obtain ⟨J,ji,j⟩ := md_cover_ideal_l I h hω di (E := E)
  have xw := md_support_nat_l I c pos.1
  have on {Y} (yx : M.MemberSubset Y X) : Md_pos_on_d J X Y ↔ Md_fat_pos_d I ω C E Y := by
    have yw : M.MemberSubset Y ω := fun x xy => xw x (yx x xy)
    have eq : M.mem Y J ↔ Md_fat_cover_d I ω C E Y :=
      (j Y).trans ⟨fun a => (md_fat_covered_l I h yw d).mpr a.2,
        fun a => ⟨yw,(md_fat_covered_l I h yw d).mp a⟩⟩
    exact ⟨fun a => ⟨md_support_sub_l I pos.1 yx,fun c => a.2 (eq.mpr c)⟩,
      fun a => ⟨yx,fun b => a.2 (eq.mp b)⟩⟩
  have search : Md_split_search_d I κ J X B S := ⟨spl.function,spl.total,fun Y y i ik => by
    obtain ⟨k,kk,ik,split⟩ := spl.cofinal Y ((on y.1).mp y) i ik
    refine ⟨k,kk,ik,fun p fp => ?_⟩
    obtain ⟨V,L,R,pv,lr,l,r⟩ := split p fp
    exact ⟨V,L,R,pv,lr,(on (fun x xl => y.1 x ((lr.1 x).mp xl).1)).mpr l,
      (on (fun x xr => y.1 x ((lr.2 x).mp xr).1)).mpr r⟩⟩
  obtain ⟨δ,ν,F,p⟩ := md_escape_chain_l I Z hω kl κc.2 cf wc ji search bits ne ((on (fun _ => id)).mpr pos) u small
  obtain ⟨μ,H,mk,dm,he,hm,rows⟩ := md_escape_cover_l I Z hω κc p
    (fun A aj => ((j A).mp aj).2) old.2 old.1.2.1
  -- 先对小族 H 取胖伪交，再与原集合 X 相交。
  obtain ⟨P,pf,ph,py⟩ := md_fat_extract_l I Z hω c
    ⟨fun e eh => ad.1 e (he e eh),fun e eh f fh => ad.2 e (he e eh) f (he f fh)⟩
    (md_cover_lt_b_l I h κc.1 mk hm bnum kb) p.function p.domain
    (fun i Y iy => by
      have py := (on (p.positive i Y iy).1).mp (p.positive i Y iy)
      exact ⟨py.1,fun y => py.2 (md_cover_fam_mono_l I y he)⟩)
    p.decreasing
  obtain ⟨Q,L,q⟩ := md_slice_exists_l K P X
  have qp : M.MemberSubset Q P := fun x xq => ((q.1 x).mp xq).1
  obtain ⟨j,_,jw⟩ := hω.1.1
  obtain ⟨Y,jy⟩ := (p.domain j).mp jw
  obtain ⟨a,aw,pa⟩ := py j Y jy
  have lb : Md_bdd_d ω L := ⟨a,aw,fun x xl => Classical.byContradiction fun xa =>
    ((q.2 x).mp xl).2 ((p.positive j Y jy).1 x (pa x ((q.2 x).mp xl).1 xa))⟩
  have qf := md_fat_keep_l I h hω c pf (md_slice_union_l q) (md_thin_bdd_l I h hω lb)
  have qh : Md_orth_family_d ω H Q := fun e eh => md_orth_sub_l (ph e eh) qp (fun _ => id)
  -- 每个坏侧在 Q 上都是薄集，收集全部坏侧后统一稀化。
  let φ : BinarySchema 6 := {
    code := closedₛ md_thin_side_m 𝒞 (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push S |>.push z |>.push ν |>.push Q
  have sat j A : φ.denote η j A ↔ Md_thin_side_d I ω C S z ν Q j A :=
    readₛ md_thin_side_sat_l I h.1 ..
  obtain ⟨_,G,g,hg⟩ := ZFC.collect_choice_l I Z φ η δ (by
    intro j jd
    obtain ⟨W,wh,_,wf,_,n,Y,A,t,b,U,V,ny,tn,jb,tu,side,vt,cover⟩ := rows j jd
    obtain ⟨R,r⟩ := md_other_side_exists_l K b z U Q
    have qy : Md_almost_d ω Q Y := (py n Y ny).imp fun _ a => ⟨a.1,fun x xq => a.2 x (qp x xq)⟩
    refine ⟨R,(sat j R).mpr ⟨t,b,U,tn,jb,tu,r,md_escape_thin_l I Z hω c qy
      (fun e ew => qh e (wh e ew)) wf ((d V).mp vt).2 r (fun x xy xr => cover x ((side x).mpr ⟨xy,((r x).mp xr).2⟩))⟩⟩)
  have row j A (ja : M.PairMember I j A G) := (sat j A).mp (hg j A ja)
  obtain ⟨D,d,dd⟩ := md_range_card_l I Z g.1 g.2.1
  obtain ⟨r,rq,rf,rd⟩ := dir Q D qf (md_small_by_l I h κc.1 mk (md_le_trans_l I h dd dm))
    (fun A ad => by
      obtain ⟨j,ja⟩ := (d A).mp ad
      obtain ⟨_,_,_,_,_,_,_,t⟩ := row j A ja
      exact t)
  have label : Md_old_label_d I ω z r ν S := by
    intro j b t jb tn
    obtain ⟨A,_,ja⟩ := g.2.2 j (p.label.input_mem_of_pairMember jb)
    obtain ⟨v,c,U,vn,jc,vu,a,_⟩ := row j A ja
    have e := tn.eq h.1 vn
    subst v
    have e := p.label.1.2 j b c jb jc
    subst c
    obtain ⟨n,nw,nA⟩ := rd A ((d A).mpr ⟨j,ja⟩)
    refine ⟨U,vu,n,nw,fun x xr xn => ?_⟩
    have out : ¬ M.mem x A := fun xa => xn (nA x xr xa)
    exact ⟨fun xu => Classical.byContradiction fun bz => out ((a x).mpr ⟨rq x xr,.inr ⟨bz,xu⟩⟩),
      fun bz => Classical.byContradiction fun xu => out ((a x).mpr ⟨rq x xr,.inl ⟨bz,xu⟩⟩)⟩
  refine ⟨δ,ν,r,p.length,p.outside,p.label,rf,fun x xr => ((q.1 x).mp (rq x xr)).2,?_,label⟩
  refine md_escape_orth_l I h hω ko p.length p.label p.outside down spl.function bits old carried ?_
    (fun e eh => md_orth_sub_l (qh e eh) rq (fun _ => id)) label
  intro e l α el a ln
  obtain ⟨W,wh,_,_,owner,_⟩ := rows α a
  exact wh e (owner e l el ln)

end PseudocompactMAD
