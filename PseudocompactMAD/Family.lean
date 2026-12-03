import PseudocompactMAD.Agreement

/-! # 由所有内部二进制分支得到同域的几乎不交选择族 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_samples_d / md_samples_m[𝒞] (ω C N H F R) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F, ω, ω) ∧ Formula.satisfies_isRange_iff(R, F) ∧
    ∀ k x, Formula.satisfies_orderedPairMem_iff(k, x, F) → Md_point_d(C, N, H, k, x)⟫

set_predicate Md_value_d / md_value_m[𝒞] (ω C P W G K N J z o f R) in M using I :=
  ⟪Md_selector_d(ω, C, J, R) ∧ R ⊆ P ∧
    ∃ H F, Md_walk_d(ω, W, G, K, f, z, o, P, H) ∧ Md_samples_d(ω, C, N, H, F, R)⟫

private theorem md_sample_index_l {ω C N H F R k j x : M.Domain}
    (hC : Md_blocks_d I ω C) (inj : M.IsSetInjective I N)
    (data : Md_samples_d I ω C N H F R) :
    M.PairMember I k x F → M.PairMember I j x F → k = j := by
  intro kx jx
  obtain ⟨n,A,Q,kn,na,_,xa,_⟩ := data.2.2 k x kx
  obtain ⟨m,B,P,jm,mb,_,xb,_⟩ := data.2.2 j x jx
  have e : n = m := Classical.byContradiction fun ne => hC.disjoint n m A B ne na mb x xa xb
  exact inj k j n kn (e.symm ▸ jm)

/-- 不同的二进制分支在一个有限前缀后不再选到共同点。 -/
theorem md_values_ad_l (h : M.Models ZF) {ω C W G K N z o P B f g H L F T R S : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C)
    (ne : z ≠ o) (w : M.IsSetFunction I W) (k : M.IsSetFunction I K)
    (frozen : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (inj : M.IsSetInjective I N)
    (ff : M.IsSetFunctionFromTo I f ω B) (gg : M.IsSetFunctionFromTo I g ω B) (fg : f ≠ g)
    (a : Md_walk_d I ω W G K f z o P H) (b : Md_walk_d I ω W G K g z o P L)
    (data : Md_samples_d I ω C N H F R) (other : Md_samples_d I ω C N L T S) :
    ∀ U, Md_cell_d R S U → Finite_d I ω U := by
  let Kp := ZF.modelsKP h
  let κ := hω.isOrdinal Kp
  obtain ⟨i,iw,agree,v,u,iv,iu,vu⟩ := md_first_diff_l I h hω ff gg fg
  obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
  obtain ⟨A,ia⟩ := (a.domain i).mp iw
  obtain ⟨B',ib⟩ := (b.domain i).mp iw
  have eq := md_walk_agree_l I h hω ne w k frozen a b i iw agree A B' ia ib
  subst B'
  obtain ⟨Q,jq⟩ := (a.domain j).mp jw
  obtain ⟨U,ju⟩ := (b.domain j).mp jw
  obtain ⟨v',u',iv',iu',_,dis⟩ := md_edges_compare_l I Kp ne w k frozen
    (a.edge i j A Q ij ia jq) (b.edge i j A U ij ib ju)
  have qU := dis (fun e => vu ((ff.1.2 i v v' iv iv').trans (e.trans (gg.1.2 i u' u iu' iu))))
  have hn := md_nested_l I h hω a.graph a.domain
    (fun i j X Y ij ix jy => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := a.edge i j X Y ij ix jy
      exact md_step_subset_l I (md_follow_step_l I s))
  have ln := md_nested_l I h hω b.graph b.domain
    (fun i j X Y ij ix jy => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := b.edge i j X Y ij ix jy
      exact md_step_subset_l I (md_follow_step_l I s))
  obtain ⟨V,vF⟩ := ZF.exists_restriction h I F j
  have vf := vF.isSetFunctionFromTo data.1 (κ.transitive j jw)
  obtain ⟨Y,y⟩ := ZF.exists_range_of_setFunction h I vf.1 vf.2.1
  have fy : M.IsSetFunctionFromTo I V j Y := ⟨vf.1,vf.2.1,fun i hi =>
    (vf.2.2 i hi).imp fun x hx => ⟨(y x).mpr ⟨i,hx.2⟩,hx.2⟩⟩
  have fin := ZF.finite_image_l I h hω
    ⟨j,jw,ZF.exists_inclusionInjection h I (fun _ h => h)⟩ fy (fun x xy =>
      ((y x).mp xy).imp fun i ix => ⟨fy.input_mem_of_pairMember ix,ix⟩)
  intro Z z
  refine ZF.finite_subset_l I h fin (fun x xz => ?_)
  obtain ⟨xr,xs⟩ := (z x).mp xz
  obtain ⟨l,lx⟩ := (data.2.1 x).mp xr
  obtain ⟨m,mx⟩ := (other.2.1 x).mp xs
  obtain ⟨n,C₁,H₁,ln₁,nc,lh,xc₁,xh⟩ := data.2.2 l x lx
  obtain ⟨p,C₂,H₂,mp₁,pc,mh,xc₂,xh'⟩ := other.2.2 m x mx
  have np : n = p := Classical.byContradiction fun ne => hC.disjoint n p C₁ C₂ ne nc pc x xc₁ xc₂
  subst p
  have lm := inj l m n ln₁ mp₁
  subst m
  have lw := data.1.input_mem_of_pairMember lx
  rcases κ.wellOrder.linear.compare l lw j jw with same | lt | gt
  · have e := h.1.eq_of_same_members l j same
    subst l
    exact (qU x ⟨a.graph.2 j H₁ Q lh jq ▸ xh,b.graph.2 j H₂ U mh ju ▸ xh'⟩).elim
  · exact (y x).mpr ⟨l,(vF.2 l x).mpr ⟨lt,lx⟩⟩
  · exact (qU x ⟨hn l lw j gt Q H₁ jq lh x xh,ln l lw j gt U H₂ ju mh x xh'⟩).elim

theorem md_samples_infinite_l (h : M.Models ZF) {ω C N H F R : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C) (inj : M.IsSetInjective I N)
    (data : Md_samples_d I ω C N H F R) : ¬ Finite_d I ω R := by
  rintro ⟨k,kw,f⟩
  have g : M.CardinalLessOrEqual I ω R :=
    ⟨F,⟨data.1.1,data.1.2.1,fun i iw => (data.1.2.2 i iw).imp fun x hx =>
      ⟨(data.2.1 x).mpr ⟨i,hx.2⟩,hx.2⟩⟩,
      fun i j x ix jx => md_sample_index_l I hC inj data ix jx⟩
  exact ZF.omega_not_le_finite_l I h hω k kw (md_le_trans_l I h g f)

/-- 实际选择图的定义域是整个内部 Cantor 空间。 -/
theorem md_reserve_values_l (Z : M.Models ZFC) {ω C P W G D A K N J B z o : M.Domain}
    (hω : M.IsOmega ω) (hC : Md_blocks_d I ω C)
    (g : Md_history_d I ω C W G D A) (pa : M.mem P A)
    (w : M.IsSetFunction I W)
    (k : M.IsSetFunction I K) (dk : M.IsDomainOf I ω K)
    (frozen : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (n : M.IsSetFunctionFromTo I N ω ω) (nj : M.IsRangeOf I J N)
    (ni : M.IsSetInjective I N)
    (diagonal : ∀ k n p E B, M.PairMember I k n N → M.PairMember I k p G → KPair_d M p E B →
      M.mem n E ∧ ∀ P, M.mem P B → ∃ V x, M.PairMember I n V C ∧ M.mem x V ∧ M.mem x P)
    (b : ∀ x, M.mem x B ↔ x = z ∨ x = o) (ne : z ≠ o) :
    ∃ X R F, M.IsFunctionSpace I X ω B ∧ M.IsSetInjectionFromTo I F X R ∧ M.IsRangeOf I R F ∧
      (∀ f r, M.PairMember I f r F → Md_value_d I ω C P W G K N J z o f r) ∧
      ∀ r s, M.mem r R → M.mem s R → r ≠ s → ∀ U, Md_cell_d r s U → Finite_d I ω U := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let κ := hω.isOrdinal kp
  obtain ⟨e,he,ew⟩ := hω.1.1
  obtain ⟨X,x⟩ := ZF.exists_functionSpace h I ω B
  let φ : BinarySchema 10 := {
    code := closedₛ md_value_m 𝒞 (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push P).push W).push G).push K).push N).push J).push z).push o
  have sat f r : φ.denote η f r ↔ Md_value_d I ω C P W G K N J z o f r :=
    readₛ md_value_sat_l I h.1 _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,F,f,read⟩ := ZFC.collect_choice_l I Z φ η X (by
    intro f fx
    obtain ⟨H,a⟩ := md_walk_l I Z hω g w dk frozen b ((x f).mp fx) pa
    obtain ⟨T,R,t,tr,sel,d⟩ := md_select_l I Z hC n ni nj diagonal a.domain a.valid
    refine ⟨R,(sat f R).mpr ⟨sel,?_,H,T,a,t,tr,d⟩⟩
    intro y yr
    obtain ⟨k,ky⟩ := (tr y).mp yr
    obtain ⟨i,V,Q,kn,nv,kq,yv,yq⟩ := d k y ky
    have kw := t.input_mem_of_pairMember ky
    rcases κ.wellOrder.linear.compare e ew k kw with eq | lt | gt
    · have s := h.1.eq_of_same_members e k eq
      subst k
      exact a.graph.2 e Q P kq (a.initial e he) ▸ yq
    · have sub := md_nested_l I h hω a.graph a.domain
        (fun i j X Y ij ix jy => by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := a.edge i j X Y ij ix jy
          exact md_step_subset_l I (md_follow_step_l I s)) k kw
      exact sub e lt P Q (a.initial e he) kq y yq
    · exact (he k gt).elim)
  have val f r (fr : M.PairMember I f r F) := (sat f r).mp (read f r fr)
  have ad {u v r s} (uᵣ : M.PairMember I u r F) (vₛ : M.PairMember I v s F) (uv : u ≠ v) :
      ∀ U, Md_cell_d r s U → Finite_d I ω U := by
    obtain ⟨_,_,H,F₁,a,s₁⟩ := val u r uᵣ
    obtain ⟨_,_,L,F₂,b,s₂⟩ := val v s vₛ
    exact md_values_ad_l I h hω hC ne w k frozen ni ((x u).mp (f.input_mem_of_pairMember uᵣ))
      ((x v).mp (f.input_mem_of_pairMember vₛ)) uv a b s₁ s₂
  have inj : M.IsSetInjective I F := by
    intro u v r ur vr
    apply Classical.byContradiction
    intro uv
    obtain ⟨_,_,H,F₁,a,s₁⟩ := val u r ur
    exact md_samples_infinite_l I h hω hC ni s₁ (ad ur vr uv r (fun y => ⟨fun hy => ⟨hy,hy⟩,And.left⟩))
  obtain ⟨R,r⟩ := ZF.exists_range_of_setFunction h I f.1 f.2.1
  have ff : M.IsSetFunctionFromTo I F X R := ⟨f.1,f.2.1,fun x hx =>
    (f.2.2 x hx).imp fun y hy => ⟨(r y).mpr ⟨x,hy.2⟩,hy.2⟩⟩
  refine ⟨X,R,F,x,⟨ff,inj⟩,r,val,?_⟩
  intro u v ur vr uv
  obtain ⟨a,au⟩ := (r u).mp ur
  obtain ⟨b,bv⟩ := (r v).mp vr
  exact ad au bv (fun e => uv (f.1.2 a u v au (e.symm ▸ bv)))

end PseudocompactMAD
