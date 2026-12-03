import PseudocompactMAD.EscapeRuns

/-! # 从树外分支读出胖正递减列和逐坐标覆盖 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_search_found_d / md_search_found_m[𝒞] (ω κ B D a K z o f ν) in M using I :=
  ⟪∃ G δ, Md_search_run_d(ω, D, a, K, f, z, o, G) ∧ Md_union_label_d(ω, κ, B, G, δ, ν)⟫

private set_predicate Md_search_value_d / md_search_value_m[𝒞] (G i X) in M using I :=
  ⟪∃ a p, Formula.satisfies_orderedPairMem_iff(i, a, G) ∧ KPair_d(a, X, p)⟫

structure Md_escape_chain_d (ω κ C E B S z X T δ ν F : M.Domain) : Prop where
  length : M.mem δ κ
  label : M.IsSetFunctionFromTo I ν δ B
  outside : ¬ M.mem ν T
  function : M.IsSetFunction I F
  domain : M.IsDomainOf I ω F
  positive : ∀ j Y, M.PairMember I j Y F → Md_fat_pos_d I ω C E Y ∧ M.MemberSubset Y X
  decreasing : ∀ i j A B, M.mem i j → M.PairMember I i A F → M.PairMember I j B F → M.MemberSubset B A
  rejected : ∀ j b t, M.PairMember I j b ν → M.IsRestrictionOf I t ν j →
    ∃ n Y U L R, M.PairMember I n Y F ∧ M.PairMember I t U S ∧ Md_slice_d Y U L R ∧
      ((b = z ∧ Md_fat_cover_d I ω C E R) ∨ (b ≠ z ∧ Md_fat_cover_d I ω C E L))

/-- 树的大小严格低于实际 Cantor 空间，故存在一条极限标签逃出树。 -/
theorem md_escape_chain_l (Z : M.Models ZFC) {ω κ χ C E B S z o X T U : M.Domain}
    (hω : M.IsOmega ω) (kl : M.IsLimitOrdinal κ) (wk : M.mem ω κ)
    (cf : M.IsCofinality I χ κ) (wc : M.mem ω χ)
    (c : Md_blocks_d I ω C) (spl : Md_fat_splitting_d I ω κ C E B S)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (ne : z ≠ o)
    (pos : Md_fat_pos_d I ω C E X) (u : M.IsFunctionSpace I U ω B)
    (small : ¬ M.CardinalLessOrEqual I U T) :
    ∃ δ ν F, Md_escape_chain_d I ω κ C E B S z X T δ ν F := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let J := kp_pair_l kp
  obtain ⟨D,a,K,ad,⟨p,ap⟩,state,k,dk,fork⟩ := md_search_setup_l I Z hω kl wk c spl bits ne pos
  let φ : BinarySchema 8 := {
    code := closedₛ md_search_found_m 𝒞 (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push B |>.push D |>.push a |>.push K |>.push z |>.push o
  have sat f ν : φ.denote η f ν ↔ Md_search_found_d I ω κ B D a K z o f ν :=
    readₛ md_search_found_sat_l I h.1 ..
  have hit : ∃ f, M.mem f U ∧ ∃ ν, ¬ M.mem ν T ∧ Md_search_found_d I ω κ B D a K z o f ν := by
    apply Classical.byContradiction
    intro no
    obtain ⟨F,ff,hs⟩ := ZFC.uniformize_formula_l I Z φ η (X := U) (Y := T) (by
      intro f fu
      obtain ⟨G,g⟩ := md_search_run_l I Z hω ad dk fork ((u f).mp fu) bits
      obtain ⟨δ,ν,hn⟩ := md_search_union_l I h hω kl.1 cf wc state fork g
      exact ⟨ν,Classical.byContradiction (fun n => no ⟨f,fu,ν,n,G,δ,g,hn⟩),
        (sat f ν).mpr ⟨G,δ,g,hn⟩⟩)
    apply small
    refine ⟨F,ff,fun f g ν fn gn => ?_⟩
    obtain ⟨G,δ,fg,fn'⟩ := (sat f ν).mp (hs f ν fn)
    obtain ⟨H,ε,gh,gn'⟩ := (sat g ν).mp (hs g ν gn)
    exact md_search_distinct_l I h hω ne k fork ((u f).mp (ff.input_mem_of_pairMember fn))
      ((u g).mp (ff.input_mem_of_pairMember gn)) fg gh fn' gn'
  obtain ⟨f,fu,ν,nt,G,δ,run,lim⟩ := hit
  have desc {i a Y p} (r : M.PairMember I i a G) (ap : KPair_d M a Y p) :
      Md_fat_pos_d I ω C E Y ∧ ∃ β, M.mem β κ ∧ Md_compat_at_d I ω C E S z Y B β p := by
    obtain ⟨Y',p',β,ap',bk,pos,co⟩ := state a (run.1.output_mem_of_pairMember r)
    obtain ⟨rfl,rfl⟩ := J.injective ap ap'
    exact ⟨pos,β,bk,co⟩
  obtain ⟨P,pw⟩ := ZF.exists_powerSet h ω
  let ψ : BinarySchema 1 := {code := closedₛ md_search_value_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have read j Y : ψ.denote ξ j Y ↔ Md_search_value_d I G j Y := readₛ md_search_value_sat_l I h.1 ..
  obtain ⟨F,ff,seen⟩ := ZF.exists_setFunctionFromTo_of_denote h I ψ ξ (source := ω) (target := P)
    (fun j jw => by
      obtain ⟨s,sd,js⟩ := run.1.2.2 j jw
      obtain ⟨Y,p,_,ap,_⟩ := state s sd
      exact ⟨Y,(read j Y).mpr ⟨s,p,js,ap⟩⟩)
    (fun j _ Y W a b => by
      obtain ⟨s,p,js,sp⟩ := (read j Y).mp a
      obtain ⟨t,q,jt,tq⟩ := (read j W).mp b
      have e := run.1.1.2 j s t js jt
      subst t
      exact (J.injective sp tq).1)
    (fun j Y _ jY => by
      obtain ⟨s,p,js,sp⟩ := (read j Y).mp jY
      exact (pw Y).mpr (md_support_nat_l I c (desc js sp).1.1))
  have val j Y (jy : M.PairMember I j Y F) := (read j Y).mp ((seen j Y).mp jy).2
  have nest := md_search_nested_l I h hω fork run
  refine ⟨δ,ν,F,lim.1,lim.2.1,nt,ff.1,ff.2.1,?_,?_,?_⟩
  · intro j Y jy
    obtain ⟨t,q,jt,tq⟩ := val j Y jy
    refine ⟨(desc jt tq).1,?_⟩
    obtain ⟨e,ze,ew⟩ := hω.1.1
    have jw := ff.input_mem_of_pairMember jy
    rcases (hω.isOrdinal kp).wellOrder.linear.compare e ew j jw with eq | lt | gt
    · have s := h.1.eq_of_same_members e j eq
      subst j
      have a := run.1.1.2 e t a jt (run.2.1 e ze)
      exact (J.injective (a ▸ tq) ap).1 ▸ fun _ => id
    · obtain ⟨X',p',Y',q',cp,cq,sub,_⟩ := nest j jw e lt a t (run.2.1 e ze) jt
      obtain ⟨rfl,rfl⟩ := J.injective cp ap
      obtain ⟨rfl,rfl⟩ := J.injective cq tq
      exact sub
    · exact (ze j gt).elim
  · intro i j A B ij ia jb
    obtain ⟨s,p,is,sp⟩ := val i A ia
    obtain ⟨t,q,jt,tq⟩ := val j B jb
    obtain ⟨A',p',B',q',sa,tb,ab,_⟩ := nest j (ff.input_mem_of_pairMember jb) i ij s t is jt
    obtain ⟨rfl,rfl⟩ := J.injective sp sa
    obtain ⟨rfl,rfl⟩ := J.injective tq tb
    exact ab
  · intro j b t jb tj
    obtain ⟨i,iw,a,Y,p,c,ia,ap,jc⟩ := lim.2.2.2 j (lim.2.1.input_mem_of_pairMember jb)
    have sub := lim.2.2.1 i a Y p ia ap
    have bc := lim.2.1.1.2 j b c jb (md_pair_mono_l I sub jc)
    subst c
    obtain ⟨β,bk,r⟩ := (desc ia ap).2
    have rν := (Descriptive.ds_restrict_iff_l I r.1 lim.2.1.1).mpr sub
    have jp := r.1.input_mem_of_pairMember jc
    obtain ⟨q,pq⟩ := ZF.exists_restriction h I p j
    have eq := (md_restrict_trans_l I pq rν ((kl.1.mem bk).transitive j jp)).eq h.1 tj
    subst q
    obtain ⟨U,L,R,tu,sl,h⟩ := r.2 j b jc t pq
    exact ⟨i,Y,U,L,R,(seen i Y).mpr ⟨iw,(read i Y).mpr ⟨a,p,ia,ap⟩⟩,tu,sl,h⟩

end PseudocompactMAD
