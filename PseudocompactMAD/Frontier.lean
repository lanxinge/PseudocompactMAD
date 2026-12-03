import PseudocompactMAD.LabelValue

/-! # 完整标签的内部函数图与真前缀树 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_record_d / md_record_m[𝒞] (ω C P W G K N z o ρ B ν L R F f l) in M using I :=
  ⟪∃ r H T, Formula.satisfies_orderedPairMem_iff(f, r, F) ∧
    Md_walk_d(ω, W, G, K, f, z, o, P, H) ∧ Md_samples_d(ω, C, N, H, T, r) ∧
    Md_label_d(ρ, B, ν, L, R, H, W, f, z, o, l)⟫

/-- 在模型内一次收集所有完整标签，保留与所选点列共享的分支证书。 -/
theorem md_labels_l (Z : M.Models ZFC) {ω C P W G K N J z o γ ρ B ν L R X F : M.Domain}
    (hω : M.IsOmega ω) (oρ : M.IsOrdinal ρ) (gr : M.mem γ ρ) (s : Md_slots_d I ω γ ρ L R)
    (b : ∀ x, M.mem x B ↔ x = z ∨ x = o)
    (nv : M.IsSetFunctionFromTo I ν γ B) (w : M.IsSetFunction I W) (dw : M.IsDomainOf I ω W)
    (x : M.IsFunctionSpace I X ω B) (df : M.IsDomainOf I X F)
    (val : ∀ f r, M.PairMember I f r F → Md_value_d I ω C P W G K N J z o f r) :
    ∃ E Y, M.IsSetFunction I E ∧ M.IsDomainOf I X E ∧ M.IsSetInjective I E ∧ M.IsRangeOf I Y E ∧
      ∀ f l, M.PairMember I f l E → Md_record_d I ω C P W G K N z o ρ B ν L R F f l := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 15 := {
    code := closedₛ md_record_m 𝒞 (.bound 16) (.bound 15) (.bound 14) (.bound 13)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push P |>.push W |>.push G
    |>.push K |>.push N |>.push z |>.push o |>.push ρ |>.push B |>.push ν |>.push L |>.push R |>.push F
  have sat f l : φ.denote η f l ↔ Md_record_d I ω C P W G K N z o ρ B ν L R F f l :=
    readₛ md_record_sat_l I h.1 ..
  obtain ⟨_,E,e,v⟩ := ZFC.collect_choice_l I Z φ η X (by
    intro f fx
    obtain ⟨r,fr⟩ := (df f).mp fx
    obtain ⟨_,_,H,T,walk,sm⟩ := val f r fr
    obtain ⟨l,label⟩ := md_label_exists_l I h hω oρ gr s b nv ((x f).mp fx) walk.graph walk.domain w dw
    exact ⟨l,(sat f l).mpr ⟨r,H,T,fr,walk,sm,label⟩⟩)
  have recL f l (fl : M.PairMember I f l E) := (sat f l).mp (v f l fl)
  obtain ⟨Y,yr⟩ := ZF.exists_range_of_setFunction h I e.1 e.2.1
  refine ⟨E,Y,e.1,e.2.1,?_,yr,recL⟩
  intro f g l fl gl
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,H,_,_,_,_,a⟩ := recL f l fl
  obtain ⟨_,L',_,_,_,_,b⟩ := recL g l gl
  obtain ⟨i,u,v,iw,iu,iv,uv⟩ := Descriptive.ds_differ_l I h.1
    ((x f).mp (e.input_mem_of_pairMember fl)) ((x g).mp (e.input_mem_of_pairMember gl)) ne
  obtain ⟨α,_,ia⟩ := s.left.2.2 i iw
  exact uv (a.1.1.2 α u v
    ((a.2 α u).mpr (.inr (.inl ⟨i,ia,iu⟩))) ((b.2 α v).mpr (.inr (.inl ⟨i,ia,iv⟩))))

set_predicate Md_down_d / md_down_m[𝒞] (T) in M using I :=
  ⟪∀ p ∈ T, ∀ α β, Formula.satisfies_isDomain_iff(β, p) → α ∈ β →
    ∀ q, Formula.satisfies_isRestriction_iff(q, p, α) → q ∈ T⟫

set_predicate Md_node_d / md_node_m[𝒞] (Y ρ p) in M using I :=
  ⟪∃ l ∈ Y, ∃ α ∈ ρ, Formula.satisfies_isRestriction_iff(p, l, α)⟫

theorem md_restrict_trans_l {p q l α β : M.Domain} (r : M.IsRestrictionOf I q p α)
    (t : M.IsRestrictionOf I p l β) (ab : M.MemberSubset α β) : M.IsRestrictionOf I q l α :=
  ⟨r.1,fun x y => (r.2 x y).trans (and_congr_right fun ax =>
    ⟨fun h => ((t.2 x y).mp h).2,fun h => (t.2 x y).mpr ⟨ab x ax,h⟩⟩)⟩

/-- 取所有真前缀，所有完整标签恰位于所得树的外沿。 -/
theorem md_prefix_tree_l (h : M.Models ZF) {ρ B Y : M.Domain} (o : M.IsOrdinal ρ)
    (f : ∀ l, M.mem l Y → M.IsSetFunctionFromTo I l ρ B) :
    ∃ T, Md_frontier_d I T Y ρ B ∧ Md_down_d I T ∧ ∀ p, M.mem p T ↔ Md_node_d I Y ρ p := by
  let K := ZF.modelsKP h
  obtain ⟨V,v⟩ := ZF.exists_cartesianProduct h I ρ B
  obtain ⟨X,x⟩ := ZF.exists_powerSet h V
  let φ : UnarySchema 2 := {code := closedₛ md_node_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => Y,fun _ => Y⟩ : Env M 1).push ρ
  have sat p : φ.denote η p ↔ Md_node_d I Y ρ p := readₛ md_node_sat_l I ..
  obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η X
  have tree p : M.mem p T ↔ Md_node_d I Y ρ p := by
    refine (t p).trans ⟨fun hp => (sat p).mp hp.2,fun hp => ⟨(x p).mpr ?_,(sat p).mpr hp⟩⟩
    obtain ⟨l,ly,α,ar,rl⟩ := hp
    have ff := rl.isSetFunctionFromTo (f l ly) (o.transitive α ar)
    intro b bp
    obtain ⟨i,a,c⟩ := ff.1.1 b bp
    have ib := (o.transitive α ar i (ff.input_mem_of_pairMember ⟨b,c,bp⟩))
    exact (v b).mpr ⟨i,ib,a,ff.output_mem_of_pairMember ⟨b,c,bp⟩,c⟩
  refine ⟨T,⟨f,?_,fun a ay β br p r => (tree p).mpr ⟨a,ay,β,br,r⟩⟩,?_,tree⟩
  · intro a ay at₀
    obtain ⟨b,by₀,β,br,r⟩ := (tree a).mp at₀
    have g := r.isSetFunctionFromTo (f b by₀) (o.transitive β br)
    have e := h.1.eq_of_same_members β ρ fun x => (g.2.1 x).trans ((f a ay).2.1 x).symm
    exact KP.mem_irrefl_d K ρ (e ▸ br)
  · intro p pt α β dp ab q rq
    obtain ⟨l,ly,γ,gr,r⟩ := (tree p).mp pt
    have df := r.isSetFunctionFromTo (f l ly) (o.transitive γ gr)
    have e := h.1.eq_of_same_members β γ fun x => (dp x).trans (df.2.1 x).symm
    subst β
    exact (tree q).mpr ⟨l,ly,α,o.transitive γ gr α ab,
      md_restrict_trans_l I rq r ((o.mem gr).transitive α ab)⟩

end PseudocompactMAD
