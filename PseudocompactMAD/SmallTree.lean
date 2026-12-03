import PseudocompactMAD.Register
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 用长度和有限二进制决策给候补树编号 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem md_prefix_agree_l (h : M.Models ZF) {ω γ ρ B ν W G K P z o L R i α β
    f g H H' l l' p q : M.Domain}
    (hω : M.IsOmega ω) (oρ : M.IsOrdinal ρ) (s : Md_slots_d I ω γ ρ L R)
    (ne : z ≠ o) (w : M.IsSetFunction I W) (k : M.IsSetFunction I K)
    (frozen : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (gg : M.IsSetFunctionFromTo I g ω B)
    (a : Md_walk_d I ω W G K f z o P H) (b : Md_walk_d I ω W G K g z o P H')
    (lF : Md_label_d I ρ B ν L R H W f z o l) (lG : Md_label_d I ρ B ν L R H' W g z o l')
    (il : M.PairMember I i α L) (ba : M.mem β α) (agree : Md_agree_d I f g i)
    (pl : M.IsRestrictionOf I p l β) (ql : M.IsRestrictionOf I q l' β) : p = q := by
  let kp := ZF.modelsKP h
  let o := hω.isOrdinal kp
  have iw := s.left.input_mem_of_pairMember il
  have ar := s.left.output_mem_of_pairMember il
  have br := oρ.transitive α ar β ba
  have prior {j d} (jd : M.PairMember I j d L) (da : M.mem d α) : M.mem j i := by
    rcases o.wellOrder.linear.compare j (s.left.input_mem_of_pairMember jd) i iw with eq | ji | ij
    · have e := h.1.eq_of_same_members j i eq
      subst j
      exact (KP.mem_irrefl_d kp α (s.left.1.2 i d α jd il ▸ da)).elim
    · exact ji
    · exact (KP.mem_irrefl_d kp α
        ((oρ.mem ar).transitive d da α (s.left_order i j α d ij il jd))).elim
  have val {d u} (da : M.mem d α) (du : M.PairMember I d u l) : M.PairMember I d u l' := by
    apply (lG.2 d u).mpr
    rcases (lF.2 d u).mp du with nu | ⟨j,jd,ju⟩ | ⟨j,t,U,Q,jd,jt,ju,tq,c⟩
    · exact .inl nu
    · have ji := prior jd da
      obtain ⟨v,_,jv⟩ := gg.2.2 j (o.transitive i iw j ji)
      exact .inr (.inl ⟨j,jd,(agree j ji u v ju jv).symm ▸ jv⟩)
    · have jw := s.right.input_mem_of_pairMember jd
      obtain ⟨d',_,jl⟩ := s.left.2.2 j jw
      have ji := prior jl ((oρ.mem ar).transitive d da d' (s.right_next j d' d jl jd).predecessor_mem)
      have tw : M.mem t ω := (hω.1.2 j jw).elim fun t' ⟨jt',hw⟩ => jt'.eq h.1 jt ▸ hw
      obtain ⟨Q',tq'⟩ := (b.domain t).mp tw
      have ag : Md_agree_d I f g t := fun n nt => agree n (((jt n).mp nt).elim
        ((o.mem iw).transitive j ji n) (fun e => (h.1.eq_of_same_members n j e).symm ▸ ji))
      have eq := md_walk_agree_l I h hω ne w k frozen a b t tw ag Q Q' tq tq'
      exact .inr (.inr ⟨j,t,U,Q,jd,jt,ju,eq.symm ▸ tq',c⟩)
  have pf := pl.isSetFunctionFromTo lF.1 (oρ.transitive β br)
  have qf := ql.isSetFunctionFromTo lG.1 (oρ.transitive β br)
  apply md_common_graph_l I h.1 pf qf qf.1 ?_ (fun _ => id)
  intro x xp
  obtain ⟨d,u,code⟩ := pf.1.1 x xp
  obtain ⟨db,du⟩ := (pl.2 d u).mp ⟨x,code,xp⟩
  obtain ⟨y,yc,yq⟩ := (ql.2 d u).mpr ⟨db,val ((oρ.mem ar).transitive β ba d db) du⟩
  exact I.unique code yc ▸ yq

private set_predicate Md_number_d / md_number_m[𝒞] (L E p d) in M using I :=
  ⟪∃ f l β i α u, Formula.satisfies_orderedPairMem_iff(f, l, E) ∧
    Formula.satisfies_isRestriction_iff(p, l, β) ∧ Formula.satisfies_orderedPairMem_iff(i, α, L) ∧
    β ∈ α ∧ Formula.satisfies_isRestriction_iff(u, f, i) ∧ KPair_d(d, β, u)⟫

section
variable (Z : M.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 长度加有限决策编号。用实际单射取界，不要求 κ 正则。 -/
theorem md_tree_small_l {ω κ γ ρ B ν W G K P z o L R E Y T : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal J ω κ) (rk : M.mem ρ κ) (gr : M.mem γ ρ)
    (s : Md_slots_d J ω γ ρ L R) (bw : M.CardinalLessOrEqual J B ω)
    (ne : z ≠ o) (w : M.IsSetFunction J W) (k : M.IsSetFunction J K)
    (frozen : ∀ i t, M.PairMember J i t K → Md_move_at_d J W G i t)
    (yr : M.IsRangeOf J Y E) (tr : ∀ p, M.mem p T ↔ Md_node_d J Y ρ p)
    (values : ∀ f l, M.PairMember J f l E → M.IsSetFunctionFromTo J f ω B ∧
      ∃ H, Md_walk_d J ω W G K f z o P H ∧ Md_label_d J ρ B ν L R H W f z o l) :
    M.CardinalLess J T κ := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let o := hω.isOrdinal kp
  have r := κc.1.1.mem rk
  obtain ⟨S,ss,sw⟩ := ZF.fseq_countable_space_l J h hω bw
  obtain ⟨D,d⟩ := ZF.exists_cartesianProduct h J ρ S
  have higher β (br : M.mem β ρ) : ∃ i α, M.PairMember J i α L ∧ M.mem β α := by
    classical
    by_cases bg : M.mem β γ
    · obtain ⟨e,_,ew⟩ := hω.1.1
      obtain ⟨a,ar,ea⟩ := s.left.2.2 e ew
      rcases r.wellOrder.linear.compare β br a ar with eq | ba | ab
      · exact (s.left_new e a ea (h.1.eq_of_same_members β a eq ▸ bg)).elim
      · exact ⟨e,a,ea,ba⟩
      · exact (s.left_new e a ea ((r.mem gr).transitive β bg a ab)).elim
    · obtain ⟨i,iw,il | ir⟩ := s.covered β br bg
      · obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
        obtain ⟨a,_,ja⟩ := s.left.2.2 j jw
        exact ⟨j,a,ja,s.left_order i j β a ij.predecessor_mem il ja⟩
      · obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
        obtain ⟨a,_,ja⟩ := s.left.2.2 j jw
        exact ⟨j,a,ja,s.between i j β a ij.predecessor_mem ir ja⟩
  let φ : BinarySchema 2 := {code := closedₛ md_number_m kpair_convention_l (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => L,fun _ => L⟩ : Env M 1).push E
  have sat p d : φ.denote η p d ↔ Md_number_d J L E p d := readₛ md_number_sat_l J h.1 ..
  obtain ⟨F,f,read⟩ := ZFC.uniformize_formula_l J Z φ η (X := T) (Y := D) (by
    intro p pt
    obtain ⟨l,ly,β,br,pl⟩ := (tr p).mp pt
    obtain ⟨x,xl⟩ := (yr l).mp ly
    obtain ⟨i,α,ia,ba⟩ := higher β br
    have iw := s.left.input_mem_of_pairMember ia
    obtain ⟨u,ux⟩ := ZF.exists_restriction h J x i
    have uf := ux.isSetFunctionFromTo (values x l xl).1 (o.transitive i iw)
    obtain ⟨c,cc⟩ := (J).total β u
    exact ⟨c,(d c).mpr ⟨β,br,u,(ss u).mpr ⟨i,iw,uf⟩,cc⟩,
      (sat p c).mpr ⟨x,l,β,i,α,u,xl,pl,ia,ba,ux,cc⟩⟩)
  have inj : M.IsSetInjective J F := by
    intro p q c pc qc
    obtain ⟨x,l,β,i,α,u,xl,pl,ia,ba,ux,cu⟩ := (sat p c).mp (read p c pc)
    obtain ⟨y,m,β',j,α',v,ym,qm,ja,ba',vy,cv⟩ := (sat q c).mp (read q c qc)
    obtain ⟨rfl,rfl⟩ := (J).injective cu cv
    obtain ⟨ff,H,a,lF⟩ := values x l xl
    obtain ⟨gg,H',b,lG⟩ := values y m ym
    have uf := ux.isSetFunctionFromTo ff (o.transitive i (s.left.input_mem_of_pairMember ia))
    have vf := vy.isSetFunctionFromTo gg (o.transitive j (s.left.input_mem_of_pairMember ja))
    have e := h.1.eq_of_same_members i j fun n => (uf.2.1 n).trans (vf.2.1 n).symm
    subst j
    have agree : Md_agree_d J x y i := fun n ni s t ns nt =>
      uf.1.2 n s t ((ux.2 n s).mpr ⟨ni,ns⟩) ((vy.2 n t).mpr ⟨ni,nt⟩)
    exact md_prefix_agree_l J h hω r s ne w k frozen gg a b lF lG ia ba agree pl qm
  obtain ⟨μ,mk,inf,rm,wm⟩ := ZF.common_cardinal_l J h κc.1.1 κc.2 rk κc.2
  have dm := ZF.infinite_product_l J h hω inf rm (md_le_trans_l J h sw wm) d
  have tm := md_le_trans_l J h ⟨F,f,inj⟩ dm
  refine ⟨md_le_trans_l J h tm (ZF.exists_inclusionInjection h J (κc.1.1.transitive μ mk)),?_⟩
  intro eq
  obtain ⟨V,v⟩ := eq.symm h J
  exact ZF.cardinal_not_le_member_l J h κc.1 mk (md_le_trans_l J h ⟨V,v.1⟩ tm)

end
end PseudocompactMAD
