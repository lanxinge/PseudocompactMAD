import PseudocompactMAD.Start

/-! # 只在新锥中登记可调分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_reg_d / md_reg_m[𝒞] (ω W G K P z o ρ B ν L R E p U) in M using I :=
  ⟪∃ f l H i α X t S a, Formula.satisfies_orderedPairMem_iff(f, l, E) ∧
    Md_walk_d(ω, W, G, K, f, z, o, P, H) ∧ Md_label_d(ρ, B, ν, L, R, H, W, f, z, o, l) ∧
    Formula.satisfies_orderedPairMem_iff(i, α, L) ∧ Formula.satisfies_isRestriction_iff(p, l, α) ∧
    Formula.satisfies_orderedPairMem_iff(i, X, H) ∧ Formula.satisfies_orderedPairMem_iff(i, t, K) ∧
    KPair_d(t, S, a) ∧ Formula.satisfies_orderedPairMem_iff(X, U, S)⟫

/-- 可调节点的分裂只依赖到该节点为止的分支历史，故登记成实际函数图。 -/
theorem md_register_l (h : M.Models ZF) {ω C W G K D A P z o γ ρ B ν L R E Y T : M.Domain}
    (hω : M.IsOmega ω) (s : Md_slots_d I ω γ ρ L R) (oρ : M.IsOrdinal ρ)
    (hist : Md_history_d I ω C W G D A)
    (ne : z ≠ o) (w : M.IsSetFunction I W) (k : M.IsSetFunction I K)
    (frozen : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (yr : M.IsRangeOf I Y E) (tr : ∀ p, M.mem p T ↔ Md_node_d I Y ρ p) :
    ∃ S, M.IsSetFunction I S ∧
      (∀ p U, M.PairMember I p U S ↔ Md_reg_d I ω W G K P z o ρ B ν L R E p U) ∧
      ∀ p U, M.PairMember I p U S → M.MemberSubset U ω := by
  let Kp := ZF.modelsKP h
  let J := kp_pair_l Kp
  obtain ⟨V,v⟩ := ZF.exists_powerSet h ω
  obtain ⟨D,d⟩ := KP.exists_unionOfTwo Kp T V
  let φ : BinarySchema 13 := {
    code := closedₛ md_reg_m 𝒞 (.bound 14) (.bound 13) (.bound 12) (.bound 11)
      (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push W |>.push G |>.push K |>.push P
    |>.push z |>.push o |>.push ρ |>.push B |>.push ν |>.push L |>.push R |>.push E
  have sat p U : φ.denote η p U ↔ Md_reg_d I ω W G K P z o ρ B ν L R E p U :=
    readₛ md_reg_sat_l I h.1 ..
  have read_split {i X t S a H f : M.Domain} (iw : M.mem i ω)
      (ix : M.PairMember I i X H) (it : M.PairMember I i t K) (ts : KPair_d M t S a)
      (walk : Md_walk_d I ω W G K f z o P H) :
      M.IsSetFunction I S ∧ ∀ U, M.PairMember I X U S → M.MemberSubset U ω := by
    obtain ⟨j,p,q,D₀,A₀,D₁,A₁,U,S',a',ij,ip,jq,pc,qc,iu,tc,up⟩ := frozen i t it
    obtain ⟨l,D',A',il,lc,xa⟩ := walk.valid i iw X ix
    have eq := hist.graph.2 i l p il ip
    subst l
    obtain ⟨rfl,rfl⟩ := J.injective lc pc
    obtain ⟨D',A',pc',layer⟩ := hist.layer i p ip
    obtain ⟨rfl,rfl⟩ := J.injective pc pc'
    obtain ⟨rfl,rfl⟩ := J.injective ts tc
    exact ⟨up.2.1,fun V xv y yv => layer.2.2.2 X xa y (up.2.2.2.1 X V xv y yv)⟩
  have bounds {p U} (m : Md_reg_d I ω W G K P z o ρ B ν L R E p U) :
      M.mem p D ∧ M.MemberSubset U ω := by
    obtain ⟨f,l,H,i,α,X,t,S,a,fl,walk,label,il,pl,ix,it,ts,xu⟩ := m
    exact ⟨(d p).mpr (.inl ((tr p).mpr ⟨l,(yr l).mpr ⟨f,fl⟩,α,s.left.output_mem_of_pairMember il,pl⟩)),
      (read_split (s.left.input_mem_of_pairMember il) ix it ts walk).2 U xu⟩
  obtain ⟨Jr,jr,eq⟩ := ZF.exists_setRelationOn_of_denote h I φ η D
  have edges p U : M.PairMember I p U Jr ↔ Md_reg_d I ω W G K P z o ρ B ν L R E p U :=
    (eq p U).trans ⟨fun r => (sat p U).mp r.2.2,fun r => ⟨(bounds r).1,(d U).mpr (.inr ((v U).mpr (bounds r).2)),(sat p U).mpr r⟩⟩
  refine ⟨Jr,⟨jr.1,?_⟩,edges,fun p U e => (bounds ((edges p U).mp e)).2⟩
  intro p U V pu pv
  obtain ⟨f,l,H,i,α,X,t,S,a,fl,u,lu,il,pl,ix,it,ts,xu⟩ := (edges p U).mp pu
  obtain ⟨g,m,H',j,β,Y,t',S',a',gm,v,lm,jl,pm,jy,jt,tS,yv⟩ := (edges p V).mp pv
  have af := pl.isSetFunctionFromTo lu.1 (oρ.transitive α (s.left.output_mem_of_pairMember il))
  have bf := pm.isSetFunctionFromTo lm.1 (oρ.transitive β (s.left.output_mem_of_pairMember jl))
  have e := h.1.eq_of_same_members α β fun w => (af.2.1 w).trans (bf.2.1 w).symm
  subst β
  have e := s.left_inj i j α il jl
  subst j
  have iw := s.left.input_mem_of_pairMember il
  have agree := md_label_read_prefix_l I h hω s il lu lm pl pm
  have e := md_walk_agree_l I h hω ne w k frozen u v i iw agree X Y ix jy
  subst Y
  have e := k.2 i t t' it jt
  subst t'
  obtain ⟨rfl,rfl⟩ := J.injective ts tS
  exact (read_split iw ix it ts u).1.2 X U V xu yv

end PseudocompactMAD
