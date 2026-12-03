import PseudocompactMAD.Schedule

/-! # 把实际分支写成带固定前缀的序数标签 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_fixed_bit_d / md_fixed_bit_m (Q U z o b) in M :=
  ⟪(Q ⊆ U ∧ Formula.satisfies_extensionalEq_iff_eq(b, z)) ∨
    (¬ Q ⊆ U ∧ Formula.satisfies_extensionalEq_iff_eq(b, o))⟫

set_predicate Md_label_bit_d / md_label_bit_m[𝒞] (ν L R H W f z o α b) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(α, b, ν) ∨
    (∃ i, Formula.satisfies_orderedPairMem_iff(i, α, L) ∧ Formula.satisfies_orderedPairMem_iff(i, b, f)) ∨
    (∃ i j U Q, Formula.satisfies_orderedPairMem_iff(i, α, R) ∧
      Formula.satisfies_isSuccessor_iff(j, i) ∧ Formula.satisfies_orderedPairMem_iff(i, U, W) ∧
      Formula.satisfies_orderedPairMem_iff(j, Q, H) ∧ Md_fixed_bit_d(Q, U, z, o, b))⟫

set_predicate Md_label_d / md_label_m[𝒞] (ρ B ν L R H W f z o l) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(l, ρ, B) ∧
    ∀ α b, Formula.satisfies_orderedPairMem_iff(α, b, l) ↔ Md_label_bit_d(ν, L, R, H, W, f, z, o, α, b)⟫

/-- 固定层只看下一层储池实际保留在哪一侧。 -/
theorem md_label_exists_l (h : M.Models ZF) {ω γ ρ B ν L R H W f z o : M.Domain}
    (hω : M.IsOmega ω) (r : M.IsOrdinal ρ) (gr : M.mem γ ρ) (s : Md_slots_d I ω γ ρ L R)
    (b : ∀ x, M.mem x B ↔ x = z ∨ x = o)
    (nv : M.IsSetFunctionFromTo I ν γ B) (ff : M.IsSetFunctionFromTo I f ω B)
    (hh : M.IsSetFunction I H) (dh : M.IsDomainOf I ω H)
    (ww : M.IsSetFunction I W) (dw : M.IsDomainOf I ω W) :
    ∃ l, Md_label_d I ρ B ν L R H W f z o l := by
  let φ : BinarySchema 8 := {
    code := closedₛ md_label_bit_m 𝒞 (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((((((⟨fun _ => ν,fun _ => ν⟩ : Env M 1).push L).push R).push H).push W).push f).push z).push o
  have sat α b : φ.denote η α b ↔ Md_label_bit_d I ν L R H W f z o α b :=
    readₛ md_label_bit_sat_l I h.1 _ _ _ _ _ _ _ _ _ _ _
  have total α (ar : M.mem α ρ) : ∃ c, φ.denote η α c := by
    classical
    by_cases ag : M.mem α γ
    · obtain ⟨c,_,nc⟩ := nv.2.2 α ag
      exact ⟨c,(sat α c).mpr (.inl nc)⟩
    · obtain ⟨i,iw,il | ir⟩ := s.covered α ar ag
      · obtain ⟨c,_,ic⟩ := ff.2.2 i iw
        exact ⟨c,(sat α c).mpr (.inr (.inl ⟨i,il,ic⟩))⟩
      · obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
        obtain ⟨Q,jq⟩ := (dh j).mp jw
        obtain ⟨U,iu⟩ := (dw i).mp iw
        by_cases qu : M.MemberSubset Q U
        · exact ⟨z,(sat α z).mpr (.inr (.inr ⟨i,j,U,Q,ir,ij,iu,jq,.inl ⟨qu,rfl⟩⟩))⟩
        · exact ⟨o,(sat α o).mpr (.inr (.inr ⟨i,j,U,Q,ir,ij,iu,jq,.inr ⟨qu,rfl⟩⟩))⟩
  have unique α (_ : M.mem α ρ) a b (fa : φ.denote η α a) (fb : φ.denote η α b) : a = b := by
    rcases (sat α a).mp fa with pa | ⟨i,il,ia⟩ | ⟨i,j,U,Q,ir,ij,iu,jq,c⟩ <;>
      rcases (sat α b).mp fb with pb | ⟨k,kl,kb⟩ | ⟨k,l,V,P,kr,kl,kv,lp,d⟩
    · exact nv.1.2 α a b pa pb
    · exact (s.left_new k α kl (nv.input_mem_of_pairMember pa)).elim
    · exact (s.right_new k α kr (nv.input_mem_of_pairMember pa)).elim
    · exact (s.left_new i α il (nv.input_mem_of_pairMember pb)).elim
    · exact ff.1.2 i a b ia (s.left_inj i k α il kl ▸ kb)
    · exact (s.left_adjust i α il (s.right_fixed k α kr)).elim
    · exact (s.right_new i α ir (nv.input_mem_of_pairMember pb)).elim
    · exact (s.left_adjust k α kl (s.right_fixed i α ir)).elim
    · have e := s.right_inj i k α ir kr
      subst k
      have e := ij.eq h.1 kl
      subst l
      have e := ww.2 i U V iu kv
      subst V
      have e := hh.2 j Q P jq lp
      subst P
      rcases c with ⟨c,az⟩ | ⟨c,ao⟩ <;> rcases d with ⟨d,bz⟩ | ⟨d,bo⟩
      · exact az.trans bz.symm
      · exact (d c).elim
      · exact (c d).elim
      · exact ao.trans bo.symm
  have target α c (_ : M.mem α ρ) (fc : φ.denote η α c) : M.mem c B := by
    rcases (sat α c).mp fc with nc | ⟨i,il,ic⟩ | ⟨i,j,U,Q,ir,ij,iu,jq,cut⟩
    · exact nv.output_mem_of_pairMember nc
    · exact ff.output_mem_of_pairMember ic
    · exact (b c).mpr (cut.elim (fun h => .inl h.2) (fun h => .inr h.2))
  obtain ⟨l,lf,lread⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := ρ) (target := B)
    total unique target
  refine ⟨l,lf,fun α b => (lread α b).trans ?_⟩
  refine ⟨fun w => (sat α b).mp w.2,fun w => ⟨?_,(sat α b).mpr w⟩⟩
  rcases w with nv' | ⟨i,il,ib⟩ | ⟨i,j,U,Q,ir,ij,iu,jq,cut⟩
  · exact r.transitive γ gr α (nv.input_mem_of_pairMember nv')
  · exact s.left.output_mem_of_pairMember il
  · exact s.right.output_mem_of_pairMember ir

/-- 若知道在一条可调层前的完整标签前缀，就知道此前的二进制决策。 -/
theorem md_label_read_prefix_l (h : M.Models ZF) {ω γ ρ B ν L R H W f z o l H' g l' i α p : M.Domain}
    (hω : M.IsOmega ω) (s : Md_slots_d I ω γ ρ L R) (il : M.PairMember I i α L)
    (a : Md_label_d I ρ B ν L R H W f z o l) (b : Md_label_d I ρ B ν L R H' W g z o l')
    (r : M.IsRestrictionOf I p l α) (r' : M.IsRestrictionOf I p l' α) :
    Md_agree_d I f g i := by
  intro j ji u v ju jv
  have jw := (hω.isOrdinal (ZF.modelsKP h)).transitive i (s.left.input_mem_of_pairMember il) j ji
  obtain ⟨β,_,jb⟩ := s.left.2.2 j jw
  have ba := s.left_order j i β α ji jb il
  have bu := (a.2 β u).mpr (.inr (.inl ⟨j,jb,ju⟩))
  have bv := (b.2 β v).mpr (.inr (.inl ⟨j,jb,jv⟩))
  exact (r.isSetFunction a.1.1).2 β u v ((r.2 β u).mpr ⟨ba,bu⟩) ((r'.2 β v).mpr ⟨ba,bv⟩)

end PseudocompactMAD
