import PseudocompactMAD.LimitCard

/-! # 有限二进小数的首差位次序 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 位 i 记作 2^(-i-1)，每个小数只记录等于一的有限位。 -/
set_predicate Md_frac_lt_d / md_frac_lt_m (A B) in M :=
  ⟪∃ i ∈ B, i ∉ A ∧ ∀ j ∈ i, (j ∈ A ↔ j ∈ B)⟫

private set_predicate Md_diff_bit_d / md_diff_bit_m (A B i) in M :=
  ⟪(i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A)⟫

theorem md_frac_cmp_l (h : M.Models ZF) {ω A B : M.Domain}
    (o : M.IsOrdinal ω) (aw : M.MemberSubset A ω) (bw : M.MemberSubset B ω) :
    A = B ∨ Md_frac_lt_d A B ∨ Md_frac_lt_d B A := by
  classical
  by_cases ab : A = B
  · exact .inl ab
  have d : ∃ i, M.mem i ω ∧ Md_diff_bit_d A B i := by
    apply Classical.byContradiction
    intro none
    apply ab
    apply h.1.eq_of_same_members
    intro i
    exact ⟨fun ia => Classical.byContradiction fun ib => none ⟨i,aw i ia,.inl ⟨ia,ib⟩⟩,
      fun ib => Classical.byContradiction fun ia => none ⟨i,bw i ib,.inr ⟨ib,ia⟩⟩⟩
  let φ : UnarySchema 2 := {code := closedₛ md_diff_bit_m (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => A,fun _ => A⟩ : Env M 1).push B
  have sat i : φ.denote η i ↔ Md_diff_bit_d A B i := readₛ md_diff_bit_sat_l ..
  obtain ⟨i,_,diff,before⟩ := md_least_by_l h o φ η sat d
  have agree j (ji : M.mem j i) : M.mem j A ↔ M.mem j B :=
    ⟨fun ja => Classical.byContradiction fun jb => before j ji (.inl ⟨ja,jb⟩),
      fun jb => Classical.byContradiction fun ja => before j ji (.inr ⟨jb,ja⟩)⟩
  exact .inr (diff.elim (fun a => .inr ⟨i,a.1,a.2,fun j ji => (agree j ji).symm⟩)
    (fun b => .inl ⟨i,b.1,b.2,agree⟩))

theorem md_frac_trans_l {ω A B C : M.Domain}
    (ext : Extensional M) (o : M.IsOrdinal ω) (bw : M.MemberSubset B ω) (cw : M.MemberSubset C ω)
    (ab : Md_frac_lt_d A B) (bc : Md_frac_lt_d B C) : Md_frac_lt_d A C := by
  obtain ⟨i,ib,ia,a⟩ := ab
  obtain ⟨j,jc,jb,b⟩ := bc
  have iw := bw i ib
  have jw := cw j jc
  rcases o.wellOrder.linear.compare i iw j jw with eq | ij | ji
  · exact (jb ((ext.eq_of_same_members i j eq) ▸ ib)).elim
  · exact ⟨i,(b i ij).mp ib,ia,fun k ki => (a k ki).trans (b k ((o.mem jw).transitive i ij k ki))⟩
  · exact ⟨j,jc,fun ja => jb ((a j ji).mp ja),fun k kj => (a k ((o.mem iw).transitive j ji k kj)).trans (b k kj)⟩

/-- 添一个更晚的一位，严格提高小数值并保持指定前缀。 -/
theorem md_frac_extend_l (h : M.Models ZF) {ω A t : M.Domain}
    (hω : M.IsOmega ω) (aw : M.MemberSubset A ω) (fin : Finite_d I ω A) (tw : M.mem t ω) :
    ∃ B, M.MemberSubset B ω ∧ Finite_d I ω B ∧ Md_frac_lt_d A B ∧
      ∀ i, M.mem i t ∨ i = t → (M.mem i A ↔ M.mem i B) := by
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨b,bw,cut⟩ := (md_bdd_finite_l I h hω aw).mpr fin
  obtain ⟨m,mw,_,_,past⟩ := md_omega_max_l K hω bw tw
  obtain ⟨n,mn,nw⟩ := hω.1.2 m mw
  obtain ⟨bn,tn⟩ := past n nw mn.predecessor_mem
  obtain ⟨B,r⟩ := KP.exists_insert K A n
  have before i (in' : M.mem i n) : M.mem i A ↔ M.mem i B :=
    ⟨fun ia => (r i).mpr (.inl ia),fun ib => ((r i).mp ib).elim id
      (fun eq => (KP.mem_irrefl_d K n (eq ▸ in')).elim)⟩
  exact ⟨B,fun i ib => ((r i).mp ib).elim (aw i) (fun eq => eq.symm ▸ nw),ZF.finite_insert_l I h hω fin r,
    ⟨n,(r n).mpr (.inr rfl),fun na => md_nat_asymm_l K hω nw bn (cut n na),before⟩,
    fun i it => before i (it.elim ((o.mem nw).transitive t tn i) (fun e => e.symm ▸ tn))⟩

end PseudocompactMAD
