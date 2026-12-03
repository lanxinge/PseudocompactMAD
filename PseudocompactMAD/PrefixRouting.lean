import PseudocompactMAD.HomogeneousBounds

/-! # 初段计数中的双副本编号 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_prefix_route_d / md_prefix_route_m[𝒞] (t z o i j r) in M using I :=
  ⟪((i ∈ t ∨ Formula.satisfies_extensionalEq_iff_eq(i,t)) ∧
      Formula.satisfies_isOrdinalAddition_iff(j,t,i) ∧ Formula.satisfies_extensionalEq_iff_eq(r,z)) ∨
    (t ∈ i ∧ Formula.satisfies_isSuccessor_iff(i,j) ∧ Formula.satisfies_extensionalEq_iff_eq(r,o))⟫

/-- 把 [0,k] 放入 [t,k) 的两个带标副本。第一份平移，第二份取前驱。 -/
theorem md_prefix_route_l (h : M.Models ZF) {ω t k d z o i : M.Domain} (hω : M.IsOmega ω)
    (tw : M.mem t ω) (kw : M.mem k ω) (dk : M.mem d k) (dt : M.IsOrdinalAddition I d t t)
    (iw : M.mem i ω) (ik : M.mem i k ∨ i = k) :
    ∃ j r, M.mem j k ∧ ¬ M.mem j t ∧ (r = z ∨ r = o) ∧ Md_prefix_route_d I t z o i j r := by
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  have ge {i j : M.Domain} (iw : M.mem i ω) (a : M.IsOrdinalAddition I j t i) : ¬ M.mem j t :=
    fun jt => (ZF.ordinalAddition_left_eq_or_mem h I (w.mem iw) a).elim
      (fun e => KP.mem_irrefl_d K t (e.symm ▸ jt)) (md_nat_asymm_l K hω tw jt)
  rcases w.wellOrder.linear.compare i iw t tw with e | it | ti
  · have it' := h.1.eq_of_same_members i t e
    exact ⟨d,z,dk,ge tw dt,
      .inl rfl,.inl ⟨.inr it',it'.symm ▸ dt,rfl⟩⟩
  · obtain ⟨j,jw,jt⟩ := md_nat_add_l I h hω tw iw
    have jd := ZF.ordinalAddition_isIncreasingOnOrdinals h I (w.mem tw) i t (w.mem iw) (w.mem tw) it j d jt dt
    exact ⟨j,z,(w.mem kw).transitive d dk j jd,
      ge iw jt,
      .inl rfl,.inl ⟨.inl it,jt,rfl⟩⟩
  · obtain ⟨j,jw,ji⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty h hω iw ⟨t,ti⟩
    have jk := ik.elim (fun ik => (w.mem kw).transitive i ik j ji.predecessor_mem) (fun e => e ▸ ji.predecessor_mem)
    have jt : ¬ M.mem j t := fun a => ((ji t).mp ti).elim
      (fun b => md_nat_asymm_l K hω tw a b)
      (fun eq => KP.mem_irrefl_d K j (h.1.eq_of_same_members t j eq ▸ a))
    exact ⟨j,o,jk,jt,.inr rfl,.inr ⟨ti,ji,rfl⟩⟩

theorem md_prefix_route_unique_l (h : M.Models ZF) {ω t z o i j l r s : M.Domain}
    (hω : M.IsOmega ω) (iw : M.mem i ω)
    (a : Md_prefix_route_d I t z o i j r) (b : Md_prefix_route_d I t z o i l s) :
    j = l ∧ r = s := by
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  have contra (it : M.mem i t ∨ i = t) (ti : M.mem t i) : False :=
    it.elim (fun e => md_nat_asymm_l K hω iw ti e) (fun e => KP.mem_irrefl_d K t (e ▸ ti))
  rcases a with ⟨it,ij,rz⟩ | ⟨ti,ij,ro⟩ <;> rcases b with ⟨it',il,sz⟩ | ⟨ti',il,so⟩
  · obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique h I t (w.mem iw)
    exact ⟨(uniq j ij).trans (uniq l il).symm,rz.trans sz.symm⟩
  · exact (contra it ti').elim
  · exact (contra it' ti).elim
  · exact ⟨ij.predecessor_eq h.1 (w.mem (w.transitive i iw j ij.predecessor_mem)) il,ro.trans so.symm⟩

theorem md_prefix_route_inj_l (h : M.Models ZF) {ω t z o i j l r : M.Domain}
    (hω : M.IsOmega ω) (tw : M.mem t ω) (iw : M.mem i ω) (lw : M.mem l ω)
    (ne : z ≠ o) (a : Md_prefix_route_d I t z o i j r) (b : Md_prefix_route_d I t z o l j r) :
    i = l := by
  let w := hω.isOrdinal (ZF.modelsKP h)
  rcases a with ⟨_,ij,rz⟩ | ⟨_,ij,ro⟩ <;> rcases b with ⟨_,lj,rz'⟩ | ⟨_,lj,ro'⟩
  · exact ZF.ordinalAddition_right_injective h I (w.mem tw) (w.mem iw) (w.mem lw) ij lj
  · exact (ne (rz.symm.trans ro')).elim
  · exact (ne (rz'.symm.trans ro)).elim
  · exact Structure.SuccessorOf.eq h.1 ij lj

end PseudocompactMAD
