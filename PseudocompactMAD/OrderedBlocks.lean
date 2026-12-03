import PseudocompactMAD.Orthogonal
import YesMetaZFC.SetTheory.RelationChain

/-! # 按点的自然数顺序选取实际有限块列 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_pack_lt_d / md_pack_lt_m (P Q) in M :=
  ⟪∀ x ∈ P, ∀ y ∈ Q, x ∈ y⟫

structure Md_ordered_blocks_d (ω T : M.Domain) : Prop where
  blocks : Md_blocks_d I ω T
  before : ∀ i j P Q, M.mem i j → M.PairMember I i P T → M.PairMember I j Q T → Md_pack_lt_d P Q

/-- 每一步都在前一块的全部点之上取指定类型的新块。 -/
theorem md_ordered_select_l (Z : M.Models ZFC) {ω : M.Domain} (hω : M.IsOmega ω)
    {n} (φ : BinarySchema n) (η : Env M n)
    (pick : ∀ i b, M.mem i ω → M.mem b ω → ∃ P, φ.denote η i P ∧
      M.MemberSubset P ω ∧ Finite_d I ω P ∧ (∃ x, M.mem x P) ∧ ∀ x, M.mem x P → M.mem b x) :
    ∃ T, Md_ordered_blocks_d I ω T ∧ ∀ i P, M.PairMember I i P T → φ.denote η i P := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨e,empty,ew⟩ := hω.1.1
  obtain ⟨S,pow⟩ := ZF.exists_powerSet h ω
  let χ : UnarySchema 1 := {
    code := closedₛ .conj (finite_m 𝒞 (.bound 1) .newest) (.existsE (.mem .newest (.bound 1))) }
  let ξ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  obtain ⟨B,bB⟩ := ZF.separation_exists_d h χ ξ S
  have set P : M.mem P B ↔ M.MemberSubset P ω ∧ Finite_d I ω P ∧ ∃ x, M.mem x P := by
    refine (bB P).trans (and_congr (pow P) ?_)
    simp only [χ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_mem_iff,finite_sat_l I h.1]
    rfl
  let t : Fin n → Term (n+4) := fun a => .bound ⟨a.val+4,by omega⟩
  have ht : ∀ a, (t a).freeSupport = [] := fun _ => rfl
  let θ : UnarySchema (n+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, ht]]
      .conj (md_pack_lt_m (.bound 1) .newest)
        (.existsE (.conj (Formula.isSuccessor .newest (.bound 3)) (binary_pred_m φ t .newest (.bound 1)))) }
  have re i P Q j : (⟨fun a => (t a).eval ((((η.push i).push P).push Q).push j),
      ((((η.push i).push P).push Q).push j).free⟩ : Env M n) = η := by
    rw [Env.mk.injEq]
    exact ⟨funext fun _ => rfl,rfl⟩
  have sat i P Q : θ.denote ((η.push i).push P) Q ↔
      Md_pack_lt_d P Q ∧ ∃ j, M.SuccessorOf j i ∧ φ.denote η j Q := by
    simp only [θ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_isSuccessor_iff,md_pack_lt_sat_l,binary_pred_sat_l,re]
    rfl
  obtain ⟨P,pe,pw,pf,pne,_⟩ := pick e e ew ew
  obtain ⟨T,d,base,step⟩ := ZFC.indexed_choice_l I Z θ η hω ((set P).mpr ⟨pw,pf,pne⟩) (by
    intro i P iw pB
    obtain ⟨pw,pf,_⟩ := (set P).mp pB
    obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
    obtain ⟨b,bw,cut⟩ := (md_bdd_finite_l I h hω pw).mpr pf
    obtain ⟨Q,qr,qw,qf,qne,tail⟩ := pick j b jw bw
    exact ⟨Q,(set Q).mpr ⟨qw,qf,qne⟩,(sat i P Q).mpr
      ⟨fun x xp y yq => (o.mem (qw y yq)).transitive b (tail y yq) x (cut x xp),j,ij,qr⟩⟩)
  let ψ : BinarySchema 0 := {code := closedₛ md_pack_lt_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => e⟩
  have lt P Q : ψ.denote ρ P Q ↔ Md_pack_lt_d P Q := readₛ md_pack_lt_sat_l ..
  have rel := ZF.rel_chain_l I h ψ ρ hω d
    (fun P Q R _ qB rB pq qr => (lt P R).mpr fun x xp y yr => by
      obtain ⟨z,zq⟩ := ((set Q).mp qB).2.2
      exact (o.mem (((set R).mp rB).1 y yr)).transitive z ((lt Q R).mp qr z zq y yr) x ((lt P Q).mp pq x xp z zq))
    (fun i j P Q ij ip jq => (lt P Q).mpr ((sat i P Q).mp (step i j P Q ij ip jq)).1)
  have before i j P Q (ij : M.mem i j) (ip : M.PairMember I i P T) (jq : M.PairMember I j Q T) :=
    (lt P Q).mp (rel i j P Q ij ip jq)
  refine ⟨T,⟨⟨d.1,d.2.1,fun _ P ip => (set P).mp (d.output_mem_of_pairMember ip),?_⟩,before⟩,?_⟩
  · intro i j P Q ne ip jq x xp xq
    rcases o.wellOrder.linear.compare i (d.input_mem_of_pairMember ip) j (d.input_mem_of_pairMember jq) with eq | ij | ji
    · exact ne (h.1.eq_of_same_members i j eq)
    · exact KP.mem_irrefl_d K x (before i j P Q ij ip jq x xp x xq)
    · exact KP.mem_irrefl_d K x (before j i Q P ji jq ip x xq x xp)
  · intro m Q mq
    classical
    by_cases ne : ∃ x, M.mem x m
    · obtain ⟨i,iw,im⟩ := Structure.IsOmega.exists_predecessor_of_mem_of_nonempty h hω (d.input_mem_of_pairMember mq) ne
      obtain ⟨P,_,ip⟩ := d.2.2 i iw
      obtain ⟨_,j,ij,r⟩ := (sat i P Q).mp (step i m P Q im ip mq)
      exact (Structure.SuccessorOf.eq h.1 ij im) ▸ r
    · have me := h.1.eq_of_same_members m e (fun x => ⟨fun xm => (ne ⟨x,xm⟩).elim, (empty x).elim⟩)
      exact (d.1.2 m P Q (me.symm ▸ base e empty) mq) ▸ (me.symm ▸ pe)

end PseudocompactMAD
