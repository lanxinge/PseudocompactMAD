import PseudocompactMAD.Selectors

/-! # 分支在首个分歧前重合，分歧后进入不交储池 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_agree_d / md_agree_m[𝒞] (f g i) in M using I :=
  ⟪∀ j ∈ i, ∀ a b, Formula.satisfies_orderedPairMem_iff(j, a, f) →
    Formula.satisfies_orderedPairMem_iff(j, b, g) → Formula.satisfies_extensionalEq_iff_eq(a, b)⟫

private set_predicate Md_agree_walk_d / md_agree_walk_m[𝒞] (f g H L i) in M using I :=
  ⟪Md_agree_d(f, g, i) → ∀ X Y, Formula.satisfies_orderedPairMem_iff(i, X, H) →
    Formula.satisfies_orderedPairMem_iff(i, Y, L) → Formula.satisfies_extensionalEq_iff_eq(X, Y)⟫

private theorem md_follow_compare_l (h : Extensional M) {z o a b U S D P Q R : M.Domain}
    (ne : z ≠ o) (s : M.IsSetFunction I S)
    (f : Md_follow_d I z o a U S D P Q) (g : Md_follow_d I z o b U S D P R) :
    (a = b → Q = R) ∧ (a ≠ b → M.IsDisjoint Q R) := by
  obtain ⟨V,X,pv,x,q⟩ := f
  obtain ⟨W,Y,pw,y,r⟩ := g
  have vw := s.2 P V W pv pw
  subst W
  have eq (e : X = Y) : Q = R := h.eq_of_same_members _ _ fun t =>
    (q t).trans ((e.symm ▸ r) t).symm
  rcases x with ⟨az,x⟩ | ⟨ao,x⟩ <;> rcases y with ⟨bz,y⟩ | ⟨bo,y⟩
  · exact ⟨fun _ => eq (h.eq_of_same_members _ _ fun t => (x t).trans (y t).symm),
      fun e => (e (az.trans bz.symm)).elim⟩
  · exact ⟨fun e => (ne (az.symm.trans (e.trans bo))).elim,fun _ t ⟨tq,tr⟩ =>
      ((y t).mp ((r t).mp tr).1).2 ((x t).mp ((q t).mp tq).1).2⟩
  · exact ⟨fun e => (ne (bz.symm.trans (e.symm.trans ao))).elim,fun _ t ⟨tq,tr⟩ =>
      ((x t).mp ((q t).mp tq).1).2 ((y t).mp ((r t).mp tr).1).2⟩
  · exact ⟨fun _ => eq (h.eq_of_same_members _ _ fun t => (x t).trans (y t).symm),
      fun e => (e (ao.trans bo.symm)).elim⟩

theorem md_edges_compare_l (h : M.Models KP) {W G K f g z o i X Y R : M.Domain}
    (ne : z ≠ o) (w : M.IsSetFunction I W) (k : M.IsSetFunction I K)
    (frozen : ∀ j t, M.PairMember I j t K → Md_move_at_d I W G j t)
    (e : Md_walk_edge_d I W G K f z o i X Y) (e' : Md_walk_edge_d I W G K g z o i X R) :
    ∃ a b, M.PairMember I i a f ∧ M.PairMember I i b g ∧
      (a = b → Y = R) ∧ (a ≠ b → M.IsDisjoint Y R) := by
  obtain ⟨t,S,D,U,a,it,ts,iu,ia,_,f⟩ := e
  obtain ⟨v,T,E,V,b,iv,vt,iv',ib,_,g⟩ := e'
  have tv := k.2 i t v it iv
  subst v
  obtain ⟨rfl,rfl⟩ := (kp_pair_l h).injective ts vt
  have uv := w.2 i U V iu iv'
  subst V
  obtain ⟨j,p,q,D₀,A₀,D₁,A₁,U',S',a',ij,ip,jq,pc,qc,iu',tc,up⟩ := frozen i t it
  obtain ⟨rfl,rfl⟩ := (kp_pair_l h).injective ts tc
  exact ⟨a,b,ia,ib,md_follow_compare_l I h.1 ne up.2.1 f g⟩

/-- 两条分支若在指定长度以前用相同的位，则该层储池相同。 -/
theorem md_walk_agree_l (h : M.Models ZF) {ω W G K f g z o P H L : M.Domain}
    (hω : M.IsOmega ω) (ne : z ≠ o) (w : M.IsSetFunction I W) (k : M.IsSetFunction I K)
    (frozen : ∀ i t, M.PairMember I i t K → Md_move_at_d I W G i t)
    (a : Md_walk_d I ω W G K f z o P H) (b : Md_walk_d I ω W G K g z o P L) :
    ∀ i, M.mem i ω → Md_agree_walk_d I f g H L i := by
  let Kp := ZF.modelsKP h
  let φ : UnarySchema 4 := {
    code := closedₛ md_agree_walk_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (((⟨fun _ => f,fun _ => f⟩ : Env M 1).push g).push H).push L
  have read i : φ.denote η i ↔ Md_agree_walk_d I f g H L i :=
    readₛ md_agree_walk_sat_l I h.1 _ _ _ _ _ _
  apply hω.induction (Md_agree_walk_d I f g H L)
  · obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨T,fun i => (t i).trans (and_congr_right fun _ => read i)⟩
  · intro e he _ X Y ex ey
    exact (a.graph.2 e X P ex (a.initial e he)).trans (b.graph.2 e Y P ey (b.initial e he)).symm
  · intro i iw ih j ij agree X Y jx jy
    obtain ⟨R,ir⟩ := (a.domain i).mp iw
    obtain ⟨S,is⟩ := (b.domain i).mp iw
    have eq : R = S := ih (fun l li => agree l ((ij l).mpr (.inl li))) R S ir is
    subst S
    obtain ⟨u,v,iu,iv,eq,_⟩ := md_edges_compare_l I Kp ne w k frozen
      (a.edge i j R X ij ir jx) (b.edge i j R Y ij is jy)
    exact eq (agree i ij.predecessor_mem u v iu iv)

private set_predicate Md_diff_d / md_diff_m[𝒞] (f g i) in M using I :=
  ⟪∃ a b, Formula.satisfies_orderedPairMem_iff(i, a, f) ∧
    Formula.satisfies_orderedPairMem_iff(i, b, g) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(a, b)⟫

/-- 首个分歧坐标从实际序数定义域取最小元。 -/
theorem md_first_diff_ord_l (h : M.Models ZF) {ω B f g : M.Domain} (o : M.IsOrdinal ω)
    (fF : M.IsSetFunctionFromTo I f ω B) (gF : M.IsSetFunctionFromTo I g ω B) (ne : f ≠ g) :
    ∃ i, M.mem i ω ∧ Md_agree_d I f g i ∧
      ∃ a b, M.PairMember I i a f ∧ M.PairMember I i b g ∧ a ≠ b := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ md_diff_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push g
  have sat i : φ.denote η i ↔ Md_diff_d I f g i := readₛ md_diff_sat_l I h.1 _ _ _ _
  obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η ω
  have hit i : M.mem i T ↔ M.mem i ω ∧ Md_diff_d I f g i :=
    (t i).trans (and_congr_right fun _ => sat i)
  obtain ⟨j,a,b,jw,ja,jb,ab⟩ := Descriptive.ds_differ_l I h.1 fF gF ne
  obtain ⟨i,it,least⟩ := o.wellOrder.least T (fun i it => ((hit i).mp it).1)
    ⟨j,(hit j).mpr ⟨jw,a,b,ja,jb,ab⟩⟩
  obtain ⟨iw,w⟩ := (hit i).mp it
  refine ⟨i,iw,?_,w⟩
  intro l li u v lu lv
  apply Classical.byContradiction
  intro ne
  rcases least l ((hit l).mpr ⟨o.transitive i iw l li,u,v,lu,lv,ne⟩) with eq | il
  · exact KP.mem_irrefl_d K l ((h.1.eq_of_same_members i l eq) ▸ li)
  · exact KP.mem_irrefl_d K i ((o.mem iw).transitive l li i il)

theorem md_first_diff_l (h : M.Models ZF) {ω B f g : M.Domain} (hω : M.IsOmega ω)
    (fF : M.IsSetFunctionFromTo I f ω B) (gF : M.IsSetFunctionFromTo I g ω B) (ne : f ≠ g) :
    ∃ i, M.mem i ω ∧ Md_agree_d I f g i ∧
      ∃ a b, M.PairMember I i a f ∧ M.PairMember I i b g ∧ a ≠ b :=
  md_first_diff_ord_l I h (hω.isOrdinal (ZF.modelsKP h)) fF gF ne

end PseudocompactMAD
