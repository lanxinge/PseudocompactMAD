import PseudocompactMAD.PsiTopology
import PseudocompactMAD.Blocks

/-! # 模型内的完整 Vietoris 超空间 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_viet_family_d / md_viet_family_m[𝒞] (ω τ G) in M using I :=
  ⟪G ⊆ τ ∧ Finite_d(ω,G) ∧ ∃ U, U ∈ G⟫

/-- 上条件是被开集族覆盖，下条件是命中每个开集。 -/
set_predicate Md_viet_neigh_d / md_viet_neigh_m (G F) in M :=
  ⟪(∀ x ∈ F, ∃ U ∈ G, x ∈ U) ∧ ∀ U ∈ G, ∃ x ∈ F, x ∈ U⟫

set_predicate Md_viet_open_d / md_viet_open_m[𝒞] (ω τ L W) in M using I :=
  ⟪W ⊆ L ∧ ∀ F ∈ W, ∃ G, Md_viet_family_d(ω,τ,G) ∧ Md_viet_neigh_d(G,F) ∧
    ∀ E ∈ L, Md_viet_neigh_d(G,E) → E ∈ W⟫

structure Md_vietoris_d (ω P τ L ν : M.Domain) : Prop where
  closed : ∀ F, M.mem F L ↔ Md_closed_point_d P τ F
  topology : Top_d L ν
  opens : ∀ W, M.mem W ν ↔ Md_viet_open_d I ω τ L W

private set_predicate Md_viet_pair_d / md_viet_pair_m[𝒞] (F p) in M using I :=
  ⟪∃ U V, OrderedPairConvention.Interpretation.satisfies_code_iff(p,U,V) ∧
    ∃ x ∈ F, x ∈ U ∧ x ∈ V⟫

private set_predicate Md_viet_inter_d / md_viet_inter_m[𝒞] (p W) in M using I :=
  ⟪∃ U V, OrderedPairConvention.Interpretation.satisfies_code_iff(p,U,V) ∧
    ∀ x, x ∈ W ↔ x ∈ U ∧ x ∈ V⟫

/-- 两个基本邻域的交由所有命中该点的成对交集细化。 -/
private theorem md_viet_refine_l (h : M.Models ZF) {ω P τ G H F : M.Domain}
    (hω : M.IsOmega ω) (top : Top_d P τ)
    (g : Md_viet_family_d I ω τ G) (j : Md_viet_family_d I ω τ H)
    (fg : Md_viet_neigh_d G F) (fh : Md_viet_neigh_d H F) :
    ∃ R, Md_viet_family_d I ω τ R ∧ Md_viet_neigh_d R F ∧
      ∀ E, Md_viet_neigh_d R E → Md_viet_neigh_d G E ∧ Md_viet_neigh_d H E := by
  let K := ZF.modelsKP h
  obtain ⟨T,t⟩ := ZF.exists_cartesianProduct h I G H
  let φ : UnarySchema 1 := {code := closedₛ md_viet_pair_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat p : φ.denote η p ↔ Md_viet_pair_d I F p := readₛ md_viet_pair_sat_l I ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η T
  have pairs p : M.mem p D ↔ ∃ U V, M.mem U G ∧ M.mem V H ∧ I.Codes p U V ∧
      ∃ x, M.mem x F ∧ M.mem x U ∧ M.mem x V := by
    constructor
    · intro pd
      obtain ⟨pt,hits⟩ := (d p).mp pd
      obtain ⟨U,ug,V,vh,c⟩ := (t p).mp pt
      obtain ⟨U',V',c',hit⟩ := (sat p).mp hits
      obtain ⟨rfl,rfl⟩ := I.injective c' c
      exact ⟨_,_,ug,vh,c,hit⟩
    · rintro ⟨U,V,ug,vh,c,hit⟩
      exact (d p).mpr ⟨(t p).mpr ⟨U,ug,V,vh,c⟩,(sat p).mpr ⟨U,V,c,hit⟩⟩
  let ψ : BinarySchema 0 := {code := closedₛ md_viet_inter_m 𝒞 (.bound 1) .newest}
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => F⟩
  have inter p W : ψ.denote ξ p W ↔ Md_viet_inter_d I p W := readₛ md_viet_inter_sat_l I ..
  have total p (pd : M.mem p D) : ∃ W, ψ.denote ξ p W := by
    obtain ⟨U,V,_,_,c,_⟩ := (pairs p).mp pd
    exact (KP.intersection_exists_d K U V).imp fun W w => (inter p W).mpr ⟨U,V,c,w⟩
  have unique p (_ : M.mem p D) W E (w : ψ.denote ξ p W) (e : ψ.denote ξ p E) : W = E := by
    obtain ⟨U,V,c,a⟩ := (inter p W).mp w
    obtain ⟨U',V',c',b⟩ := (inter p E).mp e
    obtain ⟨rfl,rfl⟩ := I.injective c' c
    exact h.1.eq_of_same_members W E fun x => (a x).trans (b x).symm
  obtain ⟨R,r⟩ := ZF.exists_functionalImageOn h ψ ξ D total unique
  have rf := ZF.finite_defined_image_l I h hω
    (ZF.finite_subset_l I h (ZF.finite_product_l I h hω g.2.1 j.2.1 t) (fun p pd => ((d p).mp pd).1))
    ψ ξ total unique r
  have row {W} (wr : M.mem W R) : ∃ U V, M.mem U G ∧ M.mem V H ∧
      (∃ x, M.mem x F ∧ M.mem x U ∧ M.mem x V) ∧ ∀ x, M.mem x W ↔ M.mem x U ∧ M.mem x V := by
    obtain ⟨p,pd,w⟩ := (r W).mp wr
    obtain ⟨U,V,ug,vh,c,hit⟩ := (pairs p).mp pd
    obtain ⟨U',V',c',w⟩ := (inter p W).mp w
    obtain ⟨rfl,rfl⟩ := I.injective c' c
    exact ⟨_,_,ug,vh,hit,w⟩
  have make {U V x} (ug : M.mem U G) (vh : M.mem V H)
      (xf : M.mem x F) (xu : M.mem x U) (xv : M.mem x V) :
      ∃ W, M.mem W R ∧ ∀ y, M.mem y W ↔ M.mem y U ∧ M.mem y V := by
    obtain ⟨p,c⟩ := I.total U V
    obtain ⟨W,w⟩ := KP.intersection_exists_d K U V
    exact ⟨W,(r W).mpr ⟨p,(pairs p).mpr ⟨U,V,ug,vh,c,x,xf,xu,xv⟩,(inter p W).mpr ⟨U,V,c,w⟩⟩,w⟩
  have meet : Md_viet_neigh_d R F := by
    refine ⟨?_,?_⟩
    · intro x xf
      obtain ⟨U,ug,xu⟩ := fg.1 x xf
      obtain ⟨V,vh,xv⟩ := fh.1 x xf
      exact (make ug vh xf xu xv).imp fun W w => ⟨w.1,(w.2 x).mpr ⟨xu,xv⟩⟩
    · intro W wr
      obtain ⟨U,V,_,_,hit,w⟩ := row wr
      exact hit.imp fun x hx => ⟨hx.1,(w x).mpr hx.2⟩
  have rt : M.MemberSubset R τ := by
    intro W wr
    obtain ⟨U,V,ug,vh,_,w⟩ := row wr
    obtain ⟨S,s,st⟩ := top.2.2.2.1 U V (g.1 U ug) (j.1 V vh)
    exact (h.1.eq_of_same_members S W (fun x => (s x).trans (w x).symm)) ▸ st
  have nr : ∃ W, M.mem W R := by
    obtain ⟨U,ug⟩ := g.2.2
    obtain ⟨x,xf,_⟩ := fg.2 U ug
    exact (meet.1 x xf).imp fun _ a => a.1
  refine ⟨R,⟨rt,rf,nr⟩,meet,fun E re => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · intro x xe
    obtain ⟨W,wr,xw⟩ := re.1 x xe
    obtain ⟨U,V,ug,vh,_,w⟩ := row wr
    exact ⟨U,ug,((w x).mp xw).1⟩
  · intro U ug
    obtain ⟨x,xf,xu⟩ := fg.2 U ug
    obtain ⟨V,vh,xv⟩ := fh.1 x xf
    obtain ⟨W,wr,w⟩ := make ug vh xf xu xv
    exact (re.2 W wr).imp fun y hy => ⟨hy.1,((w y).mp hy.2).1⟩
  · intro x xe
    obtain ⟨W,wr,xw⟩ := re.1 x xe
    obtain ⟨U,V,ug,vh,_,w⟩ := row wr
    exact ⟨V,vh,((w x).mp xw).2⟩
  · intro V vh
    obtain ⟨x,xf,xv⟩ := fh.2 V vh
    obtain ⟨U,ug,xu⟩ := fg.1 x xf
    obtain ⟨W,wr,w⟩ := make ug vh xf xu xv
    exact (re.2 W wr).imp fun y hy => ⟨hy.1,((w y).mp hy.2).2⟩

/-- 从实际开集族构造完整超空间及其 Vietoris 拓扑。 -/
theorem md_vietoris_l (h : M.Models ZF) {ω P τ : M.Domain}
    (hω : M.IsOmega ω) (top : Top_d P τ) :
    ∃ L ν, Md_vietoris_d I ω P τ L ν := by
  let K := ZF.modelsKP h
  obtain ⟨L,l⟩ := md_closed_space_l h P τ
  obtain ⟨Q,q⟩ := ZF.exists_powerSet h L
  let φ : UnarySchema 3 := {code := closedₛ md_viet_open_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push τ |>.push L
  have sat W : φ.denote η W ↔ Md_viet_open_d I ω τ L W := readₛ md_viet_open_sat_l I h.1 ..
  obtain ⟨ν,v⟩ := ZF.separation_exists_d h φ η Q
  have op W : M.mem W ν ↔ Md_viet_open_d I ω τ L W :=
    (v W).trans ⟨fun a => (sat W).mp a.2,fun a => ⟨(q W).mpr a.1,(sat W).mpr a⟩⟩
  obtain ⟨e,empty⟩ := KP.exists_empty K
  refine ⟨L,ν,l,⟨fun W w => ((op W).mp w).1,?_,?_,?_,?_⟩,op⟩
  · obtain ⟨G,g⟩ := KP.exists_pair K P P
    have pg := (g P).mpr (.inl rfl)
    have gt : M.MemberSubset G τ := fun U ug => ((g U).mp ug).elim
      (fun eq => eq.symm ▸ top.2.1) (fun eq => eq.symm ▸ top.2.1)
    refine (op L).mpr ⟨fun _ => id,fun F fl => ⟨G,⟨gt,md_fin_pair_l I h hω g,P,pg⟩,?_,fun _ h _ => h⟩⟩
    have f := (l F).mp fl
    exact ⟨fun x xf => ⟨P,pg,f.1 x xf⟩,fun U ug =>
      ((g U).mp ug).elim (fun eq => f.2.1.imp fun x xf => ⟨xf,eq.symm ▸ f.1 x xf⟩)
        (fun eq => f.2.1.imp fun x xf => ⟨xf,eq.symm ▸ f.1 x xf⟩)⟩
  · exact ⟨e,empty,(op e).mpr ⟨fun x xe => (empty x xe).elim,fun F fe => (empty F fe).elim⟩⟩
  · intro U V uv vv
    obtain ⟨W,w⟩ := KP.intersection_exists_d K U V
    have u := (op U).mp uv
    have v := (op V).mp vv
    refine ⟨W,w,(op W).mpr ⟨fun x xw => u.1 x ((w x).mp xw).1,?_⟩⟩
    intro F fw
    obtain ⟨G,g,fg,ug⟩ := u.2 F ((w F).mp fw).1
    obtain ⟨H,j,fh,vh⟩ := v.2 F ((w F).mp fw).2
    obtain ⟨R,rt,fr,sub⟩ := md_viet_refine_l I h hω top g j fg fh
    exact ⟨R,rt,fr,fun E el er => (w E).mpr ⟨ug E el (sub E er).1,vh E el (sub E er).2⟩⟩
  · intro A av
    obtain ⟨W,w⟩ := KP.exists_union K A
    refine ⟨W,w,(op W).mpr ⟨fun F fw => ((w F).mp fw).elim fun U hu => ((op U).mp (av U hu.1)).1 F hu.2,?_⟩⟩
    intro F fw
    obtain ⟨U,ua,fu⟩ := (w F).mp fw
    obtain ⟨G,g,fg,inU⟩ := ((op U).mp (av U ua)).2 F fu
    exact ⟨G,g,fg,fun E el eg => (w E).mpr ⟨U,ua,inU E el eg⟩⟩

theorem md_viet_basic_l (h : M.Models ZF) {ω P τ L ν G : M.Domain}
    (v : Md_vietoris_d I ω P τ L ν) (g : Md_viet_family_d I ω τ G) :
    ∃ W, M.mem W ν ∧ ∀ F, M.mem F W ↔ M.mem F L ∧ Md_viet_neigh_d G F := by
  let φ : UnarySchema 1 := {code := closedₛ md_viet_neigh_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have sat F : φ.denote η F ↔ Md_viet_neigh_d G F := readₛ md_viet_neigh_sat_l ..
  obtain ⟨W,w⟩ := ZF.separation_exists_d h φ η L
  have read F := (w F).trans (and_congr_right fun _ => sat F)
  exact ⟨W,(v.opens W).mpr ⟨fun F fw => ((read F).mp fw).1,fun F fw =>
    ⟨G,g,((read F).mp fw).2,fun E el eg => (read E).mpr ⟨el,eg⟩⟩⟩,read⟩

end PseudocompactMAD
