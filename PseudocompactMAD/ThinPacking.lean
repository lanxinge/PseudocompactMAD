import PseudocompactMAD.BlockIdeal
import PseudocompactMAD.Diagonal

/-! # Extraction B 的三角指标和等宽分块 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_tri_entry_d / md_tri_entry_m[𝒞] (ω p) in M using I :=
  ⟪∃ j ∈ ω, ∃ s, Formula.satisfies_isSuccessor_iff(s, j) ∧
    ∃ i ∈ s, OrderedPairConvention.Interpretation.satisfies_code_iff(p, j, i)⟫

private set_predicate Md_square_width_d / md_square_width_m[𝒞] (C Q D j n) in M using I :=
  ⟪n ∈ D ∧ ∃ s A, Formula.satisfies_isSuccessor_iff(s, j) ∧
    Formula.satisfies_isCartesianProduct_iff(A, s, s) ∧ Md_width_d(C, Q, n, A)⟫

private set_predicate Md_square_edge_d / md_square_edge_m[𝒞] (C Q D p) in M using I :=
  ⟪∃ j n, OrderedPairConvention.Interpretation.satisfies_code_iff(p, j, n) ∧ Md_square_width_d(C, Q, D, j, n)⟫

private set_predicate Md_square_pack_d / md_square_pack_m[𝒞] (C Q N j f) in M using I :=
  ⟪∃ n V X s A, Formula.satisfies_orderedPairMem_iff(j, n, N) ∧
    Formula.satisfies_orderedPairMem_iff(n, V, C) ∧ Md_cell_d(Q, V, X) ∧
    Formula.satisfies_isSuccessor_iff(s, j) ∧ Formula.satisfies_isCartesianProduct_iff(A, s, s) ∧
    Formula.satisfies_isInjectionFromTo_iff(f, A, X)⟫

private set_predicate Md_pack_cell_d / md_pack_cell_m[𝒞] (F p W) in M using I :=
  ⟪∃ j i f, OrderedPairConvention.Interpretation.satisfies_code_iff(p, j, i) ∧
    Formula.satisfies_orderedPairMem_iff(j, f, F) ∧
    ∀ x, x ∈ W ↔ ∃ q k, OrderedPairConvention.Interpretation.satisfies_code_iff(q, i, k) ∧
      Formula.satisfies_orderedPairMem_iff(q, x, f)⟫

structure Md_packing_d (ω C Q Δ G : M.Domain) : Prop where
  graph : M.IsSetFunction I G
  domain : M.IsDomainOf I Δ G
  cell : ∀ p W, M.PairMember I p W G → Finite_d I ω W ∧ M.MemberSubset W Q
  width : ∀ j, M.mem j ω → ∃ n V, M.mem n ω ∧ M.PairMember I n V C ∧
    ∀ p i W, I.Codes p j i → M.PairMember I p W G →
      M.MemberSubset W V ∧ ∀ s, M.SuccessorOf s j → M.CardinalLessOrEqual I s W
  disjoint : ∀ j i k p q W U, I.Codes p j i → I.Codes q j k →
    M.PairMember I p W G → M.PairMember I q U G → ∀ x, M.mem x W → M.mem x U → p = q

private theorem md_square_rows_l (h : M.Models ZF) {ω Q V s A X f i : M.Domain}
    (sw : M.mem s ω) (is : M.mem i s)
    (prod : M.IsCartesianProduct I A s s) (cell : Md_cell_d Q V X)
    (fi : M.IsSetInjectionFromTo I f A X) :
    ∃ W, Finite_d I ω W ∧ M.CardinalLessOrEqual I s W ∧
      M.MemberSubset W Q ∧ M.MemberSubset W V ∧ ∀ x, M.mem x W ↔
        ∃ q k, I.Codes q i k ∧ M.PairMember I q x f := by
  obtain ⟨A₀,a⟩ := ZF.exists_cartesianRow h I i s
  have sub : M.MemberSubset A₀ A := fun q hq => by
    obtain ⟨k,ks,c⟩ := (a q).mp hq
    exact (prod q).mpr ⟨i,is,k,ks,c⟩
  obtain ⟨g,gf⟩ := ZF.exists_restriction h I f A₀
  have gF := gf.isSetFunctionFromTo fi.1 sub
  obtain ⟨W,w⟩ := ZF.exists_range_of_setFunction h I gF.1 gF.2.1
  have im {p x} (px : M.PairMember I p x g) := ((gf.2 p x).mp px).2
  have wf : M.IsSetFunctionFromTo I g A₀ W := ⟨gF.1,gF.2.1,fun p pa =>
    (gF.2.2 p pa).imp fun x hx => ⟨(w x).mpr ⟨p,hx.2⟩,hx.2⟩⟩
  obtain ⟨b,bf⟩ := ZF.equinumerous_cartesianRow h I a
  have eq : M.Equinumerous I s W := (show M.Equinumerous I s A₀ from ⟨b,bf⟩).trans h I
    ⟨g,⟨wf,fun p q x hp hq => fi.2 p q x (im hp) (im hq)⟩,
      fun x hx => ((w x).mp hx).imp fun p px => ⟨gF.input_mem_of_pairMember px,px⟩⟩
  have subX : M.MemberSubset W X := fun x wx =>
    ((w x).mp wx).elim fun p px => gF.output_mem_of_pairMember px
  refine ⟨W,⟨s,sw,(eq.symm h I).imp fun _ b => b.1⟩,eq.imp (fun _ b => b.1),
    fun x wx => ((cell x).mp (subX x wx)).1,fun x wx => ((cell x).mp (subX x wx)).2,?_⟩
  intro x
  constructor
  · rintro wx
    obtain ⟨q,qx⟩ := (w x).mp wx
    obtain ⟨k,_,c⟩ := (a q).mp (gF.input_mem_of_pairMember qx)
    exact ⟨q,k,c,im qx⟩
  · rintro ⟨q,k,c,qx⟩
    obtain ⟨i',_,k',ks,c'⟩ := (prod q).mp (fi.1.input_mem_of_pairMember qx)
    exact (w x).mpr ⟨q,(gf.2 q x).mpr ⟨(a q).mpr ⟨k,(I.injective c c').2.symm ▸ ks,c⟩,qx⟩⟩

/-- 依次选宽度至少为 (j+1)² 的块，再按三角指标取该块的 j+1 个等宽子块。 -/
theorem md_packing_l (Z : M.Models ZFC) {ω C Q Δ : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (fat : Md_fat_d I ω C Q)
    (tri : ∀ p, M.mem p Δ ↔ Md_tri_entry_d I ω p) :
    ∃ G, Md_packing_d I ω C Q Δ G := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨D,dc,gr⟩ := md_fat_grow_l I Z hω c fat
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 3 := {
    code := closedₛ md_square_edge_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push Q |>.push D
  obtain ⟨R,r⟩ := ZF.separation_exists_d h φ η P
  have sat p : φ.denote η p ↔ Md_square_edge_d I C Q D p := readₛ md_square_edge_sat_l I h.1 ..
  have rr p := (r p).trans (and_congr_right fun _ => sat p)
  obtain ⟨N,_,nf,_,_,nr,_⟩ := md_diagonal_l I Z hω (R := R) (by
    intro j jw b bw
    obtain ⟨s,sj,sw⟩ := hω.1.2 j jw
    obtain ⟨A,a⟩ := ZF.exists_cartesianProduct h I s s
    have ss : Finite_d I ω s := ⟨s,sw,ZF.exists_inclusionInjection h I (fun _ => id)⟩
    obtain ⟨k,kw,ka⟩ := ZF.finite_product_l I h hω ss ss a
    obtain ⟨u,uw,cut⟩ := gr k kw
    obtain ⟨m,mw,_,_,bound⟩ := md_omega_max_l K hω bw uw
    obtain ⟨n,nd,mn⟩ := dc.2 m mw
    have nw := dc.1 n nd
    obtain ⟨bn,un⟩ := bound n nw mn
    obtain ⟨V,X,nv,x,kx⟩ := cut n nd un
    obtain ⟨p,pjn⟩ := I.total j n
    exact ⟨n,nw,bn,p,pjn,(rr p).mpr ⟨(pp p).mpr ⟨j,jw,n,nw,pjn⟩,j,n,pjn,nd,s,A,sj,a,
      V,X,nv,x,md_le_trans_l I h ka kx⟩⟩)
  let ψ : BinarySchema 3 := {code := closedₛ md_square_pack_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ξ := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push Q |>.push N
  have read j f : ψ.denote ξ j f ↔ Md_square_pack_d I C Q N j f := readₛ md_square_pack_sat_l I h.1 ..
  obtain ⟨_,F,f,ff⟩ := ZFC.collect_choice_l I Z ψ ξ ω (by
    intro j jw
    obtain ⟨n,_,jn⟩ := nf.2.2 j jw
    obtain ⟨p,pjn,pr⟩ := nr j n jn
    obtain ⟨k,m,pkm,_,s,A,sk,a,V,X,mv,x,g,gi⟩ := ((rr p).mp pr).2
    obtain ⟨rfl,rfl⟩ := I.injective pjn pkm
    exact ⟨g,(read j g).mpr ⟨n,V,X,s,A,jn,mv,x,sk,a,gi⟩⟩)
  have unpack {j g} (jg : M.PairMember I j g F) := (read j g).mp (ff j g jg)
  let τ : BinarySchema 1 := {code := closedₛ md_pack_cell_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ζ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sees p W : τ.denote ζ p W ↔ Md_pack_cell_d I F p W := readₛ md_pack_cell_sat_l I ..
  obtain ⟨_,G,g,gg⟩ := ZFC.collect_choice_l I Z τ ζ Δ (by
    intro p pd
    obtain ⟨j,jw,s,sj,i,is,pji⟩ := (tri p).mp pd
    obtain ⟨v,_,jv⟩ := f.2.2 j jw
    obtain ⟨n,V,X,t,A,_,_,cell,tj,prod,inj⟩ := unpack jv
    have e := Structure.SuccessorOf.eq h.1 sj tj
    subst t
    obtain ⟨s',js',sw⟩ := hω.1.2 j jw
    obtain ⟨W,_,_,_,_,w⟩ := md_square_rows_l I h
      (Structure.SuccessorOf.eq h.1 js' sj ▸ sw) is prod cell inj
    exact ⟨W,(sees p W).mpr ⟨j,i,v,pji,jv,w⟩⟩)
  have see {p W} (pW : M.PairMember I p W G) := (sees p W).mp (gg p W pW)
  have row {p W j i v} (pW : M.PairMember I p W G) (pji : I.Codes p j i)
      (jv : M.PairMember I j v F) :
      ∀ x, M.mem x W ↔ ∃ q k, I.Codes q i k ∧ M.PairMember I q x v := by
    obtain ⟨j',i',v',c,jv',wx⟩ := see pW
    obtain ⟨rfl,rfl⟩ := I.injective pji c
    exact f.1.2 j v' v jv' jv ▸ wx
  have specs {p W j i v V X s A} (pW : M.PairMember I p W G) (pji : I.Codes p j i)
      (jv : M.PairMember I j v F) (xs : Md_cell_d Q V X)
      (sj : M.SuccessorOf s j) (a : M.IsCartesianProduct I A s s)
      (inj : M.IsSetInjectionFromTo I v A X) :
      Finite_d I ω W ∧ M.MemberSubset W Q ∧ M.MemberSubset W V ∧ M.CardinalLessOrEqual I s W := by
    obtain ⟨j',jw,s',s'j,i',is',c⟩ := (tri p).mp (g.input_mem_of_pairMember pW)
    obtain ⟨rfl,rfl⟩ := I.injective pji c
    have e := Structure.SuccessorOf.eq h.1 sj s'j
    subst s'
    obtain ⟨t,tj,tw⟩ := hω.1.2 j jw
    obtain ⟨L,fin,le,lq,lv,lx⟩ := md_square_rows_l I h (Structure.SuccessorOf.eq h.1 tj sj ▸ tw) is' a xs inj
    have eq := h.1.eq_of_same_members L W fun x => (lx x).trans (row pW pji jv x).symm
    exact eq ▸ ⟨fin,lq,lv,le⟩
  refine ⟨G,g.1,g.2.1,?_,?_,?_⟩
  · intro p W pW
    obtain ⟨j,i,v,pji,jv,_⟩ := see pW
    obtain ⟨_,_,_,_,_,_,_,x,sj,a,inj⟩ := unpack jv
    exact ⟨(specs pW pji jv x sj a inj).1,(specs pW pji jv x sj a inj).2.1⟩
  · intro j jw
    obtain ⟨v,_,jv⟩ := f.2.2 j jw
    obtain ⟨n,V,X,s,A,jn,nV,x,sj,a,inj⟩ := unpack jv
    refine ⟨n,V,nf.output_mem_of_pairMember jn,nV,fun p i W pji pW => ?_⟩
    have h := (specs pW pji jv x sj a inj).2.2
    exact ⟨h.1,fun t tj => Structure.SuccessorOf.eq (ZFC.models_zf_l Z).1 sj tj ▸ h.2⟩
  · intro j i k p q W U pji qjk pW qU x xW xU
    obtain ⟨_,_,v,c,jv,_⟩ := see pW
    have jv := (I.injective c pji).1 ▸ jv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,inj⟩ := unpack jv
    obtain ⟨a,b,ca,ax⟩ := (row pW pji jv x).mp xW
    obtain ⟨d,e,cd,dx⟩ := (row qU qjk jv x).mp xU
    have ik := (I.injective ca ((inj.2 a d x ax dx).symm ▸ cd)).1
    exact I.unique pji (ik.symm ▸ qjk)

end PseudocompactMAD
