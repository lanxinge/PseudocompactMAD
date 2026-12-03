import PseudocompactMAD.DeltaClosure
import PseudocompactMAD.VietorisCluster
import PseudocompactMAD.HistoryColumns
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 从余块聚点得到任意有限自然数集列的聚点 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Descriptive

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_delta_has_d / md_delta_has_m[𝒞] (S G n) in M using I :=
  ⟪∃ i U V D, Md_delta_at_d(S,G,n,i,U,V,D) ∧ ∃ x, x ∈ D⟫

private set_predicate Md_delta_block_d / md_delta_block_m[𝒞] (S G e n D) in M using I :=
  ⟪∃ k i U V, Formula.satisfies_orderedPairMem_iff(n,k,e) ∧ Md_delta_at_d(S,G,k,i,U,V,D)⟫

/-- 按共尾指标重新编号有余块的行，得到实际块序列。 -/
private theorem md_delta_blocks_l (Z : M.Models ZFC) {ω S G J : M.Domain}
    (hω : M.IsOmega ω) (s : Md_finite_seq_d I ω S) (g : Md_delta_seq_d I ω S G)
    (co : Md_cof_d ω J) (has : ∀ n, M.mem n J → Md_delta_has_d I S G n) :
    ∃ e C, M.IsCofinalOrdinalSequence I e ω ω ∧ Md_blocks_d I ω C ∧
      ∀ n D, M.PairMember I n D C → Md_delta_block_d I S G e n D := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let o := hω.isOrdinal Kp
  have lim : M.IsLimitOrdinal ω := ⟨o,hω.1.1.imp fun _ a => a.2,fun n nw =>
    (hω.1.2 n nw).imp fun _ a => ⟨a.2,a.1.predecessor_mem⟩⟩
  have cf : M.IsCofinalSubset J ω := ⟨lim,co.1,fun n => ⟨co.2 n,fun ⟨k,kj,nk⟩ => o.transitive k (co.1 k kj) n nk⟩⟩
  obtain ⟨e,f,ef⟩ := ZF.cc_strict_cofinal_l I h hω cf (ZF.exists_inclusionInjection h I co.1)
  let φ : BinarySchema 3 := {code := closedₛ md_delta_block_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => S,fun _ => S⟩ : Env M 1).push G |>.push e
  have sat n D : φ.denote η n D ↔ Md_delta_block_d I S G e n D := readₛ md_delta_block_sat_l I ..
  obtain ⟨C,c,cd,cr⟩ := md_schema_graph_l I Z φ η ω (by
    intro n nw
    obtain ⟨k,kj,nk⟩ := f.2.2 n nw
    obtain ⟨i,U,V,D,kd,_⟩ := has k kj
    exact ⟨D,(sat n D).mpr ⟨k,i,U,V,nk,kd⟩⟩) (by
    intro n _ D E nd ne
    obtain ⟨k,i,U,V,nk,kd⟩ := (sat n D).mp nd
    obtain ⟨l,j,W,T,nl,le⟩ := (sat n E).mp ne
    obtain rfl := f.1.2 n k l nk nl
    exact (md_delta_at_eq_l I h.1 s g kd le).2.2.2)
  have read n D (nd : M.PairMember I n D C) := (sat n D).mp ((cr n D).mp nd).2
  refine ⟨e,C,ef,⟨c,cd,?_,?_⟩,read⟩
  · intro n D nd
    obtain ⟨k,i,U,V,nk,kd⟩ := read n D nd
    obtain ⟨j,W,T,E,ke,ene⟩ := has k (f.output_mem_of_pairMember nk)
    have ne := (md_delta_at_eq_l I h.1 s g kd ke).2.2.2.symm ▸ ene
    obtain ⟨_,_,_,_,iv,d⟩ := kd
    obtain ⟨vw,vf⟩ := s.finite i V iv
    have dv : M.MemberSubset D V := fun x xd => ((d x).mp xd).1
    exact ⟨fun x xd => vw x (dv x xd),ZF.finite_subset_l I h vf dv,ne⟩
  · intro n m D E ne nd me x xd xe
    obtain ⟨k,i,U,V,nk,kd⟩ := read n D nd
    obtain ⟨l,j,W,T,ml,le⟩ := read m E me
    have nw := f.input_mem_of_pairMember nk
    have mw := f.input_mem_of_pairMember ml
    rcases o.wellOrder.linear.compare n nw m mw with eq | nm | mn
    · exact ne (h.1.eq_of_same_members n m eq)
    · exact (md_delta_order_l I s g (ef.isIncreasing.2 n nw m mw nm k l nk ml) kd le).2 x ⟨xd,xe⟩
    · exact (md_delta_order_l I s g (ef.isIncreasing.2 m mw n nw mn l k ml nk) le kd).2 x ⟨xe,xd⟩

private set_predicate Md_viet_touch_d / md_viet_touch_m (K U) in M :=
  ⟪∃ x ∈ K, x ∈ U⟫

/-- 只保留命中余块极限的下条件，同时保留整个上条件。 -/
private theorem md_viet_remainder_l (h : M.Models ZF) {ω P τ W K : M.Domain}
    (hω : M.IsOmega ω) (top : Top_d P τ) (w : Md_viet_family_d I ω τ W)
    (upper : ∀ x, M.mem x K → ∃ U, M.mem U W ∧ M.mem x U) (ne : ∃ x, M.mem x K) :
    ∃ R U, M.IsUnionOf U W ∧ Md_viet_family_d I ω τ R ∧ Md_viet_neigh_d R K ∧
      ∀ V, M.mem V R ↔ (M.mem V W ∧ Md_viet_touch_d K V) ∨ V = U := by
  let Kp := ZF.modelsKP h
  obtain ⟨U,u,ut⟩ := top.2.2.2.2 W w.1
  let φ : UnarySchema 1 := {code := closedₛ md_viet_touch_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => K,fun _ => K⟩
  have sat V : φ.denote η V ↔ Md_viet_touch_d K V := readₛ md_viet_touch_sat_l ..
  obtain ⟨A,a⟩ := ZF.separation_exists_d h φ η W
  obtain ⟨R,r⟩ := KP.exists_insert Kp A U
  have read V := (r V).trans (or_congr ((a V).trans (and_congr_right fun _ => sat V)) Iff.rfl)
  refine ⟨R,U,u,⟨fun V vr => ((read V).mp vr).elim (fun p => w.1 V p.1) (fun e => e.symm ▸ ut),
    ZF.finite_insert_l I h hω (ZF.finite_subset_l I h w.2.1 (fun V va => ((a V).mp va).1)) r,
    U,(read U).mpr (.inr rfl)⟩,?_,read⟩
  exact ⟨fun x xk => ⟨U,(read U).mpr (.inr rfl),(u x).mpr (upper x xk)⟩,fun V vr =>
    ((read V).mp vr).elim And.right (fun e => ne.imp fun x xk => ⟨xk,e.symm ▸ (u x).mpr (upper x xk)⟩)⟩

/-- Rodrigues–Tomita 的有限集列归约。递增部分取闭包；非空余块沿共尾指标取得聚点。 -/
theorem md_finite_seq_cluster_l (Z : M.Models ZFC) {ω P τ L ν S : M.Domain}
    (hω : M.IsOmega ω) (top : Top_d P τ) (v : Md_vietoris_d I ω P τ L ν)
    (wp : M.MemberSubset ω P) (s : Md_finite_seq_d I ω S)
    (closed : ∀ n V, M.PairMember I n V S → M.mem V L)
    (blocks : ∀ C, Md_blocks_d I ω C → ∃ K, Md_viet_cluster_d I ω C L ν K) :
    ∃ K, Md_viet_cluster_d I ω S L ν K := by
  classical
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let o := hω.isOrdinal Kp
  obtain ⟨G,g⟩ := md_delta_seq_l I Z hω s
  obtain ⟨A,aw,a⟩ := md_delta_union_exists_l I h s g
  obtain ⟨F,cl⟩ := md_closure_l h P τ A
  obtain ⟨U₀,u₀,fu⟩ := md_closure_compl_l h top cl
  have fp : M.MemberSubset F P := fun x xf => ((cl x).mp xf).1
  have upper {n i U V D} (nd : Md_delta_at_d I S G n i U V D) : M.MemberSubset U F := fun x xu =>
    (cl x).mpr ⟨wp x (aw x ((a x).mpr ⟨n,i,U,V,D,nd,xu⟩)),fun W _ xw =>
      ⟨x,(a x).mpr ⟨n,i,U,V,D,nd,xu⟩,xw⟩⟩
  let φ : UnarySchema 2 := {code := closedₛ md_delta_has_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => S,fun _ => S⟩ : Env M 1).push G
  have sat n : φ.denote η n ↔ Md_delta_has_d I S G n := readₛ md_delta_has_sat_l I ..
  obtain ⟨J,j⟩ := ZF.separation_exists_d h φ η ω
  have jw : M.MemberSubset J ω := fun n nj => ((j n).mp nj).1
  have has n := (j n).trans (and_congr_right fun _ => sat n)
  by_cases cf : Md_cof_d ω J
  · obtain ⟨e,C,ce,bc,read⟩ := md_delta_blocks_l I Z hω s g cf (fun n nj => ((has n).mp nj).2)
    obtain ⟨B,b⟩ := blocks C bc
    have Bc := (v.closed B).mp b.1
    obtain ⟨K,k⟩ := KP.exists_unionOfTwo Kp F B
    obtain ⟨U₁,u₁,bu⟩ := Bc.2.2
    obtain ⟨U,ui,ut⟩ := top.2.2.2.1 U₀ U₁ u₀ u₁
    have Ku x : M.mem x U ↔ M.mem x P ∧ ¬ M.mem x K := by
      rw [ui x,fu x,bu x,k x]
      exact ⟨fun p => ⟨p.1.1,fun a => a.elim p.1.2 p.2.2⟩,
        fun p => ⟨⟨p.1,fun f => p.2 (.inl f)⟩,⟨p.1,fun b => p.2 (.inr b)⟩⟩⟩
    have kl := (v.closed K).mpr ⟨fun x xk => ((k x).mp xk).elim (fp x) (Bc.1 x),
      Bc.2.1.imp fun x xb => (k x).mpr (.inr xb),U,ut,Ku⟩
    refine ⟨K,(md_viet_cluster_iff_l I h v).mpr ⟨kl,?_⟩⟩
    intro W w wk t tw
    obtain ⟨r,rw,tail⟩ := md_delta_tail_l I h hω s g cl a w.1 w.2.1
    obtain ⟨R,H,hu,fam,nb,hr⟩ := md_viet_remainder_l I h hω top w
      (fun x xb => wk.1 x ((k x).mpr (.inr xb))) Bc.2.1
    obtain ⟨z,zw,_,_,past⟩ := md_omega_max_l Kp hω rw tw
    obtain ⟨E,rg,eu⟩ := ce.isLimit.2.2
    obtain ⟨m,me,zm⟩ := (eu z).mp zw
    obtain ⟨j₀,jm⟩ := (rg m).mp me
    have j₀w := (ce.isIncreasing.1.1.2.2 j₀).mpr ⟨m,jm⟩
    obtain ⟨l,D,lw,jl,ld,_,dr⟩ := ((md_viet_cluster_iff_l I h v).mp b).2 R fam nb j₀ j₀w
    obtain ⟨n,i,P₁,V,ln,nd⟩ := read l D ld
    have mn := ce.isIncreasing.2 j₀ j₀w l lw jl m n jm ln
    have nw := ce.value_mem lw ln
    have zn := (o.mem nw).transitive m mn z zm
    obtain ⟨rn,tn⟩ := past n nw zn
    have row := nd
    obtain ⟨_,_,_,_,iv,_⟩ := nd
    have parts := md_delta_union_l I s g row
    refine ⟨i,V,parts.2,md_delta_late_l I h hω g tn row,iv,closed i V iv,?_,?_⟩
    · intro x xv
      rcases (parts.1 x).mp xv with xp | xd
      · exact wk.1 x ((k x).mpr (.inl (upper row x xp)))
      · obtain ⟨N,nr,xn⟩ := dr.1 x xd
        rcases (hr N).mp nr with ⟨nw,_⟩ | eq
        · exact ⟨N,nw,xn⟩
        · exact (hu x).mp (eq ▸ xn)
    · intro N nn
      obtain ⟨x,xk,xn⟩ := wk.2 N nn
      rcases (k x).mp xk with xf | xb
      · exact (tail N nn ⟨x,xf,xn⟩ n i P₁ V D rn row).imp fun y hy =>
          ⟨(parts.1 y).mpr (.inl hy.1),hy.2⟩
      · exact (dr.2 N ((hr N).mpr (.inl ⟨nn,x,xb,xn⟩))).imp fun y hy =>
          ⟨(parts.1 y).mpr (.inr hy.1),hy.2⟩
  · obtain ⟨b,bw,cut⟩ := Classical.byContradiction fun no => cf ((md_cof_iff_l Kp hω jw).mpr no)
    have noD {n i U V D} (nw : M.mem n ω) (bn : M.mem b n) (nd : Md_delta_at_d I S G n i U V D) :
        ∀ x, ¬ M.mem x D := fun x xd =>
      md_nat_asymm_l Kp hω nw bn (cut n ((has n).mpr ⟨nw,i,U,V,D,nd,x,xd⟩))
    obtain ⟨m,ms,mw⟩ := hω.1.2 b bw
    obtain ⟨i,Q,V,D,md⟩ := md_delta_at_l I Kp g mw
    have parts := (md_delta_union_l I s g md).1
    have read := md
    obtain ⟨_,_,_,_,iv,_⟩ := read
    obtain ⟨x,xv⟩ := ((v.closed V).mp (closed i V iv)).2.1
    have xf := upper md x (((parts x).mp xv).resolve_right (noD mw ms.predecessor_mem md x))
    have fl := (v.closed F).mpr ⟨fp,⟨x,xf⟩,U₀,u₀,fu⟩
    refine ⟨F,(md_viet_cluster_iff_l I h v).mpr ⟨fl,?_⟩⟩
    intro W w fw t tw
    obtain ⟨r,rw,tail⟩ := md_delta_tail_l I h hω s g cl a w.1 w.2.1
    obtain ⟨d,dw,_,_,atD⟩ := md_omega_max_l Kp hω bw rw
    obtain ⟨z,zw,_,_,atZ⟩ := md_omega_max_l Kp hω dw tw
    obtain ⟨n,zs,nw⟩ := hω.1.2 z zw
    obtain ⟨dn,tn⟩ := atZ n nw zs.predecessor_mem
    obtain ⟨bn,rn⟩ := atD n nw dn
    obtain ⟨i,Q,V,D,nd⟩ := md_delta_at_l I Kp g nw
    have parts := md_delta_union_l I s g nd
    have read := nd
    obtain ⟨_,_,_,_,iv,_⟩ := read
    refine ⟨i,V,parts.2,md_delta_late_l I h hω g tn nd,iv,closed i V iv,?_,?_⟩
    · exact fun x xv => fw.1 x (upper nd x (((parts.1 x).mp xv).resolve_right (noD nw bn nd x)))
    · exact fun U uw => (tail U uw (fw.2 U uw) n i Q V D rn nd).imp fun x hx =>
        ⟨(parts.1 x).mpr (.inl hx.1),hx.2⟩

end PseudocompactMAD
