import PseudocompactMAD.Blocks
import PseudocompactMAD.StageBudget
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain

/-! # 有限自然数集列的递增部分与互不相交余块 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_finite_seq_d (ω S : M.Domain) : Prop where
  graph : M.IsSetFunction I S
  domain : M.IsDomainOf I ω S
  finite : ∀ i V, M.PairMember I i V S → M.MemberSubset V ω ∧ Finite_d I ω V

private set_predicate Md_delta_inter_d / md_delta_inter_m[𝒞] (S V i U) in M using I :=
  ⟪∃ W, Formula.satisfies_orderedPairMem_iff(i,W,S) ∧
    ∀ x, x ∈ U ↔ x ∈ V ∧ x ∈ W⟫

/-- 对一块有限集取统一命中型。所有颜色是该有限块的实际子集。 -/
private theorem md_delta_color_l (Z : M.Models ZFC) {ω S J V : M.Domain}
    (hω : M.IsOmega ω) (s : Md_finite_seq_d I ω S) (j : Md_cof_d ω J) (vf : Finite_d I ω V) :
    ∃ U L, M.MemberSubset U V ∧ Md_cof_d ω L ∧ M.MemberSubset L J ∧
      ∀ k, M.mem k L → Md_delta_inter_d I S V k U := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := ZF.exists_powerSet h V
  let φ : BinarySchema 2 := {code := closedₛ md_delta_inter_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => S,fun _ => S⟩ : Env M 1).push V
  have sat i U : φ.denote η i U ↔ Md_delta_inter_d I S V i U := readₛ md_delta_inter_sat_l I ..
  obtain ⟨F,f,ff⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := J) (target := P) (by
    intro i ij
    obtain ⟨W,iw⟩ := (s.domain i).mp (j.1 i ij)
    exact (KP.intersection_exists_d K V W).imp fun U u => (sat i U).mpr ⟨W,iw,u⟩) (by
    intro i _ U A iu ia
    obtain ⟨W,iw,w⟩ := (sat i U).mp iu
    obtain ⟨T,it,t⟩ := (sat i A).mp ia
    obtain rfl := s.graph.2 i W T iw it
    exact h.1.eq_of_same_members U A fun x => (w x).trans (t x).symm) (by
    intro i U _ iu
    obtain ⟨W,iw,w⟩ := (sat i U).mp iu
    exact (p U).mpr fun x xu => ((w x).mp xu).1)
  obtain ⟨U,L,up,l,lj,read⟩ := md_finite_fiber_l I Z hω j (ZF.finite_power_l h I hω vf p) f
  exact ⟨U,L,(p U).mp up,l,lj,fun k kl => (sat k U).mp ((ff k U).mp (read k kl)).2⟩

set_predicate Md_delta_data_d / md_delta_data_m[𝒞] (p i J U) in M using I :=
  ⟪∃ q, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,J,U)⟫

theorem md_delta_data_eq_l {p i J U k L W : M.Domain}
    (a : Md_delta_data_d I p i J U) (b : Md_delta_data_d I p k L W) : i = k ∧ J = L ∧ U = W := by
  obtain ⟨q,ip,ju⟩ := a
  obtain ⟨r,kp,lw⟩ := b
  obtain ⟨e,rfl⟩ := I.injective ip kp
  exact ⟨e,I.injective ju lw⟩

set_predicate Md_delta_row_d / md_delta_row_m[𝒞] (ω S p) in M using I :=
  ⟪∃ i ∈ ω, ∃ J U V, Md_delta_data_d(p,i,J,U) ∧
    Formula.satisfies_orderedPairMem_iff(i,V,S) ∧ Md_cof_d(ω,J) ∧ U ⊆ V ∧
    ∀ k ∈ J, i ∈ k ∧ Md_delta_inter_d(S,V,k,U)⟫

set_predicate Md_delta_next_d / md_delta_next_m[𝒞] (p q) in M using I :=
  ⟪∃ i J U k L W, Md_delta_data_d(p,i,J,U) ∧ Md_delta_data_d(q,k,L,W) ∧ k ∈ J ∧ L ⊆ J⟫

private set_predicate Md_delta_step_d / md_delta_step_m[𝒞] (n p q) in M using I :=
  ⟪Md_delta_next_d(p,q) ∧ ∃ i J U, Md_delta_data_d(q,i,J,U) ∧ n ∈ i⟫

structure Md_delta_seq_d (ω S F : M.Domain) : Prop where
  graph : M.IsSetFunction I F
  domain : M.IsDomainOf I ω F
  row : ∀ n p, M.PairMember I n p F → Md_delta_row_d I ω S p
  order : ∀ n m p q, M.mem n m → M.PairMember I n p F → M.PairMember I m q F → Md_delta_next_d I p q
  advance : ∀ n m p q, M.SuccessorOf m n → M.PairMember I n p F → M.PairMember I m q F →
    Md_delta_step_d I n p q

/-- 每次选下一原指标，将其有限集在后续指标上的命中型固定下来。 -/
theorem md_delta_seq_l (Z : M.Models ZFC) {ω S : M.Domain}
    (hω : M.IsOmega ω) (s : Md_finite_seq_d I ω S) : ∃ F, Md_delta_seq_d I ω S F := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨P,p⟩ := ZF.exists_powerSet h ω
  obtain ⟨T,t⟩ := ZF.exists_cartesianProduct h I P P
  obtain ⟨A,a⟩ := ZF.exists_cartesianProduct h I ω T
  let φ : UnarySchema 2 := {code := closedₛ md_delta_row_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push S
  have sat x : φ.denote η x ↔ Md_delta_row_d I ω S x := readₛ md_delta_row_sat_l I ..
  obtain ⟨X,x⟩ := ZF.separation_exists_d h φ η A
  have make J b (j : Md_cof_d ω J) (bw : M.mem b ω) :
      ∃ q i L U, M.mem q X ∧ Md_delta_data_d I q i L U ∧ M.mem i J ∧ M.mem b i ∧ M.MemberSubset L J := by
    obtain ⟨i,ij,bi⟩ := j.2 b bw
    have iw := j.1 i ij
    obtain ⟨V,iv⟩ := (s.domain i).mp iw
    let ψ : UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest}
    obtain ⟨R,r⟩ := ZF.separation_exists_d h ψ ⟨fun _ => i,fun _ => i⟩ J
    have rj : Md_cof_d ω R := ⟨fun k kr => j.1 k ((r k).mp kr).1,fun k kw => by
      obtain ⟨m,mw,_,_,past⟩ := md_omega_max_l K hω kw iw
      obtain ⟨n,nj,mn⟩ := j.2 m mw
      obtain ⟨kn,in'⟩ := past n (j.1 n nj) mn
      exact ⟨n,(r n).mpr ⟨nj,in'⟩,kn⟩⟩
    obtain ⟨U,L,uv,l,lr,meet⟩ := md_delta_color_l I Z hω s rj (s.finite i V iv).2
    obtain ⟨v,lu⟩ := I.total L U
    obtain ⟨q,iq⟩ := I.total i v
    have qA := (a q).mpr ⟨i,iw,v,(t v).mpr ⟨L,(p L).mpr l.1,U,(p U).mpr
      (fun y yu => (s.finite i V iv).1 y (uv y yu)),lu⟩,iq⟩
    have data : Md_delta_data_d I q i L U := ⟨v,iq,lu⟩
    exact ⟨q,i,L,U,(x q).mpr ⟨qA,(sat q).mpr ⟨i,iw,L,U,V,data,iv,l,uv,
      fun k kl => ⟨((r k).mp (lr k kl)).2,meet k kl⟩⟩⟩,data,ij,bi,fun k kl => ((r k).mp (lr k kl)).1⟩
  obtain ⟨e,_,ew⟩ := hω.1.1
  have ww : Md_cof_d ω ω := ⟨fun _ => id,fun n nw => (hω.1.2 n nw).imp fun _ r => ⟨r.2,r.1.predecessor_mem⟩⟩
  obtain ⟨q,_,_,_,qx,_⟩ := make ω e ww ew
  let χ : UnarySchema (0+2) := {code := closedₛ md_delta_step_m 𝒞 (.bound 2) (.bound 1) .newest}
  let ξ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have step n p q : χ.denote ((ξ.push n).push p) q ↔ Md_delta_step_d I n p q := readₛ md_delta_step_sat_l I ..
  obtain ⟨F,f,_,next⟩ := ZFC.indexed_choice_l I Z χ ξ hω qx (by
    intro n p nw px
    obtain ⟨i,iw,J,U,V,c,iv,j,uv,m⟩ := (sat p).mp ((x p).mp px).2
    obtain ⟨q,k,L,W,qx,d,kj,nk,lj⟩ := make J n j nw
    exact ⟨q,qx,(step n p q).mpr ⟨⟨i,J,U,k,L,W,c,d,kj,lj⟩,k,L,W,d,nk⟩⟩)
  let θ : BinarySchema 0 := {code := closedₛ md_delta_next_m 𝒞 (.bound 1) .newest}
  have rel p q : θ.denote ξ p q ↔ Md_delta_next_d I p q := readₛ md_delta_next_sat_l I ..
  have advance n m p q (nm : M.SuccessorOf m n) (np : M.PairMember I n p F) (mq : M.PairMember I m q F) :=
    (step n p q).mp (next n m p q nm np mq)
  refine ⟨F,f.1,f.2.1,fun n p np => (sat p).mp ((x p).mp (f.output_mem_of_pairMember np)).2,?_,advance⟩
  have chain := ZF.rel_chain_l I h θ ξ hω f (by
    intro p q r _ _ _ pq qr
    obtain ⟨i,J,U,k,L,W,dp,dq,kj,lj⟩ := (rel p q).mp pq
    obtain ⟨k',L',W',m,N,B,dq',dr,ml,nl⟩ := (rel q r).mp qr
    obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I dq dq'
    exact (rel p r).mpr ⟨i,J,U,m,N,B,dp,dr,lj m ml,fun y yn => lj y (nl y yn)⟩)
    (fun n m p q nm np mq => (rel p q).mpr (advance n m p q nm np mq).1)
  exact fun n m p q nm np mq => (rel p q).mp (chain n m p q nm np mq)

set_predicate Md_delta_at_d / md_delta_at_m[𝒞] (S F n i U V D) in M using I :=
  ⟪∃ p J, Formula.satisfies_orderedPairMem_iff(n,p,F) ∧ Md_delta_data_d(p,i,J,U) ∧
    Formula.satisfies_orderedPairMem_iff(i,V,S) ∧ ∀ x, x ∈ D ↔ x ∈ V ∧ x ∉ U⟫

theorem md_delta_at_l (K : M.Models KP) {ω S F n : M.Domain} (f : Md_delta_seq_d I ω S F) (nw : M.mem n ω) :
    ∃ i U V D, Md_delta_at_d I S F n i U V D := by
  obtain ⟨p,np⟩ := (f.domain n).mp nw
  obtain ⟨i,iw,J,U,V,d,iv,_⟩ := f.row n p np
  obtain ⟨D,dv⟩ := KP.difference_exists_d K U V
  exact ⟨i,U,V,D,p,J,np,d,iv,dv⟩

/-- 同一行的诱导部分和余块两个集合均唯一。 -/
theorem md_delta_at_eq_l (h : Extensional M) {ω S F n i U V D k W T E : M.Domain}
    (s : Md_finite_seq_d I ω S) (f : Md_delta_seq_d I ω S F)
    (a : Md_delta_at_d I S F n i U V D) (b : Md_delta_at_d I S F n k W T E) :
    i = k ∧ U = W ∧ V = T ∧ D = E := by
  obtain ⟨p,J,np,d,iv,cut⟩ := a
  obtain ⟨q,L,nq,e,kt,out⟩ := b
  obtain rfl := f.graph.2 n p q np nq
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d e
  obtain rfl := s.graph.2 i V T iv kt
  exact ⟨rfl,rfl,rfl,h.eq_of_same_members D E fun x => (cut x).trans (out x).symm⟩

theorem md_delta_union_l {ω S F n i U V D : M.Domain}
    (s : Md_finite_seq_d I ω S) (f : Md_delta_seq_d I ω S F) (a : Md_delta_at_d I S F n i U V D) :
    M.IsUnionOfTwo V U D ∧ M.mem i ω := by
  classical
  obtain ⟨p,J,np,d,iv,cut⟩ := a
  obtain ⟨k,kw,L,W,T,e,kt,_,sub,_⟩ := f.row n p np
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d e
  obtain rfl := s.graph.2 i V T iv kt
  exact ⟨fun x => ⟨fun xv => (Classical.em (M.mem x U)).elim Or.inl (fun xu => .inr ((cut x).mpr ⟨xv,xu⟩)),
    fun xu => xu.elim (sub x) (fun xd => ((cut x).mp xd).1)⟩,kw⟩

theorem md_delta_order_l {ω S F n m i U V D k W T E : M.Domain}
    (s : Md_finite_seq_d I ω S) (f : Md_delta_seq_d I ω S F) (nm : M.mem n m)
    (a : Md_delta_at_d I S F n i U V D) (b : Md_delta_at_d I S F m k W T E) :
    M.MemberSubset U W ∧ M.IsDisjoint D E := by
  obtain ⟨p,J,np,d,iv,cut⟩ := a
  obtain ⟨q,L,mq,e,kt,out⟩ := b
  obtain ⟨i',J',U',k',L',W',p',q',kj,lj⟩ := f.order n m p q nm np mq
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d p'
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I e q'
  obtain ⟨i',iw,J',U',V',p',iv',_,sub,r⟩ := f.row n p np
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d p'
  obtain rfl := s.graph.2 i V V' iv iv'
  obtain ⟨B,kb,inter⟩ := (r k kj).2
  obtain rfl := s.graph.2 k T B kt kb
  obtain ⟨l,lw,R,P,S₁,q₁,ls,rc,_,tail⟩ := f.row m q mq
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I e q₁
  obtain rfl := s.graph.2 k T S₁ kt ls
  obtain ⟨j,jl,_⟩ := rc.2 k lw
  obtain ⟨C,jc,left⟩ := (r j (lj j jl)).2
  obtain ⟨H,jh,right⟩ := (tail j jl).2
  obtain rfl := s.graph.2 j C H jc jh
  refine ⟨fun x xu => ?_,fun x hx => ?_⟩
  · exact (right x).mpr ⟨((inter x).mp xu).2,((left x).mp xu).2⟩
  · exact ((cut x).mp hx.1).2 ((inter x).mpr ⟨((cut x).mp hx.1).1,((out x).mp hx.2).1⟩)

theorem md_delta_late_l (h : M.Models ZF) {ω S F b n i U V D : M.Domain}
    (hω : M.IsOmega ω) (f : Md_delta_seq_d I ω S F) (bn : M.mem b n)
    (a : Md_delta_at_d I S F n i U V D) : M.mem b i := by
  obtain ⟨q,J,nq,d,_,_⟩ := a
  have nw := (f.domain n).mpr ⟨q,nq⟩
  obtain ⟨m,mw,mn⟩ := hω.exists_predecessor_of_mem_of_nonempty h nw ⟨b,bn⟩
  obtain ⟨p,mp⟩ := (f.domain m).mp mw
  obtain ⟨_,k,L,W,e,mk⟩ := f.advance m n p q mn mp nq
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d e
  obtain ⟨k,kw,L,W,T,e,_⟩ := f.row n q nq
  obtain ⟨rfl,rfl,rfl⟩ := md_delta_data_eq_l I d e
  exact ((mn b).mp bn).elim ((hω.isOrdinal (ZF.modelsKP h)).mem kw |>.transitive m mk b)
    (fun same => (h.1.eq_of_same_members b m same).symm ▸ mk)

end PseudocompactMAD
