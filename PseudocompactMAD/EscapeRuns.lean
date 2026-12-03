import PseudocompactMAD.EscapeFork

/-! # 由实际状态列得到连续统多条极限标签 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_state_le_d / md_state_le_m (a b) in M :=
  ⟪∃ X p Y q, KPair_d(a, X, p) ∧ KPair_d(b, Y, q) ∧ Y ⊆ X ∧ p ⊆ q⟫

private theorem md_state_trans_l (K : M.Models KP) {a b c : M.Domain}
    (x : Md_state_le_d (M := M) a b) (y : Md_state_le_d (M := M) b c) : Md_state_le_d (M := M) a c := by
  obtain ⟨X,p,Y,q,ap,bq,yx,pq⟩ := x
  obtain ⟨Y',q',W,r,bq',cr,wy,qr⟩ := y
  obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective bq bq'
  exact ⟨X,p,W,r,ap,cr,fun x xw => yx x (wy x xw),fun x xp => qr x (pq x xp)⟩

theorem md_search_step_le_l (K : M.Models KP) {D F f z o i a b : M.Domain}
    (fork : ∀ s t, M.PairMember I s t F → Md_search_fork_d I D z o s t)
    (run : Md_search_move_d I F f z o i a b) : Md_state_le_d (M := M) a b := by
  obtain ⟨t,l,r,v,at₀,tl,iv,bit⟩ := run
  obtain ⟨u,w,X,p,Y,W,q,s,_,tw,_,_,ap,uq,ws,yx,wx,pq,ps,_,_⟩ := fork a t at₀
  obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective tl tw
  exact bit.elim (fun b => b.2.symm ▸ ⟨X,p,Y,q,ap,uq,yx,pq⟩)
    (fun b => b.2.symm ▸ ⟨X,p,W,s,ap,ws,wx,ps⟩)

private set_predicate Md_run_le_d / md_run_le_m[𝒞] (G j) in M using I :=
  ⟪∀ i ∈ j, ∀ a b, Formula.satisfies_orderedPairMem_iff(i, a, G) →
    Formula.satisfies_orderedPairMem_iff(j, b, G) → Md_state_le_d(a, b)⟫

theorem md_search_nested_l (h : M.Models ZF) {ω D a F f z o G : M.Domain}
    (hω : M.IsOmega ω) (fork : ∀ s t, M.PairMember I s t F → Md_search_fork_d I D z o s t)
    (run : Md_search_run_d I ω D a F f z o G) :
    ∀ j, M.mem j ω → Md_run_le_d I G j := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_run_le_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have sat i : φ.denote η i ↔ Md_run_le_d I G i := readₛ md_run_le_sat_l I h.1 ..
  apply hω.induction (Md_run_le_d I G)
  · obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨T,fun i => (t i).trans (and_congr_right fun _ => sat i)⟩
  · exact fun z ez i iz => (ez i iz).elim
  · intro n nw ih j nj i ij u v iu jv
    obtain ⟨s,_,ns⟩ := run.1.2.2 n nw
    have sv := md_search_step_le_l I K fork (run.2.2 n j s v nj ns jv)
    rcases (nj i).mp ij with lt | eq
    · exact md_state_trans_l K (ih i lt u s iu ns) sv
    · have eq' := run.1.1.2 n u s (h.1.eq_of_same_members i n eq ▸ iu) ns
      exact eq'.symm ▸ sv

private set_predicate Md_run_agree_d / md_run_agree_m[𝒞] (f g G H i) in M using I :=
  ⟪Md_agree_d(f, g, i) → ∀ p q, Formula.satisfies_orderedPairMem_iff(i, p, G) →
    Formula.satisfies_orderedPairMem_iff(i, q, H) → Formula.satisfies_extensionalEq_iff_eq(p, q)⟫

private theorem md_search_agree_l (h : M.Models ZF) {ω D a F f g z o G H : M.Domain}
    (hω : M.IsOmega ω) (ne : z ≠ o) (ff : M.IsSetFunction I F)
    (r : Md_search_run_d I ω D a F f z o G) (s : Md_search_run_d I ω D a F g z o H) :
    ∀ j, M.mem j ω → Md_run_agree_d I f g G H j := by
  let K := kp_pair_l (ZF.modelsKP h)
  let φ : UnarySchema 4 := {
    code := closedₛ md_run_agree_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push g |>.push G |>.push H
  have sat i : φ.denote η i ↔ Md_run_agree_d I f g G H i := readₛ md_run_agree_sat_l I h.1 ..
  apply hω.induction (Md_run_agree_d I f g G H)
  · obtain ⟨T,t⟩ := ZF.separation_exists_d h φ η ω
    exact ⟨T,fun i => (t i).trans (and_congr_right fun _ => sat i)⟩
  · intro e ze _ p q ep eq
    exact (r.1.1.2 e p a ep (r.2.1 e ze)).trans (s.1.1.2 e q a eq (s.2.1 e ze)).symm
  · intro i iw ih j ij ag p q jp jq
    obtain ⟨u,_,iu⟩ := r.1.2.2 i iw
    obtain ⟨v,_,iv⟩ := s.1.2.2 i iw
    have e := ih (fun k ki => ag k ((ij k).mpr (.inl ki))) u v iu iv
    subst v
    obtain ⟨t,l,r,v,ut,tl,iv₁,one⟩ := r.2.2 i j u p ij iu jp
    obtain ⟨t',l',r',w,ut',tl',iw₁,two⟩ := s.2.2 i j u q ij iv jq
    have e := ff.2 u t t' ut ut'
    subst t'
    obtain ⟨rfl,rfl⟩ := K.injective tl tl'
    have e := ag i ij.predecessor_mem v w iv₁ iw₁
    subst w
    rcases one with ⟨vz,pl⟩ | ⟨vo,pr⟩ <;> rcases two with ⟨vz',ql⟩ | ⟨vo',qr⟩
    · exact pl.trans ql.symm
    · exact (ne (vz.symm.trans vo')).elim
    · exact (ne (vz'.symm.trans vo)).elim
    · exact pr.trans qr.symm

set_predicate Md_union_label_d / md_union_label_m[𝒞] (ω κ B G δ ν) in M using I :=
  ⟪δ ∈ κ ∧ Formula.satisfies_isFunctionFromTo_iff(ν, δ, B) ∧
    (∀ i a X p, Formula.satisfies_orderedPairMem_iff(i, a, G) → KPair_d(a, X, p) → p ⊆ ν) ∧
    ∀ j ∈ δ, ∃ i ∈ ω, ∃ a X p b, Formula.satisfies_orderedPairMem_iff(i, a, G) ∧
      KPair_d(a, X, p) ∧ Formula.satisfies_orderedPairMem_iff(j, b, p)⟫

private set_predicate Md_search_length_d / md_search_length_m[𝒞] (G i α) in M using I :=
  ⟪∃ a X p, Formula.satisfies_orderedPairMem_iff(i, a, G) ∧ KPair_d(a, X, p) ∧
    Formula.satisfies_isDomain_iff(α, p)⟫

private set_predicate Md_search_label_d / md_search_label_m[𝒞] (G i p) in M using I :=
  ⟪∃ a X, Formula.satisfies_orderedPairMem_iff(i, a, G) ∧ KPair_d(a, X, p)⟫

theorem md_search_union_l (h : M.Models ZF) {ω κ χ C E S B z o D a F f G : M.Domain}
    (hω : M.IsOmega ω) (ok : M.IsOrdinal κ) (cf : M.IsCofinality I χ κ) (wc : M.mem ω χ)
    (state : ∀ a, M.mem a D → Md_search_state_d I ω κ C E S z B a)
    (fork : ∀ s t, M.PairMember I s t F → Md_search_fork_d I D z o s t)
    (run : Md_search_run_d I ω D a F f z o G) :
    ∃ δ ν, Md_union_label_d I ω κ B G δ ν := by
  let K := ZF.modelsKP h
  let J := kp_pair_l K
  let o := hω.isOrdinal K
  let η : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  let φ : BinarySchema 1 := {code := closedₛ md_search_length_m 𝒞 (.bound 2) (.bound 1) .newest}
  have sat i α : φ.denote η i α ↔ Md_search_length_d I G i α := readₛ md_search_length_sat_l I h.1 ..
  have desc {i v X p} (iv : M.PairMember I i v G) (cp : KPair_d M v X p) :
      ∃ α, M.mem α κ ∧ M.IsSetFunctionFromTo I p α B := by
    obtain ⟨X',p',α,cp',ak,_,q⟩ := state v (run.1.output_mem_of_pairMember iv)
    obtain ⟨rfl,rfl⟩ := J.injective cp cp'
    exact ⟨α,ak,q.1⟩
  obtain ⟨N,n,nr⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := ω) (target := κ)
    (fun i iw => by
      obtain ⟨a,ad,ia⟩ := run.1.2.2 i iw
      obtain ⟨X,p,k,s,kk,po,pf⟩ := state a ad
      exact ⟨k,(sat i k).mpr ⟨a,X,p,ia,s,pf.1.2.1⟩⟩)
    (fun i _ k l h₁ h₂ => by
      obtain ⟨a,X,p,ia,cp,dp⟩ := (sat i k).mp h₁
      obtain ⟨b,Y,q,ib,cq,dq⟩ := (sat i l).mp h₂
      have e := run.1.1.2 i a b ia ib
      subst b
      obtain ⟨rfl,rfl⟩ := J.injective cp cq
      exact h.1.eq_of_same_members k l fun i => (dp i).trans (dq i).symm)
    (fun i k iw hk => by
      obtain ⟨a,X,p,ia,cp,dp⟩ := (sat i k).mp hk
      obtain ⟨l,lk,pf⟩ := desc ia cp
      exact (h.1.eq_of_same_members k l fun i => (dp i).trans (pf.2.1 i).symm).symm ▸ lk)
  have indexed {i a X p k} (ia : M.PairMember I i a G) (cp : KPair_d M a X p)
      (pf : M.IsSetFunctionFromTo I p k B) : M.PairMember I i k N :=
    (nr i k).mpr ⟨run.1.input_mem_of_pairMember ia,(sat i k).mpr ⟨a,X,p,ia,cp,pf.2.1⟩⟩
  obtain ⟨A,ar⟩ := ZF.exists_range_of_setFunction h I n.1 n.2.1
  obtain ⟨m,mk,bound⟩ := (cf.range_bounded_of_domain_mem h I wc n ar).exists_bound
  obtain ⟨δ,d⟩ := KP.exists_union K A
  have dk : M.MemberSubset δ κ := fun x xd => by
    obtain ⟨k,ka,xk⟩ := (d x).mp xd
    obtain ⟨i,ik⟩ := (ar k).mp ka
    exact ok.transitive k (n.output_mem_of_pairMember ik) x xk
  have od := Structure.IsOrdinal.of_transitive_subset ok dk (fun y yd x xy => by
    obtain ⟨k,ka,yk⟩ := (d y).mp yd
    obtain ⟨i,ik⟩ := (ar k).mp ka
    exact (d x).mpr ⟨k,ka,(ok.mem (n.output_mem_of_pairMember ik)).transitive y yk x xy⟩)
  have dκ := ordinal_down_l K od ok (b := m) (fun x xd => by
    obtain ⟨k,ka,xk⟩ := (d x).mp xd
    exact (bound k ka).elim (fun e => e ▸ xk) (fun lt => (ok.mem mk).transitive k lt x xk)) mk
  let ψ : BinarySchema 1 := {code := closedₛ md_search_label_m 𝒞 (.bound 2) (.bound 1) .newest}
  have read i p : ψ.denote η i p ↔ Md_search_label_d I G i p := readₛ md_search_label_sat_l I h.1 ..
  obtain ⟨U,u⟩ := ZF.exists_functionalImageOn h ψ η ω
    (fun i iw => by
      obtain ⟨a,ad,ia⟩ := run.1.2.2 i iw
      obtain ⟨X,p,_,cp,_⟩ := state a ad
      exact ⟨p,(read i p).mpr ⟨a,X,ia,cp⟩⟩)
    (fun i _ p q a b => by
      obtain ⟨u,X,iu,up⟩ := (read i p).mp a
      obtain ⟨v,Y,iv,vq⟩ := (read i q).mp b
      have eq := run.1.1.2 i u v iu iv
      subst v
      exact (J.injective up vq).2)
  have readU p : M.mem p U ↔ ∃ i, M.mem i ω ∧ Md_search_label_d I G i p :=
    (u p).trans (exists_congr fun i => and_congr_right fun _ => read i p)
  have data {p} (pu : M.mem p U) : ∃ k, M.MemberSubset k δ ∧ M.IsSetFunctionFromTo I p k B := by
    obtain ⟨i,_,a,X,ia,cp⟩ := (readU p).mp pu
    obtain ⟨k,kk,pf⟩ := desc ia cp
    exact ⟨k,fun x xk => (d x).mpr ⟨k,(ar k).mpr ⟨i,indexed ia cp pf⟩,xk⟩,pf⟩
  have reach {j} (jd : M.mem j δ) : ∃ i p, M.mem i ω ∧ M.mem p U ∧
      Md_search_label_d I G i p ∧ ∃ b, M.PairMember I j b p := by
    obtain ⟨k,ka,jk⟩ := (d j).mp jd
    obtain ⟨i,ik⟩ := (ar k).mp ka
    have iw := n.input_mem_of_pairMember ik
    obtain ⟨a,X,p,ia,cp,dp⟩ := (sat i k).mp ((nr i k).mp ik).2
    exact ⟨i,p,iw,(readU p).mpr ⟨i,iw,a,X,ia,cp⟩,⟨a,X,ia,cp⟩,(dp j).mp jk⟩
  have chain : ∀ p q, M.mem p U → M.mem q U → M.MemberSubset p q ∨ M.MemberSubset q p := by
    intro p q pu qu
    obtain ⟨i,iw,a,X,ia,cp⟩ := (readU p).mp pu
    obtain ⟨j,jw,b,Y,jb,cq⟩ := (readU q).mp qu
    have read {i j a b X Y p q} (jw : M.mem j ω) (ij : M.mem i j)
        (ia : M.PairMember I i a G) (jb : M.PairMember I j b G)
        (cp : KPair_d M a X p) (cq : KPair_d M b Y q) : M.MemberSubset p q := by
      obtain ⟨X',p',Y',q',cp',cq',_,pq⟩ := md_search_nested_l I h hω fork run j jw i ij a b ia jb
      obtain ⟨rfl,rfl⟩ := J.injective cp cp'
      obtain ⟨rfl,rfl⟩ := J.injective cq cq'
      exact pq
    rcases o.wellOrder.linear.compare i iw j jw with eq | lt | gt
    · have e := h.1.eq_of_same_members i j eq
      subst j
      have e := run.1.1.2 i a b ia jb
      subst b
      exact .inl ((J.injective cp cq).2 ▸ fun _ => id)
    · exact .inl (read jw lt ia jb cp cq)
    · exact .inr (read iw gt jb ia cq cp)
  obtain ⟨ν,nf,pairs,sub⟩ := md_union_prefix_l I K (δ := δ) (B := B) (fun p pu => data pu) chain (by
    intro j jd
    obtain ⟨i,p,iw,pu,_,b,jb⟩ := reach jd
    exact ⟨p,pu,b,jb⟩)
  refine ⟨δ,ν,dκ,nf,fun i a X p ia cp => sub p ((readU p).mpr
    ⟨i,run.1.input_mem_of_pairMember ia,a,X,ia,cp⟩),?_⟩
  intro j jd
  obtain ⟨i,p,iw,_,⟨a,X,ia,cp⟩,b,jb⟩ := reach jd
  exact ⟨i,iw,a,X,p,b,ia,cp,jb⟩

/-- 任意两条不同的内部二进制分支不能汇合为同一个极限标签。 -/
theorem md_search_distinct_l (h : M.Models ZF) {ω κ B D a F f g z o G H δ ε ν : M.Domain}
    (hω : M.IsOmega ω) (ne : z ≠ o) (ff : M.IsSetFunction I F)
    (fork : ∀ a t, M.PairMember I a t F → Md_search_fork_d I D z o a t)
    (x : M.IsSetFunctionFromTo I f ω B) (y : M.IsSetFunctionFromTo I g ω B)
    (r : Md_search_run_d I ω D a F f z o G) (s : Md_search_run_d I ω D a F g z o H)
    (gr : Md_union_label_d I ω κ B G δ ν) (hs : Md_union_label_d I ω κ B H ε ν) : f = g := by
  apply Classical.byContradiction
  intro neq
  let J := kp_pair_l (ZF.modelsKP h)
  obtain ⟨i,iw,agree,v,w,iv,iw',vw⟩ := md_first_diff_ord_l I h (hω.isOrdinal (ZF.modelsKP h)) x y neq
  obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
  obtain ⟨a,_,ia⟩ := r.1.2.2 i iw
  obtain ⟨b,_,ib⟩ := s.1.2.2 i iw
  have eq := md_search_agree_l I h hω ne ff r s i iw agree a b ia ib
  subst b
  obtain ⟨p,_,jp⟩ := r.1.2.2 j jw
  obtain ⟨q,_,jq⟩ := s.1.2.2 j jw
  obtain ⟨t,l,r',v',at₀,tl,iv',lp⟩ := r.2.2 i j a p ij ia jp
  obtain ⟨u,l',r'',w',au,t'l,iw'',lq⟩ := s.2.2 i j a q ij ib jq
  have eq := ff.2 a t u at₀ au
  subst u
  obtain ⟨rfl,rfl⟩ := J.injective tl t'l
  have diff : v' ≠ w' := fun e => vw ((x.1.2 i v v' iv iv').trans (e.trans (y.1.2 i w' w iw'' iw')))
  obtain ⟨l₀,r₀,X,P,Y,W,L,R,k,t₀,_,_,_,lp₀,rp₀,_,_,_,_,lz,ro⟩ := fork a t at₀
  obtain ⟨rfl,rfl⟩ := J.injective tl t₀
  rcases lp with ⟨vz,pl⟩ | ⟨vo,pr⟩ <;> rcases lq with ⟨wz,ql⟩ | ⟨wo,qr⟩
  · exact diff (vz.trans wz.symm)
  · exact ne (gr.2.1.1.2 k z o
      (md_pair_mono_l I (gr.2.2.1 j p Y L jp (pl.symm ▸ lp₀)) lz)
      (md_pair_mono_l I (hs.2.2.1 j q W R jq (qr.symm ▸ rp₀)) ro))
  · exact ne (gr.2.1.1.2 k z o
      (md_pair_mono_l I (hs.2.2.1 j q Y L jq (ql.symm ▸ lp₀)) lz)
      (md_pair_mono_l I (gr.2.2.1 j p W R jp (pr.symm ▸ rp₀)) ro))
  · exact diff (vo.trans wo.symm)

end PseudocompactMAD
