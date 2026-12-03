import PseudocompactMAD.WholeSplitting
import PseudocompactMAD.OrderedBlocks

/-! # 通过有限打包同时分裂可数列 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

-- a 为空时每个需求提取一个点；a 为原块序列时提取同块的 s 个点。
private set_predicate Md_pack_piece_d / md_pack_piece_m[𝒞] (ω a s Y A) in M using I :=
  ⟪A ⊆ Y ∧ (∃ x ∈ A, x ∈ ω) ∧ ((∀ x, x ∉ a) ∨
    ∃ n ∈ ω, Md_in_block_d(a,n,A) ∧ Formula.satisfies_cardinalLessOrEqual_iff(s,A))⟫

private set_predicate Md_pack_part_d / md_pack_part_m[𝒞] (ω a s F b H P) in M using I :=
  ⟪P ⊆ ω ∧ Finite_d(ω,P) ∧ (∀ x ∈ P, b ∈ x) ∧
    ∀ i ∈ H, ∀ Y, Formula.satisfies_orderedPairMem_iff(i,Y,F) →
      ∃ A, A ⊆ P ∧ Md_pack_piece_d(ω,a,s,Y,A)⟫

private set_predicate Md_pack_ind_d / md_pack_ind_m[𝒞] (ω a s F b H) in M using I :=
  ⟪H ⊆ ω → ∃ P, Md_pack_part_d(ω,a,s,F,b,H,P)⟫

private set_predicate Md_pack_row_d / md_pack_row_m[𝒞] (ω a F m P) in M using I :=
  ⟪(∃ x, x ∈ P) ∧ ∃ s, Formula.satisfies_isSuccessor_iff(s,m) ∧ Md_pack_part_d(ω,a,s,F,m,s,P)⟫

/-- 每一行纳入从零到行号的所有需求，每次选取均避开此前打包的点。 -/
private theorem md_pack_rows_l (Z : M.Models ZFC) {ω a F : M.Domain} (hω : M.IsOmega ω)
    (func : M.IsSetFunction I F) (dom : M.IsDomainOf I ω F)
    (pick : ∀ s b i Y, M.mem s ω → (∃ x, M.mem x s) → M.mem b ω → M.PairMember I i Y F →
      ∃ A, M.MemberSubset A ω ∧ Finite_d I ω A ∧ (∀ x, M.mem x A → M.mem b x) ∧ Md_pack_piece_d I ω a s Y A) :
    ∃ D, Md_blocks_d I ω D ∧ ∀ m P, M.PairMember I m P D → Md_pack_row_d I ω a F m P := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨e,empty,ew⟩ := hω.1.1
  have row (m : M.Domain) (mw : M.mem m ω) (b : M.Domain) (bw : M.mem b ω) :
      ∃ P, Md_pack_row_d I ω a F m P ∧ ∀ x, M.mem x P → M.mem b x := by
    obtain ⟨s,ms,sw⟩ := hω.1.2 m mw
    obtain ⟨c,cw,_,_,max⟩ := md_omega_max_l K hω mw bw
    let φ : UnarySchema 5 := {
      code := closedₛ md_pack_ind_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push a |>.push s |>.push F |>.push c
    have sat H : φ.denote η H ↔ Md_pack_ind_d I ω a s F c H := readₛ md_pack_ind_sat_l I h.1 ..
    have make : Md_pack_ind_d I ω a s F c s := (sat s).mp (ZF.finite_ind_l I h hω φ η (by
      intro E ee
      exact (sat E).mpr (fun _ => ⟨e,fun x xe => (empty x xe).elim,ZF.finite_empty_l I h hω empty,
        fun x xe => (empty x xe).elim,fun i ie => (ee i ie).elim⟩)) (by
      intro H i J _ ih insert
      apply (sat J).mpr
      intro jw
      obtain ⟨P,pw,pf,old,part⟩ := (sat H).mp ih (fun x xh => jw x ((insert x).mpr (.inl xh)))
      obtain ⟨d,dw,pd⟩ := (md_bdd_finite_l I h hω pw).mpr pf
      obtain ⟨l,lw,dl,_,big⟩ := md_omega_max_l K hω dw cw
      obtain ⟨Y,iY⟩ := (dom i).mp (jw i ((insert i).mpr (.inr rfl)))
      obtain ⟨A,aw,af,tail,piece⟩ := pick s l i Y sw ⟨m,ms.predecessor_mem⟩ lw iY
      obtain ⟨U,u⟩ := KP.exists_unionOfTwo K P A
      have left : M.MemberSubset P U := fun x xp => (u x).mpr (.inl xp)
      have right : M.MemberSubset A U := fun x xa => (u x).mpr (.inr xa)
      refine ⟨U,fun x xu => ((u x).mp xu).elim (pw x) (aw x),ZF.finite_union_l I h hω pf af u,
        fun x xu => ((u x).mp xu).elim (old x) (fun xa => (big x (aw x xa) (tail x xa)).2),?_⟩
      intro j jj X jX
      rcases (insert j).mp jj with jH | rfl
      · exact (part j jH X jX).imp fun B ⟨bp,p⟩ => ⟨fun x xb => left x (bp x xb),p⟩
      · exact ⟨A,right,(func.2 _ Y X iY jX) ▸ piece⟩) s ⟨s,sw,(Structure.Equinumerous.refl h I s).imp fun _ f => f.1⟩)
    obtain ⟨P,pw,pf,cut,part⟩ := make (hω.transitive K s sw)
    obtain ⟨Y,mY⟩ := (dom m).mp mw
    obtain ⟨A,ap,_,⟨x,xa,_⟩,_⟩ := part m ms.predecessor_mem Y mY
    refine ⟨P,⟨⟨x,ap x xa⟩,s,ms,pw,pf,fun y yp => (max y (pw y yp) (cut y yp)).1,part⟩,
      fun y yp => (max y (pw y yp) (cut y yp)).2⟩
  let φ : BinarySchema 3 := {code := closedₛ md_pack_row_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push a).push F
  have sat i P : φ.denote η i P ↔ Md_pack_row_d I ω a F i P := readₛ md_pack_row_sat_l I h.1 ..
  obtain ⟨D,d,read⟩ := md_ordered_select_l I Z hω φ η (by
    intro i b iw bw
    obtain ⟨P,p,tail⟩ := row i iw b bw
    obtain ⟨ne,s,si,pw,pf,above,all⟩ := p
    exact ⟨P,(sat i P).mpr ⟨ne,s,si,pw,pf,above,all⟩,pw,pf,ne,tail⟩)
  exact ⟨D,d.blocks,fun i P ip => (sat i P).mp (read i P ip)⟩

private theorem md_pack_sides_l (Z : M.Models ZFC) {ω a F W : M.Domain} (hω : M.IsOmega ω)
    (w : Md_whole_split_d I ω W) (func : M.IsSetFunction I F) (dom : M.IsDomainOf I ω F)
    (pick : ∀ s b i Y, M.mem s ω → (∃ x, M.mem x s) → M.mem b ω → M.PairMember I i Y F →
      ∃ A, M.MemberSubset A ω ∧ Finite_d I ω A ∧ (∀ x, M.mem x A → M.mem b x) ∧ Md_pack_piece_d I ω a s Y A) :
    ∃ u, M.mem u W ∧ ∀ T : M.Domain → Prop, (T = (fun x => M.mem x u) ∨ T = (fun x => ¬ M.mem x u)) →
      ∀ i Y, M.PairMember I i Y F → ∀ b, M.mem b ω → ∃ A s, M.mem s ω ∧ M.mem b s ∧
        Md_pack_piece_d I ω a s Y A ∧ ∀ x, M.mem x A → M.mem b x ∧ T x := by
  let K := ZF.modelsKP (ZFC.models_zf_l Z)
  let o := hω.isOrdinal K
  obtain ⟨D,d,read⟩ := md_pack_rows_l I Z hω func dom pick
  obtain ⟨u,uw,pos,neg⟩ := w.2 D d
  refine ⟨u,uw,fun T sign i Y iY b bw => ?_⟩
  have often : Md_whole_often_d I ω D T := sign.elim (fun e => e.symm ▸ pos) (fun e => e.symm ▸ neg)
  obtain ⟨c,cw,_,_,bound⟩ := md_omega_max_l K hω ((dom i).mpr ⟨Y,iY⟩) bw
  obtain ⟨m,P,mw,cm,mp,side⟩ := often c cw
  obtain ⟨_,s,ms,pw,_,tail,all⟩ := read m P mp
  obtain ⟨t,mt,tw⟩ := hω.1.2 m mw
  have sw : M.mem s ω := (Structure.SuccessorOf.eq K.1 mt ms) ▸ tw
  obtain ⟨im,bm⟩ := bound m mw cm
  obtain ⟨A,ap,pa⟩ := all i ((ms i).mpr (.inl im)) Y iY
  exact ⟨A,s,sw,(ms b).mpr (.inl bm),pa,fun x xa => ⟨
    (o.mem (pw x (ap x xa))).transitive m (tail x (ap x xa)) b bm,side x (ap x xa)⟩⟩

/-- 一个 u 同时把整列共尾集分成共尾的两侧。 -/
theorem md_whole_sim_cof_l (Z : M.Models ZFC) {ω F W : M.Domain} (hω : M.IsOmega ω)
    (w : Md_whole_split_d I ω W) (f : M.IsSetFunction I F) (dom : M.IsDomainOf I ω F)
    (co : ∀ i Y, M.PairMember I i Y F → Md_cof_d ω Y) :
    ∃ u, M.mem u W ∧ ∀ i Y, M.PairMember I i Y F →
      ∃ L R, Md_slice_d Y u L R ∧ Md_cof_d ω L ∧ Md_cof_d ω R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨e,empty⟩ := KP.exists_empty K
  obtain ⟨u,uw,split⟩ := md_pack_sides_l I Z hω (a := e) w f dom (by
    intro s b i Y sw ne bw iY
    obtain ⟨x,xy,bx⟩ := (co i Y iY).2 b bw
    obtain ⟨A,a⟩ := KP.exists_singleton K x
    have aw : M.MemberSubset A ω := fun y ya => ((a y).mp ya).symm ▸ (co i Y iY).1 x xy
    refine ⟨A,aw,(md_bdd_finite_l I h hω aw).mp ?_,fun y ya => ((a y).mp ya).symm ▸ bx,
      fun y ya => ((a y).mp ya).symm ▸ xy,⟨x,(a x).mpr rfl,(co i Y iY).1 x xy⟩,.inl empty⟩
    obtain ⟨s,xs,sw⟩ := hω.1.2 x ((co i Y iY).1 x xy)
    exact ⟨s,sw,fun y ya => ((a y).mp ya).symm ▸ xs.predecessor_mem⟩)
  refine ⟨u,uw,fun i Y iY => ?_⟩
  obtain ⟨L,R,lr⟩ := md_slice_exists_l K Y u
  have side {T : M.Domain → Prop} {P : M.Domain}
      (s : T = (fun x => M.mem x u) ∨ T = (fun x => ¬ M.mem x u))
      (p : ∀ x, M.mem x P ↔ M.mem x Y ∧ T x) : Md_cof_d ω P :=
    ⟨fun x xp => (co i Y iY).1 x ((p x).mp xp).1,fun b bw => by
      obtain ⟨A,_,_,_,⟨ay,⟨x,xa,_⟩,_⟩,cut⟩ := split T s i Y iY b bw
      exact ⟨x,(p x).mpr ⟨ay x xa,(cut x xa).2⟩,(cut x xa).1⟩⟩
  exact ⟨L,R,lr,side (.inl rfl) lr.1,side (.inr rfl) lr.2⟩

/-- 胖打包在新原块中选点，两个侧面都保留任意大的块宽。 -/
theorem md_whole_sim_fat_l (Z : M.Models ZFC) {ω C F W : M.Domain} (hω : M.IsOmega ω)
    (w : Md_whole_split_d I ω W) (c : Md_blocks_d I ω C) (f : M.IsSetFunction I F)
    (dom : M.IsDomainOf I ω F) (fat : ∀ i Y, M.PairMember I i Y F → Md_fat_d I ω C Y) :
    ∃ u, M.mem u W ∧ ∀ i Y, M.PairMember I i Y F →
      ∃ L R, Md_slice_d Y u L R ∧ Md_fat_d I ω C L ∧ Md_fat_d I ω C R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  have ne : ¬ ∀ x, ¬ M.mem x C := by
    intro E
    obtain ⟨e,_,ew⟩ := hω.1.1
    obtain ⟨V,p,_,pC⟩ := (c.domain e).mp ew
    exact E p pC
  obtain ⟨u,uw,split⟩ := md_pack_sides_l I Z hω (a := C) w f dom (by
    intro s b i Y sw nz bw iY
    obtain ⟨t,bt,tw⟩ := hω.1.2 b bw
    obtain ⟨d,dw,avoid⟩ := md_block_hits_bound_l I Z hω c tw
    obtain ⟨G,g,gr⟩ := md_fat_grow_l I Z hω c (fat i Y iY)
    obtain ⟨e,ew,wide⟩ := gr s sw
    obtain ⟨l,lw,_,_,top⟩ := md_omega_max_l K hω dw ew
    obtain ⟨n,ng,ln⟩ := g.2 l lw
    have nw := g.1 n ng
    obtain ⟨dn,en⟩ := top n nw ln
    obtain ⟨A,eq,⟨V,nv,av⟩,ay⟩ := md_width_exact_l I h (wide n ng en)
    have v := c.block n V nv
    have le : M.CardinalLessOrEqual I s A := eq.imp fun _ f => f.1
    have nonempty : ∃ x, M.mem x A ∧ M.mem x ω := by
      obtain ⟨x,xs⟩ := nz
      obtain ⟨F,f⟩ := le
      exact (f.1.2.2 x xs).imp fun y a => ⟨a.1,v.1 y (av y a.1)⟩
    refine ⟨A,fun x xa => v.1 x (av x xa),ZF.finite_subset_l I h v.2.1 av,
      fun x xa => Classical.byContradiction fun bx => avoid n V nv (md_nat_asymm_l K hω nw dn) x
        (av x xa) (md_mem_succ_l K hω (v.1 x (av x xa)) bw bt bx),
      ay,nonempty,.inr ⟨n,nw,⟨V,nv,av⟩,le⟩⟩)
  refine ⟨u,uw,fun i Y iY => ?_⟩
  obtain ⟨L,R,lr⟩ := md_slice_exists_l K Y u
  have side {T : M.Domain → Prop} {P : M.Domain}
      (s : T = (fun x => M.mem x u) ∨ T = (fun x => ¬ M.mem x u))
      (p : ∀ x, M.mem x P ↔ M.mem x Y ∧ T x) : Md_fat_d I ω C P := by
    refine ⟨md_support_sub_l I (fat i Y iY).1 (fun x xp => ((p x).mp xp).1),fun b bw => ?_⟩
    obtain ⟨A,s',sw,bs,⟨ay,_,piece⟩,tail⟩ := split T s i Y iY b bw
    obtain ⟨n,nw,⟨V,nv,av⟩,le⟩ := piece.resolve_left ne
    exact ⟨n,nw,md_width_in_l I h nv (fun x xa => (p x).mpr ⟨ay x xa,(tail x xa).2⟩) av
      (md_le_trans_l I h (ZF.exists_inclusionInjection h I ((hω.isOrdinal K).mem sw |>.transitive b bs)) le)⟩
  exact ⟨L,R,lr,side (.inl rfl) lr.1,side (.inr rfl) lr.2⟩

end PseudocompactMAD
