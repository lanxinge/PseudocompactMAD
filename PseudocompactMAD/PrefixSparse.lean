import PseudocompactMAD.GrowingBlocks
import PseudocompactMAD.PrefixRouting

/-! # 薄集在递增等宽子块并中的密度为零 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_low_map_d / md_low_map_m[𝒞] (T H b i f) in M using I :=
  ⟪∃ P L, Formula.satisfies_orderedPairMem_iff(i,P,T) ∧ Md_cell_d(P,H,L) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,L,b)⟫

private set_predicate Md_high_map_d / md_high_map_m[𝒞] (T H D i f) in M using I :=
  ⟪∃ P L R, Formula.satisfies_orderedPairMem_iff(i,P,T) ∧ Md_slice_d(P,H,L,R) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,D,R)⟫

private set_predicate Md_prefix_load_d / md_prefix_load_m[𝒞] (T F G t z o k p y) in M using I :=
  ⟪∃ a x i P f b j r v w g, OrderedPairConvention.Interpretation.satisfies_code_iff(p,a,x) ∧
    Formula.satisfies_orderedPairMem_iff(i,P,T) ∧ x ∈ P ∧
    Formula.satisfies_orderedPairMem_iff(i,f,F) ∧ Formula.satisfies_orderedPairMem_iff(x,b,f) ∧
    j ∈ k ∧ Md_prefix_route_d(t,z,o,i,j,r) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(v,a,b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(w,r,v) ∧
    Formula.satisfies_orderedPairMem_iff(j,g,G) ∧ Formula.satisfies_orderedPairMem_iff(w,y,g)⟫

/-- 在充分长的初段，薄侧的任意固定倍数都能单射进另一侧。
    每行的薄侧共用一个宽度界，较晚的整行各容纳双份带标编号。 -/
theorem md_prefix_sparse_l (Z : M.Models ZFC) {ω C Q T A H E : M.Domain}
    (hω : M.IsOmega ω) (t : Md_ordered_blocks_d I ω T)
    (rows : ∀ i P, M.PairMember I i P T → Md_grow_piece_d I ω C Q i P)
    (a : Md_cof_d ω A) (ra : ∀ x, M.mem x A ↔ ∃ i P, M.PairMember I i P T ∧ M.mem x P)
    (thin : Md_thin_d I ω C H) (ef : Finite_d I ω E) :
    ∃ b, M.mem b ω ∧ ∀ m, M.mem m ω → M.mem b m → ∀ P L R U,
      Md_cell_d A m P → Md_slice_d P H L R → M.IsCartesianProduct I U E L → M.CardinalLessOrEqual I U R := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let w := hω.isOrdinal K
  obtain ⟨b,bw,thin⟩ := thin
  have bw' : M.CardinalLessOrEqual I b ω := ZF.exists_inclusionInjection h I (w.transitive b bw)
  -- 薄侧的编号总是在同一个有限初段 b 内。
  let φ : BinarySchema 3 := {code := closedₛ md_low_map_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := ((⟨fun _ => T,fun _ => T⟩ : Env M 1).push H).push b
  have low i f : φ.denote η i f ↔ Md_low_map_d I T H b i f := readₛ md_low_map_sat_l I h.1 ..
  obtain ⟨_,F,ff,rf⟩ := ZFC.collect_choice_l I Z φ η ω (by
    intro i iw
    obtain ⟨P,ip⟩ := (t.blocks.domain i).mp iw
    obtain ⟨L,l⟩ := KP.intersection_exists_d K P H
    obtain ⟨n,nw,V,nv,pv⟩ := (rows i P ip).2.1
    have lw := ZF.exists_inclusionInjection h I (fun x xl => (t.blocks.block i P ip).1 x ((l x).mp xl).1)
    have le : M.CardinalLessOrEqual I L b := (ZF.bounded_compare_l I h w lw bw').resolve_right
      (fun bl => thin n nw (md_width_in_l I h nv (fun x xl => ((l x).mp xl).2)
        (fun x xl => pv x ((l x).mp xl).1) bl))
    exact le.imp fun f fi => (low i f).mpr ⟨P,L,ip,l,fi⟩)
  have from_low {i P f} (ip : M.PairMember I i P T) (if' : M.PairMember I i f F) :
      ∃ L, Md_cell_d P H L ∧ M.IsSetInjectionFromTo I f L b := by
    obtain ⟨S,L,is,l,j⟩ := (low i f).mp (rf i f if')
    exact ⟨L,t.blocks.graph.2 i S P is ip ▸ l,j⟩
  -- 每一晚行提供两个 E × b 的副本给对角编号。
  obtain ⟨z,ze,zw⟩ := hω.1.1
  obtain ⟨o,zo,ow⟩ := hω.1.2 z zw
  have ne : z ≠ o := fun eq => ze z (eq.symm ▸ zo.predecessor_mem)
  obtain ⟨S,sS⟩ := KP.exists_pair K z o
  obtain ⟨V,vV⟩ := ZF.exists_cartesianProduct h I E b
  obtain ⟨D,dD⟩ := ZF.exists_cartesianProduct h I S V
  obtain ⟨d,dw,Dd⟩ := ZF.finite_product_l I h hω (md_fin_pair_l I h hω sS)
    (ZF.finite_product_l I h hω ef ⟨b,bw,ZF.exists_inclusionInjection h I (fun _ => id)⟩ vV) dD
  obtain ⟨l,lw,bl,dl,_⟩ := md_omega_max_l K hω bw dw
  obtain ⟨s,sw,_,wide⟩ := md_width_threshold_l I h hω lw
  let χ : UnarySchema 1 := {code := closedₛ .neg (.mem .newest (.bound 1))}
  let ξ : Env M 1 := ⟨fun _ => s,fun _ => s⟩
  have late i : χ.denote ξ i ↔ ¬ M.mem i s := by
    simp only [χ,schema_read,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  obtain ⟨J,jJ⟩ := ZF.separation_exists_d h χ ξ ω
  have jj i : M.mem i J ↔ M.mem i ω ∧ ¬ M.mem i s := (jJ i).trans (and_congr_right fun _ => late i)
  let ψ : BinarySchema 3 := {code := closedₛ md_high_map_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ := ((⟨fun _ => T,fun _ => T⟩ : Env M 1).push H).push D
  have high i g : ψ.denote ρ i g ↔ Md_high_map_d I T H D i g := readₛ md_high_map_sat_l I h.1 ..
  obtain ⟨_,G,gg,rg⟩ := ZFC.collect_choice_l I Z ψ ρ J (by
    intro i ij
    obtain ⟨iw,is⟩ := (jj i).mp ij
    obtain ⟨P,ip⟩ := (t.blocks.domain i).mp iw
    obtain ⟨L,R,v⟩ := md_slice_exists_l K P H
    obtain ⟨_,⟨n,nw,B,nb,pb⟩,u,iu,up⟩ := rows i P ip
    have pw := (t.blocks.block i P ip).1
    have lw := ZF.exists_inclusionInjection h I (fun x xl => pw x ((v.1 x).mp xl).1)
    have rw := ZF.exists_inclusionInjection h I (fun x xr => pw x ((v.2 x).mp xr).1)
    have sp := md_le_trans_l I h (ZF.exists_inclusionInjection h I
      (fun x xs => (iu x).mpr (.inl (md_ord_le_l w sw iw is x xs)))) (up.imp fun _ f => f.1)
    rcases ZF.bounded_compare_l I h w lw rw with lr | rl
    · have dr := md_le_trans_l I h Dd (md_le_trans_l I h (ZF.exists_inclusionInjection h I dl)
        (wide P L R (md_slice_union_l v) sp lr rw))
      exact dr.imp fun g gi => (high i g).mpr ⟨P,L,R,ip,v,gi⟩
    · exact (thin n nw (md_width_in_l I h nb (fun x xl => ((v.1 x).mp xl).2)
        (fun x xl => pb x ((v.1 x).mp xl).1) (md_le_trans_l I h (ZF.exists_inclusionInjection h I bl)
          (wide P R L (fun x => ((md_slice_union_l v) x).trans or_comm) sp rl lw)))).elim)
  have from_high {i g y p} (ig : M.PairMember I i g G) (py : M.PairMember I p y g) :
      ∃ P, M.PairMember I i P T ∧ M.mem y P ∧ ¬ M.mem y H := by
    obtain ⟨P,L,R,ip,v,gi⟩ := (high i g).mp (rg i g ig)
    exact ⟨P,ip,(v.2 y).mp (gi.1.output_mem_of_pairMember py)⟩
  obtain ⟨n,nw,ns⟩ := md_nat_add_l I h hω sw sw
  obtain ⟨u,nu,uw⟩ := hω.1.2 n nw
  obtain ⟨b₀,b₀w,early⟩ := md_block_early_l I Z hω t.blocks uw
  refine ⟨b₀,b₀w,fun m mw b₀m P L R U cell slice prod => ?_⟩
  obtain ⟨k,B,kw,kb,fail,full,stop⟩ := md_ordered_prefix_l I h hω t a ra mw
  have nk : M.mem n k := Classical.byContradiction fun nn => fail fun x xb =>
    (w.mem mw).transitive b₀ b₀m x (early k B (md_mem_succ_l K hω kw nw nu nn) kb x xb)
  have iw {i P} (ip : M.PairMember I i P T) := (t.blocks.domain i).mpr ⟨P,ip⟩
  have same_row {i j X Y x} (ix : M.PairMember I i X T) (jy : M.PairMember I j Y T)
      (xx : M.mem x X) (xy : M.mem x Y) : i = j :=
    Classical.byContradiction fun ne => t.blocks.disjoint i j X Y ne ix jy x xx xy
  let θ : BinarySchema 7 := {
    code := closedₛ md_prefix_load_m 𝒞 (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  let τ := (⟨fun _ => T,fun _ => T⟩ : Env M 1).push F |>.push G |>.push s |>.push z |>.push o |>.push k
  have load p y : θ.denote τ p y ↔ Md_prefix_load_d I T F G s z o k p y := readₛ md_prefix_load_sat_l I h.1 ..
  apply ZF.exists_setInjectionFromTo_of_denote h I θ τ (source := U) (target := R)
  · intro p pu
    obtain ⟨e,ee,x,xl,px⟩ := (prod p).mp pu
    obtain ⟨xp,xh⟩ := (slice.1 x).mp xl
    obtain ⟨xa,xm⟩ := (cell x).mp xp
    obtain ⟨i,B,ib,xb⟩ := (ra x).mp xa
    have cap : M.mem i k ∨ i = k := by
      rcases w.wellOrder.linear.compare i (iw ib) k kw with e | lt | gt
      · exact .inr (h.1.eq_of_same_members i k e)
      · exact .inl lt
      · exact (stop i B x ib xb xm gt).elim
    obtain ⟨f,_,if'⟩ := ff.2.2 i (iw ib)
    obtain ⟨X,xX,fi⟩ := from_low ib if'
    obtain ⟨b,bw,xb'⟩ := fi.1.2.2 x ((xX x).mpr ⟨xb,xh⟩)
    obtain ⟨j,r,jk,js,rs,route⟩ := md_prefix_route_l I h hω sw kw nk ns (iw ib) cap
    have jw := w.transitive k kw j jk
    obtain ⟨g,_,jg⟩ := gg.2.2 j ((jj j).mpr ⟨jw,js⟩)
    obtain ⟨C,L,W,jC,lr,gi⟩ := (high j g).mp (rg j g jg)
    obtain ⟨v,vb⟩ := I.total e b
    obtain ⟨q,qv⟩ := I.total r v
    obtain ⟨y,_,qy⟩ := gi.1.2.2 q ((dD q).mpr ⟨r,(sS r).mpr rs,v,(vV v).mpr ⟨e,ee,b,bw,vb⟩,qv⟩)
    exact ⟨y,(load p y).mpr ⟨e,x,i,B,f,b,j,r,v,q,g,px,ib,xb,if',xb',jk,route,vb,qv,jg,qy⟩⟩
  · intro p _ y y' h₁ h₂
    obtain ⟨e,x,i,B,f,b,j,r,v,q,g,px,ib,xb,if',xf,_,rt,vb,qv,jg,qy⟩ := (load p y).mp h₁
    obtain ⟨e',x',i',B',f',b',j',r',v',q',g',px',ib',xb',if'',xf',_,rt',vb',qv',jg',qy'⟩ := (load p y').mp h₂
    obtain ⟨rfl,rfl⟩ := I.injective px px'
    obtain rfl := same_row ib ib' xb xb'
    obtain rfl := ff.1.2 i f f' if' if''
    obtain ⟨_,_,fi⟩ := from_low ib if'
    obtain rfl := fi.1.1.2 x b b' xf xf'
    obtain ⟨rfl,rfl⟩ := md_prefix_route_unique_l I h hω (iw ib) rt rt'
    obtain rfl := I.unique vb vb'
    obtain rfl := I.unique qv qv'
    obtain rfl := gg.1.2 j g g' jg jg'
    obtain ⟨_,_,_,_,_,gi⟩ := (high j g).mp (rg j g jg)
    exact gi.1.1.2 q y y' qy qy'
  · intro p y _ a
    obtain ⟨_,_,_,_,_,_,j,_,_,q,g,_,_,_,_,_,jk,_,_,_,jg,qy⟩ := (load p y).mp a
    obtain ⟨B,jB,yb,yh⟩ := from_high jg qy
    exact (slice.2 y).mpr ⟨(cell y).mpr ⟨(ra y).mpr ⟨j,B,jB,yb⟩,full j B jk jB y yb⟩,yh⟩
  · intro p p' y _ _ h₁ h₂
    obtain ⟨e,x,i,B,f,b,j,r,v,q,g,px,ib,xb,if',xf,_,rt,vb,qv,jg,qy⟩ := (load p y).mp h₁
    obtain ⟨e',x',i',B',f',b',j',r',v',q',g',px',ib',xb',if'',xf',_,rt',vb',qv',jg',qy'⟩ := (load p' y).mp h₂
    obtain ⟨P,jP,yp,_⟩ := from_high jg qy
    obtain ⟨P',jP',yp',_⟩ := from_high jg' qy'
    obtain rfl := same_row jP jP' yp yp'
    obtain rfl := gg.1.2 j g g' jg jg'
    obtain ⟨_,_,_,_,_,gi⟩ := (high j g).mp (rg j g jg)
    obtain rfl := gi.2 q q' y qy qy'
    obtain ⟨rfl,rfl⟩ := I.injective qv qv'
    obtain ⟨rfl,rfl⟩ := I.injective vb vb'
    obtain rfl := md_prefix_route_inj_l I h hω sw (iw ib) (iw ib') ne rt rt'
    obtain rfl := ff.1.2 i f f' if' if''
    obtain ⟨_,_,fi⟩ := from_low ib if'
    obtain rfl := fi.2 x x' b xf xf'
    exact I.unique px px'

end PseudocompactMAD
