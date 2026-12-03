import PseudocompactMAD.HomogeneousBounds

/-! # Extraction H 的增长窗口与定向稀化 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_window_ready_d / md_window_ready_m[𝒞] (G E k n) in M using I :=
  ⟪∃ m j x, Formula.satisfies_isOrdinalAddition_iff(m,k,k) ∧
    Formula.satisfies_orderedPairMem_iff(m,j,E) ∧ Md_chart_at_d(G,n,j,x)⟫

private set_predicate Md_window_edge_d / md_window_edge_m[𝒞] (G E U g p) in M using I :=
  ⟪∃ k r b n, OrderedPairConvention.Interpretation.satisfies_code_iff(p,k,r) ∧
    Formula.satisfies_orderedPairMem_iff(k,b,g) ∧ b ∈ r ∧
    Formula.satisfies_orderedPairMem_iff(r,n,U) ∧ Md_window_ready_d(G,E,k,n)⟫

/-- 对角选取秩 rₖ，再与块指标的枚举复合，得到实际递增的 nₖ。 -/
private theorem md_window_indices_l (Z : M.Models ZFC) {ω C Q J G E U g : M.Domain}
    (hω : M.IsOmega ω) (chart : Md_chart_d I ω C Q J G)
    (e : Md_nat_inc_d I ω E) (u : Md_nat_inc_d I ω U)
    (uj : ∀ r n, M.PairMember I r n U → M.mem n J)
    (gg : M.IsSetFunctionFromTo I g ω ω) :
    ∃ N, Md_nat_inc_d I ω N ∧ ∀ k n, M.PairMember I k n N →
      ∃ r b, M.PairMember I r n U ∧ M.PairMember I k b g ∧ M.mem b r ∧ Md_window_ready_d I G E k n := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 4 := {code := closedₛ md_window_edge_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push E |>.push U |>.push g
  have sat z : φ.denote η z ↔ Md_window_edge_d I G E U g z := readₛ md_window_edge_sat_l I h.1 ..
  obtain ⟨V,v⟩ := ZF.separation_exists_d h φ η P
  obtain ⟨H,_,f,_,_,read,inc⟩ := md_diagonal_l I Z hω (R := V) (by
    intro k kw c cw
    obtain ⟨b,bw,kb⟩ := gg.2.2 k kw
    obtain ⟨m,mw,km⟩ := md_nat_add_l I h hω kw kw
    obtain ⟨j,jw,mj⟩ := e.1.2.2 m mw
    obtain ⟨a,aw,wide⟩ := chart.grow j jw
    obtain ⟨s,n₀,sn,an⟩ := md_nat_inc_cof_l I h hω u aw
    obtain ⟨l,lw,_,_,top⟩ := md_omega_max_l K hω bw (u.1.input_mem_of_pairMember sn)
    obtain ⟨t,tw,_,_,cut⟩ := md_omega_max_l K hω lw cw
    obtain ⟨r,tr,rw⟩ := hω.1.2 t tw
    obtain ⟨lr,cr⟩ := cut r rw tr.predecessor_mem
    obtain ⟨br,sr⟩ := top r rw lr
    obtain ⟨n,nw,rn⟩ := u.1.2.2 r rw
    obtain ⟨x,xn⟩ := wide n (uj r n rn) ((o.mem nw).transitive n₀ (u.2 s r n₀ n sr sn rn) a an)
    obtain ⟨z,zkr⟩ := I.total k r
    exact ⟨r,rw,cr,z,zkr,(v z).mpr ⟨(p z).mpr ⟨k,kw,r,rw,zkr⟩,
      (sat z).mpr ⟨k,r,b,n,zkr,kb,br,rn,m,j,x,km,mj,xn⟩⟩⟩)
  obtain ⟨N,n,rN⟩ := ZF.exists_compositionFunction h I f u.1
  refine ⟨N,⟨n,fun k l x y kl kx ly => ?_⟩,fun k x kx => ?_⟩
  · obtain ⟨_,r,kr,rx⟩ := (rN k x).mp kx
    obtain ⟨_,s,ls,sy⟩ := (rN l y).mp ly
    exact u.2 r s x y (inc k l r s kl kr ls) rx sy
  · obtain ⟨_,r,kr,rx⟩ := (rN k x).mp kx
    obtain ⟨z,zk,zv⟩ := read k r kr
    obtain ⟨k',r',b,y,zk',kb,br,ry,w⟩ := (sat z).mp ((v z).mp zv).2
    obtain ⟨rfl,rfl⟩ := I.injective zk zk'
    exact ⟨r,b,rx,kb,br,(u.1.1.2 r y x ry rx) ▸ w⟩

private set_predicate Md_window_point_d / md_window_point_m[𝒞] (G E N k t x) in M using I :=
  ⟪∃ n l j, Formula.satisfies_orderedPairMem_iff(k,n,N) ∧
    Formula.satisfies_isOrdinalAddition_iff(l,k,t) ∧ Formula.satisfies_orderedPairMem_iff(l,j,E) ∧
    Md_chart_at_d(G,n,j,x)⟫

private set_predicate Md_window_join_d / md_window_join_m[𝒞] (ω G E N x) in M using I :=
  ⟪∃ k ∈ ω, ∃ t, (t ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(t,k)) ∧ Md_window_point_d(G,E,N,k,t,x)⟫

private theorem md_chart_lower_l (K : M.Models KP) {ω C Q J G n i j x : M.Domain}
    (hω : M.IsOmega ω) (chart : Md_chart_d I ω C Q J G) (iw : M.mem i ω)
    (ij : M.MemberSubset i j) (pos : Md_chart_at_d I G n j x) : ∃ y, Md_chart_at_d I G n i y := by
  let o := hω.isOrdinal K
  obtain ⟨f,nf,jx⟩ := pos
  obtain ⟨_,_,k,_,_,kw,b,_⟩ := chart.read n f nf
  have jk := b.1.1.input_mem_of_pairMember jx
  have ik : M.mem i k := Classical.byContradiction fun ni =>
    KP.mem_irrefl_d K j (ij j (md_ord_le_l o kw iw ni j jk))
  exact (b.1.1.2.2 i ik).imp fun y a => ⟨f,nf,a.2⟩

/-- 引理 2.4。第 k 个选定块保留位置序列中 k 到 2k 的恰好 k+1 个点。 -/
theorem md_extract_h_l (Z : M.Models ZFC) {ω s b C Q D : M.Domain}
    (hω : M.IsOmega ω) (sn : Md_snumber_d I ω s) (bn : Md_bnumber_d I ω b)
    (c : Md_blocks_d I ω C) (q : Md_fat_d I ω C Q)
    (ds : M.CardinalLess I D s) (db : M.CardinalLess I D b) :
    ∃ R, M.MemberSubset R Q ∧ Md_fat_d I ω C R ∧ ∀ d, M.mem d D → Md_unsplit_d ω R d := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨_,_,_,sc⟩ := md_s_cofinality_l I Z hω sn
  obtain ⟨J,G,j,chart⟩ := md_chart_l I Z hω c q
  obtain ⟨A,L,a,aj,l,stable,hom⟩ := md_chart_hom_l I Z hω sn sc.2 ds j chart
  obtain ⟨E,e,ec⟩ := md_cof_enum_l I h hω l
  obtain ⟨U,u,uc⟩ := md_cof_enum_l I h hω a
  have enum {X F : M.Domain} (co : Md_cof_d ω X) (f : M.IsSetFunctionFromTo I F ω X)
      (cf : M.IsCofinalOrdinalSequence I F ω ω) : Md_nat_inc_d I ω F :=
    ⟨⟨f.1,f.2.1,fun i iw => (f.2.2 i iw).imp fun x a => ⟨co.1 x a.1,a.2⟩⟩,
      fun i j x y ij ix jy => cf.isIncreasing.2 i (f.input_mem_of_pairMember ix)
        j (f.input_mem_of_pairMember jy) ij x y ix jy⟩
  have ef := enum l e ec
  have uf := enum a u uc
  obtain ⟨g,gf,dom⟩ := md_window_bounds_l I Z hω ef uf
    (fun r n rn => u.output_mem_of_pairMember rn) stable (md_lt_b_of_card_l I h bn db)
  obtain ⟨N,n,readN⟩ := md_window_indices_l I Z hω chart ef uf
    (fun r n rn => aj n (u.output_mem_of_pairMember rn)) gf
  have unique {k t m l : M.Domain} (tw : M.mem t ω)
      (a : M.IsOrdinalAddition I m k t) (b : M.IsOrdinalAddition I l k t) : m = l := by
    obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique h I k (o.mem tw)
    exact (u m a).trans (u l b).symm
  have index_le {k t l m : M.Domain} (kw : M.mem k ω) (tk : M.mem t k ∨ t = k)
      (a : M.IsOrdinalAddition I l k t) (b : M.IsOrdinalAddition I m k k) : M.mem l m ∨ l = m := by
    rcases tk with tk | rfl
    · exact .inl (ZF.ordinalAddition_isIncreasingOnOrdinals h I (o.mem kw) t k
        ((o.mem kw).mem tk) (o.mem kw) tk l m a b)
    · exact .inr (unique kw a b)
  let φ : UnarySchema 4 := {code := closedₛ md_window_join_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push G |>.push E |>.push N
  have sat x : φ.denote η x ↔ Md_window_join_d I ω G E N x := readₛ md_window_join_sat_l I h.1 ..
  obtain ⟨R,r⟩ := ZF.separation_exists_d h φ η Q
  have read x : M.mem x R ↔ M.mem x Q ∧ Md_window_join_d I ω G E N x :=
    (r x).trans (and_congr_right fun _ => sat x)
  have rq : M.MemberSubset R Q := fun x xr => ((read x).mp xr).1
  refine ⟨R,rq,⟨md_support_sub_l I q.1 rq,?_⟩,?_⟩
  · intro k kw
    obtain ⟨s,ks,sw⟩ := hω.1.2 k kw
    obtain ⟨i,iw,ki⟩ := n.1.2.2 k kw
    obtain ⟨_,_,_,_,_,m,j,x,km,mj,jx⟩ := readN k i ki
    obtain ⟨_,_,V,iv,xv⟩ := md_chart_point_l I K hω chart jx
    obtain ⟨P,p⟩ := KP.intersection_exists_d K R V
    let ψ : BinarySchema 4 := {code := closedₛ md_window_point_m 𝒞 (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push E |>.push N |>.push k
    have point t y : ψ.denote ρ t y ↔ Md_window_point_d I G E N k t y := readₛ md_window_point_sat_l I h.1 ..
    have cap t (ts : M.mem t s) : M.mem t k ∨ t = k :=
      ((ks t).mp ts).imp_right (h.1.eq_of_same_members t k)
    have eq {t t' y y'} (tw : M.mem t ω) (tw' : M.mem t' ω)
        (a : Md_window_point_d I G E N k t y) (b : Md_window_point_d I G E N k t' y') : t = t' ↔ y = y' := by
      obtain ⟨v,l,j,kv,tl,lj,vy⟩ := a
      obtain ⟨v',l',j',kv',tl',lj',vy'⟩ := b
      have vv := n.1.1.2 _ _ _ kv kv'
      subst v'
      constructor
      · intro tt
        have ll := unique tw tl (tt.symm ▸ tl')
        exact (md_chart_eq_l I chart vy vy').mp (ef.1.1.2 l' j j' (ll ▸ lj) lj')
      · intro yy
        have jj := (md_chart_eq_l I chart vy vy').mpr yy
        have ll := md_nat_inc_inj_l I K hω ef l l' j' (jj ▸ lj) lj'
        exact ZF.ordinalAddition_right_injective h I (o.mem kw) (o.mem tw) (o.mem tw') tl (ll.symm ▸ tl')
    have inj : M.CardinalLessOrEqual I s P := ZF.exists_setInjectionFromTo_of_denote h I ψ ρ (by
      intro t ts
      obtain ⟨l,lw,tl⟩ := md_nat_add_l I h hω kw (hω.transitive K s sw t ts)
      obtain ⟨j',jw,lj⟩ := ef.1.2.2 l lw
      have lm : M.MemberSubset l m := (index_le kw (cap t ts) tl km).elim
        (fun lm => (o.mem (ef.1.input_mem_of_pairMember mj)).transitive l lm) (fun e => e ▸ fun _ => id)
      obtain ⟨y,jy⟩ := md_chart_lower_l I K hω chart jw (md_nat_inc_le_l I K hω ef lm lj mj) jx
      exact ⟨y,(point t y).mpr ⟨i,l,j',ki,tl,lj,jy⟩⟩)
      (fun t ts x y tx ty => (eq (hω.transitive K s sw t ts) (hω.transitive K s sw t ts)
        ((point t x).mp tx) ((point t y).mp ty)).mp rfl)
      (fun t y ts ty => by
        have a := (point t y).mp ty
        obtain ⟨i',l,j,ki',tl,lj,jy⟩ := a
        obtain ⟨_,yq,V',iv',yv⟩ := md_chart_point_l I K hω chart jy
        have vi := c.graph.2 i V V' iv ((n.1.1.2 k i i' ki ki').symm ▸ iv')
        exact (p y).mpr ⟨(read y).mpr ⟨yq,k,kw,t,cap t ts,⟨i',l,j,ki',tl,lj,jy⟩⟩,vi.symm ▸ yv⟩)
      (fun t v y ts vs ty vy => (eq (hω.transitive K s sw t ts) (hω.transitive K s sw v vs)
        ((point t y).mp ty) ((point v y).mp vy)).mpr rfl)
    exact ⟨i,iw,V,P,iv,p,md_le_trans_l I h
      (ZF.exists_inclusionInjection h I (fun x xk => (ks x).mpr (.inl xk))) inj⟩
  · intro d dd
    obtain ⟨b,bw,sign⟩ := hom d dd
    obtain ⟨l,j,lj,bj⟩ := md_nat_inc_cof_l I h hω ef bw
    obtain ⟨f,⟨t,tw,after⟩,ff,cut⟩ := dom d dd
    obtain ⟨k₀,k₀w,_,_,top⟩ := md_omega_max_l K hω tw (ef.1.input_mem_of_pairMember lj)
    obtain ⟨s,ks,sw⟩ := hω.1.2 k₀ k₀w
    obtain ⟨v,vw,sv⟩ := n.1.2.2 s sw
    obtain ⟨a,aw,early⟩ := md_block_early_l I Z hω c vw
    have tail x (xr : M.mem x R) (xa : ¬ M.mem x a) :
        ∃ j, M.mem j L ∧ M.mem b j ∧ (M.mem x d ↔ Md_chart_eps_d I ω A G d j) := by
      obtain ⟨_,k,kw,i,ik,⟨n',l',j',kn,kl,lj',jx⟩⟩ := (read x).mp xr
      obtain ⟨_,_,V,nV,xV⟩ := md_chart_point_l I K hω chart jx
      have late : M.mem k₀ k := Classical.byContradiction fun no =>
        xa (early n' V (n.2 k s n' v (md_mem_succ_l K hω kw k₀w ks no) kn sv) nV x xV)
      obtain ⟨tk,lk⟩ := top k kw late
      have iw : M.mem i ω := ik.elim (o.transitive k kw i) (fun e => e.symm ▸ kw)
      have ll' : M.mem l l' := ZF.ordinalAddition_left_member_mem_value h I (o.mem kw) (o.mem iw) lk kl
      have j'j := ef.2 l l' j j' ll' lj lj'
      obtain ⟨r,b',rn,kb,br,_⟩ := readN k n' kn
      obtain ⟨a',_,ka⟩ := ff.2.2 k kw
      have ar : M.mem a' r := Classical.byContradiction fun no =>
        KP.mem_irrefl_d K b' (after k kw tk a' b' ka kb b' (md_ord_le_l o
          (uf.1.input_mem_of_pairMember rn) (ff.output_mem_of_pairMember ka) no b' br))
      obtain ⟨m,km,stable⟩ := cut k a' ka
      obtain ⟨y,jy,yd⟩ := stable r n' l' j' ar rn (index_le kw ik kl km) lj'
      exact ⟨j',e.output_mem_of_pairMember lj',
        (o.mem (ef.1.output_mem_of_pairMember lj')).transitive j j'j b bj,
        ((md_chart_eq_l I chart jy jx).mp rfl) ▸ yd⟩
    rcases sign with yes | no
    · exact .inl ⟨a,aw,fun x xr xa => (tail x xr xa).elim fun j ⟨jl,bj,t⟩ => t.mpr (yes j jl bj)⟩
    · exact .inr ⟨a,aw,fun x xr xd => Classical.byContradiction fun xa =>
        (tail x xr xa).elim fun j ⟨jl,bj,t⟩ => no j jl bj (t.mp xd)⟩

/-- Extraction H 作用于预先指定的薄侧，所得胖集与每个薄侧几乎不交。 -/
theorem md_directional_h_l (Z : M.Models ZFC) {ω κ s b C : M.Domain} (hω : M.IsOmega ω)
    (sn : Md_snumber_d I ω s) (bn : Md_bnumber_d I ω b)
    (ks : M.CardinalLessOrEqual I κ s) (kb : M.CardinalLessOrEqual I κ b)
    (c : Md_blocks_d I ω C) :
    Md_directional_d I ω κ C := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  intro Q D q small thin
  have lt {a : M.Domain} (ka : M.CardinalLessOrEqual I κ a) : M.CardinalLess I D a :=
    ⟨md_le_trans_l I h small.1 ka,fun eq => small.2 (ZF.equinumerous_of_cardinalLessOrEqual h I small.1
      (md_le_trans_l I h ka ((eq.symm h I).imp fun _ f => f.1)))⟩
  obtain ⟨R,rq,rf,un⟩ := md_extract_h_l I Z hω sn bn c q (lt ks) (lt kb)
  refine ⟨R,rq,rf,fun d dd => ?_⟩
  rcases un d dd with ⟨b,bw,almost⟩ | orth
  · obtain ⟨L,U,s⟩ := md_slice_exists_l K R d
    have lt := md_thin_sub_l I h (thin d dd) (fun x xl => ((s.1 x).mp xl).2)
    have ub : Md_bdd_d ω U := ⟨b,bw,fun x xu => Classical.byContradiction fun xb =>
      ((s.2 x).mp xu).2 (almost x ((s.2 x).mp xu).1 xb)⟩
    exact ((md_fat_iff_l I rf.1).mp rf (md_thin_union_l I h hω c lt
      (md_thin_bdd_l I h hω ub) (md_slice_union_l s))).elim
  · exact orth

end PseudocompactMAD
