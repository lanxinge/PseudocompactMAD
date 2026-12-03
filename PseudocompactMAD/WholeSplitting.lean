import PseudocompactMAD.BlockGaps
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 整块分裂族 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

def Md_whole_often_d (ω C : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ b, M.mem b ω → ∃ n V, M.mem n ω ∧ M.mem b n ∧ M.PairMember I n V C ∧ ∀ x, M.mem x V → P x

def Md_whole_split_d (ω F : M.Domain) : Prop :=
  (∀ u, M.mem u F → M.MemberSubset u ω) ∧
  ∀ C, Md_blocks_d I ω C → ∃ u, M.mem u F ∧
    Md_whole_often_d I ω C (fun x => M.mem x u) ∧ Md_whole_often_d I ω C (fun x => ¬ M.mem x u)

private set_predicate Md_whole_bound_d / md_whole_bound_m[𝒞] (C t b) in M using I :=
  ⟪∃ n V, Formula.satisfies_orderedPairMem_iff(n,V,C) ∧ ∀ x ∈ V, x ∉ t ∧ x ∈ b⟫

private theorem md_whole_major_l (Z : M.Models ZFC) {ω C : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) :
    ∃ f, Md_nat_inc_d I ω f ∧ (∀ i x, M.PairMember I i x f → M.mem i x) ∧
      ∀ t b, M.PairMember I t b f → Md_whole_bound_d I C t b := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  let φ : BinarySchema 1 := {code := closedₛ md_whole_bound_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  have sat t b : φ.denote η t b ↔ Md_whole_bound_d I C t b := readₛ md_whole_bound_sat_l I ..
  obtain ⟨G,g,rg⟩ := ZFC.uniformize_formula_l I Z φ η (X := ω) (Y := ω) (by
    intro t tw
    obtain ⟨m,mw,avoid⟩ := md_block_hits_bound_l I Z hω c tw
    obtain ⟨n,mn,nw⟩ := hω.1.2 m mw
    obtain ⟨V,nv⟩ := (c.domain n).mp nw
    have v := c.block n V nv
    obtain ⟨b,bw,vb⟩ := (md_bdd_finite_l I h hω v.1).mpr v.2.1
    exact ⟨b,bw,(sat t b).mpr ⟨n,V,nv,fun x xv => ⟨avoid n V nv
      (md_nat_asymm_l K hω nw mn.predecessor_mem) x xv,vb x xv⟩⟩⟩)
  obtain ⟨f,hf⟩ := md_nat_major_l I Z hω g
  refine ⟨f,hf.1,fun t b tb => ?_,fun t b tb => ?_⟩
  · obtain ⟨a,_,ta⟩ := g.2.2 t (hf.1.1.input_mem_of_pairMember tb)
    exact (hf.2 t a b ta tb).1
  · obtain ⟨a,_,ta⟩ := g.2.2 t (hf.1.1.input_mem_of_pairMember tb)
    obtain ⟨n,V,nv,cut⟩ := (sat t a).mp (rg t a ta)
    have ab := (hf.2 t a b ta tb).2
    exact ⟨n,V,nv,fun x xv => ⟨(cut x xv).1,
      (o.mem (hf.1.1.output_mem_of_pairMember tb)).transitive a ab x (cut x xv).2⟩⟩

private set_predicate Md_intvl_d / md_intvl_m[𝒞] (q i x) in M using I :=
  ⟪∃ j a b, Formula.satisfies_isSuccessor_iff(j,i) ∧
    Formula.satisfies_orderedPairMem_iff(i,a,q) ∧ Formula.satisfies_orderedPairMem_iff(j,b,q) ∧
    x ∉ a ∧ x ∈ b⟫

private set_predicate Md_intvl_set_d / md_intvl_set_m[𝒞] (ω q u B) in M using I :=
  ⟪∀ x, x ∈ B ↔ x ∈ ω ∧ ∃ i ∈ u, Md_intvl_d(q,i,x)⟫

private set_predicate Md_intvl_pair_d / md_intvl_pair_m[𝒞] (ω p B) in M using I :=
  ⟪∃ q u, OrderedPairConvention.Interpretation.satisfies_code_iff(p,q,u) ∧ Md_intvl_set_d(ω,q,u,B)⟫

private theorem md_intvl_index_l (K : M.Models KP) {ω q i j x : M.Domain}
    (hω : M.IsOmega ω) (g : Md_nat_inc_d I ω q) (a : Md_intvl_d I q i x) (b : Md_intvl_d I q j x) : i = j := by
  let o := hω.isOrdinal K
  have sep {i j : M.Domain} (ij : M.mem i j) (a : Md_intvl_d I q i x) (b : Md_intvl_d I q j x) : False := by
    obtain ⟨r,c,d,ir,_,rd,_,xd⟩ := a
    obtain ⟨_,e,_,_,je,_,xe,_⟩ := b
    exact xe (md_nat_inc_le_l I K hω g (md_nat_succ_le_l K hω (g.1.input_mem_of_pairMember je) ir ij) rd je x xd)
  have iw : M.mem i ω := a.elim fun _ ⟨_,_,_,ia,_⟩ => g.1.input_mem_of_pairMember ia
  have jw : M.mem j ω := b.elim fun _ ⟨_,_,_,jb,_⟩ => g.1.input_mem_of_pairMember jb
  rcases o.wellOrder.linear.compare i iw j jw with e | ij | ji
  · exact K.1.eq_of_same_members i j e
  · exact (sep ij a b).elim
  · exact (sep ji b a).elim

/-- 将普通分裂族和递增无界族组成实际的区间并族，保持同一基数上界。 -/
theorem md_whole_family_l (Z : M.Models ZFC) {ω κ F b : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsInfiniteCardinal I ω κ) (sf : Md_sfamily_d ω F)
    (fs : M.CardinalLessOrEqual I F κ) (bn : Md_bnumber_d I ω b) (bk : M.CardinalLessOrEqual I b κ) :
    ∃ W, M.CardinalLessOrEqual I W κ ∧ Md_whole_split_d I ω W := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let o := hω.isOrdinal K
  obtain ⟨Q,qs,qf,unbd⟩ := md_inc_unbounded_l I Z hω bn
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I Q F
  let φ : BinarySchema 1 := {code := closedₛ md_intvl_pair_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have read a B : φ.denote η a B ↔ Md_intvl_pair_d I ω a B := readₛ md_intvl_pair_sat_l I ..
  obtain ⟨_,T,t,rt⟩ := ZFC.collect_choice_l I Z φ η P (by
    intro a ap
    obtain ⟨q,_,u,_,au⟩ := (p a).mp ap
    let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (md_intvl_m 𝒞 (.bound 3) .newest (.bound 1)))}
    let ρ := (⟨fun _ => q,fun _ => q⟩ : Env M 1).push u
    obtain ⟨B,hB⟩ := ZF.separation_exists_d h ψ ρ ω
    refine ⟨B,(read a B).mpr ⟨q,u,au,fun x => (hB x).trans (and_congr_right fun _ => ?_)⟩⟩
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,md_intvl_sat_l I]
    rfl)
  obtain ⟨R,r,rs⟩ := md_range_card_l I Z t.1 t.2.1
  obtain ⟨W,w⟩ := KP.exists_unionOfTwo K F R
  have RC := ZF.infinite_product_l I h hω κc (md_le_trans_l I h qs bk) fs p
  refine ⟨W,ZF.infinite_union_two_l I h hω κc fs (md_le_trans_l I h rs RC) w,⟨?_,?_⟩⟩
  · intro B BW x xB
    rcases (w B).mp BW with BF | BR
    · exact (sf.1 B BF).1 x xB
    · obtain ⟨a,aB⟩ := (r B).mp BR
      obtain ⟨_,_,_,s⟩ := (read a B).mp (rt a B aB)
      exact ((s x).mp xB).1
  · intro C c
    obtain ⟨f,ff,lt,has⟩ := md_whole_major_l I Z hω c
    obtain ⟨q,qq,gaps⟩ := md_gap_cof_l I Z hω ff lt qf unbd
    have g := qf q qq
    let ψ : UnarySchema 2 := {code := closedₛ md_nat_gap_m 𝒞 (.bound 2) (.bound 1) .newest}
    let ρ := (⟨fun _ => f,fun _ => f⟩ : Env M 1).push q
    have gap i : ψ.denote ρ i ↔ Md_nat_gap_d I f q i := readₛ md_nat_gap_sat_l I ..
    obtain ⟨G,hG⟩ := ZF.separation_exists_d h ψ ρ ω
    have cut i : M.mem i G ↔ M.mem i ω ∧ Md_nat_gap_d I f q i :=
      (hG i).trans (and_congr_right fun _ => gap i)
    have co : Md_cof_d ω G := ⟨fun i ig => ((cut i).mp ig).1,fun b bw =>
      (gaps b bw).imp fun i a => ⟨(cut i).mpr ⟨a.1,a.2.2⟩,a.2.1⟩⟩
    obtain ⟨u,uf,split⟩ := sf.2 G co
    obtain ⟨a,au⟩ := I.total q u
    obtain ⟨B,_,aB⟩ := t.2.2 a ((p a).mpr ⟨q,qq,u,uf,au⟩)
    obtain ⟨q',u',au',s⟩ := (read a B).mp (rt a B aB)
    obtain ⟨rfl,rfl⟩ := I.injective au au'
    have row {i b e : M.Domain} (bw : M.mem b ω)
        (early : ∀ n V, ¬ M.mem b n → M.PairMember I n V C → M.MemberSubset V e)
        (ig : M.mem i G) (grow : ∀ a, M.PairMember I i a q → M.mem e a) :
        ∃ n V, M.mem n ω ∧ M.mem b n ∧ M.PairMember I n V C ∧
          ∀ x, M.mem x V → Md_intvl_d I q i x := by
      obtain ⟨j,a,z,y,ij,ia,jz,ay,yz⟩ := ((cut i).mp ig).2
      obtain ⟨n,V,nv,inside⟩ := has a y ay
      have nw := (c.domain n).mpr ⟨V,nv⟩
      obtain ⟨x,xv⟩ := (c.block n V nv).2.2
      have ea := grow a ia
      refine ⟨n,V,nw,Classical.byContradiction fun bn => (inside x xv).1
        ((o.mem (g.1.output_mem_of_pairMember ia)).transitive e ea x (early n V bn nv x xv)),nv,?_⟩
      exact fun x xv => ⟨j,a,z,ij,ia,jz,(inside x xv).1,
        (o.mem (g.1.output_mem_of_pairMember jz)).transitive y yz x (inside x xv).2⟩
    have late (b : M.Domain) (bw : M.mem b ω) :
        ∃ k, M.mem k ω ∧ ∀ i, M.mem k i → M.mem i G →
          ∃ n V, M.mem n ω ∧ M.mem b n ∧ M.PairMember I n V C ∧
            ∀ x, M.mem x V → Md_intvl_d I q i x := by
      obtain ⟨d,bd,dw⟩ := hω.1.2 b bw
      obtain ⟨e,ew,early⟩ := md_block_early_l I Z hω c dw
      obtain ⟨k,y,ky,ey⟩ := md_nat_inc_cof_l I h hω g ew
      refine ⟨k,g.1.input_mem_of_pairMember ky,fun i ki ig => row bw
        (fun n V bn nv => early n V (md_mem_succ_l K hω ((c.domain n).mpr ⟨V,nv⟩) bw bd bn) nv)
        ig (fun a ia => (o.mem (g.1.output_mem_of_pairMember ia)).transitive y (g.2 k i y a ki ky ia) e ey)⟩
    refine ⟨B,(w B).mpr (.inr ((r B).mpr ⟨a,aB⟩)),?_,?_⟩
    · intro b bw
      obtain ⟨k,kw,next⟩ := late b bw
      obtain ⟨i,ig,ki,iu⟩ := split.1 k kw
      obtain ⟨n,V,nw,bn,nv,inside⟩ := next i ki ig
      exact ⟨n,V,nw,bn,nv,fun x xv => (s x).mpr ⟨(c.block n V nv).1 x xv,i,iu,inside x xv⟩⟩
    · intro b bw
      obtain ⟨k,kw,next⟩ := late b bw
      obtain ⟨i,ig,ki,iu⟩ := split.2 k kw
      obtain ⟨n,V,nw,bn,nv,inside⟩ := next i ki ig
      refine ⟨n,V,nw,bn,nv,fun x xv xB => ?_⟩
      obtain ⟨j,ju,jx⟩ := ((s x).mp xB).2
      exact iu ((md_intvl_index_l I K hω g (inside x xv) jx).symm ▸ ju)

end PseudocompactMAD
