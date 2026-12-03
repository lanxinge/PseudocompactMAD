import PseudocompactMAD.EscapeWalk

/-! # 真分裂的实际二叉后继图 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_search_state_d / md_search_state_m[𝒞] (κ J X S z B a) in M using I :=
  ⟪∃ Y p i, KPair_d(a, Y, p) ∧ i ∈ κ ∧ Md_pos_on_d(J, X, Y) ∧
    Md_compat_at_d(J, S, z, Y, B, i, p)⟫

set_predicate Md_search_fork_d / md_search_fork_m[𝒞] (D z o a t) in M using I :=
  ⟪∃ l r Y p L R u v j,
    KPair_d(t, l, r) ∧ l ∈ D ∧ r ∈ D ∧
    KPair_d(a, Y, p) ∧ KPair_d(l, L, u) ∧ KPair_d(r, R, v) ∧
    L ⊆ Y ∧ R ⊆ Y ∧ p ⊆ u ∧ p ⊆ v ∧
    Formula.satisfies_orderedPairMem_iff(j, z, u) ∧ Formula.satisfies_orderedPairMem_iff(j, o, v)⟫

set_predicate Md_search_move_d / md_search_move_m[𝒞] (K f z o i a b) in M using I :=
  ⟪∃ t l r v, Formula.satisfies_orderedPairMem_iff(a, t, K) ∧ KPair_d(t, l, r) ∧
    Formula.satisfies_orderedPairMem_iff(i, v, f) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(v, z) ∧ Formula.satisfies_extensionalEq_iff_eq(b, l)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(v, o) ∧ Formula.satisfies_extensionalEq_iff_eq(b, r)))⟫

theorem md_empty_fn_l {e B : M.Domain} (empty : ∀ x, ¬ M.mem x e) :
    M.IsSetFunctionFromTo I e e B := by
  have no {i a} (ia : M.PairMember I i a e) : False := ia.elim fun r hr => empty r hr.2
  exact ⟨⟨fun x xe => (empty x xe).elim,fun i a b ia _ => (no ia).elim⟩,
    fun i => ⟨fun ie => (empty i ie).elim,fun ⟨_,ia⟩ => (no ia).elim⟩,fun i ie => (empty i ie).elim⟩

/-- 对所有实际相容状态在模型内同时固定两侧后继。 -/
theorem md_search_setup_l (Z : M.Models ZFC) {ω κ J S z o B X : M.Domain}
    (hω : M.IsOmega ω) (kl : M.IsLimitOrdinal κ) (wk : M.mem ω κ)
    (ideal : Md_ideal_d (M := M) J) (spl : Md_split_search_d I κ J X B S)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (ne : z ≠ o)
    (xpos : Md_pos_on_d J X X) :
    ∃ D a K, M.mem a D ∧ (∃ p, KPair_d M a X p) ∧
      (∀ s, M.mem s D → Md_search_state_d I κ J X S z B s) ∧
      M.IsSetFunction I K ∧ M.IsDomainOf I D K ∧
      ∀ s t, M.PairMember I s t K → Md_search_fork_d I D z o s t := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let Kpair := kp_pair_l Kp
  obtain ⟨P,pow⟩ := ZF.exists_powerSet h X
  obtain ⟨A,pair⟩ := ZF.exists_cartesianProduct h I κ B
  obtain ⟨Q,pq⟩ := ZF.exists_powerSet h A
  obtain ⟨U,u⟩ := ZF.exists_cartesianProduct h Kpair P Q
  let φ : UnarySchema 6 := {
    code := closedₛ md_search_state_m 𝒞 (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push J |>.push X |>.push S |>.push z |>.push B
  have read a : φ.denote η a ↔ Md_search_state_d I κ J X S z B a := readₛ md_search_state_sat_l I h.1 ..
  obtain ⟨D,d⟩ := ZF.separation_exists_d h φ η U
  have put {a Y p i} (ay : KPair_d M a Y p) (ik : M.mem i κ)
      (hp : Md_pos_on_d J X Y) (fn : Md_compat_at_d I J S z Y B i p) : M.mem a D := by
    refine (d a).mpr ⟨(u a).mpr ⟨Y,(pow Y).mpr hp.1,p,(pq p).mpr ?_,ay⟩,
      (read a).mpr ⟨Y,p,i,ay,ik,hp,fn⟩⟩
    intro r rp
    obtain ⟨j,b,hp⟩ := fn.1.1.1 r rp
    have jb : M.PairMember I j b p := ⟨r,hp,rp⟩
    exact (pair r).mpr ⟨j,kl.1.transitive i ik j (fn.1.input_mem_of_pairMember jb),
      b,fn.1.output_mem_of_pairMember jb,hp⟩
  obtain ⟨e,ze,ew⟩ := hω.1.1
  obtain ⟨a,ax⟩ := Kpair.total X e
  have root := put ax (kl.1.transitive ω wk e ew) xpos
    ⟨md_empty_fn_l I ze,fun i b ib => (ib.elim fun _ hb => ze _ hb.2).elim⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ md_search_fork_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ξ := ((⟨fun _ => D,fun _ => D⟩ : Env M 1).push z).push o
  have sat s t : ψ.denote ξ s t ↔ Md_search_fork_d I D z o s t := readₛ md_search_fork_sat_l I h.1 ..
  obtain ⟨_,F,f,ff⟩ := ZFC.collect_choice_l I Z ψ ξ D (by
    intro v vd
    obtain ⟨Y,p,i,vp,ik,ypos,yp⟩ := (read v).mp ((d v).mp vd).2
    obtain ⟨j,q,jk,yq,pr,U,L,R,qu,cut,lp,rp⟩ := md_true_split_hit_l I h ideal kl.1 spl bits ne ik ypos yp
    obtain ⟨k,kOrd,jk'⟩ := KP.ordinal_successor_l Kp (kl.1.mem jk)
    obtain ⟨b,bk,jb⟩ := kl.2.2 j jk
    have kk := ordinal_down_l Kp kOrd kl.1 (b := b) (fun x xk =>
      ((jk' x).mp xk).elim ((kl.1.mem bk).transitive j jb x) (fun e => h.1.eq_of_same_members x j e ▸ jb)) bk
    obtain ⟨u,uf,uq,uz⟩ := md_append_fn_l I Kp (kl.1.mem jk) kOrd jk' yq.1 ((bits z).mpr (.inl rfl))
    obtain ⟨w,wf,wq,wo⟩ := md_append_fn_l I Kp (kl.1.mem jk) kOrd jk' yq.1 ((bits o).mpr (.inr rfl))
    have ly : M.MemberSubset L Y := fun x xl => ((cut.1 x).mp xl).1
    have ry : M.MemberSubset R Y := fun x xr => ((cut.2 x).mp xr).1
    obtain ⟨L₀,L₁,ls⟩ := md_slice_exists_l Kp L U
    obtain ⟨R₀,R₁,rs⟩ := md_slice_exists_l Kp R U
    have l₁ : M.mem L₁ J := ideal.empty L₁
      (fun x xx => ((ls.2 x).mp xx).2 (((cut.1 x).mp ((ls.2 x).mp xx).1).2))
    have r₀ : M.mem R₀ J := ideal.empty R₀
      (fun x xx => ((cut.2 x).mp ((rs.1 x).mp xx).1).2 ((rs.1 x).mp xx).2)
    have uc := md_compat_append_l I Kp (kl.1.mem jk) jk' uf uq uz (md_compat_subset_l I Kp yq.2 ideal ly)
      ⟨U,L₀,L₁,qu,ls,.inl ⟨rfl,l₁⟩⟩
    have wc := md_compat_append_l I Kp (kl.1.mem jk) jk' wf wq wo (md_compat_subset_l I Kp yq.2 ideal ry)
      ⟨U,R₀,R₁,qu,rs,.inr ⟨ne.symm,r₀⟩⟩
    obtain ⟨l,lc⟩ := Kpair.total L u
    obtain ⟨r,rc⟩ := Kpair.total R w
    obtain ⟨t,tc⟩ := Kpair.total l r
    have psub := (Descriptive.ds_restrict_iff_l I yp.1 yq.1.1).mp pr
    have usub := (Descriptive.ds_restrict_iff_l I yq.1 uf.1).mp uq
    have wsub := (Descriptive.ds_restrict_iff_l I yq.1 wf.1).mp wq
    exact ⟨t,(sat v t).mpr ⟨l,r,Y,p,L,R,u,w,j,tc,put lc kk lp ⟨uf,uc⟩,put rc kk rp ⟨wf,wc⟩,
      vp,lc,rc,ly,ry,fun x xp => usub x (psub x xp),fun x xp => wsub x (psub x xp),uz,wo⟩⟩)
  exact ⟨D,a,F,root,⟨e,ax⟩,fun s sd => (read s).mp ((d s).mp sd).2,f.1,f.2.1,
    fun s t st => (sat s t).mp (ff s t st)⟩

set_predicate Md_search_run_d / md_search_run_m[𝒞] (ω D a F f z o G) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(G, ω, D) ∧
    (∀ e, (∀ x, ¬ x ∈ e) → Formula.satisfies_orderedPairMem_iff(e, a, G)) ∧
    ∀ i j u v, Formula.satisfies_isSuccessor_iff(j, i) →
      Formula.satisfies_orderedPairMem_iff(i, u, G) → Formula.satisfies_orderedPairMem_iff(j, v, G) →
      Md_search_move_d(F, f, z, o, i, u, v)⟫

/-- 顺着给定的内部二进制实数读取实际状态列。 -/
theorem md_search_run_l (Z : M.Models ZFC) {ω D a F B z o f : M.Domain}
    (hω : M.IsOmega ω) (ad : M.mem a D) (df : M.IsDomainOf I D F)
    (child : ∀ s t, M.PairMember I s t F → Md_search_fork_d I D z o s t)
    (ff : M.IsSetFunctionFromTo I f ω B) (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) :
    ∃ G, Md_search_run_d I ω D a F f z o G := by
  let h := ZFC.models_zf_l Z
  let φ : UnarySchema (4+2) := {
    code := closedₛ md_search_move_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => F,fun _ => F⟩ : Env M 1).push f |>.push z |>.push o
  have sat i u v : φ.denote ((η.push i).push u) v ↔ Md_search_move_d I F f z o i u v :=
    readₛ md_search_move_sat_l I h.1 ..
  obtain ⟨G,g,g₀,gs⟩ := ZFC.indexed_choice_l I Z φ η hω ad (by
    intro i u iw ud
    obtain ⟨t,ut⟩ := (df u).mp ud
    obtain ⟨l,r,_,_,_,_,_,_,_,tl,ld,rd,_⟩ := child u t ut
    obtain ⟨v,vb,iv⟩ := ff.2.2 i iw
    exact ((bits v).mp vb).elim
      (fun vz => ⟨l,ld,(sat i u l).mpr ⟨t,l,r,v,ut,tl,iv,.inl ⟨vz,rfl⟩⟩⟩)
      (fun vo => ⟨r,rd,(sat i u r).mpr ⟨t,l,r,v,ut,tl,iv,.inr ⟨vo,rfl⟩⟩⟩))
  exact ⟨G,g,g₀,fun i j u v ij iu jv => (sat i u v).mp (gs i j u v ij iu jv)⟩

end PseudocompactMAD
