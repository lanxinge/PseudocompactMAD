import PseudocompactMAD.Core

/-! # 沿实际序数枚举贪心初始化新核心 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_seen_at_d / md_seen_at_m[𝒞] (F x i) in M using I :=
  ⟪∃ L, Formula.satisfies_orderedPairMem_iff(i, L, F) ∧ x ∈ L⟫
private set_predicate Md_seen_d / md_seen_m[𝒞] (F x) in M using I :=
  ⟪∃ i, Md_seen_at_d(F, x, i)⟫
private set_predicate Md_core_past_d / md_core_past_m[𝒞] (A F L) in M using I :=
  ⟪∀ x, x ∈ L ↔ x ∈ A ∧ Md_seen_d(F, x)⟫

private set_predicate Md_scan_step_d / md_scan_step_m[𝒞] (ω C J A G F L) in M using I :=
  ⟪∃ P i, Md_core_past_d(A, F, P) ∧ Formula.satisfies_isDomain_iff(i, F) ∧
    ((∃ a, Formula.satisfies_orderedPairMem_iff(i, a, G) ∧ Md_core_test_d(ω, C, J, P, a, L)) ∨
      (¬ ∃ a, Formula.satisfies_orderedPairMem_iff(i, a, G)) ∧ Formula.satisfies_extensionalEq_iff_eq(L, P))⟫

private set_predicate Md_scan_good_d / md_scan_good_m[𝒞] (ω C J F i) in M using I :=
  ⟪∀ j ∈ i, ∀ L, Formula.satisfies_orderedPairMem_iff(j, L, F) → Md_sfip_d(ω, C, J, L)⟫

private theorem md_core_past_l (h : M.Models ZF) (A F : M.Domain) :
    ∃ P, Md_core_past_d I A F P := by
  let φ : UnarySchema 1 := {code := closedₛ md_seen_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat x : φ.denote η x ↔ Md_seen_d I F x := readₛ md_seen_sat_l I ..
  obtain ⟨P,p⟩ := ZF.separation_exists_d h φ η A
  exact ⟨P,fun x => (p x).trans (and_congr_right fun _ => sat x)⟩

/-- 任一有限测试所用的阶段有最大值，故递增核心的并仍有强有限交。 -/
private theorem md_core_chain_sfip_l (Z : M.Models ZFC) {ω C J F P α : M.Domain}
    (hω : M.IsOmega ω) (j : Md_cof_d ω J) (o : M.IsOrdinal α)
    (sub : ∀ x, M.mem x P → ∃ i, M.mem i α ∧ Md_seen_at_d I F x i)
    (mono : ∀ i k L W, M.mem i k → M.mem k α → M.PairMember I i L F → M.PairMember I k W F → M.MemberSubset L W)
    (f : M.IsSetFunction I F) (good : Md_scan_good_d I ω C J F α) :
    Md_sfip_d I ω C J P := by
  let h := ZFC.models_zf_l Z
  classical
  intro Q qp qf b bw
  by_cases hit : ∃ x, M.mem x Q
  · let φ : BinarySchema 1 := {code := closedₛ md_seen_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    let η : Env M 1 := ⟨fun _ => F,fun _ => F⟩
    have sat x i : φ.denote η x i ↔ Md_seen_at_d I F x i := readₛ md_seen_at_sat_l I ..
    obtain ⟨G,g,hg⟩ := ZFC.uniformize_formula_l I Z φ η (X := Q) (Y := α)
      (fun x xq => (sub x (qp x xq)).imp fun i h => ⟨h.1,(sat x i).mpr h.2⟩)
    obtain ⟨D,d⟩ := ZF.exists_range_of_setFunction h I g.1 g.2.1
    have ga : M.IsSetFunctionFromTo I G Q D := ⟨g.1,g.2.1,fun x xq =>
      (g.2.2 x xq).imp fun i h => ⟨(d i).mpr ⟨x,h.2⟩,h.2⟩⟩
    have df := ZF.finite_image_l I h hω qf ga (fun i id => ((d i).mp id).imp fun x xi =>
      ⟨g.input_mem_of_pairMember xi,xi⟩)
    have da : M.MemberSubset D α := fun i id => ((d i).mp id).elim fun x xi => g.output_mem_of_pairMember xi
    obtain ⟨x,xq⟩ := hit
    obtain ⟨i,_,xi⟩ := g.2.2 x xq
    obtain ⟨m,md,top⟩ := ZF.finite_max_l I h hω o df da ⟨i,(d i).mpr ⟨x,xi⟩⟩
    obtain ⟨y,ym⟩ := (d m).mp md
    obtain ⟨L,ml,yl⟩ := (sat y m).mp (hg y m ym)
    refine good m (da m md) L ml Q (fun t tq => ?_) qf b bw
    obtain ⟨i,_,ti⟩ := g.2.2 t tq
    obtain ⟨W,iw,tw⟩ := (sat t i).mp (hg t i ti)
    rcases top i ((d i).mpr ⟨t,ti⟩) with im | eq
    · exact mono i m W L im (da m md) iw ml t tw
    · subst i
      exact f.2 m W L iw ml ▸ tw
  · obtain ⟨n,nj,bn⟩ := j.2 b bw
    exact ⟨n,nj,bn,fun x xq => (hit ⟨x,xq⟩).elim⟩

/-- 用记录每一轮真实贪心测试的超限序列初始化核心。 -/
theorem md_core_scan_l (Z : M.Models ZFC) {ω C J A α G : M.Domain}
    (hω : M.IsOmega ω) (j : Md_cof_d ω J) (o : M.IsOrdinal α)
    (g : M.IsSetBijectionFromTo I G α A) : ∃ K, Md_core_d I ω C J A K := by
  let h := ZFC.models_zf_l Z
  let Kp := ZF.modelsKP h
  let φ : BinarySchema 5 := {
    code := closedₛ md_scan_step_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push J |>.push A |>.push G
  have sat F L : φ.denote η F L ↔ Md_scan_step_d I ω C J A G F L := readₛ md_scan_step_sat_l I h.1 ..
  have fn : M.IsClassFunctionOnTransfiniteSequences I (φ.denote η) := by
    classical
    intro F ⟨i,_,_,dom⟩
    obtain ⟨P,p⟩ := md_core_past_l I h A F
    have same {Q k} (q : Md_core_past_d I A F Q) (fk : M.IsDomainOf I k F) :
        Q = P ∧ k = i :=
      ⟨h.1.eq_of_same_members Q P (fun x => (q x).trans (p x).symm),md_fn_domain_eq_l I h.1 fk dom⟩
    by_cases live : ∃ a, M.PairMember I i a G
    · obtain ⟨a,ia⟩ := live
      obtain ⟨L,l,unique⟩ := md_core_choose_l I Kp ω C J P a
      refine ⟨L,(sat F L).mpr ⟨P,i,p,dom,.inl ⟨a,ia,l⟩⟩,fun W fw => ?_⟩
      obtain ⟨Q,k,q,dk,out⟩ := (sat F W).mp fw
      obtain ⟨qP,ki⟩ := same q dk
      subst Q
      subst k
      exact out.elim (fun ⟨b,ib,t⟩ => unique W (g.1.1.1.2 i b a ib ia ▸ t)) (fun e => (e.1 ⟨a,ia⟩).elim)
    · refine ⟨P,(sat F P).mpr ⟨P,i,p,dom,.inr ⟨live,rfl⟩⟩,fun W fw => ?_⟩
      obtain ⟨Q,k,q,dk,out⟩ := (sat F W).mp fw
      obtain ⟨qP,ki⟩ := same q dk
      subst Q
      subst k
      exact out.elim (fun ⟨b,ib,_⟩ => (live ⟨b,ib⟩).elim) And.right
  obtain ⟨F,f⟩ := ZF.recursiveSequence_exists h I η φ fn o
  have visit {i L} (ia : M.mem i α) (il : M.PairMember I i L F) :
      ∃ P a, M.PairMember I i a G ∧ Md_core_test_d I ω C J P a L ∧
        ∀ x, M.mem x P ↔ M.mem x A ∧ ∃ j, M.mem j i ∧ Md_seen_at_d I F x j := by
    obtain ⟨R,r,rl⟩ := f.2 i ia L il
    obtain ⟨P,k,p,d,step⟩ := (sat R L).mp rl
    have eq := md_fn_domain_eq_l I h.1 d (r.isDomainOf f.1.2.2 (o.transitive i ia))
    subst k
    obtain ⟨a,_,ia⟩ := g.1.1.2.2 i ia
    obtain ⟨a,ia,t⟩ := step.resolve_right (fun h => h.1 ⟨a,ia⟩)
    refine ⟨P,a,ia,t,fun x => (p x).trans (and_congr_right fun _ => ?_)⟩
    constructor
    · rintro ⟨j,W,jw,xw⟩
      exact ⟨j,((r.2 j W).mp jw).1,W,((r.2 j W).mp jw).2,xw⟩
    · rintro ⟨j,ji,W,jw,xw⟩
      exact ⟨j,W,(r.2 j W).mpr ⟨ji,jw⟩,xw⟩
  have sub {i L} (il : M.PairMember I i L F) : M.MemberSubset L A := by
    obtain ⟨P,a,ia,t,r⟩ := visit ((f.1.2.2 i).mpr ⟨L,il⟩) il
    exact fun x xl => t.elim (fun a' => ((a'.1 x).mp xl).elim
      (fun p => ((r x).mp p).1) (fun e => e.symm ▸ g.1.1.output_mem_of_pairMember ia))
      (fun a' => ((r x).mp (a'.1 ▸ xl)).1)
  have mono {i k L W} (ik : M.mem i k) (il : M.PairMember I i L F) (kw : M.PairMember I k W F) :
      M.MemberSubset L W := by
    obtain ⟨P,a,ka,t,r⟩ := visit ((f.1.2.2 k).mpr ⟨W,kw⟩) kw
    exact fun x xl => md_core_test_sub_l I t x ((r x).mpr ⟨sub il x xl,i,ik,L,il,xl⟩)
  have valid : Md_scan_good_d I ω C J F α := by
    let ψ : UnarySchema 4 := {code := closedₛ md_scan_good_m 𝒞 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    let ξ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C |>.push J |>.push F
    have read i : ψ.denote ξ i ↔ Md_scan_good_d I ω C J F i := readₛ md_scan_good_sat_l I h.1 ..
    apply o.inductionWithin (Md_scan_good_d I ω C J F)
    · obtain ⟨S,s⟩ := ZF.separation_exists_d h ψ.neg ξ α
      exact ⟨S,fun i => (s i).trans (and_congr_right fun _ => not_congr (read i))⟩
    · intro i oi iα ih k ki L kl
      obtain ⟨P,a,ka,t,r⟩ := visit ((f.1.2.2 k).mpr ⟨L,kl⟩) kl
      rcases t with ⟨_,l⟩ | ⟨rfl,ng⟩
      · exact l
      · exact md_core_chain_sfip_l I Z hω j (oi.mem ki) (fun x xp => ((r x).mp xp).2)
          (fun a b S T ab _ as bt => mono ab as bt) f.1.2.1 (ih k ki)
  obtain ⟨K,past⟩ := md_core_past_l I h A F
  have read x (xk : M.mem x K) := ((past x).mp xk).2
  refine ⟨K,fun x xk => ((past x).mp xk).1,md_core_chain_sfip_l I Z hω j o (fun x xk => ?_)
    (fun i j L W ij _ il jw => mono ij il jw) f.1.2.1 valid,?_⟩
  · obtain ⟨i,L,il,xl⟩ := read x xk
    exact ⟨i,(f.1.2.2 i).mpr ⟨L,il⟩,L,il,xl⟩
  · intro a aa ak
    obtain ⟨i,ia,ia'⟩ := g.2 a aa
    obtain ⟨L,il⟩ := (f.1.2.2 i).mp ia
    obtain ⟨P,b,ib,t,r⟩ := visit ia il
    have e := g.1.1.1.2 i b a ib ia'
    subst b
    have pk : M.MemberSubset P K := fun x xp => (past x).mpr ⟨((r x).mp xp).1,
      ((r x).mp xp).2.imp fun _ h => h.2⟩
    rcases t with ⟨ins,_⟩ | ⟨_,ng⟩
    · exact (ak ((past a).mpr ⟨aa,i,L,il,(ins a).mpr (.inr rfl)⟩)).elim
    · exact md_reject_mono_l I pk (md_core_reject_l I h ng)

end PseudocompactMAD
