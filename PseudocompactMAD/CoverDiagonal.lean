import PseudocompactMAD.EscapeCut

/-! # 界数以下的覆盖族与共尾对角选点 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Md_cover_edge_d / md_cover_edge_m[𝒞] (R g p) in M using I :=
  ⟪∃ n x b X, OrderedPairConvention.Interpretation.satisfies_code_iff(p,n,x) ∧
    Formula.satisfies_orderedPairMem_iff(n,b,g) ∧ b ∈ x ∧
    Formula.satisfies_orderedPairMem_iff(n,X,R) ∧ x ∈ X⟫

/-- 每个覆盖成员只与有限多行有无限交时，以共同截断取一列互异的点。 -/
private theorem md_cover_diag_l (Z : M.Models ZFC) {ω H R : M.Domain}
    (hω : M.IsOmega ω) (small : Md_lt_b_d I ω H)
    (r : M.IsSetFunction I R) (dom : M.IsDomainOf I ω R)
    (co : ∀ n X, M.PairMember I n X R → Md_cof_d ω X)
    (orth : ∀ a, M.mem a H → ∃ k, M.mem k ω ∧ ∀ n X, M.mem k n → M.PairMember I n X R → Md_orth_d ω X a) :
    ∃ Q, Md_cof_d ω Q ∧ Md_orth_family_d ω H Q := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨g,gg,sweep⟩ := md_row_sweep_l I Z hω small r
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I ω ω
  let φ : UnarySchema 2 := {code := closedₛ md_cover_edge_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push g
  have sat p : φ.denote η p ↔ Md_cover_edge_d I R g p := readₛ md_cover_edge_sat_l I ..
  obtain ⟨A,a⟩ := ZF.separation_exists_d h φ η P
  obtain ⟨F,Q,f,q,qc,read,inc⟩ := md_diagonal_l I Z hω (R := A) (by
    intro n nw c cw
    obtain ⟨b,bw,nb⟩ := gg.2.2 n nw
    obtain ⟨X,nX⟩ := (dom n).mp nw
    obtain ⟨d,dw,_,_,max⟩ := md_omega_max_l K hω bw cw
    obtain ⟨x,xX,dx⟩ := (co n X nX).2 d dw
    have xw := (co n X nX).1 x xX
    obtain ⟨bx,cx⟩ := max x xw dx
    obtain ⟨v,vp⟩ := I.total n x
    exact ⟨x,xw,cx,v,vp,(a v).mpr ⟨(p v).mpr ⟨n,nw,x,xw,vp⟩,(sat v).mpr ⟨n,x,b,X,vp,nb,bx,nX,xX⟩⟩⟩)
  refine ⟨Q,qc,fun e eh => ?_⟩
  obtain ⟨i,iw,ei⟩ := orth e eh
  obtain ⟨j,jw,ej⟩ := sweep e eh
  obtain ⟨k,kw,_,_,cut⟩ := md_omega_max_l K hω iw jw
  obtain ⟨l,kl,lw⟩ := hω.1.2 k kw
  obtain ⟨c,cw,lc⟩ := f.2.2 l lw
  refine ⟨c,cw,fun x xQ xe => ?_⟩
  obtain ⟨n,nx⟩ := (q x).mp xQ
  have nw := f.input_mem_of_pairMember nx
  classical
  by_cases kn : M.mem k n
  · obtain ⟨in',jn⟩ := cut n nw kn
    obtain ⟨p,px,pA⟩ := read n x nx
    obtain ⟨m,y,b,X,my,mb,by',mX,yX⟩ := (sat p).mp ((a p).mp pA).2
    obtain ⟨rfl,rfl⟩ := I.injective px my
    exact (md_nat_asymm_l K hω (qc.1 x xQ) by' (ej n X b jn mX mb (ei n X in' mX) x yX xe)).elim
  · exact inc n l x c (md_mem_succ_l K hω nw kw kl kn) nx lc

set_predicate Md_rank_image_d / md_rank_image_m[𝒞] (f A B) in M using I :=
  ⟪∀ y, y ∈ B ↔ ∃ x ∈ A, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

theorem md_rank_image_l (h : M.Models ZF) {f D A : M.Domain}
    (fn : M.IsSetFunction I f) (d : M.IsDomainOf I D f) (ad : M.MemberSubset A D) :
    ∃ B, Md_rank_image_d I f A B := by
  obtain ⟨g,r⟩ := ZF.exists_restriction h I f A
  obtain ⟨B,b⟩ := ZF.exists_range_of_setFunction h I (r.isSetFunction fn) (r.isDomainOf d ad)
  exact ⟨B,fun y => (b y).trans (exists_congr fun x => r.2 x y)⟩

theorem md_rank_image_eq_l (h : M.Models ZF) {f D T A B : M.Domain}
    (fn : M.IsSetInjectionFromTo I f D T) (ad : M.MemberSubset A D) (ab : Md_rank_image_d I f A B) :
    M.Equinumerous I A B := by
  obtain ⟨g,r⟩ := ZF.exists_restriction h I f A
  have dom := r.isDomainOf fn.1.2.1 ad
  refine ⟨g,⟨⟨r.isSetFunction fn.1.1,dom,fun x xa => ((dom x).mp xa).imp fun y xy =>
    ⟨(ab y).mpr ⟨x,xa,((r.2 x y).mp xy).2⟩,xy⟩⟩,
    fun x y a xa ya => fn.2 x y a ((r.2 x a).mp xa).2 ((r.2 y a).mp ya).2⟩,?_⟩
  intro y yb
  exact ((ab y).mp yb).imp fun x xA => ⟨xA.1,(r.2 x y).mpr xA⟩

theorem md_rank_inter_l {f D T A B X Y U V : M.Domain}
    (fn : M.IsSetInjectionFromTo I f D T) (u : Md_cell_d A B U) (v : Md_cell_d X Y V)
    (a : Md_rank_image_d I f A X) (b : Md_rank_image_d I f B Y) : Md_rank_image_d I f U V := by
  intro z
  constructor
  · intro zv
    obtain ⟨zx,zy⟩ := (v z).mp zv
    obtain ⟨i,ia,iz⟩ := (a z).mp zx
    obtain ⟨j,jb,jz⟩ := (b z).mp zy
    exact ⟨i,(u i).mpr ⟨ia,(fn.2 i j z iz jz).symm ▸ jb⟩,iz⟩
  · rintro ⟨i,iu,iz⟩
    obtain ⟨ia,ib⟩ := (u i).mp iu
    exact (v z).mpr ⟨(a z).mpr ⟨i,ia,iz⟩,(b z).mpr ⟨i,ib,iz⟩⟩

private set_predicate Md_rank_row_d / md_rank_row_m[𝒞] (f R n A) in M using I :=
  ⟪∃ X, Formula.satisfies_orderedPairMem_iff(n,X,R) ∧ Md_rank_image_d(f,X,A)⟫

private set_predicate Md_rank_pre_d / md_rank_pre_m[𝒞] (f Q x) in M using I :=
  ⟪∃ y ∈ Q, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫

/-- 任意可数底集上的覆盖对角。所有行及覆盖成员都沿同一张实际编号图送到 ω。 -/
theorem md_cover_rank_diag_l (Z : M.Models ZFC) {ω D f H R : M.Domain}
    (hω : M.IsOmega ω) (rank : M.IsSetBijectionFromTo I f D ω)
    (small : Md_lt_b_d I ω H) (hd : ∀ e, M.mem e H → M.MemberSubset e D)
    (r : M.IsDomainOf I ω R)
    (co : ∀ n X, M.PairMember I n X R → M.MemberSubset X D ∧ ¬ Finite_d I ω X)
    (orth : ∀ e, M.mem e H → ∃ k, M.mem k ω ∧ ∀ n X, M.mem k n → M.PairMember I n X R →
      ∃ J, Md_cell_d X e J ∧ Finite_d I ω J) :
    ∃ L, M.MemberSubset L D ∧ ¬ Finite_d I ω L ∧
      ∀ e, M.mem e H → ∃ J, Md_cell_d L e J ∧ Finite_d I ω J := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 1 := {code := closedₛ md_rank_image_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  have sat A B : φ.denote η A B ↔ Md_rank_image_d I f A B := readₛ md_rank_image_sat_l I ..
  obtain ⟨_,F,ff,rf⟩ := ZFC.collect_choice_l I Z φ η H (fun e eh =>
    (md_rank_image_l I h rank.1.1.1 rank.1.1.2.1 (hd e eh)).imp fun B b => (sat e B).mpr b)
  obtain ⟨E,e,eh⟩ := md_range_card_l I Z ff.1 ff.2.1
  let ψ : BinarySchema 2 := {code := closedₛ md_rank_row_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  have row n X : ψ.denote (η.push R) n X ↔ Md_rank_row_d I f R n X := readₛ md_rank_row_sat_l I ..
  obtain ⟨_,G,g,rg⟩ := ZFC.collect_choice_l I Z ψ (η.push R) ω (by
    intro n nw
    obtain ⟨X,nX⟩ := (r n).mp nw
    exact (md_rank_image_l I h rank.1.1.1 rank.1.1.2.1 (co n X nX).1).imp fun A a =>
      (row n A).mpr ⟨X,nX,a⟩)
  have im {X A} (a : Md_rank_image_d I f X A) : M.MemberSubset A ω :=
    fun y ya => ((a y).mp ya).elim fun _ xy => rank.1.1.output_mem_of_pairMember xy.2
  obtain ⟨Q,q,avoid⟩ := md_cover_diag_l I Z hω (md_lt_b_sub_l I h small eh) g.1 g.2.1 (by
    intro n A nA
    obtain ⟨X,nX,a⟩ := (row n A).mp (rg n A nA)
    refine (md_cof_iff_l K hω (im a)).mpr fun b => ?_
    obtain ⟨k,kw,ak⟩ := (md_bdd_finite_l I h hω (im a)).mp b
    exact (co n X nX).2 ⟨k,kw,md_le_trans_l I h
      ((md_rank_image_eq_l I h rank.1 (co n X nX).1 a).imp fun _ φ => φ.1) ak⟩) (by
    intro B be
    obtain ⟨e',eb⟩ := (e B).mp be
    have es := ff.input_mem_of_pairMember eb
    have b := (sat e' B).mp (rf e' B eb)
    obtain ⟨k,kw,cut⟩ := orth e' es
    refine ⟨k,kw,fun n A kn nA => ?_⟩
    obtain ⟨X,nX,a⟩ := (row n A).mp (rg n A nA)
    obtain ⟨J,j,jf⟩ := cut n X kn nX
    obtain ⟨V,v⟩ := KP.intersection_exists_d K A B
    have jv := md_rank_inter_l I rank.1 j v a b
    obtain ⟨l,lw,vl⟩ := (md_bdd_finite_l I h hω (im jv)).mpr
      (jf.elim fun k ⟨kw,jk⟩ => ⟨k,kw,md_le_trans_l I h
        (((md_rank_image_eq_l I h rank.1 (fun x xj => (co n X nX).1 x ((j x).mp xj).1) jv).symm h I).imp fun _ φ => φ.1) jk⟩)
    exact ⟨l,lw,fun x xa xb => vl x ((v x).mpr ⟨xa,xb⟩)⟩)
  let χ : UnarySchema 2 := {code := closedₛ md_rank_pre_m 𝒞 (.bound 2) (.bound 1) .newest}
  have pre x : χ.denote (η.push Q) x ↔ Md_rank_pre_d I f Q x := readₛ md_rank_pre_sat_l I ..
  obtain ⟨L,l⟩ := ZF.separation_exists_d h χ (η.push Q) D
  have ld : M.MemberSubset L D := fun x xl => ((l x).mp xl).1
  have lq : Md_rank_image_d I f L Q := by
    intro y
    constructor
    · intro yq
      obtain ⟨x,xd,xy⟩ := rank.2 y (q.1 y yq)
      exact ⟨x,(l x).mpr ⟨xd,(pre x).mpr ⟨y,yq,xy⟩⟩,xy⟩
    · rintro ⟨x,xl,xy⟩
      obtain ⟨z,zq,xz⟩ := (pre x).mp ((l x).mp xl).2
      exact rank.1.1.1.2 x z y xz xy ▸ zq
  refine ⟨L,ld,fun ⟨k,kw,lk⟩ => (md_cof_iff_l K hω q.1).mp q
    ((md_bdd_finite_l I h hω q.1).mpr ⟨k,kw,md_le_trans_l I h
      (((md_rank_image_eq_l I h rank.1 ld lq).symm h I).imp fun _ φ => φ.1) lk⟩),fun e' es => ?_⟩
  obtain ⟨B,_,eb⟩ := ff.2.2 e' es
  have b := (sat e' B).mp (rf e' B eb)
  obtain ⟨J,j⟩ := KP.intersection_exists_d K L e'
  obtain ⟨V,v⟩ := KP.intersection_exists_d K Q B
  obtain ⟨k,kw,cut⟩ := avoid B ((e B).mpr ⟨e',eb⟩)
  have jv := md_rank_inter_l I rank.1 j v lq b
  exact ⟨J,j,k,kw,md_le_trans_l I h
    ((md_rank_image_eq_l I h rank.1 (fun x xj => ld x ((j x).mp xj).1) jv).imp fun _ φ => φ.1)
    (ZF.exists_inclusionInjection h I (fun x xv => cut x ((v x).mp xv).1 ((v x).mp xv).2))⟩

end PseudocompactMAD
