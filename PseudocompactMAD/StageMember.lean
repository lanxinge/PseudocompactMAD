import PseudocompactMAD.StagePiece

/-! # 只把一片或两片的并作为新实际成员登记 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_members_d (ω A E O : M.Domain) : Prop where
  ad : Co_ad_family0_d ω A
  infinite : ¬ Finite_d I ω A
  graph : M.IsSetFunction I O
  domain : M.IsDomainOf I A O
  row : ∀ a P, M.PairMember I a P O → M.MemberSubset P E ∧ Finite_d I ω P ∧
    (∃ e, M.mem e P) ∧ M.IsUnionOf a P
  covers : ∀ e, M.mem e E → ∃ a P, M.PairMember I a P O ∧ M.mem e P
  unique : ∀ e a b P Q, M.PairMember I a P O → M.PairMember I b Q O → M.mem e P → M.mem e Q → a = b

/-- 把所有临时片一次性并入一个实际成员，原所有者不变。 -/
theorem md_member_add_l (Z : M.Models ZFC) {ω A E O E' P : M.Domain}
    (hω : M.IsOmega ω) (m : Md_members_d I ω A E O)
    (ad : Co_ad_family0_d ω E') (u : M.IsUnionOfTwo E' E P) (fp : Finite_d I ω P)
    (nonempty : ∃ e, M.mem e P) (fresh : ∀ e, M.mem e P → ¬ M.mem e E) :
    ∃ a A' O', Md_members_d I ω A' E' O' ∧ M.IsUnionOf a P ∧ ¬ M.mem a A ∧
      (∀ x, M.mem x A' ↔ M.mem x A ∨ x = a) ∧ M.MemberSubset O O' ∧ M.PairMember I a P O' := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨a,aP⟩ := KP.exists_union K P
  have pE : M.MemberSubset P E' := fun e ep => (u e).mpr (.inr ep)
  have eE : M.MemberSubset E E' := fun e ee => (u e).mpr (.inl ee)
  have inf : Md_cof_d ω a := ⟨fun x xa => by
    obtain ⟨e,ep,xe⟩ := (aP x).mp xa
    exact (ad.1 e (pE e ep)).1 x xe,fun k kw => by
      obtain ⟨e,ep⟩ := nonempty
      exact ((ad.1 e (pE e ep)).2 k kw).imp fun x hx => ⟨(aP x).mpr ⟨e,ep,hx.1⟩,hx.2⟩⟩
  have orth : Md_orth_family_d ω A a := by
    intro b ba
    obtain ⟨Q,bQ⟩ := (m.domain b).mp ba
    obtain ⟨qe,qf,_,bU⟩ := m.row b Q bQ
    obtain ⟨k,kw,kQ⟩ := md_finite_meet_bound_l I Z hω qf (X := a) (by
      intro e eq
      obtain ⟨l,lw,lP⟩ := md_finite_meet_bound_l I Z hω fp (X := e) (fun f pf =>
        ad.2 e (eE e (qe e eq)) f (pE f pf) (fun ef => fresh f pf (ef ▸ qe e eq)))
      exact ⟨l,lw,fun x xa xe => ((aP x).mp xa).elim fun f hf => lP f hf.1 x xe hf.2⟩)
    exact ⟨k,kw,fun x xa xb => ((bU x).mp xb).elim fun e he => kQ e he.1 x xa he.2⟩
  have na := md_cof_orth_fresh_l K hω inf orth
  obtain ⟨A',ins⟩ := KP.exists_insert K A a
  obtain ⟨O',o,od,oo,read⟩ := md_fn_add_l I K m.graph m.domain na ins (y := P)
  have row : ∀ b Q, M.PairMember I b Q O' → M.MemberSubset Q E' ∧ Finite_d I ω Q ∧
      (∃ e, M.mem e Q) ∧ M.IsUnionOf b Q := by
    intro b Q bQ
    rcases (read b Q).mp bQ with old | ⟨rfl,rfl⟩
    · obtain ⟨sub,fin,ne,u⟩ := m.row b Q old
      exact ⟨fun e eq => eE e (sub e eq),fin,ne,u⟩
    · exact ⟨pE,fp,nonempty,aP⟩
  refine ⟨a,A',O',⟨md_ad_add_l m.ad inf orth ins,fun fin => m.infinite
    (ZF.finite_subset_l I h fin (fun x hx => (ins x).mpr (.inl hx))),o,od,row,?_,?_⟩,aP,na,ins,oo,
      (read a P).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro e ee
    rcases (u e).mp ee with old | new
    · obtain ⟨b,Q,bQ,eq⟩ := m.covers e old
      exact ⟨b,Q,(read b Q).mpr (.inl bQ),eq⟩
    · exact ⟨a,P,(read a P).mpr (.inr ⟨rfl,rfl⟩),new⟩
  · intro e x y U V xu yv eu ev
    rcases (read x U).mp xu with a₁ | ⟨rfl,rfl⟩ <;> rcases (read y V).mp yv with a₂ | ⟨rfl,rfl⟩
    · exact m.unique e x y U V a₁ a₂ eu ev
    · exact (fresh e ev ((m.row x U a₁).1 e eu)).elim
    · exact (fresh e eu ((m.row y V a₂).1 e ev)).elim
    · rfl

private set_predicate Md_owner_d / md_owner_m[𝒞] (O e a) in M using I :=
  ⟪∃ P, Formula.satisfies_orderedPairMem_iff(a, P, O) ∧ e ∈ P⟫

/-- 实际片到所有者的函数从所有者分解图实际反读。 -/
theorem md_owner_fn_l (h : M.Models ZF) {ω A E O : M.Domain} (m : Md_members_d I ω A E O) :
    ∃ G, M.IsSetFunctionFromTo I G E A ∧ ∀ e a, M.PairMember I e a G ↔
      M.mem e E ∧ Md_owner_d I O e a := by
  let φ : BinarySchema 1 := {code := closedₛ md_owner_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => O,fun _ => O⟩
  have sat e a : φ.denote η e a ↔ Md_owner_d I O e a := readₛ md_owner_sat_l I ..
  obtain ⟨G,g,r⟩ := ZF.exists_setFunctionFromTo_of_denote h I φ η (source := E) (target := A)
    (fun e ee => by
      obtain ⟨a,P,ap,ep⟩ := m.covers e ee
      exact ⟨a,(sat e a).mpr ⟨P,ap,ep⟩⟩)
    (fun e _ a b ea eb => by
      obtain ⟨P,ap,ep⟩ := (sat e a).mp ea
      obtain ⟨Q,bq,eq⟩ := (sat e b).mp eb
      exact m.unique e a b P Q ap bq ep eq)
    (fun e a _ ea => ((sat e a).mp ea).elim fun P h => (m.domain a).mpr ⟨P,h.1⟩)
  exact ⟨G,g,fun e a => (r e a).trans (and_congr_right fun _ => sat e a)⟩

/-- 实际成员数不超过实际片数，因而有可供贪心扫描的实际序数枚举。 -/
theorem md_members_enum_l (Z : M.Models ZFC) {ω A E O κ : M.Domain} (ok : M.IsOrdinal κ)
    (m : Md_members_d I ω A E O) (bound : M.CardinalLessOrEqual I E κ) :
    ∃ α G, M.IsOrdinal α ∧ M.IsSetBijectionFromTo I G α A := by
  let h := ZFC.models_zf_l Z
  obtain ⟨G,g,read⟩ := md_owner_fn_l I h m
  have onto : M.IsSetSurjectiveOnto I G E A := by
    intro a aa
    obtain ⟨P,ap⟩ := (m.domain a).mp aa
    obtain ⟨e,ep⟩ := (m.row a P ap).2.2.1
    have ee := (m.row a P ap).1 e ep
    exact ⟨e,ee,(read e a).mpr ⟨ee,P,ap,ep⟩⟩
  obtain ⟨α,F,ao,f⟩ := ZF.bounded_cardinal_l I h ok (md_le_trans_l I h (ZFC.surjection_bound_l I Z g onto) bound)
  exact ⟨α,F,ao.1,f⟩

private set_predicate Md_finite_union_prop_d / md_finite_union_prop_m[𝒞] (ω D) in M using I :=
  ⟪(∀ P ∈ D, Finite_d(ω, P)) → ∀ U, Formula.satisfies_isUnion_iff(U, D) → Finite_d(ω, U)⟫

theorem md_finite_union_family_l (h : M.Models ZF) {ω D U : M.Domain}
    (hω : M.IsOmega ω) (fin : Finite_d I ω D) (u : M.IsUnionOf U D)
    (pieces : ∀ P, M.mem P D → Finite_d I ω P) : Finite_d I ω U := by
  let K := ZF.modelsKP h
  let φ : UnarySchema 1 := {code := closedₛ md_finite_union_prop_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat D : φ.denote η D ↔ Md_finite_union_prop_d I ω D := readₛ md_finite_union_prop_sat_l I h.1 ..
  apply (sat D).mp (ZF.finite_ind_l I h hω φ η ?_ ?_ D fin) pieces U u
  · intro e ee
    exact (sat e).mpr (fun _ U u => ZF.finite_empty_l I h hω
      (fun x xu => ((u x).mp xu).elim fun p hp => ee p hp.1))
  · intro A a B _ ih ins
    apply (sat B).mpr
    intro all U u
    obtain ⟨S,s⟩ := KP.exists_union K A
    exact ZF.finite_union_l I h hω ((sat A).mp ih
      (fun p pa => all p ((ins p).mpr (.inl pa))) S s) (all a ((ins a).mpr (.inr rfl))) (by
      intro x
      constructor
      · rintro xu
        obtain ⟨p,pb,xp⟩ := (u x).mp xu
        exact ((ins p).mp pb).elim (fun pa => .inl ((s x).mpr ⟨p,pa,xp⟩)) (fun e => .inr (e ▸ xp))
      · rintro (xs | xa)
        · obtain ⟨p,pa,xp⟩ := (s x).mp xs
          exact (u x).mpr ⟨p,(ins p).mpr (.inl pa),xp⟩
        · exact (u x).mpr ⟨a,(ins a).mpr (.inr rfl),xa⟩)

theorem md_fin_image_l (h : M.Models ZF) {ω F A D : M.Domain}
    (hω : M.IsOmega ω) (f : M.IsSetFunction I F) (d : M.IsDomainOf I D F)
    (sub : M.MemberSubset A D) (fin : Finite_d I ω A) :
    ∃ B, Finite_d I ω B ∧ ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ M.PairMember I x y F := by
  obtain ⟨R,r⟩ := ZF.exists_restriction h I F A
  have dom := r.isDomainOf d sub
  have fn := r.isSetFunction f
  obtain ⟨B,b⟩ := ZF.exists_range_of_setFunction h I fn dom
  have fb : M.IsSetFunctionFromTo I R A B := ⟨fn,dom,fun x xa =>
    ((dom x).mp xa).imp fun y xy => ⟨(b y).mpr ⟨x,xy⟩,xy⟩⟩
  exact ⟨B,ZF.finite_image_l I h hω fin fb (fun y yb => ((b y).mp yb).imp fun x xy =>
    ⟨fb.input_mem_of_pairMember xy,xy⟩),fun y => (b y).trans (exists_congr fun x => r.2 x y)⟩

/-- 同一错误理想下，按所有者合并有限片族与展开有限成员族给出等价覆盖。 -/
theorem md_owner_cover_l (h : M.Models ZF) {ω A E O D Y : M.Domain}
    (hω : M.IsOmega ω) (m : Md_members_d I ω A E O) :
    Md_covered_d I ω D E Y ↔ Md_covered_d I ω D A Y := by
  let K := ZF.modelsKP h
  obtain ⟨G,g,gr⟩ := md_owner_fn_l I h m
  constructor
  · rintro ⟨H,Z,he,hf,zd,y⟩
    obtain ⟨V,vf,v⟩ := md_fin_image_l I h hω g.1 g.2.1 he hf
    refine ⟨V,Z,fun a av => ((v a).mp av).elim fun e h => g.output_mem_of_pairMember h.2,
      vf,zd,fun x xy => (y x xy).imp_right ?_⟩
    rintro ⟨e,eh,xe⟩
    obtain ⟨a,_,ea⟩ := g.2.2 e (he e eh)
    obtain ⟨_,P,ap,ep⟩ := (gr e a).mp ea
    exact ⟨a,(v a).mpr ⟨e,eh,ea⟩,((m.row a P ap).2.2.2 x).mpr ⟨e,ep,xe⟩⟩
  · rintro ⟨H,Z,ha,hf,zd,y⟩
    obtain ⟨V,vf,v⟩ := md_fin_image_l I h hω m.graph m.domain ha hf
    obtain ⟨W,w⟩ := KP.exists_union K V
    have members {P} (pv : M.mem P V) : M.MemberSubset P E ∧ Finite_d I ω P := by
      obtain ⟨a,_,ap⟩ := (v P).mp pv
      exact ⟨(m.row a P ap).1,(m.row a P ap).2.1⟩
    refine ⟨W,Z,fun e ew => ((w e).mp ew).elim fun P a => (members a.1).1 e a.2,
      md_finite_union_family_l I h hω vf w (fun P pv => (members pv).2),zd,fun x xy => (y x xy).imp_right ?_⟩
    rintro ⟨a,ah,xa⟩
    obtain ⟨P,ap⟩ := (m.domain a).mp (ha a ah)
    obtain ⟨e,ep,xe⟩ := ((m.row a P ap).2.2.2 x).mp xa
    exact ⟨e,(w e).mpr ⟨P,(v P).mpr ⟨a,ah,ap⟩,ep⟩,xe⟩

end PseudocompactMAD
