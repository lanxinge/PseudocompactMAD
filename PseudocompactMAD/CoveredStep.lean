import PseudocompactMAD.CoveredRows
import PseudocompactMAD.StageCode

/-! # 有限覆盖时处理一个剩余选择集 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_res_at_d / md_res_at_m[𝒞] (G n i x) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(n,f,G) ∧ Formula.satisfies_orderedPairMem_iff(i,x,f)⟫
private set_predicate Md_res_on_d / md_res_on_m[𝒞] (G J i x) in M using I :=
  ⟪∃ n ∈ J, Md_res_at_d(G,n,i,x)⟫

private theorem md_res_selector_l (h : M.Models ZF) {ω C H J A k G i : M.Domain}
    (c : Md_blocks_d I ω C) (aj : M.MemberSubset A J)
    (g : M.IsSetFunction I G) (dom : M.IsDomainOf I J G)
    (rows : ∀ n f, M.PairMember I n f G → Md_res_enum_d I C H n k f) (ik : M.mem i k) :
    ∃ X, Md_selector_d I ω C A X ∧ ∀ x, M.mem x X ↔ M.mem x ω ∧ Md_res_on_d I G A i x := by
  let φ : UnarySchema 3 := {code := closedₛ md_res_on_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => G,fun _ => G⟩ : Env M 1).push A |>.push i
  have sat x : φ.denote η x ↔ Md_res_on_d I G A i x := readₛ md_res_on_sat_l I ..
  obtain ⟨X,x⟩ := ZF.separation_exists_d h φ η ω
  have read y := (x y).trans (and_congr_right fun _ => sat y)
  have loc {n V y} (nv : M.PairMember I n V C) (yv : M.mem y V) (yx : M.mem y X) :
      M.mem n A ∧ Md_res_at_d I G n i y := by
    obtain ⟨_,m,ma,f,mf,iy⟩ := (read y).mp yx
    obtain ⟨W,L,mw,l,b,_⟩ := rows m f mf
    have yw := ((l y).mp (b.1.1.output_mem_of_pairMember iy)).1
    have e : n = m := Classical.byContradiction fun ne => c.disjoint n m V W ne nv mw y yv yw
    exact ⟨e.symm ▸ ma,f,e.symm ▸ mf,iy⟩
  refine ⟨X,⟨fun y yx => ((read y).mp yx).1,fun n nw V nv => ⟨?_,?_⟩⟩,read⟩
  · intro na
    obtain ⟨f,nf⟩ := (dom n).mp (aj n na)
    obtain ⟨W,L,nw',l,b,_⟩ := rows n f nf
    obtain ⟨y,yl,iy⟩ := b.1.1.2.2 i ik
    have yv : M.mem y V := c.graph.2 n W V nw' nv ▸ ((l y).mp yl).1
    refine ⟨y,yv,(read y).mpr ⟨(c.block n V nv).1 y yv,n,na,f,nf,iy⟩,fun z zv zx => ?_⟩
    obtain ⟨_,p,np,iz⟩ := loc nv zv zx
    exact b.1.1.1.2 i z y (g.2 n p f np nf ▸ iz) iy
  · exact fun na y yv yx => na (loc nv yv yx).1

private theorem md_hit_subseq_l (Z : M.Models ZFC) {ω C A W : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (a : M.MemberSubset A ω) (w : Md_cof_d ω W)
    (support : ∀ x, M.mem x W → ∃ n, M.mem n A ∧ ∃ V, M.PairMember I n V C ∧ M.mem x V) :
    ∃ B, Md_cof_d ω B ∧ ∀ n, M.mem n B ↔ M.mem n A ∧ Md_trace_d I C W n := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : UnarySchema 2 := {code := closedₛ md_trace_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => C,fun _ => C⟩ : Env M 1).push W
  have sat n : φ.denote η n ↔ Md_trace_d I C W n := readₛ md_trace_sat_l I ..
  obtain ⟨B,b⟩ := ZF.separation_exists_d h φ η A
  have read n := (b n).trans (and_congr_right fun _ => sat n)
  refine ⟨B,(md_cof_iff_l K hω (fun n nb => a n ((read n).mp nb).1)).mpr ?_,read⟩
  rintro ⟨k,kw,cut⟩
  obtain ⟨D,df,readD⟩ := md_finite_range_l I h hω kw c.graph c.domain
  obtain ⟨L,l⟩ := KP.exists_union K D
  have lf := md_finite_union_family_l I h hω df l (fun V vd => ((readD V).mp vd).elim fun n h =>
    (c.block n V h.2).2.1)
  have sub : M.MemberSubset W L := fun x xw => by
    obtain ⟨n,na,V,nv,xv⟩ := support x xw
    have nk := cut n ((read n).mpr ⟨na,V,x,nv,xv,xw⟩)
    exact (l x).mpr ⟨V,(readD V).mpr ⟨n,nk,nv⟩,xv⟩
  exact ((md_cof_iff_l K hω w.1).mp w) ((md_bdd_finite_l I h hω w.1).mpr
    (ZF.finite_subset_l I h lf sub))

theorem md_cof_covered_hit_l (Z : M.Models ZFC) {ω D A X : M.Domain}
    (hω : M.IsOmega ω) (cof : Md_cof_d ω X) (d : ∀ A, M.mem A D ↔ Md_bdd_d ω A)
    (cover : Md_covered_d I ω D A X) :
    ∃ e, M.mem e A ∧ Md_meet_cof_d ω X e := by
  let K := ZF.modelsKP (ZFC.models_zf_l Z)
  obtain ⟨P,Z₀,pa,pf,zd,cov⟩ := cover
  apply Classical.byContradiction
  intro miss
  obtain ⟨m,mw,meet⟩ := md_finite_meet_bound_l I Z hω pf (fun e ep =>
    Classical.byContradiction fun no => miss ⟨e,pa e ep,(md_meet_cof_iff_l K hω cof.1).mpr no⟩)
  obtain ⟨n,nw,zn⟩ := (d Z₀).mp zd
  obtain ⟨b,bw,mb,nb,_⟩ := md_omega_max_l K hω mw nw
  exact ((md_cof_iff_l K hω cof.1).mp cof) ⟨b,bw,fun x xx => (cov x xx).elim
    (fun xz => nb x (zn x xz)) (fun ⟨e,ep,xe⟩ => mb x (meet e ep x xx xe))⟩

/-- 现有成员截获无穷多选择点，或用普通逃逸加入一个成员。 -/
theorem md_covered_take_l (Z : M.Models ZFC) {ω κ χ c b B z o F U C H J k G i A : M.Domain}
    {s : Md_stage M} (cfg : Md_stage_cfg_d I ω κ χ c b B z o F U)
    (stage : Md_completed_d I ω κ c B z F s) (hit : Md_ord_hit_d I ω F) (cC : Md_blocks_d I ω C)
    (a : Md_cof_d ω A) (aj : M.MemberSubset A J)
    (g : M.IsSetFunction I G) (dom : M.IsDomainOf I J G)
    (rows : ∀ n f, M.PairMember I n f G → Md_res_enum_d I C H n k f) (ik : M.mem i k) :
    ∃ v e A', Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I s v ∧ v.active = s.active ∧ Md_cost_d I ω κ s.active s.T s.pool v.T v.pool ∧
      (v.A = s.A ∨ Md_insert_d s.A e v.A) ∧ M.mem e v.A ∧ M.MemberSubset A' A ∧ Md_cof_d ω A' ∧
      ∀ n, M.mem n A' → ∀ x, Md_res_at_d I G n i x → M.mem x e := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  obtain ⟨X,sel,x⟩ := md_res_selector_l I h cC aj g dom rows ik
  have cof := md_selector_cof_l I Z cfg.omega cC a sel
  have witness : ∃ v e W, Md_completed_d I ω κ c B z F v ∧ Md_stage_grow_d I s v ∧
      v.active = s.active ∧ Md_cost_d I ω κ s.active s.T s.pool v.T v.pool ∧ (v.A = s.A ∨ Md_insert_d s.A e v.A) ∧ M.mem e v.A ∧
      Md_cof_d ω W ∧ M.MemberSubset W X ∧ M.MemberSubset W e := by
    classical
    by_cases pos : Md_pos_d I ω s.E X
    · obtain ⟨r,v,ok,g,ins,_,inf,rx,d,cost⟩ := md_stage_plain_l I Z cfg stage hit sel.1 pos
      exact ⟨v,r,r,ok,g,d,cost,.inr ins,(ins r).mpr (.inr rfl),inf,rx,fun _ => id⟩
    · obtain ⟨D,_,d⟩ := md_bound_ideal_l h cfg.omega
      have covered := (md_owner_cover_l I h cfg.omega stage.members).mp (Classical.byContradiction fun none =>
        pos ((md_pos_covered_l I h (E := s.E) cfg.omega sel.1 d).mpr none))
      obtain ⟨e,ea,hit⟩ := md_cof_covered_hit_l I Z cfg.omega cof d covered
      obtain ⟨W,w⟩ := KP.intersection_exists_d K X e
      exact ⟨s,e,W,stage,md_stage_grow_refl_l I stage.cores.graph,rfl,md_cost_refl_l I h cfg.omega stage.live.table.graph,.inl rfl,ea,
        ⟨fun y yw => sel.1 y ((w y).mp yw).1,fun n nw => (hit n nw).imp fun y a => ⟨(w y).mpr ⟨a.1,a.2.1⟩,a.2.2⟩⟩,
        fun y yw => ((w y).mp yw).1,fun y yw => ((w y).mp yw).2⟩
  obtain ⟨v,e,W,ok,gr,d,cost,ins,ev,w,wx,we⟩ := witness
  obtain ⟨A',a',read⟩ := md_hit_subseq_l I Z cfg.omega cC a.1 w (fun y yw => by
    obtain ⟨_,n,na,f,nf,iy⟩ := (x y).mp (wx y yw)
    obtain ⟨V,L,nv,l,b,_⟩ := rows n f nf
    exact ⟨n,na,V,nv,((l y).mp (b.1.1.output_mem_of_pairMember iy)).1⟩)
  refine ⟨v,e,A',ok,gr,d,cost,ins,ev,fun n na => ((read n).mp na).1,a',fun n na y iy => ?_⟩
  obtain ⟨nm,V,z,nv,zv,zw⟩ := (read n).mp na
  obtain ⟨f,nf,iy⟩ := iy
  obtain ⟨V',L,nv',l,b,_⟩ := rows n f nf
  have yv : M.mem y V := cC.graph.2 n V' V nv' nv ▸ ((l y).mp (b.1.1.output_mem_of_pairMember iy)).1
  have yx := (x y).mpr ⟨(cC.block n V nv).1 y yv,n,nm,f,nf,iy⟩
  obtain ⟨t,tv,tx,uniq⟩ := (sel.2 n (a.1 n nm) V nv).1 nm
  exact ((uniq y yv yx).trans (uniq z zv (wx z zw)).symm).symm ▸ we z zw

end PseudocompactMAD
