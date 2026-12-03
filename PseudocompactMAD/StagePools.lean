import PseudocompactMAD.StageSplit

/-! # 整个活动候补表的同步淘汰 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_incomp_d / md_incomp_m (p q) in M :=
  ⟪¬ (p ⊆ q ∨ q ⊆ p)⟫

set_predicate Md_pool_code_d / md_pool_code_m[𝒞] (a J ρ L V) in M using I :=
  ⟪∃ b c, OrderedPairConvention.Interpretation.satisfies_code_iff(a, J, b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(b, ρ, c) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(c, L, V)⟫

structure Md_pool_d (ω κ c B z T G E C J ρ L V : M.Domain) : Prop where
  blocks : Md_blocks_d I ω C
  indices : Md_cof_d ω J
  length : M.mem ρ κ
  limit : M.IsLimitOrdinal ρ
  frontier : Md_frontier_d I T L ρ B
  size : M.Equinumerous I L c
  graph : M.IsSetFunction I V
  domain : M.IsDomainOf I L V
  branch : ∀ l r, M.PairMember I l r V →
    Md_selector_d I ω C J r ∧ Md_old_label_d I ω z r l G ∧ Md_orth_family_d ω E r

structure Md_table_d (ω κ c B z T G E D R : M.Domain) : Prop where
  graph : M.IsSetFunction I R
  domain : M.IsDomainOf I D R
  pool : ∀ C a, M.PairMember I C a R → ∃ J ρ L V,
    Md_pool_code_d I a J ρ L V ∧ Md_pool_d I ω κ c B z T G E C J ρ L V
  cross : ∀ C C' a a' J ρ L V J' ρ' L' V' l l' r r', C ≠ C' →
    M.PairMember I C a R → M.PairMember I C' a' R →
    Md_pool_code_d I a J ρ L V → Md_pool_code_d I a' J' ρ' L' V' →
    M.PairMember I l r V → M.PairMember I l' r' V' → Md_orth_d ω r r'

theorem md_pool_code_eq_l {a J ρ L V J' ρ' L' V' : M.Domain}
    (h : Md_pool_code_d I a J ρ L V) (g : Md_pool_code_d I a J' ρ' L' V') :
    J = J' ∧ ρ = ρ' ∧ L = L' ∧ V = V' := by
  obtain ⟨b,c,ab,bc,cv⟩ := h
  obtain ⟨b',c',ab',bc',cv'⟩ := g
  obtain ⟨e,rfl⟩ := I.injective ab ab'
  obtain ⟨f,rfl⟩ := I.injective bc bc'
  exact ⟨e,f,I.injective cv cv'⟩

theorem md_pool_code_exists_l (J ρ L V : M.Domain) : ∃ a, Md_pool_code_d I a J ρ L V := by
  obtain ⟨c,cv⟩ := I.total L V
  obtain ⟨b,bc⟩ := I.total ρ c
  obtain ⟨a,ab⟩ := I.total J b
  exact ⟨a,b,c,ab,bc,cv⟩

theorem md_incomp_orth_l (h : M.Models ZF) {ω κ B z o S α β p q P Q : M.Domain}
    (hω : M.IsOmega ω) (ko : M.IsOrdinal κ) (ak : M.mem α κ) (bk : M.mem β κ)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (s : M.IsSetFunction I S)
    (pf : M.IsSetFunctionFromTo I p α B) (qf : M.IsSetFunctionFromTo I q β B) (no : Md_incomp_d p q)
    (pc : Md_old_label_d I ω z P p S) (qc : Md_old_label_d I ω z Q q S) : Md_orth_d ω P Q := by
  rcases ko.wellOrder.linear.compare α ak β bk with eq | ab | ba
  · exact md_label_orth_l I h hω (ko.mem ak) (fun x => (eq x).mp) bits s pf qf (fun e => no (.inl e)) pc qc
  · exact md_label_orth_l I h hω (ko.mem ak) ((ko.mem bk).transitive α ab) bits s pf qf (fun e => no (.inl e)) pc qc
  · exact md_orth_symm_l (md_label_orth_l I h hω (ko.mem bk) ((ko.mem ak).transitive β ba) bits s qf pf
      (fun e => no (.inr e)) qc pc)

private theorem md_remove_one_size_l (h : M.Models ZF) {ω c L L' : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (size : M.Equinumerous I L c)
    (sub : M.MemberSubset L' L) (one : ∀ p q, M.mem p L → M.mem q L → ¬ M.mem p L' → ¬ M.mem q L' → p = q) :
    M.Equinumerous I L' c := by
  let K := ZF.modelsKP h
  have le := md_le_trans_l I h (ZF.exists_inclusionInjection h I sub) (size.imp fun _ f => f.1)
  apply Classical.byContradiction
  intro no
  obtain ⟨A,a⟩ := KP.difference_exists_d K L' L
  have fin : Finite_d I ω A := by
    classical
    by_cases hit : ∃ p, M.mem p A
    · obtain ⟨p,pa⟩ := hit
      obtain ⟨e,ze,ew⟩ := hω.1.1
      exact ZF.finite_insert_l I h hω (ZF.finite_empty_l I h hω ze)
        (fun q => ⟨fun qa => .inr (one q p ((a q).mp qa).1 ((a p).mp pa).1 ((a q).mp qa).2 ((a p).mp pa).2),
          fun x => x.elim (fun qe => (ze q qe).elim) (fun eq => eq.symm ▸ pa)⟩)
    · exact ZF.finite_empty_l I h hω fun p pa => hit ⟨p,pa⟩
  have union : M.IsUnionOfTwo L L' A := fun p => ⟨fun lp =>
    (Classical.em (M.mem p L')).elim Or.inl (fun np => .inr ((a p).mpr ⟨lp,np⟩)),
    fun m => m.elim (sub p) (fun m => ((a p).mp m).1)⟩
  exact (md_less_union_l I h hω cc ⟨le,no⟩
    (md_small_by_l I h cc.1 cc.2 (ZF.finite_countable_l I h hω fin)) union).2 size

private set_predicate Md_prune_data_d / md_prune_data_m[𝒞] (R ν C b) in M using I :=
  ⟪∃ a J ρ L V L' V', Formula.satisfies_orderedPairMem_iff(C, a, R) ∧ Md_pool_code_d(a, J, ρ, L, V) ∧
    Md_pool_code_d(b, J, ρ, L', V') ∧ (∀ p, p ∈ L' ↔ p ∈ L ∧ Md_incomp_d(p, ν)) ∧
    Formula.satisfies_isRestriction_iff(V', V, L')⟫

/-- 每张候补图实际限制到与新全标签不相容的分支，所有旧指标域保持原样。 -/
theorem md_table_prune_l (Z : M.Models ZFC) {ω κ c B z o T G E D R W H S β ν P : M.Domain}
    (hω : M.IsOmega ω) (ko : M.IsOrdinal κ) (cc : M.IsUncountableCardinal I ω c)
    (a : Md_table_d I ω κ c B z T G E D R)
    (tw : M.MemberSubset T W) (new : ∀ p, M.mem p W → ¬ M.mem p T → ¬ Md_incomp_d p ν)
    (gh : M.MemberSubset G H) (gs : M.MemberSubset G S) (sf : M.IsSetFunction I S)
    (bk : M.mem β κ) (nv : M.IsSetFunctionFromTo I ν β B) (nt : ¬ M.mem ν T)
    (bits : ∀ b, M.mem b B ↔ b = z ∨ b = o) (pc : Md_old_label_d I ω z P ν S) :
    ∃ R', Md_table_d I ω κ c B z W H E D R' ∧
      (∀ C b, M.PairMember I C b R' → Md_prune_data_d I R ν C b) ∧
      ∀ C b J ρ L V l r, M.PairMember I C b R' → Md_pool_code_d I b J ρ L V →
        M.PairMember I l r V → Md_orth_d ω P r := by
  let h := ZFC.models_zf_l Z
  let K := ZF.modelsKP h
  let φ : BinarySchema 2 := {code := closedₛ md_prune_data_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push ν
  have sat C b : φ.denote η C b ↔ Md_prune_data_d I R ν C b := readₛ md_prune_data_sat_l I ..
  obtain ⟨_,R',f,ff⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro C cd
    obtain ⟨a,ca⟩ := (a.domain C).mp cd
    obtain ⟨J,ρ,L,V,code,pool⟩ := (‹Md_table_d I ω κ c B z T G E D R›).pool C a ca
    let ψ : UnarySchema 1 := {code := closedₛ md_incomp_m .newest (.bound 1)}
    let ξ : Env M 1 := ⟨fun _ => ν,fun _ => ν⟩
    have read p : ψ.denote ξ p ↔ Md_incomp_d p ν := readₛ md_incomp_sat_l ..
    obtain ⟨L',l⟩ := ZF.separation_exists_d h ψ ξ L
    obtain ⟨V',v⟩ := ZF.exists_restriction h I V L'
    obtain ⟨b,bv⟩ := md_pool_code_exists_l I J ρ L' V'
    exact ⟨b,(sat C b).mpr ⟨a,J,ρ,L,V,L',V',ca,code,bv,fun p => (l p).trans
      (and_congr_right fun _ => read p),v⟩⟩)
  have back C b (cb : M.PairMember I C b R') := (sat C b).mp (ff C b cb)
  refine ⟨R',⟨f.1,f.2.1,?_,?_⟩,back,?_⟩
  · intro C b cb
    obtain ⟨a',J,ρ,L,V,L',V',ca,code,bv,l,v⟩ := back C b cb
    obtain ⟨J',ρ',Y,U,cd,p⟩ := a.pool C a' ca
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I code cd
    have sub : M.MemberSubset L' L := fun x xx => ((l x).mp xx).1
    have size := md_remove_one_size_l I h hω cc p.size sub (fun x y xl yl nx ny => by
      classical
      have comp {p} (pl : M.mem p L) (np : ¬ M.mem p L') : M.MemberSubset ν p ∨ M.MemberSubset p ν :=
        Classical.byContradiction fun no => np ((l p).mpr ⟨pl,fun e => no (e.elim Or.inr Or.inl)⟩)
      exact md_retire_one_l I K p.frontier p.limit.1 (ko.mem bk) nv nt x y xl yl (comp xl nx) (comp yl ny))
    refine ⟨J,ρ,L',V',bv,p.blocks,p.indices,p.length,p.limit,⟨fun l ll => p.frontier.label l (sub l ll),
      fun x xl xw => ?_,fun x xl α ar q qx => tw q (p.frontier.initial x (sub x xl) α ar q qx)⟩,
      size,v.isSetFunction p.graph,v.isDomainOf p.domain sub,?_⟩
    · exact (new x xw (p.frontier.outside x (sub x xl))) ((l x).mp xl).2
    · intro x r xr
      obtain ⟨sel,carry,ort⟩ := p.branch x r ((v.2 x r).mp xr).2
      exact ⟨sel,md_carry_mono_l I gh carry,ort⟩
  · intro C C' b b' J ρ Y U J' ρ' Y' U' l l' r r' ne cb cb' bu bu' lr lr'
    obtain ⟨d,A,α,L,V,Y₀,U₀,cd,dv,bv,_,u⟩ := back C b cb
    obtain ⟨d',A',α',L',V',Y₁,U₁,cd',dv',bv',_,u'⟩ := back C' b' cb'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I bu bv
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I bu' bv'
    exact a.cross C C' d d' J ρ L V J' ρ' L' V' l l' r r' ne cd cd' dv dv'
      ((u.2 l r).mp lr).2 ((u'.2 l' r').mp lr').2
  · intro C b J ρ Y U l r cb bu lr
    obtain ⟨d,A,α,L,V,Y₀,U₀,cd,dv,bv,read,u⟩ := back C b cb
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I bu bv
    obtain ⟨A',α',L',V',q,p⟩ := a.pool C d cd
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I dv q
    obtain ⟨ly,lv⟩ := (u.2 l r).mp lr
    obtain ⟨ll,no⟩ := (read l).mp ly
    exact md_incomp_orth_l I h hω ko bk p.length bits sf nv (p.frontier.label l ll)
      (fun e => no (e.elim Or.inr Or.inl)) pc (md_carry_mono_l I gs (p.branch l r lv).2.1)

set_predicate Md_index_at_d / md_index_at_m[𝒞] (R C J) in M using I :=
  ⟪∃ a ρ L V, Formula.satisfies_orderedPairMem_iff(C, a, R) ∧ Md_pool_code_d(a, J, ρ, L, V)⟫

set_predicate Md_keep_indices_d / md_keep_indices_m[𝒞] (D R R') in M using I :=
  ⟪∀ C ∈ D, ∀ J, Md_index_at_d(R, C, J) ↔ Md_index_at_d(R', C, J)⟫

theorem md_index_eq_l {R C J J' : M.Domain} (f : M.IsSetFunction I R)
    (r : Md_index_at_d I R C J) (r' : Md_index_at_d I R C J') : J = J' := by
  obtain ⟨a,_,_,_,ca,code⟩ := r
  obtain ⟨b,_,_,_,cb,code'⟩ := r'
  have ab := f.2 C a b ca cb
  exact (md_pool_code_eq_l I (ab ▸ code) code').1

theorem md_index_mono_l {R R' C J : M.Domain} (sub : M.MemberSubset R R')
    (j : Md_index_at_d I R C J) : Md_index_at_d I R' C J := by
  obtain ⟨a,ρ,L,V,ca,code⟩ := j
  exact ⟨a,ρ,L,V,md_pair_mono_l I sub ca,code⟩

theorem md_pruned_indices_l {ω κ c B z T G E D R R' ν : M.Domain}
    (t : Md_table_d I ω κ c B z T G E D R) (d : M.IsDomainOf I D R')
    (back : ∀ C a, M.PairMember I C a R' → Md_prune_data_d I R ν C a) :
    Md_keep_indices_d I D R R' := by
  intro C cd J
  have recover {a} (ca : M.PairMember I C a R') :
      ∃ k, Md_index_at_d I R C k ∧ ∃ ρ L V, Md_pool_code_d I a k ρ L V := by
    obtain ⟨b,k,ρ,L,V,L',V',cb,bs,as,_,_⟩ := back C a ca
    exact ⟨k,⟨b,ρ,L,V,cb,bs⟩,ρ,L',V',as⟩
  refine ⟨fun old => ?_,fun new => ?_⟩
  · obtain ⟨a,ca⟩ := (d C).mp cd
    obtain ⟨k,o,ρ,L,V,code⟩ := recover ca
    exact md_index_eq_l I t.graph o old ▸ (show Md_index_at_d I R' C k from ⟨a,ρ,L,V,ca,code⟩)
  · obtain ⟨a,ρ,L,V,ca,code⟩ := new
    obtain ⟨k,old,_,_,_,other⟩ := recover ca
    exact (md_pool_code_eq_l I other code).1 ▸ old

set_predicate Md_choice_at_d / md_choice_at_m[𝒞] (R C l r) in M using I :=
  ⟪∃ a J ρ L V, Formula.satisfies_orderedPairMem_iff(C,a,R) ∧ Md_pool_code_d(a,J,ρ,L,V) ∧
    Formula.satisfies_orderedPairMem_iff(l,r,V)⟫

set_predicate Md_keep_choices_d / md_keep_choices_m[𝒞] (D R R') in M using I :=
  ⟪∀ C ∈ D, ∀ l r, Md_choice_at_d(R',C,l,r) → Md_choice_at_d(R,C,l,r)⟫

theorem md_pruned_choices_l {D R R' ν : M.Domain}
    (back : ∀ C a, M.PairMember I C a R' → Md_prune_data_d I R ν C a) :
    Md_keep_choices_d I D R R' := by
  rintro C _ l r ⟨a,J,ρ,L,V,ca,code,lr⟩
  obtain ⟨t,j,α,K,W,L',V',ct,old,new,_,res⟩ := back C a ca
  have e := (md_pool_code_eq_l I code new).2.2.2
  exact ⟨t,j,α,K,W,ct,old,((res.2 l r).mp (e ▸ lr)).2⟩

/-- 同一候补内不同全标签所携带的两枝几乎不交。 -/
theorem md_pool_orth_l (h : M.Models ZF) {ω κ c B z o T G E C J ρ L V l q r s : M.Domain}
    (hω : M.IsOmega ω) (f : M.IsSetFunction I G) (bits : ∀ a, M.mem a B ↔ a = z ∨ a = o)
    (p : Md_pool_d I ω κ c B z T G E C J ρ L V)
    (lr : M.PairMember I l r V) (qs : M.PairMember I q s V) (ne : l ≠ q) : Md_orth_d ω r s := by
  have lf := p.frontier.label l ((p.domain l).mpr ⟨r,lr⟩)
  have qf := p.frontier.label q ((p.domain q).mpr ⟨s,qs⟩)
  exact md_label_orth_l I h hω p.limit.1 (fun _ => id) bits f lf qf
    (fun sub => ne (md_common_graph_l I h.1 lf qf qf.1 sub (fun _ => id)))
    (p.branch l r lr).2.1 (p.branch q s qs).2.1

end PseudocompactMAD
