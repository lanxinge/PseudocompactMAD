import PseudocompactMAD.LimitLoss

/-! # 在每个已启用的候补上取实际分支图的交 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_index_history_agree_l (ext : Extensional M) {ω κ c B z F H α i j C J J' Q P : M.Domain}
    {a b : Md_stage M} (hist : Md_stage_history_d I ω κ c B z F H α)
    (ai : Md_at_d I H i a Q) (bj : Md_at_d I H j b P)
    (r : Md_index_at_d I a.pool C J) (s : Md_index_at_d I b.pool C J') : J = J' := by
  have ta := (md_at_valid_l I hist ai).1.live.table
  have tb := (md_at_valid_l I hist bj).1.live.table
  have c₁ : M.mem C a.active := by
    obtain ⟨u,_,_,_,cu,_⟩ := r
    exact (ta.domain C).mpr ⟨u,cu⟩
  have c₂ : M.mem C b.active := by
    obtain ⟨u,_,_,_,cu,_⟩ := s
    exact (tb.domain C).mpr ⟨u,cu⟩
  classical
  by_cases ij : M.mem i j
  · exact md_index_eq_l I tb.graph (((hist.grows ij ai bj).1.indices C c₁ J).mp r) s
  · exact md_index_eq_l I ta.graph r (((md_at_grow_le_l I ext hist ij bj ai).1.indices C c₂ J').mp s)

theorem md_available_here_l {ω κ c B z F H α i Q C l r : M.Domain} {a : Md_stage M}
    (hist : Md_stage_history_d I ω κ c B z F H α) (ai : Md_at_d I H i a Q)
    (ca : M.mem C a.active) (s : Md_available_all_d I H C l r) : Md_choice_at_d I a.pool C l r :=
  s.2 i a.pool ((md_pools_view_l I).mpr ⟨a,Q,ai,rfl⟩) (md_table_labels_l I (md_at_valid_l I hist ai).1.live.table C ca)

private set_predicate Md_limit_row_d / md_limit_row_m[𝒞] (ω κ c B z H T S E C a) in M using I :=
  ⟪∃ J ρ L V, Md_pool_code_d(a,J,ρ,L,V) ∧ Md_pool_spec_d(ω,κ,c,B,z,T,S,E,C,J,ρ,L,V) ∧
    (∃ i R, Md_pools_at_d(H,i,R) ∧ Md_index_at_d(R,C,J)) ∧
    ∀ l r, Formula.satisfies_orderedPairMem_iff(l,r,V) ↔ Md_available_all_d(H,C,l,r)⟫

private theorem md_limit_row_l (Z : M.Models ZFC) {ω κ c B z F H α T S E C i Q : M.Domain} {a : Md_stage M}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ac : M.mem α c)
    (hist : Md_stage_history_d I ω κ c B z F H α) (ai : Md_at_d I H i a Q) (ca : M.mem C a.active)
    (t : Md_tree_union_d I H T) (s : Md_split_union_d I H S) (e : Md_pieces_union_d I H E) :
    ∃ v, Md_limit_row_d I ω κ c B z H T S E C v := by
  let h := ZFC.models_zf_l Z
  let tab := (md_at_valid_l I hist ai).1.live.table
  obtain ⟨u,cu⟩ := (tab.domain C).mp ca
  obtain ⟨J,ρ,L,V,code,p⟩ := tab.pool C u cu
  let φ : UnarySchema 2 := {code := closedₛ md_all_labels_m 𝒞 (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => H,fun _ => H⟩ : Env M 1).push C
  have sat l : φ.denote η l ↔ Md_all_labels_d I H C l := readₛ md_all_labels_sat_l I ..
  obtain ⟨W,w⟩ := ZF.separation_exists_d h φ η L
  have read x := (w x).trans (and_congr_right fun _ => sat x)
  have wl : M.MemberSubset W L := fun l lw => ((read l).mp lw).1
  obtain ⟨Y,y⟩ := ZF.exists_restriction h I V W
  have lab : Md_pool_labels_d I a.pool C L := ⟨u,J,ρ,V,cu,code⟩
  obtain ⟨D,small,d⟩ := md_limit_loss_l I Z hω cc ac hist ai lab read
  have size := md_survivor_size_l I h hω cc p.size wl small d
  have pool : Md_pools_at_d I H i a.pool := (md_pools_view_l I).mpr ⟨a,Q,ai,rfl⟩
  have avail l r : M.PairMember I l r Y ↔ Md_available_all_d I H C l r := by
    refine ⟨?_,?_⟩
    · intro lr
      obtain ⟨lw,lv⟩ := (y.2 l r).mp lr
      have ar := (md_choice_read_l I tab.graph cu code).mpr lv
      refine ⟨⟨i,a.pool,pool,ar⟩,fun j R rp ⟨U,u⟩ => ?_⟩
      obtain ⟨b,P,bj,rfl⟩ := (md_pools_view_l I).mp rp
      have bt := (md_at_valid_l I hist bj).1.live.table
      obtain ⟨r',br⟩ := (md_label_choice_l I bt u).mp (((read l).mp lw).2 j b.pool U rp u)
      exact (md_choice_agree_l I h.1 hist bj ai br ar) ▸ br
    · intro all
      have lr := (md_choice_read_l I tab.graph cu code).mp (all.2 i a.pool pool ⟨L,lab⟩)
      refine (y.2 l r).mpr ⟨(read l).mpr ⟨(p.domain l).mpr ⟨r,lr⟩,?_⟩,lr⟩
      intro j R U rp u
      obtain ⟨b,Q,bj,rfl⟩ := (md_pools_view_l I).mp rp
      exact (md_label_choice_l I (md_at_valid_l I hist bj).1.live.table u).mpr ⟨r,all.2 j b.pool rp ⟨U,u⟩⟩
  have subT : M.MemberSubset a.T T := fun x xa => (t x).mpr ⟨i,a.T,(md_tree_view_l I).mpr ⟨a,Q,ai,rfl⟩,xa⟩
  have subS : M.MemberSubset a.split S := fun x xa =>
    (s x).mpr ⟨i,a.split,(md_split_view_l I).mpr ⟨a,Q,ai,rfl⟩,xa⟩
  have base {l} (lw : M.mem l W) : ∃ r, Md_available_all_d I H C l r := by
    obtain ⟨r,lr⟩ := (y.isDomainOf p.domain wl l).mp lw
    exact ⟨r,(avail l r).mp lr⟩
  have unpack {j P l r} {b : Md_stage M} (bj : Md_at_d I H j b P)
      (cb : M.mem C b.active) (rj : Md_available_all_d I H C l r) :
      ¬ M.mem l b.T ∧ Md_orth_family_d ω b.E r := by
    have bt := (md_at_valid_l I hist bj).1.live.table
    obtain ⟨u,J,ρ,L,V,cu,code,lr⟩ := md_available_here_l I hist bj cb rj
    obtain ⟨J',ρ',L',V',code',p⟩ := bt.pool C u cu
    obtain ⟨rfl,rfl,rfl,rfl⟩ := md_pool_code_eq_l I code code'
    exact ⟨p.frontier.outside l ((p.domain l).mpr ⟨r,lr⟩),(p.branch l r lr).2.2⟩
  have new : Md_pool_d I ω κ c B z T S E C J ρ W Y := by
    refine ⟨p.blocks,p.indices,p.length,p.limit,⟨fun l lw => p.frontier.label l (wl l lw),?_,
      fun l lw i h a la => subT a (p.frontier.initial l (wl l lw) i h a la)⟩,
      size,y.isSetFunction p.graph,y.isDomainOf p.domain wl,?_⟩
    · intro l lw lt
      obtain ⟨j,b,P,bj,jt⟩ := (md_union_read_l I (fun i T => md_tree_view_l I) t l).mp lt
      obtain ⟨k,v,Q,vk,av,bv⟩ := md_history_upper_l I h.1 hist ai bj
      obtain ⟨r,rl⟩ := base lw
      exact (unpack vk (av.active C ca) rl).1 (bv.tree l jt)
    · intro l r lr
      obtain ⟨sel,car,_⟩ := p.branch l r ((y.2 l r).mp lr).2
      refine ⟨sel,md_carry_mono_l I subS car,fun x xe => ?_⟩
      obtain ⟨j,b,P,bj,jx⟩ := (md_union_read_l I (fun i E => md_pieces_view_l I) e x).mp xe
      obtain ⟨k,v,Q,vk,av,bv⟩ := md_history_upper_l I h.1 hist ai bj
      exact (unpack vk (av.active C ca) ((avail l r).mp lr)).2 x (bv.pieces x jx)
  obtain ⟨v,cv⟩ := md_pool_code_exists_l I J ρ W Y
  exact ⟨v,J,ρ,W,Y,cv,(md_pool_read_l I).mpr new,⟨i,a.pool,pool,u,ρ,L,V,cu,code⟩,avail⟩

theorem md_limit_table_l (Z : M.Models ZFC) {ω κ c B z F H α T S E D : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (ac : M.mem α c)
    (hist : Md_stage_history_d I ω κ c B z F H α)
    (t : Md_tree_union_d I H T) (s : Md_split_union_d I H S) (e : Md_pieces_union_d I H E)
    (d : Md_active_union_d I H D) :
    ∃ R, Md_table_d I ω κ c B z T S E D R ∧
      (∀ C J, Md_index_at_d I R C J → ∃ i V, Md_pools_at_d I H i V ∧ Md_index_at_d I V C J) ∧
      ∀ C, M.mem C D → ∀ l r, Md_choice_at_d I R C l r ↔ Md_available_all_d I H C l r := by
  let h := ZFC.models_zf_l Z
  let φ : BinarySchema 9 := {
    code := closedₛ md_limit_row_m 𝒞 (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push c |>.push B |>.push z |>.push H |>.push T |>.push S |>.push E
  have sat C a : φ.denote η C a ↔ Md_limit_row_d I ω κ c B z H T S E C a := readₛ md_limit_row_sat_l I h.1 ..
  obtain ⟨_,R,r,rr⟩ := ZFC.collect_choice_l I Z φ η D (by
    intro C cd
    obtain ⟨i,a,Q,ai,ca⟩ := (md_union_read_l I (fun i D => md_active_view_l I) d C).mp cd
    exact (md_limit_row_l I Z hω cc ac hist ai ca t s e).imp fun a p => (sat C a).mpr p)
  have row {C a} (ca : M.PairMember I C a R) := (sat C a).mp (rr C a ca)
  have choices C (cd : M.mem C D) l x : Md_choice_at_d I R C l x ↔ Md_available_all_d I H C l x := by
    obtain ⟨a,_,ca⟩ := r.2.2 C cd
    obtain ⟨J,ρ,L,V,code,_,_,av⟩ := row ca
    exact (md_choice_read_l I r.1 ca code).trans (av l x)
  refine ⟨R,⟨r.1,r.2.1,fun C a ca => ?_,?_⟩,?_,choices⟩
  · obtain ⟨J,ρ,L,V,code,p,_,_⟩ := row ca
    exact ⟨J,ρ,L,V,code,(md_pool_read_l I).mp p⟩
  · intro C C' a a' J ρ L V J' ρ' L' V' l l' x x' ne ca ca' code code' lx lx'
    have ax := (choices C (r.input_mem_of_pairMember ca) l x).mp ⟨a,J,ρ,L,V,ca,code,lx⟩
    have ax' := (choices C' (r.input_mem_of_pairMember ca') l' x').mp ⟨a',J',ρ',L',V',ca',code',lx'⟩
    obtain ⟨i,R,pr,⟨a,_,_,_,_,ca,_,_⟩⟩ := ax.1
    obtain ⟨j,R',pr',⟨b,_,_,_,_,cb,_,_⟩⟩ := ax'.1
    obtain ⟨s,Q,si,rfl⟩ := (md_pools_view_l I).mp pr
    obtain ⟨t,P,tj,rfl⟩ := (md_pools_view_l I).mp pr'
    obtain ⟨k,v,Q',vk,sv,tv⟩ := md_history_upper_l I h.1 hist si tj
    let vs := (md_at_valid_l I hist vk).1.live.table
    obtain ⟨a,J,ρ,L,V,ca,code,lx⟩ := md_available_here_l I hist vk
      (sv.active C (((md_at_valid_l I hist si).1.live.table.domain C).mpr ⟨_,ca⟩)) ax
    obtain ⟨b,J',ρ',L',V',cb,code',lx'⟩ := md_available_here_l I hist vk
      (tv.active C' (((md_at_valid_l I hist tj).1.live.table.domain C').mpr ⟨_,cb⟩)) ax'
    exact vs.cross C C' a b J ρ L V J' ρ' L' V' l l' x x' ne ca cb code code' lx lx'
  · rintro C J ⟨a,ρ,L,V,ca,code⟩
    obtain ⟨J',ρ',L',V',o,p,idx,_⟩ := row ca
    exact (md_pool_code_eq_l I o code).1 ▸ idx

end PseudocompactMAD
