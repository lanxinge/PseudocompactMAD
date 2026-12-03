import PseudocompactMAD.Carrying

/-! # 引理 4.2：同步候补族 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Md_reserve_d
    (ω κ C P β ν Old F T B z J ρ X A Y Pick Label Tₚ New : M.Domain) : Prop where
  indices : Md_cof_d ω J
  length : M.mem ρ κ ∧ M.IsLimitOrdinal ρ
  anchor_length : M.mem β ρ
  branches : M.IsFunctionSpace I X ω B
  selectors : M.IsSetBijectionFromTo I Pick X A
  labels : M.IsSetBijectionFromTo I Label X Y
  frontier : Md_frontier_d I Tₚ Y ρ B
  incompatible : ∀ l l', M.mem l Y → M.mem l' Y → l ≠ l' →
    ∃ α a b, M.mem α ρ ∧ M.PairMember I α a l ∧ M.PairMember I α b l' ∧ a ≠ b
  prefixes : ∀ p, M.mem p Tₚ ↔ Md_node_d I Y ρ p
  downward : Md_down_d I Tₚ
  small : M.CardinalLess I Tₚ κ
  full_outside : ∀ l, M.mem l Y → ¬ M.mem l T
  new_splits : M.IsSetFunction I New
  fresh : ∀ p U, M.PairMember I p U New →
    M.mem p Tₚ ∧ ¬ M.mem p T ∧ M.MemberSubset ν p ∧ M.MemberSubset U ω ∧
      ∃ α, M.IsSetFunctionFromTo I p α B ∧ ¬ Md_fixed_level_d I ω α
  realizes : ∀ f r l, M.PairMember I f r Pick → M.PairMember I f l Label →
    Md_selector_d I ω C J r ∧ M.MemberSubset r P ∧ M.IsRestrictionOf I ν l β ∧
      Md_carried_d I ω β z r l Old F New
  almost_disjoint : ∀ r s, M.mem r A → M.mem s A → r ≠ s →
    ∀ U, Md_cell_d r s U → Finite_d I ω U

section
variable (Z : M.Models ZFC)
local notation "Jp" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))

/-- 论文引理 4.2。所有指标、选择集、标签、树和分裂函数均在模型内部构造。 -/
theorem md_synchronized_reserve_l {ω κ χ C P β ν Old F T B z o : M.Domain}
    (hω : M.IsOmega ω) (κc : M.IsUncountableCardinal Jp ω κ)
    (cf : M.IsCofinality Jp χ κ) (wc : M.mem ω χ)
    (hC : Md_blocks_d Jp ω C) (fat : Md_fat_d Jp ω C P)
    (bk : M.mem β κ) (v : M.IsSetFunctionFromTo Jp ν β B)
    (bits : ∀ x, M.mem x B ↔ x = z ∨ x = o) (ne : z ≠ o)
    (old : Md_old_label_d Jp ω z P ν Old)
    (f : Md_fixed_assignment_d Jp ω κ F) (down : Md_down_d Jp T) (fresh : ¬ M.mem ν T) :
    ∃ J ρ X A Y Pick Label Tₚ New,
      Md_reserve_d Jp ω κ C P β ν Old F T B z J ρ X A Y Pick Label Tₚ New := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  let oo := hω.isOrdinal kp
  have ko := κc.1.1
  have κl := ZF.infiniteCardinal_isLimitOrdinal h Jp hω (ZF.omega_cardinal_l Jp h hω)
    ⟨κc.1,ZF.exists_inclusionInjection h Jp (ko.transitive ω κc.2)⟩
  obtain ⟨γ,p,Q,gk,bγ,adj,pb,vp,qp,qfat,initial⟩ :=
    md_start_l Jp Z hω κl bk hC fat f bits ne v
  obtain ⟨ρ,sum,rl,gr,rk,_⟩ := ZF.oa_omega_bound_l h Jp hω κl cf wc gk
  have br : M.mem β ρ := by
    rcases ko.wellOrder.linear.compare β bk γ gk with eq | lt | gt
    · exact (h.1.eq_of_same_members β γ eq).symm ▸ gr
    · exact rl.1.transitive γ gr β lt
    · exact (KP.mem_irrefl_d kp γ (bγ γ gt)).elim
  obtain ⟨L,R,s⟩ := md_slots_l Jp h hω (ko.mem gk) rl sum adj
  obtain ⟨W,w,dw,prescribed⟩ := md_prescribed_schedule_l Jp h ko rk f s
  obtain ⟨D,A₀,G,a₀,g⟩ := md_history_fat_l Jp Z hω hC qfat w dw
  obtain ⟨K,k,dk,frozen⟩ := md_freeze_l Jp Z hω dw g
  obtain ⟨N,J,n,nr,j,nInc,diagonal⟩ := md_history_diagonal_l Jp Z hω g
  have ni : M.IsSetInjective Jp N := by
    intro a b x ax bx
    rcases oo.wellOrder.linear.compare a (n.input_mem_of_pairMember ax) b (n.input_mem_of_pairMember bx) with eq | lt | gt
    · exact h.1.eq_of_same_members a b eq
    · exact (KP.mem_irrefl_d kp x (nInc a b x x lt ax bx)).elim
    · exact (KP.mem_irrefl_d kp x (nInc b a x x gt bx ax)).elim
  obtain ⟨X,A,Pc,x,pc,pcR,val,ad⟩ := md_reserve_values_l Jp Z hω hC g ((a₀ Q).mpr rfl)
    w k dk frozen n nr ni diagonal bits ne
  obtain ⟨E,Y,e,ed,ei,er,records⟩ := md_labels_l Jp Z hω rl.1 gr s bits pb w dw x pc.1.2.1 val
  have input {f l} (fl : M.PairMember Jp f l E) : M.IsSetFunctionFromTo Jp f ω B :=
    (x f).mp ((ed f).mpr ⟨l,fl⟩)
  have lab {l} (ly : M.mem l Y) : M.IsSetFunctionFromTo Jp l ρ B := by
    obtain ⟨u,ul⟩ := (er l).mp ly
    obtain ⟨r,H,T,ur,walk,data,label⟩ := records u l ul
    exact label.1
  obtain ⟨Tₚ,front,closed,tree⟩ := md_prefix_tree_l Jp h rl.1 (fun l ly => lab ly)
  obtain ⟨S,sf,reg,subsplit⟩ := md_register_l Jp h hω s rl.1 g ne w k frozen er tree
  have bw := ZF.finite_countable_l Jp h hω (md_fin_pair_l Jp h hω bits)
  have small := md_tree_small_l Z hω κc rk gr s bw ne w k frozen er tree (fun f l fl => by
    obtain ⟨r,H,T,fr,walk,data,label⟩ := records f l fl
    exact ⟨input fl,H,walk,label⟩)
  have anchor {H a l} (label : Md_label_d Jp ρ B p L R H W a z o l) :
      M.IsRestrictionOf Jp ν l β := md_restrict_trans_l Jp vp (md_label_initial_l Jp s pb label) bγ
  have eb : M.IsSetFunctionFromTo Jp E X Y := ⟨e,ed,fun u ux =>
    ((ed u).mp ux).imp fun l ul => ⟨(er l).mpr ⟨u,ul⟩,ul⟩⟩
  refine ⟨J,ρ,X,A,Y,Pc,E,Tₚ,S,⟨j,⟨rk,rl⟩,br,x,
    ⟨pc,fun r ra => ((pcR r).mp ra).imp fun u ur => ⟨pc.1.input_mem_of_pairMember ur,ur⟩⟩,
    ⟨⟨eb,ei⟩,fun l ly => ((er l).mp ly).imp fun u ul => ⟨eb.input_mem_of_pairMember ul,ul⟩⟩,
    front,(fun l l' ll ll' ne => Descriptive.ds_differ_l Jp h.1 (lab ll) (lab ll') ne),tree,closed,small,?_,sf,?_,?_,ad⟩⟩
  · intro l ly lt
    obtain ⟨u,ul⟩ := (er l).mp ly
    obtain ⟨r,H,T,ur,walk,data,label⟩ := records u l ul
    exact fresh (down l lt β ρ label.1.2.1 br ν (anchor label))
  · intro q U qu
    obtain ⟨a,l,H,i,α,X,t,S',b,al,walk,label,il,ql,ix,it,ts,xu⟩ := (reg q U).mp qu
    have ar := s.left.output_mem_of_pairMember il
    have ak := ko.transitive ρ rk α ar
    have ga : M.MemberSubset γ α := by
      rcases ko.wellOrder.linear.compare γ gk α ak with eq | lt | gt
      · exact fun x hx => (eq x).mp hx
      · exact (ko.mem ak).transitive γ lt
      · exact (s.left_new i α il gt).elim
    have bα : M.MemberSubset β α := fun x xb => ga x (bγ x xb)
    have vq : M.IsRestrictionOf Jp ν q β := ⟨v.1.1,fun x y => ((anchor label).2 x y).trans
      (and_congr_right fun xb => ⟨fun h => (ql.2 x y).mpr ⟨bα x xb,h⟩,fun h => ((ql.2 x y).mp h).2⟩)⟩
    have qf := ql.isSetFunctionFromTo label.1 (rl.1.transitive α ar)
    have sub := (Descriptive.ds_restrict_iff_l Jp v qf.1).mp vq
    refine ⟨(tree q).mpr ⟨l,(er l).mpr ⟨a,al⟩,α,ar,ql⟩,?_,sub,subsplit q U qu,α,qf,s.left_adjust i α il⟩
    intro qt
    rcases ko.wellOrder.linear.compare β bk α ak with eq | lt | gt
    · have e := h.1.eq_of_same_members β α eq
      subst α
      exact fresh ((md_common_graph_l Jp h.1 v qf qf.1 sub (fun _ => id)).symm ▸ qt)
    · exact fresh (down q qt β α qf.2.1 lt ν vq)
    · exact KP.mem_irrefl_d kp α (bα α gt)
  · intro a r l ar al
    obtain ⟨sel,rQ,_,_,_,_⟩ := val a r ar
    obtain ⟨r',H,T,ar',walk,data,label⟩ := records a l al
    have eq := pc.1.1.2 a r r' ar ar'
    subst r'
    have vv := anchor label
    refine ⟨sel,fun x xr => qp x (rQ x xr),vv,?_⟩
    intro α b t ab tl
    obtain ⟨e,empty,ew⟩ := hω.1.1
    rcases (label.2 α b).mp ab with np | ⟨i,il,ib⟩ | ⟨i,j,U,V,ir,ij,iu,jv,c⟩
    · classical
      by_cases aβ : M.mem α β
      · have nb := (vv.2 α b).mpr ⟨aβ,ab⟩
        have tv : M.IsRestrictionOf Jp t ν α :=
          ⟨tl.1,fun x y => (tl.2 x y).trans (and_congr_right fun xα =>
            ⟨fun h => (vv.2 x y).mpr ⟨(ko.mem bk).transitive α aβ x xα,h⟩,fun h => ((vv.2 x y).mp h).2⟩)⟩
        obtain ⟨U,tu,n,nw,hU⟩ := old α b t nb tv
        exact ⟨U,.inl ⟨aβ,tu⟩,n,nw,fun x xr => hU x (qp x (rQ x xr))⟩
      · obtain ⟨U,au,fix,side⟩ := initial α b (pb.input_mem_of_pairMember np) aβ np
        exact ⟨U,.inr (.inl ⟨aβ,fix,au⟩),e,ew,fun x xr _ => side x (rQ x xr)⟩
    · have iw := s.left.input_mem_of_pairMember il
      obtain ⟨j,ij,jw⟩ := hω.1.2 i iw
      obtain ⟨X,ix⟩ := (walk.domain i).mp iw
      obtain ⟨Y,jy⟩ := (walk.domain j).mp jw
      obtain ⟨u,S',a',V,b',iu,us,iV,ib',_,follow⟩ := walk.edge i j X Y ij ix jy
      have eq := (input al).1.2 i b' b ib' ib
      subst b'
      obtain ⟨U,Q',xu,side,keep⟩ := follow
      have tu := (reg t U).mpr ⟨a,l,H,i,α,X,u,S',a',al,walk,label,il,tl,ix,iu,us,xu⟩
      obtain ⟨n,nw,tail⟩ := md_sample_tail_l Jp h hω walk data jw jy
      refine ⟨U,.inr (.inr ⟨fun h => s.left_new i α il (bγ α h),s.left_adjust i α il,tu⟩),
        n,nw,fun x xr xn => ?_⟩
      have xq := ((keep x).mp (tail x xr xn)).1
      exact side.elim (fun h => iff_of_true (((h.2 x).mp xq).2) h.1)
        (fun h => iff_of_false (((h.2 x).mp xq).2) (fun e => ne (e.symm.trans h.1)))
    · have iw := s.right.input_mem_of_pairMember ir
      have jw : M.mem j ω := (hω.1.2 i iw).elim fun j' ⟨ij',jw⟩ => ij'.eq h.1 ij ▸ jw
      obtain ⟨X,ix⟩ := (walk.domain i).mp iw
      obtain ⟨u,S',a',U',b',it,us,iu',ib',_,follow⟩ := walk.edge i j X V ij ix jv
      have eq := w.2 i U' U iu' iu
      subst U'
      obtain ⟨n,nw,tail⟩ := md_sample_tail_l Jp h hω walk data jw jv
      exact ⟨U,.inr (.inl ⟨fun h => s.right_new i α ir (bγ α h),s.right_fixed i α ir,
        prescribed i U α iu ir⟩),n,nw,fun x xr xn => md_fixed_bit_agree_l Jp ne follow c x (tail x xr xn)⟩

end
end PseudocompactMAD
