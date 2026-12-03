import PseudocompactMAD.LimitCores

/-! # 极限阶段整体不变量 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project Pmax

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_history_pair_union_l {H V x y : M.Domain} {f : Md_stage M → M.Domain}
    (read : ∀ x, M.mem x V ↔ ∃ i a Q, Md_at_d I H i a Q ∧ M.mem x (f a)) :
    M.PairMember I x y V ↔ ∃ i a Q, Md_at_d I H i a Q ∧ M.PairMember I x y (f a) := by
  constructor
  · rintro ⟨p,c,pv⟩
    exact ((read p).mp pv).imp fun i ⟨a,Q,ia,pa⟩ => ⟨a,Q,ia,p,c,pa⟩
  · rintro ⟨i,a,Q,ia,p,c,pa⟩
    exact ⟨p,c,(read p).mpr ⟨i,a,Q,ia,pa⟩⟩

theorem md_history_fn_union_l (ext : Extensional M) {ω κ c B z F H α V : M.Domain} {f : Md_stage M → M.Domain}
    (hist : Md_stage_history_d I ω κ c B z F H α)
    (read : ∀ x, M.mem x V ↔ ∃ i a Q, Md_at_d I H i a Q ∧ M.mem x (f a))
    (fn : ∀ a, Md_completed_d I ω κ c B z F a → M.IsSetFunction I (f a))
    (mono : ∀ {a b}, Md_stage_grow_d I a b → M.MemberSubset (f a) (f b)) : M.IsSetFunction I V := by
  refine ⟨fun x xv => ((read x).mp xv).elim fun i ⟨a,Q,ia,xa⟩ => (fn a (md_at_valid_l I hist ia).1).1 x xa,?_⟩
  intro x y z xy xz
  obtain ⟨i,a,Q,ai,ay⟩ := (md_history_pair_union_l I read).mp xy
  obtain ⟨j,b,P,bj,bz⟩ := (md_history_pair_union_l I read).mp xz
  obtain ⟨k,v,R,vk,av,bv⟩ := md_history_upper_l I ext hist ai bj
  exact (fn v (md_at_valid_l I hist vk).1).2 x y z (md_pair_mono_l I (mono av) ay) (md_pair_mono_l I (mono bv) bz)

theorem md_history_ad_union_l (ext : Extensional M) {ω κ c B z F H α U : M.Domain} {f : Md_stage M → M.Domain}
    (hist : Md_stage_history_d I ω κ c B z F H α)
    (read : ∀ x, M.mem x U ↔ ∃ i a Q, Md_at_d I H i a Q ∧ M.mem x (f a))
    (ad : ∀ a, Md_completed_d I ω κ c B z F a → Co_ad_family0_d ω (f a))
    (mono : ∀ {a b}, Md_stage_grow_d I a b → M.MemberSubset (f a) (f b)) : Co_ad_family0_d ω U := by
  refine ⟨fun x xu => ((read x).mp xu).elim fun i ⟨a,Q,ai,xa⟩ => (ad a (md_at_valid_l I hist ai).1).1 x xa,?_⟩
  intro x xu y yu ne
  obtain ⟨i,a,Q,ai,xa⟩ := (read x).mp xu
  obtain ⟨j,b,P,bj,yb⟩ := (read y).mp yu
  obtain ⟨k,v,R,vk,av,bv⟩ := md_history_upper_l I ext hist ai bj
  exact (ad v (md_at_valid_l I hist vk).1).2 x (mono av x xa) y (mono bv y yb) ne

/-- 极限阶段保持全部不变量，同时给出每个已有阶段到极限的延拓关系。 -/
theorem md_limit_stage_l (Z : M.Models ZFC) {ω κ c B z F H α : M.Domain}
    (hω : M.IsOmega ω) (cc : M.IsUncountableCardinal I ω c) (kc : M.mem κ c) (ac : M.mem α c)
    (lim : M.IsLimitOrdinal α) (hist : Md_stage_history_d I ω κ c B z F H α) :
    ∃ v P, Md_completed_d I ω κ c B z F v ∧ Md_ledger_d I ω P v ∧ Md_limit_state_d I H v P ∧
      ∀ i a Q, Md_at_d I H i a Q → Md_stage_grow_d I a v ∧ M.MemberSubset Q P := by
  let h := ZFC.models_zf_l Z
  obtain ⟨A,E,O,ℓ,T,S,D,P,au,eu,ou,lu,tu,su,du,pu⟩ := md_history_unions_l I h hist
  obtain ⟨R,tab,origin,avail⟩ := md_limit_table_l I Z hω cc ac hist tu su eu du
  obtain ⟨K,k,ku⟩ := md_limit_core_table_l I Z hω hist au tab origin
  let v : Md_stage M := ⟨A,E,O,ℓ,T,S,D,R,K⟩
  have A' := md_union_read_l I (fun i X => md_members_view_l I) au
  have E' := md_union_read_l I (fun i X => md_pieces_view_l I) eu
  have O' := md_union_read_l I (fun i X => md_owners_view_l I) ou
  have L' := md_union_read_l I (fun i X => md_labels_view_l I) lu
  have T' := md_union_read_l I (fun i X => md_tree_view_l I) tu
  have S' := md_union_read_l I (fun i X => md_split_view_l I) su
  have D' := md_union_read_l I (fun i X => md_active_view_l I) du
  have P' := md_union_read_l I (fun i X => md_ledger_view_l I) pu
  have go := md_history_fn_union_l I h.1 hist O' (fun _ s => s.members.graph) (fun g => g.owners)
  have gs := md_history_fn_union_l I h.1 hist S' (fun _ s => s.live.splits.graph) (fun g => g.split)
  have gl := md_history_fn_union_l I h.1 hist L' (fun _ s => s.live.labels.1.1) (fun g => g.labels)
  have ao x y := md_history_pair_union_l I (x := x) (y := y) O'
  have al x y := md_history_pair_union_l I (x := x) (y := y) L'
  have as₀ x y := md_history_pair_union_l I (x := x) (y := y) S'
  have tree : Md_tree_d I κ B T := ⟨fun x xt i j dx ij p px => by
    obtain ⟨s,a,Q,sa,xa⟩ := (T' x).mp xt
    exact (T' p).mpr ⟨s,a,Q,sa,(md_at_valid_l I hist sa).1.live.tree.1 x xa i j dx ij p px⟩,
    fun x xt => ((T' x).mp xt).elim fun i ⟨a,Q,ai,xa⟩ => (md_at_valid_l I hist ai).1.live.tree.2 x xa⟩
  have perm : Md_perm_d I ω B F T S := by
    refine ⟨gs,fun p => ⟨?_,?_⟩,?_,?_⟩
    · rintro pt
      obtain ⟨i,a,Q,ai,pa⟩ := (T' p).mp pt
      exact (((md_at_valid_l I hist ai).1.live.splits.domain p).mp pa).imp fun U pu =>
        (as₀ p U).mpr ⟨i,a,Q,ai,pu⟩
    · rintro ⟨U,pu⟩
      obtain ⟨i,a,Q,ai,pa⟩ := (as₀ p U).mp pu
      exact (T' p).mpr ⟨i,a,Q,ai,((md_at_valid_l I hist ai).1.live.splits.domain p).mpr ⟨U,pa⟩⟩
    · exact fun p U pu => ((as₀ p U).mp pu).elim fun i ⟨a,Q,ai,pa⟩ =>
        (md_at_valid_l I hist ai).1.live.splits.natural p U pa
    · exact fun i p U fp fix pu => ((as₀ p U).mp pu).elim fun j ⟨a,Q,ja,pa⟩ =>
        (md_at_valid_l I hist ja).1.live.splits.fixed i p U fp fix pa
  have lbl : M.IsSetInjectionFromTo I ℓ E T := by
    refine ⟨⟨gl,fun x => ⟨?_,?_⟩,?_⟩,?_⟩
    · rintro xe
      obtain ⟨i,a,Q,ai,xa⟩ := (E' x).mp xe
      exact (((md_at_valid_l I hist ai).1.live.labels.1.2.1 x).mp xa).imp fun l xl => (al x l).mpr ⟨i,a,Q,ai,xl⟩
    · rintro ⟨l,xl⟩
      obtain ⟨i,a,Q,ai,xa⟩ := (al x l).mp xl
      exact (E' x).mpr ⟨i,a,Q,ai,(md_at_valid_l I hist ai).1.live.labels.1.input_mem_of_pairMember xa⟩
    · intro x xe
      obtain ⟨i,a,Q,ai,xa⟩ := (E' x).mp xe
      obtain ⟨l,lt,xl⟩ := (md_at_valid_l I hist ai).1.live.labels.1.2.2 x xa
      exact ⟨l,(T' l).mpr ⟨i,a,Q,ai,lt⟩,(al x l).mpr ⟨i,a,Q,ai,xl⟩⟩
    · intro x y l xl yl
      obtain ⟨i,a,Q,ai,xa⟩ := (al x l).mp xl
      obtain ⟨j,b,P,bj,yb⟩ := (al y l).mp yl
      obtain ⟨k,t,R,tk,at₁,bt⟩ := md_history_upper_l I h.1 hist ai bj
      exact (md_at_valid_l I hist tk).1.live.labels.2 x y l (md_pair_mono_l I at₁.labels xa) (md_pair_mono_l I bt.labels yb)
  have owners : Md_members_d I ω A E O := by
    refine ⟨md_history_ad_union_l I h.1 hist A' (fun _ s => s.members.ad) (fun g => g.members),
      ?_,go,fun x => ⟨?_,?_⟩,?_,?_,?_⟩
    · intro fin
      obtain ⟨i,ia⟩ := lim.2.1
      obtain ⟨a,Q,ai,ok,_⟩ := hist.ready i ia
      exact ok.members.infinite (ZF.finite_subset_l I h fin (fun x xa => (A' x).mpr ⟨i,a,Q,ai,xa⟩))
    · rintro xa
      obtain ⟨i,a,Q,ai,xA⟩ := (A' x).mp xa
      exact (((md_at_valid_l I hist ai).1.members.domain x).mp xA).imp fun P xp => (ao x P).mpr ⟨i,a,Q,ai,xp⟩
    · rintro ⟨P,xp⟩
      obtain ⟨i,a,Q,ai,xA⟩ := (ao x P).mp xp
      exact (A' x).mpr ⟨i,a,Q,ai,((md_at_valid_l I hist ai).1.members.domain x).mpr ⟨P,xA⟩⟩
    · intro x U xu
      obtain ⟨i,a,Q,ai,xa⟩ := (ao x U).mp xu
      obtain ⟨ue,uf,un,uw⟩ := (md_at_valid_l I hist ai).1.members.row x U xa
      exact ⟨fun p pu => (E' p).mpr ⟨i,a,Q,ai,ue p pu⟩,uf,un,uw⟩
    · intro x xe
      obtain ⟨i,a,Q,ai,xa⟩ := (E' x).mp xe
      obtain ⟨m,U,mu,xu⟩ := (md_at_valid_l I hist ai).1.members.covers x xa
      exact ⟨m,U,(ao m U).mpr ⟨i,a,Q,ai,mu⟩,xu⟩
    · intro x a b U V au bv xu xv
      obtain ⟨i,p,Q,pi,ap⟩ := (ao a U).mp au
      obtain ⟨j,q,R,qj,bq⟩ := (ao b V).mp bv
      obtain ⟨k,t,S,tk,pt,qt⟩ := md_history_upper_l I h.1 hist pi qj
      exact (md_at_valid_l I hist tk).1.members.unique x a b U V
        (md_pair_mono_l I pt.owners ap) (md_pair_mono_l I qt.owners bq) xu xv
  have ledger : Md_ledger_d I ω P v := by
    intro C cp
    obtain ⟨i,a,Q,ai,cq⟩ := (P' C).mp cp
    obtain ⟨no,J,W,j,wa,wf,ne,cover⟩ := (md_at_valid_l I hist ai).2 C cq
    refine ⟨?_,J,W,j,fun x xw => (A' x).mpr ⟨i,a,Q,ai,wa x xw⟩,wf,ne,cover⟩
    intro cd
    obtain ⟨k,b,R,bk,cb⟩ := (D' C).mp cd
    classical
    by_cases ik : M.mem i k
    · have g := hist.grows ik ai bk
      exact ((md_at_valid_l I hist bk).2 C (g.2 C cq)).1 cb
    · exact no ((md_at_grow_le_l I h.1 hist ik bk ai).1.active C cb)
  have carries x l (xl : M.PairMember I x l ℓ) :
      ∃ i, M.mem i κ ∧ M.IsSetFunctionFromTo I l i B ∧ Md_old_label_d I ω z x l S := by
    obtain ⟨i,a,Q,ai,xa⟩ := (al x l).mp xl
    exact ((md_at_valid_l I hist ai).1.live.carries x l xa).imp fun j ⟨jk,f,c⟩ =>
      ⟨jk,f,md_carry_mono_l I (fun x xa => (S' x).mpr ⟨i,a,Q,ai,xa⟩) c⟩
  refine ⟨v,P,⟨⟨tree,md_limit_tree_small_l I Z hω cc kc ac lim hist tu,perm,
    md_history_ad_union_l I h.1 hist E' (fun _ s => s.live.ad) (fun g => g.pieces),lbl,carries,tab⟩,owners,k⟩,
    ledger,⟨au,eu,ou,lu,tu,su,du,pu,ku,avail⟩,?_⟩
  intro i a Q ai
  have s := (md_at_valid_l I hist ai).1
  refine ⟨⟨fun x xa => (A' x).mpr ⟨i,a,Q,ai,xa⟩,fun x xa => (E' x).mpr ⟨i,a,Q,ai,xa⟩,
    fun x xa => (O' x).mpr ⟨i,a,Q,ai,xa⟩,fun x xa => (L' x).mpr ⟨i,a,Q,ai,xa⟩,
    fun x xa => (T' x).mpr ⟨i,a,Q,ai,xa⟩,fun x xa => (S' x).mpr ⟨i,a,Q,ai,xa⟩,
    fun x xa => (D' x).mpr ⟨i,a,Q,ai,xa⟩,?_,?_,?_⟩,fun x xa => (P' x).mpr ⟨i,a,Q,ai,xa⟩⟩
  · intro C cd J
    obtain ⟨u,cu⟩ := (tab.domain C).mp ((D' C).mpr ⟨i,a,Q,ai,cd⟩)
    obtain ⟨J₀,ρ,L,V,code,_⟩ := tab.pool C u cu
    have vj : Md_index_at_d I R C J₀ := ⟨u,ρ,L,V,cu,code⟩
    obtain ⟨i',R',ir,ij⟩ := origin C J₀ vj
    obtain ⟨b,P,bj,rfl⟩ := (md_pools_view_l I).mp ir
    refine ⟨fun aJ => (md_index_history_agree_l I h.1 hist ai bj aJ ij).symm ▸ vj,fun vJ => ?_⟩
    obtain ⟨u,cu⟩ := (s.live.table.domain C).mp cd
    obtain ⟨k,ρ,L,V,code,_⟩ := s.live.table.pool C u cu
    have ak : Md_index_at_d I a.pool C k := ⟨u,ρ,L,V,cu,code⟩
    exact ((md_index_history_agree_l I h.1 hist ai bj ak ij).trans (md_index_eq_l I tab.graph vj vJ)) ▸ ak
  · exact fun C cd l r lr => md_available_here_l I hist ai cd
      ((avail C ((D' C).mpr ⟨i,a,Q,ai,cd⟩) l r).mp lr)
  · exact fun C L U cl cu x xl => (ku C U cu x).mpr ⟨i,L,(md_core_at_read_l I hist.sequence.2.1 ai).mpr cl,xl⟩

end PseudocompactMAD
