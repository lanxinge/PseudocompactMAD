import PseudocompactMAD.TimelineCode

/-! # 内部历史的列投影与单调分量的并 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem md_members_view_l {H i X : M.Domain} :
    Md_members_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.A := by
  constructor
  · rintro ⟨E,O,ℓ,T,S,D,R,K,P,h⟩
    exact ⟨⟨X,E,O,ℓ,T,S,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,Q,h⟩

theorem md_pieces_view_l {H i X : M.Domain} :
    Md_pieces_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.E := by
  constructor
  · rintro ⟨A,O,ℓ,T,S,D,R,K,P,h⟩
    exact ⟨⟨A,X,O,ℓ,T,S,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,Q,h⟩

theorem md_owners_view_l {H i X : M.Domain} :
    Md_owners_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.O := by
  constructor
  · rintro ⟨A,E,ℓ,T,S,D,R,K,P,h⟩
    exact ⟨⟨A,E,X,ℓ,T,S,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.label,a.T,a.split,a.active,a.pool,a.core,Q,h⟩

theorem md_labels_view_l {H i X : M.Domain} :
    Md_labels_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.label := by
  constructor
  · rintro ⟨A,E,O,T,S,D,R,K,P,h⟩
    exact ⟨⟨A,E,O,X,T,S,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.T,a.split,a.active,a.pool,a.core,Q,h⟩

theorem md_tree_view_l {H i X : M.Domain} :
    Md_tree_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.T := by
  constructor
  · rintro ⟨A,E,O,ℓ,S,D,R,K,P,h⟩
    exact ⟨⟨A,E,O,ℓ,X,S,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.split,a.active,a.pool,a.core,Q,h⟩

theorem md_split_view_l {H i X : M.Domain} :
    Md_split_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.split := by
  constructor
  · rintro ⟨A,E,O,ℓ,T,D,R,K,P,h⟩
    exact ⟨⟨A,E,O,ℓ,T,X,D,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.T,a.active,a.pool,a.core,Q,h⟩

theorem md_active_view_l {H i X : M.Domain} :
    Md_active_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.active := by
  constructor
  · rintro ⟨A,E,O,ℓ,T,S,R,K,P,h⟩
    exact ⟨⟨A,E,O,ℓ,T,S,X,R,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.pool,a.core,Q,h⟩

theorem md_pools_view_l {H i X : M.Domain} :
    Md_pools_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.pool := by
  constructor
  · rintro ⟨A,E,O,ℓ,T,S,D,K,P,h⟩
    exact ⟨⟨A,E,O,ℓ,T,S,D,X,K⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.core,Q,h⟩

theorem md_cores_view_l {H i X : M.Domain} :
    Md_cores_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = a.core := by
  constructor
  · rintro ⟨A,E,O,ℓ,T,S,D,R,P,h⟩
    exact ⟨⟨A,E,O,ℓ,T,S,D,R,X⟩,P,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,Q,h⟩

theorem md_ledger_view_l {H i X : M.Domain} :
    Md_ledger_at_d I H i X ↔ ∃ a Q, Md_at_d I H i a Q ∧ X = Q := by
  constructor
  · rintro ⟨A,E,O,ℓ,T,S,D,R,K,h⟩
    exact ⟨⟨A,E,O,ℓ,T,S,D,R,K⟩,X,h,rfl⟩
  · rintro ⟨a,Q,h,rfl⟩
    exact ⟨a.A,a.E,a.O,a.label,a.T,a.split,a.active,a.pool,a.core,h⟩

theorem md_col_read_l {H i Q V : M.Domain} {a : Md_stage M} {f : Md_stage M → M.Domain → M.Domain}
    {P : Prop} (fn : M.IsSetFunction I H) (ha : Md_at_d I H i a Q)
    (read : P ↔ ∃ b R, Md_at_d I H i b R ∧ V = f b R) : P ↔ V = f a Q :=
  read.trans ⟨fun ⟨b,R,bi,e⟩ => by
    obtain ⟨rfl,rfl⟩ := md_at_eq_l I fn bi ha
    exact e,fun e => ⟨a,Q,ha,e⟩⟩

theorem md_union_read_l {H U : M.Domain} {f : Md_stage M → M.Domain → M.Domain}
    {P : M.Domain → M.Domain → Prop} (read : ∀ i V, P i V ↔ ∃ b Q, Md_at_d I H i b Q ∧ V = f b Q)
    (u : ∀ x, M.mem x U ↔ ∃ i V, P i V ∧ M.mem x V) :
    ∀ x, M.mem x U ↔ ∃ i b Q, Md_at_d I H i b Q ∧ M.mem x (f b Q) := by
  intro x
  refine (u x).trans ⟨?_,?_⟩
  · rintro ⟨i,V,p,xv⟩
    obtain ⟨b,Q,bi,rfl⟩ := (read i V).mp p
    exact ⟨i,b,Q,bi,xv⟩
  · rintro ⟨i,b,Q,bi,xb⟩
    exact ⟨i,f b Q,(read i _).mpr ⟨b,Q,bi,rfl⟩,xb⟩

theorem md_schema_union_l (h : M.Models ZF) {n} (φ : BinarySchema n) (η : Env M n)
    {α : M.Domain} (total : ∀ i, M.mem i α → ∃ V, φ.denote η i V)
    (unique : ∀ i, M.mem i α → ∀ V W, φ.denote η i V → φ.denote η i W → V = W) :
    ∃ U, ∀ x, M.mem x U ↔ ∃ i, M.mem i α ∧ ∃ V, φ.denote η i V ∧ M.mem x V := by
  obtain ⟨A,a⟩ := ZF.exists_functionalImageOn h φ η α total unique
  obtain ⟨U,u⟩ := KP.exists_union (ZF.modelsKP h) A
  exact ⟨U,fun x => (u x).trans ⟨fun ⟨V,va,xv⟩ => ((a V).mp va).imp fun i k => ⟨k.1,V,k.2,xv⟩,
    fun ⟨i,iα,V,k,xv⟩ => ⟨V,(a V).mpr ⟨i,iα,k⟩,xv⟩⟩⟩

theorem md_history_union_of_l (h : M.Models ZF) {ω κ c B z F H α : M.Domain}
    (hist : Md_stage_history_d I ω κ c B z F H α) (φ : BinarySchema 1)
    {P : M.Domain → M.Domain → Prop} {f : Md_stage M → M.Domain → M.Domain}
    (read : ∀ i V, φ.denote ⟨fun _ => H,fun _ => H⟩ i V ↔ P i V)
    (view : ∀ i V, P i V ↔ ∃ a Q, Md_at_d I H i a Q ∧ V = f a Q) :
    ∃ U, ∀ x, M.mem x U ↔ ∃ i V, P i V ∧ M.mem x V := by
  obtain ⟨U,u⟩ := md_schema_union_l h φ ⟨fun _ => H,fun _ => H⟩ (α := α)
    (fun i iα => by
      obtain ⟨a,Q,ha,_⟩ := hist.ready i iα
      exact ⟨f a Q,(read i _).mpr ((view i _).mpr ⟨a,Q,ha,rfl⟩)⟩)
    (fun i iα V W v w => by
      obtain ⟨a,Q,ha,_⟩ := hist.ready i iα
      exact ((md_col_read_l I hist.sequence.2.1 ha (view i V)).mp ((read i V).mp v)).trans
        (((md_col_read_l I hist.sequence.2.1 ha (view i W)).mp ((read i W).mp w)).symm))
  exact ⟨U,fun x => (u x).trans ⟨fun ⟨i,_,V,v,xv⟩ => ⟨i,V,(read i V).mp v,xv⟩,fun ⟨i,V,v,xv⟩ => by
    obtain ⟨a,Q,ha,_⟩ := (view i V).mp v
    exact ⟨i,md_at_index_l I hist ha,V,(read i V).mpr v,xv⟩⟩⟩

theorem md_history_unions_l (h : M.Models ZF) {ω κ c B z F H α : M.Domain}
    (hist : Md_stage_history_d I ω κ c B z F H α) :
    ∃ A E O ℓ T S D Q, Md_members_union_d I H A ∧ Md_pieces_union_d I H E ∧ Md_owners_union_d I H O ∧
      Md_labels_union_d I H ℓ ∧ Md_tree_union_d I H T ∧ Md_split_union_d I H S ∧
      Md_active_union_d I H D ∧ Md_ledger_union_d I H Q := by
  obtain ⟨A,hmembers⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_members_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_members_at_sat_l I ..) (fun i V => md_members_view_l I)
  obtain ⟨E,hpieces⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_pieces_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_pieces_at_sat_l I ..) (fun i V => md_pieces_view_l I)
  obtain ⟨O,howners⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_owners_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_owners_at_sat_l I ..) (fun i V => md_owners_view_l I)
  obtain ⟨ℓ,hlabels⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_labels_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_labels_at_sat_l I ..) (fun i V => md_labels_view_l I)
  obtain ⟨T,htree⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_tree_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_tree_at_sat_l I ..) (fun i V => md_tree_view_l I)
  obtain ⟨S,hsplit⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_split_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_split_at_sat_l I ..) (fun i V => md_split_view_l I)
  obtain ⟨D,hactive⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_active_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_active_at_sat_l I ..) (fun i V => md_active_view_l I)
  obtain ⟨Q,hledger⟩ := md_history_union_of_l I h hist
    {code := closedₛ md_ledger_at_m 𝒞 (.bound 2) (.bound 1) .newest}
    (fun i V => readₛ md_ledger_at_sat_l I ..) (fun i V => md_ledger_view_l I)
  exact ⟨A,E,O,ℓ,T,S,D,Q,hmembers,hpieces,howners,hlabels,htree,hsplit,hactive,hledger⟩

theorem md_at_restrict_l {H G i α Q : M.Domain} {a : Md_stage M}
    (r : M.IsRestrictionOf I G H α) : Md_at_d I G i a Q ↔ M.mem i α ∧ Md_at_d I H i a Q := by
  constructor
  · rintro ⟨s,is,p⟩
    obtain ⟨iα,is⟩ := (r.2 i s).mp is
    exact ⟨iα,s,is,p⟩
  · rintro ⟨iα,s,is,p⟩
    exact ⟨s,(r.2 i s).mpr ⟨iα,is⟩,p⟩

theorem md_schema_graph_l (Z : M.Models ZFC) {n} (φ : BinarySchema n) (η : Env M n) (α : M.Domain)
    (total : ∀ i, M.mem i α → ∃ V, φ.denote η i V)
    (unique : ∀ i, M.mem i α → ∀ V W, φ.denote η i V → φ.denote η i W → V = W) :
    ∃ G, M.IsSetFunction I G ∧ M.IsDomainOf I α G ∧
      ∀ i V, M.PairMember I i V G ↔ M.mem i α ∧ φ.denote η i V := by
  obtain ⟨_,G,g,gg⟩ := ZFC.collect_choice_l I Z φ η α total
  refine ⟨G,g.1,g.2.1,fun i V => ⟨fun iv => ⟨g.input_mem_of_pairMember iv,gg i V iv⟩,?_⟩⟩
  rintro ⟨ia,v⟩
  obtain ⟨W,_,iw⟩ := g.2.2 i ia
  exact unique i ia W V (gg i W iw) v ▸ iw

theorem md_history_column_l (Z : M.Models ZFC) {ω κ c B z F H α : M.Domain}
    (hist : Md_stage_history_d I ω κ c B z F H α) (φ : BinarySchema 1)
    {P : M.Domain → M.Domain → Prop} {f : Md_stage M → M.Domain → M.Domain}
    (read : ∀ i V, φ.denote ⟨fun _ => H,fun _ => H⟩ i V ↔ P i V)
    (view : ∀ i V, P i V ↔ ∃ a Q, Md_at_d I H i a Q ∧ V = f a Q) :
    ∃ G, M.IsSetFunction I G ∧ M.IsDomainOf I α G ∧ ∀ i V, M.PairMember I i V G ↔ P i V := by
  obtain ⟨G,g,dom,gr⟩ := md_schema_graph_l I Z φ ⟨fun _ => H,fun _ => H⟩ α
    (fun i iα => by
      obtain ⟨a,Q,ha,_⟩ := hist.ready i iα
      exact ⟨f a Q,(read i _).mpr ((view i _).mpr ⟨a,Q,ha,rfl⟩)⟩)
    (fun i iα V W v w => by
      obtain ⟨a,Q,ha,_⟩ := hist.ready i iα
      exact ((md_col_read_l I hist.sequence.2.1 ha (view i V)).mp ((read i V).mp v)).trans
        (((md_col_read_l I hist.sequence.2.1 ha (view i W)).mp ((read i W).mp w)).symm))
  refine ⟨G,g,dom,fun i V => (gr i V).trans ⟨fun h => (read i V).mp h.2,fun p => ?_⟩⟩
  obtain ⟨a,Q,ha,_⟩ := (view i V).mp p
  exact ⟨md_at_index_l I hist ha,(read i V).mpr p⟩

/-- 任意两个已完成阶段总能在一个已有阶段中同时读取。 -/
theorem md_history_upper_l (ext : Extensional M) {ω κ c B z F H α i j Q P : M.Domain} {a b : Md_stage M}
    (hist : Md_stage_history_d I ω κ c B z F H α) (ai : Md_at_d I H i a Q) (bj : Md_at_d I H j b P) :
    ∃ k v Q', Md_at_d I H k v Q' ∧ Md_stage_grow_d I a v ∧ Md_stage_grow_d I b v := by
  classical
  by_cases ij : M.mem i j
  · exact ⟨j,b,P,bj,(hist.grows ij ai bj).1,md_stage_grow_refl_l I (md_at_valid_l I hist bj).1.cores.graph⟩
  · exact ⟨i,a,Q,ai,md_stage_grow_refl_l I (md_at_valid_l I hist ai).1.cores.graph,
      (md_at_grow_le_l I ext hist ij bj ai).1⟩

end PseudocompactMAD
