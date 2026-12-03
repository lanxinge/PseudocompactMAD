import PseudocompactMAD.DyadicDigits

/-! # 用整数部分和有限二进小数编码二进有理数 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_dy_code_d / md_dy_code_m[𝒞] (q s n A) in M using I :=
  ⟪∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(q,p,A) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,s,n)⟫

theorem md_dy_code_l (s n A : M.Domain) : ∃ q, Md_dy_code_d I q s n A := by
  obtain ⟨p,sn⟩ := I.total s n
  exact (I.total p A).imp fun q c => ⟨p,c,sn⟩

private theorem md_dy_decode_l {q s n A t m B : M.Domain}
    (a : Md_dy_code_d I q s n A) (b : Md_dy_code_d I q t m B) : s = t ∧ n = m ∧ A = B := by
  obtain ⟨p,c,sn⟩ := a
  obtain ⟨w,d,tm⟩ := b
  obtain ⟨rfl,ab⟩ := I.injective c d
  exact ⟨(I.injective sn tm).1,(I.injective sn tm).2,ab⟩

private theorem md_dy_code_unique_l {q r s n A : M.Domain}
    (a : Md_dy_code_d I q s n A) (b : Md_dy_code_d I r s n A) : q = r := by
  obtain ⟨p,c,sn⟩ := a
  obtain ⟨w,d,tm⟩ := b
  obtain rfl := I.unique sn tm
  exact I.unique c d

set_predicate Md_dy_member_d / md_dy_member_m[𝒞] (ω z o q) in M using I :=
  ⟪∃ s n A, Md_dy_code_d(q,s,n,A) ∧
    (Formula.satisfies_extensionalEq_iff_eq(s,z) ∨ Formula.satisfies_extensionalEq_iff_eq(s,o)) ∧
    n ∈ ω ∧ A ⊆ ω ∧ Finite_d(ω,A)⟫

structure Md_dyadic_d (ω z o Q : M.Domain) : Prop where
  zero : ∀ x, ¬ M.mem x z
  zw : M.mem z ω
  distinct : z ≠ o
  members : ∀ q, M.mem q Q ↔ Md_dy_member_d I ω z o q

/-- 符号 z 对应整数 n，符号 o 对应整数 −n−1，小数部分总是非负。 -/
theorem md_dyadic_l (h : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    ∃ z o Q, Md_dyadic_d I ω z o Q := by
  let K := ZF.modelsKP h
  obtain ⟨z,e,zw⟩ := hω.1.1
  obtain ⟨o,zo,_⟩ := hω.1.2 z zw
  have ne : z ≠ o := fun r => e z (r.symm ▸ zo.predecessor_mem)
  obtain ⟨D,d⟩ := KP.exists_pair K z o
  obtain ⟨P,p⟩ := ZF.exists_cartesianProduct h I D ω
  obtain ⟨W,w⟩ := ZF.exists_powerSet h ω
  obtain ⟨X,x⟩ := ZF.exists_cartesianProduct h I P W
  let φ : UnarySchema 3 := {code := closedₛ md_dy_member_m 𝒞 (.bound 3) (.bound 2) (.bound 1) .newest}
  let η := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push z |>.push o
  have sat q : φ.denote η q ↔ Md_dy_member_d I ω z o q := readₛ md_dy_member_sat_l I h.1 ..
  obtain ⟨Q,q⟩ := ZF.separation_exists_d h φ η X
  refine ⟨z,o,Q,e,zw,ne,fun r => (q r).trans ⟨fun k => (sat r).mp k.2,?_⟩⟩
  intro data
  have value := data
  obtain ⟨s,n,A,⟨t,c,sn⟩,tag,nw,aw,_⟩ := data
  exact ⟨(x r).mpr ⟨t,(p t).mpr ⟨s,(d s).mpr tag,n,nw,sn⟩,A,(w A).mpr aw,c⟩,(sat r).mpr value⟩

set_predicate Md_whole_lt_d / md_whole_lt_m (z s n t m) in M :=
  ⟪(¬ Formula.satisfies_extensionalEq_iff_eq(s,z) ∧ Formula.satisfies_extensionalEq_iff_eq(t,z)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(s,t) ∧
      ((Formula.satisfies_extensionalEq_iff_eq(s,z) ∧ n ∈ m) ∨
       (¬ Formula.satisfies_extensionalEq_iff_eq(s,z) ∧ m ∈ n)))⟫

set_predicate Md_dy_lt_d / md_dy_lt_m[𝒞] (z q r) in M using I :=
  ⟪∃ s n A t m B, Md_dy_code_d(q,s,n,A) ∧ Md_dy_code_d(r,t,m,B) ∧
    (Md_whole_lt_d(z,s,n,t,m) ∨ (Formula.satisfies_extensionalEq_iff_eq(s,t) ∧
      Formula.satisfies_extensionalEq_iff_eq(n,m) ∧ Md_frac_lt_d(A,B)))⟫

theorem md_dy_lt_read_l {z q r s n A t m B : M.Domain}
    (a : Md_dy_code_d I q s n A) (b : Md_dy_code_d I r t m B) :
    Md_dy_lt_d I z q r ↔ Md_whole_lt_d z s n t m ∨ (s = t ∧ n = m ∧ Md_frac_lt_d A B) := by
  refine ⟨?_,fun c => ⟨s,n,A,t,m,B,a,b,c⟩⟩
  rintro ⟨u,i,F,v,j,G,c,d,lt⟩
  obtain ⟨rfl,rfl,rfl⟩ := md_dy_decode_l I a c
  obtain ⟨rfl,rfl,rfl⟩ := md_dy_decode_l I b d
  exact lt

private theorem md_whole_trans_l {ω z s n t m u k : M.Domain}
    (o : M.IsOrdinal ω) (nw : M.mem n ω) (kw : M.mem k ω)
    (a : Md_whole_lt_d z s n t m) (b : Md_whole_lt_d z t m u k) : Md_whole_lt_d z s n u k := by
  rcases a with ⟨sz,tz⟩ | ⟨rfl,a⟩
  · rcases b with ⟨nt,_⟩ | ⟨e,_⟩
    · exact (nt tz).elim
    · exact .inl ⟨sz,e ▸ tz⟩
  · rcases b with cross | ⟨rfl,b⟩
    · exact .inl cross
    · rcases a with ⟨sz,nm⟩ | ⟨sz,mn⟩
      · exact .inr ⟨rfl,.inl ⟨sz,(o.mem kw).transitive m
          (b.elim And.right (fun x => (x.1 sz).elim)) n nm⟩⟩
      · exact .inr ⟨rfl,.inr ⟨sz,(o.mem nw).transitive m mn k
          (b.elim (fun x => (sz x.1).elim) And.right)⟩⟩

theorem md_dy_trans_l {ω z o Q q r p : M.Domain} (w : M.IsOrdinal ω)
    (ext : Extensional M) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) (rq : M.mem r Q) (pq : M.mem p Q)
    (qr : Md_dy_lt_d I z q r) (rp : Md_dy_lt_d I z r p) : Md_dy_lt_d I z q p := by
  obtain ⟨s,n,A,a,_,nw,aw,_⟩ := (d.members q).mp qq
  obtain ⟨t,m,B,b,_,mw,bw,_⟩ := (d.members r).mp rq
  obtain ⟨u,k,C,c,_,kw,cw,_⟩ := (d.members p).mp pq
  apply (md_dy_lt_read_l I a c).mpr
  rcases (md_dy_lt_read_l I a b).mp qr with first | ⟨rfl,rfl,fd⟩
  · rcases (md_dy_lt_read_l I b c).mp rp with next | ⟨rfl,rfl,_⟩
    · exact .inl (md_whole_trans_l w nw kw first next)
    · exact .inl first
  · rcases (md_dy_lt_read_l I b c).mp rp with next | ⟨rfl,rfl,bd⟩
    · exact .inl next
    · exact .inr ⟨rfl,rfl,md_frac_trans_l ext w bw cw fd bd⟩

theorem md_dy_irrefl_l {ω z o Q q : M.Domain} (w : M.IsOrdinal ω)
    (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) : ¬ Md_dy_lt_d I z q q := by
  obtain ⟨s,n,A,a,_,nw,_,_⟩ := (d.members q).mp qq
  intro bad
  rcases (md_dy_lt_read_l I a a).mp bad with whole | ⟨_,_,i,ia,no,_⟩
  · rcases whole with ⟨ns,sz⟩ | ⟨_,lt⟩
    · exact ns sz
    · exact w.wellOrder.linear.irrefl n nw (lt.elim And.right And.right)
  · exact no ia

theorem md_dy_cmp_l (h : M.Models ZF) {ω z o Q q r : M.Domain}
    (w : M.IsOrdinal ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) (rr : M.mem r Q) :
    q = r ∨ Md_dy_lt_d I z q r ∨ Md_dy_lt_d I z r q := by
  obtain ⟨s,n,A,a,st,nw,aw,_⟩ := (d.members q).mp qq
  obtain ⟨t,m,B,b,tt,mw,bw,_⟩ := (d.members r).mp rr
  have left := (md_dy_lt_read_l I (z := z) a b).mpr
  have right := (md_dy_lt_read_l I (z := z) b a).mpr
  have same (st : s = t) (nm : n = m) :
      q = r ∨ Md_dy_lt_d I z q r ∨ Md_dy_lt_d I z r q := by
    -- 这里只处理整数部分相等时的小数首差。
    exact (md_frac_cmp_l h w aw bw).elim
      (fun e => .inl (md_dy_code_unique_l I a (st.symm ▸ nm.symm ▸ e.symm ▸ b)))
      (fun lt => .inr (lt.imp (fun c => left (.inr ⟨st,nm,c⟩)) (fun c => right (.inr ⟨st.symm,nm.symm,c⟩))))
  rcases st with rfl | rfl <;> rcases tt with rfl | rfl
  · rcases w.wellOrder.linear.compare n nw m mw with eq | nm | mn
    · exact same rfl (h.1.eq_of_same_members n m eq)
    · exact .inr (.inl (left (.inl (.inr ⟨rfl,.inl ⟨rfl,nm⟩⟩))))
    · exact .inr (.inr (right (.inl (.inr ⟨rfl,.inl ⟨rfl,mn⟩⟩))))
  · exact .inr (.inr (right (.inl (.inl ⟨d.distinct.symm,rfl⟩))))
  · exact .inr (.inl (left (.inl (.inl ⟨d.distinct.symm,rfl⟩))))
  · rcases w.wellOrder.linear.compare n nw m mw with eq | nm | mn
    · exact same rfl (h.1.eq_of_same_members n m eq)
    · exact .inr (.inr (right (.inl (.inr ⟨rfl,.inr ⟨d.distinct.symm,nm⟩⟩))))
    · exact .inr (.inl (left (.inl (.inr ⟨rfl,.inr ⟨d.distinct.symm,mn⟩⟩))))

theorem md_dy_dense_l (h : M.Models ZF) {ω z o Q q r : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (qq : M.mem q Q) (rr : M.mem r Q)
    (qr : Md_dy_lt_d I z q r) :
    ∃ p, M.mem p Q ∧ Md_dy_lt_d I z q p ∧ Md_dy_lt_d I z p r := by
  obtain ⟨s,n,A,a,sg,nw,aw,af⟩ := (d.members q).mp qq
  obtain ⟨t,m,B,b,_,_,bw,_⟩ := (d.members r).mp rr
  have middle {F} (fw : M.MemberSubset F ω) (ff : Finite_d I ω F) (lt : Md_frac_lt_d A F)
      (fr : Md_whole_lt_d z s n t m ∨ (s = t ∧ n = m ∧ Md_frac_lt_d F B)) :
      ∃ p, M.mem p Q ∧ Md_dy_lt_d I z q p ∧ Md_dy_lt_d I z p r :=
    (md_dy_code_l I s n F).imp fun p c =>
      ⟨(d.members p).mpr ⟨s,n,F,c,sg,nw,fw,ff⟩,(md_dy_lt_read_l I a c).mpr (.inr ⟨rfl,rfl,lt⟩),
        (md_dy_lt_read_l I c b).mpr fr⟩
  rcases (md_dy_lt_read_l I a b).mp qr with whole | ⟨st,nm,i,ib,ia,agree⟩
  · obtain ⟨F,fw,ff,lt,_⟩ := md_frac_extend_l I h hω aw af d.zw
    exact middle fw ff lt (.inl whole)
  · obtain ⟨F,fw,ff,lt,keep⟩ := md_frac_extend_l I h hω aw af (bw i ib)
    exact middle fw ff lt (.inr ⟨st,nm,i,ib,fun x => ia ((keep i (.inr rfl)).mpr x),
      fun j ji => (keep j (.inl ji)).symm.trans (agree j ji)⟩)

set_predicate Md_dy_band_d / md_dy_band_m[𝒞] (z o n L U) in M using I :=
  ⟪Md_dy_code_d(L,o,n,z) ∧ Md_dy_code_d(U,z,n,z)⟫

theorem md_dy_band_l (h : M.Models ZF) {ω z o Q n : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (nw : M.mem n ω) :
    ∃ L U, M.mem L Q ∧ M.mem U Q ∧ Md_dy_band_d I z o n L U := by
  obtain ⟨L,l⟩ := md_dy_code_l I o n z
  obtain ⟨U,u⟩ := md_dy_code_l I z n z
  have zw : M.MemberSubset z ω := fun x xz => (d.zero x xz).elim
  have fin := ZF.finite_empty_l I h hω d.zero
  exact ⟨L,U,(d.members L).mpr ⟨o,n,z,l,.inr rfl,nw,zw,fin⟩,(d.members U).mpr ⟨z,n,z,u,.inl rfl,nw,zw,fin⟩,l,u⟩

/-- 整数端点 −n−1 与 n 的开区间最终包含任意两个二进有理数。 -/
theorem md_dy_band_large_l (K : M.Models KP) {ω z o Q l u : M.Domain}
    (hω : M.IsOmega ω) (d : Md_dyadic_d I ω z o Q) (lq : M.mem l Q) (uq : M.mem u Q) :
    ∃ b, M.mem b ω ∧ ∀ n L U, M.mem n ω → M.mem b n → Md_dy_band_d I z o n L U →
      Md_dy_lt_d I z L l ∧ Md_dy_lt_d I z u U := by
  obtain ⟨s,i,A,a,sg,iw,_⟩ := (d.members l).mp lq
  obtain ⟨t,j,B,c,tg,jw,_⟩ := (d.members u).mp uq
  obtain ⟨b,bw,_,_,past⟩ := md_omega_max_l K hω iw jw
  refine ⟨b,bw,fun n L U nw bn ends => ?_⟩
  obtain ⟨in',jn⟩ := past n nw bn
  refine ⟨(md_dy_lt_read_l I ends.1 a).mpr (.inl ?_), (md_dy_lt_read_l I c ends.2).mpr (.inl ?_)⟩
  · exact sg.elim (fun sz => .inl ⟨d.distinct.symm,sz⟩)
      (fun so => .inr ⟨so.symm,.inr ⟨d.distinct.symm,in'⟩⟩)
  · exact tg.elim (fun tz => .inr ⟨tz,.inl ⟨tz,jn⟩⟩)
      (fun to => .inl ⟨fun tz => d.distinct (tz.symm.trans to),rfl⟩)

end PseudocompactMAD
