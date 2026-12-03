import PseudocompactMAD.EscapePrefix

/-! # 在固定命中的高度以前搜索首个真分裂 -/

namespace PseudocompactMAD

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Md_compat_at_d / md_compat_at_m[𝒞] (ω C E S z Y B i p) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p, i, B) ∧ Md_compatible_d(ω, C, E, S, z, Y, p)⟫

private set_predicate Md_has_compat_d / md_has_compat_m[𝒞] (ω C E S z Y B i) in M using I :=
  ⟪∃ p, Md_compat_at_d(ω, C, E, S, z, Y, B, i, p)⟫

theorem md_compat_prefix_l (h : M.Models ZF) {ω C E S z o Y B i j p q : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (s : M.IsSetFunction I S)
    (bits : ∀ x, M.mem x B ↔ x = z ∨ x = o) (oi : M.IsOrdinal i)
    (ij : M.MemberSubset i j) (pos : Md_fat_pos_d I ω C E Y)
    (a : Md_compat_at_d I ω C E S z Y B i p) (b : Md_compat_at_d I ω C E S z Y B j q) :
    M.IsRestrictionOf I p q i := by
  obtain ⟨r,rq⟩ := ZF.exists_restriction h I q i
  have rf := rq.isSetFunctionFromTo b.1 ij
  have eq := md_compat_unique_l I h hω c s bits oi a.1 rf pos a.2 (md_compat_restrict_l I oi rq b.2)
  exact eq.symm ▸ rq

/-- 实际相容函数族的并仍是函数，定义域是各前缀定义域的并。 -/
theorem md_union_prefix_l (K : M.Models KP) {A δ B : M.Domain}
    (fn : ∀ p, M.mem p A → ∃ j, M.MemberSubset j δ ∧ M.IsSetFunctionFromTo I p j B)
    (chain : ∀ p q, M.mem p A → M.mem q A → M.MemberSubset p q ∨ M.MemberSubset q p)
    (total : ∀ j, M.mem j δ → ∃ p, M.mem p A ∧ ∃ b, M.PairMember I j b p) :
    ∃ p, M.IsSetFunctionFromTo I p δ B ∧
      (∀ j b, M.PairMember I j b p ↔ ∃ q, M.mem q A ∧ M.PairMember I j b q) ∧
      ∀ q, M.mem q A → M.MemberSubset q p := by
  obtain ⟨W,w⟩ := KP.exists_union K A
  have ww j b : M.PairMember I j b W ↔ ∃ p, M.mem p A ∧ M.PairMember I j b p := by
    constructor
    · rintro ⟨v,c,vw⟩
      obtain ⟨p,pa,vp⟩ := (w v).mp vw
      exact ⟨p,pa,v,c,vp⟩
    · rintro ⟨p,pa,v,c,vp⟩
      exact ⟨v,c,(w v).mpr ⟨p,pa,vp⟩⟩
  have both {j b} (jb : M.PairMember I j b W) : M.mem j δ ∧ M.mem b B := by
    obtain ⟨p,pa,jp⟩ := (ww j b).mp jb
    obtain ⟨i,il,ip⟩ := fn p pa
    exact ⟨il j (ip.input_mem_of_pairMember jp),ip.output_mem_of_pairMember jp⟩
  refine ⟨W,⟨⟨?_,?_⟩,fun j => ⟨fun jd => ?_,fun ⟨b,jb⟩ => (both jb).1⟩,?_⟩,ww,
    fun q qa v vq => (w v).mpr ⟨q,qa,vq⟩⟩
  · intro v vw
    obtain ⟨p,pa,vp⟩ := (w v).mp vw
    obtain ⟨_,_,fp⟩ := fn p pa
    exact fp.1.1 v vp
  · intro j b e jb je
    obtain ⟨p,pa,jp⟩ := (ww j b).mp jb
    obtain ⟨q,qa,jq⟩ := (ww j e).mp je
    obtain ⟨_,_,fp⟩ := fn p pa
    obtain ⟨_,_,fq⟩ := fn q qa
    exact (chain p q pa qa).elim
      (fun pq => fq.1.2 j b e (md_pair_mono_l I pq jp) jq)
      (fun qp => fp.1.2 j b e jp (md_pair_mono_l I qp jq))
  · obtain ⟨p,pa,b,jb⟩ := total j jd
    exact ⟨b,(ww j b).mpr ⟨p,pa,jb⟩⟩
  · intro j jd
    obtain ⟨p,pa,b,jb⟩ := total j jd
    have jb' := (ww j b).mpr ⟨p,pa,jb⟩
    exact ⟨b,(both jb').2,jb'⟩

/-- 固定分裂在更高处命中。若此前始终只有一侧胖正，唯一的相容前缀可以逐级延拓到该高度。 -/
theorem md_true_split_hit_l (h : M.Models ZF) {ω κ C E B S z o i p Y : M.Domain}
    (hω : M.IsOmega ω) (c : Md_blocks_d I ω C) (ok : M.IsOrdinal κ)
    (spl : Md_fat_splitting_d I ω κ C E B S)
    (bits : ∀ x, M.mem x B ↔ x = z ∨ x = o) (ne : z ≠ o)
    (ik : M.mem i κ) (pos : Md_fat_pos_d I ω C E Y) (a : Md_compat_at_d I ω C E S z Y B i p) :
    ∃ j q, M.mem j κ ∧ Md_compat_at_d I ω C E S z Y B j q ∧
      M.IsRestrictionOf I p q i ∧ Md_true_split_d I ω C E S Y q := by
  apply Classical.byContradiction
  intro no
  let K := ZF.modelsKP h
  have stopped {j q} (jk : M.mem j κ) (b : Md_compat_at_d I ω C E S z Y B j q) :
      ¬ Md_true_split_d I ω C E S Y q := by
    intro hit
    rcases ok.wellOrder.linear.compare i ik j jk with eq | lt | gt
    · have e := h.1.eq_of_same_members i j eq
      exact no ⟨j,q,jk,b,md_compat_prefix_l I h hω c spl.function bits (ok.mem ik)
        (fun _ => (eq _).mp) pos a b,hit⟩
    · exact no ⟨j,q,jk,b,md_compat_prefix_l I h hω c spl.function bits (ok.mem ik) ((ok.mem jk).transitive i lt) pos a b,hit⟩
    · obtain ⟨v,_,iv⟩ := a.1.2.2 j gt
      obtain ⟨U,L,R,qu,s,rej⟩ := a.2 j v iv q
        (md_compat_prefix_l I h hω c spl.function bits (ok.mem jk) ((ok.mem ik).transitive j gt) pos b a)
      exact md_split_reject_l I h.1 spl.function qu s
        (rej.elim (fun hr => .inr hr.2) (fun hl => .inl hl.2)) hit
  obtain ⟨β,bk,_,endAt⟩ := spl.cofinal Y pos i ik
  let η := ((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push C).push E).push S).push z).push Y).push B
  let φ : UnarySchema 7 := {
    code := closedₛ md_has_compat_m 𝒞 (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat j : φ.denote η j ↔ Md_has_compat_d I ω C E S z Y B j :=
    readₛ md_has_compat_sat_l I h.1 ..
  have all : Md_has_compat_d I ω C E S z Y B β := by
    apply (ok.mem bk).inductionWithin (Md_has_compat_d I ω C E S z Y B)
    · obtain ⟨D,d⟩ := ZF.separation_exists_d h φ.neg η β
      exact ⟨D,fun j => (d j).trans (and_congr_right fun _ => not_congr (sat j))⟩
    · intro j oj jb ih
      have jk := jb.elim (fun e => e.symm ▸ bk) (ok.transitive β bk j)
      rcases oj.classify h.1 with zero | ⟨a,oa,aj⟩ | lim
      · have rel : M.IsSetRelation I j := fun x xj => (zero x xj).elim
        have empty {i b} (ib : M.PairMember I i b j) : False := ib.elim fun x hx => zero x hx.2
        exact ⟨j,⟨⟨rel,fun i b c ib _ => (empty ib).elim⟩,fun i => ⟨fun ji => (zero i ji).elim,fun ⟨_,e⟩ => (empty e).elim⟩,
          fun x xj => (zero x xj).elim⟩,fun i b ib => (empty ib).elim⟩
      · obtain ⟨p,ip⟩ := ih a aj.predecessor_mem
        have ak := ok.transitive j jk a aj.predecessor_mem
        obtain ⟨U,pu⟩ := spl.total a ak p ip.1
        obtain ⟨L,R,l⟩ := md_slice_exists_l K Y U
        have bad : Md_fat_cover_d I ω C E L ∨ Md_fat_cover_d I ω C E R := by
          classical
          by_cases lc : Md_fat_cover_d I ω C E L
          · exact .inl lc
          · exact .inr (Classical.byContradiction fun rc => stopped ak ip ⟨U,L,R,pu,l,
              ⟨md_support_sub_l I pos.1 (fun x hx => ((l.1 x).mp hx).1),lc⟩,
              ⟨md_support_sub_l I pos.1 (fun x hx => ((l.2 x).mp hx).1),rc⟩⟩)
        obtain ⟨b,bb,reject⟩ : ∃ b, M.mem b B ∧
            ((b = z ∧ Md_fat_cover_d I ω C E R) ∨ (b ≠ z ∧ Md_fat_cover_d I ω C E L)) := by
          rcases bad with l | r
          · exact ⟨o,(bits o).mpr (.inr rfl),.inr ⟨ne.symm,l⟩⟩
          · exact ⟨z,(bits z).mpr (.inl rfl),.inl ⟨rfl,r⟩⟩
        obtain ⟨q,qf,pq,bq⟩ := md_append_fn_l I K oa oj aj ip.1 bb
        exact ⟨q,qf,md_compat_append_l I K oa aj qf pq bq ip.2 ⟨U,L,R,pu,l,reject⟩⟩
      · let ψ : BinarySchema 7 := {
          code := closedₛ md_compat_at_m 𝒞 (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
            (.bound 3) (.bound 2) (.bound 1) .newest }
        have read a p : ψ.denote η a p ↔ Md_compat_at_d I ω C E S z Y B a p :=
          readₛ md_compat_at_sat_l I h.1 ..
        obtain ⟨A,ap⟩ := ZF.exists_functionalImageOn h ψ η j
          (fun a aj => (ih a aj).imp fun p hp => (read a p).mpr hp)
          (fun a aj p q pa qa => md_compat_unique_l I h hω c spl.function bits (oj.mem aj)
            ((read a p).mp pa).1 ((read a q).mp qa).1 pos ((read a p).mp pa).2 ((read a q).mp qa).2)
        have rel p : M.mem p A ↔ ∃ a, M.mem a j ∧ Md_compat_at_d I ω C E S z Y B a p :=
          (ap p).trans (exists_congr fun a => and_congr_right fun _ => read a p)
        have chain : ∀ p q, M.mem p A → M.mem q A → M.MemberSubset p q ∨ M.MemberSubset q p := by
          intro p q hp hq
          obtain ⟨a,aj,ha⟩ := (rel p).mp hp
          obtain ⟨b,bj,hb⟩ := (rel q).mp hq
          have cmp {a b p q} (aj : M.mem a j) (ab : M.MemberSubset a b)
              (ha : Md_compat_at_d I ω C E S z Y B a p) (hb : Md_compat_at_d I ω C E S z Y B b q) :
              M.MemberSubset p q :=
            (Descriptive.ds_restrict_iff_l I ha.1 hb.1.1).mp
              (md_compat_prefix_l I h hω c spl.function bits (oj.mem aj) ab pos ha hb)
          rcases oj.wellOrder.linear.compare a aj b bj with e | lt | gt
          · exact .inl (cmp aj (fun x => (e x).mp) ha hb)
          · exact .inl (cmp aj ((oj.mem bj).transitive a lt) ha hb)
          · exact .inr (cmp bj ((oj.mem aj).transitive b gt) hb ha)
        obtain ⟨W,ww,pairs,sub⟩ := md_union_prefix_l I K
          (fun p pa => ((rel p).mp pa).imp fun a ha => ⟨oj.transitive a ha.1,ha.2.1⟩) chain (by
            intro a aj
            obtain ⟨b,bj,ab⟩ := lim.2.2 a aj
            obtain ⟨p,bp⟩ := ih b bj
            exact ⟨p,(rel p).mpr ⟨b,bj,bp⟩,(bp.1.2.2 a ab).imp fun x xd => xd.2⟩)
        refine ⟨W,ww,fun a x ax t ta => ?_⟩
        obtain ⟨b,bj,ab⟩ := lim.2.2 a (ww.input_mem_of_pairMember ax)
        obtain ⟨p,pb⟩ := ih b bj
        have pw := (Descriptive.ds_restrict_iff_l I pb.1 ww.1).mpr (sub p ((rel p).mpr ⟨b,bj,pb⟩))
        obtain ⟨d,dp⟩ := ZF.exists_restriction h I p a
        have eq := (md_restrict_trans_l I dp pw ((oj.mem bj).transitive a ab)).eq h.1 ta
        exact eq ▸ pb.2 a x ((pw.2 a x).mpr ⟨ab,ax⟩) d dp
  obtain ⟨r,rp⟩ := all
  exact stopped bk rp (endAt r rp.1)

end PseudocompactMAD
