import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SplitStages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.SplitStages
open Oracle Enumeration StageApprox
noncomputable section
open scoped Classical


set_option maxHeartbeats 800000
private theorem sidePR : Primrec side :=
  (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1)).decide
private theorem indexPR : Primrec index := Primrec.nat_div.comp .id (.const 4)
private theorem jumpPR : Primrec jump := sidePR.comp (Primrec.nat_div.comp .id (.const 2))

private theorem memPR : PrimrecRel (fun (l : History) (v : Bool × ℕ) => v ∈ l) :=
  (PrimrecRel.exists_mem_list (Primrec.eq (α := Bool × ℕ))).of_eq (by simp)

private theorem answerPR : Primrec₂ (fun a : History × Bool => full (partSet a.1 a.2)) := by
  apply Primrec.option_some.comp
  unfold bit
  apply PrimrecPred.decide
  exact memPR.comp (Primrec.fst.comp .fst) ((Primrec.snd.comp .fst).pair .snd)

private theorem usePR : Primrec use := by
  have h : Primrec (fun l : Log => l.foldr (fun q u => max (q.1+1) u) 0) :=
    Primrec.list_foldr (h := fun (_ : Log) (a : (ℕ × Bool) × ℕ) => max (a.1.1+1) a.2) .id (.const 0)
      (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
        (Primrec.snd.comp .snd)).to₂
  apply h.of_eq
  intro l
  induction l <;> simp_all [use]

variable {α : Type} [Primcodable α] {l : α → History} {p s x : α → ℕ} {d : α → Data}

private theorem simPR (hl : Primrec l) (hp : Primrec p) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => simulate (index (p a)) (full (partSet (l a) (side (p a)))) (x a) (s a) :=
  (uniform _ answerPR).2.comp ((indexPR.comp hp).pair
    ((hl.pair (sidePR.comp hp)).pair (hx.pair hs)))

private theorem valuePR (hl : Primrec l) (hp : Primrec p) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => value (l a) (p a) (x a) (s a) :=
  (output_pr.comp (simPR hl hp hx hs)).of_eq fun _ => (correspondence ..).2

private theorem costPR (hl : Primrec l) (hp : Primrec p) (hx : Primrec x) (hs : Primrec s) :
    Primrec fun a => cost (l a) (p a) (x a) (s a) :=
  (usePR.comp (Primrec.snd.comp (simPR hl hp hx hs))).of_eq fun _ => by
    rw [(correspondence ..).1]; rfl

private theorem charPR (b : ℕ) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun a => characteristic (WStage b (s a)) (x a) := by
  apply (Primrec.ite (EnumConversions.stagesProof.1.comp
    ((Primrec.const b).pair (hs.pair hx))) (.const 1) (.const 0)).of_eq
  intro a
  by_cases h : x a ∈ WStage b (s a) <;> simp [characteristic, bit, h]

private theorem scanPR (b : ℕ) (hl : Primrec l) (hp : Primrec p) (hs : Primrec s) :
    Primrec fun a => scan b (l a) (p a) (s a) (s a) := by
  unfold scan
  refine Primrec.nat_rec' hs (.const ((0,0) : Mark)) (h := fun a (v : ℕ × Mark) => if v.2.1 = v.1 ∧ value (l a) (p a) v.1 (s a) = some (characteristic (WStage b (s a)) v.1) then (v.1+1, max v.2.2 (cost (l a) (p a) v.1 (s a))) else v.2) ?_
  have i : Primrec (fun a : α × ℕ × Mark => a.2.1) := Primrec.fst.comp .snd
  have r : Primrec (fun a : α × ℕ × Mark => a.2.2) := Primrec.snd.comp .snd
  exact Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp r) i).and
    (Primrec.eq.comp (valuePR (hl.comp .fst) (hp.comp .fst) i (hs.comp .fst))
      (Primrec.option_some.comp (charPR b (hs.comp .fst) i))))
    ((Primrec.succ.comp i).pair (Primrec.nat_max.comp (Primrec.snd.comp r)
      (costPR (hl.comp .fst) (hp.comp .fst) i (hs.comp .fst)))) r


private theorem updatePR (b : ℕ) (hs : Primrec s) (hd : Primrec d) (hp : Primrec p) :
    Primrec fun a => update b (s a) (d a) (p a) := by
  have ho := (Primrec.list_getD ((0,0) : Mark)).comp (Primrec.snd.comp hd) hp
  have hl := Primrec.fst.comp hd
  have hm := scanPR b hl hp hs
  exact Primrec.ite (Primrec.eq.comp (jumpPR.comp hp) (.const true))
    (Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp ho) (.const 0)).and
      (Primrec.eq.comp (Primrec.option_isSome.comp
        (valuePR hl hp (indexPR.comp hp) hs)) (.const true)))
      ((Primrec.const 1).pair (Primrec.nat_max.comp (Primrec.snd.comp ho)
        (costPR hl hp (indexPR.comp hp) hs))) ho)
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp ho) (Primrec.fst.comp hm))
      ((Primrec.fst.comp hm).pair (Primrec.nat_max.comp (Primrec.snd.comp ho)
        (Primrec.snd.comp hm))) ho)

private theorem recvPR (b : ℕ) (hs : Primrec s) (hd : Primrec d) (hx : Primrec x) :
    Primrec fun a => receiver b (s a) (d a) (x a) := by
  apply Primrec.not.comp
  refine Primrec.option_getD.comp ?_ (.const true)
  unfold topSide
  refine Primrec.nat_rec' (Primrec.succ.comp hs) (.const (none : Option Bool))
    (h := fun a v => if v.2 = none ∧ x a < (update b (s a) (d a) v.1).2
      then some (side v.1) else v.2) ?_
  have i : Primrec (fun a : α × ℕ × Option Bool => a.2.1) := Primrec.fst.comp .snd
  have r : Primrec (fun a : α × ℕ × Option Bool => a.2.2) := Primrec.snd.comp .snd
  exact Primrec.ite ((Primrec.eq.comp r (.const none)).and
    (Primrec.nat_lt.comp (hx.comp .fst)
      (Primrec.snd.comp (updatePR b (hs.comp .fst) (hd.comp .fst) i))))
    (Primrec.option_some.comp (sidePR.comp i)) r

private theorem freshPR (c : ℕ) (hs : Primrec s) (hd : Primrec d) :
    PrimrecPred fun a => fresh c (s a) (d a) := by
  have z := Primrec.fst.comp (Primrec.unpair.comp hs)
  have hl := Primrec.fst.comp hd
  exact (EnumConversions.stagesProof.1.comp ((Primrec.const c).pair
    ((Primrec.snd.comp (Primrec.unpair.comp hs)).pair z))).and
    ((memPR.comp hl ((Primrec.const false).pair z)).not.and
      (memPR.comp hl ((Primrec.const true).pair z)).not)

private theorem injuryPR (c b : ℕ) (hs : Primrec s) (hd : Primrec d) (hp : Primrec p) :
    PrimrecPred fun a => injury c b (s a) (d a) (p a) := by
  have z := Primrec.fst.comp (Primrec.unpair.comp hs)
  exact (freshPR c hs hd).and ((Primrec.eq.comp (sidePR.comp hp) (recvPR b hs hd z)).and
    (Primrec.nat_lt.comp z (Primrec.snd.comp (updatePR b hs hd hp))))

theorem statePR (c b : ℕ) : Primrec (state c b) := by
  apply Primrec.nat_rec₁
  have z : Primrec (fun a : ℕ × Data => a.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .fst)
  refine Primrec.pair (Primrec.ite (freshPR c .fst .snd)
    (Primrec.list_cons.comp ((recvPR b .fst .snd z).pair z) (Primrec.fst.comp .snd))
    (Primrec.fst.comp .snd)) ?_
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp .fst))
    (Primrec.ite (injuryPR c b (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd)
      (.const (0,0)) (updatePR b (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd)).to₂


variable (c b : ℕ)

theorem next (s : ℕ) : state c b (s+1) = step c b s (state c b s) := rfl

theorem entry (s : ℕ) (i : Bool) (x : ℕ) :
    x ∈ approx c b i (s+1) ↔
    (fresh c s (state c b s) ∧ i = receiver b s (state c b s) s.unpair.1 ∧
      x = s.unpair.1) ∨ x ∈ approx c b i s := by
  unfold approx partSet
  rw [next]
  by_cases h : fresh c s (state c b s) <;> simp [step,h]

theorem mono (i : Bool) : Monotone (approx c b i) :=
  monotone_nat_of_le_succ fun s x h => (entry c b s i x).mpr (.inr h)

theorem present (i : Bool) : Presentation (approx c b i) (piece c b i) := by
  refine ⟨?_,?_,mono c b i,rfl⟩
  · apply Primrec.to_comp
    unfold bit
    apply PrimrecPred.decide
    exact memPR.comp (Primrec.fst.comp ((statePR c b).comp .fst))
      ((Primrec.const i).pair .snd)
  · intro s
    apply (((state c b s).1.finite_toSet).image Prod.snd).subset
    exact fun x hx => ⟨(i,x),hx,rfl⟩

theorem separate : Disjoint (piece c b false) (piece c b true) := by
  have aux (s x : ℕ) : x ∈ approx c b false s → x ∈ approx c b true s → False := by
    induction s with
    | zero => simp [approx,partSet,state]
    | succ s ih =>
      rw [entry,entry]
      rintro (⟨h,e,rfl⟩|hf) (⟨g,f,hx⟩|ht)
      · exact Bool.false_ne_true (e.trans f.symm)
      · exact h.2.2 ht
      · subst x
        exact g.2.1 hf
      · exact ih hf ht
  apply Set.disjoint_left.mpr
  intro x h g
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp g
  exact aux (max s t) x (mono c b false (le_max_left ..) hs)
    (mono c b true (le_max_right ..) ht)

theorem covers : W c = piece c b false ∪ piece c b true := by
  ext x
  constructor
  · intro h
    rw [← (EnumConversions.stagesProof.2 c).2.2, Set.mem_iUnion] at h
    obtain ⟨t,ht⟩ := h
    let s := Nat.pair x t
    have ex : s.unpair.1 = x := by simp [s]
    have et : s.unpair.2 = t := by simp [s]
    by_cases hf : x ∈ approx c b false s
    · exact .inl (Set.mem_iUnion.mpr ⟨s,hf⟩)
    by_cases hg : x ∈ approx c b true s
    · exact .inr (Set.mem_iUnion.mpr ⟨s,hg⟩)
    have freshS : fresh c s (state c b s) := by
      unfold fresh
      rw [ex,et]
      exact ⟨ht,hf,hg⟩
    have hm := (entry c b s (receiver b s (state c b s) s.unpair.1) x).mpr
      (.inl ⟨freshS,rfl,ex.symm⟩)
    cases he : receiver b s (state c b s) s.unpair.1 <;> rw [he] at hm
    · exact .inl (Set.mem_iUnion.mpr ⟨s+1,hm⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨s+1,hm⟩)
  · have sub (i : Bool) : x ∈ piece c b i → x ∈ W c := by
      intro h
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
      induction s with
      | zero => simp [approx,state,partSet] at hs
      | succ s ih =>
        rcases (entry c b s i x).mp hs with ⟨g,_,e⟩|g
        · rw [e,← (EnumConversions.stagesProof.2 c).2.2]
          exact Set.mem_iUnion.mpr ⟨_,g.1⟩
        · exact ih g
    exact fun h => Or.elim h (sub false) (sub true)


theorem inactive (s p : ℕ) : old (state c b s) p = (0,0) ∨ p < s := by
  by_cases h : p < s
  · exact .inr h
  left
  have len : (state c b s).2.length = s := by
    cases s with
    | zero => rfl
    | succ n => simp [next,step]
  rw [old,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

theorem carry (s p : ℕ) (h : p ≤ s) : old (state c b (s+1)) p =
    (if _ : reset c b s p then (0,0) else mark c b s p) := by
  rw [old,List.getD_eq_getElem?_getD,next]
  simp [step,List.getElem?_range (Nat.lt_succ_of_le h),reset,mark]
  split <;> simp_all

private theorem top (s : ℕ) (d : Data) (z n p : ℕ) (hp : p < n)
    (hz : z < (update b s d p).2) :
    ∃ q ≤ p, topSide b s d z n = some (side q) ∧ z < (update b s d q).2 := by
  have eq (k : ℕ) : topSide b s d z (k+1) =
      if topSide b s d z k = none ∧ z < (update b s d k).2
      then some (side k) else topSide b s d z k := rfl
  have witness (k : ℕ) (h : topSide b s d z k ≠ none) :
      ∃ q < k, topSide b s d z k = some (side q) ∧ z < (update b s d q).2 := by
    induction k with
    | zero => exact (h rfl).elim
    | succ k ih =>
      rw [eq] at h ⊢
      split at *
      · rename_i g
        exact ⟨k,by omega,if_pos g,g.2⟩
      · obtain ⟨q,hq,e,g⟩ := ih h
        exact ⟨q,by omega,by simp [e],g⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rw [eq]
    by_cases hn : p < n
    · obtain ⟨q,hq,e,g⟩ := ih hn
      exact ⟨q,hq,by simp [e],g⟩
    · have : n = p := by omega
      subst n
      by_cases he : topSide b s d z p = none
      · exact ⟨p,le_rfl,by simp [he,hz],hz⟩
      obtain ⟨q,hq,e,g⟩ := witness p he
      exact ⟨q,hq.le,by simp [e],g⟩

theorem overruled (s p : ℕ) (hp : p ≤ s) (h : reset c b s p) :
    s.unpair.1 ∈ approx c b (side p) (s+1) ∧
    ∃ q < p, side q ≠ side p ∧ s.unpair.1 < (mark c b s q).2 := by
  obtain ⟨hf,he,hz⟩ := h
  refine ⟨(entry ..).mpr (.inl ⟨hf,he,rfl⟩),?_⟩
  obtain ⟨q,hq,e,g⟩ := top b s (state c b s) _ (s+1) p (by omega) hz
  unfold receiver at he
  rw [e] at he
  have hn : side q ≠ side p := by rw [he]; simp
  exact ⟨q,lt_of_le_of_ne hq (fun eq => hn (congrArg side eq)),hn,g⟩

theorem protectedRun (s p t : ℕ) (hp : p ≤ s) (ht : s ≤ t)
    (h : ∀ n, s ≤ n → n < t → ¬reset c b n p)
    (x y u : ℕ) (seen : Seen (approx c b (side p) s) (index p) x s y u)
    (hu : u ≤ (mark c b s p).2) :
    Seen (approx c b (side p) t) (index p) x t y u := by
  suffices aux : Seen (approx c b (side p) t) (index p) x t y u ∧
      u ≤ (mark c b t p).2 from aux.1
  induction t, ht using Nat.le_induction with
  | base => exact ⟨seen,hu⟩
  | succ t ht ih =>
    obtain ⟨run,bound⟩ := ih fun n a f => h n a (by omega)
    have safe := h t ht (by omega)
    constructor
    · apply run.transfer _ (Nat.le_succ t)
      intro i hi
      rw [entry]
      refine ⟨Or.inr,?_⟩
      rintro (⟨hf,he,rfl⟩|g)
      · exact (safe ⟨hf,he,lt_of_lt_of_le hi bound⟩).elim
      · exact g
    · have hb : u ≤ (old (state c b (t+1)) p).2 := by
        simpa [carry c b t p (by omega),safe] using bound
      unfold mark update
      dsimp only
      split <;> split <;> first | exact hb | exact le_trans hb (le_max_left ..)


private theorem through (P : ℕ → Prop) (n : ℕ) :
    (∀ x < n+1, P x) ↔ (∀ x < n, P x) ∧ P n := by
  constructor
  · exact fun h => ⟨fun x hx => h x (by omega),h n (by omega)⟩
  · rintro ⟨h,g⟩ x hx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl|hl
    · exact g
    · exact h x hl

theorem scanCorrect (l : History) (p s n : ℕ) :
    let a := scan b l p s n
    a.1 ≤ n ∧ (∀ k ≤ n, k ≤ a.1 ↔ ∀ x < k,
      value l p x s = some (characteristic (WStage b s) x)) ∧
    (∀ u, a.2 ≤ u ↔ ∀ x < a.1, cost l p x s ≤ u) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    obtain ⟨hn,ok,uses⟩ := ih
    have eq : scan b l p s (n+1) =
        if (scan b l p s n).1 = n ∧ value l p n s = some (characteristic (WStage b s) n)
        then (n+1,max (scan b l p s n).2 (cost l p n s)) else scan b l p s n := rfl
    rw [eq]
    split
    · rename_i h
      refine ⟨le_rfl,?_,?_⟩
      · intro k hk
        refine ⟨fun _ x hx => ?_, fun _ => hk⟩
        by_cases e : x = n
        · exact e.symm ▸ h.2
        exact (ok n le_rfl).mp h.1.ge x (by omega)
      · intro u
        dsimp only
        rw [max_le_iff,uses,h.1,through]
    · rename_i h
      refine ⟨Nat.le.step hn,?_,uses⟩
      intro k hk
      by_cases e : k ≤ n
      · exact ok k e
      have : k = n+1 := by omega
      subst k
      rw [through,← ok n le_rfl]
      exact ⟨fun h' => by omega, fun g => (h ⟨le_antisymm hn g.1,g.2⟩).elim⟩

theorem construction : Expected := by
  rintro C B ⟨c,rfl⟩ ⟨b,rfl⟩
  obtain ⟨fin,mon,un⟩ := EnumConversions.stagesProof.2 b
  refine ⟨c,b,rfl,rfl,statePR c b,updatePR b .fst ((statePR c b).comp .fst) .snd,
    injuryPR c b .fst ((statePR c b).comp .fst) .snd,
    ⟨?_,fin,mon,un.symm⟩,fun i => ⟨present c b i,enumerableUnion _ _ (present c b i)⟩,
    separate c b,covers c b,inactive c b,carry c b,overruled c b,
    fun s p => scanCorrect b _ p s s,protectedRun c b⟩
  apply Primrec.to_comp
  unfold bit
  apply PrimrecPred.decide
  exact EnumConversions.stagesProof.1.comp ((Primrec.const b).pair .id)


/-- Each machine has both kinds of requirement on both sides. -/
theorem priority (e : ℕ) (i j : Bool) :
    ∃ p, index p = e ∧ side p = i ∧ jump p = j := by
  refine ⟨4*e + 2*j.toNat + i.toNat, ?_⟩
  cases i <;> cases j <;> simp [index,side,jump] <;> omega

theorem newJump (s p y : ℕ) (hj : jump p = true)
    (h0 : (old (state c b s) p).1 = 0)
    (hv : value (state c b s).1 p (index p) s = some y) :
    (mark c b s p).1 = 1 ∧ ∃ u, Seen (approx c b (side p) s) (index p) (index p) s y u ∧
      u ≤ (mark c b s p).2 := by
  refine ⟨by simp [mark,update,hj,h0,hv],cost (state c b s).1 p (index p) s,⟨hv,rfl⟩,?_⟩
  simp [mark,update,hj,h0,hv]

theorem newAgreement (s p : ℕ) (hj : jump p = false)
    (hr : (old (state c b s) p).1 < (scan b (state c b s).1 p s s).1)
    (x : ℕ) (hx : x < (scan b (state c b s).1 p s s).1) :
    ∃ u, Seen (approx c b (side p) s) (index p) x s (characteristic (WStage b s) x) u ∧
      u ≤ (mark c b s p).2 := by
  obtain ⟨hn,ok,uses⟩ := scanCorrect b (state c b s).1 p s s
  refine ⟨cost (state c b s).1 p x s,⟨(ok _ hn).mp le_rfl x hx,rfl⟩,?_⟩
  simp only [mark,update,hj,Bool.false_eq_true,ite_false,hr,ite_true]
  exact le_trans ((uses _).mp le_rfl x hx) (le_max_right ..)

end
end PC2D1.FND05.SplitStages

