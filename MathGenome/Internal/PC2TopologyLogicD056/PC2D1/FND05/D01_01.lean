import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.D01_01
open Oracle StageApprox
noncomputable section
set_option maxHeartbeats 800000

/-- Each action records the number enumerated and the use on the opposite side. -/
abbrev History := List (ℕ × ℕ)

/-- Sum use + 1 over all actions of higher priority. Even a zero-use action
changes the witness, and every new lower-priority witness exceeds the use. -/
def clock (h : History) (p : ℕ) :=
  h.foldr (fun a r => if a.1.unpair.1 < p then a.2 + 1 + r else r) 0

def witness (h : History) (p : ℕ) := Nat.pair p (clock h p)

def marked (h : History) (x : ℕ) :=
  h.foldr (fun a b => (a.1 == x) || b) false

def side (x : ℕ) := x.unpair.1 % 2
def sets (h : History) (i : ℕ) : Set ℕ := {x | side x = i ∧ marked h x = true}
def answers (d : History × ℕ) := full (sets d.1 d.2)

/-- Stage Nat.pair p k visits p. These visits are cofinal for every p. -/
def priority (s : ℕ) := s.unpair.1
def trial (s : ℕ) (h : History) :=
  simulate (priority s / 2) (answers (h, 1 - priority s % 2)) (witness h (priority s)) s

def fires (s : ℕ) (h : History) : Bool :=
  (!marked h (witness h (priority s))) && decide (output (trial s h) = some 0)

def nextStage (s : ℕ) (h : History) : History :=
  cond (fires s h) ((witness h (priority s), use (trial s h).2) :: h) h

def hist : ℕ → History := Nat.rec [] nextStage
def approx (i s : ℕ) := sets (hist s) i
def limit (i : ℕ) := ⋃ s, approx i s

theorem clock_pr : Primrec₂ clock := by
  have step : Primrec₂ (fun d : History × ℕ => fun v : (ℕ × ℕ) × ℕ =>
      if v.1.1.unpair.1 < d.2 then v.1.2 + 1 + v.2 else v.2) :=
    (Primrec.ite (Primrec.nat_lt.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))) (Primrec.snd.comp .fst))
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd)).to₂
  exact (Primrec.list_foldr .fst (.const 0) step).to₂

theorem marked_pr : Primrec₂ marked := by
  have step : Primrec₂ (fun d : History × ℕ => fun v : (ℕ × ℕ) × Bool =>
      (v.1.1 == d.2) || v.2) :=
    (Primrec.or.comp (Primrec.beq.comp (Primrec.fst.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .fst))
      (Primrec.snd.comp .snd)).to₂
  exact (Primrec.list_foldr .fst (.const false) step).to₂

theorem bit_pr : Primrec₂ (fun d : History × ℕ => bit (sets d.1 d.2)) := by
  have side_pr : Primrec side :=
    Primrec.nat_mod.comp (Primrec.fst.comp .unpair) (.const 2)
  have h : Primrec (fun v : (History × ℕ) × ℕ =>
      (side v.2 == v.1.2) && marked v.1.1 v.2) :=
    Primrec.and.comp (Primrec.beq.comp (side_pr.comp .snd) (Primrec.snd.comp .fst))
      (marked_pr.comp (Primrec.fst.comp .fst) .snd)
  apply h.of_eq
  intro v
  apply Bool.eq_iff_iff.mpr
  have aux (A : Set ℕ) (x : ℕ) : bit A x = true ↔ x ∈ A := by
    by_cases hx : x ∈ A <;> simp [bit, hx]
  simp [aux, sets]

theorem use_pr : Primrec use := by
  have step : Primrec₂ (fun _ : Log => fun v : (ℕ × Bool) × ℕ =>
      max (v.1.1 + 1) v.2) :=
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp .snd))) (Primrec.snd.comp .snd)).to₂
  apply (Primrec.list_foldr .id (.const 0) step).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (max (a.1+1)) ih

theorem hist_pr : Primrec hist := by
  have ha : Primrec₂ answers :=
    (Primrec.option_some.comp (bit_pr.comp .fst .snd)).to₂
  have p : Primrec (fun d : ℕ × History => priority d.1) :=
    Primrec.fst.comp (Primrec.unpair.comp .fst)
  have x := Primrec₂.natPair.comp p (clock_pr.comp .snd p)
  have r : Primrec (fun d : ℕ × History => trial d.1 d.2) :=
    (uniform answers ha).2.comp ((Primrec.nat_div.comp p (.const 2)).pair
      ((Primrec.snd.pair (Primrec.nat_sub.comp (.const 1)
        (Primrec.nat_mod.comp p (.const 2)))).pair (x.pair .fst)))
  have b : Primrec (fun d : ℕ × History => fires d.1 d.2) :=
    Primrec.and.comp (Primrec.not.comp (marked_pr.comp .snd x))
      ((Primrec.eq.comp (output_pr.comp r) (.const (some 0))).decide)
  exact Primrec.nat_rec₁ [] (Primrec.cond b
    (Primrec.list_cons.comp (x.pair (use_pr.comp (Primrec.snd.comp r))) .snd) .snd).to₂

theorem marked_iff (h : History) (x : ℕ) :
    marked h x = true ↔ x ∈ h.map Prod.fst := by
  induction h with
  | nil => simp [marked]
  | cons a h ih => simp [marked] at *; simp [ih, eq_comm]

def acts (s : ℕ) := fires s (hist s) = true
def chosen (s : ℕ) := witness (hist s) (priority s)
def bound (s : ℕ) := use (trial s (hist s)).2

theorem update (s : ℕ) :
    (acts s ∧ hist (s+1) = (chosen s, bound s) :: hist s) ∨
    (¬ acts s ∧ hist (s+1) = hist s) := by
  change (_ ∧ nextStage s (hist s) = _) ∨ (_ ∧ nextStage s (hist s) = _)
  unfold acts nextStage
  cases fires s (hist s) <;> simp [chosen, bound]

theorem growth (x : ℕ) {s t : ℕ} (h : s ≤ t) :
    marked (hist s) x = true → marked (hist t) x = true := by
  induction t, h using Nat.le_induction with
  | base => exact id
  | succ t _ ih =>
    intro hx
    rcases update t with ⟨_,he⟩ | ⟨_,he⟩ <;> simp [he, marked_iff, (marked_iff _ _).mp (ih hx)]

theorem present (i : ℕ) : Presentation (approx i) (limit i) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · exact (bit_pr.comp ((hist_pr.comp Primrec.fst).pair (.const i)) .snd).to_comp
  · intro s
    exact ((List.finite_toSet ((hist s).map Prod.fst))).subset
      (fun x hx => (marked_iff _ _).mp hx.2)
  · intro s t h x hx
    exact ⟨hx.1, growth x h hx.2⟩

theorem entry {s : ℕ} (h : acts s) :
    hist (s+1) = (chosen s, bound s) :: hist s :=
  ((update s).resolve_right (fun hn => hn.1 h)).2

theorem entered {s : ℕ} (h : acts s) :
    marked (hist (s+1)) (chosen s) = true := by simp [entry h, marked]

theorem origin {x t : ℕ} (hx : marked (hist t) x = true) :
    ∃ s, acts s ∧ chosen s = x := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    rcases update t with ⟨ha,he⟩ | ⟨_,he⟩
    · rw [he, marked_iff, List.map_cons, List.mem_cons] at hx
      exact hx.elim (fun e => ⟨t,ha,e.symm⟩) (fun m => ih ((marked_iff ..).mpr m))
    · exact ih (he ▸ hx)

def timer (p s : ℕ) := clock (hist s) p

theorem tick (p s : ℕ) (ha : acts s) :
    timer p (s+1) = if priority s < p then bound s + 1 + timer p s else timer p s := by
  simp [timer, entry ha, clock, chosen, witness]

theorem increasing (p : ℕ) : Monotone (timer p) := by
  apply monotone_nat_of_le_succ
  intro s
  rcases update s with ⟨ha,_⟩ | ⟨_,he⟩
  · rw [tick p s ha]
    split <;> omega
  · simp [timer, he]

def Quiet (p n : ℕ) := ∀ s ≥ n, acts s → p ≤ priority s

theorem fixed {p n : ℕ} (h : Quiet p n) (s : ℕ) (hs : n ≤ s) :
    timer p s = timer p n := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    refine Eq.trans ?_ ih
    rcases update s with ⟨ha,_⟩ | ⟨_,he⟩
    · rw [tick p s ha, ite_eq_right (Nat.not_lt.mpr (h s hs ha))]
    · simp [timer, he]

/-- After higher priorities stop acting, the witness is fixed. Its first entry
prevents every further action by this requirement. -/
theorem injury (p : ℕ) : ∃ n, Quiet p n := by
  induction p with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | succ p ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases ex : ∃ s ≥ n, acts s ∧ priority s = p
    · obtain ⟨s,hs,ha,hp⟩ := ex
      refine ⟨s+1, ?_⟩
      intro t ht hb
      have nt : n ≤ t := by omega
      have le := hn t nt hb
      by_contra! bad
      have eq : chosen t = chosen s := by
        have tq : priority t = p := by omega
        change Nat.pair (priority t) (timer (priority t) t) =
          Nat.pair (priority s) (timer (priority s) s)
        rw [tq,hp,fixed hn t nt,fixed hn s hs]
      have hm : marked (hist t) (chosen t) = true := eq.symm ▸ growth _ ht (entered ha)
      unfold acts fires at hb
      unfold chosen at hm
      simp [hm] at hb
    · refine ⟨n, ?_⟩
      intro t ht ha
      have le := hn t ht ha
      have ne : priority t ≠ p := fun e => ex ⟨t,ht,ha,e⟩
      omega

theorem lower_large {s t : ℕ} (ha : acts s) (ht : s < t)
    (hl : priority s < priority t) : bound s < chosen t := by
  apply lt_of_lt_of_le _ (Nat.right_le_pair _ _)
  apply lt_of_lt_of_le _ (increasing (priority t) (show s+1 ≤ t from ht))
  rw [tick _ s ha, ite_eq_left hl]
  omega

theorem chosen_side (s : ℕ) : side (chosen s) = priority s % 2 := by
  simp [side, chosen, witness]

theorem protects {s : ℕ} (ha : acts s) (hq : Quiet (priority s) s) :
    ∀ t ≥ s, ∀ x < bound s, x ∈ approx (1 - priority s % 2) t →
      x ∈ approx (1 - priority s % 2) s := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ h => h
  | succ t ht ih =>
    intro x hx hm
    apply ih x hx
    refine ⟨hm.1, ?_⟩
    have m := hm.2
    rcases update t with ⟨hb,he⟩ | ⟨_,he⟩
    · rw [he, marked_iff, List.map_cons, List.mem_cons] at m
      rcases m with eq | old
      · change x = chosen t at eq
        have hi := hm.1
        rw [eq, chosen_side] at hi
        have le := hq t ht hb
        have hl : priority s < priority t := by omega
        have big := lower_large ha (lt_of_le_of_ne ht (fun e => (ne_of_lt hl) (congrArg priority e))) hl
        omega
      · exact (marked_iff ..).mpr old
    · rwa [he] at m

theorem observed {s : ℕ} (ha : acts s) :
    Seen (approx (1 - priority s % 2) s) (priority s / 2) (chosen s) s 0 (bound s) := by
  have hc := correspondence (priority s / 2) (answers (hist s, 1 - priority s % 2))
    (chosen s) s
  constructor
  · apply hc.2.symm.trans
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2
  · unfold bound trial
    unfold chosen at hc
    rw [hc.1]
    rfl

/-- If a reduction were correct, its eventual witness must have entered.
Otherwise the reduction gives a zero computation seen at a late visit. -/
theorem final_action {p n : ℕ} (hn : Quiet p n)
    (h : computes (p/2) (limit (1 - p%2)) (characteristic (limit (p%2)))) :
    ∃ s, acts s ∧ chosen s = Nat.pair p (timer p n) := by
  let x := Nat.pair p (timer p n)
  by_contra no
  have out (t : ℕ) : marked (hist t) x ≠ true := fun m => no (origin m)
  have hx : x ∉ limit (p%2) := by
    intro m
    obtain ⟨t,ht⟩ := ((present _).mem x).mp m
    exact out t ht.2
  have zero : 0 ∈ phi (p/2) (limit (1 - p%2)) x := by
    simpa [characteristic, bit, hx] using h x
  obtain ⟨u,_,k,hk⟩ := eventual _ _ (present _) _ _ _ zero
  let s := Nat.pair p (max n k)
  have hs : max n k ≤ s := Nat.right_le_pair ..
  have hp : priority s = p := by simp [priority,s]
  have eq : chosen s = x := by
    change Nat.pair (priority s) (timer (priority s) s) = _
    rw [hp, fixed hn s (by omega)]
  have hy := (hk s (by omega)).1
  have he : output (trial s (hist s)) = some 0 := by
    unfold trial
    change output (simulate _ _ (chosen s) _) = _
    rw [eq,hp,(correspondence ..).2]
    exact hy
  apply no
  refine ⟨s,?_,eq⟩
  change ((!marked (hist s) (chosen s)) && decide (output (trial s (hist s)) = some 0)) = true
  simp [eq, he, out s]

/-- The action on the eventual witness may predate the stabilization stage.
Equality of the two clock readings excludes any intervening injury. -/
theorem diagonal (p : ℕ) :
    ¬ computes (p/2) (limit (1 - p%2)) (characteristic (limit (p%2))) := by
  intro h
  obtain ⟨n,hn⟩ := injury p
  obtain ⟨s,ha,he⟩ := final_action hn h
  have pairEq := congrArg Nat.unpair he
  simp [chosen,witness] at pairEq
  have hp : priority s = p := pairEq.1
  have same : timer p s = timer p n := by
    rw [hp] at pairEq
    exact pairEq.2
  have hq : Quiet (priority s) s := by
    rw [hp]
    intro t ht hb
    by_contra! lt
    have a := increasing p ht
    have b := increasing p (show t+1 ≤ max n (t+1) from le_max_right ..)
    rw [fixed hn _ (le_max_left ..),tick _ t hb, ite_eq_left lt] at b
    omega
  have hz := (restraint _ _ (present _) s _ (protects ha hq)
    _ _ _ _ (observed ha) le_rfl).2.2.1
  rw [hp] at hz
  have mem : chosen s ∈ limit (p%2) :=
    ((present _).mem _).mpr ⟨s+1, by rw [← hp]; exact ⟨chosen_side s,entered ha⟩⟩
  have bad := Part.mem_unique hz (h (chosen s))
  simp [characteristic,bit,mem] at bad

theorem belowK {A : Set ℕ} (h : Enumeration.CE A) : turingLE A K := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  obtain ⟨f,hf,_,he⟩ := C03_02.freezeInput
  obtain ⟨q,hq⟩ := OracleBlocks.basic.2
  obtain ⟨i,hi⟩ := OracleBlocks.basic.1 _ (hf.comp (.const (k e)) Primrec.id)
  obtain ⟨c,_,hc⟩ := OraclePrograms.strictComposition
  refine ⟨c i q, fun x => ?_⟩
  have hx : f (k e) x ∈ K ↔ x ∈ Enumeration.W e := by
    change (phi (f (k e) x) ∅ (f (k e) x)).Dom ↔ (Register.phi e x).Dom
    rw [he, phi, (hk e).2]
  rw [hc,hi,Part.bind_some,hq]
  by_cases hy : x ∈ Enumeration.W e
  · simp [characteristic, bit, hy, hx.mpr hy]
  · simp [characteristic, bit, hy, mt hx.mp hy]

theorem bottom (A : Set ℕ) : turingLE ∅ A := by
  obtain ⟨i,hi⟩ := OracleBlocks.basic.1 _ (Primrec.const (0 : ℕ))
  exact ⟨i,fun x => by simp [hi, characteristic, bit]⟩

theorem friedbergMuchnik : Expected.friedbergMuchnik := by
  have ab : ¬ turingLE (limit 0) (limit 1) := by
    rintro ⟨e,he⟩
    apply diagonal (2*e)
    rw [show 2*e / 2 = e by omega, show 2*e % 2 = 0 by omega]
    exact he
  have ba : ¬ turingLE (limit 1) (limit 0) := by
    rintro ⟨e,he⟩
    apply diagonal (2*e+1)
    rw [show (2*e+1) / 2 = e by omega, show (2*e+1) % 2 = 1 by omega]
    exact he
  have ce (i : ℕ) := enumerableUnion _ _ (present i)
  have top (i : ℕ) := belowK (ce i)
  exact ⟨limit 0,limit 1,ce 0,ce 1,ab,ba,
    ⟨bottom _,fun h => ab (turingLE.trans h (bottom _))⟩,
    ⟨top 0,fun h => ba (turingLE.trans (top 1) h)⟩,
    ⟨bottom _,fun h => ba (turingLE.trans h (bottom _))⟩,
    ⟨top 1,fun h => ab (turingLE.trans (top 0) h)⟩⟩

end
end PC2D1.FND05.D01_01
