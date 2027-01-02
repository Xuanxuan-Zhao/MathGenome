import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FieldShifts

namespace PC2D1.FND05.FieldShifts
open Tape Symbol
abbrev Impl.routine : Nat → Bool → Machine := FieldShifts.routine

private abbrev S := List Symbol
private def fwd (l s : S) : Cells := ⟨l, s.headD blank, s.tail⟩
private def rev (l s : S) : Cells := ⟨l.tail, l.headD blank, s⟩
private def cfg (r : Nat) (i : Bool) (j : Nat) (c : Cells)
    (h : j < 16+r := by first | omega | split <;> omega) : Config (routine r i) :=
  ⟨.work ⟨j,h⟩, c⟩

private theorem tick {m : Machine} {c d : Config m} (h : step m c = some d)
    (t : Nat) : run m c (t+1) = run m d t := by
  induction t with
  | zero => exact congrArg (fun z : Option (Config m) => z.getD c) h
  | succ t ih => rw [run, ih]; rfl

private theorem chain {m : Machine} {c d : Config m} {s : Nat}
    (h : run m c s = d) (t : Nat) : run m c (s+t) = run m d t := by
  induction t with
  | zero => exact h
  | succ t ih => rw [← Nat.add_assoc, run, ih]; rfl

private theorem seek (r : Nat) (i : Bool) (xs : List Nat) (l s : S)
    (h : xs.length ≤ r) :
    run (routine r i) (cfg r i (xs.length+15) (fwd l (before xs ++ s))) (before xs).length =
      cfg r i 15 (fwd ((before xs).reverse ++ l) s) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    induction x generalizing l with
    | zero =>
      change run _ (cfg r i (xs.length+1+15) (fwd l (separator :: (before xs ++ s))))
        ((before xs).length+1) = _
      rw [tick (d := cfg r i (xs.length+15) (fwd (separator :: l) (before xs ++ s))) (by rfl)]
      simpa [before, strokes] using ih (separator :: l) (by omega)
    | succ x hx =>
      have he : before ((x+1) :: xs) = stroke :: before (x :: xs) := by
        simp [before, strokes, List.replicate_succ]
      rw [he, List.length_cons (a := stroke), List.cons_append, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      rw [tick (d := cfg r i (xs.length+1+15)
        (fwd (stroke :: l) (before (x :: xs) ++ s))) (by rfl)]
      exact hx _

private def clean (p : S) := ∀ a ∈ p, a ≠ blank ∧ a ≠ leftMarker

private theorem homeScan (r : Nat) (i z : Bool) (p l s : S) (hp : clean p) :
    run (routine r i) (cfg r i (if z then 2 else 1) (rev (p ++ leftMarker :: l) s))
      (p.length+1) =
      ⟨.halt ((if z then 1 else 0) : Fin 2), ⟨l, leftMarker, p.reverse ++ s⟩⟩ := by
  induction p generalizing s with
  | nil => cases z <;> rfl
  | cons a p ih =>
    have ha := (hp a (by simp)).2
    rw [List.length_cons, tick (d := cfg r i (if z then 2 else 1)
      (rev (p ++ leftMarker :: l) (a :: s))) (by cases z <;> cases a <;> first | rfl | contradiction)]
    simpa using ih (a :: s) (fun b hb => hp b (by simp [hb]))

private theorem small (a : Symbol) : symbolCode a < 5 := by cases a <;> decide
private def carry (r : Nat) (a : Symbol) (c : Cells) :=
  cfg r true (10 + symbolCode a) c (by have := small a; omega)

private theorem push (r : Nat) (s l : S) (a : Symbol) (b : Nat) (hs : clean s) :
    run (routine r true) (carry r a (fwd l (s ++ rightMarker :: List.replicate b blank))) (s.length+2) =
      cfg r true 1 (rev (s.reverse ++ a :: l) (rightMarker :: List.replicate (b-1) blank)) := by
  induction s generalizing l a with
  | nil => cases b <;> cases a <;> rfl
  | cons u s ih =>
    have hu := (hs u (by simp)).1
    rw [List.length_cons, tick (d := carry r u (fwd (a :: l) (s ++ rightMarker :: List.replicate b blank)))
      (by cases u <;> cases a <;> first | rfl | contradiction)]
    simpa using ih (a :: l) u (fun v hv => hs v (by simp [hv]))

private theorem pull (r : Nat) (s l : S) (a : Symbol) (b : Nat) (hs : clean s) :
    run (routine r false) (cfg r false 3 (fwd (a :: l) (s ++ List.replicate b blank)))
      (3*s.length+2) =
      cfg r false 1 (rev (s.reverse ++ l) (List.replicate (b+1+ (1-b)) blank)) := by
  induction s generalizing l a with
  | nil =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [show 1-(b+1) = 0 by omega]
      rfl
  | cons u s ih =>
    have hu := (hs u (by simp)).1
    have hc := small u
    rw [List.length_cons, show 3*(s.length+1)+2 = 3*s.length+2+1+1+1 by omega,
      tick (d := cfg r false (5+symbolCode u) ⟨l,a,u :: (s ++ List.replicate b blank)⟩) (by rfl),
      tick (d := cfg r false 4 ⟨u :: l,u,s ++ List.replicate b blank⟩)
        (by cases u <;> first | rfl | contradiction),
      tick (d := cfg r false 3 (fwd (u :: u :: l) (s ++ List.replicate b blank))) (by rfl)]
    simpa using ih (u :: l) u (fun v hv => hs v (by simp [hv]))

private theorem insertRun (r : Nat) (s l : S) (b : Nat) (hs : clean s) :
    run (routine r true) (cfg r true 15 (fwd l (s ++ rightMarker :: List.replicate b blank)))
      (s.length+2) =
      cfg r true 1 (rev (s.reverse ++ stroke :: l) (rightMarker :: List.replicate (b-1) blank)) := by
  refine Eq.trans ?_ (push r s l stroke b hs)
  rw [tick (d := carry r ((s ++ [rightMarker]).headD blank) (fwd (stroke :: l)
    (s ++ rightMarker :: List.replicate b blank).tail)) (by cases s <;> rfl)]
  symm
  apply tick
  cases s with
  | nil => rfl
  | cons a s =>
    have ha := (hs a (by simp)).1
    cases a <;> first | rfl | contradiction

private theorem goodBefore (xs : List Nat) : clean (before xs) := by
  intro a ha
  simp [before, strokes] at ha
  obtain ⟨x, _, (⟨_,h⟩ | h)⟩ := ha
  · subst a; decide
  · subst a; decide

private theorem goodTail (x : Nat) (ys : List Nat) : clean (strokes x ++ afterFields ys) := by
  intro a ha
  simp [afterFields, strokes] at ha
  rcases ha with ⟨_,h⟩ | ⟨y, _, h | ⟨_,h⟩⟩ <;> subst a <;> decide

private theorem goodJoin {p q : S} (hp : clean p) (hq : clean q) : clean (p ++ q) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hp a) (hq a)

private theorem home (r : Nat) (i z : Bool) (p l s : S) (hp : clean p) :
    run (routine r i) (cfg r i (if z then 2 else 1) (rev (p.reverse ++ leftMarker :: l) s))
      (p.length+1) =
      ⟨.halt ((if z then 1 else 0) : Fin 2), ⟨l, leftMarker, p ++ s⟩⟩ := by
  simpa using homeScan r i z p.reverse l s (fun a ha => hp a (by simpa using ha))

private theorem startRun (xs : List Nat) (x : Nat) (ys : List Nat) (i : Bool) (l b : Nat) :
    let r := xs.length
    let m := routine r i
    run m ⟨m.start, marked xs x ys l b⟩ ((before xs).length+1) =
      cfg r i 15 (fwd ((before xs).reverse ++ leftMarker :: List.replicate l blank)
        ((strokes x ++ afterFields ys) ++ rightMarker :: List.replicate b blank)) := by
  dsimp only
  rw [tick (d := cfg xs.length i (xs.length+15)
    (fwd (leftMarker :: List.replicate l blank)
      (before xs ++ ((strokes x ++ afterFields ys) ++ rightMarker :: List.replicate b blank))))
      (by simp only [marked, body, List.append_assoc]; rfl)]
  exact seek _ _ _ _ _ (by omega)

theorem correct : Correct := by
  intro xs x ys i l b
  dsimp only
  let p := before xs
  let r := xs.length
  let L := List.replicate l blank
  let A := p.reverse ++ leftMarker :: L
  have hp := goodBefore xs
  cases i with
  | true =>
    let s := strokes x ++ afterFields ys
    have hs := goodTail x ys
    have hg : clean (stroke :: s) := by
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · subst a; decide
      · exact hs a h
    refine ⟨p.length+1 + ((s.length+2) + ((p ++ stroke :: s).length+1)), b-1,
      by omega, ?_, ?_⟩
    · simp [body,p,s]; omega
    rw [chain (startRun xs x ys true l b), chain (insertRun r s A b hs)]
    simpa [marked, body, p, s, A, L, r, strokes, List.replicate_succ] using
      home r true false (p ++ stroke :: s) L (rightMarker :: List.replicate (b-1) blank)
        (goodJoin hp hg)
  | false =>
    cases x with
    | zero =>
      refine ⟨p.length+1 + (p.length+1+1), b, by omega, ?_, ?_⟩
      · simp [body,p]; omega
      rw [chain (startRun xs 0 ys false l b), tick (d := cfg r false 2
        (rev A (afterFields ys ++ rightMarker :: List.replicate b blank))) (by cases ys <;> rfl)]
      simpa [marked, body, p, A, L, r, strokes] using
        home r false true p L (afterFields ys ++ rightMarker :: List.replicate b blank) hp
    | succ x =>
      let s := strokes x ++ afterFields ys
      let q := s ++ [rightMarker]
      have hs := goodTail x ys
      have hq : clean q := goodJoin hs (by
        intro a ha
        simp at ha
        subst a
        decide)
      let b' := b+1+(1-b)
      refine ⟨p.length+1 + ((3*q.length+2 + ((p ++ q).length+1))+1), b', by omega, ?_, ?_⟩
      · simp [body,p,q,s,strokes]; omega
      rw [chain (startRun xs (x+1) ys false l b), tick (d := cfg r false 3
        (fwd (stroke :: A) (q ++ List.replicate b blank))) (by
          simp only [q,s,strokes,List.replicate_succ,List.cons_append,List.append_assoc]; rfl),
        chain (pull r q A stroke b hq)]
      simpa [marked, body, p, q, s, A, L, r, b'] using
        home r false false (p ++ q) L (List.replicate b' blank) (goodJoin hp hq)

end PC2D1.FND05.FieldShifts
