import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities
import Mathlib.Tactic.FinCases

/-! Elementary implications of cyclicity (CS06). -/

namespace TopicsUA.CSP

universe u

variable {A : Type u} {n : Nat}

private theorem rotateIterate {c : (Fin n → A) → A} (hc : IsCyclic c)
    (a : Fin n → A) (k : Nat) : c (a ∘ (finRotate n)^[k]) = c a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc]
    exact (hc.2.2 _).trans ih

/-- Cyclicity identifies all one-exception inputs of the same two values. -/
theorem IsCyclic.isWNU {c : (Fin n → A) → A} (hc : IsCyclic c) : IsWNU c := by
  refine ⟨hc.1, hc.2.1, fun x y i j => ?_⟩
  let : NeZero n := i.neZero
  have hshift : oneException i x y ∘ finCycle (i - j) = oneException j x y := by
    funext k
    have hk : k + (i - j) = i ↔ k = j := by rw [← eq_sub_iff_add_eq, sub_sub_cancel]
    simp [Function.comp_apply, finCycle_apply, oneException, hk]
  rw [finCycle_eq_finRotate_iterate] at hshift
  rw [← hshift]
  exact (rotateIterate hc _ _).symm

-- The vertices 0, 1, 2 stand for x, y, z. The edges are listed in
-- the order of the four argument slots of the Siggers identity.
private def edgeSource : Fin 4 → Fin 3 := ![1, 0, 1, 2]
private def edgeTarget : Fin 4 → Fin 3 := ![0, 1, 2, 0]

-- The even walk repeats x → y → x. The odd walk takes
-- x → y → z → x once before repeating the two-edge circuit.
private def alternatingEdge (k : Nat) : Fin 4 :=
  if k % 2 = 0 then 1 else 0

private def oddWalkEdge : Nat → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k + 3 => alternatingEdge k

private def walkEdge (n k : Nat) : Fin 4 :=
  if n % 2 = 0 then alternatingEdge k else oddWalkEdge k

private theorem alternatingEdge_step (k : Nat) :
    edgeTarget (alternatingEdge k) = edgeSource (alternatingEdge (k + 1)) := by
  by_cases hk : k % 2 = 0
  · have hnext : (k + 1) % 2 ≠ 0 := by omega
    simp [alternatingEdge, hk, hnext, edgeTarget, edgeSource]
  · have hnext : (k + 1) % 2 = 0 := by omega
    simp [alternatingEdge, hk, hnext, edgeTarget, edgeSource]

private theorem oddWalkEdge_step (k : Nat) :
    edgeTarget (oddWalkEdge k) = edgeSource (oddWalkEdge (k + 1)) := by
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · exact alternatingEdge_step k

private theorem walkEdge_step (n k : Nat) :
    edgeTarget (walkEdge n k) = edgeSource (walkEdge n (k + 1)) := by
  unfold walkEdge
  split
  · exact alternatingEdge_step k
  · exact oddWalkEdge_step k

private theorem walkEdge_wrap {n : Nat} (hn : 2 ≤ n) :
    edgeTarget (walkEdge n (n - 1)) = edgeSource (walkEdge n 0) := by
  by_cases heven : n % 2 = 0
  · have hlast : (n - 1) % 2 ≠ 0 := by omega
    simp [walkEdge, heven, alternatingEdge, hlast, edgeTarget, edgeSource]
  · by_cases hthree : n = 3
    · subst n
      decide
    · have hindex : n - 1 = (n - 4) + 3 := by omega
      have hlast : (n - 4) % 2 ≠ 0 := by omega
      rw [hindex]
      simp [walkEdge, heven, oddWalkEdge, alternatingEdge, hlast, edgeTarget, edgeSource]

private theorem walkEdge_rotate (hn : 2 ≤ n) (i : Fin n) :
    edgeTarget (walkEdge n i.val) = edgeSource (walkEdge n (finRotate n i).val) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split
    next hi =>
      rw [hi, Fin.val_last]
      simpa only [Nat.succ_sub_one] using walkEdge_wrap hn
    next _ => exact walkEdge_step _ _

/-- The closed walk in the Siggers graph gives a four-ary minor of the cyclic operation. -/
theorem IsCyclic.exists_siggers_minor {c : (Fin n → A) → A} (hc : IsCyclic c) :
    ∃ slots : Fin n → Fin 4, IsSiggers (fun args => c (fun i => args (slots i))) := by
  let slots : Fin n → Fin 4 := fun i => walkEdge n i.val
  refine ⟨slots, ⟨by decide, hc.2.1.2⟩, fun x y z => ?_⟩
  let vertices : Fin 3 → A := ![x, y, z]
  have source (j : Fin 4) : ![y, x, y, z] j = vertices (edgeSource j) := by
    fin_cases j <;> rfl
  have target (j : Fin 4) : ![x, y, z, x] j = vertices (edgeTarget j) := by
    fin_cases j <;> rfl
  have hrotate : ![x, y, z, x] ∘ slots = (![y, x, y, z] ∘ slots) ∘ finRotate n := by
    funext i
    simp only [Function.comp_apply]
    rw [target, source]
    exact congrArg vertices (walkEdge_rotate hc.1 i)
  change c (![y, x, y, z] ∘ slots) = c (![x, y, z, x] ∘ slots)
  rw [hrotate]
  exact (hc.2.2 _).symm

/-- A clone with a cyclic operation contains a four-ary Siggers operation. -/
theorem exists_siggers_of_exists_cyclic (C : ∀ n : Nat, ((Fin n → A) → A) → Prop)
    (projections : ∀ {n : Nat} (i : Fin n), C n (fun args => args i))
    (compose : ∀ {m n : Nat} {f : (Fin m → A) → A} {g : Fin m → (Fin n → A) → A},
      0 < m → 0 < n → C m f → (∀ i, C n (g i)) → C n (fun args => f (fun i => g i args)))
    (h : ∃ (n : Nat) (c : (Fin n → A) → A), C n c ∧ IsCyclic c) :
    ∃ s : (Fin 4 → A) → A, C 4 s ∧ IsSiggers s := by
  obtain ⟨n, c, hmem, hc⟩ := h
  obtain ⟨slots, hs⟩ := hc.exists_siggers_minor
  exact ⟨_, compose hc.2.1.1 (by decide) hmem (fun i => projections (slots i)), hs⟩

private theorem comp_oneException (a : Bool → A) (i : Fin n) :
    a ∘ oneException i false true = oneException i (a false) (a true) := by
  funext j
  by_cases h : j = i <;> simp [Function.comp_apply, oneException, h]

/-- Comparing the exception at a slot with a different slot gives its Taylor identity. -/
theorem IsWNU.isTaylor {w : (Fin n → A) → A} (hw : IsWNU w) : IsTaylor w := by
  refine ⟨hw.1, hw.2.1, fun i => ?_⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hw.1
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨oneException i false true, oneException j false true, ?_, fun a => ?_⟩
  · simp [oneException, hji.symm]
  · rw [comp_oneException, comp_oneException]
    exact hw.2.2 (a false) (a true) i j

/-- Identifying the third variable with one of the first two gives the Taylor identities. -/
theorem IsSiggers.isTaylor {s : (Fin 4 → A) → A} (hs : IsSiggers s) : IsTaylor s := by
  refine ⟨by decide, hs.1, fun i => ?_⟩
  have identity (z : Bool) (a : Bool → A) :
      s (a ∘ ![true, false, true, z]) = s (a ∘ ![false, true, z, false]) := by
    have left : a ∘ ![true, false, true, z] = ![a true, a false, a true, a z] := by
      funext j
      fin_cases j <;> rfl
    have right : a ∘ ![false, true, z, false] = ![a false, a true, a z, a false] := by
      funext j
      fin_cases j <;> rfl
    rw [left, right]
    exact hs.2 (a false) (a true) (a z)
  refine ⟨![true, false, true, decide (i = 3)], ![false, true, decide (i = 3), false], ?_,
    identity _⟩
  fin_cases i <;> decide

end TopicsUA.CSP
