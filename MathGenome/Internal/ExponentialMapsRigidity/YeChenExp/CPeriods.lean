import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodLift
import Mathlib.Data.Nat.Find

open Function Set

namespace YeChenExp

open Specs.YeChenExp.CPeriods

theorem leastPeriods_nested : leastPeriods_nested_type := by
  intro c Γ n hΓ hn hprefix
  exact ⟨fun _ hk hkn => leastPeriod_mono hΓ hk hkn hprefix,
    leastPeriod_eq_depth_of_mem_boundary hΓ hn hprefix⟩

private theorem leastPeriod_pos {c : ℂ} {Γ : Set ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hprefix : CentralPrefix c Γ (n - 1)) :
    0 < leastPeriod c Γ n := by
  rcases (leastPeriod_spec c Γ n hn hprefix).1 with h | h
  · rwa [h]
  · exact h.1

private theorem period_remainder {c : ℂ} {Γ : Set ℂ} {N d s k u : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hd : PuzzlePeriod c Γ N d)
    (hs : PuzzlePeriod c Γ N s) (hk : 0 < k) (hu : 0 < u)
    (heq : s = k * d + u) :
    PuzzlePeriod c Γ (N - k * d) u := by
  have hsN := hs.2.1
  have hmem := PuzzlePeriod.orbit_mul_mem hΓ hd hk (show k * d < N by omega)
  have hprefix := PuzzlePeriod.centralPrefix hΓ hd
  have hdepth : N - k * d - u + u = N - k * d := by omega
  have hdef : PuzzlePieceDefined c Γ (N - k * d - u + u) 0 :=
    hprefix _ (by omega)
  have hmap := puzzlePiece_mapsTo hdef
  change MapsTo ((f c)^[u]) (centralPiece c Γ (N - k * d - u + u))
    (puzzlePiece c Γ (N - k * d - u) (a c u)) at hmap
  rw [hdepth] at hmap
  have hsame : ((f c)^[u]) (a c (k * d)) = a c s := by
    change ((f c)^[u]) (((f c)^[k * d]) 0) = ((f c)^[s]) 0
    rw [← iterate_add_apply, show u + k * d = s by omega]
  have ha : (f c)^[u] (a c (k * d)) ∈ puzzlePiece c Γ (N - k * d - u) (a c u) :=
    hmap hmem
  rw [hsame] at ha
  have hscentral : a c s ∈ centralPiece c Γ (N - k * d - u) := by
    rw [show N - k * d - u = N - s by omega]
    exact hs.2.2
  have hpieces : puzzlePiece c Γ (N - k * d - u) (a c u) =
      centralPiece c Γ (N - k * d - u) :=
    (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hscentral).symm
  have hz : PuzzlePieceDefined c Γ (N - k * d - u) (a c u) := by
    change ((f c)^[N - k * d - u]) (((f c)^[u]) 0) ∉ Γ
    rw [← iterate_add_apply, hdepth]
    exact hprefix _ (by omega)
  refine ⟨hu, by omega, ?_⟩
  change a c u ∈ centralPiece c Γ (N - k * d - u)
  rw [← hpieces]
  exact mem_connectedComponentIn hz

/-- A first jump above `u` in this interval would have sum at most its depth. -/
private theorem leastPeriod_le_of_jump_bound {c : ℂ} {Γ : Set ℂ} {L M u d : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hL : 1 ≤ L) (hLM : L ≤ M)
    (hprefix : CentralPrefix c Γ (M - 1))
    (hstart : leastPeriod c Γ L ≤ u) (hend : leastPeriod c Γ M ≤ d)
    (hsum : u + d ≤ L + 1)
    (hjump : ∀ j, L < j → j ≤ M →
      leastPeriod c Γ (j - 1) < leastPeriod c Γ j →
      j < leastPeriod c Γ (j - 1) + leastPeriod c Γ j) :
    leastPeriod c Γ M ≤ u := by
  classical
  by_contra! hM
  let P (j : ℕ) := L ≤ j ∧ u < leastPeriod c Γ j
  have hex : ∃ j, P j := ⟨M, hLM, hM⟩
  let j := Nat.find hex
  obtain ⟨hLj, huj⟩ : P j := Nat.find_spec hex
  have hjM : j ≤ M := Nat.find_min' hex ⟨hLM, hM⟩
  have hne : L ≠ j := by
    intro heq
    rw [← heq] at huj
    omega
  have hLj' : L < j := lt_of_le_of_ne hLj hne
  have hprev : leastPeriod c Γ (j - 1) ≤ u := by
    have hmin : ¬ P (j - 1) := Nat.find_min hex (show j - 1 < j by omega)
    exact le_of_not_gt (fun h => hmin ⟨by omega, h⟩)
  have hjd : leastPeriod c Γ j ≤ d :=
    (leastPeriod_mono hΓ (show 1 ≤ j by omega) hjM hprefix).trans hend
  have hlt := hjump j hLj' hjM (hprev.trans_lt huj)
  omega

theorem leastPeriod_jump : leastPeriod_jump_type := by
  intro c Γ n
  change PuzzleBoundary c Γ → 2 ≤ n → CentralPrefix c Γ (n - 1) →
    leastPeriod c Γ (n - 1) < leastPeriod c Γ n →
    n < leastPeriod c Γ (n - 1) + leastPeriod c Γ n
  intro hΓ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hprefix hlt
    let d := leastPeriod c Γ (n - 1)
    let s := leastPeriod c Γ n
    change d < s at hlt
    change n < d + s
    by_contra! hsum
    have hprefix' : CentralPrefix c Γ (n - 1 - 1) :=
      fun j hj => hprefix j (by omega)
    have hd : 0 < d := leastPeriod_pos (by omega) hprefix'
    have hperiodD : PuzzlePeriod c Γ (n - 1) d :=
      (leastPeriod_spec c Γ (n - 1) (by omega) hprefix').1.resolve_left
        (show d ≠ n - 1 by omega)
    have hperiodS : PuzzlePeriod c Γ n s :=
      (leastPeriod_spec c Γ n (by omega) hprefix).1.resolve_left
        (show s ≠ n by omega)
    let k := s / d
    let u := s % d
    have heq : k * d + u = s := Nat.div_add_mod' s d
    have hk : 0 < k := Nat.div_pos hlt.le hd
    have hu : u < d := Nat.mod_lt s hd
    have hjump (L : ℕ) (hL : 1 ≤ L) (j : ℕ) (hLj : L < j) (hj : j ≤ n - 1) :
        leastPeriod c Γ (j - 1) < leastPeriod c Γ j →
        j < leastPeriod c Γ (j - 1) + leastPeriod c Γ j :=
      ih j (by omega) (by omega) (fun i hi => hprefix i (by omega))
    by_cases hu0 : 0 < u
    · let L := n - 1 - k * d
      have huL : u < L := by dsimp [L]; omega
      have hrem : PuzzlePeriod c Γ L u :=
        period_remainder hΓ hperiodD
          (PuzzlePeriod.persist hΓ hperiodS (by dsimp [L] at huL; omega) (by omega))
          hk hu0 heq.symm
      have hmin := (leastPeriod_spec c Γ L (by omega)
        (fun j hj => hprefix j (by dsimp [L] at *; omega))).2.2 u hrem
      have hdle := leastPeriod_le_of_jump_bound hΓ (show 1 ≤ L by omega)
        (show L ≤ n - 1 by dsimp [L]; omega) hprefix' hmin (le_refl d)
        (show u + d ≤ L + 1 by dsimp [L]; omega) (hjump L (by omega))
      change d ≤ u at hdle
      omega
    · have hs : s = k * d := by omega
      have hk2 : 2 ≤ k := by
        by_contra! hklt
        have hk1 : k = 1 := by omega
        rw [hk1, Nat.one_mul] at hs
        omega
      have hlevels (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
          leastPeriod c Γ (n - 1 - j * d) = d := by
        let L := n - 1 - j * d
        have hmul : j * d + d ≤ s := by
          rw [← Nat.succ_mul, hs]
          exact Nat.mul_le_mul_right d (by omega)
        have hL : 2 * d - 1 ≤ L := by dsimp [L]; omega
        have hLpos : 1 ≤ L := by omega
        have hLM : L ≤ n - 1 := Nat.sub_le (n - 1) (j * d)
        have hle : leastPeriod c Γ L ≤ d := leastPeriod_mono hΓ hLpos hLM hprefix'
        apply le_antisymm hle
        by_contra! hltL
        have hbound := leastPeriod_le_of_jump_bound hΓ hLpos hLM hprefix'
          (show leastPeriod c Γ L ≤ d - 1 by omega) (le_refl d)
          (by omega) (hjump L hLpos)
        change d ≤ d - 1 at hbound
        omega
      have hret := leastPeriod_return_lift hΓ hn hprefix rfl rfl hlt hsum hs hk2 hlevels
      have hdperiod : PuzzlePeriod c Γ n d := ⟨hd, by omega, hret⟩
      have hmin : s ≤ d := (leastPeriod_spec c Γ n (by omega) hprefix).2.2 d hdperiod
      omega

theorem leastPeriod_dvd : leastPeriod_dvd_type := by
  intro c Γ n s hΓ hn hprefix hperiodS hsum
  let d := leastPeriod c Γ n
  change d ∣ s
  change s + d ≤ n + 1 at hsum
  have hsN := hperiodS.2.1
  have hd : 0 < d := leastPeriod_pos hn hprefix
  have hmin : d ≤ s := (leastPeriod_spec c Γ n hn hprefix).2.2 s hperiodS
  have hperiodD : PuzzlePeriod c Γ n d :=
    (leastPeriod_spec c Γ n hn hprefix).1.resolve_left (show d ≠ n by omega)
  let k := s / d
  let u := s % d
  have heq : k * d + u = s := Nat.div_add_mod' s d
  have hk : 0 < k := Nat.div_pos hmin hd
  have hu : u < d := Nat.mod_lt s hd
  have hkd : 0 < k * d := Nat.mul_pos hk hd
  apply Nat.dvd_of_mod_eq_zero
  change u = 0
  by_contra! hu0
  let L := n - k * d
  have hL : u < L := by dsimp [L]; omega
  have hrem : PuzzlePeriod c Γ L u :=
    period_remainder hΓ hperiodD hperiodS hk (by omega) heq.symm
  have hminL := (leastPeriod_spec c Γ L (by omega)
    (fun j hj => hprefix j (by dsimp [L] at *; omega))).2.2 u hrem
  have hdle := leastPeriod_le_of_jump_bound hΓ (show 1 ≤ L by omega)
    (Nat.sub_le n (k * d)) hprefix hminL (le_refl d)
    (show u + d ≤ L + 1 by dsimp [L]; omega)
    (fun j hLj hj => leastPeriod_jump hΓ (by omega) (fun i hi => hprefix i (by omega)))
  change d ≤ u at hdle
  omega

end YeChenExp
