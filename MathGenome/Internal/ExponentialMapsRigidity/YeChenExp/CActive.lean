import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CActive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle

open Function Set

namespace YeChenExp

open Specs.YeChenExp.CActive

theorem puzzleBoundaryAt_monotone : puzzleBoundaryAt_mono_type :=
  @puzzleBoundaryAt_mono

theorem centralPrefix_of_avoids : centralPrefix_of_avoids_type := by
  intro c Γ N hΓ hN j hj
  exact fun h => hN (puzzleBoundaryAt_mono hΓ hj h)

private theorem mem_puzzlePiece_self {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hz : PuzzlePieceDefined c Γ n z) : z ∈ puzzlePiece c Γ n z :=
  mem_connectedComponentIn hz

private theorem puzzlePiece_subset_compl (c : ℂ) (Γ : Set ℂ) (n : ℕ) (z : ℂ) :
    puzzlePiece c Γ n z ⊆ (puzzleBoundaryAt c Γ n)ᶜ :=
  connectedComponentIn_subset _ _

private theorem iterate_mapsTo_puzzlePiece {c : ℂ} {Γ : Set ℂ} {n t : ℕ} {z : ℂ}
    (ht : t ≤ n) (hz : PuzzlePieceDefined c Γ n z) :
    MapsTo ((f c)^[t]) (puzzlePiece c Γ n z)
      (puzzlePiece c Γ (n - t) ((f c)^[t] z)) := by
  rw [← Nat.sub_add_cancel ht] at hz
  simpa only [Nat.sub_add_cancel ht] using
    (puzzlePiece_mapsTo (n := n - t) (k := t) hz)

theorem PuzzleActive.centralPrefix : PuzzleActive.centralPrefix_type := by
  intro c Γ x q m i hΓ _ hi
  exact centralPrefix_of_avoids hΓ (puzzlePiece_subset_compl _ _ _ _ hi.2)

theorem activeLag_predecessor : activeLag_predecessor_type := by
  intro c Γ x q m i h _ hadm hi _ hh
  have hiq : i ≤ q := hi.1
  have hj : i - h ≤ q := (Nat.sub_le i h).trans hiq
  have hdefined := hadm (i - h) hj
  have hlag : (f c)^[h] (lagPoint c x q i) = lagPoint c x q (i - h) := by
    change (f c)^[h] ((f c)^[q - i] x) = (f c)^[q - (i - h)] x
    rw [← iterate_add_apply, show h + (q - i) = q - (i - h) by omega]
  have ha := iterate_mapsTo_puzzlePiece (c := c) (Γ := Γ) (t := h)
    (n := m + i) (by omega) (hadm i hi.1) hi.2
  change a c h ∈ puzzlePiece c Γ (m + i - h) ((f c)^[h] (lagPoint c x q i)) at ha
  rw [hlag, show m + i - h = m + (i - h) by omega] at ha
  refine ⟨mem_puzzlePiece_self hdefined, ha, ?_⟩
  rw [puzzleActive_iff hj hdefined]
  constructor
  · intro heq
    exact heq ▸ ha
  · intro hcentral
    exact (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hcentral).symm

theorem consecutiveActive_eq_leastPeriod : consecutiveActive_eq_leastPeriod_type := by
  intro c Γ x q m i h hΓ hadm hi hh hhi hj hconsecutive
  change h = leastPeriod c Γ (m + i)
  have hn : 1 ≤ m + i := by omega
  have hprefix := PuzzleActive.centralPrefix hΓ hadm hi
  have hp := leastPeriod_spec c Γ (m + i) hn
    (fun k hk => hprefix k (by omega))
  have hle : leastPeriod c Γ (m + i) ≤ h := by
    by_cases hlt : h < m + i
    · apply hp.2.2 h
      refine ⟨hh, hlt, ?_⟩
      rw [show m + i - h = m + (i - h) by omega]
      exact (activeLag_predecessor hΓ hadm hi hh hhi).2.2.mp hj
    · exact hp.2.1.trans (by omega)
  refine le_antisymm ?_ hle
  by_contra! hlt
  rcases hp.1 with heq | hperiod
  · rw [heq] at hlt
    omega
  · let s := leastPeriod c Γ (m + i)
    have hs : s < h := hlt
    have hspos : 0 < s := hperiod.1
    have hsi : s ≤ i := by omega
    apply hconsecutive (i - s) (by omega) (by omega)
    apply (activeLag_predecessor hΓ hadm hi hspos hsi).2.2.mpr
    have hmem : a c s ∈ centralPiece c Γ (m + i - s) := hperiod.2.2
    rwa [show m + i - s = m + (i - s) by omega] at hmem

theorem PuzzlePeriod.centralPrefix : PuzzlePeriod.centralPrefix_type := by
  intro c Γ n s hΓ hs
  apply centralPrefix_of_avoids hΓ
  have havoid := puzzlePiece_subset_compl c Γ (n - s) 0 hs.2.2
  change (f c)^[n - s] ((f c)^[s] 0) ∉ Γ at havoid
  rwa [← iterate_add_apply, Nat.sub_add_cancel hs.2.1.le] at havoid

theorem PuzzlePeriod.persist : PuzzlePeriod.persist_type := by
  intro c Γ n s k hΓ hs hsk hkn
  have hprefix := PuzzlePeriod.centralPrefix hΓ hs
  have hdeep : 0 ∈ centralPiece c Γ (n - s) :=
    mem_puzzlePiece_self (hprefix _ (by omega))
  have hshallow : 0 ∈ centralPiece c Γ (k - s) :=
    mem_puzzlePiece_self (hprefix _ (by omega))
  have hle : k - s ≤ n - s := by omega
  exact ⟨hs.1, hsk, puzzlePiece_nested hΓ hle ⟨0, hdeep, hshallow⟩ hs.2.2⟩

theorem PuzzlePeriod.mapsTo_centralPiece : PuzzlePeriod.mapsTo_centralPiece_type := by
  intro c Γ n s hΓ hs
  have hz : PuzzlePieceDefined c Γ n 0 := PuzzlePeriod.centralPrefix hΓ hs n le_rfl
  have h := iterate_mapsTo_puzzlePiece hs.2.1.le hz
  have heq : centralPiece c Γ (n - s) = puzzlePiece c Γ (n - s) (a c s) :=
    connectedComponentIn_eq hs.2.2
  change MapsTo ((f c)^[s]) (centralPiece c Γ n) (centralPiece c Γ (n - s))
  rwa [heq]

theorem PuzzlePeriod.orbit_mul_mem : PuzzlePeriod.orbit_mul_mem_type := by
  intro c Γ n s j hΓ hs hjpos hj
  clear hjpos
  induction j with
  | zero =>
    simp only [Nat.zero_mul, Nat.sub_zero]
    exact mem_puzzlePiece_self (PuzzlePeriod.centralPrefix hΓ hs n le_rfl)
  | succ j ih =>
    rw [Nat.succ_mul] at hj ⊢
    have hperiod := PuzzlePeriod.persist hΓ hs
      (k := n - j * s) (by omega) (by omega)
    have hmem := PuzzlePeriod.mapsTo_centralPiece hΓ hperiod (ih (by omega))
    change (f c)^[s] ((f c)^[j * s] 0) ∈ centralPiece c Γ (n - j * s - s) at hmem
    rw [← iterate_add_apply, Nat.add_comm s (j * s)] at hmem
    rw [Nat.sub_sub] at hmem
    exact hmem

theorem leastPeriod_mono : leastPeriod_mono_type := by
  intro c Γ k n hΓ hk hkn hprefix
  change leastPeriod c Γ k ≤ leastPeriod c Γ n
  have hpN := leastPeriod_spec c Γ n (hk.trans hkn) hprefix
  have hpK := leastPeriod_spec c Γ k hk
    (fun j hj => hprefix j (by omega))
  rcases hpN.1 with heq | hperiod
  · rw [heq]
    exact hpK.2.1.trans hkn
  · by_cases hlt : leastPeriod c Γ n < k
    · exact hpK.2.2 _ (PuzzlePeriod.persist hΓ hperiod hlt hkn)
    · exact hpK.2.1.trans (by omega)

theorem leastPeriod_eq_depth_of_mem_boundary :
    leastPeriod_eq_depth_of_mem_boundary_type := by
  intro c Γ n hΓ hn hprefix hmem
  rcases (leastPeriod_spec c Γ n hn hprefix).1 with heq | hperiod
  · exact heq
  · exact (PuzzlePeriod.centralPrefix hΓ hperiod n le_rfl hmem).elim

end YeChenExp
