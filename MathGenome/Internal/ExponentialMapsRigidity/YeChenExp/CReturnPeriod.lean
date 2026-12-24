import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnPeriod
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CActive

open Filter Set

namespace YeChenExp

open Specs.YeChenExp.CReturnPeriod

private theorem centralPiece_antitone {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ) :
    Antitone (centralPiece c Γ) :=
  fun _ _ hmn =>
    connectedComponentIn_mono _ (compl_subset_compl.mpr (puzzleBoundaryAt_monotone hΓ hmn))

private theorem firstReturnTime_le_of_mem {c : ℂ} {Γ : Set ℂ} {m s : ℕ}
    (hs : 1 ≤ s) (hmem : a c s ∈ centralPiece c Γ m) :
    firstReturnTime c Γ m ≤ (s : ℕ∞) := by
  change (⨅ t : {t : ℕ // 1 ≤ t ∧ a c t ∈ centralPiece c Γ m}, (t.val : ℕ∞)) ≤ _
  exact iInf_le (fun t : {t : ℕ // 1 ≤ t ∧ a c t ∈ centralPiece c Γ m} =>
    (t.val : ℕ∞)) ⟨s, hs, hmem⟩

theorem firstReturnTime_mono : firstReturnTime_mono_type := by
  intro c Γ m n hΓ hmn _
  change _ ≤ ⨅ t : {t : ℕ // 1 ≤ t ∧ a c t ∈ centralPiece c Γ n}, (t.val : ℕ∞)
  exact le_iInf fun t =>
    firstReturnTime_le_of_mem t.property.1 (centralPiece_antitone hΓ hmn t.property.2)

private theorem leastPeriod_bounded_of_firstReturnTime_bounded
    {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ) (ha : CentralOrbitAvoids c Γ)
    {B : ℕ} (hB : ∀ m, firstReturnTime c Γ m ≤ (B : ℕ∞)) :
    ∀ n, 1 ≤ n → leastPeriod c Γ n ≤ B := by
  intro n hn
  have hp := leastPeriod_spec c Γ n hn (fun j _ => ha j)
  by_cases hnB : n ≤ B
  · exact hp.2.1.trans hnB
  · obtain ⟨s, heq, hsB⟩ := ENat.le_natCast_iff.mp (hB n)
    obtain ⟨hs, hmem⟩ := ((firstReturnTime_eq_nat c Γ n s (ha n)).mp heq).1
    exact (hp.2.2 s ⟨hs, by omega,
      centralPiece_antitone hΓ (Nat.sub_le n s) hmem⟩).trans hsB

theorem fixed_return_iff_leastPeriod_bounded : fixed_return_iff_leastPeriod_bounded_type := by
  intro c Γ hΓ ha
  constructor
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s, leastPeriod_bounded_of_firstReturnTime_bounded hΓ ha
      (fun m => firstReturnTime_le_of_mem hs (hmem m))⟩
  · rintro ⟨B, hB⟩
    let p (n : ℕ) := leastPeriod c Γ (n + 1)
    have hp : Monotone p := fun i j hij =>
      leastPeriod_mono hΓ (by omega) (by omega) (fun l _ => ha l)
    have hb : BddAbove (range p) := ⟨B, by
      rintro _ ⟨n, rfl⟩
      exact hB (n + 1) (by omega)⟩
    obtain ⟨k, hk⟩ := Nat.sSup_mem (range_nonempty _) hb
    let s := p k
    have hstable (n : ℕ) (hkn : k ≤ n) : p n = s :=
      le_antisymm ((le_csSup hb (mem_range_self n)).trans_eq hk.symm) (hp hkn)
    have period_at (m : ℕ) : PuzzlePeriod c Γ (m + k + s + 1) s := by
      have heq : leastPeriod c Γ (m + k + s + 1) = s :=
        hstable (m + k + s) (by omega)
      rcases (leastPeriod_spec c Γ (m + k + s + 1) (by omega) (fun j _ => ha j)).1 with h | h
      · omega
      · rwa [heq] at h
    refine ⟨s, (period_at 0).1, fun m => ?_⟩
    have hdepth : m ≤ m + k + s + 1 - s := by omega
    exact centralPiece_antitone hΓ hdepth (period_at m).2.2

theorem firstReturnTime_bounded_iff_fixed_return :
    firstReturnTime_bounded_iff_fixed_return_type := by
  intro c Γ hΓ ha
  constructor
  · rintro ⟨B, hB⟩
    exact (fixed_return_iff_leastPeriod_bounded hΓ ha).mpr
      ⟨B, leastPeriod_bounded_of_firstReturnTime_bounded hΓ ha hB⟩
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s, fun m => firstReturnTime_le_of_mem hs (hmem m)⟩

theorem firstReturnTime_tendsto_top_iff_leastPeriod_tendsto_atTop :
    firstReturnTime_tendsto_top_iff_leastPeriod_tendsto_atTop_type := by
  intro c Γ hΓ ha
  have hr : Tendsto (firstReturnTime c Γ) atTop (nhds (⊤ : ℕ∞)) ↔
      ¬ ∃ B : ℕ, ∀ m, firstReturnTime c Γ m ≤ (B : ℕ∞) := by
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    push Not
    simp only [eventually_atTop]
    exact forall_congr' fun B =>
      ⟨fun ⟨m, hm⟩ => ⟨m, hm m le_rfl⟩, fun ⟨m, hm⟩ =>
        ⟨m, fun n hmn => hm.trans_le (firstReturnTime_mono hΓ hmn (fun j _ => ha j))⟩⟩
  have hp : Tendsto (leastPeriod c Γ) atTop atTop ↔
      ¬ ∃ B : ℕ, ∀ n, 1 ≤ n → leastPeriod c Γ n ≤ B := by
    rw [tendsto_atTop_atTop]
    push Not
    constructor
    · intro h B
      obtain ⟨k, hk⟩ := h (B + 1)
      exact ⟨k + 1, by omega, Nat.lt_of_succ_le (hk (k + 1) (by omega))⟩
    · intro h B
      obtain ⟨k, hk, hBk⟩ := h B
      exact ⟨k, fun n hkn => hBk.le.trans
        (leastPeriod_mono hΓ hk hkn (fun j _ => ha j))⟩
  rw [hr, hp]
  exact not_congr ((firstReturnTime_bounded_iff_fixed_return hΓ ha).trans
    (fixed_return_iff_leastPeriod_bounded hΓ ha))

end YeChenExp
