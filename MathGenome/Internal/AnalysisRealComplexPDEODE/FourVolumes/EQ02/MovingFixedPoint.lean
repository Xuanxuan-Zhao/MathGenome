import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_09

open Filter Topology

universe v w

/-- A family of contractions with a common rate has continuously varying fixed points. -/
theorem FourVolumes.EQ02.movingFixedPoint
    {P : Type v} [TopologicalSpace P] {X : Type w} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] (K : P → X → X) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hK : ∀ p x y, dist (K p x) (K p y) ≤ q * dist x y)
    (hc : ∀ x, Continuous (fun p => K p x)) :
    ∃ u : P → X, Continuous u ∧
      (∀ p, K p (u p) = u p) ∧
      (∀ p x, K p x = x → x = u p) ∧
      ∀ p r, dist (u p) (u r) ≤ dist (K p (u r)) (K r (u r)) / (1 - q) := by
  choose u fixed unique orbit using
    fun p => FourVolumes.AN01.contractionPrinciple (K p) q hq₀ hq₁ (hK p)
  have bound (p r : P) :
      dist (u p) (u r) ≤ dist (K p (u r)) (K r (u r)) / (1 - q) := by
    -- Start the iteration of K p at the fixed point for r.
    let x := fun n : ℕ => (K p)^[n] (u r)
    have step (n : ℕ) : x (n + 1) = K p (x n) :=
      Function.iterate_succ_apply' (K p) n (u r)
    rw [dist_comm, fixed r]
    exact ((orbit p x step).2 0).2
  refine ⟨u, continuous_iff_continuousAt.mpr ?_, fixed, unique, bound⟩
  intro r
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (fun p => dist (K p (u r)) (K r (u r)) / (1 - q))
      (𝓝 r) (𝓝 0) := by
    have cont := ((hc (u r)).dist (continuous_const (y := K r (u r)))).div_const (1 - q)
    simpa only [dist_self, zero_div] using cont.tendsto r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun p => bound p r)
