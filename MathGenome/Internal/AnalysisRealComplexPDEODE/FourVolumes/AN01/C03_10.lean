import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_09
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Order.LiminfLimsup

open Filter Finset Topology

universe u

theorem FourVolumes.AN01.inexactContractionOrbits :
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ a b, dist (T a) (T b) ≤ q * dist a b) →
    ∃ p : X, T p = p ∧ (∀ r : X, T r = r → r = p) ∧
      ∀ (x : ℕ → X) (err : ℕ → ℝ), (∀ n, 0 ≤ err n) →
        (∀ n, dist (x (n + 1)) (T (x n)) ≤ err n) →
        (∀ N n : ℕ, N ≤ n →
          dist (x n) p ≤ q ^ (n - N) * dist (x N) p +
            ∑ k ∈ Finset.Ico N n, q ^ (n - 1 - k) * err k) ∧
        (Tendsto err atTop (𝓝 0) → Tendsto x atTop (𝓝 p)) ∧
        (∀ e : ℝ, 0 ≤ e → (∀ᶠ n in atTop, err n ≤ e) →
          limsup (fun n => dist (x n) p) atTop ≤ e / (1 - q)) := by
  intro X _ _ _ T q hq hlt hT
  obtain ⟨p, hp, hu, _⟩ := FourVolumes.AN01.contractionPrinciple T q hq hlt hT
  refine ⟨p, hp, hu, ?_⟩
  intro x err _ herr
  let d := fun n => dist (x n) p
  have step (n : ℕ) : d (n + 1) ≤ q * d n + err n := by
    have h := hT (x n) p
    rw [hp] at h
    rw [add_comm (q * d n)]
    exact (dist_triangle _ (T (x n)) _).trans (add_le_add (herr n) h)
  constructor
  · intro N n hn
    have h := discrete_gronwall_prod_general (u := d) (c := fun _ => q) (b := err)
      (fun i _ => step i) (fun _ _ => hq) hn
    simp only [prod_const, Nat.card_Ico, Nat.sub_add_eq] at h
    simpa only [d, mul_comm, Nat.sub_right_comm] using h
  have hpos := sub_pos.mpr hlt
  -- Above the equilibrium level, the excess decays at least geometrically.
  have tail (e : ℝ) (he : ∀ᶠ n in atTop, err n ≤ e)
      (y : ℝ) (hy : e / (1 - q) < y) : ∀ᶠ n in atTop, d n < y := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    let a := e / (1 - q)
    have ha : a * (1 - q) = e := div_mul_cancel₀ _ hpos.ne'
    have bound (n : ℕ) (hn : N ≤ n) : d n - a ≤ q ^ (n - N) * (d N - a) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Nat.succ_sub hn, pow_succ', mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_left ih hq)
        linarith [step n, hN n hn]
    have ht : Tendsto (fun n : ℕ => q ^ (n - N) * (d N - a)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).comp
        (tendsto_sub_atTop_nat N)).mul_const (d N - a)
    filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds (sub_pos.mpr hy))]
      with n hn hh
    exact (sub_lt_sub_iff_right a).mp ((bound n hn).trans_lt hh)
  constructor
  · intro he
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := half_pos hε
    apply tail (ε / 2 * (1 - q)) (he.eventually (gt_mem_nhds (mul_pos hh hpos)) |>.mono
      (fun _ h => le_of_lt h)) ε
    rw [mul_div_cancel_right₀ _ hpos.ne']
    exact half_lt_self hε
  · intro e _ he
    have hb : IsBoundedUnder (· ≤ ·) atTop d :=
      ⟨e / (1 - q) + 1, eventually_map.mpr
        ((tail e he _ (lt_add_one _)).mono fun _ h => h.le)⟩
    exact (limsup_le_iff (isCoboundedUnder_le_of_le atTop (fun n => dist_nonneg :
      ∀ n, 0 ≤ d n)) hb).mpr (tail e he)
