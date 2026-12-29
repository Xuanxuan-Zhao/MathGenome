import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GermTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Filter Topology FourVolumes.EQ01.Series.Spec FourVolumes.EQ01.GermTransfer
namespace FourVolumes.EQ01.D01_08
variable {K : Type} [RCLike K]

/-- Multiplication by the coordinate shifts ordinary Taylor coefficients by one. -/
private lemma shift (f : K → K) (h : AnalyticAt K f 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun x => x * f x) 0 =
    (n+1 : K) * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero =>
    simpa using! ((hasDerivAt_id' (0 : K)).mul h.differentiableAt.hasDerivAt).deriv
  | succ n ih =>
    have he : deriv (fun x => x * f x) =ᶠ[𝓝 0] f + (fun x => x * deriv f x) := by
      filter_upwards [h.eventually_analyticAt] with x hx
      simpa using! ((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).deriv
    have hg : AnalyticAt K (fun x => x * deriv f x) 0 := analyticAt_id.mul h.deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq (n+1),
      iteratedDeriv_add h.contDiffAt hg.contDiffAt, ih _ h.deriv, iteratedDeriv_succ']
    push_cast
    ring

private lemma spatial (f : K → K) (h : AnalyticAt K f 0)
    (hd : ∀ᶠ x in 𝓝 0, f x = 1 / (1 + x ^ 2)) (k : ℕ) :
    iteratedDeriv (2*k) f 0 = (-1)^k * ((2*k).factorial : K) := by
  have e : f + (fun x => x * (x * f x)) =ᶠ[𝓝 0] (fun _ => 1) := by
    have hc : ContinuousAt (fun x : K => 1 + x ^ 2) 0 := by fun_prop
    filter_upwards [hd, hc.eventually_ne (by simp : (1:K) + 0 ^ 2 ≠ 0)] with x hx hn
    simp only [Pi.add_apply, hx]
    field_simp
  have ha : AnalyticAt K (fun x => x * f x) 0 := analyticAt_id.mul h
  have hb : AnalyticAt K (fun x => x * (x * f x)) 0 := analyticAt_id.mul ha
  induction k with
  | zero => simp [hd.self_of_nhds]
  | succ k ih =>
    have a := e.iteratedDeriv_eq (2*k+1+1)
    rw [iteratedDeriv_add h.contDiffAt hb.contDiffAt, shift _ ha, shift _ h, ih,
      iteratedDeriv_const, ite_eq_right (by omega)] at a
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast at *
    linear_combination a

/-- Transfer the heat equation through all derivatives at the origin. -/
private lemma heat {D : Type} [Fintype D] (t x : D) (u : (D → K) → K)
    (hu : AnalyticAt K u 0)
    (he : partialAt t u =ᶠ[𝓝 0] partialAt x (partialAt x u)) (k : ℕ) :
    iteratedDeriv k (u ∘ axis 0 t) 0 = iteratedDeriv (2*k) (u ∘ axis 0 x) 0 := by
  rw [axisIterated hu, axisIterated hu]
  suffices (List.replicate k t).foldr partialAt u =ᶠ[𝓝 0]
      (List.replicate (2*k) x).foldr partialAt u from this.eq_of_nhds
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldr_cons, Nat.mul_succ, List.replicate_add,
      List.foldr_append]
    refine (partialCongr ih t).trans ?_
    have p : ([t] ++ List.replicate (2*k) x).Perm (List.replicate (2*k) x ++ [t]) :=
      List.perm_append_comm
    have a := foldPerm hu p
    rw [List.foldr_append, List.foldr_append] at a
    refine a.trans ?_
    generalize List.replicate (2*k) x = l
    induction l with
    | nil => exact he
    | cons i l hi => exact partialCongr hi i

private lemma divergent (f : K → K) (h : AnalyticAt K f 0)
    (a : ∀ k : ℕ, iteratedDeriv k f 0 = (-1)^k * ((2*k).factorial : K)) : False := by
  obtain ⟨z,hz,hz'⟩ := ((h.hasFPowerSeriesAt.eventually_hasSum.filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h0 : z ≠ 0 := hz'
  let c (k : ℕ) := iteratedDeriv k f 0 / (k.factorial : K)
  have hs : Summable (fun k => c k * z ^ k) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c] using hz.summable
  have normc (k : ℕ) : ‖c k‖ = ((2*k).factorial : ℝ) / k.factorial := by
    simp [c, a, norm_div, norm_mul, norm_pow]
  have ratio (k : ℕ) : ‖c (k+1)‖ = (4*k+2 : ℝ) * ‖c k‖ := by
    rw [normc, normc, Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ k]
    push_cast
    field_simp
    ring
  refine not_summable_of_ratio_norm_eventually_ge (r := 2) (by norm_num) ?_ ?_ hs
  · apply Eventually.frequently
    filter_upwards with k
    rw [norm_mul, normc, norm_pow]
    positivity
  · have hp := norm_pos_iff.mpr h0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ‖z‖))]
      with k hk
    rw [norm_mul, norm_mul, ratio, norm_pow, norm_pow, pow_succ]
    have hb : 2 ≤ (4*k+2 : ℝ) * ‖z‖ := by
      have := (div_le_iff₀ hp).mp hk
      nlinarith
    convert mul_le_mul_of_nonneg_right hb (show 0 ≤ ‖c k‖ * ‖z‖ ^ k by positivity) using 1
    ring

theorem noAnalyticHeat : Spec.noAnalyticHeatType := by
  intro K inst u he hd hu
  have ha (i : Option (Fin 1)) : AnalyticAt K (u ∘ axis 0 i) 0 := by
    have hi : AnalyticAt K (axis (0 : Option (Fin 1) → K) i) 0 := by
      unfold axis
      fun_prop
    apply AnalyticAt.comp _ hi
    simpa [axis] using hu
  apply divergent _ (ha none)
  intro k
  rw [heat none (some 0) u hu he]
  apply spatial _ (ha (some 0))
  filter_upwards [hd] with x hx
  refine Eq.trans (congrArg u ?_) hx
  change axis 0 (some 0) x = Pi.single (some 0) x
  funext i
  by_cases hi : i = some (0 : Fin 1)
  · subst i
    simp [axis]
  · simp [axis, Pi.single_eq_of_ne hi]
    right
    letI : DecidableEq (Option (Fin 1)) := fun a b => Classical.propDecidable (a = b)
    exact Pi.single_eq_of_ne hi _

end FourVolumes.EQ01.D01_08
