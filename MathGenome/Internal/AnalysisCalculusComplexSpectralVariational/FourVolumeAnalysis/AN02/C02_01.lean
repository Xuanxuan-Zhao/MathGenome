import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped ContDiff
open Specs.D04.C03.HigherInterfaces.Model
open Filter Topology NormedSpace

namespace FourVolumeAnalysis.AN02

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def finiteRegularity (k : ℕ) (U : Set E) (f : E → F) : Prop :=
  (∀ j : ℕ, j ≤ k → ContinuousOn (higherDifferential j f) U) ∧
  (∀ j : ℕ, j < k → DifferentiableOn ℝ (higherDifferential j f) U)

theorem differential_norm_eq_sup (j : ℕ) (T : Differential E F j) :
    ‖T‖ = sSup {r : ℝ | ∃ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) ∧ ‖T v‖ = r} := by
  let R := {r : ℝ | ∃ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) ∧ ‖T v‖ = r}
  have hu : ‖T‖ ∈ upperBounds R := by
    rintro _ ⟨v, hv, rfl⟩
    exact T.unit_le_opNorm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hv)
  have hb : BddAbove R := ⟨_, hu⟩
  have hz : ‖T 0‖ ∈ R := ⟨0, by simp, rfl⟩
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound
    ((norm_nonneg _).trans (le_csSup hb hz)) ?_) (csSup_le ⟨_, hz⟩ hu)
  intro v
  let w := fun i => normalize (v i)
  have hw : ‖T w‖ ∈ R := by
    refine ⟨w, fun i => ?_, rfl⟩
    by_cases hi : v i = 0
    · simp [w, hi]
    · exact (norm_normalize hi).le
  have he := T.map_smul_univ (fun i => ‖v i‖) w
  simp only [w, norm_smul_normalize] at he
  rw [he, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (le_csSup hb hw) (Finset.prod_nonneg fun i _ => norm_nonneg _)

theorem higher_zero (f : E → F) (x : E) (v : Fin 0 → E) :
    higherDifferential 0 f x v = f x := rfl

theorem higher_succ (j : ℕ) (f : E → F) (x : E) (v : Fin (j+1) → E) :
    higherDifferential (j+1) f x v =
      fderiv ℝ (higherDifferential j f) x (v 0) (Fin.tail v) := rfl

theorem diagonal_bound {j : ℕ} (T : Differential E F j) (h : E) :
    ‖differentialDiagonal T h‖ ≤ ‖T‖ * ‖h‖ ^ j := by
  simpa [differentialDiagonal] using T.le_opNorm (fun _ => h)

theorem taylor_expansion (k : ℕ) (f : E → F) (x h : E) :
    taylorPolynomial k f x h =
      ∑ j ∈ Finset.range (k+1), (j.factorial : ℝ)⁻¹ • higherDifferential j f x (fun _ => h) := rfl

theorem pointwise_zero (U : Set E) (f : E → F) (x : E) :
    TimesDifferentiableAt 0 U f x ↔ IsOpen U ∧ x ∈ U := Iff.rfl

theorem pointwise_succ (k : ℕ) (U : Set E) (f : E → F) (x : E) :
    TimesDifferentiableAt (k+1) U f x ↔
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        (∀ y ∈ V, TimesDifferentiableAt k U f y) ∧ DifferentiableAt ℝ (higherDifferential k f) x := by
  rw [TimesDifferentiableAt]
  constructor
  · rintro ⟨V, hV, hx, hs, hl, hd⟩
    exact ⟨V, hV, hx, hs, hl, (D04.totalDifferentiableAt_iff_differentiableAt V _ x hV hx).mp hd⟩
  · rintro ⟨V, hV, hx, hs, hl, hd⟩
    exact ⟨V, hV, hx, hs, hl, (D04.totalDifferentiableAt_iff_differentiableAt V _ x hV hx).mpr hd⟩

theorem finite_regularity (k : ℕ) (U : Set E) (f : E → F) (hU : IsOpen U) :
    ContDiffOn ℝ k f U ↔ finiteRegularity k U f := by
  have he (j : ℕ) : Set.EqOn (iteratedFDerivWithin ℝ j f U) (higherDifferential j f) U :=
    iteratedFDerivWithin_of_isOpen j hU
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hU.uniqueDiffOn]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨fun j hj => (hc j hj).congr (he j).symm, fun j hj => (hd j hj).congr (he j).symm⟩
  · rintro ⟨hc, hd⟩
    exact ⟨fun j hj => (hc j hj).congr (he j), fun j hj => (hd j hj).congr (he j)⟩

theorem finite_iff_crOn (k : ℕ) (U : Set E) (f : E → F) (hU : IsOpen U) :
    ContDiffOn ℝ k f U ↔ D04.CrOn k U f := (D04.crOn_iff_contDiffOn k U f hU).symm

theorem smooth_iff_all (U : Set E) (f : E → F) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ f U ↔ ∀ k : ℕ, D04.CrOn k U f := (D04.smoothOn_iff_contDiffOn U f hU).symm

theorem finite_pointwise (k : ℕ) (U : Set E) (f : E → F) (hU : IsOpen U) :
    ContDiffOn ℝ k f U → ∀ x ∈ U, TimesDifferentiableAt k U f x := by
  induction k with
  | zero => exact fun _ x hx => (pointwise_zero U f x).mpr ⟨hU, hx⟩
  | succ k ih =>
    intro hc x hx
    have hd := ((finite_regularity _ U f hU).mp hc).2 k (Nat.lt_succ_self k)
    exact (pointwise_succ k U f x).mpr ⟨U, hU, hx, Set.Subset.rfl,
      ih (hc.of_le (by exact_mod_cast Nat.le_succ k)), hd.differentiableAt (hU.mem_nhds hx)⟩

theorem pointwise_without_continuous_derivative :
    ∃ f : ℝ → ℝ, TimesDifferentiableAt 1 Set.univ f 0 ∧
      ¬ ContinuousAt (higherDifferential 1 f) 0 := by
  let f := fun x : ℝ => x ^ 2 * Real.sin x⁻¹
  have h0 : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [f, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero, smul_eq_mul]
    rw [← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ ht', one_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨f, (D04.timesDifferentiableAt_one _ _ _).mpr
    ((D04.totalDifferentiableAt_iff_differentiableAt _ _ _ isOpen_univ
      (Set.mem_univ _)).mpr h0.differentiableAt), ?_⟩
  intro hc
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ) ℝ (fun _ => 1)
  have he : ev ∘ higherDifferential 1 f = deriv f := by
    funext x
    exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := f) (x := x) (fun _ => 1)
  have hd : ContinuousAt (deriv f) 0 := he ▸ (ev.continuous.continuousAt.comp hc)
  let u := fun n : ℕ => ((n : ℝ) * (2 * Real.pi))⁻¹
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have hn : ∀ᶠ n in atTop, deriv f (u n) = -1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hx : u n ≠ 0 := by unfold u; positivity
    have hs : Real.sin (u n)⁻¹ = 0 := by
      simpa [u] using Real.sin_nat_mul_two_pi_sub 0 n
    have hc' : Real.cos (u n)⁻¹ = 1 := by
      simp [u]
    have h := ((hasDerivAt_id' (u n)).pow 2).mul ((hasDerivAt_id' (u n)).inv hx).sin
    change HasDerivAt f _ (u n) at h
    rw [h.deriv]
    simp [hs, hc']
    field_simp
  have hl : Tendsto (deriv f ∘ u) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hn)
  have bad := tendsto_nhds_unique (hd.tendsto.comp hu) hl
  rw [h0.deriv] at bad
  norm_num at bad

end FourVolumeAnalysis.AN02
