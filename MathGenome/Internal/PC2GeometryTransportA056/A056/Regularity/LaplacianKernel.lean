import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LaplacianKernel
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.LaplaceFundamental

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff
open ExpandedFA.Distributions ExpandedFA.PartIV.LaplaceFundamental
namespace A056.LaplacianKernel
variable {m : ℕ}

private abbrev coords (m : ℕ) := PiLp.homeomorph 2 (fun _ : Fin m => ℝ)

private lemma pullLocal {f : Domain m → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (f ∘ coords m) volume := by
  apply (locallyIntegrable_map_homeomorph (coords m)).1
  have h : Measure.map (coords m) volume = volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin m)).map_eq
  rwa [h]

theorem localKernel (hm : 1 ≤ m) : LocallyIntegrable (Γ m) volume :=
  pullLocal (locallyIntegrable_kernel hm)

theorem localGradient (hm : 1 ≤ m) (i : Fin m) : LocallyIntegrable (G i) volume :=
  pullLocal (locallyIntegrable_kernelGradient hm i)

theorem localGradientVector (hm : 1 ≤ m) :
    LocallyIntegrable (fun x : E m => (WithLp.toLp 2 (fun i => G i x) : E m)) volume := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  exact Integrable.of_eval_piLp fun i => (localGradient hm i).integrableOn_isCompact hs

theorem localGradientNorm (hm : 1 ≤ m) :
    LocallyIntegrable (fun x : E m => ‖(WithLp.toLp 2 (fun i => G i x) : E m)‖) volume := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  exact ((localGradientVector hm).integrableOn_isCompact hs).norm

private lemma area_one : area 1 = 2 := by
  simp [area, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp : Module.finrank ℝ (E 1) = 2 * 0 + 1)]

private lemma neq {x : E m} (hx : x ≠ 0) : coords m x ≠ 0 :=
  fun h => hx ((coords m).injective h)

theorem firstDerivative (hm : 1 ≤ m) (i : Fin m) (x : E m) (hx : x ≠ 0) :
    HasLineDerivAt ℝ (Γ m) (G i x) x (axis i) := by
  by_cases h : m = 1
  · subst m
    have hr := (radius_hasLineDerivAt _ (neq hx) i).div_const 2
    change HasLineDerivAt ℝ (fun y : E 1 => ‖y‖ / 2) (G i x) x (axis i)
    rw [G, area_one, Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact hr
  · exact kernel_hasLineDerivAt (by omega : 2 ≤ m) _ (neq hx) i

theorem hessian (_hm : 2 ≤ m) (j k : Fin m) (x : E m) (hx : x ≠ 0) :
    HasLineDerivAt ℝ (G j) (K j k x) x (axis k) := by
  have hp := norm_pos_iff.mpr hx
  have hr : HasDerivAt (fun t : ℝ => ‖x + t • axis k‖) (x k / ‖x‖) 0 :=
    radius_hasLineDerivAt _ (neq hx) k
  have hc : HasDerivAt (fun t : ℝ => (x + t • axis k) j)
      (if j = k then 1 else 0) 0 := by
    simpa [axis, Pi.single_apply] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (axis k j)).const_add (x j))
  have hd := (hc.mul (hr.rpow_const (p := -(m : ℝ)) (Or.inl (by simpa using hp.ne')))).div_const (area m)
  change HasDerivAt (fun t : ℝ => G j (x + t • axis k)) _ 0
  convert hd using 1
  · rfl
  simp only [zero_smul, add_zero, K, Real.rpow_sub_one hp.ne']
  field_simp
  ring

private abbrev liftE (m : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm

private def pullTest (φ : E m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tests ℝ (⊤ : Opens (Domain m)) :=
  ⟨φ ∘ liftE m, hφ.comp (liftE m).contDiff, hc.comp_homeomorph (coords m).symm,
    fun _ _ => trivial⟩

private lemma pullD (i : Fin m) (f : E m → ℝ) :
    (fun y => fderiv ℝ (f ∘ liftE m) y (coordinateVector i)) = D i f ∘ liftE m := by
  funext y
  rw [(liftE m).comp_right_fderiv]
  rfl

private lemma pullDD (i : Fin m) (φ : E m → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    partialFunction [i,i] (pullTest φ hφ hc) = D i (D i φ) ∘ liftE m := by
  simp only [partialFunction]
  change (fun y => fderiv ℝ (fun z => fderiv ℝ (φ ∘ liftE m) z (coordinateVector i))
    y (coordinateVector i)) = _
  rw [pullD, pullD]

private lemma changeVolume (f : Domain m → ℝ) :
    (∫ x : E m, f (coords m x)) = ∫ y, f y :=
  (PiLp.volume_preserving_ofLp (ι := Fin m)).integral_comp
    (coords m).measurableEmbedding f

theorem fundamental (hm : 1 ≤ m) (φ : E m → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, Γ m x * ∑ i : Fin m, D i (D i φ) x) = φ 0 := by
  have h := pairing_identity ℝ m hm (pullTest φ hφ hc)
  rw [← changeVolume] at h
  simp only [testLaplacian_apply, pullDD] at h
  exact h

theorem gradientPairing (hm : 2 ≤ m) (i : Fin m) (φ : E m → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, Γ m x * D i φ x) = - ∫ x, G i x * φ x := by
  let g := pullTest φ hφ hc
  let g' := testPartialCLM [i] g
  have hg (x : Domain m) : HasLineDerivAt ℝ g (g' x) x (coordinateVector i) := by
    have h := (g.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (coordinateVector i)
    unfold g'
    rw [testPartial_formula ℝ m ⊤ [i] g]
    exact h
  have hk := locallyIntegrable_kernel (show 1 ≤ m by omega)
  have h := integral_smul_lineDeriv_off_origin hm i (kernel m) (kernelGradient m i) g g'
    (hk.integrable_smul_right_of_hasCompactSupport g.continuous g.hasCompactSupport)
    ((locallyIntegrable_kernelGradient (by omega) i).integrable_smul_right_of_hasCompactSupport
      g.continuous g.hasCompactSupport)
    (hk.integrable_smul_right_of_hasCompactSupport g'.continuous g'.hasCompactSupport)
    (fun x hx => kernel_hasLineDerivAt hm x hx i) hg
  have he : ⇑g' = D i φ ∘ liftE m := by
    unfold g'
    rw [testPartial_formula ℝ m ⊤ [i] g]
    simp only [partialFunction]
    exact pullD i φ
  rw [← changeVolume, ← changeVolume (fun y => kernelGradient m i y • g y), he] at h
  exact h

end A056.LaplacianKernel
