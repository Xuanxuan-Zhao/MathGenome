import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.SchwartzFourier
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.SchwartzFourierInversion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory
open scoped ContDiff

namespace AN06.Fourier

noncomputable section

open _root_.ExpandedFA.Fourier (SchwartzIndex basisVector monomial coordinateSchwartzSeminorm)
open Specs.AN06.Fourier (coordinateWordCount coordinateWeightedValue)

variable {d : ℕ}

abbrev schwartzPartial (j : Fin d) : Schwartz d →L[ℂ] Schwartz d :=
  Specs.AN06.Fourier.schwartzPartial j

abbrev schwartzCoordinate (j : Fin d) : Schwartz d →L[ℂ] Schwartz d :=
  Specs.AN06.Fourier.schwartzCoordinate j

abbrev schwartzConvolution : Schwartz d →ₗ[ℂ] Schwartz d →L[ℂ] Schwartz d :=
  Specs.AN06.Fourier.schwartzConvolution

private theorem basis_eq_basisVector (j : Fin d) :
    Specs.AN06.Fourier.coordinateBasis d j = basisVector j :=
  coordinateBasis_apply j

/-- Every multi-index is represented by a word of its coordinate occurrences. -/
theorem coordinateWord_realizes : Specs.AN06.Fourier.coordinateWordRealizesType := by
  intro d α
  let e := (Fintype.equivFin (Σ j, Fin (α j))).symm
  let a := fun i => (e i).1
  refine ⟨_, a, fun j => ?_⟩
  let fiber : {v : (Σ j, Fin (α j)) // v.1 = j} ≃ Fin (α j) := {
    toFun v := v.2 ▸ v.1.2
    invFun i := ⟨⟨j, i⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨j', i⟩, hj⟩
      cases hj
      rfl
    right_inv _ := rfl
  }
  unfold coordinateWordCount
  simpa using Fintype.card_congr ((e.subtypeEquivOfSubtype (p := fun v => v.1 = j)).trans fiber)

theorem coordinateMonomial_eq_prod_pow :
    Specs.AN06.Fourier.coordinateMonomialType := by
  intro d k a x
  rw [← Fintype.prod_fiberwise' a (fun j => x j)]
  simp only [Finset.prod_const, Finset.card_univ, coordinateWordCount]

private abbrev SmoothFunction (d : ℕ) :=
  {f : Euclidean d → ℂ // ContDiff ℝ ∞ f}

private def smoothDirectionalDeriv (v : Euclidean d) (f : SmoothFunction d) :
    SmoothFunction d :=
  ⟨fun x => fderiv ℝ f.val x v, (f.property.fderiv_right (by simp)).clm_apply contDiff_const⟩

private theorem smoothDirectionalDeriv_comm (v w : Euclidean d) (f : SmoothFunction d) :
    smoothDirectionalDeriv v (smoothDirectionalDeriv w f) =
      smoothDirectionalDeriv w (smoothDirectionalDeriv v f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  have h := (f.property.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  simp only [fderiv_clm_apply h (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (f.property.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq v w

private theorem fold_directions_eq_iteratedFDeriv {n : ℕ} (v : Fin n → Euclidean d)
    (f : SmoothFunction d) (x : Euclidean d) :
    ((List.ofFn v).foldr smoothDirectionalDeriv f).val x = iteratedFDeriv ℝ n f.val x v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    change fderiv ℝ ((List.ofFn (Fin.tail v)).foldr smoothDirectionalDeriv f).val x (v 0) = _
    rw [show ((List.ofFn (Fin.tail v)).foldr smoothDirectionalDeriv f).val =
      (fun y => iteratedFDeriv ℝ n f.val y (Fin.tail v)) from funext (ih (Fin.tail v))]
    exact (DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (f.property.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) x)).symm

/-- The mixed derivative depends only on the multiplicities of its directions. -/
theorem mixedPartial_eq_of_counts : Specs.AN06.Fourier.mixedPartialEqOfCountsType := by
  intro d n a b f hf hcount x
  let fibers (j : Fin d) : {i // a i = j} ≃ {i // b i = j} :=
    Fintype.equivOfCardEq (hcount j)
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fibers
  have hab : (fun i => coordinateBasis d (a i)) = (fun i => coordinateBasis d (b i)) ∘ σ := by
    funext i
    exact congrArg (coordinateBasis d) (Equiv.ofFiberEquiv_map fibers i).symm
  have hperm := Equiv.Perm.ofFn_comp_perm σ (fun i => coordinateBasis d (b i))
  rw [← hab] at hperm
  let g : SmoothFunction d := ⟨f, hf⟩
  have hfold := hperm.foldr_eq' (f := smoothDirectionalDeriv)
    (fun v _ w _ k => smoothDirectionalDeriv_comm w v k) g
  exact (fold_directions_eq_iteratedFDeriv _ g x).symm.trans <|
    (congrArg (fun h : SmoothFunction d => h.val x) hfold).trans
      (fold_directions_eq_iteratedFDeriv _ g x)

private theorem coordinateWeightedValue_eq (s : SchwartzIndex d) (f : Euclidean d → ℂ)
    (x : Euclidean d) :
    coordinateWeightedValue s f x = (monomial s.weight x : ℂ) *
      iteratedFDeriv ℝ s.order f x (fun i => basisVector (s.directions i)) := by
  simp only [coordinateWeightedValue, monomial, basis_eq_basisVector]

theorem schwartz_characterization : Specs.AN06.Fourier.schwartzCharacterizationType := by
  intro d f
  rw [_root_.ExpandedFA.Fourier.schwartz_characterization ℂ d f]
  simp only [coordinateWeightedValue_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h s
    obtain ⟨C, hC⟩ := h s
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  · intro h s
    obtain ⟨C, hC⟩ := h s
    exact ⟨C, fun x => hC (Set.mem_range_self x)⟩

theorem coordinate_seminorm_eq_iSup : Specs.AN06.Fourier.coordinateSeminormType := by
  intro d s f
  have hform (C : ℝ) (hC : 0 ≤ C) :
      coordinateSchwartzSeminorm ℂ s f ≤ C ↔
        ∀ x, ‖coordinateWeightedValue s f x‖ ≤ C := by
    simp only [coordinateWeightedValue_eq]
    exact _root_.ExpandedFA.Fourier.seminorm_formula ℂ d s f C hC
  have hbound := (hform _ (apply_nonneg (coordinateSchwartzSeminorm ℂ s) f)).mp le_rfl
  have hsup : BddAbove (Set.range fun x => ‖coordinateWeightedValue s f x‖) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hbound x⟩
  have hx := le_ciSup hsup 0
  exact le_antisymm
    ((hform _ ((norm_nonneg _).trans hx)).mpr (le_ciSup hsup)) (ciSup_le hbound)

theorem coordinate_seminorm_topology : Specs.AN06.Fourier.coordinateSeminormTopologyType :=
  _root_.ExpandedFA.Fourier.seminorm_topology ℂ

theorem schwartz_fourier_automorphism : Specs.AN06.Fourier.schwartzFourierAutomorphismType := by
  intro d
  exact ⟨fun f => funext (schwartzFourier_apply f), fun g => funext (schwartzFourierInv_apply g)⟩

theorem schwartz_fourier_inversion : Specs.AN06.Fourier.schwartzFourierInversionType := by
  intro d f x
  obtain ⟨hf, hi⟩ := schwartz_fourier_automorphism d
  constructor
  · rw [← hf f, ← hi, ContinuousLinearEquiv.symm_apply_apply]
  · rw [← hi f, ← hf, ContinuousLinearEquiv.apply_symm_apply]

theorem schwartz_fourier_square : Specs.AN06.Fourier.schwartzFourierSquareType := by
  intro d f x
  obtain ⟨hf, _⟩ := schwartz_fourier_automorphism d
  rw [← hf f, ← hf]
  exact _root_.ExpandedFA.Fourier.Inversion.fourier_square d f x

theorem schwartzPartial_apply (j : Fin d) (f : Schwartz d) (x : Euclidean d) :
    schwartzPartial j f x = fderiv ℝ f x (coordinateBasis d j) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (coordinateBasis d j) f x

theorem schwartzCoordinate_apply (j : Fin d) (f : Schwartz d) (x : Euclidean d) :
    schwartzCoordinate j f x = (x j : ℂ) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (_root_.ExpandedFA.Fourier.coordinate_growth j) f x

theorem schwartzConvolution_apply : Specs.AN06.Fourier.schwartzConvolutionApplyType := by
  intro d f g x
  exact _root_.ExpandedFA.Fourier.Inversion.convolution_integral d f g x

theorem schwartzConvolution_exists : Specs.AN06.Fourier.schwartzConvolutionExistsType := by
  intro d f g x
  change Integrable (fun y => f y * g (x - y)) volume
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 g)).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable
      (f.continuous.mul (g.continuous.comp (continuous_const.sub continuous_id)))
  · filter_upwards [] with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ g _) (norm_nonneg _)

theorem schwartz_fourier_partial : Specs.AN06.Fourier.schwartzFourierPartialType := by
  intro d j f ξ
  have hpartial := funext (schwartzPartial_apply j f)
  obtain ⟨hf, _⟩ := schwartz_fourier_automorphism d
  rw [← hpartial, ← hf, ← hf]
  have h := _root_.ExpandedFA.Fourier.Inversion.fourier_partial d j f
  change schwartzFourier d
      (LineDeriv.lineDerivOpCLM ℂ (Schwartz d) (basisVector j) f) =
    (2 * (Real.pi : ℂ) * Complex.I) • schwartzCoordinate j (schwartzFourier d f) at h
  have heval := congrArg (fun g : Schwartz d => g ξ) h
  change schwartzFourier d (LineDeriv.lineDerivOpCLM ℂ (Schwartz d) (basisVector j) f) ξ =
    (2 * (Real.pi : ℂ) * Complex.I) * schwartzCoordinate j (schwartzFourier d f) ξ at heval
  simpa only [Specs.AN06.Fourier.schwartzPartial, basis_eq_basisVector,
    schwartzCoordinate_apply, mul_assoc] using heval

theorem schwartz_fourier_coordinate : Specs.AN06.Fourier.schwartzFourierCoordinateType := by
  intro d j f ξ
  have hcoordinate := funext (schwartzCoordinate_apply j f)
  obtain ⟨hf, _⟩ := schwartz_fourier_automorphism d
  rw [← hcoordinate, ← hf, ← hf]
  have h := _root_.ExpandedFA.Fourier.Inversion.fourier_coordinate d j f
  change schwartzFourier d (schwartzCoordinate j f) =
    (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
      LineDeriv.lineDerivOpCLM ℂ (Schwartz d) (basisVector j) (schwartzFourier d f) at h
  have heval := congrArg (fun g : Schwartz d => g ξ) h
  change schwartzFourier d (schwartzCoordinate j f) ξ =
    (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      LineDeriv.lineDerivOpCLM ℂ (Schwartz d) (basisVector j) (schwartzFourier d f) ξ at heval
  rw [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] at heval
  simpa only [basis_eq_basisVector] using heval

theorem schwartz_fourier_convolution : Specs.AN06.Fourier.schwartzFourierConvolutionType := by
  intro d f g ξ
  obtain ⟨hf, _⟩ := schwartz_fourier_automorphism d
  rw [← funext (schwartzConvolution_apply f g), ← hf, ← hf, ← hf]
  exact _root_.ExpandedFA.Fourier.Inversion.fourier_convolution d f g ξ

end

end AN06.Fourier
