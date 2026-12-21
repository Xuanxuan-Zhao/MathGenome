import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LinearExp
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

noncomputable section

namespace GeoEleven.LinearExp

open Specs.GeoEleven.LinearExp
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local notation "IR" => 𝓘(ℝ, R)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "ι" => (Units.val : Rˣ → R)

/-- Lift the ambient exponential curve to units, with inverse given by the
exponential at the opposite time. -/
private def expCurve (A : R) (t : ℝ) : Rˣ :=
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  letI := NormedSpace.invertibleExp (t • A)
  unitOfInvertible (NormedSpace.exp (t • A))

private theorem expCurve_smooth (A : R) : ContMDiff Iℝ IR ∞ (expCurve A) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff Iℝ IR ∞ (fun t : ℝ => NormedSpace.exp (t • A))
  have hExp : ContDiff ℝ ∞ (NormedSpace.exp : R → R) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
  exact (hExp.comp (contDiff_id.smul contDiff_const)).contMDiff

private theorem expCurve_hasInitialVelocity (X : TangentSpace IR (1 : Rˣ)) :
    Specs.GeoEleven.OneParameter.HasInitialVelocity X (expCurve (show R from X)) := by
  let A : R := X
  have hs := expCurve_smooth A
  refine ⟨hs, ?_, ?_, ?_⟩
  · apply Units.ext
    change NormedSpace.exp ((0 : ℝ) • A) = 1
    simp
  · intro s t
    apply Units.ext
    change NormedSpace.exp ((s + t) • A) =
      NormedSpace.exp (s • A) * NormedSpace.exp (t • A)
    rw [add_smul]
    let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)
  · have hcomp := mfderiv_comp (I := Iℝ) (I' := IR) (I'' := IR) (0 : ℝ)
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [unitsDerivative, mfderiv_eq_fderiv] at hcomp
    change fderiv ℝ (fun t : ℝ => NormedSpace.exp (t • A)) 0 =
      mfderiv Iℝ IR (expCurve A) 0 at hcomp
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
      simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
    exact (DFunLike.congr_fun hcomp.symm 1).trans (fderiv_apply_one_eq_deriv.trans hd.deriv)

theorem unitsGamma : unitsGammaType := by
  intro R _ _ _ _ X t
  let : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let A : R := X
  have h : expCurve A = Specs.GeoEleven.Exponential.gammaValue (G := Rˣ) X :=
    Exponential.gamma_unique X _ (expCurve_hasInitialVelocity X)
  simp only [unitsDerivative]
  change (Specs.GeoEleven.Exponential.gammaValue (G := Rˣ) X t : R) =
      NormedSpace.exp (t • A) ∧
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t ∧
      ((Specs.GeoEleven.Exponential.gammaValue (G := Rˣ) X t)⁻¹ : Rˣ).val =
        NormedSpace.exp ((-t) • A)
  rw [← h]
  refine ⟨rfl, hasDerivAt_exp_smul_const A t, ?_⟩
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let := NormedSpace.invertibleExp (t • A)
  change ⅟(NormedSpace.exp (t • A)) = NormedSpace.exp ((-t) • A)
  rw [NormedSpace.invOf_exp, neg_smul]

theorem unitsExp : unitsExpType := by
  intro R _ _ _ _ X
  let A : R := mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 X
  exact (unitsGamma X 1).1.trans (congrArg (NormedSpace.exp : R → R) (one_smul ℝ A))

private theorem expSeries (X : R) : ExpSeries X (NormedSpace.exp X) :=
  ⟨NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X,
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X⟩

private theorem expSeries_of_eq {X Y : R} (h : Y = NormedSpace.exp X) :
    ExpSeries X Y :=
  h.symm ▸ expSeries X

end Units

set_option backward.isDefEq.respectTransparency false in
theorem matrixExp : matrixExpType := by
  intro n 𝕜 _
  dsimp only
  intro X
  have h := unitsExp X
  exact ⟨h, expSeries_of_eq h⟩

theorem endExp : endExpType := by
  intro 𝕜 V _ _ _ _
  dsimp only
  intro X
  let : FiniteDimensional ℝ (V →L[𝕜] V) := (MatrixGL.endGLGeometry 𝕜 V).2.2.1
  have h := unitsExp X
  exact ⟨h, expSeries_of_eq h⟩

theorem coordinateExpSeries : coordinateExpSeriesType := by
  intro R S _ _ _ _ _ _ e X
  let f : R →L[ℝ] S := e.toLinearMap.toContinuousLinearMap
  obtain ⟨hs, ha⟩ := expSeries X
  refine ⟨hs.mapL f, ?_⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => f.le_opNorm (((k.factorial : ℝ)⁻¹) • X ^ k))
    (ha.mul_left ‖f‖)

end GeoEleven.LinearExp
