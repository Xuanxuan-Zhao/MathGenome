import Mathlib.Analysis.SpecialFunctions.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

noncomputable section

namespace Specs.GeoEleven.LinearExp

/-- Absolute convergence of the factorial series, including its sum. -/
def ExpSeries {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (X Y : R) : Prop :=
  HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) Y ∧
    Summable (fun k : ℕ => ‖((k.factorial : ℝ)⁻¹) • X ^ k‖)

def unitsExpType : Prop :=
  ∀ {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] (X : TangentSpace 𝓘(ℝ, R) (1 : Rˣ)),
    (Exponential.expValue (G := Rˣ) X : R) =
      NormedSpace.exp (show R from mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 X)

def unitsGammaType : Prop :=
  ∀ {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] (X : TangentSpace 𝓘(ℝ, R) (1 : Rˣ)) (t : ℝ),
    let A : R := mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 X
    (Exponential.gammaValue (G := Rˣ) X t : R) = NormedSpace.exp (t • A) ∧
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t ∧
      ((Exponential.gammaValue (G := Rˣ) X t)⁻¹ : Rˣ).val = NormedSpace.exp ((-t) • A)

set_option backward.isDefEq.respectTransparency false in
def matrixExpType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜],
    let R := Matrix (Fin n) (Fin n) 𝕜
    letI := MatrixGL.matrixGLChartedSpace n 𝕜
    ∀ X : TangentSpace 𝓘(ℝ, R) (1 : MatrixModels.GLValue n 𝕜),
      let A : R := mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (MatrixModels.matrixValValue n 𝕜) 1 X
      let Y := MatrixModels.matrixValValue n 𝕜 (Exponential.expValue (G := MatrixModels.GLValue n 𝕜) X)
      Y = NormedSpace.exp A ∧ ExpSeries A Y

def endExpType : Prop :=
  ∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V],
    let R := V →L[𝕜] V
    ∀ X : TangentSpace 𝓘(ℝ, R) (1 : Rˣ),
      let A : R := mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) 1 X
      let Y : R := Exponential.expValue (G := Rˣ) X
      Y = NormedSpace.exp A ∧ ExpSeries A Y

/-- Any linear change of finite-dimensional normed coordinates transports
both the sum and absolute convergence of the same series. In particular,
the identity between two normed realizations compares the two norms. -/
def coordinateExpSeriesType : Prop :=
  ∀ {R S : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (e : R ≃ₗ[ℝ] S) (X : R),
    HasSum (fun k : ℕ => e (((k.factorial : ℝ)⁻¹) • X ^ k)) (e (NormedSpace.exp X)) ∧
      Summable (fun k : ℕ => ‖e (((k.factorial : ℝ)⁻¹) • X ^ k)‖)

end Specs.GeoEleven.LinearExp
