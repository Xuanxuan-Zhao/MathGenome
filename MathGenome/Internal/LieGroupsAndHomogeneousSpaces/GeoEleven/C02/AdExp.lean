import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdExp
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.AdExp
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

def adOperator : adOperatorType := @adOperatorValue

theorem adjoint_exp : adjoint_expType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X
  let R := E →L[ℝ] E
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, R)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ R := (MatrixGL.endGLGeometry ℝ E).2.2.1
  let : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let A : G →* Rˣ := adjoint (E := E)
  let D := groupHomDifferential (E := E) (F := R) A X
  have hMap : A (Exponential.exp (E := E) X) = Exponential.exp (E := R) D :=
    Exponential.map_exp A contMDiff_adjoint X
  have hD : (show R from D) = adOperator (E := E) (G := G) X := by
    apply ContinuousLinearMap.ext
    intro y
    have hd : (show R from D) = mfderiv I J A (1 : G) X := by
      dsimp only [D]
      rw [groupHomDifferential_apply]
      rfl
    rw [hd]
    exact adjointDifferential_eq_ad A (adjoint_val (E := E)) X y
  change (A (Exponential.exp (E := E) X) : R) =
    NormedSpace.exp (adOperator (E := E) (G := G) X)
  rw [hMap]
  have hExp : (Exponential.exp (E := R) (G := Rˣ) D : R) =
      NormedSpace.exp (show R from mfderiv J J (Units.val : Rˣ → R) (1 : Rˣ) D) :=
    LinearExp.unitsExp D
  rw [hExp, unitsDerivative]
  exact congrArg (NormedSpace.exp : R → R) hD

private theorem exp_preserves_submodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (A : E →L[ℝ] E) (hA : ∀ y ∈ S, A y ∈ S)
    (y : E) (hy : y ∈ S) : NormedSpace.exp A y ∈ S := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp (n : ℕ) : (A ^ n) y ∈ S := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hy
    | succ n ih =>
      rw [pow_succ']
      exact hA _ ih
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
    (ContinuousLinearMap.apply ℝ E y)
  apply S.closed_of_finiteDimensional.mem_of_tendsto hsum
  exact Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => S.smul_mem _ (hp n)

theorem adjoint_exp_submodule : adjoint_exp_submoduleType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X S hS t
  let A : G →* (E →L[ℝ] E)ˣ := adjoint (E := E)
  let g (s : ℝ) : G := Exponential.exp (E := E) (s • X)
  have hStable (s : ℝ) (y : E) (hy : y ∈ S) : (A (g s) : E →L[ℝ] E) y ∈ S := by
    change Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
      (Specs.GeoEleven.Exponential.expValue (E := E) (s • X)) y ∈ S
    rw [adjoint_exp]
    apply exp_preserves_submodule S _ _ y hy
    intro z hz
    change adOperator (E := E) (G := G) (s • X) z ∈ S
    have hsmul : adOperator (E := E) (G := G) (s • X) z =
        s • adOperator (E := E) (G := G) X z := by
      change Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G) (s • X) z = _
      rw [map_smul]
      rfl
    rw [hsmul]
    exact S.smul_mem s (hS z hz)
  change S.map (A (g t) : E →L[ℝ] E).toLinearMap = S
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hStable t y hy
  · intro y hy
    refine ⟨(A (g (-t)) : E →L[ℝ] E) y, hStable (-t) y hy, ?_⟩
    have hInv : g (-t) = (g t)⁻¹ := by
      change Exponential.exp (E := E) ((-t) • X) = (g t)⁻¹
      rw [neg_smul]
      exact Exponential.exp_neg (t • X)
    change ((A (g t) * A (g (-t)) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y = y
    rw [hInv, map_inv, mul_inv_cancel]
    rfl

end GeoEleven
