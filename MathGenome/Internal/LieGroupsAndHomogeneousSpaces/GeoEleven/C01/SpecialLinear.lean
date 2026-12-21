import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.RegularFiber
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialLinear

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set Topology

noncomputable section

namespace GeoEleven.SpecialLinear

open Specs.GeoEleven.SpecialLinear Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.MatrixModels (GLValue SLValue matrixValValue subgroupMatrixValValue)

attribute [local instance] LieRing.ofAssociativeRing

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

def traceZero : traceZeroType := @traceZeroValue

section Determinant

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The matrix norm and the product norm on the rows give the same finite-dimensional
coordinates. -/
private def rowCoordinates : Mat[n, 𝕜] →L[ℝ] (Fin n → Fin n → 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The determinant is continuous and real multilinear in its rows. -/
private def detRows : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → 𝕜) 𝕜 :=
  { Matrix.detRowAlternating.toMultilinearMap.restrictScalars ℝ with
    cont := (continuous_id : Continuous (id : Mat[n, 𝕜] → Mat[n, 𝕜])).matrix_det }

theorem det_contDiff : det_contDiffType := by
  intro n 𝕜 _
  exact ((detRows (n := n) (𝕜 := 𝕜)).analyticOnNhd (s := univ)).contDiff.comp
    (rowCoordinates (n := n) (𝕜 := 𝕜)).contDiff

private theorem det_fderiv_rows (A U : Mat[n, 𝕜]) :
    fderiv ℝ Matrix.det A U = ∑ i, (A.updateRow i (U i)).det := by
  have h := ((detRows (n := n) (𝕜 := 𝕜)).hasFDerivAt (rowCoordinates A)).comp A
    (rowCoordinates (n := n) (𝕜 := 𝕜)).hasFDerivAt
  change HasFDerivAt Matrix.det _ A at h
  rw [h.fderiv]
  change detRows.linearDeriv (rowCoordinates A) (rowCoordinates U) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- Each derivative summand replaces one row by the corresponding row of the increment. -/
theorem det_fderiv : det_fderivType := by
  intro n 𝕜 _ A U
  let M : Mat[n, 𝕜] := A
  let V : Mat[n, 𝕜] := U * (↑(A⁻¹) : Mat[n, 𝕜])
  have hVM : V * M = U := by
    change (U * (↑(A⁻¹) : Mat[n, 𝕜])) * (↑A : Mat[n, 𝕜]) = U
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hrow (i : Fin n) : U i = ∑ j, V i j • M j := by
    funext k
    rw [← hVM]
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change fderiv ℝ Matrix.det M U =
    M.det * Matrix.trace ((↑(A⁻¹) : Mat[n, 𝕜]) * U)
  rw [det_fderiv_rows, Matrix.trace_mul_comm (↑(A⁻¹) : Mat[n, 𝕜]) U]
  change (∑ i, (M.updateRow i (U i)).det) = M.det * Matrix.trace V
  simp_rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul, mul_comm _ M.det]
  rw [Matrix.trace, Finset.mul_sum]
  rfl

end Determinant

open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

set_option backward.isDefEq.respectTransparency false in
theorem detOnGL_submersion : detOnGL_submersionType := by
  intro n 𝕜 _ hn
  change 0 < n at hn
  let := matrixGLChartedSpace n 𝕜
  let E := Mat[n, 𝕜]
  let val : GLValue n 𝕜 → E := Units.val
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ val := Units.contMDiff_val
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) ∞ (Matrix.det : E → 𝕜) :=
    (det_contDiff n 𝕜).contMDiff
  have hformula (A : GLValue n 𝕜) (U : E) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) (detOnGL n 𝕜) A U =
        detOnGL n 𝕜 A * Matrix.trace ((↑(A⁻¹) : E) * U) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) ((Matrix.det : E → 𝕜) ∘ val) A U = _
    rw [mfderiv_comp A (hd.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, unitsDerivative]
    exact det_fderiv n 𝕜 A U
  refine ⟨hd.comp hval, fun A => ⟨hformula A, ?_⟩⟩
  intro y
  change 𝕜 at y
  let i : Fin n := ⟨0, hn⟩
  have hdet : detOnGL n 𝕜 A ≠ 0 := (Matrix.isUnits_det_units A).ne_zero
  let W : E := Matrix.single i i ((detOnGL n 𝕜 A)⁻¹ * y)
  refine ⟨(A : E) * W, ?_⟩
  rw [hformula A]
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [show Matrix.trace W = (detOnGL n 𝕜 A)⁻¹ * y from Matrix.trace_single_eq_same _ _,
    ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

private theorem lieEquivOfRange {L R : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing R] [LieAlgebra ℝ R] (D : L →ₗ⁅ℝ⁆ R)
    (hD : Function.Injective D) (S : LieSubalgebra ℝ R) (hS : D.range = S) :
    ∃ e : L ≃ₗ⁅ℝ⁆ S, ∀ v, (e v : R) = D v := by
  subst S
  exact ⟨D.equivRangeOfInjective hD, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem specialLinearGeometry : specialLinearGeometryType := by
  intro n 𝕜 _ hn
  let E := Mat[n, 𝕜]
  let G := GLValue n 𝕜
  let H := SLValue n 𝕜
  let A := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ 𝕜))
  let := matrixGLChartedSpace n 𝕜
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, A)
  let K := 𝓘(ℝ, 𝕜)
  obtain ⟨hGL, _, ⟨hLieG⟩, hfin, hT2, hSecond⟩ := MatrixGL.matrixGLGeometry n 𝕜
  let : LieGroup I ∞ G := hLieG
  let : FiniteDimensional ℝ E := hfin
  let : T2Space G := hT2
  let : SecondCountableTopology G := hSecond
  have hval : ContMDiff I I ∞ (Units.val : G → E) := hGL.2.1
  obtain ⟨hdet, hsub⟩ := detOnGL_submersion n 𝕜 hn
  have hlevel : (H : Set G) = (detOnGL n 𝕜) ⁻¹' {1} := by
    ext x
    exact MatrixModels.mem_SL x
  have hfiber := regularFiber (detOnGL n 𝕜) (1 : 𝕜) hdet
    (fun x => (hsub x.val).2)
  dsimp only at hfiber
  rw [← hlevel] at hfiber
  obtain ⟨c, hslice, hm, hinc, hker⟩ := hfiber
  let : ChartedSpace A H := c
  let : IsManifold J ∞ H := hm
  let : LieGroup J ∞ H := embeddedSubgroup_lieGroup H hslice
  let inc : H → G := H.subtype
  let mat : H → E := subgroupMatrixValValue H
  have hi : ContMDiff J I ∞ inc := hinc.1.1
  have hcomp (x : H) : mfderiv J I mat x = mfderiv J I inc x := by
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv J I ((Units.val : G → E) ∘ inc) x v = _
    rw [mfderiv_comp_apply x (hval.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)), unitsDerivative]
    rfl
  have hmat : SmoothEmbedding J I mat :=
    ⟨⟨hval.comp hinc.1.1, fun x => by rw [hcomp]; exact hinc.1.2 x⟩,
      hGL.1.isEmbedding.comp hinc.2⟩
  refine ⟨c, hslice, hm, inferInstance, hinc, hmat, ?_⟩
  obtain ⟨L, e, he⟩ := embeddedSubgroup_lieAlgebra H hslice
  obtain ⟨g, hg⟩ := hGL.2.2.2.2
  let D : GroupLieAlgebra J H →ₗ⁅ℝ⁆ E := g.toLieHom.comp (L.incl.comp e.toLieHom)
  have hD (v : GroupLieAlgebra J H) : D v = mfderiv J I mat 1 v := by
    change g (e v : GroupLieAlgebra I G) = _
    rw [hg, unitsDerivative, hcomp]
    change (e v : GroupLieAlgebra I G) = mfderiv J I inc 1 v
    rw [he]
    change groupHomDifferential H.subtype v = _
    rw [groupHomDifferential_apply]
    rfl
  have hDrange : D.range = traceZeroValue n 𝕜 := by
    ext U
    change U ∈ Set.range D ↔ Matrix.trace U = 0
    simp only [Set.mem_range, hD]
    change U ∈ Set.range (mfderiv J I mat 1) ↔ Matrix.trace U = 0
    rw [hcomp]
    change U ∈ Set.range (mfderiv J I (Subtype.val : H → G) 1) ↔ _
    refine (Set.ext_iff.mp (hker (1 : H)) U).trans ?_
    change mfderiv I K (detOnGL n 𝕜) (1 : G) U = 0 ↔ _
    rw [(hsub 1).1 U]
    simp [detOnGL, matrixValValue]
  have hDinj : Function.Injective D := by
    intro v w hvw
    apply hmat.1.2 1
    simpa only [hD] using hvw
  obtain ⟨eSL, heSL⟩ := lieEquivOfRange D hDinj _ hDrange
  exact ⟨eSL, fun v => (heSL v).trans (hD v)⟩

end GeoEleven.SpecialLinear
