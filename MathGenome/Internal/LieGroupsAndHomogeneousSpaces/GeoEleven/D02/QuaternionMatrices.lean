import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.QuaternionMatrices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ClassicalGroups

open scoped Quaternion ContDiff Manifold Matrix Matrix.Norms.Operator
open Set Filter Function

namespace GeoEleven.QuaternionMatrices

open Specs.GeoEleven.QuaternionMatrices Specs.GeoEleven.MatrixModels
open Specs.GeoEleven.IsometryMatrices Specs.GeoEleven.ClassicalGroups

noncomputable section

abbrev quaternionMatrix : quaternionMatrixType := quaternionMatrixValue

theorem quaternionMatrix_entries : quaternionMatrix_entriesType := fun _ => rfl

theorem quaternionMatrix_det : quaternionMatrix_detType := by
  intro q
  change (quaternionEntries q).det = ((Quaternion.normSq (R := ℝ) q : ℝ) : ℂ)
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  apply Complex.ext <;>
    simp [quaternionEntries, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow] <;> ring

private theorem normSq_of_unit (q : UnitQuaternion) :
    Quaternion.normSq (q : ℍ) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere q, mul_one]

private theorem quaternionMatrix_star (q : ℍ) :
    quaternionMatrix (star q) = (quaternionMatrix q)ᴴ := by
  change quaternionEntries (star q) = (quaternionEntries q)ᴴ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionEntries, Matrix.conjTranspose_apply, Complex.ext_iff]

private def matrixUnits : UnitQuaternion →* GLValue 2 ℂ :=
  (Units.map quaternionMatrix.toMonoidHom).comp (unitSphereToUnits ℍ)

private theorem matrixUnits_mem (q : UnitQuaternion) : matrixUnits q ∈ SU₂ := by
  apply (GeoEleven.MatrixModels.mem_SU (matrixUnits q)).2
  change (quaternionMatrix (q : ℍ))ᴴ * quaternionMatrix (q : ℍ) = 1 ∧
    (quaternionMatrix (q : ℍ)).det = 1
  have hstar : star (q : ℍ) * (q : ℍ) = 1 := by
    rw [Quaternion.star_mul_self, normSq_of_unit, Quaternion.coe_one]
  constructor
  · rw [← quaternionMatrix_star, ← map_mul, hstar, map_one]
  · rw [quaternionMatrix_det q, normSq_of_unit, Complex.ofReal_one]

private def toSU2 : UnitQuaternion →* SU₂ :=
  matrixUnits.codRestrict SU₂ matrixUnits_mem

private theorem recovery_left (q : ℍ) :
    matrixQuaternionValue (quaternionMatrix q) = q := by
  cases q
  rfl

private theorem recovery_right (U : SU₂) :
    quaternionMatrix (matrixQuaternionValue (subgroupMatrixValValue SU₂ U)) =
      subgroupMatrixValValue SU₂ U := by
  let A : Mat₂ := subgroupMatrixValValue SU₂ U
  have hU : Aᴴ * A = 1 ∧ A.det = 1 :=
    (GeoEleven.MatrixModels.mem_SU U.val).1 U.property
  have hadj : A.adjugate = Aᴴ := by
    have hu : IsUnit A := U.val.isUnit
    apply hu.mul_right_cancel
    rw [Matrix.adjugate_mul, hU.2, one_smul, hU.1]
  have h₀ : A 1 0 = -star (A 0 1) := by
    have h := congrArg (fun M : Mat₂ => M 0 1) hadj
    simp [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] at h
    simpa using (congrArg star h).symm
  have h₁ : A 1 1 = star (A 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using
      congrArg (fun M : Mat₂ => M 0 0) hadj
  change quaternionEntries (matrixQuaternionValue A) = A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionEntries, matrixQuaternionValue, h₀, h₁, Complex.ext_iff]

private theorem recovered_mem (U : SU₂) :
    matrixQuaternionValue (subgroupMatrixValValue SU₂ U) ∈ Metric.sphere (0 : ℍ) 1 := by
  let q := matrixQuaternionValue (subgroupMatrixValValue SU₂ U)
  have hd := quaternionMatrix_det q
  rw [recovery_right U] at hd
  have hU := ((GeoEleven.MatrixModels.mem_SU U.val).1 U.property).2
  change (subgroupMatrixValValue SU₂ U).det = 1 at hU
  rw [hU] at hd
  have hn : Quaternion.normSq q = 1 := by
    simpa using (congrArg Complex.re hd).symm
  rw [Quaternion.normSq_eq_norm_mul_self] at hn
  have hnorm : ‖q‖ = 1 :=
    (mul_self_inj_of_nonneg (norm_nonneg q) zero_le_one).mp (by simpa using hn)
  simpa using hnorm

private def su2Equiv : UnitQuaternion ≃* SU₂ :=
  { toSU2 with
    invFun := fun U => ⟨matrixQuaternionValue (subgroupMatrixValValue SU₂ U), recovered_mem U⟩
    left_inv := fun q => Subtype.ext (recovery_left (q : ℍ))
    right_inv := fun U => Subtype.ext (Units.ext (recovery_right U)) }

private def recoveryLinear : Mat₂ →ₗ[ℝ] ℍ where
  toFun := matrixQuaternionValue
  map_add' A B := rfl
  map_smul' r A := by
    ext <;> simp [matrixQuaternionValue, Matrix.smul_apply]

private theorem inverse_coe (q : UnitQuaternion) : (↑q⁻¹ : ℍ) = star (q : ℍ) := by
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, normSq_of_unit, inv_one, one_smul]

theorem unitQuaternionLieGroup : unitQuaternionLieGroupType := by
  change LieGroup (𝓡 3) ∞ UnitQuaternion
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ (Subtype.val : UnitQuaternion → ℍ) :=
    contMDiff_coe_sphere
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply ContMDiff.codRestrict_sphere
    change ContMDiff _ 𝓘(ℝ, ℍ) ∞ fun p : UnitQuaternion × UnitQuaternion =>
      (p.1 : ℍ) * (p.2 : ℍ)
    have hm : ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ∞
        (fun p : ℍ × ℍ => p.1 * p.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    exact hm.comp (hcoe.prodMap hcoe)
  · apply ContMDiff.codRestrict_sphere
    change ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞
      (fun q : UnitQuaternion => ((q⁻¹ : UnitQuaternion) : ℍ))
    simp only [inverse_coe]
    let conj : ℍ →ₗ[ℝ] ℍ :=
      { toFun := star
        map_add' := star_add
        map_smul' := Quaternion.star_smul }
    exact (conj.toContinuousLinearMap.contDiff.contMDiff).comp hcoe

/-- In the coordinates of the immersion normal form, projection gives a
smooth local left inverse of an embedded inclusion. -/
private theorem contMDiff_of_embedded_comp
    {E F M N P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [SecondCountableTopology N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    {i : M → N} (hi : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) i) {g : P → M}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (i ∘ g)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ g := by
  have hc : Continuous g := hi.2.continuous_iff.mpr hg.continuous
  intro x
  obtain ⟨_, a, b, ha, _, hb, _, _, hform⟩ :=
    GeoEleven.immersionNormalForm (x := g x) hi.1.1 (hi.1.2 (g x))
  let d := Module.finrank ℝ E
  let l : RankCoordinates d (Module.finrank ℝ F - d) →
      RankCoordinates d (Module.finrank ℝ E - d) := fun z => (z.1, 0)
  have hl : ContDiff ℝ ∞ l := contDiff_fst.prodMk contDiff_const
  have heq (y : M) (hy : y ∈ a.source) : l (b (i y)) = a y := by
    rw [hform y hy]
    have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))) := by
      unfold d
      rw [Nat.sub_self]
      infer_instance
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have hbase := (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hb)).comp x
    hg.contMDiffAt
  have hlocal := hl.contMDiff.contMDiffAt.comp x hbase
  have hat : l (b (i (g x))) ∈ a.target := heq (g x) ha ▸ a.map_source ha
  have h := (a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds hat)).comp x hlocal
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds ha)] with y hy
  change g y = a.symm (l (b (i (g y))))
  rw [heq (g y) hy]
  exact (a.left_inv hy).symm

set_option backward.isDefEq.respectTransparency false in
theorem unitQuaternionSU2 : unitQuaternionSU2Type := by
  obtain ⟨_, d, _, _, hSU, _, _⟩ := GeoEleven.unitaryMatrixGroups 2 (by decide)
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel Mat₂) - 1))
  let : ChartedSpace B SU₂ := d
  let : T2Space SU₂ := hSU.1
  let : SecondCountableTopology SU₂ := hSU.2.1
  let : IsManifold 𝓘(ℝ, B) ∞ SU₂ := hSU.2.2.1
  have hincl := hSU.2.2.2.1
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ (Subtype.val : UnitQuaternion → ℍ) :=
    contMDiff_coe_sphere
  refine ⟨d, hSU, su2Equiv, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · apply contMDiff_of_embedded_comp hincl
    exact (quaternionMatrix.toLinearMap.toContinuousLinearMap.contDiff.contMDiff).comp hcoe
  · apply ContMDiff.codRestrict_sphere
    change ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, ℍ) ∞
      (recoveryLinear.toContinuousLinearMap ∘ subgroupMatrixValValue SU₂)
    exact (recoveryLinear.toContinuousLinearMap.contDiff.contMDiff).comp hincl.1.1

end

end GeoEleven.QuaternionMatrices
