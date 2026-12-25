import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_03_Volume

/-! Euclidean parallelotope volume and the Gram determinant. -/

open MeasureTheory

namespace JointGeometry.GEO03

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear map carrying the standard orthonormal frame to the given edges. -/
noncomputable def edgeMap {k : ℕ} (v : Fin k → V) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V :=
  Specs.GEO03.edgeMap v

/-- The unsigned k-dimensional volume of the parallelotope with edges `v`. -/
noncomputable def parallelotopeVolume [FiniteDimensional ℝ V] {k : ℕ} (v : Fin k → V) : ℝ :=
  Specs.GEO03.parallelotopeVolume v

/-- The signed volume in the given oriented k-dimensional Euclidean space. -/
noncomputable def signedParallelotopeVolume {k : ℕ} [Fact (Module.finrank ℝ V = k)]
    (o : Orientation ℝ V (Fin k)) (v : Fin k → V) : ℝ :=
  Specs.GEO03.signedParallelotopeVolume o v

@[simp]
theorem edgeMap_apply_basis {k : ℕ} (v : Fin k → V) (i : Fin k) :
    edgeMap v (EuclideanSpace.basisFun (Fin k) ℝ i) = v i :=
  Module.Basis.constr_basis _ _ _ _

variable [FiniteDimensional ℝ V]

theorem parallelotope_volume_eq_span_volume {k : ℕ} (v : Fin k → V)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k) :
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let W := Submodule.span ℝ (Set.range v)
    let w : Fin k → W := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    parallelotopeVolume v = (volume (parallelepiped w)).toReal := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let W := Submodule.span ℝ (Set.range v)
  let w : Fin k → W := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  change (μHE[k] (parallelepiped v)).toReal = (volume (parallelepiped w)).toReal
  have himage : W.subtype '' parallelepiped w = parallelepiped v := image_parallelepiped _ _
  have hsub : μHE[k] (W.subtype '' parallelepiped w) = μHE[k] (parallelepiped w) :=
    W.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image _
  have hmeasure : (μHE[k] : Measure W) = volume :=
    hrank ▸ InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [← himage, hsub, hmeasure]

theorem parallelotope_volume_eq_norm_det {k : ℕ} (v : Fin k → V) :
    parallelotopeVolume v = (edgeMap v).normDet := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have himage : edgeMap v '' parallelepiped b = parallelepiped v := by
    rw [image_parallelepiped]
    congr 1
    funext i
    exact edgeMap_apply_basis v i
  change (μHE[k] (parallelepiped v)).toReal = (edgeMap v).normDet
  have hscale := (edgeMap v).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (parallelepiped b)
  rw [finrank_euclideanSpace_fin, himage, b.volume_parallelepiped, mul_one] at hscale
  rw [hscale, ENNReal.toReal_ofReal (edgeMap v).normDet_nonneg]

theorem parallelotope_volume_sq {k : ℕ} (v : Fin k → V) :
    parallelotopeVolume v ^ 2 = (Matrix.gram ℝ v).det := by
  rw [parallelotope_volume_eq_norm_det]
  simpa only [edgeMap_apply_basis, RCLike.ofReal_real_eq_id, id_eq] using
    (edgeMap v).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin k) ℝ)

theorem det_gram_pos_iff {k : ℕ} (v : Fin k → V) :
    0 < (Matrix.gram ℝ v).det ↔ LinearIndependent ℝ v := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact (sq_nonneg (parallelotopeVolume v) |>.trans_eq (parallelotope_volume_sq v)).lt_iff_ne'

theorem parallelotope_volume_zero_iff {k : ℕ} (v : Fin k → V) :
    parallelotopeVolume v = 0 ↔ ¬ LinearIndependent ℝ v := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, not_ne_iff,
    ← parallelotope_volume_sq, pow_eq_zero_iff (by decide : 2 ≠ 0)]

theorem parallelotope_volume_eq_zero_of_finrank_lt {k : ℕ} (v : Fin k → V)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) < k) :
    parallelotopeVolume v = 0 := by
  apply (parallelotope_volume_zero_iff v).2
  intro hv
  exact hrank.ne (by simpa using finrank_span_eq_card hv)

theorem parallelotope_volume_empty (v : Fin 0 → V) : parallelotopeVolume v = 1 := by
  have hsq := parallelotope_volume_sq v
  rw [Matrix.det_isEmpty] at hsq
  have hnonneg : 0 ≤ parallelotopeVolume v := by
    rw [parallelotope_volume_eq_norm_det]
    exact (edgeMap v).normDet_nonneg
  exact (sq_eq_sq₀ hnonneg zero_le_one).1 (by simpa using hsq)

omit [FiniteDimensional ℝ V] in
theorem signed_parallelotope_volume_eq_det {k : ℕ} [Fact (Module.finrank ℝ V = k)]
    (o : Orientation ℝ V (Fin k)) (v : Fin k → V)
    (b : OrthonormalBasis (Fin k) ℝ V) (hb : b.toBasis.orientation = o) :
    signedParallelotopeVolume o v = (b.toBasis.toMatrix v).det := by
  change o.volumeForm v = (b.toBasis.toMatrix v).det
  rw [o.volumeForm_robust b hb, Module.Basis.det_apply]

theorem abs_signed_parallelotope_volume {k : ℕ} [hk : Fact (Module.finrank ℝ V = k)]
    (o : Orientation ℝ V (Fin k)) (v : Fin k → V) :
    |signedParallelotopeVolume o v| = parallelotopeVolume v := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  change |o.volumeForm v| = (μHE[k] (parallelepiped v)).toReal
  have hmeasure : (μHE[k] : Measure V) = volume :=
    hk.out ▸ InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hmeasure, ← o.measure_eq_volume, AlternatingMap.measure_parallelepiped,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end JointGeometry.GEO03
