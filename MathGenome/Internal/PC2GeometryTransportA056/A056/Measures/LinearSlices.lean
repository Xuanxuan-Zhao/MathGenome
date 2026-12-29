import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LinearSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GramVolumes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrthogonalVolumeSplit

open MeasureTheory Module
open scoped ENNReal InnerProductSpace
namespace A056.LinearSlices

private theorem transport {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace W] [BorelSpace W] (e : U ≃ₗ[ℝ] W) (f : W → ℝ≥0∞)
    (hf : AEMeasurable (fun u => f (e u)) volume) :
    AEMeasurable f volume ∧
    (∫⁻ y, f y) = ENNReal.ofReal e.toLinearMap.normDet * ∫⁻ u, f (e u) := by
  let g : W ≃ᵐ U := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : (volume : Measure W).map g =
      ENNReal.ofReal e.toLinearMap.normDet • (volume : Measure U) := by
    ext s hs
    rw [Measure.map_apply g.measurable hs, Measure.smul_apply, smul_eq_mul]
    have he : g ⁻¹' s = e.toLinearMap '' s := by
      change e.symm ⁻¹' s = e '' s
      exact e.toEquiv.image_eq_preimage_symm s |>.symm
    rw [he]
    have h := e.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
    rw [e.finrank_eq, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
    exact h
  have ha : AEMeasurable (fun u => f (e u)) ((volume : Measure W).map g) := by
    rw [hm]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  have he : (fun y => f (e (g y))) = f := funext fun y => congrArg f (e.apply_symm_apply y)
  constructor
  · have h := g.measurableEmbedding.aemeasurable_map_iff.mp ha
    exact he ▸ (show AEMeasurable (fun y => f (e (g y))) volume from h)
  · have h := lintegral_map_equiv (μ := volume) (fun u => f (e u)) g
    rw [hm, lintegral_smul_measure, smul_eq_mul, he] at h
    exact h.symm

private theorem translate {n d : ℕ} (K : Submodule ℝ (E n)) (hd : finrank ℝ K = d)
    (x : E n) (s : Set K) :
    H d ((fun v : K => x + (v : E n)) '' s) = volume s := by
  subst d
  let b := (stdOrthonormalBasis ℝ K).repr.symm
  have hi : Isometry (fun z => x + (b z : E n)) :=
    (isometry_add_left x).comp (isometry_subtype_coe.comp b.isometry)
  have h := hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg (α := ℝ) (finrank ℝ K)))
    (b ⁻¹' s)
  have he : (fun z => x + (b z : E n)) '' (b ⁻¹' s) =
      (fun v : K => x + (v : E n)) '' s := by
    rw [← Set.image_image (f := b) (g := fun v : K => x + (v : E n)),
      Set.image_preimage_eq _ b.surjective]
  rw [he] at h
  rw [H, Measure.smul_apply, h, ← Measure.smul_apply]
  change H _ (b ⁻¹' s) = _
  rw [H_eq_euclideanVolume]
  exact b.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply volume s |>.symm.trans
    (congrArg (fun μ : Measure K => μ s) b.measurePreserving.map_eq)

variable {m n : ℕ}

private theorem jacobian (A : E n →L[ℝ] E m)
    (e : A.toLinearMap.kerᗮ ≃ₗ[ℝ] E m) (he : ∀ u, e u = A u) :
    e.toLinearMap.normDet = rowJacobian A := by
  have ha (y : E m) : (e.toLinearMap.adjoint y : E n) = A.toLinearMap.adjoint y := by
    have hy : A.toLinearMap.adjoint y ∈ A.toLinearMap.kerᗮ := by
      rw [LinearMap.orthogonal_ker]
      exact ⟨y, rfl⟩
    suffices e.toLinearMap.adjoint y = ⟨_, hy⟩ from congrArg Subtype.val this
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change ⟪e x, y⟫_ℝ = ⟪(x : E n), A.toLinearMap.adjoint y⟫_ℝ
    rw [he, LinearMap.adjoint_inner_right]
    rfl
  rw [← Real.sqrt_sq e.toLinearMap.normDet_nonneg, rowJacobian]
  apply congrArg Real.sqrt
  refine Eq.trans e.toLinearMap.normDet_sq ?_
  rw [← LinearMap.det_conj (e.toLinearMap.adjoint ∘ₗ e.toLinearMap) e]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro y
  change e (e.toLinearMap.adjoint (e (e.symm y))) = A (A.toLinearMap.adjoint y)
  rw [e.apply_symm_apply, he, ha]

private theorem fiber (A : E n →L[ℝ] E m) (s : Set (E n))
    (hd : finrank ℝ A.toLinearMap.ker = n - m) (x : E n) :
    H ((n - m : ℕ) : ℝ) (s ∩ A ⁻¹' {A x}) =
      volume {v : A.toLinearMap.ker | x + (v : E n) ∈ s} := by
  rw [← translate _ hd x]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    change A z = A x at hz'
    have hk : z - x ∈ A.toLinearMap.ker := by
      change A (z - x) = 0
      rw [map_sub, hz', sub_self]
    exact ⟨⟨z - x, hk⟩, show x + (z - x) ∈ s by simpa using hz, add_sub_cancel _ _⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hv, ?_⟩
    change A (x + (v : E n)) = A x
    rw [map_add, show A v = 0 from v.property, add_zero]

theorem formula : LinearSlicesSpec.formula := by
  intro m n _ A s hs f
  rw [lebesgueVolume_apply]
  by_cases hr : A.toLinearMap.range = ⊤
  · let K := A.toLinearMap.ker
    have hdim : finrank ℝ K = n - m := by
      have h := A.toLinearMap.finrank_range_add_finrank_ker
      rw [hr, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
      unfold K
      omega
    have hu : finrank ℝ Kᗮ = finrank ℝ (E m) := by
      unfold K
      rw [LinearMap.orthogonal_ker, LinearMap.finrank_range_adjoint, hr, finrank_top]
    let B := A.toLinearMap.domRestrict Kᗮ
    have hinj : Function.Injective B := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      exact (Subtype.ext
        (Submodule.disjoint_def.mp K.orthogonal_disjoint x hx x.property))
    let e := LinearEquiv.ofBijective B
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hu).mp hinj⟩
    have he (u : Kᗮ) : e u = A u := rfl
    obtain ⟨_, hg, hi⟩ := OrthogonalVolumeSplit.completed_sections Kᗮ K
      K.orthogonal_orthogonal.symm 0 s hs
    simp only [zero_add] at hg hi
    have hf : (fun u => f (e u)) =
        fun u : Kᗮ => volume {v : K | (u : E n) + (v : E n) ∈ s} := by
      funext u
      exact fiber A s hdim u
    have ht := transport e f (by rw [hf]; exact hg)
    rw [jacobian A e he, hf, ← hi] at ht
    exact ht
  · have hz := (GramVolumes.rankLoss A).2.mpr (Submodule.finrank_lt hr)
    have hn := Measure.addHaar_submodule volume A.toLinearMap.range hr
    have hf : f =ᵐ[euclideanVolume m] (fun _ => 0) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
      have hem : s ∩ A ⁻¹' {y} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        exact hy ⟨x, hx.2⟩
      simp [f, hem]
    refine ⟨aemeasurable_const.congr hf.symm, ?_⟩
    rw [lintegral_congr_ae hf, hz, ENNReal.ofReal_zero, zero_mul, lintegral_zero]

end A056.LinearSlices
