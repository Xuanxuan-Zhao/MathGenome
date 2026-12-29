import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.UniformSphere
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SphericalCaps

open MeasureTheory Metric
open scoped InnerProductSpace ENNReal
namespace A056

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem unitSphereMass {m : ℕ} (hd : Module.finrank ℝ F = m + 1) :
    (H m : Measure (sphere (0 : F) 1)) Set.univ =
      (H m).restrict (sphere (0 : E (m+1)) 1) Set.univ := by
  let e : F ≃ₗᵢ[ℝ] E (m+1) :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hd)).repr
  let f := fun x : sphere (0 : F) 1 => e x.val
  have hi : Isometry f := fun x y => e.isometry x.val y.val
  have him : f '' Set.univ = sphere (0 : E (m+1)) 1 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      simp [f]
    · intro hy
      refine ⟨⟨e.symm y, ?_⟩, Set.mem_univ _, e.apply_symm_apply _⟩
      simpa using hy
  rw [Measure.restrict_apply_univ, ← him, H, H, Measure.smul_apply, Measure.smul_apply,
    hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]

theorem uniformUnitOrbit {m : ℕ} (hd : Module.finrank ℝ F = m + 1) :
    let S := sphere (0 : F) 1
    let σ : Measure S := H m
    ∀ x : S, (orthogonalHaar F).map
      (fun g => (⟨g x.val, by simp [S]⟩ : S)) = (σ Set.univ)⁻¹ • σ := by
  intro S σ x
  symm
  apply (unit_orbit F x).2.2.2.2
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · rw [show σ Set.univ = _ from unitSphereMass hd, Ne, Measure.measure_univ_eq_zero]
      exact (sphereSurface m).2.1
    · rw [show σ Set.univ = _ from unitSphereMass hd]
      exact (sphereSurface m).1.measure_univ_lt_top.ne
  · intro g
    let a := fun y : S => (⟨g y.val, by simp [S]⟩ : S)
    have hi : Isometry a := fun y z => g.isometry y.val z.val
    have hs : Function.Surjective a := fun y =>
      ⟨⟨g.symm y.val, by simp [S]⟩, Subtype.ext (g.apply_symm_apply _)⟩
    change ((σ Set.univ)⁻¹ • σ).map a = _
    have ha := hi.continuous.measurable
    rw [Measure.map_smul _ ha.aemeasurable]
    congr 1
    unfold σ H
    rw [Measure.map_smul _ ha.aemeasurable, hi.map_hausdorffMeasure (Or.inr hs),
      hs.range_eq, Measure.restrict_univ]

theorem uniformSphere (m : ℕ) (x : UnitSphere (m+1)) :
    let σ : Measure (UnitSphere (m+1)) := H m
    sphereLaw x = (σ Set.univ)⁻¹ • σ :=
  uniformUnitOrbit (m := m) (F := E (m+1)) finrank_euclideanSpace_fin x

theorem uniformComplementSphere {n m : ℕ} (W : Submodule ℝ (E n))
    (hd : Module.finrank ℝ ↥Wᗮ = m + 1) :
    let S := sphere (0 : ↥Wᗮ) 1
    let σ : Measure S := H m
    ∀ x : S, (orthogonalHaar ↥Wᗮ).map
      (fun g => (⟨g x.val, by simp [S]⟩ : S)) = (σ Set.univ)⁻¹ • σ :=
  uniformUnitOrbit hd

end A056
