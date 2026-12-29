import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RotationData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneCompact
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056


theorem haar_geometry : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H], CompactSpace (Orthogonal H) ∧
    IsProbabilityMeasure (orthogonalHaar H) ∧ ∀ g : Orthogonal H,
    (orthogonalHaar H).map (g * ·) = orthogonalHaar H ∧
    (orthogonalHaar H).map (· * g) = orthogonalHaar H := by
  intro H _ _ _
  refine ⟨inferInstance, inferInstance, fun g => ?_⟩
  let K : TopologicalSpace.PositiveCompacts (Orthogonal H) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  change (Measure.haarMeasure K).map _ = _ ∧ (Measure.haarMeasure K).map _ = _
  refine ⟨map_mul_left_eq_self _ g, ?_⟩
  let μ := (Measure.haarMeasure K).map (· * g)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr
      (orthogonalHaar_probability H)
  have h := Measure.haarMeasure_unique μ K
  have hu : μ K = 1 := measure_univ
  rw [hu, one_smul] at h
  exact h

private theorem orbit_geometry (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {S : Type} [MeasurableSpace S]
    (a : Orthogonal H → S → S)
    (ha : Measurable (Function.uncurry a))
    (hm : ∀ g k x, a g (a k x) = a (g*k) x)
    (x : S) (ht : ∀ y, ∃ g, a g x = y) :
    let μ := (orthogonalHaar H).map (fun g => a g x)
    (∀ g, μ.map (a g) = μ) ∧
    (∀ y : S, (orthogonalHaar H).map (fun g => a g y) = μ) ∧
    ∀ ν : Measure S, IsProbabilityMeasure ν → (∀ g, ν.map (a g) = ν) → ν = μ := by
  let ρ := orthogonalHaar H
  have left (g) : Measurable (a g) := ha.comp (measurable_const.prodMk measurable_id)
  have right (y) : Measurable (fun g => a g y) :=
    ha.comp (measurable_id.prodMk measurable_const)
  have hind (y) : ρ.map (fun g => a g y) = ρ.map (fun g => a g x) := by
    obtain ⟨k,rfl⟩ := ht y
    simp_rw [hm]
    exact (Measure.map_map (right x) (measurable_mul_const k)).symm.trans
      (congrArg (Measure.map (fun g => a g x)) ((haar_geometry H).2.2 k).2)
  refine ⟨fun g => ?_, hind, ?_⟩
  · rw [Measure.map_map (left g) (right x)]
    simp only [Function.comp_def, hm]
    exact (Measure.map_map (right x) (measurable_const_mul g)).symm.trans
      (congrArg (Measure.map (fun g => a g x)) ((haar_geometry H).2.2 g).1)
  · intro ν hν hinv
    ext s hs
    have h₁ (g) : ν (Prod.mk g ⁻¹' (Function.uncurry a ⁻¹' s)) = ν s :=
      (Measure.map_apply (left g) hs).symm.trans (congrArg (· s) (hinv g))
    have h₂ (y) : ρ ((fun g => (g,y)) ⁻¹' (Function.uncurry a ⁻¹' s)) =
        ρ.map (fun g => a g x) s :=
      (Measure.map_apply (right y) hs).symm.trans (congrArg (· s) (hind y))
    have h := (Measure.prod_apply (μ := ρ) (ν := ν) (ha hs)).symm.trans
      (Measure.prod_apply_symm (ha hs))
    simp only [h₁, h₂, lintegral_const, measure_univ, mul_one] at h
    exact h


theorem unit_orbit : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
    let S := Metric.sphere (0 : H) 1
    let a := fun (g : Orthogonal H) (x : S) => (⟨g x.val, by simp [S]⟩ : S)
    ∀ x : S, let μ := (orthogonalHaar H).map (fun g => a g x)
    (∀ y : S, ∃ g, a g x = y) ∧ IsProbabilityMeasure μ ∧
    (∀ g, μ.map (a g) = μ) ∧
    (∀ y : S, (orthogonalHaar H).map (fun g => a g y) = μ) ∧
    ∀ ν : Measure S, IsProbabilityMeasure ν → (∀ g, ν.map (a g) = ν) → ν = μ := by
  intro H _ _ _ _ _ S a x
  have hc : Continuous (Function.uncurry a) :=
    (((continuous_orthogonal_operator H).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have ht (y : S) : ∃ g, a g x = y := by
    have he : ‖x.val‖ = ‖y.val‖ := by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        (Metric.mem_sphere.mp x.property).trans (Metric.mem_sphere.mp y.property).symm
    exact ⟨_, Subtype.ext (Submodule.reflection_sub he)⟩
  refine ⟨ht, ?_, orbit_geometry H a hc.measurable (fun _ _ _ => rfl) x ht⟩
  exact (Measure.isProbabilityMeasure_map_iff
    (hc.measurable.comp (measurable_id.prodMk (measurable_const (a := x)))).aemeasurable).mpr inferInstance

theorem sphere_geometry : ∀ {n : ℕ} (x : UnitSphere n),
    (∀ g : O n, (sphereLaw x).map (fun y => rotateSphere y g) = sphereLaw x) ∧
    (∀ y : UnitSphere n, sphereLaw y = sphereLaw x) ∧
    ∀ ν : Measure (UnitSphere n), IsProbabilityMeasure ν →
      (∀ g : O n, ν.map (fun y => rotateSphere y g) = ν) → ν = sphereLaw x := by
  intro n x
  exact (unit_orbit (E n) x).2.2

variable {n m : ℕ}

private theorem plane_ext_subspace {V U : G n m} (h : planeSubspace V = planeSubspace U) :
    V = U := by
  apply Subtype.ext
  rw [plane_projection V, plane_projection U, h]

theorem rotatePlane_subspace (V : G n m) (g : O n) :
    planeSubspace (rotatePlane V g) = (planeSubspace V).map g.toLinearEquiv.toLinearMap :=
  Submodule.range_starProjection _


theorem plane_geometry : ∀ {n m : ℕ} (V : G n m),
    (∀ g : O n, (planeLaw V).map (fun U => rotatePlane U g) = planeLaw V) ∧
    (∀ U : G n m, planeLaw U = planeLaw V) ∧
    ∀ ν : Measure (G n m), IsProbabilityMeasure ν →
      (∀ g : O n, ν.map (fun U => rotatePlane U g) = ν) → ν = planeLaw V := by
  intro n m V
  obtain ⟨a, ha, hc⟩ := plane_action n m
  have he (g : O n) (U : G n m) : a g U = rotatePlane U g :=
    plane_ext_subspace ((ha g U).trans (rotatePlane_subspace U g).symm)
  have h : Continuous (fun p : O n × G n m => rotatePlane p.2 p.1) := by
    simp_rw [← he]
    exact hc Prod.fst Prod.snd ((continuous_orthogonal_operator (E n)).comp continuous_fst)
      continuous_snd
  apply orbit_geometry (E n) (fun g U => rotatePlane U g) h.measurable _ V
  · intro U
    obtain ⟨g,hg⟩ := plane_transitive V U
    exact ⟨g, plane_ext_subspace ((rotatePlane_subspace V g).trans hg)⟩
  · intro g k U
    apply plane_ext_subspace
    simp only [rotatePlane_subspace, ← Submodule.map_comp]
    rfl

theorem complement_law : ∀ {n m : ℕ} (V : G n m) (c : G n m → G n (n-m)),
    (∀ U, (c U).val = perpProj U) →
    (∀ g, c (rotatePlane V g) = rotatePlane (c V) g) ∧
    (planeLaw V).map c = planeLaw (c V) := by
  intro n m V c hc
  have h (U) : planeSubspace (c U) = (planeSubspace U)ᗮ := by
    change (c U).val.range = _
    rw [hc, plane_perp_projection, Submodule.range_starProjection]
  have he (g : O n) : c (rotatePlane V g) = rotatePlane (c V) g := by
    apply plane_ext_subspace
    rw [h, rotatePlane_subspace, rotatePlane_subspace, h]
    exact ((planeSubspace V).map_orthogonal_equiv g).symm
  have cc : Continuous c := by
    apply continuous_induced_rng.mpr
    exact (continuous_const.sub continuous_subtype_val).congr (fun U => (hc U).symm)
  refine ⟨he, ?_⟩
  rw [planeLaw, Measure.map_map cc.measurable (continuous_rotatePlane V).measurable,
    show c ∘ rotatePlane V = rotatePlane (c V) from funext he]
  rfl

theorem extendRotation_apply (W : Submodule ℝ (E n)) (k : Orthogonal ↥Wᗮ) (x : E n) :
    extendRotation W k x = W.starProjection x + (k (Wᗮ.orthogonalProjectionOnto x) : E n) := by
  change W.orthogonalDecomposition.symm ((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ W) k) (W.orthogonalDecomposition x)) = _
  rw [W.orthogonalDecomposition_apply]
  rfl

theorem extendRotation_mul (W : Submodule ℝ (E n)) (k l : Orthogonal ↥Wᗮ) :
    extendRotation W (k*l) = extendRotation W k * extendRotation W l := by
  apply LinearIsometryEquiv.ext
  intro x
  change _ = extendRotation W k (extendRotation W l x)
  simp only [extendRotation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl


theorem stabilizer_geometry : ∀ {n : ℕ} (W : Submodule ℝ (E n)),
    (∀ k : Orthogonal ↥Wᗮ, (∀ x : W, extendRotation W k x = x) ∧
      ∀ y : Wᗮ, extendRotation W k y = (k y : E n)) ∧
    ∀ g : O n, (∀ x : W, g x = x) →
      (∃ k, extendRotation W k = g) ∧
      (stabilizerLaw W).map (g * ·) = stabilizerLaw W ∧
      (stabilizerLaw W).map (· * g) = stabilizerLaw W := by
  intro n W
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · intro x
    have hz : Wᗮ.orthogonalProjectionOnto x = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by simp)
    rw [extendRotation_apply, hz, map_zero, W.starProjection_mem_subspace_eq_self]
    simp
  · intro y
    have hz : W.orthogonalProjectionOnto y = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr y.property
    rw [extendRotation_apply, Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.starProjection_apply, hz]
    simp
  intro g hg
  have hW : W.map g.toLinearEquiv.toLinearMap = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      change g x ∈ W
      rw [show g x = x from hg ⟨x,hx⟩]
      exact hx
    · intro x hx
      exact ⟨x,hx,hg ⟨x,hx⟩⟩
  have hp : Wᗮ.map g.toLinearEquiv.toLinearMap = Wᗮ := by
    rw [W.map_orthogonal_equiv g, hW]
  let k : Orthogonal ↥Wᗮ := (g.submoduleMap Wᗮ).trans (LinearIsometryEquiv.ofEq _ _ hp)
  have he : extendRotation W k = g := by
    apply LinearIsometryEquiv.ext
    intro x
    rw [extendRotation_apply]
    change W.starProjection x + g (Wᗮ.starProjection x) = g x
    conv_rhs => rw [← W.starProjection_add_starProjection_orthogonal x, map_add]
    rw [show g (W.starProjection x) = W.starProjection x from hg (W.orthogonalProjectionOnto x)]
  refine ⟨⟨k,he⟩, ?_⟩
  rw [← he]
  have hm := (continuous_extendRotation W).measurable
  constructor
  · rw [stabilizerLaw, Measure.map_map (measurable_const_mul _) hm]
    have h := congrArg (Measure.map (extendRotation W)) ((haar_geometry ↥Wᗮ).2.2 k).1
    rw [Measure.map_map hm (measurable_const_mul k)] at h
    simpa only [Function.comp_def, extendRotation_mul] using h
  · rw [stabilizerLaw, Measure.map_map (measurable_mul_const _) hm]
    have h := congrArg (Measure.map (extendRotation W)) ((haar_geometry ↥Wᗮ).2.2 k).2
    rw [Measure.map_map hm (measurable_mul_const k)] at h
    simpa only [Function.comp_def, extendRotation_mul] using h

end A056
