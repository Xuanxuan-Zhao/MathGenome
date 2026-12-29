import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
open MeasureTheory Module
open scoped InnerProductSpace
namespace A056.Geometry
variable {n k : ℕ}
local instance soCountable (d : ℕ) : SecondCountableTopology (SO d) :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : O d => g ∈ SO d)).secondCountableTopology

theorem rotation_laws (n : ℕ) : CompactSpace (SO n) ∧
    IsProbabilityMeasure (rotationHaar n) ∧ ∀ g : SO n,
    (rotationHaar n).map (g * ·) = rotationHaar n ∧
    (rotationHaar n).map (· * g) = rotationHaar n := by
  refine ⟨inferInstance, inferInstance, fun g => ?_⟩
  have h : (rotationHaar n).IsHaarMeasure := by unfold rotationHaar; infer_instance
  refine ⟨map_mul_left_eq_self _ g, ?_⟩
  let K : TopologicalSpace.PositiveCompacts (SO n) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let μ := (rotationHaar n).map (· * g)
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
  have hu : μ K = 1 := measure_univ
  have he := Measure.haarMeasure_unique μ K
  rw [hu, one_smul] at he
  exact he

private def D (g : O n) := LinearMap.det g.toLinearMap

private lemma D_mul (a b : O n) : D (a * b) = D a * D b :=
  LinearMap.det_comp a.toLinearMap b.toLinearMap

private lemma D_sq (g : O n) : D g * D g = 1 := by
  obtain ⟨l, hl, rfl⟩ := g.reflections_generate_dim
  clear hl
  induction l with
  | nil => exact (congrArg₂ (· * ·) (show D (1 : O n) = 1 from LinearMap.det.map_one)
      (show D (1 : O n) = 1 from LinearMap.det.map_one)).trans (one_mul _)
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, D_mul, mul_mul_mul_comm, ih, mul_one, ← D_mul,
      Submodule.reflection_mul_reflection]
    exact LinearMap.det.map_one

theorem rotation_trivial (hn : n ≤ 1) (g : SO n) : g = 1 := by
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  interval_cases n
  · exact Subsingleton.elim _ _
  · have hd : finrank ℝ (E 1) = 1 := by simp [E]
    obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd g.val.toLinearMap
    have hg : LinearMap.det g.val.toLinearMap = 1 := g.property
    rw [hc, LinearMap.det_smul, hd, pow_one, LinearMap.det_id, mul_one] at hg
    change g.val.toLinearMap x = x
    rw [hc, hg, one_smul]
    rfl

private lemma D_ref {v : E n} (hv : v ≠ 0) : D (ℝ ∙ v)ᗮ.reflection = -1 := by
  rw [D, Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
    pow_one]

private lemma plane_ext {U V : G n k} (h : planeSubspace U = planeSubspace V) : U = V := by
  apply Subtype.ext
  rw [plane_projection U, plane_projection V, h]

private lemma plane_mul (g h : O n) (V : G n k) :
    rotatePlane (rotatePlane V h) g = rotatePlane V (g*h) := by
  apply plane_ext
  simp only [rotatePlane_subspace, ← Submodule.map_comp]
  rfl

private lemma plane_trans (V W : G n k) : ∃ g : SO n, rotatePlane V g.val = W := by
  obtain ⟨a,ha⟩ := plane_transitive V W
  have he : rotatePlane V a = W := plane_ext ((rotatePlane_subspace V a).trans ha)
  rcases mul_self_eq_one_iff.mp (D_sq a) with h | h
  · exact ⟨⟨a,h⟩,he⟩
  have hv : ∃ v : E n, v ≠ 0 ∧ (planeSubspace V ≠ ⊥ → v ∈ planeSubspace V) := by
    by_cases hb : planeSubspace V = ⊥
    · have hn : n ≠ 0 := by
        intro hn
        have ho : D a = 1 := LinearMap.det_eq_one_of_finrank_eq_zero (by simp [E, hn]) _
        exact (by norm_num : (1 : ℝ) ≠ -1) (ho.symm.trans h)
      let := NeZero.mk hn
      exact ⟨EuclideanSpace.single 0 1, by simp, fun H => (H hb).elim⟩
    obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨v,h0,fun _ => hv⟩
  obtain ⟨v,h0,hv⟩ := hv
  let r := (ℝ ∙ v)ᗮ.reflection
  have hr : rotatePlane V r = V := by
    apply plane_ext
    rw [rotatePlane_subspace]
    apply Submodule.eq_of_le_of_finrank_eq _ (r.toLinearEquiv.finrank_map_eq _)
    by_cases hb : planeSubspace V = ⊥
    · simp [hb]
    rintro _ ⟨x,hx,rfl⟩
    change r x ∈ planeSubspace V
    rw [show r x = - (ℝ ∙ v).reflection x from Submodule.reflection_orthogonal_apply _ _,
      Submodule.reflection_apply, two_smul]
    have hs : ℝ ∙ v ≤ planeSubspace V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv hb))
    exact (planeSubspace V).neg_mem ((planeSubspace V).sub_mem
      ((planeSubspace V).add_mem (hs (Submodule.starProjection_apply_mem _ x)) (hs
        (Submodule.starProjection_apply_mem _ _))) hx)
  refine ⟨⟨a*r, show D (a*r) = 1 by rw [D_mul,h, D_ref h0, neg_one_mul, neg_neg]⟩, ?_⟩
  exact (plane_mul a r V).symm.trans (by rw [hr,he])

private lemma sphere_trans (hn : 2 ≤ n) (x y : UnitSphere n) :
    ∃ g : SO n, rotateSphere x g.val = y := by
  obtain ⟨a,ha⟩ := (unit_orbit (E n) x).1 y
  change rotateSphere x a = y at ha
  rcases mul_self_eq_one_iff.mp (D_sq a) with h | h
  · exact ⟨⟨a,h⟩,ha⟩
  have hnz : x.val ≠ 0 := by
    have hx : ‖x.val‖ = 1 := by simp
    exact fun hz => by simp [hz] at hx
  have hb : (ℝ ∙ x.val)ᗮ ≠ ⊥ := by
    intro he
    have H := (ℝ ∙ x.val).finrank_add_finrank_orthogonal
    rw [he, finrank_span_singleton hnz] at H
    simp [E] at H
    omega
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  let r := (ℝ ∙ v)ᗮ.reflection
  have hr : r x.val = x.val := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv))
  refine ⟨⟨a*r, show D (a*r) = 1 by rw [D_mul,h, D_ref h0, neg_one_mul, neg_neg]⟩, ?_⟩
  apply Subtype.ext
  change a (r x.val) = y.val
  rw [hr]
  exact congrArg Subtype.val ha

private theorem orbit_map {X : Type} [MeasurableSpace X] (a : SO n → X → X)
    (hm : Measurable (Function.uncurry a))
    (hc : ∀ g h x, a g (a h x) = a (g*h) x)
    (x : X) (ht : ∀ y, ∃ g, a g x = y)
    (μ : Measure X) [IsProbabilityMeasure μ] (hi : ∀ g, μ.map (a g) = μ) :
    (rotationHaar n).map (fun g => a g x) = μ := by
  let ρ := rotationHaar n
  have hor (y) : Measurable (fun g => a g y) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hind (y) : ρ.map (fun g => a g y) = ρ.map (fun g => a g x) := by
    obtain ⟨h,rfl⟩ := ht y
    simp_rw [hc]
    exact (Measure.map_map (hor x) (measurable_mul_const h)).symm.trans
      (congrArg (Measure.map (fun g => a g x)) ((rotation_laws n).2.2 h).2)
  ext s hs
  let T := Function.uncurry a ⁻¹' s
  have hT : MeasurableSet T := hm hs
  have hy (y) : ρ ((fun g => (g,y)) ⁻¹' T) = ρ.map (fun g => a g x) s :=
    (Measure.map_apply (hor y) hs).symm.trans (congrArg (· s) (hind y))
  have hg (g) : μ (Prod.mk g ⁻¹' T) = μ s := by
    have hmg : Measurable (a g) := hm.comp (measurable_const.prodMk measurable_id)
    exact (Measure.map_apply hmg hs).symm.trans (congrArg (· s) (hi g))
  have H := (Measure.prod_apply_symm (μ := ρ) (ν := μ) hT).symm.trans
    (Measure.prod_apply hT)
  simp only [hy, hg, lintegral_const, measure_univ, mul_one] at H
  exact H

theorem rotation_planes (V W : G n k) :
    (∃ g : SO n, rotatePlane V g.val = W) ∧
    (rotationHaar n).map (fun g => rotatePlane V g.val) = ν W := by
  refine ⟨plane_trans V W, orbit_map (fun (g : SO n) U => rotatePlane U g.val)
    ?_ (fun g h U => plane_mul g.val h.val U) V (plane_trans V) (ν W)
      (fun g => ν_invariant W g.val)⟩
  obtain ⟨a,ha,hc⟩ := plane_action n k
  have H := hc (fun p : SO n × G n k => p.1.val) Prod.snd
    ((continuous_orthogonal_operator (E n)).comp
      (continuous_subtype_val.comp continuous_fst)) continuous_snd
  exact (H.congr (fun p => plane_ext ((ha _ _).trans
    (rotatePlane_subspace p.2 p.1.val).symm))).measurable

theorem rotation_sphere [NeZero n] (hn : 2 ≤ n) (x : UnitSphere n) :
    (∀ y : UnitSphere n, ∃ g : SO n, rotateSphere x g.val = y) ∧
    (rotationHaar n).map (fun g => rotateSphere x g.val) = σ₀ n := by
  refine ⟨sphere_trans hn x, orbit_map (fun (g : SO n) y => rotateSphere y g.val)
    ?_ (fun _ _ _ => rfl) x (sphere_trans hn x) (σ₀ n) (fun g => σ₀_invariant g.val)⟩
  apply Continuous.measurable
  exact (((continuous_orthogonal_operator (E n)).comp
    (continuous_subtype_val.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem integral_planes (V W : G n k) (f : G n k → ℝ)
    (hf : AEStronglyMeasurable f (ν W)) :
    (∫ U, f U ∂ν W) = ∫ g, f (rotatePlane V g.val) ∂rotationHaar n := by
  rw [← (rotation_planes V W).2] at hf ⊢
  exact integral_map ((continuous_rotatePlane V).comp continuous_subtype_val).aemeasurable hf

theorem integral_normals (V : G n k) (g : O n) (f : Set (E n) → ℝ) :
    (∫ x, f (affinePlane (rotatePlane V g) x) ∂translationVolume (rotatePlane V g)) =
      ∫ x, f (g '' affinePlane V x) ∂translationVolume V := by
  let U := rotatePlane V g
  have he : (planeSubspace V)ᗮ.map g.toLinearEquiv.toLinearMap = (planeSubspace U)ᗮ := by
    rw [show U = rotatePlane V g from rfl, rotatePlane_subspace]
    exact (planeSubspace V).map_orthogonal_equiv g
  let e : ↥(planeSubspace V)ᗮ ≃ₗᵢ[ℝ] ↥(planeSubspace U)ᗮ :=
    (g.submoduleMap (planeSubspace V)ᗮ).trans (LinearIsometryEquiv.ofEq _ _ he)
  have him (x : (planeSubspace V)ᗮ) : affinePlane U (e x) = g '' affinePlane V x := by
    ext y
    obtain ⟨z,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    change g z - g x.val ∈ planeSubspace (rotatePlane V g) ↔ z - x.val ∈ planeSubspace V
    rw [← map_sub, rotatePlane_subspace]
    constructor
    · rintro ⟨w,hw,hwz⟩
      exact (g.injective (show g w = g (z - x.val) from hwz)) ▸ hw
    · exact fun h => ⟨_,h,rfl⟩
  unfold translationVolume
  refine (e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun x => f (affinePlane U x))).symm.trans ?_
  simp_rw [him]

theorem integral_affine_planes (V W : G n k) (f : Set (E n) → ℝ)
    (hf : AEStronglyMeasurable (fun U => ∫ x, f (affinePlane U x) ∂translationVolume U) (ν W)) :
    affineIntegral W f =
      ∫ g, ∫ x, f (g.val '' affinePlane V x) ∂translationVolume V ∂rotationHaar n := by
  unfold affineIntegral
  rw [integral_planes V W _ hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => integral_normals V g.val f)

end A056.Geometry
