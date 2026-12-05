import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFiberParameterIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberContractionCoefficients
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberTrivializations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralProjection
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompactFiberParameterIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberContractionCoefficients
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralProjection
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberTrivializations
/-! Conditional smooth fiber integration for D04.05. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.SmoothFiberIntegration

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData SmoothManifolds.BundleOperationsData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.DifferentialData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.LocalIntegrationData SmoothManifolds.FormPullbackData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
open Specs.Geo06.SmoothFiberIntegration Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.CompactFiberParameterIntegrals (compact_top_form_integral_local_extensionType)
open Specs.Geo06.FiberContractionCoefficients (transported_contraction_local_extensionType)
open Specs.Geo06.OrientedFiberTrivializations (exists_oriented_fiber_familyType)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.EhresmannWithBoundary (HasLocalTrivialization)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Geo06.OrientedFiberIntegral (fiber_geometry fiber_integral_spec fiber_integral_empty
  fiber_integral_substitution)
open SmoothManifolds.ExteriorDerivativeResults (regularField_add regularField_smul)
open Set
open scoped BigOperators

universe u

open private fiberDifferential_surjective from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
open private local_trivialization from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary

private theorem proper_isClosedMap
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    (hp : IsSmoothMap S T p) (hproper : IsProper p) :
    IsClosedMap p := by
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun z => (hp z).1
  exact (isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun _ => hproper _⟩).isClosedMap

theorem fiber_integral_zero_off_range_conditional : fiber_integral_zero_off_rangeType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω y hy
  apply fiber_integral_empty o H ω hω y
  exact ⟨fun x => hy ⟨x.val, x.property⟩⟩

section

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

private theorem trivialization_of_geometry (H : IsFiberSubmersion S T p)
    (y : B) (G : FiberGeometry V y) : HasLocalTrivialization S T p y G.manifold := by
  obtain ⟨D, hD, hsubD⟩ := H.boundary_submersion
  apply local_trivialization S T p hp H.base_boundary H.proper H.submersion D hD hsubD
    y G.manifold _ G.boundary
  refine ⟨⟨G.tangent.inclusion_smooth, fun x => ?_⟩, fun Q f hf => (G.smoothness Q f).mpr hf⟩
  intro v w he
  apply (G.tangent.equiv x).injective
  exact Subtype.ext ((G.tangent.equiv_eq x v).trans (he.trans (G.tangent.equiv_eq x w).symm))

private theorem evaluate_injective (C : CotangentBundle S) {k : ℕ} (x : E) :
    Function.Injective (evaluate (TangentSpace S x) k) :=
  (Geo06.DifferentialForms.fiber_evaluation_bijective C x k).injective

theorem fiber_integral_support_conditional : fiber_integral_supportType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω
  have himage := proper_isClosedMap hp H.proper _ (isClosed_closure (s := {x | ω x ≠ 0}))
  change IsClosed (p '' sectionSupport ω) at himage
  have hs : sectionSupport (fiberIntegralInDegree o ω) ⊆ p '' sectionSupport ω := by
    apply closure_minimal _ himage
    intro y hy
    by_contra h
    apply hy
    obtain ⟨G⟩ := fiber_geometry hp H V y
    apply evaluate_injective V.target y
    ext v
    obtain ⟨q, η, _, hη, he⟩ := (fiber_integral_spec o H ω hω).1 y G v
    have hz : η.field = 0 := by
      obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
      funext x
      apply evaluate_injective C x
      ext w
      choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
      have hx : ω x.val = 0 := by
        by_contra hx
        exact h ⟨x.val, subset_closure hx, x.property⟩
      rw [hη x lift w hlift, hx]
      simp
    have hi := (Geo06.OrientedIntegration.integral_spec q).2.1 0 η η
    have hη0 : η.field = (0 : ℝ) • η.field := by simp [hz]
    rw [he, hi hη0, zero_mul, map_zero, zero_apply]
  refine ⟨himage, hs, fun hωc => ?_⟩
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).1
  exact (hωc.image hc).of_isClosed_subset isClosed_closure hs

set_option maxHeartbeats 500000 in
theorem fiber_integral_add_conditional : fiber_integral_addType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω θ hω hθ
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, η, hq, hη, heη⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', ξ, hq', hξ, heξ⟩ := (fiber_integral_spec o H θ hθ).1 y G v
  obtain ⟨q'', ζ, hq'', hζ, heζ⟩ :=
    (fiber_integral_spec o H (ω + θ) (regularField_add V.source _ _ hω hθ)).1 y G v
  have heq' : q' = q := Subtype.ext (hq'.trans hq.symm)
  have heq'' : q'' = q := Subtype.ext (hq''.trans hq.symm)
  have hsum : ζ.field = η.field + ξ.field := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply evaluate_injective C x
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    have hηx := hη x lift w hlift
    have hξx := hξ x lift w hlift
    rw [hζ x lift w hlift]
    simp only [Pi.add_apply, map_add, add_apply, hηx, hξx]
  simpa only [Pi.add_apply, map_add, add_apply,
    heη, heξ, heζ, heq', heq''] using
    (Geo06.OrientedIntegration.integral_spec q).1 η ξ ζ hsum

theorem fiber_integral_smul_conditional : fiber_integral_smulType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l t ω hω
  funext y
  obtain ⟨G⟩ := fiber_geometry hp H V y
  apply evaluate_injective V.target y
  ext v
  obtain ⟨q, η, hq, hη, heη⟩ := (fiber_integral_spec o H ω hω).1 y G v
  obtain ⟨q', ξ, hq', hξ, heξ⟩ :=
    (fiber_integral_spec o H (t • ω) (regularField_smul V.source _ _ t hω)).1 y G v
  have heq : q' = q := Subtype.ext (hq'.trans hq.symm)
  have hscale : ξ.field = t • η.field := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply evaluate_injective C x
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    rw [hξ x lift w hlift]
    simp only [Pi.smul_apply, map_smul, smul_apply, hη x lift w hlift]
  simpa only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul,
    heη, heξ, heq] using
    (Geo06.OrientedIntegration.integral_spec q).2.1 t η ξ hscale

end

theorem fiber_submersion_range_clopen_conditional : fiber_submersion_range_clopenType.{u} := by
  intro m n a b E B _ _ S T p hp H
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, rfl⟩
    obtain ⟨V⟩ := Geo06.VerticalBundle.exists_verticalBundle S T p H.base_boundary hp H.submersion
    obtain ⟨G⟩ := fiber_geometry hp H V (p x)
    obtain ⟨U, hU, hxU, _, _, _, _, _, _, _, _, Φ, hpΦ, _, _⟩ :=
      trivialization_of_geometry H (p x) G
    apply Filter.mem_of_superset (hU.mem_nhds hxU)
    intro z hz
    exact ⟨(Φ.toEquiv (⟨z, hz⟩, ⟨x, rfl⟩)).val, hpΦ (⟨z, hz⟩, ⟨x, rfl⟩)⟩
  · simpa only [image_univ] using proper_isClosedMap hp H.proper univ isClosed_univ

/-- Every chart coefficient is locally zero outside the image of the map. -/
private theorem fiber_integral_regular_off_range
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (ω : Field S (l + (m - n))) (hω : IsRegularField V.source ⊤ _ ω)
    (C : CotangentBundle T) (c : ModelChart n b B) (hc : c ∈ T.smoothStructure.val)
    (y : c.source) (hy : y.val ∉ range p) :
    HasLocalContDiffExtensionAt ⊤ (fun q : c.source => (c q.val).val)
      (fun q => fun I : Index n l => coefficients C l c hc (fiberIntegralInDegree o ω) q I) y := by
  let U : Set (ModelSpace n b) := c.target ∩ c.symm ⁻¹' (range p)ᶜ
  have hU : IsOpen U := c.isOpen_inter_preimage_symm
    ((fiber_submersion_range_clopen_conditional hp H).2.isOpen_compl)
  have hyU : c y.val ∈ U :=
    ⟨c.map_source y.property, by simpa only [mem_preimage, c.left_inv y.property, mem_compl_iff] using hy⟩
  obtain ⟨W, hW, hW_eq⟩ := isOpen_induced_iff.mp hU
  refine ⟨W, hW, ?_, fun _ _ => 0, contDiffOn_const, ?_⟩
  · change c y.val ∈ Subtype.val ⁻¹' W
    rwa [hW_eq]
  · intro z hz
    have hzU : c z.val ∈ U := by
      rw [← hW_eq]
      exact hz
    have hpz : z.val ∉ range p := by
      have he : c.symm (c z.val) ∈ (range p)ᶜ := hzU.2
      rwa [c.left_inv z.property] at he
    funext I
    change 0 = coefficients C l c hc (fiberIntegralInDegree o ω) z I
    simp only [coefficients, fiber_integral_zero_off_range_conditional o H ω hω z.val hpz,
      map_zero]
    rfl

theorem fiber_integral_projection_conditional
    (projection : Specs.Geo06.FiberIntegralProjection.fiber_integral_projectionType.{u}) :
    Specs.Geo06.SmoothFiberIntegration.fiber_integral_projectionType.{u} :=
  projection

/-- If every selected column vanishes on the first `j` rows, fewer than
`r` other rows cannot support a nonzero determinant term. -/
private theorem det_eq_zero_of_rectangular_zero
    {d j k r : ℕ} (h : d = j + k) (hk : k < r)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin r ↪ Fin d)
    (hz : ∀ (i : Fin d), i.val < j → ∀ x, A i (v x) = 0) :
    A.det = 0 := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_zero]
  intro σ _
  have hex : ∃ x, (σ (v x)).val < j := by
    by_contra! hnone
    let w : Fin r → Fin k := fun x => ⟨(σ (v x)).val - j, by
      have hlt := (σ (v x)).isLt
      have hge := hnone x
      omega⟩
    have hw : Function.Injective w := by
      intro x y he
      apply v.injective
      apply σ.injective
      apply Fin.ext
      have hle := hnone x
      have hle' := hnone y
      have he' := congrArg Fin.val he
      change (σ (v x)).val - j = (σ (v y)).val - j at he'
      omega
    have hcard := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨x, hx⟩ := hex
  have hprod : (∏ i, A (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (v x)) (hz _ hx x)
  rw [hprod, mul_zero]

private theorem evaluate_cast_decomposable
    {X : Type u} [AddCommGroup X] [Module ℝ X] {d e : ℕ} (h : d = e)
    (z : Fin d → Module.Dual ℝ X) (w : Fin e → X) :
    evaluate X e (cast (congrArg (fun s => ↥(Fiber X s)) h) (exteriorPower.ιMulti ℝ d z)) w =
      (Matrix.of (fun i t => z i (w (Fin.cast h t)))).det := by
  subst e
  simp only [Fin.cast_refl, cast_eq]
  rw [SmoothManifolds.FormPullbackResults.evaluate_eq_pairing,
    exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

private theorem evaluate_wedge_pullback_below_rank
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {j k l r : ℕ} (h : j + k = l + r) (hk : k < r)
    (D : X →ₗ[ℝ] Y) (α : Fiber Y j) (β : Fiber X k)
    (a : Fin l → X) (v : Fin r → X) (hv : ∀ x, D (v x) = 0) :
    evaluate X (l + r) (cast (congrArg (fun s => ↥(Fiber X s)) h) (wedge (fiberPullback j D α) β))
      (Fin.append a v) = 0 := by
  let ev : Fiber X (j + k) →ₗ[ℝ] ℝ :=
    { toFun := fun x => evaluate X (l + r) (cast (congrArg (fun s => ↥(Fiber X s)) h) x) (Fin.append a v)
      map_add' := by
        intro x y
        generalize j + k = i at h x y
        subst i
        simp
      map_smul' := by
        intro t x
        generalize j + k = i at h x
        subst i
        simp }
  change ev (wedge (fiberPullback j D α) β) = 0
  let A : Fiber Y j →ₗ[ℝ] ℝ :=
    ev.comp (((wedge (V := X) (k := j) (l := k)).flip β).comp (fiberPullback j D))
  have hA : A = 0 := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span ℝ j _)).2
    rintro ⟨_, ⟨ξ, rfl⟩⟩
    change ev (wedge (fiberPullback j D (exteriorPower.ιMulti ℝ j ξ)) β) = 0
    let B : Fiber X k →ₗ[ℝ] ℝ :=
      ev.comp (wedge (fiberPullback j D (exteriorPower.ιMulti ℝ j ξ)))
    have hB : B = 0 := by
      apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span ℝ k _)).2
      rintro ⟨_, ⟨η, rfl⟩⟩
      change ev (wedge (fiberPullback j D (exteriorPower.ιMulti ℝ j ξ))
        (exteriorPower.ιMulti ℝ k η)) = 0
      rw [show fiberPullback j D (exteriorPower.ιMulti ℝ j ξ) =
          exteriorPower.ιMulti ℝ j (fun i => (ξ i).comp D) by
        unfold fiberPullback
        rw [exteriorPower.map_apply_ιMulti]
        rfl,
        show wedge (exteriorPower.ιMulti ℝ j (fun i => (ξ i).comp D))
            (exteriorPower.ιMulti ℝ k η) =
            exteriorPower.ιMulti ℝ (j+k) (Fin.append (fun i => (ξ i).comp D) η) from
          Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti _ _)]
      change evaluate X (l + r) (cast (congrArg (fun s => ↥(Fiber X s)) h) _) _ = 0
      rw [evaluate_cast_decomposable h]
      let e : Fin r ↪ Fin (j+k) :=
        ⟨fun x => Fin.cast h.symm (Fin.natAdd l x),
          (Fin.cast_injective _).comp (Fin.natAdd_injective r l)⟩
      apply det_eq_zero_of_rectangular_zero rfl hk _ e
      intro i hi x
      let i' : Fin j := ⟨i.val, hi⟩
      have hcast : i = Fin.castAdd k i' := Fin.ext rfl
      rw [hcast]
      simp [e, hv]
    exact LinearMap.congr_fun hB β
  exact LinearMap.congr_fun hA α

private theorem regular_cast_field
    {d : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d c M} (C : CotangentBundle R) {k l : ℕ}
    (h : k = l) (α : Field R k) (hα : IsRegularField C ⊤ k α) :
    IsRegularField C ⊤ l (h ▸ α) := by
  subst l
  exact hα

private theorem cast_field_apply
    {d : ℕ} {c : ModelKind} {M : Type u} [TopologicalSpace M]
    {R : SmoothManifold d c M} {k l : ℕ} (h : k = l) (α : Field R k) (x : M) :
    (h ▸ α : Field R l) x =
      cast (congrArg (fun j => ↥(Fiber (TangentSpace R x) j)) h) (α x) := by
  subst l
  rfl

set_option maxHeartbeats 800000 in
theorem fiber_integral_projection_below_rank_conditional :
    Specs.Geo06.SmoothFiberIntegration.fiber_integral_projection_below_rankType.{u} := by
  intro m n a b E B _ _ S T p hp V o H j k l β ω hβ hω hk h
  let θ : Field S (l + (m - n)) := h ▸ fieldWedge (smoothPullbackValue S T p hp β) ω
  have hpβ : IsRegularField V.source ⊤ j (smoothPullbackValue S T p hp β) :=
    Geo06.FormPullback.pullback_regular S T V.source V.target p hp
      (differentialValue S T p hp) (Geo06.TangentDifferential.differential_spec S T p hp)
      j ⊤ β hβ
  have hθ := regular_cast_field V.source h _ (Geo06.DifferentialForms.wedge_regular
    V.source ⊤ j k (smoothPullbackValue S T p hp β) ω hpβ hω)
  change fiberIntegralInDegree o θ = 0
  funext y
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective V.target y l).injective
  ext v
  obtain ⟨q, η, _, hη, he⟩ := (Geo06.OrientedFiberIntegral.fiber_integral_spec o H θ hθ).1 y G v
  have hz : η.field = 0 := by
    obtain ⟨C, _, _⟩ := Geo06.DifferentialForms.exists_formBundles G.manifold
    funext x
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x (m - n)).injective
    ext w
    choose lift hlift using fun i => fiberDifferential_surjective (V := V) x (v i)
    rw [hη x lift w hlift]
    change evaluate (TangentSpace S x.val) (l + (m - n))
      ((h ▸ fieldWedge (smoothPullbackValue S T p hp β) ω : Field S (l + (m - n))) x.val)
      _ = _
    rw [cast_field_apply h]
    simp only [Pi.zero_apply, map_zero, zero_apply]
    let L : TangentSpace S x.val →ₗ[ℝ] TangentSpace T (p x.val) :=
      differentialValue S T p hp x.val
    let W : Fin (m - n) → TangentSpace S x.val := fun i => (G.tangent.equiv x (w i)).val
    have hLW (i : Fin (m - n)) : L (W i) = 0 :=
      LinearMap.mem_ker.mp (G.tangent.equiv x (w i)).property
    have hzero := @evaluate_wedge_pullback_below_rank
      (TangentSpace S x.val) (TangentSpace T (p x.val))
      _ _ _ _ j k l (m - n) h hk L (β (p x.val)) (ω x.val) lift W hLW
    simpa only [fieldWedge, smoothPullbackValue, pullbackField, L, W] using hzero
  have hη0 : η.field = (0 : ℝ) • η.field := by simp [hz]
  rw [he, (Geo06.OrientedIntegration.integral_spec q).2.1 0 η η hη0,
    zero_mul]
  simp only [Pi.zero_apply, map_zero, zero_apply]

set_option maxHeartbeats 600000 in
/-- The chart coefficient is the integral of the transported contraction
on the fixed oriented fiber. -/
private theorem fiber_integral_coefficient_local
    (hcompact : compact_top_form_integral_local_extensionType.{u})
    (hcontraction : transported_contraction_local_extensionType.{u})
    (hfamily : exists_oriented_fiber_familyType.{u})
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {l : ℕ} (ω : Field S (l + (m - n))) (hω : IsRegularField V.source ⊤ _ ω)
    (C : CotangentBundle T) (c : ModelChart n b B) (hc : c ∈ T.smoothStructure.val)
    (y : c.source) :
    ∃ (U : Set B) (_ : IsOpen U) (hy : y.val ∈ U),
      ∀ I : Index n l, HasLocalContDiffExtensionAt ⊤
        (fun q : {q : c.source // q.val ∈ U} => (c q.val.val).val)
        (fun q => coefficients C l c hc (fiberIntegralInDegree o ω) q.val I) ⟨y, hy⟩ := by
  classical
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V y.val
  let : CompactSpace (fiber p y.val) := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨U, hU, hy, R, hR, _, P, f, q₀, hprod, hf, hp_f, _, _, hfib⟩ :=
    hfamily o H y.val G
  let G' (t : U) : FiberGeometry V t.val :=
    (Geo06.OrientedFiberIntegral.fiber_geometry hp H V t.val).some
  choose e A q he hA hq hsign using fun t : U => hfib t (G' t)
  refine ⟨U, hU, hy, ?_⟩
  intro I
  let v (t : U) (ht : t.val ∈ c.source) : Fin l → TangentSpace T t.val :=
    fun i => (C.tangent.fiberCoordinates.equiv c hc t.val ht).symm
      (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1)
  have hexists (t : U) (ht : t.val ∈ c.source) :
      ∃ η : CompactTopForm (G' t).manifold, IsFiberForm (G' t) ω (v t ht) η.field := by
    obtain ⟨_, η, _, hη, _⟩ :=
      (Geo06.OrientedFiberIntegral.fiber_integral_spec o H ω hω).1 t.val (G' t) (v t ht)
    exact ⟨η, hη⟩
  choose η hη using hexists
  have hpull (t : U) (ht : t.val ∈ c.source) :
      ∃ ξ : CompactTopForm G.manifold,
        ξ.field = pullbackField G.manifold (G' t).manifold (e t).toEquiv
          (fun z => (A t z).toLinearMap) (η t ht).field ∧
        coefficients C l c hc (fiberIntegralInDegree o ω) ⟨t.val, ht⟩ I =
          integralValue q₀ ξ := by
    rw [Geo06.DifferentialForms.coefficients_evaluate]
    exact Geo06.OrientedFiberIntegral.fiber_integral_substitution o H ω hω
      t.val (G' t) (v t ht) (q t) (η t ht) (hq t) (hη t ht)
      G.manifold (e t) q₀ (A t) (hA t) (hsign t)
  choose ξ hξ hvalue using hpull
  let Q := {z : c.source // z.val ∈ U}
  let coord (z : Q) : Euclidean n := (c z.val.val).val
  let D : Set (Euclidean n) := range coord
  let point (x : D) : Q := x.property.choose
  have hcoord (x : D) : coord (point x) = x.val := x.property.choose_spec
  have hinj : Function.Injective coord := by
    intro z z' hz
    apply Subtype.ext
    apply Subtype.ext
    exact c.injOn z.val.property z'.val.property (Subtype.ext hz)
  let t (x : D) : U := ⟨(point x).val.val, (point x).property⟩
  let ht (x : D) : (t x).val ∈ c.source := (point x).val.property
  let ξD (x : D) : CompactTopForm G.manifold := ξ (t x) (ht x)
  have hsmooth (K : FiberCoordinates G.manifold)
      (d : ModelChart (m - n) a (fiber p y.val)) (hd : d ∈ G.manifold.smoothStructure.val)
      (x : D) (z : d.source) :
      ∃ W : Set (Euclidean n × Euclidean (m - n)),
        IsOpen W ∧ (x.val, (d z.val).val) ∈ W ∧
        ∃ F : Euclidean n × Euclidean (m - n) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
          ∀ (s : D) (w : d.source), (s.val, (d w.val).val) ∈ W →
            F (s.val, (d w.val).val) = topCoefficient K d hd w.val w.property (ξD s).field := by
    obtain ⟨W, F, hW, hxW, hF, hagree⟩ := hcontraction H y.val G U hU R hR P f hprod hf hp_f
      G' e he A hA ω hω C c hc I η hη d hd K (t x) (ht x) z.val z.property
    refine ⟨W, hW, ?_, F, hF, ?_⟩
    · exact (hcoord x) ▸ hxW
    · intro s w hs
      have hscoord : ((c (t s).val).val) = s.val := hcoord s
      have hsW : ((c (t s).val).val, (d w.val).val) ∈ W := by
        rwa [hscoord]
      have hw := hagree (t s) (ht s) w.val w.property hsW
      rw [show (ξD s).field = _ from hξ (t s) (ht s)]
      rw [hscoord] at hw
      exact hw
  let toD (z : Q) : D := ⟨coord z, ⟨z, rfl⟩⟩
  obtain ⟨W, hW, hyW, g, hg, heq⟩ := hcompact G.manifold q₀ D ξD hsmooth (toD ⟨y, hy⟩)
  refine ⟨W, hW, hyW, g, hg, ?_⟩
  intro z hz
  have hpoint : point (toD z) = z := hinj (hcoord (toD z))
  have hval := hvalue (t (toD z)) (ht (toD z))
  change coefficients C l c hc (fiberIntegralInDegree o ω) (point (toD z)).val I =
    integralValue q₀ (ξD (toD z)) at hval
  rw [hpoint] at hval
  exact (heq (toD z) hz).trans hval.symm

/-- A finite family of scalar extensions on a chart overlap gives an extension
of the coefficient vector on the original chart. -/
private theorem chart_extension_of_coefficients
    {n : ℕ} {b : ModelKind} {B : Type u} [TopologicalSpace B]
    {ι : Type} [Fintype ι] (c : ModelChart n b B) {U : Set B} (hU : IsOpen U)
    (y : c.source) (hy : y.val ∈ U) (f : c.source → ι → ℝ)
    (h : ∀ I : ι, HasLocalContDiffExtensionAt ⊤
      (fun q : {q : c.source // q.val ∈ U} => (c q.val.val).val)
      (fun q => f q.val I) ⟨y, hy⟩) :
    HasLocalContDiffExtensionAt ⊤ (fun q : c.source => (c q.val).val) f y := by
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' U) :=
    c.isOpen_inter_preimage_symm hU
  obtain ⟨A, hA, hAeq⟩ := isOpen_induced_iff.mp hopen
  have hyA : (c y.val).val ∈ A := by
    change c y.val ∈ Subtype.val ⁻¹' A
    rw [hAeq]
    exact ⟨c.map_source y.property, by
      simpa only [Set.mem_preimage, c.left_inv y.property] using hy⟩
  simp only [HasLocalContDiffExtensionAt] at h
  choose W hW hyW g hg heq using h
  refine ⟨A ∩ ⋂ I, W I, hA.inter (isOpen_iInter_of_finite hW),
    ⟨hyA, Set.mem_iInter.mpr hyW⟩, fun x I => g I x, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro I
    exact (hg I).mono fun _ hx => Set.mem_iInter.mp hx.2 I
  · intro z hz
    have hzA : c z.val ∈ c.target ∩ c.symm ⁻¹' U := by
      rw [← hAeq]
      exact hz.1
    have hzU : z.val ∈ U := by
      simpa only [Set.mem_preimage, c.left_inv z.property] using hzA.2
    funext I
    exact heq I ⟨z, hzU⟩ (Set.mem_iInter.mp hz.2 I)

/-- On the image, integrate the transported contractions over a fixed oriented
fiber. On its open complement, every chart coefficient has a zero extension. -/
theorem fiber_integral_smooth_conditional
    (hcompact : compact_top_form_integral_local_extensionType.{u})
    (hcontraction : transported_contraction_local_extensionType.{u})
    (hfamily : exists_oriented_fiber_familyType.{u}) :
    fiber_integral_smoothType.{u} := by
  intro m n a b E B _ _ S T p hp V o H l ω hω C c hc y
  by_cases hy : y.val ∈ Set.range p
  · obtain ⟨U, hU, hyU, hcoeff⟩ :=
      fiber_integral_coefficient_local hcompact hcontraction hfamily o H ω hω C c hc y
    exact chart_extension_of_coefficients c hU y hyU
      (coefficients C l c hc (fiberIntegralInDegree o ω)) hcoeff
  · exact fiber_integral_regular_off_range o H ω hω C c hc y hy

end Geo06.SmoothFiberIntegration

universe v8_closure_2461e99fb53097f9_u0
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_add» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_addType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_add_conditional».{v8_closure_2461e99fb53097f9_u0}
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_projection» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_projectionType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_projection_conditional».{v8_closure_2461e99fb53097f9_u0} (@_root_.«Geo06».«FiberIntegralProjection».«fiber_integral_projection».{v8_closure_2461e99fb53097f9_u0})
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_projection_below_rank» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_projection_below_rankType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_projection_below_rank_conditional».{v8_closure_2461e99fb53097f9_u0}
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_smooth» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_smoothType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_smooth_conditional».{v8_closure_2461e99fb53097f9_u0} (@_root_.«Geo06».«CompactFiberParameterIntegrals».«compact_top_form_integral_local_extension».{v8_closure_2461e99fb53097f9_u0}) (@_root_.«Geo06».«FiberContractionCoefficients».«transported_contraction_local_extension».{v8_closure_2461e99fb53097f9_u0}) (@_root_.«Geo06».«OrientedFiberTrivializations».«exists_oriented_fiber_family».{v8_closure_2461e99fb53097f9_u0})
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_smul» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_smulType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_smul_conditional».{v8_closure_2461e99fb53097f9_u0}
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_support» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_supportType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_support_conditional».{v8_closure_2461e99fb53097f9_u0}
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_zero_off_range» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_integral_zero_off_rangeType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_integral_zero_off_range_conditional».{v8_closure_2461e99fb53097f9_u0}
theorem _root_.«Geo06».«SmoothFiberIntegration».«fiber_submersion_range_clopen» : _root_.«Specs».«Geo06».«SmoothFiberIntegration».«fiber_submersion_range_clopenType».{v8_closure_2461e99fb53097f9_u0} :=
  @_root_.«Geo06».«SmoothFiberIntegration».«fiber_submersion_range_clopen_conditional».{v8_closure_2461e99fb53097f9_u0}
