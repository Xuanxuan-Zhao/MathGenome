import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularAffinePeriod
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularSimplexCoordinates
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.SphereNormalization
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.SimplexPullbackIntegral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.AmbientSimplexStokes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularSimplexCoordinates
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularAffinePeriod

open SmoothManifolds (ModelKind)
open SmoothManifolds.GlobalIntegrationData SmoothManifolds.LocalIntegrationData
open SmoothManifolds.OrientationData
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
open SmoothManifolds.FormPullbackData SmoothManifolds.IntegrationCochainData
open SmoothManifolds.SmoothSingularData SmoothManifolds.SimplexPullbackIntegral
open SmoothManifolds.CornerData (simplexSet simplexBarycentric)
open Specs.Geo0702.Euler.ExteriorCalculus
open Set MeasureTheory

universe u v

/-- The two definitions of the transgression coefficient use the same
interval integral and normalization. -/
private theorem angularCoefficient_eq (m : ℕ) :
    Specs.Geo0702.Euler.AngularForm.angularCoefficient m =
      Specs.Geo0702.Euler.SphereNormalization.angularCoefficient m := rfl

/-- Strict positivity of the barycentric coordinates of the preimage
of zero excludes zero from each ordered face. -/
theorem affine_face_ne_zero {q : ℕ} (A : Euclidean (q+1) ≃ᵃ[ℝ] Euclidean (q+1))
    (hA : ∀ j, 0 < simplexBarycentric (A.symm 0) j)
    (j : Fin (q+2)) (x : Simplex q) :
    A (face j x).val ≠ 0 := by
  intro h
  have he : (face j x).val = A.symm 0 := by
    rw [← h, A.symm_apply_apply]
  have hz := hA j
  rw [← he, SmoothManifolds.SmoothSingular.face_barycentric] at hz
  simp at hz

section SimplexGeometry

open SmoothManifolds.EmbeddedData (euclideanChart)
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}

/-- A smooth map on the standard Euclidean model composed with a
smooth ambient parametrization of a simplex gives a smooth simplex. -/
private theorem smooth_parametrized_simplex {d q : ℕ}
    (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : euclideanChart d ∈ A.smoothStructure.val)
    (f : Euclidean d → M) (hf : IsSmoothMap A S f)
    (F : Euclidean q → Euclidean d) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    SimplexSmooth S (fun x : Simplex q => f (F x.val)) := by
  have hcont := continuous_iff_continuousAt.mpr fun y => (hf y).1
  have hsrc : Continuous (fun x : Simplex q => F x.val) :=
    hF.continuous.comp continuous_subtype_val
  refine ⟨hcont.comp hsrc, ?_⟩
  intro x c hc hx
  have h1 := (hf (F x.val)).2 (euclideanChart d) hA c hc (mem_univ _) hx
  have h2 := SmoothManifolds.LocalCoordinateExtension.precomp h1 hsrc.continuousAt rfl
  have h3 : LocalCoordinateExtension ⊤ Subtype.val (fun y : Simplex q => F y.val) x :=
    ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn,
      Filter.Eventually.of_forall (fun _ => rfl)⟩
  exact SmoothManifolds.LocalCoordinateExtension.comp h2 h3

/-- Lift a simplex whose image lies in an open set to its induced
smooth manifold. -/
private theorem simplexSmooth_open_codRestrict {q : ℕ} {U : Set M} (hU : IsOpen U)
    (σ : Simplex q → M) (hσ : SimplexSmooth S σ) (hu : ∀ x, σ x ∈ U) :
    SimplexSmooth (frameDomainValue S U hU).manifold
      (fun x => (⟨σ x, hu x⟩ : U)) := by
  let R := (frameDomainValue S U hU).manifold
  let f : Simplex q → U := fun x => ⟨σ x, hu x⟩
  have hf : Continuous f := hσ.1.subtype_mk hu
  refine ⟨hf, ?_⟩
  intro x d hd hxd
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 (σ x)
  let c' := c.subtypeRestr (s := ⟨U, hU⟩) ⟨f x⟩
  have hc' : c' ∈ R.smoothStructure.val := by
    rw [(frameDomainValue S U hU).induced]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU)
      ⟨⟨f x⟩, c, hc, rfl⟩
  have hxc' : f x ∈ c'.source := by simpa [c', f] using hxc
  have h1 := SmoothManifolds.chartContDiffAt_of_compatible
    (R.smoothStructure.property.1.2 c' hc' d hd) hxc' hxd
  have h2 := SmoothManifolds.LocalCoordinateExtension.precomp h1 hf.continuousAt rfl
  exact SmoothManifolds.LocalCoordinateExtension.comp h2 (hσ.2 x c hc hxc)

end SimplexGeometry

section Fibre

open Bundle Module
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.AngularPeriod (IsPositiveOrthonormalBasis fibreVector angularDomain)
open Specs.Geo0702.Euler.AngularForm (nonzeroSet Punctured)
open scoped Matrix

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

private def fibreLinearEquiv (hm : 0 < m) (p : M) (e : Basis (Fin (2*m)) ℝ (E p)) :
    Euclidean ((2*m-1)+1) ≃ₗ[ℝ] E p :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega))).trans e.equivFun.symm


/-- Orthogonal fibre coordinates identify squared fibre length with
the Euclidean squared radius. -/
private theorem fibreVector_square (hm : 0 < m) (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) (e : Basis (Fin (2*m)) ℝ (E p))
    (he : IsPositiveOrthonormalBasis g o p e) (x : Euclidean ((2*m-1)+1)) :
    g.form p (fibreVector e x hm) (fibreVector e x hm) = x ⬝ᵥ x := by
  classical
  let f : Fin (2*m) ≃ Fin ((2*m-1)+1) := finCongr (by omega)
  have hvec : fibreVector e x hm = ∑ i : Fin (2*m), x (f i) • e i :=
    e.equivFun_symm_apply _
  rw [hvec]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, he.1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (∑ i, (x (f i)) * (x (f i))) = ∑ i, x i * x i
  exact f.sum_comp (fun i => x i * x i)

/-- In a bundle chart the linear parametrization of a fixed fibre has
constant base coordinates and linear fibre coordinates. -/
private theorem fibre_linear_smooth {d : ℕ}
    (A : SmoothManifold d .euclidean (Euclidean d))
    (hA : SmoothManifolds.EmbeddedData.euclideanChart d ∈ A.smoothStructure.val)
    (p : M) (l : Euclidean d →ₗ[ℝ] E p) :
    IsSmoothMap A B.totalManifold
      (fun y => (⟨p, l y⟩ : TotalSpace (Euclidean (2*m)) E)) := by
  obtain ⟨i, hi⟩ := B.covers p
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  let t := B.trivialization i
  have hp : p ∈ t.baseSet := by simpa [t, B.trivialization_baseSet] using hi
  let L := ((B.fiberCoordinates i p hi).toLinearMap.comp l).toContinuousLinearMap
  have hct : Continuous (fun x : Euclidean d => (p, L x)) :=
    continuous_const.prodMk L.continuous
  have hmaps (x : Euclidean d) : (p, L x) ∈ t.target := by
    rw [t.target_eq]
    exact ⟨hp, mem_univ _⟩
  have hct' := t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hct hmaps
  have he (x : Euclidean d) : t.toOpenPartialHomeomorph.symm (p, L x) = (⟨p, l x⟩ : TotalSpace (Euclidean (2*m)) E) := by
    rw [← t.mk_symm hp]
    change (⟨p, (B.fiberCoordinates i p hi).symm ((B.fiberCoordinates i p hi) (l x))⟩ :
      TotalSpace (Euclidean (2*m)) E) = _
    rw [LinearEquiv.symm_apply_apply]
  have hf : Continuous (fun y : Euclidean d => (⟨p, l y⟩ : TotalSpace (Euclidean (2*m)) E)) :=
    by
      change Continuous (fun x => t.toOpenPartialHomeomorph.symm (p, L x)) at hct'
      simpa only [he] using hct'
  intro x
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    A.smoothStructure.property.1 B.totalManifold.smoothStructure.property.1 _ x).mpr ?_
  refine ⟨hf.continuousAt, _, hA, bundleChart B.coordinates t c,
    B.chart_mem i c hc, mem_univ _, (mem_bundleChart_source _ _ _ _).mpr ⟨hp, hpc⟩,
    univ, isOpen_univ, mem_univ _, fun z => B.coordinates.linearEquiv ((c p).val, L z),
    (B.coordinates.linearEquiv.contDiff.comp (contDiff_const.prodMk L.contDiff)).contDiffOn, ?_⟩
  exact Filter.Eventually.of_forall fun z => (bundleChart_val B.coordinates t c ⟨p, l z⟩ hp).symm

/-- The given affine simplex and its ordered faces define smooth singular
simplices in the total space and its punctured open submanifold. -/
theorem affine_simplex_maps (hm : 0 < m)
    (p : M) (e : Basis (Fin (2*m)) ℝ (E p))
    (hU : IsOpen (nonzeroSet (2*m) E)) :
    let q := 2*m-1
    ∀ (A : Euclidean (q+1) ≃ᵃ[ℝ] Euclidean (q+1)),
      (∀ j, 0 < simplexBarycentric (A.symm 0) j) →
      ∃ (σ : SingularSimplex B.totalManifold (q+1))
        (τ : Fin (q+2) → SingularSimplex (angularDomain B hU) q),
        (∀ x, σ.val x = (⟨p, fibreVector e (A x.val) hm⟩ : TotalSpace (Euclidean (2*m)) E)) ∧
        (∀ j x, ((τ j).val x).val = σ.val (face j x)) := by
  dsimp only
  intro A hA
  let q := 2*m-1
  obtain ⟨R, hR⟩ := Geo06.ClassicalStokesFormulas.standard_ambient_exists (q+1)
  let l : Euclidean (q+1) ≃ₗ[ℝ] E p := fibreLinearEquiv hm p e
  let f : Euclidean (q+1) → TotalSpace (Euclidean (2*m)) E := fun x => ⟨p, l x⟩
  have hf := fibre_linear_smooth R hR p l.toLinearMap (B := B)
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) (A : Euclidean (q+1) → Euclidean (q+1)) := by
    have hdecomp (x : Euclidean (q+1)) : A x = A.linear x + A 0 := by
      have hh := A.toAffineMap.linear_apply_vsub x 0
      change A.linear (x - 0) = A x - A 0 at hh
      simpa only [sub_zero, sub_add_cancel] using congrArg (fun a => a + A 0) hh.symm
    rw [show (A : Euclidean (q+1) → Euclidean (q+1)) = _ from funext hdecomp]
    exact A.linear.toLinearMap.toContinuousLinearMap.contDiff.add contDiff_const
  let σ : SingularSimplex B.totalManifold (q+1) :=
    ⟨fun x => f (A x.val), smooth_parametrized_simplex R hR f hf A hdiff⟩
  have hu (j : Fin (q+2)) (x : Simplex q) :
      σ.val (face j x) ∈ nonzeroSet (2*m) E := by
    change l (A (face j x).val) ≠ 0
    simpa using (affine_face_ne_zero A hA j x)
  let τ (j : Fin (q+2)) : SingularSimplex (angularDomain B hU) q :=
    ⟨fun x => ⟨σ.val (face j x), hu j x⟩,
      simplexSmooth_open_codRestrict hU (σ.val ∘ face j)
        (SmoothManifolds.SmoothSingular.smooth_face σ.property j) (hu j)⟩
  exact ⟨σ, τ, fun _ => rfl, fun _ _ => rfl⟩

end Fibre

section Simplex

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}

/-- A smooth simplex with constant image has zero differential at every
point of the closed simplex, including its corners. -/
theorem constant_simplexDifferential {q : ℕ} (C : CotangentBundle S)
    (σ : SingularSimplex S q) (p : M) (hσ : ∀ x, σ.val x = p)
    (x : Simplex q) (v : Euclidean q) :
    simplexDifferential S C σ x v = 0 := by
  let c := targetChart S (σ.val x)
  have hEq : EqOn (chartExpression S σ c)
      (fun _ : Euclidean q => (c p).val) (simplexSet q) := by
    intro y hy
    simp [chartExpression, hy, hσ]
  have hd : fderivWithin ℝ (chartExpression S σ c) (simplexSet q) x.val = 0 := by
    rw [fderivWithin_congr' hEq x.property, fderivWithin_const_apply]
  dsimp only [simplexDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]
  change ((C.tangent.fiberCoordinates.equiv c (targetChart_mem S _) _
    (mem_targetChart_source S _)).symm) ((fderivWithin ℝ
      (chartExpression S σ c) (simplexSet q) x.val) v) = 0
  rw [hd, zero_apply, map_zero]

theorem constant_simplexIntegral {q : ℕ} (hq : 0 < q) (C : CotangentBundle S)
    (ω : Field S q) (σ : SingularSimplex S q) (p : M) (hσ : ∀ x, σ.val x = p) :
    simplexIntegral S C ω σ = 0 := by
  have hzero (x : Simplex q) : pullbackCoefficient S C ω σ x = 0 := by
    unfold pullbackCoefficient
    exact (evaluate (TangentSpace S (σ.val x)) q (ω (σ.val x))).map_coord_zero
      ⟨0, hq⟩ (constant_simplexDifferential C σ p hσ x _)
  simp [simplexIntegral, ambientPullbackCoefficient, hzero]

/-- If a smooth simplex projects to a point, the pullback of a
positive-degree base form has zero integral on it. -/
theorem simplexIntegral_pullback_zero {q l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N} (hq : 0 < q)
    (σ : SingularSimplex S q) (f : M → N) (hf : IsSmoothMap S T f)
    (p : N) (hσ : ∀ x, f (σ.val x) = p) (ω : smoothFormValue T q) :
    simplexIntegral S (cotangentValue S) (pullbackValue f hf q ω).val σ = 0 := by
  let A := cotangentValue S
  let C := cotangentValue T
  let L := SmoothManifolds.differential S T f hf
  have hL : ∀ x, IsDifferential S T f x (L x) :=
    SmoothManifolds.differential_spec S T f hf
  have hs : SimplexSmooth T (f ∘ σ.val) :=
    SmoothManifolds.SmoothSingular.smooth_postcompose hf σ.property
  change simplexIntegral S A (pullbackField S T f L ω.val) σ = 0
  rw [simplexIntegral_postcompose (C := A) T C σ f hf L hL hs]
  exact constant_simplexIntegral hq C ω.val ⟨f ∘ σ.val, hs⟩ p hσ

/-- Changing the displayed degree by equality commutes with the
vanishing statement for a simplex whose projection is constant. -/
theorem simplexIntegral_cast_pullback_zero {q r l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N} (hqr : q = r) (hq : 0 < q)
    (σ : SingularSimplex S r) (f : M → N) (hf : IsSmoothMap S T f)
    (p : N) (hσ : ∀ x, f (σ.val x) = p) (ω : smoothFormValue T q) :
    simplexIntegral S (cotangentValue S)
      (cast (congrArg (smoothFormValue S) hqr) (pullbackValue f hf q ω)).val σ = 0 := by
  subst r
  exact simplexIntegral_pullback_zero hq σ f hf p hσ ω

end Simplex
section FluxStokes

open SmoothManifolds.ClassicalData (fluxForm divergenceWithin)
open SmoothManifolds.LocalStokesData (CoordinateForm frame)
open SmoothManifolds.AmbientSimplexData (bulkCoefficient faceCoefficient)
open ContinuousAlternatingMap Module

/-- The divergence theorem in affine coordinates on a positively ordered
simplex, with one signed integral for each ordered face. -/
theorem affine_simplex_flux {q : ℕ}
    (A : Euclidean (q+1) ≃ᴬ[ℝ] Euclidean (q+1))
    (hA : 0 < LinearMap.det A.toContinuousAffineMap.contLinear.toLinearMap)
    (X : Euclidean (q+1) → Euclidean (q+1))
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    let α : CoordinateForm (q+1) q := fun x =>
      (fluxForm X (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
    (∫ x in A '' simplexSet (q+1), divergenceWithin univ X x) =
      ∑ j : Fin (q+2), (-1 : ℝ)^j.val * ∫ y in simplexSet q, faceCoefficient α j y := by
  dsimp only
  let F := A.toContinuousAffineMap
  let α : CoordinateForm (q+1) q := fun x =>
    (fluxForm X (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
  have hvol : ContDiff ℝ (⊤ : ℕ∞) (fluxForm X) :=
    (SmoothManifolds.ClassicalData.volume (q+1)).curryLeft.contDiff.comp hX
  have hF : ContDiff ℝ (⊤ : ℕ∞) (A : Euclidean (q+1) → Euclidean (q+1)) := by
    have hdecomp (x : Euclidean (q+1)) : A x = A.toContinuousAffineMap.contLinear x + A 0 := by
      have hh := F.contLinear_apply_vsub x 0
      change A.toContinuousAffineMap.contLinear (x - 0) = A x - A 0 at hh
      simpa only [sub_zero, sub_add_cancel] using congrArg (fun a => a + A 0) hh.symm
    rw [show (A : Euclidean (q+1) → Euclidean (q+1)) = _ from funext hdecomp]
    exact A.toContinuousAffineMap.contLinear.contDiff.add contDiff_const
  let L : (Euclidean (q+1) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      (Euclidean (q+1) [⋀^Fin q]→L[ℝ] ℝ) :=
    compContinuousLinearMapCLM F.contLinear
  have hα : ContDiff ℝ (⊤ : ℕ∞) α := L.contDiff.comp (hvol.comp hF)
  have hst := (SmoothManifolds.AmbientSimplexStokes.stokes q α
    (fun x => ⟨univ, isOpen_univ, mem_univ _, α,
      (hα.of_le (by simp)).contDiffOn, fun _ _ => rfl⟩)).2.2
  have hcoef (x : Euclidean (q+1)) (hx : x ∈ simplexSet (q+1)) :
      bulkCoefficient α x = LinearMap.det A.toContinuousAffineMap.contLinear.toLinearMap *
        divergenceWithin univ X (A x) := by
    have hD := SmoothManifolds.AmbientSimplexStokes.simplex_uniqueDiffOn (q+1) x hx
    unfold bulkCoefficient
    change extDerivWithin
      (fun z => (fluxForm X (F z)).compContinuousLinearMap F.contLinear)
      (simplexSet (q+1)) x (frame (q+1)) = _
    rw [SmoothManifolds.AmbientSimplexStokes.affine_extDerivWithin_pullback F
      (ω := fluxForm X) (t := univ) (x := x) (((hvol.differentiable (by simp)) (F x)).differentiableWithinAt)
      hD (mapsTo_univ _ _)]
    rw [SmoothManifolds.ClassicalResults.divergence_form q univ X (F x)
      uniqueDiffWithinAt_univ
      (((hX.differentiable (by simp)) (F x)).differentiableWithinAt)]
    let e := Pi.basisFun ℝ (Fin (q+1))
    have he : (e : Fin (q+1) → Euclidean (q+1)) = frame (q+1) := by
      ext i j
      simp [e, frame, Pi.basisFun_apply]
    change divergenceWithin univ X (A x) *
      Matrix.detRowAlternating (fun i => A.toContinuousAffineMap.contLinear (frame (q+1) i)) = _
    rw [← Pi.basisFun_det, ← he]
    change _ * e.det (A.toContinuousAffineMap.contLinear.toLinearMap ∘ e) = _
    rw [e.det_comp, e.det_self, mul_one, mul_comm]
  rw [← hst]
  have hmeas := (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact (q+1)).measurableSet
  change (∫ x in F '' simplexSet (q+1), divergenceWithin univ X x) = _
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hmeas (fun _ _ => F.hasFDerivWithinAt)
    A.injective.injOn (divergenceWithin univ X)]
  apply setIntegral_congr_fun hmeas
  intro x hx
  rw [hcoef x hx]
  change |LinearMap.det A.toContinuousAffineMap.contLinear.toLinearMap| * divergenceWithin univ X (A x) = _
  rw [abs_of_pos hA]

end FluxStokes

section BallFlux

open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.RegularDomainData SmoothManifolds.BoundaryData
open SmoothManifolds.ClassicalData SmoothManifolds.ClassicalIntegralData
open SmoothManifolds.ClassicalResults
open SmoothManifolds.ExteriorDerivativeData
open Specs.Geo0702.Euler.SphereNormalization (closedUnitBall)
open private ball_compact from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.SphereNormalization

set_option maxHeartbeats 1300000 in
/-- Any smooth vector field agreeing with the radial vector on the unit
sphere has the same total divergence as that sphere's radial flux. -/
theorem unit_ball_radial_flux {q : ℕ}
    {T : SmoothManifold (q+1) .euclidean (Euclidean (q+1))}
    {R : SmoothManifold (q+1) .halfSpace (closedUnitBall (q+1))}
    (G : DomainGeometry T (closedUnitBall (q+1)) R)
    (hT : euclideanChart (q+1) ∈ T.smoothStructure.val)
    (hR : IsRegularDomain T (closedUnitBall (q+1)) R)
    (β : CompactTopForm G.boundary)
    (hβ : β.field = pullbackField G.boundary R Subtype.val G.inclusion
      (euclideanFluxForm R (fun p => (G.ambient p).toLinearMap) Subtype.val))
    (X : Euclidean (q+1) → Euclidean (q+1)) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hboundary : ∀ p : intrinsicBoundary R, X p.val.val = p.val.val) :
    (∫ x in closedUnitBall (q+1), divergenceWithin univ X x) =
      _root_.Specs.Geo06.OrientedIntegration.integralValue G.boundaryOrientation β := by
  let d := closedUnitBall (q+1)
  let C := cotangentValue R
  let D := formBundleValue R (q+1)
  let J := fun p : d => (G.ambient p).toLinearMap
  let ω := euclideanFluxForm R J (fun p => X p.val)
  have hXd : LocallyContDiffOn 1 d (fun p => X p.val) :=
    fun x => ⟨univ, isOpen_univ, mem_univ _, X, (hX.of_le (by simp)).contDiffOn, fun _ _ => rfl⟩
  choose L F hL hF hJF using G.ambient_differential
  have he : (fun p => (F p).toLinearMap.comp (L p)) = J :=
    funext fun p => (hJF p).symm
  have hj := SmoothManifolds.ClassicalIntegralResults.regular_domain_parametrizations
    T hT d R hR
  have hωreg := SmoothManifolds.ClassicalIntegralResults.euclidean_flux_regular R C
    Subtype.val hj (fun p => X p.val) hXd T hT L hL F hF
  obtain ⟨η, hη, _⟩ := SmoothManifolds.ExteriorDerivativeResults.c1_derivative_exists C q
    _ hωreg.1
  have hηeq := domain_flux_derivative T hT d R hR C L hL F hF X hXd η hη
  rw [hηeq] at hη
  rw [he] at hωreg
  let _ : CompactSpace d := isCompact_iff_compactSpace.mp (ball_compact (q+1))
  have hωc : IsCompact (sectionSupport ω) := isClosed_closure.isCompact
  let f : d → ℝ := fun p => divergenceWithin d X p.val
  have hfc : IsCompact (sectionSupport f) := isClosed_closure.isCompact
  have hu := regular_domain_uniqueDiffOn T hT d R hR
  have hf : Continuous f := local_extension_divergence_continuous d X hu hXd
  have hpos (p : d) (v : DeterminantLine R p) : IsPositive (G.orientation.val p) v ↔
      0 < pairing p (euclideanVolumeForm R (fun p => (F p).toLinearMap.comp (L p)) p) v := by
    rw [he, euclideanVolume_pairing]
    exact G.standard p v
  have hη' : HasExteriorDerivative C ω
      (scalarVolume f (euclideanVolumeForm R (fun p => (F p).toLinearMap.comp (L p)))) := by
    rw [he] at hη ⊢
    exact hη
  obtain ⟨_, γ, _, hγ, _, hi⟩ := (domain_integral_from_derivative T hT d R hR
    C D G.boundary G.cotangent G.natural G.orientation G.boundaryOrientation G.induced
    L hL F hF hpos G.inclusion G.differential ω hωreg.1 hωc f hf hη' hfc).2
    _ _ (Geo06.OrientedIntegration.integral_spec G.orientation)
    (Geo06.OrientedIntegration.integral_spec G.boundaryOrientation)
  have hγβ : γ = β := by
    apply compactTopForm_ext
    rw [hγ, hβ]
    funext p
    unfold pullbackField ω euclideanFluxForm
    simp only [hboundary p, J]
  rw [hγβ] at hi
  rw [← hi]
  apply setIntegral_congr_fun hR.1.measurableSet
  intro x hx
  rw [show extendScalar d f x = divergenceWithin d X x from dite_eq_left hx]
  unfold divergenceWithin partialWithin
  rw [fderivWithin_univ, (hX.differentiable (by simp) x).fderivWithin (hu x hx)]


end BallFlux

section Radial

open scoped Matrix

private theorem radial_column_add {q : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (D : V [⋀^Fin (q+1)]→ₗ[ℝ] ℝ) (v : Fin (q+1) → V)
    (c : Fin (q+1) → ℝ) (hc : c 0 = 0) :
    D (fun i => v i + c i • v 0) = D v := by
  classical
  let w : Fin (q+1) → V := fun i => c i • v 0
  change D (v + w) = D v
  rw [add_comm v w, D.map_add_univ]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s hs hne
    by_cases hz : 0 ∈ s
    · apply D.map_coord_zero 0
      simp [Finset.piecewise, hz, w, hc]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hj₀ : j ≠ 0 := fun h => hz (h ▸ hj)
      let t := s.piecewise w v
      have ht₀ : t 0 = v 0 := by simp [t, hz]
      have htj : t j = c j • v 0 := by simp [t, hj, w]
      change D t = 0
      calc
        D t = D (Function.update t j (c j • t 0)) := by
          rw [ht₀, ← htj, Function.update_eq_self]
        _ = 0 := by rw [D.map_update_smul, D.map_update_self t hj₀, smul_zero]
  · simp

/-- In the pullback of the sphere area by radial normalization, terms
of the derivative parallel to the radial vector vanish by alternation. -/
theorem radial_area_coefficient {q : ℕ} (x : Euclidean (q+1))
    (h : x ⬝ᵥ x ≠ 0) (v : Fin q → Euclidean (q+1)) :
    let r : Euclidean (q+1) → ℝ := fun y => (Real.sqrt (y ⬝ᵥ y))⁻¹
    let ρ : Euclidean (q+1) → Euclidean (q+1) := fun y => r y • y
    let D := (Pi.basisFun ℝ (Fin (q+1))).det
    D (Fin.cons (ρ x) (fun i => fderiv ℝ ρ x (v i))) =
      r x ^ (q+1) * D (Fin.cons x v) := by
  dsimp only
  let r : Euclidean (q+1) → ℝ := fun y => (Real.sqrt (y ⬝ᵥ y))⁻¹
  let D := (Pi.basisFun ℝ (Fin (q+1))).det
  change D (Fin.cons (r x • x) (fun i =>
    fderiv ℝ (fun y : Euclidean (q+1) => r y • y) x (v i))) =
    r x ^ (q+1) * D (Fin.cons x v)
  have hs : 0 < x ⬝ᵥ x := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    exact lt_of_le_of_ne hnn (Ne.symm h)
  have hd : DifferentiableAt ℝ (fun y : Euclidean (q+1) => y ⬝ᵥ y) x := by
    unfold dotProduct
    fun_prop
  have hr : DifferentiableAt ℝ r x :=
    (hd.sqrt h).inv (Real.sqrt_pos.mpr hs).ne'
  have hder (z : Euclidean (q+1)) :
      fderiv ℝ (fun y : Euclidean (q+1) => r y • y) x z =
        r x • z + (fderiv ℝ r x z) • x := by
    have hh : HasFDerivAt (fun y : Euclidean (q+1) => r y • y)
        (r x • ContinuousLinearMap.id ℝ (Euclidean (q+1)) + (fderiv ℝ r x).smulRight x) x :=
      hr.hasFDerivAt.smul (hasFDerivAt_id x)
    rw [hh.fderiv]
    rfl
  let w : Fin (q+1) → Euclidean (q+1) := fun i => r x • Fin.cons (α := fun _ => Euclidean (q+1)) x v i
  let c : Fin (q+1) → ℝ := Fin.cons 0 (fun j => fderiv ℝ r x (v j) / r x)
  have hw : w 0 = r x • x := rfl
  have hr₀ : r x ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
  calc
    _ = D (fun i => w i + c i • w 0) := by
      apply congrArg D
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [c, hw]
      · simp only [w, c, Fin.cons_succ, hder, hw, smul_smul, div_mul_cancel₀ _ hr₀]
    _ = D w := radial_column_add D w c rfl
    _ = _ := by rw [show D w = _ from D.map_smul_univ (fun _ => r x) (Fin.cons x v)]
                simp [smul_eq_mul]

/-- The radial field whose flux is the pullback of the sphere area
has zero divergence away from the origin in dimension (2m). -/
theorem radial_flux_divergence {m : ℕ} (hm : 0 < m) (x : Euclidean (2*m))
    (hx : x ⬝ᵥ x ≠ 0) :
    let X : Euclidean (2*m) → Euclidean (2*m) :=
      fun y => ((y ⬝ᵥ y)^m)⁻¹ • y
    ∑ i : Fin (2*m), fderiv ℝ X x (Pi.single i 1) i = 0 := by
  let s := x ⬝ᵥ x
  let L : Euclidean (2*m) →L[ℝ] ℝ :=
    ∑ i : Fin (2*m), (2 * x i) • ContinuousLinearMap.proj i
  have hL : HasFDerivAt (fun y : Euclidean (2*m) => y ⬝ᵥ y) L x := by
    unfold dotProduct
    apply HasFDerivAt.fun_sum
    intro i hi
    let P : Euclidean (2*m) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine ((P.hasFDerivAt (x := x)).fun_mul P.hasFDerivAt).congr_fderiv ?_
    ext y
    change x i * y i + x i * y i = (2 * x i) * y i
    ring
  let b : ℝ := -(m * s^(m-1)) / (s^m)^2
  have hb : HasDerivAt (fun t : ℝ => (t^m)⁻¹) b s :=
    (hasDerivAt_pow m s).inv (pow_ne_zero _ hx)
  have hc : HasFDerivAt (fun y : Euclidean (2*m) => ((y ⬝ᵥ y)^m)⁻¹) (b • L) x :=
    show HasFDerivAt ((fun t : ℝ => (t^m)⁻¹) ∘ (fun y => y ⬝ᵥ y)) (b • L) x from
      hb.comp_hasFDerivAt x hL
  have hX : HasFDerivAt (fun y : Euclidean (2*m) => ((y ⬝ᵥ y)^m)⁻¹ • y)
      ((s^m)⁻¹ • ContinuousLinearMap.id ℝ (Euclidean (2*m)) + (b • L).smulRight x) x :=
    hc.smul (hasFDerivAt_id x)
  have ha (i : Fin (2*m)) : L (Pi.single i 1) = 2 * x i := by
    simp [L, Pi.single_apply, mul_ite]
  dsimp only
  rw [hX.fderiv]
  have hdiag (i : Fin (2*m)) :
      (((s^m)⁻¹ • ContinuousLinearMap.id ℝ (Euclidean (2*m)) + (b • L).smulRight x)
        (Pi.single i 1)) i = (s^m)⁻¹ + (2*b) * (x i * x i) := by
    change (s^m)⁻¹ * (Pi.single i 1 : Euclidean (2*m)) i + (b * L (Pi.single i 1)) * x i = _
    rw [Pi.single_eq_same, ha, mul_one]
    ring
  simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (↑(2*m) : ℝ) * (s^m)⁻¹ + (2*b) * s = 0
  have hpow : s^(m-1) * s = s^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  dsimp only [b]
  push_cast
  calc
    _ = (2 * (m : ℝ) * (s^m - s^(m-1)*s)) / (s^m)^2 := by
      field_simp [pow_ne_zero m hx]
      ring
    _ = 0 := by rw [hpow, sub_self, mul_zero, zero_div]

/-- At squared radii less than `ε` the field is zero. At squared
radii greater than `2*ε` it is the radial flux field. -/
def regularizedRadialField (m : ℕ) (ε : ℝ) (x : Euclidean (2*m)) : Euclidean (2*m) :=
  Real.smoothTransition ((x ⬝ᵥ x - ε) / ε) • (((x ⬝ᵥ x)^m)⁻¹ • x)

theorem regularizedRadialField_eq {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Euclidean (2*m)} (hx : 2*ε ≤ x ⬝ᵥ x) :
    regularizedRadialField m ε x = ((x ⬝ᵥ x)^m)⁻¹ • x := by
  rw [regularizedRadialField, Real.smoothTransition.one_of_one_le, one_smul]
  exact (le_div_iff₀ hε).mpr (by linarith)

private theorem squared_radius_smooth (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclidean d => x ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

theorem regularizedRadialField_smooth (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedRadialField m ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ⬝ᵥ x = 0
  · have hlt : ∀ᶠ y in nhds x, y ⬝ᵥ y < ε := by
      apply (squared_radius_smooth (2*m)).continuous.continuousAt.eventually_lt
        continuousAt_const
      simpa [hx] using hε
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hlt] with y hy
    rw [regularizedRadialField, Real.smoothTransition.zero_of_nonpos, zero_smul]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hε.le
  · let r : Euclidean (2*m) → ℝ := fun y => y ⬝ᵥ y
    have hr : ContDiffAt ℝ (⊤ : ℕ∞) r x := (squared_radius_smooth _).contDiffAt
    have hcut : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => Real.smoothTransition ((r y - ε) / ε)) x :=
      Real.smoothTransition.contDiffAt.comp x ((hr.sub contDiffAt_const).div_const ε)
    exact hcut.smul (((hr.pow m).inv (pow_ne_zero _ hx)).smul contDiffAt_id)

theorem regularizedRadialField_divergence_zero {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) {x : Euclidean (2*m)} (hx : 2*ε < x ⬝ᵥ x) :
    ∑ i : Fin (2*m), fderiv ℝ (regularizedRadialField m ε) x (Pi.single i 1) i = 0 := by
  have hnear : ∀ᶠ y in nhds x, 2*ε < y ⬝ᵥ y :=
    continuousAt_const.eventually_lt
      (squared_radius_smooth (2*m)).continuous.continuousAt hx
  have hEq : regularizedRadialField m ε =ᶠ[nhds x]
      (fun y => ((y ⬝ᵥ y)^m)⁻¹ • y) := by
    filter_upwards [hnear] with y hy using regularizedRadialField_eq hε hy.le
  rw [hEq.fderiv_eq]
  exact radial_flux_divergence hm x (ne_of_gt (by linarith))

/-- Any neighborhood of zero contains a sublevel of the Euclidean
squared radius, with positive level strictly less than one. -/
theorem exists_small_squared_ball {d : ℕ} {U : Set (Euclidean d)} (hU : U ∈ nhds 0) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε < 1 ∧ {x : Euclidean d | x ⬝ᵥ x ≤ 2*ε} ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrd : r < δ := (min_le_left ..).trans_lt (by linarith)
  have hr1 : r ≤ 1/2 := min_le_right ..
  refine ⟨r^2/2, by positivity, ?_, ?_⟩
  · nlinarith
  · intro x hx
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_) hrd
    have hi : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    change x ⬝ᵥ x ≤ 2 * (r^2 / 2) at hx
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]
    nlinarith

/-- The integral of the cutoff divergence is the same on both domains
whenever both contain the entire cutoff region. -/
theorem regularized_divergence_set_eq {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    {S T : Set (Euclidean (2*m))} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : {x : Euclidean (2*m) | x ⬝ᵥ x ≤ 2*ε} ⊆ S)
    (ht : {x : Euclidean (2*m) | x ⬝ᵥ x ≤ 2*ε} ⊆ T) :
    (∫ x in S, SmoothManifolds.ClassicalData.divergenceWithin univ (regularizedRadialField m ε) x) =
      ∫ x in T, SmoothManifolds.ClassicalData.divergenceWithin univ (regularizedRadialField m ε) x := by
  let K : Set (Euclidean (2*m)) := {x | x ⬝ᵥ x ≤ 2*ε}
  let f := SmoothManifolds.ClassicalData.divergenceWithin univ (regularizedRadialField m ε)
  have hz (x : Euclidean (2*m)) (hx : x ∉ K) : f x = 0 := by
    unfold f SmoothManifolds.ClassicalData.divergenceWithin SmoothManifolds.ClassicalData.partialWithin
    rw [fderivWithin_univ]
    apply regularizedRadialField_divergence_zero hm hε
    exact lt_of_not_ge hx
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hs fun x hx => hz x hx.2).trans
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT ht fun x hx => hz x hx.2).symm

open SmoothManifolds.ClassicalData (divergenceWithin fluxForm)
open SmoothManifolds.LocalStokesData (CoordinateForm)
open SmoothManifolds.AmbientSimplexData (faceCoefficient)
open Specs.Geo0702.Euler.SphereNormalization (closedUnitBall unitSphere)

/-- The integral of the Euclidean radial flux, with the angular
coefficient and the outward face signs, is one on an enclosing simplex. -/
theorem normalized_affine_radial_flux (k : ℕ)
    (A : Euclidean (2*(k+1)) ≃ᴬ[ℝ] Euclidean (2*(k+1)))
    (hA : 0 < LinearMap.det A.toContinuousAffineMap.contLinear.toLinearMap)
    (hz : ∀ j, 0 < simplexBarycentric (A.symm 0) j) :
    let q := 2*k+1
    let X₀ : Euclidean (q+1) → Euclidean (q+1) :=
      fun x => ((x ⬝ᵥ x)^(k+1))⁻¹ • x
    let α₀ : CoordinateForm (q+1) q := fun x =>
      (fluxForm X₀ (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
    Specs.Geo0702.Euler.AngularForm.angularCoefficient (k+1) *
      (∑ j : Fin (q+2), (-1 : ℝ)^j.val * ∫ y in simplexSet q, faceCoefficient α₀ j y) = 1 := by
  dsimp only
  let m := k+1
  let q := 2*k+1
  let V : Set (Euclidean (q+1)) := ⋂ j : Fin (q+2),
    {x | 0 < simplexBarycentric (A.symm x) j}
  have hV : IsOpen V := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp
      ((SmoothManifolds.CornerExamples.contDiff_barycentric (q+1)).continuous.comp
        A.symm.continuous))
  obtain ⟨ε, hε, hε₁, hsmall⟩ := exists_small_squared_ball
    (hV.mem_nhds (mem_iInter.mpr hz))
  let X := regularizedRadialField m ε
  let X₀ : Euclidean (q+1) → Euclidean (q+1) := fun x => ((x ⬝ᵥ x)^m)⁻¹ • x
  let α : CoordinateForm (q+1) q := fun x =>
    (fluxForm X (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
  let α₀ : CoordinateForm (q+1) q := fun x =>
    (fluxForm X₀ (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
  have hface (j : Fin (q+2)) (y : Euclidean q) :
      2*ε < (A (faceAmbient j y)) ⬝ᵥ (A (faceAmbient j y)) := by
    by_contra! hn
    have hp := mem_iInter.mp (hsmall hn) j
    simp at hp
  have hcoef (j : Fin (q+2)) : faceCoefficient α j = faceCoefficient α₀ j := by
    funext y
    have hxy : X (A (faceAmbient j y)) = X₀ (A (faceAmbient j y)) :=
      regularizedRadialField_eq hε (hface j y).le
    simp only [faceCoefficient, α, α₀, fluxForm, hxy]
    rfl
  have hflux := affine_simplex_flux A hA X (regularizedRadialField_smooth m hε)
  change (∫ x in A '' simplexSet (q+1), divergenceWithin univ X x) =
    ∑ j : Fin (q+2), (-1 : ℝ)^j.val * ∫ y in simplexSet q, faceCoefficient α j y at hflux
  simp_rw [hcoef] at hflux
  have hinside : {x : Euclidean (q+1) | x ⬝ᵥ x ≤ 2*ε} ⊆ A '' simplexSet (q+1) := by
    intro x hx
    have hp := mem_iInter.mp (hsmall hx)
    exact ⟨A.symm x, ⟨fun j => (hp j.succ).le, sub_nonneg.mp (hp 0).le⟩,
      A.apply_symm_apply x⟩
  have hball : {x : Euclidean (q+1) | x ⬝ᵥ x ≤ 2*ε} ⊆ closedUnitBall (q+1) :=
    fun x hx => le_trans hx hε₁.le
  obtain ⟨T, R, G, β, hT, hR, hS, hβ, _, hnorm⟩ :=
    Geo0702.Euler.SphereNormalization.sphere_area m (by dsimp [m]; omega)
  have hboundary (p : SmoothManifolds.BoundaryData.intrinsicBoundary R) :
      X p.val.val = p.val.val := by
    have hp : p.val.val ∈ unitSphere (q+1) :=
      hS ▸ ⟨p.val, p.property, rfl⟩
    change p.val.val ⬝ᵥ p.val.val = 1 at hp
    have he : X p.val.val = X₀ p.val.val :=
      regularizedRadialField_eq hε (hp.symm ▸ hε₁.le)
    simpa [X₀, hp] using he
  have hint := regularized_divergence_set_eq (m := m) (by dsimp [m]; omega) hε
    ((SmoothManifolds.AmbientSimplexStokes.simplex_isCompact (q+1)).image
      A.continuous).measurableSet hR.1.measurableSet hinside hball
  change _ * (∑ j : Fin (q+2), (-1 : ℝ)^j.val *
    ∫ y in simplexSet q, faceCoefficient α₀ j y) = 1
  rw [← hflux, hint, angularCoefficient_eq]
  exact (congrArg (fun t : ℝ => Specs.Geo0702.Euler.SphereNormalization.angularCoefficient m * t)
    (unit_ball_radial_flux G hT hR β hβ X
      (regularizedRadialField_smooth m hε) hboundary)).trans hnorm

end Radial

section FaceComparison

open SmoothManifolds.ClassicalData (fluxForm divergenceWithin)
open SmoothManifolds.LocalStokesData (CoordinateForm frame)
open SmoothManifolds.AmbientSimplexData (faceCoefficient)
open scoped Matrix

private def radialUnit {d : ℕ} (x : Euclidean d) : Euclidean d :=
  (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

private theorem square_pos {d : ℕ} {x : Euclidean d} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))

private theorem radialUnit_square {d : ℕ} {x : Euclidean d} (hx : x ≠ 0) :
    radialUnit x ⬝ᵥ radialUnit x = 1 := by
  have h := square_pos hx
  have hs := (Real.sqrt_pos.2 h).ne'
  rw [radialUnit, smul_dotProduct, dotProduct_smul]
  let r := Real.sqrt (x ⬝ᵥ x)
  change r⁻¹ * (r⁻¹ * (x ⬝ᵥ x)) = 1
  calc
    _ = r⁻¹ * (r⁻¹ * r^2) :=
      congrArg (fun s => r⁻¹ * (r⁻¹ * s)) (Real.sq_sqrt h.le).symm
    _ = 1 := by field_simp; exact div_self hs

private theorem affine_face_nonzero {q : ℕ}
    (A : Euclidean (q+1) ≃ᴬ[ℝ] Euclidean (q+1))
    (hz : ∀ j, 0 < simplexBarycentric (A.symm 0) j) (j : Fin (q+2)) (y : Euclidean q) :
    A (faceAmbient j y) ≠ 0 := by
  intro h
  have he : A.symm 0 = faceAmbient j y := by rw [← h, A.symm_apply_apply]
  simpa [he] using hz j

private theorem affine_face_smooth {q : ℕ}
    (A : Euclidean (q+1) ≃ᴬ[ℝ] Euclidean (q+1)) (j : Fin (q+2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => A (faceAmbient j y)) := by
  have hdecomp (x : Euclidean (q+1)) : A x = A.toContinuousAffineMap.contLinear x + A 0 := by
    have h := A.toContinuousAffineMap.linear_apply_vsub x 0
    change A.toContinuousAffineMap.contLinear (x - 0) = A x - A 0 at h
    simpa only [sub_zero, sub_add_cancel] using congrArg (fun z => z + A 0) h.symm
  rw [show (fun y => A (faceAmbient j y)) = (fun y =>
    A.toContinuousAffineMap.contLinear (faceAmbient j y) + A 0) from
    funext (fun y => hdecomp (faceAmbient j y))]
  exact (A.toContinuousAffineMap.contLinear.contDiff.comp
    (SmoothManifolds.SmoothSingular.faceAmbient_smooth j)).add contDiff_const

private theorem radial_face_smooth {q : ℕ}
    (A : Euclidean (q+1) ≃ᴬ[ℝ] Euclidean (q+1))
    (hz : ∀ j, 0 < simplexBarycentric (A.symm 0) j) (j : Fin (q+2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => radialUnit (A (faceAmbient j y))) := by
  have hs := (squared_radius_smooth (q+1)).comp (affine_face_smooth A j)
  have hp (y : Euclidean q) := square_pos (affine_face_nonzero A hz j y)
  exact ((hs.sqrt (fun y => (hp y).ne')).inv (fun y => (Real.sqrt_pos.2 (hp y)).ne')).smul
    (affine_face_smooth A j)

private theorem radial_face_coefficient (k : ℕ)
    (A : Euclidean (2*(k+1)) ≃ᴬ[ℝ] Euclidean (2*(k+1)))
    (hz : ∀ j, 0 < simplexBarycentric (A.symm 0) j)
    (j : Fin (2*k+1+2)) (y : Euclidean (2*k+1)) :
    let X : Euclidean (2*(k+1)) → Euclidean (2*(k+1)) :=
      fun x => ((x ⬝ᵥ x)^(k+1))⁻¹ • x
    let α : CoordinateForm (2*(k+1)) (2*k+1) := fun x =>
      (fluxForm X (A x)).compContinuousLinearMap A.toContinuousAffineMap.contLinear
    SmoothManifolds.ClassicalData.volume (2*(k+1))
      (Fin.cons (radialUnit (A (faceAmbient j y)))
        (fun i => fderiv ℝ (fun z => radialUnit (A (faceAmbient j z))) y (frame _ i))) =
      faceCoefficient α j y := by
  dsimp only
  let x := A (faceAmbient j y)
  have hs := square_pos (affine_face_nonzero A hz j y)
  have hd : DifferentiableAt ℝ (@radialUnit (2*(k+1))) x :=
    (((squared_radius_smooth _).differentiable (by simp) x).sqrt hs.ne' |>.inv
      (Real.sqrt_pos.mpr hs).ne').smul differentiableAt_id
  have he (z : Euclidean (2*k+1)) :
      fderiv ℝ (fun z => radialUnit (A (faceAmbient j z))) y z =
        fderiv ℝ radialUnit x (A.toContinuousAffineMap.contLinear
          (fderiv ℝ (faceAmbient j) y z)) := by
    have hf := ((SmoothManifolds.SmoothSingular.faceAmbient_smooth j).differentiable
      (by simp) y).hasFDerivAt
    exact DFunLike.congr_fun
      ((hd.hasFDerivAt.comp y (A.toContinuousAffineMap.hasFDerivAt.comp y hf)).fderiv) z
  simp only [he]
  let V : Fin (2*k+1) → Euclidean (2*(k+1)) := fun i =>
    A.toContinuousAffineMap.contLinear (fderiv ℝ (faceAmbient j) y (frame _ i))
  have hc := radial_area_coefficient x hs.ne' V
  simp only [Pi.basisFun_det] at hc
  change SmoothManifolds.ClassicalData.volume _ (Fin.cons (radialUnit x)
    (fun i => fderiv ℝ radialUnit x (V i))) =
    SmoothManifolds.ClassicalData.volume _ (Fin.cons (((x ⬝ᵥ x)^(k+1))⁻¹ • x) V)
  suffices hfactor : (Real.sqrt (x ⬝ᵥ x))⁻¹ ^ (2*(k+1)) *
      SmoothManifolds.ClassicalData.volume _ (Fin.cons x V) = _ from hc.trans hfactor
  rw [pow_mul _ 2 (k+1), inv_pow, Real.sq_sqrt (show 0 ≤ x ⬝ᵥ x from hs.le)]
  let D := SmoothManifolds.ClassicalData.volume (2*(k+1))
  let c : ℝ := ((x ⬝ᵥ x)^(k+1))⁻¹
  let tuple (z : Euclidean (2*(k+1))) : Fin (2*(k+1)) → Euclidean (2*(k+1)) :=
    Fin.cons z V
  have h := D.map_update_smul (tuple x) (0 : Fin (2*(k+1))) c x
  have hu (z : Euclidean (2*(k+1))) :
      Function.update (tuple x) (0 : Fin (2*(k+1))) z = tuple z := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [tuple]
    · simp [tuple, Fin.succ_ne_zero]
  rw [hu, hu] at h
  rw [inv_pow]
  exact h.symm

end FaceComparison

section Naturality

variable {n l q : ℕ} {a b : ModelKind}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold l b N}

private def simplexPostcompose (f : M → N) (hf : IsSmoothMap S T f)
    (σ : SingularSimplex S q) : SingularSimplex T q :=
  ⟨f ∘ σ.val, SmoothManifolds.SmoothSingular.smooth_postcompose hf σ.property⟩

private theorem integral_pullback (f : M → N) (hf : IsSmoothMap S T f)
    (β : smoothFormValue T q) (σ : SingularSimplex S q) :
    simplexIntegral S (cotangentValue S) (pullbackValue f hf q β).val σ =
      simplexIntegral T (cotangentValue T) β.val (simplexPostcompose f hf σ) :=
  simplexIntegral_postcompose T (cotangentValue T) σ f hf
    (SmoothManifolds.differential S T f hf)
    (SmoothManifolds.differential_spec S T f hf) (simplexPostcompose f hf σ).property β.val

private theorem simplexIntegral_eq_integral_mul (ω : Field S q) (σ : SingularSimplex S q)
    (c : ℝ) (f : Euclidean q → ℝ)
    (h : ∀ x : Simplex q,
      simplexPullback (C := cotangentValue S) ω σ x (SmoothManifolds.LocalStokesData.frame q) =
        c * f x.val) :
    simplexIntegral S (cotangentValue S) ω σ = c * ∫ y in simplexSet q, f y := by
  calc
    _ = ∫ y in simplexSet q, c * f y := by
      apply setIntegral_congr_fun (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact q).measurableSet
      intro y hy
      rw [ambientPullbackCoefficient, dite_eq_left hy]
      exact h ⟨y, hy⟩
    _ = _ := integral_const_mul c f

end Naturality

open Bundle Module
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.MapClassData
open SmoothManifolds.ClassicalData (fluxForm)
open SmoothManifolds.LocalStokesData (CoordinateForm frame)
open SmoothManifolds.AmbientSimplexData (faceCoefficient)
open Specs.Geo0702.Euler.AngularPeriod
open Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularSimplexCoordinates
open Specs.Geo0702.Euler.AngularAffinePeriod
open scoped Matrix

private theorem radial_projection_eq_of_fibre_coordinates
    {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : Geo0702.FrameData.BundleOrientation B)
    (p : M) (e : Basis (Fin (2*m)) ℝ (E p)) (he : IsPositiveOrthonormalBasis g o p e)
    (x : Euclidean ((2*m-1)+1)) (z : Punctured (r := 2*m) (E := E))
    (w : UnitFibre g p) (hz : z.val = fibreTotalInclusion p (fibreVector e x hm))
    (hw : w.val = fibreVector e (radialUnit x) hm) :
    radialProjection g z = radialProjection g (fibreInclusion g p w) := by
  apply Subtype.ext
  apply Subtype.ext
  let normalize (z : TotalSpace (Euclidean (2*m)) E) :
      TotalSpace (Euclidean (2*m)) E :=
    ⟨z.1, (Real.sqrt (g.form z.1 z.2 z.2))⁻¹ • z.2⟩
  change normalize z.val = normalize (fibreInclusion g p w).val
  rw [hz]
  change normalize ⟨p, fibreVector e x hm⟩ = normalize ⟨p, w.val⟩
  change (⟨p, (Real.sqrt (g.form p (fibreVector e x hm) (fibreVector e x hm)))⁻¹ •
    fibreVector e x hm⟩ : TotalSpace (Euclidean (2*m)) E) =
      ⟨p, (Real.sqrt (g.form p w.val w.val))⁻¹ • w.val⟩
  rw [w.property, Real.sqrt_one, inv_one, one_smul, hw, fibreVector_square hm g o p e he]
  exact congrArg (fun v : E p => (⟨p, v⟩ : TotalSpace (Euclidean (2*m)) E))
    ((fibreLinearEquiv hm p e).map_smul _ _).symm

set_option maxHeartbeats 2000000 in
/-- The normalized-face construction and determinant identity suffice to
identify the angular boundary integral with the outward Euclidean flux. -/
theorem affine_simplex_period_of_fibre_area_conditional
    (hSimplex : normalizedSimplexType.{u,v})
    (hCoefficient : normalizedSimplexCoefficientType.{u,v}) :
    affineSimplexPeriodOfFibreAreaType.{u,v} := by
  intro n m a M topoM S ι E addE moduleE topoTotal B hm g o p e he hU ω Ψ R hr ψ hΨ
  let fibreSpace : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  intro Q hi hEmbed hCoord hArea
  cases m with
  | zero => omega
  | succ k =>
    let m := k+1
    let q := 2*k+1
    dsimp only [affineSimplexPeriod]
    intro A hA hz
    let T := angularDomain B hU
    obtain ⟨σ, τ, hσ, hτ⟩ :=
      @affine_simplex_maps n (k+1) a M topoM S ι E addE moduleE topoTotal B hm p e hU A hz
    let Ac : Euclidean (q+1) ≃ᴬ[ℝ] Euclidean (q+1) := A.toContinuousAffineEquiv
    let X : Euclidean (q+1) → Euclidean (q+1) := fun x => ((x ⬝ᵥ x)^m)⁻¹ • x
    let α : CoordinateForm (q+1) q := fun x =>
      (fluxForm X (Ac x)).compContinuousLinearMap Ac.toContinuousAffineMap.contLinear
    have hf (j : Fin (q+2)) : simplexIntegral T (cotangentValue T) Ψ.val (τ j) =
        angularCoefficient m * ∫ y in simplexSet q, faceCoefficient α j y := by
      let F : Euclidean q → Euclidean (q+1) := fun y => radialUnit (Ac (faceAmbient j y))
      have hF : ContDiff ℝ (⊤ : ℕ∞) F := radial_face_smooth Ac hz j
      have hUnit (y : Simplex q) : F y.val ⬝ᵥ F y.val = 1 :=
        radialUnit_square (affine_face_nonzero Ac hz j y.val)
      have hNorm : ∃ σ' : SingularSimplex Q q,
          ∀ y, (σ'.val y).val = fibreVector e (F y.val) hm :=
        @hSimplex n (k+1) a M topoM S ι E addE moduleE topoTotal B q
          hm g o p e he hU Q hEmbed F hF hUnit
      obtain ⟨σ', hσ'⟩ := hNorm
      have hRadial (y : Simplex q) : radialProjection g ((τ j).val y) =
          radialProjection g (fibreInclusion g p (σ'.val y)) :=
        radial_projection_eq_of_fibre_coordinates hm g o p e he (Ac (faceAmbient j y.val))
          ((τ j).val y) (σ'.val y) ((hτ j y).trans (hσ (face j y))) (hσ' y)
      have hPost : simplexPostcompose (radialProjection g) hr (τ j) =
          simplexPostcompose (radialProjection g) hr
            (simplexPostcompose (fibreInclusion g p) hi σ') :=
        Subtype.ext (funext hRadial)
      let angular (s : SingularSimplex T q) (β : smoothFormValue T q) :=
        simplexIntegral T (cotangentValue T) β.val s
      let sphere (s : SingularSimplex R q) :=
        simplexIntegral R (cotangentValue R) ψ.val s
      have hpull (s : SingularSimplex T q) :
          angular s Ψ = sphere (simplexPostcompose (radialProjection g) hr s) :=
        (congrArg (angular s) hΨ).trans (integral_pullback (radialProjection g) hr ψ s)
      let included := simplexPostcompose (fibreInclusion g p) hi σ'
      calc
        _ = sphere (simplexPostcompose (radialProjection g) hr (τ j)) := hpull (τ j)
        _ = sphere (simplexPostcompose (radialProjection g) hr included) := congrArg sphere hPost
        _ = angular included Ψ := (hpull included).symm
        _ = simplexIntegral Q (cotangentValue Q)
            (pullbackValue (fibreInclusion g p) hi q Ψ).val σ' :=
          (integral_pullback (fibreInclusion g p) hi Ψ σ').symm
        _ = _ := simplexIntegral_eq_integral_mul _ σ' (angularCoefficient m)
          (faceCoefficient α j) (fun y =>
            (@hCoefficient n (k+1) a M topoM S ι E addE moduleE topoTotal B q
              hm g p e hU Q hi Ψ hCoord hArea σ' F hF hσ' y (frame q)).trans
              (congrArg (angularCoefficient m * ·) (radial_face_coefficient k Ac hz j y.val)))
    have hsum : (∑ j : Fin (q+2), (-1 : ℝ)^j.val *
        simplexIntegral T (cotangentValue T) Ψ.val (τ j)) = 1 := by
      calc
        _ = ∑ j : Fin (q+2), angularCoefficient m *
            ((-1 : ℝ)^j.val * ∫ y in simplexSet q, faceCoefficient α j y) :=
          Finset.sum_congr rfl (fun j _ =>
            (congrArg (((-1 : ℝ)^j.val) * ·) (hf j)).trans (mul_left_comm _ _ _))
        _ = _ := (Finset.mul_sum ..).symm.trans (normalized_affine_radial_flux k Ac hA hz)
    refine ⟨σ, τ, hσ, hτ, ?_⟩
    have hb := simplexIntegral_cast_pullback_zero (by omega : 2*m = q+1)
      (by omega : 0 < 2*m) σ Bundle.TotalSpace.proj B.projection_smooth p
      (fun x => congrArg Bundle.TotalSpace.proj (hσ x)) ω
    exact ⟨hb, hsum, (congrArg₂ (fun b s : ℝ => b - (-s)) hb hsum).trans (by norm_num)⟩

end Geo0702.Euler.AngularAffinePeriod

universe v8_closure_7024a5ac2ad378c3_u0 v8_closure_7024a5ac2ad378c3_u1
theorem _root_.«Geo0702».«Euler».«AngularAffinePeriod».«affine_simplex_period_of_fibre_area» : _root_.«Specs».«Geo0702».«Euler».«AngularAffinePeriod».«affineSimplexPeriodOfFibreAreaType».{v8_closure_7024a5ac2ad378c3_u0, v8_closure_7024a5ac2ad378c3_u1} :=
  @_root_.«Geo0702».«Euler».«AngularAffinePeriod».«affine_simplex_period_of_fibre_area_conditional».{v8_closure_7024a5ac2ad378c3_u0, v8_closure_7024a5ac2ad378c3_u1} (@_root_.«Geo0702».«Euler».«AngularSimplexCoordinates».«normalized_simplex».{v8_closure_7024a5ac2ad378c3_u0, v8_closure_7024a5ac2ad378c3_u1}) (@_root_.«Geo0702».«Euler».«AngularSimplexCoordinates».«normalized_simplex_coefficient».{v8_closure_7024a5ac2ad378c3_u0, v8_closure_7024a5ac2ad378c3_u1})
