import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.C0519
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerNumber
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.EmbeddedBoundary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geo0702.Euler.C0519

open Set SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.OrientationData
open SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData
open P202Specs.EulerPoincare (topologicalEuler)
open Geo0702.FrameData (BundleOrientation)
open Geo0702.ThomData.Spec (IsTangentThomClass ofSmoothBundle bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Relative CoefficientMaps absoluteCoefficientMap)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Euler.C0519
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.DeRhamBridge (calculus comparisonValue)
open Specs.Geo0702.Euler.EulerClassComparison (eulerClassComparisonType)
open Specs.Geo0702.Euler.EulerNumber (eulerNumberType)
open Specs.Geo0702.Euler.ExteriorCalculus (integrateValue deRhamClassValue deRhamPullbackValue)
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)

universe u

private theorem determinant_coordinates_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (K : SmoothManifolds.TangentBundleData.FiberCoordinates S)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) (p : c.source)
    (v : DeterminantLine S p.val) :
    determinantCoordinates K c hc p v =
      exteriorPower.map n (K.equiv c hc p.val p.property).toLinearMap v := by
  unfold determinantCoordinates
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem positive_in_chart_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (K : SmoothManifolds.TangentBundleData.FiberCoordinates S)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) (p : c.source)
    (r : DeterminantRay S p.val) (v : Fin n → TangentSpace S p.val) :
    IsPositive (Module.Ray.map (determinantCoordinates K c hc p) r)
      (exteriorPower.ιMulti ℝ n (fun j => (K.equiv c hc p.val p.property) (v j))) ↔
      IsPositive r (exteriorPower.ιMulti ℝ n v) := by
  have h := SmoothManifolds.BoundaryOrientations.positive_map_iff
    (determinantCoordinates K c hc p) r (exteriorPower.ιMulti ℝ n v)
  rw [determinant_coordinates_apply (S := S) K c hc p, exteriorPower.map_apply_ιMulti] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- The bundle orientation induced by the manifold's determinant rays admits
positive smooth local frames in the actual tangent bundle. -/
theorem tangent_bundle_orientation {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (hn : 0 < n) (o : Orientation S) :
    ∃ b : BundleOrientation (tangentBundle S), MatchesOrientation o b := by
  let B := tangentBundle S
  let T := tangentStructure S
  let R := tangentRealization S
  let K := T.fiberCoordinates
  let (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
    SmoothManifolds.ConstantRankBundles.finite_fiber B p
  have hdim (p : M) : Module.finrank ℝ (TangentSpace S p) = n :=
    SmoothManifolds.ConstantRankBundles.finrank_fiber B p
  have hf (p : M) : ∃ a : _root_.Orientation ℝ (TangentSpace S p) (Fin n),
      ∀ e : Module.Basis (Fin n) ℝ (TangentSpace S p),
        Module.Basis.orientation (R := ℝ) (M := TangentSpace S p) (ι := Fin n) e = a ↔
          IsPositive (o.val p)
          (exteriorPower.ιMulti ℝ n (fun j => e j)) := by
    obtain ⟨a, ha, _⟩ := SmoothManifolds.EmbeddedBoundaryResults.determinant_duality.{u,u}
      (V := TangentSpace S p) (W := TangentSpace S p)
      n (hdim p) (LinearEquiv.refl ℝ (TangentSpace S p)) (o.val p)
    exact ⟨a, fun e => ha e⟩
  let fiber := fun p => (hf p).choose
  have hFiber (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) :
      Module.Basis.orientation (R := ℝ) (M := TangentSpace S p) (ι := Fin n) e = fiber p ↔
        IsPositive (o.val p) (exteriorPower.ιMulti ℝ n e) :=
    (hf p).choose_spec e
  refine ⟨⟨fiber, ?_⟩, hFiber⟩
  intro p
  obtain ⟨c, hc⟩ := B.covers p
  have hp : p ∈ c.val.source := R.baseSet c ▸ hc
  let p₀ : c.val.source := ⟨p, hp⟩
  let r := fun x : c.val.source =>
    Module.Ray.map (determinantCoordinates K c.val c.property x) (o.val x.val)
  have hr : IsLocallyConstant r := o.property K c.val c.property
  obtain ⟨V, hV, hpV, hconst⟩ := hr.exists_open p₀
  let U : Set M := Subtype.val '' V
  have hU : IsOpen U := c.val.open_source.isOpenMap_subtype_val V hV
  have hsub : U ⊆ B.baseSet c := by
    rintro _ ⟨x, _, rfl⟩
    exact (R.baseSet c).symm ▸ x.property
  let E := K.equiv c.val c.property p hp
  obtain ⟨a, ha, _⟩ := SmoothManifolds.EmbeddedBoundaryResults.determinant_duality.{u,0}
    (V := TangentSpace S p) (W := Euclidean n) n (hdim p) E (o.val p)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f := a.someBasis (by simp [Euclidean])
  let L : Euclidean n ≃ₗ[ℝ] Euclidean n := f.equivFun.symm
  obtain ⟨b, hb⟩ := SmoothManifolds.ConstantRankBundles.localFrame_of_coordinates
    B c U hU hsub (fun _ => L.toContinuousLinearEquiv)
    (fun x => SmoothManifolds.FrameData.VectorSmoothAt.const _ _ x)
  refine ⟨U, hU, ⟨p₀, hpV, rfl⟩, b, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := x.property
  have hxc : x.val ∈ c.val.source := hxy ▸ y.property
  let x₀ : c.val.source := ⟨x.val, hxc⟩
  have hry : r x₀ = r p₀ := (congrArg r (Subtype.ext hxy)).symm.trans (hconst y hy)
  have hcoord : B.fiberCoordinates c x.val (hsub x.property) =
      K.equiv c.val c.property x.val hxc := by
    apply LinearEquiv.ext
    intro v
    exact R.coordinates c x.val hxc v
  have hbx (j : Fin n) :
      (K.equiv c.val c.property x.val hxc) (b.basis x j) = f j := by
    rw [hb x, hcoord]
    change (K.equiv c.val c.property x.val hxc)
      ((K.equiv c.val c.property x.val hxc).symm (L ((Pi.basisFun ℝ (Fin n)) j))) = _
    simp [L]
  have hpos := (ha f).mp (Orientation.someBasis_orientation _ _)
  have htransport (z : c.val.source) (v : Fin n → TangentSpace S z.val) :
      IsPositive (r z) (exteriorPower.ιMulti ℝ n (fun j =>
        (K.equiv c.val c.property z.val z.property) (v j))) ↔
      IsPositive (o.val z.val) (exteriorPower.ιMulti ℝ n v) := by
    exact positive_in_chart_iff (n := n) (M := M) (S := S)
      K c.val c.property z (o.val z.val) v
  have hcoordinates₀ : (fun j : Fin n =>
      (K.equiv c.val c.property p₀.val p₀.property) (E.symm (f j))) = ⇑f :=
    funext (fun j => E.apply_symm_apply (f j))
  have hpos₀ : IsPositive (r p₀) (exteriorPower.ιMulti ℝ n f) := by
    have hpFrame := (htransport p₀ (fun j => E.symm (f j))).mpr hpos
    rw [hcoordinates₀] at hpFrame
    exact hpFrame
  apply (hFiber x.val (b.basis x)).mpr
  apply (htransport x₀ (b.basis x)).mp
  have hcoordinates : (fun j : Fin n =>
      (K.equiv c.val c.property x₀.val x₀.property) (b.basis x j)) = ⇑f :=
    funext hbx
  rw [hcoordinates, hry]
  exact hpos₀

section PfaffianForms

open SmoothManifolds.BundleMetricData (SmoothFiberMetric)
open Specs.Geo0702.Euler.ExteriorCalculus (smoothFormValue pullbackValue exteriorDerivativeValue)
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)
open Geo0702.Euler.EulerFrameComparison (ambientField ambientField_pullback)

universe w

/-- The positive orthonormal frame formulas determine the smooth Euler form. -/
theorem pfaffian_form_eq {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type w} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (b : BundleOrientation B)
    (C : Connection B) (hC : Geo0702.BundleData.IsMetricCompatible C g.form)
    {ω η : smoothFormValue S (2*m)}
    (hω : IsEulerForm hm g b C hC ω) (hη : IsEulerForm hm g b C hC η) : ω = η := by
  apply Subtype.ext
  funext p
  obtain ⟨i, hp⟩ := Geo0702.Euler.EulerGlobalAssembly.positiveDomain_cover g b p
  let O := frameDomainValue S i.1 i.1.isOpen
  have hLoc : pullbackValue Subtype.val O.smooth_inclusion (2*m) ω =
      pullbackValue Subtype.val O.smooth_inclusion (2*m) η :=
    (hω i.1 i.1.isOpen i.2.val i.2.property).trans
      (hη i.1 i.1.isOpen i.2.val i.2.property).symm
  have hField := congrArg (ambientField O) hLoc
  rw [ambientField_pullback, ambientField_pullback] at hField
  exact congrFun hField ⟨p, hp⟩

/-- A form specified by the positive orthonormal frame formulas is closed. -/
theorem pfaffian_form_closed {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type w} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (b : BundleOrientation B)
    (C : Connection B) (hC : Geo0702.BundleData.IsMetricCompatible C g.form)
    {ω : smoothFormValue S (2*m)} (hω : IsEulerForm hm g b C hC ω) :
    exteriorDerivativeValue S (2*m) ω = 0 := by
  obtain ⟨η, hη, _⟩ :=
    Geo0702.Euler.EulerGlobalAssembly.globalEuler.{u,w} (B := B) hm g b C hC
  exact (congrArg (exteriorDerivativeValue S (2*m))
    (pfaffian_form_eq hm g b C hC hω hη.1)).trans hη.2

end PfaffianForms

/-- The normalized Levi–Civita Pfaffian exists as a unique closed form. -/
theorem leviCivita_pfaffian_exists_unique {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M} (hm : 0 < m) (g : RiemannianMetric S)
    (b : BundleOrientation (tangentBundle S)) :
    ∃! ω : (calculus S).closed (2*m),
      IsEulerForm hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g) ω.val := by
  obtain ⟨ω, hω, hUnique⟩ :=
    Geo0702.Euler.EulerGlobalAssembly.globalEuler.{u,u} (B := tangentBundle S)
      hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g)
  refine ⟨⟨ω, hω.2⟩, hω.1, ?_⟩
  intro η hη
  exact Subtype.ext (hUnique η.val ⟨hη, η.property⟩)

section RelativeClass

open CategoryTheory
open P202Specs.CohomologyPairs (ordinaryCohomologyFunctor)
open P202Specs.SmoothSingularComparison (underlyingMap)
open Geo0702.ThomData.Spec (zeroSection)
open Geo0702.Cohomology.Spec (Absolute forgetRelative relativeCoefficientMap)

universe v

/-- If forgetting support in a relative class gives the pullback of a base
class by the bundle projection, the zero-section Euler class is that base
class. This uses the actual total space and its zero section. -/
theorem euler_class_of_projected_class {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E)
    (c : Absolute ℝ (TopCat.of M) (d : ℤ))
    (t : Relative ℝ (bundlePair (ofSmoothBundle B)) (d : ℤ))
    (ht : forgetRelative ℝ (bundlePair (ofSmoothBundle B)) (d : ℤ) t =
      Geo0702.Cohomology.Spec.pullback ℝ (underlyingMap B.totalManifold S Bundle.TotalSpace.proj B.projection_smooth)
        (d : ℤ) c) :
    eulerClass ℝ (ofSmoothBundle B) t = c := by
  let π := underlyingMap B.totalManifold S Bundle.TotalSpace.proj B.projection_smooth
  have hsection : zeroSection (ofSmoothBundle B) ≫ π = 𝟙 (TopCat.of M) := by
    apply TopCat.ext
    intro p
    rfl
  rw [eulerClass, ht]
  let H := ordinaryCohomologyFunctor.{0,0,u} ℝ ℝ (d : ℤ)
  change (H.map π.op ≫ H.map (zeroSection (ofSmoothBundle B)).op) c = c
  rw [← H.map_comp, ← op_comp, hsection, op_id, H.map_id]
  rfl

set_option maxHeartbeats 2500000 in
/-- A relative representative whose absolute class is the projected base
form computes the base class by restriction to the zero section. -/
theorem euler_class_of_relative_form {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E) (ω : (calculus S).closed d)
    (t : Relative ℝ (bundlePair (ofSmoothBundle B)) (d : ℤ))
    (ht : forgetRelative ℝ (bundlePair (ofSmoothBundle B)) (d : ℤ) t =
      comparisonValue B.totalManifold d
        (deRhamPullbackValue Bundle.TotalSpace.proj B.projection_smooth (d : ℤ)
          (deRhamClassValue S d ω))) :
    comparisonValue S d (deRhamClassValue S d ω) = eulerClass ℝ (ofSmoothBundle B) t := by
  let π : Bundle.TotalSpace (Euclidean d) E → M := Bundle.TotalSpace.proj
  let x := deRhamClassValue S d ω
  have hNat := Geo0702.Euler.DeRhamBridge.naturality
    (S := B.totalManifold) (T := S) π B.projection_smooth d x
  exact (euler_class_of_projected_class (S := S) B (comparisonValue S d x) t
    (ht.trans hNat)).symm

open private euler_coefficientExtension from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

/-- The zero-section class of the real extension of an integral relative
class agrees with extension of its integral zero-section class. -/
theorem comparison_of_integral_relative_class {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E) (ω : (calculus S).closed d)
    (F : CoefficientMaps.{0,u} (Int.castAddHom ℝ))
    (t : Relative ℤ (bundlePair (ofSmoothBundle B)) (d : ℤ))
    (ht : forgetRelative ℝ (bundlePair (ofSmoothBundle B)) (d : ℤ)
        (relativeCoefficientMap (Int.castAddHom ℝ) F (bundlePair (ofSmoothBundle B)) (d : ℤ) t) =
      comparisonValue B.totalManifold d
        (deRhamPullbackValue (S := B.totalManifold) (T := S)
          Bundle.TotalSpace.proj B.projection_smooth (d : ℤ) (deRhamClassValue S d ω))) :
    comparisonValue S d (deRhamClassValue S d ω) =
      absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M) (d : ℤ)
        (eulerClass ℤ (ofSmoothBundle B) t) := by
  let tReal := relativeCoefficientMap (Int.castAddHom ℝ) F
    (bundlePair (ofSmoothBundle B)) (d : ℤ) t
  have hClass := euler_class_of_relative_form (S := S) B ω tReal ht
  exact hClass.trans (euler_coefficientExtension (ofSmoothBundle B) F t)

end RelativeClass

/-- The class identity needed by the Euler-number evaluation on a closed
manifold, specialized to its Levi–Civita connection and tangent Thom class. -/
def tangentPfaffianClassType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S)
    (_ : Geo0702.IsClosedManifold S)
    (b : BundleOrientation (tangentBundle S)), MatchesOrientation o b →
    let A := ofSmoothBundle (tangentBundle S)
    ∀ (t : Relative ℤ (bundlePair A) (Int.ofNat (2*m))),
      IsTangentThomClass ℤ S (by omega) o t →
      ∀ (F : CoefficientMaps.{0,u} (Int.castAddHom ℝ))
        (ω : (calculus S).closed (2*m)),
        IsEulerForm hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g) ω.val →
        comparisonValue S (2*m) (deRhamClassValue S (2*m) ω) =
          absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M)
            (Int.ofNat (2*m)) (eulerClass ℤ A t)

/-- Euler-number evaluation on the whole closed manifold, given the
identification of the Pfaffian class with the real Euler class. -/
theorem integral_of_tangent_pfaffian_class (hNumber : eulerNumberType.{u})
    (hClass : tangentPfaffianClassType.{u}) : chernGaussBonnetType.{u} := by
  intro m M _ S hm g o hClosed
  rcases hNumber hm g o hClosed with
    ⟨⟨t, ht, _⟩, hQ, P₀, P, hP, hId, hΔ, I, ε, h, U₀, U,
      hε, hsource, hdomain, hend, hP₀, hP', hsupp, hU, hPair, hSelf, hEvaluate⟩
  refine ⟨hQ, tangent_bundle_orientation (by omega) o, ?_⟩
  intro b hb
  refine ⟨(leviCivita_pfaffian_exists_unique hm g b).exists, ?_⟩
  intro ω hPf
  obtain ⟨F⟩ := Geo0702.Cohomology.coefficientChange.{0,u} ℤ ℝ (Int.castAddHom ℝ)
  exact (hEvaluate t ht F).2 ω (compact_form_support hClosed ω.val)
    (hClass hm g o hClosed b hb t ht F ω hPf)

/-- Specialize the bundle comparison using the same positive bases in the
tangent and bundle Thom class predicates. -/
theorem tangent_pfaffian_class_of_bundle_comparison
    (hComparison : eulerClassComparisonType.{u,u}) : tangentPfaffianClassType.{u} := by
  intro m M _ S hm g o hClosed b hb A t ht F ω hPf
  have comparison := hComparison (B := tangentBundle S) hm g b
    (leviCivitaConnectionValue g) (leviCivita_metricCompatible g)
  have ht' : Geo0702.ThomData.Spec.HasFiberValues ℤ (ofSmoothBundle (tangentBundle S))
      (fun p e => e.orientation = b.fiber p) t :=
    fun p e he => ht p e ((hb p e).mp he)
  exact comparison.2.2 t ht' F ω hPf

/-- Assembly from the Euler number and the normalized bundle comparison. -/
theorem integral_of_euler_class_comparison (hNumber : eulerNumberType.{u})
    (hComparison : eulerClassComparisonType.{u,u}) : chernGaussBonnetType.{u} :=
  integral_of_tangent_pfaffian_class hNumber
    (tangent_pfaffian_class_of_bundle_comparison hComparison)

/-- On the empty manifold the oriented integral and rational singular Euler
characteristic both vanish. -/
theorem empty_integral_and_euler {n : ℕ} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    {S : SmoothManifold n .euclidean M} (o : Orientation S) :
    ∃ hQ : P202Specs.EulerPoincare.HomologyFiniteType ℚ M,
      topologicalEuler M hQ = 0 ∧
      ∀ (ω : Specs.Geo0702.Euler.ExteriorCalculus.smoothFormValue S n)
        (hω : IsCompact (sectionSupport ω.val)), integrateValue o ω hω = 0 := by
  obtain ⟨hQ, hEuler⟩ := P202.Homology.EulerPoincare.emptyFormula M
  refine ⟨hQ, hEuler, ?_⟩
  intro ω hω
  exact Geo06.OrientedIntegration.empty_integral S o _
    (Geo06.OrientedIntegration.integral_spec o) _

set_option maxHeartbeats 2400000 in
/-- C05.19 on an empty manifold, with the same curvature form and two
vanishing terms. -/
theorem chern_gauss_bonnet_empty {m : ℕ} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    {S : SmoothManifold (2*m) .euclidean M} (hm : 0 < m) (g : RiemannianMetric S)
    (o : Orientation S) (hClosed : Geo0702.IsClosedManifold S) :
    ∃ hQ : P202Specs.EulerPoincare.HomologyFiniteType ℚ M,
      topologicalEuler M hQ = 0 ∧
      (∃ b : BundleOrientation (tangentBundle S), MatchesOrientation o b) ∧
      ∀ (b : BundleOrientation (tangentBundle S)), MatchesOrientation o b →
        let IsPfaffian (ω : (calculus S).closed (2*m)) :=
          IsEulerForm hm g b (leviCivitaConnectionValue g) (leviCivita_metricCompatible g) ω.val
        (∃ ω, IsPfaffian ω) ∧
        ∀ ω, IsPfaffian ω →
          integrateValue o ω.val (compact_form_support hClosed ω.val) =
            (topologicalEuler M hQ : ℝ) := by
  obtain ⟨hQ, hEuler, hIntegral⟩ := empty_integral_and_euler (S := S) o
  refine ⟨hQ, hEuler, tangent_bundle_orientation (by omega) o, ?_⟩
  intro b _
  refine ⟨(leviCivita_pfaffian_exists_unique hm g b).exists, ?_⟩
  intro ω _
  have hEulerReal : (topologicalEuler M hQ : ℝ) = 0 := by
    exact_mod_cast hEuler
  exact (hIntegral ω.val (compact_form_support hClosed ω.val)).trans hEulerReal.symm

/-- The normalized Levi–Civita Pfaffian integrates to the singular Euler
characteristic of a closed oriented even-dimensional manifold. -/
theorem chernGaussBonnet : chernGaussBonnetType.{u} :=
  integral_of_euler_class_comparison
    Geo0702.Euler.EulerNumber.eulerNumber.{u}
    Geo0702.Euler.EulerClassComparison.eulerClassComparison.{u,u}

end Geo0702.Euler.C0519
