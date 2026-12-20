import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianVariation
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.MapClasses
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The angular transgression on the complement of the zero section. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Specs.Geo0702.Euler.AngularForm

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.ExteriorData (evaluate)
open _root_.Geo0702.BundleData (IsMetricCompatible IsParallelSection)
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.PfaffianVariation
open Bundle Module

universe u v

section Carriers

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def nonzeroSet (r : ℕ) (E : M → Type u) [∀ p, Zero (E p)] :
    Set (TotalSpace (Euclidean r) E) := {z | z.2 ≠ 0}

abbrev Punctured := ↥(nonzeroSet r E)

abbrev projection (z : Punctured (r := r) (E := E)) : M := z.val.1

abbrev SphereBundle (g : SmoothFiberMetric B) :=
  {z : Punctured (r := r) (E := E) // g.form z.val.1 z.val.2 z.val.2 = 1}

abbrev UnitFibre (g : SmoothFiberMetric B) (p : M) :=
  {x : E p // g.form p x x = 1}

/-- The fibre topology is induced by the inclusion into the original total space. -/
@[instance_reducible] def fibreTopology (p : M) : TopologicalSpace (E p) :=
  TopologicalSpace.induced (fun x => (⟨p, x⟩ : TotalSpace (Euclidean r) E)) inferInstance

def fibreInclusion (g : SmoothFiberMetric B) (p : M) (x : UnitFibre g p) :
    Punctured (r := r) (E := E) :=
  ⟨⟨p, x.val⟩, by
    change x.val ≠ 0
    intro h
    simpa [h] using x.property⟩

def fibreSphereInclusion (g : SmoothFiberMetric B) (p : M) (x : UnitFibre g p) :
    SphereBundle g := ⟨fibreInclusion g p x, x.property⟩

/-- Squared length uses the actual bundle pairing. -/
def normalizedVector (g : SmoothFiberMetric B) (z : Punctured (r := r) (E := E)) :
    E (projection z) :=
  (Real.sqrt (g.form z.val.1 z.val.2 z.val.2))⁻¹ • z.val.2

def radialProjection (g : SmoothFiberMetric B)
    (z : Punctured (r := r) (E := E)) : SphereBundle g := by
  have h : 0 < g.form z.val.1 z.val.2 z.val.2 := g.positive _ _ z.property
  have hs : Real.sqrt (g.form z.val.1 z.val.2 z.val.2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 h)
  have hsq := Real.sq_sqrt h.le
  have hunit : g.form z.val.1 (normalizedVector g z) (normalizedVector g z) = 1 := by
    simp only [normalizedVector, map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      _ = (Real.sqrt (g.form z.val.1 z.val.2 z.val.2))⁻¹ *
          ((Real.sqrt (g.form z.val.1 z.val.2 z.val.2))⁻¹ *
            (Real.sqrt (g.form z.val.1 z.val.2 z.val.2)) ^ 2) :=
        congrArg (fun q : ℝ => (Real.sqrt (g.form z.val.1 z.val.2 z.val.2))⁻¹ *
          ((Real.sqrt (g.form z.val.1 z.val.2 z.val.2))⁻¹ * q)) hsq.symm
      _ = 1 := by field_simp
  refine ⟨⟨⟨z.val.1, normalizedVector g z⟩, ?_⟩, hunit⟩
  change normalizedVector g z ≠ 0
  intro hzero
  rw [hzero, map_zero] at hunit
  exact zero_ne_one hunit

end Carriers

section Connection

variable {d r : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold d b N} {ι : Type v} {F : N → Type u}
  [∀ z, AddCommGroup (F z)] [∀ z, Module ℝ (F z)]
  [TopologicalSpace (TotalSpace (Euclidean r) F)]
  {P : SmoothVectorBundle T r ι F}

/-- The value of (u,	heta^{mathsf T}-	heta,u^{mathsf T})
on a field and a fibre vector. -/
def correction (g : SmoothFiberMetric P) (D : Connection P) (s : Section P)
    (X : Field T) (z : N) (w : F z) : F z :=
  let θ := (D.cov X s).val z
  g.form z θ w • s.val z - g.form z (s.val z) w • θ

end Connection

section Fibre

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}
  {g : SmoothFiberMetric B}

def angularCoefficient (m : ℕ) : ℝ :=
  ((2 * Real.pi)^m)⁻¹ * (Nat.doubleFactorial (2*m-1) : ℝ) *
    (∫ t in (0 : ℝ)..1, (2*t-t^2)^(m-1))

/-- Coordinates of the unit vector as a function on its sphere fibre. -/
def unitCoordinate {p : M} (e : Basis (Fin (2*m)) ℝ (E p)) (i : Fin (2*m))
    (x : UnitFibre g p) : ℝ := e.repr x.val i

/-- Outward spherical area in a positive orthonormal basis. The first
column is the outward unit vector, and the other columns are tangent vectors. -/
def sphericalArea (hm : 0 < m) {p : M} [TopologicalSpace (E p)]
    (T : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
    (e : Basis (Fin (2*m)) ℝ (E p)) (x : UnitFibre g p)
    (V : Fin (2*m-1) → TangentSpace T x) : ℝ :=
  Matrix.det (Matrix.of fun i j => Fin.cases (unitCoordinate e i x)
    (fun k => scalarDerivative T (unitCoordinate e i) x (V k))
    (Fin.cast (by omega : 2*m = (2*m-1)+1) j))

def fibreAreaType (hm : 0 < m) (o : BundleOrientation B)
    {T : SmoothManifold (n+2*m) (productKind n a (2*m) .euclidean)
      (Punctured (r := 2*m) (E := E))}
    {κ : Type v} [TopologicalSpace (TotalSpace (Euclidean (2*m))
      (fun z : Punctured (r := 2*m) (E := E) => E (projection z)))]
    {P : SmoothVectorBundle T (2*m) κ
      (fun z : Punctured (r := 2*m) (E := E) => E (projection z))}
    (g' : SmoothFiberMetric P) (o' : BundleOrientation P) (D D₁ : Connection P)
    (Ψ : smoothFormValue T (2*m-1)) : Prop :=
  ∀ p : M, letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
    ∃ Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p),
      ∃ hi : IsSmoothMap Q T (fibreInclusion g p),
        IsSmoothEmbedding Q T (fibreInclusion g p) ∧
        ∀ (e : Basis (Fin (2*m)) ℝ (E p)),
          (∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0) →
          e.orientation = o.fiber p →
          (∀ i, SmoothOnBase Q (unitCoordinate e i) Set.univ) ∧
          (∀ (x : UnitFibre g p) (V : Fin (2*m-1) → TangentSpace Q x),
            evaluate (TangentSpace Q x) (2*m-1)
              ((pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val x) V =
                angularCoefficient m * sphericalArea hm Q e x V) ∧
          ∃ (U : Set (Punctured (r := 2*m) (E := E))) (hU : IsOpen U)
            (c : LocalFrame P U hU) (hmem : ∀ x, fibreInclusion g p x ∈ U),
            let T_U := (frameDomainValue T U hU).manifold
            let j : UnitFibre g p → U := fun x => ⟨fibreInclusion g p x, hmem x⟩
            ∃ hj : IsSmoothMap Q T_U j,
              isPositiveOrthonormalValue g' o' c ∧
              (∀ x i, c.basis (j x) i = e i) ∧
              let first : Fin (2*m) := ⟨0, by omega⟩
              let A₀ := connectionMatrixValue D c
              let A₁ := connectionMatrixValue D₁ c
              let Δ : SquareForms T_U (2*m) 1 := A₁ - A₀
              ∀ (x : UnitFibre g p), x.val = e first →
                (∀ i : Fin (2*m), i ≠ first → ∀ v : TangentSpace Q x,
                  evaluate (TangentSpace Q x) 1
                    ((pullbackValue j hj 1 (Δ first i)).val x)
                    (fun _ => v) = scalarDerivative Q (unitCoordinate e i) x v) ∧
                ∀ (t : ℝ) (i k : Fin (2*m)), i ≠ first → k ≠ first →
                  ∀ V : Fin 2 → TangentSpace Q x,
                    evaluate (TangentSpace Q x) 2
                      ((pullbackValue j hj 2
                        (curvatureMatrixValue (affineMatrix A₀ A₁ t) i k)).val x) V =
                      (2*t-t^2) * (scalarDerivative Q (unitCoordinate e i) x (V 0) *
                        scalarDerivative Q (unitCoordinate e k) x (V 1) -
                        scalarDerivative Q (unitCoordinate e i) x (V 1) *
                        scalarDerivative Q (unitCoordinate e k) x (V 0))

end Fibre

/-- The normalized variation integrand, retaining its degree at positive rank. -/
def angularIntegrand {d m : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold d a N} (hm : 0 < m)
    (B : SquareForms T (2*m) 1) (Ω : SquareForms T (2*m) 2) :
    smoothFormValue T (2*m-1) :=
  (m * ((2 * Real.pi)^m)⁻¹ : ℝ) •
    (match m, hm, B, Ω with
    | k+1, _, F, G => transgressionIntegrand (m := k) F G)

/-- The angular form is a transgression for the affine path to the metric
connection preserving the tautological unit section. All total-space and
sphere-bundle geometry in the conclusion uses the given bundle. -/
def angularFormType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form),
    ∃ hU : IsOpen (nonzeroSet (2*m) E),
      let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
      let p : Punctured (r := 2*m) (E := E) → M := projection
      ∃ hp : IsSmoothMap T S p,
        let P := P202.PullbackData.bundle B T p hp
        letI := P.space.topology
        let D := P202.Geometry.PullbackConnections.pullback B p hp P C
        ∃ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
          (s : Section P.space.bundle) (D₁ : Connection P.space.bundle)
          (hD : IsMetricCompatible D g'.form) (hD₁ : IsMetricCompatible D₁ g'.form),
          (∀ z, g'.form z = g.form (projection z)) ∧
          (∀ z, o'.fiber z = o.fiber (projection z)) ∧
          (∀ z, s.val z = normalizedVector g z) ∧
          (∀ X z x y, g'.form z (correction g' D s X z x) y =
            -g'.form z x (correction g' D s X z y)) ∧
          (∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
            correction g' D s X z (f.val z)) ∧
          IsParallelSection D₁ s ∧
          (∀ U hV (e : LocalFrame P.space.bundle U hV),
            isPositiveOrthonormalValue g' o' e →
            pfaffianValue (m := m) (curvatureMatrixValue (connectionMatrixValue D₁ e)) = 0) ∧
          ∃ (ω : smoothFormValue S (2*m)) (Ψ : smoothFormValue T (2*m-1)),
            IsEulerForm hm g o C hC ω ∧
            (∀ U hV (e : LocalFrame P.space.bundle U hV),
              isPositiveOrthonormalValue g' o' e →
              IsPolynomialIntegral (2*m-1) (fun t =>
                let A₀ := connectionMatrixValue D e
                let A₁ := connectionMatrixValue D₁ e
                let Ω := curvatureMatrixValue (affineMatrix A₀ A₁ t)
                angularIntegrand hm (A₁ - A₀) Ω)
                (pullbackValue Subtype.val
                  (frameDomainValue T U hV).smooth_inclusion (2*m-1) Ψ)) ∧
            cast (congrArg (smoothFormValue T) (by omega : (2*m-1)+1 = 2*m))
              (exteriorDerivativeValue T (2*m-1) Ψ) = -pullbackValue p hp (2*m) ω ∧
            (∃ Q : SmoothManifold (n+(2*m-1)) a (SphereBundle g),
              IsSmoothEmbedding Q T Subtype.val ∧
              ∃ hr : IsSmoothMap T Q (radialProjection g),
                ∃ ψ : smoothFormValue Q (2*m-1),
                  Ψ = pullbackValue (radialProjection g) hr (2*m-1) ψ) ∧
            fibreAreaType (g := g) hm o g' o' D D₁ Ψ

end Specs.Geo0702.Euler.AngularForm
