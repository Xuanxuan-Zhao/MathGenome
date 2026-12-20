import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalPairing
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ProductClasses

/-! The expansion of the normalized diagonal class in any degreewise real
cohomology basis. The bases are expressed in de Rham cohomology through the
degreewise comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalExpansion

open scoped DirectSum TensorProduct BigOperators
open Module
open Set SmoothManifolds.ModelData
open P202.GeodesicData P202.ExponentialData P202.ConvexNormalData
open Specs.Geo0702.Core.Geodesics
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.OrientationData
open SmoothManifolds.ExteriorData
open P202.MetricData P202.LeviCivitaData
open P202Specs.AlexanderWhitney (Diagonal)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Euler.DiagonalPairing
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.DiagonalTube
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)
open Specs.Geo0702.Euler.ProductClasses
open Specs.Geo0702.Euler.ProductIntegration

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d .euclidean M} {P : SmoothManifold (d+d) .euclidean (M × M)}

abbrev H (S : SmoothManifold d .euclidean M) (k : ℕ) := deRhamValue S (Int.ofNat k)

abbrev leftDegree (i : Diagonal d) : ℕ := i.val.1
abbrev rightDegree (i : Diagonal d) : ℕ := i.val.2

theorem degree_sum (i : Diagonal d) : leftDegree i + rightDegree i = d := i.property

def classRegrade {k l : ℕ} (h : k = l) (x : H S k) : H S l := h ▸ x

abbrev classMul (p q : ℕ) (x : H S p) (y : H S q) : H S (p+q) :=
  (deRhamAlgebraValue S).val.mul (Int.ofNat p) (Int.ofNat q) x y

abbrev Coefficients (S : SmoothManifold d .euclidean M) (r : ℕ → ℕ) :=
  ∀ i : Diagonal d, Fin (r (rightDegree i)) → H S (leftDegree i)

/-- The Künneth expansion with the second-factor basis prescribed. -/
def expansion {r : ℕ → ℕ} (a : ∀ k, Basis (Fin (r k)) ℝ (H S k))
    (b : Coefficients S r) : H P d :=
  deRhamExteriorMap S P d
    (∑ i : Diagonal d, ∑ j : Fin (r (rightDegree i)),
      DirectSum.lof ℝ _ _ i (b i j ⊗ₜ[ℝ] a (rightDegree i) j))

/-- The top-degree pairing, evaluated on every closed representative of the product. -/
def IsPairingValue (o : Orientation S) {p q : ℕ} (h : p+q = d)
    (x : H S p) (y : H S q) (c : ℝ) : Prop :=
  ∀ (γ : ClosedForm S d) (hγ : IsCompact (sectionSupport γ.val.val)),
    deRhamClassValue S d γ = classRegrade h (classMul p q x y) →
    integrateValue o γ.val hγ = c

def diagonalSignsType : Prop :=
  ∀ {m p q : ℕ}, p+q = 2*m →
    (-1 : ℝ) ^ (q*q) * (-1 : ℝ) ^ (p*q) = 1

/-- The diagonal class, characterized by its pairing with forms on the
product, has a unique expansion in any choice of bases. Its coefficients
are themselves bases and pair dually with the prescribed bases. -/
def diagonalExpansionType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S)
    (_ : _root_.Geo0702.IsClosedManifold S),
    ∃ (P₀ P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M))
      (hP : IsOrdinaryProduct S S P)
      (hId : IsSmoothMap P P₀ id)
      (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
      (I : ProjectionIntegration hP o)
      (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (U₀ : smoothFormValue P₀ (2*m)) (U : ClosedForm P (2*m)) (e : ClosedForm S (2*m)),
      0 < ε ∧
      h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
      h.source ⊆ exponentialDomain (riemannianGeodesicFamilyValue g) ∧
      EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source ∧
      P₀.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      sectionSupport U₀.val ⊆ h.target ∧
      U.val = (pullbackValue (S := P) (T := P₀) id hId (2*m)).toFun U₀ ∧
      IsDiagonalPairing hP o I U hΔ ∧
      (∃ (b : _root_.Geo0702.FrameData.BundleOrientation (P202.ConnectionData.tangentBundle S))
        (hC : _root_.Geo0702.BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form),
        MatchesOrientation o b ∧ IsEulerForm hm g b (leviCivitaConnectionValue g) hC e.val) ∧
      deRhamPullbackValue (fun x : M => (x,x)) hΔ (Int.ofNat (2*m))
        (deRhamClassValue P (2*m) U) = deRhamClassValue S (2*m) e ∧
      ∀ (r : ℕ → ℕ) (a : ∀ k, Basis (Fin (r k)) ℝ (H S k)),
        ∃ b : Coefficients S r,
          expansion (P := P) a b = deRhamClassValue P (2*m) U ∧
          (∀ b' : Coefficients S r,
            expansion (P := P) a b' = deRhamClassValue P (2*m) U → b' = b) ∧
          (∀ i : Diagonal (2*m),
            ∃ B : Basis (Fin (r (rightDegree i))) ℝ (H S (leftDegree i)),
              ∀ j, B j = b i j) ∧
          ∀ (i : Diagonal (2*m)) (j l : Fin (r (rightDegree i))),
            IsPairingValue o ((Nat.add_comm _ _).trans (degree_sum i))
              (a (rightDegree i) j) (b i l) (if j = l then 1 else 0)

end Specs.Geo0702.Euler.DiagonalExpansion
