import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient
import Mathlib.Analysis.Distribution.TestFunction

open MeasureTheory TopologicalSpace
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.QcSpec

open DiskSpec CoefficientSpec

abbrev PlaneTest_type := ∀ (_U : Opens ℂ) (𝕜 : Type) [RCLike 𝕜], Type

/-- Smooth tests with compact topological support in the specified open plane set. -/
abbrev PlaneTest : PlaneTest_type := fun U 𝕜 _ => TestFunction U 𝕜 ⊤

abbrev planePartial_type := ∀ {𝕜 : Type} [RCLike 𝕜], ℂ → (ℂ → 𝕜) → ℂ → 𝕜

/-- The ordinary real directional derivative. The directions `1` and `i` give the
two coordinate partial derivatives. -/
def planePartial : planePartial_type :=
  fun e f z => fderiv ℝ f z e

abbrev wirtingerZ_type := ℂ → ℂ → ℂ

/-- Apply `∂ = (∂x - i ∂y)/2` to the two real partial derivatives. -/
def wirtingerZ : wirtingerZ_type := fun dx dy => (dx - Complex.I * dy) / 2

abbrev wirtingerBar_type := ℂ → ℂ → ℂ

/-- Apply `∂̄ = (∂x + i ∂y)/2` to the two real partial derivatives. -/
def wirtingerBar : wirtingerBar_type := fun dx dy => (dx + Complex.I * dy) / 2

abbrev planeDz_type := (ℂ → ℂ) → ℂ → ℂ

def planeDz : planeDz_type := fun f z => wirtingerZ (planePartial 1 f z) (planePartial Complex.I f z)

abbrev planeDbar_type := (ℂ → ℂ) → ℂ → ℂ

def planeDbar : planeDbar_type :=
  fun f z => wirtingerBar (planePartial 1 f z) (planePartial Complex.I f z)

abbrev planeTestPairing_type := ∀ {𝕜 : Type} [RCLike 𝕜],
  Set ℂ → (ℂ → 𝕜) → (ℂ → 𝕜) → 𝕜

/-- The distribution pairing uses multiplication without complex conjugation. -/
def planeTestPairing : planeTestPairing_type :=
  fun U f φ => ∫ z in U, f z * φ z ∂planeArea

abbrev HasWeakPartial_type := ∀ {𝕜 : Type} [RCLike 𝕜],
  Set ℂ → ℂ → (ℂ → 𝕜) → (ℂ → 𝕜) → Prop

/-- Distributional real directional derivative represented by a locally integrable function. -/
def HasWeakPartial : HasWeakPartial_type :=
  fun {𝕜} _ U e f g =>
    IsOpen U ∧ LocallyIntegrableOn f U planeArea ∧ LocallyIntegrableOn g U planeArea ∧
      ∀ φ : PlaneTest (⊤ : Opens ℂ) 𝕜, tsupport (φ : ℂ → 𝕜) ⊆ U →
        planeTestPairing U g φ = -planeTestPairing U f (planePartial e φ)

abbrev HasWeakDz_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop

def HasWeakDz : HasWeakDz_type :=
  fun U f g => IsOpen U ∧ LocallyIntegrableOn f U planeArea ∧ LocallyIntegrableOn g U planeArea ∧
    ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ, tsupport (φ : ℂ → ℂ) ⊆ U →
      planeTestPairing U g φ = -planeTestPairing U f (planeDz φ)

abbrev HasWeakDbar_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop

def HasWeakDbar : HasWeakDbar_type :=
  fun U f g => IsOpen U ∧ LocallyIntegrableOn f U planeArea ∧ LocallyIntegrableOn g U planeArea ∧
    ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ, tsupport (φ : ℂ → ℂ) ⊆ U →
      planeTestPairing U g φ = -planeTestPairing U f (planeDbar φ)

abbrev PlaneLocallyL2_type := ∀ {𝕜 : Type} [RCLike 𝕜], Set ℂ → (ℂ → 𝕜) → Prop

/-- Square integrability on each compact subset of the open domain. -/
def PlaneLocallyL2 : PlaneLocallyL2_type :=
  fun U f => ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (planeArea.restrict K)

abbrev HasW12Derivatives_type := ∀ {𝕜 : Type} [RCLike 𝕜],
  Set ℂ → (ℂ → 𝕜) → (ℂ → 𝕜) → (ℂ → 𝕜) → Prop

/-- Local Sobolev regularity with the two supplied weak partial derivatives. -/
def HasW12Derivatives : HasW12Derivatives_type :=
  fun U f dx dy =>
    PlaneLocallyL2 U f ∧ PlaneLocallyL2 U dx ∧ PlaneLocallyL2 U dy ∧
      HasWeakPartial U 1 f dx ∧ HasWeakPartial U Complex.I f dy

abbrev W12Loc_type := ∀ {𝕜 : Type} [RCLike 𝕜], Set ℂ → (ℂ → 𝕜) → Prop

/-- The same local Sobolev convention applies to real potentials and complex functions. -/
def W12Loc : W12Loc_type :=
  fun {𝕜} _ U f => ∃ dx dy : ℂ → 𝕜, HasW12Derivatives U f dx dy

abbrev PlaneWeakBeltrami_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- The weak Beltrami equation in plane coordinates, including where both derivatives vanish. -/
def PlaneWeakBeltrami : PlaneWeakBeltrami_type :=
  fun U β f => ∃ dx dy : ℂ → ℂ, HasW12Derivatives U f dx dy ∧
    ∀ᵐ z ∂(planeArea.restrict U), wirtingerBar (dx z) (dy z) = β z * wirtingerZ (dx z) (dy z)

abbrev sourceCoordinateDomain_type := Set S → SphereCoordinate → Set ℂ

def sourceCoordinateDomain : sourceCoordinateDomain_type :=
  fun U c => (sphereCoordinate c).target ∩ (sphereCoordinate c).symm ⁻¹' U

abbrev sphereMapCoordinateDomain_type := Set S → (S → S) → SphereCoordinate →
  SphereCoordinate → Set ℂ

def sphereMapCoordinateDomain : sphereMapCoordinateDomain_type :=
  fun U H c d => sourceCoordinateDomain U c ∩
    (H ∘ (sphereCoordinate c).symm) ⁻¹' (sphereCoordinate d).source

abbrev sphereMapIn_type := (S → S) → SphereCoordinate → SphereCoordinate → ℂ → ℂ

def sphereMapIn : sphereMapIn_type :=
  fun H c d => sphereCoordinate d ∘ H ∘ (sphereCoordinate c).symm

abbrev SphereWeakBeltrami_type := ∀ (U : Set S), SphereCoefficient U → (S → S) → Prop

/-- The equation for continuous sphere-valued maps in each available pair of charts. -/
def SphereWeakBeltrami : SphereWeakBeltrami_type :=
  fun U β H => IsOpen U ∧ ContinuousOn H U ∧ ∀ c d : SphereCoordinate,
    PlaneWeakBeltrami (sphereMapCoordinateDomain U H c d) (sphereCoefficientIn c β)
      (sphereMapIn H c d)

abbrev SpherePlaneWeakBeltrami_type := ∀ (U : Set S), SphereCoefficient U → (S → ℂ) → Prop

/-- The chart-wise equation with a plane-valued output. Continuity of an output can
be required separately when applying a transition theorem. -/
def SpherePlaneWeakBeltrami : SpherePlaneWeakBeltrami_type :=
  fun U β g => IsOpen U ∧ ∀ c : SphereCoordinate,
    PlaneWeakBeltrami (sourceCoordinateDomain U c) (sphereCoefficientIn c β)
      (g ∘ (sphereCoordinate c).symm)

abbrev PlaneSphereWeakBeltrami_type := Set ℂ → (ℂ → ℂ) → (ℂ → S) → Prop

def PlaneSphereWeakBeltrami : PlaneSphereWeakBeltrami_type :=
  fun U β H => IsOpen U ∧ ContinuousOn H U ∧ ∀ d : SphereCoordinate,
    PlaneWeakBeltrami (U ∩ H ⁻¹' (sphereCoordinate d).source) β (sphereCoordinate d ∘ H)

abbrev SphereVectorW12Loc_type := Set S → SphereVectorField → Prop

def SphereVectorW12Loc : SphereVectorW12Loc_type :=
  fun U X => IsOpen U ∧ ∀ c : SphereCoordinate,
    W12Loc (sourceCoordinateDomain U c) (sphereVectorIn c X)

abbrev HasSphereVectorDbar_type := ∀ (U : Set S), SphereVectorField → SphereCoefficient U → Prop

/-- Distributional `∂̄` of a sphere vector field as a Beltrami coefficient. -/
def HasSphereVectorDbar : HasSphereVectorDbar_type :=
  fun U X β => IsOpen U ∧ ∀ c : SphereCoordinate,
    HasWeakDbar (sourceCoordinateDomain U c) (sphereVectorIn c X) (sphereCoefficientIn c β)

abbrev NormalizedOnTriples_type := (Fin 3 → S) → (Fin 3 → S) → (S → S) → Prop

/-- Each ordered triple has distinct entries, and corresponding entries are matched. -/
def NormalizedOnTriples : NormalizedOnTriples_type :=
  fun p q H => Function.Injective p ∧ Function.Injective q ∧ ∀ i, H (p i) = q i

abbrev sphericalDirichletEnergyFrom_type :=
  (S → S) → (SphereCoordinate → SphereCoordinate → ℂ → ℂ) →
    (SphereCoordinate → SphereCoordinate → ℂ → ℂ) → ENNReal

/-- Sphere Dirichlet energy from the two real derivative columns in conformal charts.
The source density cancels against the source area factor, so the integral uses
plane area in the finite source chart. At a target pole the reciprocal target
chart supplies the derivative columns and the target density. -/
def sphericalDirichletEnergyFrom : sphericalDirichletEnergyFrom_type := by
  classical
  exact fun H dx dy => ∫⁻ z, ENNReal.ofReal (
    let w := H (sphereFinite z)
    let d : SphereCoordinate := if w = sphereInfty then .reciprocal else .finite
    sphericalDensity (sphereCoordinate d w) ^ 2 *
      (‖dx .finite d z‖ ^ 2 + ‖dy .finite d z‖ ^ 2)) ∂planeArea

abbrev sphericalDirichletEnergy_type := (S → S) → ENNReal

/-- Dirichlet energy of a smooth sphere map, with the squared Hilbert–Schmidt norm
of the real differential. There is no factor of one half. -/
def sphericalDirichletEnergy : sphericalDirichletEnergy_type :=
  fun H => sphericalDirichletEnergyFrom H
    (fun c d => planePartial 1 (sphereMapIn H c d))
    (fun c d => planePartial Complex.I (sphereMapIn H c d))

abbrev HasSphereDirichletEnergy_type := (S → S) → ENNReal → Prop

/-- The Dirichlet energy of a continuous Sobolev map, using actual weak derivatives
on every chart domain. The value can be infinite. -/
def HasSphereDirichletEnergy : HasSphereDirichletEnergy_type :=
  fun H E => Continuous H ∧
    ∃ dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ,
      (∀ c d, HasW12Derivatives (sphereMapCoordinateDomain Set.univ H c d)
        (sphereMapIn H c d) (dx c d) (dy c d)) ∧ E = sphericalDirichletEnergyFrom H dx dy

end YeChenII.QcSpec
