import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Jordan
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopModels

open Set Function unitInterval
open scoped ContinuousMap ContDiff
open P202Specs.PlanarRegionTopology
open D12Complex.Mobius (Coefficients Regular mobiusMap)

namespace YeChenII.LoopSeparationSpec

open DiskSpec CoverdefsSpec

/-- The three omitted values need not be the same at different levels. -/
def OmitsThree (U : Set S) : Prop :=
  ∃ a ∉ U, ∃ b ∉ U, ∃ c ∉ U, a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Ordered pairs of distinct parameters with the same image, including the
two endpoints if the path is closed. -/
def coincidencePairs {X : Type*} (f : I → X) : Set (I × I) :=
  {st | st.1 < st.2 ∧ f st.1 = f st.2}

/-- The regularity and crossing conditions of a general-position polygon.
Allowing smooth pieces also permits use of a different conformal coordinate. -/
def GeneralPosition (c : C(ParameterCircle, Plane)) : Prop :=
  (∃ joins : Finset ParameterCircle,
    (∀ t : ℝ, (t : ParameterCircle) ∉ joins → ContDiffAt ℝ ∞ (realLift c) t) ∧
    (∀ s t : ℝ, (s : ParameterCircle) ≠ (t : ParameterCircle) →
      realLift c s = realLift c t →
      (s : ParameterCircle) ∉ joins ∧ (t : ParameterCircle) ∉ joins ∧
      (∀ a : ℝ, deriv (realLift c) s ≠ a • deriv (realLift c) t))) ∧
  ∀ t : ℝ, HasRegularNoncuspidalJoin c t

/-- A cover step remembers the lift on the whole parameter interval. -/
def CoverStep (U : Set S) (α : C(I, U)) (V : Set S) (β : C(I, V)) : Prop :=
  IsConnected V ∧ OmitsThree V ∧
    ∃ p : S → S, IsUnbranchedHolomorphicCover V U p ∧
      ∀ t, p (β t).val = (α t).val

/-- Finite towers of connected covers, with compatible paths at each level. -/
inductive LiftTower : (U : Set S) → C(I, U) → (V : Set S) → C(I, V) → Prop
  | refl (U : Set S) (α : C(I, U)) : LiftTower U α U α
  | step {U V W : Set S} {α : C(I, U)} {β : C(I, V)} {γ : C(I, W)} :
      CoverStep U α V β → LiftTower V β W γ → LiftTower U α W γ

/-- A finite tower opens any non-null general-position based loop in a
spherical domain with three omissions. The chart excludes a point outside
the starting domain. -/
def separateLoop_type : Prop :=
  ∀ (U : Set S), IsOpen U → IsConnected U → OmitsThree U →
  ∀ (u : U) (α : Path u u), ¬ α.Homotopic (Path.refl u) →
    (coincidencePairs α).Finite →
    (∃ (e : S ≃ₜ S) (E : Coefficients) (c : C(ParameterCircle, Plane)),
      Regular E ∧ (e : S → S) = mobiusMap E ∧ e sphereInfty ∉ U ∧
      GeneralPosition c ∧
      ∀ t : I, (α t).val = e (sphereFinite
        (RegularJordanSpec.jordanComplexCoordinates (realLift c (t : ℝ))))) →
    ∃ (V : Set S) (β : C(I, V)),
      LiftTower U α.toContinuousMap V β ∧ β 0 ≠ β 1

/-- The polygonal representative in an omitted-point chart gives an open
lift of the same based loop. All crossing data are those of the plane path. -/
def separatePolygonalLoop_type : Prop :=
  ∀ (U : Set S), IsOpen U → IsConnected U → OmitsThree U →
  ∀ (u : U) (α : Path u u), ¬ α.Homotopic (Path.refl u) →
  ∀ (e : S ≃ₜ S) (E : Coefficients),
    Regular E → (e : S → S) = mobiusMap E → e sphereInfty ∉ U →
  ∀ (x : ((fun z : ℂ => e (sphereFinite z)) ⁻¹' U)) (q : Path x x)
    (n : ℕ) (v : Fin (n + 1) → ℂ),
    LoopModelsSpec.Polygonal q v → LoopModelsSpec.GeneralPosition v →
    (coincidencePairs q).Finite →
    (∀ t : I, (α t).val = e (sphereFinite (q t).val)) →
    ∃ (V : Set S) (β : C(I, V)),
      LiftTower U α.toContinuousMap V β ∧ β 0 ≠ β 1

end YeChenII.LoopSeparationSpec
