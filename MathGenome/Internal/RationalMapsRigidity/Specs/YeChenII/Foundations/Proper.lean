import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

open Function Set
open scoped Topology

namespace YeChenII.ProperSpec

open GermSpec

/-- Properness refers to the indicated source and target subspaces. -/
def ProperOn {M N : Model} (U : Set M.Point) (V : Set N.Point)
    (f : M.Point → N.Point) : Prop :=
  ∃ h : MapsTo f U V, IsProperMap (fun x : U => (⟨f x, h x.property⟩ : V))

def CriticalValues {M N : Model} (U : Set M.Point) (f : M.Point → N.Point) :
    Set N.Point := f '' criticalPoints U f

/-- The total local degree in a fiber of the restriction to the source. -/
def FiberMultiplicity {M N : Model} (U : Set M.Point) (f : M.Point → N.Point)
    (y : N.Point) : ℕ := by
  classical
  exact if h : {x ∈ U | f x = y}.Finite then ∑ x ∈ h.toFinset, degree f x else 0

def surjective_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → U.Nonempty →
    IsConnected V → ProperOn U V f → SurjOn f U V

def finite_fibers_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → ProperOn U V f →
    ∀ y, {x ∈ U | f x = y}.Finite

def locally_constant_multiplicity_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → IsOpen V → ProperOn U V f →
    ∀ y ∈ V, ∃ D : Set N.Point, IsOpen D ∧ y ∈ D ∧ D ⊆ V ∧
      ∀ z ∈ D, FiberMultiplicity U f z = FiberMultiplicity U f y

def regular_cover_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → U.Nonempty →
    IsOpen V → IsConnected V → ProperOn U V f →
    let R := V \ CriticalValues U f
    LiftSpec.HolomorphicCover (U ∩ f ⁻¹' R) R f

def pointed_inverse_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V D : Set N.Point} {f : M.Point → N.Point}
    {x : M.Point},
    Holomorphic U f → ComponentwiseNonconstant U f →
    IsOpen V → IsConnected V → ProperOn U V f →
    IsOpen D → IsSimplyConnected D → D ⊆ V \ CriticalValues U f →
    x ∈ U → f x ∈ D →
    ∃ (W : Set M.Point) (g : N.Point → M.Point),
      IsOpen W ∧ W ⊆ U ∧ g (f x) = x ∧ Holomorphic D g ∧
      MapsTo g D W ∧ MapsTo f W D ∧ LeftInvOn g f W ∧ RightInvOn g f D

/-- Pulling back an open subset and selecting a component preserves properness
onto the component of the target through the image. -/
def component_restriction_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V D : Set N.Point} {f : M.Point → N.Point}
    {x : M.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → ProperOn U V f →
    IsOpen D → D ⊆ V → x ∈ U → f x ∈ D →
    let W := connectedComponentIn (U ∩ f ⁻¹' D) x
    let Z := connectedComponentIn D (f x)
    ProperOn W Z f ∧ SurjOn f W Z

def iterate_components_type : Prop :=
  ∀ {f : DiskSpec.S → DiskSpec.S} {V : Set DiskSpec.S} {x : DiskSpec.S}
    {j k : ℕ},
    Holomorphic (M := .sphere) (N := .sphere) univ f → (∃ a b, f a ≠ f b) →
    IsOpen V → j ≤ k → (f^[k]) x ∈ V →
    let W := connectedComponentIn ((f^[k]) ⁻¹' V) x
    let Z := connectedComponentIn ((f^[k-j]) ⁻¹' V) ((f^[j]) x)
    ProperOn (M := .sphere) (N := .sphere) W Z (f^[j]) ∧ SurjOn (f^[j]) W Z

end YeChenII.ProperSpec
