import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Winding
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlanarRegionComponents

noncomputable section

open Set unitInterval
open P202Specs.PlanarRegionTopology

namespace YeChenII.RegularJordanSpec

abbrev jordanComplexCoordinates_type := Plane ≃L[ℝ] ℂ

def jordanComplexCoordinates : jordanComplexCoordinates_type :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm)

abbrev regularJordanLoop_type := RegularJordanCurve → WindingSpec.Loop ℂ

def regularJordanLoop : regularJordanLoop_type := fun c =>
  ⟨⟨fun t => jordanComplexCoordinates (c.parametrization ((t : ℝ) : ParameterCircle)),
      jordanComplexCoordinates.continuous.comp (c.parametrization.continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val))⟩,
    by
      change jordanComplexCoordinates (c.parametrization ((1 : ℝ) : ParameterCircle)) =
        jordanComplexCoordinates (c.parametrization ((0 : ℝ) : ParameterCircle))
      rw [AddCircle.coe_period, AddCircle.coe_zero]⟩

def JordanSides {X : Type*} [TopologicalSpace X] (K A B : Set X) : Prop :=
  IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
    Disjoint A B ∧ A ∪ B = Kᶜ ∧ frontier A = K ∧ frontier B = K

def regularJordanSeparation_type : Prop :=
  ∀ c : RegularJordanCurve, ∃ A B : Set ℂ,
    JordanSides (jordanComplexCoordinates '' c.trace) A B ∧
      Bornology.IsBounded A ∧ ¬Bornology.IsBounded B

def regularJordanWinding_type : Prop :=
  ∀ (c : RegularJordanCurve) (A B : Set ℂ),
    JordanSides (jordanComplexCoordinates '' c.trace) A B →
    Bornology.IsBounded A → ¬Bornology.IsBounded B →
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      (∀ a ∈ A, ∀ ha : WindingSpec.Avoids (regularJordanLoop c) a,
        WindingSpec.windingNumber (regularJordanLoop c) a ha = k) ∧
      (∀ a ∈ B, ∀ ha : WindingSpec.Avoids (regularJordanLoop c) a,
        WindingSpec.windingNumber (regularJordanLoop c) a ha = 0)

-- The inverse of the selected plane chart extends over its projection point.
-- This permits any Möbius chart, with regularity imposed on the projected loop.
def regularJordanSphericalSeparation_type : Prop :=
  ∀ (γ : C(ParameterCircle, DiskSpec.S)) (p : DiskSpec.S)
    (e : DiskSpec.S ≃ₜ DiskSpec.S) (c : RegularJordanCurve),
    e DiskSpec.sphereInfty = p →
    (∀ t, γ t = e (DiskSpec.sphereFinite (jordanComplexCoordinates (c.parametrization t)))) →
    ∃ A B : Set DiskSpec.S,
      JordanSides (range γ) A B ∧ p ∈ B ∧
        ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
          (∀ a : ℂ, e (DiskSpec.sphereFinite a) ∈ A →
            ∀ ha : WindingSpec.Avoids (regularJordanLoop c) a,
              WindingSpec.windingNumber (regularJordanLoop c) a ha = k) ∧
          (∀ a : ℂ, e (DiskSpec.sphereFinite a) ∈ B →
            ∀ ha : WindingSpec.Avoids (regularJordanLoop c) a,
              WindingSpec.windingNumber (regularJordanLoop c) a ha = 0)

end YeChenII.RegularJordanSpec
