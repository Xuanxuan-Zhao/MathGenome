import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Planar

open Set unitInterval
open P202Specs.PlanarRegionTopology
open D12Complex.Mobius (Coefficients Regular mobiusMap)

namespace YeChenII.JordanSpec

open DiskSpec RegularJordanSpec

abbrev jordanLoopPath_type :=
  (γ : C(ParameterCircle, S)) → Path (γ (0 : ParameterCircle)) (γ (0 : ParameterCircle))

def jordanLoopPath : jordanLoopPath_type := fun γ =>
  ⟨⟨fun t => γ ((t : ℝ) : ParameterCircle),
      γ.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩,
    by simp, by
      change γ ((1 : ℝ) : ParameterCircle) = γ (0 : ParameterCircle)
      rw [AddCircle.coe_period]⟩

abbrev jordanContractsIn_type := C(ParameterCircle, S) → Set S → Prop

/-- Based null-homotopy through paths in the original domain. -/
def jordanContractsIn : jordanContractsIn_type := fun γ U =>
  ∃ H : (jordanLoopPath γ).Homotopy (Path.refl _), ∀ t, H t ∈ U

/-- Either closed side of a separated Jordan curve has a simply connected
open neighborhood inside any open set that contains that side. -/
def jordanFilledNeighborhood_type : Prop :=
  ∀ (K A B U : Set S), JordanSides K A B → IsOpen U → closure A ⊆ U →
    ∃ V : Set S, IsOpen V ∧ IsSimplyConnected V ∧ closure A ⊆ V ∧ V ⊆ U

def jordanFilledSideContracts_type : Prop :=
  ∀ (γ : C(ParameterCircle, S)) (A B U : Set S),
    JordanSides (range γ) A B → IsOpen U →
    (closure A ⊆ U ∨ closure B ⊆ U) → jordanContractsIn γ U

/-- For a regular noncuspidal loop presented in a Möbius chart, nontriviality
forces omissions in both sides. Any opposing pair, with the first in the side
opposite the projection point, can be moved to zero and infinity, giving
winding number one up to sign. -/
def jordanNoncontractibleWinding_type : Prop :=
  ∀ (γ : C(ParameterCircle, S)) (U : Set S)
    (e : S ≃ₜ S) (E : Coefficients) (c : RegularJordanCurve),
    Regular E → (e : S → S) = mobiusMap E →
    (∀ t, γ t = e (sphereFinite (jordanComplexCoordinates (c.parametrization t)))) →
    IsOpen U → range γ ⊆ U → ¬ jordanContractsIn γ U →
    ∃ A B : Set S, JordanSides (range γ) A B ∧ e sphereInfty ∈ B ∧
      (A \ U).Nonempty ∧ (B \ U).Nonempty ∧
      ∀ a ∈ A \ U, ∀ b ∈ B \ U,
        ∃ (M : Coefficients) (δ : WindingSpec.Loop ℂ)
          (hδ : WindingSpec.Avoids δ 0),
          Regular M ∧ mobiusMap M a = sphereFinite 0 ∧ mobiusMap M b = sphereInfty ∧
          (∀ t : I, sphereFinite (δ.val t) = mobiusMap M (jordanLoopPath γ t)) ∧
          (WindingSpec.windingNumber δ 0 hδ = 1 ∨ WindingSpec.windingNumber δ 0 hδ = -1)

end YeChenII.JordanSpec
