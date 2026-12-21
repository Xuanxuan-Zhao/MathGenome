import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.InvariantTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductiveTensors

open _root_.GeoEleven TensorFields InvariantTensors ReductiveDefs

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)
local notation "J" => 𝓘(ℝ, F)

/-- A metric is invariant when every left translation preserves its inner products. -/
def InvariantMetric (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q) :=
  {b : RiemannianMetricData (M := Q) J //
    ∀ (g : G) (x : Q) (v w : TangentSpace J x),
      b.inner (cosetLeftValue H hs g x) (cosetLeftDerivativeValue H hs g x v)
        (cosetLeftDerivativeValue H hs g x w) = b.inner x v w}

variable (P : ReductivePresentationValue (E := E) H)

/-- Evaluation at the base point using the given tangent coordinates, and its
inverse given on every coset representative by left translation. -/
def ComplementTensorCorrespondence (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (e : P.m ≃ₗ[ℝ] TangentSpace J o) (ρ : H →* (P.m ≃ₗ[ℝ] P.m)) (r s : ℕ) : Prop :=
  ∃ (fields : Submodule ℝ (TensorFieldValue r s F Q))
    (fixed : Submodule ℝ (TensorValue r s P.m))
    (eval : fields ≃ₗ[ℝ] fixed),
    (∀ T, T ∈ fields ↔ TensorFieldSmoothValue T ∧
      ∀ g, TensorFieldInvariantUnderValue (cosetLeftValue H hs g) T) ∧
    (∀ t, t ∈ fixed ↔ ∀ h, tensorTransportValue (ρ h) t = t) ∧
    (∀ T : fields, (eval T).val = tensorTransportValue e.symm (T.val o)) ∧
    ∀ (t : fixed) (g : G), (eval.symm t).val (π g) =
      tensorTransportValue (cosetLeftDerivativeValue H hs g o) (tensorTransportValue e t.val)

/-- Restriction to positive symmetric forms, expressed using smooth Riemannian metrics. -/
def ComplementMetricCorrespondence (hs : ContMDiffSMul 𝓘(ℝ, E) J ∞ G Q)
    (e : P.m ≃ₗ[ℝ] TangentSpace J o) : Prop :=
  ∃ eval : InvariantMetric (F := F) hs ≃ {B : LinearMap.BilinForm ℝ P.m // IsInvariantInnerProductValue P B},
    ∀ (b : InvariantMetric (F := F) hs) (v w : P.m), (eval b).val v w = b.val.inner o (e v) (e w)

end Quotient

/-- The reductive complement is identified with the base tangent space by the
quotient differential. The tensor and metric correspondences use that same identification. -/
def reductiveTensorCorrespondenceType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {H : Subgroup G} (P : ReductivePresentationValue (E := E) H),
    ∃ (t : T2Space (G ⧸ H)) (s : SecondCountableTopology (G ⧸ H)) (B : Submodule ℝ E),
      letI := t
      letI := s
      ∃ c : ChartedSpace B (G ⧸ H),
        letI := c
        ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
          letI := m
          SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
          ∃ (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ G (G ⧸ H))
            (e : P.m ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) (QuotientGroup.mk (1 : G) : G ⧸ H))
            (ρ : H →* (P.m ≃ₗ[ℝ] P.m)),
            (∀ v : P.m, e v =
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) (1 : G) v.val) ∧
            (∀ h : H, (ρ h).toLinearMap = adjointOnComplementValue P h) ∧
            (∀ (h : H) (v : P.m),
              e (ρ h v) =
                mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (fun x : G ⧸ H => (h : G) • x)
                  (QuotientGroup.mk (1 : G)) (e v)) ∧
            (∀ r s, ComplementTensorCorrespondence (F := B) P hs e ρ r s) ∧
            ComplementMetricCorrespondence (F := B) P hs e

end Specs.GeoEleven.ReductiveTensors
