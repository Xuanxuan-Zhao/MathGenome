import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tubular
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

namespace JointTopology.TubeTransition
open SmoothManifolds ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u

/-- The three paths give the two radial identifications and the image
under i of the base path of the comparison. Equality before applying
any coefficient functor gives compatibility for every local system. -/
def comparisonType : Prop :=
  ∀ {m n : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M} {i : P → M},
    IsSmoothEmbedding T S i → IsClosed (range i) →
    ∀ (N : NormalBundle T S i) (A B : TubularNeighborhood N),
    NormalCompatible N A → NormalCompatible N B →
    ∀ g : SmoothFiberMetric (normalBundle N),
    ∃ (R : P → ℝ) (D : NormalTotal N → NormalTotal N) (F : NormalTotal N → M)
      (H : unitInterval × NormalTotal N → NormalTotal N),
    let U := {z : NormalTotal N | g.form z.proj z.snd z.snd < R z.proj ^ 2}
    Continuous R ∧ (∀ p, 0 < R p) ∧ IsOpen U ∧
    (∀ p, normalZero N p ∈ U) ∧ U ⊆ A.domain ∧
    (∀ z ∈ U, ∀ t : unitInterval, normalScale N t.val z ∈ U) ∧
    (∀ z : B.domain, F z.val = (B.homeomorph z).val) ∧
    (∀ z, ∀ hz : z ∈ U, D z ∈ B.domain ∧
      ∀ ha : z ∈ A.domain, F (D z) = (A.homeomorph ⟨z,ha⟩).val) ∧
    ContinuousOn H (Set.univ ×ˢ U) ∧
    (∀ z ∈ U, H (0,z) = z ∧ H (1,z) = D z ∧
      ∀ t : unitInterval,
        (t ≠ 0 → H (t,z) = normalScale N t.val⁻¹ (D (normalScale N t.val z))) ∧
        ((H (t,z)).snd = 0 ↔ z.snd = 0)) ∧
    (∀ p t, H (t,normalZero N p) = normalZero N p) ∧
    ∀ z ∈ U, ∃ (a : Path (i z.proj) (F (D z)))
      (b : Path (i (D z).proj) (F (D z))) (c : Path (i z.proj) (i (D z).proj)),
      (∀ t, a t = F (D (normalScale N t.val z))) ∧
      (∀ t, b t = F (normalScale N t.val (D z))) ∧
      (∀ t, c t = i (H (t,z)).proj) ∧
      Path.Homotopic.Quotient.mk a = Path.Homotopic.Quotient.mk (c.trans b)

end JointTopology.TubeTransition
