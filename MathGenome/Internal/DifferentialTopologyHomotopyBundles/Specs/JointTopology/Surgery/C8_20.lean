import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDifferentRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_8

namespace JointTopology.SourceRank
open Whitney Control DifferentRank SmoothManifolds ModelData FiniteRegularityData
  Filter Topology ContDiff
noncomputable section
universe u v w z b t

/-- The last two rows are given by a smooth coordinate representative of
the actual projection and square radius on the upper stratum. -/
def radialRankAt {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    (A B : Stratum S) (P Q : Stratum R)
    (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier)
    (U : StratumTube.{u,w,z} A) (V : StratumTube.{v,b,t} P) (x : B.carrier) : Prop :=
  let a := retract U x.val
  let y := s x
  x.val ∈ U.tube.domain ∧ y.val ∈ V.tube.domain ∧ r a = retract V y.val ∧
  ∃ c ∈ B.smooth.smoothStructure.val, x ∈ c.source ∧
  ∃ d ∈ A.smooth.smoothStructure.val, a ∈ d.source ∧
  ∃ F : Euclidean B.dim → Euclidean A.dim × ℝ,
    ContDiffAt ℝ ∞ F (c x).val ∧
    (∀ᶠ z in 𝓝 x, ∃ h : z.val ∈ U.tube.domain, U.tube.pi ⟨z.val,h⟩ ∈ d.source ∧
      F (c z).val = ((d (U.tube.pi ⟨z.val,h⟩)).val, U.tube.rho ⟨z.val,h⟩)) ∧
    let L := chartDerivative c (chart Q y) s x
    let H := fderiv ℝ F (c x).val
    let J := chartDerivative d (chart P (r a)) r a
    let K := chartDerivative (chart Q y) (chart P (r a)) (retract V ∘ Subtype.val) y
    ∀ w v (q : ℝ), (∃ u, L u = w ∧ H u = (v,q)) ↔ K w = J v

/-- TOP02-8.20 in pair-local form. Only the first tube identity on B
and continuity of the ambient map are needed beyond the stratum data. -/
def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    (A B : Stratum S) (P Q : Stratum R)
    (g : M → N) (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier),
    Disjoint A.carrier B.carrier →
    (∀ a : A.carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionA c A B a ∧ ConditionB c A B a) →
    Continuous g → (∀ x, (r x).val = g x.val) → (∀ x, (s x).val = g x.val) →
    IsSmooth A.smooth P.smooth r → IsSmooth B.smooth Q.smooth s →
    MapClassData.IsSubmersion A.smooth P.smooth r →
    MapClassData.IsSubmersion B.smooth Q.smooth s →
    (∀ a : A.carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionAf c A B P Q r s a) →
    ∀ (U : StratumTube.{u,w,z} A) (V : StratumTube.{v,b,t} P),
    (∀ (x : B.carrier) (h : x.val ∈ U.tube.domain) (q : g x.val ∈ V.tube.domain),
      g (U.tube.pi ⟨_,h⟩).val = (V.tube.pi ⟨_,q⟩).val) →
    ∀ a : A.carrier, ∀ᶠ p in 𝓝 a.val, ∀ x : B.carrier, x.val = p →
      rankAt A B P Q r s U V x ∧ (P = Q → radialRankAt A B P Q r s U V x)

end
end JointTopology.SourceRank
