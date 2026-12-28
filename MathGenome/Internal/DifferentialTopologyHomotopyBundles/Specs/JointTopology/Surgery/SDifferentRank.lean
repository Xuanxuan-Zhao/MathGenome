import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_19

namespace JointTopology.DifferentRank
open Whitney Control SmoothManifolds ModelData FiniteRegularityData Filter Topology
noncomputable section
universe u v w z b t

variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}

def chart (A : Stratum S) (x : A.carrier) :=
  Classical.choose (A.smooth.smoothStructure.property.1.1 x)

/-- Outside the open tube the value has no significance. -/
def retract {A : Stratum S} (U : StratumTube.{u,w,z} A) (x : M) : A.carrier := by
  classical
  exact if h : x ∈ U.tube.domain then U.tube.pi ⟨x,h⟩ else ⟨A.nonempty.some,A.nonempty.some_mem⟩

/-- The image is exactly the compatible pairs, in local tangent coordinates.
The same chart on P serves both sides of the compatibility equation. -/
def rankAt (A B : Stratum S) (P Q : Stratum R)
    (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier)
    (U : StratumTube.{u,w,z} A) (V : StratumTube.{v,b,t} P) (x : B.carrier) : Prop :=
  let a := retract U x.val
  let y := s x
  x.val ∈ U.tube.domain ∧ y.val ∈ V.tube.domain ∧ r a = retract V y.val ∧
  ∃ d ∈ A.smooth.smoothStructure.val, a ∈ d.source ∧
    let L := chartDerivative (chart B x) (chart Q y) s x
    let H := chartDerivative (chart B x) d (retract U ∘ Subtype.val) x
    let J := chartDerivative d (chart P (r a)) r a
    let K := chartDerivative (chart Q y) (chart P (r a)) (retract V ∘ Subtype.val) y
    (LinearMap.ker L.toLinearMap).map H.toLinearMap = LinearMap.ker J.toLinearMap ∧
    ∀ w v, (∃ u, L u = w ∧ H u = v) ↔ K w = J v

/-- Pair-local form. No other strata, radii or properness conditions are needed. -/
def statement : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold n k M} {R : Manifold m l N}
    (A B : Stratum S) (P Q : Stratum R)
    (g : M → N) (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier),
    Continuous g → (∀ x, (r x).val = g x.val) → (∀ x, (s x).val = g x.val) →
    IsSmooth A.smooth P.smooth r → IsSmooth B.smooth Q.smooth s →
    MapClassData.IsSubmersion A.smooth P.smooth r →
    MapClassData.IsSubmersion B.smooth Q.smooth s →
    (∀ a : A.carrier, ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionAf c A B P Q r s a) →
    ∀ (U : StratumTube.{u,w,z} A) (V : StratumTube.{v,b,t} P),
    (∀ (x : B.carrier) (h : x.val ∈ U.tube.domain) (q : g x.val ∈ V.tube.domain),
      g (U.tube.pi ⟨_,h⟩).val = (V.tube.pi ⟨_,q⟩).val) →
    ∀ a : A.carrier, ∀ᶠ p in 𝓝 a.val, ∀ x : B.carrier, x.val = p → rankAt A B P Q r s U V x
end
end JointTopology.DifferentRank
