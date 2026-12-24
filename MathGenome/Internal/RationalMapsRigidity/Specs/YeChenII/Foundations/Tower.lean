import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.PathSpace
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopSeparation

noncomputable section

open Set Function
open scoped ContinuousMap unitInterval

namespace YeChenII.TowerSpec

open DiskSpec CoverdefsSpec PathSpaceSpec LoopSeparationSpec

/-- Finite composites of covers between connected spherical domains.
The identity uses zero covering steps. -/
inductive FiniteComposite : Set S → Set S → (S → S) → Prop
  | id (U : Set S) : FiniteComposite U U _root_.id
  | step {U V W : Set S} {p r : S → S} :
      IsConnected W → OmitsThree W → IsUnbranchedHolomorphicCover W V r →
      FiniteComposite V U p → FiniteComposite W U (p ∘ r)

/-- Holomorphicity measured in the endpoint chart of each sheet. -/
def HolomorphicEndpointMap {U V : Set S} {u : U} (q : Surface u → V) : Prop :=
  ∀ {y : U} (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y), y ∈ D.carrier →
    ∀ (e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius),
      EndpointChart D (sheet a D.carrier) e →
      ∃ F : ℂ → S, PlaneSphereHolomorphicOn (Metric.ball D.center D.radius) F ∧
        ∀ z : Metric.ball D.center D.radius, F z.val = (q (e.symm z).val).val

/-- A single sequence of pointed domains and compatible endpoint maps. -/
structure PointedTower {U : Set S} (u : U) where
  domain : ℕ → Set S
  initial : domain 0 = U
  isOpen_domain : ∀ n, IsOpen (domain n)
  isConnected_domain : ∀ n, IsConnected (domain n)
  omitsThree_domain : ∀ n, OmitsThree (domain n)
  point : ∀ n, domain n
  projectionToBase : ∀ n, domain n → U
  projectionCover : ∀ n, ∃ p : S → S, FiniteComposite (domain n) U p ∧
    IsUnbranchedHolomorphicCover (domain n) U p ∧
    ∀ x : domain n, (projectionToBase n x).val = p x.val
  bonding : ∀ n, domain (n + 1) → domain n
  bondingCover : ∀ n, ∃ p : S → S, FiniteComposite (domain (n + 1)) (domain n) p ∧
    IsUnbranchedHolomorphicCover (domain (n + 1)) (domain n) p ∧
    ∀ x : domain (n + 1), (bonding n x).val = p x.val
  point_over_base : ∀ n, projectionToBase n (point n) = u
  bonding_point : ∀ n, bonding n (point (n + 1)) = point n
  bonding_over_base : ∀ n, projectionToBase n ∘ bonding n = projectionToBase (n + 1)
  endpoint : ∀ n, C(Surface u, domain n)
  endpoint_over_base : ∀ n, projectionToBase n ∘ endpoint n = projection
  endpoint_lift : ∀ n {y : U} (a : Path u y), ∃ β : C(I, domain n),
    projectionToBase n ∘ β = a ∧ β 0 = point n ∧ β 1 = endpoint n (classOf a)
  endpoint_holomorphic : ∀ n, HolomorphicEndpointMap (endpoint n)
  endpoint_injOn_sheet : ∀ n {y : U} (D : CoordinateDisk U)
    (a : Path.Homotopic.Quotient u y), y ∈ D.carrier → InjOn (endpoint n) (sheet a D.carrier)
  endpoint_separates : ∀ x y : Surface u, x ≠ y →
    ∃ (D E : CoordinateDisk U) (v w : U)
      (a : Path.Homotopic.Quotient u v) (b : Path.Homotopic.Quotient u w) (N : ℕ),
      v ∈ D.carrier ∧ w ∈ E.carrier ∧ x ∈ sheet a D.carrier ∧ y ∈ sheet b E.carrier ∧
      ∀ n ≥ N, Disjoint (endpoint n '' sheet a D.carrier) (endpoint n '' sheet b E.carrier)

def tower_type : Prop :=
  ∀ {U : Set S}, IsOpen U → IsConnected U → OmitsThree U →
    ∀ u : U, Nonempty (PointedTower u)

end YeChenII.TowerSpec
