import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Order.Basic

namespace Specs.JointGeometry.GEO13_C06_01

open Set Filter Topology GEO13_OMin
universe u v w

/-- Approach the lower endpoint within the open interval. -/
def lowerEndpointFilter {F : Type u} [LinearOrder F] [TopologicalSpace F]
    (a : WithBot F) (b : WithTop F) : Filter F :=
  (match a with
    | ⊥ => atBot
    | WithBot.some x => 𝓝 x) ⊓ 𝓟 (openInterval a b)

/-- Approach the upper endpoint within the open interval. -/
def upperEndpointFilter {F : Type u} [LinearOrder F] [TopologicalSpace F]
    (a : WithBot F) (b : WithTop F) : Filter F :=
  (match b with
    | ⊤ => atTop
    | WithTop.some x => 𝓝 x) ⊓ 𝓟 (openInterval a b)

/-- The finite cut set works on each remaining interval, expressed by testing
order-convex subsets of its complement. Limits are taken through the open
interval, so a value at an included finite endpoint does not enter the limit. -/
def monotonicityAndLimitsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
  ∀ {s : Set F} {f : F → F}, OrdConnected s →
    Definable E {z : Fin 2 → F | z 0 ∈ s ∧ f (z 0) = z 1} →
    letI := Preorder.topology F
    letI := Preorder.topology (WithBot (WithTop F))
    (∃ cuts : Finset F, (cuts : Set F) ⊆ s ∧
      ∀ t : Set F, t.Nonempty → OrdConnected t → t ⊆ s \ (cuts : Set F) →
        ContinuousOn f t ∧
          ((∃ y : F, ∀ x ∈ t, f x = y) ∨ StrictMonoOn f t ∨ StrictAntiOn f t)) ∧
    (∀ (a : WithBot F) (b : WithTop F), (openInterval a b).Nonempty →
      openInterval a b ⊆ s →
      ∃ l r : WithBot (WithTop F),
        Tendsto (fun x => ((f x : WithTop F) : WithBot (WithTop F)))
          (lowerEndpointFilter a b) (𝓝 l) ∧
        Tendsto (fun x => ((f x : WithTop F) : WithBot (WithTop F)))
          (upperEndpointFilter a b) (𝓝 r))

end Specs.JointGeometry.GEO13_C06_01
