import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.DoubleCover

/-! Orientation transport in the determinant-ray cover, for D03.10. -/
namespace Geo0701.LoopOrientation.Specs

open Geo0701.FreeLoops.Specs
open SmoothManifolds.AtlasData SmoothManifolds.OrientationData
open SmoothManifolds.OrientationCoverData
open scoped unitInterval

universe u

def ReversingType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
    SmoothManifold n .euclidean M → Loop M → Prop

/-- A lift of the loop interchanges the two determinant rays at its basepoint. -/
def Reversing : ReversingType.{u} := fun S α =>
  ∃ L : C(I, Space S),
    (∀ t, projection S (L t) = α.2 t) ∧ L 1 = deck S (L 0)

def reversing_iff_lift_fromType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (α : Loop M)
    (z : Space S) (_hz : projection S z = α.1),
    Reversing S α ↔
      ∃ L : C(I, Space S),
        (∀ t, projection S (L t) = α.2 t) ∧ L 0 = z ∧ L 1 = deck S z

def reversing_iff_of_freelyHomotopicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {α β : Loop M},
    freelyHomotopic α β → (Reversing S α ↔ Reversing S β)

def nontrivial_of_reversingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {α : Loop M},
    Reversing S α → nontrivial α

def not_reversing_of_orientableType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M},
    Nonempty (Orientation S) → ∀ α : Loop M, ¬ Reversing S α

def exists_reversing_of_nonorientableType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M},
    ¬ Nonempty (Orientation S) → ∃ α : Loop M, Reversing S α

end Geo0701.LoopOrientation.Specs
