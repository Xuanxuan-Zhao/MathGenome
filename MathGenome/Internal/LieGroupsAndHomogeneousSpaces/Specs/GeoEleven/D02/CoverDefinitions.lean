import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringLifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Based covering spaces for GEO-11, D02.01 and D02.02. -/

namespace GeoElevenSpecs.D02

universe u v w

set_option linter.checkUnivs false in
def BasedCoverType : Type (max (u + 1) (v + 1)) :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B],
    (E → B) → E → B → Prop

/-- A surjective covering projection carrying the chosen point to the basepoint. -/
def BasedCover {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E) (b : B) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ p e = b

set_option linter.checkUnivs false in
def BasedCoverEquivType : Type (max (u + 1) (v + 1) (w + 1)) :=
  ∀ {E : Type u} {D : Type w} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace B],
    (E → B) → (D → B) → E → D → Prop

/-- For two based covers of the same base, a pointed homeomorphism over the base. -/
def BasedCoverEquiv {E : Type u} {D : Type w} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace B]
    (p : E → B) (q : D → B) (e : E) (d : D) : Prop :=
  ∃ F : E ≃ₜ D, F e = d ∧ ∀ x, q (F x) = p x

/-- A based cover is universal when its total space is simply connected. -/
def BasedUniversalCover {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E) (b : B) : Prop :=
  BasedCover p e b ∧ SimplyConnectedSpace E

def Pi1Type : Type (v + 1) :=
  ∀ (B : Type v) [TopologicalSpace B], B → Type v

/-- The P202 fundamental group, with multiplication in traversal order. -/
abbrev Pi1 (B : Type v) [TopologicalSpace B] (b : B) : Type v :=
  P202Specs.Topology.Pi1 B b

namespace Expected

def basedCover_iff_covering : Prop :=
  ∀ (E : Type u) (B : Type v) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E) (b : B),
    BasedCover p e b ↔ P202Specs.Topology.Covering p ∧ p e = b

def loopClass_trans : Prop :=
  ∀ (B : Type v) [TopologicalSpace B] (b : B) (a c : Path b b),
    P202Specs.Topology.loopClass (a.trans c) =
      P202Specs.Topology.loopClass a * P202Specs.Topology.loopClass c

def pi1_unop_mul : Prop :=
  ∀ (B : Type v) [TopologicalSpace B] (b : B) (a c : Pi1 B b),
    (a * c).unop = (c.unop : FundamentalGroup B b) * a.unop

end Expected
end GeoElevenSpecs.D02
