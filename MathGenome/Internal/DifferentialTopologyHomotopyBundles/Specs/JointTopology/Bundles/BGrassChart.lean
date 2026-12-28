import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BWeight
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2

noncomputable section
namespace JointTopology.Bundles.Grass.Charts
open Frames FrameEquivalence Specs.Geo0702.Core.Principal
variable {K : Type} [RCLike K] {r : ℕ} {s : WithTop ℕ}

abbrev Index (r : ℕ) := Fin r ↪o ℕ

def block (i : Index r) (a : Stiefel K r s) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun j k => columns a k (i j)

def weight (i : Index r) (w : Plane K r s) : ℝ :=
  ‖(block i w.represented.choose).det‖ ^ 2

def domain (i : Index r) : Set (Plane K r s) := {w | 0 < weight i w}

/-- The coordinate matrix of the section is lower triangular, as in
Gram-Schmidt on the projected axes. The last sign can change on the other sheet. -/
def normalized (oriented : Bool) (i : Index r) (a : Stiefel K r s) : Prop :=
  (∀ j k, j < k → block i a j k = 0) ∧
  ∀ j, oriented = false ∨ j.val + 1 < r →
    ∃ t : ℝ, 0 < t ∧ block i a j j = (t : K)

def MinorData (K : Type) [RCLike K] (r : ℕ) (s : WithTop ℕ)
    [TopologicalSpace (Plane K r s)] : Prop :=
  (∀ i (a : Stiefel K r s), weight i (spanMap a) = ‖(block i a).det‖ ^ 2) ∧
  (∀ i : Index r, Continuous (weight i : Plane K r s → ℝ)) ∧
  (∀ w : Plane K r s, (Function.support fun i => weight i w).Finite ∧
    ∑ᶠ i, weight i w = 1) ∧
  NumerableCover (domain (K := K) (r := r) (s := s))

def Standard (K : Type) [RCLike K] (r : ℕ) (s : WithTop ℕ)
    [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)] : Prop :=
  ∃ B : PrincipalBundle (isometryGroup K r) (Plane K r s) (Stiefel K r s),
    B.proj = spanMap ∧ B.action.act = Grass.right ∧ NumerablePrincipal B ∧
    ∀ i, ∃ c ∈ B.charts, c.baseSet = domain i ∧ ∀ x, normalized false i (c.section x)

def Special (r : ℕ) (s : WithTop ℕ) [TopologicalSpace (Stiefel ℝ r s)]
    [TopologicalSpace (Plane ℝ r s)] [TopologicalSpace (Oriented r s)] : Prop :=
  Continuous (forget : Oriented r s → Plane ℝ r s) ∧
  NumerableCover (fun i => (forget : Oriented r s → Plane ℝ r s) ⁻¹' domain i) ∧
  (∀ i : Index r, ∃ e : ((forget : Oriented r s → Plane ℝ r s) ⁻¹' domain i) ≃ₜ
    (↥(domain i : Set (Plane ℝ r s)) × Bool), ∀ x, (e x).1.val = forget x.val) ∧
  ∃ B : PrincipalBundle (rotationGroup r) (Oriented r s) (Stiefel ℝ r s),
    B.proj = orientedSpan ∧ B.action.act = (fun a g => Grass.right a g.val) ∧
    NumerablePrincipal B ∧ ∀ i, ∃ c ∈ B.charts, c.baseSet = forget ⁻¹' domain i ∧
      ∀ x, normalized true i (c.section x)

def associatedType : Prop :=
  ∀ {K : Type} [RCLike K] {r : ℕ} {s : WithTop ℕ}
    [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)]
    (B : PrincipalBundle (isometryGroup K r) (Plane K r s) (Stiefel K r s)),
    B.proj = spanMap → B.action.act = Grass.right →
    ∃ e : AssociatedTotal B (standardPerm (isometryGroup K r).subtype) ≃ₜ Tautological K r s,
      ∀ a v, e (associatedMk B _ a v) = evaluate (a,v)

def associatedOrientedType : Prop :=
  ∀ {r : ℕ} {s : WithTop ℕ}
    [TopologicalSpace (Stiefel ℝ r s)] [TopologicalSpace (Oriented r s)]
    (B : PrincipalBundle (rotationGroup r) (Oriented r s) (Stiefel ℝ r s)),
    B.proj = orientedSpan → B.action.act = (fun a g => Grass.right a g.val) →
    ∃ e : AssociatedTotal B (standardPerm
      ((isometryGroup ℝ r).subtype.comp (rotationGroup r).subtype)) ≃ₜ OrientedTautological r s,
      ∀ a v, e (associatedMk B _ a v) = evaluateOriented (a,v)

def quotientType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, Topology.IsQuotientMap (spanMap : Stiefel K r (↑N) → Plane K r (↑N))) ∧
  Topology.IsQuotientMap (spanMap : Stiefel K r ⊤ → Plane K r ⊤)

def orientedQuotientType : Prop := ∀ (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, Topology.IsQuotientMap (orientedSpan : Stiefel ℝ r (↑N) → Oriented r (↑N))) ∧
  Topology.IsQuotientMap (orientedSpan : Stiefel ℝ r ⊤ → Oriented r ⊤)

def framesT2Type : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, T2Space (Stiefel K r (↑N))) ∧
  T2Space (Stiefel K r ⊤)

def planesT2Type : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, T2Space (Plane K r (↑N))) ∧
  T2Space (Plane K r ⊤)

def orientedT2Type : Prop := ∀ (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, T2Space (Oriented r (↑N))) ∧
  T2Space (Oriented r ⊤)

def minorsType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, MinorData K r (↑N)) ∧
  MinorData K r ⊤

def principalType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, Standard K r (↑N)) ∧
  Standard K r ⊤

def rotationsType : Prop := ∀ (r : ℕ), 1 ≤ r →
  (∀ N : ℕ, Special r (↑N)) ∧
  Special r ⊤

end JointTopology.Bundles.Grass.Charts
