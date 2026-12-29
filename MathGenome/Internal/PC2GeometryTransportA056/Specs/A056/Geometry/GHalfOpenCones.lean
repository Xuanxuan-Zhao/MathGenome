import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

noncomputable section
open Filter Topology Module
namespace A056.Geometry.HalfOpen
variable {d : ℕ}

def cone (Q : Set (E d)) : Set (E d × ℝ) :=
  {z | 0 ≤ z.2 ∧ ∃ x ∈ Q, z.1 = z.2 • x}

def MaxCell (D : Set (Set (E d))) :=
  {S : Set (E d) // S ∈ D ∧ ∀ T ∈ D, S ⊆ T → T ⊆ S}

abbrev Frame (d : ℕ) := Basis (Fin (d+1)) ℝ (E d × ℝ)

def piece (b : Frame d) (u z : E d × ℝ) : Prop :=
  ∀ i, 0 < b.repr z i ∨ (b.repr z i = 0 ∧ 0 < b.repr u i)

def partition (D : Set (Set (E d))) (b : MaxCell D → Frame d)
    (u : E d × ℝ) (C : Set (E d × ℝ)) : Prop :=
  (∀ z, (z ∈ C ↔ ∃ S, piece (b S) u z) ∧
    ∀ S T, piece (b S) u z → piece (b T) u z → S = T) ∧
  ∀ z S, piece (b S) u z ↔
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < (b S).repr (z + t • u) i

def halfOpenType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ Q : Set (E d), IsPolytope Q → Q.Nonempty → affineDim Q = d →
    (∀ x ∈ Q.extremePoints ℝ, ∀ j, ∃ n : ℤ, x j = n) →
    ∃ D : Set (Set (E d)), IsTriangulation D Q ∧ complexVertices D = Q.extremePoints ℝ ∧
    ∃ (b : MaxCell D → Frame d) (u : E d × ℝ),
      (∀ S, (∀ i, b S i ∈ (fun x => (x, (1 : ℝ))) '' Q.extremePoints ℝ) ∧
        S.val = convexHull ℝ (Set.range fun i => (b S i).1) ∧
        ∀ z, z ∈ cone S.val ↔ ∀ i, 0 ≤ (b S).repr z i) ∧
      u ∈ interior (cone Q) ∧ (∀ S i, (b S).repr u i ≠ 0) ∧
      (0 : E d × ℝ) ∈ cone Q ∧
      partition D b u (cone Q) ∧ partition D b (-u) (interior (cone Q)) ∧
      ∀ t : ℝ, 0 < t → {x | (x,t) ∈ interior (cone Q)} =
        interior ((fun x => t • x) '' Q)
end A056.Geometry.HalfOpen
