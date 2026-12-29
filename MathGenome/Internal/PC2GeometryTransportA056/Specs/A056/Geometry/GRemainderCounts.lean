import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHalfOpenCones
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeCell

noncomputable section
open A056.GLattice
namespace A056.Geometry.HalfOpen
variable {d : ℕ} {D : Set (Set (E d))}

def integral (z : E d × ℝ) : Prop :=
  z.1 ∈ integerGrid ∧ ∃ n : ℤ, z.2 = n

def unitFrame (b : Frame d) : Prop :=
  ∀ i, (b i).1 ∈ integerGrid ∧ (b i).2 = 1

def box (b : Frame d) (u z : E d × ℝ) : Prop :=
  integral z ∧ ∀ i, if 0 < b.repr u i then b.repr z i ∈ Set.Ico (0 : ℝ) 1
    else b.repr z i ∈ Set.Ioc (0 : ℝ) 1

def steps (b : Frame d) (m : Fin (d+1) → ℕ) : E d × ℝ :=
  ∑ i, (m i : ℝ) • b i

def reflectBox (b : Frame d) (z : E d × ℝ) := (∑ i, b i) - z

def remainders (b : MaxCell D → Frame d) (u : E d × ℝ) (h : ℕ) :=
  {p : MaxCell D × (E d × ℝ) // box (b p.1) u p.2 ∧ p.2.2 = h}

def decomposeType : Prop :=
  ∀ {d : ℕ} (b : Frame d), unitFrame b → ∀ u z, integral z → piece b u z →
    ∃! p : (Fin (d+1) → ℕ) × (E d × ℝ), box b u p.2 ∧ z = steps b p.1 + p.2

def reflectionType : Prop :=
  ∀ {d : ℕ} (b : Frame d), unitFrame b → ∀ u, (∀ i, b.repr u i ≠ 0) →
    ∀ z, (box b u z ↔ box b (-u) (reflectBox b z)) ∧
      (reflectBox b z).2 = (d : ℝ) + 1 - z.2 ∧ reflectBox b (reflectBox b z) = z

def countsType : Prop :=
  ∀ {d : ℕ} (Q : Set (E d)), Bornology.IsBounded Q →
    ∀ {D : Set (Set (E d))} (b : MaxCell D → Frame d) (u : E d × ℝ),
    (∀ S, unitFrame (b S)) → u ∈ interior (cone Q) → (∀ S i, (b S).repr u i ≠ 0) →
    partition D b u (cone Q) → partition D b (-u) (interior (cone Q)) →
    (∀ S z, box (b S) u z → ∃ h : Fin (d+1), z.2 = (h.val : ℝ)) ∧
    (∀ h : ℕ, Finite (remainders b u h)) ∧
    (∀ k : ℕ, (((fun x => (k : ℝ) • x) '' Q) ∩ integerGrid).ncard =
      ∑ h : Fin (d+1), Nat.card (remainders b u h.val) * Nat.choose (k+d-h.val) d) ∧
    (∀ k : ℕ, 0 < k → (interior ((fun x => (k : ℝ) • x) '' Q) ∩ integerGrid).ncard =
      ∑ h : Fin (d+1), Nat.card (remainders b u h.val) * Nat.choose (k+h.val-1) d)

end A056.Geometry.HalfOpen
