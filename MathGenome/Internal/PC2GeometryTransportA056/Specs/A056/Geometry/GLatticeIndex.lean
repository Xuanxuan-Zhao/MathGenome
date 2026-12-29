import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData

open scoped ENNReal
namespace A056.GLattice.Spec

def cell_transversal : Prop :=
  ∀ {r : ℕ} (B C : E r ≃ₗ[ℝ] E r), lattice C ≤ lattice B →
    (cell C ∩ (lattice B : Set (E r))).Finite ∧
    ∀ x ∈ lattice B, ∃! y : E r, y ∈ cell C ∩ (lattice B : Set (E r)) ∧ x - y ∈ lattice C

def covolume_index : Prop :=
  ∀ {r : ℕ} (B C : E r ≃ₗ[ℝ] E r), lattice C ≤ lattice B →
    0 < index (lattice B) (lattice C) ∧
    covolume C = (index (lattice B) (lattice C) : ℝ≥0∞) * covolume B

def spanCell_transversal : Prop :=
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B C : E r ≃ₗ[ℝ] E r),
    embed e (lattice C) ≤ embed e (lattice B) →
    (spanCell e C ∩ (embed e (lattice B) : Set (E n))).Finite ∧
    ∀ x ∈ embed e (lattice B), ∃! y : E n,
      y ∈ spanCell e C ∩ (embed e (lattice B) : Set (E n)) ∧ x - y ∈ embed e (lattice C)

def spanVolume_index : Prop :=
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B C : E r ≃ₗ[ℝ] E r),
    embed e (lattice C) ≤ embed e (lattice B) →
    0 < index (embed e (lattice B)) (embed e (lattice C)) ∧
    spanVolume e (spanCell e C) =
      (index (embed e (lattice B)) (embed e (lattice C)) : ℝ≥0∞) * spanVolume e (spanCell e B)

end A056.GLattice.Spec
