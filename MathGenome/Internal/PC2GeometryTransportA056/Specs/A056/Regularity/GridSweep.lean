import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalPush

noncomputable section
open scoped ENNReal
namespace A056.GridSweep

variable {N : ℕ}

def change (δ η : ℝ) (v : E N) (i : Fin N) (x : E N) : E N :=
  WithLp.toLp 2 fun j => if j = i then gridCoordinate δ η (v j) (x j) else x j

def nearby (d : ℝ) (K : Set (E N)) : Set (E N) :=
  {y | ∃ x ∈ K, dist y x ≤ d}

abbrev Step (N : ℕ) :=
  ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain N (m+1)

def IsStep (δ η : ℝ) (v : E N) (i : Fin N) (S : Step N) : Prop :=
  (∀ (m : ℤ) (A : PolyhedralChain N m),
    IsHomotopyCurrent A.val id (change δ η v i) (S m A).val ∧
    polyhedralMass (S m A) ≤ ENNReal.ofReal (2*δ) * polyhedralMass A ∧
    currentSupport (S m A).val ⊆ nearby (2*δ) (currentSupport A.val)) ∧
  (∀ (k : ℕ) (p : PolyhedralOperations.Piece N k),
    (∃ u : E k, u ≠ 0 ∧ ∀ j : Fin N, j ≠ i → p.chart.linearIsometry u j = 0) →
    ∀ A : PolyhedralChain N k, A.val = p.act → S k A = 0) ∧
  ∀ A : PolyhedralChain N N, S N A = 0

abbrev Pushes (N : ℕ) :=
  ℕ → ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain N m

def total (P : Pushes N) (S : Fin N → Step N) : Step N :=
  fun m => ∑ i : Fin N, (S i m).comp (P i.val m)

def IsSweep (δ η : ℝ) (v : E N) (P : Pushes N) (S : Fin N → Step N) : Prop :=
  (∀ i, IsStep δ η v i (S i)) ∧
  (∀ r ≤ N, ∀ (m : ℤ) (A : PolyhedralChain N m),
    IsPushLimit A.val (partialCompression δ η v r) (P r m A).val ∧
    currentSupport (P r m A).val ⊆ nearby (2*N*δ) (currentSupport A.val) ∧
    ∀ B : PolyhedralChain N (m-1), B.val = currentBoundary A.val →
      (P r (m-1) B).val = currentBoundary (P r m A).val) ∧
  ∀ (m : ℤ) (A : PolyhedralChain N m),
    (∀ i : Fin N, currentSupport (S i m (P i.val m A)).val ⊆
      nearby (2*N*δ) (currentSupport A.val)) ∧
    currentSupport (total P S m A).val ⊆ nearby (2*N*δ) (currentSupport A.val) ∧
    ∀ B : PolyhedralChain N (m-1), B.val = currentBoundary A.val →
      (P N m A).val - A.val = fillingBoundary (m := m) (total P S m A) +
        (sub_add_cancel m 1 ▸ (total P S (m-1) B).val : AmbientCurrent N m)

namespace Spec

def single : Prop :=
  ∀ {N : ℕ} {δ η : ℝ} {v : E N}, 0 < δ → gridWidthOK η → v ∈ gridShifts N δ →
    ∀ i : Fin N, ∃ S, IsStep δ η v i S

def sweep : Prop :=
  ∀ {N : ℕ} {δ η : ℝ} {v : E N}, 0 < δ → gridWidthOK η → v ∈ gridShifts N δ →
    ∃ P S, IsSweep δ η v P S

end Spec
end A056.GridSweep
