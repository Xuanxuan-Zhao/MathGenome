import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateRings
import Mathlib.RingTheory.Finiteness.Defs

noncomputable section
namespace GeoVolumeTwo.TateDivision
open Gauss
universe u
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

def mon (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (m : Fin n → ℕ) : Tate K n := ↑(AddMonoidAlgebra.single m (1 : K))

def X (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (i : Fin n) : Tate K n := mon K (Pi.single i 1)

def Inclusion (ι : Tate K n →ₐ[K] Tate K (n+1)) : Prop :=
  Isometry ι ∧ ∀ m : Fin n → ℕ, ι (mon K m) = mon K (Fin.snoc m 0)

def poly (ι : Tate K n →ₐ[K] Tate K (n+1)) {d : ℕ} (a : Fin d → Tate K n) :=
  ∑ i, ι (a i) * X K (Fin.last n) ^ (i : ℕ)

def Normalized (ι : Tate K n →ₐ[K] Tate K (n+1)) (f : Tate K (n+1)) (d : ℕ) : Prop :=
  ∃ (a : Fin d → Tate K n) (t : Tate K (n+1)), (∀ i, ‖a i‖ ≤ 1) ∧ ‖t‖ < 1 ∧
    (∀ m, m (Fin.last n) ≤ d → coeff t m = 0) ∧
    f = X K (Fin.last n) ^ d + poly ι a + t

def Triangular (σ : Tate K (n+1) ≃ₐ[K] Tate K (n+1)) : Prop :=
  Isometry σ ∧ σ (X K (Fin.last n)) = X K (Fin.last n) ∧
  ∃ N : Fin n → ℕ, ∀ i : Fin n,
    σ (X K i.castSucc) = X K i.castSucc + X K (Fin.last n) ^ N i

end GeoVolumeTwo.TateDivision

namespace GeoVolumeTwo.TateDivisionTypes
open Gauss TateDivision
universe u

def inclusion : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ), ∃ ι : Tate K n →ₐ[K] Tate K (n+1), Inclusion ι

def normalize : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ), ∀ ι : Tate K n →ₐ[K] Tate K (n+1), Inclusion ι →
    ∀ f : Tate K (n+1), f ≠ 0 →
      ∃ (c : K) (σ : Tate K (n+1) ≃ₐ[K] Tate K (n+1)) (b : (Tate K n)ˣ) (d : ℕ),
        ‖c • f‖ = 1 ∧ Triangular σ ∧ ‖(b : Tate K n)‖ = 1 ∧
        Normalized ι (ι b * σ (c • f)) d

def divide : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ), ∀ ι : Tate K n →ₐ[K] Tate K (n+1), Inclusion ι →
    ∀ (f : Tate K (n+1)) (d : ℕ), Normalized ι f d →
      ∀ g : Tate K (n+1), ∃ (q : Tate K (n+1)) (r : Fin d → Tate K n),
        g = q * f + poly ι r ∧ ‖q‖ ≤ ‖g‖ ∧ ‖poly ι r‖ ≤ ‖g‖ ∧
        ∀ q' r', g = q' * f + poly ι r' → q' = q ∧ r' = r

def finite : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ), ∀ ι : Tate K n →ₐ[K] Tate K (n+1), Inclusion ι →
    ∀ (f : Tate K (n+1)) (d : ℕ), Normalized ι f d →
      ((Ideal.Quotient.mk (Ideal.span {f})).comp ι.toRingHom).Finite

end GeoVolumeTwo.TateDivisionTypes
