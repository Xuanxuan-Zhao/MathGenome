import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_03_Correction
import Mathlib.Data.ZMod.Basic

namespace Specs.GEO02.Hensel

open Polynomial

/-- Level zero is the residue field. Level `k` has modulus `p^(k+1)`. -/
abbrev Coeff (p k : ℕ) := ZMod (p ^ (k + 1))

def reduce (p : ℕ) {a b : ℕ} (h : a ≤ b) : Coeff p b →+* Coeff p a :=
  ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) _

def residue (p k : ℕ) : Coeff p k →+* ZMod p :=
  ZMod.castHom (by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ k + 1 by omega)) _

def IsFactorization {p k n : ℕ} (F : Polynomial (Coeff p k))
    (g : Fin n → Polynomial (ZMod p)) (G : Fin n → Polynomial (Coeff p k)) : Prop :=
  (∀ i, (G i).Monic ∧ (G i).natDegree = (g i).natDegree ∧ (G i).map (residue p k) = g i) ∧
    (∏ i, G i) = F

def ResidueFactors {p n : ℕ} (g : Fin n → Polynomial (ZMod p)) : Prop :=
  (∀ i, (g i).Monic) ∧ (∀ i, 0 < (g i).natDegree) ∧
    Pairwise (fun i j => IsCoprime (g i) (g j))

/-- Any ordered factorization at one level has a unique extension to the next. -/
def liftStep : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (F : Polynomial (Coeff p (k + 1)))
    (g : Fin n → Polynomial (ZMod p)) (G : Fin n → Polynomial (Coeff p k)),
    F.Monic → ResidueFactors g →
    IsFactorization (F.map (reduce p (Nat.le_succ k))) g G →
    ∃! H, IsFactorization F g H ∧ ∀ i, (H i).map (reduce p (Nat.le_succ k)) = G i

/-- The full factorization, with both the order and residue degrees prescribed. -/
def hensel : Prop :=
  ∀ {p k n : ℕ} [Fact p.Prime] (F : Polynomial (Coeff p k))
    (g : Fin n → Polynomial (ZMod p)),
    F.Monic → ResidueFactors g → F.map (residue p k) = ∏ i, g i →
    ∃! G, IsFactorization F g G

end Specs.GEO02.Hensel
