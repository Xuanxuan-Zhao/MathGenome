import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Sqrt

namespace LocalUniformity.HasseTestSpec

open Polynomial

/-- The auxiliary polynomial for one nonzero norm fiber of a reduced rational function. -/
def auxiliaryPolynomialStatement : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (A B : (ZMod p)[X]) (β b : ZMod p),
      IsCoprime A B → A.rootMultiplicity β = 1 → B.eval β ≠ 0 → b ≠ 0 →
      let q := p ^ n
      let h := p - 1
      let S := (q - 1) / h
      let D := A.natDegree + B.natDegree
      let K := Nat.sqrt (S / (2 * D * h))
      8 * D * h ≤ S →
      ∃ P : (ZMod p)[X], P ≠ 0 ∧
        P.natDegree ≤ q * K + S - 1 + D * (h - 1) * S ∧
        ∀ c : GaloisField p n,
          let a := A.eval₂ (algebraMap (ZMod p) (GaloisField p n)) c
          let d := B.eval₂ (algebraMap (ZMod p) (GaloisField p n)) c
          a * d ≠ 0 → (a / d) ^ S = algebraMap (ZMod p) (GaloisField p n) b →
          h * K ≤ (P.map (algebraMap (ZMod p) (GaloisField p n))).rootMultiplicity c

end LocalUniformity.HasseTestSpec
