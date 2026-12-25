import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Parameters
import Mathlib.LinearAlgebra.Dual.Defs

namespace JointGeometry.Specs.GEO02_D03_A02_Pairing

universe u

/-- Linear parameters compatible with the line quotient and a perfect
multiplication pairing induced by a homogeneous functional. A monomial of
degree (k) in the functional's value on degree (j) has (k+s=j). -/
def perfectMultiplicationPairingType : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K] (n d : ℕ), 2 ≤ n → 3 ≤ d →
    let S := MvPolynomial (Fin (n + 1)) K
    let R := MvPolynomial (Fin 2) K
    ∀ (g : List S), g.length = n - 1 →
      (∀ f ∈ g, f.IsHomogeneous d) → RingTheory.Sequence.IsRegular S g →
      ∀ (line : S →ₐ[K] R), Function.Surjective line →
        (∀ (f : S) (j : ℕ), f.IsHomogeneous j → (line f).IsHomogeneous j) →
        Ideal.ofList g ≤ RingHom.ker line.toRingHom →
      ∃ w : Fin 2 → S,
        (∀ i, (w i).IsHomogeneous 1) ∧
        (∃ e : R ≃ₐ[K] R, ∀ i, e (MvPolynomial.X i) = line (w i)) ∧
        RingTheory.Sequence.IsRegular S (g ++ [w 0, w 1]) ∧
        ringKrullDim (S ⧸ Ideal.ofList (g ++ [w 0, w 1])) = 0 ∧
        let T := S ⧸ Ideal.ofList g
        let q := Ideal.Quotient.mk (Ideal.ofList g)
        let param : R →ₐ[K] T := MvPolynomial.aeval (fun i => q (w i))
        letI : Algebra R T := param.toRingHom.toAlgebra
        ∃ (r : ℕ) (b : Module.Basis (Fin r) R T),
          (∀ i, ∃ (a : ℕ) (f : S), f.IsHomogeneous a ∧ q f = b i) ∧
          ∃ (s : ℕ) (ell : T →ₗ[R] R) (P : T ≃ₗ[R] Module.Dual R T),
            (∀ x y, P x y = ell (x * y)) ∧
            ∀ (f : S) (j : ℕ), f.IsHomogeneous j →
              ∀ m, (ell (q f)).coeff m ≠ 0 → m.degree + s = j

end JointGeometry.Specs.GEO02_D03_A02_Pairing
