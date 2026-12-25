import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace JointGeometry.Specs.GEO02_D03_A02_Parameters

universe u

/-- Linear parameters for the two-dimensional homogeneous complete intersection,
together with a finite homogeneous basis over their polynomial ring. The graded
surjection represents the specified coordinate ring of the projective line. -/
def linearParametersType : Prop :=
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
        let param : R →ₐ[K] T :=
          MvPolynomial.aeval (fun i => Ideal.Quotient.mk (Ideal.ofList g) (w i))
        letI : Algebra R T := param.toRingHom.toAlgebra
        ∃ (r : ℕ) (b : Module.Basis (Fin r) R T),
          ∀ j, ∃ (a : ℕ) (f : S), f.IsHomogeneous a ∧
            Ideal.Quotient.mk (Ideal.ofList g) f = b j

end JointGeometry.Specs.GEO02_D03_A02_Parameters
