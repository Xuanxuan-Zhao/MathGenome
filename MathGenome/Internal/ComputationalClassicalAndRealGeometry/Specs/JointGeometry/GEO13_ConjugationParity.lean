import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine

namespace Specs.JointGeometry.GEO13_ConjugationParity

open RealAffine GEO13_ComplexEuler GEO13_EulerIntegral

/-- The same finite list of cleared equations over either coefficient extension. -/
def clearedGraph {n k : ℕ} {K : Type*} [Field K] (a : ℝ →+* K)
    (d : Finset (Poly n)) (g p q : Fin k → Poly n) :
    Set (Fin (n + 1) → K) :=
  {w | (∀ e ∈ d, MvPolynomial.eval (Fin.tail w) (MvPolynomial.map a e) = 0) ∧
    ∃ i, MvPolynomial.eval (Fin.tail w) (MvPolynomial.map a (g i)) ≠ 0 ∧
      MvPolynomial.eval (Fin.tail w) (MvPolynomial.map a (q i)) ≠ 0 ∧
      w 0 * MvPolynomial.eval (Fin.tail w) (MvPolynomial.map a (q i)) =
        MvPolynomial.eval (Fin.tail w) (MvPolynomial.map a (p i))}

def complexFiber {n : ℕ} (Z : Set (Fin (n + 1) → ℂ)) (t : ℂ) :
    Set (Fin n → ℂ) :=
  {z | Fin.cons t z ∈ Z}

def realFiber {n : ℕ} {X : Set (Point n)} (f : X → ℝ) (t : ℝ) :
    Set (Point n) :=
  {x | ∃ hx : x ∈ X, f ⟨x, hx⟩ = t}

def conjugationParityStatement : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (f : X → ℝ), isAlgebraic X → isRegular f →
    ∃ (d : Finset (Poly n)) (k : ℕ) (g p q : Fin k → Poly n),
      (∀ t x, Fin.cons t x ∈ clearedGraph (RingHom.id ℝ) d g p q ↔
        x ∈ realFiber f t) ∧
      let Z := clearedGraph Complex.ofRealHom d g p q
      IsComplexConstructible Z ∧
      (∀ w, (fun j => star (w j)) ∈ Z ↔ w ∈ Z) ∧
      ∀ t : ℝ,
        {z ∈ complexFiber Z (t : ℂ) | ∀ i, star (z i) = z i} =
          (fun x : Point n => fun i => (x i : ℂ)) '' realFiber f t ∧
        Int.ModEq 2 (complexEulerCharacteristic (complexFiber Z (t : ℂ)))
          (eulerCharacteristic (realFiber f t))

end Specs.JointGeometry.GEO13_ConjugationParity
