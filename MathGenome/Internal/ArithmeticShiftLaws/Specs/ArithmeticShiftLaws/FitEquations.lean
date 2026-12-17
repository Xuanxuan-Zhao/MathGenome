import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FitSystem
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AlgebraEquations

open scoped BigOperators

namespace ArithmeticShiftLaws.FitEquationsSpec

open AlgebraEquationsSpec (Coordinate MultiplicationVariable AlgebraEquationIndex)
open GermsSpec (IntrinsicData RowDual rowEvalOne)
open PrimeSpacesSpec (PrimeSpace primeSpaceUnit)

noncomputable section

/-- Variables for the ambient multiplication and the matrices of the local maps,
the observation, the quotient, and a linear right inverse of the quotient. -/
abbrev FitVariable (d s b : ℕ) (Q : Finset ℕ) (e : Q → ℕ) :=
  MultiplicationVariable d ⊕
    ((Σ p : Q, Fin (e p)) × Coordinate d) ⊕
    Coordinate d ⊕ (Coordinate s × Fin b) ⊕ (Fin b × Coordinate s)

/-- Indices for the algebra laws, subalgebra closure, the unit conditions,
multiplicativity and split surjectivity of the quotient, and the table. -/
abbrev FitEquationIndex (d s b : ℕ) (Q : Finset ℕ) (e : Q → ℕ) :=
  AlgebraEquationIndex d ⊕
    (Coordinate s × Coordinate s × {k : Coordinate d // s + 1 ≤ k.val}) ⊕
    (Q × Coordinate d) ⊕ Fin b ⊕ (Coordinate s × Coordinate s × Fin b) ⊕
    (Fin b × Fin b) ⊕ (Coordinate s × (∀ p : Q, Fin (e p)))

open MvPolynomial in
/-- Product coordinates starting at the selected subalgebra basis vector. -/
def fitProduct {d s b : ℕ} {Q : Finset ℕ} {e : Q → ℕ}
    (h : s ≤ d) (i : Coordinate s) (ν : ∀ p : Q, Fin (e p)) (ps : List Q) :
    Coordinate d → MvPolynomial (FitVariable d s b Q e) ℂ :=
  ps.foldr (fun p w k => ∑ a : Coordinate d, ∑ c : Coordinate d,
    X (.inr (.inl (⟨p, ν p⟩, a))) * w c * X (.inl (a, c, k)))
    (fun k => if Fin.castLE (Nat.succ_le_succ h) i = k then 1 else 0)

open MvPolynomial in
/-- The finite polynomial system in adapted coordinates. The positive ambient
and subalgebra dimensions are the successors of the parameters d and s. -/
def fitEquation {F : ℕ → ℂ} (B : IntrinsicData F) {Q : Finset ℕ}
    (T : FitSystemSpec.FitTable F Q) {d s b : ℕ} {e : Q → ℕ} (h : s ≤ d)
    (β : Module.Basis (Fin b) ℂ (RowDual F))
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val))
    (r : FitEquationIndex d s b Q e) : MvPolynomial (FitVariable d s b Q e) ℂ :=
  let inc := Fin.castLE (Nat.succ_le_succ h)
  let c (i j k : Coordinate d) : MvPolynomial (FitVariable d s b Q e) ℂ := X (.inl (i, j, k))
  let j (p : Q) (a : Fin (e p)) (k : Coordinate d) : MvPolynomial (FitVariable d s b Q e) ℂ := X (.inr (.inl (⟨p, a⟩, k)))
  let l (k : Coordinate d) : MvPolynomial (FitVariable d s b Q e) ℂ := X (.inr (.inr (.inl k)))
  let π (i : Coordinate s) (k : Fin b) : MvPolynomial (FitVariable d s b Q e) ℂ := X (.inr (.inr (.inr (.inl (i, k)))))
  let ρ (k : Fin b) (i : Coordinate s) : MvPolynomial (FitVariable d s b Q e) ℂ := X (.inr (.inr (.inr (.inr (k, i)))))
  match r with
  | .inl r => rename Sum.inl (map (algebraMap ℚ ℂ) (AlgebraEquationsSpec.algebraEquation d r))
  | .inr (.inl (i, i', k)) => c (inc i) (inc i') k.val
  | .inr (.inr (.inl (p, k))) =>
      (∑ a, C ((ε p).repr (primeSpaceUnit F p.val) a) * j p a k) -
        (if (0 : Coordinate d) = k then 1 else 0)
  | .inr (.inr (.inr (.inl k))) => π 0 k - C (β.repr (rowEvalOne F) k)
  | .inr (.inr (.inr (.inr (.inl (i, i', k))))) =>
      (∑ a, c (inc i) (inc i') (inc a) * π a k) -
        ∑ u, ∑ v, π i u * π i' v * C (β.repr (B.mul (β u) (β v)) k)
  | .inr (.inr (.inr (.inr (.inr (.inl (k, k')))))) =>
      (∑ i, ρ k i * π i k') - (if k = k' then 1 else 0)
  | .inr (.inr (.inr (.inr (.inr (.inr (i, ν)))))) =>
      (∑ k, l k * fitProduct (b := b) h i ν (Q.attach.sort (·.val ≤ ·.val)) k) -
        ∑ k, π i k * C (T (fun p => ε p (ν p)) (β k))

def fitSystem_iff_fitEquationsStatement : Prop :=
  ∀ {F : ℕ → ℂ} (B : IntrinsicData F) {Q : Finset ℕ}
    (T : FitSystemSpec.FitTable F Q) {d s b : ℕ} {e : Q → ℕ} (h : s ≤ d)
    (β : Module.Basis (Fin b) ℂ (RowDual F))
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val)),
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A)
      (S : FitSystemSpec.FitSystem F B Q T A),
      Module.finrank ℂ A = d + 1 ∧ Module.finrank ℂ S.subalgebra = s + 1) ↔
    (∃ z : FitVariable d s b Q e → ℂ,
      ∀ r, MvPolynomial.aeval z (fitEquation B T h β ε r) = 0)

abbrev fitProductType := type_of% @fitProduct
abbrev fitEquationType := type_of% @fitEquation

end
end ArithmeticShiftLaws.FitEquationsSpec
