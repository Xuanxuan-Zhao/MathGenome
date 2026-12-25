import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks

/-! The graph ideal for a finite family of polynomials and its contraction. -/

namespace JointGeometry.Specs.PolynomialRelations

open MvPolynomial

noncomputable section

universe u

def graphIdealType :=
  ∀ {k : Type u} [Field k] {s n : ℕ},
    (Fin s → MvPolynomial (Fin n) k) → Ideal (MvPolynomial (Fin (s + n)) k)

def graphIdealValue : graphIdealType :=
  fun {_} _ {s n} f =>
    Ideal.span (Set.range fun i : Fin s =>
      X (VariableBlocks.retainedIndexValue s n i) -
        rename (VariableBlocks.addedIndexValue s n) (f i))

def jointSubstitutionType :=
  ∀ {k : Type u} [Field k] {s n : ℕ},
    (Fin s → MvPolynomial (Fin n) k) →
      MvPolynomial (Fin (s + n)) k →ₐ[k] MvPolynomial (Fin n) k

def jointSubstitutionValue : jointSubstitutionType :=
  fun f => aeval (Fin.append f X)

def sub_mem_graphIdealType : Prop :=
  ∀ {k : Type u} [Field k] {s n : ℕ} (f : Fin s → MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin (s + n)) k),
    p - rename (VariableBlocks.addedIndexValue s n) (jointSubstitutionValue f p) ∈
      graphIdealValue f

def ker_jointSubstitutionType : Prop :=
  ∀ {k : Type u} [Field k] {s n : ℕ} (f : Fin s → MvPolynomial (Fin n) k),
    RingHom.ker (jointSubstitutionValue f).toRingHom = graphIdealValue f

def ker_aeval_eq_contractionType : Prop :=
  ∀ {k : Type u} [Field k] {s n : ℕ} (f : Fin s → MvPolynomial (Fin n) k),
    RingHom.ker (aeval f).toRingHom = VariableBlocks.contractionValue (graphIdealValue f)

end

end JointGeometry.Specs.PolynomialRelations
