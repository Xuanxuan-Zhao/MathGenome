import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

/-! # Canonical reduced Gröbner bases -/

universe u v

namespace Specs.JointGeometry.Groebner

open MvPolynomial
open _root_.JointGeometry.Groebner (DivisionState)


def existsReducedGroebnerBasisType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)),
    ∃ H : List (MvPolynomial (Fin n) K), isReducedGroebnerBasisValue m I H

def reducedGroebnerBasisPermType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K))
    (G H : List (MvPolynomial (Fin n) K)),
    isReducedGroebnerBasisValue m I G → isReducedGroebnerBasisValue m I H → G.Perm H

def reducedGroebnerBasisMinimalLeadersType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K))
    (H : List (MvPolynomial (Fin n) K)),
    isReducedGroebnerBasisValue m I H →
      ∀ a : (Fin n →₀ ℕ), (∃ h ∈ H, m.degree h = a) ↔
        Minimal (fun b : (Fin n →₀ ℕ) => monomial b (1 : K) ∈ initialIdealValue m I) a

def reducedGroebnerBasisBotType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (H : List (MvPolynomial (Fin n) K)),
    isReducedGroebnerBasisValue m (⊥ : Ideal (MvPolynomial (Fin n) K)) H ↔ H = []

/-- Select one representative per minimal leader, normalize it to be monic,
and divide its tail by the input basis. The members of the reduced basis are
exactly the outputs of this construction. -/
def existsReducedGroebnerBasisFromBasisType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K))
    (G : List (MvPolynomial (Fin n) K)),
    isGroebnerBasisValue m I G →
      ∃ H : List (MvPolynomial (Fin n) K), isReducedGroebnerBasisValue m I H ∧
        ∀ h : (MvPolynomial (Fin n) K), h ∈ H ↔
          ∃ g ∈ G,
            Minimal (fun b : (Fin n →₀ ℕ) => monomial b (1 : K) ∈ initialIdealValue m I) (m.degree g) ∧
            ∃ (states : List (DivisionState (MvPolynomial (Fin n) K) G.length)) (q : Fin G.length → (MvPolynomial (Fin n) K)) (r : (MvPolynomial (Fin n) K)),
              isDivisionTraceValue m G
                (C (m.leadingCoeff g)⁻¹ * g - leadingMonomialValue m g) states q r ∧
              h = leadingMonomialValue m g + r

end Specs.JointGeometry.Groebner
