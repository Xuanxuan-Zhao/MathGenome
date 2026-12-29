import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GermAlgebra
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
open Filter Topology Polynomial
namespace FourVolumes.AN05

def mulDet {R : Type} [CommRing R] {P : R[X]} (h : P.Monic) (Q : R[X]) : R :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h).basis (AdjoinRoot.mk P Q)).det

variable {n : ℕ}

def PolynomialRep (P : (Rn n)[X]) (p : (Cn n → ℂ)[X]) : Prop :=
  p.map (Germ.coeRingHom (𝓝 (0 : Cn n))) = P.map (germRing 0).subtype

def fiberPoly (p : (Cn n → ℂ)[X]) (z : Cn n) := p.map (Pi.evalRingHom _ z)

namespace Expected

def mulDetBezout : Prop := ∀ {R : Type} [CommRing R] {P : R[X]} (h : P.Monic) (Q : R[X]),
  ∃ B T : R[X], C (mulDet h Q) = B * P + T * Q

def mulDetEmpty : Prop := ∀ {R : Type} [CommRing R] {P : R[X]} (h : P.Monic) (Q : R[X]),
  P.natDegree = 0 → mulDet h Q = 1

def mulDetReps : Prop := ∀ {n} {P : (Rn n)[X]}, P.Monic → ∀ Q : (Rn n)[X],
  ∃ p q, PolynomialRep P p ∧ p.Monic ∧ PolynomialRep Q q

def mulDetRoots : Prop := ∀ {n} {P : (Rn n)[X]} (h : P.Monic) (Q : (Rn n)[X])
    {p q} (hp : PolynomialRep P p), p.Monic → PolynomialRep Q q →
    ∀ D : Cn n → ℂ, (D : Germ (𝓝 (0 : Cn n)) ℂ) = (mulDet h Q).val →
    ∀ᶠ z in 𝓝 (0 : Cn n), D z = 0 ↔ ∃ w, (fiberPoly p z).IsRoot w ∧ (fiberPoly q z).IsRoot w

def mulDetMultiple : Prop := ∀ {n} {P : (Rn n)[X]} (h : P.Monic) {p},
    PolynomialRep P p → p.Monic →
    ∀ D : Cn n → ℂ, (D : Germ (𝓝 (0 : Cn n)) ℂ) = (mulDet h P.derivative).val →
    ∀ᶠ z in 𝓝 (0 : Cn n), D z = 0 ↔ ∃ w, 1 < (fiberPoly p z).rootMultiplicity w

def clusterBezout : Prop := ∀ {n} {P Q : (Rn n)[X]}, P.Monic →
  IsCoprime (P.map (germValue 0)) (Q.map (germValue 0)) → IsCoprime P Q
end Expected
end FourVolumes.AN05
