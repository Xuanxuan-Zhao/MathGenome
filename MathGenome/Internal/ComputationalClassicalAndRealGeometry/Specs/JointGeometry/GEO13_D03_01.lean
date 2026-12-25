import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Samples

namespace JointGeometry.BoundedCertificate

open OrderedRing
open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate SizeLE)
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CertificateSamples
open JointGeometry.Specs.CAD.Truth (realPoint)

namespace ExactSearch

/-- In the coefficient equations, name the input coefficients and keep the
certificate coefficients as free coordinates for the algebraic sampler. -/
def branch (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B) :
    Formula (ℚ ⊕ Fin p) (witnessCount n ng nh nf B) :=
  (matrix L B b).replace (Term.const ∘ Sum.inl)
    (Fin.append (Term.const ∘ Sum.inr) Term.var)

abbrev Output (n ng nh nu nf B : ℕ) :=
  Exponents nh nu B × Codes (witnessCount n ng nh nf B)

/-- Check the coefficient equations using exact arithmetic on the proposed codes. -/
def check (s : Solver) (L : Layout n ng nh nu nf p) (B : ℕ)
    (c : Codes p) (o : Output n ng nh nu nf B) : Bool :=
  JointGeometry.Specs.CertificateSamples.check s.backend c (branch L B o.1) o.2

/-- Search the finite exponent list for a verified algebraic witness. -/
def search (s : Solver) (L : Layout n ng nh nu nf p) (B : ℕ) (c : Codes p) :
    Option (Output n ng nh nu nf B) :=
  (Encodable.sortedUniv (Exponents nh nu B)).findSome? fun b =>
    (solveUsing s.backend s.run c (branch L B b)).map fun w => (b, w)

def SearchType := ∀ {n ng nh nu nf p : ℕ}, Solver → Layout n ng nh nu nf p →
  (B : ℕ) → Codes p → Option (Output n ng nh nu nf B)
def SearchValue : SearchType := @search

def CheckType := ∀ {n ng nh nu nf p : ℕ}, Solver → Layout n ng nh nu nf p →
  (B : ℕ) → Codes p → Output n ng nh nu nf B → Bool
def CheckValue : CheckType := @check

universe u

/-- The formula works for any finite coefficient layout and all real closed fields. -/
def UniformEncoding : Prop := TestCorrect.{u}
def UniformInputs : Prop := LayoutRepresents.{u}

/-- Both real and algebraic certificates are decided by the same finite search.
The returned witness codes give the displayed identity with the required bounds,
and give an identity excluding real solutions after embedding the coefficients. -/
def SearchCorrectFor (s : Solver) : Prop :=
  ∀ {n ng nh nu nf p B : ℕ} (L : Layout n ng nh nu nf p)
    (c : Codes p) (a : Fin p → RealAlgebraic), Encodes c a →
    ((search s L B c).isSome = true ↔
      HasBoundedCertificate (L.system (realPoint a)) (RingHom.id ℝ) B) ∧
    ((search s L B c).isSome = true ↔
      HasBoundedCertificate (L.system a) (RingHom.id RealAlgebraic) B) ∧
    ∀ o, search s L B c = some o →
      check s L B c o = true ∧
      ∃ w : Fin (witnessCount n ng nh nf B) → RealAlgebraic,
        Encodes o.2 w ∧
        (decode n ng nh nu nf B p o.1 (Fin.append a w)).IsCertificate
          (L.system a) (RingHom.id RealAlgebraic) ∧
        SizeLE (decode n ng nh nu nf B p o.1 (Fin.append a w)) B ∧
        (decode n ng nh nu nf B p o.1 (Fin.append (realPoint a) (realPoint w))).IsCertificate
          (L.system (realPoint a)) (RingHom.id ℝ) ∧
        ¬ (L.system (realPoint a)).Feasible (RingHom.id ℝ)

def SearchCorrect : Prop := ∀ s : Solver, s.Exact → SearchCorrectFor s

def CheckCorrect : Prop :=
  ∀ (s : Solver), s.backend.Exact → ∀ {n ng nh nu nf p B : ℕ}
    (L : Layout n ng nh nu nf p) (c : Codes p) (a : Fin p → RealAlgebraic),
    Encodes c a → ∀ o : Output n ng nh nu nf B,
    check s L B c o = true ↔
      ∃ w : Fin (witnessCount n ng nh nf B) → RealAlgebraic,
        Encodes o.2 w ∧
        (decode n ng nh nu nf B p o.1 (Fin.append a w)).IsCertificate
          (L.system a) (RingHom.id RealAlgebraic)

def EffectiveSearch : Prop := ∃ s : Solver, s.Exact ∧ SearchCorrectFor s

/-- The coefficient-code input covers every system over the real algebraic numbers
and represents its scalar extension to the real numbers. -/
def AlgebraicInputs : Prop :=
  ∀ {n ng nh nu nf : ℕ} (S : SignSystem RealAlgebraic n ng nh nu nf),
    ∃ (p : ℕ) (L : Layout n ng nh nu nf p) (c : Codes p)
      (a : Fin p → RealAlgebraic), Encodes c a ∧ L.system a = S ∧
      L.system (realPoint a) = S.map (algebraMap RealAlgebraic ℝ)

end ExactSearch
end JointGeometry.BoundedCertificate
