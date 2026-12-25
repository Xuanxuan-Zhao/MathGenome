import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_QE
import Mathlib.Data.Nat.Find

namespace Specs.JointGeometry.GEO13_D03_02

open _root_.JointGeometry.OrderedRing
open _root_.JointGeometry.BoundedCertificate
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_C01_04 (SignTreeGenerator)
open Specs.JointGeometry.GEO13_D03_Templates (SizeLE)
open MvPolynomial
open scoped BigOperators

universe u

/-- Universally quantify all the free coordinates, from last to first. -/
def closeAll : (p : ℕ) → Formula ℚ p → Formula ℚ 0
  | 0, f => f
  | p + 1, f => closeAll p (.all f)

/-- The rational sentence that tests whether (B) works for every coefficient tuple. -/
def uniformSentence (n ng nh nu nf d B : ℕ) : Formula ℚ 0 :=
  let L := fullLayout n ng nh nu nf d
  closeAll _ (.disj (.neg (infeasibleTest L)) (test L B))

def UniformSentenceType := (n ng nh nu nf d B : ℕ) → Formula ℚ 0

def UniformSentenceCorrect : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (n ng nh nu nf d B : ℕ),
    let L := fullLayout n ng nh nu nf d
    (uniformSentence n ng nh nu nf d B).realize (Rat.castHom R) Fin.elim0 ↔
      ∀ x : Fin (parameterCount n ng nh nu nf d) → R,
        ¬ (L.system x).Feasible (RingHom.id R) →
          GEO13_D03_Templates.HasBoundedCertificate (L.system x) (RingHom.id R) B

/-- Eliminate the quantifiers and evaluate the remaining rational signs exactly. -/
def boundTest (generate : SignTreeGenerator) (n ng nh nu nf d B : ℕ) : Bool :=
  GEO13_QE.decideUsing generate (uniformSentence n ng nh nu nf d B)

def SearchTerminates (generate : SignTreeGenerator) : Prop :=
  ∀ (n ng nh nu nf d : ℕ), ∃ B, boundTest generate n ng nh nu nf d B = true

/-- The maximum of the degree bounds for the monoid, preordering, and ideal terms. -/
def displayedDegreeBound (ng nh nu d B : ℕ) : ℕ :=
  max (2 * B * d * (nh + nu)) (max (2 * B + (ng + nh) * d) (B + d))

/-- Search from zero in increasing order. The termination proof is erased at runtime. -/
def searchBounds (generate : SignTreeGenerator) (terminates : SearchTerminates generate)
    (n ng nh nu nf d : ℕ) : ℕ × ℕ :=
  let B := Nat.find (terminates n ng nh nu nf d)
  (B, displayedDegreeBound ng nh nu d B)

def SearchCorrect (generate : SignTreeGenerator) (terminates : SearchTerminates generate) :
    Prop :=
  ∀ (n ng nh nu nf d : ℕ),
    let result := searchBounds generate terminates n ng nh nu nf d
    boundTest generate n ng nh nu nf d result.1 = true ∧
    (∀ b < result.1, boundTest generate n ng nh nu nf d b = false) ∧
    ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (S : SignSystem R n ng nh nu nf),
      InputDegreeLE S d → ¬ S.Feasible (RingHom.id R) →
      ∃ c : SignCertificateData R n ng nh nu nf,
        c.IsCertificate S (RingHom.id R) ∧ SizeLE c result.1 ∧
        c.TermDegreesLE S (RingHom.id R) result.2 ∧
        ∀ s : Finset (Fin (ng + nh)),
          ((∑ t : Fin (c.squareCount s), c.square s t ^ 2) *
            S.squarefreeProduct s).totalDegree ≤ result.2

/-- A correct rational QE search computes uniform bounds for the displayed certificates. -/
def EffectiveUniformBound : Prop :=
  ∃ (generate : SignTreeGenerator)
    (_ : Specs.JointGeometry.GEO13_C01_04.signTreeGeneratorCorrect.{u} generate)
    (terminates : SearchTerminates generate), SearchCorrect.{u} generate terminates

end Specs.JointGeometry.GEO13_D03_02
