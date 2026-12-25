import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_QE
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Algebra.Algebra.Equiv

namespace Specs.JointGeometry.GEO13_C01_05

open _root_.JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_RCF (IsRealClosure)

universe u v w

/-- Over a real closed field, first-order definability over the given
coefficients is equivalent to semialgebraicity over those coefficients. -/
def SemialgebraicIffDefinable : Prop :=
  ∀ {A : Type u} {R : Type v} [CommRing A] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ}
    (i : A →+* R) (S : Set (Fin n → R)),
    IsSemialgebraicOver i S ↔ ∃ φ : Formula A n, ∀ x, x ∈ S ↔ φ.realize i x

/-- The two real closures admit exactly one order-preserving isomorphism
commuting with their given embeddings of the ordered base field. -/
def RealClosureUnique : Prop :=
  ∀ {F : Type u} {R : Type v} {S : Type w}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
    [Field S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra F S],
    IsRealClosure F R → IsRealClosure F S →
    ∃! e : R ≃ₐ[F] S, StrictMono e

end Specs.JointGeometry.GEO13_C01_05
