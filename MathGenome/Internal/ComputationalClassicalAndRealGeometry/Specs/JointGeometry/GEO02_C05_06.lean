import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Compare
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Candidates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Enclosures

namespace Specs.JointGeometry.GEO02_C05_06

open _root_.JointGeometry.Specs
  (RealAlgebraic AlgebraicCode Denotes IsCompleteIsolation)
open Specs.JointGeometry.GEO02_C05_06_Compare
open Specs.JointGeometry.GEO02_C05_06_Enclosures (Operation)
open _root_.JointGeometry.GEO02_C05_06_Candidates.Specs (decode)

noncomputable def result (op : Operation) (x y : RealAlgebraic) : RealAlgebraic :=
  match op with
  | .add => x + y
  | .mul => x * y
  | .neg => -x
  | .inv => x⁻¹

def InDomain {C : RationalContext rationalSubfield} (op : Operation) (c : RawCode C) : Prop :=
  op = .inv → ∀ x, Represents C c x → x ≠ 0

/-- Procedures on finite polynomial and interval codes. The proof arguments
certify the input domain of the searches. For a unary operation the second
input can be the first code again. -/
structure Algorithms (C : RationalContext rationalSubfield) where
  isolate : ∀ (p : List ℚ), decode p ≠ 0 →
    {L : List (RawCode C) //
      IsCompleteIsolation ((decode p).map (algebraMap ℚ ℝ)) (L.map RawCode.interval) ∧
      ∀ c ∈ L, CodeValid C c}
  compare : ∀ (c d : RawCode C), CodeValid C c → CodeValid C d →
    {o : Ordering // ∀ x y, Represents C c x → Represents C d y →
      (o = .lt ↔ (x : ℝ) < (y : ℝ)) ∧ (o = .eq ↔ x = y) ∧
      (o = .gt ↔ (y : ℝ) < (x : ℝ))}
  operate : ∀ (op : Operation) (c d : RawCode C), CodeValid C c → CodeValid C d →
    InDomain op c → {e : RawCode C // CodeValid C e ∧
      ∀ x y, Represents C c x → Represents C d y → Represents C e (result op x y)}

def ExactArithmetic : Prop :=
  ∃ C : RationalContext rationalSubfield, Nonempty (Algorithms C) ∧
    (∀ x : RealAlgebraic, ∃ a : AlgebraicCode, Denotes a x) ∧
    (∀ a : AlgebraicCode, ∃ c : RawCode C, CodeValid C c ∧
      rationalPolynomial C c.entries = a.polynomial ∧ c.interval = (a.lower, a.upper) ∧
      ∀ x, Represents C c x ↔ Denotes a x) ∧
    (∀ q : ℚ, CodeValid C (rationalConstant C q) ∧
      ∀ x, Represents C (rationalConstant C q) x ↔ (x : ℝ) = (q : ℝ))

end Specs.JointGeometry.GEO02_C05_06
