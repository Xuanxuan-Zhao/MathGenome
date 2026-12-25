import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Sturm.Sequence
import Mathlib.Data.EReal.Basic
import Mathlib.Data.List.SignVariations
import Mathlib.Topology.Instances.Real.Lemmas

/-! Shared definitions for the univariate Cauchy index and Tarski query in GEO-02, §6.1. -/

namespace Specs.JointGeometry.GEO02_IndexDefs

open Filter Polynomial
open scoped BigOperators Classical Topology

noncomputable section

abbrev signedRemaindersType := ℝ[X] → ℝ[X] → List ℝ[X]
abbrev endpointFilterType := Bool → EReal → Filter ℝ
abbrev eventualSignType := ℝ[X] → Filter ℝ → SignType
abbrev oneSidedVariationType := List ℝ[X] → Bool → EReal → ℤ
abbrev infinitySignType := ℝ[X] → ℝ[X] → Filter ℝ → ℤ
abbrev localIndexType := ℝ[X] → ℝ[X] → ℝ → ℤ
abbrev interiorRootsType := ℝ[X] → EReal → EReal → Finset ℝ
abbrev cauchyIndexType := ℝ[X] → ℝ[X] → EReal → EReal → ℤ
abbrev tarskiQueryType := ℝ[X] → ℝ[X] → EReal → EReal → ℤ

/-- The signed remainder chain for the quotient with numerator `A` and denominator `B`. -/
def signedRemainders (A B : ℝ[X]) : List ℝ[X] :=
  Polynomial.sturmSeq B (A % B)

/-- The filter of real inputs approaching an extended endpoint. At a finite point,
`fromRight = true` selects the right side. Infinite endpoints use their real tails. -/
def endpointFilter (fromRight : Bool) (t : EReal) : Filter ℝ :=
  EReal.rec atBot (fun r => if fromRight then 𝓝[>] r else 𝓝[<] r) atTop t

/-- The sign attained eventually on the given side. For a nonzero polynomial the
sign is nonzero in each of the endpoint filters. -/
def eventualSign (p : ℝ[X]) (l : Filter ℝ) : SignType :=
  if ∀ᶠ x in l, 0 < p.eval x then 1
  else if ∀ᶠ x in l, p.eval x < 0 then -1
  else 0

/-- The number of sign changes just to the chosen side of an endpoint,
cast to integers for taking signed differences. -/
def oneSidedVariation (chain : List ℝ[X]) (fromRight : Bool) (t : EReal) : ℤ :=
  ((chain.map fun p => eventualSign p (endpointFilter fromRight t)).signVariations : ℤ)

/-- The sign of the infinity approached by the quotient on the filter, or zero
when there is no infinite limit. The quotient is used only as a germ. For a
nonzero denominator the punctured one-sided neighborhoods exclude its other
zeros eventually, so this germ agrees with the quotient after cancellation. -/
def infinitySign (A B : ℝ[X]) (l : Filter ℝ) : ℤ :=
  if Tendsto (fun x => A.eval x / B.eval x) l atTop then 1
  else if Tendsto (fun x => A.eval x / B.eval x) l atBot then -1
  else 0

/-- At a genuine pole both one-sided limits are infinite. The index is half of
the right sign minus the left sign. At regular points and removable
singularities the index is zero. -/
def localIndex (A B : ℝ[X]) (r : ℝ) : ℤ :=
  let right := infinitySign A B (𝓝[>] r)
  let left := infinitySign A B (𝓝[<] r)
  if right ≠ 0 ∧ left ≠ 0 then (right - left) / 2 else 0

/-- The distinct roots of a nonzero polynomial strictly between extended endpoints. -/
def interiorRoots (P : ℝ[X]) (a b : EReal) : Finset ℝ :=
  P.roots.toFinset.filter fun r => a < (r : EReal) ∧ (r : EReal) < b

/-- The open-interval Cauchy index for a nonzero denominator. Summing over
denominator roots includes all poles. Removable singularities contribute zero. -/
def cauchyIndex (A B : ℝ[X]) (a b : EReal) : ℤ :=
  ∑ r ∈ interiorRoots B a b, localIndex A B r

/-- The Tarski query sums the signs of `Q` at the distinct interior roots of
the nonzero polynomial `P`. -/
def tarskiQuery (Q P : ℝ[X]) (a b : EReal) : ℤ :=
  ∑ r ∈ interiorRoots P a b, (SignType.sign (Q.eval r) : ℤ)

end
end Specs.JointGeometry.GEO02_IndexDefs
