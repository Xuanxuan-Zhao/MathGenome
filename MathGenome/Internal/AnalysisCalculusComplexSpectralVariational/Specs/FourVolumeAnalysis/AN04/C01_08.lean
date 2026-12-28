import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
open scoped Classical

namespace Specs.FourVolumeAnalysis.AN04.C01_08

def liouville : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Bornology.IsBounded (Set.range f) →
    ∃ c : ℂ, ∀ z, f z = c

def fundamentalTheorem : Prop :=
  ∀ P : ℂ[X], 0 < P.natDegree →
    (∃ z : ℂ, P.eval z = 0) ∧
    P = C P.leadingCoeff * (P.roots.map (X - C ·)).prod ∧
    P.roots.card = P.natDegree ∧
    ∀ a : ℂ, P.roots.count a = P.rootMultiplicity a ∧
      analyticOrderAt (fun z => P.eval z) a = (P.roots.count a : ℕ∞)

end Specs.FourVolumeAnalysis.AN04.C01_08
