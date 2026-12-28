import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_08
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.PolynomialMultiplicity

open Polynomial
open scoped Classical

namespace FourVolumeAnalysis.AN04.C01_08

theorem liouville (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (Set.range f)) : ∃ c : ℂ, ∀ z, f z = c :=
  hf.exists_const_forall_eq_of_bounded hb

theorem fundamentalTheorem (P : ℂ[X]) (hP : 0 < P.natDegree) :
    (∃ z : ℂ, P.eval z = 0) ∧
    P = C P.leadingCoeff * (P.roots.map (X - C ·)).prod ∧
    P.roots.card = P.natDegree ∧
    ∀ a : ℂ, P.roots.count a = P.rootMultiplicity a ∧
      analyticOrderAt (fun z => P.eval z) a = (P.roots.count a : ℕ∞) := by
  have hs := IsAlgClosed.splits P
  refine ⟨Complex.exists_root (natDegree_pos_iff_degree_pos.mp hP),
    hs.eq_prod_roots, hs.natDegree_eq_card_roots.symm, ?_⟩
  intro a
  rw [count_roots]
  exact ⟨rfl, D12Complex.PolynomialMultiplicity.polynomial_order_eq_rootMultiplicity
    P (ne_zero_of_natDegree_gt hP) a⟩

end FourVolumeAnalysis.AN04.C01_08
