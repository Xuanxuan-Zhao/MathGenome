import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_04
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch16.EntireFactorization
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.HadamardFactorization

open D12Complex
open Specs.FourVolumeAnalysis.AN04.C06_04

namespace FourVolumeAnalysis.AN04.C06_04

theorem weierstrass : weierstrass_type := by
  intro f
  obtain ⟨d, hd, hord, h⟩ :=
    EntireFactorization.entire_factorization f.toFun f.holomorphic f.nonzero
  refine ⟨d, hd, hord, ?_⟩
  rcases h with hfinite | ⟨e, H, he, hH, heq⟩
  · exact Or.inl hfinite
  · refine Or.inr ⟨e, H, he, hH, ?_, heq⟩
    -- Take center exponent zero to isolate convergence of the noncentral factors.
    have hc := (EntireZeros.canonical_product (fun n => (e n).1.1) 0
      (fun n => (e n).1.property.1) he).1
    unfold Specs.D12Complex.Ch16.EntireZeros.canonicalProduct_value at hc
    simpa only [pow_zero, one_mul] using hc

theorem hadamard : hadamard_type := by
  intro f hfin
  obtain ⟨hfixed, hminimal⟩ := HadamardFactorization.hadamard_factorization
  obtain ⟨R, hR, hprodR, _, _, heq⟩ := hfixed f hfin
  obtain ⟨q, Q, hq, hle, hQ, hprodQ, hfac, hgen⟩ := hminimal f hfin
  exact ⟨q, Q, R, hq, hle, hQ, hR, hprodQ, hfac, hgen, hprodR, heq⟩

end FourVolumeAnalysis.AN04.C06_04
