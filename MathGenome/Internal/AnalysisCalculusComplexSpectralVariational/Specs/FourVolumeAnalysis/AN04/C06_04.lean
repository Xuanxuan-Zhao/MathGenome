import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch16.EntireZeros
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch17.HadamardFactorization

open Set Filter
open D12Complex D12Complex.OrderDivisorDefinitions D12Complex.CanonicalLowerCircles
open Specs.D12Complex.Ch16.CanonicalFactors Specs.D12Complex.Ch16.EntireZeros

namespace Specs.FourVolumeAnalysis.AN04.C06_04

/-- AN04-C06-04. The finite case uses rank zero. In the infinite case each
multiplicity slot occurs once, and the rank is its enumeration index. -/
def weierstrass_type : Prop :=
  ∀ f : NonzeroEntireFunction, ∃ d : ℂ → ℕ, LocallyFiniteSupport d ∧
    (∀ z, analyticOrderAt f.toFun z = (d z : ℕ∞)) ∧
    ((∃ (s : Finset ℂ) (H : ℂ → ℂ),
      (∀ z, z ∈ s ↔ z ≠ 0 ∧ d z ≠ 0) ∧ HolomorphicOn univ H ∧
      ∀ z, f.toFun z = z ^ d 0 * Complex.exp (H z) *
        ∏ a ∈ s, factor_value 0 (z / a) ^ d a) ∨
     (∃ (e : ℕ ≃ Occurrences_value d) (H : ℂ → ℂ),
      Tendsto (fun n => ‖(e n).1.1‖) atTop atTop ∧ HolomorphicOn univ H ∧
      TendstoLocallyUniformlyOn
        (fun N z => ∏ n ∈ Finset.range N, factor_value n (z / (e n).1.1))
        (fun z => ∏' n, factor_value n (z / (e n).1.1)) atTop univ ∧
      ∀ z, f.toFun z = z ^ d 0 * Complex.exp (H z) *
        ∏' n, factor_value n (z / (e n).1.1)))

/-- Both common ranks for the same intrinsic repeated zero divisor. -/
def hadamard_type : Prop :=
  ∀ f : NonzeroEntireFunction, order f ≠ ⊤ →
    let p := ⌊(order f).toReal⌋₊
    let m := (analyticOrderAt f.toFun 0).toNat
    ∃ (q : ℕ) (Q R : Polynomial ℂ),
      canonicalRank (zeroLocation f) = (q : ℕ∞) ∧ q ≤ p ∧
      Q.natDegree ≤ p ∧ R.natDegree ≤ p ∧
      HasProdLocallyUniformlyOn (fun i z => factor_value q (z / zeroLocation f i))
        (canonicalProduct q (zeroLocation f)) univ ∧
      IsCanonicalFactorization f m q Q ∧ (genus q Q : ℝ) ≤ (order f).toReal ∧
      HasProdLocallyUniformlyOn (fun i z => factor_value p (z / zeroLocation f i))
        (canonicalProduct p (zeroLocation f)) univ ∧
      ∀ z, f.toFun z = z ^ m * Complex.exp (R.eval z) * canonicalProduct p (zeroLocation f) z

end Specs.FourVolumeAnalysis.AN04.C06_04
