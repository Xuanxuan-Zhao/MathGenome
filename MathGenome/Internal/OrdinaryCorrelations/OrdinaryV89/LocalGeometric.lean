import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalGeometric
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BiasMoment
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Circle

open Filter
open LocalUniformity.EquivalentCriteriaSpec

namespace OrdinaryV89.LocalGeometric

open LocalGeometricSpec

theorem meanGowersIffFixedNilTests : meanGowersIffFixedNilTestsStatement := by
  intro j hj f X H hf _hmul hX hH hwindow
  constructor
  · intro hGowers k hk N M d B F hF
    exact BiasMoment.nilTestVanishesOfMeanGowers j hj f X H hf hX hH
      (hwindow.mono fun _ hm => hm.2) hGowers B F hF hk
  · intro hTests
    apply LocalUniformity.LocalInverse.meanGowers j hj f X H _ hX hH hwindow hTests
    intro m n hn
    exact (hf m n hn).trans (by norm_num)

theorem polynomialVanishingOfFixedNilTests : polynomialVanishingOfFixedNilTestsStatement := by
  intro j hj f X H hwindow hTests
  obtain ⟨S, F, hF, _, hCircle⟩ := LocalUniformity.Circle.polynomialCircle j hj
  have hNil := hTests (j - 1) le_rfl _ S.manifold 1 S.basis F hF
  unfold PolynomialVanishing
  apply hNil.congr'
  filter_upwards [hwindow] with m hm
  rw [((hCircle (f m)).2.2 (X m) (H m) hm.1 hm.2).2]
  rw [div_eq_mul_inv, one_div, mul_comm]

end OrdinaryV89.LocalGeometric
