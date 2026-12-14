import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.Klingenberg
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CompactMinimum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConjugateBounds
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ClosedLengthBound
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DoubleMinimum

set_option autoImplicit false

namespace Geo0701.Klingenberg

open scoped ENNReal
open Geo0701Specs.InjectivityRadius
open Geo0701.Specs.ClosedGeodesics

universe u

theorem realized_of_lt_conj : Specs.Geo0701.Klingenberg.realizedOfLtConjType.{u} := by
  intro n M _ _ _ S g hn C hC R hR F hF hlt
  have hcomplete := CompactMinimum.length_complete S g
  have hfinite := (CompactMinimum.minimum S g hn C hC F hF).2.1.ne
  let L : ℝ := 2 * (injValue g F).toReal
  obtain ⟨q, hq, hlength⟩ := DoubleMinimum.closed_geodesic S g hn C hC R hR F hF hlt
  change isUnitClosedGeodesic g C L q at hq
  change closedGeodesicLength g L q = L at hlength
  have hlength' : ENNReal.ofReal (closedGeodesicLength g L q) = 2 * injValue g F := by
    rw [hlength]
    dsimp only [L]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hfinite]
  have hupper : ell g C ≤ 2 * injValue g F :=
    sInf_le (show 2 * injValue g F ∈ closedGeodesicLengths g C from ⟨L, q, hq.1, hlength'⟩)
  have hlower := ClosedLengthBound.two_mul_inj_le_ell g C hC hcomplete hn F hF
  have hell := le_antisymm hupper hlower
  exact ⟨hell, L, q, hq.1, hlength'.trans hell.symm⟩

theorem formula : Specs.Geo0701.Klingenberg.formulaType.{u} := by
  intro n M _ _ _ S g hn C hC R hR F hF
  have hcomplete := CompactMinimum.length_complete S g
  have hconj := ConjugateBounds.inj_le_conj hn S g C hC hcomplete R hR F hF
  have hhalf := ClosedLengthBound.inj_le_half_ell g C hC hcomplete hn F hF
  refine le_antisymm (le_min hconj hhalf) ?_
  rcases hconj.lt_or_eq with hlt | heq
  · have hell := (realized_of_lt_conj S g hn C hC R hR F hF hlt).1
    apply (min_le_right _ _).trans
    rw [hell, mul_comm (2 : ℝ≥0∞), ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  · exact (min_le_left _ _).trans heq.ge

end Geo0701.Klingenberg
