import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HHyperbolicity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HZeroTree
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ConeGeodesic
import Mathlib.Topology.Algebra.Order.Field
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTreeCones

open Filter
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem cone_fourPoint_zero {C : ℝ} (hC : FourPoint X C)
    (o : ℕ → X) (r : ℕ → ℝ) (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) :
    FourPoint (Cone ω X o r hω hr hrInf) 0 := by
  refine ⟨le_rfl, ?_⟩
  have hsurj := coneMkSurjective (o := o) ω hω hr hrInf
  intro a b c d
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  obtain ⟨c, rfl⟩ := hsurj c
  obtain ⟨d, rfl⟩ := hsurj d
  have herrAtTop : Tendsto (fun i => C / r i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hrInf).const_mul C
  have herr : Tendsto (fun i => C / r i) ω.toFilter (𝓝 0) :=
    herrAtTop.mono_left (hω.trans_eq Nat.cofinite_eq_atTop)
  have hdist := tendstoConeDist (o := o) ω hω hr hrInf
  refine le_of_tendsto_of_tendsto' ((hdist a b).add (hdist c d))
    ((((hdist a c).add (hdist b d)).max ((hdist a d).add (hdist b c))).add herr) ?_
  intro i
  simpa only [← add_div, max_div_div_right (hr i).le] using
    (div_le_div_iff_of_pos_right (hr i)).mpr (hC.2 (a.val i) (b.val i) (c.val i) (d.val i))

/-- Every asymptotic cone of a nonempty hyperbolic geodesic metric space is a real tree. -/
theorem isRealTree_cone_of_hyperbolic [Nonempty X] (hX : Hyperbolic X)
    (o : ℕ → X) (r : ℕ → ℝ) (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) :
    IsRealTree (Cone ω X o r hω hr hrInf) := by
  obtain ⟨C, hC⟩ := (hyperbolic_iff_exists_fourPoint hX.1).mp hX
  exact isRealTree_of_fourPoint_zero (coneGeodesic o r ω hω hr hrInf hX.1)
    (cone_fourPoint_zero hC o r ω hω hr hrInf)

end Geo05
