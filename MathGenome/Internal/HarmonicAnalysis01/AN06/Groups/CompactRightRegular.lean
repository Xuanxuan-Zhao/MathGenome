import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRightRegular
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AN06.Groups

universe u

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private local instance : IsProbabilityMeasure (compactHaarMeasure G) :=
  Haar.compactHaar_probability G

private local instance : (compactHaarMeasure G).Regular :=
  Haar.compactHaar_regular G

private local instance : (compactHaarMeasure G).IsHaarMeasure :=
  Haar.compactHaar_isHaarMeasure G

theorem compactContinuousToLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(G, ℂ)) :
    ⇑(compactContinuousToLp G p f) =ᵐ[compactHaarMeasure G] ⇑f :=
  ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (compactHaarMeasure G) f

theorem compactContinuousToLp_denseRange (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (compactContinuousToLp G p) :=
  ContinuousMap.toLp_denseRange ℂ (compactHaarMeasure G) ℂ hp

theorem compactContinuousToLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (compactContinuousToLp G p) :=
  ContinuousMap.toLp_injective (compactHaarMeasure G)

set_option linter.unusedSectionVars false in
theorem continuous_rightTranslateContinuous (f : C(G, ℂ)) :
    Continuous fun a : G => rightTranslateContinuous a f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.mul continuous_fst)

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
variable {G} in
@[simp] theorem rightTranslateContinuous_apply (a x : G) (f : C(G, ℂ)) :
    rightTranslateContinuous a f x = f (x * a) := rfl

private theorem rightTranslation_preserves (a : G) :
    MeasurePreserving (fun x => x * a) (compactHaarMeasure G) (compactHaarMeasure G) :=
  Haar.compactHaar_measurePreserving_mul_right G a

private noncomputable def rightTranslationLinear (a : G) :
    CompactL2 G →ₗᵢ[ℂ] CompactL2 G :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (rightTranslation_preserves G a)

private theorem rightTranslationLinear_one (f : CompactL2 G) :
    rightTranslationLinear G 1 f = f := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving f (rightTranslation_preserves G 1)).trans
    (Eventually.of_forall fun x => by simp only [Function.comp_apply, mul_one])

private theorem rightTranslationLinear_mul (a b : G) (f : CompactL2 G) :
    rightTranslationLinear G (a * b) f = rightTranslationLinear G a (rightTranslationLinear G b f) := by
  change Lp.compMeasurePreserving _ (rightTranslation_preserves G (a * b)) f =
    Lp.compMeasurePreserving _ (rightTranslation_preserves G a)
      (Lp.compMeasurePreserving _ (rightTranslation_preserves G b) f)
  simpa only [Function.comp_def, mul_assoc] using
    (Lp.compMeasurePreserving_comp_apply f (rightTranslation_preserves G b)
      (rightTranslation_preserves G a))

private noncomputable def rightTranslationEquiv (a : G) :
    CompactL2 G ≃ₗᵢ[ℂ] CompactL2 G where
  toLinearEquiv :=
    { (rightTranslationLinear G a).toLinearMap with
      invFun := rightTranslationLinear G a⁻¹
      left_inv := fun f => by
        change rightTranslationLinear G a⁻¹ (rightTranslationLinear G a f) = f
        rw [← rightTranslationLinear_mul, inv_mul_cancel, rightTranslationLinear_one]
      right_inv := fun f => by
        change rightTranslationLinear G a (rightTranslationLinear G a⁻¹ f) = f
        rw [← rightTranslationLinear_mul, mul_inv_cancel, rightTranslationLinear_one] }
  norm_map' := (rightTranslationLinear G a).norm_map

private theorem rightTranslationEquiv_apply_ae (a : G) (f : CompactL2 G) :
    ⇑(rightTranslationEquiv G a f) =ᵐ[compactHaarMeasure G] fun x => f (x * a) :=
  Lp.coeFn_compMeasurePreserving f (rightTranslation_preserves G a)

private theorem eq_continuousToLp_rightTranslate (a : G) (f : C(G, ℂ)) (g : CompactL2 G)
    (hg : ⇑g =ᵐ[compactHaarMeasure G] fun x => compactContinuousToLp G 2 f (x * a)) :
    g = compactContinuousToLp G 2 (rightTranslateContinuous a f) := by
  have hf := (rightTranslation_preserves G a).quasiMeasurePreserving.ae_eq_comp
    (compactContinuousToLp_ae G 2 f)
  apply Lp.ext
  filter_upwards [hg, hf, compactContinuousToLp_ae G 2 (rightTranslateContinuous a f)]
    with x hx hfx htx
  exact hx.trans (hfx.trans htx.symm)

private theorem continuous_rightTranslationEquiv (f : CompactL2 G) :
    Continuous fun a : G => rightTranslationEquiv G a f := by
  refine continuous_iff_continuousAt.2 fun a => Metric.continuousAt_iff'.2 fun ε hε => ?_
  -- A single continuous approximation works for every translate because each is an isometry.
  obtain ⟨g, hg⟩ := (Metric.mem_closure_range_iff.1
    (compactContinuousToLp_denseRange G 2 (by simp) f)) (ε / 3) (by positivity)
  let v : CompactL2 G := compactContinuousToLp G 2 g
  have h_translate (b : G) :
      rightTranslationEquiv G b v = compactContinuousToLp G 2 (rightTranslateContinuous b g) :=
    eq_continuousToLp_rightTranslate G b g _ (rightTranslationEquiv_apply_ae G b v)
  have h_cont : Continuous fun b : G => rightTranslationEquiv G b v := by
    simpa only [h_translate, Function.comp_def] using
      (compactContinuousToLp G 2).continuous.comp (continuous_rightTranslateContinuous G g)
  filter_upwards [Metric.continuousAt_iff'.1 h_cont.continuousAt (ε / 3) (by positivity)]
    with b hb
  have hdist_f := (rightTranslationEquiv G b).isometry.dist_eq f v
  have hdist_v := (rightTranslationEquiv G a).isometry.dist_eq v f
  calc
    dist (rightTranslationEquiv G b f) (rightTranslationEquiv G a f) ≤
        dist (rightTranslationEquiv G b f) (rightTranslationEquiv G b v) +
        dist (rightTranslationEquiv G b v) (rightTranslationEquiv G a v) +
        dist (rightTranslationEquiv G a v) (rightTranslationEquiv G a f) :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [hdist_f, hdist_v, dist_comm v f]
      exact add_lt_add (add_lt_add hg hb) hg
    _ = ε := by ring

/-- The strongly continuous right regular unitary representation on complex `L²(G)`. -/
noncomputable def rightRegular : UnitaryRepresentation G (CompactL2 G) where
  toMonoidHom :=
    { toFun := rightTranslationEquiv G
      map_one' := LinearIsometryEquiv.ext (rightTranslationLinear_one G)
      map_mul' := fun a b => LinearIsometryEquiv.ext (rightTranslationLinear_mul G a b) }
  continuous_orbit := continuous_rightTranslationEquiv G

theorem rightRegular_apply_ae (a : G) (f : CompactL2 G) :
    ⇑(rightRegular G a f) =ᵐ[compactHaarMeasure G] fun x => f (x * a) :=
  rightTranslationEquiv_apply_ae G a f

private theorem unitaryRepresentation_ext
    {ρ σ : UnitaryRepresentation G (CompactL2 G)} (h : ρ.toMonoidHom = σ.toMonoidHom) :
    ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

theorem rightRegular_exists : ∃! ρ : UnitaryRepresentation G (CompactL2 G), IsRightRegular ρ := by
  refine ⟨rightRegular G, rightRegular_apply_ae G, fun ρ hρ => ?_⟩
  exact unitaryRepresentation_ext G (MonoidHom.ext fun a => LinearIsometryEquiv.ext fun f =>
    Lp.ext ((hρ a f).trans (rightRegular_apply_ae G a f).symm))

theorem rightRegular_continuousToLp (ρ : UnitaryRepresentation G (CompactL2 G))
    (hρ : IsRightRegular ρ) (a : G) (f : C(G, ℂ)) :
    ρ a (compactContinuousToLp G 2 f) =
      compactContinuousToLp G 2 (rightTranslateContinuous a f) :=
  eq_continuousToLp_rightTranslate G a f _ (hρ a (compactContinuousToLp G 2 f))

@[simp] theorem rightRegular_apply_continuousToLp (a : G) (f : C(G, ℂ)) :
    rightRegular G a (compactContinuousToLp G 2 f) =
      compactContinuousToLp G 2 (rightTranslateContinuous a f) :=
  rightRegular_continuousToLp G (rightRegular G) (rightRegular_apply_ae G) a f

end AN06.Groups
