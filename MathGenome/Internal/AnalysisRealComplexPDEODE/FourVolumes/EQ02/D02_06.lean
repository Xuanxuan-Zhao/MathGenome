import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACMaximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_05

open Set MeasureTheory
namespace FourVolumes.EQ02.D02_06
open ACPrimitive ACVector
universe u

theorem maximalExtension : Spec.maximalExtension.{u} :=
  ⟨ACMaximal.exists_extension, ACMaximal.isOpen_interval, ACMaximal.escape⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E}

/-- Express both primitives using the velocity of the joined path. -/
private lemma commonVelocity (hx : ACSolution U f I x) {w : ℝ → E} (hw : EqOn w x I) :
    PrimitiveOn I x (fun t => f t (w t)) := by
  apply primitive_change_velocity hx.1.1
    (primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2)
  filter_upwards [ae_restrict_mem hx.1.1.measurableSet] with t ht
  exact congrArg (f t) (hw ht).symm

theorem sameMaximal (hf : LocalCaratheodoryLipschitz U f)
    (hx : MaximalACSolution U f I x) (hy : MaximalACSolution U f J y)
    {s : ℝ} (hs : s ∈ I ∩ J) (he : x s = y s) : SameCurve I x J y := by
  classical
  have agree := D02_05.uniqueness hf hx.1 hy.1 hs he
  let w := I.piecewise x y
  have ex : EqOn w x I := by intro t ht; simp [w, ht]
  have ey : EqOn w y J := by
    intro t ht
    by_cases hi : t ∈ I
    · exact (ex hi).trans (agree ⟨hi, ht⟩)
    · simp [w, hi]
  have conn : OrdConnected (I ∪ J) :=
    isPreconnected_iff_ordConnected.mp (IsPreconnected.union s hs.1 hs.2
      (isPreconnected_iff_ordConnected.mpr hx.1.1.1)
      (isPreconnected_iff_ordConnected.mpr hy.1.1.1))
  obtain ⟨p, ac⟩ := primitive_join hs.1 hs.2
    (commonVelocity hx.1 ex) (commonVelocity hy.1 ey) he ex ey
  have hw : ACSolution U f (I ∪ J) w := by
    refine ⟨⟨conn, hx.1.1.2.mono subset_union_left⟩, ?_, ac, ae_deriv_of_primitive conn p⟩
    rintro t (ht | ht)
    · rw [ex ht]
      exact hx.1.2.1 t ht
    · rw [ey ht]
      exact hy.1.2.1 t ht
  have ji : J ⊆ I := subset_union_right.trans (hx.2 _ w hw ⟨subset_union_left, ex⟩)
  have ij : I ⊆ J := subset_union_left.trans (hy.2 _ w hw ⟨subset_union_right, ey⟩)
  exact ⟨Subset.antisymm ij ji, fun _ ht => agree ⟨ht, ij ht⟩⟩

theorem uniqueExtension : Spec.uniqueExtension.{u} := by
  intro E _ _ _ U f I x hf hx
  have hc : LocalCaratheodory U f := by
    refine ⟨hf.1, ?_⟩
    intro z hz
    obtain ⟨a, b, r, hr, sub, hn, hu, h, _⟩ := hf.2 z hz
    exact ⟨a, b, r, hr, sub, hn, hu, h⟩
  obtain ⟨J, y, hy, ey, _⟩ := ACMaximal.exists_extension hc hx
  refine ⟨J, y, hy, ey, ?_⟩
  intro K z hz ez
  obtain ⟨s, hs⟩ := hx.1.2.nonempty
  exact sameMaximal hf hy hz (s := s) ⟨ey.1 hs, ez.1 hs⟩
    ((ey.2 hs).trans (ez.2 hs).symm)

end FourVolumes.EQ02.D02_06
