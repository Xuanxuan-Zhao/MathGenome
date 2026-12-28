import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ContinuousPart
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone MeasureTheory
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
open ContinuousPartSpec
universe u

abbrev purePointSubspace : spaceType.{u} := @purePointValue.{u}
abbrev continuousSubspace : spaceType.{u} := @continuousValue.{u}

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H) (E : ProjectionValuedMeasure ℝ H)

theorem continuousSubspace_orthogonal : (continuousSubspace A)ᗮ = purePointSubspace A := by
  unfold continuousSubspace continuousValue purePointSubspace purePointValue
  rw [Submodule.orthogonal_closure, Submodule.orthogonal_orthogonal_eq_closure]

theorem mem_continuousSubspace (he : pvmIntegral E Complex.ofReal = A) (x : H) :
    x ∈ continuousSubspace A ↔ ∀ r : ℝ, E {r} x = 0 := by
  obtain ⟨hn, hm⟩ := stoneRealResolution A E he
  have eig (w : ℂ) :
      {y : H | ∃ hy : y ∈ A.domain, A ⟨y,hy⟩ = w • y} =
        Set.range (E (Complex.ofReal ⁻¹' {w})) := by
    rw [hm _ (measurableSet_singleton w)]
    have h := pvmIntegral_eigenspace (normalSpectralMeasure A hn) id measurable_id w
    have ha : pvmIntegral (normalSpectralMeasure A hn) id = A :=
      (normalSpectralRepresentation A hn).1
    rw [ha] at h
    exact h
  have real (r : ℝ) : Complex.ofReal ⁻¹' {(r : ℂ)} = {r} := by ext; simp
  unfold continuousSubspace continuousValue purePointValue
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  constructor
  · intro hx r
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right, ← E.inner_left _ (measurableSet_singleton r)]
    apply hx
    apply Submodule.subset_span
    refine ⟨(r : ℂ), ?_⟩
    have h := eig r
    rw [real] at h
    exact (Set.ext_iff.mp h (E {r} y)).mpr ⟨y,rfl⟩
  · intro hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw⟩ := hy
      obtain ⟨z, rfl⟩ := (Set.ext_iff.mp (eig w) y).mp hw
      rw [E.inner_left _ (Complex.measurable_ofReal (measurableSet_singleton w))]
      by_cases h : ∃ r : ℝ, (r : ℂ) = w
      · obtain ⟨r, rfl⟩ := h
        rw [real, hx, inner_zero_right]
      · have hem : Complex.ofReal ⁻¹' {w} = ∅ :=
          Set.eq_empty_of_forall_notMem fun r hr => h ⟨r, hr⟩
        simp [hem]
    | zero => simp
    | add _ _ _ _ h k => simp [inner_add_left, h, k]
    | smul _ _ _ h => simp [inner_smul_left, h]

private theorem purePoint_maps {T S : H → H}
    (hadj : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hs : Set.MapsTo S (continuousSubspace A) (continuousSubspace A)) :
    Set.MapsTo T (purePointSubspace A) (purePointSubspace A) := by
  rw [← continuousSubspace_orthogonal]
  intro y hy x hx
  rw [← hadj]
  exact Submodule.inner_right_of_mem_orthogonal (hs hx) hy

theorem continuousPartProjections : ContinuousPartSpec.projections.{u} := by
  intro H _ _ _ A _ E he
  have crit := mem_continuousSubspace A E he
  refine ⟨crit, ?_, ?_⟩
  · intro B hB
    have hc : Set.MapsTo (E B) (continuousSubspace A) (continuousSubspace A) := by
      intro x hx
      apply (crit _).mpr
      intro r
      have hr := measurableSet_singleton r
      have comm : E {r} * E B = E B * E {r} := by
        rw [E.inter _ _ hr hB, E.inter _ _ hB hr, Set.inter_comm]
      change (E {r} * E B) x = 0
      rw [comm]
      change E B (E {r} x) = 0
      rw [(crit x).mp hx r, map_zero]
    exact ⟨purePoint_maps A (E.inner_left B hB) hc, hc⟩
  · intro x hx y
    have hcoeff (B : Set ℝ) (hb : MeasurableSet B) :
        E.coefficientMeasure y x B = ⟪y, E B x⟫_ℂ := E.coefficientMeasure_apply y x B hb
    refine ⟨hcoeff, ⟨fun r => ?_⟩, ?_⟩
    · apply (VectorMeasure.variation_apply_eq_zero (measurableSet_singleton r)).mpr
      intro B hB hb
      rcases Set.subset_singleton_iff_eq.mp hB with rfl | rfl
      · simp
      · rw [hcoeff _ hb, (crit x).mp hx r, inner_zero_right]
    · rw [mul_comm]
      exact E.coefficientMeasure_variation_le y x

theorem continuousPartEvolution : ContinuousPartSpec.evolution.{u} := by
  intro H _ _ _ A _ U hu t
  obtain ⟨E, he, hU⟩ := hu
  have crit := mem_continuousSubspace A E he
  have hc (s : ℝ) :
      Set.MapsTo (U.operators s) (continuousSubspace A) (continuousSubspace A) := by
    intro x hx
    apply (crit _).mpr
    intro r
    have hr := measurableSet_singleton r
    let T := (U.operators s).toLinearIsometry.toContinuousLinearMap
    have comm : E {r} * T = T * E {r} := by
      have hi := bounded_indicator {r} hr (bounded_const 1)
      have ht : T = E.spectralIntegral (exponentialSymbol s) := hU s
      rw [ht, ← integral_indicator_one E _ hr,
        ← E.spectralIntegral_mul _ _ hi (bounded_exponentialSymbol s),
        ← E.spectralIntegral_mul _ _ (bounded_exponentialSymbol s) hi, mul_comm]
    change (E {r} * T) x = 0
    rw [comm]
    change T (E {r} x) = 0
    rw [(crit x).mp hx r, map_zero]
  exact ⟨purePoint_maps A (U.inner_move t) (hc (-t)), hc t⟩

end FourVolumeAnalysis.AN09
