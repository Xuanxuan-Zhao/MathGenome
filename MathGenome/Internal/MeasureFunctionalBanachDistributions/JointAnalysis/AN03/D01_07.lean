import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.HarmonicPettis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_03
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal lp InnerProductSpace
namespace JointAnalysis.AN03.D01_07
open UnitVolume D01_04 D01_01 HarmonicPettis
open scoped Classical

variable (𝕜 : Type) [RCLike 𝕜]

private def e (t : Completed) : ℓ²(Completed, 𝕜) := lp.single 2 t (1 : 𝕜)

private theorem orth : Orthonormal 𝕜 (e 𝕜) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [e, e, lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem sep (t s : Completed) (h : t ≠ s) :
    ‖e 𝕜 t - e 𝕜 s‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜),
    (orth 𝕜).2 h, (orth 𝕜).1 t, (orth 𝕜).1 s]
  norm_num

private theorem support (L : ℓ²(Completed, 𝕜) →L[𝕜] 𝕜) :
    (Function.support (fun t => L (e 𝕜 t))).Countable := by
  let y := (InnerProductSpace.toDual 𝕜 ℓ²(Completed, 𝕜)).symm L
  have bound (S : Finset Completed) : ∑ t ∈ S, ‖L (e 𝕜 t)‖ ^ 2 ≤ ‖L‖ ^ 2 := by
    have hb := (orth 𝕜).sum_inner_products_le (s := S) y
    simp only [y, norm_inner_symm (e 𝕜 _) _, InnerProductSpace.toDual_symm_apply,
      LinearIsometryEquiv.norm_map] at hb
    exact hb
  have hs : Summable (fun t => ‖L (e 𝕜 t)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) bound
  exact hs.countable_support.mono fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr ht)

private theorem null_countable {A : Set Completed} (h : A.Countable) :
    lebesgueVolume A = 0 := by
  rw [(extends_borel.2 A).1, (extends_borel.2 A).2]
  exact (h.image _).measure_zero _

private theorem not_strong : ¬ AEStronglyMeasurable (e 𝕜) lebesgueVolume := by
  intro hf
  obtain ⟨N, S, _, hN, _, ⟨D, hD, hd⟩, hm⟩ :=
    ((D01_03.pettis_measurability 𝕜 lebesgueVolume (e 𝕜)).mp hf).2
  have near (t : ↥(Nᶜ)) : ∃ d : D, dist (e 𝕜 t) d < Real.sqrt 2 / 2 := by
    obtain ⟨d, hd', h⟩ := Metric.mem_closure_iff.mp (hd (hm t t.property))
      (Real.sqrt 2 / 2) (by positivity)
    exact ⟨⟨d, hd'⟩, h⟩
  choose g hg using near
  have inj : Function.Injective g := by
    intro t s he
    by_contra h
    have ht := hg t
    rw [he] at ht
    have hh := dist_triangle_right (e 𝕜 t) (e 𝕜 s) (g s : ℓ²(Completed, 𝕜))
    rw [dist_eq_norm, sep 𝕜 _ _ (fun he' => h (Subtype.ext he'))] at hh
    linarith [hg s]
  let _ := hD.to_subtype
  have hz := null_countable (A := Nᶜ) (countable_coe_iff.mp inj.countable)
  have hu := measure_union_null hN hz
  simp at hu

theorem harmonic_obstruction :
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    AEStronglyMeasurable (harmonic 𝕜) lebesgueVolume ∧
    PettisIntegrable 𝕜 lebesgueVolume (harmonic 𝕜) ∧
    (∫⁻ x, ‖harmonic 𝕜 x‖ₑ ∂lebesgueVolume) = ∞ ∧
    ¬ BochnerIntegrable lebesgueVolume (harmonic 𝕜) := by
  intro K _ _ _
  obtain ⟨hm, hi, hp, _⟩ := harmonic_example K
  refine ⟨hm.aestronglyMeasurable, hp, hi, fun hb => ?_⟩
  exact ((D01_02.criterion _ _ hm.aestronglyMeasurable).mp hb).ne hi

theorem basis_obstruction :
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    let f : Completed → ℓ²(Completed, 𝕜) := fun t => lp.single 2 t (1 : 𝕜)
    (∀ t, ‖f t‖ = 1) ∧
    (∀ t s, t ≠ s → ‖f t - f s‖ = Real.sqrt 2) ∧
    (∀ L : ℓ²(Completed, 𝕜) →L[𝕜] 𝕜, (Function.support (fun t => L (f t))).Countable) ∧
    PettisIntegrable 𝕜 lebesgueVolume f ∧
    (∀ A, MeasurableSet A → Represents 𝕜 lebesgueVolume f A 0) ∧
    ¬ AEStronglyMeasurable f lebesgueVolume ∧
    ¬ BochnerIntegrable lebesgueVolume f := by
  intro K _ _ _
  have hz (L : ℓ²(Completed, K) →L[K] K) :
      (fun t => L (e K t)) =ᵐ[lebesgueVolume] 0 :=
    ae_iff.mpr (null_countable (support K L))
  have hr (A : Set Completed) : Represents K lebesgueVolume (e K) A 0 := by
    intro L
    rw [map_zero, integral_eq_zero_of_ae (ae_restrict_of_ae (hz L))]
  refine ⟨(orth K).1, sep K, support K, ⟨?_, fun A _ => ⟨0, hr A⟩⟩,
    fun A _ => hr A, not_strong K, fun hb => not_strong K hb.1⟩
  intro L
  have hi := (integrable_zero Completed K lebesgueVolume).congr (hz L).symm
  exact (D11.Ch06.ScalarIntegral.native_integrable_iff _ _
    hi.aemeasurable.nullMeasurable.measurable_of_complete).mpr hi

end JointAnalysis.AN03.D01_07
