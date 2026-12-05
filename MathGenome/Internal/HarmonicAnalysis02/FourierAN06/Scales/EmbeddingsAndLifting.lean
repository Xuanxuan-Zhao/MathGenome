import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.EmbeddingsAndLifting
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Embeddings
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Lifting
import Batteries.Tactic.OpenPrivate

/-! The embeddings and lifting of AN06-D04-08 as maps of the finite-norm spaces. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales
  (DyadicNormLaws finiteNormSubmodule finiteNormMetric IsScaleInclusion IsScaleLifting)
open Specs.FourierAN06.Scales.Lifting (BoundedLifting)

open private measurable_count_eLpNorm from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Embeddings

noncomputable section

section NormLaws

variable {E : Type} [AddCommGroup E] [Module ℂ E]

private theorem lpNorm_laws {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (F : X → E → ℝ≥0∞)
    (hF : ∀ x, DyadicNormLaws (F x))
    (hm : ∀ u, Measurable (fun x => F x u)) :
    DyadicNormLaws (fun u => eLpNorm (fun x => F x u) p μ) where
  map_zero := by
    rw [show (fun x => F x 0) = 0 from funext fun x => (hF x).map_zero]
    exact eLpNorm_zero
  add_le u v := by
    refine (eLpNorm_mono_enorm (hm (u + v)).aestronglyMeasurable
      (g := (fun x => F x u) + fun x => F x v) fun x => ?_).trans (eLpNorm_add_le hp)
    simpa only [enorm_eq_self, Pi.add_apply] using (hF x).add_le u v
  map_smul c u := by
    simp only [(hF _).map_smul, eLpNorm_const_mul_ennreal (hm u).aestronglyMeasurable]

variable {d : ℕ} {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

private theorem weightedBlock_laws (w : ℝ≥0∞) (A : E →ₗ[ℂ] (Euclidean d → ℂ))
    (x : Euclidean d) : DyadicNormLaws (fun u => w * ‖A u x‖ₑ) where
  map_zero := by simp
  add_le u v := by
    simp only [map_add, Pi.add_apply, ← mul_add]
    gcongr
    exact enorm_add_le (A u x) (A v x)
  map_smul c u := by
    simp only [map_smul, Pi.smul_apply, enorm_smul, mul_left_comm w]

private theorem besovNorm_laws (level : ι → ℤ) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (A : ι → E →ₗ[ℂ] (Euclidean d → ℂ))
    (hA : ∀ j u, Measurable (A j u)) :
    DyadicNormLaws (fun u => besovExpression level s p q (fun j => A j u)) := by
  let w j := dyadicWeight s (level j)
  have heq (j : ι) (u : E) :
      w j * eLpNorm (A j u) p volume =
        eLpNorm (fun x => w j * ‖A j u x‖ₑ) p volume := by
    rw [eLpNorm_const_mul_ennreal (hA j u).enorm.aestronglyMeasurable,
      eLpNorm_enorm _ (hA j u).aestronglyMeasurable]
  change DyadicNormLaws
    (fun u => eLpNorm (fun j => w j * eLpNorm (A j u) p volume) q Measure.count)
  simp_rw [heq]
  exact lpNorm_laws Measure.count hq _ (fun j =>
    lpNorm_laws volume hp _ (weightedBlock_laws (w j) (A j))
      (fun u => (hA j u).enorm.const_mul (w j)))
    (fun _ => measurable_of_countable _)

private theorem triebelLizorkinNorm_laws (level : ι → ℤ) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (A : ι → E →ₗ[ℂ] (Euclidean d → ℂ))
    (hA : ∀ j u, Measurable (A j u)) :
    DyadicNormLaws (fun u => triebelLizorkinExpression level s p q (fun j => A j u)) := by
  let w j := dyadicWeight s (level j)
  change DyadicNormLaws
    (fun u => eLpNorm (fun x => eLpNorm (fun j => w j * ‖A j u x‖ₑ) q Measure.count) p volume)
  refine lpNorm_laws volume hp _ (fun x =>
    lpNorm_laws Measure.count hq _ (fun j => weightedBlock_laws (w j) (A j) x)
      (fun _ => measurable_of_countable _)) fun u => ?_
  let W : Euclidean d × ι → ℝ≥0∞ := fun z => w z.2 * ‖A z.2 u z.1‖ₑ
  have hW : Measurable W := by
    apply measurable_from_prod_countable_left
    intro j
    exact (hA j u).enorm.const_mul (w j)
  exact measurable_count_eLpNorm W hW (zero_lt_one.trans_le hq)

end NormLaws

private def inhomogeneousBlockLinear {d : ℕ} (r : InhomogeneousResolution d) (j : ℕ) :
    Tempered.Distribution d →ₗ[ℂ] (Euclidean d → ℂ) where
  toFun := inhomogeneousBlockFun r j
  map_add' T U := by
    ext x
    simp [Specs.FourierAN06.Scales.inhomogeneousBlockFun, Specs.FourierAN06.Scales.blockFun]
  map_smul' c T := by
    ext x
    simp [Specs.FourierAN06.Scales.inhomogeneousBlockFun, Specs.FourierAN06.Scales.blockFun]

private theorem inhomogeneousBlockLinear_measurable {d : ℕ} (r : InhomogeneousResolution d)
    (j : ℕ) (T : Tempered.Distribution d) : Measurable (inhomogeneousBlockLinear r j T) :=
  (blockFun_temperate (InhomogeneousResolution.symbol r j) T).1.continuous.measurable

private theorem homogeneousBlockFun_measurable {d : ℕ} (r : HomogeneousResolution d)
    (j : ℤ) (T : PolynomialQuotient d) : Measurable (annularBlockFun r.annular j T) :=
  (annularBlockFun_temperate r.annular j T).1.continuous.measurable

section Restriction

variable {E : Type} [AddCommGroup E] [Module ℂ E] {source target : E → ℝ≥0∞}

private theorem scaleInclusion_of_le (hsource : DyadicNormLaws source)
    (htarget : DyadicNormLaws target) (hle : ∀ x, target x ≤ source x) :
    IsScaleInclusion source target := by
  let := finiteNormMetric hsource
  let := finiteNormMetric htarget
  let L := Submodule.inclusion
    (show finiteNormSubmodule hsource ≤ finiteNormSubmodule htarget from
      fun {x} hx => (hle x).trans_lt hx)
  have hL : LipschitzWith 1 L := by
    intro x y
    change target ((x : E) - (y : E)) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * source ((x : E) - (y : E))
    simpa using hle ((x : E) - (y : E))
  refine ⟨hsource, htarget, ⟨⟨L, hL.continuous⟩, fun _ => rfl, ?_, hL⟩⟩
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : finiteNormSubmodule htarget => (z : E)) hxy)

private theorem scaleMap_lipschitz (hsource : DyadicNormLaws source)
    (htarget : DyadicNormLaws target) (J : E →ₗ[ℂ] E)
    (L : finiteNormSubmodule hsource → finiteNormSubmodule htarget)
    (hL : ∀ x, (L x : E) = J x) (C : ℝ≥0)
    (hbound : ∀ x, source x < ∞ → target (J x) ≤ (C : ℝ≥0∞) * source x) :
    @LipschitzWith _ _ (finiteNormMetric hsource) (finiteNormMetric htarget) C L := by
  intro x y
  change target ((L x : E) - (L y : E)) ≤ (C : ℝ≥0∞) * source ((x : E) - (y : E))
  rw [hL, hL, ← map_sub]
  exact hbound _ ((finiteNormSubmodule hsource).sub_mem x.property y.property)

private theorem scaleLifting_of_bounds (hsource : DyadicNormLaws source)
    (htarget : DyadicNormLaws target) (J : E ≃ₗ[ℂ] E)
    (hJ : BoundedLifting J J.symm source target) : IsScaleLifting J J.symm source target := by
  let := finiteNormMetric hsource
  let := finiteNormMetric htarget
  let L := Lifting.boundedLiftingLinearEquiv J hJ
    (finiteNormSubmodule hsource) (finiteNormSubmodule htarget) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have hL (x : finiteNormSubmodule hsource) : (L x : E) = J x := rfl
  have hLinv (y : finiteNormSubmodule htarget) : (L.symm y : E) = J.symm y := rfl
  obtain ⟨C, _, hC⟩ := hJ.1
  obtain ⟨D, _, hD⟩ := hJ.2
  have hforward := scaleMap_lipschitz hsource htarget J.toLinearMap L hL C hC
  have hbackward := scaleMap_lipschitz htarget hsource J.symm.toLinearMap L.symm hLinv D hD
  let e : finiteNormSubmodule hsource ≃L[ℂ] finiteNormSubmodule htarget :=
    { toLinearEquiv := L
      continuous_toFun := hforward.continuous
      continuous_invFun := hbackward.continuous }
  exact ⟨hsource, htarget, ⟨e, hL, hLinv, hJ⟩⟩

end Restriction

/-- Embeddings and lifting for an admissible inhomogeneous resolution. -/
theorem inhomogeneousEmbeddingsAndLifting :
    Specs.FourierAN06.Scales.inhomogeneousEmbeddingsAndLiftingType := by
  intro d hd r s p q hp hq
  have hB (a : ℝ) {b : ℝ≥0∞} (hb : 1 ≤ b) :
      DyadicNormLaws (inhomogeneousBesovNorm r a p b) :=
    besovNorm_laws (fun j : ℕ => (j : ℤ)) a hp hb
      (inhomogeneousBlockLinear r) (inhomogeneousBlockLinear_measurable r)
  have hF (a : ℝ) : DyadicNormLaws (inhomogeneousTriebelLizorkinNorm r a p q) :=
    triebelLizorkinNorm_laws (fun j : ℕ => (j : ℤ)) a hp hq
      (inhomogeneousBlockLinear r) (inhomogeneousBlockLinear_measurable r)
  constructor
  · intro hp_top
    exact ⟨scaleInclusion_of_le (hB s (le_min hp hq)) (hF s)
        (fun T => (inhomogeneousEmbeddingBounds hd r s p q hp hp_top hq T).1),
      scaleInclusion_of_le (hF s) (hB s (hp.trans (le_max_left p q)))
        (fun T => (inhomogeneousEmbeddingBounds hd r s p q hp hp_top hq T).2)⟩
  · intro t
    let J := (Lifting.besselPotentialEquiv (d := d) t).toLinearEquiv
    exact ⟨scaleLifting_of_bounds (hB s hq) (hB (s - t) hq) J
        (Lifting.inhomogeneousBesovLifting d hd r s t p q hp hq),
      fun hp_top => scaleLifting_of_bounds (hF s) (hF (s - t)) J
        (Lifting.inhomogeneousTriebelLizorkinLifting d hd r s t p q hp hp_top hq)⟩

/-- Embeddings and lifting for an admissible homogeneous resolution,
using the same homogeneous multiplier on the polynomial quotient at every exponent. -/
theorem homogeneousEmbeddingsAndLifting :
    Specs.FourierAN06.Scales.homogeneousEmbeddingsAndLiftingType := by
  intro d hd
  have hB (r : HomogeneousResolution d) (a : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
      DyadicNormLaws (homogeneousBesovNorm r a p q) :=
    besovNorm_laws id a hp hq (annularBlockFun r.annular) (homogeneousBlockFun_measurable r)
  have hF (r : HomogeneousResolution d) (a : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
      DyadicNormLaws (homogeneousTriebelLizorkinNorm r a p q) :=
    triebelLizorkinNorm_laws id a hp hq (annularBlockFun r.annular) (homogeneousBlockFun_measurable r)
  constructor
  · intro r s p q hp hp_top hq
    exact ⟨scaleInclusion_of_le (hB r s hp (le_min hp hq)) (hF r s hp hq)
        (fun T => (homogeneousEmbeddingBounds hd r s p q hp hp_top hq T).1),
      scaleInclusion_of_le (hF r s hp hq) (hB r s hp (hp.trans (le_max_left p q)))
        (fun T => (homogeneousEmbeddingBounds hd r s p q hp hp_top hq T).2)⟩
  · intro t
    obtain ⟨J, hJ, hK⟩ := Lifting.homogeneousLifts d hd t
    refine ⟨J, hJ, hK, fun r s p q hp hq => ?_⟩
    exact ⟨scaleLifting_of_bounds (hB r s hp hq) (hB r (s - t) hp hq) J.toLinearEquiv
        (Lifting.homogeneousBesovLifting d hd r s t p q hp hq J hJ hK),
      fun hp_top => scaleLifting_of_bounds (hF r s hp hq) (hF r (s - t) hp hq) J.toLinearEquiv
        (Lifting.homogeneousTriebelLizorkinLifting d hd r s t p q hp hp_top hq J hJ hK)⟩

end

end FourierAN06.Scales
