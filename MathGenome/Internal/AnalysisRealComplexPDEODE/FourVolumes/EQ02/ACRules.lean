import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACRules
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace FourVolumes.EQ02.ACRules
universe u v w

theorem lipschitzComp :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} {x : ℝ → X} {g : X → Y} {K : ℝ≥0},
    AbsolutelyContinuousOnInterval x a b → LipschitzOnWith K g (x '' uIcc a b) →
    AbsolutelyContinuousOnInterval (g ∘ x) a b := by
  intro X Y _ _ a b x g K hx hg
  exact hg.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

theorem normAC :
  ∀ {E : Type u} [NormedAddCommGroup E] {a b : ℝ} {x : ℝ → E},
    AbsolutelyContinuousOnInterval x a b →
    AbsolutelyContinuousOnInterval (fun t => ‖x t‖) a b := by
  intro E _ a b x hx
  exact lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hx

theorem smoothComp :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {x : ℝ → E} {g : E → F},
    AbsolutelyContinuousOnInterval x a b → (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 g (x t)) →
    AbsolutelyContinuousOnInterval (g ∘ x) a b := by
  intro E F _ _ _ _ a b x g hx hg
  have hl : LocallyLipschitzOn (x '' uIcc a b) g := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨K, U, hU, hK⟩ := (hg t ht).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact lipschitzComp hx hK

theorem chainRule :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {t : ℝ}
    {x : ℝ → E} {dx : E} {g : E → F} {D : E →L[ℝ] F},
    HasDerivWithinAt x dx s t → HasFDerivAt g D (x t) →
    HasDerivWithinAt (g ∘ x) (D dx) s t := by
  intro E F _ _ _ _ s t x dx g D hx hg
  exact hg.comp_hasDerivWithinAt t hx

theorem bilinearAC :
  ∀ {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {a b : ℝ} {x : ℝ → E} {y : ℝ → F},
    AbsolutelyContinuousOnInterval x a b → AbsolutelyContinuousOnInterval y a b →
    AbsolutelyContinuousOnInterval (fun t => B (x t) (y t)) a b := by
  intro E F G _ _ _ _ _ _ B a b x y hx hy
  have hp : AbsolutelyContinuousOnInterval (fun t => (x t, y t)) a b := by
    apply squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using Tendsto.add hx hy)
    · exact Finset.sum_nonneg fun i _ => dist_nonneg
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [Prod.dist_eq]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  apply smoothComp (g := fun z : E × F => B z.1 z.2) hp
  intro t _
  exact ((B.contDiff.comp contDiff_fst).clm_apply contDiff_snd).contDiffAt

theorem bilinearRule :
  ∀ {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {y : ℝ → F} {dx : E} {dy : F},
    HasDerivWithinAt x dx s t → HasDerivWithinAt y dy s t →
    HasDerivWithinAt (fun r => B (x r) (y r)) (B dx (y t) + B (x t) dy) s t := by
  intro E F G _ _ _ _ _ _ B s t x y dx dy hx hy
  exact (B.hasFDerivAt.comp_hasDerivWithinAt t hx).clm_apply hy

theorem normBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {dx : E} {d : ℝ},
    (𝓝[s \ {t}] t).NeBot → HasDerivWithinAt x dx s t →
    HasDerivWithinAt (fun r => ‖x r‖) d s t → |d| ≤ ‖dx‖ := by
  intro E _ _ s t x dx d hs hx hd
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).norm
    (hasDerivWithinAt_iff_tendsto_slope.mp hx).norm
  exact Eventually.of_forall fun r => by
    simp only [slope_def_module, norm_smul]
    exact mul_le_mul_of_nonneg_left (by
      rw [Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _) (norm_nonneg _)

theorem zeroAtMin :
  ∀ {t d : ℝ} {x : ℝ → ℝ}, (∀ᶠ r in 𝓝 t, 0 ≤ x r) → x t = 0 →
    HasDerivAt x d t → d = 0 := by
  intro t d x hn hz hd
  have hm : IsLocalMin x t := by
    filter_upwards [hn] with r hr
    change x t ≤ x r
    rwa [hz]
  exact hm.hasDerivAt_eq_zero hd

theorem normRule :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {dx : E},
    HasDerivWithinAt x dx s t → x t ≠ 0 →
    HasDerivWithinAt (fun r => ‖x r‖) (⟪x t, dx⟫ / ‖x t‖) s t := by
  intro E _ _ s t x dx hx hn
  have h := hx.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using h

theorem normBoundAt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {x : ℝ → E} {dx : E} {d : ℝ} (hx : HasDerivAt x dx t)
    (hd : HasDerivAt (fun r => ‖x r‖) d t) : |d| ≤ ‖dx‖ := by
  apply normBound (s := univ) _ hx.hasDerivWithinAt hd.hasDerivWithinAt
  rw [Set.sdiff_eq, univ_inter]
  infer_instance

end FourVolumes.EQ02.ACRules
