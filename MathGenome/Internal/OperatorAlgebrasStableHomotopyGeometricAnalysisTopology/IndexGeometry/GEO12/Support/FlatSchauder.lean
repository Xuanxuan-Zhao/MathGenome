import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FlatSchauder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace IndexGeometry.GEO12.Flat
open Sobolev Parabolic.Systems

theorem nearIntegral {α ρ : ℝ} (ha : 0 < α) (hr : 0 ≤ ρ) :
    (∫ h in (0 : ℝ)..ρ^2, h ^ ((α-2)/2)) = ρ ^ α / (α/2) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < (α-2)/2)),
    show (α-2)/2 + 1 = α/2 by ring, Real.zero_rpow (by linarith : α/2 ≠ 0),
    sub_zero, ← Real.rpow_natCast_mul hr]
  norm_num
  ring_nf

theorem tailIntegral {α ρ T d : ℝ} (hd : α < d) (hr : 0 < ρ) (ht : ρ^2 ≤ T) :
    (∫ h in ρ^2..T, ρ ^ d * h ^ ((α-d)/2-1)) ≤ ρ ^ α / ((d-α)/2) := by
  have hn : (0 : ℝ) ∉ [[ρ^2,T]] := by
    rw [uIcc_of_le ht]
    exact fun h => (sq_pos_of_pos hr).not_ge h.1
  rw [intervalIntegral.integral_const_mul, integral_rpow
    (Or.inr ⟨by linarith, hn⟩), sub_add_cancel,
    show (α-d)/2 = -((d-α)/2) by ring, div_neg, ← neg_div, neg_sub, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
    (le_trans (sq_nonneg ρ) ht) _)) (Real.rpow_nonneg hr.le d)) ?_
  rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_add hr]
  norm_num
  ring_nf
  exact le_rfl

theorem farIntegral {α ρ T : ℝ} (ha : α < 1) (hr : 0 < ρ) (ht : ρ^2 ≤ T) :
    (∫ h in ρ^2..T, ρ * h ^ ((α-3)/2) + ρ^2 * h ^ ((α-4)/2)) ≤
      (1 / ((1-α)/2) + 1 / ((2-α)/2)) * ρ ^ α := by
  have hn : (0 : ℝ) ∉ [[ρ^2,T]] := by
    rw [uIcc_of_le ht]
    exact fun h => (sq_pos_of_pos hr).not_ge h.1
  have hx := tailIntegral ha hr ht
  have hy := tailIntegral (by linarith : α < 2) hr ht
  rw [Real.rpow_one, show (α-1)/2-1 = (α-3)/2 by ring] at hx
  rw [Real.rpow_two, show (α-2)/2-1 = (α-4)/2 by ring] at hy
  rw [intervalIntegral.integral_add
    ((intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _)
    ((intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _)]
  exact (add_le_add hx hy).trans_eq (by ring)

variable {M : Manifold} {K : Type} [RCLike K]

theorem moment_convolution {g : X M → ℝ} {α C h d H : ℝ}
    (hg : moment (M := M) α C h d g) (hH : 0 ≤ H)
    (F : X M → K) (hf : Continuous F) (c : K)
    (hb : ∀ z, ‖F z - c‖ ≤ H * ‖z‖ ^ α) :
    Integrable (fun z => g z • (F z - c)) ∧
    (∫ z, g z • F z) = (∫ z, g z • (F z - c)) ∧
    ‖∫ z, g z • (F z - c)‖ ≤ H * (C * h ^ ((α-d)/2)) := by
  obtain ⟨hi,hzero,hw,hbound⟩ := hg
  have hb' : ∀ᵐ z ∂volume, ‖g z • (F z - c)‖ ≤ H * (|g z| * ‖z‖ ^ α) := by
    apply Filter.Eventually.of_forall
    intro z
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm H]
    exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)
  have hi' : Integrable (fun z => g z • (F z - c)) := (hw.const_mul H).mono'
    (hi.aestronglyMeasurable.smul (hf.sub continuous_const).aestronglyMeasurable) hb'
  refine ⟨hi', ?_, (norm_integral_le_of_norm_le (hw.const_mul H) hb').trans ?_⟩
  · have he : (fun z => g z • F z) =
        fun z => g z • (F z - c) + g z • c := by
      funext z
      simp [smul_sub]
    rw [he, integral_add hi' (hi.smul_const c), integral_smul_const, hzero, zero_smul, add_zero]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbound hH

open scoped ENNReal

theorem forcing_spatial {f : Fn M K} {I : Set ℝ} {α s : ℝ}
    (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I) (x y : X M) :
    ‖f (x,s) - f (y,s)‖ ≤ (localNorm (M := M) univ I 0 α f).toReal * dist x y ^ α := by
  by_cases h : x = y
  · subst y
    rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) α)).mp
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  let G := mixed (M := M) univ I 0 0 f
  have he : ‖G (x,s) - G (y,s)‖ = ‖f (x,s) - f (y,s)‖ := by
    simp only [G, mixed, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
  have hd : distance (M := M) (x,s) (y,s) = dist x y := by simp [distance]
  rw [← he, ← hd]
  refine le_trans ?_ (show seminorm (M := M) (univ ×ˢ I) α G ≤
    localNorm (M := M) univ I 0 α f by simp [localNorm, G])
  unfold seminorm
  exact le_iSup_of_le (x,s) (le_iSup_of_le ⟨mem_univ x, hs⟩
    (le_iSup_of_le (y,s) (le_iSup_of_le ⟨mem_univ y, hs⟩
      (le_iSup_of_le (show (x,s) ≠ (y,s) by simp [h]) le_rfl))))


theorem forcing_continuous {f : Fn M K} {I : Set ℝ} {α s : ℝ}
    (ha : 0 < α) (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I) :
    Continuous (fun x => f (x,s)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => forcing_spatial hf hs y x) ?_
  have hc : Continuous (fun y => (localNorm (M := M) univ I 0 α f).toReal * dist y x ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
      (continuous_id.dist continuous_const))
  simpa [Real.zero_rpow ha.ne'] using hc.tendsto x

theorem spatialIntegral {f : Fn M K} {I : Set ℝ} {α s C h d : ℝ}
    (ha : 0 < α) (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I)
    (x : X M) {g : X M → ℝ} (hg : moment (M := M) α C h d g) :
    Integrable (fun y => g (x-y) • (f (y,s) - f (x,s))) ∧
    ‖∫ y, g (x-y) • (f (y,s) - f (x,s))‖ ≤
      (localNorm (M := M) univ I 0 α f).toReal * (C * h ^ ((α-d)/2)) := by
  let F := fun z => f (x-z,s)
  have hc : Continuous F := (forcing_continuous ha hf hs).comp
    (continuous_const.sub continuous_id)
  obtain ⟨hi,_,hb⟩ := moment_convolution hg ENNReal.toReal_nonneg F hc (f (x,s))
    (H := (localNorm (M := M) univ I 0 α f).toReal) (fun z => by
      simpa [F, dist_eq_norm] using forcing_spatial hf hs (x-z) x)
  let G := fun z => g z • (F z - f (x,s))
  have he : (fun y => g (x-y) • (f (y,s) - f (x,s))) = fun y => G (x-y) := by
    ext y
    simp [G,F]
  rw [he, integral_sub_left_eq_self G volume x]
  exact ⟨(integrable_comp_sub_left G x).mpr hi,hb⟩

theorem nearDuhamel {f : Fn M K} {T t a α C : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (hf : localNorm (M := M) univ (Icc 0 T) 0 α f < ⊤)
    (hm : ∀ h : ℝ, 0 < h → moment (M := M) α C h 2 (kernel (M := M) A i j h))
    (x : X M) (hla : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) :
    ‖∫ s in Ioc a t, ∫ y, integrand (M := M) A f i j x t s y‖ ≤
      (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal * C *
        ((t-a) ^ (α/2) / (α/2)) := by
  let H := (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal
  let F := fun s => ∫ y, integrand (M := M) A f i j x t s y
  have he : (∫ h in (0 : ℝ)..t-a, F (t-h)) = ∫ s in Ioc a t, F s := by
    rw [intervalIntegral.integral_comp_sub_left F, sub_sub_cancel, sub_zero,
      intervalIntegral.integral_of_le hat]
  change ‖∫ s in Ioc a t, F s‖ ≤ _
  rw [← he]
  have hi : IntervalIntegrable (fun h : ℝ => h ^ ((α-2)/2)) volume 0 (t-a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr hat)
    ?_ (hi.const_mul (H*C))).trans_eq ?_
  · apply Filter.Eventually.of_forall
    intro h hh
    have hs : t-h ∈ Icc 0 T := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hb := (spatialIntegral ha hf hs x (hm (t-(t-h)) (by linarith [hh.1]))).2
    unfold F integrand
    rw [← mul_assoc, sub_sub_cancel] at hb
    rw [sub_sub_cancel]
    exact hb
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < (α-2)/2)),
      show (α-2)/2 + 1 = α/2 by ring, Real.zero_rpow (by linarith : α/2 ≠ 0), sub_zero]

def tailCost (α : ℝ) := 1 / ((1-α)/2) + 1 / ((2-α)/2)

theorem farDifference {α ρ u B : ℝ} (F G : ℝ → K)
    (ha : α < 1) (hr : 0 < ρ) (hu : ρ^2 ≤ u) (hB : 0 ≤ B)
    (h : ∀ s ∈ Icc 0 (u-ρ^2), ‖F s - G s‖ ≤
      B * (ρ * (u-s) ^ ((α-3)/2) + ρ^2 * (u-s) ^ ((α-4)/2))) :
    ‖∫ s in Ioc 0 (u-ρ^2), F s - G s‖ ≤ B * (tailCost α * ρ ^ α) := by
  have hn : (0 : ℝ) ∉ [[ρ^2,u]] := by
    rw [uIcc_of_le hu]
    exact fun h => (sq_pos_of_pos hr).not_ge h.1
  have hi : IntervalIntegrable (fun x : ℝ =>
      ρ * x ^ ((α-3)/2) + ρ^2 * x ^ ((α-4)/2)) volume (ρ^2) u :=
    ((intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _).add
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _)
  have he : (∫ x in ρ^2..u, F (u-x) - G (u-x)) =
      ∫ s in Ioc 0 (u-ρ^2), F s - G s := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hu)]
    simpa only [sub_self] using
      intervalIntegral.integral_comp_sub_left (a := ρ^2) (b := u) (fun s => F s - G s) u
  rw [← he]
  refine (intervalIntegral.norm_integral_le_of_norm_le hu ?_ (hi.const_mul B)).trans ?_
  · apply Filter.Eventually.of_forall
    intro x hx
    simpa only [sub_sub_cancel] using h (u-x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (farIntegral ha hr hu) hB

theorem splitTime (F : ℝ → K) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (hi : IntegrableOn F (Ioc 0 t)) :
    (∫ s in Ioc 0 t, F s) = (∫ s in Ioc 0 a, F s) + ∫ s in Ioc a t, F s := by
  have hl := hi.mono_set (Ioc_subset_Ioc_right ht)
  have hr := hi.mono_set (Ioc_subset_Ioc_left ha)
  rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr hl)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hr),
    intervalIntegral.integral_of_le (ha.trans ht)]

theorem jointDifference {α ρ t u B D : ℝ} (F G : ℝ → K)
    (ha : α < 1) (hr : 0 < ρ) (hu : 0 ≤ u) (htu : u ≤ t) (hgap : t-u ≤ ρ^2)
    (hB : 0 ≤ B) (hi : IntegrableOn F (Ioc 0 t)) (hj : IntegrableOn G (Ioc 0 u))
    (hnF : ∀ a ∈ Icc 0 t, t-a ≤ 2*ρ^2 → ‖∫ s in Ioc a t, F s‖ ≤ D * ρ ^ α)
    (hnG : ∀ a ∈ Icc 0 u, u-a ≤ 2*ρ^2 → ‖∫ s in Ioc a u, G s‖ ≤ D * ρ ^ α)
    (hfar : ∀ s ∈ Icc 0 (u-ρ^2), ‖F s - G s‖ ≤
      B * (ρ * (u-s) ^ ((α-3)/2) + ρ^2 * (u-s) ^ ((α-4)/2))) :
    ‖(∫ s in Ioc 0 t, F s) - ∫ s in Ioc 0 u, G s‖ ≤
      (B * tailCost α + 2*D) * ρ ^ α := by
  let a := max 0 (u-ρ^2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hau : a ≤ u := max_le hu (sub_le_self _ (sq_nonneg ρ))
  have hal : u-ρ^2 ≤ a := le_max_right _ _
  have hat := hau.trans htu
  have h1 := hnF a ⟨ha0,hat⟩ (by linarith)
  have h2 := hnG a ⟨ha0,hau⟩ (by linarith)
  have h3 : ‖(∫ s in Ioc 0 a, F s) - ∫ s in Ioc 0 a, G s‖ ≤
      B * (tailCost α * ρ ^ α) := by
    rw [← integral_sub (hi.mono_set (Ioc_subset_Ioc_right hat))
      (hj.mono_set (Ioc_subset_Ioc_right hau))]
    rcases le_total (ρ^2) u with h | h
    · rw [show a = u-ρ^2 from max_eq_right (sub_nonneg.mpr h)]
      exact farDifference F G ha hr h hB hfar
    · rw [show a = 0 from max_eq_left (sub_nonpos.mpr h), Ioc_self, setIntegral_empty, norm_zero]
      have hp : 0 ≤ tailCost α := add_nonneg (one_div_nonneg.mpr (by linarith))
        (one_div_nonneg.mpr (by linarith))
      exact mul_nonneg hB (mul_nonneg hp (Real.rpow_nonneg hr.le _))
  rw [splitTime F ha0 hat hi, splitTime G ha0 hau hj, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add h3
    ((norm_sub_le _ _).trans (add_le_add h1 h2))).trans_eq (by ring))

def slice (A : Mat M) (f : Fn M K) (i j : Ix M) (x : X M) (t s : ℝ) : K :=
  ∫ y, integrand (M := M) A f i j x t s y

def nearCost (α : ℝ) := (2 : ℝ) ^ (α/2) / (α/2)

theorem nearSlice {f : Fn M K} {T t a α C ρ : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (hf : localNorm (M := M) univ (Icc 0 T) 0 α f < ⊤) (hC : 0 ≤ C)
    (hm : ∀ h : ℝ, 0 < h → moment (M := M) α C h 2 (kernel (M := M) A i j h))
    (x : X M) (ht : t ≤ T) (hr : 0 ≤ ρ)
    (ha' : a ∈ Icc 0 t) (hs : t-a ≤ 2*ρ^2) :
    ‖∫ s in Ioc a t, slice (M := M) A f i j x t s‖ ≤
      (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal * C * nearCost α * ρ ^ α := by
  refine (nearDuhamel ha hf hm x ha'.1 ha'.2 ht).trans ?_
  have hh : 0 ≤ α/2 := by linarith
  have hp := Real.rpow_le_rpow (sub_nonneg.mpr ha'.2) hs hh
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg ρ), ← Real.rpow_natCast_mul hr,
    show (↑(2 : ℕ) : ℝ) * (α/2) = α by push_cast; ring] at hp
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hh)
    (mul_nonneg ENNReal.toReal_nonneg hC)).trans_eq (by unfold nearCost; ring)

theorem hessianIncrement_of_far (rep : representation)
    {v f : Fn M K} {T t u α B C : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (ha1 : α < 1) (hT : 0 < T) (hA : Positive (M := M) A)
    (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (hz : ∀ x, v (x,0) = 0) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hm : ∀ h : ℝ, 0 < h → moment (M := M) α C h 2 (kernel (M := M) A i j h))
    (x y : X M) (hu : 0 ≤ u) (htu : u ≤ t) (ht : t ≤ T)
    (hfar : let ρ := distance (M := M) (x,t) (y,u)
            ∀ s ∈ Icc 0 (u-ρ^2),
              ‖slice (M := M) A f i j x t s - slice (M := M) A f i j y u s‖ ≤
              B * (ρ * (u-s) ^ ((α-3)/2) + ρ^2 * (u-s) ^ ((α-4)/2))) :
    ‖d2 (M := M) (fun z => v (z,t)) x i j - d2 (M := M) (fun z => v (z,u)) y i j‖ ≤
      (B * tailCost α + 2*((localNorm (M := M) univ (Icc 0 T) 0 α f).toReal *
      C * nearCost α)) * distance (M := M) (x,t) (y,u) ^ α := by
  let ρ := distance (M := M) (x,t) (y,u)
  have h1 : dist x y ≤ ρ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h2 : Real.sqrt |t-u| ≤ ρ := le_add_of_nonneg_left dist_nonneg
  have hgap : t-u ≤ ρ^2 := by
    rw [← abs_of_nonneg (sub_nonneg.mpr htu), ← Real.sq_sqrt (abs_nonneg (t-u))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 _
  rcases lt_or_ge 0 ρ with hr | hr
  · obtain ⟨_,hi,hx⟩ := rep M K α T ha ha1 hT A hA v f hd he hz i j x t ⟨hu.trans htu,ht⟩
    obtain ⟨_,hj,hy⟩ := rep M K α T ha ha1 hT A hA v f hd he hz i j y u ⟨hu,htu.trans ht⟩
    rw [hx,hy]
    exact jointDifference (slice (M := M) A f i j x t) (slice (M := M) A f i j y u)
      ha1 hr hu htu hgap hB hi hj
      (fun _ => nearSlice ha hd.2.2.1 hC hm x ht hr.le)
      (fun _ => nearSlice ha hd.2.2.1 hC hm y (htu.trans ht) hr.le) hfar
  · have hzero := le_antisymm hr (dist_nonneg.trans h1)
    have hxy := dist_eq_zero.mp (le_antisymm (h1.trans hr) dist_nonneg)
    rw [hzero] at hgap
    have htu' : t = u := by linarith
    change _ ≤ _ * ρ ^ α
    rw [hzero, Real.zero_rpow ha.ne', mul_zero, hxy, htu', sub_self, norm_zero]
open scoped Topology ContDiff
open Filter
abbrev SpaceTime (M : Manifold) := ℝ × X M

theorem gaussianSmooth (A : Mat M) (p : SpaceTime M) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (gaussian (M := M) A)) p := by
  let B : Matrix (Ix M) (Ix M) ℝ := Matrix.of A
  have hq : ContDiff ℝ ∞ (fun z : X M => quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z) := by
    unfold quad
    fun_prop
  have hn : ContDiffAt ℝ ∞ (fun q : SpaceTime M =>
      Real.exp (-quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) q.2 / (4*q.1))) p :=
    (((hq.contDiffAt.comp p contDiffAt_snd).neg.div
      (contDiffAt_const.mul contDiffAt_fst) (mul_ne_zero (by norm_num) hp.ne')).exp)
  have hd : ContDiffAt ℝ ∞ (fun q : SpaceTime M =>
      Real.sqrt ((4 * Real.pi * q.1) ^ M.dim)) p :=
    ((contDiffAt_const.mul contDiffAt_fst).pow _).sqrt (by dsimp; positivity)
  have he : Function.uncurry (gaussian (M := M) A) =ᶠ[𝓝 p]
      fun q : SpaceTime M => Real.exp (-quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) q.2 / (4*q.1)) /
        Real.sqrt ((4 * Real.pi * q.1) ^ M.dim) / Real.sqrt B.det := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq'
    change 0 < q.1 at hq'
    simp only [Function.uncurry, gaussian, B, Real.sqrt_mul (by positivity :
      0 ≤ (4 * Real.pi * q.1) ^ M.dim)]
    ring
  exact ((hn.div hd (by dsimp; positivity)).div_const _).congr_of_eventuallyEq he

theorem partialSmooth {g : ℝ → X M → ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (k : Ix M) (p : SpaceTime M) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun h z => fderiv ℝ (g h) z (Pi.single k 1))) p := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun q : SpaceTime M => g q.1)) (p,p.2) :=
    (hg p hp).comp (p,p.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (hc.fderiv contDiffAt_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffAt_const

theorem kernelSmooth (A : Mat M) (i j : Ix M) (p : SpaceTime M) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (kernel (M := M) A i j)) p :=
  partialSmooth (M := M) (partialSmooth (M := M) (gaussianSmooth A) j) i p hp

def conv (g : ℝ → X M → ℝ) (F : X M → K) (p : SpaceTime M) :=
  ∫ y, g p.1 (p.2-y) • F y

theorem conv_derivative {g : ℝ → X M → ℝ} {F : X M → K}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (hf : Continuous F) (hs : HasCompactSupport F) (p : SpaceTime M) (hp : 0 < p.1) :
    DifferentiableAt ℝ (conv (M := M) g F) p ∧
    ∀ w, fderiv ℝ (conv (M := M) g F) p w =
      ∫ y, fderiv ℝ (Function.uncurry g) (p.1,p.2-y) w • F y := by
  let U : Set (SpaceTime M) := {q | 0 < q.1}
  obtain ⟨D,hD,hpD,hDU⟩ := exists_compact_subset
    (show IsOpen U from isOpen_lt continuous_const continuous_fst) (show p ∈ U from hp)
  let H := fun (q : SpaceTime M) (y : X M) =>
    (fderiv ℝ (Function.uncurry g) (q - (0,y))).smulRight (F y)
  have hc : ∀ (q : SpaceTime M), q ∈ D → ∀ y, ContinuousAt (Function.uncurry H) (q,y) := by
    intro q hq y
    have hpos : 0 < (q - (0,y)).1 := by simpa using (show 0 < q.1 from hDU hq)
    have ht : Continuous (fun r : SpaceTime M × X M => r.1 - (0,r.2)) := by fun_prop
    have hk := (((hg _ hpos).continuousAt_fderiv (by simp)).comp (f := fun r : SpaceTime M × X M => r.1 - (0,r.2)) (x := (q,y)) ht.continuousAt)
    exact ((ContinuousLinearMap.smulRightL ℝ (SpaceTime M) K).continuous.continuousAt.comp hk).clm_apply
      (hf.continuousAt.comp continuousAt_snd)
  have hc' : Continuous (H p) := continuous_iff_continuousAt.mpr fun y =>
    (hc p (interior_subset hpD) y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨C,hC⟩ := (hD.prod hs.isCompact).exists_bound_of_continuousOn
    (f := Function.uncurry H) (fun ⟨q,y⟩ h => (hc q h.1 y).continuousWithinAt)
  have hi : Integrable (H p) := hc'.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hs.isCompact (by
      intro y hy
      by_contra h
      exact hy (by simp [H, image_eq_zero_of_notMem_tsupport h])))
  have hcont : ∀ q ∈ D, Continuous (fun y => g q.1 (q.2-y) • F y) := by
    intro q hq
    apply Continuous.smul _ hf
    exact continuous_iff_continuousAt.mpr fun y =>
      (hg (q.1,q.2-y) (show 0 < q.1 from hDU hq)).continuousAt.comp
        (f := fun z : X M => (q.1,q.2-z)) (x := y) (by fun_prop)
  have hdiff : HasFDerivAt (conv (M := M) g F) (∫ y, H p y) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun q y => g q.1 (q.2-y) • F y) (F' := H)
      (bound := (tsupport F).indicator (fun _ => C)) (mem_interior_iff_mem_nhds.mp hpD)
      (Filter.Eventually.mono (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hpD)) fun q hq =>
        (hcont q hq).aestronglyMeasurable)
      ((hcont p (interior_subset hpD)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hs.isCompact ?_))
      hi.aestronglyMeasurable (Eventually.of_forall ?_) ?_ (Eventually.of_forall ?_)
    · intro y hy
      by_contra h
      exact hy (by simp [image_eq_zero_of_notMem_tsupport h])
    · intro y q hq
      by_cases hy : y ∈ tsupport F
      · rw [indicator_of_mem hy]
        exact hC (q,y) ⟨hq,hy⟩
      · simp [H, hy, image_eq_zero_of_notMem_tsupport hy]
    · exact (integrableOn_const hs.isCompact.measure_lt_top.ne).integrable_indicator
        hs.isCompact.measurableSet
    · intro y q hq
      have hpos : 0 < (q - (0,y)).1 := by simpa using (show 0 < q.1 from hDU hq)
      have ht := ((hg _ hpos).differentiableAt (by simp)).hasFDerivAt.comp q
        ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const (0,y))
      simpa [Function.comp_def, H, Function.uncurry, Prod.mk_sub_mk] using ht.smul_const (F y)
  refine ⟨hdiff.differentiableAt, fun w => ?_⟩
  rw [hdiff.fderiv, ContinuousLinearMap.integral_apply hi]
  obtain ⟨t,x⟩ := p
  simp [H, Prod.mk_sub_mk]

theorem forcing_support {v f : Fn M K} {α T s : ℝ} {A : Mat M}
    (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (hs : s ∈ Icc 0 T) : HasCompactSupport (fun x => f (x,s)) := by
  obtain ⟨D,hD,hv⟩ := hd.1
  apply HasCompactSupport.of_support_subset_isCompact hD
  intro x hx
  by_contra h
  have ht : (fun r => v (x,r)) =ᶠ[𝓝[Icc 0 T] s] fun _ => 0 :=
    (eventually_mem_nhdsWithin).mono fun r hr => hv x h r hr
  have hx' : (fun y => v (y,s)) =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_mem_set.mpr (hD.isClosed.isOpen_compl.mem_nhds h)).mono
      fun y hy => hv y hy s hs
  have hj (j : Ix M) : (fun y => fderiv ℝ (fun z => v (z,s)) y (Pi.single j 1))
      =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hx'] with y hy
    change (fun z => v (z,s)) =ᶠ[𝓝 y] fun _ => 0 at hy
    rw [hy.fderiv_eq]
    simp
  have hd2 (i j : Ix M) : d2 (M := M) (fun z => v (z,s)) x i j = 0 := by
    unfold d2
    rw [(hj j).fderiv_eq]
    simp
  have eq := he x s hs
  rw [ht.derivWithin_eq (hv x h s hs)] at eq
  simp [hd2] at eq
  exact hx eq.symm

theorem uncentered {f : Fn M K} {I : Set ℝ} {α s C h d : ℝ}
    (ha : 0 < α) (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I)
    (x : X M) {g : X M → ℝ} (hg : moment (M := M) α C h d g) :
    (∫ y, g (x-y) • f (y,s)) = (∫ y, g (x-y) • (f (y,s) - f (x,s))) ∧
    ‖∫ y, g (x-y) • f (y,s)‖ ≤
      (localNorm (M := M) univ I 0 α f).toReal * (C * h ^ ((α-d)/2)) := by
  obtain ⟨hi,hb⟩ := spatialIntegral ha hf hs x hg
  have hi' := ((integrable_comp_sub_left g x).mpr hg.1).smul_const (f (x,s))
  have eq := integral_add hi hi'
  simp only [smul_sub, sub_add_cancel, integral_smul_const, integral_sub_left_eq_self,
    hg.2.1, zero_smul, add_zero] at eq
  simp only [← smul_sub] at eq
  exact ⟨eq,eq.symm ▸ hb⟩

theorem spaceAxis {g : ℝ → X M → ℝ} (p : SpaceTime M)
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) (w : X M) :
    fderiv ℝ (Function.uncurry g) p (0,w) = fderiv ℝ (g p.1) p.2 w := by
  have he := hg.hasFDerivAt.comp (f := fun z => (p.1,z)) p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _))
  exact (congrArg (fun L : X M →L[ℝ] ℝ => L w) he.fderiv).symm

theorem timeAxis {g : ℝ → X M → ℝ} (p : SpaceTime M)
    (hg : DifferentiableAt ℝ (Function.uncurry g) p) :
    fderiv ℝ (Function.uncurry g) p (1,0) = deriv (fun r => g r p.2) p.1 := by
  have he := hg.hasFDerivAt.comp_hasDerivAt (f := fun r => (r,p.2)) p.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact he.deriv.symm

theorem linearBound (L : SpaceTime M →L[ℝ] K) (w : SpaceTime M)
    {a b : ℝ} (ht : ‖L (1,0)‖ ≤ b)
    (hx : ∀ k : Ix M, ‖L (0, Pi.single k 1)‖ ≤ a) :
    ‖L w‖ ≤ ‖w.1‖ * b + M.dim * (‖w.2‖ * a) := by
  have he : w = w.1 • (1, (0 : X M)) +
      ∑ k : Ix M, w.2 k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
    ext k
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  calc
    ‖L w‖ = ‖w.1 • L (1,0) + ∑ k : Ix M, w.2 k • L (0, Pi.single k 1)‖ := by
      conv_lhs => rw [he, map_add, map_smul, map_sum]; simp only [map_smul]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      · refine (Finset.sum_le_sum (g := fun _ => ‖w.2‖ * a) ?_).trans_eq (by simp [Ix])
        intro k _
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm w.2 k) (hx k) (norm_nonneg _) (norm_nonneg _)

def momentFamily (α C : ℝ) (g : ℝ → X M → ℝ) : Prop :=
  ∀ h, 0 < h → moment (M := M) α C h 2 (g h) ∧
    (∀ k : Ix M, moment (M := M) α C h 3
      (fun z => fderiv ℝ (g h) z (Pi.single k 1))) ∧
    moment (M := M) α C h 4 (fun z => deriv (fun r => g r z) h)

theorem conv_bound {g : ℝ → X M → ℝ} {f : Fn M K} {α C s : ℝ} {I : Set ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (hm : momentFamily (M := M) α C g) (ha : 0 < α)
    (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I)
    (hc : HasCompactSupport (fun x => f (x,s)))
    (p w : SpaceTime M) (hp : 0 < p.1) :
    let H := (localNorm (M := M) univ I 0 α f).toReal
    ‖fderiv ℝ (conv (M := M) g (fun x => f (x,s))) p w‖ ≤
      ‖w.1‖ * (H * (C * p.1 ^ ((α-4)/2))) +
        M.dim * (‖w.2‖ * (H * (C * p.1 ^ ((α-3)/2)))) := by
  have hd := (conv_derivative hg (forcing_continuous ha hf hs) hc p hp).2
  have hq (y : X M) := (hg (p.1,p.2-y) hp).differentiableAt (by simp)
  apply linearBound (M := M)
  · rw [hd]
    simp_rw [fun y => timeAxis (M := M) _ (hq y)]
    exact (uncentered ha hf hs p.2 (hm _ hp).2.2).2
  · intro k
    rw [hd]
    simp_rw [fun y => spaceAxis (M := M) _ (hq y)]
    exact (uncentered ha hf hs p.2 ((hm _ hp).2.1 k)).2


def farCost (M : Manifold) (H C : ℝ) := (M.dim + 1 : ℝ) * H * C

theorem conv_increment {g : ℝ → X M → ℝ} {f : Fn M K} {α C s ρ : ℝ} {I : Set ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (hm : momentFamily (M := M) α C g) (ha : 0 < α) (ha1 : α < 1) (hC : 0 ≤ C)
    (hf : localNorm (M := M) univ I 0 α f < ⊤) (hs : s ∈ I)
    (hc : HasCompactSupport (fun x => f (x,s)))
    (p q : SpaceTime M) (hp : 0 < p.1) (hpq : p.1 ≤ q.1)
    (ht : q.1 - p.1 ≤ ρ^2) (hx : ‖q.2 - p.2‖ ≤ ρ) :
    let G := conv (M := M) g (fun x => f (x,s))
    ‖G q - G p‖ ≤ farCost M (localNorm (M := M) univ I 0 α f).toReal C *
      (ρ * p.1 ^ ((α-3)/2) + ρ^2 * p.1 ^ ((α-4)/2)) := by
  let G := conv (M := M) g (fun x => f (x,s))
  let w := q - p
  let P := fun r : ℝ => p + r • w
  have hl (r : ℝ) (hr : 0 ≤ r) : p.1 ≤ (P r).1 :=
    le_add_of_nonneg_right (mul_nonneg hr (sub_nonneg.mpr hpq))
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (G ∘ P) (fderiv ℝ G (P r) w) (Icc 0 1) r := by
    have hder := (conv_derivative hg (forcing_continuous ha hf hs) hc (P r)
      (hp.trans_le (hl r hr.1))).1
    have hp' : HasDerivAt P w r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const w).const_add p)
    exact (hder.hasFDerivAt.comp_hasDerivAt r hp').hasDerivWithinAt
  have h0 : P 0 = p := by simp [P]
  have h1 : P 1 = q := by simp [P,w]
  change ‖G q - G p‖ ≤ _
  rw [← show (G ∘ P) 1 = G q by rw [Function.comp_apply,h1],
    ← show (G ∘ P) 0 = G p by rw [Function.comp_apply,h0] ]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' hd
  intro r hr
  have hrp := hl r hr.1
  let H := (localNorm (M := M) univ I 0 α f).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hx
  have hw : ‖w.1‖ ≤ ρ^2 := by
    change ‖q.1 - p.1‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq)]
  have hpow (d : ℝ) (hd' : α ≤ d) :
      H * (C * (P r).1 ^ ((α-d)/2)) ≤ H * (C * p.1 ^ ((α-d)/2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hrp (by linarith)) hC) hH
  refine (conv_bound hg hm ha hf hs hc (P r) w (hp.trans_le hrp)).trans ?_
  have hpos := hp.trans_le hrp
  refine (add_le_add (mul_le_mul hw (hpow 4 (by linarith)) (by positivity) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul hx (hpow 3 (by linarith))
      (by positivity) hρ) (Nat.cast_nonneg M.dim))).trans ?_
  unfold farCost
  change _ ≤ ((M.dim : ℝ)+1)*H*C * _
  have hnn : 0 ≤ H*C*(ρ * p.1 ^ ((α-3)/2)) +
      M.dim*H*C*(ρ^2 * p.1 ^ ((α-4)/2)) := by positivity
  linarith only [hnn]


theorem farSlice {v f : Fn M K} {T t u α C : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (ha1 : α < 1) (hC : 0 ≤ C)
    (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (hm : momentFamily (M := M) α C (kernel (M := M) A i j))
    (x y : X M) (htu : u ≤ t) (ht : t ≤ T) :
    let ρ := distance (M := M) (x,t) (y,u)
    ∀ s ∈ Icc 0 (u-ρ^2),
      ‖slice (M := M) A f i j x t s - slice (M := M) A f i j y u s‖ ≤
      farCost M (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal C *
        (ρ * (u-s) ^ ((α-3)/2) + ρ^2 * (u-s) ^ ((α-4)/2)) := by
  intro ρ s hs
  have hx : ‖x-y‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hgap : t-u ≤ ρ^2 := by
    have h2 : Real.sqrt |t-u| ≤ ρ := le_add_of_nonneg_left dist_nonneg
    rw [← abs_of_nonneg (sub_nonneg.mpr htu), ← Real.sq_sqrt (abs_nonneg (t-u))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 _
  by_cases h : ρ = 0
  · have hxy := sub_eq_zero.mp (norm_le_zero_iff.mp (hx.trans h.le))
    have htu' : t = u := by rw [h] at hgap; linarith
    rw [h, hxy, htu']
    simp
  have hu : 0 < u-s := by linarith [sq_pos_of_ne_zero h,hs.2]
  have ht' : 0 < t-s := by linarith
  have hs' : s ∈ Icc 0 T := ⟨hs.1, by linarith⟩
  have hv := conv_increment (kernelSmooth A i j) hm ha ha1 hC hd.2.2.1 hs'
    (forcing_support hd he hs') (u-s,y) (t-s,x) hu (sub_le_sub_right htu s)
    (by linarith : (t-s)-(u-s) ≤ ρ^2) hx
  simp only [conv] at hv
  rw [(uncentered ha hd.2.2.1 hs' x (hm _ ht').1).1,
      (uncentered ha hd.2.2.1 hs' y (hm _ hu).1).1] at hv
  exact hv

def hessianCost (M : Manifold) (α C : ℝ) :=
  farCost M 1 C * tailCost α + 2 * (C * nearCost α)

theorem hessianIncrement (rep : representation)
    {v f : Fn M K} {T α C : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (ha1 : α < 1) (hT : 0 < T) (hA : Positive (M := M) A)
    (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (hz : ∀ x, v (x,0) = 0) (hC : 0 ≤ C)
    (hm : momentFamily (M := M) α C (kernel (M := M) A i j))
    (x y : X M) {t u : ℝ} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    ‖d2 (M := M) (fun z => v (z,t)) x i j - d2 (M := M) (fun z => v (z,u)) y i j‖ ≤
      hessianCost M α C * (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal *
        distance (M := M) (x,t) (y,u) ^ α := by
  suffices ho : ∀ (a b : X M) (r s : ℝ), 0 ≤ s → s ≤ r → r ≤ T →
      ‖d2 (M := M) (fun z => v (z,r)) a i j - d2 (M := M) (fun z => v (z,s)) b i j‖ ≤
        hessianCost M α C * (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal *
          distance (M := M) (a,r) (b,s) ^ α by
    rcases le_total u t with h | h
    · exact ho x y t u hu.1 h ht.2
    · rw [norm_sub_rev, show distance (M := M) (x,t) (y,u) =
          distance (M := M) (y,u) (x,t) by simp [distance, dist_comm x y, abs_sub_comm t u] ]
      exact ho y x u t ht.1 h hu.2
  intro a b r s hs hsr hr
  have hB : 0 ≤ farCost M (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal C := by
    unfold farCost
    positivity
  refine (hessianIncrement_of_far rep ha ha1 hT hA hd he hz hB hC
    (fun h hh => (hm h hh).1) a b hs hsr hr (farSlice ha ha1 hC hd he hm a b hsr hr)).trans_eq ?_
  unfold hessianCost farCost
  ring

theorem forcing_joint {f : Fn M K} {I : Set ℝ} {α : ℝ}
    (hf : localNorm (M := M) univ I 0 α f < ⊤)
    {p q : X M × ℝ} (hp : p.2 ∈ I) (hq : q.2 ∈ I) :
    ‖f p - f q‖ ≤ (localNorm (M := M) univ I 0 α f).toReal *
      distance (M := M) p q ^ α := by
  by_cases h : p = q
  · subst q
    rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _)) _)
  have hd : 0 < distance (M := M) p q := by
    by_cases he : p.1 = q.1
    · have ht : p.2 ≠ q.2 := fun e => h (Prod.ext he e)
      exact add_pos_of_nonneg_of_pos dist_nonneg
        (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht)))
    exact add_pos_of_pos_of_nonneg (dist_pos.mpr he) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mp
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  let G := mixed (M := M) univ I 0 0 f
  have he : ‖G p - G q‖ = ‖f p - f q‖ := by
    simp only [G, mixed, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
  rw [← he]
  refine le_trans ?_ (show seminorm (M := M) (univ ×ˢ I) α G ≤
    localNorm (M := M) univ I 0 α f by simp [localNorm, G])
  unfold seminorm
  exact le_iSup_of_le p (le_iSup_of_le ⟨mem_univ _, hp⟩
    (le_iSup_of_le q (le_iSup_of_le ⟨mem_univ _, hq⟩ (le_iSup_of_le h le_rfl))))

theorem forcing_continuousOn {f : Fn M K} {I : Set ℝ} {α : ℝ}
    (ha : 0 < α) (hf : localNorm (M := M) univ I 0 α f < ⊤) :
    ContinuousOn f (univ ×ˢ I) := by
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun q => (localNorm (M := M) univ I 0 α f).toReal *
      distance (M := M) q p ^ α) := by
    apply Continuous.mul continuous_const
    apply (Real.continuous_rpow_const ha.le).comp
    unfold distance
    fun_prop
  have ht := (hc.tendsto p).mono_left (nhdsWithin_le_nhds (s := univ ×ˢ I))
  simp only [distance,dist_self, sub_self, abs_zero, Real.sqrt_zero, add_zero,
    Real.zero_rpow ha.ne', mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun q hq => forcing_joint hf hq.2 hp.2) ht

theorem integrand_continuousOn {f : Fn M K} {α T t : ℝ} (ha : 0 < α)
    (hf : localNorm (M := M) univ (Icc 0 T) 0 α f < ⊤)
    (A : Mat M) (i j : Ix M) (x : X M) (ht : t ≤ T) :
    ContinuousOn (Function.uncurry (integrand (M := M) A f i j x t)) (Ioo 0 t ×ˢ univ) := by
  let U : Set (SpaceTime M) := Ioo 0 t ×ˢ univ
  have hc := forcing_continuousOn ha hf
  have hg : ContinuousOn (fun p : SpaceTime M =>
      kernel (M := M) A i j (t-p.1) (x-p.2)) U := by
    intro p hp
    exact ((kernelSmooth A i j (t-p.1,x-p.2) (sub_pos.mpr hp.1.2)).continuousAt.comp
      (x := p) (f := fun q : SpaceTime M => (t-q.1,x-q.2)) (by fun_prop)).continuousWithinAt
  exact hg.smul ((hc.comp (f := fun p : SpaceTime M => (p.2,p.1)) (by fun_prop)
    (fun _ hp => ⟨mem_univ _, hp.1.1.le, hp.1.2.le.trans ht⟩)).sub
    (hc.comp (f := fun p : SpaceTime M => (x,p.1)) (by fun_prop)
    (fun _ hp => ⟨mem_univ _, hp.1.1.le, hp.1.2.le.trans ht⟩)))

theorem duhamel_integrable {f : Fn M K} {α C T t : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (hf : localNorm (M := M) univ (Icc 0 T) 0 α f < ⊤)
    (hm : ∀ h : ℝ, 0 < h → moment (M := M) α C h 2 (kernel (M := M) A i j h))
    (x : X M) (ht : t ∈ Icc 0 T) :
    let G := integrand (M := M) A f i j x t
    (∀ s ∈ Ico 0 t, Integrable (G s)) ∧
    IntegrableOn (fun s => ∫ y, G s y) (Ioc 0 t) := by
  intro G
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :=
    spatialIntegral ha hf (show s ∈ Icc 0 T from ⟨hs.1,hs.2.le.trans ht.2⟩)
      x (hm _ (sub_pos.mpr hs.2))
  refine ⟨fun s hs => (hbound s hs).1, ?_⟩
  let H := (localNorm (M := M) univ (Icc 0 T) 0 α f).toReal
  have hi : IntervalIntegrable (fun h : ℝ => h ^ ((α-2)/2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hj : IntervalIntegrable (fun s : ℝ => (t-s) ^ ((α-2)/2)) volume 0 t := by
    simpa using (hi.comp_sub_left t).symm
  have hk := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    ((hj.const_mul C).const_mul H))
  apply Integrable.mono' hk
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hm' : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Ioo 0 t)).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (integrand_continuousOn ha hf A i j x ht.2).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    exact hm'.integral_prod_right'
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hbound s ⟨hs.1.le,hs.2⟩).2


def scales (d : ℕ) (g : ℝ → X M → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ h z, g (r^2*h) (r • z) = (r^(M.dim+d))⁻¹ * g h z

theorem gaussian_scales (A : Mat M) : scales (M := M) 0 (gaussian (M := M) A) := by
  intro r hr h z
  let B : Matrix (Ix M) (Ix M) ℝ := Matrix.of A
  have hq : quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) (r • z) = r^2 * quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z := by
    unfold quad
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : -quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) (r • z) / (4*(r^2*h)) =
      -quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z / (4*h) := by
    rw [hq, ← mul_neg, show 4*(r^2*h) = r^2*(4*h) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  have hd : (4 * Real.pi * (r^2*h)) ^ M.dim * B.det =
      (r^M.dim)^2 * ((4 * Real.pi * h)^M.dim * B.det) := by
    rw [show 4 * Real.pi * (r^2*h) = r^2 * (4 * Real.pi * h) by ring,
      mul_pow, ← pow_mul, mul_comm 2 M.dim, pow_mul, mul_assoc]
  unfold gaussian
  dsimp only
  unfold B at he hd
  rw [he, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Nat.add_zero]
  ring

theorem scales.space {g : ℝ → X M → ℝ} {d : ℕ} (hg : scales (M := M) d g)
    (k : Ix M) : scales (M := M) (d+1)
      (fun h z => fderiv ℝ (g h) z (Pi.single k 1)) := by
  intro r hr h z
  have he : (fun y => g (r^2*h) (r • y)) = (r^(M.dim+d))⁻¹ • g h :=
    funext (hg r hr h)
  have he' := congrArg (fun f : X M → ℝ => fderiv ℝ f z (Pi.single k 1)) he
  rw [fderiv_comp_smul, fderiv_const_smul_field] at he'
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul] at he'
  dsimp only
  rw [← Nat.add_assoc, pow_succ r (M.dim+d), mul_inv]
  apply mul_left_cancel₀ hr.ne'
  rw [he']
  field_simp

theorem kernel_scales (A : Mat M) (i j : Ix M) :
    scales (M := M) 2 (kernel (M := M) A i j) :=
  ((gaussian_scales A).space j).space i

theorem scales.time {g : ℝ → X M → ℝ} {d : ℕ} (hg : scales (M := M) d g) :
    scales (M := M) (d+2) (fun h z => deriv (fun t => g t z) h) := by
  intro r hr h z
  have he : (fun t => g (r^2*t) (r • z)) = (r^(M.dim+d))⁻¹ • (fun t => g t z) :=
    funext fun t => hg r hr t z
  have he' := congrArg (fun f : ℝ → ℝ => fderiv ℝ f h 1) he
  rw [show (fun t => g (r^2*t) (r • z)) = (fun t => (fun u => g u (r • z)) (r^2 • t)) from rfl,
    fderiv_comp_smul (f := fun u => g u (r • z)) (r^2), fderiv_const_smul_field] at he'
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul] at he'
  dsimp only
  rw [← Nat.add_assoc, pow_add r (M.dim+d) 2, mul_inv]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  unfold deriv
  rw [he']
  field_simp

theorem scales.moment_at {g : ℝ → X M → ℝ} {d : ℕ} {α C : ℝ}
    (hg : scales (M := M) d g) (hm : moment (M := M) α C 1 d (g 1))
    (h : ℝ) (hh : 0 < h) : moment (M := M) α C h d (g h) := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hr2 : r^2 = h := Real.sq_sqrt hh.le
  have he (z : X M) : g h (r • z) = (r^(M.dim+d))⁻¹ * g 1 z := by
    simpa only [hr2, mul_one] using hg r hr 1 z
  have hw (z : X M) : |g h (r • z)| * ‖r • z‖ ^ α =
      ((r^(M.dim+d))⁻¹ * r^α) * (|g 1 z| * ‖z‖ ^ α) := by
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < (r^(M.dim+d))⁻¹), norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg _)]
    ring
  have hc (F : X M → ℝ) : (∫ z, F (r • z)) = (r^M.dim)⁻¹ * (∫ z, F z) := by
    simpa [X, Module.finrank_pi] using
      (Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le))
  obtain ⟨hi,hzero,hiw,hb⟩ := hm
  refine ⟨(integrable_comp_smul_iff volume _ hr.ne').mp ?_, ?_,
    (integrable_comp_smul_iff volume _ hr.ne').mp ?_, ?_⟩
  · simp_rw [he]
    exact hi.const_mul _
  · have hz := hc (g h)
    simp_rw [he] at hz
    rw [integral_const_mul, hzero, mul_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
  · simp_rw [hw]
    exact hiw.const_mul _
  · have hi' := hc (fun z => |g h z| * ‖z‖ ^ α)
    simp only [hw,integral_const_mul] at hi'
    rw [Real.one_rpow, mul_one] at hb
    have he' : h ^ ((α-(d : ℝ))/2) = r^α / r^d := by
      rw [← hr2, ← Real.rpow_natCast_mul hr.le, show (↑(2 : ℕ) : ℝ) *
        ((α-(d : ℝ))/2) = α-d by push_cast; ring, Real.rpow_sub hr, Real.rpow_natCast]
    rw [he']
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (r^M.dim)⁻¹)
    rw [← hi']
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (r^(M.dim+d))⁻¹ * r^α)).trans_eq ?_
    rw [pow_add]
    field_simp


theorem integral_partial_zero (g : X M → ℝ) (w : X M)
    (hd : Differentiable ℝ g) (hi : Integrable g)
    (hi' : Integrable (fun z => fderiv ℝ g z w)) : (∫ z, fderiv ℝ g z w) = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := g) (v := w)
    (by simp) (by simpa using hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)

def direction (g : ℝ → X M → ℝ) (w : SpaceTime M) (t : ℝ) (z : X M) :=
  fderiv ℝ (Function.uncurry g) (t,z) w

theorem direction_deriv {g : ℝ → X M → ℝ} (p w : SpaceTime M)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) p) :
    HasFDerivAt (Function.uncurry (direction (M := M) g w))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry g)) p).flip w) p := by
  have hd := (hg.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).differentiableAt
    (by simp)
  simpa using! hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)

theorem mixed_commute {g : ℝ → X M → ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (w : X M) {t : ℝ} (ht : 0 < t) (z : X M) :
    deriv (fun r => fderiv ℝ (g r) z w) t =
      fderiv ℝ (direction (M := M) g (1,0) t) z w := by
  let p : SpaceTime M := (t,z)
  have he : (fun r => fderiv ℝ (g r) z w) =ᶠ[𝓝 t]
      fun r => direction (M := M) g (0,w) r z := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact (spaceAxis (M := M) (r,z) ((hg _ hr).differentiableAt (by simp)) w).symm
  have hs := direction_deriv p (0,w) (hg p ht)
  have hu := direction_deriv p (1,0) (hg p ht)
  rw [he.deriv_eq, ← timeAxis p hs.differentiableAt, ← spaceAxis p hu.differentiableAt,
    hs.fderiv, hu.fderiv]
  exact (hg p ht).isSymmSndFDerivAt (by simp) _ _

def gradKernel (A : Mat M) (j : Ix M) (h : ℝ) (z : X M) :=
  fderiv ℝ (gaussian (M := M) A h) z (Pi.single j 1)

def weightedBound (α C : ℝ) (g : X M → ℝ) : Prop :=
  Integrable g ∧ Integrable (fun z => |g z| * ‖z‖ ^ α) ∧
    (∫ z, |g z| * ‖z‖ ^ α) ≤ C

theorem unitMoment {g : X M → ℝ} {α C : ℝ} {d : ℕ}
    (hb : weightedBound (M := M) α C g) (hz : (∫ z, g z) = 0) :
    moment (M := M) α C 1 d g :=
  ⟨hb.1,hz,hb.2.1, by simpa using hb.2.2⟩

theorem momentFamily_of_unit {α C : ℝ} (A : Mat M) (i j : Ix M)
    (hi : Integrable (gradKernel (M := M) A j 1))
    (hit : Integrable (direction (M := M) (gradKernel (M := M) A j) (1,0) 1))
    (hb : weightedBound (M := M) α C (kernel (M := M) A i j 1))
    (hx : ∀ k : Ix M, weightedBound (M := M) α C
      (fun z => fderiv ℝ (kernel (M := M) A i j 1) z (Pi.single k 1)))
    (ht : weightedBound (M := M) α C (fun z => deriv (fun r => kernel (M := M) A i j r z) 1)) :
    momentFamily (M := M) α C (kernel (M := M) A i j) := by
  let G := gradKernel (M := M) A j
  have hs : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry G) p :=
    partialSmooth (M := M) (gaussianSmooth A) j
  have hd : Differentiable ℝ (G 1) := fun z =>
    ((hs (1,z) zero_lt_one).differentiableAt (by simp)).comp z
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hd2 : Differentiable ℝ (kernel (M := M) A i j 1) := fun z =>
    ((kernelSmooth A i j (1,z) zero_lt_one).differentiableAt (by simp)).comp z
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hdt : Differentiable ℝ (direction (M := M) G (1,0) 1) := fun z =>
    (direction_deriv (1,z) (1,0) (hs _ zero_lt_one)).differentiableAt.comp z
      ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)
  have hz : (∫ z, kernel (M := M) A i j 1 z) = 0 :=
    integral_partial_zero (G 1) (Pi.single i 1) hd hi hb.1
  have he : (fun z => deriv (fun r => kernel (M := M) A i j r z) 1) =
      (fun z => fderiv ℝ (direction (M := M) G (1,0) 1) z (Pi.single i 1)) :=
    funext (mixed_commute hs (Pi.single i 1) zero_lt_one)
  have hzt : (∫ z, deriv (fun r => kernel (M := M) A i j r z) 1) = 0 := by
    rw [he]
    rw [he] at ht
    exact integral_partial_zero _ _ hdt hit ht.1
  intro h hh
  have hsc := kernel_scales A i j
  refine ⟨?_,fun k => ?_,?_⟩
  · simpa only [Nat.cast_ofNat] using hsc.moment_at (unitMoment hb hz) h hh
  · have hzk := integral_partial_zero (kernel (M := M) A i j 1) (Pi.single k 1) hd2 hb.1 (hx k).1
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using (hsc.space k).moment_at (unitMoment (hx k) hzk) h hh
  · simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hsc.time.moment_at (unitMoment ht hzt) h hh


theorem quad_dot (A : Matrix (Ix M) (Ix M) ℝ) (x : X M) :
    quad (M := M) A x = star x ⬝ᵥ A.mulVec x := by
  simp only [quad, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixPositive {A : Mat M} (ha : Positive (M := M) A) :
    (Matrix.of A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext fun i j => by simpa using ha.1 j i
  intro x hx
  rw [← quad_dot (M := M)]
  exact ha.2 x hx

theorem elliptic_entry {A : Mat M} {l L : ℝ} (ha : elliptic (M := M) l L A)
    (hl : 0 < l) (i j : Ix M) : ‖A i j‖ ≤ L := by
  let e := fun i : Ix M => (Pi.single i (1 : ℝ) : X M)
  have aux (a : ℝ) :
      quad (M := M) A (e i + a • e j) =
      A i i + a * A i j + a * A j i + a^2 * A j j := by
    simp only [quad, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, zero_mul, mul_zero]
    simp [Finset.sum_add_distrib]
    ring
  have diag (k : Ix M) : 0 ≤ A k k ∧ A k k ≤ L := by
    have H := ha.2 (e k)
    simp [quad, e, Pi.single_apply] at H
    exact ⟨hl.le.trans H.1,H.2⟩
  have nn (a : ℝ) : 0 ≤ quad (M := M) A (e i + a • e j) :=
    le_trans (mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (ha.2 _).1
  have hp := nn 1
  have hn := nn (-1)
  rw [aux,ha.1.1 j i] at hp hn
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(diag i).2,(diag j).2]

theorem compact_elliptic {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L) :
    IsCompact {A : Mat M | elliptic (M := M) l L A} := by
  let S := {A : Mat M | (∀ i j, A i j = A j i) ∧ ∀ ξ : X M,
    l * (∑ i, ξ i ^ 2) ≤ quad (M := M) A ξ ∧ quad (M := M) A ξ ≤ L * (∑ i, ξ i ^ 2)}
  have he : {A : Mat M | elliptic (M := M) l L A} = S := by
    ext A
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro x hx
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (mul_pos hl (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩)) (h.2 x).1
  apply (isCompact_closedBall (0 : Mat M) L).of_isClosed_subset
  · rw [he]
    unfold S
    rw [ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [ofPred_forall, ofPred_and]
      exact isClosed_iInter fun x => (isClosed_le continuous_const (by unfold quad; fun_prop)).inter
        (isClosed_le (by unfold quad; fun_prop) continuous_const)
  · intro A ha
    rw [Metric.mem_closedBall, dist_zero_right]
    have hL := hl.le.trans hlL
    exact (pi_norm_le_iff_of_nonneg hL).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hL).mpr fun j => elliptic_entry ha hl i j

abbrev Param (M : Manifold) := Mat M × ℝ × ℝ × X M

def pack (A : Mat M) (r : ℝ) (y : X M) : Param M :=
  let B := Matrix.of A
  ((B⁻¹ : Matrix (Ix M) (Ix M) ℝ), B.det, r, y)

def params (M : Manifold) (l L : ℝ) : Set (Param M) :=
  (fun p : Mat M × ℝ × X M => pack (M := M) p.1 p.2.1 p.2.2) ''
    ({A : Mat M | elliptic (M := M) l L A} ×ˢ
      ((Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : X M) 1) ∩
        {q : ℝ × X M | q.1 + ‖q.2‖ = 1}))

theorem compact_params {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L) :
    IsCompact (params M l L) := by
  have hk := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : X M) 1)).inter_right
      (isClosed_eq (f := fun q : ℝ × X M => q.1 + ‖q.2‖) (by fun_prop) continuous_const
      (g := fun _ => 1))
  apply ((compact_elliptic (M := M) hl hlL).prod hk).image_of_continuousOn
  intro p hp
  have hpos := (matrixPositive (M := M) hp.1.1).det_pos
  have hi := continuousAt_matrix_inv (Matrix.of p.1) (by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; exact Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ hpos.ne')
  have hm : Continuous (fun q : Mat M × ℝ × X M => Matrix.of q.1) := continuous_fst
  apply ContinuousAt.continuousWithinAt
  exact ((hi.comp (x := p) (f := fun q : Mat M × ℝ × X M => Matrix.of q.1) hm.continuousAt).prodMk_nhds
    (hm.matrix_det.continuousAt.prodMk_nhds continuousAt_snd))

def damp (n : ℕ) (q r : ℝ) := (r^2)⁻¹ ^ n * Real.exp (-q / r^2)

theorem damp_smooth (n : ℕ) (hn : 0 < n) (q r : ℝ) (h : 0 < q ∨ r ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (damp n)) (q,r) := by
  by_cases hr : r = 0
  · have hq := h.resolve_right (not_not.mpr hr)
    let φ := fun x : ℝ => (x⁻¹)^n * expNegInvGlue x
    have hφ : ContDiff ℝ ∞ φ := by
      simpa [φ] using (expNegInvGlue.contDiff_polynomial_eval_inv_mul
        (n := ⊤) (Polynomial.X ^ n))
    have he : Function.uncurry (damp n) =ᶠ[𝓝 (q,r)] fun p : ℝ × ℝ =>
        φ (p.2^2 / p.1) / p.1^n := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hq)] with p hp
      change 0 < p.1 at hp
      by_cases h0 : p.2 = 0
      · simp [Function.uncurry,damp,h0,φ,zero_pow hn.ne']
      have hp' : 0 < p.2^2 / p.1 := by positivity
      simp only [Function.uncurry,damp,φ,expNegInvGlue, ite_eq_right hp'.not_ge,
        inv_div, neg_div]
      field_simp
      rw [div_pow,div_pow,one_pow]; ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    exact (hφ.contDiffAt.comp (q,r)
      ((contDiffAt_snd.pow 2).div contDiffAt_fst hq.ne')).div
      (contDiffAt_fst.pow n) (pow_ne_zero n hq.ne')
  · unfold Function.uncurry damp
    fun_prop (disch := simp [hr])

abbrev Args (M : Manifold) := Param M × SpaceTime M

def profile (M : Manifold) (b : Args M) : ℝ :=
  let p := b.1
  let q := quad (M := M) p.1 (p.2.2.2 + p.2.2.1 • b.2.2) / (4*b.2.1)
  damp (M.dim+2) q p.2.2.1 / Real.sqrt ((4 * Real.pi * b.2.1)^M.dim * p.2.1)

theorem profile_smooth {l L : ℝ} (p : Param M) (hp : p ∈ params M l L) :
    ContDiffAt ℝ ∞ (profile M) (p,1,0) := by
  obtain ⟨⟨A,r,y⟩,h, rfl⟩ := hp
  let p := pack (M := M) A r y
  have hA := matrixPositive (M := M) h.1.1
  have hd : 0 < p.2.1 := hA.det_pos
  let Q := fun b : Args M =>
    quad (M := M) b.1.1 (b.1.2.2.2 + b.1.2.2.1 • b.2.2) / (4*b.2.1)
  have hq : ContDiffAt ℝ ∞ Q (p,1,0) := by
    unfold Q quad
    fun_prop (disch := norm_num)
  have hr : 0 < Q (p,1,0) ∨ r ≠ 0 := by
    by_cases he : r = 0
    · left
      have hy : y ≠ 0 := by
        have hs : r + ‖y‖ = 1 := h.2.2
        intro hy
        simp [he,hy] at hs
      have hpos := hA.inv.dotProduct_mulVec_pos hy
      rw [← quad_dot (M := M)] at hpos
      simpa [Q,p,pack] using hpos
    exact Or.inr he
  have hu := (damp_smooth (M.dim+2) (by omega) _ _ hr).comp
    (f := fun b : Args M => (Q b,b.1.2.2.1)) (p,1,0) (hq.prodMk (by fun_prop))
  have hv : ContDiffAt ℝ ∞ (fun b : Args M =>
      (4 * Real.pi * b.2.1)^M.dim * b.1.2.1) (p,1,0) := by fun_prop
  exact hu.div (hv.sqrt (by dsimp; positivity)) (by dsimp; positivity)


def radius (x : X M) := (1 + ‖x‖)⁻¹
def weight (M : Manifold) (x : X M) := (1 + ‖x‖)^(2*(M.dim+2))

def Realized (l L : ℝ) (g : Mat M → ℝ → X M → ℝ) : Prop :=
  ∃ P : Args M → ℝ,
    (∀ p ∈ params M l L, ContDiffAt ℝ ∞ P (p,1,0)) ∧
    ∀ A : Mat M, elliptic (M := M) l L A → ∀ (x : X M) (t : ℝ) (z : X M), 0 < t →
      P (pack (M := M) A (radius (M := M) x) (radius (M := M) x • x),t,z) =
        weight M x * g A t (x+z)

theorem gaussian_realized (M : Manifold) (l L : ℝ) :
    Realized (M := M) l L (gaussian (M := M)) := by
  refine ⟨profile M, profile_smooth, ?_⟩
  intro A _ x t z _
  let r := radius (M := M) x
  have hr : 0 < r := by unfold r radius; positivity
  let B : Matrix (Ix M) (Ix M) ℝ := (Matrix.of A)⁻¹
  have he : quad (M := M) B (r • x + r • z) = r^2 * quad (M := M) B (x+z) := by
    rw [← smul_add]
    unfold quad
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hw : (r^2)⁻¹ ^ (M.dim+2) = weight M x := by
    unfold r radius weight
    rw [inv_pow (1+‖x‖) 2,inv_inv,pow_mul]
  have ht : -(quad (M := M) B (r • x + r • z) / (4*t)) / r^2 =
      -quad (M := M) B (x+z) / (4*t) := by
    rw [he, neg_div', ← mul_neg, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  change ((r^2)⁻¹ ^ (M.dim+2) * Real.exp
    (-(quad (M := M) B (r • x + r • z) / (4*t)) / r^2)) / _ = _
  rw [hw, ht, mul_div_assoc]
  rfl

def diffProfile (P : Args M → ℝ) (w : SpaceTime M) (b : Args M) :=
  fderiv ℝ (fun u => P (b.1,u)) b.2 w

theorem Realized.directional {l L : ℝ} {g : Mat M → ℝ → X M → ℝ}
    (hg : Realized (M := M) l L g) (w : SpaceTime M) :
    Realized (M := M) l L (fun A => direction (M := M) (g A) w) := by
  obtain ⟨P,hP,he⟩ := hg
  refine ⟨fun b => diffProfile (M := M) P w b, ?_, ?_⟩
  · intro p hp
    let F := fun b : Args M => fun u : SpaceTime M => P (b.1,u)
    have hc : ContDiffAt ℝ ∞ (Function.uncurry F) ((p,1,0),(1,0)) :=
      (hP p hp).comp _ (f := fun b : Args M × SpaceTime M => (b.1.1,b.2)) (by fun_prop)
    exact (hc.fderiv contDiffAt_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply
      contDiffAt_const
  · intro A hA x t z ht
    let p := pack (M := M) A (radius (M := M) x) (radius (M := M) x • x)
    have eq : (fun u : SpaceTime M => P (p,u)) =ᶠ[𝓝 (t,z)] weight M x •
        (fun u : SpaceTime M => Function.uncurry (g A) ((0,x) + u)) := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with u hu
      simpa [p,Function.uncurry] using he A hA x u.1 u.2 hu
    change fderiv ℝ (fun u => P (p,u)) (t,z) w = _
    rw [eq.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_add_left]
    simp [direction]


theorem Realized.space {l L : ℝ} {g : Mat M → ℝ → X M → ℝ}
    (hg : Realized (M := M) l L g)
    (hs : ∀ A, ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry (g A)) p)
    (i : Ix M) : Realized (M := M) l L
      (fun A h z => fderiv ℝ (g A h) z (Pi.single i 1)) := by
  obtain ⟨P,hP,he⟩ := hg.directional (0,Pi.single i 1)
  refine ⟨P,hP,fun A hA x t z ht => ?_⟩
  rw [he A hA x t z ht]
  exact congrArg (weight M x * ·) (spaceAxis (M := M) (t,x+z)
    ((hs A _ ht).differentiableAt (by simp)) (Pi.single i 1))

theorem Realized.pointwise {l L : ℝ} {g : Mat M → ℝ → X M → ℝ}
    (hg : Realized (M := M) l L g) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat M, elliptic (M := M) l L A →
      ∀ x : X M, weight M x * |g A 1 x| ≤ C := by
  obtain ⟨P,hP,he⟩ := hg
  obtain ⟨C,hC⟩ := (compact_params (M := M) hl hlL).exists_bound_of_continuousOn
    (f := fun p => P (p,1,0)) (fun p hp => ((hP p hp).continuousAt.comp
      (f := fun q : Param M => (q,((1,0) : SpaceTime M))) (x := p)
      (by fun_prop)).continuousWithinAt)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun A hA x => ?_⟩
  let r := radius (M := M) x
  have hr : 0 < r := by unfold r radius; positivity
  have hs : r + ‖r • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_one r, mul_assoc, one_mul,
      ← mul_add]
    exact inv_mul_cancel₀ (by positivity)
  have hm : pack (M := M) A r (r • x) ∈ params M l L := by
    refine ⟨(A,r,r • x), ⟨hA,⟨⟨hr.le,?_⟩,?_⟩,hs⟩, rfl⟩
    · change r ≤ 1
      linarith [norm_nonneg (r • x)]
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖r • x‖ ≤ 1
      linarith
  have hb := hC _ hm
  unfold r at hb
  rw [he A hA x 1 0 zero_lt_one, add_zero, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by unfold weight; positivity : 0 ≤ weight M x)] at hb
  exact hb.trans (le_max_left _ _)

theorem Realized.bound {l L α : ℝ} {g : Mat M → ℝ → X M → ℝ}
    (hg : Realized (M := M) l L g) (hl : 0 < l) (hlL : l ≤ L)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, ∀ A : Mat M, elliptic (M := M) l L A →
      weightedBound (M := M) α C (g A 1) := by
  obtain ⟨B,hB,hb⟩ := hg.pointwise hl hlL
  let d := (M.dim : ℝ)+1
  let b := fun x : X M => B * (1+‖x‖)^(-d)
  have hi : Integrable b := (integrable_one_add_norm (E := X M) (r := d)
    (by simp [X,d])).const_mul B
  refine ⟨∫ x, b x, fun A hA => ?_⟩
  have hc : Continuous (g A 1) := by
    obtain ⟨P,hP,he⟩ := hg
    rw [continuous_iff_continuousAt]
    intro x
    let r := radius (M := M) x
    have hr : 0 < r := by unfold r radius; positivity
    have hs : r + ‖r • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_one r, mul_assoc, one_mul,
        ← mul_add]
      exact inv_mul_cancel₀ (by positivity)
    let p := pack (M := M) A r (r • x)
    have hm : p ∈ params M l L := by
      refine ⟨(A,r,r • x), ⟨hA,⟨⟨hr.le,?_⟩,?_⟩,hs⟩, rfl⟩
      · change r ≤ 1
        linarith [norm_nonneg (r • x)]
      · rw [Metric.mem_closedBall, dist_zero_right]
        change ‖r • x‖ ≤ 1
        linarith
    have hpc : ContinuousAt P (p,1,x-x) := by simpa using (hP p hm).continuousAt
    have eq : g A 1 = fun y => P (p,1,y-x) / weight M x := by
      ext y
      unfold p r
      rw [he A hA x 1 (y-x) zero_lt_one, add_sub_cancel,
        mul_div_cancel_left₀ _ (by unfold weight; positivity)]
    rw [eq]
    exact (hpc.comp (f := fun y => (p,(1:ℝ),y-x)) (x := x) (by fun_prop)).div_const _
  have aux (x : X M) (y : ℝ) (hy : y ≤ 1+‖x‖) : |g A 1 x| * y ≤ b x := by
    have hp : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hw : (1+‖x‖) * (1+‖x‖)^d ≤ weight M x := by
      unfold weight
      rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_add_one (by positivity : 1+‖x‖ ≠ 0)]
      apply Real.rpow_le_rpow_of_exponent_le hp
      unfold d
      push_cast
      linarith
    unfold b
    rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖), ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < (1+‖x‖)^d)).mpr
    rw [mul_assoc,mul_comm |g A 1 x|]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hy (by positivity)).trans hw) (abs_nonneg _)).trans (hb A hA x)
  have hw (x : X M) : |g A 1 x| * ‖x‖^α ≤ b x := by
    apply aux
    exact (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) ha.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) ha1.le).trans_eq
      (Real.rpow_one _))
  have hcw := hc.abs.mul ((Real.continuous_rpow_const ha.le).comp continuous_norm)
  have hiw : Integrable (fun x => |g A 1 x| * ‖x‖^α) := by
    apply hi.mono' hcw.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖|g A 1 x| * ‖x‖^α‖ ≤ b x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |g A 1 x| * ‖x‖^α)]
    exact hw x
  refine ⟨hi.mono' hc.aestronglyMeasurable ?_,hiw,integral_mono hiw hi hw⟩
  exact Eventually.of_forall fun x => by
    simpa using aux x 1 (le_add_of_nonneg_right (norm_nonneg _))

theorem weightedBound.mono {g : X M → ℝ} {α C D : ℝ}
    (hg : weightedBound (M := M) α C g) (h : C ≤ D) :
    weightedBound (M := M) α D g := ⟨hg.1,hg.2.1,hg.2.2.trans h⟩

theorem uniformBounds {ι : Type} [Finite ι] {l L α : ℝ}
    (hl : 0 < l) (hlL : l ≤ L) (ha : 0 < α) (ha1 : α < 1)
    {g : ι → Mat M → ℝ → X M → ℝ}
    (hg : ∀ i, Realized (M := M) l L (g i)) :
    ∃ C : ℝ, ∀ i, ∀ A : Mat M, elliptic (M := M) l L A →
      weightedBound (M := M) α C (g i A 1) := by
  choose B hB using fun i => (hg i).bound hl hlL ha ha1
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  exact ⟨C, fun i A hA => (hB i A hA).mono (hC (mem_range_self i))⟩

theorem flat_moments : moments := by
  intro N α l L ha ha1 hl hlL
  have hg (j : Ix N) : Realized (M := N) l L (fun A => gradKernel (M := N) A j) :=
    (gaussian_realized N l L).space (gaussianSmooth (M := N)) j
  have hk (i j : Ix N) : Realized (M := N) l L (fun A => kernel (M := N) A i j) :=
    (hg j).space (fun A => partialSmooth (M := N) (gaussianSmooth A) j) i
  obtain ⟨B,hB⟩ := uniformBounds hl hlL ha ha1 (fun p : Ix N × Ix N => hk p.1 p.2)
  obtain ⟨D,hD⟩ := uniformBounds hl hlL ha ha1 (fun p : Ix N × Ix N × Ix N =>
    (hk p.1 p.2.1).space (fun A => kernelSmooth A p.1 p.2.1) p.2.2)
  obtain ⟨E,hE⟩ := uniformBounds hl hlL ha ha1 (fun p : Ix N × Ix N =>
    (hk p.1 p.2).directional (1,0))
  let C := max 1 (max B (max D E))
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro A hA i j
  obtain ⟨_,h1⟩ := (hg j).bound hl hlL ha ha1
  obtain ⟨_,h2⟩ := ((hg j).directional (1,0)).bound hl hlL ha ha1
  have h3 : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : max D E ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  apply momentFamily_of_unit (M := N) A i j (h1 A hA).1 (h2 A hA).1
    ((hB (i,j) A hA).mono h3)
    (fun k => (hD (i,j,k) A hA).mono ((le_max_left _ _).trans h4))
  have he : (fun z => deriv (fun r => kernel (M := N) A i j r z) 1) =
      direction (M := N) (kernel (M := N) A i j) (1,0) 1 :=
    funext fun z => (timeAxis (M := N) (1,z)
      ((kernelSmooth A i j _ zero_lt_one).differentiableAt (by simp))).symm
  rw [he]
  exact (hE (i,j) A hA).mono ((le_max_right _ _).trans h4)
open scoped MatrixOrder

theorem gaussian_mass {A : Mat M} (ha : Positive (M := M) A)
    {h : ℝ} (hh : 0 < h) : (∫ z, gaussian (M := M) A h z) = 1 := by
  let B : Matrix (Ix M) (Ix M) ℝ := Matrix.of A
  have hp : B.PosDef := matrixPositive ha
  let R := CFC.sqrt B⁻¹
  have hr : R * R = B⁻¹ := CFC.sqrt_mul_sqrt_self _ hp.inv.posSemidef.nonneg
  have hps : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ht : R.transpose = R := by simpa using hps.isHermitian.eq
  have hd : R.det ^ 2 = B.det⁻¹ := by
    rw [sq, ← Matrix.det_mul, hr, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hdet : R.det ≠ 0 := fun he => by
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hd
    exact (inv_pos.mpr hp.det_pos).ne hd
  have hscale : |R.det⁻¹| = Real.sqrt B.det := by
    rw [← Real.sqrt_sq_eq_abs, inv_pow, hd, inv_inv]
  have hq (z : X M) : quad (M := M) (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z =
      ∑ i, (R.mulVec z i)^2 := by
    rw [quad_dot (M := M), ← hr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ht]
    simp [dotProduct, sq]
  let F := fun y : X M => ∏ i, Real.exp (-(1/(4*h)) * y i ^ 2)
  have he : (fun z : X M => Real.exp (-quad (M := M)
      (B⁻¹ : Matrix (Ix M) (Ix M) ℝ) z / (4*h))) =
      (fun z => F (Matrix.toLin' R z)) := by
    ext z
    rw [hq]
    simp only [F, Matrix.toLin'_apply, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  have hf : Continuous F := by unfold F; fun_prop
  have hi : (∫ y, F y) = Real.sqrt ((4 * Real.pi * h)^M.dim) := by
    unfold F
    rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-(1/(4*h))*x^2)),
      integral_gaussian, show Real.pi / (1/(4*h)) = 4 * Real.pi * h by rw [one_div, div_inv_eq_mul]; ring,
      Fintype.card_fin]
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow,Real.mul_self_sqrt (by positivity)]
  unfold gaussian
  dsimp only
  rw [integral_div, he, ← integral_map (Matrix.toLin' R).continuous_of_finiteDimensional.aemeasurable
    hf.aestronglyMeasurable, Real.map_matrix_volume_pi_eq_smul_volume_pi hdet,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hscale, hi,
    smul_eq_mul, Real.sqrt_mul (by positivity : 0 ≤ (4 * Real.pi * h)^M.dim)]
  change Real.sqrt B.det * _ / (_ * Real.sqrt B.det) = 1
  have hd' := hp.det_pos
  rw [mul_comm, div_self (by positivity)]

theorem gaussian_rescale {A : Mat M} (F : X M → K) {h : ℝ} (hh : 0 < h)
    (x : X M) :
    (∫ y, gaussian (M := M) A h (x-y) • F y) =
    ∫ z, gaussian (M := M) A 1 z • F (x - Real.sqrt h • z) := by
  let G := fun y => gaussian (M := M) A h (x-y) • F y
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have he (z : X M) : gaussian (M := M) A h (r • z) =
      (r^M.dim)⁻¹ * gaussian (M := M) A 1 z := by
    simpa only [show r^2 = h from Real.sq_sqrt hh.le, mul_one, Nat.add_zero] using
      gaussian_scales A r hr 1 z
  have hi := Measure.integral_comp_smul_of_nonneg volume (fun z => G (x-z)) r (hR := hr.le)
  rw [integral_sub_left_eq_self] at hi
  simp only [G, sub_sub_cancel, he, mul_smul, integral_smul, X, Module.finrank_pi,
    Fintype.card_fin] at hi
  have heq := congrArg (fun v : K => (r^M.dim) • v) hi.symm
  simpa only [smul_inv_smul₀ (by positivity : r^M.dim ≠ 0)] using heq

theorem gaussian_limit {A : Mat M} (ha : Positive (M := M) A)
    {F : Fn M K} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn F (univ ×ˢ Icc 0 t))
    (hb : ∃ B : ℝ, ∀ x : X M, ∀ s ∈ Icc 0 t, ‖F (x,s)‖ ≤ B) (x : X M) :
    Tendsto (fun s => ∫ y, gaussian (M := M) A (t-s) (x-y) • F (y,s))
      (𝓝[<] t) (𝓝 (F (x,t))) := by
  obtain ⟨B,hB⟩ := hb
  let G := gaussian (M := M) A 1
  have hi : Integrable G := by
    by_contra hn
    have hz := integral_undef hn
    rw [show (∫ z, G z) = 1 from gaussian_mass ha zero_lt_one] at hz
    exact one_ne_zero hz
  have he : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  let Y := fun s : ℝ => fun z : X M => (x - Real.sqrt (t-s) • z,s)
  suffices h : Tendsto (fun s => ∫ z, G z • F (Y s z)) (𝓝[<] t)
      (𝓝 (∫ z, G z • F (x,t))) by
    rw [integral_smul_const,show (∫ z, G z) = 1 from gaussian_mass ha zero_lt_one,
      one_smul] at h
    exact h.congr' (he.mono fun s hs =>
      (gaussian_rescale (M := M) (A := A) (fun y => F (y,s)) (sub_pos.mpr hs.2) x).symm)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖ * B)
    ?_ ?_ (hi.norm.mul_const B) ?_
  · filter_upwards [he] with s hs
    have hY : Continuous (Y s) := by unfold Y; fun_prop
    have hF : Continuous (fun z => F (Y s z)) :=
      hc.comp_continuous hY fun z => ⟨mem_univ _,hs.1.le,hs.2.le⟩
    exact hi.aestronglyMeasurable.smul hF.aestronglyMeasurable
  · filter_upwards [he] with s hs
    exact Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _ _ ⟨hs.1.le,hs.2.le⟩) (norm_nonneg _)
  · apply Eventually.of_forall
    intro z
    have hY : Continuous (fun s => Y s z) := by unfold Y; fun_prop
    have hy : Tendsto (fun s => Y s z) (𝓝[<] t) (𝓝 (x,t)) := by
      simpa [Y] using (hY.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
    have hy' : Tendsto (fun s => Y s z) (𝓝[<] t) (𝓝[univ ×ˢ Icc 0 t] (x,t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy,he.mono fun _ hs => ⟨mem_univ _,hs.1.le,hs.2.le⟩⟩
    exact tendsto_const_nhds.smul ((hc (x,t) ⟨mem_univ _,ht.le,le_rfl⟩).tendsto.comp hy')

def secondEntry (v : Fn M K) (i j : Ix M) (p : X M × ℝ) :=
  d2 (M := M) (fun z => v (z,p.2)) p.1 i j

theorem regular_space {v : Fn M K} {I : Set ℝ}
    (hv : Regular (M := M) univ I 2 v) {s : ℝ} (hs : s ∈ I) :
    ContDiff ℝ 2 (fun x => v (x,s)) := by
  let e := continuousMultilinearCurryFin0 ℝ ℝ K
  have h := (hv 0 (by decide)).2.1 s hs
  rw [contDiffOn_univ] at h
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at h
  simpa [e,Function.comp_def] using e.contDiff.comp h

theorem mixed_space {v : Fn M K} {I : Set ℝ}
    (hv : Regular (M := M) univ I 2 v) {r : ℕ} (hr : r ≤ 2)
    (p : X M × ℝ) (hp : p.2 ∈ I) (w : Fin r → X M) :
    (mixed (M := M) univ I r 0 v p w) 0 =
      iteratedFDeriv ℝ r (fun x => v (x,p.2)) p.1 w := by
  let e := (continuousMultilinearCurryFin0 ℝ ℝ K).symm.toContinuousLinearMap
  unfold mixed
  rw [iteratedFDerivWithin_univ]
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
  change iteratedFDeriv ℝ r (e ∘ fun x => v (x,p.2)) p.1 w 0 = _
  rw [e.iteratedFDeriv_comp_left (regular_space hv hp).contDiffAt (by exact_mod_cast hr)]
  rfl

theorem mixed_d2 {v : Fn M K} {I : Set ℝ}
    (hv : Regular (M := M) univ I 2 v) (i j : Ix M)
    (p : X M × ℝ) (hp : p.2 ∈ I) :
    (mixed (M := M) univ I 2 0 v p ![Pi.single i 1,Pi.single j 1]) 0 =
      secondEntry (M := M) v i j p := by
  rw [mixed_space hv le_rfl p hp, iteratedFDeriv_two_apply]
  have hd := ((regular_space hv hp).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable
    (by simp)
  unfold secondEntry d2
  rw [fderiv_clm_apply (hd p.1) (differentiableAt_const (Pi.single j 1))]
  simp

theorem second_continuous {v : Fn M K} {I : Set ℝ}
    (hv : Regular (M := M) univ I 2 v) (i j : Ix M) :
    ContinuousOn (secondEntry (M := M) v i j) (univ ×ˢ I) := by
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => X M)
    (ℝ [×0]→L[ℝ] K) ![Pi.single i 1,Pi.single j 1]
  let a := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ) K 0
  have hc := (hv 0 (by decide)).2.2 2 (by decide)
  exact (a.continuous.comp_continuousOn (e.continuous.comp_continuousOn hc)).congr
    (fun p hp => (mixed_d2 hv i j p hp.2).symm)

theorem regular_continuous {v : Fn M K} {I : Set ℝ}
    (hv : Regular (M := M) univ I 2 v) : ContinuousOn v (univ ×ˢ I) := by
  let e := continuousMultilinearCurryFin0 ℝ (X M) (ℝ [×0]→L[ℝ] K)
  let a := continuousMultilinearCurryFin0 ℝ ℝ K
  have hc := (hv 0 (by decide)).2.2 0 (by decide)
  refine (a.continuous.comp_continuousOn (e.continuous.comp_continuousOn hc)).congr ?_
  intro p _
  simp [mixed,iteratedFDerivWithin_zero_eq_comp,e,a]

theorem shiftDerivative {g : X M → ℝ} {u : X M → K}
    (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (x w : X M) :
    (∫ y, fderiv ℝ g (x-y) w • u y) = ∫ y, g (x-y) • fderiv ℝ u y w := by
  let G := fun y => g (x-y)
  have hc : ContDiff ℝ 1 G := hg.comp (contDiff_const.sub contDiff_id)
  have he (y : X M) : fderiv ℝ G y w = -fderiv ℝ g (x-y) w := by
    have hd := ((hg.differentiable one_ne_zero) (x-y)).hasFDerivAt.comp y
      (f := fun z => x-z) ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    rw [show fderiv ℝ G y = _ from hd.fderiv]
    simp
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := G) (g := u) (v := w)
    (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      hu.continuous |>.integrable_of_hasCompactSupport hs.smul_left)
    ((hc.continuous.smul ((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ w).smul_left)
    ((hc.continuous.smul hu.continuous).integrable_of_hasCompactSupport hs.smul_left)
    (fun y _ => hc.differentiable one_ne_zero y) (fun y _ => hu.differentiable one_ne_zero y)
  simp only [he, neg_smul,integral_neg,neg_neg] at h
  exact h.symm

theorem partialC1 {g : X M → K} (hg : ContDiff ℝ 2 g) (w : X M) :
    ContDiff ℝ 1 (fun y => fderiv ℝ g y w) :=
  (hg.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const

theorem shiftHessian {g : X M → ℝ} {u : X M → K}
    (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (x : X M) (i j : Ix M) :
    (∫ y, d2 (M := M) g (x-y) i j • u y) = ∫ y, g (x-y) • d2 (M := M) u y j i := by
  exact (shiftDerivative (M := M) (partialC1 hg (Pi.single j 1))
    (hu.of_le (by norm_num)) hs x (Pi.single i 1)).trans
      (shiftDerivative (M := M) (hg.of_le (by norm_num)) (partialC1 hu (Pi.single i 1))
      (hs.fderiv_apply ℝ _) x (Pi.single j 1))

theorem d2_symm {u : X M → K} (hu : ContDiff ℝ 2 u) (x : X M) (i j : Ix M) :
    d2 (M := M) u x i j = d2 (M := M) u x j i := by
  have hd := (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable
    (by simp) x
  unfold d2
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single j 1)),
      fderiv_clm_apply hd (differentiableAt_const (Pi.single i 1))]
  simpa using hu.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
    (Pi.single i 1) (Pi.single j 1)

theorem second_bound {v f : Fn M K} {α T : ℝ} (hd : data (M := M) α T v f)
    (i j : Ix M) : ∃ B : ℝ, ∀ x, ∀ s ∈ Icc 0 T, ‖secondEntry (M := M) v i j (x,s)‖ ≤ B := by
  obtain ⟨D,hD,hv⟩ := hd.1
  obtain ⟨B,hB⟩ := (hD.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    ((second_continuous hd.2.1 i j).mono (prod_mono (subset_univ _) Subset.rfl))
  refine ⟨max B 0,fun x s hs => ?_⟩
  by_cases hx : x ∈ D
  · exact (hB _ ⟨hx,hs⟩).trans (le_max_left _ _)
  have hts : tsupport (fun z => v (z,s)) ⊆ D :=
    closure_minimal (fun z hz => by_contra fun h => hz (hv z h s hs)) hD.isClosed
  have hts' : tsupport (fun z => secondEntry (M := M) v i j (z,s)) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ (Pi.single i 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (Pi.single j 1)).trans hts)
  rw [show secondEntry (M := M) v i j (x,s) = 0 from
    image_eq_zero_of_notMem_tsupport (f := fun z => secondEntry (M := M) v i j (z,s)) (mt (@hts' x) hx), norm_zero]
  exact le_max_right _ _

theorem smooth_slice {g : ℝ → X M → ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    {h : ℝ} (hh : 0 < h) : ContDiff ℝ 2 (g h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact ((hg (h,z) hh).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp z
    (f := fun y => (h,y)) (by fun_prop)

theorem hessian_limit {A : Mat M} (ha : Positive (M := M) A)
    {v f : Fn M K} {α T t : ℝ} (hd : data (M := M) α T v f)
    (ht : 0 < t) (htT : t ≤ T) (x : X M) (i j : Ix M) :
    Tendsto (fun s => ∫ y, kernel (M := M) A i j (t-s) (x-y) • v (y,s))
      (𝓝[<] t) (𝓝 (secondEntry (M := M) v i j (x,t))) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl htT
  obtain ⟨B,hB⟩ := second_bound hd j i
  have h := gaussian_limit ha ht
    ((second_continuous hd.2.1 j i).mono (prod_mono Subset.rfl hsub))
    ⟨B,fun z s hs => hB z s (hsub hs)⟩ x
  rw [show secondEntry (M := M) v i j (x,t) = secondEntry (M := M) v j i (x,t) from
    d2_symm (regular_space hd.2.1 ⟨ht.le,htT⟩) x i j]
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have hsT := hsub (show s ∈ Icc 0 t from ⟨hs.1.le,hs.2.le⟩)
  obtain ⟨D,hD,hv⟩ := hd.1
  exact (shiftHessian (smooth_slice (gaussianSmooth A) (sub_pos.mpr hs.2))
    (regular_space hd.2.1 hsT) (HasCompactSupport.of_support_subset_isCompact hD
      (fun z hz => by_contra fun h' => hz (hv z h' s hsT))) x i j).symm



theorem linePartial {f : X M → ℝ} (hf : Differentiable ℝ f) (x v : X M) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hd := (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  simpa [Function.comp_def] using ((hf _).hasFDerivAt.comp_hasDerivAt _ hd)

theorem grad_formula {A : Mat M} (ha : Positive (M := M) A) {h : ℝ} (hh : 0 < h)
    (x : X M) (j : Ix M) :
    gradKernel (M := M) A j h x =
      ((Matrix.of A)⁻¹.mulVec x j) * (-gaussian (M := M) A h x / (2*h)) := by
  let B : Matrix (Ix M) (Ix M) ℝ := (Matrix.of A)⁻¹
  let e : X M := Pi.single j 1
  have he : B.transpose = B := by
    simpa [B] using (matrixPositive ha).inv.isHermitian.eq
  have hq (t : ℝ) : quad (M := M) B (x + t • e) =
      quad (M := M) B x + 2 * B.mulVec x j * t + quad (M := M) B e * t^2 := by
    have hc : x ⬝ᵥ B.mulVec e = B.mulVec x j := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, he]
      simp [e]
    simp only [quad_dot (M := M), star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
    simp [e]
    ring
  have hd : HasDerivAt (fun t : ℝ => quad (M := M) B (x + t • e)) (2 * B.mulVec x j) 0 := by
    simp_rw [hq]
    simpa using! ((((hasDerivAt_id' (0:ℝ)).const_mul (2 * B.mulVec x j)).const_add
      (quad (M := M) B x)).add (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (quad (M := M) B e)))
  have hg := (smooth_slice (gaussianSmooth A) hh).differentiable (by simp)
  have hu := ((hd.neg.div_const (4*h)).exp.div_const
    (Real.sqrt ((4 * Real.pi * h)^M.dim * (Matrix.of A).det)))
  have eq := (linePartial (M := M) hg x e).unique hu
  unfold gradKernel
  rw [show Pi.single j (1 : ℝ) = e from rfl, eq]
  simp only [B,gaussian, Pi.neg_apply, zero_smul, add_zero]
  ring

theorem flux {A : Mat M} (ha : Positive (M := M) A) {h : ℝ} (hh : 0 < h)
    (x : X M) (i : Ix M) :
    (∑ j, A i j * gradKernel (M := M) A j h x) =
      x i * (-gaussian (M := M) A h x / (2*h)) := by
  simp_rw [grad_formula ha hh, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  change (Matrix.of A).mulVec ((Matrix.of A)⁻¹.mulVec x) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (matrixPositive ha).det_pos.ne'), Matrix.one_mulVec]

theorem div_flux {A : Mat M} (ha : Positive (M := M) A) {h : ℝ} (hh : 0 < h)
    (x : X M) (i : Ix M) :
    (∑ j, A i j * kernel (M := M) A i j h x) =
      -gaussian (M := M) A h x / (2*h) + x i * (-gradKernel (M := M) A i h x / (2*h)) := by
  let e : X M := Pi.single i 1
  have hg := smooth_slice (gaussianSmooth A) hh
  have hd : HasDerivAt (fun t : ℝ => ∑ j, A i j * gradKernel (M := M) A j h (x+t • e))
      (∑ j, A i j * kernel (M := M) A i j h x) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (linePartial (M := M) ((partialC1 hg (Pi.single j 1)).differentiable one_ne_zero)
      x e).const_mul _
  simp_rw [flux ha hh] at hd
  have he : HasDerivAt (fun t : ℝ => (x + t • e) i) 1 0 := by
    simpa [e] using (hasDerivAt_id' (0 : ℝ)).const_add (x i)
  have he' := he.mul ((linePartial (M := M) (hg.differentiable (by simp)) x e).neg.div_const (2*h))
  simpa [gradKernel,e] using hd.unique he'

theorem euler_kernel {A : Mat M} {h : ℝ} (hh : 0 < h) (x : X M) :
    2*h * deriv (fun t => gaussian (M := M) A t x) h +
    (∑ i, x i * gradKernel (M := M) A i h x) =
      -(M.dim : ℝ) * gaussian (M := M) A h x := by
  let g := gaussian (M := M) A
  let P := fun r : ℝ => (r^2*h,r • x)
  have hp : HasDerivAt P (2*h,x) 1 := by
    simpa [P] using! ((((hasDerivAt_id' (1:ℝ)).pow 2).mul_const h).prodMk
      ((hasDerivAt_id' (1:ℝ)).smul_const x))
  have hg : DifferentiableAt ℝ (Function.uncurry g) (h,x) :=
    (gaussianSmooth A (h,x) hh).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (Function.uncurry g) (P 1) := by simpa [P] using hg
  have hed : HasDerivAt (Function.uncurry g ∘ P) (-(M.dim : ℝ)*g h x) 1 := by
    have hv := (((hasDerivAt_id' (1:ℝ)).pow M.dim).inv (by simp)).mul_const (g h x)
    apply HasDerivAt.congr_of_eventuallyEq (by simpa using! hv :
      HasDerivAt (fun r => (r^M.dim)⁻¹ * g h x) (-(M.dim : ℝ)*g h x) 1)
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    exact gaussian_scales A r hr h x
  have eq := (hg'.hasFDerivAt.comp_hasDerivAt 1 hp).unique hed
  rw [show P 1 = (h,x) by simp [P], show ((2*h,x) : SpaceTime M) =
    (2*h) • (1,0) + ((0 : ℝ),x) by simp, map_add, map_smul,
    timeAxis (M := M) (h,x) hg,spaceAxis (M := M) (h,x) hg] at eq
  have hx : x = ∑ i : Ix M, x i • (Pi.single i 1 : X M) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hx' : fderiv ℝ (g h) x x = ∑ i, x i * gradKernel (M := M) A i h x := by
    conv_lhs => arg 2; rw [hx]
    rw [map_sum]
    simp [gradKernel,g]
  dsimp only at eq
  rw [hx'] at eq
  exact eq

def Heat (A : Mat M) (g : ℝ → X M → ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ x, deriv (fun t => g t x) h =
    ∑ i, ∑ j, A i j * d2 (M := M) (g h) x i j

theorem heatGaussian {A : Mat M} (ha : Positive (M := M) A) :
    Heat (M := M) A (gaussian (M := M) A) := by
  intro h hh x
  change _ = ∑ i, ∑ j, A i j * kernel (M := M) A i j h x
  simp only [div_flux ha hh x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul, ← mul_div_assoc, mul_neg, Finset.sum_neg_distrib,
    ← Finset.sum_div]
  apply mul_left_cancel₀ (by positivity : 2*h ≠ 0)
  have he := euler_kernel (A := A) hh x
  rw [eq_sub_iff_add_eq.mpr he]
  field_simp
  ring

def dx (g : X M → ℝ) (k : Ix M) := fun z => fderiv ℝ g z (Pi.single k 1)

theorem d3_comm {g : X M → ℝ} (hg : ContDiff ℝ ∞ g) (i j k : Ix M) (x : X M) :
    dx (M := M) (fun z => d2 (M := M) g z i j) k x =
      d2 (M := M) (dx (M := M) g k) x i j := by
  have h : ContDiff ℝ 2 (dx (M := M) g j) :=
    (hg.fderiv_right (by simp : (2 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
  have he : dx (M := M) (dx (M := M) g j) k = dx (M := M) (dx (M := M) g k) j :=
    funext fun z => d2_symm (hg.of_le (by simp)) z k j
  change d2 (M := M) (dx (M := M) g j) x k i = _
  rw [d2_symm h x k i]
  exact congrArg (fun u => dx (M := M) u i x) he

theorem Heat.dx {A : Mat M} {g : ℝ → X M → ℝ} (hG : Heat (M := M) A g)
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (k : Ix M) : Heat (M := M) A (fun h => Flat.dx (M := M) (g h) k) := by
  intro h hh x
  have hs : ContDiff ℝ ∞ (g h) := contDiff_iff_contDiffAt.mpr fun z =>
    (hg (h,z) hh).comp z (f := fun y => (h,y)) (by fun_prop)
  have he : direction (M := M) g (1,0) h =
      fun z => ∑ i, ∑ j, A i j * d2 (M := M) (g h) z i j := by
    ext z
    exact (timeAxis (M := M) (h,z) ((hg _ hh).differentiableAt (by simp))).trans (hG h hh z)
  unfold Flat.dx
  rw [mixed_commute hg _ hh, he]
  let e := (Pi.single k (1:ℝ) : X M)
  have hd (i j : Ix M) : Differentiable ℝ (fun z => d2 (M := M) (g h) z i j) := by
    have hd1 : ContDiff ℝ 2 (Flat.dx (M := M) (g h) j) :=
      (hs.fderiv_right (by simp : (2 : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
    exact (partialC1 hd1 (Pi.single i 1)).differentiable one_ne_zero
  have hl (i j : Ix M) := (linePartial (M := M) (hd i j) x e).const_mul (A i j)
  have hl' := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hl i j
  have hs' : Differentiable ℝ (fun z => ∑ i, ∑ j, A i j * d2 (M := M) (g h) z i j) := by
    fun_prop (disch := exact hd _ _)
  refine ((linePartial (M := M) hs' x e).unique hl').trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (A i j * ·) (d3_comm hs i j k x)

theorem heatKernel {A : Mat M} (ha : Positive (M := M) A) (i j : Ix M) :
    Heat (M := M) A (kernel (M := M) A i j) :=
  ((heatGaussian ha).dx (gaussianSmooth A) j).dx
    (partialSmooth (M := M) (gaussianSmooth A) j) i


theorem slabFTC {F G : ℝ → X M → K} {b : ℝ} (hb : 0 ≤ b)
    {D : Set (X M)} (hD : IsCompact D)
    (hf : ContinuousOn (Function.uncurry F) (Icc 0 b ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry G) (Icc 0 b ×ˢ univ))
    (hder : ∀ s ∈ Ioo 0 b, ∀ y, HasDerivAt (fun r => F r y) (G s y) s)
    (hz : ∀ y, F 0 y = 0) (hs : ∀ s ∈ Icc 0 b, ∀ y ∉ D, F s y = 0) :
    (∫ s in Ioc 0 b, ∫ y, G s y) = ∫ y, F b y := by
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 b)).prod
      (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact ((hg.mono (prod_mono Subset.rfl (subset_univ D))).integrableOn_compact
      (isCompact_Icc.prod hD)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have he : (∫ s in Ioc 0 b, ∫ y, G s y) = ∫ s in Ioc 0 b, ∫ y in D, G s y := by
    apply integral_congr_ae
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact (hder s hs' y).unique ((hasDerivAt_const s (0:K)).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (Ioo_mem_nhds hs'.1 hs'.2)).mono fun r hr =>
        hs r ⟨hr.1.le,hr.2.le⟩ y hy))
  rw [he, integral_integral_swap hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (hs b ⟨hb,le_rfl⟩)]
  apply setIntegral_congr_fun hD.measurableSet
  intro y _
  have hc : ContinuousOn (fun s => F s y) (Icc 0 b) :=
    hf.comp (f := fun s => (s,y)) (by fun_prop) (fun _ hs => ⟨hs,mem_univ _⟩)
  have hc' : ContinuousOn (fun s => G s y) (Icc 0 b) :=
    hg.comp (f := fun s => (s,y)) (by fun_prop) (fun _ hs => ⟨hs,mem_univ _⟩)
  change (∫ s in Ioc 0 b, G s y) = _
  rw [← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc (fun s hs => hder s hs y)
      (hc'.intervalIntegrable_of_Icc hb), hz, sub_zero]

def sumD2 (A : Mat M) (u : X M → K) (y : X M) :=
  ∑ i, ∑ j, A i j • d2 (M := M) u y i j

theorem shift_sum {g : X M → ℝ} {u : X M → K}
    (hg : ContDiff ℝ 2 g) (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (x : X M) (A : Mat M) :
    (∫ y, g (x-y) • sumD2 (M := M) A u y) =
      ∫ y, sumD2 (M := M) A g (x-y) • u y := by
  let P := fun (i j : Ix M) y => g (x-y) • (A i j • d2 (M := M) u y i j)
  let Q := fun (i j : Ix M) y => (A i j * d2 (M := M) g (x-y) i j) • u y
  have hc {V : Type} [RCLike V] {w : X M → V} (hw : ContDiff ℝ 2 w)
      (i j : Ix M) : Continuous (fun z => d2 (M := M) w z i j) :=
    ((partialC1 hw (Pi.single j 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hP (i j : Ix M) : Integrable (P i j) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hg.continuous.comp (continuous_const.sub continuous_id)).smul
        (continuous_const.smul (hc hu i j))
    · have hcs : HasCompactSupport (fun z => d2 (M := M) u z i j) :=
        (hs.fderiv_apply ℝ (Pi.single j 1)).fderiv_apply ℝ (Pi.single i 1)
      exact (hcs.smul_left (f := fun _ => A i j)).smul_left (f := fun y => g (x-y))
  have hQ (i j : Ix M) : Integrable (Q i j) :=
    (((continuous_const (y := A i j)).mul ((hc hg i j).comp (continuous_const.sub continuous_id))).smul
      hu.continuous).integrable_of_hasCompactSupport (hs.smul_left (f := fun y => A i j * d2 (M := M) g (x-y) i j))
  simp only [sumD2,Finset.smul_sum,Finset.sum_smul,smul_eq_mul]
  change (∫ y, ∑ i, ∑ j, P i j y) = ∫ y, ∑ i, ∑ j, Q i j y
  rw [integral_finsetSum _ (f := fun i y => ∑ j, P i j y)
    (fun i _ => integrable_finsetSum _ (fun j _ => hP i j)),
    integral_finsetSum _ (f := fun i y => ∑ j, Q i j y)
    (fun i _ => integrable_finsetSum _ (fun j _ => hQ i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hP i j),integral_finsetSum _ (fun j _ => hQ i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold P Q
  simp_rw [smul_comm (g (x-_) ) (A i j),mul_smul,integral_smul,
    shiftHessian hg hu hs x i j, d2_symm hu _ j i]



def velocity (v : Fn M K) (T : ℝ) (p : X M × ℝ) :=
  derivWithin (fun s => v (p.1,s)) (Icc 0 T) p.2

theorem velocity_continuous {v f : Fn M K} {T α : ℝ} {A : Mat M}
    (ha : 0 < α) (hd : data (M := M) α T v f) (he : equation (M := M) A T v f) :
    ContinuousOn (velocity (M := M) v T) (univ ×ˢ Icc 0 T) := by
  have hc : ContinuousOn (fun p => ∑ i, ∑ j, A i j • secondEntry (M := M) v i j p)
      (univ ×ˢ Icc 0 T) := by
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.smul (second_continuous hd.2.1 i j)
  exact (hc.add (forcing_continuousOn ha hd.2.2.1)).congr
    (fun p hp => he p.1 p.2 hp.2)

def backProduct (g : ℝ → X M → ℝ) (v : Fn M K) (x : X M) (t s : ℝ) (y : X M) :=
  g (t-s) (x-y) • v (y,s)

def backRate (g : ℝ → X M → ℝ) (v : Fn M K) (T : ℝ) (x : X M) (t s : ℝ) (y : X M) :=
  g (t-s) (x-y) • velocity (M := M) v T (y,s) -
    deriv (fun r => g r (x-y)) (t-s) • v (y,s)

theorem backFTC {v f : Fn M K} {T α t b : ℝ} {A : Mat M}
    {g : ℝ → X M → ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (ha : 0 < α) (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (hz : ∀ x, v (x,0) = 0) (x : X M) (hb : b ∈ Ico 0 t) (ht : t ≤ T) :
    (∫ s in Ioc 0 b, ∫ y, backRate (M := M) g v T x t s y) =
      ∫ y, backProduct (M := M) g v x t b y := by
  let S : Set (SpaceTime M) := Icc 0 b ×ˢ univ
  have hmap : MapsTo Prod.swap S (univ ×ˢ Icc 0 T) :=
    fun _ hp => ⟨mem_univ _,hp.1.1,hp.1.2.trans (hb.2.le.trans ht)⟩
  have hv := (regular_continuous hd.2.1).comp continuous_swap.continuousOn hmap
  have hv' := (velocity_continuous ha hd he).comp continuous_swap.continuousOn hmap
  let R := fun p : SpaceTime M => (t-p.1,x-p.2)
  have hR : Continuous R := by unfold R; fun_prop
  have hpos (p : SpaceTime M) (hp : p ∈ S) : 0 < (R p).1 :=
    sub_pos.mpr (hp.1.2.trans_lt hb.2)
  have hc : ContinuousOn (Function.uncurry g ∘ R) S :=
    fun p hp => ((hg (R p) (hpos p hp)).continuousAt.comp hR.continuousAt).continuousWithinAt
  have hc' : ContinuousOn (fun p => deriv (fun r => g r (x-p.2)) (t-p.1)) S := by
    have hdir : ContinuousOn (Function.uncurry (direction (M := M) g (1,0)) ∘ R) S :=
      fun p hp => ((direction_deriv _ _ (hg _ (hpos p hp))).continuousAt.comp
        hR.continuousAt).continuousWithinAt
    exact hdir.congr fun p hp =>
      (timeAxis (M := M) (R p) ((hg _ (hpos p hp)).differentiableAt (by simp))).symm
  obtain ⟨D,hD,hs⟩ := hd.1
  refine slabFTC (M := M) hb.1 hD (hc.smul hv) ((hc.smul hv').sub (hc'.smul hv))
    ?_ (fun y => by simp [backProduct,hz]) ?_
  · intro s hs' y
    have hsT : s ∈ Ioo 0 T := ⟨hs'.1,hs'.2.trans_le (hb.2.le.trans ht)⟩
    have hdv := ((hd.2.1 1 (by decide)).1 y (mem_univ _)).differentiableOn (by simp)
      s ⟨hsT.1.le,hsT.2.le⟩
    have hvd := hdv.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hgd : DifferentiableAt ℝ (fun r => g r (x-y)) (t-s) :=
      ((hg (t-s,x-y) (sub_pos.mpr (hs'.2.trans hb.2))).differentiableAt (by simp)).comp
        (t-s) (f := fun r => (r,x-y)) (by fun_prop)
    have hder := (hgd.hasDerivAt.comp s ((hasDerivAt_id' s).const_sub t)).smul hvd
    simpa [Function.comp_def,backRate,backProduct,velocity, sub_eq_add_neg] using! hder
  · intro s hs' y hy
    simp [backProduct, hs y hy s ⟨hs'.1,hs'.2.trans (hb.2.le.trans ht)⟩]

theorem backRate_integral {v f : Fn M K} {T α t s : ℝ} {A : Mat M}
    {g : ℝ → X M → ℝ}
    (hg : ∀ p : SpaceTime M, 0 < p.1 → ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (hh : Heat (M := M) A g)
    (ha : 0 < α) (hd : data (M := M) α T v f) (he : equation (M := M) A T v f)
    (x : X M) (hs : s ∈ Icc 0 T) (hst : s < t) :
    (∫ y, backRate (M := M) g v T x t s y) =
      ∫ y, g (t-s) (x-y) • f (y,s) := by
  have hpos := sub_pos.mpr hst
  have hgc := smooth_slice hg hpos
  have hv := regular_space hd.2.1 hs
  have hcs : HasCompactSupport (fun y => v (y,s)) := by
    obtain ⟨D,hD,h⟩ := hd.1
    exact HasCompactSupport.of_support_subset_isCompact hD
      (fun z hz => by_contra fun hn => hz (h z hn s hs))
  have hcf := forcing_support hd he hs
  have hg' : Continuous (fun y => g (t-s) (x-y)) :=
    hgc.continuous.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => g (t-s) (x-y) • f (y,s)) :=
    (hg'.smul (forcing_continuous ha hd.2.2.1 hs)).integrable_of_hasCompactSupport hcf.smul_left
  have hc (i j : Ix M) : Continuous (fun y => d2 (M := M) (g (t-s)) (x-y) i j) :=
    (((partialC1 hgc (Pi.single j 1)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp (continuous_const.sub continuous_id)
  have hq : Continuous (fun y => sumD2 (M := M) A (g (t-s)) (x-y)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const (y := A i j)).smul (hc i j)
  have hiq : Integrable (fun y => sumD2 (M := M) A (g (t-s)) (x-y) • v (y,s)) :=
    (hq.smul hv.continuous).integrable_of_hasCompactSupport hcs.smul_left
  have hcu : Continuous (sumD2 (M := M) A (fun z => v (z,s))) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.smul (((partialC1 hv (Pi.single j 1)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)
  have hsu : HasCompactSupport (sumD2 (M := M) A (fun z => v (z,s))) := by
    apply HasCompactSupport.of_support_subset_isCompact hcs.isCompact
    intro y hy
    by_contra hn
    apply hy
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have ht : tsupport (fun z => d2 (M := M) (fun a => v (a,s)) z i j) ⊆
        tsupport (fun z => v (z,s)) :=
      (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_fderiv_apply_subset ℝ _)
    rw [image_eq_zero_of_notMem_tsupport (f := fun z =>
      d2 (M := M) (fun a => v (a,s)) z i j) (mt (@ht y) hn),smul_zero]
  have hiu : Integrable (fun y => g (t-s) (x-y) • sumD2 (M := M) A (fun z => v (z,s)) y) :=
    (hg'.smul hcu).integrable_of_hasCompactSupport hsu.smul_left
  have heq (y : X M) : backRate (M := M) g v T x t s y =
      (g (t-s) (x-y) • sumD2 (M := M) A (fun z => v (z,s)) y + g (t-s) (x-y) • f (y,s)) -
        sumD2 (M := M) A (g (t-s)) (x-y) • v (y,s) := by
    unfold backRate velocity
    dsimp only
    rw [he y s hs, hh _ hpos, smul_add]
    rfl
  simp_rw [heq]
  have hsum : Integrable (fun y => g (t-s) (x-y) • sumD2 (M := M) A (fun z => v (z,s)) y + g (t-s) (x-y) • f (y,s)) := hiu.add hi
  rw [integral_sub hsum hiq, integral_add hiu hi, shift_sum hgc hv hcs x A,
    add_sub_cancel_left]

theorem elliptic_of_positive {A : Mat M} (ha : Positive (M := M) A) (i : Ix M) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ elliptic (M := M) l L A := by
  let S := {z : X M | ∑ j, z j ^ 2 = (1 : ℝ)}
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : X M) 1).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h : z j ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k => z k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hne : S.Nonempty := ⟨Pi.single i 1, by simp [S,Pi.single_apply]⟩
  have hq : Continuous (quad (M := M) A) := by unfold quad; fun_prop
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne hq.continuousOn
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne hq.continuousOn
  refine ⟨_,_,ha.2 x (by intro h; simp [S,h] at hx),hmin hy,ha,?_⟩
  intro z
  by_cases hz : z = 0
  · simp [hz,quad]
  let r : ℝ := Real.sqrt (∑ j, z j ^ 2)
  have hr : 0 < r := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
    exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k,Finset.mem_univ k,sq_pos_of_ne_zero hk⟩)
  have he : (∑ j, z j ^ 2) = r^2 := (Real.sq_sqrt (Finset.sum_nonneg
    fun _ _ => sq_nonneg _)).symm
  have hu : r⁻¹ • z ∈ S := by
    simp only [S,mem_ofPred_eq,Pi.smul_apply, smul_eq_mul,mul_pow,← Finset.mul_sum,he,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have hk : quad (M := M) A (r⁻¹ • z) * r^2 = quad (M := M) A z := by
    unfold quad
    simp only [Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    field_simp
  rw [he, ← hk]
  exact ⟨mul_le_mul_of_nonneg_right (hmin hu) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hmax hu) (sq_nonneg _)⟩

theorem flat_representation : representation := by
  intro N V _ α T ha ha1 hT A hA v f hd he hz i j x t ht
  obtain ⟨l,L,hl,hlL,hAL⟩ := elliptic_of_positive hA i
  obtain ⟨C,_,hm⟩ := flat_moments N α l L ha ha1 hl hlL
  have h2 (h : ℝ) (hh : 0 < h) := (hm A hAL i j h hh).1
  obtain ⟨hg,hi⟩ := duhamel_integrable ha hd.2.2.1 h2 x ht
  refine ⟨hg,hi,?_⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst t
    simp [hz,d2]
  let g := kernel (M := N) A i j
  let U := fun s => ∫ y, integrand (M := N) A f i j x t s y
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hi)
    (left_mem_uIcc (a := 0) (b := t))
  rw [uIcc_of_le ht.1] at hc
  have htend : Tendsto (fun b => ∫ s in (0:ℝ)..b, U s) (𝓝[<] t) (𝓝 (∫ s in Ioc 0 t, U s)) := by
    rw [← intervalIntegral.integral_of_le ht.1]
    exact (hc t ⟨ht.1,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsLT hpos) Ioo_subset_Icc_self))
  have hlim := hessian_limit hA hd hpos ht.2 x i j
  refine tendsto_nhds_unique hlim (htend.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hpos] with b hb
  rw [intervalIntegral.integral_of_le hb.1.le]
  refine Eq.trans ?_ (backFTC (kernelSmooth A i j) ha hd he hz x ⟨hb.1.le,hb.2⟩ ht.2)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hst := hs.2.trans_lt hb.2
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le,hst.le.trans ht.2⟩
  exact (uncentered ha hd.2.2.1 hsT x (h2 _ (sub_pos.mpr hst))).1.symm.trans
    (backRate_integral (kernelSmooth A i j) (heatKernel hA i j) ha hd he x hsT hst).symm



abbrev slab (M : Manifold) (T : ℝ) := (univ : Set (X M)) ×ˢ Icc 0 T
abbrev cost (M : Manifold) (T : ℝ) (k : ℕ) (α : ℝ) (v : Fn M K) :=
  localNorm (M := M) univ (Icc 0 T) k α v
abbrev jetAt (M : Manifold) (T : ℝ) (r s : ℕ) (v : Fn M K) :=
  mixed (M := M) univ (Icc 0 T) r s v

def timeCost {V : Type} [NormedAddCommGroup V] (M : Manifold) (T α : ℝ) (G : Fn M V) :=
  ⨆ x : X M, ⨆ t ∈ Icc 0 T, ⨆ u ∈ Icc 0 T, ⨆ _ : t ≠ u,
    ENNReal.ofReal (‖G (x,t) - G (x,u)‖ / |t-u| ^ ((1+α)/2))

theorem cost_two (v : Fn M K) (T α : ℝ) :
    cost M T 2 α v =
      supCost (M := M) (slab M T) (jetAt M T 0 0 v) +
      (supCost (M := M) (slab M T) (jetAt M T 1 0 v) + timeCost M T α (jetAt M T 1 0 v)) +
      (supCost (M := M) (slab M T) (jetAt M T 2 0 v) +
        seminorm (M := M) (slab M T) α (jetAt M T 2 0 v)) +
      (supCost (M := M) (slab M T) (jetAt M T 0 1 v) +
        seminorm (M := M) (slab M T) α (jetAt M T 0 1 v)) := by
  norm_num [cost,localNorm,Finset.sum_range_succ,timeCost,jetAt,slab]

variable {V : Type} [NormedAddCommGroup V]

structure Bound (M : Manifold) (T α B : ℝ) (G : Fn M V) : Prop where
  pos : 0 ≤ B
  norm : ∀ p ∈ slab M T, ‖G p‖ ≤ B
  diff : ∀ p ∈ slab M T, ∀ q ∈ slab M T,
    ‖G p - G q‖ ≤ B * distance (M := M) p q ^ α

theorem distance_nonneg (p q : X M × ℝ) : 0 ≤ distance (M := M) p q :=
  add_nonneg dist_nonneg (Real.sqrt_nonneg _)

theorem distance_pos {p q : X M × ℝ} (h : p ≠ q) : 0 < distance (M := M) p q := by
  by_cases he : p.1 = q.1
  · have ht : p.2 ≠ q.2 := fun e => h (Prod.ext he e)
    exact add_pos_of_nonneg_of_pos dist_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht)))
  exact add_pos_of_pos_of_nonneg (dist_pos.mpr he) (Real.sqrt_nonneg _)

theorem bound_of_cost {G : Fn M V} {T α : ℝ} {R : ℝ≥0∞}
    (hr : R < ⊤) (hs : supCost (M := M) (slab M T) G ≤ R)
    (hd : seminorm (M := M) (slab M T) α G ≤ R) :
    Bound M T α R.toReal G := by
  refine ⟨ENNReal.toReal_nonneg, fun p hp => ?_, fun p hp q hq => ?_⟩
  · apply (ENNReal.ofReal_le_iff_le_toReal hr.ne).mp
    refine le_trans ?_ hs
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  · by_cases h : p = q
    · subst q
      rw [sub_self,norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (distance_nonneg p p) _)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos h) α)).mp
    apply (ENNReal.ofReal_le_iff_le_toReal hr.ne).mp
    refine le_trans ?_ hd
    exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q
      (le_iSup_of_le hq (le_iSup_of_le h le_rfl))))

theorem sup_le {G : Fn M V} {T B : ℝ}
    (h : ∀ p ∈ slab M T, ‖G p‖ ≤ B) :
    supCost (M := M) (slab M T) G ≤ ENNReal.ofReal B :=
  iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal (h p hp)

theorem Bound.semi {G : Fn M V} {T α B : ℝ} (h : Bound M T α B G) :
    seminorm (M := M) (slab M T) α G ≤ ENNReal.ofReal B :=
  iSup_le fun p => iSup_le fun hp => iSup_le fun q => iSup_le fun hq => iSup_le fun hne =>
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos (distance_pos hne) α)).mpr
      (h.diff p hp q hq))


variable {T α B D : ℝ}
theorem Bound.mono {G : Fn M V} (h : Bound M T α B G) (hBD : B ≤ D) :
    Bound M T α D G :=
  ⟨h.pos.trans hBD, fun p hp => (h.norm p hp).trans hBD,
    fun p hp q hq => (h.diff p hp q hq).trans
      (mul_le_mul_of_nonneg_right hBD (Real.rpow_nonneg (distance_nonneg p q) _))⟩

theorem Bound.add {F G : Fn M V} (h : Bound M T α B F) (k : Bound M T α D G) :
    Bound M T α (B+D) (fun p => F p + G p) := by
  refine ⟨add_nonneg h.pos k.pos, fun p hp =>
    (norm_add_le _ _).trans (add_le_add (h.norm p hp) (k.norm p hp)),?_⟩
  intro p hp q hq
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.diff p hp q hq) (k.diff p hp q hq))

theorem Bound.smul {F : Fn M K} {a L : ℝ} (h : Bound M T α B F) (hl : ‖a‖ ≤ L) :
    Bound M T α (L*B) (fun p => a • F p) := by
  refine ⟨mul_nonneg ((norm_nonneg _).trans hl) h.pos,?_,?_⟩
  · intro p hp
    rw [norm_smul]
    exact mul_le_mul hl (h.norm p hp) (norm_nonneg _) ((norm_nonneg _).trans hl)
  · intro p hp q hq
    rw [← smul_sub,norm_smul,mul_assoc]
    exact mul_le_mul hl (h.diff p hp q hq) (norm_nonneg _) ((norm_nonneg _).trans hl)

theorem bound_sum {ι : Type} [Fintype ι] {F : ι → Fn M K} (hB : 0 ≤ B)
    (h : ∀ i, Bound M T α B (F i)) :
    Bound M T α (Fintype.card ι * B) (fun p => ∑ i, F i p) := by
  refine ⟨by positivity,?_,?_⟩
  · intro p hp
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (h i).norm p hp).trans_eq
      (by simp))
  · intro p hp q hq
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (h i).diff p hp q hq).trans_eq (by simp [mul_assoc]))

theorem bound_sumD2 {A : Mat M} {l L : ℝ} (hl : 0 < l) (hA : elliptic (M := M) l L A)
    (hL : 0 ≤ L) {v : Fn M K} (hB : 0 ≤ B)
    (h : ∀ i j, Bound M T α B (secondEntry (M := M) v i j)) :
    Bound M T α (M.dim * (M.dim * (L*B)))
      (fun p => sumD2 (M := M) A (fun z => v (z,p.2)) p.1) := by
  have hi (i : Ix M) := bound_sum (T := T) (α := α)
    (F := fun j p => A i j • secondEntry (M := M) v i j p)
    (mul_nonneg hL hB) (fun j => (h i j).smul (elliptic_entry hA hl i j))
  have htotal := bound_sum (T := T) (α := α) (ι := Ix M)
    (F := fun i p => ∑ j, A i j • secondEntry (M := M) v i j p)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hL hB)) hi
  simpa only [Ix,Fintype.card_fin] using! htotal

theorem cost_zero (f : Fn M K) (T α : ℝ) :
    cost M T 0 α f = supCost (M := M) (slab M T) f + seminorm (M := M) (slab M T) α f := by
  simp [cost, localNorm]
  simp only [supCost,seminorm,mixed,slab,iteratedFDerivWithin_zero_eq_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

theorem forcing_bound {f : Fn M K} (h : cost M T 0 α f < ⊤) :
    Bound M T α (cost M T 0 α f).toReal f := by
  apply bound_of_cost h
  · rw [cost_zero]; exact le_self_add
  · rw [cost_zero]; exact le_add_self

theorem Bound.cost_le {f : Fn M K} (h : Bound M T α B f) :
    cost M T 0 α f ≤ ENNReal.ofReal (2*B) := by
  rw [cost_zero,two_mul,ENNReal.ofReal_add h.pos h.pos]
  exact add_le_add (sup_le h.norm) h.semi

def trace (M : Manifold) (v : Fn M K) : Fn M K := fun p => v (p.1,0)

theorem trace_regular {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (ht : 0 < T) : Regular (M := M) univ (Icc 0 T) 2 (trace M v) := by
  intro s hs
  refine ⟨fun x _ => contDiffOn_const (c := v (x,0)), ?_, ?_⟩
  · intro t ht'
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · simpa [trace,iteratedFDerivWithin_zero_eq_comp] using
        (hv 0 (by decide)).2.1 0 ⟨le_rfl,ht.le⟩
    · have he : (fun x => iteratedFDerivWithin ℝ 1 (fun u => trace M v (x,u)) (Icc 0 T) t) =
          fun _ => 0 := by
        funext x; ext
        rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc ht _ ht')]
        simp [trace]
      rw [he]
      exact contDiffOn_const
  · intro r hr
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · have hc := (hv 0 (by decide)).2.2 r hr
      have he := hc.comp (f := fun p : X M × ℝ => (p.1,(0:ℝ)))
        (s := univ ×ˢ Icc 0 T) (by fun_prop) (fun _ _ => ⟨mem_univ _, le_rfl, ht.le⟩)
      simpa [Function.comp_def, mixed,trace, iteratedFDerivWithin_zero_eq_comp] using! he
    · obtain rfl : r = 0 := by omega
      apply (continuousOn_const (c := 0)).congr
      intro p hp
      ext
      rw [mixed,iteratedFDerivWithin_zero_apply,iteratedFDerivWithin_one_apply
        (uniqueDiffOn_Icc ht _ hp.2)]
      simp [trace]

theorem regular_sub {v w : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hw : Regular (M := M) univ (Icc 0 T) 2 w) (ht : 0 < T) :
    Regular (M := M) univ (Icc 0 T) 2 (v-w) := by
  intro s hs
  have he (t : ℝ) (ht' : t ∈ Icc 0 T) :
      (fun x => iteratedFDerivWithin ℝ s (fun u => (v-w) (x,u)) (Icc 0 T) t) =
      (fun x => iteratedFDerivWithin ℝ s (fun u => v (x,u)) (Icc 0 T) t) -
      (fun x => iteratedFDerivWithin ℝ s (fun u => w (x,u)) (Icc 0 T) t) := by
    funext x; ext
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · simp [iteratedFDerivWithin_zero_apply]
    · have du (u : Fn M K) (hu : Regular (M := M) univ (Icc 0 T) 2 u) :=
        ((hu 1 (by decide)).1 x (mem_univ _)).differentiableOn (by simp) t ht'
      simp only [Pi.sub_apply,sub_apply,
        iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc ht _ ht')]
      rw [fderivWithin_fun_sub (uniqueDiffOn_Icc ht _ ht') (du v hv) (du w hw)]
      rfl
  refine ⟨fun x hx => ((hv s hs).1 x hx).sub ((hw s hs).1 x hx), ?_,?_⟩
  · intro t ht'
    rw [he t ht']
    exact ((hv s hs).2.1 t ht').sub ((hw s hs).2.1 t ht')
  · intro r hr
    refine (((hv s hs).2.2 r hr).sub ((hw s hs).2.2 r hr)).congr ?_
    intro p hp
    have hd (u : Fn M K) (hu : Regular (M := M) univ (Icc 0 T) 2 u) :=
      (contDiffOn_univ.mp ((hu s hs).2.1 p.2 hp.2)).of_le
        (show (r : ℕ∞ω) ≤ ↑(2-2*s : ℕ) by exact_mod_cast (show r ≤ 2-2*s by omega))
    rw [mixed, he _ hp.2]
    simp only [mixed,iteratedFDerivWithin_univ,Pi.sub_apply]
    exact iteratedFDeriv_sub_apply (hd v hv).contDiffAt (hd w hw).contDiffAt


def firstEntry (M : Manifold) (v : Fn M K) (i : Ix M) (p : X M × ℝ) :=
  fderiv ℝ (fun z => v (z,p.2)) p.1 (Pi.single i 1)

theorem mixed_d1 {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (i : Ix M) (p : X M × ℝ) (hp : p.2 ∈ Icc 0 T) :
    jetAt M T 1 0 v p ![Pi.single i 1] 0 = firstEntry M v i p := by
  rw [jetAt,mixed_space hv (by decide) p hp,iteratedFDeriv_one_apply]
  rfl

theorem jet_norm {r : ℕ} (F : X M [×r]→L[ℝ] ℝ [×0]→L[ℝ] K)
    (m : Fin r → X M) (hm : ∀ k, ‖m k‖ ≤ 1) :
    ‖F m 0‖ ≤ ‖F‖ := by
  refine ((F m).le_opNorm 0).trans ?_
  simp only [Finset.univ_eq_empty, Finset.prod_empty,mul_one]
  exact (F.le_opNorm m).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hm k)))

theorem cost_components {v : Fn M K} (hc : cost M T 2 α v < ⊤)
    (hv : Regular (M := M) univ (Icc 0 T) 2 v) :
    let R := (cost M T 2 α v).toReal
    (∀ p ∈ slab M T, ‖v p‖ ≤ R) ∧
    (∀ i, ∀ p ∈ slab M T, ‖firstEntry M v i p‖ ≤ R) ∧
    (∀ i j, Bound M T α R (secondEntry (M := M) v i j)) := by
  let R := cost M T 2 α v
  have h0 : supCost (M := M) (slab M T) (jetAt M T 0 0 v) ≤ R := by
    unfold R; rw [cost_two]
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have h1 : supCost (M := M) (slab M T) (jetAt M T 1 0 v) ≤ R := by
    unfold R; rw [cost_two]
    exact le_self_add.trans (le_add_self.trans (le_self_add.trans le_self_add))
  have h2 : Bound M T α R.toReal (jetAt M T 2 0 v) := by
    apply bound_of_cost hc <;> rw [cost_two]
    · exact le_self_add.trans (le_add_self.trans le_self_add)
    · exact le_add_self.trans (le_add_self.trans le_self_add)
  have hn {r : ℕ} (h : supCost (M := M) (slab M T) (jetAt M T r 0 v) ≤ R)
      (p : X M × ℝ) (hp : p ∈ slab M T) : ‖jetAt M T r 0 v p‖ ≤ R.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hc.ne).mp
    refine le_trans ?_ h
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  refine ⟨fun p hp => ?_,fun i p hp => ?_,fun i j => ?_⟩
  · simpa only [jetAt,mixed,norm_iteratedFDerivWithin_zero] using hn h0 p hp
  · rw [← mixed_d1 hv i p hp.2]
    exact (jet_norm (M := M) _ _ (by intro k; fin_cases k; simp [Pi.norm_single])).trans (hn h1 p hp)
  · let m : Fin 2 → X M := ![Pi.single i 1,Pi.single j 1]
    have hm : ∀ k, ‖m k‖ ≤ 1 := by intro k; fin_cases k <;> simp [m,Pi.norm_single]
    refine ⟨h2.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
    · rw [← mixed_d2 hv i j p hp.2]
      exact (jet_norm (M := M) _ m hm).trans (h2.norm p hp)
    · rw [← mixed_d2 hv i j p hp.2, ← mixed_d2 hv i j q hq.2]
      exact (jet_norm (M := M) (jetAt M T 2 0 v p - jetAt M T 2 0 v q) m hm).trans
        (h2.diff p hp q hq)

theorem second_sub {v w : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hw : Regular (M := M) univ (Icc 0 T) 2 w) (i j : Ix M) (p : X M × ℝ)
    (hp : p ∈ slab M T) : secondEntry (M := M) (v-w) i j p =
      secondEntry (M := M) v i j p - secondEntry (M := M) w i j p := by
  let V := fun z => v (z,p.2)
  let W := fun z => w (z,p.2)
  have hf (z : X M) : fderiv ℝ (fun x => V x - W x) z = fderiv ℝ V z - fderiv ℝ W z :=
    fderiv_fun_sub ((regular_space hv hp.2).differentiable (by simp) _)
      ((regular_space hw hp.2).differentiable (by simp) _)
  unfold secondEntry d2
  simp only [Pi.sub_apply]
  dsimp only [V,W] at hf
  simp_rw [hf, sub_apply]
  rw [fderiv_fun_sub ((partialC1 (regular_space hv hp.2) (Pi.single j 1)).differentiable
    one_ne_zero _) ((partialC1 (regular_space hw hp.2) (Pi.single j 1)).differentiable
    one_ne_zero _)]
  rfl

def adjusted (M : Manifold) (A : Mat M) (v f : Fn M K) : Fn M K :=
  fun p => f p + sumD2 (M := M) A (fun x => v (x,0)) p.1

theorem equation_adjusted {v f : Fn M K} {A : Mat M}
    (hv : Regular (M := M) univ (Icc 0 T) 2 v) (ht : 0 < T)
    (he : equation (M := M) A T v f) :
    equation (M := M) A T (v-trace M v) (adjusted M A v f) := by
  intro x t h
  have he' (i j : Ix M) := second_sub hv (trace_regular hv ht) i j (x,t) ⟨mem_univ _,h⟩
  unfold secondEntry at he'
  change derivWithin (fun s => v (x,s) - v (x,0)) _ _ = _
  rw [derivWithin_sub_const, he x t h]
  simp only [he',smul_sub,Finset.sum_sub_distrib,adjusted,sumD2,trace]
  abel

theorem data_adjusted {v f : Fn M K} {A : Mat M} (hd : data (M := M) α T v f)
    (ht : 0 < T) (hf : cost M T 0 α (adjusted M A v f) < ⊤) :
    data (M := M) α T (v-trace M v) (adjusted M A v f) := by
  refine ⟨?_,regular_sub hd.2.1 (trace_regular hd.2.1 ht) ht,hf,?_⟩
  · obtain ⟨D,hD,h⟩ := hd.1
    exact ⟨D,hD, fun x hx t ht' => by simp [trace,h x hx t ht',h x hx 0 ⟨le_rfl,ht.le⟩]⟩
  · simp [trace,localNorm,mixed,seminorm,supCost]


def inputCost (M : Manifold) (T α : ℝ) (v f : Fn M K) :=
  (cost M T 0 α f).toReal + (cost M T 2 α (trace M v)).toReal

theorem input_nonneg (v f : Fn M K) : 0 ≤ inputCost M T α v f :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem adjusted_bound {l L : ℝ} {A : Mat M} {v f : Fn M K}
    (hl : 0 < l) (hL : 0 ≤ L) (hA : elliptic (M := M) l L A)
    (ht : 0 < T) (hd : data (M := M) α T v f) :
    cost M T 0 α (adjusted M A v f) ≤
      ENNReal.ofReal ((2*(1+M.dim*(M.dim*L))) * inputCost M T α v f) := by
  let R := inputCost M T α v f
  have hf := (forcing_bound hd.2.2.1).mono
    (show (cost M T 0 α f).toReal ≤ R from le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hc := (cost_components hd.2.2.2 (trace_regular hd.2.1 ht)).2.2
  have hb := bound_sumD2 hl hA hL (input_nonneg (T := T) (α := α) (M := M) v f)
    (v := trace M v) (fun i j => (hc i j).mono (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  refine (hf.add hb).cost_le.trans_eq ?_
  congr 1
  unfold R
  ring

theorem hessian_zero {v f : Fn M K} {T₀ C : ℝ} {A : Mat M} {i j : Ix M}
    (ha : 0 < α) (ha1 : α < 1) (ht : 0 < T) (ht' : T ≤ T₀)
    (hA : Positive (M := M) A) (hd : data (M := M) α T v f)
    (he : equation (M := M) A T v f) (hz : ∀ x, v (x,0) = 0)
    (hC : 0 ≤ C) (hm : momentFamily (M := M) α C (kernel (M := M) A i j)) :
    Bound M T α ((|hessianCost M α C| * (1 + Real.sqrt T₀ ^ α)) *
      (cost M T 0 α f).toReal) (secondEntry (M := M) v i j) := by
  let H := |hessianCost M α C| * (cost M T 0 α f).toReal
  have hH : 0 ≤ H := by unfold H; positivity
  have hinc (p : X M × ℝ) (hp : p ∈ slab M T) (q : X M × ℝ) (hq : q ∈ slab M T) :
      ‖secondEntry (M := M) v i j p - secondEntry (M := M) v i j q‖ ≤
        H * distance (M := M) p q ^ α := by
    refine (hessianIncrement flat_representation ha ha1 ht hA hd he hz hC hm
      p.1 q.1 hp.2 hq.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self _) ENNReal.toReal_nonneg) (Real.rpow_nonneg (distance_nonneg p q) _)
  rw [mul_right_comm]
  refine ⟨by positivity,?_,fun p hp q hq => (hinc p hp q hq).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (by positivity))) (Real.rpow_nonneg (distance_nonneg p q) _))⟩
  intro p hp
  have hb := hinc p hp (p.1,0) ⟨mem_univ _,le_rfl,ht.le⟩
  have hz' : secondEntry (M := M) v i j (p.1,0) = 0 := by simp [secondEntry,d2,hz]
  rw [hz',sub_zero] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hH)
  simp only [distance,dist_self, zero_add, sub_zero, abs_of_nonneg hp.2.1]
  exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hp.2.2.trans ht'))
    ha.le).trans (le_add_of_nonneg_left zero_le_one)

theorem derivative_estimate (M : Manifold) (K : Type) [RCLike K] {l L T₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T ∈ Ioc 0 T₀, ∀ A : Mat M, elliptic (M := M) l L A →
      ∀ v f : Fn M K, data (M := M) α T v f → equation (M := M) A T v f →
        (∀ i j, Bound M T α (D * inputCost M T α v f) (secondEntry (M := M) v i j)) ∧
        Bound M T α (D * inputCost M T α v f) (velocity (M := M) v T) := by
  obtain ⟨C,hC,hm⟩ := flat_moments M α l L ha ha1 hl hlL
  let H := |hessianCost M α C| * (1 + Real.sqrt T₀ ^ α)
  let E := H * (2*(1+M.dim*(M.dim*L))) + 1
  let D := E + (M.dim * (M.dim * (L*E)) + 1)
  have hL := hl.le.trans hlL
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨D,by unfold D; positivity,?_⟩
  intro T ht A hA v f hd he
  let R := inputCost M T α v f
  have hR : 0 ≤ R := input_nonneg v f
  have hb := adjusted_bound hl hL hA ht.1 hd
  have hf := hb.trans_lt ENNReal.ofReal_lt_top
  have htr := trace_regular hd.2.1 ht.1
  have hw := data_adjusted hd ht.1 hf
  have hew := equation_adjusted hd.2.1 ht.1 he
  have hsec (i j : Ix M) : Bound M T α (E * R) (secondEntry (M := M) v i j) := by
    have hw' := hessian_zero ha ha1 ht.1 ht.2 hA.1 hw hew (by simp [trace])
      hC.le (hm A hA i j)
    have htr' : Bound M T α R (secondEntry (M := M) (trace M v) i j) := ((cost_components hd.2.2.2 htr).2.2 i j).mono
      (show (cost M T 2 α (trace M v)).toReal ≤ R from
        le_add_of_nonneg_left ENNReal.toReal_nonneg)
    have hb' : (cost M T 0 α (adjusted M A v f)).toReal ≤ 2*(1+M.dim*(M.dim*L))*R := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hsum := ((hw'.mono (mul_le_mul_of_nonneg_left hb' hH)).add htr').mono
      (show H * (2*(1+M.dim*(M.dim*L))*R) + R ≤ E*R by unfold E; exact le_of_eq (by ring))
    refine ⟨hsum.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
    · simpa only [second_sub hd.2.1 htr i j p hp,sub_add_cancel] using hsum.norm p hp
    · simpa only [second_sub hd.2.1 htr i j p hp,second_sub hd.2.1 htr i j q hq,
        sub_add_cancel] using hsum.diff p hp q hq
  refine ⟨fun i j => (hsec i j).mono (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hR),?_⟩
  have hf' := (forcing_bound hd.2.2.1).mono (show (cost M T 0 α f).toReal ≤ R from
    le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hs := ((bound_sumD2 hl hA hL (mul_nonneg hE hR) hsec).add hf').mono
    (show M.dim*(M.dim*(L*(E*R))) + R ≤ D*R by
      unfold D
      linarith only [mul_nonneg hE hR])
  refine ⟨hs.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [velocity, he p.1 p.2 hp.2]
    exact hs.norm p hp
  · rw [velocity,velocity,he p.1 p.2 hp.2, he q.1 q.2 hq.2]
    exact hs.diff p hp q hq

variable {T α B D : ℝ}

theorem time_has_deriv {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (x : X M) (s : ℝ) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => v (x,r)) (velocity (M := M) v T (x,s)) (Icc 0 T) s :=
  (((hv 1 (by decide)).1 x (mem_univ _)).differentiableOn (by simp) s hs).hasDerivWithinAt

theorem spatial_line {u : X M → K} (hu : Differentiable ℝ u)
    (x e : X M) (r : ℝ) :
    HasDerivAt (fun s : ℝ => u (x+s • e)) (fderiv ℝ u (x+r • e) e) r := by
  have ht : HasDerivAt (fun s : ℝ => x+s • e) e r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const e).const_add x
  exact (hu _).hasFDerivAt.comp_hasDerivAt r ht

theorem line_interpolate (F G H : ℝ → K) (h1 : ∀ s, HasDerivAt F (G s) s)
    (h2 : ∀ s, HasDerivAt G (H s) s) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hF : ‖F r - F 0‖ ≤ b * r^2) (hH : ∀ s, ‖H s‖ ≤ b) :
    ‖G 0‖ ≤ 2*b*r := by
  have hG (s : ℝ) (hs : s ∈ Icc 0 r) : ‖G s - G 0‖ ≤ b*r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r)
      (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => hH x) s hs
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hb)
  have hh (s : ℝ) : HasDerivAt (fun u => F u - u • G 0) (G s - G 0) s := by
    simpa only [one_smul] using! (h1 s).sub ((hasDerivAt_id' s).smul_const (G 0))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r)
    (fun x _ => (hh x).hasDerivWithinAt) (fun x hx => hG x ⟨hx.1,hx.2.le⟩) r ⟨hr.le,le_rfl⟩
  rw [zero_smul, sub_zero,sub_zero,sub_right_comm,norm_sub_rev] at h
  have he := (norm_le_norm_sub_add (r • G 0) (F r-F 0)).trans (add_le_add h hF)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at he
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem gradient_time {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hs : ∀ i j, Bound M T α B (secondEntry (M := M) v i j))
    (hd : Bound M T α B (velocity (M := M) v T)) (x : X M) (i : Ix M)
    {t u : ℝ} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    ‖firstEntry M v i (x,t) - firstEntry M v i (x,u)‖ ≤ 2*B * |t-u|^((1+α)/2) := by
  by_cases he : t = u
  · subst t
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hd.pos) (Real.rpow_nonneg (abs_nonneg _) _)
  let e : X M := Pi.single i 1
  let r := Real.sqrt |t-u|
  have hr : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he))
  let Y := fun s : ℝ => x+s • e
  let F := fun s => v (Y s,t) - v (Y s,u)
  let G := fun s => firstEntry M v i (Y s,t) - firstEntry M v i (Y s,u)
  let H := fun s => secondEntry (M := M) v i i (Y s,t) - secondEntry (M := M) v i i (Y s,u)
  have h1 (s : ℝ) : HasDerivAt F (G s) s :=
    (spatial_line (M := M) ((regular_space hv ht).differentiable (by simp)) x e s).sub
      (spatial_line (M := M) ((regular_space hv hu).differentiable (by simp)) x e s)
  have h2 (s : ℝ) : HasDerivAt G (H s) s :=
    (spatial_line (M := M) ((partialC1 (regular_space hv ht) e).differentiable one_ne_zero)
      x e s).sub (spatial_line (M := M) ((partialC1 (regular_space hv hu) e).differentiable
        one_ne_zero) x e s)
  have hH (s : ℝ) : ‖H s‖ ≤ B*r^α := by
    simpa only [H,r,distance,dist_self,zero_add] using
      (hs i i).diff (Y s,t) ⟨mem_univ _,ht⟩ (Y s,u) ⟨mem_univ _,hu⟩
  have hY : dist (Y r) (Y 0) = r := by
    simp [Y,dist_eq_norm,e,norm_smul,Pi.norm_single,abs_of_pos hr]
  have hF : ‖F r - F 0‖ ≤ B*r^α * r^2 := by
    have hh (s : ℝ) (hs' : s ∈ Icc 0 T) :
        ‖velocity (M := M) v T (Y r,s) - velocity (M := M) v T (Y 0,s)‖ ≤ B*r^α := by
      simpa only [distance,hY,sub_self,abs_zero,Real.sqrt_zero,add_zero] using
        hd.diff (Y r,s) ⟨mem_univ _,hs'⟩ (Y 0,s) ⟨mem_univ _,hs'⟩
    have hm := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs' => (time_has_deriv hv (Y r) s hs').sub (time_has_deriv hv (Y 0) s hs'))
      hh hu ht
    unfold F
    rw [sub_sub_sub_comm, show r^2 = |t-u| from Real.sq_sqrt (abs_nonneg _)]
    exact hm
  have hi := line_interpolate F G H h1 h2 hr (mul_nonneg hd.pos
    (Real.rpow_nonneg hr.le _)) hF hH
  have hp : |t-u| ^ ((1+α)/2) = r^α * r := by
    rw [show (1+α)/2 = (1/2)*α + 1/2 by ring, Real.rpow_add
      (abs_pos.mpr (sub_ne_zero.mpr he)),Real.rpow_mul (abs_nonneg _), ← Real.sqrt_eq_rpow]
  rw [hp]
  simpa only [G,Y,zero_smul,add_zero,mul_assoc] using hi

theorem components_norm {r : ℕ} (F : X M [×r]→L[ℝ] ℝ [×0]→L[ℝ] K)
    (hB : 0 ≤ B)
    (h : ∀ i : Fin r → Ix M, ‖F (fun k => Pi.single (i k) 1) 0‖ ≤ B) :
    ‖F‖ ≤ (M.dim : ℝ)^r * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let e := fun (k : Fin r) (i : Ix M) => m k i • (Pi.single i 1 : X M)
  have he : m = fun k => ∑ i, e k i := by
    ext k i
    simp [e,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  rw [F.map_sum_finset e (fun _ => Finset.univ),Fintype.piFinset_univ]
  refine (norm_sum_le _ _).trans ?_
  have aux (i : Fin r → Ix M) :
      ‖F (fun k => e k (i k))‖ ≤ B * ∏ k, ‖m k‖ := by
    let w := fun k => (Pi.single (i k) (1 : ℝ) : X M)
    have hw : ‖F w‖ ≤ B := by
      apply ContinuousMultilinearMap.opNorm_le_bound hB
      intro n
      rw [Subsingleton.elim n 0]
      simpa using h i
    unfold e
    rw [F.map_smul_univ (fun k => m k (i k)) w, norm_smul,norm_prod,mul_comm]
    exact mul_le_mul hw (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
      (fun k _ => norm_le_pi_norm (m k) _)) (Finset.prod_nonneg (fun k _ => norm_nonneg _)) hB
  refine (Finset.sum_le_sum fun i _ => aux i).trans_eq ?_
  simp [Ix,mul_assoc]

theorem norm_vel_form (F : X M [×0]→L[ℝ] ℝ [×1]→L[ℝ] K)
    (hB : 0 ≤ B) (h : ‖F 0 (fun _ => 1)‖ ≤ B) : ‖F‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro m
  rw [Subsingleton.elim m 0]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro n
  have he : n = fun i => n i • (1 : ℝ) := by simp
  conv_lhs => rw [he]
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul,norm_prod,mul_comm]
  exact mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem jet_velocity (v : Fn M K) (ht : 0 < T) (p : X M × ℝ) (hp : p ∈ slab M T) :
    jetAt M T 0 1 v p 0 (fun _ => 1) = velocity (M := M) v T p := by
  rw [jetAt,mixed,iteratedFDerivWithin_zero_apply,iteratedFDerivWithin_one_apply
    (uniqueDiffOn_Icc ht _ hp.2)]
  rfl

theorem velocity_jet_bound {v : Fn M K} (ht : 0 < T)
    (h : Bound M T α B (velocity (M := M) v T)) :
    Bound M T α B (jetAt M T 0 1 v) := by
  refine ⟨h.pos,fun p hp => norm_vel_form (M := M) _ h.pos ?_,fun p hp q hq =>
    norm_vel_form (M := M) _ (mul_nonneg h.pos (Real.rpow_nonneg (distance_nonneg p q) _)) ?_⟩
  · rw [jet_velocity v ht p hp]
    exact h.norm p hp
  · simp only [sub_apply,jet_velocity v ht p hp,jet_velocity v ht q hq]
    exact h.diff p hp q hq

theorem hess_jet_bound {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hB : 0 ≤ B) (h : ∀ i j, Bound M T α B (secondEntry (M := M) v i j)) :
    Bound M T α ((M.dim : ℝ)^2 * B) (jetAt M T 2 0 v) := by
  have he (i : Fin 2 → Ix M) (p : X M × ℝ) (hp : p ∈ slab M T) :
      jetAt M T 2 0 v p (fun k => Pi.single (i k) 1) 0 =
        secondEntry (M := M) v (i 0) (i 1) p := by
    rw [← mixed_d2 hv (i 0) (i 1) p hp.2]
    have he' : (fun k => (Pi.single (i k) 1 : X M)) =
        ![Pi.single (i 0) 1, Pi.single (i 1) 1] := by funext k; fin_cases k <;> rfl
    rw [he']
  refine ⟨by positivity,fun p hp => components_norm (M := M) _ hB ?_,?_⟩
  · intro i
    rw [he i p hp]
    exact (h _ _).norm p hp
  · intro p hp q hq
    rw [mul_assoc]
    apply components_norm (M := M) _ (mul_nonneg hB (Real.rpow_nonneg (distance_nonneg p q) _))
    intro i
    simp only [sub_apply,he i p hp,he i q hq]
    exact (h _ _).diff p hp q hq

theorem first_form {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (i : Fin 1 → Ix M) (p : X M × ℝ) (hp : p ∈ slab M T) :
    jetAt M T 1 0 v p (fun k => Pi.single (i k) 1) 0 = firstEntry M v (i 0) p := by
  rw [← mixed_d1 hv (i 0) p hp.2]
  have he : (fun k => (Pi.single (i k) 1 : X M)) = ![Pi.single (i 0) 1] := by
    funext k; fin_cases k; rfl
  rw [he]

theorem first_cost {v : Fn M K} (hv : Regular (M := M) univ (Icc 0 T) 2 v)
    (hs : ∀ i j, Bound M T α B (secondEntry (M := M) v i j))
    (hd : Bound M T α B (velocity (M := M) v T)) :
    timeCost M T α (jetAt M T 1 0 v) ≤ ENNReal.ofReal (M.dim * (2*B)) := by
  have hB := hd.pos
  refine iSup_le fun x => iSup_le fun t => iSup_le fun ht =>
    iSup_le fun u => iSup_le fun hu => iSup_le fun htu => ENNReal.ofReal_le_ofReal ?_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr htu)) _)).mpr
  rw [mul_assoc, ← pow_one (M.dim : ℝ)]
  apply components_norm (M := M) _ (by positivity)
  intro i
  simp only [sub_apply,first_form hv i (x,t) ⟨mem_univ _,ht⟩,first_form hv i (x,u) ⟨mem_univ _,hu⟩]
  exact gradient_time hv hs hd x (i 0) ht hu

theorem lower_costs {v f : Fn M K} {T₀ : ℝ} (ht : T ∈ Ioc 0 T₀) (ha : 0 < α)
    (hv : data (M := M) α T v f)
    (hs : ∀ i j, Bound M T α B (secondEntry (M := M) v i j))
    (hd : Bound M T α B (velocity (M := M) v T)) :
    let R := inputCost M T α v f
    supCost (M := M) (slab M T) (jetAt M T 0 0 v) ≤ ENNReal.ofReal (B*T₀ + R) ∧
    supCost (M := M) (slab M T) (jetAt M T 1 0 v) ≤
      ENNReal.ofReal (M.dim * (2*B*T₀^((1+α)/2) + R)) := by
  intro R
  obtain ⟨h0,h1,_⟩ := cost_components hv.2.2.2 (trace_regular hv.2.1 ht.1)
  have hB := hd.pos
  have hR : 0 ≤ R := input_nonneg v f
  have h0T : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.le⟩
  have h0T' := ht.1.trans_le ht.2
  have htr : (cost M T 2 α (trace M v)).toReal ≤ R :=
    le_add_of_nonneg_left ENNReal.toReal_nonneg
  constructor
  · apply sup_le
    rintro ⟨x,t⟩ hp
    have ht' : t ∈ Icc 0 T := hp.2
    have hm := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (time_has_deriv hv.2.1 x) (fun s hs' => hd.norm (x,s) ⟨mem_univ _,hs'⟩) h0T ht'
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht'.1] at hm
    simp only [jetAt,mixed,norm_iteratedFDerivWithin_zero]
    exact (norm_le_norm_sub_add (v (x,t)) (v (x,0))).trans (add_le_add
      (hm.trans (mul_le_mul_of_nonneg_left (ht'.2.trans ht.2) hB))
      ((h0 (x,0) ⟨mem_univ _,h0T⟩).trans htr))
  · apply sup_le
    rintro ⟨x,t⟩ hp
    have ht' : t ∈ Icc 0 T := hp.2
    rw [← pow_one (M.dim : ℝ)]
    apply components_norm (M := M) _ (by positivity)
    intro i
    rw [first_form hv.2.1 i _ hp]
    have hm := gradient_time hv.2.1 hs hd x (i 0) ht' h0T
    rw [sub_zero,abs_of_nonneg ht'.1] at hm
    exact (norm_le_norm_sub_add _ (firstEntry M v (i 0) (x,0))).trans (add_le_add
      (hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.1
        (ht'.2.trans ht.2) (by positivity)) (by positivity)))
      ((h1 (i 0) (x,0) ⟨mem_univ _,h0T⟩).trans htr))

def fullCost (M : Manifold) (T₀ α D : ℝ) :=
  (D*T₀ + 1) +
  (M.dim * (2*D*T₀^((1+α)/2) + 1) + M.dim * (2*D)) +
  ((M.dim : ℝ)^2 * D + (M.dim : ℝ)^2 * D) +
  (D + D)

theorem flat_estimate : estimate := by
  intro N V _ α l L T₀ ha ha1 hl hlL ht₀
  obtain ⟨D,hD,h⟩ := derivative_estimate N V (T₀ := T₀) ha ha1 hl hlL
  refine ⟨fullCost N T₀ α D,by unfold fullCost; positivity,?_⟩
  intro T ht A hA v f hd he
  obtain ⟨hs,hv⟩ := h T ht A hA v f hd he
  let R := inputCost N T α v f
  let B := D*R
  have hR : 0 ≤ R := input_nonneg v f
  have hB : 0 ≤ B := mul_nonneg hD hR
  have hh := hess_jet_bound hd.2.1 hB hs
  have ht' := velocity_jet_bound ht.1 hv
  obtain ⟨h0,h1⟩ := lower_costs ht ha hd hs hv
  have htime := first_cost hd.2.1 hs hv
  have hinput : cost N T 0 α f + cost N T 2 α (trace N v) = ENNReal.ofReal R := by
    unfold R inputCost
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hd.2.2.1.ne, ENNReal.ofReal_toReal (show cost N T 2 α (trace N v) ≠ ⊤ from hd.2.2.2.ne)]
  change cost N T 2 α v ≤ ENNReal.ofReal (fullCost N T₀ α D) *
    (cost N T 0 α f + cost N T 2 α (trace N v))
  rw [cost_two,hinput,← ENNReal.ofReal_mul (by unfold fullCost; positivity)]
  refine (add_le_add (add_le_add (add_le_add h0 (add_le_add h1 htime))
    (add_le_add (sup_le hh.norm) hh.semi))
    (add_le_add (sup_le ht'.norm) ht'.semi)).trans_eq ?_
  change ENNReal.ofReal (B*T₀+R) +
    (ENNReal.ofReal (N.dim*(2*B*T₀^((1+α)/2)+R)) + ENNReal.ofReal (N.dim*(2*B))) +
    (ENNReal.ofReal ((N.dim : ℝ)^2*B) + ENNReal.ofReal ((N.dim : ℝ)^2*B)) +
    (ENNReal.ofReal B + ENNReal.ofReal B) = _
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold B fullCost
  ring

end IndexGeometry.GEO12.Flat
