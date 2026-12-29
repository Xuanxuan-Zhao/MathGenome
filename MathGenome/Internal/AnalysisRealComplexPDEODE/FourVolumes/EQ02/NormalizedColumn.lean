import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LevinsonOperator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter MeasureTheory Topology
namespace FourVolumes.EQ02.Levinson
open private integrand bounds from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LevinsonOperator
variable {n : ℕ} {a C T : ℝ} {L : Fin n → ℝ → ℂ}
  {R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))} {k : Fin n} {S : Set (Fin n)}

private def phase (L : Fin n → ℝ → ℂ) (k j : Fin n) (a t : ℝ) :=
  ∫ x in a..t, L j x - L k x

private theorem phase_int (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (k j : Fin n) {t : ℝ} (ht : a ≤ t) :
    IntervalIntegrable (fun x => L j x - L k x) volume a t :=
  ContinuousOn.intervalIntegrable (((hL j).sub (hL k)).mono (by
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))

private theorem factor (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (k j : Fin n) {t u : ℝ} (ht : a ≤ t) (hu : a ≤ u) :
    kernel L k j t u = Complex.exp (phase L k j a t) * Complex.exp (-phase L k j a u) := by
  unfold kernel phase
  rw [← Complex.exp_add, ← sub_eq_add_neg,
    intervalIntegral.integral_interval_sub_left (phase_int hL k j ht) (phase_int hL k j hu)]

private theorem regular {x v : ℝ → ℂ} (h : PrimitiveOn (Ici T) x v) :
    LocallyACOn (Ici T) x ∧ ∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt x (v t) t := by
  refine ⟨(ACVector.primitive_local h (Subset.rfl)).2, ?_⟩
  have sub : Ici T ⊆ ⋃ m : ℕ, uIcc T (T + m) := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (t - T)
    exact mem_iUnion.mpr ⟨m, Icc_subset_uIcc ⟨ht, by linarith⟩⟩
  apply ae_restrict_of_ae_restrict_of_subset sub
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro m
  have hm : T ≤ T + (m : ℝ) := by simp
  exact (ACVector.ac_of_primitive (x := x) (h T self_mem_Ici _ hm).1
    (fun t ht => (h T self_mem_Ici t (by rw [uIcc_of_le hm] at ht; exact ht.1)).2)).2

private theorem recover {p d x r : ℝ → ℂ}
    (hp : PrimitiveOn (Ici T) p d)
    (hx : PrimitiveOn (Ici T) (fun t => Complex.exp (-p t) * x t)
      (fun t => Complex.exp (-p t) * r t)) :
    LocallyACOn (Ici T) x ∧
      ∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt x (d t * x t + r t) t := by
  obtain ⟨ha, hd⟩ := regular hp
  obtain ⟨hb, he⟩ := regular hx
  have eq : (fun t => Complex.exp (p t) * (Complex.exp (-p t) * x t)) = x := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  constructor
  · intro u v huv
    rw [← eq]
    exact ACRules.bilinearAC (ContinuousLinearMap.mul ℝ ℂ)
      (ACRules.smoothComp (g := Complex.exp) (ha u v huv)
        (fun _ _ => Complex.contDiff_exp.contDiffAt)) (hb u v huv)
  filter_upwards [hd, he] with t ht hu
  have H := ht.cexp.mul hu
  change HasDerivAt (fun s => Complex.exp (p s) * (Complex.exp (-p s) * x s)) _ t at H
  rw [eq] at H
  convert H using 1
  rw [mul_right_comm (Complex.exp (p t)) (d t), ← mul_assoc (Complex.exp (p t)),
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    ← mul_assoc (Complex.exp (p t)), ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul, mul_comm (d t)]

private theorem fixed_value (z : Column n T)
    (hz : ∀ t j, z t j = entry L R k S z t j) (j : Fin n) (t : ℝ) (ht : T ≤ t) :
    value z t j = (if j = k then (1 : ℂ) else 0) +
      ∫ u in Ici T, integrand L R k S z j ⟨t, ht⟩ u := by
  have h : (⟨max T t, le_max_left T t⟩ : Ici T) = ⟨t, ht⟩ := Subtype.ext (max_eq_right ht)
  unfold value
  rw [h]
  exact hz _ _

private theorem split_weight (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (k j : Fin n) (S : Set (Fin n)) {t u : ℝ}
    (hu : T < u) (hne : u ≠ t) (ht : T ≤ t) :
    Complex.exp (-phase L k j a t) * weight L k S j t u -
      Complex.exp (-phase L k j a T) * weight L k S j T u =
      if u ∈ Ioc T t then Complex.exp (-phase L k j a u) else 0 := by
  have H (s : ℝ) (hs : a ≤ s) :
      Complex.exp (-phase L k j a s) * kernel L k j s u = Complex.exp (-phase L k j a u) := by
    rw [factor hL k j hs (hT.trans hu.le), ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  rcases lt_or_gt_of_ne hne with h|h <;> by_cases hj : j ∈ S <;>
    simp [weight, hj, hu.le, hu.not_ge, h.le, h.not_ge, hu, H T hT, H t (hT.trans ht)]

private theorem split_integral {f g v : ℝ → ℂ} {t : ℝ} (ht : T ≤ t)
    (hf : IntegrableOn f (Ici T)) (hg : IntegrableOn g (Ici T))
    (he : ∀ u, T < u → u ≠ t → f u - g u = (Ioc T t).indicator v u) :
    IntervalIntegrable v volume T t ∧
    (∫ u in Ici T, f u) - (∫ u in Ici T, g u) = ∫ u in T..t, v u := by
  have eq : (fun u => f u - g u) =ᵐ[volume.restrict (Ici T)] (Ioc T t).indicator v := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, (volume.restrict (Ici T)).ae_ne T,
      (volume.restrict (Ici T)).ae_ne t] with u hu hu' ht'
    exact he u (lt_of_le_of_ne hu (Ne.symm hu')) ht'
  have sub : Ioc T t ⊆ Ici T := fun _ h => h.1.le
  constructor
  · have hi := (integrable_indicator_iff measurableSet_Ioc).mp ((hf.integrable.sub hg).congr eq)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, IntegrableOn,
      ← Measure.restrict_restrict_of_subset sub]
  rw [← integral_sub hf hg, integral_congr_ae eq, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset sub, intervalIntegral.integral_of_le ht]

private theorem transformed (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (hR : IntegrableOn R (Ici T)) (hs : Separation L k a C S)
    (z : Column n T) (hz : ∀ t j, z t j = entry L R k S z t j) (j : Fin n) :
    PrimitiveOn (Ici T) (fun t => Complex.exp (-phase L k j a t) * value z t j)
      (fun t => Complex.exp (-phase L k j a t) * (R t (value z t)) j) := by
  let E := fun t => Complex.exp (-phase L k j a t)
  let F := fun (t : Ici T) (u : ℝ) => E t * integrand L R k S z j t u
  let v := fun t => E t * (R t (value z t)) j
  have hi (t : Ici T) : IntegrableOn (F t) (Ici T) :=
    ((bounds hL hT hR hs z j).2 t).1.integrable.const_mul _
  have hf (t : ℝ) (ht : T ≤ t) : E t * value z t j =
      (if j = k then (1 : ℂ) else 0) + ∫ u in Ici T, F ⟨t, ht⟩ u := by
    rw [fixed_value z hz j t ht, mul_add]
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    by_cases h : j = k <;> simp [h, E, phase]
  apply ACVector.primitive_rebase (s := T) self_mem_Ici
  intro t ht
  have H := split_integral (v := v) (show T ≤ t from ht)
    (hi ⟨t, ht⟩) (hi ⟨T, self_mem_Ici⟩) (by
      intro u hu hne
      dsimp only [F, E, integrand]
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, split_weight hL hT k j S hu hne ht]
      by_cases h : u ∈ Ioc T t <;> simp [h, indicator, v, E])
  refine ⟨H.1, ?_⟩
  change E t * value z t j = E T * value z T j + ∫ u in T..t, v u
  rw [hf t ht, hf T le_rfl, ← H.2, add_assoc, add_sub_cancel]

private theorem weight_limit (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hs : Separation L k a C S) (j : Fin n) {u : ℝ} (hu : a ≤ u) :
    Tendsto (fun t => weight L k S j t u) atTop (𝓝 0) := by
  by_cases hj : j ∈ S
  · have hp : Tendsto (fun t => Complex.exp (phase L k j a t)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply (Real.tendsto_exp_atBot.comp ((hs j).1 hj).1).congr'
      filter_upwards [eventually_ge_atTop a] with t ht
      rw [Complex.norm_exp]
      exact congrArg Real.exp (intervalIntegral.intervalIntegral_re (phase_int hL k j ht))
    have h := hp.mul_const (Complex.exp (-phase L k j a u))
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop u] with t ht
    simp [weight, hj, ht, factor hL k j (hu.trans ht) hu]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop u] with t ht
    simp [weight, hj, ht.not_ge]

private theorem column_limit (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (hR : IntegrableOn R (Ici T)) (hs : Separation L k a C S)
    (z : Column n T) (hz : ∀ t j, z t j = entry L R k S z t j) :
    Tendsto (value z) atTop (𝓝 (fun j => if j = k then 1 else 0)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  let F := fun t u => weight L k S j t u * (R u (value z u)) j
  have lim : Tendsto (fun t => ∫ u in Ici T, F t u) atTop (𝓝 (∫ _u in Ici T, (0 : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp C * (‖R u‖ * ‖z‖))
    · filter_upwards [eventually_ge_atTop T] with t ht
      exact ((bounds hL hT hR hs z j).2 ⟨t, ht⟩).1.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop T] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      unfold F
      rw [norm_mul]
      exact mul_le_mul (weight_bound hL hs j (hT.trans ht) (hT.trans hu))
        ((norm_le_pi_norm _ j).trans (((R u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm _) (norm_nonneg _))))
        (norm_nonneg _) (Real.exp_pos _).le
    · exact (hR.norm.mul_const _).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      simpa only [zero_mul] using (weight_limit hL hs j (hT.trans hu)).mul_const
        ((R u (value z u)) j)
  rw [integral_zero] at lim
  have H := lim.const_add (if j = k then (1 : ℂ) else 0)
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (fixed_value z hz j t ht).symm

theorem row_regular (hL : ∀ i, ContinuousOn (L i) (Ici a))
    (hT : a ≤ T) (hR : IntegrableOn R (Ici T)) (hs : Separation L k a C S)
    (z : Column n T) (hz : ∀ t j, z t j = entry L R k S z t j) (j : Fin n) :
    LocallyACOn (Ici T) (fun t => value z t j) ∧
      ∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt (fun s => value z s j)
        ((L j t - L k t) * value z t j + (R t (value z t)) j) t := by
  have hp : PrimitiveOn (Ici a) (phase L k j a) (fun t => L j t - L k t) := by
    apply ACVector.primitive_rebase (s := a) self_mem_Ici
    intro t ht
    exact ⟨phase_int hL k j ht, by simp [phase]⟩
  exact recover (ACVector.primitive_local hp (Ici_subset_Ici.mpr hT)).1
    (transformed hL hT hR hs z hz j)

end FourVolumes.EQ02.Levinson

open FourVolumes.EQ02 FourVolumes.EQ02.Levinson
theorem FourVolumes.EQ02.normalizedColumn
    {n : ℕ} (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (a C : ℝ) (S : Set (Fin n)) (_hC : 0 ≤ C)
    (hL : ∀ j, ContinuousOn (L j) (Ici a)) (hR : IntegrableOn R (Ici a))
    (hs : Separation L k a C S) (T : ℝ) (hT : a ≤ T) (z : Column n T)
    (hz : ∀ t j, z t j = entry L R k S z t j) :
    LocallyACOn (Ici T) (value z) ∧
    (∀ᵐ t ∂volume.restrict (Ici T), HasDerivAt (value z)
      (fun j => (L j t - L k t) * value z t j + (R t (value z t)) j) t) ∧
    Tendsto (value z) atTop (𝓝 (fun j => if j = k then 1 else 0)) := by
  have hr := hR.mono_set (Ici_subset_Ici.mpr hT)
  have H := row_regular hL hT hr hs z hz
  refine ⟨?_, ?_, column_limit hL hT hr hs z hz⟩
  · intro u v huv
    exact (ACVector.ac_coordinates (LinearEquiv.refl ℝ (Fin n → ℂ))).mpr
      (fun j => (H j).1 u v huv)
  · filter_upwards [ae_all_iff.mpr (fun j => (H j).2)] with t ht
    exact hasDerivAt_pi.mpr ht
