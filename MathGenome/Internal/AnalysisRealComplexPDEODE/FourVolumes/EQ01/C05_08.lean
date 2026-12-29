import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletEmbedding
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
noncomputable section
namespace FourVolumes.EQ01.Wave
open Time
open private pair_increments primitive_inc int_time from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {T : {t : ℝ // 0 < t}}

private def prim (g : ℝ → X) (t : ℝ) := ∫ r in (0 : ℝ)..t, g r

private lemma zero_initial {u g : ℝ → X} (hu : Integrable u (timeMeasure T))
    (hg : Integrable g (timeMeasure T)) (hd : HasTimeDeriv T u g) (hz : ZeroTrace T u) :
    u =ᵐ[timeMeasure T] prim g := by
  obtain ⟨U, hc, he, h0⟩ := hz
  obtain ⟨c, e, _, _, uniq⟩ := primitiveRepresentative T u g hu hg hd
  have h := uniq U hc he (left_mem_Icc.mpr T.property.le)
  have hc0 : c = 0 := by simpa [h0] using h.symm
  subst c
  simp only [zero_add] at e
  exact e

private lemma square (B : X →L[ℝ] X →L[ℝ] ℝ) (sym : ∀ x y, B x y = B y x)
    {g : ℝ → X} (hg : Integrable g (timeMeasure T)) {t : ℝ} (ht : t ∈ Icc 0 T.val) :
    B (prim g t) (prim g t) = 2 * ∫ r in Ioc 0 t, B (prim g r) (g r) := by
  have gi := int_time hg
  have gt := gi.1.mono_set (Ioc_subset_Ioc le_rfl ht.2)
  have inc : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, x ≤ y →
      prim g y - prim g x = ∫ r in Ioc x y, g r :=
    fun x hx y hy => primitive_inc gi x ⟨hx.1, hx.2.trans ht.2⟩ y ⟨hy.1, hy.2.trans ht.2⟩
  have e := (pair_increments B ht.1 gt gt (u := prim g) (v := prim g) inc inc).2.2
  have e0 : prim g 0 = 0 := by simp [prim]
  rw [e0, map_zero, sub_zero,
    show (fun r => B (g r) (prim g r)) = (fun r => B (prim g r) (g r)) from
      funext fun r => sym _ _, ← two_mul] at e
  exact e

private lemma on_prefix {P : ℝ → Prop} (h : ∀ᵐ r ∂timeMeasure T, P r)
    {t : ℝ} (ht : t ≤ T.val) : ∀ᵐ r ∂volume.restrict (Ioc 0 t), P r := by
  change ∀ᵐ r ∂volume.restrict (Ioo 0 T.val), P r at h
  rw [restrict_Ioo_eq_restrict_Ioc] at h
  exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) h

private lemma integrate_eq (A : X →L[ℝ] X →L[ℝ] ℝ) {w : ℝ → X}
    {a : ℝ → X →L[ℝ] ℝ} (hw : Integrable w (timeMeasure T))
    (he : a =ᵐ[timeMeasure T] fun t => -A (w t)) {t : ℝ} (ht : t ∈ Icc 0 T.val) :
    prim a t = -A (prim w t) := by
  unfold prim
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_congr_ae (on_prefix he ht.2), integral_neg,
    A.integral_comp_comm ((int_time hw).1.mono_set (Ioc_subset_Ioc le_rfl ht.2))]

open Spatial.Spec
variable {n : ℕ} (Ω : Domain n)

private def partialMap (j : Fin n) : H10 ℝ Ω →L[ℝ] Spatial.Spec.Lp ℝ Ω 2 :=
  (PiLp.proj 2 _ (⟨{j}, by simp⟩ : P102.U4.SobolevIndex n 1)).comp
    ((P201Specs.hilbertSubmodule ℝ Ω 1).subtypeL.comp
      (P201Specs.hZeroSubmodule ℝ Ω).subtypeL)


/-- After one time integration the pivot velocity equals minus the
Dirichlet operator applied to the primitive of the displacement. -/
private lemma energy {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (i : X →L[ℝ] Y) (J : Y →L[ℝ] X →L[ℝ] ℝ)
    (pivot : ∀ y x, J y x = inner ℝ y (i x))
    (A : X →L[ℝ] X →L[ℝ] ℝ) (sym : ∀ x y, A x y = A y x) (pos : ∀ x, 0 ≤ A x x)
    {w : ℝ → X} {v : ℝ → Y} {a : ℝ → X →L[ℝ] ℝ}
    (hw : Integrable w (timeMeasure T)) (hv : Integrable v (timeMeasure T))
    (ha : Integrable a (timeMeasure T))
    (dw : HasTimeDeriv T (fun t => i (w t)) v)
    (dv : HasTimeDeriv T (fun t => J (v t)) a)
    (he : a =ᵐ[timeMeasure T] fun t => -A (w t))
    (zw : ZeroTrace T (fun t => i (w t))) (zv : ZeroTrace T (fun t => J (v t))) :
    (fun t => i (w t)) =ᵐ[timeMeasure T] 0 := by
  have ew := zero_initial (i.integrable_comp hw) hv dw zw
  have ev := zero_initial (J.integrable_comp hv) ha dv zv
  have mem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T.val :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht
  have cancel : (fun r => inner ℝ (prim v r) (v r)) =ᵐ[timeMeasure T]
      fun r => -A (prim w r) (w r) := by
    filter_upwards [mem, ew, ev] with r hr er vr
    change i (w r) = prim v r at er
    change J (v r) = prim a r at vr
    rw [← er, real_inner_comm, ← pivot, vr, integrate_eq A hw he hr]
    rfl
  filter_upwards [mem, ew] with t ht et
  change i (w t) = 0
  rw [et]
  have e : inner ℝ (prim v t) (prim v t) =
      2 * ∫ r in Ioc 0 t, inner ℝ (prim v r) (v r) :=
    square (innerSL ℝ) (fun x y => real_inner_comm y x) hv ht
  rw [integral_congr_ae (on_prefix cancel ht.2), integral_neg, mul_neg,
    ← square A sym hw ht] at e
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  exact le_antisymm (e.trans_le (neg_nonpos.mpr (pos _))) real_inner_self_nonneg

private def gram {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (D : Fin n → X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] ℝ :=
  ∑ j : Fin n, ((ContinuousLinearMap.compL ℝ X Y ℝ).flip
    (D j)).comp ((innerSL ℝ).comp (D j))

omit [CompleteSpace X] in
private lemma gram_apply {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (D : Fin n → X →L[ℝ] Y) (x y : X) :
    gram D x y = ∑ j : Fin n, inner ℝ (D j x) (D j y) := by
  unfold gram
  rw [sum_apply, sum_apply]
  rfl

private lemma energy_sum {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (i : X →L[ℝ] Y) (J : Y →L[ℝ] X →L[ℝ] ℝ)
    (pivot : ∀ y x, J y x = inner ℝ y (i x))
    (D : Fin n → X →L[ℝ] Y)
    {w : ℝ → X} {v : ℝ → Y} {a : ℝ → X →L[ℝ] ℝ}
    [IsFiniteMeasure (timeMeasure T)] (hw : MemLp w 2 (timeMeasure T)) (hv : MemLp v 2 (timeMeasure T))
    (ha : MemLp a 2 (timeMeasure T))
    (dw : HasTimeDeriv T (fun t => i (w t)) v)
    (dv : HasTimeDeriv T (fun t => J (v t)) a)
    (he : ∀ᵐ t ∂timeMeasure T, ∀ z : X, a t z + (∑ j, inner ℝ (D j (w t)) (D j z)) = 0)
    (zw : ZeroTrace T (fun t => i (w t))) (zv : ZeroTrace T (fun t => J (v t))) :
    (fun t => i (w t)) =ᵐ[timeMeasure T] 0 := by
  have sym : ∀ x y, gram D x y = gram D y x := by
    intro x y
    rw [gram_apply, gram_apply]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  have pos : ∀ x, 0 ≤ gram D x x := by
    intro x
    rw [gram_apply]
    exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have eq : a =ᵐ[timeMeasure T] fun t => -gram D (w t) := by
    filter_upwards [he] with t ht
    apply ContinuousLinearMap.ext
    intro z
    change a t z = -(gram D (w t) z)
    rw [gram_apply]
    exact eq_neg_of_add_eq_zero_left (ht z)
  exact energy i J pivot (gram D) sym pos (hw.integrable (by norm_num)) (hv.integrable (by norm_num))
    (ha.integrable (by norm_num)) dw dv eq zw zv

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem uniqueness : uniquenessStatement := by
  intro n Ω _ T w v a hw hv ha dw dv he zw zv
  let : IsFiniteMeasure (Time.timeMeasure T) := by
    change IsFiniteMeasure (volume.restrict (Ioo 0 T.val))
    infer_instance
  have h := @energy_sum (H10 ℝ Ω) inferInstance inferInstance inferInstance T n
    (Spatial.Spec.Lp ℝ Ω 2) inferInstance inferInstance inferInstance
    (P201.hZeroUnderlying Ω) (P201.pivot Ω) (fun _ _ => rfl)
    (partialMap Ω) w v a (by exact this) hw hv ha dw dv he zw zv
  filter_upwards [h] with t ht
  apply (DirichletEmbedding.embedding ℝ Ω).2.2.2.2.1
  exact ht.trans (map_zero (P201.hZeroUnderlying Ω)).symm

end FourVolumes.EQ01.Wave
