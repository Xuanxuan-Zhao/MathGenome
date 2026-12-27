import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripUpper
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripArrays
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales Filter Topology
open scoped ENNReal
open Complex.HadamardThreeLines
namespace JointAnalysis.AN11.StripUpper
variable {V X Y : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ V X Y)

private def incl (L : X →ₗ[ℂ] WithLp 1 (X × Y))
    (h : ∀ x, ‖L x‖ ≤ ‖x‖) : X →L[ℂ] C.StripSum :=
  (LinearMap.ker C.sumMap).mkQL.comp (L.mkContinuous 1 (by simpa))

private def i₀ : X →L[ℂ] C.StripSum :=
  incl C ((WithLp.linearEquiv 1 ℂ (X × Y)).symm.toLinearMap.comp (LinearMap.inl ..))
    (fun x => by
      change ‖WithLp.toLp 1 (x,(0:Y))‖ ≤ _
      simp)

private def i₁ : Y →L[ℂ] C.StripSum :=
  (LinearMap.ker C.sumMap).mkQL.comp
    (((WithLp.linearEquiv 1 ℂ (X × Y)).symm.toLinearMap.comp (LinearMap.inr ..)).mkContinuous 1
      (fun y => by
        change ‖WithLp.toLp 1 ((0:X),y)‖ ≤ _
        simp))

private lemma val₀ (x : X) : C.sumValue (i₀ C x) = C.left x := by
  exact (C.sumValue_mk (WithLp.toLp 1 (x,(0:Y)))).trans (by simp)
private lemma val₁ (y : Y) : C.sumValue (i₁ C y) = C.right y := by
  exact (C.sumValue_mk (WithLp.toLp 1 ((0:X),y))).trans (by simp)

theorem strip_le (F : C.Strip) (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖F.map z‖ ≤ C.boundaryNorm F := by
  have hd : DiffContOnCl ℂ F.map (verticalStrip 0 1) := by
    refine ⟨F.holo, ?_⟩
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    exact F.cont
  have h : z.re ∈ Set.Icc (0:ℝ) 1 := hz
  refine (norm_le_interp_of_mem_verticalClosedStrip₀₁' F.map
    (a := C.boundaryNorm F) (b := C.boundaryNorm F) hz hd F.bounded ?_ ?_).trans ?_
  · intro w hw
    change w.re = 0 at hw
    have e : w = w.im * Complex.I := by apply Complex.ext <;> simp [hw]
    rw [e, C.sumValue_injective ((F.eq₀ _).trans (val₀ C _).symm)]
    refine le_trans (Submodule.Quotient.norm_mk_le (LinearMap.ker C.sumMap)
      (WithLp.toLp 1 (F.trace₀ w.im,(0:Y)))) ?_
    simpa [WithLp.prod_norm_eq_of_L1] using C.trace₀_le_boundaryNorm F w.im
  · intro w hw
    change w.re = 1 at hw
    have e : w = 1 + w.im * Complex.I := by apply Complex.ext <;> simp [hw]
    rw [e, C.sumValue_injective ((F.eq₁ _).trans (val₁ C _).symm)]
    refine le_trans (Submodule.Quotient.norm_mk_le (LinearMap.ker C.sumMap)
      (WithLp.toLp 1 ((0:X),F.trace₁ w.im))) ?_
    simpa [WithLp.prod_norm_eq_of_L1] using C.trace₁_le_boundaryNorm F w.im
  · rw [← Real.rpow_add_of_nonneg (C.boundaryNorm_nonneg F) (sub_nonneg.mpr h.2) h.1,
      sub_add_cancel,Real.rpow_one]

private lemma series_bound {Z : Type} [NormedAddCommGroup Z] {a : ℕ → ℝ}
    (ha : Summable a) {g : ℕ → Z} (hg : ∀ i, ‖g i‖ ≤ a i) :
    ‖∑' i, g i‖ ≤ ∑' i, a i :=
  (norm_tsum_le_tsum_norm (ha.of_nonneg_of_le (fun _ => norm_nonneg _) hg)).trans
    ((ha.of_nonneg_of_le (fun _ => norm_nonneg _) hg).tsum_le_tsum hg ha)

section Series
variable [CompleteSpace X] [CompleteSpace Y]

theorem sumStrips (G : ℕ → C.Strip) {a : ℕ → ℝ}
    (ha : Summable a) (hb : ∀ i, C.boundaryNorm (G i) ≤ a i) :
    ∃ F : C.Strip, C.boundaryNorm F ≤ ∑' i, a i ∧
      ∀ z ∈ verticalClosedStrip 0 1, HasSum (fun i => (G i).map z) (F.map z) := by
  have h i z hz := (strip_le C (G i) z hz).trans (hb i)
  have l i t := (C.trace₀_le_boundaryNorm (G i) t).trans (hb i)
  have r i t := (C.trace₁_le_boundaryNorm (G i) t).trans (hb i)
  have bl t := series_bound ha (fun i => l i t)
  have br t := series_bound ha (fun i => r i t)
  refine ⟨{ map := fun z => ∑' i, (G i).map z
            cont := continuousOn_tsum (fun i => (G i).cont) ha h
            bounded := ?_
            holo := Complex.differentiableOn_tsum_of_summable_norm ha
              (fun i => (G i).holo) (isOpen_Ioo.preimage Complex.continuous_re)
              (fun i z hz => h i z (Set.Ioo_subset_Icc_self hz))
            trace₀ := fun t => ∑' i, (G i).trace₀ t
            trace₁ := fun t => ∑' i, (G i).trace₁ t
            cont₀ := continuous_tsum (fun i => (G i).cont₀) ha l
            cont₁ := continuous_tsum (fun i => (G i).cont₁) ha r
            bounded₀ := ⟨_, Set.forall_mem_range.mpr bl⟩
            bounded₁ := ⟨_, Set.forall_mem_range.mpr br⟩
            eq₀ := ?_
            eq₁ := ?_ }, max_le (ciSup_le bl) (ciSup_le br),
          fun z hz => (Summable.of_norm_bounded ha (fun i => h i z hz)).hasSum⟩
  · use ∑' i, a i
    rintro _ ⟨z,hz,rfl⟩
    exact series_bound ha (fun i => h i z hz)
  · intro t
    rw [← val₀ C, (i₀ C).map_tsum (Summable.of_norm_bounded ha (fun i => l i t))]
    congr 1
    exact tsum_congr fun i => C.sumValue_injective (((G i).eq₀ t).trans (val₀ C _).symm)
  · intro t
    rw [← val₁ C, (i₁ C).map_tsum (Summable.of_norm_bounded ha (fun i => r i t))]
    congr 1
    exact tsum_congr fun i => C.sumValue_injective (((G i).eq₁ t).trans (val₁ C _).symm)

end Series
section Density
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞}

private lemma dct (hp : 0 < p) (ht : p < ∞) {g : α → ℝ≥0∞}
    {v : ℕ → α → ℝ≥0∞} (hg : eLpNorm g p μ < ∞)
    (hv : ∀ n, Measurable (v n)) (hle : ∀ n x, v n x ≤ g x)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (v n) p μ) atTop (𝓝 0) := by
  have hr := ENNReal.toReal_pos hp.ne' ht.ne
  have hi := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp.ne' ht.ne hg
  simp only [enorm_eq_self] at hi
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x => v n x ^ p.toReal) (f := fun _ => (0:ℝ≥0∞) ^ p.toReal)
    (fun x => g x ^ p.toReal) (fun n => (hv n).pow_const _)
    (fun n => ae_of_all _ fun x => ENNReal.rpow_le_rpow (hle n x) hr.le) hi.ne
    (hc.mono fun x hx => hx.ennrpow_const _)
  simp_rw [fun n => eLpNorm_eq_eLpNorm' (μ := μ) hp.ne' ht.ne (hv n).aestronglyMeasurable,
    eLpNorm', enorm_eq_self]
  simpa [ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)]
    using h.ennrpow_const (1 / p.toReal)

private lemma rowMeas [SFinite ν] (hp : 0 < p) (ht : p < ∞)
    {g : α → β → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x => eLpNorm (g x) p ν) := by
  have hm (x : α) : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
  simp_rw [fun x => eLpNorm_eq_eLpNorm' (μ := ν) hp.ne' ht.ne (hm x).aestronglyMeasurable,
    eLpNorm', enorm_eq_self]
  exact (Measurable.lintegral_prod_right (f := fun x y => g x y ^ p.toReal)
    (hg.pow_const _)).pow_const _

private lemma twice [SFinite ν] (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞)
    {g : α → β → ℝ≥0∞} {v : ℕ → α → β → ℝ≥0∞}
    (mg : Measurable (Function.uncurry g)) (mv : ∀ n, Measurable (Function.uncurry (v n)))
    (hg : eLpNorm (fun x => eLpNorm (g x) p ν) q μ < ∞)
    (hle : ∀ n x y, v n x y ≤ g x y)
    (hc : ∀ x y, Tendsto (fun n => v n x y) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => eLpNorm (v n x) p ν) q μ) atTop (𝓝 0) := by
  have hm (n x) : Measurable (v n x) := (mv n).comp (measurable_const.prodMk measurable_id)
  refine dct hq hu hg (fun n => rowMeas hp ht (mv n)) (fun n x =>
    eLpNorm_mono_enorm (hm n x).aestronglyMeasurable (by simpa using hle n x)) ?_
  have hi := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq.ne' hu.ne hg
  simp only [enorm_eq_self] at hi
  filter_upwards [ae_lt_top ((rowMeas (ν := ν) hp ht mg).pow_const q.toReal) hi.ne] with x hx
  apply dct hp ht _ (fun n => hm n x) (fun n => hle n x) (ae_of_all _ (hc x))
  by_contra! h
  simp [top_le_iff.mp h, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hq.ne' hu.ne)] at hx
end Density

variable {d : ℕ} {p q : ℝ≥0∞}
abbrev Raw (d : ℕ) := ℕ → Euclidean d → ℂ
private def wt (s : ℝ) (u : Raw d) (j : ℕ) (x : Euclidean d) :=
  dyadicWeight s j * ‖u j x‖ₑ

private lemma b_eq (s : ℝ) (p q : ℝ≥0∞) {u : Raw d} (hu : ∀ j, Measurable (u j)) :
    size false s p q u = eLpNorm (fun j => eLpNorm (wt s u j) p volume) q Measure.count := by
  unfold size besovExpression wt
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext j
  rw [eLpNorm_const_mul_ennreal (hu j).enorm.aestronglyMeasurable,
    eLpNorm_enorm _ (hu j).aestronglyMeasurable]

private lemma wtM (s : ℝ) {u : Raw d} (hu : ∀ j, Measurable (u j)) (j : ℕ) :
    Measurable (wt s u j) := measurable_const.mul (hu j).enorm

private lemma double_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {u v : α → β → ℝ≥0∞}
    (hp : 0 < p) (ht : p < ∞) (q : ℝ≥0∞)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (h : ∀ x y, u x y ≤ 2 * v x y) :
    eLpNorm (fun x => eLpNorm (u x) p ν) q μ ≤
      2 * eLpNorm (fun x => eLpNorm (v x) p ν) q μ := by
  rw [← eLpNorm_const_mul_ennreal (rowMeas hp ht hv).aestronglyMeasurable]
  apply eLpNorm_mono_enorm (rowMeas hp ht hu).aestronglyMeasurable
  intro x
  have mv : Measurable (v x) := hv.comp (measurable_const.prodMk measurable_id)
  have mu : Measurable (u x) := hu.comp (measurable_const.prodMk measurable_id)
  simp only [enorm_eq_self]
  rw [← eLpNorm_const_mul_ennreal mv.aestronglyMeasurable]
  exact eLpNorm_mono_enorm mu.aestronglyMeasurable (by simpa using h x)

private lemma apxLim (f : Bool) (s : ℝ)
    (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞)
    {u : Raw d} {v : ℕ → Raw d} (mu : ∀ j, Measurable (u j))
    (mv : ∀ n j, Measurable (v n j)) (hf : size f s p q u < ∞)
    (hl : ∀ n j x, ‖u j x - v n j x‖ₑ ≤ ‖u j x‖ₑ)
    (hc : ∀ j x, Tendsto (fun n => v n j x) atTop (𝓝 (u j x))) :
    (∀ n, size f s p q (v n) ≤ 2 * size f s p q u) ∧
    Tendsto (fun n => size f s p q (u - v n)) atTop (𝓝 0) := by
  have md n j : Measurable ((u - v n) j) := (mu j).sub (mv n j)
  have h n j x : wt s (u - v n) j x ≤ wt s u j x := by
    exact mul_le_mul_right (hl n j x) _
  have b n j x : wt s (v n) j x ≤ 2 * wt s u j x := by
    unfold wt
    rw [mul_left_comm, two_mul]
    apply mul_le_mul_right
    calc
      _ = ‖u j x - (u j x - v n j x)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ _ := (enorm_sub_le ..).trans (add_le_add le_rfl (hl n j x))
  have c j x : Tendsto (fun n => wt s (u - v n) j x) atTop (𝓝 0) := by
    have e := (tendsto_const_nhds (x := u j x) |>.sub (hc j x)).enorm
    simpa [wt] using (ENNReal.Tendsto.const_mul (a := dyadicWeight s j) e
      (Or.inr (show dyadicWeight s j ≠ ∞ from ENNReal.ofReal_ne_top)))
  cases f
  · have M {w : Raw d} (mw : ∀ j, Measurable (w j)) : Measurable (Function.uncurry (wt s w)) :=
      measurable_from_prod_countable_right (wtM s mw)
    rw [b_eq s p q mu] at hf ⊢
    simp_rw [fun n => b_eq s p q (mv n),fun n => b_eq s p q (md n)]
    exact ⟨fun n => double_le hp ht q
      (M (mv n))
      (M mu) (b n),
      twice hp ht hq hu (M mu)
        (fun n => M (md n)) hf h c⟩
  · have M {w : Raw d} (mw : ∀ j, Measurable (w j)) :
        Measurable (Function.uncurry (fun x j => wt s w j x)) :=
      measurable_from_prod_countable_left (wtM s mw)
    exact ⟨fun n => double_le hq hu p (M (mv n)) (M mu) (fun x j => b n j x),
      twice hq hu hp ht (M mu) (fun n => M (md n)) hf (fun n x j => h n j x)
        (fun x j => c j x)⟩

lemma size_congr (f : Bool) (s : ℝ) (p q : ℝ≥0∞) {u v : Raw d}
    (h : ∀ j, u j =ᵐ[volume] v j) : size f s p q u = size f s p q v := by
  cases f
  · unfold size besovExpression
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext j
    rw [eLpNorm_congr_ae (h j)]
  · change triebelLizorkinExpression _ _ _ _ _ = triebelLizorkinExpression _ _ _ _ _
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr h] with x hx
    simp only [hx]

private lemma rectangle {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {u : α → β → ℝ≥0∞}
    (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞)
    (hm : Measurable (Function.uncurry u)) {A : Set α} {B : Set β}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (ha : μ A < ∞) (hb : ν B < ∞)
    {K : ℝ≥0∞} (hk : K < ∞) (h : ∀ x y, u x y ≤ K)
    (hs : ∀ x y, u x y ≠ 0 → x ∈ A ∧ y ∈ B) :
    eLpNorm (fun x => eLpNorm (u x) p ν) q μ < ∞ := by
  let b := B.indicator (fun _ => K)
  have e : eLpNorm b p ν < ∞ := by
    rw [eLpNorm_indicator_const mb.nullMeasurableSet hp.ne' ht.ne, enorm_eq_self]
    exact ENNReal.mul_lt_top hk (ENNReal.rpow_lt_top_of_nonneg (by positivity) hb.ne)
  refine lt_of_le_of_lt (b := eLpNorm (A.indicator (fun _ => eLpNorm b p ν)) q μ) ?_ ?_
  · apply eLpNorm_mono_enorm (rowMeas hp ht hm).aestronglyMeasurable
    intro x
    simp only [enorm_eq_self]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have m : Measurable (u x) := hm.comp (measurable_const.prodMk measurable_id)
      apply eLpNorm_mono_enorm m.aestronglyMeasurable
      intro y
      by_cases hy : y ∈ B
      · simpa [b,hy] using h x y
      · simp [show u x y = 0 from by_contra fun hz => hy (hs x y hz).2]
    · have z : u x = 0 := funext fun y => by_contra fun hz => hx (hs x y hz).1
      simp [z]
  · rw [eLpNorm_indicator_const ma.nullMeasurableSet hq.ne' hu.ne, enorm_eq_self]
    exact ENNReal.mul_lt_top e (ENNReal.rpow_lt_top_of_nonneg (by positivity) ha.ne)

open StripArrays
variable {k m : ℕ}

private def readTable (j : Euclidean d → Fin m) (G U : Table (k+1) m) : Raw d :=
  fun l x => if G (level k l) (j x) = 0 then 0 else U (level k l) (j x)

private lemma readM {j : Euclidean d → Fin m} (hj : Measurable j)
    (G U : Table (k+1) m) (l : ℕ) : Measurable (readTable j G U l) :=
  (Measurable.of_discrete (f := fun b => if G (level k l) b = 0 then 0 else
    U (level k l) b)).comp hj

private def encode {j : Euclidean d → Fin m} (hj : Measurable j)
    (G : Table (k+1) m) : Table (k+1) m →ₗ[ℂ] Ambient d where
  toFun U l := AEEqFun.mk _ (readM hj G U l).aestronglyMeasurable
  map_add' U W := by
    funext l
    simp only [Pi.add_apply, AEEqFun.mk_add_mk]
    congr 1
    funext x
    simp [readTable]
    split <;> simp
  map_smul' c U := by
    funext l
    simp only [RingHom.id_apply, Pi.smul_apply, AEEqFun.smul_mk]
    congr 1
    funext x
    simp [readTable]

private lemma read_eq {j : Euclidean d → Fin m} (hj : Measurable j)
    {G U : Table (k+1) m} (h : ∀ a b, G a b = 0 → U a b = 0) (l : ℕ) :
    reps (encode hj G U) l =ᵐ[volume] fun x => U (level k l) (j x) := by
  refine (AEEqFun.coeFn_mk _ (readM hj G U l).aestronglyMeasurable).trans ?_
  exact ae_of_all _ fun x => by simp [readTable]; exact fun e => (h _ _ e).symm

private lemma encode_fin {j : Euclidean d → Fin m} (hj : Measurable j)
    {G : Table (k+1) m} (hs : ∀ l x, G (level k l) (j x) ≠ 0 →
      l < k ∧ x ∈ Metric.ball 0 (k:ℝ)) (U : Table (k+1) m)
    (f : Bool) (s : ℝ) (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞) :
    size f s p q (reps (encode hj G U)) < ∞ := by
  rw [size_congr f s p q (u := reps (encode hj G U)) (v := readTable j G U) (fun l =>
    AEEqFun.coeFn_mk _ (readM hj G U l).aestronglyMeasurable)]
  let K := ∑ a : Fin (k+1), ∑ b : Fin m, dyadicWeight s (a.val : ℤ) * ‖U a b‖ₑ
  have hk : K < ∞ := ENNReal.sum_lt_top.mpr fun a _ => ENNReal.sum_lt_top.mpr
    fun b _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (enorm_lt_top)
  let w := wt s (readTable j G U)
  have z l x (h : w l x ≠ 0) : l ∈ Set.Iio k ∧ x ∈ Metric.ball 0 (k:ℝ) :=
    hs l x fun e => h (by simp [w,wt,readTable,e])
  have b l x : w l x ≤ K := by
    by_cases e : G (level k l) (j x) = 0
    · simp [w,wt,readTable,e]
    have E : (level k l).val = l := min_eq_left (hs l x e).1.le
    have H : dyadicWeight s ((level k l).val : ℤ) * ‖U (level k l) (j x)‖ₑ ≤ K :=
      (Finset.single_le_sum (f := fun b => dyadicWeight s ((level k l).val : ℤ) *
        ‖U (level k l) b‖ₑ) (fun _ _ => bot_le) (Finset.mem_univ (j x))).trans
        (Finset.single_le_sum (f := fun a : Fin (k+1) => ∑ b : Fin m, dyadicWeight s (a.val : ℤ) * ‖U a b‖ₑ) (fun _ _ => bot_le) (Finset.mem_univ (level k l)))
    simpa [w,wt,readTable,e,E] using H
  have hc : Measure.count (Set.Iio k) < ∞ := by
    rw [Measure.count_apply_finite _ (Set.finite_Iio _)]
    exact ENNReal.coe_lt_top
  cases f
  · rw [b_eq _ _ _ (readM hj G U)]
    have mm : Measurable (Function.uncurry w) :=
      measurable_from_prod_countable_right (wtM s (readM hj G U))
    exact rectangle hp ht hq hu mm measurableSet_Iio measurableSet_ball hc measure_ball_lt_top hk b z
  · have mm : Measurable (Function.uncurry (fun x l => w l x)) :=
      measurable_from_prod_countable_left (wtM s (readM hj G U))
    exact rectangle hq hu hp ht mm measurableSet_ball measurableSet_Iio measure_ball_lt_top hc hk
      (fun x l => b l x) (fun x l e => (z l x e).symm)

private lemma realizeTable {j : Euclidean d → Fin m} (hj : Measurable j)
    {G : Table (k+1) m} (hs : ∀ l x, G (level k l) (j x) ≠ 0 →
      l < k ∧ x ∈ Metric.ball 0 (k:ℝ))
    {L : X →ₗ[ℂ] Ambient d} (hi : Function.Injective L)
    {f : Bool} {s : ℝ} (hr : Realizes L f s p q)
    (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞) :
    ∃ A : Table (k+1) m →ₗ[ℂ] X, (∀ U, L (A U) = encode hj G U) ∧
    ∀ U, (∀ a b, G a b = 0 → U a b = 0) →
      ‖A U‖ₑ = size f s p q (fun l x => U (level k l) (j x)) := by
  let E := LinearEquiv.ofInjective L hi
  let B := (encode hj G).codRestrict (LinearMap.range L)
    (fun U => hr.2 _ (encode_fin hj hs U f s hp ht hq hu))
  let A := E.symm.toLinearMap.comp B
  have h U : L (A U) = encode hj G U := congrArg Subtype.val (E.apply_symm_apply (B U))
  refine ⟨A,h,fun U e => ?_⟩
  rw [hr.1,h]
  exact size_congr _ _ _ _ (read_eq hj e)

private structure Data (D : RealCouple ℂ (Ambient d) X Y) (f : Bool)
    (θ s₀ s₁ : ℝ) (p₀ p₁ q₀ q₁ p q : ℝ≥0∞) : Prop where
  t : 0 < θ
  t' : θ < 1
  a : 1 < p₀
  a' : p₀ < ∞
  b : 1 < p₁
  b' : p₁ < ∞
  c : 1 < q₀
  c' : q₀ < ∞
  e : 1 < q₁
  e' : q₁ < ∞
  P : 0 < p
  P' : p < ∞
  Q : 0 < q
  Q' : q < ∞
  ep : 1/p.toReal = (1-θ)/p₀.toReal + θ/p₁.toReal
  eq : 1/q.toReal = (1-θ)/q₀.toReal + θ/q₁.toReal
  l : Realizes D.left f s₀ p₀ q₀
  r : Realizes D.right f s₁ p₁ q₁

variable {D : RealCouple ℂ (Ambient d) X Y} {f : Bool} {θ s₀ s₁ : ℝ}
  {p₀ p₁ q₀ q₁ : ℝ≥0∞}
private def tr : Table m (k+1) →ₗ[ℂ] Table (k+1) m where
  toFun U a b := U b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma real_gt {a : ℝ≥0∞} (h : 1 < a) (ht : a < ∞) : 1 < a.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr h

set_option maxHeartbeats 800000 in
private lemma finiteStrip (H : Data D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q)
    (g : ℕ → SimpleFunc (Euclidean d) ℂ)
    (hg : ∀ l x, g l x ≠ 0 → l < k ∧ x ∈ Metric.ball 0 (k:ℝ)) :
    ∃ F : D.Strip, (∀ l, reps (D.sumValue (F.map θ)) l =ᵐ[volume] ⇑(g l)) ∧
      ENNReal.ofReal (D.boundaryNorm F) ≤ size f ((1-θ)*s₀+θ*s₁) p q (fun l => ⇑(g l)) := by
  obtain ⟨m,j,G,hj,hz,he⟩ := tabulate k g (fun l hl x => by_contra fun e =>
    (not_lt.mpr hl) (hg l x e).1)
  have hs l x (e : G (level k l) (j x) ≠ 0) := hg l x (by rwa [← he])
  have a := zero_lt_one.trans H.a
  have b := zero_lt_one.trans H.b
  have c := zero_lt_one.trans H.c
  have e := zero_lt_one.trans H.e
  obtain ⟨L,hL,nL⟩ := realizeTable hj hs D.left_injective H.l a H.a' c H.c'
  obtain ⟨R,hR,nR⟩ := realizeTable hj hs D.right_injective H.r b H.b' e H.e'
  have hr U := (hL U).trans (hR U).symm
  have goal (F : D.Strip) (h : D.sumValue (F.map θ) = D.left (L G)) (l : ℕ) :
      reps (D.sumValue (F.map θ)) l =ᵐ[volume] ⇑(g l) := by
    rw [h,hL]
    exact (read_eq hj (G := G) (U := G) (fun _ _ => id) l).trans (ae_of_all _ (he l))
  cases f
  · obtain ⟨F,hF,hN⟩ := strip_bound Measure.count volume (level k) j θ _ _ _ _ _ _
      (fun a _ => logWeight s₀ a) (fun a _ => logWeight s₁ a) G H.t H.t'
      (real_gt H.a H.a') (real_gt H.b H.b') (real_gt H.c H.c') (real_gt H.e H.e')
      H.ep H.eq D L R hr (by
        intro U hU
        have z : ∀ b, U (Fin.last k) b = 0 := fun b => hU _ _ (hz b)
        rw [nL U hU,nR U hU,mixed_b j hj a H.a' c H.c' _ U z,
          mixed_b j hj b H.b' e H.e' _ U z]
        exact ⟨rfl,rfl⟩)
    refine ⟨F,goal F hF,?_⟩
    simp_rw [logWeight_affine,mixed_b j hj H.P H.P' H.Q H.Q' _ G hz,he] at hN
    exact hN
  · obtain ⟨F,hF,hN⟩ := strip_bound volume Measure.count j (level k) θ _ _ _ _ _ _
      (fun _ a => logWeight s₀ a) (fun _ a => logWeight s₁ a) (fun b a => G a b) H.t H.t'
      (real_gt H.c H.c') (real_gt H.e H.e') (real_gt H.a H.a') (real_gt H.b H.b')
      H.eq H.ep D (L.comp tr) (R.comp tr) (fun U => hr (tr U)) (by
        intro U hU
        have z : ∀ b, tr U (Fin.last k) b = 0 := fun b => hU _ _ (hz b)
        exact ⟨(nL (tr U) (fun a b => hU b a)).trans
          (mixed_f j hj a H.a' c H.c' _ (tr U) z).symm,
          (nR (tr U) (fun a b => hU b a)).trans
          (mixed_f j hj b H.b' e H.e' _ (tr U) z).symm⟩)
    refine ⟨F,goal F hF,?_⟩
    simp_rw [logWeight_affine,mixed_f j hj H.P H.P' H.Q H.Q' _ G hz,he] at hN
    exact hN

lemma component_le (f : Bool) (s : ℝ) (p : ℝ≥0∞) (hq : 0 < q)
    (u : Ambient d) (j : ℕ) :
    eLpNorm (reps u j) p volume ≤ size f s p q (reps u) / dyadicWeight s j := by
  have hw : dyadicWeight s j ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.le_div_iff_mul_le (.inl hw) (.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  cases f
  · simpa [size,besovExpression] using enorm_le_eLpNorm_count
      (fun l : ℕ => dyadicWeight s l * eLpNorm (reps u l) p volume) j hq.ne'
  · have hm : Measurable (reps u j) := (u j).measurable
    rw [← eLpNorm_enorm _ hm.aestronglyMeasurable,
      ← eLpNorm_const_mul_ennreal hm.enorm.aestronglyMeasurable]
    change _ ≤ eLpNorm (fun x => eLpNorm (fun l => wt s (reps u) l x) q Measure.count) p volume
    apply eLpNorm_mono_enorm (wtM s (fun l => (u l).measurable) j).aestronglyMeasurable
    intro x
    simp only [enorm_eq_self]
    exact (enorm_eq_self _).symm.le.trans (enorm_le_eLpNorm_count (fun l => wt s (reps u) l x) j hq.ne')

private def apx (u : Ambient d) (n l : ℕ) : SimpleFunc (Euclidean d) ℂ :=
  if l < n then (SimpleFunc.approxOn _ (u l).measurable Set.univ 0 (Set.mem_univ _) n).restrict
    (Metric.ball 0 (n:ℝ)) else 0

private lemma apx_spec (u : Ambient d) (f : Bool) (s : ℝ)
    (hp : 0 < p) (ht : p < ∞) (hq : 0 < q) (hu : q < ∞)
    (hf : size f s p q (reps u) < ∞) :
    (∀ n, size f s p q (fun l => ⇑(apx u n l)) ≤ 2 * size f s p q (reps u)) ∧
    Tendsto (fun n => size f s p q (reps u - fun l => ⇑(apx u n l))) atTop (𝓝 0) := by
  apply apxLim f s hp ht hq hu (fun l => (u l).measurable)
    (fun n l => (apx u n l).measurable) hf
  · intro n l x
    by_cases h : l < n
    · rw [apx,ite_eq_left h,SimpleFunc.restrict_apply _ measurableSet_ball]
      by_cases e : x ∈ Metric.ball 0 (n:ℝ)
      · rw [Set.indicator_of_mem e, enorm_sub_rev]
        simpa [reps,enorm] using ENNReal.coe_le_coe.mpr
          (SimpleFunc.nnnorm_approxOn_le (u l).measurable (Set.mem_univ (0:ℂ)) x n)
      · simp [e]
    · simp [apx,h]
  · intro l x
    have h := SimpleFunc.tendsto_approxOn (u l).measurable (Set.mem_univ (0:ℂ))
      (x := x) (by simp)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop l, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (dist x 0))] with n hn hx
    rw [apx,ite_eq_left hn,SimpleFunc.restrict_apply _ measurableSet_ball,
      Set.indicator_of_mem (Metric.mem_ball.mpr hx)]

private lemma step (H : Data D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q) (u : Ambient d)
    (hf : size f ((1-θ)*s₀+θ*s₁) p q (reps u) < ∞) :
    let N := size f ((1-θ)*s₀+θ*s₁) p q (reps u)
    ∃ F : D.Strip, D.boundaryNorm F ≤ 2 * N.toReal ∧
      size f ((1-θ)*s₀+θ*s₁) p q (reps (u - D.sumValue (F.map θ))) ≤ N / 2 := by
  intro N
  let s := (1-θ)*s₀+θ*s₁
  obtain ⟨b,h⟩ := apx_spec u f s H.P H.P' H.Q H.Q' hf
  have ex : ∃ n, size f s p q (reps u - fun l => ⇑(apx u n l)) ≤ N / 2 := by
    by_cases hn : N = 0
    · refine ⟨0,?_⟩
      have e : (fun l => ⇑(apx u 0 l)) = (0 : Raw d) := by funext l; simp [apx]
      rw [e,sub_zero]
      change N ≤ _
      simp [hn]
    exact (ENNReal.tendsto_nhds_zero.mp h (N/2) (ENNReal.div_pos hn (by norm_num))).exists
  obtain ⟨n,hn⟩ := ex
  have hs l x (e : apx u n l x ≠ 0) : l < n ∧ x ∈ Metric.ball 0 (n:ℝ) := by
    by_cases a : l < n
    · exact ⟨a, by_contra fun hx => e (by simp [apx,a,SimpleFunc.restrict_apply _ measurableSet_ball,hx])⟩
    · simp [apx,a] at e
  obtain ⟨F,hF,hN⟩ := finiteStrip H _ hs
  refine ⟨F,?_,?_⟩
  · have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) hf.ne)
      (hN.trans (b n))
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (D.boundaryNorm_nonneg F),N] using he
  · refine le_trans (size_congr _ _ _ _ ?_).le hn
    intro l
    exact (AEEqFun.coeFn_sub (u l) (D.sumValue (F.map θ) l)).trans
      ((EventuallyEq.refl _ _).sub (hF l))

private lemma subSeq {s : ℝ} {u : ℕ → Ambient d}
    (hp : 0 < p) (hq : 0 < q)
    (h : Tendsto (fun n => size f s p q (reps (u n))) atTop (𝓝 0))
    (j : ℕ) : ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ x ∂volume, Tendsto (fun i => reps (u (r i)) j x) atTop (𝓝 0) := by
  have hw : dyadicWeight s j ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have e := ENNReal.Tendsto.div_const h (Or.inr hw)
  rw [ENNReal.zero_div] at e
  have t : TendstoInMeasure volume (fun i => reps (u i) j) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm hp.ne'
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => bot_le) (fun i => component_le f s p hq (u i) j)
  exact t.exists_seq_tendsto_ae

private lemma identify (H : Data D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q)
    (u : Ambient d) (r : ℕ → Ambient d) (v : ℕ → D.StripSum)
    (hr : Tendsto (fun n => size f ((1-θ)*s₀+θ*s₁) p q (reps (r n))) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0))
    (he : ∀ n, u = D.sumValue (v n) + r n) : u = 0 := by
  choose w hw hn using fun n => Submodule.Quotient.norm_mk_lt (v n)
    (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))
  have t : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) := by
    have h := hv.norm.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_zero,add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) (fun i => (hn i).le)
  have l : Tendsto (fun n => ‖(w n).fst‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => norm_nonneg _) (fun i => ?_)
    rw [WithLp.prod_norm_eq_of_L1]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have b : Tendsto (fun n => ‖(w n).snd‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => norm_nonneg _) (fun i => ?_)
    rw [WithLp.prod_norm_eq_of_L1]
    exact le_add_of_nonneg_left (norm_nonneg _)
  let L := fun n => D.left (w n).fst
  let R := fun n => D.right (w n).snd
  have hL : Tendsto (fun n => size f s₀ p₀ q₀ (reps (L n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,ofReal_norm,H.l.1] using ENNReal.tendsto_ofReal l
  have hR : Tendsto (fun n => size f s₁ p₁ q₁ (reps (R n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,ofReal_norm,H.r.1] using ENNReal.tendsto_ofReal b
  funext j
  have eq (n : ℕ) : reps u j =ᵐ[volume] reps (L n) j + reps (R n) j + reps (r n) j := by
    have e : u = L n + R n + r n := by rw [he n,← hw n,D.sumValue_mk]
    rw [e]
    exact (AEEqFun.coeFn_add (L n j + R n j) (r n j)).trans
      ((AEEqFun.coeFn_add (L n j) (R n j)).add (EventuallyEq.refl _ _))
  obtain ⟨i,hi,ai⟩ := subSeq H.P H.Q hr j
  obtain ⟨k,hk,ak⟩ := subSeq (zero_lt_one.trans H.a) (zero_lt_one.trans H.c)
    (u := L ∘ i) (hL.comp hi.tendsto_atTop) j
  obtain ⟨m,sm,am⟩ := subSeq (zero_lt_one.trans H.b) (zero_lt_one.trans H.e)
    (u := R ∘ i ∘ k) (hR.comp (hi.tendsto_atTop.comp hk.tendsto_atTop)) j
  apply AEEqFun.ext
  refine EventuallyEq.trans (g := 0) ?_ AEEqFun.coeFn_zero.symm
  filter_upwards [ai,ak,am,ae_all_iff.mpr eq] with x a b c e
  have hm : Tendsto m atTop atTop := sm.tendsto_atTop
  have xx := ((b.comp hm).add c).add (a.comp (hk.tendsto_atTop.comp hm))
  rw [add_zero,add_zero] at xx
  exact tendsto_nhds_unique tendsto_const_nhds (xx.congr' (Eventually.of_forall
    fun n => (e (i (k (m n)))).symm))

theorem upper : upperType := by
  intro d X Y _ _ _ _ _ _ D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q
    ht ht' a a' b b' c c' e e' P P' Q Q' ep eq l r u N hf
  have H : Data D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q :=
    ⟨ht,ht',a,a',b,b',c,c',e,e',zero_lt_one.trans P,P',zero_lt_one.trans Q,Q',ep,eq,l,r⟩
  let M := fun v : Ambient d => size f ((1-θ)*s₀+θ*s₁) p q (reps v)
  let Z := {v : Ambient d // M v < ∞}
  choose G hG hR using fun v : Z => step H v.val v.property
  let nextR : Z → Z := fun v => ⟨v.val - D.sumValue ((G v).map θ),
    lt_of_le_of_lt (hR v) (ENNReal.div_lt_top v.property.ne (by norm_num))⟩
  let R : ℕ → Z := fun n => Nat.rec (motive := fun _ => Z) ⟨u,hf⟩ (fun _ v => nextR v) n
  let g := fun n => G (R n)
  have bound (n : ℕ) : (M (R n).val).toReal ≤ N.toReal * (1/2:ℝ)^n := by
    induction n with
    | zero => rw [pow_zero,mul_one]; exact le_rfl
    | succ n ih =>
      have m : M (R (n+1)).val ≤ M (R n).val / 2 := hR (R n)
      have h := ENNReal.toReal_mono (ENNReal.div_lt_top (R n).property.ne (by norm_num)).ne m
      rw [ENNReal.toReal_div,ENNReal.toReal_ofNat] at h
      rw [pow_succ,← mul_assoc]
      linarith
  have ge := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hs := ge.mul_left (2 * N.toReal)
  have hb n : D.boundaryNorm (g n) ≤ 2 * N.toReal * (1/2:ℝ)^n := by
    rw [mul_assoc]
    exact (hG (R n)).trans (mul_le_mul_of_nonneg_left (bound n) (by norm_num))
  obtain ⟨F,hF,hS⟩ := sumStrips D g hs.summable hb
  refine ⟨F,?_,hF.trans (hs.tsum_eq.le.trans (by norm_num; linarith))⟩
  have hr : Tendsto (fun n => M (R n).val) atTop (𝓝 0) := by
    have h0 := ge.summable.tendsto_atTop_zero.const_mul N.toReal
    rw [mul_zero] at h0
    have v := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => ENNReal.toReal_nonneg) bound
    simpa only [ENNReal.ofReal_zero,fun n => ENNReal.ofReal_toReal (R n).property.ne]
      using ENNReal.tendsto_ofReal v
  have hθ : (θ:ℂ) ∈ verticalClosedStrip 0 1 := ⟨ht.le,ht'.le⟩
  let S := fun n => ∑ i ∈ Finset.range n, (g i).map θ
  have hv : Tendsto (fun n => S n - F.map θ) atTop (𝓝 0) := by
    simpa only [sub_self] using ((hS θ hθ).tendsto_sum_nat.sub_const (F.map θ))
  apply Eq.symm
  apply sub_eq_zero.mp
  apply identify H _ (fun n => (R n).val) _ hr hv
  intro n
  have h : u = D.sumValue (S n) + (R n).val := by
    induction n with
    | zero =>
      change u = D.sumValue (∑ i ∈ Finset.range 0, (g i).map θ) + u
      simp
    | succ n ih =>
      have rs : (R (n+1)).val = (R n).val - D.sumValue ((g n).map θ) := rfl
      have ss : S (n+1) = S n + (g n).map θ := Finset.sum_range_succ _ _
      rw [rs,ss,map_add,ih]
      abel
  rw [map_sub,h]
  abel

open Specs.JointAnalysis.AN11.Arrays

/-- Forget the component integrability proofs when comparing different exponents. -/
def ambientOf (g : ComponentsValue d p) : Ambient d := fun j => (g j).val

theorem components_iff (f : Bool) (s : ℝ) (p : ℝ≥0∞) (hq : 0 < q)
    (u : Ambient d) :
    size f s p q (reps u) < ∞ ↔
      ∃ g : ComponentsValue d p, ambientOf g = u ∧
        (if f then fNormValue s p q g else bNormValue s p q g) < ∞ := by
  constructor
  · intro h
    have fin (j : ℕ) : eLpNorm (reps u j) p volume < ∞ :=
      (component_le f s p hq u j).trans_lt (ENNReal.div_lt_top h.ne
        (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    exact ⟨fun j => ⟨u j,fin j⟩,rfl,h⟩
  · rintro ⟨g,rfl,h⟩
    exact h

theorem complexNorm_upper [CompleteSpace X] [CompleteSpace Y]
    (ht : 0 < θ) (ht' : θ < 1)
    (a : 1 < p₀) (a' : p₀ < ∞) (b : 1 < p₁) (b' : p₁ < ∞)
    (c : 1 < q₀) (c' : q₀ < ∞) (e : 1 < q₁) (e' : q₁ < ∞)
    (P : 1 < p) (P' : p < ∞) (Q : 1 < q) (Q' : q < ∞)
    (ep : 1/p.toReal = (1-θ)/p₀.toReal + θ/p₁.toReal)
    (eq : 1/q.toReal = (1-θ)/q₀.toReal + θ/q₁.toReal)
    (l : Realizes D.left f s₀ p₀ q₀) (r : Realizes D.right f s₁ p₁ q₁)
    (g : ComponentsValue d p) :
    let s := (1-θ)*s₀ + θ*s₁
    let N := if f then fNormValue s p q g else bNormValue s p q g
    N < ∞ → ∃ h : ambientOf g ∈ D.complexSpace θ,
      D.complexNorm θ ⟨ambientOf g,h⟩ ≤ 4 * N.toReal := by
  intro s N h
  obtain ⟨F,hF,hb⟩ := upper D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q ht ht' a a' b b' c c' e e'
    P P' Q Q' ep eq l r (ambientOf g) h
  exact ⟨⟨⟨ht,ht'⟩,F,hF⟩,(D.complexNorm_le _ F hF).trans hb⟩

end JointAnalysis.AN11.StripUpper
