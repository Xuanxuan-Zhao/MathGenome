import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.VectorWeakType
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.WeightedScalarControl
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.VectorFeffermanStein
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace AN06.Maximal

open Geometry
open Specs.AN06.Geometry (Point)
open ExpandedFA.Interpolation ExpandedFA.Interpolation.MarcinkiewiczSpec
open Specs.AN06.Maximal (vectorMagnitude)
open private cubeMaximal_moment_le enorm_complex_ofReal enorm_complex_of_nonneg from MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.VectorWeakType

noncomputable section

private theorem rpow_root_cancel (x : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (x ^ (1 / p)) ^ p = x := by
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem root_rpow_cancel (x : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (x ^ p) ^ (1 / p) = x := by
  rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem memLp_of_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ)
    (hfin : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) < ∞) : MemLp f (ENNReal.ofReal p) μ := by
  change eLpNorm f (ENNReal.ofReal p) μ < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).2 hfin

private theorem moment_lt_top {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) < ∞ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by positivity) ENNReal.ofReal_ne_top hf

private theorem ofReal_one_le {p : ℝ} (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa using ENNReal.ofReal_le_ofReal hp

private theorem ae_lt_top_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 0 < p)
    (hfin : (∫⁻ x, F x ^ p ∂μ) < ∞) : ∀ᵐ x ∂μ, F x < ∞ := by
  filter_upwards [ae_lt_top (hF.pow_const p) hfin.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 hx

variable {d : ℕ} {ι : Type}

private def finiteMagnitude [Fintype ι] (q : ℝ) (a : ι → Point d → ℝ≥0∞)
    (x : Point d) : ℝ≥0∞ :=
  (∑ j, a j x ^ q) ^ (1 / q)

private def finiteInput [Fintype ι] (q : ℝ) (f : ι → Point d → ℂ) (x : Point d) : ℝ :=
  (∑ j, ‖f j x‖ ^ q) ^ (1 / q)

private theorem finiteInput_nonneg [Fintype ι] (q : ℝ) (f : ι → Point d → ℂ) (x : Point d) :
    0 ≤ finiteInput q f x := by unfold finiteInput; positivity

private theorem measurable_finiteInput [Fintype ι] (q : ℝ) {f : ι → Point d → ℂ}
    (hf : ∀ j, Measurable (f j)) : Measurable (finiteInput q f) :=
  (Finset.measurable_sum _ (fun j _ => (hf j).norm.pow_const q)).pow_const _

private theorem finiteInput_enorm [Fintype ι] {q : ℝ} (hq : 0 < q)
    (f : ι → Point d → ℂ) (x : Point d) :
    ‖finiteInput q f x‖ₑ = finiteMagnitude q (fun j y => ‖f j y‖ₑ) x := by
  rw [Real.enorm_of_nonneg (finiteInput_nonneg q f x)]
  unfold finiteInput finiteMagnitude
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]

private theorem component_le_finiteMagnitude [Fintype ι] {q : ℝ} (hq : 0 < q)
    (a : ι → Point d → ℝ≥0∞) (j : ι) (x : Point d) :
    a j x ≤ finiteMagnitude q a x := by
  nth_rw 1 [← root_rpow_cancel (a j x) hq]
  exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i => a i x ^ q)
    (fun _ _ => zero_le) (Finset.mem_univ j)) (by positivity)

private theorem measurable_finiteMagnitude [Fintype ι] (q : ℝ)
    {a : ι → Point d → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) :
    Measurable (finiteMagnitude q a) :=
  (Finset.measurable_sum _ (fun j _ => (ha j).pow_const q)).pow_const _

private theorem component_memLp [Fintype ι] {p q : ℝ} (hq : 0 < q)
    {f : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j))
    (hF : MemLp (finiteInput q f) (ENNReal.ofReal p) volume) (j : ι) :
    MemLp (f j) (ENNReal.ofReal p) volume :=
  hF.of_le_enorm (hf j).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [finiteInput_enorm hq]
    exact component_le_finiteMagnitude hq (fun j y => ‖f j y‖ₑ) j x)

private theorem cubeMaximal_add_le (f g : Point d → ℂ)
    (hf : Measurable f) (_hg : Measurable g) (x : Point d) :
    cubeMaximal (f + g) x ≤ cubeMaximal f x + cubeMaximal g x := by
  apply iSup₂_le
  intro Q hx
  have havg : absAverage (f + g) Q ≤ absAverage f Q + absAverage g Q := by
    change (∫⁻ y in cubeSet Q, ‖f y + g y‖ₑ) / _ ≤ _
    calc
      _ ≤ (∫⁻ y in cubeSet Q, (‖f y‖ₑ + ‖g y‖ₑ)) / volume (cubeSet Q) :=
        ENNReal.div_le_div_right (lintegral_mono fun y => enorm_add_le (f y) (g y)) _
      _ = _ := by
        rw [lintegral_add_left hf.enorm, ENNReal.add_div]
        rfl
  exact havg.trans (add_le_add
    (le_iSup₂ (f := fun Q _ => absAverage f Q) Q hx)
    (le_iSup₂ (f := fun Q _ => absAverage g Q) Q hx))

private theorem finiteInput_indicator [Fintype ι] {q : ℝ} (hq : 0 < q)
    (s : Set (Point d)) (f : ι → Point d → ℂ) :
    finiteInput q (fun j => s.indicator (f j)) = s.indicator (finiteInput q f) := by
  classical
  funext x
  by_cases hx : x ∈ s
  · simp [finiteInput, hx]
  · simp [finiteInput, hx, Real.zero_rpow hq.ne', Real.zero_rpow (inv_pos.mpr hq).ne']

private theorem finiteCube_measurable [Fintype ι] {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    {f : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j))
    (hF : MemLp (finiteInput q f) (ENNReal.ofReal p) volume) :
    Measurable (finiteMagnitude q (fun j => cubeMaximal (f j))) :=
  measurable_finiteMagnitude q fun j =>
    measurable_cubeMaximal ((component_memLp hq hf hF j).locallyIntegrable (ofReal_one_le hp))

private theorem finiteCube_ae_lt_top [Fintype ι] {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {f : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j))
    (hF : MemLp (finiteInput q f) (ENNReal.ofReal p) volume)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hscalar : ∀ g : Point d → ℂ, MemLp g (ENNReal.ofReal p) volume →
      (∫⁻ x, cubeMaximal g x ^ p) ≤ K * ∫⁻ x, ‖g x‖ₑ ^ p) :
    ∀ᵐ x ∂volume, finiteMagnitude q (fun j => cubeMaximal (f j)) x < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hj (j : ι) : ∀ᵐ x ∂volume, cubeMaximal (f j) x < ∞ := by
    have hfj := component_memLp hq hf hF j
    exact ae_lt_top_of_moment (measurable_cubeMaximal (hfj.locallyIntegrable (ofReal_one_le hp.le)))
      hp0 ((hscalar _ hfj).trans_lt (ENNReal.mul_lt_top hK.lt_top (moment_lt_top hp0 hfj)))
  filter_upwards [ae_all_iff.2 hj] with x hx
  apply (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq)).2
  exact ENNReal.sum_lt_top.2 fun j _ => (ENNReal.rpow_lt_top_iff_of_pos hq).2 (hx j)

private theorem finiteCube_diagonal [Fintype ι] {q : ℝ} (hq : 1 < q)
    {K : ℝ≥0∞} (hscalar : ∀ g : Point d → ℂ, MemLp g (ENNReal.ofReal q) volume →
      (∫⁻ x, cubeMaximal g x ^ q) ≤ K * ∫⁻ x, ‖g x‖ₑ ^ q)
    {f : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j))
    (hF : MemLp (finiteInput q f) (ENNReal.ofReal q) volume) :
    (∫⁻ x, finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ q) ≤
      K * ∫⁻ x, ‖finiteInput q f x‖ₑ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hj j := component_memLp hq0 hf hF j
  simp_rw [finiteInput_enorm hq0, finiteMagnitude, rpow_root_cancel _ hq0]
  rw [lintegral_finsetSum _ (fun j _ => (measurable_cubeMaximal
    ((hj j).locallyIntegrable (ofReal_one_le hq.le))).pow_const _)]
  rw [lintegral_finsetSum _ (fun j _ => (hf j).enorm.pow_const _), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hscalar _ (hj j)

private theorem finiteCube_add_le [Fintype ι] {q : ℝ} (hq : 1 ≤ q)
    {f g : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (x : Point d) :
    finiteMagnitude q (fun j => cubeMaximal (f j + g j)) x ≤
      finiteMagnitude q (fun j => cubeMaximal (f j)) x +
      finiteMagnitude q (fun j => cubeMaximal (g j)) x := by
  unfold finiteMagnitude
  refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
    ENNReal.rpow_le_rpow (cubeMaximal_add_le _ _ (hf j) (hg j) x) (by linarith))
    (by positivity)).trans ?_
  exact ENNReal.Lp_add_le Finset.univ (fun j => cubeMaximal (f j) x) (fun j => cubeMaximal (g j) x) hq

private theorem finiteCube_below {p q : ℝ} (hd : 0 < d) (hp : 1 < p) (hpq : p < q) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Point d → ℂ),
      (∀ j, Measurable (f j)) → MemLp (finiteInput q f) (ENNReal.ofReal p) volume →
      (∫⁻ x, finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ p) ≤
        K * ∫⁻ x, ‖finiteInput q f x‖ₑ ^ p := by
  classical
  have hq := hp.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨W, hW⟩ := cubeVectorMaximal_weak_one d hd q hq
  obtain ⟨Kq, hKq, hscalarq⟩ := cubeMaximal_moment_le hd hq
  obtain ⟨Kp, hKp, hscalarp⟩ := cubeMaximal_moment_le hd hp
  let Q : ℝ≥0 := (Kq ^ (1 / q)).toNNReal
  have hQ : (Q : ℝ≥0∞) ^ q = Kq := by
    rw [ENNReal.coe_toNNReal ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).2
      hKq.lt_top).ne, rpow_root_cancel _ hq0]
  let C := finiteInterpolationConstant 1 q p W Q
  refine ⟨(C : ℝ≥0∞) ^ p, (ENNReal.rpow_lt_top_iff_of_pos hp0).2 ENNReal.coe_lt_top |>.ne, ?_⟩
  intro ι inst f hf hF
  let F := finiteInput q f
  let G := finiteMagnitude q (fun j => cubeMaximal (f j))
  let g := fun x => (G x).toReal
  have hG := finiteCube_measurable hp.le hq0 hf hF
  have hg : AEStronglyMeasurable g volume := hG.ennreal_toReal.aestronglyMeasurable
  have hgeg : (fun x => ‖g x‖ₑ) =ᵐ[volume] G := by
    filter_upwards [finiteCube_ae_lt_top hp hq0 hf hF hKp hscalarp] with x hx
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hdist (t : ℝ) (ht : 0 < t) :
      distribution volume g t ≤
        ENNReal.ofReal (t / 2) ^ (-(1 : ℝ)) * (W : ℝ≥0∞) ^ (1 : ℝ) *
          (∫⁻ x, ‖highPart t F x‖ₑ ^ (1 : ℝ)) +
        ENNReal.ofReal (t / 2) ^ (-q) * (Q : ℝ≥0∞) ^ q *
          (∫⁻ x, ‖lowPart t F x‖ₑ ^ q) := by
    let s := {x | t < ‖F x‖}
    let f₀ := fun j => s.indicator (f j)
    let f₁ := fun j => sᶜ.indicator (f j)
    let G₀ := finiteMagnitude q (fun j => cubeMaximal (f₀ j))
    let G₁ := finiteMagnitude q (fun j => cubeMaximal (f₁ j))
    have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_finiteInput q hf).norm
    have hf₀ j : Measurable (f₀ j) := (hf j).indicator hs
    have hf₁ j : Measurable (f₁ j) := (hf j).indicator hs.compl
    have hF₀ : finiteInput q f₀ = highPart t F := finiteInput_indicator hq0 s f
    have hF₁ : finiteInput q f₁ = lowPart t F := finiteInput_indicator hq0 sᶜ f
    have h₀ : MemLp (highPart t F) 1 volume := by
      simpa only [ENNReal.ofReal_one] using highPart_memLp (r := 1) ht zero_lt_one hp.le hF
    have h₁ : MemLp (finiteInput q f₁) (ENNReal.ofReal q) volume := by
      rw [hF₁]
      exact lowPart_memLp ht hp0 hpq.le hF
    have hadd (x : Point d) : G x ≤ G₀ x + G₁ x := by
      have heq j : f₀ j + f₁ j = f j := by
        funext y
        by_cases hy : y ∈ s <;> simp [f₀, f₁, hy]
      simpa only [heq] using finiteCube_add_le hq.le hf₀ hf₁ x
    have hsub : {x | t < ‖g x‖} ⊆
        {x | ENNReal.ofReal (t / 2) < G₀ x} ∪ {x | ENNReal.ofReal (t / 2) < G₁ x} := by
      intro x hx
      by_cases h₀x : ENNReal.ofReal (t / 2) < G₀ x
      · exact Or.inl h₀x
      by_cases h₁x : ENNReal.ofReal (t / 2) < G₁ x
      · exact Or.inr h₁x
      exfalso
      have hlt : ENNReal.ofReal t < G x :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht.le (by
          intro he
          simp [g, he, ht.not_gt] at hx)).2 (by
          simpa [g, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hx)
      have hsum : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      exact hlt.not_ge ((hadd x).trans ((add_le_add (le_of_not_gt h₀x)
        (le_of_not_gt h₁x)).trans_eq hsum))
    apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
    apply add_le_add
    · have hint : Integrable (finiteInput q f₀) volume := by
        rw [hF₀, ← memLp_one_iff_integrable]
        exact h₀
      have hw := hW f₀ hf₀ hint (t / 2) (half_pos ht)
      change volume {x | ENNReal.ofReal (t / 2) < G₀ x} ≤
        (W : ℝ≥0∞) * eLpNorm (finiteInput q f₀) 1 volume / ENNReal.ofReal (t / 2) at hw
      rw [hF₀, eLpNorm_one_eq_lintegral_enorm h₀.aestronglyMeasurable] at hw
      simpa only [ENNReal.rpow_neg, ENNReal.rpow_one, div_eq_mul_inv, mul_assoc,
        mul_left_comm, mul_comm] using hw
    · have hab : ENNReal.ofReal (t / 2) ^ q ≠ 0 := by positivity
      have hab' : ENNReal.ofReal (t / 2) ^ q ≠ ∞ :=
        ((ENNReal.rpow_lt_top_iff_of_pos hq0).2 ENNReal.ofReal_lt_top).ne
      calc
        _ ≤ volume {x | ENNReal.ofReal (t / 2) ^ q ≤ G₁ x ^ q} :=
          measure_mono fun x hx => ENNReal.rpow_le_rpow (le_of_lt hx) hq0.le
        _ ≤ (∫⁻ x, G₁ x ^ q) / ENNReal.ofReal (t / 2) ^ q :=
          meas_ge_le_lintegral_div ((finiteCube_measurable hq.le hq0 hf₁ h₁).pow_const q).aemeasurable
            hab hab'
        _ ≤ _ := by
          rw [hQ, ENNReal.rpow_neg, ← hF₁, div_eq_mul_inv, mul_comm _ (_⁻¹), mul_assoc]
          exact mul_le_mul_right (finiteCube_diagonal hq hscalarq hf₁ h₁) _
  have h := (strongType_of_distribution_truncation_bound W Q zero_lt_one hp hpq hF hg hdist).2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at h
  have heq : (∫⁻ x, ‖g x‖ₑ ^ p ∂volume) = ∫⁻ x, G x ^ p :=
    lintegral_congr_ae (hgeg.fun_comp fun z : ℝ≥0∞ => z ^ p)
  rw [heq] at h
  have h' := ENNReal.rpow_le_rpow h hp0.le
  rwa [rpow_root_cancel _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    rpow_root_cancel _ hp0] at h'

/-- Above the diagonal, scalar strong type first gives finiteness for a finite sum.
The weighted estimate then bounds its norm with a constant independent of that sum's size. -/
private theorem finiteCube_above {p q : ℝ} (hd : 0 < d) (hq : 1 < q) (hqp : q < p) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Point d → ℂ),
      (∀ j, Measurable (f j)) → MemLp (finiteInput q f) (ENNReal.ofReal p) volume →
      (∫⁻ x, finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ p) ≤
        K * ∫⁻ x, ‖finiteInput q f x‖ₑ ^ p := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u := p / q
  let v := Real.conjExponent u
  have hu : 1 < u := (lt_div_iff₀ hq0).2 (by simpa using hqp)
  have huv : u.HolderConjugate v := .conjExponent hu
  have hqu : q * u = p := by dsimp [u]; field_simp
  have huvMul : (u - 1) * v = u := by
    rw [← huv.div_conj_eq_sub_one, div_mul_cancel₀ _ huv.symm.pos.ne']
  obtain ⟨Kp, hKp, hscalarp⟩ := cubeMaximal_moment_le hd hp
  obtain ⟨Kv, hKv, hscalarv⟩ := cubeMaximal_moment_le hd huv.symm.lt
  obtain ⟨W, _, hW⟩ := weightedScalarControl d hd q hq
  let D := ENNReal.ofReal W * Kv ^ (1 / v)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr huv.symm.pos)).2 hKv.lt_top)
  refine ⟨D ^ u, ((ENNReal.rpow_lt_top_iff_of_pos huv.pos).2 hD).ne, ?_⟩
  intro ι inst f hf hF
  let F := finiteInput q f
  let H : Point d → ℝ≥0∞ := fun x => ∑ j, cubeMaximal (f j) x ^ q
  let J : Point d → ℝ≥0∞ := fun x => ∑ j, ‖f j x‖ₑ ^ q
  have hfj j := component_memLp hq0 hf hF j
  have hfLoc j := (hfj j).locallyIntegrable (ofReal_one_le hp.le)
  have hMf j := measurable_cubeMaximal (hfLoc j)
  have hH : Measurable H := Finset.measurable_sum _ fun j _ => (hMf j).pow_const q
  have hJ : Measurable J := Finset.measurable_sum _ fun j _ => (hf j).enorm.pow_const q
  have hFJ (x : Point d) : ‖F x‖ₑ ^ p = J x ^ u := by
    change ‖finiteInput q f x‖ₑ ^ p = _
    rw [finiteInput_enorm hq0]
    change (J x ^ (1 / q)) ^ p = _
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hGH (x : Point d) :
      finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ p = H x ^ u := by
    change (H x ^ (1 / q)) ^ p = _
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  let A := ∫⁻ x, H x ^ u
  have hA : A < ∞ := by
    let c : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) ^ (u - 1)
    have hc : c < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos (sub_pos.mpr hu)).2 (ENNReal.natCast_ne_top _).lt_top
    calc
      A ≤ ∫⁻ x, c * ∑ j, cubeMaximal (f j) x ^ p := by
        apply lintegral_mono
        intro x
        simpa only [H, c, ← ENNReal.rpow_mul, hqu, Finset.card_univ] using
          ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ
            (fun j => cubeMaximal (f j) x ^ q) hu.le
      _ = c * ∑ j, ∫⁻ x, cubeMaximal (f j) x ^ p := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hMf j).pow_const p),
          lintegral_finsetSum _ (fun j _ => (hMf j).pow_const p)]
      _ < ∞ := ENNReal.mul_lt_top hc (ENNReal.sum_lt_top.2 fun j _ =>
        (hscalarp _ (hfj j)).trans_lt (ENNReal.mul_lt_top hKp.lt_top (moment_lt_top hp0 (hfj j))))
  rw [show (fun x => finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ p) =
    (fun x => H x ^ u) from funext hGH, show (fun x => ‖finiteInput q f x‖ₑ ^ p) =
    (fun x => J x ^ u) from funext hFJ]
  change A ≤ D ^ u * ∫⁻ x, J x ^ u
  by_cases hAz : A = 0
  · simp [hAz]
  let w (x : Point d) := (H x ^ (u - 1)).toReal
  let wc (x : Point d) : ℂ := (w x : ℂ)
  have hw : Measurable w := (hH.pow_const _).ennreal_toReal
  have hwc : Measurable wc := Complex.continuous_ofReal.measurable.comp hw
  have hw_nonneg (x : Point d) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hwA : (fun x => ENNReal.ofReal (w x)) =ᵐ[volume] (fun x => H x ^ (u - 1)) := by
    filter_upwards [ae_lt_top_of_moment hH huv.pos hA] with x hx
    exact ENNReal.ofReal_toReal
      ((ENNReal.rpow_lt_top_iff_of_pos (sub_pos.mpr hu)).2 hx).ne
  have hwMom : (∫⁻ x, ENNReal.ofReal (w x) ^ v) = A := by
    have heq : (fun x => ENNReal.ofReal (w x) ^ v) =ᵐ[volume] (fun x => (H x ^ (u - 1)) ^ v) :=
      hwA.fun_comp fun y : ℝ≥0∞ => y ^ v
    rw [lintegral_congr_ae heq]
    simp_rw [← ENNReal.rpow_mul, huvMul]
    rfl
  have hwLp : MemLp w (ENNReal.ofReal v) volume := by
    apply memLp_of_moment huv.symm.pos hw.aestronglyMeasurable
    simpa only [Real.enorm_of_nonneg (hw_nonneg _), hwMom]
  have hwcLp : MemLp wc (ENNReal.ofReal v) volume := by
    apply hwLp.of_le_enorm hwc.aestronglyMeasurable
    exact ae_of_all _ fun x => (enorm_complex_ofReal (w x)).le
  have hMw : Measurable (cubeMaximal wc) :=
    measurable_cubeMaximal (hwcLp.locallyIntegrable (ofReal_one_le huv.symm.lt.le))
  have hMwMom : (∫⁻ x, cubeMaximal wc x ^ v) ≤ Kv * A := by
    simpa only [wc, enorm_complex_of_nonneg (hw_nonneg _), hwMom] using hscalarv wc hwcLp
  have hweighted :
      (∫⁻ x, H x * ENNReal.ofReal (w x)) ≤ ENNReal.ofReal W *
        ∫⁻ x, J x * cubeMaximal wc x := by
    simp only [H, J, Finset.sum_mul]
    rw [lintegral_finsetSum Finset.univ
        (f := fun j x => cubeMaximal (f j) x ^ q * ENNReal.ofReal (w x))
        (fun j _ => ((hMf j).pow_const q).mul hw.ennreal_ofReal),
      lintegral_finsetSum Finset.univ (f := fun j x => ‖f j x‖ₑ ^ q * cubeMaximal wc x)
        (fun j _ => ((hf j).enorm.pow_const q).mul hMw), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hW (f j) w (hfLoc j)
      (hwLp.locallyIntegrable (ofReal_one_le huv.symm.lt.le)) (ae_of_all _ hw_nonneg)
  have hLeft : (∫⁻ x, H x * ENNReal.ofReal (w x)) = A := by
    apply lintegral_congr_ae
    filter_upwards [hwA] with x hx
    rw [hx]
    calc
      _ = H x ^ (1 : ℝ) * H x ^ (u - 1) := by rw [ENNReal.rpow_one]
      _ = H x ^ u := by
        rw [← ENNReal.rpow_add_of_nonneg 1 (u - 1) (by norm_num) (sub_nonneg.mpr hu.le),
          show (1 : ℝ) + (u - 1) = u by ring]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume huv hJ.aemeasurable hMw.aemeasurable
  have hRight : A ≤ (D * (∫⁻ x, J x ^ u) ^ (1 / u)) * A ^ (1 / v) := calc
    A = ∫⁻ x, H x * ENNReal.ofReal (w x) := hLeft.symm
    _ ≤ ENNReal.ofReal W * ∫⁻ x, J x * cubeMaximal wc x := hweighted
    _ ≤ ENNReal.ofReal W * ((∫⁻ x, J x ^ u) ^ (1 / u) * (Kv * A) ^ (1 / v)) := by
      exact mul_le_mul_right (hHolder.trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow hMwMom (one_div_pos.mpr huv.symm.pos).le) _)) _
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr huv.symm.pos).le]; unfold D; ac_rfl
  have hAR : A ^ (1 / v) ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr huv.symm.pos)).2 hA).ne
  have hARz : A ^ (1 / v) ≠ 0 := by
    exact mt (ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr huv.symm.pos)).1 hAz
  have hdiv := (ENNReal.div_le_iff hARz hAR).2 hRight
  rw [← show A ^ (1 - 1 / v) = A / A ^ (1 / v) by
      rw [ENNReal.rpow_sub 1 (1 / v) hAz hA.ne, ENNReal.rpow_one],
    show (1 : ℝ) - 1 / v = 1 / u by
      rw [sub_eq_iff_eq_add]
      simpa only [one_div] using huv.inv_add_inv_eq_one.symm] at hdiv
  simpa only [rpow_root_cancel _ huv.pos, ENNReal.mul_rpow_of_nonneg _ _ huv.nonneg] using
    ENNReal.rpow_le_rpow hdiv huv.nonneg

private theorem finiteCube_moment {p q : ℝ} (hd : 0 < d) (hp : 1 < p) (hq : 1 < q) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {ι : Type} [Fintype ι] (f : ι → Point d → ℂ),
      (∀ j, Measurable (f j)) → MemLp (finiteInput q f) (ENNReal.ofReal p) volume →
      (∫⁻ x, finiteMagnitude q (fun j => cubeMaximal (f j)) x ^ p) ≤
        K * ∫⁻ x, ‖finiteInput q f x‖ₑ ^ p := by
  rcases lt_trichotomy p q with h | rfl | h
  · exact finiteCube_below hd hp h
  · obtain ⟨K, hK, hscalar⟩ := cubeMaximal_moment_le hd hp
    exact ⟨K, hK, fun _ hf hF => finiteCube_diagonal hp hscalar hf hF⟩
  · exact finiteCube_above hd hq h

private theorem measurable_vectorMagnitude [Countable ι] (q : ℝ)
    {a : ι → Point d → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) :
    Measurable (vectorMagnitude q a) :=
  (Measurable.tsum fun j => (ha j).pow_const q).pow_const _

private theorem component_le_vectorMagnitude {q : ℝ} (hq : 0 < q)
    (a : ι → Point d → ℝ≥0∞) (j : ι) (x : Point d) :
    a j x ≤ vectorMagnitude q a x := by
  unfold vectorMagnitude
  nth_rw 1 [← root_rpow_cancel (a j x) hq]
  exact ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun i => a i x ^ q) j) (one_div_pos.mpr hq).le

private theorem countable_component_memLp {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : ι → Point d → ℂ} (hf : ∀ j, Measurable (f j))
    (hF : (∫⁻ x, vectorMagnitude q (fun j y => ‖f j y‖ₑ) x ^ p) < ∞) (j : ι) :
    MemLp (f j) (ENNReal.ofReal p) volume :=
  memLp_of_moment hp (hf j).aestronglyMeasurable
    ((lintegral_mono fun x => ENNReal.rpow_le_rpow
      (component_le_vectorMagnitude hq (fun j y => ‖f j y‖ₑ) j x) hp.le).trans_lt hF)

private theorem vectorMagnitude_eq_iSup {q : ℝ} (hq : 0 < q)
    (a : ι → Point d → ℝ≥0∞) (x : Point d) :
    vectorMagnitude q a x = ⨆ s : Finset ι, (∑ j ∈ s, a j x ^ q) ^ (1 / q) := by
  unfold vectorMagnitude
  rw [ENNReal.tsum_eq_iSup_sum]
  exact (ENNReal.orderIsoRpow _ (one_div_pos.mpr hq)).map_iSup _

private theorem vectorMagnitude_moment_eq_iSup [Countable ι] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {a : ι → Point d → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) :
    (∫⁻ x, vectorMagnitude q a x ^ p) =
      ⨆ s : Finset ι, ∫⁻ x, ((∑ j ∈ s, a j x ^ q) ^ (1 / q)) ^ p := by
  classical
  have heq (x : Point d) : vectorMagnitude q a x ^ p =
      ⨆ s : Finset ι, ((∑ j ∈ s, a j x ^ q) ^ (1 / q)) ^ p := by
    rw [vectorMagnitude_eq_iSup hq]
    exact (ENNReal.orderIsoRpow p hp).map_iSup _
  simp_rw [heq]
  apply lintegral_iSup_directed_of_measurable
  · exact fun s => ((Finset.measurable_sum s fun j _ => (ha j).pow_const q).pow_const _).pow_const _
  · intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    all_goals
      intro x
      exact ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (by simp)) (one_div_pos.mpr hq).le) hp.le

private theorem cube_vectorMaximalEstimate :
    Specs.AN06.Maximal.VectorMaximalEstimateFor (fun {_} f => Measurable f) cubeMaximal := by
  classical
  intro d hd p q hp hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨K, hK, hfinite⟩ := finiteCube_moment hd hp hq
  let C : ℝ≥0 := (K ^ (1 / p)).toNNReal
  have hC : (C : ℝ≥0∞) = K ^ (1 / p) :=
    ENNReal.coe_toNNReal ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).2 hK.lt_top).ne
  refine ⟨C, ?_⟩
  intro ι inst f hf F G hF
  have hMf j : Measurable (cubeMaximal (f j)) :=
    measurable_cubeMaximal ((countable_component_memLp hp0 hq0 hf hF j).locallyIntegrable
      (ofReal_one_le hp.le))
  have hG : Measurable G := measurable_vectorMagnitude q hMf
  have hmoment : (∫⁻ x, G x ^ p) ≤ K * ∫⁻ x, F x ^ p := by
    change (∫⁻ x, vectorMagnitude q (fun j => cubeMaximal (f j)) x ^ p) ≤ _
    rw [vectorMagnitude_moment_eq_iSup hp0 hq0 hMf]
    apply iSup_le
    intro s
    let fs (j : s) := f j
    have hfs (j : s) : Measurable (fs j) := hf j
    have hFs (x : Point d) : ‖finiteInput q fs x‖ₑ ≤ F x := by
      rw [finiteInput_enorm hq0]
      change (∑ j : s, ‖f j x‖ₑ ^ q) ^ (1 / q) ≤ F x
      rw [Finset.sum_coe_sort s (fun j => ‖f j x‖ₑ ^ q)]
      change _ ≤ vectorMagnitude q (fun j y => ‖f j y‖ₑ) x
      rw [vectorMagnitude_eq_iSup hq0]
      exact le_iSup (fun t : Finset ι => (∑ i ∈ t, ‖f i x‖ₑ ^ q) ^ (1 / q)) s
    have hFsMom : (∫⁻ x, ‖finiteInput q fs x‖ₑ ^ p) ≤ ∫⁻ x, F x ^ p :=
      lintegral_mono fun x => ENNReal.rpow_le_rpow (hFs x) hp0.le
    have hFsLp : MemLp (finiteInput q fs) (ENNReal.ofReal p) volume :=
      memLp_of_moment hp0 (measurable_finiteInput q hfs).aestronglyMeasurable (hFsMom.trans_lt hF)
    have h := (hfinite fs hfs hFsLp).trans (mul_le_mul_right hFsMom K)
    exact (show (∫⁻ x, ((∑ j ∈ s, cubeMaximal (f j) x ^ q) ^ (1 / q)) ^ p) =
      (∫⁻ x, finiteMagnitude q (fun j => cubeMaximal (fs j)) x ^ p) by
        apply lintegral_congr
        intro x
        simp only [finiteMagnitude, fs, Finset.sum_coe_sort s (fun j => cubeMaximal (f j) x ^ q)]
      ).trans_le h
  refine ⟨hG, ae_lt_top_of_moment hG hp0 (hmoment.trans_lt (ENNReal.mul_lt_top hK.lt_top hF)), ?_⟩
  simpa only [hC, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le] using
    ENNReal.rpow_le_rpow hmoment (one_div_pos.mpr hp0).le

private theorem measurable_uncenteredBall (f : Point d → ℂ) :
    Measurable (uncenteredBallMaximal f) := by
  apply measurable_of_Ioi
  intro a
  have heq : {x | a < uncenteredBallMaximal f x} =
      ⋃ c : Point d, ⋃ r : ℝ, ⋃ (_ : 0 < r) (_ : a < ballAverage f c r), Metric.ball c r := by
    ext x
    simp only [mem_ofPred_eq, uncenteredBallMaximal, lt_iSup_iff, mem_iUnion]
    constructor
    · rintro ⟨c, r, hr, hx, ha⟩
      exact ⟨c, r, hr, ha, hx⟩
    · rintro ⟨c, r, hr, ha, hx⟩
      exact ⟨c, r, hr, hx, ha⟩
  change MeasurableSet {x | a < uncenteredBallMaximal f x}
  rw [heq]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet

private theorem measurable_centeredCube (f : Point d → ℂ) :
    Measurable (centeredCubeMaximal f) := by
  apply measurable_of_Ioi
  intro a
  apply IsOpen.measurableSet
  refine Metric.isOpen_iff.2 ?_
  intro x hx
  change a < ⨆ ℓ : {ℓ : ℝ // 0 < ℓ}, absAverage f (x, ℓ) at hx
  obtain ⟨ℓ, hℓ⟩ := lt_iSup_iff.1 hx
  let Q : Cube d := (x, ℓ)
  let N := ∫⁻ z in cubeSet Q, ‖f z‖ₑ
  have hzero (R : Cube d) : volume (cubeSet R) ≠ 0 := by
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr R.2.property).ne' d
  have htop (R : Cube d) : volume (cubeSet R) ≠ ∞ := by
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have ha : a ≠ ∞ := (hℓ.trans_le le_top).ne
  have ht : a * volume (cubeSet Q) < N :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (hzero Q)) (Or.inl (htop Q))).1 hℓ
  let V : ℝ → ℝ≥0∞ := fun L => a * ENNReal.ofReal L ^ d
  have hV : Continuous V := (ENNReal.continuous_const_mul ha).comp
    ((ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal)
  have hVl : V ℓ < N := by
    simpa only [V, volume_cubeSet] using ht
  have hnear : {L | V L < N} ∈ 𝓝[>] (ℓ : ℝ) :=
    nhdsWithin_le_nhds ((isOpen_lt hV continuous_const).mem_nhds hVl)
  obtain ⟨L, hL, hLN⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hnear)
  change (ℓ : ℝ) < L at hL
  let Lp : {L : ℝ // 0 < L} := ⟨L, ℓ.property.trans hL⟩
  refine ⟨(L - ℓ) / 2, by linarith, ?_⟩
  intro y hy
  let R : Cube d := (y, Lp)
  have hQR : cubeSet Q ⊆ cubeSet R := by
    intro z hz i
    have hxy : |x i - y i| ≤ dist x y := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
        (PiLp.norm_apply_le (x - y) i)
    have hdist : dist x y < (L - ℓ) / 2 := by
      rw [dist_comm]
      exact hy
    have hzi : |z i - x i| ≤ (ℓ : ℝ) / 2 := hz i
    change |z i - y i| ≤ L / 2
    linarith [abs_sub_le (z i) (x i) (y i)]
  have hR : a < absAverage f R := by
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (hzero R)) (Or.inl (htop R))).2
    rw [volume_cubeSet]
    exact (show V L < N from hLN).trans_le (lintegral_mono_set hQR)
  exact hR.trans_le (le_iSup (fun l => absAverage f (y, l)) Lp)

private theorem vectorMagnitude_le_mul {q : ℝ} (hq : 0 < q) {a b : ι → Point d → ℝ≥0∞}
    {A : ℝ≥0∞} (hab : ∀ j x, a j x ≤ A * b j x) (x : Point d) :
    vectorMagnitude q a x ≤ A * vectorMagnitude q b x := by
  unfold vectorMagnitude
  calc
    _ ≤ (∑' j, (A * b j x) ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j =>
        ENNReal.rpow_le_rpow (hab j x) hq.le) (one_div_pos.mpr hq).le
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.tsum_mul_left,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le, root_rpow_cancel _ hq]

private theorem vectorMaximalEstimate_of_comparison
    {M : Specs.AN06.Geometry.CubeMaximalType}
    (hM : ∀ (d : ℕ), 0 < d → ∀ f : Point d → ℂ, Measurable (M f))
    (hcomp : ∀ (d : ℕ), 0 < d → ∃ A : ℝ≥0∞, A < ∞ ∧
      ∀ (f : Point d → ℂ) x, M f x ≤ A * cubeMaximal f x) :
    Specs.AN06.Maximal.VectorMaximalEstimateFor (fun {_} f => Measurable f) M := by
  intro d hd p q hp hq
  obtain ⟨A, hA, hAM⟩ := hcomp d hd
  obtain ⟨C, hC⟩ := cube_vectorMaximalEstimate d hd p q hp hq
  have hAC : (A * (C : ℝ≥0∞)) < ∞ := ENNReal.mul_lt_top hA ENNReal.coe_lt_top
  refine ⟨(A * (C : ℝ≥0∞)).toNNReal, ?_⟩
  intro ι inst f hf F G hF
  obtain ⟨_, hfin, hnorm⟩ := hC f hf hF
  let Gcube := vectorMagnitude q (fun j => cubeMaximal (f j))
  have hG : Measurable G := measurable_vectorMagnitude q fun j => hM d hd (f j)
  have hle (x : Point d) : G x ≤ A * Gcube x :=
    vectorMagnitude_le_mul (zero_lt_one.trans hq) (fun j y => hAM (f j) y) x
  refine ⟨hG, ?_, ?_⟩
  · filter_upwards [hfin] with x hx
    exact (hle x).trans_lt (ENNReal.mul_lt_top hA hx)
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hroot : 0 < 1 / p := one_div_pos.mpr hp0
    rw [ENNReal.coe_toNNReal hAC.ne]
    calc
      _ ≤ (∫⁻ x, (A * Gcube x) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hle x) hp0.le) hroot.le
      _ = A * (∫⁻ x, Gcube x ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul _ ((measurable_vectorMagnitude q fun j =>
          measurable_cubeMaximal ((countable_component_memLp hp0 (zero_lt_one.trans hq) hf hF j
          ).locallyIntegrable (ofReal_one_le hp.le))).pow_const p),
          ENNReal.mul_rpow_of_nonneg _ _ hroot.le, root_rpow_cancel _ hp0]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hnorm _

private theorem absAverage_congr_ae {f g : Point d → ℂ}
    (hfg : f =ᵐ[volume] g) (Q : Cube d) :
    absAverage f Q = absAverage g Q := by
  change (∫⁻ y in cubeSet Q, ‖f y‖ₑ) / _ = (∫⁻ y in cubeSet Q, ‖g y‖ₑ) / _
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  rw [hy]

private theorem cubeMaximal_congr_ae {f g : Point d → ℂ} (hfg : f =ᵐ[volume] g) :
    cubeMaximal f = cubeMaximal g := by
  funext x
  exact iSup_congr fun Q => iSup_congr fun _ => absAverage_congr_ae hfg Q

private theorem centeredCubeMaximal_congr_ae {f g : Point d → ℂ} (hfg : f =ᵐ[volume] g) :
    centeredCubeMaximal f = centeredCubeMaximal g := by
  funext x
  exact iSup_congr fun l => absAverage_congr_ae hfg (x, l)

private theorem vectorMaximalEstimate_of_ae_congr
    {M : Specs.AN06.Geometry.CubeMaximalType}
    (hcongr : ∀ {d : ℕ} {f g : Point d → ℂ}, f =ᵐ[volume] g → M f = M g)
    (h : Specs.AN06.Maximal.VectorMaximalEstimateFor (fun {_} f => Measurable f) M) :
    Specs.AN06.Maximal.VectorMaximalEstimate M := by
  intro d hd p q hp hq
  obtain ⟨C, hC⟩ := h d hd p q hp hq
  refine ⟨C, ?_⟩
  intro ι inst f hf F G hF
  let g (j : ι) := (hf j).mk (f j)
  have hg j : Measurable (g j) := (hf j).measurable_mk
  have hfg (j : ι) : f j =ᵐ[volume] g j := (hf j).ae_eq_mk
  have hG : G = vectorMagnitude q (fun j => M (g j)) := by
    have hMg : (fun j => M (f j)) = (fun j => M (g j)) := funext fun j => hcongr (hfg j)
    exact congrArg (vectorMagnitude q) hMg
  have hF' : (∫⁻ x, F x ^ p) = ∫⁻ x, vectorMagnitude q (fun j y => ‖g j y‖ₑ) x ^ p := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.2 hfg] with x hx
    simp only [F, vectorMagnitude, hx]
  rw [hG, hF']
  exact hC g hg (hF' ▸ hF)

/-- Fefferman–Stein's strong `Lp(ℓq)` inequality for Euclidean
uncentered and centered maximal operators over cubes and balls. -/
theorem vectorFeffermanStein : Specs.AN06.Maximal.VectorFeffermanStein := by
  refine ⟨vectorMaximalEstimate_of_ae_congr cubeMaximal_congr_ae cube_vectorMaximalEstimate,
    vectorMaximalEstimate_of_ae_congr uncenteredBallMaximal_congr ?_,
    vectorMaximalEstimate_of_ae_congr centeredBallMaximal_congr ?_,
    vectorMaximalEstimate_of_ae_congr centeredCubeMaximal_congr_ae ?_⟩
  · apply vectorMaximalEstimate_of_comparison (fun _ _ f => measurable_uncenteredBall f)
    intro d hd
    obtain ⟨A, _, _, hA, _, _, h⟩ := ball_cube_maximal_comparison (d := d) hd
    exact ⟨A, hA, fun f x => (h f x).1.trans
      (mul_le_mul_right (centeredCubeMaximal_le_uncentered f x) A)⟩
  · apply vectorMaximalEstimate_of_comparison (fun d hd f => centeredBallMaximal_measurable d hd f)
    intro d hd
    obtain ⟨A, _, _, hA, _, _, h⟩ := centeredBall_cube_maximal_comparison (d := d) hd
    exact ⟨A, hA, fun f x => (h f x).1⟩
  · apply vectorMaximalEstimate_of_comparison (fun _ _ f => measurable_centeredCube f)
    exact fun _ _ => ⟨1, ENNReal.one_lt_top, fun f x => by
      simpa only [one_mul] using centeredCubeMaximal_le_uncentered f x⟩

end

end AN06.Maximal
