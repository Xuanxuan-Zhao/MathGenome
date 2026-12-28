import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEquation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BindingBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped RealInnerProductSpace ENNReal Topology
open FourVolumeAnalysis.AN17.MassEnergy.Spec
namespace FourVolumeAnalysis.AN17.MassEquation

open private BindingBounds.norms BindingBounds.small from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.BindingBounds

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℝ} {d : ℕ}

private theorem point (hp : 2 ≤ p) (a b : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖a + s • b‖ ^ p)
      (p * (‖a + t • b‖ ^ (p - 2) * ⟪a + t • b, b⟫)) t := by
  have h : HasDerivAt (fun s : ℝ => a + s • b) b t := by
    simpa using ((hasDerivAt_id' t).smul_const b).const_add a
  have h' := h.norm_sq.rpow_const (p := p / 2) (Or.inr (by linarith))
  simp only [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show 2 * (p / 2) = p by ring, show 2 * (p / 2 - 1) = p - 2 by ring] at h'
  convert h' using 1
  ring

private theorem bound (hp : 2 ≤ p) (a b : E) {t : ℝ} (ht : ‖t‖ < 1) :
    ‖p * (‖a + t • b‖ ^ (p - 2) * ⟪a + t • b, b⟫)‖ ≤
      p * (‖a‖ + ‖b‖) ^ p := by
  have pp : 0 ≤ p := by linarith
  have h : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.le
  have hb : ‖b‖ ≤ ‖a‖ + ‖b‖ := le_add_of_nonneg_left (norm_nonneg _)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg pp, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ pp
  refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h (by linarith : 0 ≤ p - 2))
    ((norm_inner_le_norm _ _).trans (mul_le_mul h hb (norm_nonneg _) (by positivity)))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← sq, ← Real.rpow_two, ← Real.rpow_add_of_nonneg (by positivity) (by linarith)
    (by norm_num), sub_add_cancel]

private theorem powerDeriv {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u h : α → E} (hp : 2 ≤ p) (hu : MemLp u (ENNReal.ofReal p) μ)
    (hh : MemLp h (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖u x + t • h x‖ ^ p ∂μ)
      (p * ∫ x, ‖u x‖ ^ (p - 2) * ⟪u x, h x⟫ ∂μ) 0 := by
  have pp : 0 < p := by linarith
  have hi := hu.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hb := (hu.norm.add hh.norm).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal pp.le, Pi.add_apply, Real.norm_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hi hb
  have hm := hu.aestronglyMeasurable
  have hn := hh.aestronglyMeasurable
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) x => ‖u x + t • h x‖ ^ p)
    (F' := fun (t : ℝ) x => p * (‖u x + t • h x‖ ^ (p - 2) * ⟪u x + t • h x, h x⟫))
    (bound := fun x => p * (‖u x‖ + ‖h x‖) ^ p)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t => by fun_prop)
    (by simpa using hi) (by simp only [zero_smul, add_zero]; fun_prop)
    (Eventually.of_forall fun x t ht => bound hp _ _ (by simpa [Metric.mem_ball] using ht))
    (hb.const_mul p) (Eventually.of_forall fun x t _ => point hp _ _ t)
  simpa only [zero_smul, add_zero, integral_const_mul] using H.2


private theorem quadAux {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2)
    {α : Type} [MeasurableSpace α] {μ : Measure α} (u h : Lp E q μ) :
    HasDerivAt (fun t : ℝ => ‖u + t • h‖ ^ 2) (2 * ∫ x, ⟪u x, h x⟫ ∂μ) 0 := by
  subst q
  have H : HasDerivAt (fun t : ℝ => u + t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add u
  simpa only [zero_smul, add_zero, L2.inner_def] using H.norm_sq

private abbrev Field (d : ℕ) (E : Type) [NormedAddCommGroup E] :=
  Lp E Exponent.two.ennreal (domainMeasure (⊤ : Opens (Domain d)))

private theorem quad (u h : Field d E) :
    HasDerivAt (fun t : ℝ => ‖u + t • h‖ ^ 2) (2 * ∫ x, ⟪u x, h x⟫) 0 := by
  have H := quadAux (by norm_num [Exponent.two, Exponent.ennreal]) u h
  simpa only [domainMeasure, Opens.coe_top, Measure.restrict_univ] using H

private abbrev V (d : ℕ) := value (⊤ : Opens (Domain d)) 1 Exponent.two
private abbrev G (d : ℕ) := gradient (⊤ : Opens (Domain d)) 1 Exponent.two
private def P (p : ℝ) (u : Space d) := ∫ x, ‖V d u x‖ ^ p

private theorem scaleP (u : Space d) {c : ℝ} (hc : 0 < c) :
    P p (c • u) = c ^ p * P p u := by
  unfold P
  rw [map_smul, ← integral_const_mul]
  apply integral_congr_ae
  have H := Lp.coeFn_smul c (V d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at H
  filter_upwards [H] with x hx
  rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _)]

variable [NeZero d]

private theorem mem (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (u : Space d) :
    MemLp (V d u) (ENNReal.ofReal p) volume := by
  obtain ⟨_, _, H⟩ := WholeSobolev.interpolation d (Nat.pos_of_ne_zero (NeZero.ne d)) _
    (BindingBounds.admissible hp)
  apply (H u).1.of_le
  · simpa only [domainMeasure, Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (V d u)).aestronglyMeasurable
  exact (BindingBounds.norms u).mono fun _ hx => hx.ge

private theorem derivP (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (u h : Space d) :
    HasDerivAt (fun t : ℝ => P p (u + t • h))
      (p * ∫ x, ‖V d u x‖ ^ (p - 2) * ⟪V d u x, V d h x⟫) 0 := by
  apply (powerDeriv hp.1.le (mem hp u) (mem hp h)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  unfold P
  dsimp only
  rw [map_add, map_smul]
  apply integral_congr_ae
  have A := Lp.coeFn_add (V d u) (t • V d h)
  have B := Lp.coeFn_smul t (V d h)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at A B
  filter_upwards [A, B] with x hx hy
  rw [hx, Pi.add_apply, hy, Pi.smul_apply]

private theorem negative (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (u : Space d)
    (hm : 0 < MassValue u)
    (minimal : ∀ v : Space d, MassValue v = MassValue u → EnergyValue p hp u ≤ EnergyValue p hp v) :
    EnergyValue p hp u < 0 := by
  have pp : 0 < p := by linarith [hp.1]
  have hi := (mem hp u).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal pp.le] at hi
  have hpos : 0 < P p u := by
    have hn : 0 ≤ᵐ[volume] fun x => ‖V d u x‖ ^ p := Eventually.of_forall fun x =>
      Real.rpow_nonneg (norm_nonneg _) _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    have hv : V d u = 0 := by
      apply Lp.ext
      apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
      simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hz] with x hx
      change ‖V d u x‖ ^ p = 0 at hx
      exact norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp hx).1
    change 0 < ‖V d u‖ ^ 2 at hm
    simp [hv] at hm
  obtain ⟨r, hr, hneg⟩ := BindingBounds.small (A := ‖G d u‖ ^ 2 / 2)
    (BindingBounds.exponent_bounds hp).2 (div_pos hpos pp)
  obtain ⟨T, hT⟩ := MassScaling.scaling r hr (0 : Domain d)
  obtain ⟨_, _, ht, hg, hP⟩ := hT u
  apply lt_of_le_of_lt (minimal _ ht)
  unfold EnergyValue
  rw [hg, hP p, sub_neg, mul_div_assoc, mul_div_assoc]
  exact hneg

private theorem normalization {M : ℝ → ℝ} {m b : ℝ} (hm : 0 < m) (hM : M 0 = m)
    (h : HasDerivAt M (2 * b) 0) :
    HasDerivAt (fun t => Real.sqrt m / Real.sqrt (M t)) (-b / m) 0 := by
  have hs : 0 < Real.sqrt m := by positivity
  have H := (hasDerivAt_const (0 : ℝ) (Real.sqrt m)).div
    (h.sqrt (by rw [hM]; positivity)) (by rw [hM]; positivity)
  rw [hM, Real.sq_sqrt hm.le] at H
  convert H using 1
  field_simp
  ring

private theorem stationary {c A B : ℝ → ℝ} {m a b z : ℝ}
    (hm : 0 < m) (hp : 2 < p) (hc : c 0 = 1)
    (dc : HasDerivAt c (-b / m) 0)
    (da : HasDerivAt A (2 * a) 0)
    (db : HasDerivAt B (p * z) 0)
    (hmin : IsLocalMin (fun t => c t ^ 2 * A t / 2 - c t ^ p * B t / p) 0) :
    a + (B 0 - A 0) / m * b = z := by
  have pp : 0 < p := by linarith
  have H := hmin.hasDerivAt_eq_zero ((((dc.pow 2).mul da).div_const 2).sub
    (((dc.rpow_const (p := p) (Or.inr (by linarith))).mul db).div_const p))
  simp only [Pi.pow_apply, hc, one_pow, Real.one_rpow, Nat.cast_ofNat] at H
  field_simp at H ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem weakEquation : Spec.WeakEquation := by
  intro d hd p hp m hm u hu he
  have minimal (v : Space d) (hv : MassValue v = MassValue u) :
      EnergyValue p hp u ≤ EnergyValue p hp v := by
    apply EReal.coe_le_coe_iff.mp
    rw [he]
    exact sInf_le ⟨v, hv.trans hu, rfl⟩
  have pp : 0 < p := by linarith [hp.1]
  change 0 < (P p u - ‖G d u‖ ^ 2) / m ∧ ∀ h : Space d,
    (∫ x, ⟪G d u x, G d h x⟫) + (P p u - ‖G d u‖ ^ 2) / m *
      (∫ x, ⟪V d u x, V d h x⟫) = ∫ x, ‖V d u x‖ ^ (p - 2) * ⟪V d u x, V d h x⟫
  constructor
  · have hn := negative hp u (hu.symm ▸ hm) minimal
    change ‖G d u‖ ^ 2 / 2 - P p u / p < 0 at hn
    apply div_pos _ hm
    have h := (lt_div_iff₀ pp).mp (sub_neg.mp hn)
    nlinarith [mul_nonneg (sq_nonneg ‖G d u‖) (sub_nonneg.mpr hp.1.le)]
  intro h
  let w := fun t : ℝ => u + t • h
  let M := fun t => MassValue (w t)
  let c := fun t => Real.sqrt m / Real.sqrt (M t)
  let A := fun t => ‖G d (w t)‖ ^ 2
  let B := fun t => P p (w t)
  have hw : w 0 = u := by simp [w]
  have hM : M 0 = m := by simp only [M, hw, hu]
  have hc : c 0 = 1 := by simp only [c, hM, div_self (by positivity : Real.sqrt m ≠ 0)]
  have dm : HasDerivAt M (2 * ∫ x, ⟪V d u x, V d h x⟫) 0 := by
    change HasDerivAt (fun t : ℝ => ‖V d (u + t • h)‖ ^ 2) _ _
    simp only [map_add, map_smul]
    exact quad _ _
  have da : HasDerivAt A (2 * ∫ x, ⟪G d u x, G d h x⟫) 0 := by
    simp only [A, w, map_add, map_smul]
    exact quad _ _
  have db : HasDerivAt B (p * ∫ x, ‖V d u x‖ ^ (p - 2) * ⟪V d u x, V d h x⟫) 0 :=
    derivP hp u h
  have hmin : IsLocalMin (fun t => c t ^ 2 * A t / 2 - c t ^ p * B t / p) 0 := by
    filter_upwards [dm.continuousAt.eventually (lt_mem_nhds (show 0 < M 0 by rwa [hM]))] with t ht
    change 0 < M t at ht
    have hct : 0 < c t := by unfold c; positivity
    have mass : MassValue (c t • w t) = MassValue u := by
      rw [hu]
      change ‖V d (c t • w t)‖ ^ 2 = m
      rw [map_smul, norm_smul, Real.norm_of_nonneg hct.le, mul_pow]
      change c t ^ 2 * M t = m
      unfold c
      rw [div_pow, Real.sq_sqrt hm.le, Real.sq_sqrt ht.le,
        div_mul_cancel₀ _ ht.ne']
    have ht' := minimal _ mass
    change ‖G d u‖ ^ 2 / 2 - P p u / p ≤
      ‖G d (c t • w t)‖ ^ 2 / 2 - P p (c t • w t) / p at ht'
    rw [map_smul, norm_smul, Real.norm_of_nonneg hct.le, mul_pow, scaleP _ hct] at ht'
    simpa only [hc, one_pow, Real.one_rpow, one_mul, A, B, hw] using ht'
  simpa only [A, B, hw] using stationary hm hp.1 hc (normalization hm hM dm) da db hmin

end FourVolumeAnalysis.AN17.MassEquation
