import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_FINITE_REP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_METRIC
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TypeFinite

noncomputable section
open scoped ENNReal
namespace JointAnalysis.AN08.Rademacher
open SignLaw
universe u v
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {N : ℕ}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem powerSum_le {ι : Type} [Fintype ι] (x : ι → X) (y : ι → Y)
    {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (h : ∀ i, ‖x i‖ ≤ d * ‖y i‖) :
    (∑ i, ‖x i‖ ^ p) ≤ d ^ p * ∑ i, ‖y i‖ ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow hd (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le

private theorem root_le {a b p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ d ^ p * b) :
    a ^ (1 / p) ≤ d * b ^ (1 / p) := by
  have H := Real.rpow_le_rpow ha h (by positivity : 0 ≤ 1 / p)
  rwa [Real.mul_rpow (Real.rpow_nonneg hd _) hb, ← Real.rpow_mul hd,
    mul_one_div_cancel hp.ne', Real.rpow_one] at H

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem list_le {x : Fin N → X} {y : Fin N → Y}
    {p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (h : ∀ i, ‖x i‖ ≤ d * ‖y i‖) :
    listNorm p x ≤ d * listNorm p y := by
  unfold listNorm
  exact root_le hp hd (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (powerSum_le x y hp hd h)

private theorem mean_le {x : Fin N → X} {y : Fin N → Y}
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ ω, ‖signSum x ω‖ ≤ d * ‖signSum y ω‖) :
    quadraticMean x ≤ d * quadraticMean y := by
  unfold quadraticMean moment
  rw [expectation_eq, expectation_eq]
  apply root_le (by norm_num) hd (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (powerSum_le _ _ (by norm_num) hd h) (by positivity)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem cot_le {x : Fin N → X} {y : Fin N → Y}
    {q : ℝ≥0∞} {d : ℝ} (hq : 2 ≤ q) (hd : 0 ≤ d) (h : ∀ i, ‖x i‖ ≤ d * ‖y i‖) :
    cotypeNorm q x ≤ d * cotypeNorm q y := by
  unfold cotypeNorm
  split
  · apply (Real.le_toNNReal_iff_coe_le (mul_nonneg hd (NNReal.coe_nonneg _))).mp
    refine Finset.sup_le fun i hi => ?_
    apply (Real.le_toNNReal_iff_coe_le (mul_nonneg hd (NNReal.coe_nonneg _))).mpr
    exact (h i).trans (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ‖y j‖₊) hi)) hd)
  · next hfin =>
      exact list_le (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (by norm_num) hq)) hfin) hd h

private theorem approximate [CompleteSpace Y] (hr : BM.FinitelyRepresentableIn ℝ Y X)
    (y : Fin N → Y) {η : ℝ} (hη : 0 < η) :
    ∃ x : Fin N → X, (∀ i, ‖x i‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ (1+η) * ‖x i‖) ∧
      ∀ ω, ‖signSum x ω‖ ≤ ‖signSum y ω‖ ∧
        ‖signSum y ω‖ ≤ (1+η) * ‖signSum x ω‖ := by
  let E := Submodule.span ℝ (Set.range y)
  let z : Fin N → E := fun i => ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  cases subsingleton_or_nontrivial E with
  | inl hs =>
    have hz (i : Fin N) : y i = 0 :=
      congrArg (fun a : E => (a : Y)) (Subsingleton.elim (z i) 0)
    exact ⟨fun _ => 0, by simp [signSum, hz]⟩
  | inr hn =>
    have hf : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
    obtain ⟨F, hF, hfF, he, hd⟩ := hr E hn hf η hη
    obtain ⟨U, hu, hv⟩ := (BM.attainment he).2
    have hb := BM.bounds U hu.le (hv.le.trans hd)
    let x : Fin N → X := fun i => U (z i)
    refine ⟨x, fun i => hb (z i), fun ω => ?_⟩
    have hx : signSum x ω = F.subtype (U (signSum z ω)) := by
      simp [signSum, map_sum, x]
    have hy : signSum y ω = E.subtype (signSum z ω) := by
      simp [signSum, map_sum, z]
    rw [hx, hy]
    exact hb _

open Filter Topology in
private theorem transfer_bound {a b T : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ c : ℝ, c ≤ b ∧ b ≤ (1+η)*c ∧ a ≤ (1+η)*(T*c)) :
    a ≤ T*b := by
  rcases le_total T 0 with ht | ht
  · obtain ⟨c, _, hc, ha⟩ := h 1 one_pos
    rw [mul_left_comm] at ha
    exact ha.trans (mul_le_mul_of_nonpos_left hc ht)
  · have lim : Tendsto (fun η : ℝ => (1+η)*(T*b)) (𝓝[>] 0) (𝓝 (T*b)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))).mul_const (T*b)
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with η hη
    change 0 < η at hη
    obtain ⟨c, hc, _, ha⟩ := h η hη
    exact ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc ht) (by positivity))

variable [CompleteSpace Y]

theorem typeFinite (hr : BM.FinitelyRepresentableIn ℝ Y X)
    {p T : ℝ} (ht : hasType X p T) : hasType Y p T := by
  refine ⟨ht.1, fun {n} y => ?_⟩
  have hp := lt_of_lt_of_le zero_lt_one ht.1.1
  apply transfer_bound
  intro η hη
  obtain ⟨x, h, hs⟩ := approximate hr y hη
  have hd : 0 ≤ 1 + η := by positivity
  refine ⟨listNorm p x, ?_, list_le hp hd (fun i => (h i).2), ?_⟩
  · simpa only [one_mul] using (list_le (x := x) (y := y) hp zero_le_one
      (fun i => by rw [one_mul]; exact (h i).1))
  · exact (mean_le (y := x) hd (fun ω => (hs ω).2)).trans
      (mul_le_mul_of_nonneg_left (ht.2 x) hd)

theorem cotypeFinite (hr : BM.FinitelyRepresentableIn ℝ Y X)
    {q : ℝ≥0∞} {C : ℝ} (ht : hasCotype X q C) : hasCotype Y q C := by
  refine ⟨ht.1, fun {n} y => ?_⟩
  apply transfer_bound
  intro η hη
  obtain ⟨x, h, hs⟩ := approximate hr y hη
  have hd : 0 ≤ 1 + η := by positivity
  refine ⟨quadraticMean x, ?_, mean_le hd (fun ω => (hs ω).2), ?_⟩
  · simpa only [one_mul] using (mean_le (x := x) (y := y) zero_le_one
      (fun ω => by rw [one_mul]; exact (hs ω).1))
  · exact (cot_le (y := x) ht.1 hd (fun i => (h i).2)).trans
      (mul_le_mul_of_nonneg_left (ht.2 x) hd)

end JointAnalysis.AN08.Rademacher
