import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIidEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace A056
universe u

private theorem sum_pair_indicators {d N : ℕ} (x : Fin N → E d)
    (hx : Function.Injective x) (r : ℝ≥0) :
    (∑ p ∈ (univ : Finset (Fin N)).offDiag,
      if dist (x p.1) (x p.2) ≤ (r : ℝ) then (1 : ℝ) else 0) =
    2 * (sampleEdgeCount x r : ℝ) := by
  classical
  let e := Equiv.ofInjective x hx
  let G := geometricGraph (Set.range x) r
  let := (Set.finite_range x).fintype
  have h : ∀ p ∈ (univ : Finset (Fin N)).offDiag.filter
      (fun p => dist (x p.1) (x p.2) ≤ (r : ℝ)), G.Adj (e p.1) (e p.2) := by
    intro p hp
    obtain ⟨hp, hr⟩ := mem_filter.mp hp
    exact ⟨e.injective.ne (mem_offDiag.mp hp).2.2, hr⟩
  have hc : ((univ : Finset (Fin N)).offDiag.filter
      (fun p => dist (x p.1) (x p.2) ≤ (r : ℝ))).card = (univ : Finset G.Dart).card := by
    refine card_bij (fun p hp => ⟨(e p.1, e p.2), h p hp⟩) (by simp) ?_ ?_
    · intro p hp q hq he
      exact Prod.ext (e.injective (congrArg (fun a : G.Dart => a.fst) he))
        (e.injective (congrArg (fun a : G.Dart => a.snd) he))
    · intro a _
      obtain ⟨i, hi⟩ := e.surjective a.fst
      obtain ⟨j, hj⟩ := e.surjective a.snd
      have ha := a.adj
      rw [← hi, ← hj] at ha
      refine ⟨(i,j), mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
        fun hij => ha.ne (congrArg e hij)⟩, ha.2⟩, ?_⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hi hj)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hc, card_univ,
    G.dart_card_eq_twice_card_edges]
  simp only [sampleEdgeCount, geometricEdgeCount, G, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Nat.cast_mul, Nat.cast_ofNat]

theorem iidEdges :
  ∀ {d N : ℕ}, 1 ≤ d → ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (E d)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (X : Fin N → Ω → E d), iIndepFun X P → (∀ i, HasLaw (X i) ν P) →
    ∀ r : ℝ≥0,
    (∀ᵐ w ∂P, Function.Injective (fun i => X i w)) ∧
    Integrable (fun w => (sampleEdgeCount (fun i => X i w) r : ℝ)) P ∧
    (∫ w, (sampleEdgeCount (fun i => X i w) r : ℝ) ∂P) =
      (N.choose 2 : ℝ) * ∫ x, ∫ y, (if dist x y ≤ (r : ℝ) then (1 : ℝ) else 0) ∂ν ∂ν ∧
    (N ≤ 1 ∨ r = 0 → (∫ w, (sampleEdgeCount (fun i => X i w) r : ℝ) ∂P) = 0) := by
  intro d N _ Ω _ P _ ν _ _ X hind hlaw r
  have pairLaw (i j : Fin N) (h : i ≠ j) :
      HasLaw (fun w => (X i w, X j w)) (ν.prod ν) P :=
    (hind.indepFun h).hasLaw_prod (hlaw i) (hlaw j)
  have hdiag : ∀ᵐ z ∂ν.prod ν, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    filter_upwards with x
    simp [ae_iff, eq_comm (a := x)]
  have hinj : ∀ᵐ w ∂P, Function.Injective (fun i => X i w) := by
    have h : ∀ᵐ w ∂P, ∀ i j, i ≠ j → X i w ≠ X j w := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      have hne := ((pairLaw i j hij).ae_iff (p := fun z => z.1 ≠ z.2)
        (measurableSet_setOfPred.mp (measurableSet_eq_fun measurable_fst measurable_snd).compl)).2 hdiag
      exact hne.mono fun w hw _ => hw
    filter_upwards [h] with w hw i j he
    exact by_contra fun hij => hw i j hij he
  let f := fun z : E d × E d => if dist z.1 z.2 ≤ (r : ℝ) then (1 : ℝ) else 0
  have hf : Integrable f (ν.prod ν) := by
    have hs : MeasurableSet {z : E d × E d | dist z.1 z.2 ≤ (r : ℝ)} :=
      measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
    refine ((integrable_const (μ := ν.prod ν) (1 : ℝ)).indicator hs).congr ?_
    filter_upwards with z
    by_cases h : dist z.1 z.2 ≤ (r : ℝ) <;> simp only [Set.indicator, Set.mem_ofPred_eq, f, h, ite_true, ite_false]
  let s := (univ : Finset (Fin N)).offDiag
  let g := fun p : Fin N × Fin N => f ∘ (fun w => (X p.1 w, X p.2 w))
  have hg : ∀ p ∈ s, Integrable (g p) P := fun p hp =>
    (pairLaw _ _ (mem_offDiag.mp hp).2.2).integrable_comp hf
  let C := fun w => (sampleEdgeCount (fun i => X i w) r : ℝ)
  have he : (fun w => ∑ p ∈ s, g p w) =ᵐ[P] fun w => 2 * C w := by
    filter_upwards [hinj] with w hw
    exact sum_pair_indicators _ hw r
  have hi := (integrable_finsetSum s hg).congr he
  have hc : Integrable C P := by
    simpa using hi.div_const 2
  have hs : s.card = 2 * N.choose 2 := by
    simp only [s, offDiag_card, card_univ, Fintype.card_fin, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    rw [Nat.mul_sub_one]
  have result : (∫ w, C w ∂P) = (N.choose 2 : ℝ) * ∫ z, f z ∂ν.prod ν := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [← integral_const_mul, ← integral_congr_ae he, integral_finsetSum s hg]
    have hsum : ∀ p ∈ s, (∫ w, g p w ∂P) = ∫ z, f z ∂ν.prod ν :=
      fun p hp => (pairLaw _ _ (mem_offDiag.mp hp).2.2).integral_comp hf.aestronglyMeasurable
    rw [sum_congr rfl hsum, sum_const, nsmul_eq_mul, hs, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  refine ⟨hinj, hc, result.trans ?_, ?_⟩
  · rw [integral_prod f hf]
  · intro h
    rw [result]
    rcases h with h | h
    · simp [Nat.choose_eq_zero_of_lt (show N < 2 by omega)]
    · have hz : f =ᵐ[ν.prod ν] fun _ => 0 := by
        filter_upwards [hdiag] with z hz
        simp [f, h, hz]
      rw [integral_congr_ae hz, integral_zero, mul_zero]

end A056
