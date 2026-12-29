import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_08
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace FourVolumes.EQ02.D03_04
open D02_08
variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ}
local notation "M" => Matrix (Fin n) (Fin n) 𝕂

private theorem limit_of_primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x v : ℝ → E} {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    (hi : I ∈ l) (hc : OrdConnected I) {s : ℝ} (hs : s ∈ I)
    (p : PrimitiveOn I x v) (hv : IntegrableOn v I) :
    ∃ L, Tendsto x l (𝓝 L) := by
  rcases hl with rfl | rfl
  · have sub : Ioi s ⊆ I := by
      intro t ht
      obtain ⟨u, hu, htu⟩ := (show ∀ᶠ u in atTop, u ∈ I ∧ t ≤ u from
        Eventually.and hi (eventually_ge_atTop t)).exists
      exact hc.out hs hu ⟨le_of_lt ht, htu⟩
    refine ⟨_, ((intervalIntegral_tendsto_integral_Ioi s (hv.mono_set sub)
      tendsto_id).const_add (x s)).congr' ?_⟩
    filter_upwards [hi] with t ht using (p s hs t ht).2.symm
  · have sub : Iic s ⊆ I := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := (show ∀ᶠ u in atBot, u ∈ I ∧ u ≤ t from
        Eventually.and hi (eventually_le_atBot t)).exists
      exact hc.out hu hs ⟨hut, ht⟩
    refine ⟨_, ((intervalIntegral_tendsto_integral_Iic s (hv.mono_set sub)
      tendsto_id).const_sub (x s)).congr' ?_⟩
    filter_upwards [hi] with t ht
    exact sub_eq_of_eq_add (p t ht s hs).2

private theorem growth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x v : ℝ → E} {g : ℝ → ℝ}
    (hc : OrdConnected I) (p : PrimitiveOn I x v) (hg : IntegrableOn g I)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, ‖v t‖ ≤ g t * ‖x t‖)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖x t‖ ≤ ‖x s‖ * Real.exp (∫ z in I, g z) := by
  have sub := hc.uIcc_subset hs ht
  have pz : PrimitiveOn (uIcc s t) (fun _ => (0 : E)) (fun _ => 0) := by
    intro a _ b _
    exact ⟨intervalIntegrable_const, by simp⟩
  have h := D02_05.paired (ACVector.primitive_local p sub).1 pz (hg.mono_set sub)
    (Eventually.of_forall hn) (integrableOn_zero (μ := volume) (s := uIcc s t) (ε' := ℝ))
    (Eventually.of_forall fun r => by simpa using hb r)
  unfold D02_05.Spec.estimate at h
  simp at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (setIntegral_mono_set hg (Eventually.of_forall hn) (Eventually.of_forall sub))) (norm_nonneg _))

private theorem right_factor {A X : ℝ → M} (h : MatrixSolution I A X) (C : M) :
    MatrixSolution I A (fun t => X t * C) := by
  constructor
  · intro a b sub
    exact ACRules.bilinearAC (ContinuousLinearMap.mul ℝ (M)) (h.1 a b sub)
      ((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval)
  · filter_upwards [h.2] with t ht
    rw [← mul_assoc]
    exact ht.mul_const C

private theorem unit_limit {l : Filter ℝ} [l.NeBot] {Z W : ℝ → M} {L : M} {C : ℝ}
    (h : Tendsto Z l (𝓝 L)) (hi : I ∈ l)
    (hW : ∀ t ∈ I, ‖W t‖ ≤ C) (hinv : ∀ t ∈ I, W t * Z t = 1 ∧ Z t * W t = 1) :
    IsUnit L := by
  have small : Tendsto (fun t => C * ‖Z t - L‖) l (𝓝 0) := by
    simpa using (h.sub_const L).norm.const_mul C
  obtain ⟨t, ht, ht'⟩ := (Eventually.and (eventually_mem_set.mpr hi)
    (small.eventually_lt_const zero_lt_one)).exists
  have hnorm : ‖1 - W t * L‖ < 1 := by
    rw [← (hinv t ht).1, ← mul_sub]
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right (hW t ht)
      (norm_nonneg _)).trans_lt ht')
  have hu : IsUnit (W t * L) := by
    simpa using isUnit_one_sub_of_norm_lt_one hnorm
  have hz : IsUnit (Z t) := ⟨⟨Z t, W t, (hinv t ht).2, (hinv t ht).1⟩, rfl⟩
  simpa only [← mul_assoc, (hinv t ht).2, one_mul] using hz.mul hu

private abbrev intOn {E : Type} [NormedAddCommGroup E] (v : ℝ → E) (J : Set ℝ) := IntegrableOn v J

private theorem transport_limit (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    {l : Filter ℝ} (hI : SolutionInterval I) (hl : l = atTop ∨ l = atBot)
    (hi : I ∈ l) {B : ℝ → M} (hb : IntegrableOn (fun t => Matrix.of.symm (B t)) I)
    {s : ℝ} (hs : s ∈ I) :
    ∃ L : M, IsUnit L ∧ Tendsto (fun t => U I B t s) l (𝓝 L) := by
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  let e : (Fin n → Fin n → 𝕂) ≃ₗ[ℝ] (M) := Matrix.ofLinearEquiv ℝ
  have ib : intOn B I := e.toLinearMap.toContinuousLinearMap.integrable_comp hb
  have lb := hb.locallyIntegrableOn
  let C := ‖(1 : M)‖ * Real.exp (∫ z in I, ‖B z‖)
  have bound : ∀ a ∈ I, ∀ b ∈ I, ‖U I B b a‖ ≤ C := by
    intro a ha b hb'
    obtain ⟨h, h1, _⟩ := hn (A := B) hI lb a ha
    have p := ACPrimitive.primitive_of_local_ac hI.1 h.1 h.2
    simpa only [h1] using growth hI.1 p ib.norm (fun _ => norm_nonneg _)
      (fun _ => norm_mul_le _ _) ha hb'
  have hz := (hn (A := B) hI lb s hs).1
  have cz := ACPrimitive.continuous_of_local_ac hI.1 hz.1
  have iv : intOn (fun t => B t * U I B t s) I := by
    refine (ib.norm.mul_const C).mono' (ib.1.mul
      (cz.aestronglyMeasurable hI.1.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hI.1.measurableSet] with t h
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bound s hs t h) (norm_nonneg _))
  obtain ⟨L, hL⟩ := limit_of_primitive hl hi hI.1 hs
    (ACPrimitive.primitive_of_local_ac hI.1 hz.1 hz.2) iv
  refine ⟨L, unit_limit (W := fun t => U I B s t) hL hi (fun t h => bound t h s hs) ?_, hL⟩
  intro t h
  exact ⟨((ht (A := B) hI lb s hs).2 s hs).2.2 t h |>.trans (hn (A := B) hI lb s hs).2.1,
    ((ht (A := B) hI lb t h).2 t h).2.2 s hs |>.trans (hn (A := B) hI lb t h).2.1⟩

theorem matching_conditional (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    (hc : D02_08.Spec.criterion) (hb : D02_08.Spec.basisChange) : Spec.matching := by
  intro 𝕂 _ n I l hI hl hi A R X ha hr hx hB
  obtain ⟨s, hs⟩ := hI.2.nonempty
  let B := fun t => (X t)⁻¹ * R t * X t
  obtain ⟨L, hu, hlim⟩ := transport_limit hn ht hI hl hi (B := B) hB hs
  let F := fun t => U I A t s * X s
  let Z := fun t => U I B t s * L⁻¹
  have hf : MatrixSolution I A F := right_factor (hn (A := A) hI ha s hs).1 _
  have hz : MatrixSolution I B Z :=
    right_factor (hn (A := B) hI hB.locallyIntegrableOn s hs).1 _
  have base := (hb (A := A) hI ha X hx).1
  have eq : EqOn F X I := by
    intro t h
    dsimp [F]
    rw [(base s hs).2 t h, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (base s hs).1), mul_one]
  refine ⟨fun t => F t * Z t, hc (A := fun t => A t + R t) hI (ha.add hr) _ ⟨?_, ?_⟩
    ⟨s, hs, ?_⟩, ?_⟩
  · intro a b sub
    exact ACRules.bilinearAC (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) 𝕂)) (hf.1 a b sub) (hz.1 a b sub)
  · filter_upwards [hf.2, hz.2, ae_restrict_mem hI.1.measurableSet] with t hf' hz' h
    have hxB : F t * B t = R t * F t := by
      rw [eq h]
      dsimp [B]
      rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (base t h).1), one_mul]
    rw [add_mul, ← mul_assoc, ← mul_assoc (R t), ← hxB, mul_assoc (F t)]
    exact hf'.mul hz'
  · rw [eq hs]
    exact (base s hs).1.mul (((ht (A := B) hI hB.locallyIntegrableOn s hs).2 s hs).1.mul
      (Matrix.isUnit_nonsing_inv_iff.mpr hu))
  · have lim : Tendsto Z l (𝓝 1) := by
      have H := hlim.mul_const L⁻¹
      rw [Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det _).mp hu)] at H
      exact H
    refine lim.congr' ?_
    filter_upwards [hi] with t h
    rw [eq h, ← mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (base t h).1), one_mul]

theorem counterexample_conditional (hc : D02_08.Spec.criterion) : Spec.counterexample := by
  unfold Spec.counterexample
  intro X R B
  let A := fun _ : ℝ => !![(1 : ℝ), 0; 0, -1]
  have hi : SolutionInterval (Ici (0 : ℝ)) :=
    ⟨ordConnected_Ici, 0, self_mem_Ici, 1, (zero_le_one : (0 : ℝ) ≤ 1), zero_ne_one⟩
  have ha : LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) (Ici 0) :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have eq : ∀ t, B t = !![0, 0; Real.exp t, 0] := by
    intro t
    have inv : (X t)⁻¹ = !![Real.exp (-t), 0; 0, Real.exp t] := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    dsimp only [B]
    rw [inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, R, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  refine ⟨hc (A := A) hi ha X ⟨?_, ?_⟩ ⟨0, self_mem_Ici, ?_⟩, ?_, eq, ?_⟩
  · intro a b _
    apply (ACVector.ac_matrix (Matrix.ofLinearEquiv ℝ).symm).mpr
    intro i j
    apply ContDiffOn.absolutelyContinuousOnInterval
    change ContDiffOn ℝ 1 (fun t => X t i j) _
    fin_cases i <;> fin_cases j <;> simp [X] <;> fun_prop
  · apply Eventually.of_forall
    intro t
    let e : (Fin 2 → Fin 2 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofLinearEquiv ℝ
    have d : HasDerivAt (fun u => Matrix.of.symm (X u)) (Matrix.of.symm (A t * X t)) t := by
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      intro j
      change HasDerivAt (fun u => X u i j) ((A t * X t) i j) t
      fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals first | exact Real.hasDerivAt_exp t | exact hasDerivAt_const _ _ |
        simpa using (hasDerivAt_id' t).neg.exp
    exact e.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  · have h : X 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X]
    rw [h]
    exact isUnit_one
  · apply integrable_pi_iff.mpr
    intro i
    apply integrable_pi_iff.mpr
    intro j
    change Integrable (fun t => R t i j) _
    fin_cases i <;> fin_cases j <;> simp [R]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  · intro h
    have h' := integrable_pi_iff.mp (integrable_pi_iff.mp h 1) 0
    change Integrable (fun t => B t 1 0) _ at h'
    simp_rw [eq] at h'
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici 0) := by
      refine h'.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : ℝ)))] with t ht
      simpa using Real.one_le_exp_iff.mpr ht
    simp [integrableOn_const_iff, Real.volume_Ici] at h1

end FourVolumes.EQ02.D03_04

theorem _root_.«FourVolumes».«EQ02».«D03_04».«counterexample» : _root_.«FourVolumes».«EQ02».«D03_04».«Spec».«counterexample» :=
  @_root_.«FourVolumes».«EQ02».«D03_04».«counterexample_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«criterion»)
theorem _root_.«FourVolumes».«EQ02».«D03_04».«matching» : _root_.«FourVolumes».«EQ02».«D03_04».«Spec».«matching» :=
  @_root_.«FourVolumes».«EQ02».«D03_04».«matching_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«normalized») (@_root_.«FourVolumes».«EQ02».«D02_08».«transport») (@_root_.«FourVolumes».«EQ02».«D02_08».«criterion») (@_root_.«FourVolumes».«EQ02».«D02_08».«basisChange»)
