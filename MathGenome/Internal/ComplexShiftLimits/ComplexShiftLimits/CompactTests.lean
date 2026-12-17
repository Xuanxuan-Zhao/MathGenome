import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CompactTests
import Mathlib.Topology.Metrizable.Basic
import Mathlib.RingTheory.Adjoin.Basic

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Uniformity ENNReal NNReal BigOperators BoundedContinuousFunction

namespace ComplexShiftLimits.CompactTests

theorem countableProduct (ι : Type*) (X : ι → Type*) [Countable ι]
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    CompactSpace (∀ i, X i) ∧ MetrizableSpace (∀ i, X i) ∧
      BorelSpace (∀ i, X i) ∧ MeasurableSpace.CountablyGenerated (∀ i, X i) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem separableTests (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MetricSpace E] [SeparableSpace E] [Nonempty E] :
    ∃ f : ℕ → C(X, E), DenseRange f := by
  let _ : Nonempty C(X, E) := ⟨ContinuousMap.const X (Classical.choice ‹Nonempty E›)⟩
  exact exists_dense_seq _

theorem finiteCoordinateApproximation (ι : Type*) (X : ι → Type*) (E : Type*)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [MetricSpace E] :
    ∀ (f : C((∀ i, X i), E)) (ε : ℝ), 0 < ε →
      ∃ s : Finset ι,
        (∀ x y, (∀ i ∈ s, x i = y i) → dist (f x) (f y) < ε) ∧
        ∀ _a : ∀ i, X i, ∃ g : C((∀ i : s, X i), E),
          ∀ x, dist (f x) (g fun i => x i) < ε := by
  classical
  intro f ε hε
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hm : {p : (∀ i, X i) × (∀ i, X i) | dist (f p.1) (f p.2) < ε} ∈
      𝓤 (∀ i, X i) := hu (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity] at hm
  obtain ⟨I, hI, V, hV, hEq⟩ := Filter.mem_iInf.mp hm
  let s := hI.toFinset
  have hclose (x y : ∀ i, X i) (hxy : ∀ i ∈ s, x i = y i) :
      dist (f x) (f y) < ε := by
    change (x, y) ∈ {p : (∀ i, X i) × (∀ i, X i) | dist (f p.1) (f p.2) < ε}
    rw [hEq]
    refine mem_iInter.mpr fun i => ?_
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV i)
    apply hWV
    change (x i, y i) ∈ W
    rw [← hxy i (hI.mem_toFinset.mpr i.property)]
    exact refl_mem_uniformity hW
  refine ⟨s, hclose, fun a => ?_⟩
  let extend (y : ∀ i : s, X i) (i : ι) : X i :=
    if hi : i ∈ s then y ⟨i, hi⟩ else a i
  have hc : Continuous extend := continuous_pi fun i => by
    by_cases hi : i ∈ s
    · simpa only [extend, dite_eq_left hi] using
        (continuous_apply (⟨i, hi⟩ : s) : Continuous fun y : (∀ j : s, X j) => y ⟨i, hi⟩)
    · simpa only [extend, dite_eq_right hi] using
        (continuous_const : Continuous fun _ : (∀ j : s, X j) => a i)
  exact ⟨f.comp ⟨extend, hc⟩, fun x =>
    hclose x (extend fun i => x i) fun i hi => by simp [extend, hi]⟩

theorem continuousL2 (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ] :
    DenseRange (ContinuousMap.toLp 2 μ ℝ : C(X, E) →L[ℝ] Lp E 2 μ) :=
  ContinuousMap.toLp_denseRange E μ ℝ (by simp : (2 : ℝ≥0∞) ≠ ∞)

theorem restrictedContinuousL2 (X E : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set X) (μ : Measure s) [IsFiniteMeasure μ] :
    MeasurableSet s → ∀ f : Lp E 2 μ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g : C(X, E), eLpNorm (fun x : s => f x - g x) 2 μ < ε := by
  intro hs f ε hε
  let e : s → X := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hs
  let ν := Measure.map e μ
  let F := Function.extend e (f : s → E) (fun _ => 0)
  have hF : ∀ x : s, F (e x) = f x := fun x => he.injective.extend_apply _ _ x
  have hF' : MemLp F 2 ν := by
    apply he.memLp_map_measure_iff.mpr
    simpa only [Function.comp_def, hF] using Lp.memLp f
  have hcl := continuousL2 X E ν (hF'.toLp F)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
    (mem_closure_iff_nhds_basis Metric.nhds_basis_eball).mp hcl ε hε
  refine ⟨g, ?_⟩
  have hg' : edist (hF'.toLp F) (ContinuousMap.toLp 2 ν ℝ g) < ε := by
    simpa only [Metric.mem_eball, edist_comm] using hg
  rw [Lp.edist_def] at hg'
  have hnorm : eLpNorm (fun x : X => F x - g x) 2 ν < ε := by
    change eLpNorm (F - (g : X → E)) 2 ν < ε
    rw [← eLpNorm_congr_ae (μ := ν) (p := 2) (f := fun x => (hF'.toLp F) x -
        (ContinuousMap.toLp 2 ν ℝ g) x)
      ((hF'.coeFn_toLp).sub (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν g))]
    exact hg'
  rw [he.eLpNorm_map_measure] at hnorm
  simpa only [Function.comp_def, hF] using hnorm

theorem continuousDetermines (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν := by
  intro μ ν _ _ h
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => h f.toContinuousMap

theorem restrictedContinuousDetermines (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∀ (s : Set X), MeasurableSet s →
      ∀ (μ ν : Measure s) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f : C(X, ℝ), ∫ x : s, f x ∂μ = ∫ x : s, f x ∂ν) → μ = ν := by
  intro s hs μ ν _ _ h
  let e : s → X := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hs
  apply he.map_injective
  exact continuousDetermines X _ _ fun f => by
    rw [he.integral_map, he.integral_map]
    exact h f

private theorem continuous_integral_test {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous fun f : C(X, ℝ) => ∫ x, f x ∂μ := by
  have hc := (L1.continuous_integral (α := X) (E := ℝ) (μ := μ)).comp
    (ContinuousMap.toLp 1 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 1 μ).continuous
  convert hc using 1
  ext f
  rw [Function.comp_apply, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ f).symm

theorem countableDeterminingTests (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ f : ℕ → C(X, ℝ), DenseRange f ∧
      ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        (∀ n, ∫ x, f n x ∂μ = ∫ x, f n x ∂ν) → μ = ν := by
  obtain ⟨f, hf⟩ := separableTests X ℝ
  refine ⟨f, hf, fun μ ν _ _ h => continuousDetermines X μ ν ?_⟩
  intro g
  exact congrFun (hf.equalizer (continuous_integral_test μ) (continuous_integral_test ν)
    (funext h)) g


theorem closedIndicatorApproximation (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∀ s : Set X, IsClosed s →
      ∃ f : ℕ → X →ᵇ ℝ≥0,
        (∀ n x, f n x ≤ 1) ∧
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (s.indicator (fun _ => 1) x))) ∧
        ∀ (μ : Measure X) [IsFiniteMeasure μ],
          Tendsto (fun n => eLpNorm (fun x => (f n x : ℝ) - s.indicator (fun _ => 1) x) 2 μ)
            atTop (𝓝 0) := by
  intro s hs
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let f (n : ℕ) := thickenedIndicator (hp n) s
  have hb (n : ℕ) (x : X) : f n x ≤ 1 := thickenedIndicator_le_one _ _ _
  have ht (x : X) : Tendsto (fun n => f n x) atTop (𝓝 (s.indicator (fun _ => 1) x)) := by
    have h := thickenedIndicator_tendsto_indicator_closure hp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto δ atTop (𝓝 0)) s
    rw [hs.closure_eq] at h
    exact tendsto_pi_nhds.mp h x
  refine ⟨f, hb, ht, ?_⟩
  intro μ _
  let d (n : ℕ) (x : X) := (f n x : ℝ) - s.indicator (fun _ => (1 : ℝ)) x
  have hd (n : ℕ) : Measurable (d n) :=
    (NNReal.continuous_coe.comp (f n).continuous).measurable.sub
      (measurable_const.indicator hs.measurableSet)
  have hd0 (x : X) : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    have h := (NNReal.continuous_coe.tendsto _).comp (ht x)
    by_cases hx : x ∈ s
    · simpa [d, hx] using h.sub (tendsto_const_nhds (x := (1 : ℝ)))
    · simpa [d, hx] using h.sub (tendsto_const_nhds (x := (0 : ℝ)))
  have hd1 (n : ℕ) (x : X) : ‖d n x‖ₑ ≤ 1 := by
    have he : (f n x : ℝ) ≤ 1 := by exact_mod_cast hb n x
    have h0 : 0 ≤ (f n x : ℝ) := NNReal.coe_nonneg _
    have ha : ‖d n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      by_cases hx : x ∈ s
      · rw [show d n x = (f n x : ℝ) - 1 from by simp [d, hx]]
        constructor <;> linarith
      · rw [show d n x = (f n x : ℝ) from by simp [d, hx]]
        constructor <;> linarith
    have ha' : ‖d n x‖ₑ ≤ ‖(1 : ℝ)‖ₑ := enorm_le_iff_norm_le.mpr (by simpa using ha)
    simpa only [enorm_one] using ha'
  have hi : Tendsto (fun n => ∫⁻ x, ‖d n x‖ₑ ^ (2 : ℕ) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖d n x‖ₑ ^ (2 : ℕ)) (f := fun _ => 0) (fun _ => 1)
      (fun n => (hd n).enorm.pow_const _) (fun n => ae_of_all _ fun x => by
        simpa using pow_le_pow_left' (hd1 n x) 2) (by simp)
      (ae_of_all _ fun x => by
        have h := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)).tendsto 0).comp
          (by simpa using (hd0 x).enorm)
        simpa [Function.comp_def, ENNReal.rpow_natCast] using h)
    simpa using h
  have hr := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)).tendsto 0).comp hi
  have hform (n : ℕ) : eLpNorm (d n) 2 μ = (∫⁻ x, ‖d n x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      ((hd n).aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  change Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0)
  simp_rw [hform]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < (1 / 2 : ℝ))]
    using hr

private theorem exists_small_borel_cells (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ cell : X → Fin k, Measurable cell ∧
      ∀ x y, cell x = cell y → dist x y < ε := by
  classical
  obtain ⟨t, _, ht, hcover⟩ := (isCompact_univ (X := X)).finite_cover_balls (half_pos hε)
  let _ := ht.fintype
  let e := Fintype.equivFin (t → Bool)
  let bits (x : X) (z : t) : Bool := if x ∈ Metric.ball (z : X) (ε / 2) then true else false
  have hm : Measurable bits := Measurable.of_eval fun z =>
    Measurable.ite Metric.isOpen_ball.measurableSet measurable_const measurable_const
  refine ⟨_, e ∘ bits, (measurable_of_finite e).comp hm, ?_⟩
  intro x y hxy
  obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  have heq := congrFun (e.injective hxy) (⟨z, hz⟩ : t)
  have hy : y ∈ Metric.ball z (ε / 2) := by
    by_contra hn
    simp only [bits, ite_eq_left hx, ite_eq_right hn, Bool.true_eq_false] at heq
  exact (dist_triangle_right x y z).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_le (by linarith))

theorem refiningBorelPartitions (X : Type*) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ (k : ℕ → ℕ) (cell : ∀ n, X → Fin (k n)),
      (∀ n, Measurable (cell n)) ∧
      (∀ n x y, cell (n + 1) x = cell (n + 1) y → cell n x = cell n y) ∧
      (∀ n x y, cell n x = cell n y → dist x y < 1 / ((n : ℝ) + 1)) := by
  classical
  choose k b hb hd using fun n : ℕ =>
    exists_small_borel_cells X (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let Code (n : ℕ) := ∀ i : Fin (n + 1), Fin (k i)
  let encode (n : ℕ) := Fintype.equivFin (Code n)
  let history (n : ℕ) (x : X) : Code n := fun i => b i x
  let cell (n : ℕ) (x : X) := encode n (history n x)
  refine ⟨_, cell, fun n => (measurable_of_finite (encode n)).comp
    (Measurable.of_eval fun i => hb i), ?_, ?_⟩
  · intro n x y h
    apply congrArg (encode n)
    funext i
    exact congrFun ((encode (n + 1)).injective h) i.castSucc
  · intro n x y h
    exact hd n x y (congrFun ((encode n).injective h) (Fin.last n))


private noncomputable def coordinateProduct {ι : Type*} {X : ι → Type*} {𝕜 : Type*}
    [Fintype ι] [∀ i, TopologicalSpace (X i)] [RCLike 𝕜]
    (g : ∀ i, C(X i, 𝕜)) : C((∀ i, X i), 𝕜) :=
  ∏ i, (g i).comp ⟨fun x => x i, continuous_apply i⟩

private theorem coordinateProduct_apply {ι : Type*} {X : ι → Type*} {𝕜 : Type*}
    [Fintype ι] [∀ i, TopologicalSpace (X i)] [RCLike 𝕜]
    (g : ∀ i, C(X i, 𝕜)) (x : ∀ i, X i) :
    coordinateProduct g x = ∏ i, g i (x i) := by
  simp [coordinateProduct]

theorem finiteProductApproximation (ι : Type*) (X : ι → Type*) (𝕜 : Type*)
    [Fintype ι] [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [RCLike 𝕜] :
    ∀ (f : C((∀ i, X i), 𝕜)) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (c : Fin m → 𝕜) (g : Fin m → ∀ i, C(X i, 𝕜)),
        ∀ x, ‖f x - ∑ j, c j * ∏ i, g j i (x i)‖ < ε := by
  classical
  intro f ε hε
  let P : Submonoid C((∀ i, X i), 𝕜) := {
    carrier := range coordinateProduct
    one_mem' := ⟨fun _ => 1, by ext x; simp [coordinateProduct_apply]⟩
    mul_mem' := by
      rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨fun i => g i * h i, by
        ext x
        simp [coordinateProduct_apply, Finset.prod_mul_distrib]⟩ }
  let A := StarAlgebra.adjoin 𝕜 (P : Set C((∀ i, X i), 𝕜))
  have hstar : star (P : Set C((∀ i, X i), 𝕜)) ⊆ P := by
    intro q hq
    obtain ⟨g, hg⟩ := Set.mem_star.mp hq
    refine ⟨fun i => star (g i), ?_⟩
    rw [← star_star q, ← hg]
    ext x
    simp [coordinateProduct_apply, star_prod]
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    let v : C(X i, 𝕜) := ⟨fun z => RCLike.ofReal (dist z (x i)),
      RCLike.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
    let g := Function.update (fun j => (1 : C(X j, 𝕜))) i v
    have hg : coordinateProduct g ∈ P := ⟨g, rfl⟩
    refine ⟨_, ⟨coordinateProduct g, StarAlgebra.subset_adjoin 𝕜 _ hg, rfl⟩, ?_⟩
    change coordinateProduct g x ≠ coordinateProduct g y
    have heval (z : ∀ i, X i) : coordinateProduct g z = v (z i) := by
      rw [coordinateProduct_apply, Finset.prod_eq_single i]
      · simp [g]
      · intro j _ hji
        simp [g, Function.update_of_ne hji]
      · simp
    rw [heval, heval]
    intro h
    have hdist := RCLike.ofReal_injective h
    exact hi ((dist_eq_zero.mp (by simpa using hdist.symm)).symm)
  have hcl : f ∈ closure (A : Set C((∀ i, X i), 𝕜)) := by
    change f ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  have hspan : q ∈ Submodule.span 𝕜 (P : Set C((∀ i, X i), 𝕜)) := by
    change q ∈ A.toSubalgebra.toSubmodule at hq
    rw [StarAlgebra.adjoin_eq_span, union_eq_self_of_subset_right hstar,
      Submonoid.closure_eq] at hq
    exact hq
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination 𝕜 _ q).mp hspan
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  let e := (Fintype.equivFin (↥l.support)).symm
  choose factors hfactors using fun p : (P : Set C((∀ i, X i), 𝕜)) => p.property
  refine ⟨_, fun j => l (e j), fun j => factors (e j), fun x => ?_⟩
  have hsum : (∑ j, l (e j) * ∏ i, factors (e j) i (x i)) = q x := by
    rw [e.sum_comp (fun j => l j * ∏ i, factors j i (x i))]
    simp_rw [← coordinateProduct_apply, hfactors]
    rw [← Finset.sum_subtype l.support (fun _ => Iff.rfl) (fun a => l a * a.val x)]
    simpa using congrArg (fun r : C((∀ i, X i), 𝕜) => r x) hl
  rw [hsum]
  exact (ContinuousMap.norm_coe_le_norm (f - q) x).trans_lt (by
    rw [← dist_eq_norm]
    exact hdist)

end ComplexShiftLimits.CompactTests
