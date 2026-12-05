import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.BidualClosedEmbedding
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.CompatibleDualHaar
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierDensity
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelAdjoint
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PontryaginDuality
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.UrysohnsLemma

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelAdjoint
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelSurjective
/-! Pontryagin duality and double Haar normalization from the bidual norm formula. -/

noncomputable section

open MeasureTheory Set Topology
open scoped CompactlySupported ComplexConjugate InnerProductSpace ZeroAtInfty

namespace FourierAN06.LCA

open Specs.FourierAN06.LCA
  (bidualEvalValue bidualHaarNormalizationProp existsUniquePlancherelEquivProp
    fourierBidualNormProp pontryaginDualityProp)

universe u

section Fourier

variable {X : Type u} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (m : Measure X) [m.IsHaarMeasure] [m.Regular]

/-- Compactly supported continuous inputs remain in that space under convolution. -/
private theorem exists_compact_fourier_mul (a c : C_c(X, ℂ)) :
    ∃ b : C_c(X, ℂ), ∀ η, fourierIntegral m b η = fourierIntegral m a η *
      fourierIntegral m c η := by
  let b₀ (t : X) := ∫ x, a x * c (x⁻¹ * t) ∂m
  have hb : Continuous b₀ := by
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (μ := m) a.hasCompactSupport
      ((a.continuous.comp continuous_snd).mul
        (c.continuous.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
      (fun _ t _ ht => by rw [image_eq_zero_of_notMem_tsupport ht, zero_mul])
  have hb' : HasCompactSupport b₀ := by
    have hK := a.hasCompactSupport.mul c.hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro t ht
    by_contra hnot
    apply ht
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x => by
      by_contra hne
      obtain ⟨ha, hc⟩ := mul_ne_zero_iff.mp hne
      exact hnot ⟨x, subset_tsupport a ha, x⁻¹ * t, subset_tsupport c hc, by simp⟩
  let b : C_c(X, ℂ) := ⟨⟨b₀, hb⟩, hb'⟩
  let a₁ := (a.integrable (μ := m)).toL1 a
  let c₁ := (c.integrable (μ := m)).toL1 c
  have hab : convolution m a₁ c₁ =ᵐ[m] b :=
    ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.convolution_ae_of_continuous_compact
      m a.continuous a.hasCompactSupport c.continuous c.hasCompactSupport
  refine ⟨b, fun η => ?_⟩
  calc
    fourierIntegral m b η = fourier m (convolution m a₁ c₁) η :=
      (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ hab) η).symm
    _ = fourier m a₁ η * fourier m c₁ η := fourier_convolution m η a₁ c₁
    _ = _ := congrArg₂ (· * ·)
      (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ (a.integrable (μ := m)).coeFn_toL1) η)
      (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ (c.integrable (μ := m)).coeFn_toL1) η)

private def compactFourierToLp (ν : Measure (PontryaginDual X))
    (h : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ν) :
    C_c(X, ℂ) →ₗ[ℂ] Lp ℂ 2 ν where
  toFun a := (h a).toLp (fourierIntegral m a)
  map_add' a b := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun η => by
      change (∫ t, (a t + b t) * conj (η t : ℂ) ∂m) =
        (∫ t, a t * conj (η t : ℂ) ∂m) + (∫ t, b t * conj (η t : ℂ) ∂m)
      simp only [add_mul]
      exact integral_add (AN06.Groups.integrable_fourierIntegrand a.integrable η)
        (AN06.Groups.integrable_fourierIntegrand b.integrable η)
  map_smul' z a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun η => by
      change (∫ t, (z * a t) * conj (η t : ℂ) ∂m) =
        z * (∫ t, a t * conj (η t : ℂ) ∂m)
      simp only [mul_assoc, integral_const_mul]

omit [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [m.Regular] in
private theorem compactFourier_inner (ν : Measure (PontryaginDual X))
    (h : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ν) (a b : C_c(X, ℂ)) :
    ⟪compactFourierToLp m ν h a, compactFourierToLp m ν h b⟫_ℂ =
      ∫ η, conj (fourierIntegral m a η) * fourierIntegral m b η ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(h a).coeFn_toLp, (h b).coeFn_toLp] with η ha hb
  change ⟪(h a).toLp (fourierIntegral m a) η, (h b).toLp (fourierIntegral m b) η⟫_ℂ = _
  rw [ha, hb, RCLike.inner_apply']

end Fourier

section MeasureComparison

variable {Y : Type u} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private def integralC0 (ν : Measure Y) [IsFiniteMeasure ν] : C₀(Y, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂ν
      map_add' := fun f g => integral_add (f.toBCF.integrable ν) (g.toBCF.integrable ν)
      map_smul' := fun z f => integral_smul z (f : Y → ℂ) }
    (ν.real univ) (fun f => f.toBCF.norm_integral_le_mul_norm ν)

omit [TopologicalSpace Y] [BorelSpace Y] in
private theorem finite_sq_density {ν : Measure Y} {F : Y → ℂ} (hF : MemLp F 2 ν) :
    IsFiniteMeasure (ν.withDensity (fun y => ENNReal.ofReal (‖F y‖ ^ 2))) := by
  apply isFiniteMeasure_withDensity
  have h := hF.integrable_norm_pow (p := 2) (by decide)
  exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    fun y => sq_nonneg ‖F y‖)).mp h.hasFiniteIntegral).ne

variable {X : Type u} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (m : Measure X) [m.IsHaarMeasure] [m.Regular]

local notation "D" => PontryaginDual X

/-- Equal Fourier norms imply equal pairings against every uniformly approximable test. -/
private theorem weighted_integrals_eq (ν ρ : Measure D)
    (hν : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ν)
    (hρ : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ρ)
    (hn : ∀ a : C_c(X, ℂ), eLpNorm (fourierIntegral m a) 2 ν =
      eLpNorm (fourierIntegral m a) 2 ρ)
    (a : C_c(X, ℂ)) (f : C₀(D, ℂ)) :
    (∫ η, (‖fourierIntegral m a η‖ ^ 2 : ℝ) • f η ∂ν) =
      ∫ η, (‖fourierIntegral m a η‖ ^ 2 : ℝ) • f η ∂ρ := by
  let A := compactFourierToLp m ν hν
  let B := compactFourierToLp m ρ hρ
  have hnorm (b : C_c(X, ℂ)) : ‖A b‖ = ‖B b‖ := by
    change ‖(hν b).toLp (fourierIntegral m b)‖ = ‖(hρ b).toLp (fourierIntegral m b)‖
    rw [Lp.norm_toLp, Lp.norm_toLp, hn b]
  have hinner (b : C_c(X, ℂ)) : ⟪A a, A b⟫_ℂ = ⟪B a, B b⟫_ℂ := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul, hnorm]
  let w (η : D) := ‖fourierIntegral m a η‖ ^ 2
  have hw : Continuous w :=
    ((continuous_fourierIntegral m (a.integrable (μ := m))).norm).pow 2
  let W (η : D) := ENNReal.ofReal (w η)
  let νw := ν.withDensity W
  let ρw := ρ.withDensity W
  let : IsFiniteMeasure νw := finite_sq_density (hν a)
  let : IsFiniteMeasure ρw := finite_sq_density (hρ a)
  have hIntegral (σ : Measure D) (g : C₀(D, ℂ)) :
      (∫ η, g η ∂(σ.withDensity W)) = ∫ η, w η • g η ∂σ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => by
      change (ENNReal.ofReal (w η)).toReal • g η = w η • g η
      rw [ENNReal.toReal_ofReal (sq_nonneg _)])
  have htest (c : C_c(X, ℂ)) :
      integralC0 νw (fourierCompactC0 m c) = integralC0 ρw (fourierCompactC0 m c) := by
    obtain ⟨b, hb⟩ := exists_compact_fourier_mul m a c
    have hp (η : D) : conj (fourierIntegral m a η) * fourierIntegral m b η =
        w η • fourierCompactC0 m c η := by
      rw [hb, fourierCompactC0_apply, Complex.real_smul]
      calc
        _ = (fourierIntegral m a η * conj (fourierIntegral m a η)) *
            fourierIntegral m c η := by ring
        _ = _ := by rw [Complex.mul_conj', Complex.ofReal_pow]
    have hh := hinner b
    change ⟪compactFourierToLp m ν hν a, compactFourierToLp m ν hν b⟫_ℂ =
      ⟪compactFourierToLp m ρ hρ a, compactFourierToLp m ρ hρ b⟫_ℂ at hh
    simp only [compactFourier_inner, hp] at hh
    change (∫ η, fourierCompactC0 m c η ∂νw) = ∫ η, fourierCompactC0 m c η ∂ρw
    rw [hIntegral, hIntegral]
    exact hh
  have heq : ⇑(integralC0 νw) = ⇑(integralC0 ρw) :=
    (denseRange_fourierCompactC0 m).equalizer
      (integralC0 νw).continuous (integralC0 ρw).continuous (funext htest)
  exact (hIntegral ν f).symm.trans <| (congrFun heq f).trans (hIntegral ρ f)

/-- A Fourier transform can be bounded away from zero on the support of any
given compactly supported test, by uniform approximation to a cutoff. -/
private theorem exists_fourier_sq_ge_on_compact {K : Set D} (hK : IsCompact K) :
    ∃ a : C_c(X, ℂ), ∀ η ∈ K, (1 / 4 : ℝ) ≤ ‖fourierIntegral m a η‖ ^ 2 := by
  obtain ⟨v, hv, _, hvk, _⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let V : C₀(D, ℂ) :=
    ⟨⟨fun η => (v η : ℂ), Complex.continuous_ofReal.comp v.continuous⟩,
      (hvk.comp_left (g := Complex.ofReal) (by simp)).is_zero_at_infty⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (denseRange_fourierCompactC0 m V)
    (1 / 2) (by norm_num)
  refine ⟨a, fun η hη => ?_⟩
  have hdist := (BoundedContinuousFunction.dist_coe_le_dist
    (f := V.toBCF) (g := (fourierCompactC0 m a).toBCF) η).trans_lt ha
  change dist (v η : ℂ) (fourierCompactC0 m a η) < _ at hdist
  rw [show v η = 1 from hv hη, Complex.ofReal_one, fourierCompactC0_apply,
    dist_comm, dist_eq_norm] at hdist
  have htriangle := norm_sub_le (fourierIntegral m a η) (fourierIntegral m a η - 1)
  rw [sub_sub_cancel, norm_one] at htriangle
  have hlo : (1 / 2 : ℝ) ≤ ‖fourierIntegral m a η‖ := by linarith
  nlinarith [sq_nonneg (‖fourierIntegral m a η‖ - 1 / 2)]

private theorem measure_eq_of_fourier_norm (ν ρ : Measure D) [ν.Regular] [ρ.Regular]
    (hν : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ν)
    (hρ : ∀ a : C_c(X, ℂ), MemLp (fourierIntegral m a) 2 ρ)
    (hn : ∀ a : C_c(X, ℂ), eLpNorm (fourierIntegral m a) 2 ν =
      eLpNorm (fourierIntegral m a) 2 ρ) : ν = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨a, ha⟩ := exists_fourier_sq_ge_on_compact m f.hasCompactSupport
  let w (η : D) := ‖fourierIntegral m a η‖ ^ 2
  let q (η : D) := f η / max (1 / 4) (w η)
  have hw : Continuous w :=
    ((continuous_fourierIntegral m (a.integrable (μ := m))).norm).pow 2
  have hq : Continuous q := f.continuous.div (continuous_const.max hw)
    (fun η => (lt_of_lt_of_le (by norm_num) (le_max_left _ (w η))).ne')
  have hqk : HasCompactSupport q := by
    apply HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
    intro η hη
    apply subset_tsupport f
    intro hz
    exact hη (show q η = 0 by simp [q, hz])
  let Q : C₀(D, ℂ) :=
    ⟨⟨fun η => (q η : ℂ), Complex.continuous_ofReal.comp hq⟩,
      (hqk.comp_left (g := Complex.ofReal) (by simp)).is_zero_at_infty⟩
  have htest (η : D) : w η • Q η = (f η : ℂ) := by
    change w η • (q η : ℂ) = _
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    by_cases hη : η ∈ tsupport f
    · have hle : (1 / 4 : ℝ) ≤ w η := ha η hη
      change w η * (f η / max (1 / 4) (w η)) = f η
      rw [max_eq_right hle, mul_comm,
        div_mul_cancel₀ _ ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hle).ne']
    · rw [image_eq_zero_of_notMem_tsupport hη]
      simp [q, image_eq_zero_of_notMem_tsupport hη]
  have h := weighted_integrals_eq m ν ρ hν hρ hn a Q
  change (∫ η, w η • Q η ∂ν) = ∫ η, w η • Q η ∂ρ at h
  simp only [htest, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end MeasureComparison

/-- The compatible measure on the double dual is the pushforward by evaluation. -/
theorem bidualHaarNormalization_conditional
    (bidualNorm : fourierBidualNormProp.{u})
    (plancherelEquiv : existsUniquePlancherelEquivProp.{u}) :
    bidualHaarNormalizationProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm
  let : m.IsHaarMeasure := hm.1
  let : m.Regular := hm.2.1
  intro d hd
  let : d.IsHaarMeasure := hd.1
  let : d.Regular := hd.2.1
  let ρ := Measure.map (bidualEvalValue (G := G)) μ
  let : ρ.Regular := (bidualEval_closedEmbedding μ m hm).2
  obtain ⟨T, hT, _⟩ := plancherelEquiv m d hd
  have ha (a : C_c(PontryaginDual G, ℂ)) :
      MemLp (a : PontryaginDual G → ℂ) 2 m :=
    a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport
  have hag (a : C_c(PontryaginDual G, ℂ)) :
      (T ((ha a).toLp a) : PontryaginDual (PontryaginDual G) → ℂ) =ᵐ[d]
        fourierIntegral m a := hT a a.integrable (ha a)
  have hdLp (a : C_c(PontryaginDual G, ℂ)) : MemLp (fourierIntegral m a) 2 d :=
    (Lp.memLp _).ae_eq (hag a)
  have hρLp (a : C_c(PontryaginDual G, ℂ)) : MemLp (fourierIntegral m a) 2 ρ :=
    (bidualNorm μ m hm a).2.1
  have hnorm (a : C_c(PontryaginDual G, ℂ)) :
      eLpNorm (fourierIntegral m a) 2 d = eLpNorm (fourierIntegral m a) 2 ρ := by
    have hclass : (hdLp a).toLp (fourierIntegral m a) = T ((ha a).toLp a) :=
      Lp.ext ((hdLp a).coeFn_toLp.trans (hag a).symm)
    have h := congrArg (fun f : Lp ℂ 2 d => ‖f‖ₑ) hclass
    rw [Lp.enorm_toLp, T.enorm_map, Lp.enorm_toLp] at h
    exact h.trans (bidualNorm μ m hm a).2.2.symm
  exact measure_eq_of_fourier_norm m d ρ hdLp hρLp hnorm

/-- Evaluation onto the full bidual is a homeomorphism and a group isomorphism. -/
theorem pontryaginDuality_conditional
    (bidualNorm : fourierBidualNormProp.{u})
    (plancherelEquiv : existsUniquePlancherelEquivProp.{u}) :
    pontryaginDualityProp.{u} := by
  intro G _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : μ.Regular := Measure.regular_haarMeasure
  obtain ⟨m, hm, _⟩ := existsUnique_compatibleDualHaar μ
  let : m.IsHaarMeasure := hm.1
  let : m.Regular := hm.2.1
  obtain ⟨d, hd, _⟩ := existsUnique_compatibleDualHaar m
  let : d.IsHaarMeasure := hd.1
  let E := bidualEvalValue (G := G)
  have hE : IsClosedEmbedding E := (bidualEval_closedEmbedding μ m hm).1
  have heq : d = Measure.map E μ :=
    bidualHaarNormalization_conditional bidualNorm plancherelEquiv μ m hm d hd
  have hsurj : Function.Surjective E := by
    intro η
    by_contra hη
    have hOpen := hE.isClosed_range.isOpen_compl
    have hzero : d (range E)ᶜ = 0 := by
      rw [heq, Measure.map_apply hE.continuous.measurable hOpen.measurableSet]
      simp
    exact (hOpen.measure_pos d ⟨η, hη⟩).ne' hzero
  let e := hE.isEmbedding.toHomeomorphOfSurjective hsurj
  exact ⟨ContinuousMulEquiv.mk' e (map_mul E), fun _ => rfl⟩

end FourierAN06.LCA

universe v8_closure_654d5f2e12cff836_u0
theorem _root_.«FourierAN06».«LCA».«bidualHaarNormalization» : _root_.«Specs».«FourierAN06».«LCA».«bidualHaarNormalizationProp».{v8_closure_654d5f2e12cff836_u0} :=
  @_root_.«FourierAN06».«LCA».«bidualHaarNormalization_conditional».{v8_closure_654d5f2e12cff836_u0} (@_root_.«FourierAN06».«LCA».«fourierBidualNorm».{v8_closure_654d5f2e12cff836_u0}) (@_root_.«FourierAN06».«LCA».«existsUnique_plancherelEquiv».{v8_closure_654d5f2e12cff836_u0})
theorem _root_.«FourierAN06».«LCA».«pontryaginDuality» : _root_.«Specs».«FourierAN06».«LCA».«pontryaginDualityProp».{v8_closure_654d5f2e12cff836_u0} :=
  @_root_.«FourierAN06».«LCA».«pontryaginDuality_conditional».{v8_closure_654d5f2e12cff836_u0} (@_root_.«FourierAN06».«LCA».«fourierBidualNorm».{v8_closure_654d5f2e12cff836_u0}) (@_root_.«FourierAN06».«LCA».«existsUnique_plancherelEquiv».{v8_closure_654d5f2e12cff836_u0})
