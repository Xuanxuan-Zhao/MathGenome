import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ConvolutionSquares
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelIsometry
import Mathlib.Analysis.Normed.Operator.Extend
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UrysohnsLemma

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.CompatibleDualHaar
/-! The `L²` extension of the integral Fourier transform on a locally compact abelian group. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped CompactlySupported ENNReal

namespace FourierAN06.LCA

universe u

open Specs.FourierAN06.LCA
  (agreesWithFourierIntegral convolutionSquareInitialInversionProp
    existsUniquePlancherelIsometryProp isCompatibleDualHaarValue)

private def compactToLp {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) :
    C_c(X, ℂ) →ₗ[ℂ] Lp ℂ p μ where
  toFun h := (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).toLp h
  map_add' h k := by
    exact MemLp.toLp_add (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport)
      (k.continuous.memLp_of_hasCompactSupport k.hasCompactSupport)
  map_smul' c h := by
    exact MemLp.toLp_const_smul c
      (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport)

private theorem denseRange_compactToLp {X : Type u} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.Regular] : DenseRange (compactToLp μ 2) := by
  intro f
  refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have hδε : δ < ε := by
    rcases eq_or_ne ε ∞ with rfl | ht
    · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε.ne' ht)
  obtain ⟨g, hgk, hge, hgc, hgm⟩ :=
    ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.exists_compact_continuous_approximation
      (by simp) (Lp.memLp f) hδ.ne'
  let h : C_c(X, ℂ) := ⟨⟨g, hgc⟩, hgk⟩
  refine ⟨compactToLp μ 2 h, ⟨h, rfl⟩, ?_⟩
  have he : compactToLp μ 2 h = hgm.toLp g := rfl
  rw [he, ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]
  exact hge.trans_lt hδε

private theorem norm_sq_toLp {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

section SimultaneousDensity

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.Regular]

/-- The same cutoff approximates a finite-measure indicator in both norms. -/
private theorem compact_indicator_approx (c : ℂ) {s : Set X} (hs : MeasurableSet s)
    (hsfin : μ s < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h : C_c(X, ℂ),
      eLpNorm ((h : X → ℂ) - s.indicator (fun _ => c)) 1 μ ≤ ε ∧
      eLpNorm ((h : X → ℂ) - s.indicator (fun _ => c)) 2 μ ≤ ε := by
  obtain ⟨a, ha, ha_bound⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 1)
    (by simp) (2 * c) hε.ne'
  obtain ⟨b, hb, hb_bound⟩ := exists_eLpNorm_indicator_le (μ := μ) (p := 2)
    (by simp) (2 * c) hε.ne'
  let δ : ℝ≥0∞ := min (a : ℝ≥0∞) (b : ℝ≥0∞)
  have hδ : 0 < δ := lt_min (ENNReal.coe_pos.mpr ha) (ENNReal.coe_pos.mpr hb)
  have hhalf := (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨K, hKs, hK, hKsmall⟩ := hs.exists_isCompact_sdiff_lt hsfin.ne hhalf
  obtain ⟨U, hsU, hU, _, hUsmall⟩ := hs.exists_isOpen_sdiff_lt hsfin.ne hhalf
  obtain ⟨φ, hφK, hφc, hφU, hφrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU (hKs.trans hsU)
  let h : C_c(X, ℂ) :=
    ⟨⟨fun x => φ x • c, φ.continuous.smul continuous_const⟩,
      (show HasCompactSupport φ from hφc).smul_right⟩
  have hsmall : μ (U \ K) ≤ δ := calc
    μ (U \ K) ≤ μ ((U \ s) ∪ (s \ K)) := by
      apply measure_mono
      intro x hx
      by_cases hxs : x ∈ s
      · exact Or.inr ⟨hxs, hx.2⟩
      · exact Or.inl ⟨hx.1, hxs⟩
    _ ≤ μ (U \ s) + μ (s \ K) := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hUsmall.le hKsmall.le
    _ = δ := ENNReal.add_halves δ
  have hpoint (x : X) :
      ‖((h : X → ℂ) - s.indicator (fun _ => c)) x‖ ≤
        ‖(U \ K).indicator (fun _ => 2 * c) x‖ := by
    change ‖φ x • c - s.indicator (fun _ => c) x‖ ≤ _
    by_cases hxK : x ∈ K
    · simpa only [hφK hxK, Pi.one_apply, one_smul, indicator_of_mem (hKs hxK),
        sub_self, norm_zero] using (norm_nonneg ((U \ K).indicator (fun _ => 2 * c) x))
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem (show x ∈ U \ K from ⟨hxU, hxK⟩), norm_mul]
      have hφnorm : ‖φ x • c‖ ≤ ‖c‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hφrange x).1]
        exact mul_le_of_le_one_left (norm_nonneg c) (hφrange x).2
      have hind : ‖s.indicator (fun _ => c) x‖ ≤ ‖c‖ := by
        by_cases hx : x ∈ s <;> simp [hx]
      calc
        _ ≤ ‖φ x • c‖ + ‖s.indicator (fun _ => c) x‖ := norm_sub_le _ _
        _ ≤ ‖c‖ + ‖c‖ := add_le_add hφnorm hind
        _ = ‖(2 : ℂ)‖ * ‖c‖ := by simp [two_mul]
    · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hxU (hφU hx))
      simp [hzero, hxU, show x ∉ s from fun hx => hxU (hsU hx)]
  have hm := (h.continuous.aestronglyMeasurable (μ := μ)).sub
    ((aestronglyMeasurable_const (b := c)).indicator hs)
  have hmeas : NullMeasurableSet (U \ K) μ :=
    (hU.measurableSet.diff hK.isClosed.measurableSet).nullMeasurableSet
  exact ⟨h,
    (eLpNorm_mono hm hpoint).trans (ha_bound _ (hsmall.trans (min_le_left _ _)) hmeas),
    (eLpNorm_mono hm hpoint).trans (hb_bound _ (hsmall.trans (min_le_right _ _)) hmeas)⟩

private theorem exists_compact_tendsto_both {f : X → ℂ}
    (hf₁ : MemLp f 1 μ) (hf₂ : MemLp f 2 μ) :
    ∃ h : ℕ → C_c(X, ℂ),
      Tendsto (fun n => compactToLp μ 1 (h n)) atTop (𝓝 (hf₁.toLp f)) ∧
      Tendsto (fun n => compactToLp μ 2 (h n)) atTop (𝓝 (hf₂.toLp f)) := by
  classical
  let J := (compactToLp μ 1).prod (compactToLp μ 2)
  let S := J.range.topologicalClosure
  have hind (c : ℂ) {s : Set X} (hs : MeasurableSet s)
      (h₁ : MemLp (s.indicator (fun _ => c)) 1 μ)
      (h₂ : MemLp (s.indicator (fun _ => c)) 2 μ) :
      (h₁.toLp _, h₂.toLp _) ∈ S := by
    by_cases hc : c = 0
    · subst c
      have hz : s.indicator (fun _ => (0 : ℂ)) = 0 := by ext x; simp
      have hzero (p : ℝ≥0∞) (hp : MemLp (s.indicator (fun _ => (0 : ℂ))) p μ) :
          hp.toLp _ = 0 :=
        (hp.toLp_congr MemLp.zero (EventuallyEq.of_eq hz)).trans (MemLp.toLp_zero _)
      rw [hzero 1 h₁, hzero 2 h₂]
      exact S.zero_mem
    have hsfin := SimpleFunc.measure_lt_top_of_memLp_indicator
      (p := 1) one_ne_zero ENNReal.one_ne_top hc hs h₁
    change (h₁.toLp _, h₂.toLp _) ∈ closure (range J)
    refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
    let δ := min ε 1 / 2
    have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
    have hδ : 0 < δ := ENNReal.half_pos hmin.ne'
    have hδε : δ < ε :=
      (ENNReal.half_lt_self hmin.ne' ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne).trans_le
        (min_le_left _ _)
    obtain ⟨h, hh₁, hh₂⟩ := compact_indicator_approx μ c hs hsfin hδ
    refine ⟨J h, ⟨h, rfl⟩, ?_⟩
    rw [edist_comm, Prod.edist_eq, max_lt_iff]
    change edist (compactToLp μ 1 h) (h₁.toLp _) < ε ∧
      edist (compactToLp μ 2 h) (h₂.toLp _) < ε
    simpa only [compactToLp, LinearMap.coe_mk, AddHom.coe_mk, Lp.edist_toLp_toLp]
      using And.intro (hh₁.trans_lt hδε) (hh₂.trans_lt hδε)
  have hsimple (g : SimpleFunc X ℂ) (hg₁ : MemLp g 1 μ) (hg₂ : MemLp g 2 μ) :
      (hg₁.toLp _, hg₂.toLp _) ∈ S := by
    induction g using SimpleFunc.induction with
    | @const c s hs =>
      change MemLp (s.indicator (fun _ => c)) 1 μ at hg₁
      change MemLp (s.indicator (fun _ => c)) 2 μ at hg₂
      exact hind c hs hg₁ hg₂
    | @add g k hdis ihg ihk =>
      rw [SimpleFunc.coe_add] at hg₁ hg₂
      have h₁ := (memLp_add_of_disjoint hdis g.aestronglyMeasurable).mp hg₁
      have h₂ := (memLp_add_of_disjoint hdis g.aestronglyMeasurable).mp hg₂
      change ((h₁.1.add h₁.2).toLp _, (h₂.1.add h₂.2).toLp _) ∈ S
      rw [MemLp.toLp_add h₁.1 h₁.2, MemLp.toLp_add h₂.1 h₂.2]
      exact S.add_mem (ihg h₁.1 h₂.1) (ihk h₁.2 h₂.2)
  let g := hf₁.aestronglyMeasurable.mk f
  have hg : Measurable g := hf₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf₁.aestronglyMeasurable.ae_eq_mk
  have hg₁ := hf₁.ae_eq hfg
  have hg₂ := hf₂.ae_eq hfg
  let v n := SimpleFunc.approxOn g hg (range g ∪ {0}) 0 (by simp) n
  have hv₁ n : MemLp (v n) 1 μ := SimpleFunc.memLp_approxOn_range hg hg₁ n
  have hv₂ n : MemLp (v n) 2 μ := SimpleFunc.memLp_approxOn_range hg hg₂ n
  have hlim₁ : Tendsto (fun n => (hv₁ n).toLp _) atTop (𝓝 (hg₁.toLp g)) :=
    SimpleFunc.tendsto_approxOn_range_Lp ENNReal.one_ne_top hg hg₁
  have hlim₂ : Tendsto (fun n => (hv₂ n).toLp _) atTop (𝓝 (hg₂.toLp g)) :=
    SimpleFunc.tendsto_approxOn_range_Lp (by simp) hg hg₂
  have hcl : (hg₁.toLp g, hg₂.toLp g) ∈ S :=
    J.range.isClosed_topologicalClosure.mem_of_tendsto (hlim₁.prodMk_nhds hlim₂)
      (Eventually.of_forall fun n => hsimple (v n) (hv₁ n) (hv₂ n))
  have hcl' : (hf₁.toLp f, hf₂.toLp f) ∈ closure (range J) := by
    rw [hf₁.toLp_congr hg₁ hfg, hf₂.toLp_congr hg₂ hfg]
    exact hcl
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hcl'
  choose h hh using hz
  have hJ : (fun n => J (h n)) = z := funext hh
  rw [← hJ] at hzlim
  exact ⟨h, (continuous_fst.tendsto _).comp hzlim, (continuous_snd.tendsto _).comp hzlim⟩

end SimultaneousDensity

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  (m : Measure (PontryaginDual G))

private theorem compact_parseval (initial : convolutionSquareInitialInversionProp.{u})
    (hm : isCompatibleDualHaarValue μ m) (h : C_c(G, ℂ)) :
    MemLp (fourierIntegral μ h) 2 m ∧
      (∫ χ, ‖fourierIntegral μ h χ‖ ^ 2 ∂m) = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  obtain ⟨_, ν, hν, _, hrep, hInt, hdens⟩ := initial μ m hm h
  let := hν
  have hsquare :
      fourierIntegral μ (convolutionSquare μ h) =
        fun χ => ((‖fourierIntegral μ h χ‖ ^ 2 : ℝ) : ℂ) :=
    funext (fourier_convolutionSquare μ h)
  change Integrable (fourierIntegral μ (convolutionSquare μ h)) m at hInt
  rw [hsquare] at hInt
  have hNormInt : Integrable (fun χ => ‖fourierIntegral μ h χ‖ ^ 2) m := by
    have hr := hInt.re
    change Integrable (fun χ => (((‖fourierIntegral μ h χ‖ ^ 2 : ℝ) : ℂ)).re) m at hr
    simpa only [Complex.ofReal_re] using hr
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (continuous_fourierIntegral μ h.integrable).aestronglyMeasurable).2 hNormInt, ?_⟩
  have hmass₁ : (∫ x, ‖h x‖ ^ 2 ∂μ) = ν.real univ := by
    have he := congrFun hrep 1
    change convolutionSquare μ h 1 = inversePositive ν 1 at he
    rw [convolutionSquare_one] at he
    apply Complex.ofReal_injective
    simpa [inversePositive, characterEval] using he
  have hmass₂ : ν.real univ = ∫ χ, ‖fourierIntegral μ h χ‖ ^ 2 ∂m := by
    have he := congrArg (fun η : ComplexMeasure (PontryaginDual G) => η univ) hdens
    change measureToComplex ν univ =
      m.withDensityᵥ (fourierIntegral μ (convolutionSquare μ h)) univ at he
    rw [measureToComplex, SignedMeasure.toComplexMeasure_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, hsquare,
      withDensityᵥ_apply hInt MeasurableSet.univ,
      Measure.restrict_univ, integral_complex_ofReal] at he
    exact congrArg Complex.re he
  exact (hmass₁.trans hmass₂).symm

private def compactFourier
    (hmem : ∀ h : C_c(G, ℂ), MemLp (fourierIntegral μ h) 2 m) :
    C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 m where
  toFun h := (hmem h).toLp (fourierIntegral μ h)
  map_add' h k := by
    rw [← MemLp.toLp_add (hmem h) (hmem k)]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun χ => by
      change fourierIntegral μ (h + k) χ = fourierIntegral μ h χ + fourierIntegral μ k χ
      have hl (a : C_c(G, ℂ)) :
          fourierC0 μ (compactToLp μ 1 a) χ = fourierIntegral μ a χ :=
        fourierCompactC0_apply μ a χ
      have ha := hl (h + k)
      rw [map_add, map_add] at ha
      exact ha.symm.trans (congrArg₂ (· + ·) (hl h) (hl k)))
  map_smul' c h := by
    change (hmem (c • h)).toLp (fourierIntegral μ (c • h)) =
      c • (hmem h).toLp (fourierIntegral μ h)
    rw [← MemLp.toLp_const_smul c (hmem h)]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun χ => by
      change fourierIntegral μ (c • h) χ = c • fourierIntegral μ h χ
      have hl (a : C_c(G, ℂ)) :
          fourierC0 μ (compactToLp μ 1 a) χ = fourierIntegral μ a χ :=
        fourierCompactC0_apply μ a χ
      have ha := hl (c • h)
      rw [map_smul, map_smul] at ha
      exact ha.symm.trans (congrArg (c • ·) (hl h)))

open private fourierC0_eq_integral_of_ae from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierDensity

/-- Conditional Plancherel isometry, using initial inversion for the
convolution squares of compactly supported continuous functions. -/
theorem existsUnique_plancherelIsometry_conditional
    (initial : convolutionSquareInitialInversionProp.{u}) :
    existsUniquePlancherelIsometryProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m hm
  have hs := compact_parseval μ m initial hm
  let e := compactToLp μ 2
  let A := compactFourier μ m (fun h => (hs h).1)
  have hnorm (h : C_c(G, ℂ)) : ‖A h‖ = ‖e h‖ := by
    have hsq : ‖A h‖ ^ 2 = ‖e h‖ ^ 2 := by
      change ‖((hs h).1).toLp (fourierIntegral μ h)‖ ^ 2 =
        ‖(h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).toLp h‖ ^ 2
      rw [norm_sq_toLp, norm_sq_toLp, (hs h).2]
    simpa only [sq_eq_sq_iff_abs_eq_abs, abs_norm] using hsq
  have hd : DenseRange e := denseRange_compactToLp μ
  let T := A.extendOfIsometry hd hnorm
  have hT (h : C_c(G, ℂ)) : (T (e h) : PontryaginDual G → ℂ) =ᵐ[m] fourierIntegral μ h := by
    change (A.extendOfIsometry hd hnorm (e h) : PontryaginDual G → ℂ)
      =ᵐ[m] fourierIntegral μ h
    rw [LinearMap.extendOfIsometry_eq]
    exact (hs h).1.coeFn_toLp
  refine ⟨T, ?_, ?_⟩
  · intro f hf hf₂
    change (T (hf₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[m] fourierIntegral μ f
    let hf₁ : MemLp f 1 μ := memLp_one_iff_integrable.2 hf
    obtain ⟨h, hh₁, hh₂⟩ := exists_compact_tendsto_both μ hf₁ hf₂
    have hl₂ : Tendsto (fun n => T (e (h n))) atTop (𝓝 (T (hf₂.toLp f))) :=
      (T.continuous.tendsto _).comp hh₂
    obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hl₂).exists_seq_tendsto_ae
    have hFourier₁ : Tendsto
        (fun n => fourierC0 μ (compactToLp μ 1 (h n))) atTop
        (𝓝 (fourierC0 μ (hf₁.toLp f))) :=
      ((fourierC0 μ).continuous.tendsto _).comp hh₁
    have hunif := ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hFourier₁
    have heq : ∀ᵐ χ ∂m, ∀ n, T (e (h n)) χ = fourierIntegral μ (h n) χ :=
      ae_all_iff.mpr (fun n => hT (h n))
    filter_upwards [hlim, heq] with χ hχ hχeq
    have hpoint : Tendsto (fun n => fourierIntegral μ (h n) χ) atTop
        (𝓝 (fourierIntegral μ f χ)) := by
      have he (n : ℕ) : fourierC0 μ (compactToLp μ 1 (h n)) χ =
          fourierIntegral μ (h n) χ := fourierCompactC0_apply μ (h n) χ
      simpa only [he, fourierC0_eq_integral_of_ae μ hf₁.coeFn_toLp χ] using
        hunif.tendsto_at χ
    have hsub : Tendsto (fun i => fourierIntegral μ (h (ns i)) χ) atTop
        (𝓝 (T (hf₂.toLp f) χ)) := by
      simpa only [hχeq] using hχ
    exact tendsto_nhds_unique hsub (hpoint.comp hns.tendsto_atTop)
  · intro U hU
    symm
    apply LinearMap.extendOfIsometry_unique A hd hnorm U
    apply LinearMap.ext
    intro h
    change U (e h) = A h
    apply Lp.ext
    have hu := hU (h : G → ℂ) h.integrable
      (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport)
    exact hu.trans ((hs h).1.coeFn_toLp).symm

end FourierAN06.LCA

universe v8_closure_427a1642ea4d81c1_u0
theorem _root_.«FourierAN06».«LCA».«existsUnique_plancherelIsometry» : _root_.«Specs».«FourierAN06».«LCA».«existsUniquePlancherelIsometryProp».{v8_closure_427a1642ea4d81c1_u0} :=
  @_root_.«FourierAN06».«LCA».«existsUnique_plancherelIsometry_conditional».{v8_closure_427a1642ea4d81c1_u0} (@_root_.«FourierAN06».«LCA».«convolutionSquare_initialInversion».{v8_closure_427a1642ea4d81c1_u0})
