import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ArraySynthesis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MixedConvolution
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays Specs.JointAnalysis.AN11.C06_03
open Specs.JointAnalysis.AN11.MixedConvolution
namespace JointAnalysis.AN11.C06_03

open private fourier_block symbol_temperate
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
open private inhomogeneous_radial_bounds count_extendScales
  inhomogeneous_besov_eq_array inhomogeneous_triebelLizorkin_eq_array
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence
open private seminorm_decay norm_scaledKernel
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PeetreMaximal
open private bandWeight dyadicWeight_le count_norm_band
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds
open private estimate am sm from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MixedConvolution

variable {d : ℕ} {p q : ℝ≥0∞} {r : InhomogeneousResolution d} {ψ : FiltersValue d}

theorem compatibility : compatibilityType := by
  intro d ψ p t hp ht g h he
  have eq (j : ℕ) : Tempered.regularLp (g j) = Tempered.regularLp (h j) := by
    apply DFunLike.ext
    intro v
    rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularLp_apply]
    apply integral_congr_ae
    filter_upwards [he j] with x hx
    rw [hx]
  unfold synthesisValue synthesisTermValue
  simp_rw [eq]

private theorem reproduce (a b : CompactSymbol d)
    (h : ∀ x ∈ tsupport a.toFun, b x = 1) (T : Tempered.Distribution d) :
    block b (block a T) = block a T := by
  apply (Tempered.fourier d).injective
  rw [fourier_block, fourier_block]
  apply DFunLike.ext
  intro v
  change Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ a.toFun
    (SchwartzMap.smulLeftCLM ℂ b.toFun v)) =
    Tempered.fourier d T (SchwartzMap.smulLeftCLM ℂ a.toFun v)
  congr 1
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate a),
    SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate b), smul_eq_mul]
  by_cases hx : a.toFun x = 0
  · simp [hx]
  rw [h x (subset_closure hx), one_mul]

private theorem regular [Fact (1 ≤ p)] {T : Tempered.Distribution d}
    {g : ComponentsValue d p} (h : Analyzes r T g) (j : ℕ) :
    Tempered.regularLp (g j) = block (r.symbol j) T := by
  have ht := FourierAN06.Scales.blockFun_temperate (r.symbol j) T
  rw [← FourierAN06.Scales.regularFunction_blockFun _ _ ht]
  apply (AN06.Fourier.Tempered.regularLp_eq_iff _ _).mpr
  intro v
  rw [AN06.Fourier.Tempered.regularFunction_apply]
  apply integral_congr_ae
  filter_upwards [h j] with x hx
  rw [hx]
  rfl

private theorem recover [Fact (1 ≤ p)] {T : Tempered.Distribution d}
    {g : ComponentsValue d p} (h : Analyzes r T g)
    (ha : ∀ j ξ, ξ ∈ tsupport (r.symbol j).toFun → symbolValue ψ j ξ = 1) :
    synthesisValue ψ g = T := by
  have eq : synthesisTermValue ψ g = fun j => inhomogeneousBlock r j T := by
    funext j
    rw [synthesisTermValue, regular h]
    exact reproduce _ _ (ha j) T
  rw [synthesisValue, eq]
  exact (FourierAN06.Scales.inhomogeneous_reconstruction r T).tsum_eq

theorem analysisUnique {T : Tempered.Distribution d} {g h : ComponentsValue d p}
    (hg : Analyzes r T g) (hh : Analyzes r T h) : g = h :=
  funext fun j => Lp.ext ((hg j).trans (hh j).symm)

private theorem majorant {L : ℤ → ℤ → Schwartz d} {B : ℕ → ℕ → ℝ≥0}
    (hb : MixedKernelBounds.profilesBoundedBy L B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t (j : ℕ) (z : Euclidean d),
      ‖PeetreMaximal.scaledKernel j (L k t) z‖ₑ ≤ kernel C m j z := by
  let U := max (B 0 0 : ℝ) (B m 0)
  have hu : 0 ≤ U := (NNReal.coe_nonneg _).trans (le_max_left _ _)
  refine ⟨2 ^ m * U, by positivity, fun k t j z => ?_⟩
  have h := seminorm_decay (N := m) (L k t) hu
    ((hb 0 0 k t).trans (le_max_left _ _)) ((hb m 0 k t).trans (le_max_right _ _))
    ((2 : ℝ)^j • z)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^j)] at h
  rw [← ofReal_norm, norm_scaledKernel, zpow_natCast, kernel, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm ((2 : ℝ)^m * U)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private def weighted (s : ℝ) (u : ℕ → Euclidean d → ℂ) (j : ℕ) (y : Euclidean d) :=
  (↑((2 : ℝ) ^ (((j : ℤ) : ℝ) * s)) : ℂ) * u j y

private theorem weighted_norm (s : ℝ) (u : ℕ → Euclidean d → ℂ) (j : ℕ) (y : Euclidean d) :
    ‖weighted s u j y‖ₑ = dyadicWeight s j * ‖u j y‖ₑ := by
  rw [weighted, enorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  rfl

private theorem conv_le (s : ℝ) (u : ℕ → Euclidean d → ℂ) (j : ℕ)
    (a : Euclidean d → ℂ) {C M : ℝ} (ha : ∀ z, ‖a z‖ₑ ≤ kernel C M j z)
    (x : Euclidean d) :
    dyadicWeight s j * ‖Specs.AN06.Convolution.convolution a (u j) x‖ₑ ≤
      applyKernel C M j (fun y => ‖weighted s u j y‖ₑ) x := by
  have e : Specs.AN06.Convolution.convolution a (u j) x = ∫ y, a (x-y) * u j y := by
    change (∫ y, a y * u j (x-y)) = _
    simpa only [Function.comp_apply, sub_sub_cancel] using
      integral_sub_left_eq_self (fun y => a (x-y) * u j y) volume x
  rw [e]
  refine (mul_le_mul_of_nonneg_left (enorm_integral_le_lintegral_enorm _) zero_le).trans ?_
  rw [← lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro y
  dsimp only
  rw [enorm_mul, weighted_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (ha _) zero_le

private theorem band_le (s : ℝ) (hq : 1 ≤ q) (N : ℕ) (L : ℤ → ℤ → Schwartz d)
    (u : ℕ → Euclidean d → ℂ) {C M : ℝ}
    (ha : ∀ k t (j : ℕ) (z : Euclidean d),
      ‖PeetreMaximal.scaledKernel j (L k t) z‖ₑ ≤ kernel C M j z)
    (x : Euclidean d) :
    eLpNorm (fun k => dyadicWeight s k *
      ‖MixedKernelBounds.bandConvolution (Ici 0) N L (extendScales u) k x‖ₑ) q Measure.count ≤
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ≥0∞) * bandWeight s N *
      eLpNorm (fun j => applyKernel C M j (fun y => ‖weighted s u j y‖ₑ) x) q Measure.count := by
  let v := fun j => applyKernel C M j (fun y => ‖weighted s u j y‖ₑ) x
  have e : eLpNorm (extendScales v) q Measure.count = eLpNorm v q Measure.count := by
    rw [count_extendScales (extendScales v) (fun j hj => ite_eq_right hj.not_ge) (zero_lt_one.trans_le hq).ne']
    simp [extendScales]
  change _ ≤ _ * eLpNorm v q Measure.count
  rw [← e]
  apply count_norm_band hq
  intro k
  by_cases hk : k ∈ Ici (0 : ℤ)
  · simp only [MixedKernelBounds.bandConvolution, ite_eq_left hk]
    refine (mul_le_mul_of_nonneg_left (enorm_sum_le _ _) zero_le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    refine (mul_le_mul_of_nonneg_right (dyadicWeight_le (s := s) ht k) zero_le).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le
    by_cases hj : 0 ≤ k + t
    · obtain ⟨j,hj'⟩ := Int.eq_ofNat_of_zero_le hj
      rw [hj']
      simp only [extendScales, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact conv_le s u j _ (ha k t j) x
    simp [extendScales,hj,Specs.AN06.Convolution.convolution]
  simp [MixedKernelBounds.bandConvolution,hk]

private theorem blockMeas (r : InhomogeneousResolution d) (T : Tempered.Distribution d)
    (j : ℕ) : Measurable (inhomogeneousBlockFun r j T) :=
  (FourierAN06.Scales.blockFun_temperate (r.symbol j) T).1.continuous.measurable

private theorem interior (r : InhomogeneousResolution d) (ψ : FiltersValue d)
    (s : ℝ) [Fact (1 ≤ p)] [ht : Fact (p < ∞)] [hq : Fact (1 ≤ q)] (hp : 1 < p) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ ∀ g ∈ fSpaceValue d s p q,
      inhomogeneousTriebelLizorkinNorm r s p q (synthesisValue ψ g) ≤ A * fNormValue s p q g := by
  obtain ⟨N,L,B,hb,hl⟩ := ArraySynthesis.assembly r ψ
  obtain ⟨C,hc,ha⟩ := majorant hb (d+1)
  obtain ⟨K,hK,hest⟩ := estimate d hc (show (d : ℝ) < ↑(d+1) by push_cast; linarith)
    hp ht.out hq.out
  let D := ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ≥0∞) * bandWeight s N
  have hD : D < ∞ := ENNReal.mul_lt_top (by simp) (by simp)
  refine ⟨1 + D*K, by positivity, ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hD hK⟩, ?_⟩
  intro g hg
  let u := fun j => (Lp.aestronglyMeasurable (g j)).mk (g j)
  have hu (j) : u j =ᵐ[volume] ⇑(g j) := (Lp.aestronglyMeasurable (g j)).ae_eq_mk.symm
  have hm (j) : Measurable (weighted s u j) :=
    measurable_const.mul (Lp.aestronglyMeasurable (g j)).measurable_mk
  have he : mixed p q (fun j y => ‖weighted s u j y‖ₑ) = fNormValue s p q g := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr hu] with x hx
    simp only [weighted_norm,hx]
  have h := hest _ hm (he.symm ▸ (show fNormValue s p q g < ∞ from hg))
  rw [he] at h
  let v := fun j => applyKernel C (d+1 : ℕ) j (fun y => ‖weighted s u j y‖ₑ)
  have hq0 := zero_lt_one.trans_le hq.out
  have hv := sm (u := v) hq0 (fun j => am j (hm j).enorm)
  let w := fun j => inhomogeneousBlockFun r j (synthesisValue ψ g)
  have hw := sm (u := fun j x => dyadicWeight s j * ‖w j x‖ₑ) hq0
    (fun j => measurable_const.mul (blockMeas r _ j).enorm)
  have eq : extendScales w = MixedKernelBounds.bandConvolution (Ici 0) N L (extendScales u) :=
    hl g _ (ArraySynthesis.fConvergence ψ s p q g hg) u hu
  refine le_trans (b := D * mixed p q v) ?_ ((mul_le_mul_of_nonneg_left h zero_le).trans ?_)
  · unfold mixed
    rw [← eLpNorm_const_mul_ennreal hv.aestronglyMeasurable]
    apply eLpNorm_mono_enorm hw.aestronglyMeasurable
    intro x
    have z := band_le s hq.out N L u ha x
    rw [← eq, count_extendScales _ (fun j hj => by simp [extendScales,hj.not_ge]) hq0.ne'] at z
    simpa only [enorm_eq_self,extendScales,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast] using z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le) zero_le

private theorem fEstimate (r : InhomogeneousResolution d) (ψ : FiltersValue d)
    {C : ℝ} (hc : 0 < C) (s : ℝ) [hp : Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)] :
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ ∀ g ∈ fDomain d C s p q,
      inhomogeneousTriebelLizorkinNorm r s p q (synthesisValue ψ g) ≤ A * fNormValue s p q g := by
  rcases hp.out.eq_or_lt with e|h
  · subst p
    obtain ⟨A,hA,ha⟩ := ArraySynthesis.endpointEstimate r ψ C s hc q
    exact ⟨A, ENNReal.coe_pos.mpr hA, ENNReal.coe_lt_top, fun g hg => ha g ⟨hg.1,hg.2 rfl⟩⟩
  obtain ⟨A,hA,hf,ha⟩ := interior (q := q) r ψ s h
  exact ⟨A,hA,hf,fun g hg => ha g hg.1⟩

private theorem analysisExists (r : InhomogeneousResolution d) (T : Tempered.Distribution d)
    (hm : ∀ j : ℕ, MemLp (inhomogeneousBlockFun r j T) p volume) :
    ∃ g : ComponentsValue d p, Analyzes r T g :=
  ⟨fun j => (hm j).toLp _, fun j => (hm j).coeFn_toLp⟩

theorem analysisSupport [Fact (1 ≤ p)] {C : ℝ} (hc : CoversValue r C)
    {T : Tempered.Distribution d} {g : ComponentsValue d p} (h : Analyzes r T g)
    (j : ℕ) : PeetreMaximal.frequencySupportIn (g j) (C * (2 : ℝ)^j) := by
  intro v hv
  rw [regular h]
  apply FourierAN06.Scales.block_frequencySupported (r.symbol j) T v
  exact Set.disjoint_left.mpr fun ξ hx hy => hv hx (hc.2 j hy)

private theorem besov (ha : ∀ j ξ, ξ ∈ tsupport (r.symbol j).toFun → symbolValue ψ j ξ = 1)
    (s : ℝ) [Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    Retracts r ψ (InhomogeneousBesov r s p q) (bSpaceValue d s p q)
      (inhomogeneousBesovNorm r s p q) (bNormValue s p q) := by
  constructor
  · intro T ht
    have hq0 := (zero_lt_one.trans_le hq.out).ne'
    change inhomogeneousBesovNorm r s p q T < ∞ at ht
    have ht' := (inhomogeneous_besov_eq_array r s p q hq0 T).symm.trans_lt ht
    have hm (j : ℕ) : MemLp (inhomogeneousBlockFun r j T) p volume := by
      simpa [extendScales] using
        FourierAN06.Scales.MixedKernelBounds.memLp_of_besovNorm_lt_top hq0 ht' (j : ℤ)
    obtain ⟨g,hg⟩ := analysisExists r T hm
    have he : bNormValue s p q g = inhomogeneousBesovNorm r s p q T := by
      unfold bNormValue inhomogeneousBesovNorm besovExpression
      simp_rw [fun j => eLpNorm_congr_ae (p := p) (hg j)]
    rw [← he] at ht
    exact ⟨g, ⟨hg,ht,he,recover hg ha⟩, fun _ h => analysisUnique h.1 hg⟩
  obtain ⟨A,hA,h⟩ := ArraySynthesis.bEstimate r ψ s p q
  refine ⟨A,ENNReal.coe_pos.mpr hA,ENNReal.coe_lt_top,fun g hg =>
    ⟨ArraySynthesis.bConvergence ψ s p q g hg, ?_, h g hg⟩⟩
  exact (h g hg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)

private theorem triebel (ha : ∀ j ξ, ξ ∈ tsupport (r.symbol j).toFun → symbolValue ψ j ξ = 1)
    {C : ℝ} (hc : CoversValue r C) (s : ℝ)
    [Fact (1 ≤ p)] [Fact (p < ∞)] [hq : Fact (1 ≤ q)] :
    Retracts r ψ (InhomogeneousTriebelLizorkin r s p q) (fDomain d C s p q)
      (inhomogeneousTriebelLizorkinNorm r s p q) (fNormValue s p q) := by
  constructor
  · intro T ht
    have hq0 := (zero_lt_one.trans_le hq.out).ne'
    change inhomogeneousTriebelLizorkinNorm r s p q T < ∞ at ht
    have ht' := (inhomogeneous_triebelLizorkin_eq_array r s p q hq0 T).symm.trans_lt ht
    have hm (j : ℕ) : MemLp (inhomogeneousBlockFun r j T) p volume := by
      have hm' := FourierAN06.Scales.MixedKernelBounds.memLp_of_triebelLizorkinNorm_lt_top
        hq0 ht' (j : ℤ)
      simp only [extendScales,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast] at hm'
      exact hm' (blockMeas r T j).aestronglyMeasurable
    obtain ⟨g,hg⟩ := analysisExists r T hm
    have he : fNormValue s p q g = inhomogeneousTriebelLizorkinNorm r s p q T := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_all_iff.mpr hg] with x hx
      simp only [hx]
    rw [← he] at ht
    exact ⟨g, ⟨hg,⟨ht,fun _ => analysisSupport hc hg⟩,he,recover hg ha⟩,
      fun _ h => analysisUnique h.1 hg⟩
  obtain ⟨A,hA,hf,h⟩ := fEstimate (p := p) (q := q) r ψ hc.1 s
  refine ⟨A,hA,hf,fun g hg =>
    ⟨ArraySynthesis.fConvergence ψ s p q g hg.1, ?_, h g hg⟩⟩
  exact (h g hg).trans_lt (ENNReal.mul_lt_top hf hg.1)

theorem common : commonType := by
  intro d r
  constructor
  · obtain ⟨C,hc,hu,-⟩ := inhomogeneous_radial_bounds r
    refine ⟨C,hc,?_⟩
    intro j ξ hx
    simpa [Metric.mem_closedBall] using hu j (Int.natCast_nonneg j) ξ (by simpa using hx)
  intro R a b hR hlow ha hai hb
  obtain ⟨ψ,hψ⟩ := Arrays.filtersExist r R a b hR hlow ha hai hb
  have h := hψ.2.2.2.2.2.2.2
  refine ⟨ψ,hψ,?_,?_⟩
  · intro s p q hp hq
    exact besov h s
  intro C hc s p q hp ht hq
  exact triebel h hc s

/-- Analysis respects linear combinations even across different smoothness classes. -/
theorem analysisLinear [Fact (1 ≤ p)] {T U : Tempered.Distribution d}
    {g h : ComponentsValue d p} (hg : Analyzes r T g) (hh : Analyzes r U h) (c : ℂ) :
    Analyzes r (T + c • U) (g + c • h) := by
  intro j
  change ⇑(g j + c • h j) =ᵐ[volume] blockFun (r.symbol j) (T + c • U)
  filter_upwards [Lp.coeFn_add (g j) (c • h j), Lp.coeFn_smul c (h j), hg j, hh j]
    with x he hs hx hy
  rw [he, Pi.add_apply, hs, Pi.smul_apply, hx, hy]
  unfold inhomogeneousBlockFun blockFun
  rw [map_add, map_smul]
  rfl

/-- Linearity on the convergence domain of the common series. -/
theorem synthesisLinear [Fact (1 ≤ p)] {T U : Tempered.Distribution d}
    {g h : ComponentsValue d p} (hg : HasSynthesisValue ψ g T)
    (hh : HasSynthesisValue ψ h U) (c : ℂ) :
    HasSynthesisValue ψ (g + c • h) (T + c • U) := by
  unfold HasSynthesisValue at *
  have e : synthesisTermValue ψ (g + c • h) =
      fun j => synthesisTermValue ψ g j + c • synthesisTermValue ψ h j := by
    funext j
    simp only [synthesisTermValue, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rw [e]
  exact hg.add (hh.const_smul c)

end JointAnalysis.AN11.C06_03
