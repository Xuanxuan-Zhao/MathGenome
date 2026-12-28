import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_08
import Mathlib.Data.PNat.Interval
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IntervalSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D01_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmImage
noncomputable section
open MeasureTheory Filter Set ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
namespace FourVolumeAnalysis.AN09
open PVMSpec

private abbrev idx (n : ℕ+) : ℝ := (n : ℕ)

private theorem finiteWindow (E : ProjectionValuedMeasure ℝ SeqHilbert)
    (mask : ∀ B x n, E B x n = (idx ⁻¹' B).indicator (⇑x) n)
    (a b : ℝ) : FiniteDimensional ℂ (E (Ioo a b)).range := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt b
  let N := Nat.succPNat m
  let P := E (Ioo a b)
  let L : P.range →ₗ[ℂ] (↥(Icc (1 : ℕ+) N) → ℂ) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective L
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨x,y,rfl⟩ hx
  apply Subtype.ext
  apply lp.ext
  funext n
  by_cases hn : n ≤ N
  · exact congrFun hx ⟨n, n.2, hn⟩
  change E (Ioo a b) y n = 0
  rw [mask, indicator_of_notMem]
  intro h
  have lt : (n : ℕ) < m := by exact_mod_cast (show idx n < (m : ℝ) from h.2.trans hm)
  exact hn (show (n : ℕ) ≤ m + 1 from by omega)

private theorem compactByWindows (E : ProjectionValuedMeasure ℝ SeqHilbert)
    (mask : ∀ B x n, E B x n = (idx ⁻¹' B).indicator (⇑x) n)
    (D : SeqHilbert →L[ℂ] SeqHilbert) (d : ℕ+ → ℂ)
    (hd : ∀ x n, D x n = d n * x n) (ht : Tendsto d atTop (nhds 0)) :
    IsCompactOperator D := by
  let P := fun N : ℕ+ => E (Ioo 0 (idx N))
  have lim : Tendsto (fun N => (P N).comp D) atTop (nhds D) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (ε/2) (half_pos he))
    filter_upwards [eventually_ge_atTop M] with N hN
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
    intro x
    rw [← Real.norm_of_nonneg (half_pos he).le, ← Complex.norm_real, ← norm_smul]
    apply lp.norm_mono (by norm_num)
    intro n
    change ‖D x n - E (Ioo 0 (idx N)) (D x) n‖ ≤ ‖((ε/2 : ℝ) : ℂ) * x n‖
    rw [mask]
    by_cases h : n < N
    · have hm : n ∈ idx ⁻¹' Ioo 0 (idx N) := by
        change 0 < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) < ((N : ℕ) : ℝ)
        exact ⟨by exact_mod_cast n.pos, by exact_mod_cast (show (n : ℕ) < (N : ℕ) from h)⟩
      rw [indicator_of_mem hm, sub_self, norm_zero]
      exact norm_nonneg _
    · have hm : n ∉ idx ⁻¹' Ioo 0 (idx N) := fun hn =>
        h (Nat.cast_lt.mp (show idx n < idx N from hn.2))
      rw [indicator_of_notMem hm, sub_zero, hd, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos he).le]
      exact mul_le_mul_of_nonneg_right (by simpa using (hM n (hN.trans (le_of_not_gt h))).le)
        (norm_nonneg _)
  apply isCompactOperator_of_tendsto lim
  apply Eventually.of_forall
  intro N
  have : FiniteDimensional ℂ (P N).range := finiteWindow E mask _ _
  exact (isCompactOperator_of_locallyCompactSpace_rng (P N).range.subtypeL).comp_clm
    ((P N).rangeRestrict.comp D)

private theorem tailLimit (z : ℂ) :
    Tendsto (fun n : ℕ+ => (((n : ℕ) : ℂ) - z)⁻¹) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro b
  have ht : Tendsto idx atTop atTop := tendsto_natCast_atTop_iff.mpr tendsto_PNat_val_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (b + ‖z‖))] with n hn
  apply le_trans _ (norm_sub_norm_le (((n : ℕ) : ℂ)) z)
  rw [Complex.norm_natCast]
  exact le_sub_iff_add_le.mpr hn

private theorem spectralReal (E : ProjectionValuedMeasure ℝ SeqHilbert)
    (ha : SymmetricSpec.selfAdjoint (pvmIntegralValue E Complex.ofReal))
    (z : ℂ) (hz : z ∈ operatorSpectrum (pvmIntegralValue E Complex.ofReal)) : z.im = 0 := by
  obtain ⟨hn,_⟩ := stoneRealResolution _ E rfl
  obtain ⟨_,_,_,hs,hr⟩ := normalSpectralRepresentation _ hn
  rw [← hs] at hz
  by_contra h
  exact hz {w | w.im ≠ 0} (isOpen_ne_fun Complex.continuous_im continuous_const) h (hr ha).1

open IntervalSpec in
theorem continuumExample : continuumExampleSpec := by
  have ha := intervalCoordinate.1
  have hc : continuousSubspace A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    apply (mem_continuousSubspace A E rfl x).mpr
    intro r
    have := (intervalCoordinate.2.2 x).2
    have hz := measure_singleton (μ := E.diagonalMeasure x) r
    rw [E.diagonalMeasure_apply x _ (measurableSet_singleton r), ENNReal.ofReal_eq_zero] at hz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (E {r} x)])
  have hp : purePointSubspace A = ⊥ := by
    rw [← continuousSubspace_orthogonal, hc, Submodule.top_orthogonal_eq_bot]
  obtain ⟨U,hu,_⟩ := stoneConverse A ha
  refine ⟨intervalCoordinate, intervalSpectra, hc, U, hu, fun x => ?_⟩
  obtain ⟨avg,orb⟩ := rage A ha U hu x
  refine ⟨avg.mp (show x ∈ continuousSubspace A by rw [hc]; exact Submodule.mem_top), ?_⟩
  rw [← orb]
  change x ∈ purePointSubspace A ↔ _
  rw [hp, Submodule.mem_bot]

theorem discreteExample : discreteExampleSpec := by
  classical
  obtain ⟨P,hP,_,hdiag⟩ := diagonalPvm
  have hm : Measurable idx := measurable_of_countable _
  let E := pvmImageValue P idx hm
  let A := pvmIntegralValue E Complex.ofReal
  have mask : ∀ B x n, E B x n = (idx ⁻¹' B).indicator (⇑x) n :=
    fun B => hP (idx ⁻¹' B)
  have ha : SymmetricSpec.selfAdjoint A := by
    have h := truncationLaws E Complex.ofReal Complex.measurable_ofReal
    refine ⟨h.2.1, ?_⟩
    have e : star (Complex.ofReal : ℝ → ℂ) = Complex.ofReal := by funext t; simp
    have adj := h.2.2.2.1
    rw [e] at adj
    exact adj.symm
  have eq : A = pvmIntegralValue P (Complex.ofReal ∘ idx) :=
    ((pvmImageLaws P idx hm).2.2.1 Complex.ofReal Complex.measurable_ofReal).1
  have dom : ∀ x : SeqHilbert, x ∈ A.domain ↔
      Summable (fun n : ℕ+ => idx n ^ 2 * ‖x n‖ ^ 2) := by
    rw [eq]
    simpa [idx] using (hdiag (Complex.ofReal ∘ idx)).1
  have act : ∀ (x : A.domain) (n : ℕ+), A x n = ((n : ℕ) : ℂ) * x.val n := by
    rw [eq]
    simpa [idx] using (hdiag (Complex.ofReal ∘ idx)).2
  have hf := finiteWindow E mask
  have hc : continuousSubspace A = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    have h := (mem_continuousSubspace A E rfl x).mp hx
    apply lp.ext
    funext n
    have hn := mask {idx n} x n
    rw [h, indicator_of_mem (show n ∈ idx ⁻¹' {idx n} from rfl)] at hn
    exact hn.symm
  have hp : purePointSubspace A = ⊤ := by
    rw [← continuousSubspace_orthogonal, hc, Submodule.bot_orthogonal_eq_top]
  obtain ⟨U,hu,_⟩ := stoneConverse A ha
  refine ⟨E,ha,dom,act,?_,?_,?_,hf,?_,hp,U,hu,?_⟩
  · intro n
    have he : (lp.single 2 n (1 : ℂ) : SeqHilbert) ∈ A.domain := by
      apply (dom _).mpr
      apply summable_of_ne_finset_zero (s := {n})
      intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [lp.single_apply,hi]
    refine ⟨he,?_⟩
    apply lp.ext
    funext i
    rw [act]
    by_cases hi : i = n
    · subst i; rfl
    simp [lp.single_apply,hi]
  · by_contra h
    exact one_ne_zero (spectralReal E ha Complex.I h)
  · intro z R
    have coord (x : SeqHilbert) (n : ℕ+) :
        (z - ((n : ℕ) : ℂ)) * R.inverse x n = x n := by
      have h := congrArg (fun y : SeqHilbert => y n) (R.right_inverse x)
      change z * R.inverse x n - A ⟨_,R.mem_domain x⟩ n = x n at h
      rw [act] at h
      rw [sub_mul]
      exact h
    have coeff (x : SeqHilbert) (n : ℕ+) :
        (-R.inverse) x n = (((n : ℕ) : ℂ) - z)⁻¹ * x n := by
      have ne : ((n : ℕ) : ℂ) - z ≠ 0 := by
        intro h
        have bad := coord (lp.single 2 n 1) n
        rw [sub_eq_zero.mpr (sub_eq_zero.mp h).symm] at bad
        simp [lp.single_apply] at bad
      change -(R.inverse x n) = _
      apply mul_left_cancel₀ ne
      rw [mul_inv_cancel_left₀ ne]
      rw [mul_neg, ← neg_mul, neg_sub, coord]
    refine ⟨coeff,tailLimit z,?_⟩
    have h := compactByWindows E mask (-R.inverse) _ coeff (tailLimit z)
    simpa using h.neg
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨⟨_,_,crit⟩,diff⟩ := selfAdjointWeylCriterion A ha
    have hs : z ∈ operatorSpectrum A := by rw [diff] at hz; exact hz.1
    have real : (z.re : ℂ) = z := Complex.ext rfl (spectralReal E ha z hs).symm
    have h := (crit z.re).2.mp ((crit z.re).1.mp (real.symm ▸ hz))
    exact ((weylSequence A ha).2 E rfl z.re).mpr h 1 zero_lt_one (hf _ _)
  · intro x
    exact (rage A ha U hu x).2.mp (show x ∈ purePointSubspace A by rw [hp]; exact Submodule.mem_top)

end FourVolumeAnalysis.AN09
