import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineOrbit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineStrata
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApNested
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

namespace OrdinaryV89.AffineOrbit

open AffineRecords AffineModelSpec AffineFieldsSpec AffineStrataSpec AffineOrbitSpec

noncomputable section

variable {k : ℕ} {v : Factors k} (A : Model v)

private theorem invariant_mul {E : Type*} (F : PositiveRecord k → E) {a b : ℕ+}
    (ha : F ∘ A.prefixModel.D a =ᵐ[reference A] F)
    (hb : F ∘ A.prefixModel.D b =ᵐ[reference A] F) :
    F ∘ A.prefixModel.D (a * b) =ᵐ[reference A] F := by
  have h := (AffineReference.dilation_nonsingular A b).ae_eq_comp ha
  rw [← A.prefixModel.dilate_mul]
  exact h.trans hb

set_option maxHeartbeats 1000000 in
private theorem invariant_smooth {E : Type*} (F : PositiveRecord k → E)
    (J : Finset Nat.Primes)
    (hp : ∀ p ∈ J, F ∘ A.prefixModel.D ⟨p.val, p.property.pos⟩ =ᵐ[reference A] F)
    (a : smoothScales J) : F ∘ A.prefixModel.D a.val =ᵐ[reference A] F := by
  have h : ∀ n : ℕ, ∀ hn : 0 < n, (⟨n, hn⟩ : ℕ+) ∈ smoothScales J →
      F ∘ A.prefixModel.D ⟨n, hn⟩ =ᵐ[reference A] F := by
    apply induction_on_primes
    · simp
    · intro _ _
      change F ∘ A.prefixModel.D 1 =ᵐ[reference A] F
      rw [A.prefixModel.dilate_one]
      exact ae_eq_rfl
    · intro p n hprime ih hn hs
      have hn' : 0 < n := pos_of_mul_pos_right hn (Nat.zero_le p)
      have hpn : (⟨n, hn'⟩ : ℕ+) ∈ smoothScales J :=
        fun q hq => hs q (hq.trans (dvd_mul_left n p))
      let pp : ℕ+ := ⟨p, hprime.pos⟩
      let nn : ℕ+ := ⟨n, hn'⟩
      have hp' : F ∘ A.prefixModel.D pp =ᵐ[reference A] F :=
        hp ⟨p, hprime⟩ (hs ⟨p, hprime⟩ (dvd_mul_right p n))
      have hmul : pp * nn = ⟨p * n, hn⟩ := Subtype.ext rfl
      exact hmul ▸ invariant_mul A F hp' (ih hn' hpn)
  exact h a.val.val a.val.property a.property

private theorem firstPrimes_mono : Monotone firstPrimes := by
  intro r s hrs
  exact Finset.image_subset_image (Finset.range_mono hrs)

private theorem exists_mem_firstPrimes (p : Nat.Primes) : ∃ r, p ∈ firstPrimes r := by
  have hp : (p : ℕ) ∈ Set.range (Nat.nth Nat.Prime) := Nat.subset_range_nth p.property
  obtain ⟨n, hn⟩ := hp
  refine ⟨n + 1, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩⟩
  exact Subtype.ext hn

private theorem invariant_le_completed (scales : Set ℕ+) :
    dilationInvariantUnder A scales ≤ completedSpace A := fun _ hs => hs.1

private theorem primeField_anti {J K : Finset Nat.Primes} (h : J ⊆ K) :
    primeDilationInvariant A K ≤ primeDilationInvariant A J := by
  intro s hs
  refine ⟨hs.1, fun a ha => hs.2 a ?_⟩
  obtain ⟨p, hp, heq⟩ := ha
  exact ⟨p, h hp, heq⟩

private theorem fullField_le_primeField (J : Finset Nat.Primes) :
    dilationInvariant A ≤ primeDilationInvariant A J :=
  fun _ hs => ⟨hs.1, fun a _ => hs.2 a (mem_univ _)⟩

private theorem invariant_measurable_congr {𝕜 : Type} [RCLike 𝕜] {F G : PositiveRecord k → 𝕜}
    {scales : Set ℕ+} (hF : Measurable[dilationInvariantUnder A scales] F)
    (hFG : F =ᵐ[reference A] G) : Measurable[dilationInvariantUnder A scales] G := by
  obtain ⟨hm, hi⟩ := (AffineReference.measurable_dilationInvariantUnder A scales F).mp hF
  refine (AffineReference.measurable_dilationInvariantUnder A scales G).mpr ⟨?_, ?_⟩
  · have hm' : NullMeasurable F (reference A) := hm
    exact (hm'.congr hFG).measurable'
  · intro a ha
    exact ((AffineReference.dilation_nonsingular A a).ae_eq_comp hFG).symm.trans
      ((hi a ha).trans hFG)

private theorem invariant_all_of_firstPrimes {𝕜 : Type} [RCLike 𝕜] {F : PositiveRecord k → 𝕜}
    (h : ∀ r, Measurable[primeDilationInvariant A (firstPrimes r)] F) :
    Measurable[dilationInvariant A] F := by
  refine (AffineReference.measurable_dilationInvariantUnder A univ F).mpr ⟨?_, ?_⟩
  · exact (h 0).mono (invariant_le_completed A _) le_rfl
  · intro a _
    refine invariant_smooth A F (firstPrimes ((a : ℕ) + 1)) ?_ ⟨a, ?_⟩
    · intro p _
      obtain ⟨r, hr⟩ := exists_mem_firstPrimes p
      exact ((AffineReference.measurable_dilationInvariantUnder A _ F).mp (h r)).2
        ⟨p.val, p.property.pos⟩ ⟨p, hr, rfl⟩
    · intro p hp
      obtain ⟨n, hn⟩ := Nat.subset_range_nth p.property
      refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, Subtype.ext hn⟩
      have hle : p.val ≤ (a : ℕ) := Nat.le_of_dvd a.property hp
      have hindex := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
      exact Nat.lt_succ_of_le (hindex.trans (hn ▸ hle))

private def invariantSubspace (𝕜 : Type) [RCLike 𝕜] (m : MeasurableSpace (PositiveRecord k))
    (hm : m ≤ completedSpace A) : ClosedSubmodule 𝕜 (Lp 𝕜 2 (completedReference A)) :=
  ⟨@lpMeas _ 𝕜 𝕜 _ _ _ m (completedSpace A) 2 (completedReference A),
    isClosed_aestronglyMeasurable hm⟩

-- Invariance under every prime gives invariance under every positive dilation.
private theorem invariantSubspace_inf (𝕜 : Type) [RCLike 𝕜] :
    (⨅ r, invariantSubspace A 𝕜 (primeDilationInvariant A (firstPrimes r))
      (invariant_le_completed A _)) =
    invariantSubspace A 𝕜 (dilationInvariant A) (invariant_le_completed A _) := by
  apply SetLike.ext
  intro f
  rw [ClosedSubmodule.mem_iInf]
  change (∀ r, AEStronglyMeasurable[primeDilationInvariant A (firstPrimes r)]
    (f : PositiveRecord k → 𝕜) (completedReference A)) ↔
    AEStronglyMeasurable[dilationInvariant A] (f : PositiveRecord k → 𝕜) (completedReference A)
  constructor
  · intro h
    have hmeas : ∀ r, Measurable[primeDilationInvariant A (firstPrimes r)] (f : PositiveRecord k → 𝕜) := by
      intro r
      obtain ⟨g, hg, he⟩ := h r
      exact invariant_measurable_congr A hg.measurable he.symm
    exact (invariant_all_of_firstPrimes A hmeas).stronglyMeasurable.aestronglyMeasurable
  · intro h r
    exact h.mono (fullField_le_primeField A _)

private theorem completion_finite [IsFiniteMeasure (reference A)] :
    IsFiniteMeasure (completedReference A) := ⟨measure_lt_top (reference A) univ⟩

private theorem measurable_completed_of_ae {𝕜 : Type} [RCLike 𝕜]
    {F : PositiveRecord k → 𝕜} (hF : AEMeasurable F (reference A)) :
    Measurable[completedSpace A] F := hF.nullMeasurable.measurable'

theorem orbitConvergence : orbitConvergenceStatement := by
  intro k v A 𝕜 h𝕜 F hF ⟨C, hC⟩
  letI : IsProbabilityMeasure (reference A) := AffineReference.reference_probability A
  letI : IsFiniteMeasure (completedReference A) := completion_finite A
  let μ : Measure[completedSpace A] (PositiveRecord k) := completedReference A
  let m := primeDilationInvariant A ∘ firstPrimes
  let h (r : ℕ) : m r ≤ completedSpace A := invariant_le_completed A _
  let hAll : dilationInvariant A ≤ completedSpace A := invariant_le_completed A _
  let V (r : ℕ) := invariantSubspace A 𝕜 (m r) (h r)
  have hV : Antitone V := by
    intro r s hrs f hf
    exact (mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono
      (primeField_anti A (firstPrimes_mono hrs))
  have hLp : MemLp F 2 μ :=
    (memLp_const C).mono' (measurable_completed_of_ae A hF).aestronglyMeasurable hC
  have hlim := ApNested.decreasingProjectionLimit V hV (hLp.toLp F)
  have hi : (⨅ n, V n) = invariantSubspace A 𝕜 (dilationInvariant A) hAll :=
    invariantSubspace_inf A 𝕜
  have he := congrArg (fun W : ClosedSubmodule 𝕜 (Lp 𝕜 2 μ) =>
    W.toSubmodule.starProjection (hLp.toLp F)) hi
  rw [he] at hlim
  have hdist := tendsto_iff_dist_tendsto_zero.mp hlim
  have hnorm := (ENNReal.continuous_ofReal.tendsto 0).comp hdist
  simp only [Function.comp_def, ENNReal.ofReal_zero] at hnorm
  refine hnorm.congr (fun r => ?_)
  let P := (V r).toSubmodule.starProjection (hLp.toLp F)
  let Q := (invariantSubspace A 𝕜 (dilationInvariant A) hAll).toSubmodule.starProjection (hLp.toLp F)
  change ENNReal.ofReal (dist P Q) = _
  have hP : (P : PositiveRecord k → 𝕜) =ᵐ[μ] condExp (m r) μ F :=
    hLp.condExpL2_ae_eq_condExp (𝕜 := 𝕜) (h r)
  have hQ : (Q : PositiveRecord k → 𝕜) =ᵐ[μ] project A F :=
    hLp.condExpL2_ae_eq_condExp (𝕜 := 𝕜) hAll
  rw [dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub P Q).trans (hP.sub hQ))

variable (J : Finset Nat.Primes)

private abbrev baseMeasure :=
  (CodingRawSpec.raw A.prefixModel.toPrefixData).restrict (unitLocus A J)

private abbrev dilatedMeasure (a : smoothScales J) :=
  (baseMeasure A J).withDensity (weight A a.val)

private theorem weight_measurable (a : ℕ+) : Measurable (weight A a) := by
  unfold weight
  exact (Real.measurable_exp.comp (measurable_const.mul A.prefixModel.measurable_u)).ennreal_ofReal

private theorem weight_ne_top (a : ℕ+) (x : PositiveRecord k) : weight A a x ≠ ∞ :=
  ENNReal.ofReal_ne_top

-- The density at a dilated point is the only weight in the raw stratum law.
private theorem reference_sum :
    reference A = Measure.sum (fun a : smoothScales J =>
      Measure.map (A.prefixModel.D a.val) (dilatedMeasure A J a)) := by
  ext s hs
  let G := s.indicator (fun _ : PositiveRecord k => (1 : ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs]
  change (∫⁻ y, G y ∂reference A) = _
  rw [AffineStrata.integral A J _ hG.aemeasurable,
    Measure.sum_apply _ hs, lintegral_tsum]
  · congr 1
    funext a
    rw [Measure.map_apply (A.prefixModel.measurable_D a.val) hs,
      withDensity_apply _ (A.prefixModel.measurable_D a.val hs),
      ← lintegral_indicator (A.prefixModel.measurable_D a.val hs)]
    congr 1
    funext x
    by_cases hx : A.prefixModel.D a.val x ∈ s <;> simp [G, hx]
  · exact fun a => ((weight_measurable A a.val).mul
      (hG.comp (A.prefixModel.measurable_D a.val))).aemeasurable

-- Pulling observables back to their orbit bases respects changes on null sets.
private theorem base_nonsingular :
    QuasiMeasurePreserving (orbitBase A J) (reference A) (baseMeasure A J) := by
  obtain ⟨hm, hleft, _⟩ := AffineStrata.orbitBaseProperties A J
  refine ⟨hm, ?_⟩
  rw [reference_sum A J, Measure.map_sum hm.aemeasurable]
  apply Measure.absolutelyContinuous_sum_left
  intro a
  rw [Measure.map_map hm (A.prefixModel.measurable_D a.val)]
  have he : orbitBase A J ∘ A.prefixModel.D a.val =ᵐ[dilatedMeasure A J a] id :=
    (withDensity_absolutelyContinuous _ _).ae_le (hleft a)
  rw [Measure.map_congr he, Measure.map_id]
  exact withDensity_absolutelyContinuous _ _

private theorem base_ac_reference : baseMeasure A J ≪ reference A :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (AffineReference.reference_equivalence A).1.2

private theorem completed_trim :
    (completedReference A).trim (fun _ hs => hs.nullMeasurableSet) = reference A := by
  ext s hs
  exact trim_measurableSet_eq (μ := completedReference A) _ hs

private def orbitMean {𝕜 : Type} [RCLike 𝕜] (F : PositiveRecord k → 𝕜)
    (x : PositiveRecord k) : 𝕜 :=
  ((∑' a : smoothScales J, weight A a.val x).toReal)⁻¹ •
    (∑' a : smoothScales J, (weight A a.val x).toReal • F (A.prefixModel.D a.val x))

private theorem orbitMean_measurable {𝕜 : Type} [RCLike 𝕜] {F : PositiveRecord k → 𝕜}
    (hF : Measurable F) : Measurable (orbitMean A J F) := by
  unfold orbitMean
  exact (Measurable.tsum (fun a : smoothScales J => weight_measurable A a.val)).ennreal_toReal.inv.smul
    (Measurable.tsum fun a : smoothScales J =>
      (weight_measurable A a.val).ennreal_toReal.smul (hF.comp (A.prefixModel.measurable_D a.val)))

private theorem orbitAverage_measurable {𝕜 : Type} [RCLike 𝕜] {F : PositiveRecord k → 𝕜}
    (hF : Measurable F) : Measurable (orbitAverage A J F) :=
  (orbitMean_measurable A J hF).comp (AffineStrata.orbitBaseProperties A J).1

private theorem orbitMean_bound {𝕜 : Type} [RCLike 𝕜]
    {F : PositiveRecord k → 𝕜} {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (x : PositiveRecord k) :
    ‖orbitMean A J F x‖ ≤ C := by
  let w := fun a : smoothScales J => weight A a.val x
  let W := ∑' a, w a
  have hW := AffineStrata.weightSum A J x
  have hpos : 0 < W.toReal := ENNReal.toReal_pos hW.1.ne' hW.2.ne
  have hw : Summable fun a => (w a).toReal := ENNReal.summable_toReal hW.2.ne
  have ht : ∑' a, (w a).toReal = W.toReal :=
    (ENNReal.tsum_toReal_eq (f := w) (fun a => weight_ne_top A a.val x)).symm
  let g := fun a : smoothScales J => (w a).toReal • F (A.prefixModel.D a.val x)
  have hbound (a) : ‖g a‖ ≤ (w a).toReal * C := by
    rw [show ‖g a‖ = ‖(w a).toReal‖ * ‖F (A.prefixModel.D a.val x)‖ from norm_smul _ _,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hF _) ENNReal.toReal_nonneg
  have hg := (hw.mul_right C).of_nonneg_of_le (fun a => norm_nonneg (g a)) hbound
  have hn : ‖∑' a, g a‖ ≤ W.toReal * C := by
    apply (norm_tsum_le_tsum_norm hg).trans
    rw [← ht, ← tsum_mul_right]
    exact hg.tsum_mono (hw.mul_right C) hbound
  change ‖W.toReal⁻¹ • (∑' a, g a)‖ ≤ C
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hpos.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])

private theorem orbitAverage_congr {𝕜 : Type} [RCLike 𝕜] {F G : PositiveRecord k → 𝕜}
    (he : F =ᵐ[reference A] G) :
    orbitAverage A J F =ᵐ[reference A] orbitAverage A J G := by
  have h (a : smoothScales J) : ∀ᵐ x ∂baseMeasure A J,
      F (A.prefixModel.D a.val x) = G (A.prefixModel.D a.val x) :=
    (base_ac_reference A J).ae_le ((AffineReference.dilation_nonsingular A a.val).ae_eq_comp he)
  have hall := (base_nonsingular A J).ae (ae_all_iff.mpr h)
  filter_upwards [hall] with y hy
  unfold orbitAverage
  simp only [hy]


private theorem integral_completed {𝕜 : Type} [RCLike 𝕜]
    {G : PositiveRecord k → 𝕜} (hG : Measurable G) :
    (∫ x, G x ∂completedReference A) = ∫ x, G x ∂reference A := by
  have h := integral_trim (μ := completedReference A)
    (fun _ hs => hs.nullMeasurableSet (μ := reference A)) hG.stronglyMeasurable
  exact h.trans (congrArg (fun μ => ∫ x, G x ∂μ) (completed_trim A))

private theorem bounded_integral_orbits {𝕜 : Type} [RCLike 𝕜]
    {G : PositiveRecord k → 𝕜} (hG : Measurable G) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    (∫ y, G y ∂reference A) = ∫ x, (∑' a : smoothScales J,
      (weight A a.val x).toReal • G (A.prefixModel.D a.val x)) ∂baseMeasure A J := by
  letI : IsProbabilityMeasure (reference A) := AffineReference.reference_probability A
  let g (a : smoothScales J) (x : PositiveRecord k) :=
    (weight A a.val x).toReal • G (A.prefixModel.D a.val x)
  have hg (a : smoothScales J) : Measurable (g a) :=
    (weight_measurable A a.val).ennreal_toReal.smul
      (hG.comp (A.prefixModel.measurable_D a.val))
  have hmass : (∫⁻ x, (∑' a : smoothScales J, weight A a.val x) ∂baseMeasure A J) =
      reference A univ := by
    simpa only [mul_one, lintegral_const, one_mul] using
      (AffineStrata.integral A J (fun _ => 1) aemeasurable_const).symm
  have hfin : (∑' a, ∫⁻ x, ‖g a x‖ₑ ∂baseMeasure A J) ≠ ∞ := by
    rw [← lintegral_tsum (fun a => (hg a).enorm.aemeasurable)]
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal C * reference A univ)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · rw [← hmass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      change (∑' a, ‖g a x‖ₑ) ≤ ENNReal.ofReal C * ∑' a : smoothScales J, weight A a.val x
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro a
      change ‖(weight A a.val x).toReal • G (A.prefixModel.D a.val x)‖ₑ ≤
        ENNReal.ofReal C * weight A a.val x
      rw [enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (weight_ne_top A a.val x), mul_comm]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC _)
  change _ = ∫ x, ∑' a, g a x ∂baseMeasure A J
  rw [integral_tsum (fun a => (hg a).aestronglyMeasurable) hfin]
  have hGi : Integrable G (reference A) :=
    (integrable_const C).mono' hG.aestronglyMeasurable (Eventually.of_forall hC)
  have hsum := reference_sum A J
  rw [hsum] at hGi ⊢
  rw [integral_sum_measure hGi]
  congr 1
  funext a
  rw [integral_map (A.prefixModel.measurable_D a.val).aemeasurable hG.aestronglyMeasurable]
  exact integral_withDensity_eq_integral_toReal_smul (weight_measurable A a.val)
    (Eventually.of_forall fun x => (weight_ne_top A a.val x).lt_top) _

private theorem bdd_indicator {X 𝕜 : Type} [RCLike 𝕜] (s : Set X)
    {C : ℝ} (hC : 0 ≤ C) {F : X → 𝕜} (hF : ∀ y, ‖F y‖ ≤ C) :
    ∀ y, ‖s.indicator F y‖ ≤ C := by
  intro y
  by_cases hy : y ∈ s <;> simp [hy, hC, hF]

private theorem invariant_event_congr {s t : Set (PositiveRecord k)}
    (hs : MeasurableSet[primeDilationInvariant A J] s) (he : s =ᵐ[reference A] t) :
    MeasurableSet[primeDilationInvariant A J] t := by
  change NullMeasurableSet t (reference A) ∧
    ∀ a ∈ {a : ℕ+ | ∃ p ∈ J, (a : ℕ) = (p : ℕ)},
      (A.prefixModel.D a ⁻¹' t) =ᵐ[reference A] t
  refine ⟨hs.1.congr he, ?_⟩
  intro a ha
  have hd := (AffineReference.dilation_nonsingular A a).preimage_ae_eq he
  exact hd.symm.trans ((hs.2 a ha).trans he)

private theorem orbit_setIntegral {𝕜 : Type} [RCLike 𝕜]
    {F : PositiveRecord k → 𝕜} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y, ‖F y‖ ≤ C) {s : Set (PositiveRecord k)}
    (hs : MeasurableSet[primeDilationInvariant A J] s) :
    (∫ y in s, orbitAverage A J F y ∂completedReference A) =
      ∫ y in s, F y ∂completedReference A := by
  have hs' : NullMeasurableSet s (reference A) := hs.1
  obtain ⟨t, _, ht, hts⟩ := hs'.exists_measurable_superset_ae_eq
  have hst : s =ᵐ[reference A] t := hts.symm
  have ht' : MeasurableSet[primeDilationInvariant A J] t :=
    invariant_event_congr A J hs hst
  have htinv (a : smoothScales J) :
      ∀ᵐ x ∂baseMeasure A J, A.prefixModel.D a.val x ∈ t ↔ x ∈ t := by
    let T := t.indicator (fun _ : PositiveRecord k => (1 : ℝ))
    have hT : Measurable[primeDilationInvariant A J] T := measurable_const.indicator ht'
    have hprime (p : Nat.Primes) (hp : p ∈ J) :=
      ((AffineReference.measurable_dilationInvariantUnder A _ T).mp hT).2
        ⟨p.val, p.property.pos⟩ ⟨p, hp, rfl⟩
    refine (base_ac_reference A J).ae_le ((invariant_smooth A T J hprime a).mono ?_)
    intro x hx
    change T (A.prefixModel.D a.val x) = T x at hx
    by_cases hd : A.prefixModel.D a.val x ∈ t <;> by_cases hx' : x ∈ t
    · exact iff_of_true hd hx'
    · simp only [T, Set.indicator_of_mem hd, Set.indicator_of_notMem hx', one_ne_zero] at hx
    · simp only [T, Set.indicator_of_notMem hd, Set.indicator_of_mem hx', zero_ne_one] at hx
    · exact iff_of_false hd hx'
  have hall := ae_all_iff.mpr (fun a : smoothScales J =>
    (htinv a).and ((AffineStrata.orbitBaseProperties A J).2.1 a))
  have hA := orbitAverage_measurable A J hF
  have hboundA : ∀ y, ‖orbitAverage A J F y‖ ≤ C :=
    fun y => orbitMean_bound A J hbound (orbitBase A J y)
  have e : s =ᵐ[completedReference A] t := hst
  rw [Measure.restrict_congr_set e]
  have htC : MeasurableSet[completedSpace A] t := ht.nullMeasurableSet
  rw [← integral_indicator htC, ← integral_indicator htC,
    integral_completed A (hA.indicator ht), integral_completed A (hF.indicator ht),
    bounded_integral_orbits A J (hA.indicator ht) (bdd_indicator t hC hboundA),
    bounded_integral_orbits A J (hF.indicator ht) (bdd_indicator t hC hbound)]
  apply integral_congr_ae
  filter_upwards [hall] with x hx
  by_cases hxt : x ∈ t
  · have ha (a : smoothScales J) : A.prefixModel.D a.val x ∈ t := (hx a).1.mpr hxt
    simp only [Set.indicator_of_mem (ha _)]
    have hb (a : smoothScales J) :
        orbitAverage A J F (A.prefixModel.D a.val x) = orbitMean A J F x := by
      change orbitMean A J F (orbitBase A J (A.prefixModel.D a.val x)) = _
      rw [(hx a).2]
    simp only [hb]
    let w := fun a : smoothScales J => weight A a.val x
    have hW := AffineStrata.weightSum A J x
    have hw : Summable fun a => (w a).toReal := ENNReal.summable_toReal hW.2.ne
    rw [hw.tsum_smul_const, ← ENNReal.tsum_toReal_eq (f := w) (fun a => weight_ne_top A a.val x)]
    unfold orbitMean
    rw [smul_smul, mul_inv_cancel₀ (ENNReal.toReal_pos hW.1.ne' hW.2.ne).ne', one_smul]
  · have ha (a : smoothScales J) : A.prefixModel.D a.val x ∉ t := fun ha => hxt ((hx a).1.mp ha)
    simp only [Set.indicator_of_notMem (ha _), smul_zero]

private theorem orbit_formula_borel {𝕜 : Type} [RCLike 𝕜]
    {F : PositiveRecord k → 𝕜} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y, ‖F y‖ ≤ C) :
    condExp (primeDilationInvariant A J) (completedReference A) F =ᵐ[completedReference A]
      orbitAverage A J F := by
  letI : IsProbabilityMeasure (reference A) := AffineReference.reference_probability A
  letI : IsFiniteMeasure (completedReference A) := completion_finite A
  have hInv : Measurable[primeDilationInvariant A J] (orbitAverage A J F) := by
    refine (AffineReference.measurable_dilationInvariantUnder A _ _).mpr ⟨?_, ?_⟩
    · intro s hs
      exact ((orbitAverage_measurable A J hF) hs).nullMeasurableSet
    · rintro a ⟨p, hp, ha⟩
      have hap : a = (⟨p.val, p.property.pos⟩ : ℕ+) := Subtype.ext ha
      subst a
      filter_upwards [(AffineStrata.orbitBaseProperties A J).2.2] with y hy
      change orbitMean A J F (orbitBase A J (A.prefixModel.D ⟨p.val, p.property.pos⟩ y)) =
        orbitMean A J F (orbitBase A J y)
      rw [hy.2.2 p hp]
  have hFi : Integrable F (completedReference A) := (integrable_const C).mono'
    (measurable_completed_of_ae A hF.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall hbound)
  have hAi : Integrable (orbitAverage A J F) (completedReference A) :=
    (integrable_const C).mono'
      (hInv.mono (invariant_le_completed A _) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun y => orbitMean_bound A J hbound (orbitBase A J y))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (invariant_le_completed A _) hFi
    (fun _ _ _ => hAi.integrableOn)
    (fun _ hs _ => orbit_setIntegral A J hF hC hbound hs)
    hInv.stronglyMeasurable.aestronglyMeasurable).symm

theorem orbitFormula : orbitFormulaStatement := by
  intro k v A J 𝕜 _ F hF ⟨C, hC⟩
  let G := {y | ‖hF.mk F y‖ ≤ max C 0}.indicator (hF.mk F)
  have hG : Measurable G := hF.measurable_mk.indicator
    (measurableSet_le hF.measurable_mk.norm measurable_const)
  have hbound (y) : ‖G y‖ ≤ max C 0 := by
    by_cases hy : y ∈ {y | ‖hF.mk F y‖ ≤ max C 0}
    · rw [show G y = hF.mk F y from Set.indicator_of_mem hy _]
      exact hy
    · rw [show G y = 0 from Set.indicator_of_notMem hy _, norm_zero]
      exact le_max_right _ _
  have he : F =ᵐ[reference A] G := by
    filter_upwards [hC, hF.ae_eq_mk] with y hy hye
    have hn : ‖hF.mk F y‖ ≤ max C 0 := hye ▸ hy.trans (le_max_left C 0)
    exact hye.trans (Set.indicator_of_mem (s := {y | ‖hF.mk F y‖ ≤ max C 0}) hn _).symm
  have he' : F =ᵐ[completedReference A] G := he
  exact (condExp_congr_ae he').trans
    ((orbit_formula_borel A J hG (le_max_right _ _) hbound).trans (orbitAverage_congr A J he).symm)

end

end OrdinaryV89.AffineOrbit
