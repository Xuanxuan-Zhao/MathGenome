import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteTestSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
import Mathlib.RingTheory.RootsOfUnity.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits
noncomputable section

open FiniteTestSufficiencySpec CosetTestSpec AbstractMaskSpec ComplexAsMaskSpec
  LocalRatioSpec RadialSpec ResidueSpec TopCoordinatesSpec
open ShiftSpec (Path)
open ShiftLimits.ProcessSpec (circleHaar)
open OrdinaryV89.ProfiniteInt (crt crt_apply primeIndex residue_primePower residue_compatible
  continuous_residue)
open private phasePolynomial_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
open private radialAmplitude_pos from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private theorem residue_eq_of_local_eq (q : ℕ) [NeZero q] {x y : ProfiniteInt}
    (h : ∀ p : Nat.Primes, p.val ∣ q → x p = y p) :
    residue q x = residue q y := by
  apply (crt q).injective
  funext p
  rw [crt_apply, crt_apply, residue_primePower, residue_primePower]
  rw [h (primeIndex p) (Nat.dvd_of_mem_primeFactors p.property)]

private theorem supportedDisplacement {L : ℕ+} (c : ZMod (L : ℕ))
    (hc : IsAllowedDisplacement L c) :
    ∃ d : ProfiniteInt, residue (L : ℕ) d = c ∧
      (∀ p : Nat.Primes, ¬ p.val ∣ (L : ℕ) → d p = 0) ∧
      ∀ p : Nat.Primes, residue p.val d = 0 := by
  classical
  let d : ProfiniteInt := fun p =>
    if p.val ∣ (L : ℕ) then (c.val : ProfiniteInt) p else 0
  have hres : residue (L : ℕ) d = c := by
    calc
      residue (L : ℕ) d = residue (L : ℕ) (c.val : ProfiniteInt) :=
        residue_eq_of_local_eq _ (fun p hp => ite_eq_left hp)
      _ = c := (map_natCast _ _).trans (ZMod.natCast_zmod_val c)
  refine ⟨d, hres, fun p hp => ite_eq_right hp, fun p => ?_⟩
  by_cases hp : p.val ∣ (L : ℕ)
  · rw [← residue_compatible p.val (L : ℕ) hp d, hres, ZMod.castHom_apply]
    exact hc p hp
  · rw [← map_zero (residue p.val)]
    apply residue_eq_of_local_eq
    intro s hs
    have hsp : s = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq s.prop p.prop).mp hs)
    subst s
    exact ite_eq_right hp

private theorem addDisplacementPreserving (d : ProfiniteInt) :
    MeasurePreserving (fun z : ProfiniteInt => z + d) residueHaar residueHaar := by
  simpa only [add_comm d] using ResidueHaar.translationInvariant d

private theorem radialTranslation {B : Set Nat.Primes} (a : RadialLogWeights B)
    (d : ProfiniteInt) (hb : ∀ p : B, residue p.val.val d = 0)
    (hg : ∀ p : Nat.Primes, p ∉ B → d p = 0) :
    ∀ᵐ z ∂residueHaar, RadialSpec.radialRadius B a (z + d) = RadialSpec.radialRadius B a z := by
  classical
  have hv (p : Nat.Primes) (hp : p ∉ B) (z : ProfiniteInt) :
      ResidueSpec.valuation p (z + d) = ResidueSpec.valuation p z := by
    change ((z p) + d p).valuation = (z p).valuation
    rw [hg p hp, add_zero]
  have hsum (N : ℕ) (z : ProfiniteInt) :
      ResidueSpec.centredPrimeSum (RadialSpec.smallRadialWeight B a) N (z + d) =
        ResidueSpec.centredPrimeSum (RadialSpec.smallRadialWeight B a) N z := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ B
    · simp [RadialSpec.smallRadialWeight, hp]
    · rw [hv p hp]
  have hlarge (z : ProfiniteInt) : RadialSpec.largeRadialSeries B a (z + d) = RadialSpec.largeRadialSeries B a z := by
    apply tsum_congr
    intro p
    by_cases hp : p ∈ B
    · simp [RadialSpec.largeRadialWeight, hp]
    · rw [hv p hp]
  have hmask (z : ProfiniteInt) : RadialSpec.radialMask B (z + d) = RadialSpec.radialMask B z := by
    have hl : z + d ∈ RadialSpec.radialLiveSet B ↔ z ∈ RadialSpec.radialLiveSet B := by
      simp only [RadialSpec.radialLiveSet, Set.mem_ofPred_eq, map_add, hb, add_zero]
    unfold RadialSpec.radialMask
    by_cases hz : z ∈ RadialSpec.radialLiveSet B
    · simp [hz, hl.mpr hz]
    · simp [hz, mt hl.mp hz]
  have hsmall : ∀ᵐ z ∂residueHaar,
      ResidueSpec.centredSeries (RadialSpec.smallRadialWeight B a) (z + d) =
        ResidueSpec.centredSeries (RadialSpec.smallRadialWeight B a) z := by
    let w := RadialSpec.smallRadialWeight B a
    by_cases he : ∃ f : ProfiniteInt → ℝ, Measurable f ∧
        TendstoInMeasure residueHaar (ResidueSpec.centredPrimeSum w) atTop f
    · have ht := centredSeriesLimit w he
      have hm := addDisplacementPreserving d
      have ht' : TendstoInMeasure residueHaar (ResidueSpec.centredPrimeSum w) atTop
          (fun z => ResidueSpec.centredSeries w (z + d)) := by
        intro ε hε
        have hsets (N : ℕ) :
            {z | ε ≤ edist (ResidueSpec.centredPrimeSum w N z) (ResidueSpec.centredSeries w (z + d))} =
              (fun z => z + d) ⁻¹'
                {z | ε ≤ edist (ResidueSpec.centredPrimeSum w N z) (ResidueSpec.centredSeries w z)} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          rw [show ResidueSpec.centredPrimeSum w N (z + d) =
            ResidueSpec.centredPrimeSum w N z from hsum N z]
        simpa only [hsets, hm.measure_preimage
          (measurableSet_le measurable_const
            ((measurableCentredPrimeSum w _).edist (measurableCentredSeries w))).nullMeasurableSet]
          using ht ε hε
      exact tendstoInMeasure_ae_unique ht' ht
    · exact ae_of_all _ (fun z => by simp [ResidueSpec.centredSeries, w, he])
  filter_upwards [hsmall] with z hz
  simp only [RadialSpec.radialRadius, RadialSpec.unmaskedRadius, hmask, hz, hlarge]

private theorem binomialPhase_mul_path {k : ℕ} (A D : Fin (k + 1) → Circle) :
    TopCoordinatesSpec.binomialPhase (A * D) = TopCoordinatesSpec.binomialPhase A * TopCoordinatesSpec.binomialPhase D := by
  funext h
  simp only [TopCoordinatesSpec.binomialPhase, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private theorem lowerRotationPreserving {k : ℕ} (q : Fin k → Circle) :
    MeasurePreserving (fun u : Fin k → Circle => u * q)
      (Measure.pi fun _ => (circleHaar : Measure Circle))
      (Measure.pi fun _ => (circleHaar : Measure Circle)) := by
  refine ⟨measurable_mul_const q, ?_⟩
  change (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle)).map
    (fun u j => u j * q j) = _
  rw [Measure.pi_map_pi (fun j => (measurable_mul_const (q j)).aemeasurable)]
  congr 1
  funext j
  have : (circleHaar : Measure Circle).IsMulRightInvariant := by
    change (Measure.haarMeasure _ : Measure Circle).IsMulRightInvariant
    infer_instance
  exact (measurePreserving_mul_right _ (q j)).map_eq

set_option maxHeartbeats 600000 in
theorem frozenComparison : frozenComparisonStatement := by
  classical
  intro B a ℓ r ρ k χ₁ χ₂ w₁ w₂ M₁ M₂ ha hw₁ hw₂ hn hp hM₁ hM₂ t₁ t₂ ht
  rcases ht with ⟨⟨c,Q⟩, ⟨hc,hQ,hcong⟩, htop⟩
  let L := CosetTestSpec.comparisonModulus B k χ₁ χ₂
  obtain ⟨d, hd, hsupp, hbad⟩ := supportedDisplacement c hc
  have hgood (p : Nat.Primes) (hp' : p ∉ B) : d p = 0 := by
    apply hsupp p
    intro h
    exact hp' ((memLiveModulusPrimes B k _ p).mp ((primeDvdLiveModulus B k _ p).mp h)).1
  have had : AdmissibleDisplacement B χ₁ w₁ d :=
    ⟨fun p => hbad p.val, fun p h => hgood p h.1⟩
  have hra := radialTranslation a d (fun p => hbad p.val) hgood
  have hrad : ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
      RadialSpec.radialRadius B a (ResidueSpec.translate h (z + d)) = RadialSpec.radialRadius B a (ResidueSpec.translate h z) := by
    rw [ae_all_iff]
    intro h
    have hm : MeasurePreserving (ResidueSpec.translate h) residueHaar residueHaar := by
      exact addDisplacementPreserving (ResidueSpec.diagonal h)
    filter_upwards [hm.quasiMeasurePreserving.ae hra] with z hz
    simpa only [ResidueSpec.translate, add_right_comm z d (ResidueSpec.diagonal h)] using hz
  have hrat := localRatioNormalized B k χ₁ χ₂ w₁ w₂ ha.1 hw₁ hw₂ hp hn d had
  let rep (z : ProfiniteInt) : ℤ := (residue (L : ℕ) z).val
  let C (n : ℤ) (j : Fin (k + 1)) :=
    TopCoordinatesSpec.iteratedPhaseDifference j.val (fun h => Q (h + n)) 0
  have hC (n : ℤ) : (fun h => Q (h + n)) = TopCoordinatesSpec.binomialPhase (C n) := by
    obtain ⟨A, hA, -⟩ := (phasePolynomialExpansion k _).mp (phasePolynomial_translate hQ n).1
    have he : C n = A := by
      funext j
      simpa only [C, hA] using (binomialPhaseCoordinates k A).2 j
    rw [he]
    exact hA
  have hCt (n : ℤ) : C n (Fin.last k) = t₂ / t₁ :=
    (phasePolynomial_translate hQ n).2.trans htop
  let lower (z : ProfiniteInt) (u : Fin k → Circle) : Fin k → Circle :=
    u * fun j => C (rep z) j.castSucc
  have hlower : Measurable (Function.uncurry lower) := by
    apply Measurable.of_eval
    intro j
    apply (measurable_pi_apply j |>.comp measurable_snd).mul
    exact (measurable_of_countable (fun n : ℤ => C n j.castSucc)).comp
      ((measurable_of_countable (fun x : ZMod (L : ℕ) => (x.val : ℤ))).comp
        ((continuous_residue (L : ℕ)).measurable.comp measurable_fst))
  let μ := residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))
  let F (p : ProfiniteInt × (Fin k → Circle)) := (p.1 + d, lower p.1 p.2)
  have hF : MeasurePreserving F μ μ :=
    (addDisplacementPreserving d).skew_product hlower
      (ae_of_all _ fun z => (lowerRotationPreserving (fun j => C (rep z) j.castSucc)).map_eq)
  let G (t : Circle) (p : ProfiniteInt × (Fin k → Circle)) : MaskBackground :=
    (p.1, AbstractMaskSpec.maskedPolynomial t p.2)
  have hG (t : Circle) : Measurable (G t) :=
    measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
      (measurable_const.prodMk measurable_snd))
  have hpol (z : ProfiniteInt) (u : Fin k → Circle) :
      AbstractMaskSpec.maskedPolynomial t₂ (lower z u) = AbstractMaskSpec.maskedPolynomial t₁ u * (fun h => Q (h + rep z)) := by
    rw [hC (rep z)]
    unfold AbstractMaskSpec.maskedPolynomial
    rw [← binomialPhase_mul_path]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.mul_apply, Fin.snoc_last, hCt]
      rw [mul_comm t₁, div_mul_cancel]
    · simp only [Pi.mul_apply, Fin.snoc_castSucc, lower]
  have hpath : ∀ᵐ p ∂μ,
      AbstractMaskSpec.maskPathKernel M₁ r ρ (G t₁ p) = AbstractMaskSpec.maskPathKernel M₂ r ρ (G t₂ (F p)) := by
    change ∀ᵐ p ∂residueHaar.prod _, _
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrad,
      Measure.quasiMeasurePreserving_fst.ae hrat] with p hz hr
    rw [maskPathKernelProduct, maskPathKernelProduct]
    congr 1
    funext h
    let y := ResidueSpec.translate h p.1
    let y' := ResidueSpec.translate h (p.1 + d)
    have he : M₁.radius y = M₂.radius y' := by
      apply NNReal.eq
      rw [hM₁.1, hM₂.1, radialAmplitude, radialAmplitude, hz h]
    by_cases hy : 0 < M₁.radius y
    · have hy' : 0 < M₂.radius y' := he ▸ hy
      have hLive : y ∈ RadialSpec.radialLiveSet B := (radialAmplitude_pos B a ℓ y).1
        (by rw [← hM₁.1]; exact_mod_cast hy)
      have hres : ((h + rep p.1 : ℤ) : ZMod (L : ℕ)) = residue (L : ℕ) y := by
        change ((h + rep p.1 : ℤ) : ZMod (L : ℕ)) =
          residue (L : ℕ) (p.1 + (h : ProfiniteInt))
        simp only [map_add, map_intCast, Int.cast_add, rep, Int.cast_natCast,
          ZMod.natCast_zmod_val, add_comm]
      have hu : IsUnit (residue (L : ℕ) y) := liveResidueOfLive B k _ _ hLive
      have hq : Q (h + rep p.1) = ResidueSpec.localFactor χ₁ w₁ y / ResidueSpec.localFactor χ₂ w₂ y' := by
        calc
          Q (h + rep p.1) = CosetTestSpec.comparisonRatio B k χ₁ χ₂ w₁ w₂ c
              ((h + rep p.1 : ℤ) : ZMod (L : ℕ)) :=
            hcong _ (hres.symm ▸ hu)
          _ = _ := by
            rw [hres, ← hd]
            simpa only [ResidueSpec.localFactorPath, one_mul, y, y', ResidueSpec.translate, add_right_comm p.1 d]
              using (hr h hLive).symm
      have hsig : AbstractMaskSpec.maskPhase M₁ y * AbstractMaskSpec.maskedPolynomial t₁ p.2 h =
          AbstractMaskSpec.maskPhase M₂ y' * AbstractMaskSpec.maskedPolynomial t₂ (lower p.1 p.2) h := by
        rw [AbstractMaskSpec.maskPhase, dite_eq_left hy, AbstractMaskSpec.maskPhase,
          dite_eq_left hy', hM₁.2, hM₂.2, hpol, Pi.mul_apply, hq]
        let D₁ := ResidueSpec.localFactor χ₁ w₁ y
        let D₂ := ResidueSpec.localFactor χ₂ w₂ y'
        let P := AbstractMaskSpec.maskedPolynomial t₁ p.2 h
        change D₁ * P = D₂ * (P * (D₁ / D₂))
        rw [← mul_assoc D₂ P, mul_comm D₂ P, mul_mul_div_cancel, mul_comm P]
      rw [maskSiteKernelApply, maskSiteKernelApply]
      change (NoiseSpec.liftLaw r (NoiseSpec.rotateLaw
        (AbstractMaskSpec.maskPhase M₁ y * AbstractMaskSpec.maskedPolynomial t₁ p.2 h) ρ.val) : Measure Circle).map
          (AbstractMaskSpec.scaleMasked M₁ h p.1) =
        (NoiseSpec.liftLaw r (NoiseSpec.rotateLaw
        (AbstractMaskSpec.maskPhase M₂ y' * AbstractMaskSpec.maskedPolynomial t₂ (lower p.1 p.2) h) ρ.val) : Measure Circle).map
          (AbstractMaskSpec.scaleMasked M₂ h (p.1 + d))
      rw [hsig]
      congr 1
      funext v
      simp only [AbstractMaskSpec.scaleMasked, y, y'] at he ⊢
      rw [he]
    · have hzero : M₁.radius y = 0 := le_antisymm (le_of_not_gt hy) zero_le
      rw [maskSiteErasure M₁ r ρ h (G t₁ p) hzero,
        maskSiteErasure M₂ r ρ h (G t₂ (F p)) (he.symm.trans hzero)]
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  change AbstractMaskSpec.frozenMaskKernel M₁ r ρ k t₁ s = AbstractMaskSpec.frozenMaskKernel M₂ r ρ k t₂ s
  simp only [AbstractMaskSpec.frozenMaskKernel, Kernel.comp_apply' _ _ _ hs]
  have hGmap (t : Circle) : AbstractMaskSpec.maskBackgroundKernel k t = μ.map (G t) :=
    maskBackgroundKernelApply k t
  rw [hGmap t₁, hGmap t₂,
    lintegral_map (Kernel.measurable_coe (AbstractMaskSpec.maskPathKernel M₁ r ρ) hs) (hG t₁),
    lintegral_map (Kernel.measurable_coe (AbstractMaskSpec.maskPathKernel M₂ r ρ) hs) (hG t₂)]
  calc
    _ = ∫⁻ p, AbstractMaskSpec.maskPathKernel M₂ r ρ (G t₂ (F p)) s ∂μ :=
      lintegral_congr_ae (hpath.mono fun p hh => congrArg (fun ν : Measure (Path ℂ) => ν s) hh)
    _ = _ :=
      hF.lintegral_comp
        ((Kernel.measurable_coe (AbstractMaskSpec.maskPathKernel M₂ r ρ) hs).comp (hG t₂))

private theorem circleSubgroup_eq_roots (H : Subgroup Circle) (hH : (H : Set Circle).Finite) :
    (H : Set Circle) = {x | x ^ (H : Set Circle).ncard = 1} := by
  let m := (H : Set Circle).ncard
  let S : Set Circle := {x | x ^ m = 1}
  let : Finite H := hH
  have hm : m ≠ 0 := Nat.card_pos.ne'
  let : NeZero m := ⟨hm⟩
  have hsub : (H : Set Circle) ⊆ S := by
    intro x hx
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))
  let f : S → rootsOfUnity m ℂ := fun x =>
    ⟨Circle.toUnits x.val, (mem_rootsOfUnity _ _).mpr (by rw [← map_pow, x.property, map_one])⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity m ℂ => (z.val : ℂ)) h
  have : Finite S := Finite.of_injective f hf
  have hcard : S.ncard ≤ m :=
    (Nat.card_le_card_of_injective f hf).trans (card_rootsOfUnity ℂ m)
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite S)

theorem comparisonMixture : comparisonMixtureStatement := by
  intro B a ℓ r ρ k χ₁ χ₂ w₁ w₂ M₁ M₂ ha hw₁ hw₂ hn hp hM₁ hM₂ τ₁ τ₂ ξ hξ m he
  have hc := (comparisonCoset B k χ₁ χ₂ w₁ w₂ hp ξ hξ).2
  obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B k χ₁ w₁
  have hroot : CosetTestSpec.comparisonPhases B k χ₁ χ₁ w₁ w₁ = {x : Circle | x ^ m = 1} := by
    rw [← hH, circleSubgroup_eq_roots H hf]
    simp only [m, CosetTestSpec.ambiguityOrder, hH]
  let v (t : Circle) : Circle := ξ ^ m * t ^ m
  let w (t : Circle) : Circle := t ^ m
  have hv : Measurable v := by unfold v; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  obtain ⟨κ, η, -, -, -, -, hπ⟩ :=
    StationaryCoupling.commonLawCoupling (τ₁ : Measure Circle) (τ₂ : Measure Circle)
      v w hv.aemeasurable hw.aemeasurable
      (congrArg (fun ν : ProbabilityMeasure Circle => (ν : Measure Circle)) he.symm)
  let π := StationaryCoupling.Specs.relativeProduct ((τ₁ : Measure Circle).map v) κ η
  obtain ⟨-, hfst, hsnd, hagree, -⟩ := hπ
  have hfrozen : ∀ᵐ p ∂π, AbstractMaskSpec.frozenMaskLaw M₁ r ρ k p.1 = AbstractMaskSpec.frozenMaskLaw M₂ r ρ k p.2 := by
    filter_upwards [hagree] with p hpow
    apply frozenComparison B a ℓ r ρ k χ₁ χ₂ w₁ w₂ M₁ M₂ ha hw₁ hw₂ hn hp hM₁ hM₂
    rw [hc, hroot]
    refine ⟨(p.2 / p.1) / ξ, ?_, ?_⟩
    · change ξ ^ m * p.1 ^ m = p.2 ^ m at hpow
      change ((p.2 / p.1) / ξ) ^ m = 1
      rw [div_pow, div_pow, ← hpow, mul_div_cancel_right, div_self']
    · change ξ * ((p.2 / p.1) / ξ) = p.2 / p.1
      rw [mul_comm ξ, div_mul_cancel]
  have hfmp : MeasurePreserving Prod.fst π (τ₁ : Measure Circle) := ⟨measurable_fst, hfst⟩
  have hsmp : MeasurePreserving Prod.snd π (τ₂ : Measure Circle) := ⟨measurable_snd, hsnd⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  rw [maskLawMixture _ _ _ _ _ hs, maskLawMixture _ _ _ _ _ hs]
  change (∫⁻ t, AbstractMaskSpec.frozenMaskKernel M₁ r ρ k t s ∂(τ₁ : Measure Circle)) =
    ∫⁻ t, AbstractMaskSpec.frozenMaskKernel M₂ r ρ k t s ∂(τ₂ : Measure Circle)
  rw [← hfmp.lintegral_comp (Kernel.measurable_coe (AbstractMaskSpec.frozenMaskKernel M₁ r ρ k) hs),
    ← hsmp.lintegral_comp (Kernel.measurable_coe (AbstractMaskSpec.frozenMaskKernel M₂ r ρ k) hs)]
  exact lintegral_congr_ae (hfrozen.mono fun p hp' =>
    congrArg (fun ν : ShiftSpec.ProcessLaw ℂ => (ν : Measure (Path ℂ)) s) hp')

end
end ComplexShiftLimits
