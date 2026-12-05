import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.MaximalMajorants
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted
open Specs.FourierAN06.Weighted

private theorem eLpNorm_iSup_of_ae_monotone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 0 < p) {u : ℕ → X → ℝ≥0∞}
    (hmeas : ∀ n, AEMeasurable (u n) μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n => u n x) :
    eLpNorm (fun x => ⨆ n, u n x) (ENNReal.ofReal p) μ =
      ⨆ n, eLpNorm (u n) (ENNReal.ofReal p) μ := by
  have hnorm (f : X → ℝ≥0∞) (hf : AEMeasurable f μ) :
      eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    · rfl
    · exact hf.aestronglyMeasurable
  rw [hnorm _ (AEMeasurable.iSup hmeas)]
  simp_rw [hnorm _ (hmeas _)]
  have hpow (x : X) : (⨆ n, u n x) ^ p = ⨆ n, (u n x) ^ p :=
    (ENNReal.orderIsoRpow p hp).map_iSup fun n => u n x
  simp_rw [hpow]
  rw [lintegral_iSup' (fun n => (hmeas n).pow_const p)
    (hmono.mono fun _ hx => (ENNReal.orderIsoRpow p hp).monotone.comp hx)]
  exact (ENNReal.orderIsoRpow (1 / p) (one_div_pos.mpr hp)).map_iSup _

theorem monotoneMajorant : MonotoneMajorant := by
  intro X _ μ p C S h hp hC hS hh
  rcases hS with ⟨hbounded, hmonotone, _, hlimits⟩
  let q := ENNReal.ofReal p
  let A : ℝ≥0∞ := 2 * (C : ℝ≥0∞)
  let u := majorantIterate C S h
  let H : X → ℝ≥0∞ := fun x => ⨆ n, u n x
  change MemLp H q μ ∧ h ≤ H ∧ eLpNorm H q μ ≤ 2 * eLpNorm h q μ ∧
    S H ≤ᵐ[μ] fun x => A * H x
  have hq : 1 ≤ q := by
    simpa [q] using ENNReal.ofReal_le_ofReal hp.le
  have hA₀ : A ≠ 0 := by dsimp [A]; positivity
  have hAtop : A ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
  have hAinv : A⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hA₀)
  have hfactor : A⁻¹ * (C : ℝ≥0∞) * 2 = 1 := by
    rw [mul_assoc, mul_comm (C : ℝ≥0∞) 2]
    exact ENNReal.inv_mul_cancel hA₀ hAtop
  have hstep (n : ℕ) (x : X) : u (n + 1) x = h x + A⁻¹ * S (u n) x := rfl
  have hu (n : ℕ) : MemLp (u n) q μ ∧ eLpNorm (u n) q μ ≤ 2 * eLpNorm h q μ := by
    induction n with
    | zero =>
        change MemLp h q μ ∧ eLpNorm h q μ ≤ 2 * eLpNorm h q μ
        refine ⟨hh, ?_⟩
        simpa only [one_mul] using
          mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) (eLpNorm h q μ)
    | succ n ih =>
        obtain ⟨hSn, hbound⟩ := hbounded (u n) ih.1
        have hscaled : MemLp (fun x => A⁻¹ * S (u n) x) q μ := by
          rw [memLp_iff, eLpNorm_const_mul_ennreal hSn.aestronglyMeasurable]
          exact ENNReal.mul_lt_top hAinv hSn.eLpNorm_lt_top
        have hnorm : eLpNorm (fun x => A⁻¹ * S (u n) x) q μ ≤ eLpNorm h q μ := by
          rw [eLpNorm_const_mul_ennreal hSn.aestronglyMeasurable]
          calc
            _ ≤ A⁻¹ * ((C : ℝ≥0∞) * eLpNorm (u n) q μ) := mul_le_mul_right hbound _
            _ ≤ A⁻¹ * ((C : ℝ≥0∞) * (2 * eLpNorm h q μ)) :=
              mul_le_mul_right (mul_le_mul_right ih.2 _) _
            _ = (A⁻¹ * (C : ℝ≥0∞) * 2) * eLpNorm h q μ := by ac_rfl
            _ = eLpNorm h q μ := by rw [hfactor, one_mul]
        have huadd : u (n + 1) = h + fun x => A⁻¹ * S (u n) x := funext (hstep n)
        rw [huadd]
        refine ⟨hh.add hscaled, (eLpNorm_add_le hq).trans ?_⟩
        rw [two_mul]
        exact add_le_add_right hnorm _
  have hinc (n : ℕ) : u n ≤ᵐ[μ] u (n + 1) := by
    induction n with
    | zero => exact ae_of_all _ fun x => (hstep 0 x).symm ▸ le_self_add
    | succ n ih =>
        filter_upwards [hmonotone (u n) (u (n + 1)) (hu n).1 (hu (n + 1)).1 ih] with x hx
        rw [hstep (n + 1), hstep n]
        exact add_le_add_right (mul_le_mul_right hx _) _
  have hnormH : eLpNorm H q μ ≤ 2 * eLpNorm h q μ := by
    rw [eLpNorm_iSup_of_ae_monotone (zero_lt_one.trans hp)
      (fun n => (hu n).1.aestronglyMeasurable.aemeasurable)
      ((eventually_countable_forall.mpr hinc).mono fun _ hx => monotone_nat_of_le_succ hx)]
    exact iSup_le fun n => (hu n).2
  have hH : MemLp H q μ :=
    hnormH.trans_lt (ENNReal.mul_lt_top (by simp) hh.eLpNorm_lt_top)
  refine ⟨hH, fun x => le_iSup (fun n => u n x) 0, hnormH, ?_⟩
  filter_upwards [hlimits u (fun n => (hu n).1) hinc hH] with x hx
  rw [show S H x = ⨆ n, S (u n) x from hx]
  refine iSup_le fun n => ?_
  have hle : A⁻¹ * S (u n) x ≤ H x :=
    (le_add_self.trans_eq (hstep n x).symm).trans (le_iSup (fun k => u k x) (n + 1))
  simpa only [ENNReal.mul_inv_cancel_left hA₀ hAtop] using mul_le_mul_right hle A

private theorem ae_ne_top_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 0 < p) {f : X → ℝ≥0∞} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, f x ≠ ∞ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  have hm := hf.aestronglyMeasurable.aemeasurable
  filter_upwards [ae_lt_top' (hm.pow_const p) h.ne] with x hx
  exact ((ENNReal.rpow_lt_top_iff_of_pos hp).mp hx).ne

private theorem memLp_toReal_and_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 0 < p) {f : X → ℝ≥0∞} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x => (f x).toReal) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun x => (f x).toReal) (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) μ := by
  have hm := hf.aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable
  have heq : ∀ᵐ x ∂μ, ‖(f x).toReal‖ₑ = ‖f x‖ₑ := by
    filter_upwards [ae_ne_top_of_memLp hp hf] with x hx
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx, enorm_eq_self]
  exact ⟨hf.congr_enorm hm (heq.mono fun _ hx => hx.symm), eLpNorm_congr_enorm_ae hm hf.aestronglyMeasurable heq⟩

variable {d : ℕ}

noncomputable def nonnegativeCubeMaximal (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (Q : Cube d) (_ : x ∈ cubeSet Q), (∫⁻ y in cubeSet Q, f y) / volume (cubeSet Q)

theorem nonnegativeCubeMaximal_mono_ae {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfg : f ≤ᵐ[volume] g) (x : EuclideanSpace ℝ (Fin d)) :
    nonnegativeCubeMaximal f x ≤ nonnegativeCubeMaximal g x := by
  refine iSup₂_le fun Q hx => ?_
  exact (ENNReal.div_le_div_right (lintegral_mono_ae (ae_restrict_of_ae hfg)) _).trans
    (le_iSup₂ (f := fun Q _ => (∫⁻ y in cubeSet Q, g y) / volume (cubeSet Q)) Q hx)

/-- The extended input gives exactly the companion maximal function when it is the modulus
of the companion's input almost everywhere. -/
theorem nonnegativeCubeMaximal_eq_cubeMaximal
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hfg : f =ᵐ[volume] fun x => ‖g x‖ₑ) :
    nonnegativeCubeMaximal f = cubeMaximal g := by
  funext x
  simp only [nonnegativeCubeMaximal, cubeMaximal, absAverage]
  congr with Q
  rw [lintegral_congr_ae (ae_restrict_of_ae hfg)]

private theorem enorm_complex_ofReal (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

private theorem memLp_complex_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℝ≥0∞} {f : X → ℝ} (hf : MemLp f q μ) :
    MemLp (fun x => (f x : ℂ)) q μ ∧
      eLpNorm (fun x => (f x : ℂ)) q μ = eLpNorm f q μ := by
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have heq : ∀ᵐ x ∂μ, ‖(f x : ℂ)‖ₑ = ‖f x‖ₑ := ae_of_all _ fun x => enorm_complex_ofReal (f x)
  exact ⟨hf.congr_enorm hm (heq.mono fun _ hx => hx.symm), eLpNorm_congr_enorm_ae hm hf.aestronglyMeasurable heq⟩

theorem cubeMaximalMajorantOperator : CubeMaximalMajorantOperator := by
  intro d p w C hp hw hC
  change IsAp p w at hw
  let μ := weightMeasure w
  let q := ENNReal.ofReal p
  have hae : ae μ = ae (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hw.2.1.ae_weightMeasure_eq
  change IsMajorantOperator μ p C nonnegativeCubeMaximal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hfR, hnR⟩ := memLp_toReal_and_norm (zero_lt_one.trans hp) hf
    obtain ⟨hfC, hnC⟩ := memLp_complex_ofReal hfR
    have hEq : nonnegativeCubeMaximal f = cubeMaximal (fun x => ((f x).toReal : ℂ)) := by
      apply nonnegativeCubeMaximal_eq_cubeMaximal
      rw [← hae]
      filter_upwards [ae_ne_top_of_memLp (zero_lt_one.trans hp) hf] with x hx
      rw [enorm_complex_ofReal, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
    have hle := hC (fun x => ((f x).toReal : ℂ)) hfC
    change eLpNorm (cubeMaximal (fun x => ((f x).toReal : ℂ))) q μ ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => ((f x).toReal : ℂ)) q μ at hle
    rw [hnC, hnR, ← hEq] at hle
    refine ⟨hle.trans_lt ?_, hle⟩
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top
  · intro f g _ _ hfg
    rw [hae] at hfg
    exact ae_of_all _ (nonnegativeCubeMaximal_mono_ae hfg)
  · intro a f hf
    apply ae_of_all
    intro x
    have hm : AEMeasurable f volume := by
      obtain ⟨g, hg, heq⟩ := hf.aestronglyMeasurable.aemeasurable
      exact ⟨g, hg, hae ▸ heq⟩
    simp only [nonnegativeCubeMaximal, ENNReal.mul_iSup,
      lintegral_const_mul'' (a : ℝ≥0∞) hm.restrict, mul_div_assoc]
  · intro u hu hinc _
    have hmono : ∀ᵐ x ∂volume, Monotone fun n => u n x := by
      rw [← hae]
      exact (eventually_countable_forall.mpr hinc).mono fun _ hx => monotone_nat_of_le_succ hx
    have hm (n : ℕ) : AEMeasurable (u n) volume := by
      obtain ⟨g, hg, heq⟩ := (hu n).aestronglyMeasurable.aemeasurable
      exact ⟨g, hg, hae ▸ heq⟩
    apply ae_of_all
    intro x
    change nonnegativeCubeMaximal (fun y => ⨆ n, u n y) x = ⨆ n, nonnegativeCubeMaximal (u n) x
    simp only [nonnegativeCubeMaximal, lintegral_iSup' (fun n => (hm n).restrict)
      (ae_restrict_of_ae hmono), ENNReal.iSup_div]
    rw [iSup_comm]
    congr with Q
    rw [iSup_comm]

open private exists_large_average_openCube from MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeCovering

theorem a1Characteristic_iff_maximal : A1CharacteristicIffMaximal := by
  intro d g L hg
  change IsWeight g at hg
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (g x : ℂ)
  change a1Characteristic g ≤ (L : ℝ≥0∞) ↔
    ∀ᵐ x ∂volume, cubeMaximal f x ≤ (L : ℝ≥0∞) * ENNReal.ofReal (g x)
  have havg (Q : Cube d) : absAverage f Q = weightAverage g Q := by
    unfold absAverage weightAverage
    rw [lintegral_congr_ae ((ae_restrict_of_ae hg.2.2).mono fun x hx => by
      change ‖(g x : ℂ)‖ₑ = ENNReal.ofReal (g x)
      rw [enorm_complex_ofReal, Real.enorm_eq_ofReal hx.le])]
  rw [a1Characteristic_le_iff g hg _ ENNReal.coe_lt_top]
  constructor
  · intro hcube
    -- Countably many open rectangles suffice to test all strict inequalities a < Mf(x).
    let U (Q : Cube d) := openCubeSet Q ×ˢ Iio (absAverage f Q)
    have hopen (Q : Cube d) : IsOpen (U Q) := by
      rw [show U Q = openCubeSet Q ×ˢ Iio (absAverage f Q) from rfl, ← interior_cubeSet]
      exact isOpen_interior.prod isOpen_Iio
    obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
    have : Countable T := hT.to_subtype
    have hgood (Q : Cube d) : ∀ᵐ x ∂volume, x ∈ cubeSet Q →
        absAverage f Q ≤ (L : ℝ≥0∞) * ENNReal.ofReal (g x) := by
      apply (ae_restrict_iff' (measurableSet_cubeSet Q)).mp
      have hess : ∀ᵐ x ∂volume.restrict (cubeSet Q), cubeEssInf g Q ≤ ENNReal.ofReal (g x) :=
        ae_essInf_le
      filter_upwards [hess] with x hx
      rw [havg Q]
      exact (hcube Q).trans (mul_le_mul_right hx _)
    filter_upwards [eventually_countable_forall.mpr (fun Q : T => hgood Q.1)] with x hx
    by_contra! hlt
    obtain ⟨Q, hxQ, hQ⟩ := lt_iSup_iff.mp hlt |>.imp fun _ h => lt_iSup_iff.mp h
    obtain ⟨R, hQR, hR⟩ := exists_large_average_openCube Q hQ
    let a := (L : ℝ≥0∞) * ENNReal.ofReal (g x)
    have hmem : (x, a) ∈ ⋃ Q, U Q := mem_iUnion.mpr ⟨R, hQR hxQ, hR⟩
    rw [← hcover] at hmem
    obtain ⟨P, hPT, hxP, haP⟩ := mem_iUnion₂.mp hmem
    exact (not_lt_of_ge (hx ⟨P, hPT⟩ (fun i => (hxP i).le))) haP
  · intro hM Q
    have hle : ∀ᵐ x ∂volume.restrict (cubeSet Q),
        weightAverage g Q / (L : ℝ≥0∞) ≤ ENNReal.ofReal (g x) := by
      apply (ae_restrict_iff' (measurableSet_cubeSet Q)).mpr
      filter_upwards [hM] with x hx hxQ
      apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl ENNReal.coe_ne_top)).mpr
      rw [mul_comm, ← havg Q]
      exact (le_iSup₂ (f := fun Q _ => absAverage f Q) Q hxQ).trans hx
    have hess : weightAverage g Q / (L : ℝ≥0∞) ≤ cubeEssInf g Q :=
      le_essInf_of_ae_le _ hle
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inr (cubeEssInf_lt_top g Q).ne)
      (Or.inl ENNReal.coe_ne_top)).mp hess

theorem cubeMaximalMajorant : CubeMaximalMajorant := by
  intro d p w h C hp hw hC hbound hh hnonneg
  change IsAp p w at hw
  let μ := weightMeasure w
  let q := ENNReal.ofReal p
  let hNN : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ENNReal.ofReal (h x)
  have hae : ae μ = ae (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hw.2.1.ae_weightMeasure_eq
  have hnonneg' : ∀ᵐ x ∂μ, 0 ≤ h x := hae.symm ▸ hnonneg
  have hnorm : eLpNorm hNN q μ = eLpNorm h q μ := eLpNorm_ofReal h hnonneg'
  have hhNN : MemLp hNN q μ := by
    rw [memLp_iff, hnorm]
    exact hh.eLpNorm_lt_top
  let HNN := fun x => ⨆ n, majorantIterate C nonnegativeCubeMaximal hNN n x
  have hop : IsMajorantOperator μ p C nonnegativeCubeMaximal :=
    cubeMaximalMajorantOperator hp hw hbound
  obtain ⟨hHNN, hdom, hnormHNN, hM⟩ := monotoneMajorant hp hC hop hhNN
  change MemLp HNN q μ at hHNN
  let H := fun x => (HNN x).toReal
  obtain ⟨hH, hnormH⟩ := memLp_toReal_and_norm (zero_lt_one.trans hp) hHNN
  have hloc : LocallyIntegrable H volume := by
    obtain ⟨hHC, _⟩ := memLp_complex_ofReal hH
    have hlocal := hw.locallyIntegrable hHC
    intro x
    obtain ⟨s, hs, hIs⟩ := hlocal x
    refine ⟨s, hs, ?_⟩
    simpa using hIs.re
  have hfinite : ∀ᵐ x ∂volume, HNN x ≠ ∞ :=
    hae ▸ ae_ne_top_of_memLp (zero_lt_one.trans hp) hHNN
  have hpos (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ H x := ENNReal.toReal_nonneg
  have hHrepr : HNN =ᵐ[volume] fun x => ENNReal.ofReal (H x) :=
    hfinite.mono fun _ hx => (ENNReal.ofReal_toReal hx).symm
  have hHdom : h ≤ᵐ[volume] H := by
    filter_upwards [hHrepr] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff (hpos x)).mp ((hdom x).trans_eq hx)
  have hMeq : nonnegativeCubeMaximal HNN = cubeMaximal (fun x => (H x : ℂ)) :=
    nonnegativeCubeMaximal_eq_cubeMaximal (hHrepr.mono fun x hx => by
      change HNN x = ‖(H x : ℂ)‖ₑ
      rw [enorm_complex_ofReal, Real.enorm_eq_ofReal (hpos x)]
      exact hx)
  have hM' : ∀ᵐ x ∂volume, cubeMaximal (fun x => (H x : ℂ)) x ≤
      (2 * (C : ℝ≥0∞)) * ENNReal.ofReal (H x) := by
    have hMv : nonnegativeCubeMaximal HNN ≤ᵐ[volume] fun x => (2 * (C : ℝ≥0∞)) * HNN x :=
      hae ▸ hM
    filter_upwards [hMv, hHrepr] with x hx hrep
    rwa [← hMeq, ← hrep]
  refine ⟨H, hH, hloc, hpos, hHdom, ?_, hM', ?_⟩
  · change eLpNorm H q μ ≤ 2 * eLpNorm h q μ
    rw [hnormH, ← hnorm]
    exact hnormHNN
  · intro hhpos
    have hweight : IsWeight H :=
      ⟨hw.2.1.1, hloc, (hhpos.and hHdom).mono fun _ hx => hx.1.trans_le hx.2⟩
    have hchar : a1Characteristic H ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) := by
      apply (a1Characteristic_iff_maximal (L := 2 * C) hweight).mpr
      change ∀ᵐ x ∂volume, cubeMaximal (fun x => (H x : ℂ)) x ≤
        ((2 * C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (H x)
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using hM'
    refine ⟨⟨le_rfl, hweight, ?_⟩, ?_⟩
    · change apCharacteristic 1 H < ∞
      rw [apCharacteristic, ite_eq_left rfl]
      exact hchar.trans_lt ENNReal.coe_lt_top
    · change a1Characteristic H ≤ (2 : ℝ≥0∞) * (C : ℝ≥0∞)
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using hchar

end FourierAN06.Weighted
