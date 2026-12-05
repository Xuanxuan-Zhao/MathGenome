import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonFromBMO
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.BMOFromPoisson
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonCharacterization

/-! The Poisson–Carleson characterization of cube BMO. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open FourierAN06.Testing

/-- The full-gradient Carleson supremum characterizes cube BMO, with
dimension-dependent comparison constants. Every BMO representative is
integrable against the Poisson weight. -/
theorem poissonCarlesonCharacterization :
    Specs.FourierAN06.Hardy.PoissonCarlesonCharacterization := by
  intro d hd
  obtain ⟨C₁, hC₁, hupper⟩ := poissonCarlesonLeBMO hd
  obtain ⟨C₂, hC₂, hlower⟩ := cubeBMOLePoissonCarleson d hd
  refine ⟨C₁, C₂, hC₁, hC₂, fun b hb => ⟨bmoPoissonWeightedIntegrable hd hb, ?_⟩⟩
  intro hw
  have hroot : poissonCarlesonENorm b < ∞ ↔ poissonCarlesonSq b < ∞ :=
    ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun h => hroot.mp ((hupper hb h).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)),
      fun h => (hlower b hw (hroot.mpr h)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hroot.mpr h))⟩
  · change poissonCarlesonENorm b ≤ ENNReal.ofReal C₁ * cubeBMOENorm b
    by_cases h : cubeBMOENorm b < ∞
    · exact hupper hb h
    · rw [ENNReal.not_lt_top.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁).ne']
      exact le_top
  · change cubeBMOENorm b ≤ ENNReal.ofReal C₂ * poissonCarlesonENorm b
    by_cases h : poissonCarlesonENorm b < ∞
    · exact hlower b hw h
    · rw [ENNReal.not_lt_top.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₂).ne']
      exact le_top

private theorem cubeBMOENorm_const (d : ℕ) (c : ℂ) :
    cubeBMOENorm (fun _ : Euclidean d => c) = 0 := by
  have hzero : cubeBMOENorm (fun _ : Euclidean d => (0 : ℂ)) = 0 := by
    simp [cubeBMOENorm, cubeMeanOscillation, cubeMean, AN06.Geometry.average,
      AN06.Geometry.absAverage]
  rw [cubeBMOENorm_congr_modConstants (locallyIntegrable_const (0 : ℂ))
    ⟨c, Eventually.of_forall fun _ => sub_zero c⟩, hzero]

/-- Constant boundary data satisfy the Poisson hypothesis and have
zero cube and Carleson seminorms. -/
theorem poissonCarlesonConstants :
    Specs.FourierAN06.Hardy.PoissonCarlesonConstants := by
  intro d hd c
  have hc := cubeBMOENorm_const d c
  have hfin : cubeBMOENorm (fun _ : Euclidean d => c) < ∞ := hc ▸ ENNReal.zero_lt_top
  obtain ⟨C, _, hupper⟩ := poissonCarlesonLeBMO hd
  have h := hupper (locallyIntegrable_const c) hfin
  change poissonCarlesonENorm (fun _ : Euclidean d => c) ≤
    ENNReal.ofReal C * cubeBMOENorm (fun _ : Euclidean d => c) at h
  rw [hc, mul_zero] at h
  exact ⟨bmoPoissonWeightedIntegrable hd (locallyIntegrable_const c) hfin, hc, le_antisymm h bot_le⟩

private theorem weightedIntegrable_of_ae_add_const {d : ℕ} (hd : 1 ≤ d)
    {b g : Euclidean d → ℂ} {c : ℂ} (hg : PoissonWeightedIntegrable g)
    (h : ∀ᵐ x ∂volume, b x = g x + c) : PoissonWeightedIntegrable b := by
  have hc := (poissonCarlesonConstants d hd c).1
  have heq : b =ᵐ[volume] g + (fun _ => c) := h
  have hb := (hg.1.add (locallyIntegrable_const c)).congr heq.symm
  have hw : Integrable (poissonWeight (d := d)) volume := by
    simpa using (poissonCarlesonConstants d hd 1).1.2
  refine ⟨hb, (hg.2.add hc.2).mono'
    (hb.aestronglyMeasurable.norm.mul hw.aestronglyMeasurable) ?_⟩
  filter_upwards [h] with x hx
  have hw₀ : 0 ≤ poissonWeight x := Real.rpow_nonneg (by positivity) _
  change ‖‖b x‖ * poissonWeight x‖ ≤
    ‖g x‖ * poissonWeight x + ‖c‖ * poissonWeight x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hw₀), ← add_mul, hx]
  exact mul_le_mul_of_nonneg_right (norm_add_le (g x) c) hw₀

private theorem poissonExtension_of_ae_add_const {d : ℕ} (hd : 1 ≤ d)
    {b g : Euclidean d → ℂ} {c : ℂ} (hg : PoissonWeightedIntegrable g)
    (h : ∀ᵐ y ∂volume, b y = g y + c) {t : ℝ} (ht : 0 < t) (x : Euclidean d) :
    poissonExtension b t x = poissonExtension g t x + c := by
  obtain ⟨hk, hmass, _, _⟩ := poissonKernelMassAndFourier hd ht
  have hgi := (poissonExtensionDerivatives hd hg ht x).1
  change (∫ z, poissonKernel d t z • b (x - z)) =
    (∫ z, poissonKernel d t z • g (x - z)) + c
  calc
    _ = ∫ z, poissonKernel d t z • g (x - z) + poissonKernel d t z • c := by
      apply integral_congr_ae
      filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae h]
        with z hz
      rw [hz, smul_add]
    _ = _ := by rw [integral_add hgi (hk.smul_const c), integral_smul_const, hmass, one_smul]

private theorem poissonCarlesonENorm_of_ae_add_const {d : ℕ} (hd : 1 ≤ d)
    {b g : Euclidean d → ℂ} {c : ℂ} (hg : PoissonWeightedIntegrable g)
    (h : ∀ᵐ y ∂volume, b y = g y + c) :
    poissonCarlesonENorm b = poissonCarlesonENorm g := by
  have hgrad {t : ℝ} (ht : 0 < t) (x : Euclidean d) :
      poissonGradientSq b t x = poissonGradientSq g t x := by
    have hsp : poissonExtension b t = fun y => poissonExtension g t y + c :=
      funext (poissonExtension_of_ae_add_const hd hg h ht)
    have hh : (fun s => poissonExtension b s x) =ᶠ[𝓝 t]
        (fun s => poissonExtension g s x + c) :=
      (show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht).mono
        fun _ hs => poissonExtension_of_ae_add_const hd hg h hs x
    have hspace := (congrArg (fun U : Euclidean d → ℂ => fderiv ℝ U x) hsp).trans
      (fderiv_add_const c)
    have hheight := hh.deriv_eq.trans (deriv_add_const c)
    unfold poissonGradientSq Specs.FourierAN06.Hardy.poissonGradientSq
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg
        (fun D : Euclidean d →L[ℝ] ℂ => ‖t • D (P201Specs.coordinate d i)‖ ^ 2) hspace)
      (congrArg (fun v : ℂ => ‖t • v‖ ^ 2) hheight)
  have hbox (Q : Specs.AN06.Geometry.CubeValue d) :
      poissonBoxEnergy b Q = poissonBoxEnergy g Q := by
    unfold poissonBoxEnergy Specs.FourierAN06.Hardy.poissonBoxEnergy
    apply lintegral_congr
    intro x
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := poissonScaleMeasure)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := (Q.2 : ℝ)))] with t ht
    exact congrArg ENNReal.ofReal (hgrad ht.1 x)
  unfold poissonCarlesonENorm Specs.FourierAN06.Hardy.poissonCarlesonENorm
    Specs.FourierAN06.Hardy.poissonCarlesonSq
  simp_rw [show ∀ Q, Specs.FourierAN06.Hardy.poissonBoxEnergy b Q =
    Specs.FourierAN06.Hardy.poissonBoxEnergy g Q from hbox]

/-- The weighted hypothesis and both seminorms respect a.e. equality
up to a constant. -/
theorem poissonCarlesonRepresentativeInvariant :
    Specs.FourierAN06.Hardy.PoissonCarlesonRepresentativeInvariant := by
  rintro d hd b g ⟨c, hc⟩
  have hbg : ∀ᵐ x ∂volume, b x = g x + c :=
    hc.mono fun x hx => (sub_eq_iff_eq_add.mp hx).trans (add_comm c (g x))
  have hgb : ∀ᵐ x ∂volume, g x = b x + -c := hbg.mono fun x hx => by
    rw [hx, add_assoc, add_neg_cancel, add_zero]
  exact ⟨⟨fun hb => weightedIntegrable_of_ae_add_const hd hb hgb,
    fun hg => weightedIntegrable_of_ae_add_const hd hg hbg⟩,
    fun hg => ⟨cubeBMOENorm_congr_modConstants hg.1 ⟨c, hc⟩,
      poissonCarlesonENorm_of_ae_add_const hd hg hbg⟩⟩

/-- The cube and the Carleson seminorms both descend to the shared BMO quotient. -/
theorem poissonCarlesonQuotient : Specs.FourierAN06.Hardy.PoissonCarlesonQuotient := by
  intro d hd
  refine ⟨cubeBMOClassENorm d, Quotient.lift
    (fun b : AN06.Hardy.BMOFunction d => poissonCarlesonENorm b.val) ?_, fun _ => ⟨rfl, rfl⟩⟩
  intro b g h
  have hg := bmoPoissonWeightedIntegrable hd g.property.1
    ((cubeBMOFiniteIff hd g.val g.property.1).mpr g.property.2)
  exact ((poissonCarlesonRepresentativeInvariant d hd b.val g.val
    ((AN06.Hardy.classOf_eq_iff b g).mp (Quotient.sound h))).2 hg).2

end FourierAN06.Hardy
