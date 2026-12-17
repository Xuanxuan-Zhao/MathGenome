import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CocycleTail
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEnergy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompensatedSeries
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal

namespace ArithmeticShiftLaws.PrimePowerTranslate

open ResidueSpecs PartialDilationsSpec OrbitCoordinatesSpec UnitCocycleSpec PrimeIncrementsSpec
open PrimePowerTranslateSpec TailCharacterBoundSpec RealUnitInvarianceSpec
open private ae_point unit_qmp from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CocycleCharacters

noncomputable section

private abbrev window (C : ℝ) : Set Space := univ ×ˢ Ioo 0 C
private abbrev law (C : ℝ) : Measure Space := ambientMeasure.restrict (window C)

private theorem eval_measurable (S : Set Nat.Primes) {p : Nat.Primes} (hp : p ∈ S) :
    Measurable[valuationField valuationValue S, inferInstance] (valuationValue p) :=
  Measurable.of_comap_le (le_iSup_of_le p (le_iSup_of_le hp le_rfl))

section
variable {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
variable {e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)} {A : PrimePowerLabels D}

private theorem necessary {f : Space → GStar a b}
    (hf : Measurable f) (hsol : SatisfiesAdditiveRescaling e A f) :
    ∃ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
      Continuous γ ∧ FactorsThroughResidue ψ ∧ energy e A γ ψ < ⊤ := by
  obtain ⟨γ, ψ, hγ, hψ, hfactor, hr, hu, _⟩ := CocycleCharacters.characters e A f hf hsol
  obtain ⟨B, hB, _, _, hsplit⟩ := CocycleTail.decomposition e A f γ ψ hf hsol hγ hψ hr hu
  choose T hT hsplit using hsplit
  let V (z : profiniteIntValue) (p : Nat.Primes) := valuationValue p z
  have hv : Measurable V := Measurable.of_eval ComplexShiftLimits.measurableValuation
  have hdecomp : ValuationDecomposition haarValue valuationValue
      (primeIncrement e A γ ψ) (B ∘ V) (fun y z => T y (fun p => V z p.val)) := by
    refine ⟨ComplexShiftLimits.measurableValuation, UnitValuations.valuationLaw.1, ?_, ?_, ?_⟩
    · let : MeasurableSpace profiniteIntValue := valuationField valuationValue univ
      rw [← BorelSpace.measurable_eq (α := GStar a b)]
      exact hB.comp (Measurable.of_eval fun p => eval_measurable univ (mem_univ p))
    · intro y
      let : MeasurableSpace profiniteIntValue := tailField valuationValue y
      rw [← BorelSpace.measurable_eq (α := GStar a b)]
      exact (hT y).comp (Measurable.of_eval fun p => eval_measurable {p | y < p.val} p.prop)
    · intro y
      exact ae_of_ae_map hv.aemeasurable (hsplit y)
  refine ⟨γ, ψ, hγ, hfactor, primeEnergyFinite e A γ ψ hdecomp ?_⟩
  intro p k
  simpa [translateValue, diagonalValue] using (ResidueLimits.valuationTails p 0 k).2

private theorem solutions_differ {f g : Space → GStar a b}
    (hf : Measurable f) (hg : Measurable g)
    (hsolf : SatisfiesAdditiveRescaling e A f) (hsolg : SatisfiesAdditiveRescaling e A g) :
    ∃ k : GStar a b, ∀ᵐ x ∂law 1, f x = g x + k := by
  obtain ⟨k, hk⟩ := DilationErgodic.standardBorelErgodicity 1 one_pos
    (fun x => f x - g x) (hf.sub hg) (by
      intro c d _ _ hcd
      filter_upwards [hsolf c d hcd, hsolg c d hcd] with x hfx hgx
      exact (sub_eq_sub_iff_sub_eq_sub.mp (hfx.trans hgx.symm)).symm)
  exact ⟨k, hk.mono fun x hx => sub_eq_iff_eq_add'.mp hx⟩

private theorem solution_of_ae {f g : Space → GStar a b} {k : GStar a b}
    (hsol : SatisfiesAdditiveRescaling e A g)
    (h : ∀ᵐ x ∂law 1, f x = g x + k) : SatisfiesAdditiveRescaling e A f := by
  intro c d _ _ hcd
  have hdom : domain c d 1 ⊆ window 1 := fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have hran : range c d 1 ⊆ window 1 := fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have hpres := (PartialDilations.finiteDilation c d 1 one_pos).2.2
  filter_upwards [hsol c d hcd, ae_mono (Measure.restrict_mono_set _ hdom) h,
    hpres.quasiMeasurePreserving.ae (ae_mono (Measure.restrict_mono_set _ hran) h)]
    with x hx h₁ h₂
  rw [h₁, h₂, add_sub_add_right_eq_sub, hx]

end

theorem criterion : criterionStatement := by
  intro D _ _ K a b e A
  refine ⟨fun ⟨f, hf, hsol⟩ => necessary hf hsol, ?_⟩
  rintro ⟨γ, ψ, hγ, hψ, henergy⟩
  obtain ⟨B, hB, hlim⟩ := CompensatedSeries.convergence e A γ ψ henergy
  obtain ⟨hm, _, hsol, _⟩ := CompensatedSeries.construction e A γ ψ hγ hψ B hB hlim
  exact ⟨CompensatedSeriesSpec.translate γ ψ B, hm, hsol 1⟩

theorem formula : formulaStatement := by
  intro D _ _ K a b e A γ ψ hγ hψ henergy
  obtain ⟨B, hB, hlim⟩ := CompensatedSeries.convergence e A γ ψ henergy
  obtain ⟨hm, _, hsol, _⟩ := CompensatedSeries.construction e A γ ψ hγ hψ B hB hlim
  exact ⟨B, hB, hlim, fun f hf =>
    ⟨fun h => solutions_differ hf hm h (hsol 1), fun ⟨_, h⟩ => solution_of_ae (hsol 1) h⟩⟩

private theorem increments_eq {a b : ℕ} {f g : Space → GStar a b} {k i j : GStar a b}
    (h : ∀ᵐ x ∂law 1, f x = g x + k)
    (w : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ᵐ x ∂law (min 1 r⁻¹), f (unitDilation w r x) - f x = i)
    (hg : ∀ᵐ x ∂law (min 1 r⁻¹), g (unitDilation w r x) - g x = j) : i = j := by
  have hsub : window (min 1 r⁻¹) ⊆ window 1 :=
    fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.trans_le (min_le_left ..)⟩
  have hmaps : MapsTo (unitDilation w r) (window (min 1 r⁻¹)) (window 1) := by
    intro x hx
    refine ⟨mem_univ _, mul_pos hr hx.2.1, ?_⟩
    apply (lt_div_iff₀' hr).mp
    have hlt : x.2 < r⁻¹ := hx.2.2.trans_le (min_le_right ..)
    simpa only [one_div] using hlt
  have h₁ : ∀ᵐ x ∂law (min 1 r⁻¹), f x = g x + k :=
    ae_mono (Measure.restrict_mono_set _ hsub) h
  have h₂ : ∀ᵐ x ∂law (min 1 r⁻¹), f (unitDilation w r x) = g (unitDilation w r x) + k :=
    ((unit_qmp w hr).restrict hmaps).ae h
  obtain ⟨x, hfx, hgx, hx, hTx⟩ :=
    ae_point (lt_min one_pos (inv_pos.mpr hr)) (hf.and (hg.and (h₁.and h₂)))
  rw [hTx, hx, add_sub_add_right_eq_sub] at hfx
  exact hfx.symm.trans hgx

theorem charactersUnique : charactersUniqueStatement := by
  intro D _ _ K a b e A γ₁ γ₂ ψ₁ ψ₂ hγ₁ hψ₁ he₁ hγ₂ hψ₂ he₂
  obtain ⟨B₁, hB₁, hl₁⟩ := CompensatedSeries.convergence e A γ₁ ψ₁ he₁
  obtain ⟨B₂, hB₂, hl₂⟩ := CompensatedSeries.convergence e A γ₂ ψ₂ he₂
  obtain ⟨hm₁, _, hs₁, hr₁, hu₁⟩ :=
    CompensatedSeries.construction e A γ₁ ψ₁ hγ₁ hψ₁ B₁ hB₁ hl₁
  obtain ⟨hm₂, _, hs₂, hr₂, hu₂⟩ :=
    CompensatedSeries.construction e A γ₂ ψ₂ hγ₂ hψ₂ B₂ hB₂ hl₂
  obtain ⟨k, hk⟩ := solutions_differ hm₁ hm₂ (hs₁ 1) (hs₂ 1)
  constructor
  · apply AddMonoidHom.ext
    intro t
    have hr (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
        (B : profiniteIntValue → GStar a b)
        (hreal : ∀ r : ℝ, 0 < r → ∀ x : Space, 0 < x.2 →
          CompensatedSeriesSpec.translate γ ψ B (x.1, r * x.2) -
            CompensatedSeriesSpec.translate γ ψ B x = γ (Real.log r)) :
        ∀ᵐ x ∂law (min 1 (Real.exp t)⁻¹),
          CompensatedSeriesSpec.translate γ ψ B (unitDilation 1 (Real.exp t) x) -
            CompensatedSeriesSpec.translate γ ψ B x = γ t := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with x hx
      simpa [unitDilation, Real.log_exp] using hreal (Real.exp t) (Real.exp_pos t) x hx.2.1
    exact increments_eq hk 1 (Real.exp_pos t) (hr γ₁ ψ₁ B₁ hr₁) (hr γ₂ ψ₂ B₂ hr₂)
  · apply MonoidHom.ext
    intro w
    have hu (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
        (B : profiniteIntValue → GStar a b)
        (hunit : ∀ᵐ z ∂haarValue, ∀ u : ℝ, 0 < u →
          CompensatedSeriesSpec.translate γ ψ B ((w : profiniteIntValue) * z, u) -
            CompensatedSeriesSpec.translate γ ψ B (z, u) = (ψ w).toAdd) :
        ∀ᵐ x ∂law (min 1 (1 : ℝ)⁻¹),
          CompensatedSeriesSpec.translate γ ψ B (unitDilation w 1 x) -
            CompensatedSeriesSpec.translate γ ψ B x = (ψ w).toAdd := by
      have hlift := (Measure.quasiMeasurePreserving_fst (μ := haarValue) (ν := (volume : Measure ℝ))).ae hunit
      filter_upwards [ae_mono Measure.restrict_le_self hlift,
        ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with x hx hx'
      simpa [unitDilation] using hx x.2 hx'.2.1
    exact congrArg Multiplicative.ofAdd
      (increments_eq hk w (r := 1) one_pos (hu γ₁ ψ₁ B₁ (hu₁ w)) (hu γ₂ ψ₂ B₂ (hu₂ w)))

theorem absorbConstant : absorbConstantStatement := by
  intro D E _ _ _ _ _ _ _ _ _ _ K a b e ν _ hK k
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd k))
  have hg' : unitClass e g = k := by simp [unitClass, hg]
  have hm (s : Dˣ) : Measurable (fun ξ : E => (s : D) • ξ) :=
    (Algebra.lsmul ℂ ℂ E (s : D)).continuous_of_finiteDimensional.measurable
  have hpush (μ : Measure E) (s t : Dˣ) :
      pushLaw (pushLaw μ s) t = pushLaw μ (t * s) := by
    rw [pushLaw, pushLaw, Measure.map_map (hm t) (hm s)]
    simp only [pushLaw, Function.comp_def, Units.val_mul, mul_smul]
  refine ⟨g, hg', (Measure.isProbabilityMeasure_map_iff (hm g).aemeasurable).2 inferInstance, ?_⟩
  intro h h' hh'
  have heq : (QuotientGroup.mk h' : Dˣ ⧸ K) = QuotientGroup.mk (h * g) := by
    apply e.injective
    change Multiplicative.ofAdd (unitClass e h') = _
    rw [hh', ← hg', QuotientGroup.mk_mul, map_mul]
    rfl
  have hmK : h' / (h * g) ∈ K := QuotientGroup.eq_iff_div_mem.mp heq
  have hrep : (h * g) * (h' / (h * g)) = h' := by
    calc
      _ = h' * ((h * g) * (h * g)⁻¹) := by rw [div_eq_mul_inv]; ac_rfl
      _ = h' := by simp
  rw [hpush, ← hrep, ← hpush, hK _ hmK]

end
end ArithmeticShiftLaws.PrimePowerTranslate
