import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import MathGenome.Internal.RealAnalysis.D11.Ch21.ModularProperties
import MathGenome.Internal.RealAnalysis.D11.Ch21.UnimodularCases

/-! Haar measure and unimodularity on locally compact Hausdorff groups. -/
namespace AN06.Groups.Haar

open MeasureTheory Set TopologicalSpace
open D11.Ch21 (isLeftHaarMeasure isRightHaarMeasure)
open scoped ENNReal

universe u

/-- The modular function with the right-image convention `μ(Ea) = Δ(a) μ(E)`. -/
noncomputable def modularFunction {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (μ : @Measure G (borel G)) (a : G) : ℝ :=
  D11.Ch21.ModularFunction.modularFunction μ a

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

theorem haar_exists (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] :
    ∃ μ : @Measure G (borel G), isLeftHaarMeasure μ :=
  D11.Ch21.haar_existence G

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

theorem haar_unique (μ ν : @Measure G (borel G))
    (hμ : isLeftHaarMeasure μ) (hν : isLeftHaarMeasure ν) :
    ∃! c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • μ :=
  D11.Ch21.HaarUniqueness.left_uniqueness μ ν hμ hν

theorem haar_positive_open (μ : @Measure G (borel G))
    (hμ : isLeftHaarMeasure μ ∨ isRightHaarMeasure μ)
    (U : Set G) (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ U :=
  D11.Ch21.HaarPositiveOpen.positive_open μ hμ U hU hne

theorem inversion_rightHaar (μ : @Measure G (borel G)) (hμ : isLeftHaarMeasure μ) :
    isRightHaarMeasure (μ.map fun x => x⁻¹) :=
  D11.Ch21.HaarInversion.rightHaar_inversionMeasure μ hμ

theorem modularFunction_spec (μ : @Measure G (borel G)) (hμ : isLeftHaarMeasure μ) (a : G) :
    Specs.D11.Ch21.ModularFunction.IsModularFactor μ a (modularFunction μ a) ∧
      ∀ c : ℝ, Specs.D11.Ch21.ModularFunction.IsModularFactor μ a c →
        c = modularFunction μ a :=
  ⟨D11.Ch21.ModularFunction.modularFunction_spec μ hμ a,
    D11.Ch21.ModularFunction.modularFunction_unique μ hμ a⟩

theorem modularFunction_properties (μ : @Measure G (borel G)) (hμ : isLeftHaarMeasure μ) :
    Continuous (modularFunction μ) ∧ modularFunction μ 1 = 1 ∧
      ∀ a b : G, modularFunction μ (a * b) = modularFunction μ a * modularFunction μ b :=
  ⟨D11.Ch21.ModularProperties.continuous μ hμ, D11.Ch21.ModularProperties.map_one μ hμ,
    D11.Ch21.ModularProperties.map_mul μ hμ⟩

theorem modularFunction_independent (μ ν : @Measure G (borel G))
    (hμ : isLeftHaarMeasure μ) (hν : isLeftHaarMeasure ν) :
    modularFunction μ = modularFunction ν :=
  funext (D11.Ch21.ModularFunction.modularFunction_independent μ ν hμ hν)

theorem haar_measurePreserving_mul_left (μ : @Measure G (borel G))
    (hμ : isLeftHaarMeasure μ) (a : G) : MeasurePreserving (fun x => a * x) μ μ := by
  let e := Homeomorph.mulLeft a
  refine ⟨e.measurable, ?_⟩
  ext E hE
  change (μ.map (e : G → G)) E = μ E
  rw [Measure.map_apply e.measurable hE]
  change μ (e.toEquiv ⁻¹' E) = μ E
  rw [← e.toEquiv.image_symm_eq_preimage E]
  exact hμ.2.2 a⁻¹ E hE

theorem haar_measurePreserving_mul_right (μ : @Measure G (borel G))
    (hμ : isRightHaarMeasure μ) (a : G) : MeasurePreserving (fun x => x * a) μ μ := by
  let e := Homeomorph.mulRight a
  refine ⟨e.measurable, ?_⟩
  ext E hE
  change (μ.map (e : G → G)) E = μ E
  rw [Measure.map_apply e.measurable hE]
  change μ (e.toEquiv ⁻¹' E) = μ E
  rw [← e.toEquiv.image_symm_eq_preimage E]
  exact hμ.2.2 a⁻¹ E hE

/-- For a bi-invariant Haar measure, inversion scales the measure by a positive
constant. Involutivity makes the square of that constant one. -/
private theorem measurePreserving_inv_of_biinvariant (μ : @Measure G (borel G))
    (hμ : isLeftHaarMeasure μ) (hμr : isRightHaarMeasure μ) :
    MeasurePreserving (fun x : G => x⁻¹) μ μ := by
  open D11.Ch21.HaarInversion in
  obtain ⟨c, ⟨hc, hscale⟩, _⟩ :=
    haar_unique μ (inversionMeasure μ) hμ (leftHaar_inversionMeasure μ hμr)
  open D11.Ch21.HaarInversion in
  have hsquare : μ = ENNReal.ofReal (c * c) • μ := calc
    μ = inversionMeasure (inversionMeasure μ) := (inversionMeasure_involutive μ).symm
    _ = inversionMeasure (ENNReal.ofReal c • μ) := congrArg inversionMeasure hscale
    _ = ENNReal.ofReal c • inversionMeasure μ :=
      D11.Ch21.HaarUniqueness.inversionMeasure_smul _ _
    _ = ENNReal.ofReal (c * c) • μ := by
      rw [hscale, smul_smul, ENNReal.ofReal_mul hc.le]
  have hc2 : c * c = 1 :=
    (haar_unique μ μ hμ hμ).unique ⟨mul_pos hc hc, hsquare⟩
      ⟨zero_lt_one, by simp⟩
  have hc1 : c = 1 :=
    (mul_self_eq_one_iff.mp hc2).resolve_right (by
      intro he
      rw [he] at hc
      exact (not_lt_of_ge (neg_nonpos.mpr zero_le_one)) hc)
  refine ⟨measurable_inv, ?_⟩
  change D11.Ch21.HaarInversion.inversionMeasure μ = μ
  simpa only [hc1, ENNReal.ofReal_one, one_smul] using hscale

variable {A : Type u} [TopologicalSpace A] [CommGroup A] [IsTopologicalGroup A]
  [T2Space A] [LocallyCompactSpace A] in
theorem abelian_haar_invariance (μ : @Measure A (borel A)) (hμ : isLeftHaarMeasure μ) :
    (∀ a : A, modularFunction μ a = 1) ∧ isRightHaarMeasure μ ∧
      MeasurePreserving (fun x : A => x⁻¹) μ μ := by
  have hmod : ∀ a : A, modularFunction μ a = 1 :=
    D11.Ch21.UnimodularCases.abelian_unimodular A μ hμ
  have hright := (D11.Ch21.UnimodularCases.modular_eq_one_iff_rightHaar μ hμ).mp hmod
  exact ⟨hmod, hright, measurePreserving_inv_of_biinvariant μ hμ hright⟩

variable {K : Type u} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] in
theorem compact_haar_invariance (μ : @Measure K (borel K)) (hμ : isLeftHaarMeasure μ) :
    (∀ a : K, modularFunction μ a = 1) ∧ isRightHaarMeasure μ ∧
      MeasurePreserving (fun x : K => x⁻¹) μ μ := by
  have hmod : ∀ a : K, modularFunction μ a = 1 :=
    D11.Ch21.UnimodularCases.compact_unimodular K μ hμ
  have hright := (D11.Ch21.UnimodularCases.modular_eq_one_iff_rightHaar μ hμ).mp hmod
  exact ⟨hmod, hright, measurePreserving_inv_of_biinvariant μ hμ hright⟩

theorem unique_haar_probability (K : Type u) [TopologicalSpace K] [Group K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K] :
    ∃! μ : @Measure K (borel K), isLeftHaarMeasure μ ∧ μ univ = 1 :=
  D11.Ch21.HaarFiniteIffCompact.unique_probability K

end Borel

/-- The normalized Haar measure, taking the whole compact group as the
normalizing compact set. -/
noncomputable def compactHaar (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] : Measure G :=
  Measure.haarMeasure (⊤ : PositiveCompacts G)

section Compact

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

instance compactHaar_probability : IsProbabilityMeasure (compactHaar G) :=
  ⟨by
    simpa only [compactHaar, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))⟩

instance compactHaar_regular : (compactHaar G).Regular :=
  Measure.regular_haarMeasure

instance compactHaar_isHaarMeasure : (compactHaar G).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

theorem compactHaar_measurePreserving_mul_left (a : G) :
    MeasurePreserving (fun x => a * x) (compactHaar G) (compactHaar G) :=
  measurePreserving_mul_left (compactHaar G) a

end Compact

section CompactBorel

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

/-- The library normalization satisfies the source's Borel Haar predicate. -/
theorem compactHaar_leftHaar : isLeftHaarMeasure (compactHaar G) := by
  refine ⟨?_, (D11.Ch18.isRadon_iff_regular _).mpr inferInstance, ?_⟩
  · intro he
    have hmass : compactHaar G univ = 1 := measure_univ
    simp [he] at hmass
  · intro a E _hE
    let e := Homeomorph.mulLeft a
    change compactHaar G (e.toEquiv '' E) = compactHaar G E
    rw [e.toEquiv.image_eq_preimage_symm E]
    exact measure_preimage_mul (compactHaar G) a⁻¹ E

end CompactBorel

section Compact

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [mG : MeasurableSpace G] [BorelSpace G]

theorem compactHaar_measurePreserving_mul_right (a : G) :
    MeasurePreserving (fun x => x * a) (compactHaar G) (compactHaar G) := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  exact haar_measurePreserving_mul_right _ (compact_haar_invariance _ (compactHaar_leftHaar G)).2.1 a

theorem compactHaar_measurePreserving_inv :
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar G) (compactHaar G) := by
  have hm : mG = borel G := BorelSpace.measurable_eq
  subst mG
  exact (compact_haar_invariance _ (compactHaar_leftHaar G)).2.2

end Compact

end AN06.Groups.Haar
