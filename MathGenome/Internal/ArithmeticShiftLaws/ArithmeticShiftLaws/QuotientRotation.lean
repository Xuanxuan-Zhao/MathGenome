import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.QuotientRotation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
import Mathlib.Dynamics.Ergodic.Function
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory MeasurableSpace Set
open scoped ENNReal ComplexInnerProductSpace Topology
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.QuotientRotation

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open QuotientRotationSpec
noncomputable section

local notation "R" => OrdinaryV89.ProfiniteInt
local notation "mR" => ResidueSpecs.haarValue

theorem characterMapFibres : characterMapFibresStatement := by
  intro H z w
  rw [funext_iff, commonKernel, AddSubgroup.mem_iInf]
  apply forall_congr'
  intro χ
  change χ.val z = χ.val w ↔ χ.val (z - w) = 1
  rw [AddChar.map_sub_eq_div, div_eq_one]

theorem constantEigenfunctionModulus : constantEigenfunctionModulusStatement := by
  intro Ω _ μ _ S hS lam f hf he
  have hLp : Lp.compMeasurePreserving S hS.toMeasurePreserving f = lam • f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f hS.toMeasurePreserving,
      Lp.coeFn_smul lam f, he] with x hcomp hsmul hx
    exact hcomp.trans (hx.trans hsmul.symm)
  have hunit : ‖lam‖ = 1 := by
    have hn := congrArg norm hLp
    rw [Lp.norm_compMeasurePreserving, norm_smul] at hn
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) ((one_mul ‖f‖).trans hn)).symm
  obtain ⟨c, hc⟩ := hS.ae_eq_const_of_ae_eq_comp_ae (g := fun x => ‖f x‖) (Lp.aestronglyMeasurable f).norm (by
    filter_upwards [he] with x hx
    exact (congrArg norm hx).trans (by rw [norm_mul, hunit, one_mul]))
  refine ⟨hunit, c, lt_of_le_of_ne ?_ ?_, hc⟩
  · obtain ⟨x, hx⟩ := hc.exists
    change ‖f x‖ = c at hx
    rw [← hx]
    exact norm_nonneg _
  · intro hc0
    apply hf
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hz
    exact (norm_eq_zero.mp (hx.trans hc0.symm)).trans hz.symm

/-- Transport the uncapped residue basis along its measure-preserving identification. -/
private theorem residueCharacterData :
    Countable {χ : Character // Continuous χ} ∧ residueFourierBasisStatement := by
  classical
  let d : ComplexShiftLimits.ResidueFourierSpec.Depth := fun _ => none
  open ComplexShiftLimits.ResidueFourierSpec in
  obtain ⟨e, he, hei, hmp, hproject⟩ := ComplexShiftLimits.ResidueFourier.profiniteModel
  let D := ComplexShiftLimits.ResidueFourierSpec.Character d
  let D' := {χ : Character // Continuous χ}
  let reindex : D ≃ D' :=
    { toFun := fun χ => ⟨χ.val.compAddMonoidHom e.symm.toAddMonoidHom, χ.prop.comp hei⟩
      invFun := fun χ => ⟨χ.val.compAddMonoidHom e.toAddMonoidHom, χ.prop.comp he⟩
      left_inv := fun χ => Subtype.ext (AddChar.ext _ _ fun x => by
        change χ.val (e.symm (e x)) = χ.val x
        rw [e.symm_apply_apply])
      right_inv := fun χ => Subtype.ext (AddChar.ext _ _ fun x => by
        change χ.val (e (e.symm x)) = χ.val x
        rw [e.apply_symm_apply]) }
  obtain ⟨hct, b, hb, _⟩ := ComplexShiftLimits.ResidueFourier.fourierBasis d
  letI : Countable D := hct
  let em : ComplexShiftLimits.ResidueFourierSpec.Residues d ≃ᵐ R :=
    ⟨e.toEquiv, he.measurable, hei.measurable⟩
  have hmp' : MeasurePreserving e.symm mR (ComplexShiftLimits.ResidueFourierSpec.haar d) :=
    MeasurePreserving.symm em (show MeasurePreserving em _ _ from hmp)
  let L : Lp ℂ 2 (ComplexShiftLimits.ResidueFourierSpec.haar d) →ₗᵢ[ℂ] Lp ℂ 2 mR :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm hmp'
  let v : D' → Lp ℂ 2 mR := fun χ => L (b (reindex.symm χ))
  have hv : Orthonormal ℂ v :=
    (b.orthonormal.comp_linearIsometry L).comp reindex.symm reindex.symm.injective
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    intro f _
    have hsurj : Surjective L := by
      intro g
      refine ⟨Lp.compMeasurePreserving e hmp g, ?_⟩
      change Lp.compMeasurePreserving e.symm hmp' (Lp.compMeasurePreserving e hmp g) = g
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hh : (e : _ → _) ∘ e.symm = id := funext e.apply_symm_apply
      simp [hh]
    obtain ⟨g, rfl⟩ := hsurj f
    let P := (Submodule.span ℂ (Set.range v)).topologicalClosure
    have hs := L.toContinuousLinearMap.hasSum (b.hasSum_repr g)
    change L g ∈ P
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
    filter_upwards with s
    apply P.sum_mem
    intro i hi
    rw [LinearIsometry.coe_toContinuousLinearMap, map_smul]
    apply P.smul_mem
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨reindex i, by simp [v]⟩
  let basis := HilbertBasis.mk hv hspan
  have hm : ∀ χ : D', (basis χ : R → ℂ) =ᵐ[mR] fun z => (χ.val z : ℂ) := by
    intro χ
    have heq : basis χ = v χ := congrFun (HilbertBasis.coe_mk hv hspan) χ
    rw [heq]
    exact (Lp.coeFn_compMeasurePreserving (b (reindex.symm χ)) hmp').trans
      (by
        filter_upwards [hmp'.quasiMeasurePreserving.ae (hb (reindex.symm χ))] with x hx
        change b (reindex.symm χ) (e.symm x) = _
        exact hx.trans (by change (χ.val (e (e.symm x)) : ℂ) = _; rw [e.apply_symm_apply]))
  have hOne : e (ComplexShiftLimits.ResidueFourierSpec.allOnes d) =
      ResidueSpecs.diagonalValue 1 := hproject _
  refine ⟨Countable.of_equiv D reindex, basis, hm, ?_, ?_⟩
  · intro χ ψ h
    apply reindex.symm.injective
    apply (ComplexShiftLimits.ResidueFourier.multiplier d).2.2
    change χ.val (e _) = ψ.val (e _)
    rwa [hOne]
  · intro χ
    obtain ⟨n, hn, hpow⟩ :=
      ComplexShiftLimits.ResidueFourier.characterOrder d (reindex.symm χ)
    refine ⟨n, hn, ?_⟩
    have hh := hpow (ComplexShiftLimits.ResidueFourierSpec.allOnes d)
    change χ.val (e (ComplexShiftLimits.ResidueFourierSpec.allOnes d)) ^ n = 1 at hh
    rwa [hOne] at hh

theorem residueFourierBasis : residueFourierBasisStatement := residueCharacterData.2

private abbrev D := {χ : Character // Continuous χ}

private abbrev turn (χ : D) : ℂ := (χ.val (ResidueSpecs.diagonalValue 1) : ℂ)

private def residueShift (h : ℤ) := ResidueSpecs.translateValue h

private theorem residueShift_preserving (h : ℤ) :
    MeasurePreserving (residueShift h) mR mR :=
  ArithmeticShiftLaws.ResidueLimits.translationInvariant (ResidueSpecs.diagonalValue h)

private def U (h : ℤ) : Lp ℂ 2 mR →ₗᵢ[ℂ] Lp ℂ 2 mR :=
  Lp.compMeasurePreservingₗᵢ ℂ (residueShift h) (residueShift_preserving h)

private theorem residueShift_inverse (h : ℤ) : residueShift h ∘ residueShift (-h) = id := by
  funext z
  change z + ((-h : ℤ) : R) + (h : R) = z
  simp [add_assoc]

private theorem U_inverse (h : ℤ) (f : Lp ℂ 2 mR) : U (-h) (U h f) = f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp [residueShift_inverse]

private theorem U_basis (b : HilbertBasis D ℂ (Lp ℂ 2 mR))
    (hb : ∀ χ : D, (b χ : R → ℂ) =ᵐ[mR] fun z => (χ.val z : ℂ))
    (χ : D) : U 1 (b χ) = turn χ • b χ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (b χ) (residueShift_preserving 1),
    (residueShift_preserving 1).quasiMeasurePreserving.ae (hb χ),
    hb χ, Lp.coeFn_smul (turn χ) (b χ)] with z hu hshift hz hs
  change U 1 (b χ) z = _ at hu
  rw [hu, comp_apply, hshift, hs]
  change (χ.val (z + ResidueSpecs.diagonalValue 1) : ℂ) = turn χ * b χ z
  rw [AddChar.map_add_eq_mul, Circle.coe_mul, hz, mul_comm]

private theorem eigenCoeff {b : HilbertBasis D ℂ (Lp ℂ 2 mR)}
    (hb : ∀ χ : D, (b χ : R → ℂ) =ᵐ[mR] fun z => (χ.val z : ℂ))
    {f : Lp ℂ 2 mR} {lam : ℂ} (hf : U 1 f = lam • f) (χ : D) :
    lam = turn χ ∨ b.repr f χ = 0 := by
  have he := (U 1).inner_map_map (b χ) f
  rw [U_basis b hb, hf, inner_smul_left, inner_smul_right, ← b.repr_apply_apply] at he
  by_cases h : b.repr f χ = 0
  · exact Or.inr h
  left
  rw [← mul_assoc] at he
  have hm : star (turn χ) * lam = 1 := mul_right_cancel₀ h (he.trans (one_mul _).symm)
  have hu : turn χ * star (turn χ) = 1 := by
    change turn χ * (starRingEnd ℂ) (turn χ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  calc
    lam = (turn χ * star (turn χ)) * lam := by rw [hu, one_mul]
    _ = turn χ := by rw [mul_assoc, hm, mul_one]

private theorem residueEigenvalue {f : Lp ℂ 2 mR} {lam : ℂ}
    (hne : f ≠ 0) (hf : U 1 f = lam • f) :
    ∃ n : ℕ, 0 < n ∧ lam ^ n = 1 := by
  obtain ⟨b, hb, _, hpow⟩ := residueFourierBasis
  have hcoeff : ∃ χ, b.repr f χ ≠ 0 := by
    by_contra! hh
    apply hne
    apply b.repr.injective
    ext χ
    simpa using hh χ
  obtain ⟨χ, hχ⟩ := hcoeff
  rw [(eigenCoeff hb hf χ).resolve_right hχ]
  obtain ⟨n, hn, he⟩ := hpow χ
  exact ⟨n, hn, by simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun a : Circle => (a : ℂ)) he⟩

private theorem measurableCompletion_iff_lpMeas
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {f : Lp ℂ 2 μ} :
    f ∈ @lpMeas Ω ℂ ℂ _ _ _ G m 2 μ ↔
      Measurable[@completedField Ω m μ G] (f : Ω → ℂ) := by
  letI : MeasurableSpace Ω := m
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine ⟨fun ⟨g, hg, he⟩ => hg.measurable.eventuallyMeasurable_of_eventuallyEq he, fun h => ?_⟩
  obtain ⟨g, hg, he⟩ :=
    (CompletedLaws.measurableVersion μ G (f : Ω → ℂ)).mp h
  exact ⟨g, hg.stronglyMeasurable, he⟩

private theorem completedField_le_of_lpMeas_le
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G F : MeasurableSpace Ω} (hG : G ≤ m)
    (h : @lpMeas Ω ℂ ℂ _ _ _ G m 2 μ ≤ @lpMeas Ω ℂ ℂ _ _ _ F m 2 μ) :
    @completedField Ω m μ G ≤ @completedField Ω m μ F := by
  letI : MeasurableSpace Ω := m
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hA
  suffices hBC : MeasurableSet[completedField μ F] B from
    EventuallyMeasurableSet.congr hBC hAB
  let f := indicatorConstLp 2 (hG B hB) (measure_ne_top μ B) (1 : ℂ)
  have hf : f ∈ lpMeas ℂ ℂ F 2 μ :=
    h (mem_lpMeas_indicatorConstLp hG hB (measure_ne_top μ B))
  have hfi : Measurable[completedField μ F] (B.indicator fun _ => (1 : ℂ)) :=
    EventuallyMeasurable.congr (measurableCompletion_iff_lpMeas.mp hf)
      (indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))).symm
  convert hfi (measurableSet_singleton (1 : ℂ)) using 1
  ext x
  by_cases hx : x ∈ B <;> simp [hx]

theorem residueFactor : residueFactorStatement := by
  classical
  intro G hG
  letI : MeasurableSpace R := MeasurableSpace.pi
  letI : Fact (G ≤ (inferInstance : MeasurableSpace R)) := ⟨hG⟩
  intro hinv
  let A := @completedField R MeasurableSpace.pi mR G
  letI : MeasurableSpace R := MeasurableSpace.pi
  let P := @lpMeas R ℂ ℂ _ _ _ G MeasurableSpace.pi 2 mR
  letI : P.HasOrthogonalProjection := inferInstanceAs
    ((@lpMeas R ℂ ℂ _ _ _ G MeasurableSpace.pi 2 mR).HasOrthogonalProjection)
  change MeasurableSpace.comap (residueShift 1) A = A at hinv
  let H : Subgroup Character :=
    { carrier := {χ | Continuous χ ∧ Measurable[A] χ}
      one_mem' := ⟨continuous_const, measurable_const⟩
      mul_mem' := fun hx hy => ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩
      inv_mem' := fun {χ} hx => by
        have he : (χ⁻¹ : Character) = fun z => (χ z)⁻¹ := funext χ.inv_apply'
        change Continuous (⇑(χ⁻¹) : R → Circle) ∧ Measurable[A] (χ⁻¹ : Character)
        rw [he]
        exact ⟨hx.1.inv, hx.2.inv⟩ }
  have hforward : Measurable[A, A] (residueShift 1) := measurable_iff_comap_le.mpr hinv.le
  have hback : Measurable[A, A] (residueShift (-1)) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (residueShift (-1)) A ≤ A
    conv_lhs => rw [← hinv]
    rw [MeasurableSpace.comap_comp, residueShift_inverse, MeasurableSpace.comap_id]
  have hU (h : ℤ) (hh : Measurable[A, A] (residueShift h))
      {f : Lp ℂ 2 mR} (hf : f ∈ P) : U h f ∈ P := by
    apply (measurableCompletion_iff_lpMeas (G := G)).mpr
    exact EventuallyMeasurable.congr ((measurableCompletion_iff_lpMeas (G := G)).mp hf |>.comp hh)
      (Lp.coeFn_compMeasurePreserving f (residueShift_preserving h))
  -- Both directions of the shift preserve the factor subspace.
  have hcomm (f : Lp ℂ 2 mR) : P.starProjection (U 1 f) = U 1 (P.starProjection f) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hU 1 hforward (P.starProjection_apply_mem f))
    intro g hg
    have hg' := hU (-1) hback hg
    have hinverse : U 1 (U (-1) g) = g := by simpa using U_inverse (-1) g
    nth_rewrite 1 [← hinverse]
    rw [← map_sub, LinearIsometry.inner_map_map]
    exact P.starProjection_inner_eq_zero f _ hg'
  obtain ⟨b, hb, hinj, _⟩ := residueFourierBasis
  have hretain (χ : D) : b χ ∈ P ↔ χ.val ∈ H := by
    rw [measurableCompletion_iff_lpMeas (G := G)]
    change Measurable[A] (b χ : R → ℂ) ↔ Continuous χ.val ∧ Measurable[A] χ.val
    have hme : Measurable[A] (b χ : R → ℂ) ↔ Measurable[A] (fun z => (χ.val z : ℂ)) :=
      ⟨fun h => EventuallyMeasurable.congr h (hb χ).symm,
        fun h => EventuallyMeasurable.congr h (hb χ)⟩
    rw [hme, and_iff_right χ.prop]
    exact ⟨fun h => h.subtype_mk, fun h => measurable_subtype_coe.comp h⟩
  have hdiag (χ : D) : P.starProjection (b χ) = if χ.val ∈ H then b χ else 0 := by
    split_ifs with h
    · exact P.starProjection_eq_self_iff.mpr ((hretain χ).mpr h)
    let p := P.starProjection (b χ)
    have hp : U 1 p = turn χ • p := by rw [← hcomm, U_basis b hb, map_smul]
    have hline : p = b.repr p χ • b χ := by
      apply b.repr.injective
      ext ψ
      by_cases he : ψ = χ
      · subst ψ
        simp [map_smul, b.repr_self, lp.single_apply]
      have hm := (eigenCoeff hb hp ψ).resolve_left (by
        intro heq
        apply he
        symm
        exact hinj (Subtype.ext heq))
      simp [hm, map_smul, b.repr_self, lp.single_apply, he]
    by_contra hn
    have hc : b.repr p χ ≠ 0 := fun hzero => hn (by simpa [hzero] using hline)
    have hmem : b χ ∈ P := by
      have eh : (b.repr p χ)⁻¹ • p = b χ := by
        nth_rewrite 2 [hline]
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [← eh]
      exact P.smul_mem _ (P.starProjection_apply_mem (b χ))
    exact h ((hretain χ).mp hmem)
  refine ⟨H, fun _ => Iff.rfl, ?_, ?_⟩
  · let B := MeasurableSpace.comap (characterMap H) inferInstance
    letI : MeasurableSpace R := MeasurableSpace.pi
    have hbM : Measurable (characterMap H) :=
      Measurable.of_eval fun χ => χ.prop.1.measurable
    have hB : B ≤ (inferInstance : MeasurableSpace R) := measurable_iff_comap_le.mp hbM
    letI : Fact (B ≤ (inferInstance : MeasurableSpace R)) := ⟨hB⟩
    apply le_antisymm
    · apply completedField_le_of_lpMeas_le hG
      intro f hf
      let Q := @lpMeas R ℂ ℂ _ _ _ B MeasurableSpace.pi 2 mR
      have hs := P.starProjection.hasSum (b.hasSum_repr f)
      rw [P.starProjection_eq_self_iff.mpr hf] at hs
      exact (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace Q)).isClosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => by
        apply Q.sum_mem
        intro χ hχ
        rw [map_smul, hdiag]
        apply Q.smul_mem
        split_ifs with hχ'
        · apply measurableCompletion_iff_lpMeas.mpr
          have hχB : Measurable[B] (χ.val : R → Circle) :=
            (measurable_pi_apply (⟨χ.val, hχ'⟩ : H)).comp
              (show Measurable[B] (characterMap H) from measurable_iff_comap_le.mpr le_rfl)
          exact (measurable_subtype_coe.comp hχB).eventuallyMeasurable_of_eventuallyEq (hb χ)
        · exact Q.zero_mem)
    · intro s hs
      obtain ⟨t, ht, hst⟩ := hs
      have ha : Measurable[A] (characterMap H) :=
        @Measurable.of_eval R H (fun _ => Circle) A _ _ (fun χ : H => χ.prop.2)
      have hBA : B ≤ A := (@measurable_iff_comap_le R (H → Circle) A _ (characterMap H)).mp ha
      exact EventuallyMeasurableSet.congr (hBA t ht) hst
  · intro χ hχ f hf
    have heq : f = b ⟨χ, hχ⟩ := Lp.ext (hf.trans (hb ⟨χ, hχ⟩).symm)
    rw [heq]
    exact hdiag ⟨χ, hχ⟩

open private conditionalLaw_iff_rectangles from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
open private observed_all observed_shift measurableFiniteProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private completed_mono completed_idem conditionalLaw_map map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private finiteRate_le_processEntropy entropyRate_nonneg from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private translate measurePreserving_translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private comapCompleted prevShift shiftPrev lift_complete reflect_lift lift_kernel
  liftField preimage_lift from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields

private theorem completedComap_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g) :
    completedField μ (MeasurableSpace.comap f inferInstance) =
      completedField μ (MeasurableSpace.comap g inferInstance) := by
  apply le_antisymm
  · rintro s ⟨_, ⟨t, ht, rfl⟩, hs⟩
    exact ⟨g ⁻¹' t, ⟨t, ht, rfl⟩, hs.trans (h.preimage t)⟩
  · rintro s ⟨_, ⟨t, ht, rfl⟩, hs⟩
    exact ⟨f ⁻¹' t, ⟨t, ht, rfl⟩, hs.trans (h.symm.preimage t)⟩

private theorem completedComap_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {f : α → β} {g : α → γ}
    (h : Measurable[completedField μ (MeasurableSpace.comap g inferInstance)] f) :
    completedField μ (MeasurableSpace.comap f inferInstance) ≤
      completedField μ (MeasurableSpace.comap g inferInstance) :=
  (completed_mono h.comap_le).trans (completed_idem _ _).le

private def residuePath (z : R) : Path R := fun i => residueShift i z

private theorem residuePath_measurable : Measurable residuePath :=
  Measurable.of_eval fun i => (residueShift_preserving i).measurable

private theorem residuePath_shift : shift ∘ residuePath = residuePath ∘ residueShift 1 := by
  funext z i
  change z + ((i + 1 : ℤ) : R) = z + (1 : ℤ) + (i : ℤ)
  simp [add_assoc, add_comm (i : R)]

private theorem residuePath_zero (z : R) : residuePath z 0 = z := by
  change z + ((0 : ℤ) : R) = z
  simp

private theorem residueKernelPath_measurable {E : Type*} [MeasurableSpace E]
    {k : R → ProbabilityMeasure E} (hk : Measurable k) :
    Measurable (fun z : R => fun h : ℤ => k (residueShift h z)) :=
  Measurable.of_eval fun h => hk.comp (residueShift_preserving h).measurable

private theorem residueJoint_preserving {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    {k : R → ProbabilityMeasure E} {joint : ProbabilityMeasure (R × Path E)}
    (h : ModelSpec.isResidueModelJoint k joint) :
    MeasurePreserving (Prod.map (residueShift 1) (shift (E := E))) joint.toMeasure joint.toMeasure := by
  classical
  let Jm := joint.toMeasure
  let K : R → Path (ProbabilityMeasure E) := fun z i => k (residueShift i z)
  let V := Prod.map (residueShift 1) (shift (E := E))
  have hmV : Measurable V :=
    (residueShift_preserving 1).measurable.prodMap ShiftLimits.measurable_shift
  have hfst : Jm.map Prod.fst = mR := h.2.1
  have hk := residueKernelPath_measurable h.1
  have hr (J : Finset ℤ) (a : Set R) (s : Set (J → E))
      (ha : MeasurableSet a) (hs : MeasurableSet s) :
      Jm (a ×ˢ ((Finset.restrict J : Path E → J → E) ⁻¹' s)) =
        ∫⁻ z in a, (finiteKernelProduct K J z : Measure _) s ∂mR := by
    rw [← hfst]
    exact (conditionalLaw_iff_rectangles Jm (f := (Finset.restrict J : Path E → J → E))
      (measurableFiniteProduct hk J)).mp
      (h.2.2 J) a s ha hs
  refine ⟨hmV, ?_⟩
  let C := {s : Set R | MeasurableSet s}
  let D := measurableCylinders (fun _ : ℤ => E)
  refine ext_of_generate_finite (Set.image2 (· ×ˢ ·) C D) ?_
    (isPiSystem_measurableSet.prod isPiSystem_measurableCylinders) ?_
    (by rw [Measure.map_apply hmV MeasurableSet.univ, Set.preimage_univ])
  · exact (generateFrom_eq_prod generateFrom_measurableSet
      generateFrom_measurableCylinders isCountablySpanning_measurableSet
      (⟨fun _ => Set.univ, fun _ => by
        exact (mem_measurableCylinders _).2
          ⟨∅, Set.univ, .univ, (cylinder_univ _).symm⟩,
        Set.iUnion_const _⟩ : IsCountablySpanning D)).symm
  rintro _ ⟨a, ha, v, hv, rfl⟩
  obtain ⟨J, s, hs, rfl⟩ := (mem_measurableCylinders v).1 hv
  change MeasurableSet a at ha
  -- Moving a finite cylinder by one reindexes its product kernel.
  let J' := J.map (Equiv.addRight (1 : ℤ)).toEmbedding
  let e : J ≃ J' := J.equivMap _
  let p : (J' → E) ≃ᵐ (J → E) := MeasurableEquiv.piCongrLeft (fun _ : J => E) e.symm
  have hV : V ⁻¹' (a ×ˢ cylinder J s) =
      (residueShift 1 ⁻¹' a) ×ˢ ((J'.restrict : Path E → J' → E) ⁻¹'
        ((p : (J' → E) → (J → E)) ⁻¹' s)) := by
    ext x
    change (residueShift 1 x.1 ∈ a ∧ J.restrict (shift x.2) ∈ s) ↔
      (residueShift 1 x.1 ∈ a ∧ p (J'.restrict x.2) ∈ s)
    have hp : J.restrict (shift x.2) = p (J'.restrict x.2) := by
      funext i
      rw [show (p (J'.restrict x.2)) i = (J'.restrict x.2) (e i) from by
        simpa only [p, Equiv.symm_apply_apply] using
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => E)
            e.symm (J'.restrict x.2) (e i)]
      rfl
    rw [hp]
  change Measure.map V Jm (a ×ˢ cylinder J s) = Jm (a ×ˢ cylinder J s)
  rw [Measure.map_apply hmV (show MeasurableSet (a ×ˢ cylinder J s) from
      ha.prod ((Finset.measurable_restrict J) hs)), hV,
    hr J' _ _ ((residueShift_preserving 1).measurable ha) (p.measurable hs)]
  change _ = Jm (a ×ˢ ((J.restrict : Path E → J → E) ⁻¹' s))
  rw [hr J a s ha hs]
  have hprod (z : R) : (finiteKernelProduct K J' z : Measure _) (p ⁻¹' s) =
      (finiteKernelProduct K J (residueShift 1 z) : Measure _) s := by
    rw [← Measure.map_apply p.measurable hs]
    congr 1
    change (Measure.pi (fun i : J' => (K z i : Measure E))).map p =
      Measure.pi (fun i : J => (K (residueShift 1 z) i : Measure E))
    have hK (i : J') : K z i = K (residueShift 1 z) (e.symm i) := by
      have hi : (i : ℤ) = (e.symm i : ℤ) + 1 := by
        have ht := congrArg Subtype.val (e.apply_symm_apply i)
        exact ht.symm
      change k (residueShift (i : ℤ) z) = k (residueShift (e.symm i : ℤ) (residueShift 1 z))
      rw [hi]
      exact congrArg k (congrFun (congrFun residuePath_shift z) (e.symm i : ℤ))
    simp_rw [hK]
    exact Measure.pi_map_piCongrLeft (β := fun _ : J => E) e.symm
      (fun i : J => (K (residueShift 1 z) i : Measure E))
  simp_rw [hprod]
  exact (residueShift_preserving 1).setLIntegral_comp_preimage ha
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurableFiniteProduct hk J)))

private theorem measurableComap_of_shift {E : Type*} [MeasurableSpace E] {μ : Measure (Path E)}
    (hT : MeasurePreserving (shift : Path E → Path E) μ μ) (G : MeasurableSpace (Path E)) :
    (@completedField (Path E) MeasurableSpace.pi μ G).comap shift =
      @completedField (Path E) MeasurableSpace.pi μ (G.comap shift) := by
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  let V : Path E → Path E := translate (-1)
  have hV : Measurable V := Measurable.of_eval fun i => measurable_pi_apply (i + (-1))
  let e : Path E ≃ᵐ Path E := ⟨⟨shift, V, prevShift, shiftPrev⟩, hT.measurable, hV⟩
  have hp : MeasurePreserving V μ μ := MeasurePreserving.symm e hT
  exact comapCompleted hT.quasiMeasurePreserving hp.quasiMeasurePreserving prevShift shiftPrev G

theorem residueModelPinsker : residueModelPinskerStatement := by
  intro E _ _ k joint hj
  let J := joint.toMeasure
  let K : R → Path (ProbabilityMeasure E) := fun z h => k (residueShift h z)
  let law := ModelSpec.observationLaw joint
  let μ := (law : Measure (Path E))
  have hJ := residueJoint_preserving hj
  have hK := residueKernelPath_measurable hj.1
  have hFst : MeasurePreserving (Prod.fst : R × Path E → R) J mR :=
    ⟨measurable_fst, hj.2.1⟩
  have hSnd : MeasurePreserving (Prod.snd : R × Path E → Path E) J μ :=
    ⟨measurable_snd, rfl⟩
  have hKshift : K ∘ residueShift 1 = shift ∘ K := by
    funext z i
    exact congrArg k (congrFun (congrFun residuePath_shift z) i).symm
  let B : R × Path E → Path R := residuePath ∘ Prod.fst
  have hB : Measurable B := residuePath_measurable.comp measurable_fst
  have hBraw : MeasurableSpace.comap B inferInstance =
      MeasurableSpace.comap (Prod.fst : R × Path E → R) inferInstance := by
    apply le_antisymm
    · rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono residuePath_measurable.comap_le
    · have heq : (Prod.fst : R × Path E → R) = (fun b : Path R => b 0) ∘ B :=
        funext fun x => (residuePath_zero x.1).symm
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (0 : ℤ)).comap_le
  have hB0 : processEntropy (joint.map B) = 0 := by
    have heq : joint.map B = ProbabilityMeasure.map (⟨mR, inferInstance⟩ : ProbabilityMeasure R) residuePath := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map B J = Measure.map residuePath mR
      rw [← hFst.map_eq, Measure.map_map residuePath_measurable measurable_fst]
    rw [heq]
    exact EntropyRates.residueRateZero.2
  have hBS : Stationary (joint.map (fun x => pairPaths (B x) x.2)) := by
    let C : R × Path E → Path (R × E) := fun x => pairPaths (B x) x.2
    have hmC : Measurable C := ShiftLimits.measurable_pairPaths.comp (hB.prodMk measurable_snd)
    change (joint.map C).map shift = joint.map C
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map shift (Measure.map C J) = Measure.map C J
    rw [Measure.map_map ShiftLimits.measurable_shift hmC]
    have hc : (shift : Path (R × E) → _) ∘ C =
        C ∘ Prod.map (residueShift 1) (shift (E := E)) := by
      funext x i
      exact Prod.ext (congrFun (congrFun residuePath_shift x.1) i) rfl
    rw [hc, ← Measure.map_map hmC hJ.measurable, hJ.map_eq]
  have hprod : RecoveryBridgeSpecs.RealizationProduct J B Prod.snd (K ∘ Prod.fst) := by
    have hG : observedField J B Set.univ =
        completedField J (MeasurableSpace.comap (Prod.fst : R × Path E → R) inferInstance) := by
      rw [observed_all, hBraw]
    unfold RecoveryBridgeSpecs.RealizationProduct
    rw [hG]
    refine ⟨?_, hj.2.2⟩
    intro i
    let I : Finset ℤ := {i}
    let j : I := ⟨i, Finset.mem_singleton_self i⟩
    have hc := conditionalLaw_map (hj.2.2 I) (measurable_pi_apply (X := fun _ : I => E) j)
    have hp : (fun x : R × Path E =>
        (finiteKernelProduct (K ∘ Prod.fst) I x).map (Function.eval j)) =
        (fun x => K x.1 i) := by
      funext x
      apply ProbabilityMeasure.toMeasure_injective
      exact (measurePreserving_eval (fun l : I => (K x.1 l : Measure E)) j).map_eq
    change IsConditionalLaw J _ (fun x : R × Path E => x.2 i)
      (fun x : R × Path E => (finiteKernelProduct (K ∘ Prod.fst) I x).map (Function.eval j)) at hc
    rwa [hp] at hc
  obtain ⟨l, hl, hlrec, _⟩ :=
    KernelFields.realizedRecovery joint B Prod.snd hB measurable_snd hBS hB0 _ hprod
  let G := MeasurableSpace.comap K inferInstance
  letI : MeasurableSpace R := MeasurableSpace.pi
  have hG : G ≤ MeasurableSpace.pi := hK.comap_le
  have hI : MeasurableSpace.comap (residueShift 1) (completedField mR G) = completedField mR G := by
    rw [comapCompleted (residueShift_preserving 1).quasiMeasurePreserving
      (residueShift_preserving (-1)).quasiMeasurePreserving
      (by intro z; simpa using congrFun (residueShift_inverse (-1)) z)
      (congrFun (residueShift_inverse 1)), MeasurableSpace.comap_comp, hKshift]
    change completedField mR (MeasurableSpace.comap (shift ∘ K) inferInstance) = _
    have hs := observed_shift mR K
    rwa [observed_all, observed_all] at hs
  obtain ⟨H, hH, hfield, _⟩ := residueFactor G hG hI
  have hcont (χ : H) : Continuous χ.val := ((hH χ.val).mp χ.prop).1
  have hcount : Countable H := by
    letI : Countable D := residueCharacterData.1
    exact Function.Injective.countable (f := fun χ : H => (⟨χ.val, hcont χ⟩ : D))
      (fun _ _ h => Subtype.ext (congrArg (fun c : D => c.val) h))
  letI : Countable H := hcount
  have hmC : Measurable (characterMap H) := Measurable.of_eval fun χ => (hcont χ).measurable
  have hdep : Measurable[completedField mR G] (characterMap H) := by
    rw [hfield]
    exact (measurable_iff_comap_le.mpr le_rfl).eventuallyMeasurable
  obtain ⟨g, hg, hCg⟩ := (CompletedLaws.factorization mR K (characterMap H)).mp hdep
  have hlm : Measurable l := Measurable.of_eval fun j =>
    (hlrec.1 j).mono ((Measurable.of_eval fun i : {i : ℤ // i < j} =>
      measurable_pi_apply (i : ℤ)).comap_le) le_rfl
  let F := g ∘ l
  have hFm : Measurable F := hg.comp hlm
  have hFc : (F ∘ Prod.snd : R × Path E → _) =ᵐ[J] characterMap H ∘ Prod.fst := by
    filter_upwards [hl, hFst.quasiMeasurePreserving.ae hCg] with x hx hy
    exact (congrArg g hx).symm.trans hy.symm
  have hFp : MeasurePreserving F μ (Measure.map (characterMap H) mR) := by
    refine ⟨hFm, ?_⟩
    calc
      Measure.map F μ = Measure.map (F ∘ Prod.snd) J :=
        hSnd.map_eq ▸ Measure.map_map hFm measurable_snd
      _ = Measure.map (characterMap H ∘ Prod.fst) J := Measure.map_congr hFc
      _ = Measure.map (characterMap H) mR :=
        (Measure.map_map hmC measurable_fst).symm.trans (congrArg _ hFst.map_eq)
  have hcomm : characterMap H ∘ residueShift 1 = rotation H ∘ characterMap H := by
    funext z χ
    change χ.val (z + ResidueSpecs.diagonalValue 1) = _
    rw [AddChar.map_add_eq_mul, mul_comm]
    rfl
  have hrot : Measurable (rotation H) := Measurable.of_eval fun χ =>
    measurable_const.mul (measurable_pi_apply χ)
  have hFe : F ∘ shift =ᵐ[μ] rotation H ∘ F := by
    change ∀ᵐ x ∂μ, (F ∘ shift) x = (rotation H ∘ F) x
    rw [← hSnd.map_eq, ae_map_iff hSnd.measurable.aemeasurable
      (measurableSet_eq_fun (hFm.comp ShiftLimits.measurable_shift) (hrot.comp hFm))]
    filter_upwards [hFc, hJ.quasiMeasurePreserving.ae hFc] with x hx htx
    exact htx.trans ((congrFun hcomm x.1).trans (congrArg (rotation H) hx.symm))
  have hPin : IsPinskerField law inferInstance (kernelField μ l) := hlrec.2.2.2.2.1
  have hEq : kernelField μ l = completedField μ (MeasurableSpace.comap F inferInstance) := by
    apply le_antisymm
    · intro s hs
      have hh := preimage_lift hSnd hs
      have hLift : liftField J Prod.snd (kernelField μ l) =
          completedField J (MeasurableSpace.comap (F ∘ Prod.snd) inferInstance) := by
        calc
          _ = kernelField J (K ∘ Prod.fst) := lift_kernel hSnd hl
          _ = liftField J Prod.fst G := by rw [kernelField, observed_all, liftField,
            MeasurableSpace.comap_comp]
          _ = liftField J Prod.fst (completedField mR G) := (lift_complete hFst G).symm
          _ = liftField J Prod.fst (completedField mR (MeasurableSpace.comap (characterMap H)
              inferInstance)) := congrArg (liftField J Prod.fst) hfield
          _ = liftField J Prod.fst (MeasurableSpace.comap (characterMap H) inferInstance) :=
            lift_complete hFst _
          _ = _ := by rw [liftField, MeasurableSpace.comap_comp, completedComap_congr hFc]
      change MeasurableSet[liftField J Prod.snd (kernelField μ l)] (Prod.snd ⁻¹' s) at hh
      rw [hLift] at hh
      have hs0 : NullMeasurableSet s μ := by
        rw [kernelField, observed_all] at hs
        exact (completed_mono hlm.comap_le) s hs
      exact reflect_lift hSnd (hFm.comap_le.trans le_eventuallyMeasurableSpace)
        hs0 (by
          change MeasurableSet[completedField J
            ((MeasurableSpace.comap F inferInstance).comap Prod.snd)] (Prod.snd ⁻¹' s)
          rwa [MeasurableSpace.comap_comp])
    · rw [kernelField, observed_all]
      exact completed_mono (by
        rw [show F = g ∘ l from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hg.comap_le)
  exact ⟨H, F, hcont, hFm, hFp, hFe, hFc, hEq ▸ hPin, hfield⟩

theorem modelPinsker : modelPinskerStatement := by
  intro E _ _ law hm he
  obtain ⟨k, joint, hj, hjlaw⟩ := residueRepresentation law hm he
  have h := residueModelPinsker k joint hj
  dsimp only at h
  rw [hjlaw] at h
  obtain ⟨H, F, hF⟩ := h
  exact ⟨k, joint, H, F, hj, hjlaw, hF⟩

private theorem negativeReturnTimes (u : Circle) :
    ∃ j : ℕ → ℤ, (∀ n, j n < 0) ∧ Tendsto (fun n => u ^ j n) atTop (𝓝 1) := by
  obtain ⟨a, e, he, ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => u ^ n)
  refine ⟨fun n => (e n : ℤ) - (e (n + 1) : ℤ), fun n => by
    exact sub_neg.mpr (by exact_mod_cast he (Nat.lt_succ_self n)), ?_⟩
  have h := ht.div' (ht.comp (tendsto_add_atTop_nat 1))
  rw [div_self'] at h
  simpa only [comp_apply, zpow_sub, zpow_natCast, div_eq_mul_inv] using h

private theorem zeroRateOfPastRecovery {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] [Nonempty A] (μ : ProcessLaw A)
    (hμ : Stationary μ) (j : ℕ → ℤ) (hj : ∀ n, j n < 0)
    (h : ∀ᵐ x ∂(μ : Measure (Path A)), ∀ᶠ n in atTop, x (j n) = x 0) :
    entropyRate μ = 0 := by
  classical
  let G := ShiftLimits.PastRateSpec.pastField (A := A)
  letI : MeasurableSpace (Path A) := MeasurableSpace.pi
  have hG : G ≤ (inferInstance : MeasurableSpace (Path A)) :=
    iSup_le fun i => (measurable_pi_apply (i : ℤ)).comap_le
  let S (a : A) : Set (Path A) := {x | ∀ᶠ n in atTop, x (j n) = a}
  have hS (a : A) : MeasurableSet[G] (S a) := by
    have heq : S a = ⋃ n : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ n, {x | x (j m) = a} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter, eventually_atTop]
    rw [heq]
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iInter
    intro _
    exact (measurable_iff_comap_le.mpr (le_iSup
      (fun i : {i : ℤ // i < 0} => MeasurableSpace.comap
        (fun x : Path A => x i) ‹MeasurableSpace A›) ⟨j m, hj m⟩)
      (measurableSet_singleton a))
  let r (x : Path A) : A :=
    if hx : ∃ a, x ∈ S a then hx.choose else Classical.choice ‹Nonempty A›
  have hre (x : Path A) {a : A} (ha : x ∈ S a) : r x = a := by
    let hx : ∃ a, x ∈ S a := ⟨a, ha⟩
    dsimp only [r]
    rw [dite_eq_left hx]
    have he : ∀ᶠ n in atTop, x (j n) = hx.choose := hx.choose_spec
    exact ((he.and ha).exists).elim fun _ hpair => hpair.1.symm.trans hpair.2
  have hr : Measurable[G] r := by
    refine @measurable_to_countable' A (Path A) _ _ G r (fun a => ?_)
    have heq : r ⁻¹' {a} = S a ∪
        ((⋃ a' : A, S a')ᶜ ∩ {x | (Classical.choice ‹Nonempty A› : A) = a}) := by
      ext x
      by_cases hx : ∃ a', x ∈ S a'
      · obtain ⟨b, hb⟩ := hx
        constructor
        · intro ha
          have he : b = a := (hre x hb).symm.trans ha
          exact Or.inl (he ▸ hb)
        · intro ha
          rcases ha with ha | ⟨hc, _⟩
          · exact hre x ha
          · exact (hc (mem_iUnion.mpr ⟨b, hb⟩)).elim
      · have hn : ∀ a, x ∉ S a := not_exists.mp hx
        simp [r, hn]
    rw [heq]
    exact (hS a).union ((MeasurableSet.iUnion hS).compl.inter
      (MeasurableSet.const ((Classical.choice ‹Nonempty A› : A) = a)))
  change ShiftLimits.EntropySpec.entropyRate μ = 0
  rw [ShiftLimits.entropyRateEqPast μ hμ]
  exact (ComplexShiftLimits.EntropyFacts.zeroIffRecoverable (μ : Measure (Path A))
    hG (measurable_pi_apply 0)).mpr ⟨r, hr, h.mono fun x hx => hre x hx⟩

private theorem circleRotationEntropy (ν : ProcessLaw Circle) (hν : Stationary ν)
    (u : Circle) (he : ∀ᵐ x ∂(ν : Measure (Path Circle)), ∀ i : ℤ, x i = u ^ i * x 0) :
    processEntropy ν = 0 := by
  apply ShiftLimits.processEntropyFinePartitionsZero ν hν
  intro δ hδ
  obtain ⟨n, q, hq, hnull, hmesh⟩ := ShiftLimits.fineNullPartition (marginal 0 ν) hδ
  refine ⟨n, q, hq, hnull, hmesh, ?_⟩
  letI : Nonempty (Fin n) := ⟨q 1⟩
  -- Off the cell boundaries the present label is the eventual label at return times.
  obtain ⟨j, hj, ht⟩ := negativeReturnTimes u
  apply zeroRateOfPastRecovery _ (ShiftLimits.stationary_symbolCoding hν hq) j hj
  let μ : Measure (Path Circle) := ν
  have hevt (i : Fin n) : ∀ᵐ x ∂μ, x 0 ∉ frontier (q ⁻¹' {i}) := by
    have hzero := hnull i
    change Measure.map (fun x : Path Circle => x 0) μ (frontier (q ⁻¹' {i})) = 0 at hzero
    rw [Measure.map_apply (measurable_pi_apply 0) isClosed_frontier.measurableSet] at hzero
    apply ae_iff.mpr
    have hs : {x : Path Circle | ¬ x 0 ∉ frontier (q ⁻¹' {i})} =
        (fun x : Path Circle => x 0) ⁻¹' frontier (q ⁻¹' {i}) := by
      ext x
      simp
    rw [hs]
    exact hzero
  have hlim : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, q (x (j n)) = q (x 0) := by
    filter_upwards [he, ae_all_iff.mpr hevt] with x hx hfront
    have hmem : x 0 ∈ interior (q ⁻¹' {q (x 0)}) :=
      (mem_interior_iff_notMem_frontier (by rfl)).mpr (hfront _)
    have hh : Tendsto (fun n => x (j n)) atTop (𝓝 (x 0)) := by
      have hp : (fun n => x (j n)) = fun n => u ^ j n * x 0 := funext fun n => hx (j n)
      rw [hp]
      simpa only [one_mul] using ht.mul (tendsto_const_nhds (x := x 0))
    exact hh.eventually (mem_of_superset (IsOpen.mem_nhds isOpen_interior hmem) interior_subset)
  have hset : MeasurableSet {x : Path (Fin n) | ∀ᶠ n in atTop, x (j n) = x 0} := by
    have heq : {x : Path (Fin n) | ∀ᶠ n in atTop, x (j n) = x 0} =
        ⋃ N : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ N, {x : Path (Fin n) | x (j m) = x 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply (j m))
        (measurable_pi_apply 0)
  exact (ae_map_iff (ShiftLimits.measurable_symbolCoding hq).aemeasurable hset).mpr hlim

private def circleOf (c : ℝ) (w : ℂ) : Circle :=
  if h : ‖(c : ℂ)⁻¹ * w‖ = 1 then ⟨(c : ℂ)⁻¹ * w, mem_sphere_zero_iff_norm.mpr h⟩ else 1

private theorem measurable_circleOf (c : ℝ) : Measurable (circleOf c) := by
  have hm : Measurable (fun w : ℂ => (c : ℂ)⁻¹ * w) := measurable_const.mul measurable_id
  let A : Set ℂ := {w | ‖(c : ℂ)⁻¹ * w‖ = 1}
  have ha : MeasurableSet A := measurableSet_eq_fun hm.norm measurable_const
  let F : A → Circle := fun w => ⟨(c : ℂ)⁻¹ * w.val, mem_sphere_zero_iff_norm.mpr w.prop⟩
  have hF : Measurable F := (hm.comp measurable_subtype_coe).subtype_mk
  have hd : (fun w => if hw : w ∈ A then F ⟨w, hw⟩ else (1 : Circle)) = circleOf c := rfl
  rw [← hd]
  exact Measurable.dite hF measurable_const ha

theorem eigenfunctionZeroEntropy : eigenfunctionZeroEntropyStatement := by
  intro E _ law he lam f hf hfe
  classical
  let μ : Measure (Path E) := law
  have hT : MeasurePreserving (shift : Path E → Path E) μ μ := he.toMeasurePreserving
  have hstat : Stationary law := (ShiftLimits.stationary_iff_measurePreserving law).mpr hT
  obtain ⟨hu, c, hc, hfc⟩ := constantEigenfunctionModulus μ shift he lam f hf hfe
  let u : Circle := ⟨lam, mem_sphere_zero_iff_norm.mpr hu⟩
  let f₀ : Path E → ℂ := (Lp.aestronglyMeasurable f).aemeasurable.mk f
  have hf₀ : Measurable f₀ := (Lp.aestronglyMeasurable f).aemeasurable.measurable_mk
  have hff₀ : (f : Path E → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).aemeasurable.ae_eq_mk
  let F := circleOf c ∘ f₀
  have hFm : Measurable F := (measurable_circleOf c).comp hf₀
  have hnorm : (f : Path E → ℂ) =ᵐ[μ] fun x => (c : ℂ) * (F x : ℂ) := by
    filter_upwards [hff₀, hfc] with x hx hn
    have hh : ‖(c : ℂ)⁻¹ * f₀ x‖ = 1 := by
      rw [← hx, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, hn]
      exact inv_mul_cancel₀ hc.ne'
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change f x = (c : ℂ) * (circleOf c (f₀ x) : ℂ)
    rw [hx, circleOf, dite_eq_left hh, ← mul_assoc, mul_inv_cancel₀ hc', one_mul]
  have hFe : ∀ᵐ x ∂μ, F (shift x) = u * F x := by
    filter_upwards [hnorm, hT.quasiMeasurePreserving.ae hnorm, hfe] with x hx htx heig
    apply Circle.coe_injective
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    apply mul_left_cancel₀ hc'
    rw [← htx, heig, hx, Circle.coe_mul, ← mul_assoc, mul_comm lam, mul_assoc]
  let G := MeasurableSpace.comap F inferInstance
  letI : MeasurableSpace (Path E) := MeasurableSpace.pi
  have hfield : completedField μ (MeasurableSpace.comap (f : Path E → ℂ) inferInstance) =
      completedField μ G := by
    apply le_antisymm
    · exact completedComap_le
        ((measurable_const.mul measurable_subtype_coe).comp
          (measurable_iff_comap_le.mpr le_rfl) |>.eventuallyMeasurable |>.congr hnorm)
    · apply completedComap_le
      exact EventuallyMeasurable.congr
        (((measurable_circleOf c).comp (measurable_iff_comap_le.mpr le_rfl)).eventuallyMeasurable)
        (hff₀.symm.fun_comp _)
  change IsZeroEntropyFactor law inferInstance
    (completedField μ (MeasurableSpace.comap (f : Path E → ℂ) inferInstance))
  rw [hfield]
  have hsmall : completedField μ G ≤ completedField μ (inferInstance : MeasurableSpace (Path E)) :=
    completed_mono hFm.comap_le
  refine ⟨hsmall, hsmall, completed_idem μ G, ?_, ?_⟩
  · rw [measurableComap_of_shift hT G]
    change completedField μ ((MeasurableSpace.comap F inferInstance).comap shift) =
      completedField μ (MeasurableSpace.comap F inferInstance)
    rw [MeasurableSpace.comap_comp]
    have he : F ∘ shift =ᵐ[μ] (MeasurableEquiv.mulLeft u) ∘ F := hFe
    rw [completedComap_congr he, ← MeasurableSpace.comap_comp,
      (MeasurableEquiv.mulLeft u).measurableEmbedding.comap_eq]
  let Y := ShiftLimits.EntropySpec.pathCoding F
  have hmY : Measurable Y := ShiftLimits.measurable_pathCoding hFm
  let ν := law.map Y
  have hν : Stationary ν := ShiftLimits.stationary_pathCoding hstat hFm
  have hor : ∀ᵐ y ∂(ν : Measure (Path Circle)), ∀ i : ℤ, y i = u ^ i * y 0 := by
    have hEq : ∀ᵐ x ∂μ, ∀ i : ℤ, Y x (i + 1) = u * Y x i := by
      apply ae_all_iff.mpr
      intro i
      have hh := (measurePreserving_translate law hstat i).quasiMeasurePreserving.ae hFe
      have hc : shift ∘ (translate i : Path E → Path E) = translate (i + 1) := by
        funext x j
        change x (j + 1 + i) = x (j + (i + 1))
        congr 1
        omega
      filter_upwards [hh] with x hx
      change F (shift (translate i x)) = _ at hx
      change F (translate (i + 1) x) = u * F (translate i x)
      rwa [← comp_apply (f := shift) (g := translate i), hc] at hx
    have hm (i : ℤ) : MeasurableSet {y : Path Circle | y (i + 1) = u * y i} :=
      measurableSet_eq_fun (measurable_pi_apply (i + 1))
        (measurable_const.mul (measurable_pi_apply i))
    have hstep (i : ℤ) : ∀ᵐ y ∂(ν : Measure (Path Circle)), y (i + 1) = u * y i :=
      (ae_map_iff (p := fun y : Path Circle => y (i + 1) = u * y i)
        hmY.aemeasurable (hm i)).mpr (hEq.mono fun x hx => hx i)
    filter_upwards [ae_all_iff.mpr hstep] with y hy
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hy, ih, zpow_add_one, mul_assoc, mul_left_comm u]
    | pred n ih =>
      have hh := hy (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih] at hh
      apply mul_left_cancel (a := u)
      rw [← hh, ← mul_assoc, mul_comm u, ← zpow_add_one, sub_add_cancel]
  have hz := circleRotationEntropy ν hν u hor
  intro b q hq
  obtain ⟨a, ha, hqa⟩ := (CompletedLaws.factorization μ F q).mp hq
  let P := ShiftLimits.EntropySpec.pathCoding q
  have hP : P =ᵐ[μ] ShiftLimits.EntropySpec.symbolCoding a ∘ Y := by
    have hh := ae_all_iff.mpr fun i : ℤ =>
      (measurePreserving_translate law hstat i).quasiMeasurePreserving.ae hqa
    filter_upwards [hh] with x hx
    exact funext hx
  have hmap : (completedLaw law).map P =
      ν.map (ShiftLimits.EntropySpec.symbolCoding a) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hP' : P =ᵐ[μ.completion] ShiftLimits.EntropySpec.symbolCoding a ∘ Y := hP
    change @Measure.map (NullMeasurableSpace (Path E) μ) (Path (Fin b.val)) _ _
      P μ.completion = Measure.map (ShiftLimits.EntropySpec.symbolCoding a) (Measure.map Y μ)
    rw [Measure.map_congr hP', map_completion μ
      ((ShiftLimits.measurable_symbolCoding ha).comp hmY),
      Measure.map_map (ShiftLimits.measurable_symbolCoding ha) hmY]
  change entropyRate ((completedLaw law).map P) = 0
  rw [hmap]
  have hle := finiteRate_le_processEntropy ν ha
  change ENNReal.ofReal (entropyRate (ν.map (ShiftLimits.EntropySpec.symbolCoding a))) ≤
    processEntropy ν at hle
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact le_antisymm hle (entropyRate_nonneg _)

theorem rootOfUnitySpectrum : rootOfUnitySpectrumStatement := by
  intro E _ _ law hm he lam heigen
  obtain ⟨f, hf, hfe⟩ := heigen
  obtain ⟨_, _, H, F, _, _, hH, hFm, hFp, hFshift, _, hpin, _⟩ := modelPinsker law hm he
  let μ : Measure (Path E) := law
  let ρ := Measure.map (characterMap H) mR
  have hμ : MeasurePreserving (shift : Path E → Path E) μ μ := he.toMeasurePreserving
  have hmF : Measurable (characterMap H) :=
    Measurable.of_eval fun χ => (hH χ).measurable
  have hr : Measurable (rotation H) := Measurable.of_eval fun χ =>
    measurable_const.mul (measurable_pi_apply χ)
  have hfield := hpin.2 _ (eigenfunctionZeroEntropy law he lam f hf hfe)
  have hmf : Measurable[completedField μ (MeasurableSpace.comap F inferInstance)]
      (f : Path E → ℂ) :=
    (measurable_iff_comap_le.mpr le_eventuallyMeasurableSpace).mono hfield le_rfl
  obtain ⟨g, hg, hfg⟩ := (CompletedLaws.factorization μ F (f : Path E → ℂ)).mp hmf
  have hmapeq : μ.map F = ρ := hFp.map_eq
  have hgLp : MemLp g 2 ρ := by
    rw [← hmapeq, memLp_map_measure_iff hg.aestronglyMeasurable hFm.aemeasurable]
    exact (Lp.memLp f).ae_eq hfg
  have hge : ∀ᵐ y ∂ρ, g (rotation H y) = lam * g y := by
    rw [← hmapeq]
    refine (ae_map_iff (p := fun y => g (rotation H y) = lam * g y) hFm.aemeasurable
      (measurableSet_eq_fun (hg.comp hr) (measurable_const.mul hg))).mpr ?_
    filter_upwards [hFshift, hfe, hfg, hμ.quasiMeasurePreserving.ae hfg] with x heq hx h₁ h₂
    change F (shift x) = rotation H (F x) at heq
    rw [← heq, ← h₂, ← h₁, hx]
  have hgne : ¬ g =ᵐ[ρ] (fun _ => 0) := by
    intro hgzero
    apply hf
    apply Lp.ext
    refine hfg.trans ?_
    have hgzero' := hFp.quasiMeasurePreserving.ae hgzero
    filter_upwards [hgzero', Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x h₁ h₂
    exact h₁.trans h₂.symm
  let gR : R → ℂ := g ∘ characterMap H
  have hmp : MeasurePreserving (characterMap H) mR ρ := ⟨hmF, rfl⟩
  have hgRLp : MemLp gR 2 mR := hgLp.comp_measurePreserving hmp
  let v := hgRLp.toLp gR
  have hve : (v : R → ℂ) =ᵐ[mR] gR := hgRLp.coeFn_toLp
  have hv : v ≠ 0 := by
    intro hv
    apply hgne
    refine (ae_map_iff (p := fun y => g y = 0) hmF.aemeasurable
      (measurableSet_eq_fun hg measurable_const)).mpr ?_
    exact hve.symm.trans (hv ▸ Lp.coeFn_zero (E := ℂ) (p := 2) (μ := mR))
  apply residueEigenvalue hv
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (residueShift_preserving 1),
    (residueShift_preserving 1).quasiMeasurePreserving.ae hve, hve,
    Lp.coeFn_smul lam v, hmp.quasiMeasurePreserving.ae hge] with z h₁ h₂ h₃ h₄ h₅
  change U 1 v z = _ at h₁
  rw [h₁, comp_apply, h₂, h₄]
  change g (characterMap H (residueShift 1 z)) = lam * v z
  have hcomm : characterMap H (residueShift 1 z) = rotation H (characterMap H z) := by
    funext χ
    change χ.val (z + ResidueSpecs.diagonalValue 1) = _
    rw [AddChar.map_add_eq_mul, mul_comm]
    rfl
  rw [hcomm, h₅, h₃]
  rfl

end
end ArithmeticShiftLaws.QuotientRotation
