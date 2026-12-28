import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ContourOperators
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.LeftRegularCalculus

noncomputable section
namespace FourVolumeAnalysis.AN09
open ExpandedFA.BanachAlgebra.ContourCalculus (Cycle cycleIntegral cycle_integrable
  cycleIntegral_congr contour_integrand_continuous selected_cycle_admissible)
universe u

abbrev leftRegular (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] :=
  Specs.FourVolumeAnalysis.AN09.leftRegular A

theorem leftRegularLaws :
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A],
  let L := leftRegular A
  Continuous L ∧ Function.Injective L ∧
  ∀ a : A, (‖L a‖ ≤ ‖a‖ ∧ ‖a‖ ≤ ‖L a‖ * ‖(1 : A)‖) ∧
    (IsUnit (L a) ↔ IsUnit a) ∧ spectrum ℂ (L a) = spectrum ℂ a ∧
    ∀ z ∈ resolventSet ℂ a, L (resolvent a z) = resolvent (L a) z := by
  intro A _ _ _ _
  let L := leftRegular A
  have applyL (a x : A) : L a x = a * x := rfl
  have units (a : A) : IsUnit (L a) ↔ IsUnit a := by
    refine ⟨fun h => ?_, fun h => h.map L⟩
    let B := (↑(h.unit⁻¹) : A →L[ℂ] A)
    have hr (x : A) : a * B x = x := DFunLike.congr_fun h.unit.val_inv x
    have hl (x : A) : B (a * x) = x := DFunLike.congr_fun h.unit.inv_val x
    have hi : Function.Injective (fun x => a * x) := Function.LeftInverse.injective hl
    have he : B 1 * a = 1 := hi (by simp only [← mul_assoc, hr, one_mul, mul_one])
    exact ⟨⟨a, B 1, hr 1, he⟩, rfl⟩
  refine ⟨(ContinuousLinearMap.mul ℂ A).continuous, ?_, ?_⟩
  · intro a b hab
    simpa only [applyL, mul_one] using (show L a 1 = L b 1 from DFunLike.congr_fun hab 1)
  intro a
  have hu (z : ℂ) : z ∈ resolventSet ℂ (L a) ↔ z ∈ resolventSet ℂ a := by
    rw [spectrum.mem_resolventSet_iff, spectrum.mem_resolventSet_iff]
    simpa only [map_sub, AlgHom.commutes] using units (algebraMap ℂ A z - a)
  refine ⟨⟨ContinuousLinearMap.opNorm_mul_apply_le ℂ A a, ?_⟩, units a,
    Set.ext fun z => not_congr (hu z), ?_⟩
  · simpa only [applyL, mul_one] using (L a).le_opNorm (1 : A)
  intro z hz
  have hz' := (hu z).mpr hz
  change L (resolvent a z) = resolvent (L a) z
  rw [spectrum.resolvent_eq hz, spectrum.resolvent_eq hz']
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  change (algebraMap ℂ (A →L[ℂ] A) z - L a) * L _ = 1
  rw [← L.commutes, ← map_sub, ← map_mul]
  exact (congrArg L hz.unit.val_inv).trans (map_one L)

private theorem mapCycle {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (L : A →L[ℂ] B) (Γ : Cycle) {h : ℂ → A} (hh : ContinuousOn h Γ.trace) :
    L (cycleIntegral Γ h) = cycleIntegral Γ (fun z => L (h z)) := by
  simp only [cycleIntegral, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← L.intervalIntegral_comp_comm (cycle_integrable Γ hh i)]
  simp only [map_smul]

theorem leftRegularContour :
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] (T : A) (U : Set ℂ), IsOpen U → spectrum ℂ T ⊆ U →
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      leftRegular A (holomorphicValue T U f) = holomorphicValue (leftRegular A T) U f ∧
      ∀ Γ : Cycle, Γ.Admissible (spectrum ℂ T) U →
        leftRegular A (contourValue Γ T f) = holomorphicValue (leftRegular A T) U f := by
  intro A _ _ _ _ T U hU hK f hf
  let L := leftRegular A
  obtain ⟨_, _, hsp, hr⟩ := (leftRegularLaws A).2.2 T
  have hKU : spectrum ℂ (L T) ⊆ U := hsp ▸ hK
  have formula := ((contourOperators (L T) U hU hKU).2.2.2 f hf).1
  have transfer (Γ : Cycle) (hΓ : Γ.Admissible (spectrum ℂ T) U) :
      L (contourValue Γ T f) = holomorphicValue (L T) U f := by
    rw [formula Γ (by rw [show spectrum ℂ (L T) = spectrum ℂ T from hsp]; exact hΓ)]
    have hρ : Γ.trace ⊆ resolventSet ℂ T := fun z hz => not_not.mp (hΓ.1 hz).2
    have hc : ContinuousOn (fun z => f z • resolvent T z) Γ.trace :=
      contour_integrand_continuous Γ T hρ (hf.continuousOn.mono fun z hz => (hΓ.1 hz).1)
    change (ContinuousLinearMap.mul ℂ A) ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      cycleIntegral Γ (fun z => f z • resolvent T z)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • cycleIntegral Γ (fun z => f z • resolvent (L T) z)
    rw [map_smul, mapCycle _ Γ hc]
    congr 1
    apply cycleIntegral_congr
    intro z hz
    exact (map_smul (ContinuousLinearMap.mul ℂ A) (f z) (resolvent T z)).trans
      (congrArg (fun x : A →L[ℂ] A => f z • x) (hr z (hρ hz)))
  refine ⟨transfer (ExpandedFA.BanachAlgebra.ContourCalculus.Spec.SelectedCycleValue
    (spectrum ℂ T) U) ?_, transfer⟩
  have hs : (ExpandedFA.BanachAlgebra.ContourCalculus.Spec.SelectedCycleValue
      (spectrum ℂ (L T)) U).Admissible (spectrum ℂ (L T)) U :=
    selected_cycle_admissible (A →L[ℂ] A) ⟨inferInstance, inferInstance, inferInstance⟩
      (L T) U hU hKU
  rw [show spectrum ℂ (L T) = spectrum ℂ T from hsp] at hs
  exact hs
theorem leftRegularCalculus :
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Nontrivial A] (T : A) (U : Set ℂ),
    IsOpen U → spectrum ℂ T ⊆ U →
    holomorphicValue T U (fun _ => 1) = 1 ∧
    holomorphicValue T U id = T ∧
    (∀ p : Polynomial ℂ, holomorphicValue T U (fun z => p.eval z) = Polynomial.aeval T p) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (∀ Γ : Cycle, Γ.Admissible (spectrum ℂ T) U →
        holomorphicValue T U f = contourValue Γ T f) ∧
      (∀ (V W : Set ℂ) (g : ℂ → ℂ), IsOpen V → IsOpen W →
        spectrum ℂ T ⊆ W → W ⊆ U ∩ V → DifferentiableOn ℂ g V →
        Set.EqOn f g W → holomorphicValue T U f = holomorphicValue T V g) ∧
      (∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
        (∀ α β : ℂ, holomorphicValue T U (fun z => α * f z + β * g z) =
          α • holomorphicValue T U f + β • holomorphicValue T U g) ∧
        holomorphicValue T U (fun z => f z * g z) =
          holomorphicValue T U f * holomorphicValue T U g) ∧
      spectrum ℂ (holomorphicValue T U f) = f '' spectrum ℂ T ∧
      ∀ S : A, Commute S T → Commute S (holomorphicValue T U f) := by
  intro A _ _ _ _ T U hU hK
  have inj : Function.Injective (leftRegular A) := (leftRegularLaws A).2.1
  have sp (x : A) : spectrum ℂ (leftRegular A x) = spectrum ℂ x :=
    ((leftRegularLaws A).2.2 x).2.2.1
  obtain ⟨one, coord, poly, laws⟩ :=
    contourOperators (leftRegular A T) U hU (by rw [sp]; exact hK)
  have liftF (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :=
    (leftRegularContour T U hU hK f hf).1
  refine ⟨inj ?_, inj ?_, fun p => inj ?_, ?_⟩
  · rw [liftF _ (differentiableOn_const _), one, map_one]
  · rw [liftF _ differentiableOn_id, coord]
  · rw [liftF _ p.differentiable.differentiableOn, poly, Polynomial.aeval_algHom_apply]
  intro f hf
  obtain ⟨_, germs, alg, mapping, comm⟩ := laws f hf
  refine ⟨fun Γ hΓ => inj ((liftF f hf).trans
    ((leftRegularContour T U hU hK f hf).2 Γ hΓ).symm), ?_, ?_, ?_, ?_⟩
  · intro V W g hV hW hKW hWV hg heq
    have hKV : spectrum ℂ T ⊆ V := fun _ hx => (hWV (hKW hx)).2
    apply inj
    rw [liftF f hf, (leftRegularContour T V hV hKV g hg).1]
    exact germs V W g hV hW (by rw [sp]; exact hKW) hWV hg heq
  · intro g hg
    obtain ⟨lin, mul⟩ := alg g hg
    refine ⟨fun α β => inj ?_, inj ?_⟩
    · rw [liftF (fun z => α * f z + β * g z) (((differentiableOn_const α).mul hf).add
        ((differentiableOn_const β).mul hg)), lin, map_add, map_smul, map_smul,
        liftF f hf, liftF g hg]
    · rw [liftF (fun z => f z * g z) (hf.mul hg), mul, map_mul, liftF f hf, liftF g hg]
  · rw [← sp (holomorphicValue T U f), liftF f hf, mapping, sp]
  · intro S hS
    change S * holomorphicValue T U f = holomorphicValue T U f * S
    apply inj
    rw [map_mul, map_mul, liftF f hf]
    exact comm _ (hS.map (leftRegular A))

end FourVolumeAnalysis.AN09
