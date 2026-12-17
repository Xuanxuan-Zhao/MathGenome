import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Individual
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenCentres
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Individual

open ShiftSpec RadialSpec ResidueSpec FrozenDataSpec ComplexModelSpec ComplexAsMaskSpec
open AbstractMaskSpec IndividualSpec
open LiveKernelSpec (Branch)

noncomputable section

open private frozenLaw_eq_mask from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenExclusion
open private measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private branch_radial_comparison from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private rotate_point from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenExclusion

private theorem realizationModel {X : ProcessLaw ℂ} (h : Realizable X) :
    ∃ c, IsAdmissibleComplexModel c ∧ X = complexModelLaw c := by
  by_cases hz : X = zeroComplexLaw
  · exact ⟨.zero, trivial, hz⟩
  obtain ⟨f, N, hf, hN⟩ := h
  obtain ⟨ha, _, _, ℓ, p, _, _, _, _, hp, _, _, _, he⟩ :=
    complexNecessity f N X hf hN hz
  exact ⟨.nonzero _ _ ℓ p, ⟨ha, hp⟩, he⟩

theorem positiveDegree : positiveDegreeStatement := by
  intro B a ℓ r χ w s ρ ha hw hρ hk
  filter_upwards [FrozenExclusion.positiveDegreeExclusion B a ℓ r χ w s ρ ha hw hρ hk]
    with τ hτ hr
  obtain ⟨c, hc, he⟩ := realizationModel hr
  exact hτ c hc he

theorem nonpoint : nonpointStatement := by
  intro B a ℓ r χ w ρ ha hw hρ hn τ hr
  obtain ⟨c, hc, he⟩ := realizationModel hr
  exact FrozenExclusion.nonpointExclusion B a ℓ r χ w ρ ha hw hρ hn τ c hc he

private theorem pointAbsorb (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase)
    (ha : AdmissibleRadial B a) (τ v : Circle) :
    FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 τ (FrozenDataSpec.pointNoise v) =
      FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 (τ * v) (FrozenDataSpec.pointNoise 1) := by
  obtain ⟨M, hM⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
  let σ : MaskNoise := ⟨FrozenDataSpec.pointNoise 1, ComplexShiftLimits.fixedNoise⟩
  have hnorm : NoiseSpec.rotateLaw v σ.val = FrozenDataSpec.pointNoise v := by
    change NoiseSpec.rotateLaw v (FrozenDataSpec.pointNoise 1) = FrozenDataSpec.pointNoise v
    simpa only [mul_one] using rotate_point v 1
  obtain ⟨hv, _, _, hzero, _⟩ := LiveKernel.absorption M r σ v
  rw [← hnorm]
  change FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 τ (LiveKernelSpec.rotateNoise v σ hv).val =
    FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 (τ * v) σ.val
  let σ' := LiveKernelSpec.rotateNoise v σ hv
  have ht : v⁻¹ * (τ * v) = τ := by rw [mul_comm τ v, ← mul_assoc, inv_mul_cancel, one_mul]
  calc
    _ = AbstractMaskSpec.frozenMaskLaw M r σ' 0 τ :=
      frozenLaw_eq_mask M B a ℓ r χ w σ' 0 τ hM
    _ = AbstractMaskSpec.frozenMaskLaw M r σ 0 (τ * v) := by
      simpa only [ht] using hzero (τ * v)
    _ = _ := (frozenLaw_eq_mask M B a ℓ r χ w σ 0 (τ * v) hM).symm

theorem pointCentre : pointCentreStatement := by
  intro B a ℓ r χ w ha hw hb τ v
  rw [pointAbsorb B a ℓ r χ w ha τ v]
  let t := τ * v
  change Realizable (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 t (FrozenDataSpec.pointNoise 1)) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := realizationModel h
    obtain ⟨b, s, ψ, u, η, rfl, _, _⟩ :=
      FrozenExclusion.frozenListComparison B a ℓ r χ w 0 t (FrozenDataSpec.pointNoise 1) c
        ha hw ComplexShiftLimits.fixedNoise (Or.inl rfl) hc he
    obtain ⟨M, hM⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
    let σ : MaskNoise := ⟨FrozenDataSpec.pointNoise 1, ComplexShiftLimits.fixedNoise⟩
    obtain ⟨N, σ', hN, _, hn⟩ := complexModelUsesMask B b s (.fixed r ψ u 0 η) hc
    have hjoin : (Branch.frozen r σ 0 t).observedLaw M =
        (Branch.rooted r σ' 0 (complexTopLaw (.fixed 0 η))).observedLaw N :=
      (frozenLaw_eq_mask M B a ℓ r χ w σ 0 t hM).symm.trans (he.trans hn)
    obtain ⟨⟨hB, hab, hℓ⟩, _, _⟩ := branch_radial_comparison
      (.frozen r σ 0 t) (.rooted r σ' 0 (complexTopLaw (.fixed 0 η))) M N
      B B a b ℓ s _ _ ha hc.1 hM hN hjoin
    have hab' : a = b := hab
    subst b
    subst s
    exact (FrozenCentres.frozenCentres B a ℓ r χ w ha hw hb t).mp ⟨ψ, u, η, hc, he⟩
  · rintro ⟨c, ζ, hc, hζ, ht⟩
    obtain ⟨f, N, hf, _, hN⟩ :=
      FrozenCentres.realizeFrozenCentre B a ℓ r χ w ha hw hb t c ζ hc hζ ht
    exact ⟨f, N, hf, hN⟩


open CosetTestSpec (ambiguityOrder)
open ErgodicComponents.Specs (GeneratesInvariant)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open FiniteTestNecessitySpec (sourceData)
open PhaseModelSpec (phaseModelRootOrder)
open LeadingErgodicSpec (modelTopLaw)

open private complexBranch positive_top_null from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private observe_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private ae_infiniteOrder countable_torsion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic

private theorem pushCompProd {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [MeasurableSpace E] (ν : Measure A) [IsProbabilityMeasure ν]
    (q : A → D) (hq : Measurable q) (K : Kernel D E) [IsMarkovKernel K] :
    (ν.map q) ⊗ₘ K =
      (ν ⊗ₘ K.comap q hq).map (Prod.map q id) := by
  let _ : IsProbabilityMeasure (ν.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro S U hS hU
  rw [Measure.compProd_apply_prod hS hU, Measure.map_apply (hq.prodMap measurable_id) (hS.prod hU)]
  change (∫⁻ z in S, K z U ∂ν.map q) =
    (ν ⊗ₘ K.comap q hq) ((q ⁻¹' S) ×ˢ U)
  rw [Measure.compProd_apply_prod (hq hS) hU, setLIntegral_map hS (K.measurable_coe hU) hq]
  rfl

theorem componentTest : componentTestStatement := by
  intro B a ℓ p r χ w s ρ hp hd hr
  obtain ⟨C, M, D, hobs, horder, hM, hdata⟩ := complexBranch B a ℓ p hp
  obtain ⟨r', σ, rfl, rfl, hσ, hw, hb⟩ := hdata χ w s ρ hd
  have hrr : r = r' := Subtype.ext (hr.trans horder.symm)
  subst r'
  let k := s.degree
  let ν := complexTopLaw s
  let μ : Measure (Path ℂ) := complexModelLaw (.nonzero B a ℓ p)
  let J := (maskJointLaw M r σ k ν : Measure (Circle × (MaskBackground × Path ℂ)))
  let x : Circle × (MaskBackground × Path ℂ) → Path ℂ := fun z => z.2.2
  let T : Circle × (MaskBackground × Path ℂ) → Circle := Prod.fst
  let L := frozenMaskKernel M r σ k
  have hx : Measurable x := measurable_snd.snd
  have hT : Measurable T := measurable_fst
  have hxlaw : J.map x = μ :=
    (observe_law (.rooted r σ k ν) M).trans (congrArg ProbabilityMeasure.toMeasure hobs)
  have hTlaw : J.map T = (ν : Measure Circle) := Measure.fst_compProd _ _
  have hsplit : J.map (fun z => (T z, x z)) = (ν : Measure Circle) ⊗ₘ L := by
    have hL : L = (frozenMaskJointKernel M r σ k).map Prod.snd := by
      rw [← Kernel.snd_eq, frozenMaskJointKernel_snd]
    rw [hL, Measure.compProd_map measurable_snd]
    rfl
  obtain ⟨g, hg, hread, hgen⟩ := Quotient.invariantFactor B a ℓ p hp χ w s ρ hd r hr
  have hJ : radialLiftJoint B a ℓ χ w r ρ s = J := by
    rw [← hσ, (radialLiftMaskIntegration M B a ℓ χ w r σ hM).1]
  rw [hJ] at hread
  obtain ⟨H, hH, hfin⟩ := comparisonSelfSubgroup B k χ w
  let _ : Finite H := hfin
  let m := ambiguityOrder B k χ w
  have hm : Nat.card H = m := congrArg Set.ncard hH
  have hmpos : 0 < m := hm ▸ Nat.card_pos (α := H)
  obtain ⟨⟨E, _, _⟩, he⟩ := FiniteInvariant.circlePower H
  let q : Circle → Circle ⧸ H := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.measurable_coe
  have hpow : Measurable (fun t : Circle => t ^ m) := measurable_id.pow_const _
  have hcoset (t u : Circle) (htu : q t = q u) : L t = L u := by
    have hmem : u / t ∈ CosetTestSpec.comparisonPhases B k χ χ w w := by
      rw [← hH]
      exact QuotientGroup.eq_iff_div_mem.mp htu.symm
    exact congrArg ProbabilityMeasure.toMeasure
      (frozenComparison B a ℓ r σ k χ χ w w M M hp.1 hw hw
        (fun z hz => ⟨hb z hz, hb z hz⟩) (fun _ _ => rfl) hM hM t u hmem)
  -- Descend the frozen kernel to the observable cosets.
  let D : Kernel (Circle ⧸ H) (Path ℂ) :=
    ⟨Quotient.lift L (fun t u htu => hcoset t u (Quotient.sound htu)),
      measurable_from_quotient.mpr L.measurable⟩
  have hD (t : Circle) : D (q t) = L t := rfl
  let _ : IsMarkovKernel D := ⟨fun z => by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective z
    rw [hD]
    infer_instance⟩
  have hE (t : Circle) : E (q t) = t ^ m := (he t).trans (congrArg (t ^ ·) hm)
  have hsurj (z : Circle) : ∃ t : Circle, t ^ m = z := by
    obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (E.symm z)
    refine ⟨t, ?_⟩
    rw [← hE, show q t = E.symm z from ht, E.apply_symm_apply]
  let R : Circle → Circle ⧸ H := E.symm
  have hsection (t : Circle) : R (t ^ m) = q t := by
    change E.symm (t ^ m) = q t
    rw [← hE, E.symm_apply_apply]
  -- Check measurability for the measurable spaces of the sampled laws.
  have hR : Measurable R := by
    apply (hpow.measurable_comp_iff_of_surjective hsurj).1
    convert hq using 1
    funext t
    exact hsection t
  let K := D.comap R hR
  have hK (t : Circle) : K (t ^ m) = L t := by
    rw [Kernel.comap_apply, hsection, hD]
  have hglaw : μ.map g = (ν : Measure Circle).map (fun t => t ^ m) := by
    rw [← hxlaw, ← hTlaw, Measure.map_map hg hx, Measure.map_map hpow hT]
    exact Measure.map_congr hread.symm
  have hdis : Disintegrates μ g id K := by
    unfold Disintegrates
    rw [hglaw, pushCompProd (ν : Measure Circle) _ hpow K]
    have hker : K.comap _ hpow = L := by
      ext t S hS
      exact congrArg (fun α : Measure (Path ℂ) => α S) (hK t)
    rw [hker, ← hsplit, Measure.map_map (hpow.prodMap measurable_id) (hT.prodMk hx),
      ← hxlaw, Measure.map_map (hg.prodMk measurable_id) hx]
    apply Measure.map_congr
    filter_upwards [hread] with z hz
    exact Prod.ext hz rfl
  have hfrozen (t : Circle) :
      K (t ^ m) = (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w k t ρ : Measure (Path ℂ)) := by
    calc
      K (t ^ m) = L t := hK t
      _ = (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w k t σ.val : Measure (Path ℂ)) :=
        congrArg ProbabilityMeasure.toMeasure (frozenLaw_eq_mask M B a ℓ r χ w σ k t hM).symm
      _ = _ := congrArg (fun ϱ : ProbabilityMeasure Circle =>
        (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w k t ϱ : Measure (Path ℂ))) hσ
  have hInf (hk : 0 < k) : ∀ᵐ y ∂μ, ¬ IsOfFinOrder (g y) := by
    have htors : MeasurableSet {t : Circle | ¬ IsOfFinOrder t} := countable_torsion.measurableSet.compl
    apply ae_of_ae_map (μ := μ) (p := fun t : Circle => ¬ IsOfFinOrder t) hg.aemeasurable
    rw [hglaw]
    apply (ae_map_iff hpow.aemeasurable htors).2
    let _ : NullSingletonClass (ν : Measure Circle) := by
      simpa only [pow_one, Measure.map_id'] using positive_top_null s hk 1 Nat.one_pos
    filter_upwards [ae_infiniteOrder (ν : Measure Circle)] with t ht ht'
    exact ht (ht'.of_pow hmpos.ne')
  have hpoint : NoiseSpec.stabilizer ρ = {1} := by rw [← hσ]; exact σ.property
  have herg (t : Circle) (ht : k = 0 ∨ ¬ IsOfFinOrder t) :
      Ergodic shift (K (t ^ m)) := by
    rw [hfrozen]
    exact FrozenExclusion.frozenErgodic B a ℓ r χ w k t ρ hp.1 hw hpoint ht
  refine ⟨g, K, inferInstance, hg, hgen, hdis, hglaw, hfrozen, ?_, ?_, ?_⟩
  · by_cases hk : k = 0
    · exact ae_of_all _ fun y => by
        obtain ⟨t, ht⟩ := hsurj (g y)
        rw [← ht]
        exact herg t (Or.inl hk)
    · filter_upwards [hInf (Nat.pos_of_ne_zero hk)] with y hy
      obtain ⟨t, ht⟩ := hsurj (g y)
      rw [← ht]
      exact herg t (Or.inr fun h => hy (ht ▸ h.pow))
  · rintro (hk | ⟨hk, hn⟩)
    · filter_upwards [hInf hk] with y hy Y hY hReal
      obtain ⟨t, ht⟩ := hsurj (g y)
      have htInf : ¬ IsOfFinOrder t := fun h => hy (ht ▸ h.pow)
      rw [← ht, hfrozen] at hY
      have hY' := ProbabilityMeasure.toMeasure_injective hY
      obtain ⟨c, hc, hec⟩ := realizationModel (hY' ▸ hReal)
      obtain ⟨_, _, ψ, _, _, _, _, hpow'⟩ :=
        FrozenExclusion.frozenListComparison B a ℓ r χ w k t ρ c hp.1 hw hpoint
          (Or.inr htInf) hc hec
      exact htInf (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨_, pow_pos (CosetTestSpec.comparisonModulus B k χ ψ).pos _, hpow' hk⟩)
    · exact ae_of_all _ fun y Y hY hReal => by
        obtain ⟨t, ht⟩ := hsurj (g y)
        have hk' : k = 0 := hk
        rw [← ht, hfrozen, hk'] at hY
        have hY' : Y = FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 t ρ :=
          ProbabilityMeasure.toMeasure_injective hY
        rw [hY'] at hReal
        exact nonpoint B a ℓ r χ w ρ hp.1 hw hpoint hn t hReal
  · intro hk τ v hv
    rw [hk, hv]
    exact pointCentre B a ℓ r χ w hp.1 hw hb τ v

theorem individual : individualStatement := by
  intro X hX hne
  obtain ⟨c, hc, rfl⟩ := realizationModel hX
  cases c with
  | zero => exact False.elim (hne Quotient.trivialInvariant.1)
  | nonzero B a ℓ p =>
    cases p with
    | haar => exact False.elim (hne (Quotient.trivialInvariant.2 B a ℓ hc))
    | fixed r χ w t η =>
      exact ⟨B, a, ℓ, .fixed r χ w t η, r, χ, w, .fixed t η, ComplexAsMaskSpec.fixedNoise,
        hc, rfl, rfl, rfl, componentTest B a ℓ _ r χ w _ _ hc rfl rfl⟩
    | moving r χ w d β ρ =>
      exact ⟨B, a, ℓ, .moving r χ w d β ρ, r, χ, w, .moving d β, ρ,
        hc, rfl, rfl, rfl, componentTest B a ℓ _ r χ w _ _ hc rfl rfl⟩

end
end ComplexShiftLimits.Individual
