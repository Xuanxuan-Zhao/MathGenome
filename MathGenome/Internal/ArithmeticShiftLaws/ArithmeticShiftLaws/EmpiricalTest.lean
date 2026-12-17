import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EmpiricalTest
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Erasure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import Mathlib.Topology.Order.LiminfLimsup

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec
open ArithmeticShiftLaws.EmpiricalTestSpecs ArithmeticShiftLaws.ErasureSufficesSpecs
open ArithmeticShiftLaws.ShiftLawSpec (ordinaryEmpiricalLaw IsOrdinaryShiftLimit)
open ArithmeticShiftLaws.ConditionalLawSpec (hasConditionalProductValue)

namespace ArithmeticShiftLaws.EmpiricalTest

noncomputable section

open private siteField_le siteField_le_iff siteField_mono
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ErasureSuffices

private theorem siteEntropy_antitone {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A) :
    Antitone (siteEntropy μ) := by
  intro I J h
  exact ShiftLimits.conditionalEntropyDecreases μ.toMeasure (siteField_mono h)
    (siteField_le _) (measurable_pi_apply (0 : ℤ))

private theorem siteEntropy_bounds {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A) (J : Set ℤ) :
    siteEntropy μ J ∈ Icc 0 (Real.logb 2 ((range (fun x : Path A => x 0)).ncard : ℝ)) :=
  ComplexShiftLimits.EntropyFacts.conditionalRangeBound μ.toMeasure (siteField_le J)
    (measurable_pi_apply (0 : ℤ))

private theorem siteEntropy_tendsto {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw A) {J : ℕ → Set ℤ}
    (hJ : Monotone J) :
    Tendsto (fun n => siteEntropy μ (J n)) atTop (𝓝 (siteEntropy μ (⋃ n, J n))) := by
  have hs : (⨆ n, siteField (A := A) (J n)) = siteField (⋃ n, J n) := by
    apply le_antisymm (iSup_le fun n => siteField_mono (subset_iUnion J n))
    apply siteField_le_iff.mpr
    intro i hi
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    exact ((siteField_le_iff.mp le_rfl) i hn).mono (le_iSup (fun n => siteField (J n)) n) le_rfl
  unfold siteEntropy
  rw [← hs]
  exact ComplexShiftLimits.EntropyFacts.increasingLimit μ.toMeasure (measurable_pi_apply (0 : ℤ))
    (fun n => siteField (J n)) (fun _ => siteField_le _) (fun _ _ h => siteField_mono (hJ h))

private theorem pastWindow_mono : Monotone pastWindow := by
  intro m n h i hi
  simp only [pastWindow, mem_Ico] at *
  omega

private theorem erasureWindow_mono : Monotone erasureWindow := by
  intro m n h i hi
  simp only [erasureWindow, Set.mem_sdiff, mem_Icc, mem_singleton_iff] at *
  omega

private theorem iUnion_pastWindow : (⋃ n, pastWindow n) = Iio 0 := by
  ext i
  simp only [mem_iUnion, pastWindow, mem_Ico, mem_Iio]
  exact ⟨fun ⟨_, _, hi⟩ => hi, fun hi => ⟨i.natAbs, by omega, hi⟩⟩

private theorem iUnion_erasureWindow : (⋃ n, erasureWindow n) = ({0} : Set ℤ)ᶜ := by
  ext i
  simp only [mem_iUnion, erasureWindow, Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_compl_iff]
  exact ⟨fun ⟨_, _, hi⟩ => hi, fun hi => ⟨i.natAbs, ⟨by omega, by omega⟩, hi⟩⟩

private theorem continuous_letterEntropy {X B : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (f : X → B) (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure X => letterEntropyBits μ.toMeasure f) := by
  classical
  let := Fintype.ofFinite B
  let S (b : B) := f ⁻¹' {b}
  have hc (b : B) : IsClopen (S b) :=
    ⟨(isClosed_discrete _).preimage hf, (isOpen_discrete _).preimage hf⟩
  let g (b : B) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.indicator (S b) (hc b)
  have hm (b : B) : Continuous (fun μ : ProbabilityMeasure X => (μ.toMeasure (S b)).toReal) := by
    convert ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g b) using 1
    ext μ
    simp [g, integral_indicator (hc b).2.measurableSet, ENNReal.toReal, ProbabilityMeasure.coeFn_def]
  have hform (μ : ProbabilityMeasure X) :
      letterEntropyBits μ.toMeasure f =
        (∑ b, max (Real.negMulLog (μ.toMeasure (S b)).toReal) 0) / Real.log 2 := by
    simp only [letterEntropyBits, OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal,
      OrdinaryV89.ApEntropyDefsSpec.letterEntropy, OrdinaryV89.ApEntropyDefsSpec.entropy,
      OrdinaryV89.ApEntropyDefsSpec.letterLaw, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal', S]
  simp_rw [hform]
  exact (continuous_finsetSum _ (fun b _ => (Real.continuous_negMulLog.comp (hm b)).max
    continuous_const)).div_const _

private theorem continuous_siteEntropy {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (J : Set ℤ) [Finite J] :
    Continuous (fun μ : ProcessLaw A => siteEntropy μ J) := by
  let Y := restrictSites (A := A) J
  let X : Path A → A := fun x => x 0
  have hY : Continuous Y := continuous_pi fun i => continuous_apply (i : ℤ)
  have hX : Continuous X := continuous_apply 0
  have he (μ : ProcessLaw A) : siteEntropy μ J =
      letterEntropyBits μ.toMeasure (fun x => (Y x, X x)) -
        letterEntropyBits μ.toMeasure Y := by
    have h := ShiftLimits.conditionalEntropyChainRule μ.toMeasure (G := ⊥) bot_le
      hY.measurable hX.measurable
    rw [ShiftLimits.conditionalEntropyBot _ (hY.measurable.prodMk hX.measurable),
      ShiftLimits.conditionalEntropyBot _ hY.measurable, bot_sup_eq] at h
    unfold siteEntropy siteField
    rw [h, add_sub_cancel_left]
  simp_rw [he]
  exact (continuous_letterEntropy _ (hY.prodMk hX)).sub (continuous_letterEntropy _ hY)

/-- The limsup of a continuous observable is its maximum over subsequential limits. -/
private theorem greatest_limsup {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (u : ℕ → X) (f : X → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, f x ∈ Icc (-C) C) :
    IsGreatest (f '' {x | MapClusterPt x atTop u}) (limsup (f ∘ u) atTop) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (f ∘ u) :=
    isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall fun j => (hC (u j)).2)
  have hc : IsCoboundedUnder (· ≤ ·) atTop (f ∘ u) :=
    IsCoboundedUnder.of_frequently_ge (a := -C)
      (Frequently.of_forall fun j => (hC (u j)).1)
  obtain ⟨φ, hφ, hφf⟩ := (MapClusterPt.limsup hc hb).tendsto_subseq
  obtain ⟨x, _, ψ, hψ, hx⟩ := isCompact_univ.tendsto_subseq
    (x := u ∘ φ) (fun _ => mem_univ _)
  have hx' : Tendsto (u ∘ (φ ∘ ψ)) atTop (𝓝 x) := hx
  have he : f x = limsup (f ∘ u) atTop :=
    tendsto_nhds_unique (hf.continuousAt.tendsto.comp hx') (hφf.comp hψ.tendsto_atTop)
  refine ⟨⟨x, hx'.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop, he⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hy.continuousAt_comp hf.continuousAt).le_limsup hb

/-- A decreasing sequence of continuous functions on a compact set has
maxima converging to the maximum of the pointwise limit. -/
private theorem greatest_of_decreasing {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) {f : ℕ → X → ℝ} {g : X → ℝ} {M : ℕ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hdec : Antitone f)
    (hg : ∀ x ∈ K, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hM : ∀ n, IsGreatest (f n '' K) (M n)) (L : ℝ)
    (hL : Tendsto M atTop (𝓝 L)) : IsGreatest (g '' K) L := by
  have hle (x : X) (hx : x ∈ K) : g x ≤ L :=
    le_of_tendsto_of_tendsto' (hg x hx) hL (fun n => (hM n).2 (mem_image_of_mem _ hx))
  choose x hx hMx using fun n => (hM n).1
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  have hbound (n : ℕ) : L ≤ f n y := by
    apply le_of_tendsto_of_tendsto (hL.comp hφ.tendsto_atTop) ((hf n).continuousAt.tendsto.comp hlim)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    change M (φ j) ≤ f n (x (φ j))
    rw [← hMx (φ j)]
    exact hdec hj (x (φ j))
  have hyL : L ≤ g y := ge_of_tendsto' (hg y hy) hbound
  refine ⟨⟨y, hy, le_antisymm (hle y hy) hyL⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hle z hz

universe u

theorem empiricalCriterion : EmpiricalCriterion.{u} := by
  classical
  intro A _ _ _ _ _ d a N hN
  dsimp only
  let law : ℕ → ProcessLaw A := fun j => ordinaryEmpiricalLaw d a (N j)
  let V : Set (ProcessLaw A) := {μ | IsOrdinaryShiftLimit d (fun _ => a) N μ}
  let f (b m : ℕ) (μ : ProcessLaw A) :=
    siteEntropy μ (pastWindow m) - siteEntropy μ (erasureWindow b)
  let g (b : ℕ) (μ : ProcessLaw A) :=
    siteEntropy μ (Iio 0) - siteEntropy μ (erasureWindow b)
  let D (b m : ℕ) := limsup (f b m ∘ law) atTop
  let L (b : ℕ) := ⨅ m, D b m
  have hV : V = {μ | MapClusterPt μ atTop law} := by
    ext μ
    constructor
    · rintro ⟨φ, hφ, _, hμ⟩
      exact hμ.mapClusterPt.of_comp hφ.tendsto_atTop
    · intro h
      obtain ⟨φ, hφ, hμ⟩ := MapClusterPt.tendsto_subseq h
      exact ⟨φ, hφ, hN.comp hφ.tendsto_atTop, hμ⟩
  have hVc : IsCompact V := by
    rw [hV]
    exact isClosed_setOfPred_clusterPt.isCompact
  have hVn : V.Nonempty := by
    rw [hV]
    obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt (u := law) (f := atTop) (by simp)
    exact ⟨μ, hμ⟩
  have hnonneg (μ : ProcessLaw A) : 0 ≤ erasureGap μ :=
    sub_nonneg.mpr (siteEntropy_antitone μ (show Iio (0 : ℤ) ⊆ ({0} : Set ℤ)ᶜ
      from fun _ hi => ne_of_lt hi))
  let C := Real.logb 2 ((range (fun x : Path A => x 0)).ncard : ℝ)
  have hdiff (μ : ProcessLaw A) (I J : Set ℤ) :
      siteEntropy μ I - siteEntropy μ J ∈ Icc (-C) C := by
    have hI := siteEntropy_bounds μ I
    have hJ := siteEntropy_bounds μ J
    exact ⟨by linarith [hI.1, hJ.2], by linarith [hI.2, hJ.1]⟩
  have hf (b m : ℕ) : Continuous (f b m) := by
    let : Finite (pastWindow m) := (finite_Ico _ _).to_subtype
    let : Finite (erasureWindow b) := ((finite_Icc _ _).subset sdiff_subset).to_subtype
    exact (continuous_siteEntropy _).sub (continuous_siteEntropy _)
  have hD (b m : ℕ) : IsGreatest (f b m '' V) (D b m) := by
    rw [hV]
    exact greatest_limsup law _ (hf b m) (fun μ => hdiff μ _ _)
  have hdec (b : ℕ) : Antitone (f b) := by
    intro m n h μ
    exact sub_le_sub_right (siteEntropy_antitone μ (pastWindow_mono h)) _
  have ht (b : ℕ) : Antitone (D b) ∧ Tendsto (D b) atTop (𝓝 (L b)) := by
    have ha : Antitone (D b) := by
      intro m n h
      obtain ⟨x, hx, he⟩ := (hD b n).1
      rw [← he]
      exact (hdec b h x).trans ((hD b m).2 (mem_image_of_mem _ hx))
    refine ⟨ha, tendsto_atTop_ciInf ha ⟨-C, ?_⟩⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨x, hx, he⟩ := (hD b m).1
    rw [← he]
    exact (hdiff x _ _).1
  have hL (b : ℕ) : IsGreatest (g b '' V) (L b) := by
    apply greatest_of_decreasing hVc (hf b) (hdec b) _ (hD b) _ (ht b).2
    intro μ _
    have h := siteEntropy_tendsto μ pastWindow_mono
    rw [iUnion_pastWindow] at h
    exact h.sub tendsto_const_nhds
  have hmon : Monotone L := by
    intro b c h
    obtain ⟨μ, hμ, he⟩ := (hL b).1
    rw [← he]
    exact (sub_le_sub_left (siteEntropy_antitone μ (erasureWindow_mono h)) _).trans
      ((hL c).2 (mem_image_of_mem _ hμ))
  have hbd : BddAbove (range L) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨b, rfl⟩
    obtain ⟨μ, hμ, he⟩ := (hL b).1
    rw [← he]
    exact (hdiff μ _ _).2
  have hbg : BddAbove (erasureGap '' V) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact (hdiff μ _ _).2
  have hgt (μ : ProcessLaw A) : Tendsto (fun b => g b μ) atTop (𝓝 (erasureGap μ)) := by
    have h := siteEntropy_tendsto μ erasureWindow_mono
    rw [iUnion_erasureWindow] at h
    exact tendsto_const_nhds.sub h
  have hcomp (b : ℕ) (μ : ProcessLaw A) : g b μ ≤ erasureGap μ :=
    sub_le_sub_left (siteEntropy_antitone μ (fun _ hi => hi.2)) _
  have hsup : (⨆ b, L b) = sSup (erasureGap '' V) := by
    apply le_antisymm
    · apply ciSup_le
      intro b
      obtain ⟨μ, hμ, he⟩ := (hL b).1
      rw [← he]
      exact (hcomp b μ).trans (le_csSup hbg (mem_image_of_mem _ hμ))
    · apply csSup_le (hVn.image _)
      rintro _ ⟨μ, hμ, rfl⟩
      exact le_of_tendsto' (hgt μ) (fun b =>
        ((hL b).2 (mem_image_of_mem _ hμ)).trans (le_ciSup hbd b))
  have hc (μ : ProcessLaw A) (hμ : μ ∈ V) : hasConditionalProductValue.{u,u} μ ↔ erasureGap μ = 0 := by
    have hs : Stationary μ := ArithmeticShiftLaws.Extract.stationaryLimit d (fun _ => a) N μ hμ
    exact (ArithmeticShiftLaws.Erasure.finiteCriterion μ hs).trans sub_eq_zero.symm
  have hfinal : Tendsto L atTop (𝓝 (sSup (erasureGap '' V))) :=
    hsup ▸ tendsto_atTop_ciSup hmon hbd
  refine ⟨hVc, hVn, fun μ _ => hnonneg μ, hD, ht, hL, hmon, hfinal, ?_⟩
  have hz : Tendsto L atTop (𝓝 0) ↔ sSup (erasureGap '' V) = 0 :=
    ⟨tendsto_nhds_unique hfinal, fun he => he ▸ hfinal⟩
  change (∀ μ ∈ V, hasConditionalProductValue.{u,u} μ) ↔ Tendsto L atTop (𝓝 0)
  rw [hz]
  constructor
  · intro h
    have he : erasureGap '' V = {0} := by
      ext z
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        exact (hc μ hμ).mp (h μ hμ)
      · rintro (rfl : z = 0)
        obtain ⟨μ, hμ⟩ := hVn
        exact ⟨μ, hμ, (hc μ hμ).mp (h μ hμ)⟩
    rw [he, csSup_singleton]
  · intro h μ hμ
    apply (hc μ hμ).mpr
    exact le_antisymm ((le_csSup hbg (mem_image_of_mem _ hμ)).trans_eq h) (hnonneg μ)

theorem entropyTest : EntropyTest.{u} :=
  ⟨ArithmeticShiftLaws.Erasure.finiteCriterion, ArithmeticShiftLaws.Erasure.quantizedCriterion,
    empiricalCriterion⟩

end

end ArithmeticShiftLaws.EmpiricalTest
