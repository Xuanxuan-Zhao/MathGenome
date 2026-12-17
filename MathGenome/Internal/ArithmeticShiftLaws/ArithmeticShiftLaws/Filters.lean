import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Filters
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilterTransfer
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AffineGroups
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators
open ShiftLimits.ProcessSpec (marginal Stationary pairPaths shift firstProcessMarginal)
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec (kernelField observedField finiteKernelProduct processEntropy)
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.Filters

open ShiftLawSpec FiltersSpec GroupDescentSpecs FilterTailsSpec
open private prefix_markov lift_mean_bound tight_of_mean positiveSucc lift_truncation
  ordinary_congr_positive from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FilterTransfer
open private map_comp map_ordinary marginal_eq_zero measurable_sequence_limit
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
open private ordinary_center from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private independent_map_iff measurable_groupProjection from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GroupDescent
open private mapProduct KernelTests testCountable testGenerate testPi massVector measurable_massVector
  measurableObservedAll observedAll_le measurablePiFrom from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct
open private observed_all from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private conditionalLaw_map completed_idem from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private stationary_map measurable_pairPaths probMap_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

noncomputable section

set_option linter.style.haveILetI false
universe uE

private local instance : PolishSpace ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.polishSpace

theorem filters_conditional : filtersStatement := FilterTransfer.fixedFilterTransfer

private theorem recoveredProduct {E : Type*} [MeasurableSpace E]
    (ν : ProcessLaw E) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k) :
    RecoveryBridgeSpecs.RealizationProduct (ν : Measure _) k id k := by
  unfold RecoveryBridgeSpecs.RealizationProduct
  change (∀ j : ℤ, ComplexShiftLimits.EntropySpec.IsConditionalLaw (ν : Measure _)
    (kernelField (ν : Measure _) k) (fun x => x j) (fun x => k x j)) ∧ _
  refine ⟨fun j => ?_, fun J => ?_⟩
  · have h := conditionalLaw_map hk.2.2.2.2 (measurable_pi_apply j)
    have he (x : Path E) : (pathProduct k x).map (fun a => a j) = k x j := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.infinitePi_map_eval (fun i => (k x i : Measure E)) j
    simpa only [he, Function.comp_def, id_eq, kernelField] using h
  · have h := conditionalLaw_map hk.2.2.2.2 (measurable_pi_iff.mpr
        (fun i : J => measurable_pi_apply (i : ℤ)))
    have he (x : Path E) :
        (pathProduct k x).map (fun a (i : J) => a i) = finiteKernelProduct k J x := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.infinitePi_map_restrict (fun i => (k x i : Measure E))
    simpa only [he, Function.comp_def, id_eq, kernelField] using h

private theorem standardBackground {E : Type uE} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProcessLaw E) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k) :
    ∃ (A : Type uE) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
      (B : Path E → Path A), Measurable B ∧
      Stationary (ν.map (fun x => pairPaths (B x) x)) ∧ processEntropy (ν.map B) = 0 ∧
      RecoveryBridgeSpecs.RealizationProduct (ν : Measure _) B id k := by
  letI : Countable (KernelTests E) := (testCountable E).to_subtype
  let A := KernelTests E → ℝ≥0∞
  let F : Path (ProbabilityMeasure E) → Path A := symbolCoding massVector
  let B := F ∘ k
  let U (x : Path (ProbabilityMeasure E × E)) := symbolCoding
    (fun z : ProbabilityMeasure E × E => (massVector z.1, z.2)) x
  have hF : Measurable F := ShiftLimits.measurable_symbolCoding measurable_massVector
  have hU : Measurable U := ShiftLimits.measurable_symbolCoding
    ((measurable_massVector.comp measurable_fst).prodMk measurable_snd)
  have hs : Stationary (ν.map (fun x => pairPaths (B x) x)) := by
    rw [← show (ν.map (fun x => pairPaths (k x) x)).map U =
      ν.map (fun x => pairPaths (B x) x) from
      probMap_comp ν (measurable_pairPaths hk.2.1 measurable_id) hU]
    exact stationary_map hk.2.2.1 hU (Eventually.of_forall fun _ => rfl)
  have hbase : Stationary (ν.map k) := by
    rw [← show (ν.map (fun x => pairPaths (k x) x)).map (symbolCoding Prod.fst) = ν.map k from
      probMap_comp ν (measurable_pairPaths hk.2.1 measurable_id)
        (ShiftLimits.measurable_symbolCoding measurable_fst)]
    exact stationary_map hk.2.2.1 (ShiftLimits.measurable_symbolCoding measurable_fst)
      (Eventually.of_forall fun _ => rfl)
  have hz : processEntropy (ν.map B) = 0 := by
    rw [← map_comp ν hk.2.1 hF]
    exact le_antisymm ((ComplexShiftLimits.processEntropyFactorLe _ hbase F hF
      (Eventually.of_forall fun _ => rfl)).trans_eq hk.2.2.2.1) bot_le
  let P : Measure (Path E) := ν
  have hfield : observedField P B univ = observedField P k univ := by
    apply le_antisymm
    · apply observedAll_le
      · rw [observed_all]
        exact completed_idem _ _
      · exact hF.comp (measurableObservedAll P k)
    · apply observedAll_le
      · rw [observed_all]
        exact completed_idem _ _
      · apply measurablePiFrom (observedField P B univ)
        intro j
        let M (x : Path E) : Measure E := k x j
        letI : ∀ x, IsProbabilityMeasure (M x) := fun x => (k x j).prop
        apply Measurable.subtype_mk
        refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (μ := M)
          (testGenerate E).symm (testPi E) ?_
        intro s hS
        exact (measurable_pi_apply (⟨s,hS⟩ : KernelTests E)).comp
          ((measurable_pi_apply j).comp (measurableObservedAll P B))
  refine ⟨A, inferInstance, inferInstance, B, hF.comp hk.2.1, hs, hz, ?_⟩
  unfold RecoveryBridgeSpecs.RealizationProduct
  dsimp only
  rw [hfield]
  exact recoveredProduct ν hk

private theorem recoveredHasProduct {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProcessLaw E) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k) :
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ν := by
  obtain ⟨A, mA, hA, B, hB, hs, hz, hprod⟩ := standardBackground ν hk
  letI := mA
  letI := hA
  let μ := ν.map (fun x => pairPaths (B x) x)
  obtain ⟨L, _, _, hL⟩ :=
    (RecoveryBridge.realizationRecovery ν B id hB measurable_id k).mp ⟨hs, hz, hprod⟩
  refine ⟨A, mA, hA, μ, _, ?_,
    (RecoveryBridge.joiningRecovery μ _).mpr hL⟩
  change (ν.map (fun x => pairPaths (B x) x)).map (symbolCoding Prod.snd) = ν
  calc
    _ = ν.map id := map_comp ν (measurable_pairPaths hB measurable_id)
      (ShiftLimits.measurable_symbolCoding measurable_snd)
    _ = ν := ProbabilityMeasure.toMeasure_injective Measure.map_id

private theorem groupProduct_sites {E G : Type*} {D : G → Type*} [MeasurableSpace E]
    [∀ g, MeasurableSpace (D g)] (ν : ProcessLaw E)
    (b : (g : G) → E → D g) (hb : ∀ g, Measurable (b g))
    {k : Path E → Path (ProbabilityMeasure E)} (h : GroupProduct ν b k) :
    ∀ᵐ x ∂(ν : Measure _), ∀ j, iIndepFun b (k x j : Measure E) := by
  filter_upwards [h.2] with x hx j
  let F (p : ℤ × G) (a : Path E) := b p.2 (a p.1)
  have hF (p : ℤ × G) : Measurable (F p) := (hb p.2).comp (measurable_pi_apply p.1)
  have hI : iIndepFun F (pathProduct k x : Measure (Path E)) := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hF).mpr
    change ((pathProduct k x).map (groups b) : Measure _) =
      Measure.infinitePi (fun p => (pathProduct k x : Measure _).map (F p))
    rw [hx]
    congr 1
    funext p
    rw [ProbabilityMeasure.toMeasure_map]
    change (k x p.1 : Measure E).map (b p.2) =
      (pathProduct k x : Measure (Path E)).map (b p.2 ∘ fun a : Path E => a p.1)
    rw [← Measure.map_map (hb p.2) (measurable_pi_apply p.1)]
    congr 1
    exact (Measure.infinitePi_map_eval (fun i => (k x i : Measure E)) p.1).symm
  have hj := (independent_map_iff (pathProduct k x) (measurable_pi_apply j) hb).mpr
    (hI.precomp (g := fun g => (j, g)) (fun _ _ h => congrArg Prod.snd h))
  rwa [ProbabilityMeasure.toMeasure_map, show
    (pathProduct k x : Measure (Path E)) = Measure.infinitePi (fun i => (k x i : Measure E))
    from rfl, Measure.infinitePi_map_eval] at hj

private theorem group_map {E F G : Type*} {D D' : G → Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F]
    [Countable G] [∀ g, MeasurableSpace (D g)]
    [∀ g, MeasurableSpace (D' g)] [∀ g, MeasurableSpace.CountablyGenerated (D' g)]
    (ν : ProcessLaw E) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : KernelRecoverySpecs.RecoveredKernel ν k)
    (b : (g : G) → E → D g) (hb : ∀ g, Measurable (b g)) (hp : GroupProduct ν b k)
    (f : E → F) (hf : Measurable f)
    (b' : (g : G) → F → D' g) (hb' : ∀ g, Measurable (b' g))
    (c : (g : G) → D g → D' g) (hc : ∀ g, Measurable (c g))
    (he : ∀ g x, b' g (f x) = c g (b g x)) :
    ∃ k' : Path F → Path (ProbabilityMeasure F),
      KernelRecoverySpecs.RecoveredKernel (ν.map (symbolCoding f)) k' ∧
      GroupProduct (ν.map (symbolCoding f)) b' k' := by
  obtain ⟨A, mA, hA, B, hB, hstat, hz, hprod⟩ := standardBackground ν hk
  letI := mA
  letI := hA
  let T (x : Path (A × E)) := symbolCoding
    (fun z : A × E => (z.1, f z.2)) x
  have hT : Measurable T :=
    ShiftLimits.measurable_symbolCoding (measurable_fst.prodMk (hf.comp measurable_snd))
  have hs : Stationary (ν.map (fun x => pairPaths (B x) (symbolCoding f x))) := by
    rw [← show (ν.map (fun x => pairPaths (B x) x)).map T =
      ν.map (fun x => pairPaths (B x) (symbolCoding f x)) from
      probMap_comp ν (measurable_pairPaths hB measurable_id) hT]
    exact stationary_map hstat hT (Eventually.of_forall fun _ => rfl)
  obtain ⟨l, hl, _, hg⟩ := GroupDescent.descent ν B (symbolCoding f) b'
    (fun x j => (k x j).map f) hB (ShiftLimits.measurable_symbolCoding hf) hb'
    hs hz (mapProduct hf hprod) (by
      filter_upwards [groupProduct_sites ν b hb hp] with x hx j
      apply (independent_map_iff (k x j) hf hb').mpr
      convert (hx j).comp c hc using 1
      funext g y
      exact he g y)
  exact ⟨l, hl, hg⟩

private theorem prefixAverage_progression (N : ℕ+) (ab : AffineForm)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ M : ℕ+, CoreSpec.prefixAverage M g ≤ C) :
    CoreSpec.prefixAverage N (fun n => g ((ab.1 : ℕ) * n + (ab.2 : ℕ))) ≤
      (((ab.1 : ℕ) : ℝ) + ((ab.2 : ℕ) : ℝ)) * C := by
  let a : ℕ := ab.1
  let b : ℕ := ab.2
  have ha : 0 < a := ab.1.prop
  let M : ℕ+ := ⟨a * (N : ℕ) + b, by positivity⟩
  let q (n : ℕ) := a * n + b
  have hq : Function.Injective q := fun x y hxy =>
    Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel hxy)
  have hsub : (Finset.Icc 1 (N : ℕ)).image q ⊆ Finset.Icc 1 (M : ℕ) := by
    rintro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [q]; exact Nat.succ_le_of_lt (by positivity), by
      change a * n + b ≤ a * (N : ℕ) + b
      gcongr⟩
  have hn : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.prop
  have hm : (0 : ℝ) < (M : ℕ) := by exact_mod_cast M.prop
  change (∑ n ∈ Finset.Icc 1 (N : ℕ), g (q n)) / (N : ℕ) ≤ ((a : ℝ) + b) * C
  rw [← Finset.sum_image (fun x _ y _ e => hq e)]
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (M : ℕ), g n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)
    _ ≤ C * (M : ℕ) := (div_le_iff₀ hm).mp (h M)
    _ ≤ ((a : ℝ) + b) * C * (N : ℕ) := by
      have hN : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast N.prop
      have hmul := mul_le_mul_of_nonneg_left hN (show 0 ≤ (b : ℝ) by positivity)
      change C * ((a * (N : ℕ) + b : ℕ) : ℝ) ≤ _
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hmul hC]

private theorem affineReading_pos {E : Type*} [Zero E] (a : E) (f : ℕ → E)
    (ab : AffineForm) (d : ℕ+) {n : ℕ} (hn : 0 < n) :
    affineReading a f ab d n = divisibilityLift d f ((ab.1 : ℕ) * n + (ab.2 : ℕ)) := by
  have ha : 0 < (ab.1 : ℕ) := ab.1.prop
  have hpos : 0 < (ab.1 : ℕ) * n + (ab.2 : ℕ) := by positivity
  change (if 0 < ((ab.1 : ℕ) : ℤ) * (n : ℤ) + ((ab.2 : ℕ) : ℤ) then
    divisibilityLift d f (((ab.1 : ℕ) : ℤ) * (n : ℤ) + ((ab.2 : ℕ) : ℤ)).toNat
    else a) = _
  have hcast : ((ab.1 : ℕ) : ℤ) * (n : ℤ) + ((ab.2 : ℕ) : ℤ) =
      (((ab.1 : ℕ) * n + (ab.2 : ℕ) : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ite_eq_left (by exact_mod_cast hpos), Int.toNat_natCast]

private theorem tight_affine_lift (N : ℕ → ℕ+) (f : ℕ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (h : AbsolutePrefixMeanBound f C)
    (ab : AffineForm) (d : ℕ+) :
    ExtractSpec.TightLaws (fun k => marginal 0
      (ordinaryEmpiricalLaw (0 : Fin 1 → ℂ)
        (fun n _ => affineReading 0 f ab d n) (N k))) := by
  apply tight_of_mean N 0 _ ((((ab.1 : ℕ) : ℝ) + ((ab.2 : ℕ) : ℝ)) * C)
  intro k
  refine le_trans ?_ (prefixAverage_progression (N k) ab
    (fun n => ‖divisibilityLift d f n‖) (fun _ => norm_nonneg _) C hC
    (lift_mean_bound f C h hC d))
  unfold CoreSpec.prefixAverage
  gcongr with n hn
  change ‖fun _ : Fin 1 => affineReading 0 f ab d n‖ ≤
    ‖divisibilityLift d f ((ab.1 : ℕ) * n + (ab.2 : ℕ))‖
  rw [affineReading_pos 0 f ab d (Finset.mem_Icc.mp hn).1]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl

private theorem recoverCoordinate {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (ν : ProcessLaw E) (hs : Stationary ν) (t : E → ℂ) (r : E → D)
    (ht : Measurable t) (hr : Measurable r)
    (S : ℕ → D → ℂ) (hS : ∀ n, Measurable (S n))
    (h : TendstoInMeasure (ν : Measure (Path E)) (fun n x => S n (r (x 0)))
      atTop (fun x => t (x 0))) :
    ∃ b : D → ℂ, Measurable b ∧ ∀ᵐ x ∂(ν : Measure (Path E)), ∀ j, t (x j) = b (r (x j)) := by
  obtain ⟨s, _, hlim⟩ := h.exists_seq_tendsto_ae
  obtain ⟨b, hb, hrec⟩ := measurable_sequence_limit 0 (S ∘ s) (fun n => hS (s n))
  have he : ∀ᵐ x ∂(ν : Measure (Path E)), t (x 0) = b (r (x 0)) :=
    hlim.mono fun x hx => (hrec (r (x 0)) (t (x 0)) hx).symm
  refine ⟨b, hb, ae_all_iff.mpr fun j => ?_⟩
  let bad : Set E := {a | t a ≠ b (r a)}
  have hbad : MeasurableSet bad := (measurableSet_eq_fun ht (hb.comp hr)).compl
  rw [ae_iff] at he ⊢
  change (ν : Measure _) ((fun x : Path E => x j) ⁻¹' bad) = 0
  rw [← ProbabilityMeasure.map_apply' ν (measurable_pi_apply j).aemeasurable hbad]
  change (marginal j ν : Measure _) bad = 0
  rw [marginal_eq_zero ν hs j]
  exact (ProbabilityMeasure.map_apply' ν (measurable_pi_apply 0).aemeasurable hbad).trans he

private theorem truncationErrorInLimit {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] (a : E) (row : ℕ → E) (N : ℕ → ℕ+) (ν : ProcessLaw E)
    (hν : Tendsto (fun k => ordinaryEmpiricalLaw a row (N k)) atTop (𝓝 ν))
    (T : E → ℂ) (S : ℕ → E → ℂ) (hT : Continuous T) (hS : ∀ D, Continuous (S D))
    (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ D k, CoreSpec.prefixAverage (N k) (fun n => ‖T (row n) - S D (row n)‖) ≤ B D) :
    TendstoInMeasure (ν : Measure (Path E)) (fun D x => S D (x 0)) atTop (fun x => T (x 0)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨η, _, hη, hηδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hε' : 0 < ε / 2 := half_pos hε
  have hη' : 0 < η := by simpa using hη
  filter_upwards [(tendsto_order.mp hB).2 ((ε / 2) * η) (mul_pos hε' hη')] with D hD
  let bad : Set E := {a | ε / 2 < ‖T a - S D a‖}
  have hbad : IsOpen bad := isOpen_lt continuous_const (hT.sub (hS D)).norm
  let G : Set (Path E) := (fun x : Path E => x 0) ⁻¹' bad
  have hG : IsOpen G := hbad.preimage (continuous_apply 0)
  have hb (k : ℕ) : (ordinaryEmpiricalLaw a row (N k) : Measure (Path E)) G ≤ ENNReal.ofReal η := by
    change (ordinaryEmpiricalLaw a row (N k) : Measure (Path E))
      ((fun x : Path E => x 0) ⁻¹' bad) ≤ ENNReal.ofReal η
    rw [← ProbabilityMeasure.map_apply' _ (measurable_pi_apply (0 : ℤ)).aemeasurable hbad.measurableSet]
    change (marginal 0 (ordinaryEmpiricalLaw a row (N k)) : Measure E) bad ≤ _
    rw [ordinary_center _ _ _ hbad.measurableSet]
    refine (prefix_markov (N k) _ (fun _ => norm_nonneg _) _ hε').trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hε').mpr
    rw [mul_comm]
    exact (h D k).trans hD.le
  refine (measure_mono (t := G) ?_).trans
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG).trans
      ((liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently).trans hηδ.le))
  intro x hx
  change ε ≤ dist (S D (x 0)) (T (x 0)) at hx
  change ε / 2 < ‖T (x 0) - S D (x 0)‖
  rw [← dist_eq_norm, dist_comm]
  exact (half_lt_self hε).trans_le hx

private theorem rawTruncation (H f : ℕ → ℂ) (ab : AffineForm) (m : ℕ+) (D n : ℕ)
    (hn : 0 < n) (a : ℂ) :
    affineReading a (TailCriteriaSpec.truncatedConvolution H f D) ab m n =
      ∑ d : Fin D, H (d.val + 1) * affineReading 0 f ab (m * positiveSucc d.val) n := by
  simp_rw [affineReading_pos _ _ _ _ hn]
  have ha : 0 < (ab.1 : ℕ) := ab.1.prop
  exact lift_truncation _ _ _ _ _ (by positivity)

set_option maxHeartbeats 1000000 in
theorem affineFilters_conditional.{u}
    (hAffine : AffineGroupsSpec.affineGroupsStatement.{u}) : affineFiltersStatement.{u} := by
  intro hP l A _ _ _ V hV L C hC H hH ab m a N ν hν
  let f (i : Fin l) (n : ℕ) := L i (V i n)
  let X := affineFilteredRow H f ab m a
  let I := Fin l × ℕ
  let E := (Fin l × ℕ) → Fin 1 → ℂ
  let Y (i : Fin l) (d : ℕ) (n : ℕ) :=
    affineReading (0 : ℂ) (f i) (ab i) (m i * positiveSucc d) n
  let row (n : ℕ) : E := fun (i, d) _ => Nat.casesOn d (X n i) (fun j => Y i j n)
  let deflt : E := fun (i, d) _ => Nat.casesOn d (a i) (fun _ => 0)
  let target (z : E) (i : Fin l) := z (i, 0) 0
  let lifts (z : E) (p : I) := z (p.1, p.2 + 1)
  have ht : Continuous target := continuous_pi fun i =>
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (i, 0))
  have hl : Continuous lifts := continuous_pi fun p => continuous_apply (p.1, p.2 + 1)
  obtain ⟨φ, hφ, hφN, hν⟩ := hν
  change Tendsto (fun k => ordinaryEmpiricalLaw a X (N (φ k))) atTop (𝓝 ν) at hν
  have hpos (i : Fin l) : 0 ≤ C i := (norm_nonneg (f i 1)).trans (by
    simpa [CoreSpec.prefixAverage, f] using hC i 1 Nat.one_pos)
  have htight (p : I) : ExtractSpec.TightLaws (fun k => marginal 0
      (ordinaryEmpiricalLaw (deflt p) (fun n => row n p) (N (φ k)))) := by
    obtain ⟨i, j⟩ := p
    cases j with
    | zero =>
      let b (z : Fin l → ℂ) (_ : Fin 1) := z i
      have hb : Continuous b := continuous_pi fun _ => continuous_apply i
      have hp : Continuous (fun x : Path (Fin l → ℂ) => b (x 0)) :=
        hb.comp (continuous_apply 0)
      apply Extract.weakLimitTight _ (ν.map (fun x => b (x 0)))
      convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hp using 1
      funext k
      change marginal 0 (ordinaryEmpiricalLaw (b a) (b ∘ X) (N (φ k))) = _
      rw [← map_ordinary b hb.measurable a X]
      exact map_comp _ (ShiftLimits.measurable_symbolCoding hb.measurable) (measurable_pi_apply 0)
    | succ j =>
      exact tight_affine_lift (N ∘ φ) (f i) (C i) (hpos i) (hC i) (ab i)
        (m i * positiveSucc j)
  obtain ⟨_, μ, ψ, hψ, hMN, hμ⟩ := Extract.jointExtraction
    (N ∘ φ) deflt (fun _ p n => row n p) hφN htight
  let M := N ∘ φ ∘ ψ
  change Tendsto (fun k => (M k : ℕ)) atTop atTop at hMN
  have hs : Stationary μ := Extract.stationaryLimit deflt (fun _ => row) M μ
    ⟨id, strictMono_id, hMN, hμ⟩
  have htarget : μ.map (symbolCoding target) = ν := by
    have hpath : Continuous (symbolCoding target) :=
      continuous_pi fun j => ht.comp (continuous_apply j)
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hpath
    apply tendsto_nhds_unique h
    apply (hν.comp hψ.tendsto_atTop).congr'
    exact Eventually.of_forall fun j =>
      (map_ordinary target ht.measurable deflt row (M j)).symm
  let ρ := μ.map (symbolCoding lifts)
  have hρ : IsOrdinaryShiftLimit (0 : E) (fun _ n p _ => Y p.1 p.2 n) M ρ := by
    refine ⟨id, strictMono_id, hMN, ?_⟩
    have hpath : Continuous (symbolCoding lifts) :=
      continuous_pi fun j => hl.comp (continuous_apply j)
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hpath
    convert h using 1
    funext j
    exact (map_ordinary lifts hl.measurable deflt row (M j)).symm
  let label := AffineGroupsSpec.fraction ∘ ab
  let label' (p : I) := label p.1
  letI : ∀ p : I, CommRing (A p.1) := fun _ => inferInstance
  letI : ∀ p : I, Algebra ℂ (A p.1) := fun _ => inferInstance
  letI : ∀ p : I, FiniteDimensional ℂ (A p.1) := fun _ => inferInstance
  let ℒ (p : I) (_ : ℕ) : A p.1 →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi fun _ => L p.1
  have hcut : CoreSpec.IsCutoffSequence (fun k => (M k : ℕ)) := ⟨fun k => (M k).prop, hMN⟩
  have hlt (p : I) : PhaseClassSpec.IsTight _ hcut
      (fun k => CoreSpec.observe (V p.1) (ℒ p k)) := by
    apply (Extract.tightNormTails M 0 _ hMN).mpr
    apply tight_of_mean M 0 _ (C p.1)
    intro k
    refine le_trans ?_ (hC p.1 (M k) (M k).prop)
    unfold CoreSpec.prefixAverage
    gcongr with n hn
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  let raw (k : ℕ) (z : ℤ) (p : I) :=
    affineReading (0 : Fin 1 → ℂ) (CoreSpec.observe (V p.1) (ℒ p k))
      (ab p.1) (m p.1 * positiveSucc p.2) z
  -- The signed affine row agrees with the extracted row on positive centres.
  have hρ' : IsPrefixLimit M (fun k => ShiftLimits.ProcessSpec.empiricalLaw (raw k) (M k)) ρ := by
    obtain ⟨s, hs, hsρ⟩ := hρ
    refine ⟨s, hs, ?_⟩
    change ShiftLimits.ProcessSpec.IsShiftLimitAlong (fun k => raw (s k)) (M ∘ s) ρ
    refine (ComplexShiftLimits.ShiftLaws.nonpositiveConvention
      (fun _ => CoreSpec.signedExtension (0 : E) (fun n p _ => Y p.1 p.2 n))
      (fun k => raw (s k)) (M ∘ s) ρ ?_).mp hsρ
    intro k z hz
    have hn : 0 < z.toNat := by omega
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
    funext p j
    simp only [CoreSpec.signedExtension, ite_eq_left hz]
    rw [← hcast]
    simp only [Y, raw, Int.toNat_natCast, affineReading_pos _ _ _ _ hn,
      ShiftLawSpec.divisibilityLift]
    split_ifs <;> rfl
  obtain ⟨k, hk, hg⟩ := hAffine hP (A := fun p : I => A p.1)
    (fun p => V p.1) (fun p => hV p.1) (fun _ => 1) M hcut ℒ hlt
    (fun p => ab p.1) (fun p => m p.1 * positiveSucc p.2) 0 ρ hρ'
  let S (i : Fin l) (D : ℕ) (v : ℕ → Fin 1 → ℂ) :=
    ∑ d : Fin D, H i (d.val + 1) * v d.val 0
  have hS (i : Fin l) (D : ℕ) : Continuous (S i D) := continuous_finsetSum _ fun d _ =>
    continuous_const.mul ((continuous_apply (0 : Fin 1)).comp (continuous_apply d.val))
  let v (i : Fin l) (z : E) (d : ℕ) := z (i, d + 1)
  have hv (i : Fin l) : Continuous (v i) := continuous_pi fun d => continuous_apply (i, d + 1)
  have hrec (i : Fin l) : ∃ b : (ℕ → Fin 1 → ℂ) → ℂ, Measurable b ∧
      ∀ᵐ x ∂(μ : Measure (Path E)), ∀ j, target (x j) i = b (v i (x j)) := by
    apply recoverCoordinate μ hs (fun z => target z i) (v i)
      ((continuous_apply i).comp ht).measurable (hv i).measurable (S i)
      (fun D => (hS i D).measurable)
    let B (D : ℕ) := (((ab i).1 : ℕ) + ((ab i).2 : ℕ) : ℝ) *
      (C i * reciprocalKernelTail (H i) D / (m i : ℕ))
    apply truncationErrorInLimit deflt row M μ hμ _ _
      ((continuous_apply i).comp ht) (fun D => (hS i D).comp (hv i)) B
    · simpa [B] using (tendsto_const_nhds (x := (((ab i).1 : ℕ) + ((ab i).2 : ℕ) : ℝ))).mul
        ((tendsto_const_nhds.mul (ArithmeticShiftLaws.reciprocalKernelTail_tendsto_zero _ (hH i))).div_const
          ((m i : ℕ) : ℝ))
    · intro D s
      let Z (n : ℕ) := affineReading (a i) (TailCriteriaSpec.truncatedConvolution (H i) (f i) D)
        (ab i) (m i) n
      have htail : CoreSpec.prefixAverage (M s) (fun n => ‖X n i - Z n‖) ≤ B D := by
        simpa [B, X, affineFilteredRow, Z] using
          ArithmeticShiftLaws.affineFilterTailBound (H i) (f i) (C i) (hC i)
            (hH i) (ab i) (m i) 0 (a i) D (M s) (M s).prop
      refine le_trans (le_of_eq ?_) htail
      unfold CoreSpec.prefixAverage
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      change ‖X n i - (∑ d : Fin D, H i (d.val + 1) * Y i d.val n)‖ = ‖X n i - Z n‖
      rw [← rawTruncation (H i) (f i) (ab i) (m i) D n (Finset.mem_Icc.mp hn).1 (a i)]
  choose b hb he using hrec
  let out (z : E) (i : Fin l) := b i (fun d => z (i, d))
  have hout : Measurable out := measurable_pi_iff.mpr fun i =>
    (hb i).comp (measurable_pi_iff.mpr fun d => measurable_pi_apply (i, d))
  have hmap : ρ.map (symbolCoding out) = ν := by
    rw [map_comp _ (ShiftLimits.measurable_symbolCoding hl.measurable)
      (ShiftLimits.measurable_symbolCoding hout), ← htarget]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr he] with x hx
    funext j i
    exact (hx i j).symm
  let c (g : ℚ) (z : {p : I // label' p = g} → Fin 1 → ℂ)
      (i : {i : Fin l // label i = g}) : ℂ := b i (fun d => z ⟨(i, d), i.2⟩)
  have hc (g : ℚ) : Measurable (c g) := measurable_pi_iff.mpr fun i =>
    (hb i).comp (measurable_pi_iff.mpr fun d => measurable_pi_apply (⟨(i, d), i.2⟩ : {p : I // label' p = g}))
  obtain ⟨k', hk', hg'⟩ := group_map ρ hk (groupProjection label')
    (measurable_groupProjection label') hg out hout (groupProjection label)
    (measurable_groupProjection label) c hc (fun _ _ => rfl)
  rw [hmap] at hk' hg'
  exact ⟨k', hk', hg', recoveredHasProduct ν hk'⟩

theorem ordinaryFilters_conditional.{u}
    (hAffine : AffineGroupsSpec.affineGroupsStatement.{u}) : ordinaryFiltersStatement.{u} := by
  intro hP l A _ _ _ V hV L C hC H hH m a N ν hν
  let ab : Fin l → AffineForm := fun _ => ⟨1, 0⟩
  have h : IsOrdinaryShiftLimit a
      (fun _ => affineFilteredRow H (fun i n => L i (V i n)) ab m a) N ν := by
    obtain ⟨φ, hφ, hN, ht⟩ := hν
    refine ⟨φ, hφ, hN, ?_⟩
    convert ht using 1
    funext k
    apply ordinary_congr_positive
    intro n hn
    funext i
    change affineReading (a i) (CoreSpec.dirichletConvolution (H i) (fun n => L i (V i n)))
      (ab i) (m i) n = _
    rw [affineReading_pos _ _ _ _ hn]
    simp [ab, FilterTransferSpec.filteredRow]
  obtain ⟨_, _, _, hp⟩ := affineFilters_conditional hAffine hP l V hV L C hC H hH ab m a N ν h
  exact hp

end

end ArithmeticShiftLaws.Filters

universe v8_closure_f947a98dc3b7d87c_u0
theorem _root_.«ArithmeticShiftLaws».«Filters».«affineFilters» : _root_.«ArithmeticShiftLaws».«FiltersSpec».«affineFiltersStatement».{v8_closure_f947a98dc3b7d87c_u0} :=
  @_root_.«ArithmeticShiftLaws».«Filters».«affineFilters_conditional».{v8_closure_f947a98dc3b7d87c_u0} (@_root_.«ArithmeticShiftLaws».«AffineGroups».«affineGroups».{v8_closure_f947a98dc3b7d87c_u0})
theorem _root_.«ArithmeticShiftLaws».«Filters».«filters» : _root_.«ArithmeticShiftLaws».«FiltersSpec».«filtersStatement» :=
  @_root_.«ArithmeticShiftLaws».«Filters».«filters_conditional»
theorem _root_.«ArithmeticShiftLaws».«Filters».«ordinaryFilters» : _root_.«ArithmeticShiftLaws».«FiltersSpec».«ordinaryFiltersStatement».{v8_closure_f947a98dc3b7d87c_u0} :=
  @_root_.«ArithmeticShiftLaws».«Filters».«ordinaryFilters_conditional».{v8_closure_f947a98dc3b7d87c_u0} (@_root_.«ArithmeticShiftLaws».«AffineGroups».«affineGroups».{v8_closure_f947a98dc3b7d87c_u0})
