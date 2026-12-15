import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingReport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace OrdinaryV89.CodingReport

open CodingReportSpec CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingVersionsSpec CodingInvariantSpec CodingScoresSpec ApEntropyDefsSpec

open private logHeight_atTop walkLength_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private walk_lower prime_dvd_iff_valuation from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDensity

noncomputable section

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

/-- Once the side information fixes the length, every conditional word is
supported on words padded at that length. -/
private theorem paddedEntropy {Ω α : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] {G : MeasurableSpace Ω}
    (μ : @Measure Ω m) [@IsProbabilityMeasure Ω m μ] (hG : G ≤ m)
    {b : ℕ} {A : Ω → Fin b → Option α} {K : Ω → ℕ}
    (hA : Measurable[m] A) (hK : Measurable[G] K)
    (hpad : ∀ y j, K y ≤ j.val → A y j = none) :
    @conditionalEntropy _ Ω m μ G A ≤
      @lintegral Ω m μ (fun y => ENNReal.ofReal ((K y : ℝ) * Real.log (Fintype.card (Option α)))) := by
  classical
  letI : MeasurableSpace Ω := m
  have hzero (a : Fin b → Option α) :
      ∀ᵐ y ∂μ, (∃ j, K y ≤ j.val ∧ a j ≠ none) → conditionalLaw μ G A y a = 0 := by
    let S : Set Ω := {y | ∃ j, K y ≤ j.val ∧ a j ≠ none}
    have hSG : MeasurableSet[G] S := by
      have he : S = ⋃ j : Fin b, {y | K y ≤ j.val ∧ a j ≠ none} := by
        ext y
        simp [S]
      rw [he]
      -- The fibers used here are subsets of the discrete length space.
      apply MeasurableSet.iUnion
      intro j
      exact hK ((Set.to_countable {n : ℕ | n ≤ j.val ∧ a j ≠ none}).measurableSet)
    have hS : MeasurableSet[m] S := hG S hSG
    have hempty : S ∩ A ⁻¹' {a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨⟨j, hj, hne⟩, ha⟩
      exact hne ((congrFun (Set.mem_singleton_iff.mp ha) j).symm.trans (hpad y j hj))
    have hi := OrdinaryV89.conditionalLaw_setLIntegral (m := m) μ hG hA a hSG
    rw [hempty, measure_empty] at hi
    have hzm := (ENNReal.measurable_ofReal.comp
      ((OrdinaryV89.conditionalLaw_measurable (m := m) μ G A a).mono hG le_rfl))
    have hz := (lintegral_eq_zero_iff hzm).mp hi
    have hp := OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA
    filter_upwards [(ae_restrict_iff' hS).mp hz, hp] with y hy hpy hs
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hy hs)) (hpy.1 a)
  unfold conditionalEntropy
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.mpr hzero,
    OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with y hy hp
  let E := Function.support (conditionalLaw μ G A y)
  have hcount : E.ncard ≤ Fintype.card (Option α) ^ K y := by
    let : Fintype E := (Set.toFinite E).fintype
    let take : E → Fin (K y) → Option α := fun a j =>
      if hj : j.val < b then a.val ⟨j.val, hj⟩ else none
    have hinj : Function.Injective take := by
      intro a a' he
      apply Subtype.ext
      funext j
      by_cases hj : j.val < K y
      · have eq := congrFun he (⟨j.val, hj⟩ : Fin (K y))
        simpa [take, j.isLt] using eq
      · have hnone (a : E) : a.val j = none := by
          by_contra hne
          exact a.property (hy a ⟨j, Nat.le_of_not_gt hj, hne⟩)
        rw [hnone a, hnone a']
    have hc := Fintype.card_le_of_injective take hinj
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_fun, Fintype.card_fin] using hc
  have hpos : 0 < E.ncard := by
    apply (Set.ncard_pos (Set.toFinite E)).mpr
    by_contra h
    have hall : ∀ a, conditionalLaw μ G A y a = 0 := fun a =>
      not_not.mp (fun hn => h ⟨a, hn⟩)
    have hsum := hp.2
    simp [hall] at hsum
  calc
    _ ≤ ENNReal.ofReal (Real.log (E.ncard : ℝ)) :=
      ApEntropy.entropySupportBound hp (Set.toFinite _)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.log_pow, ← Nat.cast_pow]
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcount)

private theorem fixedScore_measurable (H : ℕ) (C : ℝ) (w : Marks H C) :
    Measurable (score H C w) := by
  let f := fun x : Marks H C × ProfiniteInt => score H C x.1 x.2
  have hf : Measurable f := CodingDraws.measurable_score H C
  have hw : Measurable (Prod.mk w : ProfiniteInt → Marks H C × ProfiniteInt) :=
    measurable_prodMk_left
  change Measurable (f ∘ Prod.mk w)
  exact hf.comp hw

private theorem measurable_positionScore {Ω : Type*} [m : MeasurableSpace Ω]
    (P : PrefixModel Ω) (H N : ℕ) (C : ℝ) (w : Marks H C)
    (hpool : ∀ p ∈ pool H C, p.val ≤ N) (j : ℤ) :
    Measurable[P.toPrefixData.lowPrimeInformation N] (fun y => positionScore P H C w y j) := by
  classical
  let G := P.toPrefixData.lowPrimeInformation N
  letI : MeasurableSpace Ω := m
  let visible (y : Ω) : ProfiniteInt := fun p => if p.val ≤ N then P.z y p else 0
  have hv : Measurable[G] visible := by
    refine @Measurable.of_eval Ω Nat.Primes PrimeIntegers G _ visible ?_
    intro p
    by_cases hp : p.val ≤ N
    · let i : {p : Nat.Primes // (p.val : ℝ) ≤ (N : ℝ)} := ⟨p, by exact_mod_cast hp⟩
      have hi := le_iSup (fun q : {p : Nat.Primes // (p.val : ℝ) ≤ (N : ℝ)} =>
        MeasurableSpace.comap (fun y => P.z y q.val) inferInstance) i
      have hm : Measurable[G] (fun y => P.z y p) :=
        (comap_measurable (fun y => P.z y p)).mono (hi.trans le_sup_right) le_rfl
      simpa [visible, hp] using hm
    · simp [visible, hp]
  have hscore := fixedScore_measurable H C w
  have hconst : Measurable[G] (fun _ : Ω => (j : ProfiniteInt)) := measurable_const
  have hl : Measurable[G] (fun y => score H C w (visible y + (j : ProfiniteInt))) :=
    hscore.comp (hv.add hconst)
  have heq (y : Ω) : positionScore P H C w y j =
      score H C w (visible y + (j : ProfiniteInt)) := by
    unfold positionScore score
    apply Finset.sum_congr rfl
    intro p _
    have hp : (P.z y + (j : ProfiniteInt)) p.val =
        (visible y + (j : ProfiniteInt)) p.val := by
      change P.z y p.val + (j : ProfiniteInt) p.val =
        visible y p.val + (j : ProfiniteInt) p.val
      simp [visible, hpool p.val p.property]
    have hd : ProfiniteInt.Divides p.val.val (P.z y + (j : ProfiniteInt)) ↔
        ProfiniteInt.Divides p.val.val (visible y + (j : ProfiniteInt)) := by
      rw [prime_dvd_iff_valuation, prime_dvd_iff_valuation]
      change (1 : WithTop ℤ) ≤ LocalUniformity.Compatible.valuation p.val.val
          ((P.z y + (j : ProfiniteInt)) p.val) ↔ _
      unfold CodingWeightSpec.valuation
      rw [hp]
    simp only [valuationNat, hp, hd]
  exact (funext heq).symm ▸ hl

private theorem profiniteMarginal {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    (t : Cutoff) : (P.M t).map P.z = ProfiniteInt.haar := by
  have h := congrArg (Measure.map (Prod.snd : ℝ × ProfiniteInt → ProfiniteInt)) (P.joint_law t)
  rw [Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z), Measure.map_snd_prod] at h
  have hu : uniformPrefix t univ = 1 := by
    unfold uniformPrefix
    rw [ProbabilityTheory.cond_apply measurableSet_Ioc, inter_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr t.property).ne' ENNReal.ofReal_ne_top
  simpa [hu, Function.comp_def] using h

private theorem scoreTail_measurableSet (H : ℕ) (C : ℝ) (w : Marks H C) (s : ℝ) :
    MeasurableSet {z | s ≤ score H C w z} := by
  change MeasurableSet ((score H C w) ⁻¹' Set.Ici s)
  exact (fixedScore_measurable H C w) (measurableSet_Ici (a := s))

theorem report_conditional : ReportStatement := by
  classical
  intro Ω m P O H N C w s t ht hpool
  dsimp only
  let G := P.toPrefixData.lowPrimeInformation N
  letI : MeasurableSpace Ω := m
  let m' := P.toPrefixData.completedSpace
  letI : MeasurableSpace Ω := m
  let ν := completedPrefix P.toPrefixData t ht
  let A := addresses P H N C w s
  let msg := message O H N C w s
  let Z := scoreTail H C w s
  let L := Real.log (2 + ((Set.range O.V).ncard : ℝ))
  have hG : G ≤ m' := CodingModel.information_le_completed P.toPrefixData N
  have hhit (i : Slot N) : MeasurableSet[G] {y | i ∈ A y} := by
    simp only [A, addresses, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_le measurable_const (measurable_positionScore P H N C w hpool (address i))
  have hA : Measurable[G] A := by
    refine @measurable_to_countable' (Finset (Slot N)) Ω _ _ G A ?_
    intro a
    have he : A ⁻¹' {a} = ⋂ i : Slot N, {y | i ∈ A y ↔ i ∈ a} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact Finset.ext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ a
    · simpa [hi] using hhit i
    · have hc : MeasurableSet[G] {y | i ∉ A y} := (hhit i).compl
      simpa only [hi, iff_false] using hc
  let letters (y : Ω) (i : Slot N) : ↥(alphabet O) :=
    ⟨letter O (address i) y, by
      rw [alphabet, Set.Finite.mem_toFinset]
      exact ⟨shift P (address i) y, rfl⟩⟩
  have hletters : Measurable[m'] letters := by
    refine @Measurable.of_eval Ω (Slot N) (fun _ => ↥(alphabet O)) m' _ letters ?_
    intro i
    have hi : Measurable[m'] (letter O (address i)) :=
      (CodingObservable.letter_properties O (address i)).1
    exact hi.subtype_mk
  have hmsg : Measurable[m'] msg := by
    let pack (a : Finset (Slot N) × (Slot N → ↥(alphabet O))) (j : Slot N) :
        Option ↥(alphabet O) :=
      (a.1.sort[j.val]?).map a.2
    exact (measurable_of_countable pack).comp ((hA.mono hG le_rfl).prodMk hletters)
  refine ⟨hA, hmsg, ?_⟩
  change @conditionalEntropyReal _ Ω m' ν G msg ≤ (3 * (N : ℝ) + 1) * L * Z.toReal
  have hν (S : Set Ω) (hS : MeasurableSet[m'] S) : ν S = P.M t S :=
    trim_measurableSet_eq _ hS
  letI : @IsProbabilityMeasure Ω m' ν := ⟨(hν univ MeasurableSet.univ).trans (P.probability t).measure_univ⟩
  have hhitmass (i : Slot N) : ν {y | i ∈ A y} = Z := by
    let F : Set ProfiniteInt := {z | s ≤ score H C w z}
    have hF : MeasurableSet F := scoreTail_measurableSet H C w s
    let g : ProfiniteInt → ProfiniteInt := fun z => (address i : ProfiniteInt) + z
    have hg : Measurable g := (continuous_const.add continuous_id).measurable
    have he : {y | i ∈ A y} = (g ∘ P.z) ⁻¹' F := by
      ext y
      change i ∈ (Finset.univ.filter fun j => s ≤ positionScore P H C w y (address j)) ↔
        s ≤ score H C w ((address i : ProfiniteInt) + P.z y)
      have hj : (s ≤ positionScore P H C w y (address i)) ↔
          s ≤ score H C w ((address i : ProfiniteInt) + P.z y) := by
        rw [positionScore, add_comm (P.z y)]
      exact ⟨fun h => hj.mp (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj.mpr h⟩⟩
    rw [hν _ (hG _ (hhit i)), he, ← Measure.map_apply (hg.comp P.measurable_z) hF,
      ← Measure.map_map hg P.measurable_z, profiniteMarginal, ProfiniteInt.haar_translation]
    rfl
  have hpad (y : Ω) (j : Slot N) (hj : (A y).card ≤ j.val) : msg y j = none := by
    simp only [msg, message]
    rw [List.getElem?_eq_none (by simpa only [Finset.length_sort] using hj)]
    rfl
  have hent := paddedEntropy (m := m') ν hG hmsg
    ((measurable_of_countable (Finset.card : Finset (Slot N) → ℕ)).comp hA) hpad
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (Set.range O.V).ncard])
  have hcard : Real.log (Fintype.card (Option ↥(alphabet O))) ≤ L := by
    rw [Fintype.card_option, Fintype.card_coe, alphabet,
      ← Set.ncard_eq_toFinset_card _ O.finite_range, Nat.cast_add, Nat.cast_one]
    apply Real.log_le_log
    · have hq : (0 : ℝ) ≤ (Set.range O.V).ncard := Nat.cast_nonneg _
      linarith
    · linarith
  letI : MeasurableSpace Ω := m'
  let cost (i : Slot N) : Ω → ℝ≥0∞ :=
    ({y | i ∈ A y} : Set Ω).indicator (fun _ => ENNReal.ofReal L)
  have hcost (i : Slot N) : Measurable[m'] (cost i) := measurable_const.indicator (hG _ (hhit i))
  have hsum (y : Ω) : ENNReal.ofReal (((A y).card : ℝ) * L) = ∑ i, cost i y := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hfilter : Finset.univ.filter (fun i => i ∈ A y) = A y :=
      Finset.filter_mem_eq_of_subset (Finset.subset_univ _)
    calc
      _ = ∑ _i ∈ A y, ENNReal.ofReal L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Slot N, if i ∈ A y then ENNReal.ofReal L else 0 := by
        simpa only [hfilter] using
          (Finset.sum_filter (s := Finset.univ) (fun i => i ∈ A y) (fun _ => ENNReal.ofReal L))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ A y <;> simp [cost, hi]
  have hintegral :
      (∫⁻ y, ENNReal.ofReal (((A y).card : ℝ) * L) ∂ν) = (3 * N + 1 : ℕ) * (ENNReal.ofReal L * Z) := by
    simp_rw [hsum]
    rw [lintegral_finsetSum _ (fun i _ => hcost i)]
    have hc (i : Slot N) : (∫⁻ y, cost i y ∂ν) = ENNReal.ofReal L * Z := by
      exact (lintegral_indicator_const (hG _ (hhit i)) _).trans
        (congrArg (ENNReal.ofReal L * ·) (hhitmass i))
    simp [hc, Finset.sum_const, nsmul_eq_mul]
  have hZ : Z ≠ ⊤ := measure_ne_top _ _
  have hfinal : ENNReal.ofReal ((3 * (N : ℝ) + 1) * L * Z.toReal) =
      (3 * N + 1 : ℕ) * (ENNReal.ofReal L * Z) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hZ, mul_assoc]
    norm_cast
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [hfinal, ← hintegral]
  exact hent.trans (lintegral_mono fun y =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)))

theorem entropySaving_conditional : SavingStatement := by
  intro C D hD hCD
  have hC : 1 < C := by linarith
  let γ : ℝ := 1 / (200000 * C)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγsmall : γ ≤ 1 / 200000 := by
    dsimp [γ]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  refine ⟨γ / 2, div_pos hγ (by norm_num), ?_⟩
  intro H k M₀ entropy q hH hM₀ hsmall
  dsimp only
  intro hNlog hE
  let K := Real.log (2 + (q : ℝ))
  have hK : 0 ≤ K := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  have hL := logHeight_atTop.comp hH
  have hgrowth : Tendsto (fun n => Real.exp (γ * logHeight (H n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop hγ)
  filter_upwards [hH.eventually (walk_lower (lt_trans zero_lt_one hC)),
    hL.eventually_gt_atTop 1, hNlog, hE, hgrowth.eventually_ge_atTop (max 2 (4 * K)),
    hsmall.eventually (Iio_mem_nhds hγ)] with n hx hLn hNl he hg hs
  let L := logHeight (H n)
  let X := (walkLength (H n) C : ℝ) * logLogHeight (H n)
  let N := ⌈(H n : ℝ) * CodingCellSpec.cellLeft (H n) (k n)⌉₊
  let M := M₀ n * Real.exp (2 * X)
  change M * (1 + entropy n) / (N : ℝ) ≤ (N : ℝ) ^ (-(γ / 2))
  change γ * L ≤ X at hx
  change 1 < L at hLn
  change Real.log (N : ℝ) ≤ 1.002 * L at hNl
  change entropy n ≤ (3 * (N : ℝ) + 1) * K * Real.exp (-6 * X) at he
  change max 2 (4 * K) ≤ Real.exp (γ * L) at hg
  have hLpos : 0 < L := by linarith
  have hell : 0 < logLogHeight (H n) := Real.log_pos hLn
  have hT : 1 ≤ CodingCellSpec.cellLeft (H n) (k n) :=
    Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hell.le))
  have hHN : (H n : ℝ) ≤ N :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hT).trans (Nat.le_ceil _)
  have hHpos : (0 : ℝ) < H n := by
    have hn : H n ≠ 0 := by
      intro h
      simp [L, logHeight, h] at hLpos
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hNpos : (0 : ℝ) < N := hHpos.trans_le hHN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.cast_pos.mp hNpos)
  have hLN : L ≤ Real.log (N : ℝ) := Real.log_le_log hHpos hHN
  have hMu : Real.log (M₀ n) ≤ γ * L :=
    ((div_lt_iff₀ hLpos).mp hs).le
  have hMpos : 0 < M₀ n := zero_lt_one.trans_le (hM₀ n)
  have hM : M = Real.exp (Real.log (M₀ n) + 2 * X) := by
    rw [Real.exp_add, Real.exp_log hMpos]
  have hX0 : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hell.le
  have hXu : X ≤ L / 100000 := by
    have hb := walkLength_bound hLn (zero_lt_one.trans hC)
    change (walkLength (H n) C : ℝ) * (C * logLogHeight (H n)) ≤
      (1 / 100000 : ℝ) * L at hb
    have hcX : X ≤ X * C := le_mul_of_one_le_right hX0 hC.le
    have hXC : X * C = (walkLength (H n) C : ℝ) * (C * logLogHeight (H n)) := by
      dsimp [X]
      ring
    rw [hXC] at hcX
    linarith
  have hpart₁ : M / (N : ℝ) ≤ Real.exp (-2 * γ * L) := by
    rw [hM, ← Real.exp_log hNpos, ← Real.exp_sub, Real.exp_le_exp]
    have hγL := mul_le_mul_of_nonneg_right hγsmall hLpos.le
    linarith
  have hpart₂ : M * entropy n / (N : ℝ) ≤ Real.exp (-2 * γ * L) := by
    have hscale : (3 * (N : ℝ) + 1) * K * Real.exp (-6 * X) ≤
        (N : ℝ) * ((4 * K) * Real.exp (-6 * X)) := by
      calc
        _ ≤ (4 * (N : ℝ)) * K * Real.exp (-6 * X) := by gcongr; linarith
        _ = _ := by ring
    have hm : 0 ≤ M := by rw [hM]; positivity
    calc
      _ ≤ M * ((N : ℝ) * ((4 * K) * Real.exp (-6 * X))) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (he.trans hscale) hm) hNpos.le
      _ = M * ((4 * K) * Real.exp (-6 * X)) := by field_simp
      _ ≤ M * (Real.exp (γ * L) * Real.exp (-6 * X)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hg) (Real.exp_pos _).le) hm
      _ = Real.exp (Real.log (M₀ n) + 2 * X + (γ * L + -6 * X)) := by
        rw [hM, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ = M / (N : ℝ) + M * entropy n / (N : ℝ) := by ring
    _ ≤ 2 * Real.exp (-2 * γ * L) := by linarith
    _ ≤ Real.exp (γ * L) * Real.exp (-2 * γ * L) :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hg) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hNl hγ.le]

/-- The ordered slots enumerate the entire inclusive signed block. -/
theorem address_range (N : ℕ) : Set.range (@address N) = Set.Icc (-(N : ℤ)) (2 * (N : ℤ)) := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    change -(N : ℤ) ≤ (i.val : ℤ) - N ∧ (i.val : ℤ) - N ≤ 2 * (N : ℤ)
    have hi := i.isLt
    omega
  · rintro ⟨hlo, hhi⟩
    let i := (j + (N : ℤ)).toNat
    have hi : (i : ℤ) = j + (N : ℤ) := Int.toNat_of_nonneg (by omega)
    exact ⟨⟨i, by omega⟩, by change (i : ℤ) - N = j; omega⟩

/-- At the localized scale every pool coordinate is available to the reader. -/
theorem eventually_pool_visible (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ → ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ pool (H n) C,
      p.val ≤ ⌈(H n : ℝ) * CodingCellSpec.cellLeft (H n) (k n)⌉₊ := by
  have hL := logHeight_atTop.comp hH
  filter_upwards [hH.eventually (CodingBins.separatedPrimes C D hD hCD ∅),
    hL.eventually_gt_atTop 1] with n hsep hLn p hp
  have hbound : p.val ≤ H n := hsep.2.2 p (Finset.mem_union_left _ hp)
  have hell : 0 < logLogHeight (H n) := Real.log_pos hLn
  have hT : 1 ≤ CodingCellSpec.cellLeft (H n) (k n) :=
    Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hell.le))
  have hHN : (H n : ℝ) ≤ (⌈(H n : ℝ) * CodingCellSpec.cellLeft (H n) (k n)⌉₊ : ℕ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hT).trans (Nat.le_ceil _)
  exact hbound.trans (by exact_mod_cast hHN)

/-- Apply the finite message bound at the selected cell cutoff using the
Haar tail bound supplied by the deterministic choice of marks. -/
theorem report_at_cell {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : ℕ → PrefixModel Ω) (O : ∀ n, Observable (Q n))
    (H k : ℕ → ℕ) (C D τ : ℝ) (hD : 1 < D) (hCD : D + 20 < C) (w : ∀ n, Marks (H n) C)
    (hH : Tendsto H atTop atTop)
    (htail : ∀ᶠ n in atTop, scoreTail (H n) C (w n) (τ * walkLength (H n) C) ≤
      ENNReal.ofReal (Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n))))) :
    ∀ᶠ n in atTop,
      let P := Q n
      let T : Cutoff := ⟨CodingCellSpec.cellLeft (H n) (k n), Real.exp_pos _⟩
      let N := ⌈(H n : ℝ) * T.val⌉₊
      let s := τ * walkLength (H n) C
      let A := addresses P (H n) N C (w n) s
      let msg := message (O n) (H n) N C (w n) s
      let ν := completedPrefix P.toPrefixData T
        (CodingModel.prefix_absolutelyContinuous P.toPrefixData T)
      Measurable[P.toPrefixData.lowPrimeInformation N] A ∧
      Measurable[P.toPrefixData.completedSpace] msg ∧
      @conditionalEntropyReal _ Ω P.toPrefixData.completedSpace ν
        (P.toPrefixData.lowPrimeInformation N) msg ≤
        (3 * (N : ℝ) + 1) * Real.log (2 + ((Set.range (O n).V).ncard : ℝ)) *
          Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n))) := by
  filter_upwards [eventually_pool_visible C D hD hCD hH k, htail] with n hp htail'
  dsimp only
  let T : Cutoff := ⟨CodingCellSpec.cellLeft (H n) (k n), Real.exp_pos _⟩
  let N := ⌈(H n : ℝ) * T.val⌉₊
  let s := τ * walkLength (H n) C
  obtain ⟨ha, hm, hb⟩ := report_conditional (O n) (H n) N C (w n) s T
    (CodingModel.prefix_absolutelyContinuous (Q n).toPrefixData T) hp
  refine ⟨ha, hm, hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_left
  · exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le htail'
  · have hq : (0 : ℝ) ≤ (Set.range (O n).V).ncard := Nat.cast_nonneg _
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))

/-- The saving for the entropy of the actual padded report along the diagonal. -/
theorem saving_at_cell {Ω : Type*} [m : MeasurableSpace Ω] (C D : ℝ)
    (hD : 1 < D) (hCD : D + 20 < C) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (Q : ℕ → PrefixModel Ω) (O : ∀ n, Observable (Q n))
        (H k : ℕ → ℕ) (M₀ : ℕ → ℝ) (τ : ℝ) (w : ∀ n, Marks (H n) C),
        (∀ n, (O n).V = (O 0).V) →
        Tendsto H atTop atTop →
        (∀ n, 1 ≤ M₀ n) →
        Tendsto (fun n => Real.log (M₀ n) / logHeight (H n)) atTop (𝓝 0) →
        (∀ᶠ n in atTop, Real.log (⌈(H n : ℝ) * CodingCellSpec.cellLeft (H n) (k n)⌉₊ : ℕ) ≤
          1.002 * logHeight (H n)) →
        (∀ᶠ n in atTop, scoreTail (H n) C (w n) (τ * walkLength (H n) C) ≤
          ENNReal.ofReal (Real.exp (-6 * ((walkLength (H n) C : ℝ) * logLogHeight (H n))))) →
        ∀ᶠ n in atTop,
          let P := Q n
          let T : Cutoff := ⟨CodingCellSpec.cellLeft (H n) (k n), Real.exp_pos _⟩
          let N := ⌈(H n : ℝ) * T.val⌉₊
          let s := τ * walkLength (H n) C
          let ν := completedPrefix P.toPrefixData T
            (CodingModel.prefix_absolutelyContinuous P.toPrefixData T)
          let K := @conditionalEntropyReal _ Ω P.toPrefixData.completedSpace ν
            (P.toPrefixData.lowPrimeInformation N) (message (O n) (H n) N C (w n) s)
          let M := M₀ n * Real.exp (2 * ((walkLength (H n) C : ℝ) * logLogHeight (H n)))
          M * (1 + K) / (N : ℝ) ≤ (N : ℝ) ^ (-κ) := by
  obtain ⟨κ, hκ, hs⟩ := entropySaving_conditional C D hD hCD
  refine ⟨κ, hκ, ?_⟩
  intro Q O H k M₀ τ w hV hH hM hsmall hsize htail
  let K (n : ℕ) : ℝ :=
    let P := Q n
    let T : Cutoff := ⟨CodingCellSpec.cellLeft (H n) (k n), Real.exp_pos _⟩
    let N := ⌈(H n : ℝ) * T.val⌉₊
    let s := τ * walkLength (H n) C
    let ν := completedPrefix P.toPrefixData T
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData T)
    @conditionalEntropyReal _ Ω P.toPrefixData.completedSpace ν
      (P.toPrefixData.lowPrimeInformation N) (message (O n) (H n) N C (w n) s)
  refine hs H k M₀ K (Set.range (O 0).V).ncard hH hM hsmall hsize ?_
  filter_upwards [report_at_cell Q O H k C D τ hD hCD w hH htail] with n h
  simpa only [hV n] using h.2.2


end

end OrdinaryV89.CodingReport

universe v8_closure_5248908fd5c29b11_u0
theorem _root_.«OrdinaryV89».«CodingReport».«entropySaving» : _root_.«OrdinaryV89».«CodingReportSpec».«SavingStatement» :=
  @_root_.«OrdinaryV89».«CodingReport».«entropySaving_conditional»
theorem _root_.«OrdinaryV89».«CodingReport».«report» : _root_.«OrdinaryV89».«CodingReportSpec».«ReportStatement».{v8_closure_5248908fd5c29b11_u0} :=
  @_root_.«OrdinaryV89».«CodingReport».«report_conditional».{v8_closure_5248908fd5c29b11_u0}
