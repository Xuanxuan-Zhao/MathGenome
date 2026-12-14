import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TransferCriterion
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Last
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Iter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dil
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Last
open Filter Set Asymptotics
open scoped BigOperators Topology

namespace LocalUniformity.TransferCriterion

open TerminalDataSpec SpScaleSpec

noncomputable section

universe u v

/-- The parameters and the test after the single insertion of all bands.
The choice of constants precedes all the sequences in the implication. -/
theorem initialWeightedTest
    {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable basis F) {η₀ bg : ℝ} {C C₁ : ℕ}
    (hη₀ : 0 < η₀) (hbg : 2 ≤ bg) (hC : 2 ≤ C) (hC₁ : 2 ≤ C₁) :
    ∃ (T : TerminalParameters) (η : ℝ),
      IsAdmissible T ∧ T.bGraph = bg ∧ T.C = C ∧ T.C₁ = C₁ ∧
      bg + 2 ≤ T.b₁ ∧ SchedSpec.fixedExponents T.b₁ T.B₁ T.b₂ T.B T.aStar ∧
      0 < η ∧
      ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
        DilSpec.TransferAdmissible X H →
        (∀ᶠ j in atTop, OneBounded (r j) ∧
          η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j)) →
        ∃ (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ) (a₀ : ℕ → DownSpec.Representative),
          SchedSpec.scheduledAlong X H m t ∧
          ∀ᶠ j in atTop,
            let e := BinStepSpec.sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t j
            DownSpec.isUnitTest (AtomSpec.conjugateObservable F) e.heat e.X 1 1 1 3 (a₀ j) ∧
            η ≤ ‖BinStepSpec.correlation e.heat
              (SchedSpec.productWeight e.band (Finset.range (e.m + 2))) (r j) (a₀ j)‖ := by
  classical
  obtain ⟨η₁, hη₁, hstart⟩ := Start.initialTest basis F hF η₀ hη₀
  have hρ : rho = 1 / 96 := by
    norm_num [rho, WidthSpec.rho0, WidthSpec.delta, min_def]
  obtain ⟨G₀', b₁, B₁, b₂, B, a, A, K', s₀, hG₀, hb, hfixed, hB, hA, hK,
      hs₀, ha, hinsert⟩ :=
    Sched.insertion.{u,v} bg C C₁ rho η₁ hbg (by exact_mod_cast hC)
      (by exact_mod_cast hC₁) (by rw [hρ]; norm_num) hη₁
  let T : TerminalParameters := ⟨bg, C, C₁, A, b₁, B₁, b₂, B, a, s₀⟩
  have hT : IsAdmissible T := by
    obtain ⟨_, h₁, h₂, h₃, h₄, h₅⟩ := hfixed
    refine ⟨hbg, by change (2 : ℝ) ≤ C; exact_mod_cast hC,
      by change (2 : ℝ) ≤ C₁; exact_mod_cast hC₁, ?_,
      hA, h₁, h₂, h₃, hB, h₄, h₅, hs₀, ?_⟩
    · simpa only [hG₀, T, G₀] using hb
    · simpa only [hK, hG₀, T, K, G₀] using ha
  have hb' : bg + 2 ≤ T.b₁ := by
    rw [hG₀, hρ] at hb
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    change bg + 2 ≤ b₁
    linarith
  refine ⟨T, η₁ / 2, hT, rfl, rfl, rfl, hb', hfixed, by positivity, ?_⟩
  intro X H r hX hr
  obtain ⟨m, t, ht, _, htests⟩ := hstart X H r hX hr
  have hsched : SchedSpec.scheduledAlong X H m t :=
    ⟨hX, ht, htests.mono fun _ hj => hj.1⟩
  have hweighted := hinsert basis F hF X H m t hsched r
  let Good (j : ℕ) (test : DownSpec.Representative) : Prop :=
    let e := BinStepSpec.sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t j
    DownSpec.isUnitTest (AtomSpec.conjugateObservable F) e.heat e.X 1 1 1 3 test ∧
    η₁ / 2 ≤ ‖BinStepSpec.correlation e.heat
      (SchedSpec.productWeight e.band (Finset.range (e.m + 2))) (r j) test‖
  have hgood : ∀ᶠ j in atTop, ∃ test, Good j test := by
    filter_upwards [htests, hweighted, hr] with j hj hweight hjr
    obtain ⟨test, hu, hbias⟩ := hj.2
    exact ⟨test, hu, hweight test hjr.1 hu hbias⟩
  let a₀ (j : ℕ) : DownSpec.Representative :=
    if h : ∃ test, Good j test then h.choose else 0
  refine ⟨m, t, a₀, hsched, hgood.mono ?_⟩
  intro j hj
  simpa only [a₀, dite_eq_left hj] using hj.choose_spec

/-- Pass to scales on which failure holds everywhere. The long-twist
hypothesis and the exact dilations retain their original exponents. -/
theorem failingSubsequence {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) (η₀ B A C : ℝ)
    {X H : ℕ → ℝ} {r : ℕ → ArithmeticSequence}
    (hscales : DilSpec.TransferAdmissible X H) (hd : DilSpec.DilationAlong B X r)
    (hl : DilSpec.LongCriterion A C X r)
    (hfail : ¬ ∀ᶠ j in atTop, AtomSpec.localUniformity F (r j) (X j) (H j) < η₀ * X j * H j) :
    ∃ ns : ℕ → ℕ,
      Tendsto ns atTop atTop ∧
      DilSpec.TransferAdmissible (X ∘ ns) (H ∘ ns) ∧
      DilSpec.DilationAlong B (X ∘ ns) (r ∘ ns) ∧
      DilSpec.LongCriterion A C (X ∘ ns) (r ∘ ns) ∧
      ∀ j, η₀ * X (ns j) * H (ns j) ≤ AtomSpec.localUniformity F (r (ns j)) (X (ns j)) (H (ns j)) := by
  have hf : ∃ᶠ j in atTop, η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j) := by
    simpa only [Filter.Frequently, not_le] using hfail
  obtain ⟨ns, hns, hfail'⟩ := subseq_forall_of_frequently
    (p := fun j => η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j))
    tendsto_id hf
  refine ⟨ns, hns, ⟨hscales.1.comp hns, hscales.2.1.comp hns, hns.eventually hscales.2.2⟩,
    hns.eventually hd, ?_, hfail'⟩
  obtain ⟨κ, hκ, hbound⟩ := hl
  refine ⟨κ, hκ, fun D hD => ?_⟩
  obtain ⟨K, hK, hKbound⟩ := hbound D hD
  exact ⟨K, hK, hns.eventually hKbound⟩

/-- Pass the final test produced by the iteration to the earlier-weight removal
theorem, enlarging its location range to the fixed interval used there. -/
private theorem terminalBiasOfIteration
    (iterate : IterSpec.iterationStatement.{u,v})
    (remove : LastSpec.removePastStatement.{u,v})
    {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable basis F)
    (T : TerminalParameters) (hT : IsAdmissible T)
    (hfixed : SchedSpec.fixedExponents T.b₁ T.B₁ T.b₂ T.B T.aStar)
    (X H : ℕ → ℝ) (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ)
    (hsched : SchedSpec.scheduledAlong X H m t)
    (r α : ℕ → ArithmeticSequence) (a₀ : ℕ → DownSpec.Representative)
    (η : ℝ) (hη : 0 < η)
    (hd : ∀ᶠ j in atTop, DilSpec.DilationHypotheses T.B (X j) (r j) (α j))
    (htest : ∀ᶠ j in atTop,
      let e := BinStepSpec.sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t j
      DownSpec.isUnitTest F e.heat e.X 1 1 1 3 (a₀ j) ∧
      η ≤ ‖BinStepSpec.correlation e.heat
        (SchedSpec.productWeight e.band (Finset.range (e.m + 2))) (r j) (a₀ j)‖) :
    ∃ Y h P ν, IsTerminalData atTop T X Y h P ν ∧
      ∀ᶠ j in atTop, DilSpec.DilationHypotheses T.B (X j) (r j) (α j) ∧
        L (X j) ^ K T ≤ h j ∧
        LastSpec.TerminalBias F T (X j) (Y j) (h j) (P j) (ν j) (r j) (tStar (X j)) := by
  classical
  obtain ⟨Cs, _, hiter⟩ := iterate T.b₁ T.B₁ T.b₂ T.B T.aStar hfixed T.sStar
    hT.2.2.2.2.2.2.2.2.2.2.2.1
  let e := BinStepSpec.sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t
  let Good (j : ℕ) (hist : ℕ → ℕ) (b : DownSpec.Representative) : Prop :=
    (∀ i ∈ Finset.Icc 1 (m j), (e j).good i (hist i)) ∧
    DownSpec.isUnitTest F (e j).heat (LastSpec.finalScale (e j) hist) 1 1 (1 / 2) 4 b ∧
    Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) ≤
      ‖BinStepSpec.correlation (e j).heat (fun n => (e j).past (m j) hist n *
        primeDrawWeight ((e j).primes (m j) (hist (m j)))
          (LastSpec.terminalLaw ((e j).primes (m j) (hist (m j)))) T.sStar n *
        bandWeight ((e j).band 0) n * bandWeight ((e j).band 1) n) (r j) b‖
  have hgood : ∀ᶠ j in atTop, ∃ hist b, Good j hist b := by
    filter_upwards [hiter basis F hF X H m t hsched η hη r α, hd, htest, hsched.2.2,
      hsched.1.1.eventually_gt_atTop 1] with j hi hjd htestj hsj hX
    obtain ⟨hist, tests, _, hall, hunit, hbias⟩ := hi (a₀ j) hjd htestj.1 htestj.2
    obtain ⟨_, hlo, hhi, _, _⟩ := hall (m j) hsj.1 le_rfl
    have hleft (i q : ℕ) : 0 ≤ (e j).left i q := by
      simp only [e, BinStepSpec.Stage.left, BinStepSpec.binLeft, BinStepSpec.Stage.ends,
        BinStepSpec.sequenceStage, SchedSpec.endpoints]
      have hlog : 0 ≤ Real.log (X j) := Real.log_nonneg hX.le
      have hwidth : 0 ≤ DownSpec.bandWidth (t j i) := (Real.exp_pos _).le
      apply mul_nonneg _ (pow_nonneg (by linarith) _)
      split_ifs <;> dsimp <;> first | exact Real.rpow_nonneg hlog _ | exact (Real.exp_pos _).le
    have hscale : 0 ≤ LastSpec.finalScale (e j) hist := by
      exact mul_nonneg (mul_nonneg (show 0 ≤ (e j).X from by change 0 ≤ X j; linarith) (Finset.prod_nonneg fun _ _ => hleft _ _))
        (pow_nonneg (hleft _ _) _)
    refine ⟨hist, tests (m j), fun i hi => (hall i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2).1, ⟨hunit.1, ?_, hunit.2.2⟩, ?_⟩
    · change DownSpec.isUnitTest F (e j).heat (LastSpec.finalScale (e j) hist) 1 1
          (IterSpec.lower Cs (e j) (m j + 1)) (IterSpec.upper Cs (e j) (m j + 1))
          (tests (m j)) at hunit
      intro y hy n hn
      apply hunit.2.1 y _ n hn
      intro hy'
      apply hy
      have hlo' : IterSpec.lower Cs (e j) (m j + 1) *
          LastSpec.finalScale (e j) hist ≤ y := by
        simpa only [DownSpec.levelScale, pow_zero, mul_one] using hy'.1
      have hhi' : y ≤ IterSpec.upper Cs (e j) (m j + 1) *
          LastSpec.finalScale (e j) hist := by
        simpa only [DownSpec.levelScale, pow_zero, mul_one] using hy'.2
      simpa only [QuantSpec.locationRange, DownSpec.levelScale, pow_zero, mul_one, mem_Icc]
        using And.intro ((mul_le_mul_of_nonneg_right hlo hscale).trans hlo')
          (hhi'.trans (mul_le_mul_of_nonneg_right hhi hscale))
    · have hlaw (S : Finset ℕ) (n : ℕ) :
          primeDrawWeight S (LastSpec.terminalLaw S) T.sStar n =
            primeDrawWeight S (harmonicLaw S) T.sStar n := by
        unfold primeDrawWeight weightedAverage
        apply Finset.sum_congr rfl
        intro ps hps
        have hmem := Fintype.mem_piFinset.mp hps
        simp only [LastSpec.terminalLaw, ite_eq_left (hmem _)]
      simpa only [hlaw, e, BinStepSpec.sequenceStage] using hbias
  let select (j : ℕ) : (ℕ → ℕ) × DownSpec.Representative :=
    if h : ∃ hist b, Good j hist b then (h.choose, h.choose_spec.choose) else (0, 0)
  let history := fun j => (select j).1
  let b := fun j => (select j).2
  obtain ⟨d, _, hdata, hb⟩ := remove T hT basis F hF X H m t hsched r α history b (by
    filter_upwards [hd, hgood] with j hjd hj
    have hg : Good j (history j) (b j) := by
      simpa only [history, b, select, dite_eq_left hj] using hj.choose_spec.choose_spec
    exact ⟨hjd, hg⟩)
  refine ⟨_, _, _, _, hdata, ?_⟩
  filter_upwards [hd, hb, hsched.2.2] with j hjd hj hsj
  refine ⟨hjd, hj.2.1, ?_⟩
  simpa only [hsj.2.1, tStar, L] using hj.2.2.2.2

/-- A failing transfer sequence supplies the common spectral windows. The
height budget for the arithmetic estimates allows one extra power of the
location, so it can also be used on fixed dyadic rescalings. -/
private theorem spectralWindowsOfFailure
    (iterate : IterSpec.iterationStatement.{u,v})
    (remove : LastSpec.removePastStatement.{u,v})
    (spectrum : LastSpec.terminalSpectrumStatement.{u,v})
    {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable basis F) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ (T : TerminalParameters) (C C₁ : ℕ),
      IsAdmissible T ∧ T.C = C ∧ T.C₁ = (C₁ : ℝ) + 1 ∧
      ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
        DilSpec.TransferAdmissible X H →
        DilSpec.DilationAlong T.B X r →
        DilSpec.LongCriterion T.A T.C X r →
        (¬ ∀ᶠ j in atTop, AtomSpec.localUniformity F (r j) (X j) (H j) < η₀ * X j * H j) →
        ∃ (ns : ℕ → ℕ) (Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (α : ℕ → ArithmeticSequence),
          Tendsto ns atTop atTop ∧ IsTerminalData atTop T (X ∘ ns) Y h P ν ∧
          (∀ᶠ j in atTop, IsRemainder T (X (ns j)) (r (ns j)) (α j)) ∧
          DilSpec.LongCriterion T.A T.C (X ∘ ns) (r ∘ ns) ∧
          ∃ (c lo hi lengthLo lengthHi error : ℝ),
            0 < c ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < lengthLo ∧ lengthLo ≤ lengthHi ∧ 0 < error ∧
            ∃ᶠ j in atTop,
              CommonSpectrumSpec.HasCommonSpectrum (X (ns j)) (Y j) (h j)
                (spectralEnvelope c (X (ns j))) lo hi lengthLo lengthHi error C C₁
                (W T (X (ns j)) (P j) (ν j)) (r (ns j)) := by
  classical
  have hstruct : StructuralParametersAdmissible (max 1 dim) k WidthSpec.delta :=
    ⟨le_max_left _ _, hF.1, by norm_num [WidthSpec.delta]⟩
  obtain ⟨bg, C, C₁, hbg, hC, hC₁, hspec⟩ :=
    spectrum (max 1 dim) k WidthSpec.delta hstruct le_rfl
  obtain ⟨T, η, hT, _, hTC, hTC₁, hTb, hfixed, hη, hinitial⟩ :=
    initialWeightedTest basis F hF hη₀ hbg hC (show 2 ≤ C₁ + 1 by omega)
  have hheight : T.C₁ = (C₁ : ℝ) + 1 := by exact_mod_cast hTC₁
  refine ⟨T, C, C₁, hT, hTC, hheight, ?_⟩
  intro X H r hX hd hlong hfail
  obtain ⟨ns, hns, hscales, hds, hls, hfailure⟩ :=
    failingSubsequence F η₀ T.B T.A T.C hX hd hlong hfail
  let α (j : ℕ) : ArithmeticSequence :=
    if h : ∃ a, DilSpec.DilationHypotheses T.B (X (ns j)) (r (ns j)) a then h.choose else 0
  have hα : ∀ᶠ j in atTop, IsRemainder T (X (ns j)) (r (ns j)) (α j) :=
    hds.mono fun j hj => by
      change ∃ a, DilSpec.DilationHypotheses T.B (X (ns j)) (r (ns j)) a at hj
      change DilSpec.DilationHypotheses T.B (X (ns j)) (r (ns j)) (α j)
      simpa only [α, dite_eq_left hj] using hj.choose_spec
  obtain ⟨m, t, a₀, hsched, ht⟩ := hinitial (X ∘ ns) (H ∘ ns) (r ∘ ns)
    hscales (hα.mono fun j hj => ⟨hj.1, hfailure j⟩)
  let F' := AtomSpec.conjugateObservable F
  have hF' : AtomSpec.IsFixedObservable basis F' := Atoms.conjugateFixedObservable basis F hF
  obtain ⟨Y, h, P, ν, hdata, hbias⟩ := terminalBiasOfIteration iterate remove basis F' hF'
    T hT hfixed (X ∘ ns) (H ∘ ns) m t hsched (r ∘ ns) α a₀ η hη hα ht
  exact ⟨ns, Y, h, P, ν, α, hns, hdata, hα, hls,
    hspec C dim le_rfl (le_max_right _ _) N M basis F' hF' T hT hTb
      (X ∘ ns) Y h P ν (r ∘ ns) α hdata hbias⟩

/-- A fixed rescaling of the location and a uniformly comparable window length
preserve the inputs to the arithmetic estimates. -/
private theorem terminalDataOfComparable (T : TerminalParameters) {X Y h P : ℕ → ℝ}
    {ν : ℕ → ℕ → ℝ} (hdata : IsTerminalData atTop T X Y h P ν)
    (q c₀ c₁ : ℝ) (hq : 0 < q) (hc₀ : 0 < c₀)
    (h' : ℕ → ℝ) (hh' : ∀ᶠ j in atTop, c₀ * h j ≤ h' j ∧ h' j ≤ c₁ * h j) :
    IsTerminalData atTop T X (fun j => q * Y j) h' P ν := by
  obtain ⟨hT, ⟨hX, ⟨D, hD, hY⟩, c, E, hc, hE, hh⟩, hweight⟩ := hdata
  have hlarge := (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop (max 1 (max q⁻¹ (max q c₁)))
  refine ⟨hT, ⟨hX, ⟨D + 1, by linarith, ?_⟩, c₀ * c, E + 1, by positivity, by linarith, ?_⟩, hweight⟩
  · filter_upwards [hlarge, hY] with j hLj hj
    change max 1 (max q⁻¹ (max q c₁)) ≤ L (X j) at hLj
    have hl : 1 ≤ L (X j) := (le_max_left _ _).trans hLj
    have hinv : (L (X j))⁻¹ ≤ q := (inv_le_comm₀ (zero_lt_one.trans_le hl) hq).mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans hLj))
    have hq' : q ≤ L (X j) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLj))
    change L (X j) ^ (-(D + 1)) ≤ (q * Y j) / X j ∧
      (q * Y j) / X j ≤ L (X j) ^ (D + 1)
    rw [mul_div_assoc, neg_add, Real.rpow_add (zero_lt_one.trans_le hl),
      Real.rpow_add (zero_lt_one.trans_le hl), Real.rpow_neg_one, Real.rpow_one]
    constructor
    · rw [mul_comm]
      exact mul_le_mul hinv hj.1 (by positivity) hq.le
    · rw [mul_comm (L (X j) ^ D)]
      exact mul_le_mul hq' hj.2 ((by positivity : 0 ≤ L (X j) ^ (-D)).trans hj.1)
        (zero_le_one.trans hl)
  · filter_upwards [hlarge, hh, hh'] with j hLj hj hj'
    change max 1 (max q⁻¹ (max q c₁)) ≤ L (X j) at hLj
    have hl : 0 < L (X j) := zero_lt_one.trans_le ((le_max_left _ _).trans hLj)
    have hq' : c₁ ≤ L (X j) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLj))
    refine ⟨?_, hj'.2.trans ?_⟩
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hj.1 hc₀.le).trans hj'.1
    · rw [Real.rpow_add hl, Real.rpow_one, mul_comm (L (X j) ^ E)]
      exact mul_le_mul hq' hj.2 ((by positivity : 0 ≤ c * L (X j) ^ K T).trans hj.1) hl.le

/-- A scale with two-sided logarithmic size diverges with the original scale. -/
private theorem terminalLocationDiverges {X Y : ℕ → ℝ}
    (hX : Tendsto X atTop atTop) (hY : IsLogarithmicScale atTop X Y) :
    Tendsto Y atTop atTop := by
  obtain ⟨D, hD, h⟩ := hY
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  have hlittle := isLittleO_log_rpow_rpow_atTop D (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := (hlittle.comp_tendsto hX).bound zero_lt_one
  have hs : ∀ᶠ j in atTop, (X j) ^ (1 / 2 : ℝ) ≤ Y j := by
    filter_upwards [hb, h, hL.eventually_gt_atTop 1, hX.eventually_gt_atTop 0] with j hj hYj hL₁ hX₀
    have hL₀ := zero_lt_one.trans hL₁
    have hp : L (X j) ^ D ≤ (X j) ^ (1 / 2 : ℝ) := by
      change ‖L (X j) ^ D‖ ≤ 1 * ‖(X j) ^ (1 / 2 : ℝ)‖ at hj
      simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hL₀) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hX₀) _)] using hj
    have hYj' := (le_div_iff₀ hX₀).mp hYj.1
    have hp' : (X j) ^ (1 / 2 : ℝ) ≤ (X j) * L (X j) ^ (-D) := by
      rw [Real.rpow_neg hL₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)]
      calc
        _ ≤ (X j) ^ (1 / 2 : ℝ) * (X j) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hX₀.le _)
        _ = X j := by rw [← Real.rpow_add hX₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hp'.trans (by simpa only [mul_comm] using hYj')
  exact tendsto_atTop_mono' atTop hs ((tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp hX)

/-- Increasing the height exponent by one accommodates every fixed positive
rescaling of the terminal location. -/
private theorem eventually_height_rescale {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop)
    {q c : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, Y j ^ c ≤ (q * Y j) ^ (c + 1) := by
  have hqpow : 0 < q ^ (c + 1) := Real.rpow_pos_of_pos hq _
  filter_upwards [hY.eventually_ge_atTop (max 1 (q ^ (c + 1))⁻¹)] with j hj
  have hy : 0 < Y j := zero_lt_one.trans_le ((le_max_left _ _).trans hj)
  have hmain : 1 ≤ q ^ (c + 1) * Y j := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hqpow).mp ((le_max_right _ _).trans hj)
  rw [Real.mul_rpow hq.le hy.le, Real.rpow_add hy, Real.rpow_one]
  calc
    _ ≤ (Y j) ^ c * (q ^ (c + 1) * Y j) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hy.le c))
    _ = _ := by ring

/-- A fixed compact range of positive ratios can be covered by finitely many
ranges with successive endpoints in ratio two. -/
private theorem finiteDyadicCover {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ m : ℕ, ∀ x ∈ Icc lo hi, ∃ i < m,
      x ∈ Icc (lo * 2 ^ i) (2 * (lo * 2 ^ i)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (hi / lo) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, ?_⟩
  have cover (n : ℕ) (x : ℝ) (hx : lo ≤ x) (hxn : x < lo * 2 ^ n) :
      ∃ i < n, x ∈ Icc (lo * 2 ^ i) (2 * (lo * 2 ^ i)) := by
    induction n with
    | zero => simp at hxn; exact False.elim (not_lt_of_ge hx hxn)
    | succ n ihn =>
        by_cases h : x < lo * 2 ^ n
        · obtain ⟨i, hi, hmem⟩ := ihn h
          exact ⟨i, hi.trans n.lt_succ_self, hmem⟩
        · exact ⟨n, n.lt_succ_self, le_of_not_gt h, by
            rw [pow_succ] at hxn
            exact (show x < 2 * (lo * 2 ^ n) by convert hxn using 1; ring).le⟩
  intro x hx
  exact cover m x hx.1 (hx.2.trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hlo).mp hm))

/-- Equal half-open pieces partition the real window, including its right
endpoint. This works for arbitrary positive real window lengths. -/
private theorem exists_piece_of_mem {I : ShortInterval} {M : ℕ}
    (hI : 0 < I.length) (hM : 0 < M) {x : ℝ} (hx : x ∈ I.points) :
    ∃ j : Fin M, x ∈ (SpReconstructSpec.piece I M j).points := by
  let l := I.length / M
  have hl : 0 < l := div_pos hI (Nat.cast_pos.mpr hM)
  have hm : (M : ℝ) * l = I.length := by
    change (M : ℝ) * (I.length / M) = I.length
    have hm0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp
  have hx₁ : I.v < x := hx.1
  have hx₂ : x ≤ I.v + I.length := hx.2
  let k := ⌈(x - I.v) / l⌉₊
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hx₁) hl)
  have hkM : k ≤ M := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hl, hm]
    linarith
  have hj : k - 1 < M := by omega
  have hjcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp only [Nat.cast_sub hk₀, Nat.cast_one]
  refine ⟨⟨k - 1, hj⟩, ?_⟩
  have hlow : ((k : ℝ) - 1) < (x - I.v) / l := by
    apply sub_lt_iff_lt_add.mpr
    exact Nat.ceil_lt_add_one (by positivity : 0 ≤ (x - I.v) / l)
  have hhigh : (x - I.v) / l ≤ (k : ℝ) := Nat.le_ceil _
  change I.v + ((k - 1 : ℕ) : ℝ) * l < x ∧
    x ≤ I.v + ((k - 1 : ℕ) : ℝ) * l + l
  rw [hjcast]
  have hlow' := (lt_div_iff₀ hl).mp hlow
  have hhigh' := (div_le_iff₀ hl).mp hhigh
  constructor <;> linarith


private theorem piece_subset {I : ShortInterval} {M : ℕ} (hI : 0 < I.length)
    (j : Fin M) : (SpReconstructSpec.piece I M j).points ⊆ I.points := by
  have hM : 0 < M := j.pos
  let l := I.length / M
  have hl : 0 < l := div_pos hI (Nat.cast_pos.mpr hM)
  have hMl : (M : ℝ) * l = I.length := by
    have hm0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    change (M : ℝ) * (I.length / M) = I.length
    field_simp
  intro x hx
  change I.v + (j : ℝ) * l < x ∧ x ≤ I.v + (j : ℝ) * l + l at hx
  have hj : (j : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hp := mul_le_mul_of_nonneg_right hj hl.le
  rw [hMl] at hp
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hj₀ hl.le)).trans_lt hx.1,
    hx.2.trans (by linarith only [hp])⟩

private theorem pairwise_piece_points {I : ShortInterval} {M : ℕ} (hI : 0 < I.length) :
    Pairwise (fun j k : Fin M => Disjoint (SpReconstructSpec.piece I M j).points (SpReconstructSpec.piece I M k).points) := by
  suffices h : ∀ j k : Fin M, j < k →
      Disjoint (SpReconstructSpec.piece I M j).points (SpReconstructSpec.piece I M k).points by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hh | hh
    · exact h j k hh
    · exact (h k j hh).symm
  intro j k hjk
  let l := I.length / M
  have hl : 0 ≤ l := div_nonneg hI.le (Nat.cast_nonneg _)
  have hj : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
  have hle := mul_le_mul_of_nonneg_right hj hl
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hx' : x ≤ I.v + (j : ℝ) * l + l := hx.2
  have hy' : I.v + (k : ℝ) * l < x := hy.1
  linarith only [hx', hy', hle]

open private mem_samples from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces

/-- Sample sets of the pieces are disjoint and cover the positive samples
of the window, with the same open-left, closed-right convention. -/
private theorem pieceSamplesPartition {I : ShortInterval} {M : ℕ}
    (hI : 0 < I.length) (hM : 0 < M) :
    let sample (j : Fin M) := PiecesSpec.samples (SpReconstructSpec.piece I M j).v ((SpReconstructSpec.piece I M j).v + (SpReconstructSpec.piece I M j).length)
    Pairwise (fun j k => Disjoint (sample j) (sample k)) ∧
    Finset.univ.biUnion sample = PiecesSpec.samples I.v (I.v + I.length) := by
  dsimp only
  constructor
  · intro j k hjk
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    exact Set.disjoint_left.mp (pairwise_piece_points hI hjk)
      (mem_samples.mp hn).2 (mem_samples.mp hn').2
  · ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_samples]
    constructor
    · rintro ⟨j, hpos, hleft, hright⟩
      exact ⟨hpos, piece_subset hI j ⟨hleft, hright⟩⟩
    · rintro ⟨hpos, hleft, hright⟩
      obtain ⟨j, hj⟩ := exists_piece_of_mem hI hM (x := (n : ℝ)) ⟨hleft, hright⟩
      exact ⟨j, hpos, hj⟩

/-- Uniform error in the synthesized test costs only the measured mass of
the window. The conclusion is in the unnormalized sum used in Section 10. -/
private theorem spectralApproximationBound
    (I : ShortInterval) (W : ℕ → ℝ) (r : ArithmeticSequence)
    (A ψ : IntegerSequence) (q ε : ℝ)
    (hI : 0 < I.length) (hW : ∀ n, 0 ≤ W n) (hr : OneBounded r)
    (hbias : SpecdefSpec.HasTerminalBias q I W r A)
    (hε : 0 ≤ ε) (hψ : ∀ n ∈ I.integers, ‖ψ n - conjugate (A n)‖ ≤ ε) :
    I.length * (q⁻¹ - 2 * ε) ≤
      ‖∑ n ∈ I.integers, (SpecdefSpec.intervalWeight W n : ℂ) * zeroExtend r n * ψ n‖ := by
  let w := SpecdefSpec.intervalWeight W
  have hw (n : ℤ) : 0 ≤ w n := by
    by_cases hn : 0 < n <;> simp [w, SpecdefSpec.intervalWeight, hn, hW]
  let mass := ∑ n ∈ I.integers, w n
  have hmass : mass ≤ 2 * I.length := by
    have heq : I.average (fun _ => 1) w = ((mass / I.length : ℝ) : ℂ) := by
      push_cast
      simp only [ShortInterval.average, mass, mul_one, Complex.ofReal_sum]
    have hb : (I.average (fun _ => 1) w).re ≤ 2 := hbias.1
    rw [heq, Complex.ofReal_re] at hb
    exact (div_le_iff₀ hI).mp hb
  let f : ℤ → ℂ := fun n => (w n : ℂ) * zeroExtend r n
  let S (b : IntegerSequence) := ∑ n ∈ I.integers, f n * b n
  have hf (n : ℤ) : ‖f n‖ ≤ w n := by
    by_cases hn : 0 < n
    · rw [show ‖f n‖ = w n * ‖r n.toNat‖ by
        simp [f, zeroExtend, hn, Real.norm_of_nonneg (hw n)]]
      exact mul_le_of_le_one_right (hw n) (hr _ (Int.pos_iff_toNat_pos.mp hn))
    · simp [f, zeroExtend, hn, hw]
  have hd : ‖S ψ - S (fun n => conjugate (A n))‖ ≤ mass * ε := by
    simp only [S, ← Finset.sum_sub_distrib, ← mul_sub, mass, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    exact mul_le_mul (hf n) (hψ n hn) (norm_nonneg _) (hw n)
  have hb : I.length * q⁻¹ ≤ ‖S (fun n => conjugate (A n))‖ := by
    have h : q⁻¹ ≤ ‖S (fun n => conjugate (A n)) / (I.length : ℂ)‖ := by
      simpa only [ShortInterval.average, S, f, w, mul_assoc]
        using hbias.2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le] at h
    rw [mul_comm]
    exact (le_div_iff₀ hI).mp h
  have ht := norm_sub_le (S ψ) (S ψ - S (fun n => conjugate (A n)))
  rw [sub_sub_cancel] at ht
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hmass hε)
  change _ ≤ ‖S ψ‖
  nlinarith only [hb, ht, hd']

/-- The unnormalized synthesized correlation on the pieces is bounded below
by the bias of the parent window, less the spectral approximation cost. -/
private theorem pieceBiasBound {Q M : ℕ} (I : ShortInterval) (W : ℕ → ℝ)
    (r : ArithmeticSequence) (A : IntegerSequence) (Ω : Finset ℝ)
    (c : Fin M → ZMod Q → ℝ → ℂ) (q ε : ℝ)
    (hI : 0 < I.length) (hv : 0 ≤ I.v) (hM : 0 < M)
    (hW : ∀ n, 0 ≤ W n) (hr : OneBounded r)
    (hbias : SpecdefSpec.HasTerminalBias q I W r A)
    (hε : 0 ≤ ε)
    (hc : ∀ j (n : ℤ), n ∈ (SpReconstructSpec.piece I M j).integers →
      ‖SpReconstructSpec.spectralValue Ω (c j) (n : ZMod Q) (n : ℝ) -
          conjugate (A n)‖ ≤ ε) :
    I.length * (q⁻¹ - 2 * ε) ≤ ∑ j : Fin M,
      let J := SpReconstructSpec.piece I M j
      ‖∑ n ∈ PiecesSpec.samples J.v (J.v + J.length),
        r n * (W n : ℂ) * spectrumValue Ω (c j) (n : ZMod Q) (n : ℝ)‖ := by
  classical
  let J := SpReconstructSpec.piece I M
  let ψ (n : ℤ) : ℂ :=
    if h : ∃ j, n ∈ (J j).integers then
      SpReconstructSpec.spectralValue Ω (c h.choose) (n : ZMod Q) (n : ℝ)
    else 0
  have hψ (j : Fin M) (n : ℤ) (hn : n ∈ (J j).integers) :
      ψ n = SpReconstructSpec.spectralValue Ω (c j) (n : ZMod Q) (n : ℝ) := by
    have hex : ∃ j, n ∈ (J j).integers := ⟨j, hn⟩
    have heq : hex.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_piece_points hI hne)
        ((mem_integers ..).mp hex.choose_spec) ((mem_integers ..).mp hn)
    simp only [ψ, dite_eq_left hex, heq]
  have happ (n : ℤ) (hn : n ∈ I.integers) : ‖ψ n - conjugate (A n)‖ ≤ ε := by
    obtain ⟨j, hj⟩ := exists_piece_of_mem hI hM ((mem_integers ..).mp hn)
    have hn' := (mem_integers (J j) n).mpr hj
    rw [hψ j n hn']
    exact hc j n hn'
  have hsum (J' : ShortInterval) (hv' : 0 ≤ J'.v) (f : IntegerSequence) :
      (∑ n ∈ J'.integers, f n) =
        ∑ n ∈ PiecesSpec.samples J'.v (J'.v + J'.length), f (n : ℤ) := by
    refine Finset.sum_bij' (fun n _ => n.toNat) (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have hnp : 0 < n := by exact_mod_cast hv'.trans_lt ((mem_integers ..).mp hn).1
      have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnp.le
      apply mem_samples.mpr
      refine ⟨Int.pos_iff_toNat_pos.mp hnp, ?_⟩
      have he : (n.toNat : ℝ) = (n : ℝ) := by
        exact_mod_cast hnat
      rw [he]
      exact (mem_integers ..).mp hn
    · intro n hn
      exact (mem_integers ..).mpr (by
      simpa only [ShortInterval.points, mem_Ioc, Int.cast_natCast] using (mem_samples.mp hn).2)
    · intro n hn
      have hnp : 0 < n := by exact_mod_cast hv'.trans_lt ((mem_integers ..).mp hn).1
      exact Int.toNat_of_nonneg hnp.le
    · simp
    · intro n hn
      have hnp : 0 < n := by exact_mod_cast hv'.trans_lt ((mem_integers ..).mp hn).1
      rw [Int.toNat_of_nonneg hnp.le]
  let f : IntegerSequence := fun n => (SpecdefSpec.intervalWeight W n : ℂ) * zeroExtend r n * ψ n
  have hsub := spectralApproximationBound I W r A ψ q ε hI hW hr hbias hε happ
  change _ ≤ ‖∑ n ∈ I.integers, f n‖ at hsub
  refine hsub.trans ?_
  obtain ⟨hdis, hcover⟩ := pieceSamplesPartition hI hM
  rw [hsum I hv f, ← hcover, Finset.sum_biUnion (fun j _ k _ hjk => hdis hjk)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn₀ := (mem_samples.mp hn).1
  have hnj : (n : ℤ) ∈ (J j).integers := (mem_integers ..).mpr (by
    simpa only [J, ShortInterval.points, mem_Ioc, Int.cast_natCast] using (mem_samples.mp hn).2)
  have hnp : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn₀
  simp only [f, SpecdefSpec.intervalWeight, ite_eq_left hnp, Int.toNat_natCast,
    zeroExtend, hψ j _ hnj, Int.cast_natCast]
  rw [mul_comm (W n : ℂ)]
  rfl

/-- Deletion costs are incurred once per sampled integer, even when the
unit-bounded tests differ from piece to piece. -/
private theorem deletionBound {ι : Type*} [Fintype ι] (s : ι → Finset ℕ)
    (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (r : ArithmeticSequence) (ψ : ι → ArithmeticSequence)
    (W W' : ℕ → ℝ) (keep : ℕ → Prop) [DecidablePred keep]
    (hW' : ∀ n, 0 ≤ W' n)
    (hr : ∀ i n, n ∈ s i → ‖r n‖ ≤ 1)
    (hψ : ∀ i n, n ∈ s i → ‖ψ i n‖ ≤ 1) :
    (∑ i, ‖∑ n ∈ s i, r n * (W n : ℂ) * ψ i n‖) ≤
      (∑ i, ‖∑ n ∈ (s i).filter keep, r n * (W' n : ℂ) * ψ i n‖) +
      (∑ n ∈ Finset.univ.biUnion s, |W n - W' n|) +
      ∑ n ∈ (Finset.univ.biUnion s).filter (fun n => ¬ keep n), W' n := by
  classical
  let S (w : ℕ → ℝ) (i : ι) (U : Finset ℕ) := ∑ n ∈ U, r n * (w n : ℂ) * ψ i n
  have hnorm (i : ι) (w : ℕ → ℝ) (U : Finset ℕ) (hU : U ⊆ s i) :
      ‖S w i U‖ ≤ ∑ n ∈ U, |w n| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (hψ i n (hU hn))).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hr i n (hU hn)))
  have herr (i : ι) : ‖S W i (s i)‖ ≤ ‖S W' i ((s i).filter keep)‖ +
      (∑ n ∈ s i, |W n - W' n|) + ∑ n ∈ (s i).filter (fun n => ¬ keep n), W' n := by
    have h₁ : S (fun n => W n - W' n) i (s i) =
        S W i (s i) - S W' i (s i) := by
      simp only [S, Complex.ofReal_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h₂ : S W' i ((s i).filter keep) + S W' i ((s i).filter (fun n => ¬ keep n)) =
        S W' i (s i) := Finset.sum_filter_add_sum_filter_not _ _ _
    have e₁ := hnorm i (fun n => W n - W' n) (s i) (fun _ hn => hn)
    have e₂ := hnorm i W' ((s i).filter (fun n => ¬ keep n)) (Finset.filter_subset _ _)
    simp only [abs_of_nonneg (hW' _)] at e₂
    rw [h₁] at e₁
    have a₁ := norm_add_le (S W' i (s i)) (S W i (s i) - S W' i (s i))
    rw [add_sub_cancel] at a₁
    have a₂ := norm_add_le (S W' i ((s i).filter keep)) (S W' i ((s i).filter (fun n => ¬ keep n)))
    rw [h₂] at a₂
    linarith
  have hfilter :
      Finset.univ.biUnion (fun i => (s i).filter (fun n => ¬ keep n)) =
        (Finset.univ.biUnion s).filter (fun n => ¬ keep n) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact exists_and_right
  change (∑ i, ‖S W i (s i)‖) ≤ _
  calc
    _ ≤ ∑ i, (‖S W' i ((s i).filter keep)‖ + (∑ n ∈ s i, |W n - W' n|) +
          ∑ n ∈ (s i).filter (fun n => ¬ keep n), W' n) := Finset.sum_le_sum (fun i _ => herr i)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [← Finset.sum_biUnion (fun i _ j _ hij => hs hij)]
      rw [← hfilter, Finset.sum_biUnion (fun i _ j _ hij =>
        (hs hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- Any fixed envelope, even when incurred twice, is dominated by the
fixed log-power savings, including the harmonic logarithm. -/
private theorem envelopeSaving {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    (c ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => (spectralEnvelope c (X j)) ^ (2 : ℕ) *
      (L (X j) ^ (-ε) * (1 + Real.log (L (X j))))) atTop (𝓝 0) := by
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  have ht := ((isLittleO_log_rpow_rpow_atTop c (s := 1) one_pos).comp_tendsto
    (Real.tendsto_log_atTop.comp hL)).bound (show 0 < ε / 4 by positivity)
  have hbound : ∀ᶠ j in atTop, spectralEnvelope c (X j) ≤ L (X j) ^ (ε / 4) := by
    filter_upwards [ht, hL.eventually_gt_atTop 1] with j hj hLj
    change ‖tStar (X j) ^ c‖ ≤ ε / 4 * ‖Real.log (L (X j)) ^ (1 : ℝ)‖ at hj
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hLj.le), Real.norm_eq_abs] at hj
    rw [spectralEnvelope, Real.rpow_def_of_pos (zero_lt_one.trans hLj), mul_comm]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hj)
  have hlimit : Tendsto (fun j => L (X j) ^ (-ε / 2) * (1 + Real.log (L (X j)))) atTop
      (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (show 0 < ε / 2 by positivity)).comp hL
    have hlittle := isLittleO_log_rpow_rpow_atTop 1 (s := ε / 2) (by positivity)
    have hlog := (hlittle.tendsto_div_nhds_zero).comp hL
    have hsum := hpow.add hlog
    have he : (fun j => L (X j) ^ (-ε / 2) * (1 + Real.log (L (X j)))) =ᶠ[atTop]
        (fun j => L (X j) ^ (-(ε / 2)) + Real.log (L (X j)) ^ (1 : ℝ) / L (X j) ^ (ε / 2)) := by
      filter_upwards [hL.eventually_ge_atTop 1] with j hj
      have hnon : 0 ≤ L (X j) := zero_le_one.trans hj
      rw [show -ε / 2 = -(ε / 2) by ring]
      simp only [mul_add, mul_one, Real.rpow_one, Real.rpow_neg hnon, div_eq_mul_inv]
      ring
    have he' : Tendsto (fun j => L (X j) ^ (-(ε / 2)) +
        Real.log (L (X j)) ^ (1 : ℝ) / L (X j) ^ (ε / 2)) atTop (𝓝 0) := by
      simpa only [zero_add, Function.comp_apply] using hsum
    exact he'.congr' he.symm
  refine squeeze_zero' ?_ ?_ hlimit
  · filter_upwards [hL.eventually_ge_atTop 1] with j hj
    have hg := Real.log_nonneg hj
    positivity
  · filter_upwards [hbound, hL.eventually_gt_atTop 1] with j hj hLj
    have hLpos := zero_lt_one.trans hLj
    have hexp : 0 ≤ spectralEnvelope c (X j) := (Real.exp_pos _).le
    have hlog : 0 ≤ Real.log (L (X j)) := Real.log_nonneg hLj.le
    have hfactor : 0 ≤ L (X j) ^ (-ε) * (1 + Real.log (L (X j))) := by positivity
    calc
      _ ≤ (L (X j) ^ (ε / 4)) ^ (2 : ℕ) *
          (L (X j) ^ (-ε) * (1 + Real.log (L (X j)))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hexp hj _) hfactor
      _ = _ := by
        rw [pow_two, ← Real.rpow_add hLpos, ← mul_assoc, ← Real.rpow_add hLpos]
        rw [show ε / 4 + ε / 4 + -ε = -ε / 2 by ring]


/-- The normalized upper bound from finitely many dyadic families is
eventually below any fixed positive multiple of the inverse squared
spectral envelope. -/
private theorem eventually_arithmetic_bound_small {X : ℕ → ℝ}
    (hX : Tendsto X atTop atTop) (c ε A : ℝ) (hε : 0 < ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, A * (L (X j) ^ (-ε) * (1 + Real.log (L (X j)))) <
      δ / (spectralEnvelope c (X j)) ^ (2 : ℕ) := by
  have hl := (tendsto_const_nhds (x := A)).mul (envelopeSaving hX c ε hε)
  have he := (show Tendsto (fun j => A * ((spectralEnvelope c (X j)) ^ (2 : ℕ) *
      (L (X j) ^ (-ε) * (1 + Real.log (L (X j)))))) atTop (𝓝 0) by
    simpa only [mul_zero] using hl).eventually_lt_const hδ
  filter_upwards [he] with j hj
  have hpos : 0 < (spectralEnvelope c (X j)) ^ (2 : ℕ) := pow_pos (Real.exp_pos _) _
  apply (lt_div_iff₀ hpos).mpr
  convert hj using 1
  ring


open PiecesSpec PerronErrorSpec DisjointErrorSpec

private def trimmedPiece (T : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ)
    (r : ArithmeticSequence) (Q : ℕ) (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ)
    (x l : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ (samples x (x + l)).filter (fun n => (modulusPart Q n : ℝ) ≤ L X),
    r n * (coprimeW T X P ν Q n : ℂ) * spectrumValue Ω c (n : ZMod Q) (n : ℝ)



private theorem multiplierBound (T : TerminalParameters) {X : ℝ} (hT : IsAdmissible T)
    (hL : 1 ≤ L X) {r a : ArithmeticSequence} (hr : IsRemainder T X r a)
    {Q : ℕ} (hQ : IsModulus T X Q) {d : ℕ} (hd : d ∈ smallDivisors (L X) Q) :
    ‖DilSpec.dilationCoefficient a d‖ ≤ 1 := by
  classical
  have hs := (Finset.mem_filter.mp hd).2
  apply (Dil.dilationOfProduct _ r a d hr.2 hs.1 ?_).1
  intro p hp hpD
  have hpQ := Nat.dvd_of_mem_primeFactors (hs.2 (hp.mem_primeFactors hpD hs.1.ne'))
  have hp_le : (p : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ.1 hpQ
  exact hp_le.trans (hQ.2.trans
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith [hT.2.2.2.2.2.2.2.2.1])))

/-- Summing over a disjoint family in one dyadic location range costs no
factor for the number of pieces in the retained main term. -/
private theorem trimmedPiecesBound
    (retained : retainedBoundStatement) (total : totalErrorStatement)
    (pieces_card : ∀ {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}, DisjointPieces Y l x →
      0 < l → 0 < Y → l ≤ Y / 2 → (m : ℝ) * l ≤ 2 * Y)
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ) :
    ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
      let l := pieceLength T (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
        DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
        0 < l → 0 < Y j → l ≤ Y j / 2 →
        (∑ i, ‖trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l‖) ≤
          K₀ * Y j * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) +
          K₁ * Y j * L (X j) ^ (-1 : ℝ) := by
  classical
  obtain ⟨K₀, hK₀, hretained⟩ := retained T X Y h P ν r a κ hdata hr hlong
  obtain ⟨K₁, hK₁, herr⟩ := total T X Y h P ν r a κ hdata hr hlong
  have hLlarge := (Real.tendsto_log_atTop.comp hdata.2.1.1).eventually_ge_atTop 1
  refine ⟨2 * K₀, K₁, by positivity, hK₁, ?_⟩
  filter_upwards [hretained, herr, hr, hLlarge] with j hret he hjr hjL
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc hl hY hlY
  let l := pieceLength T (X j) (h j)
  let D := smallDivisors (L (X j)) Q
  let mult (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) := DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
    PiecesSpec.coefficient (c i) d χ τ
  let S (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) := pieceSum T (X j) (P j) (ν j) (r j) χ d τ (x i) l
  let R (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) := retainedIntegral T (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ (x i) l
  have hmult i d (hd : d ∈ D) χ τ (hτ : τ ∈ Ω) : ‖mult i d χ τ‖ ≤ 1 := by
    have hp : ‖archimedeanTwist τ d‖ = 1 := by
      simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_self, Real.exp_zero]
    have hdil := multiplierBound T hdata.1 hjL hjr hQ.1 hd
    have hcoeff := (Pieces.coefficient_bounds Ω (c i) (hc i) d χ).1 τ hτ
    simp only [mult, norm_mul, hp, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hcoeff).trans hdil
  have hsplit i :
      trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l =
        (∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ) +
        (∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
          mult i d χ τ * (S i d χ τ - R i d χ τ)) := by
    have heq := Pieces.piece_expansion T (X j) (Y j) (h j) (P j) (ν j)
      (r j) (a j) Q Ω (c i) (x i) hdata.1 hjL hQ (hc i) hjr
    change trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l = _ at heq
    rw [heq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← mul_add, add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simp only [characterTwist, characterSequence]
    ring
  have hnorm i :
      ‖trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l‖ ≤
        ‖∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ‖ +
        ∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, ‖S i d χ τ - R i d χ τ‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmult i d hd χ τ hτ)
  have hharm :
      (∑ d ∈ initialSegment ⌊L (X j)⌋₊, (d : ℝ)⁻¹) ≤ 1 + Real.log (L (X j)) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, initialSegment]
      using harmonic_floor_le_one_add_log (L (X j)) hjL
  calc
    _ ≤ (∑ i, ‖∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ‖) +
        ∑ i, ∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, ‖S i d χ τ - R i d χ τ‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hnorm i
    _ ≤ (∑ _ : Fin m, K₀ * l * L (X j) ^ (-κ) * (1 + Real.log (L (X j)))) +
        K₁ * Y j * L (X j) ^ (-1 : ℝ) := by
      refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (he Q Ω hQ m x hx)
      refine (hret Q Ω hQ (c i) (hc i) (x i) (hx.1 i)).trans ?_
      exact mul_le_mul_of_nonneg_left hharm
        (mul_nonneg (mul_nonneg hK₀.le hl.le) (Real.rpow_nonneg (zero_le_one.trans hjL) _))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (m : ℝ) * (K₀ * l * L (X j) ^ (-κ) * (1 + Real.log (L (X j)))) =
        ((m : ℝ) * l) * (K₀ * L (X j) ^ (-κ) * (1 + Real.log (L (X j)))) by ring,
        show 2 * K₀ * Y j * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) =
        (2 * Y j) * (K₀ * L (X j) ^ (-κ) * (1 + Real.log (L (X j)))) by ring]
      have hlog : 0 ≤ Real.log (L (X j)) := Real.log_nonneg hjL
      have hp := mul_nonneg (mul_nonneg hK₀.le (Real.rpow_nonneg (zero_le_one.trans hjL) (-κ)))
        (add_nonneg zero_le_one hlog)
      exact add_le_add (mul_le_mul_of_nonneg_right (pieces_card hx hl hY hlY) hp) (le_refl _)

open private drawWeight_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor

/-- On any one dyadic family, restore both deletions using the positive samples
of the whole family. The loss exponents are fixed before the family is given. -/
private theorem fullPiecesBound
    (retained : retainedBoundStatement) (total : totalErrorStatement)
    (pieces_card : ∀ {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}, DisjointPieces Y l x →
      0 < l → 0 < Y → l ≤ Y / 2 → (m : ℝ) * l ≤ 2 * Y)
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    (hscales : ∀ᶠ j in atTop, 1 ≤ L (X j) ∧ 0 < Y j ∧
      0 < pieceLength T (X j) (h j) ∧ pieceLength T (X j) (h j) ≤ Y j / 2) :
    ∃ K₀ K₁ K₂ K₃ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ᶠ j in atTop,
        ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
        let l := pieceLength T (X j) (h j)
        ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
          DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
          (∑ i, ‖∑ n ∈ samples (x i) (x i + l),
            r j n * (W T (X j) (P j) (ν j) n : ℂ) *
                spectrumValue Ω (c i) (n : ZMod Q) (n : ℝ)‖) ≤
            K₀ * Y j * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) +
            K₁ * Y j * L (X j) ^ (-1 : ℝ) +
            K₂ * Y j * L (X j) ^ (-T.aStar / 2) +
            K₃ * Y j * L (X j) ^ (-(1 / 8 : ℝ)) := by
  classical
  have hastar : 0 < T.aStar := hdata.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨K₀, K₁, h₀, h₁, htrim⟩ := trimmedPiecesBound retained total pieces_card T X Y h P ν r a κ hdata hr hlong
  obtain ⟨K₂, h₂, hdel⟩ := Pieces.coprime_deletion atTop T X Y h P ν hdata
    (T.aStar / 2) (by positivity)
  obtain ⟨K₃, h₃, htail⟩ := Pieces.modulus_tail atTop T X Y h P ν hdata (1 / 8) (by norm_num)
  have hprob := hdata.2.2.2.2.2.2.2.2.1
  refine ⟨K₀, K₁, 3 * K₂, 3 * K₃, h₀, h₁, by positivity, by positivity, ?_⟩
  filter_upwards [htrim, hdel, htail, hr, hscales, hprob] with j htrim hdel htail hj hs hp
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc
  let l := pieceLength T (X j) (h j)
  have hY : 0 < Y j := hs.2.1
  have hl : 0 < l := hs.2.2.1
  let S (i : Fin m) := samples (x i) (x i + l)
  have hpw (n : ℕ) : 0 ≤ coprimeW T (X j) (P j) (ν j) Q n := by
    have hb (i : Fin 2) : 0 ≤ bandMark T (X j) i n := by
      unfold bandMark bandWeight harmonicMass
      positivity
    exact mul_nonneg (mul_nonneg (drawWeight_bounds (t := T) hp.2.2 Q n).1 (hb 1)) (hb 0)
  have hdS : Pairwise (fun i k => Disjoint (S i) (S k)) := by
    intro i k hik
    exact Finset.disjoint_left.mpr fun n hn hn' =>
      Set.disjoint_left.mp (hx.2 hik) (mem_samples.mp hn).2 (mem_samples.mp hn').2
  have hN : Finset.univ.biUnion S ⊆ initialSegment ⌊3 * Y j⌋₊ := by
    intro n hn
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hn₀, -, htop⟩ := mem_samples.mp hi
    exact Finset.mem_Icc.mpr ⟨hn₀, (Nat.le_floor_iff' hn₀.ne').mpr
      (htop.trans (by linarith only [(hx.1 i).2, hs.2.2.2, hY]))⟩
  have hd' := deletionBound S hdS (r j)
    (fun i n => spectrumValue Ω (c i) (n : ZMod Q) (n : ℝ))
    (W T (X j) (P j) (ν j)) (coprimeW T (X j) (P j) (ν j) Q)
    (fun n => (modulusPart Q n : ℝ) ≤ L (X j)) hpw
    (fun i n hn => hj.1 n (mem_samples.mp hn).1)
    (fun i n hn => (hc i).2 _ _ (Nat.cast_pos.mpr (mem_samples.mp hn).1))
  have herr := htrim Q Ω hQ m x c hx hc hl hY hs.2.2.2
  have hdel' := hdel Q ⌊3 * Y j⌋₊ hQ.1 (Finset.univ.biUnion S) hN
  have htail' := htail Q ⌊3 * Y j⌋₊ hQ.1 (Finset.univ.biUnion S) hN
  have hfloor : (⌊3 * Y j⌋₊ : ℝ) ≤ 3 * Y j := Nat.floor_le (by positivity)
  have hL : 0 ≤ L (X j) := by linarith only [hs.1]
  have hpow₁ : -T.aStar + T.aStar / 2 = -T.aStar / 2 := by ring
  have hpow₂ : -(1 / 4 : ℝ) + 1 / 8 = -(1 / 8 : ℝ) := by norm_num
  rw [hpow₁] at hdel'
  rw [hpow₂] at htail'
  simp only [not_le] at hd'
  refine hd'.trans (add_le_add (add_le_add herr (hdel'.trans ?_)) (htail'.trans ?_))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor h₂.le)
      (Real.rpow_nonneg hL _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor h₃.le)
      (Real.rpow_nonneg hL _)).trans_eq (by ring)

/-- The total length of these windows is much smaller than the location scale,
even after replacing the window length by a fixed multiple. -/
private theorem eventual_window_le {T : TerminalParameters} {X Y h : ℕ → ℝ}
    (hdata : IsTerminalSize atTop T X Y h) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ j in atTop, h j ≤ b * Y j := by
  obtain ⟨hX, ⟨D, _, hY⟩, c, E, hc, hE, hh⟩ := hdata
  have hlittle := isLittleO_log_rpow_rpow_atTop (E + D) (s := (1 : ℝ)) one_pos
  have hg := (hlittle.comp_tendsto hX).bound hb
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  filter_upwards [hg, hY, hh, hL.eventually_gt_atTop 1, hX.eventually_gt_atTop 0]
    with j hj hYj hhj hLj hXj
  have hLpos := zero_lt_one.trans hLj
  have hbound : L (X j) ^ (E + D) ≤ b * X j := by
    change ‖L (X j) ^ (E + D)‖ ≤ b * ‖X j ^ (1 : ℝ)‖ at hj
    simpa only [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.norm_of_nonneg hXj.le] using hj
  have hY' := (le_div_iff₀ hXj).mp hYj.1
  calc
    h j ≤ L (X j) ^ E := hhj.2
    _ = L (X j) ^ (E + D) * L (X j) ^ (-D) := by
      rw [← Real.rpow_add hLpos, show E + D + -D = E by ring]
    _ ≤ (b * X j) * L (X j) ^ (-D) :=
      mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hLpos.le _)
    _ ≤ b * Y j := by
      rw [mul_assoc, mul_comm (X j)]
      exact mul_le_mul_of_nonneg_left hY' hb.le

private theorem eventual_piece_scales {T : TerminalParameters} {X Y h : ℕ → ℝ}
    (hdata : IsTerminalSize atTop T X Y h) :
    ∀ᶠ j in atTop, 1 ≤ L (X j) ∧ 0 < Y j ∧
      0 < pieceLength T (X j) (h j) ∧ pieceLength T (X j) (h j) ≤ Y j / 2 := by
  have hX := hdata.1
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  have hY := terminalLocationDiverges hX hdata.2.1
  obtain ⟨c, E, hc, _, hh⟩ := hdata.2.2
  filter_upwards [eventual_window_le hdata (b := 1 / 2) (by norm_num),
    hY.eventually_gt_atTop 0, hL.eventually_gt_atTop 1, hh] with j hhalf hYj hLj hhj
  have hLpos := zero_lt_one.trans hLj
  have hM : 0 < pieceCount T (X j) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hLpos _)
  have hhpos : 0 < h j := (mul_pos hc (Real.rpow_pos_of_pos hLpos _)).trans_le hhj.1
  have hMcast : (1 : ℝ) ≤ (pieceCount T (X j) : ℝ) := by exact_mod_cast hM
  refine ⟨hLj.le, hYj, div_pos hhpos (Nat.cast_pos.mpr hM), ?_⟩
  exact (div_le_self hhpos.le hMcast).trans (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hhalf)

/-- Reindex each dyadic subfamily by a finite initial segment and sum its bound. -/
private theorem sum_by_dyadic_family {ι β : Type*} [Fintype ι] [Fintype β]
    (bandIndex : ι → β) (left : β → ℝ) (x : ι → ℝ) (l : ℝ) (f : ι → ℝ)
    (hband : ∀ i, x i ∈ Icc (left (bandIndex i)) (2 * left (bandIndex i)))
    (hdis : Pairwise (fun i j => Disjoint (Ioc (x i) (x i + l)) (Ioc (x j) (x j + l))))
    (bound : β → ℝ)
    (hbound : ∀ b (n : ℕ) (e : Fin n ↪ ι),
      DisjointPieces (left b) l (x ∘ e) → (∑ i, f (e i)) ≤ bound b) :
    (∑ i, f i) ≤ ∑ b, bound b := by
  classical
  calc
    (∑ i, f i) = ∑ b : β, ∑ i ∈ Finset.univ.filter (fun i => bandIndex i = b), f i :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm
    _ ≤ ∑ b, bound b := by
      apply Finset.sum_le_sum
      intro b _
      let s := Finset.univ.filter (fun i => bandIndex i = b)
      let E := (Fintype.equivFin ↥s).symm
      let e : Fin (Fintype.card ↥s) ↪ ι := E.toEmbedding.trans (Function.Embedding.subtype _)
      have hband' (i : Fin (Fintype.card ↥s)) : bandIndex (e i) = b :=
        (Finset.mem_filter.mp (E i).property).2
      have hdis' : DisjointPieces (left b) l (x ∘ e) :=
        ⟨fun i => by simpa only [Function.comp_apply, hband' i] using hband (e i),
          fun i j hij => hdis (e.injective.ne hij)⟩
      have hs : (∑ i, f (e i)) = ∑ i ∈ s, f i := by
        calc
          _ = ∑ i : ↥s, f i := Equiv.sum_comp E (fun i : ↥s => f i)
          _ = _ := Finset.sum_attach s f
      exact hs ▸ hbound b _ e hdis'

private theorem combined_piece_disjoint {m M : ℕ} (I : Fin m → ShortInterval)
    (hI : ∀ i, 0 < (I i).length)
    (hdis : Pairwise fun i j => Disjoint (I i).points (I j).points) :
    Pairwise (fun i j : Fin m × Fin M =>
      Disjoint (SpReconstructSpec.piece (I i.1) M i.2).points
        (SpReconstructSpec.piece (I j.1) M j.2).points) := by
  intro i j hij
  by_cases he : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext he h)
    exact (he ▸ pairwise_piece_points (hI i.1) hne)
  · exact (hdis he).mono (piece_subset (hI i.1) i.2) (piece_subset (hI j.1) j.2)

private def pieceTestMass {Q : ℕ} (w : ℕ → ℝ) (r : ArithmeticSequence) (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (x l : ℝ) : ℝ :=
  ‖∑ n ∈ samples x (x + l), r n * (w n : ℂ) *
      spectrumValue Ω c (n : ZMod Q) (n : ℝ)‖

/-- On each fixed dyadic range the combined error and the retained integral
have a common log-power saving. -/
private theorem eventual_dyadic_bound
    (retained : retainedBoundStatement) (total : totalErrorStatement)
    (packing : ∀ {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}, DisjointPieces Y l x →
      0 < l → 0 < Y → l ≤ Y / 2 → (m : ℝ) * l ≤ 2 * Y)
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ ε : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    (hεκ : ε ≤ κ) (hε₁ : ε ≤ 1) (hε₂ : ε ≤ T.aStar / 2) (hε₃ : ε ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
      let l := pieceLength T (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
        DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
        (∑ i, pieceTestMass (W T (X j) (P j) (ν j)) (r j) Ω (c i) (x i) l) ≤
          K * Y j * (L (X j) ^ (-ε) * (1 + Real.log (L (X j)))) := by
  obtain ⟨K₀, K₁, K₂, K₃, h₀, h₁, h₂, h₃, h⟩ :=
    fullPiecesBound retained total packing T X Y h P ν r a κ hdata hr hlong
      (eventual_piece_scales hdata.2.1)
  refine ⟨K₀ + K₁ + K₂ + K₃, by positivity, ?_⟩
  filter_upwards [h, eventual_piece_scales hdata.2.1] with j hj hs
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc
  refine (hj Q Ω hQ m x c hx hc).trans ?_
  let p := L (X j)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hs.1
  have hy := hs.2.1.le
  have hp (s : ℝ) (hs' : ε ≤ s) : p ^ (-s) ≤ p ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hs.1 (neg_le_neg hs')
  have hmain : K₀ * Y j * p ^ (-κ) * (1 + Real.log p) ≤
      K₀ * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp κ hεκ) (mul_nonneg h₀.le hy)) (by positivity)
  have herr (K s : ℝ) (hK : 0 ≤ K) (hs' : ε ≤ s) :
      K * Y j * p ^ (-s) ≤ K * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
    refine (mul_le_mul_of_nonneg_left (hp s hs') (mul_nonneg hK hy)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hs.1) _)
      (by linarith only [hlog])) (mul_nonneg hK hy)
  change K₀ * Y j * p ^ (-κ) * (1 + Real.log p) + K₁ * Y j * p ^ (-1 : ℝ) +
    K₂ * Y j * p ^ (-T.aStar / 2) + K₃ * Y j * p ^ (-(1 / 8 : ℝ)) ≤ _
  rw [show -T.aStar / 2 = -(T.aStar / 2) by ring]
  calc
    _ ≤ K₀ * Y j * (p ^ (-ε) * (1 + Real.log p)) + K₁ * Y j * (p ^ (-ε) * (1 + Real.log p)) +
        K₂ * Y j * (p ^ (-ε) * (1 + Real.log p)) + K₃ * Y j * (p ^ (-ε) * (1 + Real.log p)) :=
          add_le_add (add_le_add (add_le_add hmain (herr K₁ 1 h₁.le hε₁))
            (herr K₂ (T.aStar / 2) h₂.le hε₂)) (herr K₃ (1 / 8) h₃.le hε₃)
    _ = _ := by change _ = (K₀ + K₁ + K₂ + K₃) * Y j * (p ^ (-ε) * (1 + Real.log p)); ring

/-- Every terminal spectral list forces a lower bound for the sum of the
unnormalized correlations over all pieces. -/
private theorem total_piece_lower {m M Q : ℕ} (I : Fin m → ShortInterval)
    (A : Fin m → IntegerSequence) (w : ℕ → ℝ) (r : ArithmeticSequence)
    (Ω : Finset ℝ) (coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ)
    {Y h h' lengthLo q err : ℝ} (hY : 0 < Y) (hh : 0 < h) (hI : 0 < h')
    (hlo : 0 < lengthLo) (hq : 0 < q) (hlen : lengthLo * h ≤ h')
    (hcount : (Y / h) / q ≤ (m : ℝ)) (hM : 0 < M)
    (hw : ∀ n, 0 ≤ w n) (hr : OneBounded r)
    (hgeom : ∀ i, 0 ≤ (I i).v ∧ (I i).length = h' ∧ SpecdefSpec.HasTerminalBias q (I i) w r (A i))
    (herr : 0 ≤ err) (hsmall : 2 * err ≤ q⁻¹ / 2)
    (happrox : ∀ i j (n : ℤ), n ∈ (SpReconstructSpec.piece (I i) M j).integers →
      ‖SpReconstructSpec.spectralValue Ω (coeff i j) (n : ZMod Q) (n : ℝ) -
          conjugate (A i n)‖ ≤ err) :
    (lengthLo / 2) * Y / q ^ (2 : ℕ) ≤
      ∑ ij : Fin m × Fin M, pieceTestMass w r Ω (coeff ij.1 ij.2)
        (SpReconstructSpec.piece (I ij.1) M ij.2).v (h' / M) := by
  classical
  have hlocal (i : Fin m) : h' * (q⁻¹ / 2) ≤
      ∑ j : Fin M, pieceTestMass w r Ω (coeff i j)
        (SpReconstructSpec.piece (I i) M j).v (h' / M) := by
    obtain ⟨hv, hl, hbias⟩ := hgeom i
    have hp := pieceBiasBound (I i) w r (A i) Ω (coeff i) q err (hl ▸ hI) hv hM hw hr
      hbias herr (happrox i)
    have hcoeff : h' * (q⁻¹ / 2) ≤ (I i).length * (q⁻¹ - 2 * err) := by
      rw [hl]
      exact mul_le_mul_of_nonneg_left (by linarith) hI.le
    refine hcoeff.trans (hp.trans_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    simp only [pieceTestMass, SpReconstructSpec.piece, hl]
  rw [Fintype.sum_prod_type]
  calc
    _ = ((Y / h) / q) * ((lengthLo * h) * (q⁻¹ / 2)) := by
      field_simp [hh.ne', hq.ne']
    _ ≤ (m : ℝ) * (h' * (q⁻¹ / 2)) :=
      mul_le_mul hcount (mul_le_mul_of_nonneg_right hlen (by positivity)) (by positivity) (by positivity)
    _ = ∑ _i : Fin m, h' * (q⁻¹ / 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlocal i

/-- Spectral windows cannot occur frequently under the terminal arithmetic hypotheses. -/
private theorem no_frequent_terminal_spectrum
    (retained : retainedBoundStatement) (total : totalErrorStatement)
    (packing : ∀ {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}, DisjointPieces Y l x →
      0 < l → 0 < Y → l ≤ Y / 2 → (m : ℝ) * l ≤ 2 * Y)
    (T : TerminalParameters) {C C₁ : ℕ} (hC : T.C = C) (hC₁ : T.C₁ = (C₁ : ℝ) + 1)
    (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    {c lo hi lengthLo lengthHi error : ℝ}
    (hlo : 0 < lo) (hlen : 0 < lengthLo) (herr : 0 < error)
    (hspec : ∃ᶠ j in atTop,
      CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j) (spectralEnvelope c (X j))
        lo hi lengthLo lengthHi error C C₁ (W T (X j) (P j) (ν j)) (r j)) : False := by
  classical
  let good (j : ℕ) :=
    CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j) (spectralEnvelope c (X j))
      lo hi lengthLo lengthHi error C C₁ (W T (X j) (P j) (ν j)) (r j)
  let h' (j : ℕ) := if hj : good j then Exists.choose hj else h j
  let lo' := min 1 lengthLo
  let hi' := max 1 lengthHi
  have hlo' : 0 < lo' := lt_min one_pos hlen
  have hX := hdata.2.1.1
  have hY := terminalLocationDiverges hX hdata.2.1.2.1
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  obtain ⟨u, E, hu, hE, hh⟩ := hdata.2.1.2.2
  have hhpos : ∀ᶠ j in atTop, 0 < h j := by
    filter_upwards [hh, hL.eventually_gt_atTop 1] with j hj hjL
    exact (mul_pos hu (Real.rpow_pos_of_pos (zero_lt_one.trans hjL) _)).trans_le hj.1
  have hcomp : ∀ᶠ j in atTop, lo' * h j ≤ h' j ∧ h' j ≤ hi' * h j := by
    filter_upwards [hhpos] with j hj
    by_cases hg : good j
    · have hh' := hg.choose_spec
      simp only [h', dite_eq_left hg]
      obtain ⟨_, _, _, _, _, _, _, hloLength, hhiLength, _⟩ := hh'
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hj.le).trans hloLength,
        hhiLength.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le)⟩
    · simp only [h', dite_eq_right hg]
      exact ⟨mul_le_of_le_one_left hj.le (min_le_left _ _),
        le_mul_of_one_le_left hj.le (le_max_left _ _)⟩
  obtain ⟨d, hcover⟩ := finiteDyadicCover (hi := hi + 1) hlo
  let q (b : Fin d) : ℝ := lo * 2 ^ (b : ℕ)
  have hq (b : Fin d) : 0 < q b := by dsimp [q]; positivity
  have hd (b : Fin d) := terminalDataOfComparable T hdata (q b) lo' hi' (hq b) hlo' h' hcomp
  let ε := min κ (min 1 (min (T.aStar / 2) (1 / 8)))
  have ha : 0 < T.aStar := hdata.1.2.2.2.2.2.2.2.2.2.1
  have hε : 0 < ε := lt_min hlong.1 (lt_min one_pos (lt_min (by positivity) (by norm_num)))
  have hε₂₃ : ε ≤ min (T.aStar / 2) (1 / 8) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hub b := eventual_dyadic_bound retained total packing T X (fun j => q b * Y j) h' P ν r a κ ε
    (hd b) hr hlong (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    (hε₂₃.trans (min_le_left _ _)) (hε₂₃.trans (min_le_right _ _))
  choose K hK hKbound using hub
  have hbounds := eventually_all.mpr hKbound
  have hheights := eventually_all.mpr (fun b => eventually_height_rescale hY (c := (C₁ : ℝ)) (hq b))
  let B := ∑ b : Fin d, K b * q b
  let δ := lengthLo / 2
  have hsmall := eventually_arithmetic_bound_small hX c ε B hε δ (by dsimp [δ]; positivity)
  have herrSmall := eventually_arithmetic_bound_small hX c 2 (4 * error) (by norm_num) 1 one_pos
  have hsize' : ∀ᶠ j in atTop, h' j ≤ Y j := by
    have hd' := terminalDataOfComparable T hdata 1 lo' hi' one_pos hlo' h' hcomp
    have hv := eventual_window_le hd'.2.1 one_pos
    simpa only [one_mul] using hv
  have hprob := hdata.2.2.2.2.2.2.2.2.1
  have he : ∀ᶠ j in atTop, ¬ good j := by
    filter_upwards [hbounds, hheights, hsmall, herrSmall, hsize', hprob, hr, hhpos,
      hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (Real.exp 1), hY.eventually_gt_atTop 0]
      with j hjbound hjheight hjsmall hjerr hjsize hp hjr hjh hjL hjLlarge hjY
    intro hj
    let p := L (X j)
    let w := W T (X j) (P j) (ν j)
    let H := spectralEnvelope c (X j)
    let M := Nat.ceil (p ^ C)
    have hM : 0 < M := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hjL) _)
    have hpieceCount : pieceCount T (X j) = M := by
      simp only [pieceCount, hC, Real.rpow_natCast, M, p]
    let l := h' j / (M : ℝ)
    have hpieceLen : pieceLength T (X j) (h' j) = l := by
      simp only [pieceLength, hpieceCount, l]
    have hH : 0 < H := Real.exp_pos _
    have hH₁ : 1 ≤ H := by
      have hlog : 1 ≤ Real.log p := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hjL)).mpr hjLlarge
      exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hlog) _)
    have hh' := hj.choose_spec
    change ∃ (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence)
      (Q : ℕ) (Ω : Finset ℝ) (coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ), _ at hh'
    obtain ⟨m, I, A, Q, Ω, coeff, hpos, hlow, hhigh, hcount, hdis,
      hQ, hQsize, hΩsize, hτ, hlocal⟩ := hh'
    rw [← show h' j = hj.choose by simp only [h', dite_eq_left hj]] at hpos hlow hhigh hlocal
    let : NeZero Q := ⟨hQ.ne'⟩
    let J (i : Fin m × Fin M) := SpReconstructSpec.piece (I i.1) M i.2
    let x (i : Fin m × Fin M) := (J i).v
    have hI (i : Fin m) : 0 < (I i).length := (hlocal i).2.2.1 ▸ hpos
    have hlJ (i : Fin m × Fin M) : (J i).length = l := by
      simp only [J, SpReconstructSpec.piece, (hlocal i.1).2.2.1, l]
    have hdis' : Pairwise (fun i k : Fin m × Fin M =>
        Disjoint (Ioc (x i) (x i + l)) (Ioc (x k) (x k + l))) := by
      have hd' := combined_piece_disjoint (M := M) I hI hdis
      intro i k hik
      have hh := hd' hik
      change Disjoint (J i).points (J k).points at hh
      simpa only [ShortInterval.points, hlJ, x] using hh
    have hxb (i : Fin m × Fin M) : x i / Y j ∈ Icc lo (hi + 1) := by
      have hfrac : (i.2 : ℝ) ≤ M := by exact_mod_cast i.2.isLt.le
      have hi₂ : 0 ≤ (i.2 : ℝ) := Nat.cast_nonneg _
      have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
      have hl₀ : 0 ≤ l := div_nonneg hpos.le hMpos.le
      have hshift := mul_le_mul_of_nonneg_right hfrac hl₀
      have hmul : (M : ℝ) * l = h' j := by
        change (M : ℝ) * (h' j / M) = h' j
        exact mul_div_cancel₀ _ hMpos.ne' 
      rw [hmul] at hshift
      obtain ⟨hiLo, hiHi, hiLen, -⟩ := hlocal i.1
      have hxform : x i = (I i.1).v + (i.2 : ℝ) * l := by
        simp only [x, J, SpReconstructSpec.piece, hiLen, l]
      rw [hxform]
      constructor
      · apply (le_div_iff₀ hjY).mpr
        change lo * Y j ≤ (I i.1).v + (i.2 : ℝ) * l
        linarith only [hiLo, mul_nonneg hi₂ hl₀]
      · apply (div_le_iff₀ hjY).mpr
        change (I i.1).v + (i.2 : ℝ) * l ≤ (hi + 1) * Y j
        linarith only [hiHi, hshift, hjsize]
    have hchoose (i : Fin m × Fin M) : ∃ b : Fin d, x i ∈ Icc (q b * Y j) (2 * (q b * Y j)) := by
      obtain ⟨b, hb, hbLo, hbHi⟩ := hcover _ (hxb i)
      refine ⟨⟨b, hb⟩, (le_div_iff₀ hjY).mp hbLo, ?_⟩
      simpa only [q, mul_assoc] using (div_le_iff₀ hjY).mp hbHi
    choose band hband using hchoose
    have hcommon (b : Fin d) : IsCommonSpectrum T (X j) (q b * Y j) Q Ω := by
      refine ⟨⟨hQ, ?_⟩, ?_, fun τ ht => ?_⟩
      · simpa only [hC, Real.rpow_natCast] using hQsize
      · simpa only [hC, Real.rpow_natCast] using hΩsize
      · rw [hC₁]
        exact (hτ τ ht).trans (by simpa only [Real.rpow_natCast] using hjheight b)
    have hpiece (i : Fin m × Fin M) : IsPieceSpectrum Ω (coeff i.1 i.2) :=
      ⟨fun b τ ht => ((hlocal i.1).2.2.2.2.2 i.2).2.1 b τ ht,
        fun b u hu => ((hlocal i.1).2.2.2.2.2 i.2).1 b u hu⟩
    have hw (n : ℕ) : 0 ≤ w n := by
      have hw₀ := drawWeight_bounds (t := T) hp.2.2 Q n
      unfold w W SpecdefSpec.terminalWeight SpecdefSpec.intermediateWeight
      exact mul_nonneg (mul_nonneg (hw₀.1.trans hw₀.2) (by
        unfold SpecdefSpec.logPrimeBandWeight bandWeight harmonicMass
        positivity)) (by unfold SpecdefSpec.logPrimeBandWeight bandWeight harmonicMass; positivity)
    let e := error * (p ^ (2 : ℕ))⁻¹
    have he₀ : 0 ≤ e := by positivity
    have heSmall : 2 * e ≤ H⁻¹ / 2 := by
      have he' := (lt_div_iff₀ (pow_pos hH 2)).mp hjerr
      change 4 * error * (p ^ (-2 : ℝ) * (1 + Real.log p)) * H ^ (2 : ℕ) < 1 at he'
      rw [Real.rpow_neg (zero_le_one.trans hjL), Real.rpow_ofNat] at he'
      have hl : 0 ≤ Real.log p := Real.log_nonneg hjL
      have hm : 0 ≤ 4 * e * H := by positivity
      have hm' := mul_le_mul_of_nonneg_left
        (show 1 ≤ (1 + Real.log p) * H by nlinarith only [hl, hH₁, mul_nonneg hl hH.le]) hm
      have heH : 4 * e * H ≤ 1 := by dsimp [e] at hm'; nlinarith only [hm', he']
      have hf : 4 * e ≤ H⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hH).mpr heH
      linarith only [hf]
    have hbottom := total_piece_lower I A w (r j) Ω coeff hjY hjh hpos hlen hH hlow hcount hM hw
      hjr.1 (fun i => ⟨(mul_nonneg hlo.le hjY.le).trans (hlocal i).1,
        (hlocal i).2.2.1, (hlocal i).2.2.2.2.1⟩)
      he₀ heSmall (fun i k n hn => ((hlocal i).2.2.2.2.2 k).2.2 n hn)
    let f (i : Fin m × Fin M) := pieceTestMass w (r j) Ω (coeff i.1 i.2) (x i) l
    have hupp := sum_by_dyadic_family band (fun b => q b * Y j) x l f hband hdis'
      (fun b => K b * (q b * Y j) * (p ^ (-ε) * (1 + Real.log p))) (by
        intro b n g hg
        rw [← hpieceLen] at hg
        simpa only [hpieceLen, f, w, p, Function.comp_apply] using hjbound b Q Ω (hcommon b) n (x ∘ g)
          (fun i => coeff (g i).1 (g i).2) hg (fun i => hpiece (g i)))
    have hupp' : (∑ i, f i) ≤ B * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
      refine hupp.trans_eq ?_
      simp only [B, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hstrict : B * Y j * (p ^ (-ε) * (1 + Real.log p)) < δ * Y j / H ^ (2 : ℕ) := by
      have hs' := mul_lt_mul_of_pos_right hjsmall hjY
      convert hs' using 1 <;> ring
    exact (not_lt_of_ge (hbottom.trans hupp')) hstrict
  exact hspec he

open private pieces_card from MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError

/-- The transfer proof from the schedule iteration and the two terminal
reductions, using the disjoint-family estimates of §10. -/
theorem transferCriterion_conditional.{w,z}
    (remove : LastSpec.removePastStatement.{w,z})
    (spectrum : LastSpec.terminalSpectrumStatement.{w,z}) :
    TransferCriterionSpec.transferCriterionStatement.{w,z} := by
  intro N k dim M basis F hF η₀ hη₀
  obtain ⟨T, C, C₁, hT, hC, hC₁, hreduce⟩ :=
    spectralWindowsOfFailure Iter.iteration remove spectrum basis F hF η₀ hη₀
  refine ⟨T.C, T.B, T.A, hT.2.1, hT.2.2.2.2.2.2.2.2.1,
    by linarith [hT.2.2.1, hT.2.2.2.2.1], ?_⟩
  intro X H r hadm hdil hlong
  by_contra hfail
  obtain ⟨ns, Y, h, P, ν, a, hns, hdata, hr, hlong', c, lo, hi, lengthLo, lengthHi, error,
    hc, hlo, hlhi, hlen, hlens, herr, hspectrum⟩ := hreduce X H r hadm hdil hlong hfail
  obtain ⟨κ, hκ⟩ := hlong'
  exact no_frequent_terminal_spectrum DisjointError.retainedBound DisjointError.totalError
    pieces_card T hC hC₁ (X ∘ ns) Y h P ν (r ∘ ns) a κ hdata hr hκ hlo hlen herr hspectrum

end

end LocalUniformity.TransferCriterion

universe v8_closure_2daf740fdb82538a_u0 v8_closure_2daf740fdb82538a_u1
theorem _root_.«LocalUniformity».«TransferCriterion».«transferCriterion» : _root_.«LocalUniformity».«TransferCriterionSpec».«transferCriterionStatement».{v8_closure_2daf740fdb82538a_u0, v8_closure_2daf740fdb82538a_u1} :=
  @_root_.«LocalUniformity».«TransferCriterion».«transferCriterion_conditional».{v8_closure_2daf740fdb82538a_u0, v8_closure_2daf740fdb82538a_u1} (@_root_.«LocalUniformity».«Last».«removePast».{v8_closure_2daf740fdb82538a_u0, v8_closure_2daf740fdb82538a_u1}) (@_root_.«LocalUniformity».«Last».«terminalSpectrum».{v8_closure_2daf740fdb82538a_u0, v8_closure_2daf740fdb82538a_u1})
