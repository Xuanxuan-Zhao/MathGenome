import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferIteration
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Iter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Last

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.TransferIteration

open BinStepSpec DownSpec LastSpec

private theorem terminalLaw_drawWeight (S : Finset ℕ) (s n : ℕ) :
    primeDrawWeight S (terminalLaw S) s n = primeDrawWeight S (harmonicLaw S) s n := by
  classical
  unfold primeDrawWeight weightedAverage
  apply Finset.sum_congr rfl
  intro ps hps
  have hmem := Fintype.mem_piFinset.mp hps
  simp only [terminalLaw, ite_eq_left (hmem _)]

private theorem finalScale_nonneg (e : Stage) (hX : 1 < e.X) (history : ℕ → ℕ) :
    0 ≤ finalScale e history := by
  have hleft (i q : ℕ) : 0 ≤ e.left i q := by
    unfold Stage.left binLeft
    have hwidth : 0 ≤ bandWidth (e.t i) := Real.exp_nonneg _
    refine mul_nonneg ?_ (pow_nonneg (by linarith) _)
    unfold Stage.ends SchedSpec.endpoints
    have hlog : 0 ≤ Real.log e.X := Real.log_nonneg hX.le
    split_ifs <;> dsimp <;> first | exact Real.rpow_nonneg hlog _ | exact Real.exp_nonneg _
  exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ e.X)
    (Finset.prod_nonneg fun _ _ => hleft _ _)) (pow_nonneg (hleft _ _) _)

universe u v

theorem terminalBias : TransferIterationSpec.terminalBiasStatement.{u,v} := by
  classical
  intro N k dim M basis F hF T hT hfixed X H m t hsched r α a₀ η hη hd hstart
  have hTc := TransferData.admissible_to_companion T hT
  have hs : 2 ≤ T.sStar := hT.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, _, hiterate⟩ := Iter.iteration.{u,v} T.b₁ T.B₁ T.b₂ T.B T.aStar hfixed T.sStar hs
  let e := sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t
  let Good (j : ℕ) (hist : ℕ → ℕ) (b : Representative) : Prop :=
    (∀ i ∈ Finset.Icc 1 (m j), (e j).good i (hist i)) ∧
    isUnitTest F (e j).heat (finalScale (e j) hist) 1 1 (1 / 2) 4 b ∧
    Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) ≤
      ‖correlation (e j).heat (fun n => (e j).past (m j) hist n *
        primeDrawWeight ((e j).primes (m j) (hist (m j)))
          (terminalLaw ((e j).primes (m j) (hist (m j)))) T.sStar n *
        bandWeight ((e j).band 0) n * bandWeight ((e j).band 1) n) (r j) b‖
  have hgood : ∀ᶠ j in atTop, ∃ hist b, Good j hist b := by
    filter_upwards [hiterate basis F hF X H m t hsched η hη r α, hd, hstart,
      hsched.2.2, hsched.1.1.eventually_gt_atTop 1] with j hj hDj hstartj hsj hXj
    obtain ⟨hist, tests, _, hstages, hunit, hbias⟩ := hj (a₀ j) hDj hstartj.1 hstartj.2
    obtain ⟨_, hlo, hhi, _, _⟩ := hstages (m j) hsj.1 le_rfl
    have hscale := finalScale_nonneg (e j) hXj hist
    refine ⟨hist, tests (m j), fun i hi => (hstages i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2).1, ⟨hunit.1, ?_, hunit.2.2⟩, ?_⟩
    · change isUnitTest F (e j).heat (finalScale (e j) hist) 1 1
        (IterSpec.lower C (e j) (m j + 1)) (IterSpec.upper C (e j) (m j + 1))
        (tests (m j)) at hunit
      intro y hy n hn
      apply hunit.2.1 y _ n hn
      intro hinside
      apply hy
      simp only [QuantSpec.locationRange, levelScale, pow_zero, mul_one, Set.mem_Icc]
        at hinside ⊢
      exact ⟨(mul_le_mul_of_nonneg_right hlo hscale).trans hinside.1,
        hinside.2.trans (mul_le_mul_of_nonneg_right hhi hscale)⟩
    · simpa only [terminalLaw_drawWeight, e, sequenceStage] using hbias
  let select (j : ℕ) : (ℕ → ℕ) × Representative :=
    if h : ∃ hist b, Good j hist b then (h.choose, h.choose_spec.choose) else (0, 0)
  let history (j : ℕ) := (select j).1
  let b (j : ℕ) := (select j).2
  obtain ⟨d, _, hdata, hbias⟩ :=
    Last.removePast.{u,v} T hTc basis F hF X H m t hsched r α history b (by
      filter_upwards [hd, hgood] with j hDj hj
      have hg : Good j (history j) (b j) := by
        simpa only [history, b, select, dite_eq_left hj] using hj.choose_spec.choose_spec
      exact ⟨hDj, hg⟩)
  refine ⟨_, _, _, _, ⟨hT, hdata.2⟩, ?_⟩
  filter_upwards [hbias, hsched.2.2] with j hj hsj
  exact ⟨rfl, hj.2.1, by simpa only [hsj.2.1, TransferDataSpec.tStar, SpScaleSpec.tStar,
    SpScaleSpec.L] using hj.2.2.2.2⟩

end OrdinaryV89.TransferIteration
