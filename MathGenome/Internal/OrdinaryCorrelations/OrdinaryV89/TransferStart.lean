import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferStart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

open Filter LocalUniformity

namespace OrdinaryV89.TransferStart

noncomputable section

universe u v

theorem bandAsymptotics : TransferStartSpec.bandAsymptoticsStatement :=
  Sched.bandAsymptotics

theorem scheduledMoments : TransferStartSpec.scheduledMomentsStatement :=
  Sched.scheduledMoments

theorem initialWeightedTest : TransferStartSpec.initialWeightedTestStatement.{u,v} := by
  classical
  intro N k dim M basis F hF η₀ bg C C₁ hη₀ hbg hC hC₁
  obtain ⟨η₁, hη₁, hstart⟩ := Start.initialTest basis F hF η₀ hη₀
  have hρ : 0 < rho0 := by
    change 0 < (1 : ℝ) / 100000000
    norm_num
  obtain ⟨G, b₁, B₁, b₂, B, a, A, K, s, hG, hb₁, hfixed, hB, hA, hK,
      hs, ha, hinsert⟩ := Sched.insertion.{u,v} bg C C₁ rho0 η₁ hbg hC hC₁ hρ hη₁
  let T : TerminalParameters := ⟨bg, C, C₁, A, b₁, B₁, b₂, B, a, s⟩
  have hT : TransferDataSpec.IsAdmissible T := by
    rcases hfixed with ⟨_, h₁, h₂, h₃, ha₀, ha₁⟩
    refine ⟨hbg, hC, hC₁, ?_, hA, h₁, h₂, h₃, hB, ha₀, ha₁, hs, ?_⟩
    · simpa only [T, TransferDataSpec.G₀, TerminalDataSpec.G₀, hG] using hb₁
    · simpa only [T, TransferDataSpec.K, TerminalDataSpec.K, TerminalDataSpec.G₀,
        hK, hG] using ha
  have hgap : bg + 2 ≤ T.b₁ := by
    change bg + 2 ≤ b₁
    rw [hG] at hb₁
    change bg + 100 * (100 * (C + 10) + C + 10) / ((1 : ℝ) / 100000000) ≤ b₁ at hb₁
    norm_num [div_eq_mul_inv] at hb₁
    linarith
  refine ⟨T, η₁, hT, rfl, rfl, rfl, hgap, hfixed, hη₁, ?_⟩
  intro X H r hscales hr
  obtain ⟨m, t, ht, hlength, htests⟩ := hstart X H r hscales hr
  have hsched : SchedSpec.scheduledAlong X H m t :=
    ⟨hscales, ht, htests.mono fun _ hj => hj.1⟩
  have hinsertion := hinsert basis F hF X H m t hsched r
  let Good (j : ℕ) (test : DownSpec.Representative) : Prop :=
    let θ := StartSpec.stageLength (t j 0) / X j
    let P := SchedSpec.band T.b₁ T.B₁ T.b₂ T.B T.aStar (X j) (m j) (t j)
    DownSpec.isUnitTest (AtomSpec.conjugateObservable F) θ (X j) 1 1 1 3 test ∧
    η₁ ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) test‖ ∧
    η₁ / 2 ≤ ‖DownSpec.pairing θ
      (fun n => SchedSpec.productWeight P (Finset.range (m j + 2)) n.toNat)
      (fun _ => zeroExtend (r j)) test‖
  have hgood : ∀ᶠ j in atTop, ∃ test, Good j test := by
    filter_upwards [htests, hinsertion, hr] with j hj hweight hjr
    obtain ⟨test, hunit, hbias⟩ := hj.2
    exact ⟨test, hunit, hbias, hweight test hjr.1 hunit hbias⟩
  let a₀ (j : ℕ) : DownSpec.Representative :=
    if h : ∃ test, Good j test then h.choose else 0
  refine ⟨m, t, a₀, hsched, hlength, hgood.mono ?_⟩
  intro j hj
  simpa only [a₀, dite_eq_left hj] using hj.choose_spec

end

end OrdinaryV89.TransferStart
