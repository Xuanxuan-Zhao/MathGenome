import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_05
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.TaylorSmoothness
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse

open D12Complex Filter Set Metric
open scoped Topology

namespace FourVolumeAnalysis.AN04.C01_05

theorem taylor :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), HolomorphicOn Ω f → a ∈ Ω →
    0 < infEDist a Ωᶜ ∧ infEDist a Ωᶜ ≤ powerSeriesRadius (Taylor.coefficients f a) ∧
    ∀ z ∈ eball a (infEDist a Ωᶜ),
      HasSum (fun n => Taylor.coefficients f a n * (z - a)^n) (f z) := by
  intro Ω f a hf ha
  have hp : 0 < infEDist a Ωᶜ := by
    rw [infEDist_pos_iff_notMem_closure, hf.1.isClosed_compl.closure_eq]
    exact fun h => h ha
  have hd : HolomorphicOn (eball a (infEDist a Ωᶜ)) f := by
    refine ⟨isOpen_eball, fun z hz => hf.2 z ?_⟩
    by_contra hn
    have hle : infEDist a Ωᶜ ≤ edist a z := infEDist_le_edist_of_mem hn
    rw [edist_comm] at hle
    exact hle.not_gt hz
  exact ⟨hp, TaylorSmoothness.taylor_radius_lowerBound a _ f hp hd,
    TaylorSmoothness.taylor_hasSum a _ f hp hd⟩

theorem factorZero :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), HolomorphicOn Ω f → a ∈ Ω →
    f a = 0 → ¬ (∀ᶠ z in 𝓝 a, f z = 0) →
    ∃ (m : ℕ) (h : ℂ → ℂ) (U : Set ℂ), 0 < m ∧ a ∈ U ∧ HolomorphicOn U h ∧
      h a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, f z = (z - a)^m * h z := by
  intro Ω f a hf ha hz hn
  obtain ⟨m, hm, _⟩ :=
    ((LocalZeroFactorization.local_zero_factorization f a ⟨Ω, ha, hf⟩).resolve_left
      (fun h => hn h.1)).2
  have hp := (LocalZeroFactorization.finiteOrder_zero_iff f a m hm).mp hz
  obtain ⟨h, ⟨U, haU, hh⟩, hne, heq⟩ := hm
  exact ⟨m, h, U, hp, haU, hh, hne, heq⟩

theorem identity :
  ∀ (Ω S : Set ℂ) (f g : ℂ → ℂ) (a : ℂ),
    IsDomain Ω → HolomorphicOn Ω f → HolomorphicOn Ω g →
    S ⊆ Ω → a ∈ Ω → AccPt a (𝓟 S) → EqOn f g S → EqOn f g Ω := by
  exact IdentityTheorem.identity_of_accPt

theorem normalForm :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ) (m : ℕ), HolomorphicOn Ω f → a ∈ Ω →
    analyticOrderAt (fun z => f z - f a) a = m →
    ∃ (U V : Set ℂ) (w v : ℂ → ℂ), a ∈ U ∧ U ⊆ Ω ∧ BiholomorphicPair U V w v ∧
      w a = 0 ∧ ∀ z ∈ U, f z = f a + (w z)^m := by
  intro Ω f a m hf ha hm
  have hnc : ¬ (∀ᶠ z in 𝓝 a, f z = f a) := by
    intro h
    have ht : analyticOrderAt (fun z => f z - f a) a = ⊤ :=
      analyticOrderAt_eq_top.mpr (h.mono fun _ he => sub_eq_zero.mpr he)
    simp [hm] at ht
  obtain ⟨n, _, r, _, U, w, v, haU, hsub, hp, hw, he, hn⟩ :=
    LocalMappingNormalForm.exists_power_coordinate Ω f a hf ha hnc
  have hnm : n = m := Nat.cast_injective (hn.symm.trans hm)
  subst n
  refine ⟨U, ball 0 r, w, v, haU, hsub, hp, hw, fun z hz => ?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (he z hz)

theorem openMapping :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (¬ ∃ c : ℂ, ∀ z ∈ Ω, f z = c) → IsOpenMap (fun z : Ω => f z) := by
  exact OpenMapping.isOpenMap_of_nonconstant

theorem univalentInverse :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f → InjOn f Ω →
    ∃ g : ℂ → ℂ, BiholomorphicPair Ω (f '' Ω) f g := by
  intro Ω f hΩ hf hi
  obtain ⟨g, hp, _⟩ := UnivalentHolomorphicInverse.injective_holomorphic_inverse Ω f hΩ hf hi
  exact ⟨g, hp⟩

theorem univalentDeriv :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f → InjOn f Ω →
    ∀ a ∈ Ω, deriv f a ≠ 0 := by
  exact UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero

end FourVolumeAnalysis.AN04.C01_05
