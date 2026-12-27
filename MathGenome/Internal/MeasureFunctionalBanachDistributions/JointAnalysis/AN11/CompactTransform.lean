import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTransform
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CompactDual

noncomputable section
namespace JointAnalysis.AN11
open TopologicalSpace P102.U4
open Expected (Ambient Frequency)

/-- Negative-sign Fourier kernel with complex bilinear coordinate pairing. -/
def planeWave : Expected.planeWaveType := @Expected.planeWaveValue

/-- The unique continuous extension to all smooth functions. -/
def compactExtension : Expected.compactExtensionType := @Expected.compactExtensionValue

def fourierLaplace {d : ℕ} (u : DistributionSpace ℂ (Ambient d))
    (h : IsCompact (relativeSupport u)) (z : Frequency d) : ℂ :=
  compactExtension u h (planeWave z)

def compactFourier {d : ℕ} (u : DistributionSpace ℂ (Ambient d))
    (h : IsCompact (relativeSupport u)) (ξ : Space d) : ℂ :=
  fourierLaplace u h (WithLp.toLp 2 (fun j => (ξ j : ℂ)))

/-- Extension of a localized distribution by zero to the ambient space. -/
def localize : Expected.localizeType := @Expected.localizeValue

theorem compactExtension_spec : Expected.compactExtension_spec := by
  intro d u h
  obtain ⟨_, hf, ht, _⟩ := (compactSupportExtension d ℂ ⊤ u h).choose_spec
  exact ⟨ht, fun L hL => AN07.smoothDualUnique u h L _ hL ht, hf⟩

/-- The smooth functional before restriction to ambient tests. -/
def localizedExtension {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω)
    (a : TestSpace ℂ Ω) : SmoothFunctions ℂ (Ambient d) →L[ℂ] ℂ :=
  let b : WholeTests d ℂ := ⟨a, a.contDiff, a.hasCompactSupport, Set.subset_univ _⟩
  let K : Compacts (Space d) := ⟨tsupport a, a.hasCompactSupport⟩
  (u.comp (stageInclusion ℂ (K := K) a.tsupport_subset)).comp
    ⟨smoothCutoffStage b, smoothCutoffStage_continuous b⟩

theorem localize_spec : Expected.localize_spec := by
  intro d Ω u a
  obtain ⟨v, hv, hc⟩ := AN07.smoothDualRestriction (localizedExtension u a)
  have he : Expected.localizeValue u a = v := by
    apply ContinuousLinearMap.ext
    intro φ
    exact (hv φ).symm
  exact ⟨he.symm ▸ hc, fun _ => rfl⟩

/-- Localization can be paired directly with the plane wave on the original domain. -/
theorem fourierLaplace_localize {d : ℕ} {Ω : Opens (Space d)}
    (u : DistributionSpace ℂ Ω) (a : TestSpace ℂ Ω) (z : Frequency d) :
    fourierLaplace (localize u a) (localize_spec u a).1 z =
      u (coefficientTestProduct ⟨(planeWave z).val,
        (planeWave z).property.1.mono (Set.subset_univ _)⟩ a) := by
  have he : localizedExtension u a = compactExtension (localize u a) (localize_spec u a).1 :=
    (compactExtension_spec (localize u a) (localize_spec u a).1).2.1 _ (fun _ => rfl)
  unfold fourierLaplace
  rw [← he]
  rfl

end JointAnalysis.AN11
