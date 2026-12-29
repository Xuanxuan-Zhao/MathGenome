import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.FourierSobolev.Topics.P102.U4

/-! Local statements act on each scalar component over either field. The
W^{m,2} norm is equivalent to the Hilbert norm via P201.hToW. -/
noncomputable section
open Filter Set MeasureTheory P102.U4 P102.Trace.Ordinary
open scoped ContDiff Topology
namespace FourVolumes.EQ01.SobolevPatch.Spec
open FourVolumes.EQ01.Spatial.Spec hiding Space

def localDensity : Prop :=
  ∀ {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain d} {f : Space d → 𝕜},
    MemHLoc Ω m f → ∀ U, CompactlyContained U Ω →
    ∃ (u : W 𝕜 U m 2) (v : ℕ → W 𝕜 U m 2) (a : ℕ → Space d → 𝕜),
      f =ᵐ[domainMeasure U] sobolevUnderlying u ∧ Tendsto v atTop (𝓝 u) ∧
      ∀ k, ContDiffOn ℝ ∞ (a k) U ∧ RepresentsSobolevOn (a k) (v k)

def compactDensity : Prop :=
  ∀ {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain d} (u : W 𝕜 Ω m 2),
    HasCompactSupportIn (sobolevUnderlying u) →
    ∃ (v : ℕ → W 𝕜 Ω m 2) (a : ℕ → Test 𝕜 Ω),
      Tendsto v atTop (𝓝 u) ∧ ∀ k, RepresentsSobolevOn (a k) (v k)

/-- The classical chain rule extends continuously in every coordinate
of the jet. The first-order formula can also be iterated on lower jets. -/
def chartRule : Prop :=
  ∀ {d m : ℕ} {𝕜 : Type} [RCLike 𝕜], 0 < d →
    ∀ (U V : Domain d) (g h : Space d → Space d),
    IsCompact (closure (V : Set (Space d))) → IsCompact (closure (U : Set (Space d))) →
    (∀ x ∈ closure (V : Set (Space d)), ContDiffAt ℝ ∞ g x) →
    (∀ x ∈ closure (U : Set (Space d)), ContDiffAt ℝ ∞ h x) →
    MapsTo g V U → MapsTo h U V → LeftInvOn h g V → LeftInvOn g h U →
    ∃ T : W 𝕜 U m 2 →L[𝕜] W 𝕜 V m 2,
      (∀ u, sobolevUnderlying (T u) =ᵐ[domainMeasure V] (sobolevUnderlying u ∘ g)) ∧
      (∀ u (f : Space d → 𝕜), ContDiffOn ℝ ∞ f U →
        sobolevUnderlying u =ᵐ[domainMeasure U] f → RepresentsSobolevOn (f ∘ g) (T u)) ∧
      ∀ (hm : 0 < m) u (j : Fin d),
        sobolevDerivative (T u) ⟨{j}, by simp; exact hm⟩ =ᵐ[domainMeasure V]
          fun x => ∑ i : Fin d, fderiv ℝ g x (coordinateVector d j) i •
            sobolevDerivative u ⟨{i}, by simp; exact hm⟩ (g x)

/-- D may be either of the bounded Lipschitz pieces. Norm continuity
gives H¹ convergence and then L² convergence on the entire boundary. -/
def traceJets : Prop :=
  ∀ {n m : ℕ} (𝕜 : Type) [RCLike 𝕜] (D : Domain (n+1)), P201.IsBoundedLipschitzOpen D →
    ∃ T : W 𝕜 D 1 2 →L[𝕜] BoundaryLp 𝕜 D 2, IsTrace T ∧
      ∀ α : SobolevIndex (n+1) m, α.val.card < m →
        ∃ A : W 𝕜 D m 2 →L[𝕜] W 𝕜 D 1 2,
          (∀ u, sobolevUnderlying (A u) = sobolevDerivative u α) ∧
          ∀ (u : W 𝕜 D m 2) (v : ℕ → W 𝕜 D m 2), Tendsto v atTop (𝓝 u) →
            Tendsto (fun k => A (v k)) atTop (𝓝 (A u)) ∧
            Tendsto (fun k => T (A (v k))) atTop (𝓝 (T (A u)))

/-- Vanishing only on the part of the boundary in O suffices.
V can cross the interface. No condition is imposed on the artificial
outer boundary. -/
def extendSide : Prop :=
  ∀ {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {D O V : Domain (n+1)},
    P201.IsBoundedLipschitzOpen D → CompactlyContained V O →
    ∀ (T : W 𝕜 D 1 2 →L[𝕜] BoundaryLp 𝕜 D 2), IsTrace T →
    ∀ u : W 𝕜 D m 2,
    (∀ α : SobolevIndex (n+1) m, α.val.card < m →
      ∀ w : W 𝕜 D 1 2, sobolevUnderlying w = sobolevDerivative u α →
        ∀ᵐ x ∂P201.boundaryMeasure D, x ∈ O → T w x = 0) →
    ∃ v : W 𝕜 V m 2, ∀ α, sobolevDerivative v α =ᵐ[domainMeasure V]
      (D : Set (Space (n+1))).indicator (sobolevDerivative u α)

end FourVolumes.EQ01.SobolevPatch.Spec
