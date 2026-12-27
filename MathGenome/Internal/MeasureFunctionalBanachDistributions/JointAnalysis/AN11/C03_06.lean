import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactTransform
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.DistributionPaleyWiener
import Mathlib.Analysis.Convex.TotallyBounded

namespace JointAnalysis.AN11
open Expected (Ambient)
open AN07
open ExpandedFA.Fourier.PaleyWiener (supportFunction inner_le_supportFunction)
open ExpandedFA.Fourier.DistributionPaleyWiener

private theorem hullSupport {d : ℕ} {K : Set (Space d)} (hne : K.Nonempty)
    (hK : IsCompact K) (hc : IsCompact (closure (convexHull ℝ K))) (η : Space d) :
    supportFunction (closure (convexHull ℝ K)) η = supportFunction K η := by
  have hs : K ⊆ closure (convexHull ℝ K) := (subset_convexHull ℝ K).trans subset_closure
  have hb : closure (convexHull ℝ K) ⊆ {x | inner ℝ x η ≤ supportFunction K η} :=
    closure_minimal (fun _ hx => inner_le_supportFunction_convexHull hK η hx)
      (isClosed_le (by fun_prop) continuous_const)
  apply le_antisymm
  · apply csSup_le ((hne.mono hs).image _)
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx
  · apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact inner_le_supportFunction hc (hs hx) η

theorem fourierLaplaceBound : Expected.fourierLaplaceBound := by
  intro d K hne hK u hu
  let v : Distribution d := distributionEquiv ℂ (Ambient d) u
  have hs : euclideanSupport v = relativeSupport u := by
    change (coordinates d).symm '' ExpandedFA.Distributions.distributionSupport
      (distributionEquiv ℂ (Ambient d) u) = _
    rw [supportComparison, Set.image_preimage_eq _ (coordinates d).symm.surjective]
  have hv : SupportedIn K v := hs.subset.trans hu
  have hc := isCompact_euclideanSupport_of_supportedIn hK hv
  have h : IsCompact (relativeSupport u) := hs ▸ hc
  let L := (smoothExtension v).comp (smoothEquiv ℂ (Ambient d)).toContinuousLinearMap
  have he : L = Expected.compactExtensionValue u h :=
    (compactExtension_spec u h).2.1 L (fun φ =>
      extension d v hc (testEquiv ℂ (Ambient d) φ))
  have ht : Expected.fourierLaplaceValue u h =
      ExpandedFA.Fourier.DistributionPaleyWiener.fourierLaplace v := by
    funext z
    unfold Expected.fourierLaplaceValue
    rw [← he]
    rfl
  have hs' : K ⊆ closure (convexHull ℝ K) := (subset_convexHull ℝ K).trans subset_closure
  have hc' : IsCompact (closure (convexHull ℝ K)) :=
    hK.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨hd, m, C, hC, hb⟩ := forward d _ (hne.mono hs') hc'
    (convex_convexHull ℝ K).closure v (Set.Subset.trans hv hs')
  refine ⟨h, ?_⟩
  rw [ht]
  refine ⟨hd, m, C, hC, fun z => ?_⟩
  simpa only [hullSupport hne hK hc'] using hb z

end JointAnalysis.AN11
