import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Diffeomorphism
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C08.MovingDomains

noncomputable section
open Set D04 D04.MovingDomains Filter Topology
open Specs.D04.C08.MovingDomains.Model
namespace FourVolumeAnalysis.AN02

theorem transportJordan : Specs.FourVolumeAnalysis.AN02.transportJordan := by
  intro m n J P W Θ e O f hJ hP hW hJW hΘ hd he hO hf hg
  have hd' : ∀ p ∈ P, IsC1Diffeomorphism W (e p).target (e p) := hd
  have hs := fun p hp => (hd' p hp).1
  have hc : ContDiffOn ℝ 2 (fun z : E m × E n => e z.1 z.2) (P ×ˢ W) :=
    hΘ.congr fun z hz => he z.1 hz.1 z.2 hz.2
  obtain ⟨hr, hm⟩ := c2_sufficient P W e hP hW hs hc
    (fun p hp => (hd' p hp).2.2.2)
  have graph : ∀ p ∈ P, ∀ x ∈ closure J, (p, e p x) ∈ O := by
    intro p hp x hx
    rw [he p hp x (hJW hx)]
    exact hg p hp x hx
  have hΦ := (moving_domain J P W e O f hJ hP hW hJW hr hO hf graph).1
  refine ⟨hr, hm, (crOn_iff_contDiffOn 1 P _ hP).mp hΦ, ?_⟩
  intro p hp
  refine ⟨Set.image_congr (fun x hx => he p hp x (hJW (subset_closure hx))),
    jordan_image J P W e hJ hP hW hJW hr p hp,
    (pullback J P W e O f hJ hP hW hJW hr hO hf graph p hp).1, ?_⟩
  intro h
  refine ⟨?_, (velocity_formula J P W e O f hJ hP hW hJW hr hO hf graph hm p hp h).2⟩
  intro y hy
  have hx : (e p).symm y ∈ W := hs p hp ▸ (e p).map_target hy
  have eq : (fun q => e q ((e p).symm y)) =ᶠ[𝓝 p] (fun q => Θ (q, (e p).symm y)) :=
    Filter.Eventually.mono (hP.eventually_mem hp) fun q hq => he q hq _ hx
  unfold velocity
  rw [eq.fderiv_eq]

end FourVolumeAnalysis.AN02
