import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.VolumeFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.SmoothData
import Batteries.Tactic.OpenPrivate

open D13Unified Filter Topology Specs.FourVolumes.EQ02.C03_10
open scoped ContDiff
namespace FourVolumes.EQ02.C03_10
open private sliceUnique from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07
universe u v

theorem flowLaw : topological.{u} :=
  ⟨TopologicalFlow.flow, TopologicalFlow.shift, TopologicalFlow.cubic⟩

theorem jacobian : Specs.FourVolumes.EQ02.C03_10.volume.{u,v} := volumeFlow

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem chain (F : ParameterODE E P) (hl : LocalStateLipschitz F.domain F.eval)
    (hd : ∀ p s t x, x ∈ survivingStates F t s p → DifferentiableAt ℝ (timeMap F t s p) x) :
    Cocycle F := by
  intro p s r t x ht hr
  have flow := TopologicalFlow.flow (F.atParameter p) (sliceUnique F hl p)
  have hm : timeMap F r s p x ∈ survivingStates F t r p :=
    ((flow t s).2.2 x ht r hr).1
  refine ⟨hm, ?_⟩
  have he : timeMap F t s p =ᶠ[𝓝 x] timeMap F t r p ∘ timeMap F r s p := by
    filter_upwards [(flow t s).1.mem_nhds ht, (flow r s).1.mem_nhds hr] with y hy hz
    exact ((flow t s).2.2 y hy r hz).2.symm
  exact he.fderiv_eq.trans (fderiv_comp x (hd p r t _ hm) (hd p s r x hr))

private theorem regular (k : ℕ∞ω) (hk : 1 ≤ k) (F : ParameterODE E P)
    (hl : LocalStateLipschitz F.domain F.eval)
    (hc : ContDiffOn ℝ k (fun q : ℝ × ((ℝ × E) × P) =>
      solutionValue F q.1 q.2.1.1 q.2.1.2 q.2.2) (solutionDomain F)) :
    RegularMaps k F := by
  have slice (p : P) (s t : ℝ) :
      ContDiffOn ℝ k (timeMap F t s p) (survivingStates F t s p) := by
    let g := fun x : E => (t, ((s,x),p))
    have hg : ContDiff ℝ k g :=
      contDiff_const.prodMk ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    exact hc.comp hg.contDiffOn (fun _ hx => hx)
  have flow (p : P) := TopologicalFlow.flow (F.atParameter p) (sliceUnique F hl p)
  constructor
  · intro p s t
    exact ⟨(flow p t s).1, (flow p s t).1, (flow p t s).2.1, slice p s t, slice p t s⟩
  · apply chain F hl
    intro p s t x hx
    exact ((slice p s t).of_le hk).differentiableOn_one.differentiableAt
      ((flow p t s).1.mem_nhds hx)

theorem smoothFlow : diffeomorphisms.{u,v} := by
  intro E _ _ _ P _ _ _ F f
  constructor
  · intro k hk hf
    obtain ⟨hl, _, hc, _⟩ := SmoothData.finiteOrder k hk F hf
    exact regular k (by exact_mod_cast hk) F hl hc
  · intro hf
    obtain ⟨hl, _, hc, _⟩ := SmoothData.smooth F hf
    exact regular ∞ (by simp) F hl hc

theorem derivativeFlow : derivativeLaw.{u,v} := by
  intro E _ _ _ P _ _ _ F D hc hd
  have cf : ContinuousOn (fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact F.continuous_field.congr fun z => (Canonical.parameter_eval_mem F _ _ _ z.property).symm
  apply chain F (C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd)
  intro p s t x hx
  exact (((stateVariation F D hc hd).2 s x p hx.1).2 t hx.2).1.differentiableAt

end FourVolumes.EQ02.C03_10
