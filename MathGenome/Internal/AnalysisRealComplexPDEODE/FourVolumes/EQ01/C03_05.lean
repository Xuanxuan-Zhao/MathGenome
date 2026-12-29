import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_04
import MathGenome.Internal.LinearPDE.P201.Elliptic.Neumann

noncomputable section
open P201Specs P201Specs.Neumann P201Specs.NormalTrace P201.Neumann Set TopologicalSpace
open scoped InnerProductSpace
open Filter
namespace FourVolumes.EQ01.C03_05
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem connected : Spec.connected := by
  refine ⟨solvability, ?_⟩
  intro m Ω h D f g u
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hu
    obtain ⟨hl, _, hp⟩ := identification Ω h D f g u hu
    exact ⟨hl, hp⟩
  · rintro ⟨hl, hp⟩
    have hd := P201.NormalTrace.gradientDivergence Ω u (-f) hl
    exact (C02_04.neumann Ω h D (hGradient u) (-f) g hd hp f g).mp ⟨neg_neg f, rfl⟩
  · intro hu c
    apply (solution_iff _ _ _ _).mpr
    intro v
    simp only [map_add, add_apply, energy_constant_left, add_zero,
      (solution_iff D f g u).mp hu]

theorem stability : Spec.stability := by
  intro m Ω h hc D
  obtain ⟨C, hC, hs⟩ := solvability Ω h hc D
  refine ⟨C, hC, ?_⟩
  intro f f' g g' u v hu hv hmu hmv
  apply (hs (f - f') (g - g')).2.2.2.1 (u - v)
  · apply (solution_iff _ _ _ _).mpr
    intro w
    simp only [map_sub, sub_apply, (solution_iff D f g u).mp hu,
      (solution_iff D f' g' v).mp hv]
    simp only [forcing, add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, innerSL_apply_apply, inner_sub_left]
    abel
  · rw [mean_sub Ω h, hmu, hmv, sub_self]

theorem unions : Spec.unions := by
  refine ⟨finiteUnion, ?_⟩
  intro m k Ω h hc hd D f g
  have equiv := union_solution_iff_components Ω h hd D f g
  have glue (us : ∀ i, H ℝ (Ω i) 1) :
      ∃! u, ∀ i, RestrictsTo (⨆ i, Ω i) (Ω i) u (us i) := by
    obtain ⟨u, hu⟩ := exists_gluing Ω hd us
    refine ⟨u, hu, ?_⟩
    intro v hv
    apply P201.hilbertUnderlyingInjective _ 1
    apply MeasureTheory.Lp.ext
    have combine (a b : Space (m+1) → ℝ)
        (he : ∀ i, a =ᵐ[domainMeasure (Ω i)] b) : a =ᵐ[domainMeasure (⨆ i, Ω i)] b := by
      unfold domainMeasure
      rw [Opens.coe_iSup, MeasureTheory.ae_eq_restrict_iUnion_iff]
      exact he
    exact combine _ _ fun i => (hv i).1.trans (hu i).1.symm
  refine ⟨equiv, glue, ?_⟩
  intro compat
  have localSol (i : Fin k) : ∃ u, IsSolution (D i) (f i) (g i) u ∧ mean (Ω i) u = 0 := by
    obtain ⟨_, _, hs⟩ := solvability (Ω i) (h i) (hc i) (D i)
    exact ((hs (f i) (g i)).2.2.1 (compat i)).exists
  choose us hus using localSol
  obtain ⟨u, hu, uniq⟩ := glue us
  refine ⟨u, ⟨(equiv u us hu).mpr fun i => (hus i).1,
    us, fun i => ⟨hu i, (hus i).2⟩⟩, ?_⟩
  rintro v ⟨hv, vs, hvs⟩
  have sv := (equiv v vs fun i => (hvs i).1).mp hv
  apply uniq
  intro i
  rw [← mean_zero_unique (hc i) (D i) (f i) (g i) (vs i) (us i)
    (sv i) (hus i).1 (hvs i).2 (hus i).2]
  exact (hvs i).1

end FourVolumes.EQ01.C03_05
