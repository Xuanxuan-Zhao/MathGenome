import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.IrrepSeparates
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.PeterWeyl
import Mathlib.Topology.UrysohnsLemma

open scoped ContDiff Manifold

namespace GeoEleven.D03

open AN06.Groups
open Specs.GeoEleven.D03.IrrepSeparates

/-- The dense span of irreducible matrix coefficients separates points. -/
theorem irreducibleMatrixSeparatesPoints : irreducibleMatrixSeparatesPointsProp := by
  intro G _ _ _ _ _ x y hxy
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  by_contra! h
  let D := ContinuousMap.evalCLM ℂ (M := ℂ) x - ContinuousMap.evalCLM ℂ (M := ℂ) y
  have hspan : Submodule.span ℂ (Set.range (compactMatrixCoefficient (G := G))) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : i.1.representation x = i.1.representation y := h i.1.representative
    change (i.1.representation x).val i.2.1 i.2.2 -
      (i.1.representation y).val i.2.1 i.2.2 = 0
    rw [hi, sub_self]
  have hker := closure_minimal hspan D.isClosed_ker
  obtain ⟨g, hgx, hgy, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hxy)
  have hx : g x = 0 := hgx (Set.mem_singleton x)
  have hy : g y = 1 := hgy (Set.mem_singleton y)
  let f : C(G, ℂ) := ⟨fun a => (g a : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : (g x : ℂ) - (g y : ℂ) = 0 :=
    hker (PeterWeyl.uniformDensity G f)
  simp [hx, hy] at hf

/-- Irreducible continuous unitary representations separate points of compact Lie groups. -/
theorem irrepSeparates : irrepSeparatesProp := by
  intro E G _ _ _ _ _ _ _ _ _ hG x y hxy
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  obtain ⟨π, hπ⟩ := irreducibleMatrixSeparatesPoints hxy
  let b := EuclideanSpace.basisFun (Fin π.dim) ℂ
  let ρ := π.representation.toUnitary b
  refine ⟨π.dim, ρ, ?_, ?_⟩
  · have heq : UnitarilyEquivalent π.representation.act (fun g v => ρ g v) := by
      refine ⟨b.repr.symm, fun g v => b.repr.injective ?_⟩
      rw [b.repr.apply_symm_apply]
      have h := unitaryCoordinates_symm_act b (π.representation g) (b.repr.symm v)
      change b.repr (ρ g (b.repr.symm v)) =
        π.representation.act g (b.repr (b.repr.symm v)) at h
      rw [b.repr.apply_symm_apply] at h
      exact h.symm
    exact heq.isIrreducible π.2.2.2
  · intro heq
    apply hπ
    exact (unitaryCoordinates b).symm.injective heq

end GeoEleven.D03
