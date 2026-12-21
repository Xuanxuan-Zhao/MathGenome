import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricTypeTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricTypeSigns
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.BonnetMyers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HadamardBasic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped ContDiff Manifold

namespace GeoEleven.D01.SymmetricTypeTopology

open Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.NormalCoordinates
open Specs.GeoEleven.EffectiveSymmetricAlgebra
open Specs.GeoEleven.D01.SymmetricTypeTopology

theorem topology : topologyType := by
  intro E M _ _ _ _ _ _ _ _ _ _ g C R hC hrep hparallel hnonflat hcomplete p hp
  obtain ⟨c, hc, hRic, hsign⟩ :=
    SymmetricTypeSigns.classification g C R hC hrep hparallel hnonflat p hp
  -- Alternation forces the curvature to vanish in dimension one.
  have hn : 2 ≤ Module.finrank ℝ E := by
    by_contra! hdim
    have hpos : 0 < Module.finrank ℝ E := hp.1
    have hone : Module.finrank ℝ E = 1 := by omega
    apply hnonflat
    intro q
    obtain ⟨D, _⟩ := hsign q
    have hAlt (x : TangentSpace 𝓘(ℝ, E) q) : R.val q x x = 0 := by
      have h := D.bracket_first (0, x) (0, x)
      rw [D.alternating] at h
      exact (sub_eq_zero.mp h.symm).symm.trans (lie_self _)
    ext x y : 2
    change R.val q x y = 0
    by_cases hx : x = 0
    · simp [hx]
    · have hdimq : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) q) = 1 := hone
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdimq hx y
      rw [map_smul, hAlt, smul_zero]
  refine ⟨hn, c, hc, hRic, ?_, ?_⟩
  · intro hcpos
    have hden : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
      have hn' : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
      linarith
    let κ := c / ((Module.finrank ℝ E : ℝ) - 1)
    apply GeoEleven.BonnetMyers.compact_of_ricci_lower_bound g C hC R hrep hn κ
      (div_pos hcpos hden) _ hcomplete
    intro q v
    have hscale : ((Module.finrank ℝ E : ℝ) - 1) * κ = c := by
      unfold κ
      rw [mul_div_assoc', mul_div_cancel_left₀ c hden.ne']
    rw [hRic q v v, hscale]
  · intro hcneg q
    have hK (r : M) (x y : TangentSpace 𝓘(ℝ, E) r) (hxy : LinearIndependent ℝ ![x, y]) :
        sectionalCurvatureValue g R r x y hxy ≤ 0 := by
      obtain ⟨_, hD⟩ := hsign r
      obtain ⟨_, _, _, _, hSec⟩ := hD.2.2.2 hcneg
      exact hSec x y hxy
    obtain ⟨hdom, ⟨d, hd⟩, _, _⟩ :=
      GeoEleven.HadamardBasic.cartanHadamard g C hC R hrep hK hcomplete q
    refine ⟨hdom, d, ?_⟩
    intro v
    exact hd ((tangentSpaceCastModel 𝓘(ℝ, E) q) v)

end GeoEleven.D01.SymmetricTypeTopology
