import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InvariantHermitian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace GeoEleven.D03.InvariantHermitian

open MeasureTheory AN06.Groups
open scoped ComplexConjugate
open AN06.Groups.Haar (compactHaar)

noncomputable section

abbrev average : Specs.GeoEleven.D03.InvariantHermitian.averageType :=
  @Specs.GeoEleven.D03.InvariantHermitian.average

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

section Form

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [tV : TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

private theorem coreTopology_eq (b : InnerProductSpace.Core ℂ V) :
    let : InnerProductSpace.Core ℂ V := b
    let nV : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    tV = nV.toMetricSpace.toUniformSpace.toTopologicalSpace := by
  let : IsModuleTopology ℂ V := isModuleTopologyOfFiniteDimensional
  have h := eq_moduleTopology ℂ V
  let : InnerProductSpace.Core ℂ V := b
  let nV : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : TopologicalSpace V := nV.toMetricSpace.toUniformSpace.toTopologicalSpace
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  let : IsModuleTopology ℂ V := isModuleTopologyOfFiniteDimensional
  exact h.trans (eq_moduleTopology ℂ V).symm

private theorem continuous_core_inner (b : InnerProductSpace.Core ℂ V) :
    Continuous (fun p : V × V => b.inner p.1 p.2) := by
  have ht := coreTopology_eq b
  let : InnerProductSpace.Core ℂ V := b
  let nV : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : TopologicalSpace V := nV.toMetricSpace.toUniformSpace.toTopologicalSpace
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have hc : Continuous (fun p : V × V => b.inner p.1 p.2) := continuous_inner
  change @Continuous (V × V) ℂ (@instTopologicalSpaceProd _ _ tV tV) _ _
  rw [ht]
  exact hc

theorem averagedForm : Specs.GeoEleven.D03.InvariantHermitian.averagedForm := by
  intro G _ _ _ _ _ V _ _ tV _ _ _ _ π b
  let f (v w : V) (g : G) := b.inner (π g v) (π g w)
  have hcont (v w : V) : Continuous (f v w) :=
    (continuous_core_inner b).comp ((π.continuous_orbit v).prodMk (π.continuous_orbit w))
  have hint (v w : V) : Integrable (f v w) (compactHaar G) :=
    (hcont v w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have integral_real (v : V) :
      (∫ g, (f v v g).re ∂compactHaar G) = (∫ g, f v v g ∂compactHaar G).re :=
    integral_re (hint v v)
  have nonneg (v : V) (g : G) : 0 ≤ (f v v g).re := b.re_inner_nonneg _
  have act_mul (g h : G) (v : V) : π (g * h) v = π g (π h v) := by
    change π.toRepresentation (g * h) v = (π.toRepresentation g * π.toRepresentation h) v
    rw [map_mul]
  let c : InnerProductSpace.Core ℂ V :=
    { inner := fun v w => ∫ g, f v w g ∂compactHaar G
      conj_inner_symm := fun v w => by
        change conj (∫ g, f w v g ∂compactHaar G) = _
        rw [← integral_conj]
        exact integral_congr_ae (Filter.Eventually.of_forall fun g => b.conj_inner_symm _ _)
      re_inner_nonneg := fun v => by
        change 0 ≤ (∫ g, f v v g ∂compactHaar G).re
        rw [← integral_real v]
        exact integral_nonneg (nonneg v)
      add_left := fun v w z => by
        simp only [f, map_add, b.add_left]
        exact integral_add (hint v z) (hint w z)
      smul_left := fun v w a => by
        change (∫ g, f (a • v) w g ∂compactHaar G) = _
        simp only [f, map_smul, b.smul_left, integral_const_mul]
      definite := fun v hv => by
        by_contra hne
        have hatOne : (f v v 1).re ≠ 0 := by
          intro hz
          apply hne
          let : InnerProductSpace.Core ℂ V := b
          apply (InnerProductSpace.Core.normSq_eq_zero (𝕜 := ℂ)).mp
          have h1 : π 1 v = v := by simp
          change (b.inner (π 1 v) (π 1 v)).re = 0 at hz
          rw [h1] at hz
          exact hz
        have hpos : 0 < ∫ g, (f v v g).re ∂compactHaar G :=
          integral_pos_of_integrable_nonneg_nonzero
            (Complex.continuous_re.comp (hcont v v))
            (Complex.reCLM.integrable_comp (hint v v)) (nonneg v) hatOne
        rw [integral_real v] at hpos
        change (∫ g, f v v g ∂compactHaar G) = 0 at hv
        simp only [hv, Complex.zero_re, lt_irrefl] at hpos }
  refine ⟨c, fun _ _ => rfl, ?_, coreTopology_eq c⟩
  intro h v w
  change (∫ g, f (π h w) (π h v) g ∂compactHaar G) = _
  simp only [f, ← act_mul]
  exact (GeoEleven.C06.HaarProbability.compactHaar_measurePreserving_mul_right G h).integral_comp
    (measurableEmbedding_mulRight h) (f w v)

omit tV [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] in
private theorem orthonormalCoordinates (c : InnerProductSpace.Core ℂ V) :
    ∃ e : V ≃ₗ[ℂ] RepresentationSpace (Module.finrank ℂ V),
      ∀ v w, inner ℂ (e v) (e w) = c.inner v w := by
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  let e := (stdOrthonormalBasis ℂ V).repr
  exact ⟨e.toLinearEquiv, e.inner_map_map⟩

theorem unitarizedCoordinates : Specs.GeoEleven.D03.InvariantHermitian.unitarizedCoordinates := by
  intro G _ _ _ _ _ V _ _ _ _ _ _ _ π b
  obtain ⟨c, hform, hinv, _⟩ := averagedForm π b
  obtain ⟨e, he⟩ := orthonormalCoordinates c
  let L := e.toContinuousLinearEquiv
  let A (g : G) := (e.symm.trans (actionEquiv π.toRepresentation g)).trans e
  let U (g : G) := (A g).isometryOfInner (by
    intro x y
    change inner ℂ (e (π g (e.symm x))) (e (π g (e.symm y))) = inner ℂ x y
    rw [he, hinv g (e.symm y) (e.symm x), ← he, e.apply_symm_apply, e.apply_symm_apply])
  have act (g : G) (x) : U g x = e (π g (e.symm x)) := rfl
  let σ : UnitaryRepresentation G (RepresentationSpace (Module.finrank ℂ V)) :=
    { toMonoidHom :=
        { toFun := U
          map_one' := by
            apply LinearIsometryEquiv.ext
            intro x
            change e (π.toRepresentation 1 (e.symm x)) = x
            simp
          map_mul' := fun g h => by
            apply LinearIsometryEquiv.ext
            intro x
            change U (g * h) x = U g (U h x)
            simp only [act, e.symm_apply_apply]
            change e (π.toRepresentation (g * h) (e.symm x)) =
              e ((π.toRepresentation g * π.toRepresentation h) (e.symm x))
            rw [map_mul] }
      continuous_orbit := fun x => L.continuous.comp (π.continuous_orbit (e.symm x)) }
  refine ⟨L, σ, fun v w => (he w v).trans (hform v w), ?_⟩
  intro g v
  change e (π g v) = U g (e v)
  rw [act, e.symm_apply_apply]

end Form

theorem average_unitary : Specs.GeoEleven.D03.InvariantHermitian.average_unitary := by
  intro G _ _ _ _ _ V _ _ _ π v w
  change (∫ g, inner ℂ (π g w) (π g v) ∂compactHaar G) = inner ℂ w v
  simp only [LinearIsometryEquiv.inner_map_map, integral_const, probReal_univ, one_smul]

end

end GeoEleven.D03.InvariantHermitian
