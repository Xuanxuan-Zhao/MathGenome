import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz_CWComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory TopologicalSpace
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs
open P202Specs.Topology (IsWeakHomotopyEquivalence)
open P202.Topology (weakHomotopyEquivalence_comp weakHomotopyEquivalence_of_comp)
open scoped unitInterval

universe u

namespace JointGeometry.StableHurewicz.CWComparison

open private mappingPathLiftMap cwAdmitsSpectrumLifts
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
open private loopMap_weak
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization

private theorem cwStages_areConvenient {E : Spectrum.{u}} (hE : HasCWStructure E) :
    convenientStages E := by
  obtain ⟨X, e, _⟩ := hE
  intro n
  obtain ⟨hCG, hWH⟩ := basedCW_isCGWH (X n)
  let := hCG
  refine ⟨?_, ?_⟩
  · exact uCompactlyGeneratedSpace_of_coinduced (e n).continuous
      (e n).isQuotientMap.eq_coinduced
  · intro K a b
    let back : C(E.stage n, (X n).toBasedSpace) := (e n).symm
    have heq : {x : K | (back.comp a) x = (back.comp b) x} = {x : K | a x = b x} := by
      ext x
      change (e n).symm (a x) = (e n).symm (b x) ↔ a x = b x
      exact (e n).symm.injective.eq_iff
    rw [← heq]
    exact hWH K (back.comp a) (back.comp b)

private theorem loopMap_isWeakEquivalence {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : IsWeakHomotopyEquivalence f.hom) :
    IsWeakHomotopyEquivalence (JointGeometry.CWReplacement.loopMap f).hom := by
  let b : KTheoryFoundations.TopologyModelSpec.BasedMap X.point Y.point :=
    ⟨f.hom, f.point_eq⟩
  have hb := loopMap_weak b ((KTheoryFoundations.Topology.whiteheadCompatibility f.hom).2 hf)
  exact (KTheoryFoundations.Topology.whiteheadCompatibility _).1 hb

private theorem omega_of_levelWeakEquivalence {C Q : Spectrum.{u}} (f : C ⟶ Q)
    (hf : ∀ n, IsWeakHomotopyEquivalence (f.level n).hom) (hQ : IsOmegaSpectrum Q) :
    IsOmegaSpectrum C := by
  intro n
  let Ωf := JointGeometry.CWReplacement.loopMap (f.level (n + 1))
  have hcomm : Ωf.hom.comp (adjoint (C.structureMap n)).hom =
      (adjoint (Q.structureMap n)).hom.comp (f.level n).hom := by
    apply ContinuousMap.ext
    intro x
    exact loop_ext fun t => f.commute n t x
  apply weakHomotopyEquivalence_of_comp _ Ωf.hom (loopMap_isWeakEquivalence _ (hf (n + 1)))
  rw [hcomm]
  exact weakHomotopyEquivalence_comp _ _ (hf n) (hQ n)

/-- Lift the spectrification unit through the mapping-path replacement of the
levelwise CW approximation. This yields a strict map from the given CW spectrum,
with its composite to the telescope based homotopic to the unit. -/
theorem cwOmegaComparison : Specs.Expected.cwOmegaComparison.{u} := by
  intro E hE
  let E' : ConvenientSpectrum.{u} := ⟨E, cwStages_areConvenient hE⟩
  obtain ⟨Q, η, hη⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  obtain ⟨_, _, _, _, hQ, hu⟩ := hη E'
  obtain ⟨C, f, hC, hf, hs⟩ := JointGeometry.CWReplacement.cwReplacement (Q.obj E')
  obtain ⟨g, ⟨H⟩⟩ := mappingPathLiftMap f.hom (cwAdmitsSpectrumLifts hE) hf (η.app E').hom
  refine ⟨E, C.obj, 𝟙 E, g, hE, hC, omega_of_levelWeakEquivalence f.hom hf hQ, ?_, ?_⟩
  · intro j
    change IsIso ((stablePiFunctor j).map (𝟙 E))
    rw [(stablePiFunctor j).map_id E]
    infer_instance
  · intro j
    let P := stablePiFunctor j
    have hcomp : IsIso (P.map (g ≫ f.hom)) := by
      change IsIso (stablePiMap (g ≫ f.hom) j)
      rw [JointGeometry.StableModels.stablePiMap_eq_of_homotopy H j]
      exact hu j
    have : IsIso (P.map f.hom) := hs j
    rw [P.map_comp] at hcomp
    exact IsIso.of_isIso_comp_right (P.map g) (P.map f.hom)

end JointGeometry.StableHurewicz.CWComparison
