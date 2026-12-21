import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteCenter
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import Mathlib.Topology.Algebra.OpenSubgroup

open Set
open scoped ContDiff Manifold

namespace GeoEleven.D02.DiscreteCenter

open Specs.GeoEleven.D02.DiscreteCenter
open Specs.GeoEleven.TangentLie

theorem center_closed_discrete : center_closed_discreteType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ hss
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  let I := 𝓘(ℝ, E)
  let R := E →L[ℝ] E
  let J := 𝓘(ℝ, R)
  let := FiniteDimensional.complete ℝ E
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : SecondCountableTopology Rˣ :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let A : G →* Rˣ := adjoint (E := E)
  have hcenter : LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥ :=
    @SemisimpleAlgebra.semisimple_center_eq_bot ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)
      _ _ (tangentLieRingValue (E := E) (G := G))
      (tangentLieAlgebraValue (E := E) (G := G)) (by
        change FiniteDimensional ℝ E
        infer_instance) hss
  have hker : A.ker = Subgroup.center G := AdKernel.adjoint_ker (E := E)
  have hsmooth : ContMDiff I J ∞ A := contMDiff_adjoint
  have hd : Function.Injective (mfderiv I J A (1 : G)) := by
    change Function.Injective (mfderiv I J A (1 : G)).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have hmem : (show GroupLieAlgebra 𝓘(ℝ, E) G from X) ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro Y
      have hXY := adjointDifferential_eq_ad (E := E) A adjoint_val X Y
      change (show R from mfderiv I J A (1 : G) X) (show E from Y) =
        (show GroupLieAlgebra 𝓘(ℝ, E) G from ⁅(show GroupLieAlgebra 𝓘(ℝ, E) G from X), Y⁆) at hXY
      have hxR : (show R from mfderiv I J A (1 : G) X) = 0 := hX
      have hzero := congrArg (fun D : R => D (show E from Y)) hxR
      rw [← neg_eq_zero, lie_skew (show GroupLieAlgebra 𝓘(ℝ, E) G from X) Y]
      exact hXY.symm.trans hzero
    rw [hcenter] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  obtain ⟨_, a, b, h1, _, _, _, _, hnormal⟩ := immersionNormalForm hsmooth hd
  have hinj : a.source.InjOn A := by
    intro x hx y hy hxy
    have hfst : (a x).1 = (a y).1 := by
      simpa only [hnormal x hx, hnormal y hy] using congrArg (fun z => (b z).1) hxy
    have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E -
        Module.finrank ℝ E))) := by
      rw [Nat.sub_self]
      infer_instance
    exact a.toPartialEquiv.injOn hx hy (Prod.ext hfst (Subsingleton.elim _ _))
  have hdisc : DiscreteTopology A.ker := by
    apply discreteTopology_of_isOpen_singleton_one
    have hopen : IsOpen (Subtype.val ⁻¹' a.source : Set A.ker) :=
      a.open_source.preimage continuous_subtype_val
    convert hopen using 1
    ext x
    constructor
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact h1
    · intro hx
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hinj hx h1
        ((MonoidHom.mem_ker.mp x.property).trans A.map_one.symm)))
  rw [← hker]
  let := hdisc
  exact ⟨Subgroup.isClosed_of_discreteTopology, hdisc⟩

theorem subgroup_closed_discrete : subgroup_closed_discreteType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ hss H hH
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hZ := (center_closed_discrete (E := E) (G := G) hss).2
  have hdisc : IsDiscrete (H : Set G) :=
    (isDiscrete_iff_discreteTopology.mpr hZ).mono hH
  exact ⟨H.isClosed_of_isDiscrete hdisc, isDiscrete_iff_discreteTopology.mp hdisc⟩

end GeoEleven.D02.DiscreteCenter
