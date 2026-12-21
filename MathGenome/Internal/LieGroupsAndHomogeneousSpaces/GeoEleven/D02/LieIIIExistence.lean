import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieIIIExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.RealAdo
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.D02

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- Lie III, existence. Integrate the faithful matrix image intrinsically and
transfer its marking to the simply connected covering group. -/
theorem exists_simplyConnectedIntegration :
    Specs.GeoEleven.D02.LieIIIExistence.exists_simplyConnectedIntegrationType := by
  intro A _ _ _
  obtain ⟨n, _, ρ, hρ⟩ := RealAdo.realAdo A
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := Specs.GeoEleven.MatrixGL.matrixComplete n ℝ
  let : ChartedSpace M Mˣ := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace n ℝ
  obtain ⟨hgeom, _, ⟨hLie⟩, hfin, hT2, hsecond⟩ := MatrixGL.matrixGLGeometry n ℝ
  let := hLie
  let := hfin
  let := hT2
  let := hsecond
  obtain ⟨e, _⟩ := hgeom.2.2.2.2
  let i : A →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, M) Mˣ := e.symm.toLieHom.comp ρ
  have hi : Function.Injective i := e.symm.injective.comp hρ
  obtain ⟨H, grp, top, hausdorff, second, connected, charts, smooth, smoothGroup, S, hS, _⟩ :=
    LieI.existsConnectedImmersedSubgroup (E := M) (G := Mˣ) i.range
  let F := Fin (Module.finrank ℝ i.range) → ℝ
  let := grp
  let := top
  let := hausdorff
  let := second
  let := connected
  let := charts
  let := smooth
  let := smoothGroup

  let d := lieHomDifferential (E := F) (F := M) S.inclusion S.smooth
  have hd : Function.Injective d := by
    intro x y h
    change groupHomDifferential S.inclusion x = groupHomDifferential S.inclusion y at h
    rw [groupHomDifferential_apply, groupHomDifferential_apply] at h
    exact S.injective_mfderiv 1
      ((tangentSpaceCast 𝓘(ℝ, M) (S.inclusion 1) 1).injective h)
  have hrange : d.range = i.range := LieSubalgebra.toSubmodule_injective hS
  let eH : GroupLieAlgebra 𝓘(ℝ, F) H ≃ₗ⁅ℝ⁆ i.range :=
    (LieEquiv.ofInjective d hd).trans
      (LieEquiv.ofEq d.range i.range (congrArg SetLike.coe hrange))
  let mH : LieGroupMarking F H A := eH.trans (LieEquiv.ofInjective i hi).symm

  obtain ⟨C, coverTop, p, basepoint, hcover⟩ := exists_basedUniversalCover F H smooth 1
  let := coverTop
  obtain ⟨coverT2, coverSecond, coverGroup, coverCharts, _, coverSmooth, coverLie, _, _, _, _, _,
    D, _⟩ := exists_universalCoverLieGroup (E := F) p basepoint hcover
  let : SimplyConnectedSpace C := hcover.2
  exact ⟨F, C, inferInstance, inferInstance, inferInstance, coverGroup, coverTop,
    coverT2, coverSecond, inferInstance, hcover.2, coverCharts, coverSmooth, coverLie,
    ⟨D.trans mH⟩⟩

end GeoEleven.D02
