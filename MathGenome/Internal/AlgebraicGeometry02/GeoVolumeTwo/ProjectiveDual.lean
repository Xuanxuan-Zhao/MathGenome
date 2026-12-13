import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjectiveDual
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TraceDualityForLineBundles

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.TraceDualityForLineBundles
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf dualCoefficients)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)

universe u
noncomputable section
namespace GeoVolumeTwo.ProjectiveDual

theorem traceDuality : Specs.GeoVolumeTwo.ProjectiveDual.traceDuality.{u} :=
  SchemeFoundations.TraceDualityForLineBundles.traceDuality

set_option backward.isDefEq.respectTransparency false in
theorem lineDuality : Specs.GeoVolumeTwo.ProjectiveDual.lineDuality.{u} := by
  intro k _ X _ p _ d hproj hdim L
  obtain ⟨n, M, j, hj, hp, B, Q, τ, htrace⟩ :=
    traceDuality k X p d hproj hdim
  subst p
  let p := j ≫ Specs.SchemeFoundations.AmbientProjectiveTraceDuality.structuralMap M
  let E := dualCoefficients (relativeDifferentialForms p d) L.val
  obtain ⟨_, pair, perfect, _, vanish⟩ := htrace.2.2 L.val L.property
  constructor
  · intro i hi
    letI := perfect (i : ℤ)
    let f := (cohomologyNatIso p L.val i).toLinearEquiv
    let g := (cohomologyAtNat p E (Int.ofNat_sub hi)).toLinearEquiv
    exact ⟨f.dualMap.trans ((pair (i : ℤ)).flip.toPerfPair.symm.trans g)⟩
  · intro i hi
    have h := (vanish (i : ℤ) (Or.inr (by omega))).1
    exact ModuleCat.isZero_iff_subsingleton.mp
      (h.of_iso (cohomologyNatIso p L.val i).symm)

end GeoVolumeTwo.ProjectiveDual
