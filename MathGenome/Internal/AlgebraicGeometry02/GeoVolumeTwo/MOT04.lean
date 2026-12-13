import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotAffineBundle

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStable
open CategoryTheory
universe u
namespace GeoVolumeTwo.MOT04
open Mot

theorem stabilization_conditional
    (stabilize : Stabilization.Expected.stabilization.{u}) :
    Expected.stabilization.{u} := by
  intro k hk
  obtain ⟨M, p, d, a, T, G, S, nis, cofib, _, marked, _, _,
    C, D, e, x, j, F, σ, smash, rep, present, underlying, preserves,
    comparison, colimits, universal, stable⟩ := stabilize k
  obtain ⟨z, unit, v, w, m, susp, zero, finite, hu, hv, _, _, tensor, separate,
    _, _, _, squares⟩ := stable
  refine ⟨M, p, d, T, nis, cofib, marked, C, D, e, x, j, F, σ, smash, rep,
    present, ⟨m, tensor, separate⟩, ⟨z, zero⟩, finite, squares, underlying,
    preserves, comparison, colimits, ⟨v, unit, hu, hv⟩, universal, ?_⟩
  intro E X f bundle
  have := MotAffineBundle.equivalence M f bundle
  exact (SSet.mapHomotopyCategory (p.free ≫ σ)).map_isIso
    (SSet.HomotopyCategory.homMk ((nerve.edgeMk f).map (M.j ≫ Motivic.localization M)))

end GeoVolumeTwo.MOT04

universe v8_closure_610977729f1fb1ab_u0
theorem _root_.«GeoVolumeTwo».«MOT04».«stabilization» : _root_.«GeoVolumeTwo».«MOT04».«Expected».«stabilization».{v8_closure_610977729f1fb1ab_u0} :=
  @_root_.«GeoVolumeTwo».«MOT04».«stabilization_conditional».{v8_closure_610977729f1fb1ab_u0} (@_root_.«GeoVolumeTwo».«MotStable».«stabilization».{v8_closure_610977729f1fb1ab_u0})
