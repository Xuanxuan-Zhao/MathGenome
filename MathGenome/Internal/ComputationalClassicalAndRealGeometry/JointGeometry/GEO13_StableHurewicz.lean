import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableHurewicz_Omega
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_CWComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_StableInvariance
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_Omega
noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs (Spectrum stablePi stablePiMap stableEquivalence)
open JointGeometry.StableChains.Specs (integralHomology)
open JointGeometry.StableExcision.Specs (BoundedBelow)
open JointGeometry.CellularSpectrum.Specs (inducedHomology)

universe u

namespace JointGeometry.StableHurewicz

private def stablePiEquiv {X Y : Spectrum.{u}} {f : X ⟶ Y}
    (hf : stableEquivalence f) (j : ℤ) : stablePi X j ≃+ stablePi Y j := by
  letI : IsIso (stablePiMap f j) := hf j
  exact (asIso (stablePiMap f j)).addCommGroupIsoToAddEquiv

/-- Transport the first-degree comparison from a CW Ω-spectrum along the span
of stable equivalences supplied by the CW comparison. -/
theorem stableHurewicz_conditional (omegaHurewicz : Omega.Specs.omegaHurewicz.{u}) :
    Specs.Expected.stableHurewicz.{u} := by
  intro E hE hEConn k hk
  obtain ⟨D, C, p, q, hD, hC, hOmega, hp, hq⟩ := CWComparison.cwOmegaComparison E hE
  let piToE (j : ℤ) := stablePiEquiv hp j
  let piComparison (j : ℤ) := (piToE j).symm.trans (stablePiEquiv hq j)
  have hEb : BoundedBelow E := ⟨0, hEConn⟩
  have hDb : BoundedBelow D :=
    ⟨0, fun j hj => (piToE j).toEquiv.subsingleton_congr.mpr (hEConn j hj)⟩
  have hCb : BoundedBelow C :=
    ⟨0, fun j hj => (piComparison j).toEquiv.subsingleton_congr.mp (hEConn j hj)⟩
  let homologyComparison (j : ℤ) : integralHomology E j ≅ integralHomology C j := by
    let toE := @asIso _ _ _ _ (inducedHomology ℤ p j)
      (CellularSpectrum.StableInvariance.stableInvariance.{u, 0} ℤ p hD hE hDb hEb hp j)
    let toC := @asIso _ _ _ _ (inducedHomology ℤ q j)
      (CellularSpectrum.StableInvariance.stableInvariance.{u, 0} ℤ q hD hC hDb hCb hq j)
    exact toE.symm ≪≫ toC
  obtain ⟨hBelow, ⟨e⟩⟩ := omegaHurewicz
    (CellularSpectrum.Suspension.cwSuspensionIso.{u, 0} ℤ)
    (fun {X Y} =>
      CellularSpectrum.Suspension.suspensionNaturality.{u, 0} ℤ (X := X) (Y := Y))
    (fun {X Y Z} =>
      CellularSpectrum.Suspension.prismPostcomposition.{u, 0} ℤ (X := X) (Y := Y) (Z := Z))
    (CellularSpectrum.Suspension.stageComparison.{u, 0} ℤ)
    C hC hOmega k (fun j hj => (piComparison j).toEquiv.subsingleton_congr.mp (hk j hj))
  exact ⟨fun j hj => (hBelow j hj).of_iso (homologyComparison j),
    ⟨(piComparison k).trans (e.trans (homologyComparison k).symm.toLinearEquiv.toAddEquiv)⟩⟩

end JointGeometry.StableHurewicz

universe v8_closure_1100f4bfdf979cbd_u0
theorem _root_.«JointGeometry».«StableHurewicz».«stableHurewicz» : _root_.«JointGeometry».«StableHurewicz».«Specs».«Expected».«stableHurewicz».{v8_closure_1100f4bfdf979cbd_u0} :=
  @_root_.«JointGeometry».«StableHurewicz».«stableHurewicz_conditional».{v8_closure_1100f4bfdf979cbd_u0} (@_root_.«JointGeometry».«StableHurewicz».«Omega».«omegaHurewicz».{v8_closure_1100f4bfdf979cbd_u0})
