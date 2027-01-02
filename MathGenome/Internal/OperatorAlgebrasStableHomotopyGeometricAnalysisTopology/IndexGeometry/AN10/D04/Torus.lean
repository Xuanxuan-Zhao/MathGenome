import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Torus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiracRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiracSummability

noncomputable section
namespace IndexGeometry.AN10.FlatDirac
open Torus
open scoped ContDiff

private def smoothAlgebra (d : ℕ) : StarSubalgebra ℂ C(T d,ℂ) where
  carrier := {f | Torus.Smooth f}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (0 : ℂ)); exact contDiff_const
  one_mem' := by change ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : ℂ)); exact contDiff_const
  algebraMap_mem' z := by change ContDiff ℝ ∞ (fun _ : Fin d → ℝ => z); exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change Torus.Smooth f at hf
    change Torus.Smooth g at hg
    exact ContDiff.add hf hg
  mul_mem' := by
    intro f g hf hg
    change Torus.Smooth f at hf
    change Torus.Smooth g at hg
    exact ContDiff.mul hf hg
  star_mem' := by
    intro f hf
    change Torus.Smooth f at hf
    exact Complex.conjCLE.contDiff.comp hf

theorem torus : Specs.torus := by
  intro d hd S _ _ _ _
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  intro c hc
  obtain ⟨U,M,hU,hmodes,hinj,hm⟩ := action d hd S
  obtain ⟨E,hE,habs⟩ := spectral_blocks hc
  let A := smoothAlgebra d
  let D := diagonal (block c)
  let L := diagonal (radial (d := d) S)
  let π : A →⋆ₐ[ℂ] (H d S →L[ℂ] H d S) := M.comp A.subtype
  have hreg (f : A) : Triple.Spec.Smooth L (π f) ∧
      ∃ C, Triple.Spec.BoundedCommutator D (π f) C ∧ Triple.Spec.Smooth L C := by
    obtain ⟨hs,C,_,_,_,hb,hs'⟩ := regular d hd S c hc U M hmodes hm D L
      (diagonal_acts _) (diagonal_acts _) f.val f.property
    exact ⟨hs,C,hb,hs'⟩
  have ht : Triple.Spec.SpectralTriple (A := ↥A) π D := by
    refine ⟨fun _ _ h => Subtype.ext (hinj h), diag_sa _ (block_star hc), compact hc, ?_⟩
    intro f
    obtain ⟨C,hC,_⟩ := (hreg f).2
    exact ⟨C,hC⟩
  have hacts : Acts (FourVolumeAnalysis.AN09.PVMSpec.pvmIntegralValue E Complex.ofReal)
      (block c) := hE.symm ▸ diagonal_acts (block c)
  obtain ⟨hp,hlog,_⟩ := DiracSummability.summability d hd S c hc E hacts
  refine ⟨A,U,M,D,E,fun _ => Iff.rfl,hU,hmodes,hm,core hc,diagonal_acts _,weighted hc,
    hE,⟨ht,E,hE,?_⟩,?_,hlog⟩
  · rw [habs]
    exact hreg
  · intro p h
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    exact ⟨ht,hd'.trans h,E,hE,hp p h⟩

end IndexGeometry.AN10.FlatDirac
