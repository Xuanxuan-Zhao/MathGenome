import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.JacobianData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section
open MeasureTheory Filter Topology
namespace A056
namespace VarifoldData
open VarifoldDataSpec
abbrev GrassmannBundle : GrassmannBundleType := @A056.GrassmannBundle
abbrev Varifold : VarifoldType := @A056.Varifold
abbrev weight : weightType := @A056.Varifold.weight
abbrev M : MType := @A056.Varifold.M
abbrev WeaklyConverges : WeaklyConvergesType := @A056.Varifold.WeaklyConverges
abbrev C1Diffeomorphism : C1DiffeomorphismType := @A056.C1Diffeomorphism
abbrev planeImage : planeImageType := @A056.planeImage
abbrev planeJacobian : planeJacobianType := @A056.planeJacobian
abbrev bundleMap : bundleMapType := @A056.bundleMap
abbrev push : pushType := @A056.Varifold.push
abbrev unitPlaneVarifold : unitPlaneVarifoldType := @A056.unitPlaneVarifold
abbrev zeroPlane : zeroPlaneType := @A056.zeroPlane
end VarifoldData

variable {N m : ℕ} {U W : Set (E N)}

theorem planeImage_subspace (A : E N →L[ℝ] E N) (hA : Function.Injective A)
    (S : G N m) :
    planeSubspace (planeImage A S) = (planeSubspace S).map A.toLinearMap := by
  have h : Module.finrank ℝ ((planeSubspace S).map A.toLinearMap) = m :=
    (Submodule.equivMapOfInjective A.toLinearMap hA (planeSubspace S)).finrank_eq.symm.trans
      S.property.2
  simp only [planeImage, dite_eq_left h]
  exact Submodule.range_starProjection _

theorem C1Diffeomorphism.injective_fderiv (F : C1Diffeomorphism U W) (x : U) :
    Function.Injective (fderiv ℝ F.val.1 x.val) := by
  obtain ⟨hu, hw, hf, _, hi, h₁, h₂⟩ := F.property
  have df := (h₁.differentiableOn one_ne_zero x.val x.property).differentiableAt
    (hu.mem_nhds x.property)
  have dg := (h₂.differentiableOn one_ne_zero _ (hf x.property)).differentiableAt
    (hw.mem_nhds (hf x.property))
  have he : id =ᶠ[𝓝 x.val] F.val.2 ∘ F.val.1 :=
    Filter.mem_of_superset (hu.mem_nhds x.property) fun _ hy => (hi.1 hy).symm
  have hc := ((dg.hasFDerivAt.comp x.val df.hasFDerivAt).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id _)
  apply Function.LeftInverse.injective (g := fderiv ℝ F.val.2 (F.val.1 x.val))
  intro y
  exact DFunLike.congr_fun hc y

@[simp] theorem zero_plane_subspace (S : G N 0) : planeSubspace S = ⊥ :=
  Submodule.finrank_eq_zero.mp S.property.2

theorem eq_zeroPlane (S : G N 0) : S = zeroPlane N := by
  apply Subtype.ext
  rw [plane_projection S, plane_projection (zeroPlane N), zero_plane_subspace,
      zero_plane_subspace]

@[simp] theorem planeJacobian_zero_dim (A : E N →L[ℝ] E N) (S : G N 0) :
    planeJacobian A S = 1 := by
  have : Subsingleton (planeSubspace S) :=
    (Module.finrank_eq_zero_iff_of_free ℝ (planeSubspace S)).mp S.property.2
  exact columnJacobian_of_subsingleton _

theorem varifold_counting_normalization : H (X := E N) 0 = Measure.count := by
  have hω : ω 0 = 1 := by
    unfold ω euclideanVolume
    rw [volume_euclideanSpace_eq_dirac (Fin 0), Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos)]
  have hc : c 0 = 1 := by simpa [hω] using c_natCast 0
  rw [H, hc, one_smul]
  have aux (s : Set (E N)) (hs : s.Countable) :
      Measure.hausdorffMeasure 0 s = Measure.count s := by
    have hd : s.PairwiseDisjoint (fun x => ({x} : Set (E N))) := by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    have h := measure_biUnion (μ := Measure.hausdorffMeasure 0) hs hd
      (fun x _ => measurableSet_singleton x)
    have h' := measure_biUnion (μ := Measure.count) hs hd
      (fun x _ => measurableSet_singleton x)
    simp only [Set.biUnion_of_singleton, Measure.hausdorffMeasure_zero_singleton,
      Measure.count_singleton] at h h'
    exact h.trans h'.symm
  ext s _
  rcases s.finite_or_infinite with h | h
  · exact aux s h.countable
  obtain ⟨t, ht, htc, hti⟩ := h.exists_subset_countable_infinite
  rw [Measure.count_apply_infinite h]
  exact top_unique ((Measure.count_apply_infinite hti).symm.le.trans
    ((aux t htc).symm.le.trans (measure_mono ht)))

end A056
