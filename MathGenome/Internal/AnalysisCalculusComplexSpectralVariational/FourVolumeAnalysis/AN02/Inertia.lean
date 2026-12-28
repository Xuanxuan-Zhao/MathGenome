import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Inertia
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_03
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C03.Symmetry.Model
open QuadraticForm

open Specs.FourVolumeAnalysis.AN02 (subspaceDims)

namespace FourVolumeAnalysis.AN02

private theorem dims_subset {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (P : W → Prop) :
    subspaceDims (fun v => P (e v)) ⊆ subspaceDims P := by
  rintro d ⟨S, hd, hS⟩
  refine ⟨S.map e.toLinearMap, (e.submoduleMap S).finrank_eq.symm.trans hd, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := (e.submoduleMap S).surjective w
  exact hS v (fun h => hw (by rw [h, map_zero]))

theorem subspaceDims_pullback :
  ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (P : W → Prop), subspaceDims (fun v => P (e v)) = subspaceDims P := by
  intro V W _ _ _ _ e P
  refine Set.Subset.antisymm (dims_subset e P) ?_
  simpa only [LinearEquiv.apply_symm_apply] using
    dims_subset e.symm (fun v => P (e v))

theorem nondegenerate_pullback :
  ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (B : W → W → ℝ),
    (∀ v, (∀ u, B (e v) (e u) = 0) → v = 0) ↔ (∀ w, (∀ z, B w z = 0) → w = 0) := by
  intro V W _ _ _ _ e B
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [h v (fun u => hw (e u)), map_zero]
  · intro h v hv
    apply e.injective
    rw [map_zero]
    apply h
    intro z
    obtain ⟨u, rfl⟩ := e.surjective z
    exact hv u

theorem hessian_nondegenerate_iff :
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U →
    ((∀ v, (∀ u, higherDifferential 2 f x ![v,u] = 0) → v = 0) ↔ (hessian f x).det ≠ 0) := by
  intro n U f x hU hx hf
  simp only [second_differential_hessian (k := 2) U f x hU hx hf le_rfl]
  rw [nondegenerate_pullback (coordinates n)
    (fun v u => dotProduct v ((hessian f x).mulVec u))]
  exact Matrix.separatingLeft_def.symm.trans Matrix.separatingLeft_iff_det_ne_zero

theorem hessian_indices :
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U →
    IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f x ![v,v]))
      (sigPos (hessian f x).toQuadraticForm') ∧
    IsGreatest (subspaceDims (fun v => higherDifferential 2 f x ![v,v] < 0))
      (sigNeg (hessian f x).toQuadraticForm') := by
  intro n U f x hU hx hf
  let Q := (hessian f x).toQuadraticForm'
  have hq (v : E n) : higherDifferential 2 f x ![v,v] = Q (coordinates n v) :=
    (second_differential_hessian (k := 2) U f x hU hx hf le_rfl v v).trans
      (Matrix.toLinearMap₂'_apply' _ _ _).symm
  simp only [hq]
  rw [subspaceDims_pullback (coordinates n) (fun v => 0 < Q v),
      subspaceDims_pullback (coordinates n) (fun v => Q v < 0)]
  refine ⟨sigPos_isGreatest Q, ?_⟩
  have hn : IsGreatest (subspaceDims (fun v => 0 < -Q v)) (sigNeg Q) :=
    sigNeg_isGreatest Q
  simpa only [neg_pos] using hn

theorem hessian_indices_sum :
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U → (hessian f x).det ≠ 0 →
    sigPos (hessian f x).toQuadraticForm' + sigNeg (hessian f x).toQuadraticForm' = n := by
  intro n U f x hU hx hf hd
  let H := hessian f x
  have hs : H.IsSymm := D04.hessian_symmetric U f x (finite_pointwise 2 U f hU hf x hx)
  have ha : QuadraticMap.associated H.toQuadraticForm' = H.toBilin' := by
    apply QuadraticMap.associated_left_inverse ℝ
    exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs).eq
  have hn : H.toQuadraticForm'.Nondegenerate := by
    rw [← QuadraticMap.nondegenerate_associated_iff, ha]
    exact LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero.mpr hd
  have h := sigPos_add_sigNeg_add_radical (Q := H.toQuadraticForm')
  rw [hn.radical_eq_bot] at h
  simpa using h

end FourVolumeAnalysis.AN02
