import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarProjective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.IndexDrop
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricSmooth
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BIR01

open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.BIR01
open Toric
universe u
variable {N : Type u} [AddCommGroup N] {Δ Γ Λ R : Set (Set (RealSpace N))}

lemma regularSimplicial {σ : Set (RealSpace N)} (h : Regular σ) : Simplicial σ := by
  obtain ⟨n, r, b, i, rfl⟩ := h
  refine ⟨r, fun j => b (i j), rfl, ?_⟩
  convert (b.baseChange ℝ).linearIndependent.comp i i.injective using 1
  funext j
  exact (b.baseChange_apply ℝ (i j)).symm

/-- Accumulate the subdivisions in chronological order. -/
lemma appendStarRun (run : StarRun R Γ Λ) (prev : StarSequence Δ Γ) :
    StarSequence Δ Λ := by
  induction run with
  | done => exact prev
  | step _ _ present prim inside _ ih => exact ih (.next prev present prim inside)

lemma appendIndexRun {ws : List N} (run : IndexRun Γ ws Λ) (prev : StarSequence Δ Γ) :
    StarSequence Δ Λ := by
  induction run with
  | done => exact prev
  | step drop _ ih =>
    obtain ⟨_, _, _, _, _, τ, I, a, center, _⟩ := drop
    exact ih (.next prev center.1 center.2.1 center.2.2.1)

theorem resolution : BIR01Spec.resolution.{u} := by
  intro k N _ _ Δ B
  obtain ⟨Γ, first, fan, _, _, simpΓ, keepΓ⟩ := StarStep.simplicialize B.fan
  obtain ⟨ws, Λ, second, fanΛ, _, _, reg, keepΛ, _⟩ := IndexDrop.terminate fan simpΓ
  have seq := appendIndexRun second (appendStarRun first .refl)
  obtain ⟨A⟩ := ToricCharts.construction k fanΛ
  obtain ⟨sub, ⟨p, hp, _⟩, properties⟩ := StarProjective.projective A B seq
  obtain ⟨proper, bir, ⟨_, L, _, _, _, ample⟩, proj, unchanged⟩ := properties p hp
  refine ⟨Λ, A, p, sub, reg, (ToricSmooth.fan A.toAtlas).mpr reg, hp, proper, bir,
    ⟨L, ample⟩, proj, ?_⟩
  intro σ s regular
  have t := keepΛ σ (keepΓ σ s (regularSimplicial regular)) regular
  exact ⟨t, unchanged σ s t⟩

end GeoVolumeTwo.BIR01
