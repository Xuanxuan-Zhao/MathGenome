import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Splitting

noncomputable section
namespace FourVolumeAnalysis.AN17.Splitting
open Metric Set
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (Y Z : Submodule ℝ X)

namespace Model
def PY (h : Y.IsTopCompl Z) := Splitting.PY Y Z h
def PZ (h : Y.IsTopCompl Z) := Splitting.PZ Y Z h
def D (R : ℝ) := Splitting.D Y R
def S (r : ℝ) := Splitting.S Z r
def Q (e : X) (R : ℝ) := Splitting.Q Y e R
def inclusion (K : Set Y) := Splitting.inclusion Y K
abbrev admissible (K : Set Y) := Splitting.admissible Y K
end Model

@[simp] theorem coord_val (e : X) (p : Y × ℝ) :
    (coord Y e p : X) = (p.1 : X) + p.2 • e := rfl

theorem plane_eq_sup (e : X) :
    plane Y e = Y ⊔ Submodule.span ℝ {e} := by
  ext x
  constructor
  · rintro ⟨⟨y,t⟩, rfl⟩
    exact Submodule.mem_sup.mpr ⟨y, y.property, t • e,
      Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨(⟨y, hy⟩, t), rfl⟩

theorem axisMap_injective (h : Y.IsTopCompl Z) (e : Z) (he : ‖e‖ = 1) :
    Function.Injective (axisMap Y (e : X)) := by
  rintro ⟨y,t⟩ ⟨z,s⟩ hx
  change (y : X) + t • (e : X) = (z : X) + s • (e : X) at hx
  have hy := congrArg (Y.projectionOntoL Z h) hx
  rw [map_add, map_add, map_smul, map_smul, Submodule.projectionOntoL_apply_right,
    smul_zero, smul_zero, add_zero, add_zero, Submodule.projectionOntoL_apply_left,
    Submodule.projectionOntoL_apply_left] at hy
  subst z
  have hn : (e : X) ≠ 0 := norm_ne_zero_iff.mp (show ‖(e : X)‖ ≠ 0 from he.symm ▸ one_ne_zero)
  have ht : t = s := smul_left_injective ℝ hn (add_left_cancel hx)
  rw [ht]

variable [FiniteDimensional ℝ Y]

def cylinderEquiv (h : Y.IsTopCompl Z) (e : Z) (he : ‖e‖ = 1) :
    (Y × ℝ) ≃L[ℝ] plane Y (e : X) :=
  (LinearEquiv.ofInjective _ (axisMap_injective Y Z h e he)).toContinuousLinearEquiv

theorem cylinder_geometry (h : Y.IsTopCompl Z) (e : Z) (he : ‖e‖ = 1)
    (R : ℝ) (hR : 0 < R) :
    IsHomeomorph (coord Y (e : X)) ∧
    interior (Q Y e R) = coord Y e '' (ball 0 R ×ˢ Ioo 0 R) ∧
    frontier (Q Y e R) = coord Y e '' ((D Y R ×ˢ Icc 0 R) \ (ball 0 R ×ˢ Ioo 0 R)) := by
  have hc : IsHomeomorph (coord Y (e : X)) :=
    (cylinderEquiv Y Z h e he).toHomeomorph.isHomeomorph
  have hi : interior (D Y R ×ˢ Icc (0 : ℝ) R) = ball 0 R ×ˢ Ioo 0 R := by
    rw [D, interior_prod_eq, interior_closedBall _ hR.ne', interior_Icc]
  have hclosed : IsClosed (D Y R ×ˢ Icc (0 : ℝ) R) :=
    isClosed_closedBall.prod isClosed_Icc
  refine ⟨hc, ?_, ?_⟩
  · rw [Q, ← hc.image_interior, hi]
  · rw [Q, ← hc.image_frontier, frontier, hclosed.closure_eq, hi]

end FourVolumeAnalysis.AN17.Splitting
