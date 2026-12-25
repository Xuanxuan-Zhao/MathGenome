import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_02_RightChart
import Mathlib.Algebra.Torsor.Defs

namespace JointGeometry.AffineChartSpec

open ProjectiveSpec
open RightChartSpec

/-- The affine torsor obtained by transporting addition and subtraction in coordinates. -/
@[instance_reducible] def coordinateTorsor {V P : Type*} [AddGroup V] (c : V ≃ P) : AddTorsor V P where
  vadd v p := c (v + c.symm p)
  vsub p q := c.symm p - c.symm q
  zero_vadd p := by
    change c (0 + c.symm p) = p
    simp
  add_vadd v w p := by
    change c ((v + w) + c.symm p) = c (v + c.symm (c (w + c.symm p)))
    simp [add_assoc]
  nonempty := ⟨c 0⟩
  vsub_vadd' p q := by
    change c (c.symm p - c.symm q + c.symm q) = p
    simp
  vadd_vsub' v p := by
    change c.symm (c (v + c.symm p)) - c.symm p = v
    simp

set_option linter.checkUnivs false in
def coordinateTorsorType := ∀ {V P : Type*} [AddGroup V], (V ≃ P) → AddTorsor V P

/-- An affine chart and its incidences in coordinates adapted to an arbitrary hyperplane. -/
def affineChart : Prop := ∀ (F : Type*) [Field F] (n : ℕ)
    (H : Submodule F (Fin (n + 1) → F)), IsHyperplane H →
  ∃ e : (Fin (n + 1) → F) ≃ₗ[F] (F × (Fin n → F)),
    H.map e.toLinearMap = infinity ∧
    ∃ c : (Fin n → F) ≃ {p // p ∉ pointSet H},
      letI := coordinateTorsor c
      let chartTrace := fun L : Submodule F (Fin (n + 1) → F) =>
        {p : {p // p ∉ pointSet H} | p.val ∈ pointSet L}
      let closure := fun a v : Fin n → F =>
        (lineClosure (K := F) a v).map e.symm.toLinearMap
      let ideal := fun (v : Fin n → F) (hv : v ≠ 0) =>
        projectivity e.symm (idealPoint v hv)
      (∀ x, (c x).val = projectivity e.symm (finitePoint x)) ∧
      (∀ (v x : Fin n → F), v +ᵥ c x = c (v + x)) ∧
      (∀ L, chartTrace L = ∅ ↔ L ≤ H) ∧
      (∀ L, IsLine L → ¬ L ≤ H →
        ∃ a v : Fin n → F, v ≠ 0 ∧ L = closure a v) ∧
      (∀ (a v : Fin n → F) (hv : v ≠ 0),
        IsLine (closure a v) ∧
        chartTrace (closure a v) = c '' affineLine (K := F) a v ∧
        pointSet (closure a v) ∩ pointSet H = {ideal v hv} ∧
        ∀ L, IsLine L → chartTrace L = chartTrace (closure a v) → L = closure a v) ∧
      (∀ (v w : Fin n → F) (hv : v ≠ 0) (hw : w ≠ 0),
        ideal v hv = ideal w hw ↔ Submodule.span F {v} = Submodule.span F {w}) ∧
      ∀ p, p ∈ pointSet H ↔ ∃ (v : Fin n → F) (hv : v ≠ 0), p = ideal v hv

/-- In dimension zero the chart has one point and there are no projective lines. -/
def zeroDimensionalChart : Prop := ∀ (F : Type*) [Field F]
    (H : Submodule F (Fin 1 → F)), IsHyperplane H →
  (∃! p : Projectivization F (Fin 1 → F), p ∉ pointSet H) ∧
  ∀ L : Submodule F (Fin 1 → F), ¬ IsLine L

end JointGeometry.AffineChartSpec
