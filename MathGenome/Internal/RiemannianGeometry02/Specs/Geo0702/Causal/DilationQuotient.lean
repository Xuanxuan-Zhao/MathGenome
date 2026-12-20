import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.StandardCoverings
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Products

set_option autoImplicit false

namespace Specs.Geo0702.Causal.DilationQuotient

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.SphereTorusData _root_.SmoothManifolds.CoveringData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.StandardCoveringData
  _root_.SmoothManifolds.MapData

abbrev PuncturedPlane := {x : Euclidean 2 // x ≠ 0}
abbrev Angle := AddCircle (1 : ℝ)
abbrev Torus := Sphere 1 × Angle

noncomputable def radius (x : Euclidean 2) : ℝ := Real.sqrt (squareSum x)

noncomputable def logRadius (x : PuncturedPlane) : ℝ := Real.logb 2 (radius x.val)

private theorem radius_sq_pos (x : PuncturedPlane) : 0 < squareSum x.val := by
  rw [squareSum, Fin.sum_univ_two]
  by_contra! h
  have h0 : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  have h1 : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  apply x.property
  funext i
  fin_cases i <;> assumption

noncomputable def direction (x : PuncturedPlane) : Sphere 1 :=
  ⟨fun i => x.val i / radius x.val, by
    rw [squareSum, Fin.sum_univ_two]; simp only [div_pow, ← add_div]
    have hh := radius_sq_pos x
    have hsq := Real.sq_sqrt hh.le
    rw [radius, hsq]
    simp only [squareSum, Fin.sum_univ_two] at hh ⊢
    exact div_self hh.ne'⟩

noncomputable def projectionValue (x : PuncturedPlane) : Torus :=
  (direction x, (logRadius x : Angle))

/-- Evaluation of a one-tuple identifies the quotient coordinates with the scalar angle. -/
def angleHomeomorph : FlatTorus 1 ≃ₜ Angle := Homeomorph.funUnique (Fin 1) Angle

def ProjectionType := PuncturedPlane → Torus

def Fibers : Prop :=
  ∀ x y : PuncturedPlane, projectionValue x = projectionValue y ↔
    ∃ k : ℤ, y.val = (2 : ℝ)^k • x.val

/-- The source structure is inherited from the ordinary plane. The target structure
is the product of the hemisphere atlas and the quotient atlas of real intervals. -/
def QuotientGeometry : Prop :=
  IsCompact (univ : Set Torus) ∧ IsConnected (univ : Set Torus) ∧
  IsOpenQuotientMap projectionValue ∧
  ∃ (E : SmoothManifold 2 .euclidean (Euclidean 2))
    (h : IsOpen ({x : Euclidean 2 | x ≠ 0} : Set (Euclidean 2)))
    (S : SmoothManifold 2 .euclidean PuncturedPlane)
    (C : ProductCoordinates 1 .euclidean 1 .euclidean .euclidean)
    (T : SmoothManifold 2 .euclidean Torus),
    E.smoothStructure.val = maximalExtension ⊤ (euclideanAtlas 2) ∧
    S.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas E.smoothStructure.val {x | x ≠ 0} h) ∧
    T.smoothStructure.val = maximalExtension ⊤
      (productAtlas C (hemisphereAtlas 1) (transportAtlas angleHomeomorph (angleAtlas 1))) ∧
    IsSmoothCovering S T projectionValue ∧
    ∀ x : PuncturedPlane, ∃ e : OpenPartialHomeomorph PuncturedPlane Torus,
      x ∈ e.source ∧ EqOn e projectionValue e.source ∧
      ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val e e.source ∧
      ∀ p ∈ e.target,
        ((logRadius (e.symm p) : ℝ) : Angle) = p.2 ∧
        (e.symm p).val = Real.exp (logRadius (e.symm p) * Real.log 2) • p.1.val

end Specs.Geo0702.Causal.DilationQuotient
