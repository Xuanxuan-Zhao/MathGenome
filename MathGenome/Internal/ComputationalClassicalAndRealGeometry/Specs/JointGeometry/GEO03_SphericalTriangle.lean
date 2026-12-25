import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The convex spherical triangle and its inward normals in GEO03-C05-02. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalTriangleSpecs

open P202.SpaceFormData (E)
open JointGeometry.SpaceFormSpecs (Sphere sphereDot sphereTangentPlane)
open scoped BigOperators

/-- Vertices A, B, C in cyclic order, with the paper's nondegeneracy hypothesis. -/
structure Triangle where
  vertex : Fin 3 → Sphere 2
  independent : LinearIndependent ℝ (fun i => (vertex i).val)

/-- The intersection of the sphere with the nonnegative cone on the vertices. -/
def region (T : Triangle) : Set (Sphere 2) :=
  {x | ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ x.val = ∑ i, c i • (T.vertex i).val}

/-- The spherical interior in barycentric cone coordinates. -/
def interior (T : Triangle) : Set (Sphere 2) :=
  {x | ∃ c : Fin 3 → ℝ, (∀ i, 0 < c i) ∧ x.val = ∑ i, c i • (T.vertex i).val}

/-- The minor arc opposite vertex i, expressed as a two-generator cone section. -/
def side (T : Triangle) (i : Fin 3) : Set (Sphere 2) :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x.val = a • (T.vertex (i + 1)).val + b • (T.vertex (i + 2)).val}

/-- The spherical length of the minor arc joining two unit points. -/
def sideLength (T : Triangle) (i : Fin 3) : ℝ :=
  Real.arccos (sphereDot (n := 2) (T.vertex (i + 1)).val (T.vertex (i + 2)).val)

/-- The projection of the endpoint j to the tangent plane at i. -/
def sideProjection (T : Triangle) (i j : Fin 3) : E 3 :=
  (T.vertex j).val - sphereDot (n := 2) (T.vertex i).val (T.vertex j).val • (T.vertex i).val

/-- For distinct i and j this is the unit tangent at i pointing along the minor arc toward j. -/
def sideTangent (T : Triangle) (i j : Fin 3) : E 3 :=
  ‖sideProjection T i j‖⁻¹ • sideProjection T i j

/-- The angle at i between the two tangents directed away from i along its incident sides. -/
def angle (T : Triangle) (i : Fin 3) : ℝ :=
  Real.arccos (sphereDot (n := 2) (sideTangent T i (i + 1)) (sideTangent T i (i + 2)))

/-- The vertex basis of the ambient Euclidean space. -/
def vertexBasis (T : Triangle) : Module.Basis (Fin 3) ℝ (E 3) :=
  basisOfLinearIndependentOfCardEqFinrank T.independent
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])

theorem vertexBasis_apply (T : Triangle) (i : Fin 3) :
    vertexBasis T i = (T.vertex i).val := by
  simp [vertexBasis]

/-- The Euclidean vector representing the i-th coordinate of the vertex basis. -/
def dualNormal (T : Triangle) (i : Fin 3) : E 3 :=
  (InnerProductSpace.toDual ℝ (E 3)).symm ((vertexBasis T).coord i).toContinuousLinearMap

theorem dualNormal_dot (T : Triangle) (i j : Fin 3) :
    sphereDot (n := 2) (dualNormal T i) (T.vertex j).val = if i = j then 1 else 0 := by
  rw [sphereDot, dualNormal, InnerProductSpace.toDual_symm_apply,
    LinearMap.coe_toContinuousLinearMap', ← vertexBasis_apply T j]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

private theorem dualNormal_ne_zero (T : Triangle) (i : Fin 3) : dualNormal T i ≠ 0 := by
  intro h
  simpa [h, sphereDot] using dualNormal_dot T i i

/-- The polar vertex opposite side i, normalized from the dual vertex basis. -/
def polarVertex (T : Triangle) (i : Fin 3) : Sphere 2 :=
  ⟨‖dualNormal T i‖⁻¹ • dualNormal T i, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (dualNormal_ne_zero T i))])⟩

/-- A unit normal to the opposite side plane, pointing toward vertex i. -/
def IsInwardNormal (T : Triangle) (i : Fin 3) (x : Sphere 2) : Prop :=
  0 < sphereDot (n := 2) x.val (T.vertex i).val ∧
    ∀ j : Fin 3, j ≠ i → sphereDot (n := 2) x.val (T.vertex j).val = 0

namespace Expected

def TriangleType := Type
def TriangleValue : TriangleType := Triangle

def regionType := Triangle → Set (Sphere 2)
def regionValue : regionType := region

def interiorType := Triangle → Set (Sphere 2)
def interiorValue : interiorType := interior

def sideType := Triangle → Fin 3 → Set (Sphere 2)
def sideValue : sideType := side

def sideLengthType := Triangle → Fin 3 → ℝ
def sideLengthValue : sideLengthType := sideLength

def sideProjectionType := Triangle → Fin 3 → Fin 3 → E 3
def sideProjectionValue : sideProjectionType := sideProjection

def sideTangentType := Triangle → Fin 3 → Fin 3 → E 3
def sideTangentValue : sideTangentType := sideTangent

def angleType := Triangle → Fin 3 → ℝ
def angleValue : angleType := angle

def polarVertexType := Triangle → Fin 3 → Sphere 2
def polarVertexValue : polarVertexType := polarVertex

def IsInwardNormalType := Triangle → Fin 3 → Sphere 2 → Prop
def IsInwardNormalValue : IsInwardNormalType := IsInwardNormal

def sideTangent_unitType : Prop :=
  ∀ (T : Triangle) (i j : Fin 3), i ≠ j →
    sideTangent T i j ∈ sphereTangentPlane (T.vertex i) ∧ ‖sideTangent T i j‖ = 1

def polarVertex_isInwardNormalType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), IsInwardNormal T i (polarVertex T i)

end Expected

end JointGeometry.SphericalTriangleSpecs
