import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ClassicalGroups
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiskDegree

noncomputable section
namespace IndexGeometry.TOP05.SixPlaneSpec
open ClassicalGroups JointTopology.Bundles.Clutch
open scoped Matrix

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

/-- Bivectors in skew coordinates. For volume 0123 the Hodge star
pairs 01 with 23, 02 with -13 and 03 with 12, conjugating coefficients. -/
def Fixed (A : Four) : Prop :=
  Aᵀ = -A ∧ A 2 3 = star (A 0 1) ∧ A 1 3 = -star (A 0 2) ∧ A 1 2 = star (A 0 3)

def square (A : Four) : ℝ :=
  ‖A 0 1‖^2 + ‖A 0 2‖^2 + ‖A 0 3‖^2 + ‖A 1 2‖^2 + ‖A 1 3‖^2 + ‖A 2 3‖^2

def Frame (F : (Fin 6 → ℝ) →ₗ[ℝ] Four) : Prop :=
  (∀ A, Fixed A ↔ ∃ v, F v = A) ∧
  ∀ v, square (F v) = ∑ i, v i ^ 2

def frameType : Prop := ∃ F, Frame F

def coverType : Prop :=
  ∃ F, Frame F ∧ ∃ q : C(SU ℂ 4, SU ℝ 6),
    IsCoveringMap q ∧ Function.Surjective q ∧
    (∀ a b, q a = q b ↔ a.val.val = b.val.val ∨ a.val.val = -b.val.val) ∧
    (∀ a b c, a.val.val * b.val.val = c.val.val →
      (q a).val.val * (q b).val.val = (q c).val.val) ∧
    ∀ a v, F ((q a).val.val.mulVec v) = a.val.val * F v * a.val.valᵀ

/-- Positive-dimensional based transitions into O(6) lie in SO(6). -/
def Cyclic {r : ℕ} (b : Rim r) (L : T ℝ b 6 → ℤ) : Prop :=
  Function.Surjective L ∧ (∀ g h, L (product g h) = L g + L h) ∧
    ∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h)

def groupsType : Prop :=
  (∀ j : ℕ, j = 3 ∨ j = 5 → ∀ b : Rim (j+1), ∃ L, Cyclic b L) ∧
  ∀ j : ℕ, j = 2 ∨ j = 4 ∨ j = 6 → ∀ (b : Rim (j+1)) (g h : T ℝ b 6),
    Nonempty (g.BasedHomotopy h)

/-- Euler obstruction in the two hemisphere charts. The constant last
basis vector on the first disk reads as the last column on the equator
in the second chart. Measure its degree on integral reduced H₅. -/
def Euler {b : Rim 6} (g : T ℝ b 6) (d : ℤ) : Prop :=
  ∃ f : C(Rim 6,Rim 6), (∀ x i, (f x).val.val.1 i = (g.map x).val i 5) ∧
    ∀ z : (JointTopology.DiskDegree.B 6).obj (TopCat.of (Rim 6)),
      (JointTopology.DiskDegree.B 6).map (TopCat.ofHom f) z = d • z

def eulerType : Prop :=
  ∀ b : Rim 6, ∃ L, Cyclic b L ∧ ∀ g, Euler g (2 * L g)
end IndexGeometry.TOP05.SixPlaneSpec
