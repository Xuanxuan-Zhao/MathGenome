import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereConn

noncomputable section
namespace JointTopology.Homotopy.HEvenSphere.Spec
open P202.Cellular P202Specs.Topology HUniversalPrimitive.Spec HUniversal.Spec
open HReplacements.Spec PL PL.Integration HPi.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Presentation by 1 and the degree n class v, with the sole relation v² = 0. -/
def Truncated (A : CDGA) (n : ℕ) (v : A.Cohomology) : Prop :=
  v ∈ A.cohomologyGrade n ∧ v * v = 0 ∧
  Function.Bijective (fun q : ℚ × ℚ => q.1 • (1 : A.Cohomology) + q.2 • v)

/-- Positive homotopy groups indexed one below their degree. -/
def Groups (n : ℕ) {Y : Type} [TopologicalSpace Y] (y : Y) : Prop :=
  PathConnectedSpace Y ∧
  Nonempty (positivePi (n-1) Y y ≃* Multiplicative ℚ) ∧
  Nonempty (positivePi (2*n-2) Y y ≃* Multiplicative ℚ) ∧
  ∀ j, j+1 ≠ n → j+1 ≠ 2*n-1 → Subsingleton (positivePi j Y y)

/-- The orientation is chosen by the integral generator on which the class evaluates to one. -/
def Fundamental {S : SimplexSystem} (P : PolynomialForms.{0} S) (J : Integral S)
    {r : ℕ} (x : C1_1.Spec.Sphere (r+1)) (a : Form P (C1_1.Spec.Sphere (r+1)) (r+1)) : Prop :=
  ∃ (e : (red x).homology ((r+1 : ℕ) : ℤ) ≃ₗ[ℤ] ℤ) (c : Cn (C1_1.Spec.Sphere (r+1)) (r+1)),
    representsCycle x c (e.symm 1) ∧ integrate P J a c = 1

/-- n = r+2 and the exterior letter has degree m = 2n-1. -/
def evenSphere : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{0} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{0}, HUniversal.Spec.normalized h ∧
  ∀ (b : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ)), b () = LinearMap.id →
  ∀ r : ℕ, Even (r+2) →
  let n := r+2
  let m := r+r+3
  ∀ (B Z : Type) [TopologicalSpace B] [CWStructure B] [TopologicalSpace Z] [CWStructure Z]
    (M : HUniversal.Spec.Model ℚ (r+1) B) (N : HUniversal.Spec.Model ℚ m Z),
    ∃ _ : PathConnectedSpace B, ∃ _ : PathConnectedSpace Z,
    ∃ (a : Unit → Form P B n) (c : Unit → Form P Z (m+1))
      (ha : dual P J b h M a) (_ : dual P J b h N c)
      (k : PointedMap B Z M.point N.point) (β : Form P B m)
      (ω : Unit → Form P B (m+1)),
      (ω ()).val = (a ()).val * (a ()).val ∧
      (ω ()).val = (pull P k.map).toAlgHom (c ()).val + (Alg P B).d β.val ∧
      ∃ (p : C(hofib k.map N.point,B)) (D : Extension (Alg P B) m ω)
        (F : CDGA.Hom D.T (Alg P (hofib k.map N.point))),
        (∀ z, p z = base k.map N.point z) ∧ F.IsQuasiIso ∧
        (∀ z, F.toAlgHom (D.l.toAlgHom z) = (pull P p).toAlgHom z) ∧
        Truncated (Alg P (hofib k.map N.point)) n ((pull P p).onCohomology
          (Ideal.Quotient.mk (Alg P B).boundaries ⟨(a ()).val,(ha ()).1⟩)) ∧
        ∃ (x : C1_1.Spec.Sphere n) (g : C(C1_1.Spec.Sphere n,B))
          (f : C(C1_1.Spec.Sphere n,hofib k.map N.point)),
          g x = M.point ∧ p.comp f = g ∧ Fundamental P J x (res P g n (a ())) ∧
          Groups n (f x) ∧ (pull P f).IsQuasiIso

end JointTopology.Homotopy.HEvenSphere.Spec
