import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMFinite

noncomputable section
universe u
namespace JointTopology.Homotopy.HMinimalStage.Spec
open P202.Cellular HTrunc.Spec HPi.Spec PL PL.Integration HUniversalPrimitive.Spec
open HReplacements.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Empty generators present the constant rational algebra. -/
def start : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X),
    Subsingleton (positivePi 0 X x) → ∀ T : Stage x 0 1,
    ∃ L : PL.Model.{u,u} (Alg P T.space), (∀ i, Subsingleton (L.minimal.V i)) ∧
      Function.Bijective (algebraMap ℚ L.source)

/-- The step applies to every presentation from 3.12, with W the group in
degree r+2. It only uses the finiteness assumption in this degree. -/
def step : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : HUniversal.Spec.Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ι : Type) [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
    (r : ℕ) (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (M : HUniversal.Spec.Model W (r+2) Y)
    (B E : Type u) [TopologicalSpace B] [CWStructure B] [PathConnectedSpace B]
    [TopologicalSpace E] [CWStructure E] (q : C(E,B)) (k : C(B,Y))
    (j : C(E,hofib k M.point)), weakEquivalence j →
    (∀ z, base k M.point (j z) = q z) →
    ∀ L : PL.Model.{u,u} (Alg P B), (∀ i, r+2 ≤ i → Subsingleton (L.minimal.V i)) →
    ∃ (_ : PathConnectedSpace Y) (α : ι → Form P Y (r+3))
      (ω : ι → ↥(L.source.grade (r+3))) (D : Extension L.source (r+2) ω)
      (N : PL.Minimal D.T) (F : CDGA.Hom D.T (Alg P E)),
      dual P J b h M α ∧ (∀ i, L.source.d (ω i).val = 0) ∧
      (∀ i, ∃ β : Form P B (r+2), L.map.toAlgHom (ω i).val =
        (pull P k).toAlgHom (α i).val + (Alg P B).d β.val) ∧
      (∃ e : ∀ i, (L.minimal.V i × V ι (r+2) i) ≃ₗ[ℚ] N.V i,
        ∀ i x y, N.e (generator N.V i (e i (x,y))) =
          D.l.toAlgHom (L.minimal.e (generator L.minimal.V i x)) +
          D.j (generator (V ι (r+2)) i y)) ∧
      (∀ i, r+2 < i → Subsingleton (N.V i)) ∧ F.IsQuasiIso ∧
      ∀ a, F.toAlgHom (D.l.toAlgHom a) = (pull P q).toAlgHom (L.map.toAlgHom a)

end JointTopology.Homotopy.HMinimalStage.Spec
