import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClutch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere

noncomputable section
namespace JointTopology.Bundles.Clutch
open Specs.Geo0702.Core.Principal P202Specs.Topology Topology
attribute [local instance] JointTopology.Homotopy.HPi.Spec.componentGroup

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
abbrev Transition (b : Rim n) (G : Type) [Group G] [TopologicalSpace G] :=
  PointedMap (Rim n) G b 1

def framedType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (b : Rim n) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G],
    (∀ (E : Type) [TopologicalSpace E] (B : PrincipalBundle G (Sphere n) E),
      (∃ p, B.proj p = b.val) ∧ ∀ p, B.proj p = b.val →
        ∃ g : Transition b G, Presents B p g.map b) ∧
    (∀ g : Transition b G, ∃ P : PrincipalObject G (Sphere n), ∃ p : P.total,
      P.bundle.proj p = b.val ∧ Presents P.bundle p g.map b) ∧
    ∀ {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
      (B : PrincipalBundle G (Sphere n) E) (D : PrincipalBundle G (Sphere n) F)
      (p : E) (q : F) (g h : Transition b G), Presents B p g.map b → Presents D q h.map b →
      ((∃ e : PrincipalIso D B, e.toHomeomorph q = p) ↔ Nonempty (g.BasedHomotopy h))

variable [IsTopologicalGroup G]
def conjMap (a : G) : PointedMap G G 1 1 :=
  ⟨⟨fun x => a⁻¹ * x * a, by fun_prop⟩, by simp⟩

def Orbits {b : Rim n} {X : Type} (L : Transition b G → X)
    (A : X → PathComponents G → X) : Prop :=
  Function.Surjective L ∧
  (∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h)) ∧
  (∀ g a, L ((conjMap a).comp g) = A (L g) (ZerothHomotopy.mk a)) ∧
  (∀ x, A x 1 = x) ∧ (∀ x a c, A x (a*c) = A (A x a) c) ∧
  ∀ {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (B : PrincipalBundle G (Sphere n) E) (D : PrincipalBundle G (Sphere n) F)
    (p : E) (q : F) (g h : Transition b G), Presents B p g.map b → Presents D q h.map b →
    (Nonempty (PrincipalIso D B) ↔ ∃ a, L h = A (L g) a)

def higherType : Prop :=
  ∀ (r : ℕ) (b : Rim (r+2)) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    ∃ (q : C(UnitCube (r+1), Rim (r+2))) (F : Transition b G → CubeMap (r+1) (1 : G))
      (A : HigherPi (r+1) G 1 → PathComponents G → HigherPi (r+1) G 1),
      IsQuotientMap q ∧ (∀ t, q t = b ↔ t ∈ CubeBoundary (r+1)) ∧
      (∀ s t, q s = q t → s = t ∨ q s = b) ∧
      (∀ g, (F g).val = g.map.comp q) ∧
      (∀ x a, A x (ZerothHomotopy.mk a) = higherInduced r (conjMap a) x) ∧
      Orbits (fun g => cubeClass (F g)) A

def circleType : Prop :=
  ∀ (b : Rim 1) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    ∃ c : Rim 1, c ≠ b ∧ (∀ x, x = b ∨ x = c) ∧
      Orbits (fun g : Transition b G => ZerothHomotopy.mk (g.map c)) (fun x a => a⁻¹ * x * a)
end JointTopology.Bundles.Clutch
