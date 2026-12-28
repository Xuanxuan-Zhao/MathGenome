import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism
import Mathlib.Topology.Homotopy.Path

noncomputable section
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HTransport.Spec
open HCG HCG.Spec HPrism.Spec C1_5.Spec

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
abbrev Fiber (p : C(E,B)) (x : B) := K {e : E // p e = x}
def val {p : C(E,B)} {x : B} (a : Fiber p x) : E := (forgetK a).val

def Along (p : C(E,B)) {x y : B} (γ : Path x y) (f : C(Fiber p x,Fiber p y)) : Prop :=
  ∃ L : C(Fiber p x × I,E), (∀ a, L (a,0) = val a) ∧
    (∀ a t, p (L (a,t)) = γ t) ∧ ∀ a, L (a,1) = val (f a)

def transportType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    (∀ {x y : B} (γ : Path x y), ∃ f, Along p γ f) ∧
    (∀ {x y : B} {γ δ : Path x y} {f g}, Along p γ f → Along p δ g →
      γ.Homotopic δ → ContinuousMap.Homotopic f g) ∧
    (∀ x, Along p (Path.refl x) (ContinuousMap.id _)) ∧
    (∀ {x y z : B} {γ : Path x y} {δ : Path y z} {f g}, Along p γ f → Along p δ g →
      Along p (γ.trans δ) (g.comp f)) ∧
    (∀ {x y : B} {γ : Path x y} {f g}, Along p γ f → Along p γ.symm g →
      ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id _) ∧
      ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id _))

def bd (m : ℕ) := {x : Cube m | ∃ i, x i = 0 ∨ x i = 1}
variable {m : ℕ}
abbrev Total (p : C(E,B)) (a : C(Cube m,B)) :=
  K {z : E × Cube m // p z.1 = a z.2}
def point {p : C(E,B)} {a : C(Cube m,B)} (z : Total p a) := (forgetK z).val.2
def entry {p : C(E,B)} {a : C(Cube m,B)} (z : Total p a) := (forgetK z).val.1
def pair {p : C(E,B)} {a : C(Cube m,B)} (e : E) (x : Cube m) (h : p e = a x) :
    Total p a := forgetK.symm ⟨(e,x),h⟩

/-- Maps over the disk are displayed by their non-base coordinates.
The homotopies keep the disk coordinate fixed, hence restrict to the boundary. -/
def Trivializes (p : C(E,B)) (a : C(Cube m,B)) (c : Cube m)
    (f : C(Total p a,Fiber p (a c))) : Prop :=
  ∃ g : C(Fiber p (a c) × Cube m,E), ∃ hg : ∀ y x, p (g (y,x)) = a x,
    (∃ H : C(Total p a × I,E), (∀ z, H (z,0) = g (f z,point z)) ∧
      (∀ z, H (z,1) = entry z) ∧ ∀ z t, p (H (z,t)) = a (point z)) ∧
    (∃ J : C((Fiber p (a c) × Cube m) × I,Fiber p (a c)),
      (∀ y x, J ((y,x),0) = f (pair (g (y,x)) x (hg y x))) ∧
      ∀ y x, J ((y,x),1) = y)

def diskType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ {m : ℕ} (a : C(Cube m,B)) (c : Cube m), ∃ f, Trivializes p a c f

def extensionType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ {m : ℕ} (a : C(Cube m,B)) (c : Cube m) (f), Trivializes p a c f →
    ∀ (s : C(↥(bd m),E)) (hs : ∀ x, p (s x) = a x.val),
      (∃ l : C(Cube m,E), (∀ x, p (l x) = a x) ∧ ∀ x : bd m, l x.val = s x) ↔
      ∃ k : C(Cube m,Fiber p (a c)), ∀ x : bd m, k x.val = f (pair (s x) x.val (hs x))

end JointTopology.Homotopy.HTransport.Spec
