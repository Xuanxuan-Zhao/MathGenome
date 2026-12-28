import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace JointTopology.Bundles.Grass
open Frames
variable {𝕜 : Type} [RCLike 𝕜] {r n : ℕ} {s t : WithTop ℕ}

/-- Stage N uses sequences zero from N onwards. Stage ⊤ allows any
finite bound, common to all columns. -/
structure Stiefel (𝕜 : Type) [RCLike 𝕜] (r : ℕ) (s : WithTop ℕ) where
  eval : Std 𝕜 r →ₗ[𝕜] (ℕ → 𝕜)
  inj : Function.Injective eval
  orth : ∃ N : ℕ, ↑N ≤ s ∧ (∀ x i, N ≤ i → eval x i = 0) ∧
    ∀ x y, pairing (n := N) (fun i => eval x i.val) (fun i => eval y i.val) = pairing x y

def columns (a : Stiefel 𝕜 r s) (j : Fin r) : ℕ → 𝕜 := a.eval (Pi.single j 1)

def extend (h : s ≤ t) (a : Stiefel 𝕜 r s) : Stiefel 𝕜 r t :=
  ⟨a.eval, a.inj, by
    obtain ⟨N, hN, hz, hp⟩ := a.orth
    exact ⟨N, hN.trans h, hz, hp⟩⟩

def right (a : Stiefel 𝕜 r s) (g : isometryGroup 𝕜 r) : Stiefel 𝕜 r s :=
  ⟨a.eval.comp g.val.toLinearMap, a.inj.comp g.val.injective, by
    obtain ⟨N, hN, hz, hp⟩ := a.orth
    exact ⟨N, hN, fun x => hz (g.val x),
      fun x y => (hp (g.val x) (g.val y)).trans (g.property x y)⟩⟩

structure Plane (𝕜 : Type) [RCLike 𝕜] (r : ℕ) (s : WithTop ℕ) where
  space : Submodule 𝕜 (ℕ → 𝕜)
  represented : ∃ a : Stiefel 𝕜 r s, LinearMap.range a.eval = space

def spanMap (a : Stiefel 𝕜 r s) : Plane 𝕜 r s := ⟨_, a, rfl⟩

def extendPlane (h : s ≤ t) (w : Plane 𝕜 r s) : Plane 𝕜 r t :=
  ⟨w.space, by
    obtain ⟨a, ha⟩ := w.represented
    exact ⟨extend h a, ha⟩⟩

def rotationGroup (r : ℕ) : Subgroup (isometryGroup ℝ r) :=
  (LinearEquiv.det.comp (isometryGroup ℝ r).subtype).ker

def rotationRel (r : ℕ) (s : WithTop ℕ) : Setoid (Stiefel ℝ r s) where
  r a b := ∃ g : rotationGroup r, right a g.val = b
  iseqv := by
    constructor
    · intro a
      exact ⟨1, rfl⟩
    · rintro a _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      have mul (u v : rotationGroup r) : right (right a u.val) v.val =
          right a (u * v).val := rfl
      rw [mul, mul_inv_cancel]
      rfl
    · rintro a _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨g * k, rfl⟩

def Oriented (r : ℕ) (s : WithTop ℕ) := Quotient (rotationRel r s)

def orientedSpan (a : Stiefel ℝ r s) : Oriented r s := Quotient.mk (rotationRel r s) a

def extendOriented (h : s ≤ t) : Oriented r s → Oriented r t :=
  Quotient.map (extend h) (by
    rintro a _ ⟨g, rfl⟩
    exact ⟨g, rfl⟩)

def forget : Oriented r s → Plane ℝ r s :=
  Quotient.lift spanMap (by
    rintro a _ ⟨g, rfl⟩
    have e : LinearMap.range a.eval = LinearMap.range (right a g.val).eval := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨g.val.val.symm x, ?_⟩
        exact congrArg a.eval (g.val.val.apply_symm_apply x)
      · rintro ⟨x, rfl⟩
        exact ⟨g.val.val x, rfl⟩
    unfold spanMap
    simp only [Plane.mk.injEq]
    exact e)

instance finiteFrames : TopologicalSpace (Stiefel 𝕜 r ↑n) :=
  TopologicalSpace.induced columns inferInstance

instance finitePlanes : TopologicalSpace (Plane 𝕜 r ↑n) :=
  TopologicalSpace.coinduced spanMap inferInstance

instance finiteOriented : TopologicalSpace (Oriented r ↑n) :=
  TopologicalSpace.coinduced orientedSpan inferInstance

instance unionFrames : TopologicalSpace (Stiefel 𝕜 r ⊤) :=
  ⨆ N : ℕ, TopologicalSpace.coinduced (extend (s := ↑N) le_top) inferInstance

instance unionPlanes : TopologicalSpace (Plane 𝕜 r ⊤) :=
  ⨆ N : ℕ, TopologicalSpace.coinduced (extendPlane (s := ↑N) le_top) inferInstance

instance unionOriented : TopologicalSpace (Oriented r ⊤) :=
  ⨆ N : ℕ, TopologicalSpace.coinduced (extendOriented (s := ↑N) le_top) inferInstance

/-- A frame gives both evaluation and its inverse, the fiber coordinates. -/
def fiberEquiv (a : Stiefel 𝕜 r s) : Std 𝕜 r ≃ₗ[𝕜] (spanMap a).space :=
  LinearEquiv.ofInjective a.eval a.inj

structure Tautological (𝕜 : Type) [RCLike 𝕜] (r : ℕ) (s : WithTop ℕ) where
  base : Plane 𝕜 r s
  vector : base.space

structure OrientedTautological (r : ℕ) (s : WithTop ℕ) where
  base : Oriented r s
  vector : (forget base).space

def evaluate (p : Stiefel 𝕜 r s × Std 𝕜 r) : Tautological 𝕜 r s :=
  ⟨spanMap p.1, fiberEquiv p.1 p.2⟩

def evaluateOriented (p : Stiefel ℝ r s × Std ℝ r) : OrientedTautological r s :=
  ⟨orientedSpan p.1, fiberEquiv p.1 p.2⟩

instance tautTopology [TopologicalSpace (Stiefel 𝕜 r s)] :
    TopologicalSpace (Tautological 𝕜 r s) :=
  TopologicalSpace.coinduced evaluate inferInstance

instance orientedTautTopology [TopologicalSpace (Stiefel ℝ r s)] :
    TopologicalSpace (OrientedTautological r s) :=
  TopologicalSpace.coinduced evaluateOriented inferInstance
namespace Expected
abbrev StiefelType := type_of% @JointTopology.Bundles.Grass.Stiefel
abbrev StiefelValue : StiefelType := @JointTopology.Bundles.Grass.Stiefel
abbrev columnsType := type_of% @JointTopology.Bundles.Grass.columns
abbrev columnsValue : columnsType := @JointTopology.Bundles.Grass.columns
abbrev extendType := type_of% @JointTopology.Bundles.Grass.extend
abbrev extendValue : extendType := @JointTopology.Bundles.Grass.extend
abbrev rightType := type_of% @JointTopology.Bundles.Grass.right
abbrev rightValue : rightType := @JointTopology.Bundles.Grass.right
abbrev PlaneType := type_of% @JointTopology.Bundles.Grass.Plane
abbrev PlaneValue : PlaneType := @JointTopology.Bundles.Grass.Plane
abbrev spanMapType := type_of% @JointTopology.Bundles.Grass.spanMap
abbrev spanMapValue : spanMapType := @JointTopology.Bundles.Grass.spanMap
abbrev extendPlaneType := type_of% @JointTopology.Bundles.Grass.extendPlane
abbrev extendPlaneValue : extendPlaneType := @JointTopology.Bundles.Grass.extendPlane
abbrev rotationGroupType := type_of% @JointTopology.Bundles.Grass.rotationGroup
abbrev rotationGroupValue : rotationGroupType := @JointTopology.Bundles.Grass.rotationGroup
abbrev rotationRelType := type_of% @JointTopology.Bundles.Grass.rotationRel
abbrev rotationRelValue : rotationRelType := @JointTopology.Bundles.Grass.rotationRel
abbrev OrientedType := type_of% @JointTopology.Bundles.Grass.Oriented
abbrev OrientedValue : OrientedType := @JointTopology.Bundles.Grass.Oriented
abbrev orientedSpanType := type_of% @JointTopology.Bundles.Grass.orientedSpan
abbrev orientedSpanValue : orientedSpanType := @JointTopology.Bundles.Grass.orientedSpan
abbrev extendOrientedType := type_of% @JointTopology.Bundles.Grass.extendOriented
abbrev extendOrientedValue : extendOrientedType := @JointTopology.Bundles.Grass.extendOriented
abbrev forgetType := type_of% @JointTopology.Bundles.Grass.forget
abbrev forgetValue : forgetType := @JointTopology.Bundles.Grass.forget
abbrev finiteFramesType := type_of% @JointTopology.Bundles.Grass.finiteFrames
abbrev finiteFramesValue : finiteFramesType := @JointTopology.Bundles.Grass.finiteFrames
abbrev finitePlanesType := type_of% @JointTopology.Bundles.Grass.finitePlanes
abbrev finitePlanesValue : finitePlanesType := @JointTopology.Bundles.Grass.finitePlanes
abbrev finiteOrientedType := type_of% @JointTopology.Bundles.Grass.finiteOriented
abbrev finiteOrientedValue : finiteOrientedType := @JointTopology.Bundles.Grass.finiteOriented
abbrev unionFramesType := type_of% @JointTopology.Bundles.Grass.unionFrames
abbrev unionFramesValue : unionFramesType := @JointTopology.Bundles.Grass.unionFrames
abbrev unionPlanesType := type_of% @JointTopology.Bundles.Grass.unionPlanes
abbrev unionPlanesValue : unionPlanesType := @JointTopology.Bundles.Grass.unionPlanes
abbrev unionOrientedType := type_of% @JointTopology.Bundles.Grass.unionOriented
abbrev unionOrientedValue : unionOrientedType := @JointTopology.Bundles.Grass.unionOriented
abbrev fiberEquivType := type_of% @JointTopology.Bundles.Grass.fiberEquiv
abbrev fiberEquivValue : fiberEquivType := @JointTopology.Bundles.Grass.fiberEquiv
abbrev TautologicalType := type_of% @JointTopology.Bundles.Grass.Tautological
abbrev TautologicalValue : TautologicalType := @JointTopology.Bundles.Grass.Tautological
abbrev OrientedTautologicalType := type_of% @JointTopology.Bundles.Grass.OrientedTautological
abbrev OrientedTautologicalValue : OrientedTautologicalType := @JointTopology.Bundles.Grass.OrientedTautological
abbrev evaluateType := type_of% @JointTopology.Bundles.Grass.evaluate
abbrev evaluateValue : evaluateType := @JointTopology.Bundles.Grass.evaluate
abbrev evaluateOrientedType := type_of% @JointTopology.Bundles.Grass.evaluateOriented
abbrev evaluateOrientedValue : evaluateOrientedType := @JointTopology.Bundles.Grass.evaluateOriented
abbrev tautTopologyType := type_of% @JointTopology.Bundles.Grass.tautTopology
abbrev tautTopologyValue : tautTopologyType := @JointTopology.Bundles.Grass.tautTopology
abbrev orientedTautTopologyType := type_of% @JointTopology.Bundles.Grass.orientedTautTopology
abbrev orientedTautTopologyValue : orientedTautTopologyType := @JointTopology.Bundles.Grass.orientedTautTopology
def injectiveStiefelType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ},
  ∀ {s t : WithTop ℕ} (h : s ≤ t), Function.Injective (extend h : Stiefel 𝕜 r s → Stiefel 𝕜 r t)
def exhaustStiefelType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ},
  ∀ a : Stiefel 𝕜 r ⊤, ∃ (N : ℕ) (b : Stiefel 𝕜 r ↑N), extend le_top b = a
def injectivePlaneType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ},
  ∀ {s t : WithTop ℕ} (h : s ≤ t), Function.Injective (extendPlane h : Plane 𝕜 r s → Plane 𝕜 r t)
def exhaustPlaneType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ},
  ∀ a : Plane 𝕜 r ⊤, ∃ (N : ℕ) (b : Plane 𝕜 r ↑N), extendPlane le_top b = a
def injectiveOrientedType : Prop := ∀ {r : ℕ},
  ∀ {s t : WithTop ℕ} (h : s ≤ t), Function.Injective (extendOriented h : Oriented r s → Oriented r t)
def exhaustOrientedType : Prop := ∀ {r : ℕ},
  ∀ a : Oriented r ⊤, ∃ (N : ℕ) (b : Oriented r ↑N), extendOriented le_top b = a
end Expected
end JointTopology.Bundles.Grass
