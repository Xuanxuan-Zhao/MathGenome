import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal

noncomputable section
namespace IndexGeometry.TOP08.MonoDisk
open JointTopology.Homotopy JointTopology.Bundles HObCo.Spec P202.Cellular P202Specs.Topology
open HCG

abbrev Punct (m : ℕ) := {x : ↥(Disk m) // x ≠ center m}

def outer {m : ℕ} (z : ↥(Sphere m)) : Punct m :=
  ⟨boundaryInclusion m z, by
    intro h
    have h0 : z.val = 0 := congrArg Subtype.val h
    have h1 := mem_sphere_zero_iff_norm.mp z.property
    simp [h0] at h1⟩

/-- The coordinate model Z may be Y itself for generated spaces, or K Y
for arbitrary spaces. The chart is only used near the centre. -/
def LinkStatement (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] (j : Y ≃ Z) : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (m : ℕ) (p : C(E,B)) (a : C(Disk m,B)) (s : C(↥(Sphere m),E))
    (u : C(Punct m,E)), (∀ x, p (u x) = a x.val) → (∀ z, u (outer z) = s z) →
    ∀ (c : LocalChart p Y) (hc : a (center m) ∈ c.baseSet),
    ∃ e : Z ≃ₜ HTransport.Spec.Fiber p (a (center m)),
      (∀ y, HTransport.Spec.val (e (j y)) =
        (c.trivialization.symm (⟨a (center m),hc⟩,y)).val) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        ∃ (l : C(↥(Sphere m),Punct m)) (b : C(↥(Sphere m),Y))
          (k : C(↥(Sphere m),HTransport.Spec.Fiber p (a (center m)))),
          (∀ z, (l z).val.val = ρ • z.val) ∧
          (∀ z, ∃ h : p (u (l z)) ∈ c.baseSet,
            b z = (c.trivialization (⟨u (l z),h⟩)).2) ∧
          (∀ z, k z = e (j (b z))) ∧ Transported a s k

def link : Prop := ∀ (Y : Type) [TopologicalSpace Y] [HCG.Spec.Generated Y],
  LinkStatement Y Y (Equiv.refl Y)

def linkK : Prop := ∀ (Y : Type) [TopologicalSpace Y],
  LinkStatement Y (K Y) forgetK.symm

def filled : Prop :=
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (m : ℕ) (p : C(E,B)) (a : C(Disk m,B)) (s : C(↥(Sphere m),E))
    (u : C(Disk m,E)), (∀ x, p (u x) = a x) → (∀ z, u (boundaryInclusion m z) = s z) →
    ∃ y : HTransport.Spec.Fiber p (a (center m)),
      HTransport.Spec.val y = u (center m) ∧ Transported a s (ContinuousMap.const _ y)

def restrictCells : Prop :=
  ∀ {X E B : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace E]
    [TopologicalSpace B] (f : C(X,B)) (p : C(E,B)) (A : Subcomplex X) (m : ℕ)
    (P : Set X) (u : LiftOn f p Pᶜ), stage A m ⊆ Pᶜ →
    ∃ s : LiftOn f p (stage A m), Extends s u ∧
      ∀ c : Cell X m, let d := characteristic X m c
        ((∀ x : Punct m, d x.val ∉ P) →
          ∃ v : C(Punct m,E), (∀ x, ∃ h, v x = u.map ⟨d x.val,h⟩) ∧
            (∀ x, p (v x) = f (d x.val)) ∧ ∀ z, v (outer z) = attaching s c z) ∧
        ((∀ x, d x ∉ P) →
          ∃ v : C(Disk m,E), (∀ x, ∃ h, v x = u.map ⟨d x,h⟩) ∧
            (∀ x, p (v x) = f (d x)) ∧ ∀ z, v (boundaryInclusion m z) = attaching s c z)

end IndexGeometry.TOP08.MonoDisk
