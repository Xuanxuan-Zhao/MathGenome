import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFlowProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5

namespace JointTopology.CompatibleFlows
open SmoothManifolds ModelData Whitney BoxFlow Control TargetFlow
noncomputable section
universe u v w r s a b c d
variable {q : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
  {T : Manifold q k P} {p : P} {U : Set P}
  {n : ℕ} {l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n l M} {X : Set M} {ι : Type v}

def rectangle (B : Box T p U) : Set (Euclidean q) := {z | ∀ i, z i ∈ B.I i}

def axis (j : Fin q) : Euclidean q := fun i => if i = j then 1 else 0

def inChart (B : Box T p U) (f : X → P) (h : ∀ x, f x ∈ U) (x : X) : rectangle B :=
  ⟨(B.c (f x)).val, by
    change (B.c (f x)).val ∈ {z : Euclidean q | ∀ i, z i ∈ B.I i}
    rw [← B.rect]
    exact ⟨_,h x,rfl⟩⟩

/-- Data on the restricted space over the box. Properness, tube equalities
and the lifts use the chart identification of the box with its image. -/
structure Family (B : Box T p U) (D : Stratification S X ι) (f : X → P) where
  closed : IsClosed X
  finite : Finite ι
  subm : SubmersiveFamily D T f
  inside : ∀ x, f x ∈ U
  proper : ∀ K : Set (rectangle B), IsCompact K → IsCompact (inChart B f inside ⁻¹' K)
  tubes : System.{u,v,a,b} D
  compat : Compatible D tubes (inChart B f inside)
  pres : ∀ i, Presentation (D.piece i)
  field : ∀ (_ : Fin q) i, VectorFieldData.SmoothField (pres i).bundle
  lifts : ∀ j, Lift D tubes pres (field j) (rectangle B) (inChart B f inside) (axis j)

/-- TOP02-8.16. Test dg on smooth curve germs at a single time.
Only the piece restrictions of the stratified map are needed. -/
def compatibleType : Prop :=
  ∀ {q : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
    {T : Manifold q k P} {p : P} {U : Set P}
    {n : ℕ} {l : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n l M} {X : Set M} {ι : Type v}
    {m : ℕ} {o : ModelKind} {N : Type r} [TopologicalSpace N]
    {R : Manifold m o N} {Y : Set N} {κ : Type s}
    {B : Box T p U} {D : Stratification S X ι} {E : Stratification R Y κ}
    {f : X → P} (g : Y → X)
    (A : Family.{u,v,w,a,b} B D f) (C : Family.{r,s,w,c,d} B E (f ∘ g)),
    (∀ i, ∃ h, ∃ r : (E.piece i).carrier → (D.piece h).carrier,
      (∀ x, g (inclusion E i x) = inclusion D h (r x)) ∧
      ∀ j γ t, Velocity (C.pres i) (C.field j i) γ t →
        Velocity (A.pres h) (A.field j h) (r ∘ γ) t) →
    ∃ e a, ProductSquare E D T f g p U a e
end
end JointTopology.CompatibleFlows
