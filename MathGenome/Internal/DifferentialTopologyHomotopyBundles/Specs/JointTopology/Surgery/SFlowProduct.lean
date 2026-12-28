import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SProduct

namespace JointTopology.Whitney.BoxFlow
open SmoothManifolds SmoothManifolds.ModelData
noncomputable section
universe u v w r s
variable {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P]
  {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N]
  {R : Manifold m l N} {Y : Set N} {κ : Type s}
  {T : Manifold q b P} {p : P} {U : Set P}

structure Box (T : Manifold q b P) (p : P) (U : Set P) where
  closedBoundary : IsBoundaryless T
  center : p ∈ U
  opened : IsOpen U
  c : ModelChart q b P
  chart : c ∈ T.smoothStructure.val
  sub : U ⊆ c.source
  I : Fin q → Set ℝ
  intervals : ∀ j, IsOpen (I j) ∧ Set.OrdConnected (I j)
  rect : (fun x => (c x).val) '' U = {z : Euclidean q | ∀ j, z j ∈ I j}

abbrev base {f : X → P} (x : OverSet f U) : U := ⟨f x.val,x.property⟩
abbrev coord (B : Box T p U) (a : U) (j : Fin q) := (B.c a.val).val j

/-- Only the moving coordinate needs testing in a rectangular chart. -/
abbrev Times (B : Box T p U) (f : X → P) (j : Fin q) :=
  {z : OverSet f U × ℝ // coord B (base z.1) j + z.2 ∈ B.I j}

structure Flows (B : Box T p U) (D : Stratification S X ι) (f : X → P) where
  family : SubmersiveFamily D T f
  act : ∀ j, Times B f j → OverSet f U
  cont : ∀ j, Continuous (act j)
  translate : ∀ j z i, coord B (base (act j z)) i =
    if i = j then coord B (base z.val.1) j + z.val.2 else coord B (base z.val.1) i
  undo : ∀ j (z w : Times B f j), w.val.1 = act j z → w.val.2 = -z.val.2 → act j w = z.val.1
  stays : ∀ j (z : Times B f j) i, z.val.1.val.val ∈ (D.piece i).carrier →
    (act j z).val.val ∈ (D.piece i).carrier
  smooth : ∀ j i, ∀ z : {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier},
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
    z.val.val.1.val.val ∈ c.source → (act j z.val).val.val ∈ d.source →
    JointExtension (fun a : {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier} =>
      ((c a.val.val.1.val.val).val, a.val.val.2))
      (fun a => (d (act j a.val).val.val).val) z

variable {B : Box T p U} {D : Stratification S X ι} {f : X → P}

def Intertwines (F : Flows B D f) {E : Stratification R Y κ} (g : Y → X)
    (G : Flows B E (f ∘ g)) : Prop :=
  ∀ j z, g (G.act j z).val =
    (F.act j ⟨(⟨g z.val.1.val,z.val.1.property⟩,z.val.2),z.property⟩).val

def productType : Prop :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P]
    {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    {T : Manifold q b P} {p : P} {U : Set P} {B : Box T p U}
    {D : Stratification S X ι} {f : X → P} (F : Flows B D f),
    ∃ e, IsStratifiedProduct D T f p U e ∧
      (IsEmpty (FiberAt f p) → IsEmpty (OverSet f U)) ∧
      ∀ {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N]
        {R : Manifold m l N} {Y : Set N} {κ : Type s} {E : Stratification R Y κ}
        (g : Y → X) (G : Flows B E (f ∘ g)), Intertwines F g G →
        ∃ a, ProductSquare E D T f g p U a e
end
end JointTopology.Whitney.BoxFlow
