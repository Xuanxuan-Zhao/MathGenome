import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

namespace JointTopology.Whitney
open SmoothManifolds SmoothManifolds.ModelData
noncomputable section
universe u v w r s

variable {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P]
  {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N]
  {R : Manifold m l N} {Y : Set N} {κ : Type s}

/-- Open rectangular chart image, allowing unbounded intervals and q = 0. -/
def CoordinateBox (T : Manifold q b P) (p : P) (U : Set P) : Prop :=
  IsBoundaryless T ∧ p ∈ U ∧ IsOpen U ∧
  ∃ c ∈ T.smoothStructure.val, U ⊆ c.source ∧
    ∃ I : Fin q → Set ℝ, (∀ j, IsOpen (I j) ∧ Set.OrdConnected (I j)) ∧
      (fun x => (c x).val) '' U = {z : Euclidean q | ∀ j, z j ∈ I j}

def pieceIncl (D : Stratification S X ι) (i : ι) (x : (D.piece i).carrier) : X :=
  ⟨x.val, (D.cover.subset (Set.mem_iUnion.mpr ⟨i, x.property⟩))⟩

def SubmersiveFamily (D : Stratification S X ι) (T : Manifold q b P) (f : X → P) : Prop :=
  IsBoundaryless T ∧ Continuous f ∧ ∀ i,
    IsSmooth (D.piece i).smooth T (f ∘ pieceIncl D i) ∧
    MapClassData.IsSubmersion (D.piece i).smooth T (f ∘ pieceIncl D i)

abbrev FiberAt (f : X → P) (p : P) := {x : X // f x = p}
abbrev OverSet (f : X → P) (U : Set P) := {x : X // f x ∈ U}
abbrev ProductHomeo (f : X → P) (p : P) (U : Set P) :=
  (FiberAt f p × U) ≃ₜ OverSet f U

/-- The two domains of the restricted homeomorphism. -/
abbrev SliceDomain (f : X → P) (p : P) (U : Set P) (A : Set M) :=
  {z : FiberAt f p × U // z.1.val.val ∈ A}
abbrev PieceDomain (f : X → P) (U : Set P) (A : Set M) :=
  {y : OverSet f U // y.val.val ∈ A}

/-- Use the induced smooth structures via local smooth extension in ambient
charts. The slice is an embedded regular level in the embedded stratum.
The inverse has two coordinate blocks, tested separately. -/
def SmoothOnPiece (S : Manifold n k M) (T : Manifold q b P)
    {f : X → P} {p : P} {U : Set P} (e : ProductHomeo f p U) (A : Set M) : Prop :=
  (∀ z : FiberAt f p × U, z.1.val.val ∈ A ↔ (e z).val.val ∈ A) ∧
  (∀ z : SliceDomain f p U A, ∀ c ∈ S.smoothStructure.val,
    ∀ t ∈ T.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
    z.val.1.val.val ∈ c.source → z.val.2.val ∈ t.source → (e z.val).val.val ∈ d.source →
    JointExtension (fun a : SliceDomain f p U A =>
      ((c a.val.1.val.val).val, (t a.val.2.val).val))
      (fun a => (d (e a.val).val.val).val) z) ∧
  ∀ y : PieceDomain f U A, ∀ d ∈ S.smoothStructure.val,
    y.val.val.val ∈ d.source →
    (∀ c ∈ S.smoothStructure.val, (e.symm y.val).1.val.val ∈ c.source →
      JointExtension (fun a : PieceDomain f U A => (d a.val.val.val).val)
        (fun a => (c (e.symm a.val).1.val.val).val) y) ∧
    ∀ t ∈ T.smoothStructure.val, (e.symm y.val).2.val ∈ t.source →
      JointExtension (fun a : PieceDomain f U A => (d a.val.val.val).val)
        (fun a => (t (e.symm a.val).2.val).val) y

def IsStratifiedProduct (D : Stratification S X ι) (T : Manifold q b P)
    (f : X → P) (p : P) (U : Set P) (e : ProductHomeo f p U) : Prop :=
  SubmersiveFamily D T f ∧ CoordinateBox T p U ∧
  (∀ z, f (e z).val = z.2.val) ∧ ∀ i, SmoothOnPiece S T e (D.piece i).carrier

def LocallyProduct (D : Stratification S X ι) (T : Manifold q b P) (f : X → P) : Prop :=
  SubmersiveFamily D T f ∧ ∀ p, ∃ U e, IsStratifiedProduct D T f p U e

/-- Equality in X compares the underlying points of the two routes through
the square. The second input on the right is exactly the original parameter. -/
def ProductSquare (E : Stratification R Y κ) (D : Stratification S X ι)
    (T : Manifold q b P) (f : X → P) (g : Y → X) (p : P) (U : Set P)
    (a : ProductHomeo (f ∘ g) p U) (e : ProductHomeo f p U) : Prop :=
  IsStratifiedProduct E T (f ∘ g) p U a ∧ IsStratifiedProduct D T f p U e ∧
  ∀ x : FiberAt (f ∘ g) p, ∀ t : U,
    g (a (x,t)).val = (e (⟨g x.val, x.property⟩,t)).val

def LocallyProductMap (E : Stratification R Y κ) (D : Stratification S X ι)
    (T : Manifold q b P) (f : X → P) (g : Y → X) : Prop :=
  SubmersiveFamily E T (f ∘ g) ∧ SubmersiveFamily D T f ∧
  ∀ p, ∃ U a e, ProductSquare E D T f g p U a e

namespace Contracts

def CoordinateBoxType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P], Manifold q b P → P → Set P → Prop
def CoordinateBoxValue : CoordinateBoxType := @JointTopology.Whitney.CoordinateBox

def SubmersiveFamilyType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P],
    ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v},
    Stratification S X ι → Manifold q b P → (X → P) → Prop
def SubmersiveFamilyValue : SubmersiveFamilyType := @JointTopology.Whitney.SubmersiveFamily

def IsStratifiedProductType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P],
    ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v},
    Stratification S X ι → Manifold q b P → ∀ (f : X → P) (p : P) (U : Set P), ProductHomeo f p U → Prop
def IsStratifiedProductValue : IsStratifiedProductType := @JointTopology.Whitney.IsStratifiedProduct

def LocallyProductType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P],
    ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v},
    Stratification S X ι → Manifold q b P → (X → P) → Prop
def LocallyProductValue : LocallyProductType := @JointTopology.Whitney.LocallyProduct

def ProductSquareType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P],
    ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v},
    ∀ {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N] {R : Manifold m l N} {Y : Set N} {κ : Type s},
    Stratification R Y κ →
    Stratification S X ι → Manifold q b P → ∀ (f : X → P) (g : Y → X) (p : P) (U : Set P),
    ProductHomeo (f ∘ g) p U → ProductHomeo f p U → Prop
def ProductSquareValue : ProductSquareType := @JointTopology.Whitney.ProductSquare

def LocallyProductMapType :=
  ∀ {q : ℕ} {b : ModelKind} {P : Type w} [TopologicalSpace P],
    ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v},
    ∀ {m : ℕ} {l : ModelKind} {N : Type r} [TopologicalSpace N] {R : Manifold m l N} {Y : Set N} {κ : Type s},
    Stratification R Y κ →
    Stratification S X ι → Manifold q b P → (X → P) → (Y → X) → Prop
def LocallyProductMapValue : LocallyProductMapType := @JointTopology.Whitney.LocallyProductMap

end Contracts
end
end JointTopology.Whitney
