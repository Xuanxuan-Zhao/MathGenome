import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.Reorder.Sort
open HandleData Set Filter Topology SmoothManifolds
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d}
namespace Patchwork
variable {W X Y Z : Body.{u} (d+1)} {K H : Set X.X} {i : X.X → Y.X} {j : X.X → W.X}

/-- A map which is an open smooth identification off a specified compact set. -/
structure Clean (X Y : Body.{u} (d+1)) (i : X.X → Y.X) (K : Set X.X) : Prop where
  emb : IsEmbedding i
  cp : IsCompact K
  op : IsOpen (i '' Kᶜ)
  sm : ∀ x ∉ K, matchesAt (charts X.smooth) (charts Y.smooth) i x
  bd : ∀ x ∉ K, i x ∈ boundary Y.smooth ↔ x ∈ boundary X.smooth

variable {T : Type u} [TopologicalSpace T] {f : Y.X → T} {g : W.X → T}

structure UnionSquare {B U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    (i : B → U) (j : B → V) (f : U → T) (g : V → T) : Prop where
  left : IsEmbedding f
  right : IsEmbedding g
  cover : ∀ z, z ∈ range f ∨ z ∈ range g
  eq : ∀ x, f (i x) = g (j x)
  meet : ∀ y w, f y = g w → ∃ x, i x = y ∧ j x = w

def Edge (Y : Body.{u} (d+1)) (f : Y.X → T) (V : Set Y.X) : Set T :=
  f '' (boundary Y.smooth \ V)

variable {a : Wall k q → X.X}

def BandAt (s : Pushout X Y a) (K : Set X.X) (z : Wall k q) : Prop :=
  ∃ (U : Set (Wall k q)) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
    U ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (b : Band U r → Y.X)
      (l : U × Ico (0 : ℝ) r → X.X) (h : U × Ico (0 : ℝ) r → Handle k q),
      (∀ p, l p ∈ K) ∧
      openProduct (bandPlots U r) (charts Y.smooth) b ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (charts X.smooth) l ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (handlePlots k q) h ∧
      (∀ p, p.2.val = 0 → l p = a p.1.val ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → b (p.1,t) = s.old (l p) ∧
        ∀ v, v.val = -t.val → b (p.1,v) = s.block (h p)

structure Local (s : Attachment X Y a) (K : Set X.X) : Prop where
  ext : Clean X Y s.old K
  sub : range a ⊆ K
  left : range s.rounding.left ⊆ K
  band : ∀ z, s.old (a z) ∉ s.rounding.zone → BandAt s.toPushout K z


def fixedType : Prop :=
  ∀ {d k q : ℕ} {X Y : Body.{u} (d+1)} {K : Set X.X} {a : Wall k q → X.X}
    {s : Attachment X Y a}, Local s K → ∀ {x : X.X}, x ∉ K → s.old x ∉ s.rounding.zone

def transportType : Prop :=
  ∀ {d k q : ℕ} {W X Y Z : Body.{u} (d+1)} {K H : Set X.X} {j : X.X → W.X}
    {a : Wall k q → X.X} {s : Attachment X Y a} (_ : Local s K)
    (_ : Clean X W j H) (_ : Disjoint K H) {f : Y.X → Z.X} {g : W.X → Z.X}
    (_ : UnionSquare s.old j f g) (_ : Clean Y Z f (s.old '' H)) (_ : Clean W Z g (j '' K))
    [CompactSpace Y.X] [CompactSpace W.X],
    ∃ t : Attachment W Z (j ∘ a), Local t (j '' K) ∧ t.old = g ∧ t.block = f ∘ s.block

def buildType : Prop :=
  ∀ {d k q : ℕ} {W X Y : Body.{u} (d+1)} {K H : Set X.X} {j : X.X → W.X}
    {a : Wall k q → X.X} {s : Attachment X Y a}
    [CompactSpace X.X] [CompactSpace Y.X] [CompactSpace W.X],
    Local s K → Clean X W j H → Disjoint K H →
    ∃ (Z : Body.{u} (d+1)) (f : Y.X → Z.X) (g : W.X → Z.X),
      CompactSpace Z.X ∧ UnionSquare s.old j f g ∧ Clean Y Z f (s.old '' H) ∧
      Clean W Z g (j '' K) ∧
      boundary Z.smooth = Edge Y f (s.old '' H) ∪ Edge W g (j '' K)

end Patchwork
end JointTopology.Reorder.Sort
