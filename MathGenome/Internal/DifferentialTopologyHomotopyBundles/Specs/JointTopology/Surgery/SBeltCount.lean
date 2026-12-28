import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCocoreReadout
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_1

noncomputable section
namespace JointTopology.BeltCount
open CategoryTheory Topology Set HandleData SurgeryData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open LocalDegree ChartSignSpec

def faceType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} {f ms}, Batch F k q G f ms →
    ∀ m ∈ ms, ∀ z ∈ cocore k q, m.2 z ∈ range G.map → z ∈ belt k q

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- Transversality in the product coordinates of the free face. Only the
normal component of the differential has to be onto. -/
def transverse {x : X} (a : Chart k x) (f : X → E k) : Prop :=
  ContDiffAt ℝ 1 (f ∘ a.e) 0 ∧ Function.Surjective (fderiv ℝ (f ∘ a.e) 0)

def regularType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ}
    (P : Set X), IsClosed P → ∀ (f : X → E k) (a : ∀ x : P, Chart k x.val),
    (∀ x : P, f x.val = 0 ∧ transverse (a x) f) →
    P.Finite ∧ ∀ x : P, ∃ A : E k ≃L[ℝ] E k, Germ (f ∘ (a x).e) A ∧
      ∃ e : OpenPartialHomeomorph (E k) (E k), 0 ∈ e.source ∧ ⇑e = f ∘ (a x).e

def sheetsType : Prop :=
  ∀ {B D X : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace D]
    [ConnectedSpace D] [TopologicalSpace X] [CompactSpace X] {p : D → B}, regularCover p →
    ∀ {k q : ℕ} {b : Handle k q → B}, IsEmbedding b →
    ∀ (l : Handle k q → D), Continuous l → p ∘ l = b →
    ∀ (c : X → D), Continuous c →
    let P := (p ∘ c) ⁻¹' (b '' belt k q)
    ∀ (f : X → E k), (∀ x z, p (c x) = b z → f x = z.1.val) →
    ∀ a : ∀ x : P, Chart k x.val, (∀ x : P, transverse (a x) f) →
    P.Finite ∧ (∀ x : P, ∃! g : deckGroup p, c x.val ∈ (g.val ∘ l) '' belt k q) ∧
    Set.Finite {w : X × deckGroup p | c w.1 ∈ (w.2.val ∘ l) '' belt k q}

def standard (k : ℕ) : Chart k (0 : E k) :=
  ⟨OpenPartialHomeomorph.refl _,mem_univ _,rfl⟩

/-- Apply to the cut after the collar retraction. X can be any compact
parameter manifold, z its oriented class (for a core use its boundary).
f is any total extension of the disk projection along c on this block.
The face condition follows from faceType for attaching spheres. -/
def countType : Prop :=
  ∀ {B D X : Type} [TopologicalSpace D] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {p : D → B} {V A : Set B} {k q : ℕ},
    let Q := liftedPair p V A
    ∀ b : Handle k q → D, IsClosedEmbedding b →
    let Z := b '' cocore k q
    let T : Pair := ⟨Q.space, {y | y.val ∉ Z}⟩
    IsOpen {y : Q.space | y.val ∈ b '' {w : Handle k q | ‖w.1.val‖ < 1}} →
    ∀ (r : Q ⟶ T) (u : Cocore.product k q ⟶ T),
    r.map = 𝟙 _ → (∀ w, (u.map w).val = b w) →
    ∀ e : IsIso (pushH k u),
    letI := e
    let read := pushH k r ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)
    ∀ (c : supportedPair X univ ⟶ Q),
    (∀ x w, w ∈ cocore k q → (c.map x).val = b w → w ∈ belt k q) →
    let P := {x : X | (c.map x).val ∈ b '' belt k q}
    ∀ (f : X → E k), (∀ x w, (c.map x).val = b w → f x = w.1.val) →
    ∀ a : ∀ x : P, Chart k x.val, (∀ x : P, transverse (a x) f) →
    ∀ (z : SupportedGroup ℤ X univ k) (o : H (punctured k) k)
      (s : P → ℤˣ) (t : ℤˣ),
    (∀ x : P, Signed ℤ (a x) (s x) (restrictPoint ℤ (mem_univ x.val) k z)) →
    Signed ℤ (standard k) t o →
    ∃ (h : P.Finite) (L : P → E k ≃L[ℝ] E k),
      (∀ x, Germ (f ∘ (a x).e) (L x)) ∧
      letI := h.fintype
      read (pushH k c z) =
        (∑ x : P, (s x).val * t.val * LinearSignSpec.sign (L x)) • o

/-- The lower belt on the marked intermediate level. The same parametrizing
level is used after the optional collar. -/
def levelBelt {d k q : ℕ} {M : Closed.{0} d} {Y : Body (d+1)}
    (G : Face Y M) (b : Handle k q → Y.X) : Set M.X :=
  G.map ⁻¹' (b '' belt k q)

/-- Supply the coordinate inputs to regular, sheets and count from ordinary
manifold transversality. This applies to the higher attaching map on the
boundary of its core, and more generally to any smooth k-dimensional source.
The same f works on every lift since its defining equality is downstairs. -/
def geometricType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} {j ms}, Batch F k q G j ms →
    ∀ m ∈ ms, let S := levelBelt G m.2
    ∀ {X : Type} [TopologicalSpace X] {a r}
      (A : Manifold k a X) (R : Manifold (q-1) r S) (c : X → M.X),
      IsBoundaryless A → IsBoundaryless R → IsSmoothEmbedding R M.smooth Subtype.val →
      IsSmooth A M.smooth c → IsTransverse A M.smooth R c →
      ∃ f : X → E k, (∀ x w, G.map (c x) = m.2 w → f x = w.1.val) ∧
        ∀ x, c x ∈ S → ∃ e : Chart k x, transverse e f

end JointTopology.BeltCount
