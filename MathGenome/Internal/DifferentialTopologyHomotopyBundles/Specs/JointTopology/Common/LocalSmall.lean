import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SmallChainHomology

noncomputable section
open P202Specs.SingularChains (Simplex)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open Top03Specs.LocalSingular (realize)
open JointTopology.LocalSystems
namespace JointTopology.LocalSmall
universe u v w t
variable {R : Type u} [CommRing R] {ι : Type t}
  (P : Pair.{w}) (U : OpenCover P.space ι) (L : System.{u,v} R P.space)

def small {X : TopCat.{w}} (V : OpenCover X ι) {n : ℕ} (s : Simplex X n) : Prop :=
  ∃ i, ∀ x, realize s x ∈ V.sets i

def part (n : ℕ) : Submodule R (RelativeChain P L n) :=
  Submodule.span R {c | ∃ s : Simplex P.space n, small U s ∧
    ∃ a : Fiber L s, (supported P L n).mkQ (generator L s a) = c}

/-- Kernel of restriction. The quotient is the small relative cochain module,
since any assignment on small simplices vanishing in A extends by zero. -/
def nullPart (n : ℕ) : Submodule R (RelativeCochain P L n) where
  carrier := {b | ∀ s, small U s → b.val s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb s hs => by
    change _ + _ = (0 : Fiber L s)
    rw [ha s hs, hb s hs, add_zero]
  smul_mem' := fun r _ ha s hs => by
    change r • _ = (0 : Fiber L s)
    rw [ha s hs, smul_zero]

/-- Retraction written as an endomorphism with image in the subcomplex.
The homotopy is stationary on that subcomplex. -/
def chains : Prop :=
  (∀ n c, c ∈ part P U L (n+1) → relativeBoundary P L n c ∈ part P U L n) ∧
  ∃ (p : ∀ n, RelativeChain P L n →ₗ[R] RelativeChain P L n)
    (h : ∀ n, RelativeChain P L n →ₗ[R] RelativeChain P L (n+1)),
    (∀ n c, p n c ∈ part P U L n) ∧
    (∀ n c, c ∈ part P U L n → p n c = c ∧ h n c = 0) ∧
    (∀ n c, relativeBoundary P L n (p (n+1) c) = p n (relativeBoundary P L n c)) ∧
    (∀ c, c - p 0 c = relativeBoundary P L 0 (h 0 c)) ∧
    ∀ n c, c - p (n+1) c = relativeBoundary P L (n+1) (h (n+1) c) +
      h n (relativeBoundary P L n c)

/-- Extension after restriction. Killing the kernel makes p descend from
the quotient, and equality modulo the kernel gives a strict section. -/
def cochains : Prop :=
  (∀ n b, b ∈ nullPart P U L n → relativeCoboundary P L n b ∈ nullPart P U L (n+1)) ∧
  ∃ (p : ∀ n, RelativeCochain P L n →ₗ[R] RelativeCochain P L n)
    (h : ∀ n, RelativeCochain P L (n+1) →ₗ[R] RelativeCochain P L n),
    (∀ n b, b - p n b ∈ nullPart P U L n) ∧
    (∀ n b, h n b ∈ nullPart P U L n) ∧
    (∀ n b, b ∈ nullPart P U L n → p n b = 0) ∧
    (∀ n b, relativeCoboundary P L n (p n b) = p (n+1) (relativeCoboundary P L n b)) ∧
    (∀ b, b - p 0 b = h 0 (relativeCoboundary P L 0 b)) ∧
    ∀ n b, b - p (n+1) b = relativeCoboundary P L n (h n b) +
      h (n+1) (relativeCoboundary P L (n+1) b)

def comparisonType : Prop :=
  ∀ {R : Type u} [CommRing R] {ι : Type t} (P : Pair.{w}) (U : OpenCover P.space ι)
    (L : System.{u,v} R P.space), chains P U L ∧ cochains P U L
end JointTopology.LocalSmall
