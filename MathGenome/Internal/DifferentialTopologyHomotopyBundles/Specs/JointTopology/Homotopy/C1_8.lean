import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPrism

noncomputable section
universe u v
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_8.Spec
open HRel.Spec C1_2.Spec C1_4.Spec HCG.Spec C1_5.Spec
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E,B)) (e : E)

-- The pair model uses the ordinary subtype. Its cubes, paths and homotopies
-- have compact Hausdorff domains, hence are unchanged by k-generation.
abbrev F : Set E := {z | p z = p e}
def pt : F p e := ⟨e,rfl⟩
def proj : PointedMap E B e (p e) := ⟨p,rfl⟩
abbrev Comparison := ∀ n : ℕ, relativePi n (F p e) (pt p e) ≃ HigherPi (n+1) B (p e)

def lifts (L : Comparison p e) : Prop :=
  ∀ n (a : CubeMap (n+1) (p e)), ∃ f : relativeCube n (F p e) (pt p e),
    (∀ z, p (f.val z) = a.val (snoc z)) ∧ (L n).symm (cubeClass a) = cls f

def delta (L : Comparison p e) (n : ℕ) := boundary n ∘ (L (n+1)).symm
def lastMap (L : Comparison p e) := endpoint ∘ (L 0).symm

def sequence : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    (p : C(E,B)), IsSerreFibration p → ∀ e : E, ∃ L : Comparison p e,
    lifts p e L ∧
    (∀ n (a : CubeMap (n+1) (p e)) (f : relativeCube n (F p e) (pt p e)),
      (∀ z, p (f.val z) = a.val (snoc z)) → L n (cls f) = cubeClass a) ∧
    (∀ n, L n (constantClass n _ _) = 1) ∧
    (∀ n (G : Group (relativePi (n+1) (F p e) (pt p e))), letI := G
      laws G → ∀ a b, L (n+1) (a*b) = L (n+1) a * L (n+1) b) ∧
    (∀ n a b, delta p e L n (a*b) = delta p e L n a * delta p e L n b) ∧
    (∀ n a, a ∈ Set.range (delta p e L n) ↔ higherInduced n (incl (pt p e)) a = 1) ∧
    (∀ n a, a ∈ Set.range (higherInduced n (incl (pt p e))) ↔
      higherInduced n (proj p e) a = 1) ∧
    (∀ n a, a ∈ Set.range (higherInduced (n+1) (proj p e)) ↔ delta p e L n a = 1) ∧
    (∀ a, a ∈ Set.range (higherInduced 0 (proj p e)) ↔
      lastMap p e L a = ZerothHomotopy.mk (pt p e)) ∧
    (∀ a, a ∈ Set.range (lastMap p e L) ↔
      componentMap (incl (pt p e)).map a = ZerothHomotopy.mk e) ∧
    ∀ a, a ∈ Set.range (componentMap (incl (pt p e)).map) ↔
      componentMap p a = ZerothHomotopy.mk (p e)

def natural : Prop :=
  ∀ {E B : Type u} {D C' : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace D] [TopologicalSpace C'] (p : C(E,B)) (q : C(D,C'))
    (e : E) (d : D) (L : Comparison p e) (M : Comparison q d),
    lifts p e L → lifts q d M → ∀ (k : PointedMap E D e d)
    (l : PointedMap B C' (p e) (q d)), (∀ z, q (k.map z) = l.map (p z)) →
    ∃ r : PointedMap (F p e) (F q d) (pt p e) (pt q d),
    (∀ a, (r.map a).val = k.map a) ∧
    (∀ n a, higherInduced n k (higherInduced n (incl (pt p e)) a) =
      higherInduced n (incl (pt q d)) (higherInduced n r a)) ∧
    (∀ a, componentMap k.map (componentMap (incl (pt p e)).map a) =
      componentMap (incl (pt q d)).map (componentMap r.map a)) ∧
    (∀ n a, higherInduced n (proj q d) (higherInduced n k a) =
      higherInduced n l (higherInduced n (proj p e) a)) ∧
    (∀ a, componentMap q (componentMap k.map a) = componentMap l.map (componentMap p a)) ∧
    (∀ n a, delta q d M n (higherInduced (n+1) l a) =
      higherInduced n r (delta p e L n a)) ∧
    ∀ a, lastMap q d M (higherInduced 0 l a) = componentMap r.map (lastMap p e L a)

def fibrationLES : Prop := sequence.{u} ∧ natural.{u,v} ∧ HFiberWeak.Spec.weakType.{u} ∧ HCGMaps.Spec.weakType.{u}
end JointTopology.Homotopy.C1_8.Spec
