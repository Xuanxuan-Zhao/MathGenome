import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace IndexGeometry.TOP08.HandleHomology
open JointTopology CategoryTheory HomologicalComplex Topology Set
open JointTopology.HandleData JointTopology.LayerData JointTopology.Incidence
open JointTopology.DiskCopies JointTopology.DiskSpec
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation
open P202Specs.RelativeFundamentalClass.Triple
open JointTopology.LocalDegree JointTopology.ChartSignSpec

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]

/-- Stage 0 includes the incoming product. Each step adds the closed
blocks along their walls, followed by rounding and a product strip.
The side, if present, stays in the product region. -/
structure Presentation (B : Type) [TopologicalSpace B] where
  incoming : Set B
  F : ℕ → Set B
  closed : ∀ n, IsClosed (F n)
  mono : Monotone F
  ends : ∃ N, ∀ n ≥ N, F n = univ
  bottom : incoming ⊆ F 0
  cylinder : ∃ K, CoreData.Strong {x : F 0 | x.val ∈ incoming} K
  count : ℕ → ℕ
  q : ℕ → ℕ
  block : ∀ n, Fin (count n) → Handle n (q n) → B
  embedding : ∀ n i, IsEmbedding (block n i)
  disjoint : ∀ n, Pairwise fun i j => Disjoint (range (block n i)) (range (block n j))
  attaching : ∀ n i w, block n i w ∈ F n ↔ w ∈ range wall
  inside : ∀ n i, range (block n i) ⊆ F (n+1)
  strip : ∀ n, ∃ K, CoreData.Strong
    {x : F (n+1) | x.val ∈ F n ∪ ⋃ i, range (block n i)} K

variable (P : Presentation B) (p : D → B)
abbrev Q (n : ℕ) := liftedPair p (P.F (n+1)) (P.F n)
abbrev C (n : ℕ) := H (Q P p n) n
abbrev Total (n : ℕ) := H (liftedPair p univ P.incoming) n
abbrev S (n : ℕ) := liftedSequence p (P.F (n+2)) (P.mono (Nat.le_succ n))

def dropOuter (n : ℕ) :
    subspacePair (stageSet p (P.F (n+2)) (P.F n))
      (stageSet p (P.F (n+2)) (P.F (n+1))) ⟶ Q P p n :=
  ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩

abbrev Evidence := ∀ n, DegreewiseShortExact (S P p n)
abbrev boundary (e : Evidence P p) (n : ℕ) : C P p (n+1) ⟶ C P p n :=
  connecting (e n) (↑(n+1 : ℕ)) n (by simp) ≫ pushH n (dropOuter P p n)

def cycles (e : Evidence P p) : ∀ n, Submodule ℤ (C P p n)
  | 0 => ⊤
  | k+1 => LinearMap.ker (boundary P p e k).hom

/-- The surjection from cycles with precisely the boundaries as kernel
presents the comparison isomorphism, including the deck action. -/
def Comparison (e : Evidence P p) : Prop :=
  ∀ n, actsLinearly (action p (MonoidHom.id _) (P.F (n+2)) (P.F (n+1)))
    (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) (↑(n+1 : ℕ)) n
    (boundary P p e n) ∧
  (∀ x, boundary P p e n x ∈ cycles P p e n) ∧
  ∃ f : cycles P p e n →ₗ[ℤ] Total P p n,
    Function.Surjective f ∧
    (∀ x, f x = 0 ↔ ∃ y, boundary P p e n y = x.val) ∧
    ∀ r x, ∃ y : cycles P p e n,
      y.val = (rep (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) n).asAlgebraHom r x.val ∧
      f y = (rep (action p (MonoidHom.id _) univ P.incoming) n).asAlgebraHom r (f x)

abbrev Lifts := ∀ n, Fin (P.count n) → Handle n (P.q n) → D
def Lifted (l : Lifts P (D := D)) : Prop :=
  ∀ n i, Continuous (l n i) ∧ p ∘ l n i = P.block n i

def Calculation (e : Evidence P p) : Prop :=
  (∃ l, Lifted P p l) ∧
  ∀ l, Lifted P p l →
  ∀ o : ∀ n, Fin (P.count n) → H (punctured n) n, (∀ n i, IsGenerator ℤ (o n i)) →
  ∃ (z : ∀ n, Fin (P.count n) → H (diskPair n) n)
    (c : ∀ n, Fin (P.count n) → (diskPair n ⟶ Q P p n)),
    (∀ n i, IsGenerator ℤ (z n i) ∧ pushH n (intoLocal n) (z n i) = o n i) ∧
    (∀ n i x, ((c n i).map x).val = l n i (axis n (P.q n) (OneLayer.coord n x))) ∧
    ∃ m : ∀ n, Module (MonoidAlgebra ℤ (deckGroup p)) (C P p n),
    letI := m
    (∀ n r (x : C P p n), r • x =
      (rep (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) n).asAlgebraHom r x) ∧
    ∃ b : ∀ n, Module.Basis (Fin (P.count n)) (MonoidAlgebra ℤ (deckGroup p)) (C P p n),
    (∀ n i, b n i = pushH n (c n i) (z n i)) ∧
    ∀ n (u : diskPair (n+1) ⟶ Q P p (n+1))
      (w : H (diskPair (n+1)) (↑(n+1 : ℕ))), IsGenerator ℤ w →
    ∀ y : Surface n → D, (∃ H : ContinuousMap (unitInterval × Surface n) D,
      (∀ x, H (0,x) = (u.map x.val).val) ∧ (∀ x, H (1,x) = y x) ∧
      ∀ z, p (H z) ∈ P.F (n+1)) →
    (∀ x : Surface n, p (y x) ∈ P.F n ∪ ⋃ i, range (P.block n i)) →
    (∀ x i a, p (y x) = P.block n i a → a ∈ cocore n (P.q n) → a ∈ belt n (P.q n)) →
    ∃ h : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (n+1))),
    let v := absoluteToSupported ℤ (Surface n) n (connecting h (↑(n+1 : ℕ)) n (by simp) w)
    ∀ i (g : deckGroup p),
    let U := {x | y x ∈ (g.val ∘ l n i) '' belt n (P.q n)}
    ∀ f : Surface n → E n, (∀ x a, y x = g.val (l n i a) → f x = a.1.val) →
    ∀ α : ∀ x : U, Chart n x.val, (∀ x : U, BeltCount.transverse (α x) f) →
    ∃ (fin : U.Finite) (s : U → ℤˣ) (t : ℤˣ) (R : U → E n ≃L[ℝ] E n),
      Signed ℤ (BeltCount.standard n) t (o n i) ∧
      (∀ x : U, Signed ℤ (α x) (s x) (restrictPoint ℤ (mem_univ x.val) n v) ∧
        Germ (f ∘ (α x).e) (R x)) ∧
      letI := fin.fintype
      ((b n).repr (boundary P p e n (pushH (↑(n+1 : ℕ)) u w)) i).coeff g =
        ∑ x : U, (s x).val * t.val * LinearSignSpec.sign (R x)

def Concentrated : Prop := ∀ (n : ℕ) (j : ℤ), j ≠ n → Subsingleton (H (Q P p n) j)

def result : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace D] [ConnectedSpace D] (P : Presentation B) {p : D → B},
    regularCover p → Concentrated P p ∧
      ∃ e : Evidence P p, Comparison P p e ∧ Calculation P p e

end IndexGeometry.TOP08.HandleHomology
