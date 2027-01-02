import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.TOP08.HandleSimple
open JointTopology CategoryTheory HandleHomology SimpleMaps
open JointTopology.HandleData JointTopology.LayerData JointTopology.Incidence
open JointTopology.DiskCopies JointTopology.DiskSpec
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.CompactOrientation
open scoped MonoidAlgebra

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]

/-- Identification in each degree with the relative homology of the lifted stage.
The basis vectors are the oriented lifted cores, with the chosen order and lifts. -/
structure CoreModel (P : Presentation B) (p : D → B) (e : Evidence P p)
    (l : Lifts P (D := D)) (o : ∀ n, Fin (P.count n) → H (punctured n) n)
    (K : Chains (deckGroup p)) where
  negative : ∀ i, i < 0 → K.r i = 0
  idx : ∀ n : ℕ, Fin (P.count n) ≃ Fin (K.r n)
  z : ∀ n, Fin (P.count n) → H (diskPair n) n
  c : ∀ n, Fin (P.count n) → (diskPair n ⟶ Q P p n)
  oriented : ∀ n i, IsGenerator ℤ (z n i) ∧ pushH n (intoLocal n) (z n i) = o n i
  core : ∀ n i x, ((c n i).map x).val = l n i (axis n (P.q n) (OneLayer.coord n x))
  identify : ∀ n : ℕ, K.V n ≃+ C P p n
  action_eq : ∀ (n : ℕ) (r : ℤ[deckGroup p]) x, identify n (r • x) =
    (rep (action p (MonoidHom.id _) (P.F (n+1)) (P.F n)) n).asAlgebraHom r (identify n x)
  basis : ∀ n i, identify n (Pi.single (idx n i) 1) = pushH n (c n i) (z n i)
  differential : ∀ (n : ℕ) x, identify n (K.d n x) =
    boundary P p e n (identify (n+1) x)

def coreExistence : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace D] [ConnectedSpace D] (P : Presentation B) {p : D → B},
    regularCover p → ∃ e : Evidence P p, Comparison P p e ∧ Calculation P p e ∧
      ∀ l, Lifted P p l →
      ∀ o : ∀ n, Fin (P.count n) → H (punctured n) n, (∀ n i, IsGenerator ℤ (o n i)) →
        ∃ K : Chains (deckGroup p), Nonempty (CoreModel P p e l o K)

end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple
open SimpleMaps
open scoped MonoidAlgebra

/-- Integral basis changes in the full complex, including identity blocks
on all unaffected generators. The differentials may involve arbitrary
group elements. -/
def integralChangeSpec : Prop :=
  ∀ {G : Type} [Group G] {C D : Chains G} (f : SimpleMaps.Map C D),
    (∀ i, Function.Bijective (f.app i)) →
    (∀ i j k, ∃ a : ℤ, f.app i (Pi.single j 1) k = (a : ℤ[G])) →
    SimpleMaps.Equivalence f ∧ torsion f 0
end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple.Integral
abbrev Rows (n : ℕ) := Fin n → ℤ

/-- Coordinates on an integral block. The supplied cycles are representatives
of a free homology basis, including the empty basis away from the handle index. -/
def splittingSpec : Prop :=
  ∀ (r h : ℤ → ℕ) (d : ∀ i, Rows (r (i+1)) →ₗ[ℤ] Rows (r i))
    (core : ∀ i, Rows (h i) →ₗ[ℤ] Rows (r i)),
    (∀ i x, d i (d (i+1) x) = 0) →
    (∀ i x, d i (core (i+1) x) = 0) →
    (∀ i x, d i x = 0 → ∃! y, x - core (i+1) y ∈ LinearMap.range (d (i+1))) →
    ∃ (b : ℤ → ℕ)
      (e : ∀ i, (Rows (b (i+1)) × Rows (h (i+1)) × Rows (b i)) ≃ₗ[ℤ] Rows (r (i+1))),
      (∀ i x, e i (0,x,0) = core (i+1) x) ∧
      (∀ i x y z, d (i+1) (e (i+1) (x,y,z)) = e i (z,0,0)) ∧
      ∀ i, b i = Module.finrank ℤ (LinearMap.range (d i))
end IndexGeometry.TOP08.HandleSimple.Integral

namespace IndexGeometry.TOP08.HandleSimple.Integral
open scoped MonoidAlgebra

abbrev Labels (b h : ℤ → ℕ) (i : ℤ) :=
  Fin (b (i+1)) ⊕ Fin (h (i+1)) ⊕ Fin (b i)

/-- Integer coefficients embedded at the identity sheet of the group. -/
def extend (G : Type) [Group G] {X Y : Type} [Fintype X] [DecidableEq X]
    (f : (X → ℤ) →ₗ[ℤ] (Y → ℤ)) : (X → ℤ[G]) →ₗ[ℤ[G]] (Y → ℤ[G]) :=
  (f.toMatrixRight'.map (Int.castRingHom ℤ[G])).toLinearMapRight'

def translatedSpec : Prop :=
  ∀ (G : Type) [Group G] (r h : ℤ → ℕ) (d : ∀ i, Rows (r (i+1)) →ₗ[ℤ] Rows (r i))
    (core : ∀ i, Rows (h i) →ₗ[ℤ] Rows (r i)),
    (∀ i x, d i (d (i+1) x) = 0) →
    (∀ i x, d i (core (i+1) x) = 0) →
    (∀ i x, d i x = 0 → ∃! y, x - core (i+1) y ∈ LinearMap.range (d (i+1))) →
    ∃ (b : ℤ → ℕ) (u : ∀ i, (Labels b h i → ℤ[G]) ≃ₗ[ℤ[G]] (Fin (r (i+1)) → ℤ[G])),
      (∀ i j k, ∃ a : ℤ, u i (Pi.single j 1) k = (a : ℤ[G])) ∧
      (∀ i j, u i (Pi.single (.inr (.inl j)) 1) = extend G (core (i+1)) (Pi.single j 1)) ∧
      (∀ i j, extend G (d (i+1)) (u (i+1) (Pi.single (.inl j) 1)) = 0) ∧
      (∀ i j, extend G (d (i+1)) (u (i+1) (Pi.single (.inr (.inl j)) 1)) = 0) ∧
      (∀ i, b i = Module.finrank ℤ (LinearMap.range (d i))) ∧
      (∀ i j, extend G (d (i+1)) (u (i+1) (Pi.single (.inr (.inr j)) 1)) =
        u i (Pi.single (.inl j) 1))
end IndexGeometry.TOP08.HandleSimple.Integral

namespace IndexGeometry.TOP08.HandleSimple.Integral
open scoped MonoidAlgebra
open Subdivision
/-- A bounded block splits into the specified core representatives and
an exact complex built from integral chains. -/
def blockSpec : Prop :=
  ∀ (G : Type) [Group G] (r h : ℤ → ℕ) (d : ∀ i, Rows (r (i+1)) →ₗ[ℤ] Rows (r i))
    (core : ∀ i, Rows (h i) →ₗ[ℤ] Rows (r i)),
    (∃ l t, ∀ i, i < l ∨ t < i → r i = 0) →
    (∀ i x, d i (d (i+1) x) = 0) →
    (∀ i x, d i (core (i+1) x) = 0) →
    (∀ i x, d i x = 0 → ∃! y, x - core (i+1) y ∈ LinearMap.range (d (i+1))) →
    ∃ Q : BasedComplex G, IntegralFiltration Q ∧
    ∃ u : ∀ i, ((Fin (h i) → ℤ[G]) × Q.V i) ≃ₗ[ℤ[G]] (Fin (r i) → ℤ[G]),
      (∀ i x, u i (x,0) = extend G (core i) x) ∧
      (∀ i j k, ∃ a : ℤ, u i (0,Pi.single j 1) k = (a : ℤ[G])) ∧
      (∀ i x y, extend G (d i) (u (i+1) (x,y)) = u i (0,Q.d i y))
end IndexGeometry.TOP08.HandleSimple.Integral

namespace IndexGeometry.TOP08.HandleSimple
open SimpleMaps
open scoped MonoidAlgebra
variable {G : Type} [Group G] {C R : Chains G}
namespace Integral
abbrev Vec (G : Type) [Group G] (n : ℕ) := Fin n → ℤ[G]
end Integral

abbrev Stages (C : Chains G) := ∀ (_ : ℕ) (i : ℤ), Submodule ℤ[G] (C.V i)

structure Filtration (C : Chains G) where
  part : Stages C
  mono : ∀ {m n}, m ≤ n → ∀ i, part m i ≤ part n i
  stable : ∀ m i x, x ∈ part m (i+1) → C.d i x ∈ part m i

/-- All maps, including the homotopy, restrict to every stage. -/
structure Reduction (F : Filtration C) (U : Filtration R) where
  j : SimpleMaps.Map R C
  g : SimpleMaps.Map C R
  h : ∀ i, C.V i →ₗ[ℤ[G]] C.V (i+1)
  left : ∀ i x, g.app i (j.app i x) = x
  right : ∀ i x, x = j.app (i+1) (g.app (i+1) x) + C.d (i+1) (h (i+1) x) + h i (C.d i x)
  incl : ∀ n i x, x ∈ U.part n i → j.app i x ∈ F.part n i
  proj : ∀ n i x, x ∈ F.part n i → g.app i x ∈ U.part n i
  hom : ∀ n i x, x ∈ F.part n i → h i x ∈ F.part n (i+1)
  simpleJ : torsion j 0
  simpleG : torsion g 0

end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple
open SimpleMaps Integral
open scoped MonoidAlgebra
variable {G : Type} [Group G]

structure BlockRows (C : Chains G) (s r : ℤ → ℕ) where
  e : ∀ i, (Vec G (s i) × Vec G (r i)) ≃ₗ[ℤ[G]] C.V i
  basis : ∀ i, ∃ σ : Fin (s i) ⊕ Fin (r i) ≃ Fin (C.r i),
    (∀ j, e i (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1) ∧
    ∀ j, e i (0,Pi.single j 1) = Pi.single (σ (.inr j)) 1

/-- Replace all cells in one integral graded block by the chosen homology
generators. This records both the images of the generators and the induced
filtration, while allowing arbitrary differential terms between stages. -/
def blockRemovalSpec : Prop :=
  ∀ {G : Type} [Group G] {C : Chains G} (F : Filtration C)
    {s r h : ℤ → ℕ} (W : BlockRows C s r) (k : ℕ)
    (d : ∀ i, Rows (r (i+1)) →ₗ[ℤ] Rows (r i))
    (core : ∀ i, Rows (h i) →ₗ[ℤ] Rows (r i)),
    (∀ n i x z, W.e i (x,z) ∈ F.part n i ↔
      W.e i (x,0) ∈ F.part n i ∧ (k ≤ n ∨ z = 0)) →
    (∀ i z, ((W.e i).symm (C.d i (W.e (i+1) (0,z)))).2 = extend G (d i) z) →
    (∀ i x, d i (d (i+1) x) = 0) →
    (∀ i x, d i (core (i+1) x) = 0) →
    (∀ i x, d i x = 0 → ∃! y, x - core (i+1) y ∈ LinearMap.range (d (i+1))) →
    ∃ (D : Chains G) (U : Filtration D) (A : Reduction F U) (V : BlockRows D s h),
      (∀ n i x y, V.e i (x,y) ∈ U.part n i ↔
        W.e i (x,0) ∈ F.part n i ∧ (k ≤ n ∨ y = 0)) ∧
      (∀ i x y, A.g.app i (W.e i (x,extend G (core i) y)) = V.e i (x,y)) ∧
      (∀ i y, A.j.app i (V.e i (0,y)) = W.e i (0,extend G (core i) y)) ∧
      (∀ i x, A.j.app i (V.e i (x,0)) - W.e i (x,0) ∈ F.part k i) ∧
      (∀ n < k, ∀ i x, W.e i (x,0) ∈ F.part n i → A.j.app i (V.e i (x,0)) = W.e i (x,0))
end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple
open SimpleMaps Integral
open scoped MonoidAlgebra
variable {G : Type} [Group G] {C : Chains G}

structure IntegralPiece where
  r : ℤ → ℕ
  h : ℤ → ℕ
  d : ∀ i, Rows (r (i+1)) →ₗ[ℤ] Rows (r i)
  core : ∀ i, Rows (h i) →ₗ[ℤ] Rows (r i)
  square : ∀ i x, d i (d (i+1) x) = 0
  cycle : ∀ i x, d i (core (i+1) x) = 0
  basis : ∀ i x, d i x = 0 → ∃! y, x - core (i+1) y ∈ LinearMap.range (d (i+1))

/-- The two kinds of filtration step, allowing product pieces with
nonintegral group-ring differentials. -/
inductive Piece (G : Type) [Group G] where
  | integral (P : IntegralPiece)
  | acyclic (Q : BasedComplex G) (simple : Subdivision.IntegralFiltration Q)

def Piece.r : Piece G → ℤ → ℕ
  | .integral P => P.r
  | .acyclic Q _ => Q.r

def Piece.h : Piece G → ℤ → ℕ
  | .integral P => P.h
  | .acyclic _ _ => fun _ => 0

def Piece.d (P : Piece G) : ∀ i, Vec G (P.r (i+1)) →ₗ[ℤ[G]] Vec G (P.r i) :=
  match P with
  | .integral p => fun i => extend G (p.d i)
  | .acyclic Q _ => Q.d

def Piece.core (P : Piece G) : ∀ i, Rows (P.h i) →ₗ[ℤ] Rows (P.r i) :=
  match P with
  | .integral p => p.core
  | .acyclic _ _ => fun _ => 0

abbrev Columns (C : Chains G) (r : ℤ → ℕ) := ∀ i, Vec G (r i) →ₗ[ℤ[G]] C.V i

/-- An entire set of based coordinates at the step from k to k+1. -/
structure Placed (F : Filtration C) (k : ℕ) {r : ℤ → ℕ} (u : Columns C r) : Prop where
  mem : ∀ i x, u i x ∈ F.part (k+1) i
  cols : ∀ i, ∃ a : Fin (r i) ↪ Fin (C.r i),
    (∀ j, u i (Pi.single j 1) = Pi.single (a j) 1) ∧
    (∀ x ∈ F.part k i, ∀ j, x (a j) = 0)

def Piece.cycles (P : Piece G) (u : Columns C P.r) : Columns C P.h :=
  fun i => u i ∘ₗ extend G (P.core i)

def Reduction.push {D : Chains G} {F : Filtration C} {U : Filtration D}
    (A : Reduction F U) {r : ℤ → ℕ} (u : Columns C r) : Columns D r :=
  fun i => A.g.app i ∘ₗ u i

def blocksSpec : Prop :=
  ∀ {G : Type} [Group G] {C : Chains G} (F : Filtration C)
    (t : ℕ) (P : ℕ → Piece G) (u : ∀ k, Columns C (P k).r),
    (∀ k < t, Placed F k (u k)) →
    (∀ k < t, ∀ i x, C.d i (u k (i+1) x) - u k i ((P k).d i x) ∈ F.part k i) →
    ∃ (D : Chains G) (U : Filtration D) (A : Reduction F U),
      (∀ i, D.r i + ∑ k ∈ Finset.range t, (P k).r i =
        C.r i + ∑ k ∈ Finset.range t, (P k).h i) ∧
      (∀ k < t, Placed U k (A.push ((P k).cycles (u k))) ∧
        ∀ i x, A.j.app i (A.push ((P k).cycles (u k)) i x) -
          (P k).cycles (u k) i x ∈ F.part k i) ∧
      ∀ i, C.r i = ∑ k ∈ Finset.range t, (P k).r i →
        ∃ σ : (Σ k : Fin t, Fin ((P k).h i)) ≃ Fin (D.r i),
          (∀ (k : Fin t) j, A.push ((P k).cycles (u k)) i (Pi.single j 1) =
            Pi.single (σ ⟨k,j⟩) 1) ∧
          ∀ n x, x ∈ U.part n i ↔ ∀ k : Fin t, n ≤ k.val → ∀ j, x (σ ⟨k,j⟩) = 0
end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple
open JointTopology HandleHomology SimpleMaps
open JointTopology.HandleData JointTopology.LayerData JointTopology.Incidence
open JointTopology.DiskCopies JointTopology.DiskSpec CategoryTheory
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.CompactOrientation
open scoped MonoidAlgebra
variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]

namespace Filtration
variable {G : Type} [Group G] {C : Chains G}
/-- Congruence modulo relative boundaries in stage n+1 over stage n. -/
def Congruent (F : Filtration C) (n : ℕ) (i : ℤ) (x y : C.V i) : Prop :=
  ∃ u ∈ F.part (n+1) (i+1), x - y - C.d i u ∈ F.part n i

end Filtration

/-- A lift to the middle relative chain complex, with specified classes of
its image and of its boundary. Neither class uses the connecting map. -/
def RepresentsBoundary (P : Presentation B) (p : D → B) (n : ℕ)
    (x : C P p (n+1)) (y : C P p n) : Prop :=
  let T := S P p n
  let i := (↑(n+1 : ℕ) : ℤ)
  ∃ (v : T.X₂.X i) (z : T.X₃.cycles i) (u : T.X₁.cycles n),
    T.g.f i v = T.X₃.iCycles i z ∧ T.f.f n (T.X₁.iCycles n u) = T.X₂.d i n v ∧
    T.X₃.homologyπ i z = x ∧ pushH n (dropOuter P p n) (T.X₁.homologyπ n u) = y

/-- Comparison data on the original cellular chains. Only the values of
read on relative cycles are used. -/
def comparisonSpec : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {P : Presentation B} {p : D → B} {e : Evidence P p}
    {l : Lifts P (D := D)} {o : ∀ n, Fin (P.count n) → H (punctured n) n}
    {K J T : Chains (deckGroup p)}
    (M : CoreModel P p e l o K) {F : Filtration T} {U : Filtration J} (A : Reduction F U)
    (R : ∀ i, K.V i →ₗ[ℤ[deckGroup p]] T.V i)
    (read : ∀ n : ℕ, T.V n → C P p n)
    (a : ∀ i, K.V i ≃ₗ[ℤ[deckGroup p]] J.V i)
    (σ : ∀ i, Fin (K.r i) ≃ Fin (J.r i)),
    (∀ i x, A.g.app i (R i x) = a i x) →
    (∀ i j, a i (Pi.single j 1) = Pi.single (σ i j) 1) →
    (∀ (n : ℕ) x, A.j.app n (a n x) - R n x ∈ F.part n n) →
    (∀ (n : ℕ) x, T.d n (R (↑(n+1 : ℕ)) x) ∈ F.part (n+1) n) →
    (∀ (n : ℕ) x, read n (R n x) = M.identify n x) →
    (∀ (n : ℕ) x y, x ∈ F.part (n+1) n → F.Congruent n n x y → read n x = read n y) →
    (∀ (n : ℕ) j, RepresentsBoundary P p n
      (read (n+1) (R (↑(n+1 : ℕ)) (Pi.single j 1)))
      (read n (T.d n (R (↑(n+1 : ℕ)) (Pi.single j 1))))) →
    ∃ f : SimpleMaps.Map K T, SimpleMaps.Equivalence f ∧ torsion f 0 ∧
      ∀ (n : ℕ) x, f.app n x - R n x ∈ F.part n n
end IndexGeometry.TOP08.HandleSimple

namespace IndexGeometry.TOP08.HandleSimple
open SimpleMaps
open scoped MonoidAlgebra

/-- Chronological columns may use independent lifts and orientations.
The output basis is indexed by the surviving labels in those choices. -/
def weightedBlocksSpec : Prop :=
  ∀ {G : Type} [Group G] {C : Chains G} (F : Filtration C)
    (t : ℕ) (P : ℕ → Piece G) (u : ∀ k, Columns C (P k).r),
    (∀ i, F.part 0 i = ⊥) → (∀ i, F.part t i = ⊤) →
    (∀ i, C.r i = ∑ k ∈ Finset.range t, (P k).r i) →
    (∀ k < t, ∀ i, ∃ (a : Fin ((P k).r i) ↪ Fin (C.r i))
        (w : Fin ((P k).r i) → Transport.Weight G),
      (∀ j, u k i (Pi.single j 1) = Transport.unit (w j) • (Pi.single (a j) 1 : C.V i)) ∧
      (∀ x ∈ F.part k i, ∀ j, x (a j) = 0) ∧
      (∀ x, u k i x ∈ F.part (k+1) i)) →
    (∀ k < t, ∀ i x, C.d i (u k (i+1) x) - u k i ((P k).d i x) ∈ F.part k i) →
    ∃ (D : Chains G) (U : Filtration D) (A : Reduction F U),
      (∀ k < t, Placed U k (A.push ((P k).cycles (u k))) ∧
        ∀ i x, A.j.app i (A.push ((P k).cycles (u k)) i x) -
          (P k).cycles (u k) i x ∈ F.part k i) ∧
      ∀ i, ∃ σ : (Σ k : Fin t, Fin ((P k).h i)) ≃ Fin (D.r i),
        (∀ (k : Fin t) j, A.push ((P k).cycles (u k)) i (Pi.single j 1) =
          Pi.single (σ ⟨k,j⟩) 1) ∧
        ∀ n x, x ∈ U.part n i ↔ ∀ k : Fin t, n ≤ k.val → ∀ j, x (σ ⟨k,j⟩) = 0

/-- Forget just exactness and the two parity enumerations. -/
def underlyingChains {G : Type} [Group G] (K : BasedComplex G) : Chains G where
  r := K.r
  bounded := K.bounded
  d := K.d
  dd := by
    intro i x
    change K.d (i+1) x ∈ LinearMap.ker (K.d i)
    rw [K.exactAt]
    exact ⟨x, rfl⟩

def TotalValue {G : Type} [Group G] (C : Chains G) (v : Wh G) : Prop :=
  ∃ K : BasedComplex G, underlyingChains K = C ∧
    ∃ (L : K.Split) (P : BasedComplex.Presentation L), BasedComplex.value L P = v

/-- Exactness on either side suffices. All choices on both sides give
the same value in the Whitehead group. -/
def totalTorsionSpec : Prop :=
  ∀ {G : Type} [Group G] {C D : Chains G} {F : Filtration C} {U : Filtration D},
    Reduction F U →
    ((∀ i, LinearMap.ker (C.d i) = LinearMap.range (C.d (i+1))) ∨
     (∀ i, LinearMap.ker (D.d i) = LinearMap.range (D.d (i+1)))) →
    ∃ v : Wh G, ∀ w, (TotalValue C w ↔ w = v) ∧ (TotalValue D w ↔ w = v)

open JointTopology HandleHomology
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open JointTopology.HandleData JointTopology.LayerData JointTopology.Incidence JointTopology.DiskCopies JointTopology.DiskSpec P202Specs.CompactOrientation
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation

/-- F and U here are indexed by grouped cuts. Representatives may differ
from the included classes by a relative boundary, as when filling a strip.
The degreewise basis map a is supplied without a chain map condition. -/
def groupedSpec : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {P : Presentation B} {p : D → B} {e : Evidence P p}
    {l : Lifts P (D := D)} {o : ∀ n, Fin (P.count n) → H (punctured n) n}
    {K J T : Chains (deckGroup p)}
    (M : CoreModel P p e l o K) {F : Filtration T} {U : Filtration J} (A : Reduction F U)
    (R : ∀ i, K.V i →ₗ[ℤ[deckGroup p]] T.V i)
    (read : ∀ n : ℕ, T.V n → C P p n)
    (a : ∀ i, K.V i ≃ₗ[ℤ[deckGroup p]] J.V i),
    (∀ i, ∃ (σ : Fin (K.r i) ≃ Fin (J.r i)) (w : Fin (K.r i) → Transport.Weight (deckGroup p)),
      ∀ j, a i (Pi.single j 1) = Transport.unit (w j) • (Pi.single (σ j) 1 : J.V i)) →
    (∀ (n : ℕ) x, R n x ∈ F.part (n+1) n ∧ F.Congruent n n (A.j.app n (a n x)) (R n x)) →
    (∀ (n : ℕ) x, T.d n (R (↑(n+1 : ℕ)) x) ∈ F.part (n+1) n) →
    (∀ (n : ℕ) x, read n (R n x) = M.identify n x) →
    (∀ (n : ℕ) x y, x ∈ F.part (n+1) n → F.Congruent n n x y → read n x = read n y) →
    (∀ (n : ℕ) j, RepresentsBoundary P p n
      (read (n+1) (R (↑(n+1 : ℕ)) (Pi.single j 1)))
      (read n (T.d n (R (↑(n+1 : ℕ)) (Pi.single j 1))))) →
    (∀ i x, J.d i (a (i+1) x) = a i (K.d i x)) ∧
    (∀ (n : ℕ) x, M.identify n ((a n).symm (J.d n (a (n+1) x))) =
      boundary P p e n (M.identify (n+1) x)) ∧
    ∃ f : SimpleMaps.Map K T, SimpleMaps.Equivalence f ∧ torsion f 0 ∧
      ∀ i x, f.app i x = A.j.app i (a i x)

end IndexGeometry.TOP08.HandleSimple
