import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_9
import Mathlib.Algebra.MonoidAlgebra.MapDomain

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.BandSpec
open Geometry Surgery Set CategoryTheory JointTopology.DiskCopies
open P202Specs.RelativeSingularChains
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open scoped Topology

variable {M : Space} {q r : ℕ}

def spherePair (q : ℕ) : Pair.{0} := ⟨TopCat.of (S q), ∅⟩

/-- Test in every lifted relative group, using the endpoint of the lift of
the prescribed path to choose the translate. -/
def Addition (previous : Set (Datum M q r)) (A B T : Datum M q r) (x y : S q)
    (γ : Path (core A x) (core T y)) (ε : ℤˣ) : Prop :=
  ∀ {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y},
    regularCover p → ∀ (V D : Set Y) (f : C(M,Y)), range f ⊆ V →
    (∀ W ∈ previous, ∃ w : spherePair q ⟶ liftedPair p V D, ∀ u : S q, p (w.map u).val = f (core W u)) →
    ∀ (a t : spherePair q ⟶ liftedPair p V D),
    (∀ u : S q, p (a.map u).val = f (core A u)) →
    (∀ u : S q, p (t.map u).val = f (core T u)) →
    ∀ (g : deckGroup p) (l : Path (a.map x).val (g.val (t.map y).val)),
    (∀ s, p (l s) = f (γ s)) →
    ∃ b : spherePair q ⟶ liftedPair p V D,
      (∀ u : S q, p (b.map u).val = f (core B u)) ∧ b.map x = a.map x ∧
      ∀ z : H (spherePair q) q, pushH q b z = (show H (liftedPair p V D) q from pushH q a z) +
        (show H (liftedPair p V D) q from (rep (action p (MonoidHom.id _) V D) q).asAlgebraHom
          (MonoidAlgebra.single g ε.val) (pushH q t z))

/-- The frames agree on the untouched part. In every rounded outgoing
level the entire footprints are isotopic away from the protected set. -/
def Across (A B T : Datum M q r) (K : Set M) (U : Set (S q)) : Prop :=
  ∀ (G : Germs T) (P : Presentation T G),
    ∃ (A' B' : Datum P.N q r) (L : unitInterval × Foot q r → P.N),
      (∀ z, ∃ w : exterior T, w.val = A.a z ∧ A'.a z = P.level (keep T w)) ∧
      (∀ z, ∃ w : exterior T, w.val = B.a z ∧ B'.a z = P.level (keep T w)) ∧
      Framed.Track A' B' L ∧
      (∀ s (z : Foot q r), z.1 ∉ U → L (s,z) = A'.a z) ∧
      ∀ w : exterior T, w.val ∈ K → P.level (keep T w) ∉ range L

/-- A path on the new sphere reaches a parallel patch, then runs radially
back to the chosen point of the target. This records the based path even
when its action on homology is trivial. -/
def Route (A R T : Datum M q r) (x y : S q)
    (γ : Path (core A x) (core T y)) (U : Set (S q)) : Prop :=
  ∃ (G : Germs T) (z : S r) (d : Set.Ioo (-G.width) G.width), 0 < d.val ∧
    ∃ (u : S q) (α : Path x u) (β : Path (core A x) (core T y)),
      u ∈ U ∧ core R u = G.radial ((y,z),d) ∧ β.Homotopic γ ∧
      (∀ t : unitInterval, β ⟨t.val / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩ =
        core R (α t)) ∧
      (∃ W : Set (S q), IsOpen W ∧ y ∈ W ∧
        (fun v => G.radial ((v,z),d)) '' W ⊆ core R '' U) ∧
      (∀ t : unitInterval, 1/2 ≤ t.val →
        (∃ a : Set.Ioo (-G.width) G.width, a.val ∈ Icc 0 d.val ∧
          β t = G.radial ((y,z),a)) ∨
        ∃ a : Surgery.D r, β t = T.a (y,a))

/-- Finite simultaneous slides. Each subset specifies a partial sum.
Each edge changes just one patch and survives surgery on its own target. -/
def geometry : Prop :=
  ∀ {M : Space} {q r : ℕ}, ClosedSpace M → Nonempty (GEO12.Orientation M) →
    5 ≤ M.dim → 1 ≤ q → 1 ≤ r →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r),
    let family := Sum.elim T (Sum.elim A F)
    Pairwise (fun i j => Disjoint (range (family i).a) (range (family j).a)) →
    ∀ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
      (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k))))
      (ε : Fin n → ℤˣ),
    ∃ (B : Set (Fin n) → J → Datum M q r) (U : Fin n → Set (S q)),
      B ∅ = A ∧ (∀ k, IsOpen (U k) ∧ x (j k) ∉ closure (U k)) ∧
      (∀ k l, k ≠ l → j k = j l → Disjoint (closure (U k)) (closure (U l))) ∧
      (∀ s, let family' := Sum.elim T (Sum.elim (B s) F)
            Pairwise (fun a b => Disjoint (range (family' a).a) (range (family' b).a))) ∧
      (∀ s a, core (B s a) (x a) = core (A a) (x a)) ∧
      ∀ s k, k ∉ s →
      let C := B s (j k)
      let R := B (insert k s) (j k)
      let fixedSet := (⋃ a, range (F a).a) ∪ (⋃ a ≠ i k, range (T a).a) ∪
        (⋃ a ≠ j k, range (B s a).a)
      (∀ a, a ≠ j k → B (insert k s) a = B s a) ∧
      (∀ z : Foot q r, z.1 ∉ U k → R.a z = C.a z) ∧
      (s = ∅ → Route (A (j k)) R (T (i k)) (x (j k)) (y (i k)) (γ k) (U k)) ∧
      Across C R (T (i k)) fixedSet (U k) ∧
      ∃ h : core C (x (j k)) = core (A (j k)) (x (j k)),
        Addition ((fun a => T (i a)) '' s) C R (T (i k)) (x (j k)) (y (i k)) ((γ k).cast h rfl) (ε k)

variable {G : Type} [Group G]
abbrev RingOf (G : Type) := MonoidAlgebra ℤ G
def bar : RingOf G ≃+ RingOf G := MonoidAlgebra.mapDomainAddEquiv ℤ (Equiv.inv G)

def expansion : Prop :=
  ∀ {G : Type} [Group G] (a : RingOf G),
    ∃ l : List (G × ℤˣ), a = (l.map fun u => MonoidAlgebra.single u.1 u.2.val).sum

/-- Exchange of ordered tangent blocks, with the level orientation reversed.
The permutation can be any fixed reordering, in particular the block swap. -/
def orientation : Prop :=
  ∀ (M : Space) (o : GEO12.Orientation M) (σ : Equiv.Perm (Fin M.dim)),
    ∃ e : ℤˣ, ∀ x (b : GEO12.Frame M x),
      -o.sign x (b.reindex σ) = (e.val : ℝ) * o.sign x b

def reversal : Prop :=
  (∀ {Y E : Type} [TopologicalSpace E] (p : E → Y) (g : deckGroup p) (a b : E),
    a = g.val b ↔ b = (g⁻¹).val a) ∧
  (∀ {G I J : Type} [Group G] (X : I → J → Type) [∀ i j, Fintype (X i j)]
    (g : ∀ i j, X i j → G) (s : ∀ i j, X i j → ℤˣ) (e : ℤˣ),
    let A : Matrix I J (RingOf G) := Matrix.of fun i j =>
      ∑ x, MonoidAlgebra.single (g i j x) (s i j x).val
    let B : Matrix J I (RingOf G) := Matrix.of fun j i =>
      ∑ x, MonoidAlgebra.single (g i j x)⁻¹ (e * s i j x).val
    ∀ j i, B j i = e.val • bar (A i j)) ∧
  (∀ {G : Type} [Group G] (x y a : RingOf G),
    bar (bar x + a * bar y) = x + y * bar a)

def result : Prop := geometry ∧ expansion ∧ orientation ∧ reversal
end IndexGeometry.TOP08.BandSpec
