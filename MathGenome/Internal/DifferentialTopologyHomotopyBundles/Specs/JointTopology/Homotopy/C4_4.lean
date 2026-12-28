import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreH

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular JointTopology.HPages
universe u v
namespace JointTopology.Homotopy.C4_4
open HSerreH HReplacements.Spec HFiberSystem.Spec HFiberWeak.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (M : Type v) [AddCommGroup M] (X : Base.{u})
  (h : Bounds M X) (a : Abut M X h)

abbrev HSpace (Y : TopCat.{u}) (n : ℤ) := ((K M).obj Y).homology n

/-- Every class admits a representative at filtration n. Its class on
page two under the bottom row identification is the projection. -/
def Bottom (n : ℕ) : Prop :=
  let A := sequence M X h
  (∀ y : Htot M X n, (a n).symm y ∈ A.imageFiltration n n) ∧
  ∃ e : A.E 2 n n ≃+ HSpace M X.B n,
    ∀ (z : A.cycles n) (x : A.Z 2 n n), x.val = z.val →
      e (QuotientAddGroup.mk x) =
        homologyMap ((K M).map (TopCat.ofHom X.s)) (n : ℤ) (a n (QuotientAddGroup.mk z))

abbrev FH (b : X.B) (n : ℕ) := HSpace M (TopCat.of (hofib X.s b)) n

def relations (T : Moves X.s) (b : X.B) (n : ℕ) : AddSubgroup (FH M X b n) :=
  AddSubgroup.closure {y | ∃ (g : Path b b) (x : FH M X b n),
    y = homologyMap ((K M).map (TopCat.ofHom (T g))) (n : ℤ) x - x}

/-- Column zero maps to total homology by reading the same cycles.
The comparison from a vertex is induced by the inclusion into P₀.
On the actual fiber use constant paths. -/
def Column (T : Moves X.s) (b : X.B) (n : ℕ) : Prop :=
  let A := sequence M X h
  ∃ (edge : A.E 2 0 n →+ Htot M X n)
    (i : TopCat.of (hofib X.s b) ⟶ (HLayer.layer X.s 0).space)
    (j : C(Fiber X.s b,hofib X.s b)) (k : TopCat.of (Fiber X.s b) ⟶ X.E)
    (enter : FH M X b n →+ A.E 2 0 n),
    (∀ x, (i x).val = (HCG.forgetK x).val) ∧ Constant X.s b j ∧
    (∀ x, k x = (HCG.forgetK x).val) ∧
    (∀ (x : A.Z 2 0 n) (z : A.cycles n), x.val = z.val →
      edge (QuotientAddGroup.mk x) = a n (QuotientAddGroup.mk z)) ∧
    (∀ c : ((K M).obj (TopCat.of (hofib X.s b))).cycles (n : ℤ),
      ∃ x : A.Z 2 0 n, x.val = ((K M).map (i ≫ inc X 0)).f (n : ℤ)
        (((K M).obj (TopCat.of (hofib X.s b))).iCycles (n : ℤ) c) ∧
        enter (((K M).obj (TopCat.of (hofib X.s b))).homologyπ (n : ℤ) c) =
          QuotientAddGroup.mk x) ∧
    (∀ y, edge (enter (homologyMap ((K M).map (TopCat.ofHom j)) (n : ℤ) y)) =
      homologyMap ((K M).map k) (n : ℤ) y) ∧
    (ConnectedSpace X.B → ∃ φ : (FH M X b n ⧸ relations M X T b n) →+ Htot M X n,
      ∀ x, φ (QuotientAddGroup.mk x) = edge (enter x))

def Edges (T : Moves X.s) : Prop :=
  (∀ b : X.B, PathConnectedSpace (Fiber X.s b)) →
    ∀ n : ℕ, Bottom M X h a n ∧ ∀ b ∈ skeletonLT X.B 1, Column M X h a T b n

def result : Prop :=
  FilteredChain.boundedFiltrations.{max u v} ∧
  ∃ r : Rules.{u,v}, ∀ (M : Type v) [AddCommGroup M],
    ∃ (h : ∀ X : Base.{u}, Bounds M X) (a : ∀ X, Abut M X (h X))
      (T : ∀ X : Base.{u}, Moves X.s) (act : ∀ (X : Base.{u}) q, HA X.s (T X) M q)
      (j : ∀ X, Second M X r (h X) (T X) (act X)),
      (∀ X, Valid M X (h X) (a X) ∧ Correct X.s (T X) ∧ Edges M X (h X) (a X) (T X)) ∧
      ∀ (X Y : Base.{u}) (e : C(X.E,Y.E)) (b : C(X.B,Y.B))
        (w : ∀ x, Y.s (e x) = b (X.s x)), Natural r h a T act j X Y e b w
end JointTopology.Homotopy.C4_4
