import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.Products
open ProductSpec JointGeometry.Spectra.Specs GluingSpec
open BundleKSpec (K0 ofBundle pairSpace suspended negative)
open scoped unitInterval
universe u
set_option maxHeartbeats 800000

abbrev Binary := ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
  K0 X →+ K0 X →+ K0 X

def line (X : Type u) [TopologicalSpace X] := ofBundle (PlaneBundle.trivial ℂ X 1)

structure TensorRing (t : Binary.{u}) : Prop where
  tensor : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E F : PlaneBundle ℂ X), t X (ofBundle E) (ofBundle F) = ofBundle (E.tensor F)
  comm : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x y : K0 X), t X x y = t X y x
  assoc : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x y z : K0 X), t X (t X x y) z = t X x (t X y z)
  unit : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : K0 X), t X (line X) x = x
  natural : ∀ {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(X,Y)) p,
    BundleGroup.Pulls f p → p (line Y) = line X ∧
      ∀ x y, p (t Y x y) = t X (p x) (p y)

def ringType : Prop := ∃ t, TensorRing.{u} t

abbrev Cube (n : ℕ) := Fin n → I
def face {n : ℕ} (v : Cube n) := ∃ i, v i = 0 ∨ v i = 1

def cube (P : Pair.{u}) (n : ℕ) : Pair.{u} where
  space := Cube n × P.space
  sub := {p | face p.1 ∨ p.2 ∈ P.sub}
  closed := by
    apply IsClosed.union _ (P.closed.preimage continuous_snd)
    change IsClosed {p : Cube n × P.space | ∃ i, p.1 i = 0 ∨ p.1 i = 1}
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).union
        (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const)

def insert (B : BasedSpace.{u}) : ∀ n, Cube n → B → suspended n B
  | 0, _, x => x
  | n+1, v, x => by
    rw [suspended,Function.iterate_succ_apply']
    exact suspMk _ (v 0) (insert B n (Fin.tail v) x)

abbrev space (P : Pair.{u}) := pairSpace P.sub P.closed
abbrev D (P : Pair.{u}) (n : ℕ) := negative ℂ n P.sub P.closed

/-- Identify the cube presentation with the iterated reduced suspension by
the specified map, and the triple classes via descent. -/
def Comparison (P : Pair.{u}) (n : ℕ) (e : D P n ≃ K (cube P n)) : Prop :=
  let C := cube P n
  (∀ x y, e (x+y) = RelativeKSpec.add (e x) (e y)) ∧
  ∃ (h : (space C) ≃ₜ (suspended n (space P)))
    (p : BundleKSpec.Group ℂ (suspended n (space P)) →+ BundleKSpec.Group ℂ (space C)),
    h (space C).point = (suspended n (space P)).point ∧
    (∀ v x, h (collapse C.sub C.closed (v,x)) =
      insert (space P) n v (collapse P.sub P.closed x)) ∧
    (∀ E, p (ofBundle E) = ofBundle (E.pullback ⟨h,h.continuous⟩)) ∧
    ∀ z a, e z = RelativeKSpec.mk a ↔ ∃ G r, Descends C.closed a G r ∧
      p z.val = ofBundle G - ofBundle (.trivial ℂ (space C) r)

abbrev Compare := ∀ P : Pair.{u}, ∀ n, D P n ≃ K (cube P n)
def sign (m n : ℕ) : ℤ := (-1)^(m*n)

def split (P Q : Pair.{u}) (m n : ℕ) :
    C((cube (prod P Q) (m+n)).space,(prod (cube P m) (cube Q n)).space) :=
  ⟨fun p => ((fun i => p.1 (Fin.castAdd n i),p.2.1),
    (fun i => p.1 (Fin.natAdd m i),p.2.2)), by
    exact (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
      continuous_snd.fst |>.prodMk ((continuous_pi fun _ =>
        (continuous_apply _).comp continuous_fst).prodMk continuous_snd.snd)⟩

lemma splits (P Q : Pair.{u}) (m n : ℕ) :
    Set.MapsTo (split P Q m n) (cube (prod P Q) (m+n)).sub
      (prod (cube P m) (cube Q n)).sub := by
  rintro p (⟨i,h⟩|h|h)
  · revert h
    refine Fin.addCases ?_ ?_ i
    · exact fun j h => Or.inl (Or.inl ⟨j,h⟩)
    · exact fun j h => Or.inr (Or.inl ⟨j,h⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

variable (e : Compare.{u}) (r : Pull.{u}) (b : Product.{u})

def ext (P Q : Pair.{u}) (m n : ℕ) (x : D P m) (y : D Q n) : D (prod P Q) (m+n) :=
  sign m n • (e _ _).symm (r _ _ (split P Q m n) (splits P Q m n)
    (b _ _ (e P m x) (e Q n y)))

def pull (P Q : Pair.{u}) (n : ℕ) (f : C(P.space,Q.space)) (h : Set.MapsTo f P.sub Q.sub)
    (x : D Q n) : D P n :=
  (e P n).symm (r _ _ ((ContinuousMap.id (Cube n)).prodMap f)
    (fun _ i => Or.imp id (fun j => h j) i) (e Q n x))

def reflect (P : Pair.{u}) (n : ℕ) (i : Fin n) :
    C((cube P n).space,(cube P n).space) :=
  ⟨fun p => (fun j => if j = i then unitInterval.symm (p.1 j) else p.1 j,p.2),
    (continuous_pi fun j => by
      by_cases h : j = i
      · simp only [ite_eq_left h]; exact unitInterval.continuous_symm.comp
          ((continuous_apply j).comp continuous_fst)
      · simp only [ite_eq_right h]; exact (continuous_apply j).comp continuous_fst).prodMk continuous_snd⟩

def cup (P : Pair.{u}) (m n : ℕ) (x : D P m) (y : D P n) :=
  pull e r P (prod P P) _ ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
    (fun _ h => Or.inl h) (ext e r b P P m n x y)

def absolute (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] : Pair.{u} :=
  ⟨X,∅,isClosed_empty⟩

def degCast (P : Pair.{u}) {m n : ℕ} (h : m = n) (x : D P m) : D P n := h ▸ x

structure Graded (t : Binary.{u}) : Prop where
  comparison : ∀ P n, Comparison P n (e P n)
  reflection : ∀ P n i, ∃ h, ∀ x : D P n,
    r (cube P n) (cube P n) (reflect P n i) h (e P n x) = e P n (-x)
  left : ∀ P Q m n x y z, ext e r b P Q m n (x+y) z =
    ext e r b P Q m n x z + ext e r b P Q m n y z
  right : ∀ P Q m n x y z, ext e r b P Q m n x (y+z) =
    ext e r b P Q m n x y + ext e r b P Q m n x z
  natural : ∀ P Q R S m n f h g l x y,
    ext e r b P Q m n (pull e r P R m f h x) (pull e r Q S n g l y) =
    pull e r (prod P Q) (prod R S) _ (f.prodMap g)
      (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (ext e r b R S m n x y)
  assoc : ∀ P Q R m n k x y z,
    degCast _ (Nat.add_assoc m n k) (ext e r b (prod P Q) R _ k (ext e r b P Q m n x y) z) =
    pull e r (prod (prod P Q) R) (prod P (prod Q R)) _
      ⟨fun p => (p.1.1,p.1.2,p.2),by fun_prop⟩ (fun _ i => or_assoc.mp i)
      (ext e r b P (prod Q R) m _ x (ext e r b Q R n k y z))
  swap : ∀ P Q m n x y, degCast _ (Nat.add_comm m n) (ext e r b P Q m n x y) =
    sign m n • pull e r (prod P Q) (prod Q P) _ ⟨Prod.swap,continuous_swap⟩
      (fun _ i => Or.symm i) (ext e r b Q P n m y x)
  cupAssoc : ∀ P m n k x y z,
    degCast _ (Nat.add_assoc m n k) (cup e r b P _ k (cup e r b P m n x y) z) =
      cup e r b P m _ x (cup e r b P n k y z)
  cupComm : ∀ P m n x y, degCast _ (Nat.add_comm m n) (cup e r b P m n x y) =
    sign m n • cup e r b P n m y x
  absoluteRing : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    let P := absolute X
    ∃ (a : D P 0 ≃+ K0 X) (p : BundleKSpec.Group ℂ (space P) →+ K0 X),
      (∀ E, p (ofBundle E) = ofBundle (E.pullback (collapse P.sub P.closed))) ∧
      (∀ x, a x = p x.val) ∧
      (∀ x y, a (cup e r b P 0 0 x y) = t X (a x) (a y)) ∧
      ∀ n x, degCast _ (Nat.zero_add n) (cup e r b P 0 n (a.symm (line X)) x) = x

def productsType : Prop := ∃ t : Binary.{u}, ∃ b r e, TensorRing t ∧ Laws b r ∧ Graded e r b t
end IndexGeometry.TOP05.Products
