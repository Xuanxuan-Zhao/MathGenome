import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
open scoped unitInterval
open P202.Topology.MappingCylinder P202Specs.SingularChains
open JointTopology.Homotopy.HCover.Spec
namespace IndexGeometry.TOP08.ThickFibre
open DualCells ThickCap LocalSpec ContinuousMap

/-- E₂ coordinates. Page t+2 is Z t / B t. The graph of a
differential contains all representatives of each output class. -/
structure Comparison (k : ℕ) where
  E : ℕ → ℕ → Ab.{0}
  H : ℕ → Ab.{0}
  T : ℕ → Ab.{0}
  Z : ∀ t p q : ℕ, AddSubgroup (E p q)
  B : ∀ t p q : ℕ, AddSubgroup (E p q)
  start : ∀ p q, Z 0 p q = ⊤ ∧ B 0 p q = ⊥
  nested : ∀ t p q, Z (t+1) p q ≤ Z t p q ∧ B t p q ≤ B (t+1) p q ∧ B t p q ≤ Z t p q
  left : ∀ t p q, p < t+2 → Z (t+1) p q = Z t p q
  low : ∀ t p q, q < t+1 → B (t+1) p q = B t p q
  d : ∀ t p q a b : ℕ, p = a+t+2 → b = q+t+1 → AddSubgroup (E p q × E a b)
  graph : ∀ t p q a b h l,
    (∀ x, (∃ y, (x,y) ∈ d t p q a b h l) ↔ x ∈ Z t p q) ∧
    (∀ y, (∃ x, (x,y) ∈ d t p q a b h l) ↔ y ∈ B (t+1) a b) ∧
    (∀ x, (x,0) ∈ d t p q a b h l ↔ x ∈ Z (t+1) p q) ∧
    (∀ y, (0,y) ∈ d t p q a b h l ↔ y ∈ B t a b)
  /-- F n p contains the first p columns in total degree n. -/
  F : ∀ n : ℕ, ℕ → AddSubgroup (H n)
  beginF : ∀ n, F n 0 = ⊥
  endF : ∀ n, F n (n+1) = ⊤
  inc : ∀ n p, F n p ≤ F n (p+1)
  gr : ∀ p q : ℕ, AddSubgroup (E p q × H (p+q))
  limit : ∀ p q,
    (∀ x, (∃ y, (x,y) ∈ gr p q) ↔ ∀ t, x ∈ Z t p q) ∧
    (∀ y, (∃ x, (x,y) ∈ gr p q) ↔ y ∈ F (p+q) (p+1)) ∧
    (∀ x, (x,0) ∈ gr p q ↔ ∃ t, x ∈ B t p q) ∧
    (∀ y, (0,y) ∈ gr p q ↔ y ∈ F (p+q) p)
  rowZero : ∀ q, (∀ x : E 0 q, x = 0) → ∀ p, ∀ x : E p q, x = 0
  aug : T 0 ≃+ ℤ
  cap : ∀ p : ℕ, H (p+k) →+ T p
  layer : ∀ p : ℕ, E p k →+ T p
  coeff : Function.Bijective (layer 0) → ∀ p, Function.Bijective (layer p)
  filtered : ∀ p y, y ∈ F (p+k) p → cap p y = 0
  agrees : ∀ p x y, (x,y) ∈ gr p k → layer p x = cap p y
  kills : ∀ p t, B t p k ≤ (layer p).ker

variable {k : ℕ} (D : Comparison k)

def TotalIso : Prop :=
  (∀ n < k, ∀ x : D.H n, x = 0) ∧ ∀ p, Function.Bijective (D.cap p)

def Collapse : Prop :=
  (∀ q, q ≠ k → ∀ p, ∀ x : D.E p q, x = 0) ∧
  Function.Bijective (D.layer 0) ∧
  (∀ t p, D.Z t p k = ⊤ ∧ D.B t p k = ⊥) ∧
  ∀ t p q a b h l x y, (x,y) ∈ D.d t p q a b h l → y = 0

def comparisonTheorem : Prop := ∀ k (S : Comparison k), TotalIso S → Collapse S

variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
abbrev Paths (f : C(N,X)) := {z : N × C(I,X) // z.2 0 = f z.1}
def finish (f : C(N,X)) : C(Paths f,X) :=
  ⟨fun z => z.val.2 1, (continuous_eval_const _).comp continuous_subtype_val.snd⟩
def restrict (f : C(N,X)) (A : Set N) : C(A,X) :=
  f.comp ⟨Subtype.val,continuous_subtype_val⟩
abbrev Fibre (f : C(N,X)) (b : X) := {z : Paths f // finish f z = b}
abbrev pointMap (Y : Type) [TopologicalSpace Y] : C(Y,Unit) := .const _ ()
abbrev Cone (Y : Type) [TopologicalSpace Y] := Space (pointMap Y)
abbrev rim (Y : Type) [TopologicalSpace Y] := Set.range (bottom (pointMap Y))

/-- Homology presentation by a map on cycles, additive on that domain. -/
def Presents {C G : Type} [AddCommGroup C] [AddCommGroup G]
    (cy bd : C → Prop) (π : C → G) : Prop :=
  (∀ x y, cy x → cy y → π (x+y) = π x + π y) ∧
  (∀ x, cy x → (π x = 0 ↔ bd x)) ∧ ∀ g, ∃ x, cy x ∧ π x = g

abbrev ChainsAt (X : Type) [TopologicalSpace X] (G : Type) [AddCommGroup G] (p : ℕ) :=
  S X p →₀ G

def diff {G : Type} [AddCommGroup G] {p : ℕ} (z : ChainsAt X G (p+1)) :
    ChainsAt X G p :=
  z.sum fun s m => ∑ i : Fin (p+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) m

def cyc {G : Type} [AddCommGroup G] : ∀ {p}, ChainsAt X G p → Prop
  | 0, _ => True
  | _+1, z => diff z = 0

def bnd {G : Type} [AddCommGroup G] {p} (z : ChainsAt X G p) := ∃ w, diff w = z

def reduced : ∀ {p}, ZChain X p → Prop
  | 0, z => z.sum (fun _ m => m) = 0
  | _+1, z => relCycle ∅ z

variable (f : C(N,X)) (A : Set N) (b : X)
abbrev BoundaryFibre := Fibre (restrict f A) b
abbrev Disk := Cone (BoundaryFibre f A b)

def forget : C(Fibre f b,N) :=
  ⟨fun z => z.val.val.1, continuous_subtype_val.subtype_val.fst⟩

/-- Extend the inclusion of the boundary path fibre into the
contractible path fibre of the equivalence. -/
def Extends (j : C(Disk f A b,Fibre f b)) : Prop :=
  ∀ a, (j (bottom (pointMap _) a)).val.val =
    (a.val.val.1.val, a.val.val.2)

def fibreValue (U : Co (integers N) k) (j : C(Disk f A b,Fibre f b))
    (z : ZChain (Disk f A b) k) : ℤ :=
  z.sum fun s m => m * U (mapped ((forget f b).comp j) s)

def includeChain (j : C(Disk f A b,Fibre f b)) {q : ℕ}
    (z : ZChain (Disk f A b) q) : Cn (pull f (regular b)) q :=
  z.sum fun s m =>
    let a := j (pt s)
    let γ : Path (f (a.val.val.1)) b := ⟨a.val.val.2,a.val.property,a.property⟩
    incl (pull f (regular b)) (mapped ((forget f b).comp j) s)
      (Finsupp.single (Path.Homotopic.Quotient.mk γ.symm) m)

structure Realizes (U : Co (integers N) k) (j : C(Disk f A b,Fibre f b))
    (S : Comparison k) where
  fibre : ∀ q, ZChain (Disk f A b) q → S.E 0 q
  pair : ∀ q, Presents (relCycle (rim (BoundaryFibre f A b)))
    (relZero (rim (BoundaryFibre f A b))) (fibre q)
  red : ∀ q, ZChain (BoundaryFibre f A b) q → S.E 0 (q+1)
  suspension : ∀ q, Presents reduced (relZero ∅) (red q)
  total : ∀ n, Cn (pull f (regular b)) n → S.H n
  abuts : ∀ n, Presents (cycle (pull f (regular b)) A) (bounds (pull f (regular b)) A) (total n)
  target : ∀ p, Cn (regular b) p → S.T p
  shifted : ∀ p, Presents (cycle (regular b) ∅) (bounds (regular b) ∅) (target p)
  base : ∀ p, ZChain (Total b) p → S.T p
  upstairs : ∀ p, Presents (relCycle ∅) (relZero ∅) (base p)
  augmentation : ∀ z, S.aug (base 0 z) = z.sum (fun _ m => m)
  second : ∀ p q, ChainsAt (Total b) (S.E 0 q) p → S.E p q
  page : ∀ p q, Presents cyc bnd (second p q)
  edge : ∀ q z, relCycle (rim (BoundaryFibre f A b)) z →
    cycle (pull f (regular b)) A (includeChain f A b j z) ∧
    (fibre q z, total (0+q) (includeChain f A b j (cast
      (congrArg (ZChain (Disk f A b)) (Nat.zero_add q).symm) z))) ∈ S.gr 0 q
  evaluate : ∀ z, relCycle (rim (BoundaryFibre f A b)) z →
    S.aug (S.layer 0 (fibre k z)) = fibreValue f A b U j z
  product : ∀ p z, cyc z → S.layer p (second p k z) =
    base p (z.sum fun s m => Finsupp.single s
      ((-1 : ℤ)^(p*k) * S.aug (S.layer 0 m)))
  compare : ∀ p z, cycle (pull f (regular b)) A z →
    S.cap p (total (p+k) z) =
      target p (project f (regular b) (Nat.add_comm k p) U z)

open P202.Cellular
def statement : Prop :=
  ∀ {N X : Type} [TopologicalSpace N] [TopologicalSpace X] [CWStructure X]
    [ConnectedSpace X], Finite (Σ i, Cell X i) →
    ∀ (r : HomotopyEquiv N X) (A : Set N) (b : X) (k : ℕ)
      (U : Co (integers N) k), cocycle (integers N) A U →
    shiftedIso r.toFun A U (regular b) →
    ThomFamily.Fibration (A := TopCat.of (Paths (restrict r.toFun A)))
      (X := TopCat.of X) (finish (restrict r.toFun A)) ∧
    ∃ (j : C(Disk r.toFun A b,Fibre r.toFun b)) (S : Comparison k),
      Extends r.toFun A b j ∧ Nonempty (Realizes r.toFun A b U j S) ∧ TotalIso S ∧ Collapse S

end IndexGeometry.TOP08.ThickFibre
