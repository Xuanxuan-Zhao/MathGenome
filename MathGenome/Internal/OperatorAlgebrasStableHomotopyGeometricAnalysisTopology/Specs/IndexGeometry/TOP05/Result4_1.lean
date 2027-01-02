import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.NormalTransport

noncomputable section
open IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP05.Result41Spec
universe u v w z
variable {g : StructureGroup} {n m : ℕ}
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Classes (g : StructureGroup) (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  Quot (Bordant (g := g) (n := n) (X := X))

def cls (A : Cycle g n X) : Classes g n X := Quot.mk _ A

def relabel (f : C(X,Y)) (A : Cycle g n X) : Cycle g n Y :=
  { A with label := f.comp A.label }

def Adds (a : Classes g n X → Classes g n X → Classes g n X) : Prop :=
  ∀ A B C, Union A B C → a (cls A) (cls B) = cls C

def Pushes (f : C(X,Y)) (p : Classes g n X → Classes g n Y) : Prop :=
  ∀ A, p (cls A) = cls (relabel f A)

def Crosses (c : Classes g n X → Classes g m Y → Classes g (n+m) (X × Y)) : Prop :=
  ∀ A B C, Product A B C → c (cls A) (cls B) = cls C

def groupLaw : Prop :=
  ∀ (g : StructureGroup) (n : ℕ) (X : Type u) [TopologicalSpace X],
    (∀ A B : Cycle g n X, cls A = cls B ↔ Bordant A B) ∧
    (∃ Z : Cycle g n X, BordismSpec.Empty Z) ∧
    (∀ A B : Cycle g n X, ∃ C, Union A B C) ∧
    ∃ G : AddCommGroup (Classes g n X),
      letI := G
      Adds (g := g) (n := n) (X := X) (· + ·) ∧
      ∀ Z : Cycle g n X, BordismSpec.Empty Z → cls Z = 0

def functorLaw : Prop :=
  ∀ (g : StructureGroup) (n : ℕ) {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)),
    ∃ p : Classes g n X → Classes g n Y, Pushes f p ∧
      ∀ a b, Adds a → Adds b → ∀ x y, p (a x y) = b (p x) (p y)

def evenStages : Prop :=
  ∀ {g n} {X : Type u} [TopologicalSpace X] (A : Cycle g n X) (k : ℕ),
    ∃ B, Stabilizes A B ∧ k ≤ B.r ∧ Even B.r ∧
      ∀ m : ℕ, (-1 : ℤ) ^ (B.r * m) = 1

def productLaw : Prop :=
  ∀ (g : StructureGroup) (n m : ℕ) (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y],
    (∀ (A : Cycle g n X) (B : Cycle g m Y), ∃ C, Product A B C) ∧
    ∃ c : Classes g n X → Classes g m Y → Classes g (n+m) (X × Y),
      Crosses c ∧ ∀ a b d, Adds a → Adds b → Adds d →
        (∀ x y t, c (a x y) t = d (c x t) (c y t)) ∧
        (∀ x y t, c x (b y t) = d (c x y) (c x t))

def natural : Prop :=
  ∀ {g n m} {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T]
    (f : C(X,S)) (h : C(Y,T))
    (c : Classes g n X → Classes g m Y → Classes g (n+m) (X × Y))
    (d : Classes g n S → Classes g m T → Classes g (n+m) (S × T))
    p q r, Crosses c → Crosses d → Pushes f p → Pushes h q →
    Pushes (f.prodMap h) r → ∀ x y, r (c x y) = d (p x) (q y)

end IndexGeometry.TOP05.Result41Spec
