import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullRound

noncomputable section
namespace IndexGeometry.TOP08.OddNullExtensionSpec
open GEO12 Geometry FramedSumSpec OddNullTraceSpec OddNullRoundSpec
variable {P : Space} {n : ℕ} {Y : Type} [TopologicalSpace Y]

def Bounds (S : FramedSumSpec.Sphere P) (u : C(P,Y)) : Prop :=
  ∃ g : C(Disk P.dim,Y), ∀ x, g (S.rim x) = u x

def Cut (S : FramedSumSpec.Sphere P) (u l r : C(P,Y)) : Prop :=
  ∃ f g : C(Disk P.dim,Disk P.dim),
    (∀ y i, (f y).val i = if i = 0 then (y.val i + -1)/2 else y.val i) ∧
    (∀ y i, (g y).val i = if i = 0 then (y.val i + 1)/2 else y.val i) ∧
    (∀ x y, f (S.rim x) = S.rim y → l x = u y) ∧
    (∀ x y, g (S.rim x) = S.rim y → r x = u y) ∧
    ∀ x y, f (S.rim x) = g (S.rim y) → l x = r y

/-- Data on the disks and cylinders in a chain of binary cuts. The
leaf predicate records exactly which parametrized maps are prescribed. -/
def Cuts (S : FramedSumSpec.Sphere P) (leaf : Fin n → C(P,Y) → Prop) :
    List (Fin n) → C(P,Y) → Prop
  | [],u => Bounds S u
  | i :: w,u => ∃ z l r v : C(P,Y), u.Homotopic z ∧ Cut S z l r ∧
      l.Homotopic v ∧ leaf i v ∧ Cuts S leaf w r

def marking (F : Family) (m : Round F) (i : Fin F.n) : C(F.S,m.T) :=
  ⟨m.j.incl ∘ F.e i, m.j.embedding.2.continuous.comp (F.emb i).2.continuous⟩

def conclusion : Prop :=
  ∀ (F : Family) (m : Round F) (Y : Type) [TopologicalSpace Y]
    (leaf : Fin F.n → C(F.S,Y) → Prop) (u : C(F.S,Y)),
    Bounds F.sphere u → Cuts F.sphere leaf (List.finRange F.n) u →
    ∃ v : C(m.T,Y), ∀ i, leaf i (v.comp (marking F m i))

end IndexGeometry.TOP08.OddNullExtensionSpec
