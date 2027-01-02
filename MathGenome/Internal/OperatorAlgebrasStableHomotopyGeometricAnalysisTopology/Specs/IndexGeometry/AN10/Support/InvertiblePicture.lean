import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Groups

noncomputable section
namespace IndexGeometry.AN10.InvertiblePicture.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec
universe u

abbrev Pred (C : Type u) := ∀ {n : ℕ}, Mat C n → Prop

def Stable {C : Type u} [CStarAlgebra C] (P : Pred C)
    {m n : ℕ} (x : Mat C m) (y : Mat C n) : Prop :=
  ∃ (N : ℕ) (h : m ≤ N) (k : n ≤ N),
    PathIn (@P N) (identityPad C h x) (identityPad C k y)

structure Picture (A C : Type u) [NonUnitalCStarAlgebra A] [CStarAlgebra C]
    (L : UnitaryLaws A) (P : Pred C) where
  cls : ∀ {n} (x : Mat C n), P x → K1 A
  onto : ∀ a, ∃ (n : ℕ) (x : Mat C n) (h : P x), cls x h = a
  eq_iff : ∀ {m n} {x : Mat C m} {y : Mat C n} (h : P x) (k : P y),
    cls x h = cls y k ↔ Stable P x y
  sum : ∀ {m n} {x : Mat C m} {y : Mat C n} (h : P x) (k : P y),
    letI := L.group
    ∃ b : P (blockSum x y), cls _ b = cls x h + cls y k
  prod : ∀ {n} {x y : Mat C n} (h : P x) (k : P y),
    letI := L.group
    ∃ b : P (x*y), cls _ b = cls x h + cls y k

def relative : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (L : UnitaryLaws A),
  ∃ F : Picture A (ForcedUnitization A) L (RelativeInvertible A),
    ∀ {n} {x : AugMat A n} (h : RelativeUnitary A x) (k : RelativeInvertible A x),
      F.cls x k = Quot.mk (StableUnitaryPath A) ⟨n,x,h⟩

def ordinary : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (L : UnitaryLaws A),
  ∃ (F : Picture A A L (fun x => x ∈ unitary _))
    (G : Picture A A L (fun x => IsUnit x)),
    ∀ {n} {x : AugMat A n} (h : RelativeUnitary A x),
      let y := amplify (fun a : ForcedUnitization A => a.snd + a.fst • (1 : A)) x
      ∃ (b : y ∈ unitary _) (c : IsUnit y),
        F.cls y b = Quot.mk (StableUnitaryPath A) ⟨n,x,h⟩ ∧ G.cls y c = F.cls y b

end IndexGeometry.AN10.InvertiblePicture.Spec
