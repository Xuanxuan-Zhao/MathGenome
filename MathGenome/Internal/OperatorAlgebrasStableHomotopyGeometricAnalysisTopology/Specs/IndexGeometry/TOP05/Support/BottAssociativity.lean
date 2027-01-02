import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottBinary

noncomputable section
namespace IndexGeometry.TOP05.BottAssociativitySpec
open BottBinarySpec BottLoopInverseSpec BottSpaceSpec ThomTowerSpec
open scoped unitInterval

structure Ternary (B : BU) (F : BottMaps B)
    (mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k)) (A : Binary B F mul) where
  associator : C(I × B.Space × B.Space × B.Space,B.Space)
  assoc : (∀ x y z, associator (0,x,y,z) = A.sum (A.sum (x,y),z) ∧
    associator (1,x,y,z) = A.sum (x,A.sum (y,z))) ∧ ∀ t, associator (t,B.pt,B.pt,B.pt) = B.pt
  fill : ∀ k : ℕ, Bool → C(I × I × Loops k × Loops k × Loops k,B.Space)
  faces : ∀ k a b c t,
    fill k false (t,0,a,b,c) = associator (t,F.map k a,F.map k b,F.map k c) ∧
    fill k false (0,t,a,b,c) = A.sum (A.H k (t,a,b),F.map k c) ∧
    fill k false (1,t,a,b,c) = A.sum (F.map k a,A.H k (t,b,c)) ∧
    fill k false (t,1,a,b,c) = fill k true (t,0,a,b,c) ∧
    fill k true (0,t,a,b,c) = A.H k (t,mul k (a,b),c) ∧
    fill k true (1,t,a,b,c) = A.H k (t,a,mul k (b,c)) ∧
    fill k true (t,1,a,b,c) = F.map k (mul k (mul k (a,b),c))
  fillStable : ∀ k a b c d e f, Pad (k := k) a d → Pad b e → Pad c f → ∀ i t u,
    fill (k+1) i (t,u,d,e,f) = fill k i (t,u,a,b,c)

def existence : Prop := Premises (∀ (B : BU) (F : BottMaps B)
    (U : StageUnion) (L : U.S → B.Space),
    (∀ k a, L (U.j k a) = F.map k a) → Inverse B U L →
    ∀ mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k),
    (∀ k a b, Product a b (mul k (a,b))) →
    (∀ k a, mul k (Path.refl _,a) = a ∧ mul k (a,Path.refl _) = a) →
    (∀ k a b c, mul k (mul k (a,b),c) = mul k (a,mul k (b,c))) →
    (∀ k a b, U.i k (mul k (a,b)) = mul (k+1) (U.i k a,U.i k b)) →
    ∀ A : Binary B F mul, Nonempty (Ternary B F mul A))

end IndexGeometry.TOP05.BottAssociativitySpec
