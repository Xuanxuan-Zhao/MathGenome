import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottLoopInverse

noncomputable section
namespace IndexGeometry.TOP05.BottBinarySpec
open BottLoopInverseSpec BottSpaceSpec ThomTowerSpec
open scoped unitInterval

structure Binary (B : BU) (F : BottMaps B)
    (mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k)) where
  sum : C(B.Space × B.Space,B.Space)
  left : C(I × B.Space,B.Space)
  right : C(I × B.Space,B.Space)
  units : (∀ z, left (0,z) = sum (B.pt,z) ∧ right (0,z) = sum (z,B.pt) ∧
    left (1,z) = z ∧ right (1,z) = z) ∧ ∀ t, left (t,B.pt) = B.pt ∧ right (t,B.pt) = B.pt
  H : ∀ k : ℕ, C(I × Loops k × Loops k,B.Space)
  product : ∀ k a b, H k (0,a,b) = sum (F.map k a,F.map k b) ∧
    H k (1,a,b) = F.map k (mul k (a,b))
  traces : ∀ k a t, H k (t,Path.refl _,a) = left (t,F.map k a) ∧
    H k (t,a,Path.refl _) = right (t,F.map k a)
  coherent : ∀ k a b c d, Pad (k := k) a c → Pad b d → ∀ t,
    H (k+1) (t,c,d) = H k (t,a,b)

def existence : Prop := Premises (∀ (B : BU) (F : BottMaps B)
    (U : StageUnion) (L : U.S → B.Space),
    (∀ k a, L (U.j k a) = F.map k a) → Inverse B U L →
    ∀ mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k),
    (∀ k a b, Product a b (mul k (a,b))) →
    (∀ k a, mul k (Path.refl _,a) = a ∧ mul k (a,Path.refl _) = a) →
    (∀ k a b c, mul k (mul k (a,b),c) = mul k (a,mul k (b,c))) →
    (∀ k a b, U.i k (mul k (a,b)) = mul (k+1) (U.i k a,U.i k b)) →
    Nonempty (Binary B F mul))

end IndexGeometry.TOP05.BottBinarySpec
