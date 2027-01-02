import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottSpace

noncomputable section
namespace IndexGeometry.TOP05.BottLoopInverseSpec
open BottSpaceSpec ThomTowerSpec
open scoped unitInterval

structure StageUnion where
  S : Type
  e : S
  j : ∀ k, Loops k → S
  inj : ∀ k, Function.Injective (j k)
  cover : ∀ x, ∃ k a, j k a = x
  unit : ∀ k, j k (Path.refl _) = e
  i : ∀ k, C(Loops k, Loops (k+1))
  standard : ∀ k a, Pad a (i k a)
  compat : ∀ k a, j (k+1) (i k a) = j k a

def Admissible (U : StageUnion) {X : Type} [TopologicalSpace X] (f : X → U.S) : Prop :=
  ∀ {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (p : C(K,X)),
    ∃ n, ∃ q : C(K,Loops n), ∀ x, U.j n (q x) = f (p x)

structure Inverse (B : BU) (U : StageUnion) (L : U.S → B.Space) where
  g : B.Space → U.S
  point : g B.pt = U.e
  adm : Admissible U g
  H : C(I × B.Space,B.Space)
  start : ∀ x, H (0,x) = L (g x)
  finish : ∀ x, H (1,x) = x
  fixed : ∀ t, H (t,B.pt) = B.pt
  D : I × U.S → U.S
  stages : ∀ k, Admissible U (fun z : I × Loops k => D (z.1,U.j k z.2))
  left : ∀ x, D (0,x) = g (L x)
  right : ∀ x, D (1,x) = x
  based : ∀ t, D (t,U.e) = U.e

def existence : Prop := Premises (∀ (B : BU) (F : BottMaps B), Weak B F →
  ∀ (U : StageUnion) (L : U.S → B.Space),
    (∀ k a, L (U.j k a) = F.map k a) → Nonempty (Inverse B U L))

end IndexGeometry.TOP05.BottLoopInverseSpec
