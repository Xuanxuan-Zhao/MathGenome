import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnFrames

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesWeights
open TriangleSpec JamesSplittingSpec JamesWeightsSpec
set_option backward.isDefEq.respectTransparency false
namespace Columns
/- Words record nonempty columns. The letter a stands for a+1 particles.
A cochain assigns a coefficient to each word. -/
abbrev Co (R : Type) := List ℕ → R
variable {R : Type} [CommRing R]
def pre (a : ℕ) (f : Co R) : Co R := fun l => f (a::l)

def bin (a b : ℕ) : R := (Nat.choose (a+1+(b+1)) (a+1) : R)

def merge (a : ℕ) (f : Co R) : Co R
  | [] => 0
  | b::l => bin a b * f ((a+b+1)::l)

def d (f : Co R) : Co R
  | [] => 0
  | a::l => merge a f l - d (pre a f) l
variable {n i : ℕ} {relat : Bool}
abbrev Grid (R : Type) (n : ℕ) (relat : Bool) (i : ℕ) := Index n relat i → R

def extend (x : Grid R n relat i) : Co R := by
  classical
  exact fun w => if h : wt w = n ∧ w.length + i = n ∧ (relat = true → ∀ l, w ≠ 0 :: l)
    then x ⟨w,h⟩ else 0

open Classical
open JointGeometry.StableModels.SuspensionGeometry.Specs
attribute [local instance] Fintype.ofFinite

def coefficient {b : Bool} (x : Index n b (i+1)) (y : Index n b i) : ℤ :=
  d (extend (fun t : Index n b (i+1) => if x = t then (1 : ℤ) else 0)) y.val

def delta {r : ℕ} {b : Bool} (c : ∀ j, IsCGWH (Stage n r b j))
    (T : CatSp ≌ CatSp) (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor) (j : ℕ) :
    B c (j+1) ⟶ T.functor.obj (B c j) :=
  (L.map (convenientBoundary (u c (j+1))) ≫ α.hom.app _) ≫
    T.functor.map (L.map (convenientCofiberInclusion (u c j)))

def incidenceStatement : Prop :=
  ∀ [Preadditive CatSp] (m : ℕ), 1 ≤ m → let r := 2*m-1
    ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n →
      IsCGWH (power n r) → ∀ (c : ∀ j, IsCGWH (Stage n r b j))
        (T : CatSp ≌ CatSp) (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor),
      ∃ (S : CatSp) (g : ∀ j, Index n b j → (iter T S j ⟶ B c j)),
        (∀ j, Nonempty (IsColimit (Cofan.mk (B c j) (g j)))) ∧
        ∀ j (x : Index n b (j+1)), g (j+1) x ≫ delta c T α j =
          ∑ y : Index n b j, coefficient x y • T.functor.map (g j y)

end Columns
end IndexGeometry.TOP05.JamesWeights
