import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesFiltrationSpec
open TriangleSpec JamesSplittingSpec Sequential

abbrev Obj := Spaces.Objects.{0}
abbrev stage (A : Obj) := L.obj (suspensionSpectrumOf A)
abbrev arrow (A B : Obj) (i : BasedMap A.val B.val) :=
  freeMap (X := A) (Y := B) i

def diagram (A : ℕ → Obj) (i : ∀ n, BasedMap (A n).val (A (n+1)).val) :=
  Functor.ofSequence (X := fun n => suspensionSpectrumOf (A n))
    (fun n => arrow (A n) (A (n+1)) (i n))

def HEP (X Y : Obj) (i : BasedMap X.val Y.val) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (f : C(Y.val,Z)) (g : C(I × X.val,Z)),
    (∀ x, g (0,x) = f (i x)) →
    ∃ H : C(I × Y.val,Z), (∀ x, H (0,x) = f x) ∧ (∀ t x, H (t,i x) = g (t,x))

def result : Prop :=
  ∀ [p : Preadditive CatSp] (A B : ℕ → Obj) (U : Obj)
    (i : ∀ n, BasedMap (A n).val (A (n+1)).val)
    (j : ∀ n, BasedMap (A n).val U.val)
    (Q : ∀ n, stage (A (n+1)) ⟶ stage (B n)),
    (∀ n, IsClosedEmbedding (i n).hom) →
    (∀ n, IsClosedEmbedding (j n).hom) →
    (∀ n x, j (n+1) (i n x) = j n x) →
    Subsingleton (A 0).val →
    (∀ x : U.val, ∃ n, x ∈ Set.range (j n).hom) →
    (∀ s : Set U.val, (∀ n, IsClosed ((j n).hom ⁻¹' s)) → IsClosed s) →
    (∀ n, HEP (A n) (A (n+1)) (i n)) →
    (∀ n (b : stage (A (n+1)) ⟶ stage (A n)),
      L.map (arrow (A n) (A (n+1)) (i n)) ≫ b = 𝟙 _ →
      ∃ s, s ≫ Q n = 𝟙 _ ∧ s ≫ b = 0 ∧
        b ≫ L.map (arrow (A n) (A (n+1)) (i n)) + Q n ≫ s = 𝟙 _) →
    (∀ n N (h : n+1 ≤ N), ∃ q : stage (A N) ⟶ stage (B n),
      L.map ((diagram A i).map (homOfLE h)) ≫ q = Q n) →
    ∃ a : ∀ n, stage (B n) ⟶ stage U, Nonempty (IsColimit (Cofan.mk _ a))

end IndexGeometry.TOP05.JamesFiltrationSpec
