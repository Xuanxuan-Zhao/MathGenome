import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Incidence

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open P202.Cellular P202Specs.SingularChains
namespace IndexGeometry.TOP05.OrientedThomContinuitySpec
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec OrientedBasisSpec
open Cohomology ExactSpec IncidenceSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev Plus (X : TopCat.{0}) := IsObject (Spaces.plus X)
abbrev obj {X : TopCat.{0}} (h : Plus X) : CW.{0} := ⟨_,h⟩
abbrev send (U : Homology.Theory.{0}) (n : ℤ) {X Y : TopCat.{0}}
    (a : Plus X) (b : Plus Y) (f : C(X,Y)) :=
  U.push n (X := obj a) (Y := obj b) (TheoriesSpec.plusMap (A := X) (X := Y) f)

abbrev pointSpace := TopCat.of (PUnit : Type)

def ContinuousPlus (U : Homology.Theory.{0}) : Prop :=
  ∀ (X : TopCat.{0}) (Y : ℕ → TopCat.{0}) (a : Plus X) (b : ∀ i, Plus (Y i))
    (f : ∀ i, C(Y i,X)) (g : ∀ i j, i ≤ j → C(Y i,Y j)),
    (∀ i, Topology.IsClosedEmbedding (f i)) →
    (∀ i j h, (f j).comp (g i j h) = f i) →
    (∀ x, ∃ i, x ∈ Set.range (f i)) →
    (∀ s : Set X, (∀ i, IsClosed (f i ⁻¹' s)) → IsClosed s) →
    ∀ n : ℤ, (∀ x : U.H n (obj a), ∃ i y, send U n (b i) a (f i) y = x) ∧
    ∀ i x, send U n (b i) a (f i) x = 0 →
      ∃ j h, send U n (b i) (b j) (g i j h) x = 0

abbrev shift (i : ℕ) (n : ℤ) := n + 2 * (i : ℤ)

def ReducedComparison (A : Utower) (i : ℕ) (U : Homology.Theory.{0})
    (V : ℤ → Type) [∀ n, AddCommGroup (V n)]
    {a : Plus (T A i)} (l : ∀ n, U.H (shift i n) (obj a) →+ V n) : Prop :=
  0 < i ∧ ∀ n, Function.Surjective (l n) ∧ ∀ (p : Plus pointSpace) (z : T A i),
    (l n).ker = (send U (shift i n) p a (ContinuousMap.const _ z)).range

def GeometricColumn (A : Utower) (i k : ℕ) (U : Homology.Theory.{0})
    (V : ℤ → Type) [∀ n, AddCommGroup (V n)]
    {a : Plus (T A i)} (l : ∀ n, U.H (shift i n) (obj a) →+ V n)
    (n : ℤ) (C : Type) [AddCommGroup C] (u : C →+ V n) (v : ThomHomologySpec.B A i k) : Prop :=
  let s := deg i k
  ∃ (J : FinCW.{0}) (G : Geometry J) (dim : ∀ x, x ∈ sk J s),
    IsEmpty (Cell J.X (s-1)) ∧ IsEmpty (Cell J.X (s+1)) ∧
    ∃ (e : ℤ ≃+ HZ (TopCat.of J.X) s) (f : C(J.X,T A i)),
      (homologyFunctor ℤ ℤ (s : ℤ)).map (TopCat.ofHom f) (e 1) = v ∧
      ∃ (y : C → U.H (shift i n) (obj G.whole))
        (w : C ≃+ U.H (shift i n) (G.L s).obj),
      (∀ x, l n (send U (shift i n) G.whole a f (y x)) = u x) ∧
      let j : C(J.X,↥(sk J s)) := ⟨fun x => ⟨x,dim x⟩,continuous_id.subtype_mk _⟩
      ∀ x, U.push (shift i n) (X := obj G.whole) (Y := (G.L s).obj)
        ((G.L s).q.comp (TheoriesSpec.plusMap (A := TopCat.of J.X)
          (X := TopCat.of ↥(sk J s)) j)) (y x) = w x

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

def Represented (B : Presentation) (G : Grading) (E : H) (U : Homology.Theory.{0}) : Prop :=
  let F := fun n => B.res.inverse ⋙ tensorLeft E ⋙ G.pi n
  ∃ t : ∀ n K, U.H n K ≃+ (F n).obj (L.obj (Sequential.suspensionSpectrumOf (space K))),
    ∀ n {K J : CW.{0}} (f : BasedMap K.val J.val) x,
      t n J (U.push n f x) = (F n).map (induced f) (t n K x)
end

def calculation : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading), B.coherent → ∀ E : H,
    ∃ U : Homology.Theory.{0}, Represented B G E U ∧ ContinuousPlus U ∧
      ∀ (j : ℤ) (p : Plus pointSpace), Nonempty (U.H j (obj p) ≃+ pi G E j)

end IndexGeometry.TOP05.OrientedThomContinuitySpec
