import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

noncomputable section
open CategoryTheory Opposite JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped Simplicial
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
namespace IndexGeometry.TOP05.SymmetricSpec
open OrthogonalSpec ConvolutionSpec ConfigurationSpec PermutationSpec

abbrev Sim := SimSpec.{0}

def app {X Y : Sim} (f : X ⟶ Y) (n : ℕ) (q : Deg) :=
  ((show Hom X Y from f).app n).app q

/-- The underlying sequential realization, specified on simplices, including
the suspension coordinate and its position in the structure map. -/
def realizesLevels (F : Sim ⥤ Seq.{0}) : Prop :=
  ∃ e : ∀ (X : Sim) n, SSet.toTop.obj (X.level n).obj ≃ₜ (F.obj X).obj.stage n,
    (∀ X n, e X n (vertex ((X.level n).pt (op ⦋0⦌))) = ((F.obj X).obj.stage n).point) ∧
    (∀ X n q (x : (X.level n).obj.obj q) (t : D q) (s : Edge q),
      asPath (adjoint ((F.obj X).obj.structureMap n) (e X n (realizationChart x t))) (time s t) =
        e X (n+1) (realizationChart (X.act ⟨_,.susp s⟩ x) t)) ∧
    ∀ X Y (f : X ⟶ Y) n q (x : (X.level n).obj.obj q) (t : D q),
      (F.map f).hom.level n (e X n (realizationChart x t)) =
        e Y n (realizationChart (app f n q x) t)

def positive (X : Sim) : Prop :=
  (∀ n, SSet.KanComplex (X.level n).obj) ∧
  ∀ n, 0 < n → ∃ (L : SSet.{0}) (e : ∀ p, L.obj p ≃ LoopSimplex (X.level (n+1)) p)
    (a : (X.level n).obj ⟶ L), weak a ∧
    (∀ p q (f : p ⟶ q) x r g s, (e q (L.map f x)).eval r g s =
      (e p x).eval r (f ≫ g) s) ∧
    ∀ p x q f s, (e p (a.app p x)).eval q f s =
      X.act ⟨_, .susp s⟩ ((X.level n).obj.map f x)

abbrev piF (F : Sim ⥤ Seq.{0}) (j : ℤ) := F ⋙ Sequential.stableGroupFunctor j

/-- Compare on the entire smash of level-cofibrant replacements. The
derived multiplication is computed by prolonging those inputs, taking
their orthogonal Day product and applying the two adjoints and ku product.
The equality thus tests all stable classes, including external products
of sphere representatives in any two degrees. -/
def multiplicative (F : Sim ⥤ Seq.{0}) (A : Sp.{0}) (r : OrthRing A)
    (s : SymRing (U.obj A)) (Z : Sim) (i : U.obj A ⟶ Z) : Prop :=
  ∃ (P : Sim ⥤ Sp.{0}) (adj : P ⊣ U) (C : Sim) (c : C ⟶ U.obj A)
    (T : Sim) (p : ProductMap C C T) (m : T ⟶ U.obj A)
    (d : Day (P.obj C) (P.obj C) (P.obj T)) (b : P.obj T ⟶ A),
    cofibrant C ∧ PermutationSpec.trivial c ∧ levelWeak c ∧
    universalPair p ∧ cofibrant T ∧ stable (adj.unit.app T) ∧
    stable (adj.unit.app C) ∧
    (∃ O, Nonempty (Limits.IsInitial O) ∧ ∃ j : O ⟶ P.obj C, LevelSpec.cof LevelSpec.orth j) ∧
    W ((adj.homEquiv C A).symm c) ∧
    (∀ q a k x y, app m (a+k) q (p.pair q a k x y) =
      s.pair q a k (app c a q x) (app c k q y)) ∧
    (∀ q a k x y t, ev (A := (P.obj T).val.level (a+k))
        (app (adj.unit.app T) (a+k) q (p.pair q a k x y)) t =
      d.p a k (ev (A := (P.obj C).val.level a) (app (adj.unit.app C) a q x) t)
        (ev (A := (P.obj C).val.level k) (app (adj.unit.app C) k q y) t)) ∧
    (let f : Map (P.obj C) A := (adj.homEquiv C A).symm c
     ∀ a k x y, (show Map _ _ from b).level (a+k) (d.p a k x y) =
       r.pair a k (f.level a x) (f.level k y)) ∧
    ∀ j, (piF F j).map m ≫ (piF F j).map i =
      (piF F j).map (adj.unit.app T) ≫ (piF F j).map (U.map b ≫ i)

def result : Prop :=
  ∃ (a : Action) (h : IsSpectrum (diagram a)), AssemblySpec.Models a ∧
  let A : Sp.{0} := ⟨diagram a,h⟩
  ∃ (r : OrthRing A) (s : SymRing (U.obj A)),
    r.one = eta (OnePoint.some 0) ∧
    (∀ m n (x : Config m) (y : Config n), atLabel (r.pair m n x y) = productAt x y) ∧
    (∀ q t, ev (A := A.val.level 0) (s.one q) t = r.one) ∧
    (∀ q m n x y t, ev (A := A.val.level (m+n)) (s.pair q m n x y) t =
      r.pair m n (ev (A := A.val.level m) x t) (ev (A := A.val.level n) y t)) ∧
    positive (U.obj A) ∧
    ∃ F : Sim ⥤ Seq.{0}, realizesLevels F ∧
      (∃ (Z : Sim) (i : U.obj A ⟶ Z), omega Z ∧ stable i) ∧
      ∀ (Z : Sim) (i : U.obj A ⟶ Z), omega Z → stable i →
        (∀ j : ℤ, IsIso ((piF F j).map i)) ∧ multiplicative F A r s Z i

end IndexGeometry.TOP05.SymmetricSpec
