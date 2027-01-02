import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SingularMoore
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

noncomputable section
open CategoryTheory Opposite JointGeometry.Spectra.Specs
open scoped Simplicial
namespace IndexGeometry.TOP05.EMRealization
open EMRepresentSpec LinearizeSpec
universe u
set_option backward.isDefEq.respectTransparency false

abbrev W (V : SingularMoore.SM.{u}) : SSet.{u} := V ⋙ forget (ModuleCat ℤ)
abbrev Sing (X : BasedSpace.{u}) := TopCat.toSSet.obj X.space
abbrev singMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Sing X ⟶ Sing Y :=
  TopCat.toSSet.map (TopCat.ofHom f.hom)
abbrev Sum (A : Type u) [AddCommGroup A] (n : ℕ) := SumAt A (S n).point

def transferType : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (k : ℕ) (V : SingularMoore.SM.{u}),
  Subsingleton (V.obj (op ⦋0⦌)) →
  ∀ e : SSet.toTop.obj (W V) ≃ₜ K A (k+1),
  e (atSimplex (W V) (op ⦋0⦌) (0 : V.obj _) Classical.ofNonempty) = (K A (k+1)).point →
  (∀ i (x y : V.obj i) t, e (atSimplex (W V) i (x+y) t) =
    (show Sum A (k+1) from e (atSimplex (W V) i x t)) +
    (show Sum A (k+1) from e (atSimplex (W V) i y t))) →
  ∀ D : ∀ X : BasedSpace.{u}, (Sing X ⟶ W V) → H X A (k+1),
  (∀ X, Function.Surjective (D X)) →
  (∀ {X Y} (f : BasedMap X Y) a, D X (singMap f ≫ a) = pullH f A (k+1) (D Y a)) →
  (∀ X (a b c : Sing X ⟶ W V),
    (∀ i x, c.app i x = (show V.obj i from a.app i x) + (show V.obj i from b.app i x)) →
    D X c = D X a + D X b) →
  (∀ X a b, D X a = D X b ↔ Nonempty (SSet.Homotopy a b)) →
  ∀ b : Sing (K A (k+1)) ⟶ W V,
  Nonempty (SSet.Homotopy (sSetTopAdj.unit.app (W V) ≫
    TopCat.toSSet.map (TopCat.ofHom (⟨e,e.continuous⟩ :
      C(SSet.toTop.obj (W V),(K A (k+1)).space))) ≫ b) (𝟙 (W V))) →
  ∀ X : BasedSpace.{u}, Nonempty (Spaces.basedCells X) →
    let eval := fun f : BasedMap X (K A (k+1)) => pullH f A (k+1) (D _ b)
    ∃ E : Spaces.Classes X (K A (k+1)) ≃ H X A (k+1),
      (∀ f, E (CofiberSpec.cls f) = eval f) ∧
      (∀ f g j : BasedMap X (K A (k+1)),
        (∀ x, j x = (show Sum A (k+1) from f x) + (show Sum A (k+1) from g x)) →
        eval j = eval f + eval g) ∧
      ∀ (Y : BasedSpace.{u}) (a : BasedMap Y X) (f : BasedMap X (K A (k+1))),
        pullH (f.comp a) A (k+1) (D _ b) = pullH a A (k+1) (E (CofiberSpec.cls f))
end IndexGeometry.TOP05.EMRealization
