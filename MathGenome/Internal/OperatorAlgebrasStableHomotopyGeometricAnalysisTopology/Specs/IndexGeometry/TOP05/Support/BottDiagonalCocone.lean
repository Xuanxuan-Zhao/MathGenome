import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalProduct
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
namespace IndexGeometry.TOP05.BottDiagonalCoconeSpec
open OrthogonalSpec BottDiagonalMapSpec BottDiagonalProductSpec CentralSpec TriangleSpec
abbrev C := TelescopeSpec.H.{0}
abbrev Idx := TelescopeSpec.J.{0}
abbrev S := suspensionFunctor.{0}
abbrev T := forwardShiftFunctor.{0}
abbrev S4 := S ⋙ S ⋙ S ⋙ S
abbrev T2 := T ⋙ T
abbrev PiFamily := ℤ → C ⥤ AddCommGrpCat.{0}

structure Shifts where
  A : C ≌ C
  R : C ≌ C
  α : S4 ⋙ L ≅ L ⋙ A.functor
  β : T2 ⋙ L ≅ L ⋙ R.functor ⋙ A.functor
  desusp : Nonempty (S ⋙ S ⋙ L ≅ L ⋙ R.inverse)

def action (s : Shifts) {X : Seq.{0}} (f : S4.obj X ⟶ T2.obj X) :
    L.obj X ⟶ s.R.functor.obj (L.obj X) :=
  s.A.functor.preimage (s.α.inv.app X ≫ L.map f ≫ s.β.hom.app X)

def pack (X : BasedSpace.{0}) (t : Fin 4 → I) (x : X) :=
  suspMk _ (t 0) (suspMk _ (t 1) (suspMk _ (t 2) (suspMk X (t 3) x)))

def Positive (M : Model) (y : CubeAt M.Y 2 2) : Prop :=
  ∀ (h : M.Y ⟶ ConnectiveSpec.spectrum M.a M.v),
    (∀ k q (z : ((model M.a M.v).level k).obj.obj q) (t : PermutationSpec.D q),
      h.hom.level k (M.e k (realizationChart z t)) = PermutationSpec.ev (A := ConfigurationSpec.level k) z t) →
    (P 2).map h (cls M.Y 2 (by decide) y) = M.u

def KuAction (M : Model) (y : CubeAt M.Y 2 2) (f : S4.obj M.Y ⟶ T2.obj M.Y) : Prop :=
  ∃ p : ∀ i, M.Y.obj.stage i → M.Y.obj.stage 2 → M.Y.obj.stage (i+2),
    (∀ i q (z : ((model M.a M.v).level i).obj.obj q)
      (w : ((model M.a M.v).level 2).obj.obj q) (t : PermutationSpec.D q),
      p i (M.e i (realizationChart z t)) (M.e 2 (realizationChart w t)) =
        M.e (i+2) (realizationChart (M.r.pair q i 2 z w) t)) ∧
    ∀ i t x, f.hom.level i (pack _ t x) = p i x (y t)

def ZAction (M : Model) (y : CubeAt M.Y 2 2) (f : S4.obj M.Z ⟶ T2.obj M.Z) : Prop :=
  ∃ p : Pair M, Realizes M p ∧
    ∀ i t x, f.hom.level i (pack _ t x) = p i 2 x (M.j.hom.level 2 (y t))

def down : Idx ⥤ ℕ where
  obj i := i.down
  map f := homOfLE (leOfHom f)

def power (R : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n+1 => R ⋙ power R n

def diagram (R : C ⥤ C) {X : C} (a : X ⟶ R.obj X) : Idx ⥤ C :=
  down ⋙ Functor.ofSequence (X := fun i => (power R i).obj X) (fun i => (power R i).map a)

def inversePower (R : C ⥤ C) {Z : C} (b : Z ≅ R.obj Z) :
    ∀ n, (power R n).obj Z ⟶ Z
  | 0 => 𝟙 Z
  | n+1 => (power R n).map b.inv ≫ inversePower R b n

def family (R : C ⥤ C) {X Z : C} (a : X ⟶ R.obj X) (j : X ⟶ Z) (b : Z ≅ R.obj Z)
    (i : Idx) : (diagram R a).obj i ⟶ Z :=
  (power R i.down).map j ≫ inversePower R b i.down

open TelescopeSpec (next step)
variable [Preadditive C]

def Data (M : Model) (s : Shifts) (Q : PiFamily)
    (e : ∀ d, L ⋙ Q d ≅ P d) (c : Coordinates M)
    (a : L.obj M.Y ⟶ s.R.functor.obj (L.obj M.Y))
    (b : L.obj M.Z ≅ s.R.functor.obj (L.obj M.Z)) : Prop :=
  let R := s.R.functor
  let j := L.map M.j
  let D := diagram R a
  let w := family R a j b
  (a ≫ R.map j = j ≫ b.hom) ∧
  (∀ i, D.map (step i) ≫ w (next i) = w i) ∧
  (∀ d, ∃ t : R ⋙ Q d ≅ Q (d+2),
    ∀ x, c _ ((e _).hom.app M.Z (t.hom.app _ ((Q d).map b.hom x))) =
      M.ε * c d ((e d).hom.app M.Z x)) ∧
  ∀ d, let z := (c d).comp ((e d).hom.app M.Z).hom
    ∃ u : ∀ i, (Q d).obj (D.obj i) →+ ℤ,
      (∀ i, Function.Injective (u i) ∧ ∀ x, x ∈ Set.range (u i) ↔ numerator d i.down x) ∧
      Function.Injective z ∧ (∀ x, x ∈ Set.range z ↔ Even d ∨ x = 0) ∧
      ∀ i x, z ((Q d).map (w i) x) = M.ε ^ i.down * u i x

def signs (R : C ⥤ C) {X : C} (a : X ⟶ R.obj X) : Prop :=
  ∃ t : diagram R a ≅ diagram R (-a),
    ∀ i : Idx, t.hom.app i = ((-1 : ℤ)^i.down) • 𝟙 ((power R i.down).obj X)

def comparisonData : Prop :=
  ∀ [Preadditive C], ∃ s : Shifts, ∀ (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d)
    (M : Model), MapCalculation M → RingCalculation M →
    (∃ y, Positive M y) ∧
    ∀ y, Positive M y → (∃ f, KuAction M y f) ∧
    ∀ f, KuAction M y f → signs s.R.functor (action s f) ∧
    ∃ (g : S4.obj M.Z ⟶ T2.obj M.Z) (c : Coordinates M) (m : Product M)
      (b : L.obj M.Z ≅ s.R.functor.obj (L.obj M.Z)),
      ZAction M y g ∧ f ≫ T2.map M.j = S4.map M.j ≫ g ∧
      Normalized M c ∧ Fractions M c ∧ Induced M m ∧ Laws M c m ∧
      b.hom = M.ε • action s g ∧ Data M s Q e c (M.ε • action s f) b
end IndexGeometry.TOP05.BottDiagonalCoconeSpec
