import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotCompactTests.Expected
open Mot SSet Limits

def endpoint (X : SSet.{u}) (i : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

variable {E C A B X Y : SSet.{u}}
def CanMove (p : E ⟶ C) : Prop :=
  ∀ {U V : SSet.{u}} (i : U ⟶ V) [Mono i] (k : Fin 2)
    (d : V ⟶ E) (a : U ⊗ Δ[1] ⟶ E) (b : V ⊗ Δ[1] ⟶ C),
    endpoint U k ≫ a = i ≫ d → endpoint V k ≫ b = d ≫ p → a ≫ p = (i ▷ _) ≫ b →
    ∃ t : V ⊗ Δ[1] ⟶ E, endpoint V k ≫ t = d ∧ (i ▷ _) ≫ t = a ∧ t ≫ p = b

def StrictSupport {J : SSet.{u}} (π : X ⟶ J) (p : X ⟶ Y) (m : A ⟶ B) (a : A ⟶ X) (b : B ⟶ Y) (R : J.Subcomplex) : Prop :=
  ∃ u : A ⟶ (R.preimage π : SSet), u ≫ (R.preimage π).ι = a ∧
    ∀ (V : Space.{u}) (d : (R.preimage π : SSet) ⟶ V.val) (e : V.val ⟶ Y),
      CanMove e → d ≫ e = (R.preimage π).ι ≫ p →
      ∃ t : B ⟶ V.val, m ≫ t = u ≫ d ∧ t ≫ e = b

def Slide (p : X ⟶ Y) (a a' : A ⟶ X) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ X, ι₀ ≫ H = a ∧ ι₁ ≫ H = a' ∧ H ≫ p = fst _ _ ≫ a ≫ p


def squareCriterion : Prop :=
  ∀ {J C : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))
    [C.Quasicategory], PreservesAt x f c ↔
    ∃ p : paths (SSet.const ((diagonal Δ[1] C).app _ x)) (legs f c) ⟶ mappingSpace x (apex f c),
      p ≫ forgetEndpoints _ _ = second _ _ ≫ (ihom Δ[1]).map (evalAt C 1 1) ∧
      Mot.WeakEquivalence p

def moveFixed : Prop :=
  ∀ {E C : SSet.{u}} [E.Quasicategory] [C.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (x y : Vertex E), ∃ q : mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y),
      q ≫ forgetEndpoints _ _ = forgetEndpoints x y ≫ (ihom Δ[1]).map p ∧ CanMove q

def Good {E S : SSet.{u}} {n : ℕ} (p : E ⟶ S) (a : (∂Δ[n] : SSet) ⟶ E) : Prop :=
  ∀ b : Δ[n] ⟶ S, a ≫ p = ∂Δ[n].ι ≫ b →
    ∃ d : Δ[n] ⟶ E, ∂Δ[n].ι ≫ d = a ∧ d ≫ p = b

abbrev Replacement := MorphismProperty.FunctorialFactorizationData
  anodyneExtensions (fibrations SSet.{u})


def byPieces : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] {D : I ⥤ SSet.{u}}
    {s : Cocone D} {Y : SSet.{u}} [Y.KanComplex] (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (F : Replacement.{u})
    (h : ∀ i, ∃ (V : Space.{u}) (e : V.val ⟶ s.pt) (d : D.obj i ⟶ V.val)
      (H : D.obj i ⊗ Δ[1] ⟶ s.pt), ι₀ ≫ H = s.ι.app i ∧ ι₁ ≫ H = d ≫ e ∧
      ∀ n (a : (∂Δ[n] : SSet) ⟶ V.val),
        Good (F.factorizationData p).p (a ≫ e ≫ (F.factorizationData p).i)),
    Mot.WeakEquivalence p

def strictCommon : Prop :=
  ∀ {J A B : SSet.{u}} {κ : Cardinal.{v}} {L : Type w} (reg : κ.IsRegular)
    (small : HasCardinalLT L κ) (fil : FilteredAt κ J)
    {X Y : L → SSet.{u}} [∀ i, (Y i).KanComplex] (π : ∀ i, X i ⟶ J)
    (p : ∀ i, X i ⟶ Y i) (hp : ∀ i, Mot.WeakEquivalence (p i))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : ∀ i, A ⟶ X i) (b : ∀ i, B ⟶ Y i)
    (w : ∀ i, a i ≫ p i = m ≫ b i),
    ∃ R : J.Subcomplex, HasCardinalLT R.toSSet.N κ ∧ Nonempty (Vertex (Mot.cocones R.ι)) ∧
      ∀ i, StrictSupport (π i) (p i) m (a i) (b i) R

def twoSlides : Prop :=
  ∀ {J X Y : SSet.{u}} (p : X ⟶ Y) [Y.KanComplex] (π : X ⟶ J)
    (parts : ∀ R : J.Subcomplex, R.toSSet.Finite →
      ∃ (V : Space.{u}) (e : V.val ⟶ X) (d : (R.preimage π : SSet) ⟶ V.val)
        (H : (R.preimage π : SSet) ⊗ Δ[1] ⟶ X),
        ι₀ ≫ H = (R.preimage π).ι ∧ ι₁ ≫ H = d ≫ e)
    (solve : ∀ n (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y),
      a ≫ p = ∂Δ[n].ι ≫ b → ∃ (a' : (∂Δ[n] : SSet) ⟶ X) (t : Δ[n] ⟶ X),
        Slide p a a' ∧ Slide p a' (∂Δ[n].ι ≫ t) ∧ t ≫ p = b),
    Mot.WeakEquivalence p

end GeoVolumeTwo.MotCompactTests.Expected
