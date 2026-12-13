import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTriangle
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Filtered

/-- A simultaneous choice of colimits with its universal transformation. -/
def ColimitFunctor (J C : SSet.{u}) (P : Mapping J C ⟶ C) : Prop :=
  ∃ H : Mapping J C ⟶ Mapping Δ[1] (Mapping J C),
    H ≫ evalAt _ 1 0 = 𝟙 _ ∧ H ≫ evalAt _ 1 1 = P ≫ diagonal J C ∧
    ∀ f : J ⟶ C, ∃ c, IsColimit f c ∧ apex f c = P.app _ (Named f) ∧
      c.val.2 = H.app _ (Named f)

def Below (κ : Cardinal.{v}) (K : SSet.{u}) :=
  Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ

abbrev Obj := FilteredTriangle.Obj.{u}
abbrev action {x y : Vertex Spaces.{u}} (e : SSet.Edge x y) := FilteredTriangle.action e
abbrev track := FilteredTriangle.track.{u}

variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} (c : Vertex (cocones F))
def prism : Δ[1] ⊗ J ⟶ Spaces.{u} := uncurry (legs F c)

def Leg (j : Vertex J) (e : SSet.Edge (F.app _ j) (apex F c)) : Prop :=
  e.edge = (prism c).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), J.σ 0 j)

def Along {Y : SSet.{u}} {n : ℕ} (p : Δ[1] ⟶ Y) (a b : Δ[n] ⟶ Y) : Prop :=
  ∃ H : Δ[n] ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = a ∧ SSet.ι₁ ≫ H = b ∧
    (∂Δ[n].ι ▷ Δ[1]) ≫ H = snd _ _ ≫ p

/-- Compare representatives using the two triangles of the actual cocone square.
Both tracks start at the diagonal. The upper triangle ends at the original leg,
the lower at the transition followed by the new leg. -/
def Represents {j k : Vertex J} (e : SSet.Edge j k) (x : Vertex (Obj (F.app _ j)))
    {n : ℕ} (a b : Δ[n] ⟶ Obj (apex F c)) : Prop :=
  let t : (Δ[1] : SSet.{u+1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let U := (prism c).app _ ((Δ[1] : SSet.{u+1}).σ 1 t, J.σ 0 e.edge)
  let L := (prism c).app _ ((Δ[1] : SSet.{u+1}).σ 0 t, J.σ 1 e.edge)
  ∃ (z : Δ[n] ⟶ Obj (apex F c)) (p q : Δ[1] ⟶ Obj (apex F c))
    (r : Vertex (U.ob 0).val) (s : Vertex (L.ob 0).val),
    HEq r x ∧ HEq s x ∧ HEq p (track U r) ∧ HEq q (track L s) ∧
    Along p z a ∧ Along q z b

namespace Expected

def interchange : Prop :=
  ∀ (κ : Cardinal.{u}), κ.IsRegular → ∀ J : SSet.{u+1}, Small.{u} J.N →
    FilteredAt κ J →
    (∃ P, ColimitFunctor J Spaces.{u} P) ∧
    ∀ P, ColimitFunctor J Spaces.{u} P → ∀ K : SSet.{u+1}, Below κ K →
      ∀ (D : K ⟶ Mapping J Spaces.{u}) (d : Vertex (cones D)), IsLimit D d →
        ∃ e, Diagram.imageCone P D d e ∧ IsLimit _ e

def compactClosure : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular → ∀ (C : SSet.{u}) [C.Quasicategory],
    HasSmallColimits.{u,v} C → ∀ K : SSet.{u}, Below κ K →
      ∀ (D : K ⟶ C), (∀ k : Vertex K, CompactAt κ (D.app _ k)) →
        ∀ d, IsColimit D d → CompactAt κ (apex D d)

def groups : Prop :=
  ∀ (J : SSet.{u+1}), Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
    ∀ (F : J ⟶ Spaces.{u}) (c : Vertex (cocones F)), IsColimit F c →
      ∃ l : ∀ j : Vertex J, SSet.Edge (F.app _ j) (apex F c),
        (∀ j, Leg c j (l j)) ∧
        (∀ y : SSet.π₀ (Obj (apex F c)), ∃ j x, SSet.mapπ₀ (action (l j)) x = y) ∧
        ∀ j : Vertex J, (∀ a b, SSet.mapπ₀ (action (l j)) a = SSet.mapπ₀ (action (l j)) b →
          ∃ (k : Vertex J) (e : SSet.Edge j k), SSet.mapπ₀ (action (e.map F)) a = SSet.mapπ₀ (action (e.map F)) b) ∧
        ∀ (x : Vertex (Obj (F.app _ j))) (n : ℕ),
          (∀ a b, onGroup (action (l j)) (n+1) x a = onGroup (action (l j)) (n+1) x b →
            ∃ (k : Vertex J) (e : SSet.Edge j k), onGroup (action (e.map F)) (n+1) x a =
              onGroup (action (e.map F)) (n+1) x b) ∧
          ∀ a : sphereRep (n+1) ((action (l j)).app _ x),
            ∃ (k : Vertex J) (e : SSet.Edge j k) (b : sphereRep (n+1) ((action (e.map F)).app _ x)),
              Represents c e x a.val (b.val ≫ action (l k))

end Expected
end GeoVolumeTwo.Mot.Filtered
