import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered

open CategoryTheory SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSpanRealization
open Mot Mot.Motivic

abbrev start : Vertex (Δ[1] : SSet.{u+1}) := stdSimplex.obj₀Equiv.symm 0

def Realizes (H : Δ[1] ⟶ Spaces.{u}) (D : SSet.{u})
    (t : Filtered.Obj (H.app _ start) ⟶ D) : Prop :=
  ∀ (Y : Space.{u}) (p : D ⟶ Y.val), anodyneExtensions p →
    ∃ c : Vertex (cocones H), Mot.IsColimit H c ∧
      ∃ (a : Filtered.Obj (apex H c) = Y.val)
        (e : Edge (H.app _ start) (apex H c)),
        Filtered.Leg c start e ∧ Filtered.action e ≫ eqToHom a = t ≫ p

def Expected : Prop :=
  ∀ F : Span ⟶ Spaces.{u},
    let L := branch 2 (by decide) ≫ F
    let N := branch 1 (by decide) ≫ F
    ∃ (w : L.app _ start = N.app _ start) (A B R : SSet.{u})
      (i : Filtered.Obj (L.app _ start) ⟶ A)
      (k : Filtered.Obj (L.app _ start) ⟶ B) (a : A ⟶ R) (b : B ⟶ R),
      IsPushout i k a b ∧ Realizes L A i ∧
      Realizes N B (eqToHom (congrArg Filtered.Obj w.symm) ≫ k) ∧
      ((∃ (c : Vertex (cocones N)) (e : Edge (N.app _ start) (apex N c)),
        Filtered.Leg c start e ∧ Mono (Filtered.action e)) → Mono k) ∧
      ∀ (Z : Space.{u}) (p : R ⟶ Z.val), anodyneExtensions p →
        ∃ c : Vertex (cocones F), Mot.IsColimit F c ∧ Filtered.Obj (apex F c) = Z.val

end GeoVolumeTwo.MotSpanRealization
