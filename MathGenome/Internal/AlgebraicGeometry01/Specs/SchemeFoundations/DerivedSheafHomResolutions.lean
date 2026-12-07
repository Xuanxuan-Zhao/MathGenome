import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomResolutions

open _root_.SchemeFoundations.LineBundleSpecs (internalHom homToSheaf HomOn IsFiniteLocallyFree)

abbrev Complex (X : Scheme.{u}) := CochainComplex X.Modules ℤ

/-- Local degree-zero sheaf Hom maps are specified on the common upstream
internal Hom by composition on sections before sheafification. -/
structure InternalMaps where
  map {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    internalHom A B ⟶ internalHom A' B'
  app {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B')
      (U : X.Opens) (v : HomOn A B U) :
    ∃ w : HomOn A' B' U,
      (map a b).app U ((homToSheaf A B).app (op U) v) =
        (homToSheaf A' B').app (op U) w ∧
      ∀ (V : Over U) (s : Γ(A', V.left)),
        w.val.apply V s = b.app V.left (v.val.apply V (a.app V.left s))

/-- The signed complex of internal sheaf Homs and its maps of complexes. -/
structure SignedModel (H : InternalMaps.{u}) where
  total (X : Scheme.{u}) : (Complex X)ᵒᵖ × Complex X ⥤ Complex X
  degreeIso {X : Scheme.{u}} (A B : Complex X) (r : ℤ) :
    ((total X).obj (op A, B)).X r ≅
      ∏ᶜ (fun t : Triplet r => internalHom (A.X t.p) (B.X t.q))
  differential {X : Scheme.{u}} (A B : Complex X) (r s : ℤ) (h : r + 1 = s)
      (p q : ℤ) (hpq : p + s = q) :
    let P := fun (r : ℤ) (t : Triplet r) =>
      internalHom (A.X t.p) (B.X t.q)
    let π := fun (r : ℤ) (t : Triplet r) =>
      (degreeIso A B r).hom ≫ Pi.π (P r) t
    ((total X).obj (op A, B)).d r s ≫ π s ⟨p, q, hpq⟩ =
      (π r ⟨p, p + r, rfl⟩ ≫ H.map (𝟙 _) (B.d (p + r) q)) +
        s.negOnePow • (π r ⟨p + 1, q, by omega⟩ ≫ H.map (A.d p (p + 1)) (𝟙 _))
  map_degree {X : Scheme.{u}} {A A' B B' : Complex X}
      (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    ((total X).map (f.op, g)).f r ≫ (degreeIso A' B' r).hom ≫ Pi.π _ t =
      (degreeIso A B r).hom ≫ Pi.π _ t ≫ H.map (f.f t.p) (g.f t.q)
/-- The finite locally free source computes the same sheaf cohomology after
replacing its coefficient complex by any quasi-isomorphic complex. -/
def LocallyFreePostcomposition : Prop :=
  ∀ (H : InternalMaps.{u}) (S : SignedModel H) (X : Scheme.{u})
    (B N I : Complex X) (f : N ⟶ I),
    (∃ l : ℤ, B.IsStrictlyGE l) → (∃ h : ℤ, B.IsStrictlyLE h) →
    (∀ p, IsFiniteLocallyFree (B.X p)) → QuasiIso f →
    QuasiIso ((S.total X).map (X := (op B, N)) (Y := (op B, I)) ((𝟙 B).op, f))

end Specs.SchemeFoundations.DerivedSheafHomResolutions
