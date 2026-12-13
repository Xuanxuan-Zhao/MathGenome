import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA03
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.MvPowerSeries.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
open IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.DivSmooth

def scalars {A : Type u} [CommRing A] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of A)) (y : Y) :
    A →+* Y.presheaf.stalk y :=
  ((Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom

variable {k : Type u} [Field k] {X : SchemeOverRing k} {d b : ℕ}

abbrev test (k A : Type u) [Field k] [CommRing A] [Algebra k A] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

def reduction {A : Type u} [CommRing A] [Algebra k A] (ε : A →ₐ[k] k) :
    test k k ⟶ test k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom ε.toRingHom)) (by
    unfold test
    simp only [Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    exact ε.commutes x)

def Deformation (D : Family X d (test k k)) {A : Type u} [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k) :=
  {J : Family X d (test k A) // inverseIdeal X (reduction ε) J.val = D.val}

abbrev Coeff (n : Fin b → ℕ) (A : Type u) [CommRing A] [IsLocalRing A] :=
  ∀ i, Fin (n i) → maximalIdeal A

def Parameters (P : Fin b → X.left) :=
  ∀ i, X.left.presheaf.stalk (P i)

def Uniformizers {P : Fin b → X.left} (t : Parameters (X := X) P) : Prop :=
  ∀ i, Ideal.span {t i} = maximalIdeal (X.left.presheaf.stalk (P i))

/-- The stalk at each support point has the prescribed power basis and monic relation. -/
def HasCoordinates {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (J : Family X d (test k A)) {P : Fin b → X.left} (t : Parameters (X := X) P)
    {n : Fin b → ℕ} (a : Coeff n A) : Prop :=
  let q := J.val.subschemeι ≫ pullback.fst X.hom (test k A).hom
  let p := J.val.subschemeι ≫ proj X (test k A)
  ∃ e : Fin b ≃ J.val.subscheme, ∀ i, ∃ h : q (e i) = P i,
    let R := J.val.subscheme.presheaf.stalk (e i)
    letI := (scalars p (e i)).toAlgebra
    let z : R := (q.stalkMap (e i)).hom (h.symm ▸ t i)
    (∃ v : Module.Basis (Fin (n i)) A R, ∀ j, v j = z ^ j.val) ∧
      z ^ n i + ∑ j : Fin (n i), (a i j).val • z ^ j.val = 0

end GeoVolumeTwo.DivSmooth
namespace Specs.GeoVolumeTwo.DivSmooth
open _root_.GeoVolumeTwo.DivSmooth

def deformations : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsSmoothProjectiveCurve X.hom → GeometricallyIntegral X.hom →
    ∀ (d : ℕ) (D : Family X d (test k k)),
    ∃ (b : ℕ) (P : Fin b → X.left) (n : Fin b → ℕ),
      Function.Injective P ∧ (∀ i, IsClosed ({P i} : Set X.left)) ∧
      (∀ i, 0 < n i) ∧ (∑ i, n i) = d ∧
      (∃ t : Parameters (X := X) P, Uniformizers t) ∧
      ∀ t : Parameters (X := X) P, Uniformizers t →
        HasCoordinates D t (n := n) 0 ∧
        ∀ (A : Type u) [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
          (ε : A →ₐ[k] k) (_ : RingHom.ker ε.toRingHom = maximalIdeal A),
          ∃ E : Deformation D ε ≃ Coeff n A, ∀ J a,
            E J = a ↔ HasCoordinates J.val t a

def completion : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsSmoothProjectiveCurve X.hom → GeometricallyIntegral X.hom →
    ∀ (d : ℕ) (h : Laws X d) (H : SchemeOverRing k),
    (presheaf X d h).RepresentableBy H → ∀ x : H.left, IsClosed ({x} : Set H.left) →
    let R := H.left.presheaf.stalk x
    letI := (scalars H.hom x).toAlgebra
    Nonempty (AdicCompletion (maximalIdeal R) R ≃ₐ[k] MvPowerSeries (Fin d) k)

def smooth : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : SchemeOverRing k),
    IsSmoothProjectiveCurve X.hom → GeometricallyIntegral X.hom →
    ∀ (d : ℕ) (h : Laws X d) (H : SchemeOverRing k),
    (presheaf X d h).RepresentableBy H →
    SmoothOfRelativeDimension d H.hom ∧ schemeDimension H.left = d

end Specs.GeoVolumeTwo.DivSmooth
