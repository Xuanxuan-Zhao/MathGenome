import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
open MonObj GrpObj
universe u v
noncomputable section
namespace GeoVolumeTwo.Orbit
variable {B : Scheme.{u}} {A K T U : Over B} {d : ℕ}

/-- Scheme-theoretic membership at a generalized point over t. -/
def Contains (I : Family A d T) (t : U ⟶ T) (x : U ⟶ A) : Prop :=
  ∃ e : U.left ⟶ I.val.subscheme,
    e ≫ I.val.subschemeι = pullback.lift x.left t.left (by rw [Over.w, Over.w])

variable [GrpObj A] (i : K ⟶ A)
def Stable (I : Family A d T) : Prop :=
  ∀ ⦃V : Over B⦄ (t : V ⟶ T) (x : V ⟶ A), Contains I t x →
    ∀ h : V ⟶ K, Contains I t ((h ≫ i) * x)

/-- The inverse of the torsor map on all test schemes. -/
def Torsor (I : Family A d T) : Prop :=
  Surjective (I.val.subschemeι ≫ proj A T) ∧ Stable i I ∧
  ∀ ⦃V : Over B⦄ (t : V ⟶ T) (x y : V ⟶ A), Contains I t x → Contains I t y →
    ∃! h : V ⟶ K, (h ≫ i) * x = y

variable {H D : Over B} {L : Laws A d} (r : (presheaf A d L).RepresentableBy H)
def ClosedLocus (j : D ⟶ H) : Prop :=
  IsClosedImmersion j.left ∧ ∀ (V : Over B) (f : V ⟶ H),
    Stable i (show Family A d V from r.homEquiv f) ↔ ∃ b : V ⟶ D, b ≫ j = f

/-- The incidence scheme over D is A. Local lifts exist by pulling back q,
and equality of two lifts means precisely that they differ by K. -/
def Universal (j : D ⟶ H) (q : A ⟶ D) : Prop :=
  Degree q.left d ∧ Surjective q.left ∧
  (∀ (V : Over B) (b : V ⟶ D) (x : V ⟶ A),
    Contains (show Family A d D from r.homEquiv j) b x ↔ x ≫ q = b) ∧
  ∀ (V : Over B) (x y : V ⟶ A), x ≫ q = y ≫ q ↔ ∃ h : V ⟶ K, (h ≫ i) * x = y

end GeoVolumeTwo.Orbit

namespace Specs.GeoVolumeTwo.OrbitQuotient
open _root_.GeoVolumeTwo.Orbit

def stableTorsor : Prop :=
  ∀ {k : Type u} [Field k] {A K : SchemeOverRing k} [GrpObj A] [GrpObj K]
    (i : K ⟶ A) [IsMonHom i] [IsClosedImmersion i.left], IsAbelianVariety A →
    ∀ {d : ℕ}, 0 < d → Degree K.hom d →
    ∀ {T : SchemeOverRing k} (I : Family A d T), Stable i I → Torsor i I

/-- Descent of compatible local translates, more generally of all stable families. -/
def descent : Prop :=
  ∀ {k : Type u} [Field k] {A K : SchemeOverRing k} [GrpObj A] [GrpObj K]
    (i : K ⟶ A) [IsMonHom i] [IsClosedImmersion i.left], IsAbelianVariety A →
    ∀ {d : ℕ}, 0 < d → Degree K.hom d →
    ∀ {Idx : Type v} {T : SchemeOverRing k} {U : Idx → SchemeOverRing k}
    (f : ∀ a, U a ⟶ T), Presieve.ofArrows (fun a => (U a).left) (fun a => (f a).left)
      ∈ Scheme.fppfPrecoverage T.left →
    ∀ (I : ∀ a, Family A d (U a)), (∀ a, Stable i (I a)) →
    (∀ (a b : Idx) (V : SchemeOverRing k) (g : V ⟶ U a) (h : V ⟶ U b),
      g ≫ f a = h ≫ f b → inverseIdeal A g (I a).val = inverseIdeal A h (I b).val) →
    ∃! J : Family A d T, Stable i J ∧ ∀ a, inverseIdeal A (f a) J.val = (I a).val

def quotient : Prop :=
  ∀ {k : Type u} [Field k] {A K : SchemeOverRing k} [GrpObj A] [GrpObj K]
    (i : K ⟶ A) [IsMonHom i] [IsClosedImmersion i.left], IsAbelianVariety A →
    ∀ {d : ℕ}, 0 < d → Degree K.hom d →
    ∃ (L : Laws A d) (H : SchemeOverRing k) (r : (presheaf A d L).RepresentableBy H)
      (D : SchemeOverRing k) (j : D ⟶ H) (q : A ⟶ D),
      IsSeparated H.hom ∧ LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom ∧
      ClosedLocus i r j ∧ Universal i r j q ∧
      (∃ _ : GrpObj D, IsCommMonObj D ∧ IsMonHom q) ∧
      IsProper D.hom ∧ GeometricallyIrreducible D.hom ∧
      topologicalKrullDim D.left = topologicalKrullDim A.left
end Specs.GeoVolumeTwo.OrbitQuotient
