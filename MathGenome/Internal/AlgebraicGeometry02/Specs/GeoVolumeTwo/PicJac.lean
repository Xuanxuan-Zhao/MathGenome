import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicCurve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD01

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen Specs.GeoVolumeTwo.PicCurve
open MonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.PicJac
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {X P D J : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X}

def Stratum (R : Representation e P) (d : ℤ) (i : D ⟶ P) : Prop :=
  IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
  SmoothOfRelativeDimension (genus X.hom) D.hom ∧ schemeDimension D.left = genus X.hom ∧
  ∀ (T : SchemeOverRing k) (f : T ⟶ P),
    OfDegree (R.classify T f) d ↔ ∃ g : T ⟶ D, g ≫ i = f

def abelMap : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X P D : SchemeOverRing k}, Hyp X →
    ∀ {e : Over.mk (𝟙 _) ⟶ X} (R : Representation e P), IsSeparated P.hom →
    ∀ (d : ℕ), genus X.hom ≤ d → ∀ (i : D ⟶ P), Stratum R d i →
    ∀ h : LineMaps.cartier.{u},
    ∃ (H : SchemeOverRing k) (r : (Divisor.presheaf X (some d)).RepresentableBy H)
      (a : H ⟶ D), IsProper H.hom ∧ GeometricallyIntegral H.hom ∧
      (∀ (T : SchemeOverRing k) (f : T ⟶ H),
        R.classify T (f ≫ a ≫ i) = lineClass e T
          (Divisor.twist X h SchemeFoundations.LineBundles.dualIsLineBundle (r.homEquiv f))) ∧
      (∀ (K : Type u) [Field K] [Algebra k K] (y : FieldPoint D K),
        ∃ x : FieldPoint H K, x ≫ a = y) ∧
      Surjective a.left ∧ IsProper a.left ∧ LocallyOfFiniteType D.hom ∧ QuasiCompact D.hom ∧
      IsProper D.hom ∧ GeometricallyIntegral D.hom

/-- Tests over K are viewed over k by composing their structure maps.
The classifying family on these tests is pulled back from R.universal. -/
def Extension (R : Representation e P) (j : J ⟶ P) (K : Type u) [Field K] [Algebra k K] : Prop :=
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := baseChange b
  let U := Over.map b
  ∃ c : ∀ T : SchemeOverRing K, (T ⟶ F.obj P) ≃ PicRigid e (U.obj T),
    (∀ T f, c T f = pull (((Over.mapPullbackAdj b).homEquiv T P).symm f)
      (classOfPair R.universal)) ∧
    (∀ {V T} (g : V ⟶ T) f, c V (g ≫ f) = pull (U.map g) (c T f)) ∧
    ∀ T f, OfDegree (c T f) 0 ↔ ∃ g : T ⟶ F.obj J, g ≫ F.map j = f

def kernels : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
    (J : SchemeOverRing k) [GrpObj J] (n : ℤ),
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := baseChange b
    letI := changeGroup J b
    Nonempty (F.obj (groupKernel (intMultiplication J n)) ≅
      groupKernel (intMultiplication (F.obj J) n))

def jacobian : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X),
    ∃ (P : SchemeOverRing k) (_ : GrpObj P) (R : Representation e P),
      (∀ (T : SchemeOverRing k) (f g : T ⟶ P),
        R.classify T (f * g) = product (R.classify T f) (R.classify T g)) ∧
      IsSeparated P.hom ∧ Strata R ∧
      ∃ (J : SchemeOverRing k) (_ : GrpObj J) (j : J ⟶ P),
        IsMonHom j ∧ Stratum R 0 j ∧ ConnectedSpace J.left ∧
        (∀ x, Set.range j.left = connectedComponent ((groupUnit P).left x)) ∧
        IsAbelianVariety J ∧ Smooth J.hom ∧ IsCommMonObj J ∧ ClassicallyProjective J.hom ∧
        (∀ (d : ℕ), genus X.hom ≤ d → ∀ (D : SchemeOverRing k) (i : D ⟶ P),
          Stratum R d i → ∀ L : LineBundle X.left, lineBundleDegree X.hom L = d →
          ∃ t : J ≅ D, ∀ (T : SchemeOverRing k) (f : T ⟶ J),
            R.classify T (f ≫ t.hom ≫ i) = translate (R.classify T (f ≫ j)) L) ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K], Extension R j K
end Specs.GeoVolumeTwo.PicJac
