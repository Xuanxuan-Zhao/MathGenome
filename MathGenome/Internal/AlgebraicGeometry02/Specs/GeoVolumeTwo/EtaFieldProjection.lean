import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFieldProjection
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev functions (T : Scheme.{u}) :=
  (Scheme.Etale.forget T ⋙ Over.forget T).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

abbrev scalar {k : Type u} [Field k] {T : Scheme.{u}}
    (g : T ⟶ Spec (CommRingCat.of k)) (a : k) : Γ(T, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)

abbrev baseMap (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

def projection : Prop := ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (L : K →ₗ[k] k)
    (c : continuousChange.{u}),
  let Y := pullback p (baseMap k K)
  let f := pullback.fst p (baseMap k K)
  let q := pullback.snd p (baseMap k K)
  ∀ (hX : Presheaf.IsSheaf X.smallEtaleTopology (functions X))
    (hY : Presheaf.IsSheaf Y.smallEtaleTopology (functions Y)),
  ∃ π : (direct AddCommGrpCat c f).obj ⟨_, hY⟩ ⟶ (⟨_, hX⟩ : AbSheaf X),
    ∀ (U : X.Etale) [IsAffine U.left] (x : Γ(U.left, ⊤)),
      let r := pullback.fst U.hom f
      let s := pullback.snd U.hom f ≫ q
      (∀ b : K, π.hom.app (op U) (scalar s b * r.appTop x) =
        scalar (T := U.left) (U.hom ≫ p) (L b) * x) ∧
      (∀ a : k, r.appTop (scalar (T := U.left) (U.hom ≫ p) a * x) =
        scalar s (algebraMap k K a) * r.appTop x)
end Specs.GeoVolumeTwo.EtaFieldProjection
