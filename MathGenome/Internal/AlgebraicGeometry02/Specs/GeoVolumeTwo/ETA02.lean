import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGalSheaf
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaContinuous
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.FieldTheory.Galois.Profinite

open CategoryTheory GeoVolumeTwo.EtaGalSheaf GeoVolumeTwo.EtaFiniteField
open GaloisFormalization.GH.Model
universe u
noncomputable section
namespace GeoVolumeTwo.ETA02
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable (K : Type u) [Field K]
abbrev C := Sh K AddCommGrpCat.{u}
abbrev T := stalk K AddCommGrpCat.{u}
abbrev ΓK := Etale.Derived.sections AddCommGrpCat.{u} (base K)
abbrev Law := actionLaw K (forget AddCommGrpCat.{u})

def M (F : C K) : Type u := (T K).obj F
instance (F : C K) : AddCommGroup (M K F) :=
  inferInstanceAs (AddCommGroup ((T K).obj F))
instance (F : C K) : TopologicalSpace (M K F) := ⊥
instance (F : C K) : DiscreteTopology (M K F) := ⟨rfl⟩


@[instance_reducible] def moduleAction (h : Law K) (F : C K) : DistribMulAction (G K) (M K F) where
  smul g x := shift K F g x
  one_smul x := ConcreteCategory.congr_hom (h.1 F).1 x
  mul_smul g g' x := ConcreteCategory.congr_hom ((h.1 F).2.1 g g') x
  smul_zero g := map_zero (shift K F g).hom
  smul_add g := map_add (shift K F g).hom

section
variable [h : Fact (Law K)]
instance actM (F : C K) : DistribMulAction (G K) (M K F) := moduleAction K h.out F

instance continuousM (F : C K) : ContinuousSMul (G K) (M K F) :=
  continuousSMul_iff_stabilizer_isOpen.mpr ((h.out.1 F).2.2)

def fmap {F H : C K} (f : F ⟶ H) : M K F →+ M K H := ((T K).map f).hom

lemma equivariant {F H : C K} (f : F ⟶ H) (g : G K) (x : M K F) :
    fmap K f (g • x) = g • fmap K f x :=
  ConcreteCategory.congr_hom (h.out.2 f g) x

abbrev contH (q : ℕ) (F : C K) := ContinuousH (G K) (M K F) q
abbrev contMap (q : ℕ) {F H : C K} (f : F ⟶ H) :=
  continuousCohomologyMap (MonoidHom.id (G K)) continuous_id (fmap K f) (equivariant K f) q

def comparison [EnoughInjectives (C K)] : Prop :=
  ∀ q : ℕ, ∃ e : ∀ F : C K, ((ΓK K).rightDerived q).obj F ≃+ contH K q F,
    ∀ {F H : C K} (f : F ⟶ H) x,
      e H (((ΓK K).rightDerived q).map f x) = contMap K q f (e F x)
end
end GeoVolumeTwo.ETA02

namespace Specs.GeoVolumeTwo.ETA02
open _root_.GeoVolumeTwo.ETA02
def field : Prop :=
  EtaFiniteField.finiteContinuous.{u} ∧ EtaFiniteField.fullyFaithful.{u} ∧
  EtaFiniteField.essentiallySurjective.{u} ∧ EtaGalSheaf.actionLawAb.{u} ∧
  EtaGalSheaf.fullFaithAb.{u} ∧ EtaGalSheaf.essentialAb.{u} ∧
  EtaGalSheaf.exactnessAb.{u} ∧ EtaGalSheaf.globalsAb.{u} ∧
  ∀ (K : Type u) [Field K], ∃ _ : EnoughInjectives (C K), ∃ _ : Fact (Law K), comparison K
end Specs.GeoVolumeTwo.ETA02
