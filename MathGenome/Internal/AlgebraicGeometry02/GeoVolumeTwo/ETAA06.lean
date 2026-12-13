import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaAffineEfface
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA06

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA06
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
attribute [local instance] HasDerivedCategory.standard

theorem affine : Specs.GeoVolumeTwo.ETAA06.affine.{u} := EtaAffineEfface.vanishing
open EtaAbsoluteClosed
open GeoVolumeTwo.Etale.Derived

variable {R : Type u} [CommRing R] [Finite R] {Z X : Scheme.{u}}

/-- Evaluate the restriction to a chart via cohomology of its closed fibre. -/
lemma onChart (i : Z ⟶ X) [IsClosedImmersion i] (I : ModSheaf X R) [Injective I]
    {U : X.Opens} (hu : IsAffineOpen U) (q : ℕ) (hq : 0 < q) :
    IsZero (groupAt ((inverseImage (ModuleCat.{u} R) i).obj I) (obj (i ⁻¹ᵁ U)) q) := by
  let c : continuousChange.{u} := EtaImages.continuity.1
  obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c).2 R
  have := ((EtaSlice.modules R c s).1 U.ι).2.2.2
  have : IsAffine U.toScheme := hu
  have : IsAffine (i ⁻¹ᵁ U).toScheme := hu.preimage i
  let J := (inverseImage (ModuleCat.{u} R) U.ι).obj I
  let K := (inverseImage (ModuleCat.{u} R) (i ∣_ U)).obj J
  let e : (inverseImage (ModuleCat.{u} R) (i ⁻¹ᵁ U).ι).obj
      ((inverseImage (ModuleCat.{u} R) i).obj I) ≅ K :=
    (inverseComp (c := c) s.adj (i ⁻¹ᵁ U).ι i _ rfl).symm.app I ≪≫
      (inverseComp (c := c) s.adj (i ∣_ U) U.ι _ (morphismRestrict_ι i U).symm).app I
  let T := (i ⁻¹ᵁ U).toScheme
  obtain ⟨_,ev,_⟩ := (EtaSlice.modules R c s).2.1 q
  let b := ev (identityObject T)
  let a := ev (obj (i ⁻¹ᵁ U))
  exact (affine R (i ∣_ U) J q hq).of_iso
    (a.app _ ≪≫ (H _ T q).mapIso (e ≪≫ (EtaImages.inverseId _ (c := c) s.adj T).app K) ≪≫
      (b.app K).symm)

instance monoChart (U : Z.Opens) : Mono (toId (obj U)) where
  right_cancellation := by
    intro W f g _
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono U.ι).mp
    exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

/-- Identify the intersection used in the étale Mayer–Vietoris sequence. -/
def overlap (U V : Z.Opens) :
    pullback (toId (obj U)) (toId (obj V)) ≅ obj (U ⊓ V) := by
  let a := toId (obj U)
  let b := toId (obj V)
  have sq : IsPullback (pullback.fst a b).left (pullback.snd a b).left U.ι V.ι :=
    ((IsPullback.of_hasPullback a b).map (Scheme.Etale.forget Z)).map (Over.forget Z)
  let t := isPullback_opens_inf U V
  refine MorphismProperty.Over.isoMk (sq.isoPullback ≪≫ t.isoPullback.symm) ?_
  change (sq.isoPullback.hom ≫ t.isoPullback.inv) ≫ (U ⊓ V).ι = (pullback a b).hom
  rw [← Z.homOfLE_ι (show U ⊓ V ≤ U from inf_le_left), Category.assoc,
    t.isoPullback_inv_fst_assoc, sq.isoPullback_hom_fst_assoc]
  exact MorphismProperty.Over.w (pullback.fst a b)

theorem twoOpens : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u} := by
  intro R _ _ Z X i _ U V hU hV hUV cover I _ q hq
  cases q with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    let F := (inverseImage (ModuleCat.{u} R) i).obj I
    let A := i ⁻¹ᵁ U
    let B := i ⁻¹ᵁ V
    let a := toId (obj A)
    let b := toId (obj B)
    have cov : Set.range a.left ∪ Set.range b.left = Set.univ := by
      change Set.range A.ι ∪ Set.range B.ι = Set.univ
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      apply Set.eq_univ_of_forall
      intro z
      change i z ∈ U ⊔ V
      rw [cover]
      trivial
    have hAB : IsZero (groupAt F (obj (A ⊓ B)) n) := by
      have h := onChart i I hUV n hn
      rw [Scheme.Hom.preimage_inf] at h
      exact h
    have hpb : IsZero (groupAt F (pullback a b) n) :=
      hAB.of_iso (((classes (ModuleCat.{u} R) Z n).obj F).mapIso (overlap A B).symm.op)
    obtain ⟨δ,_,_,_,he⟩ := (EtaCech.mayerVietorisMod R Z F a b cov).2 n
    have m := he.mono_g (hpb.eq_zero_of_src δ)
    let P := (classes (ModuleCat.{u} R) Z (n+1)).obj F
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => joint (P.map a.op) (P.map b.op) m x y ?_ ?_⟩
    · have := ModuleCat.isZero_iff_subsingleton.mp (onChart i I hU (n+1) (by omega))
      exact this.elim _ _
    · have := ModuleCat.isZero_iff_subsingleton.mp (onChart i I hV (n+1) (by omega))
      exact this.elim _ _

end GeoVolumeTwo.ETAA06
