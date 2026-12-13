import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatDeform
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatAlgebra
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatThick
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBundleMatrix
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Noetherian.Nilpotent

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry
open Specs.GeoVolumeTwo.EtaTorsorParam
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open GeoVolumeTwo.EtaFlatLift GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaBundleMatrix
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatDeform
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {C : Charts (.of R)} {Z : Over (P (.of R)).left} {M : Type u}
  {r s : ℕ} {e : ℤ} (q : A →ₐ[R] B)
  {W : (total Z (test R A)).Etale} {V : (total Z (test R B)).Etale}
  {ρ : M → (W ⟶ W)} {σ : M → (V ⟶ V)}

private lemma totalSquare (Z : Over (P (.of R)).left) :
    IsPullback (changeTotal Z (along q)) (pullback.snd _ (test R B).hom)
      (pullback.snd _ (test R A).hom) (along q).left := by
  apply IsPullback.of_right _ (by simp [changeTotal])
    (IsPullback.of_hasPullback (Z.hom ≫ (P (.of R)).hom) (test R A).hom)
  rw [Over.w]
  simp only [changeTotal,pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

private lemma reduction
    (i : (Etale.change (changeTotal Z (along q))).obj W ≅ V)
    (hi : ∀ m, (Etale.change (changeTotal Z (along q))).map (ρ m) ≫ i.hom = i.hom ≫ σ m) :
    ∃ g : V.left ⟶ W.left, IsPullback g V.hom W.hom (changeTotal Z (along q)) ∧
      ∀ m, g ≫ (ρ m).left = (σ m).left ≫ g := by
  let j : V.left ≅ pullback W.hom (changeTotal Z (along q)) :=
    ⟨i.inv.left,i.hom.left,congrArg (fun f => f.left) i.inv_hom_id,
      congrArg (fun f => f.left) i.hom_inv_id⟩
  have hj : j.hom ≫ pullback.snd _ _ = V.hom := MorphismProperty.Over.w i.inv
  refine ⟨j.hom ≫ pullback.fst _ _, .of_iso_pullback ⟨?_⟩ j rfl hj, ?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hj]
  intro m
  have h : i.inv ≫ (Etale.change (changeTotal Z (along q))).map (ρ m) = σ m ≫ i.inv := by
    rw [← cancel_mono i.hom,Category.assoc,hi,Iso.inv_hom_id_assoc,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hh := congrArg (fun f => f.left ≫ pullback.fst W.hom (changeTotal Z (along q))) h
  change (i.inv.left ≫ ((Etale.change (changeTotal Z (along q))).map (ρ m)).left) ≫ pullback.fst _ _ = ((σ m).left ≫ i.inv.left) ≫ pullback.fst _ _ at hh
  simpa [j,Etale.change] using hh

private lemma coefficients (a : Coeff r s (test R B).left) (N : Pencil (.of A) r s)
    (h : ∀ i j k, q (N i j k) = pencil (R := R) a i j k) :
    ∃ b : Coeff r s (test R A).left, pencil (R := R) b = N ∧ coeffPull (along q).left b = a := by
  refine ⟨fun i j k => (Scheme.ΓSpecIso (.of A)).inv (N i j k), ?_, ?_⟩
  · funext i j k
    exact (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.apply_symm_apply _
  funext i j k
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom q.toRingHom)).appTop)
    (N i j k) = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (.of B)).inv (q (N i j k)) = _
  rw [h]
  exact (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm_apply_apply _

variable {g : V.left ⟶ W.left} (h : IsPullback g V.hom W.hom (changeTotal Z (along q)))
  (hg : ∀ m, g ≫ (ρ m).left = (σ m).left ≫ g)
  {D : Probe C} (t : D.overBase ⟶ test R B)

include hg in
private lemma action (m : M) (x : sections W (t ≫ along q)) :
    (localChange q g h t).appTop (translate (t ≫ along q) (ρ m) x) =
      translate t (σ m) ((localChange q g h t).appTop x) := by
  have eq : localChange q g h t ≫ ((Etale.change (onProbe Z (t ≫ along q))).map (ρ m)).left =
      ((Etale.change (onProbe Z t)).map (σ m)).left ≫ localChange q g h t := by
    apply pullback.hom_ext <;> simp [localChange,Etale.change,hg]
  exact congrArg (fun l => Scheme.Hom.appTop l x) eq

private lemma scalarChange (x : D.ring) :
    (localChange q g h t).appTop
      (inclusion W (t ≫ along q) ((pullback.snd Z.hom D.p).appTop x)) =
      inclusion V t ((pullback.snd Z.hom D.p).appTop x) := by
  change (localChange q g h t ≫ pullback.snd _ _).appTop _ = _
  rw [localChange,pullback.lift_snd]

/-- Agreement on the ordered columns forces agreement on the entire quotient. -/
private lemma allElements {b : Coeff r s (test R A).left}
    (L : Quotients W e b C) (Q : Quotients V e (coeffPull (along q).left b) C)
    (gen : ∀ j, (localChange q g h t).appTop
      (L.b D (t ≫ along q) (Submodule.Quotient.mk (Pi.single j 1))) =
        Q.b D t (Submodule.Quotient.mk (Pi.single j 1)))
    (x : D.E (coeffPull t.left (coeffPull (along q).left b))) :
    (localChange q g h t).appTop (L.b D (t ≫ along q) x) = Q.b D t x := by
  obtain ⟨w,rfl⟩ := (D.rel (coeffPull t.left (coeffPull (along q).left b))).range.mkQ_surjective x
  have hw : w = ∑ j, w j • (Pi.single j 1 : Fin r → D.ring) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hw,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,L.scalar,Q.scalar,map_mul,scalarChange,Submodule.mkQ_apply,gen]

include hg in
private lemma carry {c : Coeff r s D.V} (l : D.E c ≃+ sections W (t ≫ along q))
    (b : D.E c ≃+ sections V t) (d : Data Z M r s D)
    (hl : Carries (t ≫ along q) ρ l d)
    (eq : ∀ x, (localChange q g h t).appTop (l x) = b x) : Carries t σ b d := by
  obtain ⟨hc,hl⟩ := hl
  subst c
  obtain ⟨mul,one,str,act⟩ := hl
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro x y
    change b (d.mul x y) = b x * b y
    rw [← eq, mul,map_mul,eq,eq]
  · change b d.one = 1
    rw [← eq,one,map_one]
  · intro z
    change b (d.str z) = _
    rw [← eq,str]
    change (localChange q g h t ≫ pullback.snd _ _).appTop z = _
    rw [localChange,pullback.lift_snd]
  · intro m x
    change b (d.act m x) = translate t (σ m) (b x)
    rw [← eq,act,action q h hg,eq]

private lemma thick [IsArtinianRing A] (hq : Function.Surjective q)
    (hn : IsNilpotent (RingHom.ker q)) (Z : Over (P (.of R)).left) :
    IsClosedImmersion (changeTotal Z (along q)) ∧ Surjective (changeTotal Z (along q)) := by
  have hi : IsClosedImmersion (along q).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q.toRingHom) hq
  have hs : Surjective (along q).left := by
    constructor
    change Function.Surjective (PrimeSpectrum.comap q.toRingHom)
    rw [← Set.range_eq_univ,range_comap_of_surjective _ _ hq,
      PrimeSpectrum.zeroLocus_eq_univ_iff]
    exact (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian (RingHom.ker q))).mp hn
  exact ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion) (totalSquare q Z).flip hi,
    MorphismProperty.of_isPullback (P := @Surjective) (totalSquare q Z).flip hs⟩

/-- Lift the presentation using the comparison for the specified equivariant
reduction, then recover the operations on every affine probe. -/
theorem infinitesimalBridge : Specs.GeoVolumeTwo.EtaFlatDeform.InfinitesimalBridge.{u} := by
  intro R _ _ _ C Z hf hflat hfp M _ _ e r s A B _ _ _ _ _ _ _ _ q hq hn a d hd
  have : IsAffine (test R B).left := inferInstanceAs (IsAffine (Spec (.of B)))
  have : IsAffine (test R A).left := inferInstanceAs (IsAffine (Spec (.of A)))
  obtain ⟨I⟩ := EtaFlatLift.comparison C Z hf hflat hfp
  obtain ⟨V,σ,hV,Q,hQ⟩ := EtaFlatLift.decode hf hflat hfp hd
  obtain ⟨hi,hs⟩ := thick q hq hn Z
  obtain ⟨W,ρ,hW,i,hi'⟩ := EtaFlatThick.liftAcross (changeTotal Z (along q)) V σ hV
  obtain ⟨g,h,hg⟩ := reduction q i hi'
  have : IsFinite V.hom := hV.1
  have : IsFinite W.hom := hW.1
  obtain ⟨p,hp,_,ht,_,_,he⟩ := I.compare q W V g h
  obtain ⟨j,hj⟩ := he e
  obtain ⟨v,hv,_⟩ := (I.view V e).complete a Q
  have pres := ((I.view V e).presents a v).mpr ⟨Q,hv⟩
  let φ : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom q.toRingHom
  let T : BaseExtension (P (.of A)).hom φ := ⟨_,p,(P (.of B)).hom,hp⟩
  obtain ⟨_,w,N,_,hw,red,mat⟩ := EtaBundleMatrix.liftPresentation φ hq hn
    (I.geom A).q (I.geom A).coordinates T (I.geom B).q ht _ (I.bundle W e)
    _ j v (pencil (R := R) a) pres
  obtain ⟨b,hb,hba⟩ := coefficients q a N mat
  rw [← hb] at hw
  obtain ⟨L,hL⟩ := ((I.view W e).presents b w).mp hw
  obtain ⟨c,⟨hc,mc⟩,_⟩ := EtaFlatLift.encode hf hflat hfp ρ hW L
  refine ⟨b,c,hc,hba,?_⟩
  subst a
  have valid : Valid e (coeffPull (along q).left b) (restrict c (along q)) :=
    (EtaFlatLift.restriction hf hflat hfp (along q) hc).1
  apply (EtaFlatLift.encode hf hflat hfp σ hV Q).unique _ ⟨hd,hQ⟩
  refine ⟨valid,?_⟩
  intro D t
  apply carry q h hg t (L.b D (t ≫ along q)) _ _ (mc D (t ≫ along q))
  apply allElements q h t L Q
  intro k
  rw [hL,hv,← hj,red]

end GeoVolumeTwo.EtaFlatDeform
