import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbFunctor
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
noncomputable section

namespace GeoVolumeTwo.HilbFunctor
open GeoVolumeTwo.Hilb

def presheaf : Specs.GeoVolumeTwo.HilbFunctor.presheafType.{u} := @Hilb.presheaf
def universal : Specs.GeoVolumeTwo.HilbFunctor.universalType.{u} := @Hilb.universal

variable {B T U V : Scheme.{u}}

lemma pullDegree {p : V ⟶ T} {g : U ⟶ T} {W : Scheme.{u}} {a : W ⟶ V}
    {b : W ⟶ U} (sq : IsPullback a b p g) {d : ℕ} (h : Degree p d) : Degree b d := by
  obtain ⟨hf, ht, hp, hd⟩ := h
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq hf,
    MorphismProperty.of_isPullback (P := @Flat) sq ht,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hp,
    fun x => (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x).trans (hd _)⟩

lemma kerSquare (j : V ⟶ T) [IsClosedImmersion j] (g : U ⟶ T) :
    ∃ a, IsPullback a (pullback.snd j g).ker.subschemeι j g := by
  let i := pullback.snd j g
  refine ⟨inv i.toImage ≫ pullback.fst j g, ?_⟩
  apply IsPullback.of_iso_pullback _ (asIso i.toImage).symm
  · rfl
  · change inv i.toImage ≫ i = i.imageι
    rw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]
  · constructor
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    change inv i.toImage ≫ i = i.imageι
    rw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]

lemma squareKer {W : Scheme.{u}} {a : W ⟶ V} {b : W ⟶ U} {j : V ⟶ T} {g : U ⟶ T}
    (sq : IsPullback a b j g) : (pullback.snd j g).ker = b.ker := by
  rw [← sq.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]

section
variable (X : Over B) {R S Q : Over B}

lemma changeSquare (f : R ⟶ S) :
    IsPullback (change X f) (proj X R) (proj X S) f.left := by
  have big : IsPullback (change X f ≫ pullback.fst X.hom S.hom)
      (proj X R) X.hom (f.left ≫ S.hom) := by
    rw [Over.w, change, pullback.lift_fst]
    exact .of_hasPullback _ _
  exact big.of_right (by unfold change; exact pullback.lift_snd _ _ _)
    (.of_hasPullback _ _)

lemma changeId (S : Over B) : change X (𝟙 S) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [change, proj]

lemma changeComp (f : R ⟶ S) (g : Q ⟶ R) :
    change X (g ≫ f) = change X g ≫ change X f := by
  apply pullback.hom_ext <;> simp [change, proj]

end

open private AlgebraicGeometry.Scheme.Hom.finrank_eq_of_isAffine
  AlgebraicGeometry.IsAffine.finrank from Mathlib.AlgebraicGeometry.Morphisms.FlatRank

theorem laws : Specs.GeoVolumeTwo.HilbFunctor.laws.{u} := by
  intro B X d
  constructor
  · intro T U f I
    obtain ⟨a, sq⟩ := kerSquare I.val.subschemeι (change X f)
    exact pullDegree (sq.paste_vert (changeSquare X f)) I.property
  · intro T I
    have sq : IsPullback (𝟙 _) I.subschemeι I.subschemeι (change X (𝟙 T)) := by
      rw [changeId]; exact .of_id_fst
    exact (squareKer sq).trans I.ker_subschemeι
  · intro T U V f g I
    obtain ⟨a, sq⟩ := kerSquare I.subschemeι (change X f)
    have sq' := (IsPullback.of_hasPullback (inverseIdeal X f I).subschemeι
      (change X g)).paste_horiz sq
    rw [← changeComp] at sq'
    exact squareKer sq'

/-- The Hilbert functor, with the law proofs supplied. -/
def hilb {B : Scheme.{u}} (X : Over B) (d : ℕ) : (Over B)ᵒᵖ ⥤ Type u :=
  presheaf X d (laws X d)

theorem classifies : Specs.GeoVolumeTwo.HilbFunctor.classifies.{u} := by
  intro B X d h H r T f
  have e := r.homEquiv_comp f (𝟙 H)
  rw [Category.comp_id] at e
  exact congrArg (fun I : Family X d T => I.val) e

lemma chartCriterion {R A : CommRingCat.{u}} (φ : R ⟶ A) (d : ℕ) :
    ChartRank φ d ↔ φ.hom.Finite ∧ φ.hom.Flat ∧ φ.hom.FinitePresentation ∧
      ∀ x, φ.hom.finrank x = d := by
  let := φ.hom.toAlgebra
  have hr : φ.hom.finrank = Module.rankAtStalk A := by
    exact RingHom.finrank_algebraMap (R := R) (S := A)
  rw [hr]
  constructor
  · rintro ⟨hp, hf, hd⟩
    exact ⟨inferInstanceAs (Module.Finite R A), hf,
      (Module.FinitePresentation.iff_finitePresentation_of_finite R A).mp hp, hd⟩
  · rintro ⟨h, hf, hp, hd⟩
    have : Module.Finite R A := h
    exact ⟨(Module.FinitePresentation.iff_finitePresentation_of_finite R A).mpr hp, hf, hd⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma affineLocal (p : V ⟶ T) [IsAffine T] [IsAffineHom p] (d : ℕ) :
    Degree p d ↔ ChartRank p.appTop d := by
  have : IsAffine V := isAffine_of_isAffineHom p
  rw [chartCriterion]
  constructor
  · rintro ⟨hf, ht, hp, hd⟩
    refine ⟨p.finite_appTop, p.flat_appTop,
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp hp, ?_⟩
    intro x
    obtain ⟨s, rfl⟩ := T.isoSpec.hom.surjective x
    exact (p.finrank_eq_of_isAffine s).symm.trans (hd s)
  · rintro ⟨hf, ht, hp, hd⟩
    have h₁ : IsFinite p :=
      (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mpr ⟨inferInstance, hf⟩
    have h₂ : Flat p := (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr ht
    exact ⟨h₁, h₂, (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr hp,
      fun s => (p.finrank_eq_of_isAffine s).trans (hd _)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem affineCriterion : Specs.GeoVolumeTwo.HilbFunctor.affineCriterion.{u} := by
  intro Y S p d
  constructor
  · intro hp
    have := hp.1
    refine ⟨inferInstance, ?_⟩
    intro U hU j hj
    exact (affineLocal _ d).mp (pullDegree (.of_hasPullback p j) hp)
  · rintro ⟨ha, hc⟩
    have h (i : S.affineCover.I₀) : Degree (pullback.snd p (S.affineCover.f i)) d :=
      (affineLocal _ d).mpr (hc _ _)
    have hf : IsFinite p :=
      (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) S.affineCover).mpr
        fun i => (h i).1
    have ht : Flat p :=
      (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) S.affineCover).mpr
        fun i => (h i).2.1
    have hp : LocallyOfFinitePresentation p :=
      (IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation)
        S.affineCover).mpr fun i => (h i).2.2.1
    refine ⟨hf, ht, hp, fun s => ?_⟩
    obtain ⟨x, hx⟩ := S.affineCover.covers s
    exact (congrArg p.finrank hx.symm).trans
      ((p.finrank_pullback_snd _ x).symm.trans ((h _).2.2.2 x))

theorem idealDescription : Specs.GeoVolumeTwo.HilbFunctor.idealDescription.{u} := by
  intro B X d T
  exact ⟨Equiv.subtypeEquivRight (fun I => affineCriterion (I.subschemeι ≫ proj X T) d),
    fun _ => rfl⟩

end GeoVolumeTwo.HilbFunctor
