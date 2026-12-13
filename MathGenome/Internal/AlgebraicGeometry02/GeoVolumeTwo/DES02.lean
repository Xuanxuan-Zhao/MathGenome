import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RelSpec
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModules

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.QuasiCoherentAffineTest Specs.GeoVolumeTwo.RelSpec
universe u t
noncomputable section
namespace GeoVolumeTwo.DES02
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S)

theorem restricts : Restricts f := by
  intro A
  let X := fun i => (affinePull (f i)).obj A
  let p := fun i => projection A.obj (f i)
  have h (i : ι) : IsPullback (p i) (X i).obj.hom A.obj.hom (f i) :=
    IsPullback.of_hasPullback _ _
  let D : Datum f X := {
    rel := fun {_ i j} x y => x ≫ p i = y ≫ p j
    base := by
      intro Z i j x y e
      rw [← (h i).w, ← (h j).w, ← Category.assoc, ← Category.assoc, e]
    lift := by
      intro Z i j x b e
      have w : (x ≫ p i) ≫ A.obj.hom = b ≫ f j := by rw [Category.assoc, (h i).w, e]
      refine ⟨(h j).lift _ _ w, ⟨(h j).lift_snd _ _ _, ((h j).lift_fst _ _ _).symm⟩, ?_⟩
      rintro y ⟨hy, ey⟩
      exact (h j).hom_ext (ey.symm.trans ((h j).lift_fst _ _ _).symm)
        (hy.trans ((h j).lift_snd _ _ _).symm)
    natural := by
      intro Z W i j x y e a
      rw [Category.assoc, Category.assoc, e]
    symm := by intros; exact Eq.symm ‹_›
    trans := by intro Z i j k x y z e l; exact e.trans l }
  exact ⟨D, ⟨p, h, by intros; rfl⟩, fun _ => rfl⟩

variable (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S)
include hf in
lemma amalgamate {B : Scheme.{u}} (a : ∀ i, T i ⟶ B)
    (ha : ∀ i j (Z : Scheme.{u}) (x : Z ⟶ T i) (y : Z ⟶ T j),
      x ≫ f i = y ≫ f j → x ≫ a i = y ≫ a j) :
    ∃! b : S ⟶ B, ∀ i, f i ≫ b = a i := by
  have h : (Presieve.ofArrows T f).IsSheafFor (yoneda.obj B) :=
      ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.fpqcTopology) (yoneda.obj B)).isSheafFor _
          (Precoverage.generate_mem_toGrothendieck hf))
  exact (Presieve.isSheafFor_arrows_iff _ _).mp h a ha

include hf in
lemma ext_fpqc {B : Scheme.{u}} {a b : S ⟶ B} (h : ∀ i, f i ≫ a = f i ≫ b) : a = b :=
  (amalgamate f hf (fun i => f i ≫ b) (by
    intro i j Z x y e
    rw [← Category.assoc, ← Category.assoc, e])).unique h (fun _ => rfl)

include hf in
theorem affineMaps : AffineMaps f := by
  intro X Y D E A B P Q a
  have hp := Precoverage.mem_coverings_of_isPullback f hf A.obj.hom P.p
    (fun i => (X i).obj.hom) P.square
  constructor
  · intro ha
    obtain ⟨b, hb, hu⟩ := amalgamate P.p hp (fun i => (a i).hom.left ≫ Q.p i) (by
      intro i j Z x y e
      rw [← Category.assoc, ← Category.assoc]
      exact (Q.exactRel _ _).mp (ha x y ((P.exactRel x y).mpr e)))
    have w : b ≫ B.obj.hom = A.obj.hom := by
      apply ext_fpqc P.p hp
      intro i
      rw [← Category.assoc, hb, Category.assoc, (Q.square i).w, ← Category.assoc,
        Over.w, (P.square i).w]
    refine ⟨ObjectProperty.homMk (Over.homMk b w), fun i => (hb i).symm, ?_⟩
    intro c hc
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact hu c.hom.left (fun i => (hc i).symm)
  · rintro ⟨b, hb, _⟩ Z i j x y e
    apply (Q.exactRel _ _).mpr
    rw [Category.assoc, Category.assoc, hb, hb, ← Category.assoc, ← Category.assoc,
      (P.exactRel x y).mp e]


def Solution.change {X : ∀ i, Aff (T i)} {D : Datum f X} {A B : Aff S}
    (P : Solution D A) (e : A ≅ B) : Solution D B where
  p i := P.p i ≫ e.hom.hom.left
  square i := by
    let k := (Over.forget S).mapIso ((affine S).ι.mapIso e)
    refine (P.square i).of_iso (.refl _) k (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]; rfl
    · simp
    · rw [Iso.refl_hom, Category.comp_id]
      exact (Over.w e.hom.hom).symm
    · simp
  exactRel := by
    intro Z i j x y
    have : IsIso e.hom.hom.left := (Over.forget S).map_isIso ((affine S).ι.map e.hom)
    rw [P.exactRel, ← Category.assoc, ← Category.assoc, cancel_mono]

theorem algebras_of_affine (ho : AffineObjects f) (hm : AffineMaps f)
    [∀ U : Scheme.{u}, (direct U).IsEquivalence] : Algebras f := by
  constructor
  · intro L D
    obtain ⟨A, ⟨P⟩⟩ := ho _ D
    exact ⟨(direct S).obj (op A), ⟨P.change f
      ((direct S).asEquivalence.unitIso.app (op A)).unop.symm⟩⟩
  · intro L K D E A B P Q a
    rw [hm P Q (fun i => spatial (a i))]
    have bij : Function.Bijective (fun b : B ⟶ A => spatial b) := by
      constructor
      · intro b c h
        apply (direct S).inv.map_injective
        exact Quiver.Hom.unop_inj h
      · intro b
        refine ⟨(direct S).inv.preimage b.op, ?_⟩
        dsimp only [spatial]
        rw [Functor.map_preimage]
        rfl
    constructor
    · rintro ⟨b, hb, hu⟩
      obtain ⟨c, rfl⟩ := bij.2 b
      exact ⟨c, hb, fun d hd => bij.1 (hu _ hd)⟩
    · rintro ⟨b, hb, hu⟩
      refine ⟨spatial b, hb, ?_⟩
      intro c hc
      obtain ⟨d, rfl⟩ := bij.2 c
      exact congrArg spatial (hu d hc)

include hf in
lemma kernel_le {U V : Scheme.{u}} (a : U ⟶ S) (b : V ⟶ S) [IsClosedImmersion a]
    (h : ∀ i, (pullback.snd a (f i)).ker ≤ (pullback.snd b (f i)).ker) : a.ker ≤ b.ker := by
  let p := fun i => pullback.fst b (f i)
  let q := fun i => pullback.snd b (f i)
  have hp := Precoverage.mem_coverings_of_isPullback f hf b p q
    (fun _ => IsPullback.of_hasPullback _ _)
  let l := fun i => IsClosedImmersion.lift _ _ (h i) ≫ pullback.fst a (f i)
  have w (i : ι) : l i ≫ a = p i ≫ b := by
    dsimp only [l, p]
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      IsClosedImmersion.lift_fac, pullback.condition]
  obtain ⟨c,hc,_⟩ := amalgamate p hp l (by
    intro i j Z x y e
    rw [← cancel_mono a, Category.assoc x, Category.assoc y, w, w,
      ← Category.assoc, ← Category.assoc, e])
  have e : c ≫ a = b := ext_fpqc p hp (fun i => by rw [← Category.assoc, hc, w])
  rw [← e]
  exact Scheme.Hom.le_ker_comp _ _

lemma closed_spec {R A B : CommRingCat.{u}} (g : Spec B ⟶ Spec R)
    (a : Spec A ⟶ Spec R) [Surjective g] [Flat g]
    (h : IsClosedImmersion (pullback.fst g a)) : IsClosedImmersion a := by
  refine of_pullback_fst_Spec_of_codescendsAlong (P := @IsClosedImmersion)
    (P' := @Surjective ⊓ @Flat) RingHom.FaithfullyFlat.codescendsAlong_surjective
    ?_ ?_ ⟨inferInstance, inferInstance⟩ h
  · intro _ _ φ hφ
    rwa [← flat_and_surjective_SpecMap_iff, and_comm]
  · intro _ _ φ
    exact HasAffineProperty.SpecMap_iff_of_affineAnd (P := @IsClosedImmersion)
      (Q := fun f => Function.Surjective f) IsClosedImmersion.hasAffineProperty
      RingHom.surjective_respectsIso φ


section
variable {U V W Z : Scheme.{u}} {a : U ⟶ S} {g : V ⟶ S} {p : W ⟶ U} {q : W ⟶ V}

lemma closed_iff (h : IsPullback p q a g) :
    IsClosedImmersion q ↔ IsClosedImmersion (pullback.snd a g) := by
  rw [← h.isoPullback_hom_snd, MorphismProperty.cancel_left_of_respectsIso
    (P := @IsClosedImmersion)]

lemma closed_further (h : IsPullback p q a g) (k : Z ⟶ V) :
    IsClosedImmersion (pullback.snd q k) ↔ IsClosedImmersion (pullback.snd a (k ≫ g)) :=
  closed_iff ((IsPullback.of_hasPullback q k).paste_horiz h)

lemma closed_affine {R : CommRingCat.{u}} {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (b : X ⟶ Spec R) (r : Y ⟶ Spec R) [Flat r] [Surjective r]
    (h : IsClosedImmersion (pullback.snd b r)) : IsClosedImmersion b := by
  have hr := (closed_further (IsPullback.of_hasPullback b r) Y.isoSpec.inv).mp
    (MorphismProperty.pullback_snd _ _ h)
  let v := Y.isoSpec.inv ≫ r
  have hv : IsPullback (pullback.fst b v ≫ X.isoSpec.hom) (pullback.snd b v)
      (X.isoSpec.inv ≫ b) v := by
    refine (IsPullback.of_hasPullback b v).of_iso (.refl _) X.isoSpec (.refl _) (.refl _)
      ?_ ?_ ?_ ?_ <;> simp
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) X.isoSpec.inv]
  apply closed_spec v
  rw [← hv.flip.isoPullback_hom_fst] at hr
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ _).mp hr

end

include hf in
lemma closed_fpqc {U : Scheme.{u}} (a : U ⟶ S) [IsAffineHom a]
    (h : ∀ i, IsClosedImmersion (pullback.snd a (f i))) : IsClosedImmersion a := by
  let C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) S :=
    { I₀ := ι, X := T, f := f, mem₀ := hf }
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) S.affineCover]
  intro m
  let j := S.affineCover.f m
  let b := pullback.snd a j
  have : IsAffine (pullback a j) := isAffine_of_isAffineHom b
  obtain ⟨V, fin, fac⟩ := DesModules.affine_refinement (C.pullback₂ j)
  let g := Sigma.desc V.cover.f
  have : Finite V.cover.I₀ := fin
  have (i : V.cover.I₀) : IsAffine (V.cover.X i) := inferInstanceAs (IsAffine (Spec (V.X i)))
  have : IsAffine (∐ V.cover.X) := by infer_instance
  have : Flat g := V.cover.sigma.map_prop default
  have : Surjective g := inferInstanceAs (Surjective (Sigma.desc V.cover.f))
  apply closed_affine b g
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) (sigmaOpenCover V.cover.X)]
  intro i
  change IsClosedImmersion (pullback.snd (pullback.snd b g) (Sigma.ι V.cover.X i))
  rw [closed_further (IsPullback.of_hasPullback b g), show Sigma.ι V.cover.X i ≫ g =
    V.cover.f i from Sigma.ι_comp_desc _ _, closed_further (IsPullback.of_hasPullback a j)]
  obtain ⟨k,q,_,eq⟩ := fac i
  have w : V.cover.f i ≫ j = (q ≫ pullback.fst (f k) j) ≫ f k := by
    rw [← eq, Category.assoc, Category.assoc q, pullback.condition]
    rfl
  rw [w, ← closed_further (IsPullback.of_hasPullback a (f k))]
  exact MorphismProperty.pullback_snd _ _ (h k)

include hf in
theorem closed_of_affine (ho : AffineObjects f) : Closed f := by
  intro X D h
  obtain ⟨A, ⟨P⟩⟩ := ho X D
  have : IsAffineHom A.obj.hom := A.property
  have ha := closed_fpqc f hf A.obj.hom (fun i => (closed_iff (P.square i)).mp (h i))
  have he (i : ι) : (pullback.snd A.obj.hom (f i)).ker = (X i).obj.hom.ker := by
    rw [← (P.square i).isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]
  refine ⟨A, ⟨P⟩, ha, fun U hU => A.obj.hom.app_surjective U hU, he, ?_⟩
  intro I hi
  rw [← I.ker_subschemeι]
  exact le_antisymm (kernel_le f hf _ _ (fun i => ((hi i).trans (he i).symm).le))
    (kernel_le f hf _ _ (fun i => ((he i).trans (hi i).symm).le))

theorem effective_of_objects
    (ho : ∀ {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S),
      Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S → AffineObjects f) :
    Specs.GeoVolumeTwo.DES02.effective.{u,t} := by
  refine ⟨DesModules.quasiCoherent, DesModules.finiteLocallyFree, RelSpec.duality,
    RelSpec.comparison, RelSpec.tensor, ?_⟩
  intro ι S T f hf
  exact ⟨restricts f, ho f hf, affineMaps f hf, fun [_e : ∀ U : Scheme.{u}, (direct U).IsEquivalence] =>
    algebras_of_affine f (ho f hf) (affineMaps f hf), closed_of_affine f hf (ho f hf)⟩


/- For an open cover the overlap above the i-th piece is its fibre product with the j-th base open. The graph determines the second map to the j-th piece. -/
namespace Zariski
variable {ι : Type u} {S : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ S}
variable {X : ∀ i, Aff (T i)} (D : Datum f X)
variable {i j k : ι} {Z : Scheme.{u}}

include D in
lemma refl (x : Z ⟶ (X i).obj.left) : D.rel x x := by
  obtain ⟨y,⟨_,h⟩,_⟩ := D.lift x (x ≫ (X i).obj.hom) (Category.assoc ..).symm
  exact D.trans h (D.symm h)

variable [∀ i, IsOpenImmersion (f i)]

lemma unique {x : Z ⟶ (X i).obj.left} {y y' : Z ⟶ (X j).obj.left}
    (h : D.rel x y) (h' : D.rel x y') : y = y' := by
  have w : y ≫ (X j).obj.hom = y' ≫ (X j).obj.hom := by
    rw [← cancel_mono (f j), Category.assoc, Category.assoc, ← D.base h, D.base h']
  exact (D.lift x _ ((D.base h').trans (Category.assoc ..).symm)).unique ⟨w,h⟩ ⟨rfl,h'⟩

abbrev a (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i : ι) := (X i).obj.hom ≫ f i
abbrev l (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i j : ι) :=
  pullback.fst (a X f i) (f j)
def r (i j : ι) := (D.lift (l X f i j) (pullback.snd _ _) pullback.condition).choose
omit [∀ i, IsOpenImmersion (f i)] in
lemma rel_lr (i j : ι) : D.rel (l X f i j) (r D i j) :=
  (D.lift (l X f i j) (pullback.snd _ _) pullback.condition).choose_spec.1.2

def swap (i j : ι) := pullback.lift (r D i j) (l X f i j ≫ (X i).obj.hom)
  ((D.base (D.symm (rel_lr D i j))).trans (Category.assoc ..).symm)

omit [∀ i, IsOpenImmersion (f i)] in
lemma swap_l (i j : ι) : swap D i j ≫ l X f j i = r D i j := pullback.lift_fst .. 

abbrev first (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i j k : ι) :=
  pullback.fst (l X f i j) (l X f i k)
abbrev middle (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i j k : ι) :=
  first X f i j k ≫ l X f i j
abbrev nextPoint (i j k : ι) := first X f i j k ≫ r D i j

omit [∀ i, IsOpenImmersion (f i)] in
lemma next_rel (i j k : ι) : D.rel (middle X f i j k) (nextPoint D i j k) :=
  D.natural (rel_lr D i j) _

def rotate (i j k : ι) : pullback (l X f i j) (l X f i k) ⟶
    pullback (l X f j k) (l X f j i) := by
  have w : nextPoint D i j k ≫ a X f j =
      (pullback.snd (l X f i j) (l X f i k) ≫ pullback.snd _ (f k)) ≫ f k := by
    rw [Category.assoc (pullback.snd _ _), ← pullback.condition, ← Category.assoc (pullback.snd _ _)]
    exact (D.base (D.symm (next_rel D i j k))).trans
      (congrArg (fun z => z ≫ a X f i) pullback.condition)
  exact pullback.lift (pullback.lift _ _ w) (first X f i j k ≫ swap D i j)
    (by rw [Category.assoc, swap_l]; exact pullback.lift_fst ..)

omit [∀ i, IsOpenImmersion (f i)] in
lemma rotate_middle (i j k : ι) :
    rotate D i j k ≫ middle X f j k i = nextPoint D i j k := by
  unfold middle first rotate l
  rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]

omit [∀ i, IsOpenImmersion (f i)] in
lemma rotate_rel (i j k : ι) :
    D.rel (middle X f i j k) (rotate D i j k ≫ middle X f j k i) := by
  rw [rotate_middle]
  exact next_rel D i j k

def glue : Scheme.GlueData.{u} where
  J := ι
  U i := (X i).obj.left
  V ij := pullback (a X f ij.1) (f ij.2)
  f i j := l X f i j
  f_id i := by
    let s := pullback.lift (𝟙 _) (X i).obj.hom (show 𝟙 _ ≫ a X f i = _ from Category.id_comp _)
    exact ⟨s, by rw [← cancel_mono (l X f i i), Category.assoc,
                  show s ≫ l X f i i = 𝟙 _ from pullback.lift_fst ..]; simp,
      pullback.lift_fst ..⟩
  t := swap D
  t_id i := by
    rw [← cancel_mono (l X f i i), swap_l, Category.id_comp]
    exact unique D (rel_lr D i i) (refl D _)
  t' := rotate D
  t_fac _ _ _ := pullback.lift_snd ..
  cocycle i j k := by
    rw [← cancel_mono (middle X f i j k), Category.id_comp, Category.assoc, Category.assoc]
    apply unique D _ (refl D _)
    apply D.trans (rotate_rel D i j k)
    apply D.natural
    exact D.trans (rotate_rel D j k i) (D.natural (rotate_rel D k i j) _)
  f_open _ _ := by infer_instance


abbrev inc (i : ι) := (glue D).ι i
lemma overlap (i j : ι) : IsPullback (l X f i j) (r D i j) (inc D i) (inc D j) := by
  rw [← swap_l D i j]
  exact IsPullback.of_isLimit ((glue D).vPullbackConeIsLimit i j)

lemma exactRel (x : Z ⟶ (X i).obj.left) (y : Z ⟶ (X j).obj.left) :
    D.rel x y ↔ x ≫ inc D i = y ≫ inc D j := by
  constructor
  · intro e
    let b := pullback.lift x (y ≫ (X j).obj.hom)
      (show x ≫ a X f i = (y ≫ (X j).obj.hom) ≫ f j from
        (D.base e).trans (Category.assoc ..).symm)
    have w : b ≫ l X f i j = x := pullback.lift_fst ..
    have h := D.natural (rel_lr D i j) b
    rw [w] at h
    rw [← unique D h e, ← w, Category.assoc b, (overlap D i j).w, Category.assoc b]
  · intro e
    have h := overlap D i j
    have he := D.natural (rel_lr D i j) (h.lift _ _ e)
    rwa [h.lift_fst, h.lift_snd] at he

lemma glue_map : ∃ b : (glue D).glued ⟶ S, ∀ i, inc D i ≫ b = a X f i := by
  have h := Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @Flat) _
    (glue D).openCover.mem₀
  exact (amalgamate (inc D) h (a X f)
    (fun _ _ _ x y e => D.base ((exactRel D x y).mpr e))).exists

lemma square {b : (glue D).glued ⟶ S} (hb : ∀ i, inc D i ≫ b = a X f i) (i : ι) :
    IsPullback (inc D i) (X i).obj.hom b (f i) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (hb i)
  ext z
  constructor
  · obtain ⟨j, x, rfl⟩ := (glue D).ι_jointly_surjective z
    change b (inc D j x) ∈ Set.range (f i) → inc D j x ∈ Set.range (inc D i)
    rw [← Scheme.Hom.comp_apply, hb]
    intro hx
    have hl : x ∈ Set.range (l X f j i) := by
      rw [show Set.range (l X f j i) = _ from IsOpenImmersion.range_pullbackFst (f i) (a X f j)]
      exact hx
    obtain ⟨y,rfl⟩ := hl
    exact ⟨r D j i y, congrArg (fun t : pullback (a X f j) (f i) ⟶ (glue D).glued => t y) (overlap D j i).w.symm⟩
  · rintro ⟨x, rfl⟩
    change b (inc D i x) ∈ Set.range (f i)
    rw [← Scheme.Hom.comp_apply, hb]
    exact ⟨(X i).obj.hom x, rfl⟩

theorem objects (V : S.OpenCover.{u}) : AffineObjects V.f := by
  intro X D
  obtain ⟨b,hb⟩ := glue_map D
  have ha : IsAffineHom b := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsAffineHom) V]
    intro i
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsAffineHom)
      (square D hb i).isoPullback.hom]
    exact ((square D hb i).isoPullback_hom_snd.symm ▸ (X i).property :
      IsAffineHom ((square D hb i).isoPullback.hom ≫ pullback.snd b (V.f i)))
  exact ⟨⟨Over.mk b, ha⟩, ⟨⟨inc D, square D hb, by intros; apply exactRel⟩⟩⟩

end Zariski

/- Representability on a refinement. A chart over Y represents the matching families with a specified map to Y. Two chart points correspond exactly when they define the same family and the same point of Y. -/
namespace Matching
variable {f} {X : ∀ i, Aff (T i)} (D : Datum f X)
  {Z W U Y : Scheme.{u}}

/-- A section of the descended functor of points with values on all lifts
of the test scheme into members of the covering. -/
@[ext] structure Section (Z : Scheme.{u}) where
  s : Z ⟶ S
  val {W : Scheme.{u}} {i : ι} (a : W ⟶ Z) (b : W ⟶ T i) (e : a ≫ s = b ≫ f i) :
    W ⟶ (X i).obj.left
  fac {W : Scheme.{u}} {i : ι} (a : W ⟶ Z) (b : W ⟶ T i) (e : a ≫ s = b ≫ f i) :
    val a b e ≫ (X i).obj.hom = b
  compat {W : Scheme.{u}} {i j : ι} (a : W ⟶ Z) (b : W ⟶ T i) (c : W ⟶ T j)
      (e : a ≫ s = b ≫ f i) (e' : a ≫ s = c ≫ f j) : D.rel (val a b e) (val a c e')
  nat {W U : Scheme.{u}} {i : ι} (a : W ⟶ Z) (b : W ⟶ T i) (e : a ≫ s = b ≫ f i)
      (k : U ⟶ W) : k ≫ val a b e = val (k ≫ a) (k ≫ b) (by simp [e])

variable {D}
namespace Section
lemma eq {m n : Section D Z} (e : m.s = n.s)
    (h : ∀ {W : Scheme.{u}} {i : ι} (a : W ⟶ Z) (b : W ⟶ T i) (p q),
      m.val a b p = n.val a b q) : m = n := by
  cases m; cases n; dsimp at e; subst_vars
  refine Section.ext rfl ?_
  apply heq_of_eq
  funext W i a b p
  exact h a b p p


def pull (m : Section D Z) (k : W ⟶ Z) : Section D W where
  s := k ≫ m.s
  val a b e := m.val (a ≫ k) b (by rw [Category.assoc,e])
  fac a b e := m.fac _ _ _
  compat a b c e e' := m.compat _ _ _ _ _
  nat a b e l := by rw [m.nat]; simp only [Category.assoc]

lemma pull_comp (m : Section D Z) (k : W ⟶ Z) (l : U ⟶ W) :
    (m.pull k).pull l = m.pull (l ≫ k) := by
  apply Section.eq
  · exact (Category.assoc ..).symm
  · intro W i a b p q; simp [pull, Category.assoc]

lemma pull_id (m : Section D Z) : m.pull (𝟙 Z) = m := by
  apply Section.eq
  · exact Category.id_comp _
  · intro W i a b p q; simp [pull]

variable (D)
def ofPoint {i : ι} (x : Z ⟶ (X i).obj.left) : Section D Z where
  s := x ≫ (X i).obj.hom ≫ f i
  val a b e := (D.lift (a ≫ x) b ((Category.assoc ..).trans e)).choose
  fac a b e := (D.lift (a ≫ x) b ((Category.assoc ..).trans e)).choose_spec.1.1
  compat a b c e l := D.trans
    (D.symm (D.lift (a ≫ x) b ((Category.assoc ..).trans e)).choose_spec.1.2)
    (D.lift (a ≫ x) c ((Category.assoc ..).trans l)).choose_spec.1.2
  nat a b e k := by
    apply (D.lift ((k ≫ a) ≫ x) (k ≫ b) (by simp [e])).choose_spec.2
    have h := (D.lift (a ≫ x) b ((Category.assoc ..).trans e)).choose_spec.1
    constructor
    · rw [Category.assoc,h.1]
    · rw [Category.assoc k a]
      exact D.natural h.2 _

variable {D} {i j : ι}

lemma val_rel (x : Z ⟶ (X i).obj.left) (a : W ⟶ Z) (b : W ⟶ T j) (e) :
    D.rel (a ≫ x) ((ofPoint D x).val a b e) :=
  (D.lift (a ≫ x) b ((Category.assoc ..).trans e)).choose_spec.1.2

lemma val_eq (m : Section D Z) (a : W ⟶ Z) (b : W ⟶ T i) (e) :
    ofPoint D (m.val a b e) = m.pull a := by
  apply eq
  · dsimp [ofPoint,pull]
    rw [← Category.assoc, m.fac, e]
  · intro V j c d p q
    have h := val_rel (D := D) (m.val a b e) c d p
    have w := (ofPoint D (m.val a b e)).fac c d p
    have H := D.lift (c ≫ m.val a b e) d (by simp only [Category.assoc] at *; exact p)
    apply H.unique ⟨w,h⟩
    refine ⟨(m.pull a).fac _ _ _, ?_⟩
    rw [m.nat]
    exact m.compat _ _ _ _ _

lemma eval_point (D : Datum f X) (x : Z ⟶ (X i).obj.left) :
    (ofPoint D x).val (𝟙 _) (x ≫ (X i).obj.hom) (by simp [ofPoint]) = x := by
  have h := val_rel (D := D) x (𝟙 _) (x ≫ (X i).obj.hom) (by simp [ofPoint])
  rw [Category.id_comp] at h
  exact (D.lift x (x ≫ (X i).obj.hom) (Category.assoc ..).symm).unique
    ⟨(ofPoint D x).fac _ _ _, h⟩ ⟨rfl,D.trans h (D.symm h)⟩

lemma val_congr {m n : Section D Z} (h : m = n) (a : W ⟶ Z) (b : W ⟶ T i) (e e') :
    m.val a b e = n.val a b e' := by subst n; rfl

lemma rel_iff (x : Z ⟶ (X i).obj.left) (y : Z ⟶ (X j).obj.left) :
    D.rel x y ↔ ofPoint D x = ofPoint D y := by
  constructor
  · intro h
    apply eq (D.base h)
    intro W k a b p q
    have h₁ := val_rel (D := D) x a b p
    have h₂ := val_rel (D := D) y a b q
    exact (D.lift (a ≫ x) b ((Category.assoc ..).trans p)).unique
      ⟨(ofPoint D x).fac _ _ _, h₁⟩
      ⟨(ofPoint D y).fac _ _ _, D.trans (D.natural h _) h₂⟩
  · intro e
    have h := val_rel (D := D) x (𝟙 _) (y ≫ (X j).obj.hom)
      (by rw [e]; simp [ofPoint])
    rw [Category.id_comp, val_congr e _ _ _ (by simp [ofPoint]), eval_point] at h
    exact h

lemma pull_point (D : Datum f X) (x : Z ⟶ (X i).obj.left) (a : W ⟶ Z) :
    (ofPoint D x).pull a = ofPoint D (a ≫ x) := by
  have h := val_rel (D := D) x a ((a ≫ x) ≫ (X i).obj.hom) (by simp [ofPoint])
  exact ((val_eq _ _ _ _).symm.trans ((rel_iff _ _).mp h).symm)

universe v
variable {κ : Type v} {V : κ → Scheme.{u}} (p : ∀ k, V k ⟶ Z)
    (hp : Presieve.ofArrows V p ∈ Descent.fpqcPrecoverage Z)
include hp in
lemma separated {m n : Section D Z} (h : ∀ k, m.pull (p k) = n.pull (p k)) : m = n := by
  apply eq
  · exact ext_fpqc p hp (fun k => congrArg s (h k))
  · intro W i a b e e'
    apply ext_fpqc _ (Precoverage.mem_coverings_of_isPullback p hp a
      (fun k => pullback.fst a (p k)) (fun k => pullback.snd a (p k))
      (fun k => IsPullback.of_hasPullback _ _))
    intro k
    rw [m.nat, n.nat]
    have w : m.pull (pullback.fst a (p k) ≫ a) = n.pull (pullback.fst a (p k) ≫ a) := by
      rw [pullback.condition, ← pull_comp, ← pull_comp, h]
    simpa only [pull, Category.id_comp] using val_congr w (𝟙 _)
      (pullback.fst a (p k) ≫ b) (by simp [pull,e]) (by simp [pull,e'])

variable (m : ∀ k, Section D (V k)) (s₀ : Z ⟶ S) (hs : ∀ k, p k ≫ s₀ = (m k).s)
    (hm : ∀ k l (W : Scheme.{u}) (x : W ⟶ V k) (y : W ⟶ V l), x ≫ p k = y ≫ p l →
      (m k).pull x = (m l).pull y)
include hp hs hm in
lemma localValue (a : W ⟶ Z) (b : W ⟶ T i) (e : a ≫ s₀ = b ≫ f i) :
    ∃ x : W ⟶ (X i).obj.left, x ≫ (X i).obj.hom = b ∧
      ∀ k (Y : Scheme.{u}) (c : Y ⟶ W) (d : Y ⟶ V k), c ≫ a = d ≫ p k →
        ofPoint D (c ≫ x) = (m k).pull d := by
  let q := fun k => pullback.fst a (p k)
  let r := fun k => pullback.snd a (p k)
  have hq := Precoverage.mem_coverings_of_isPullback p hp a q r
    (fun _ => IsPullback.of_hasPullback _ _)
  have w (k) : r k ≫ (m k).s = (q k ≫ b) ≫ f i := by
    rw [← hs, ← Category.assoc, ← show q k ≫ a = r k ≫ p k from pullback.condition,
      Category.assoc,e,Category.assoc]
  let v := fun k => (m k).val (r k) (q k ≫ b) (w k)
  obtain ⟨x,hx,_⟩ := amalgamate q hq v (by
    intro k l Y u t h
    have h' := hm k l Y (u ≫ r k) (t ≫ r l) (by
      rw [Category.assoc, Category.assoc, ← show q k ≫ a = r k ≫ p k from pullback.condition,
        ← show q l ≫ a = r l ≫ p l from pullback.condition, ← Category.assoc,h,Category.assoc])
    dsimp only [v]
    rw [nat,nat]
    have he : (𝟙 Y) ≫ ((m k).pull (u ≫ r k)).s = (u ≫ q k ≫ b) ≫ f i := by
      simp only [pull, Category.id_comp, Category.assoc, w]
    have he' := he
    rw [h'] at he'
    simpa only [pull, Category.id_comp, ← Category.assoc, h] using
      val_congr h' _ _ he he')
  refine ⟨x, ext_fpqc q hq (fun k => ?_), ?_⟩
  · rw [← Category.assoc, hx]
    exact (m k).fac _ _ _
  intro k Y c d he
  let z := pullback.lift c d he
  have hz : z ≫ q k = c := pullback.lift_fst ..
  have hz' : z ≫ r k = d := pullback.lift_snd ..
  rw [← hz, Category.assoc, hx, ← pull_point, show ofPoint D (v k) = _ from
    val_eq (m k) (r k) (q k ≫ b) (w k), pull_comp, hz']

lemma point_ext {x y : Z ⟶ (X i).obj.left}
    (h : ofPoint D x = ofPoint D y) (w : x ≫ (X i).obj.hom = y ≫ (X i).obj.hom) :
    x = y := by
  have e := (rel_iff _ _).mpr h
  exact (D.lift x _ (show x ≫ (X i).obj.hom ≫ f i = (x ≫ (X i).obj.hom) ≫ f i from
    (Category.assoc ..).symm)).unique ⟨rfl,D.trans e (D.symm e)⟩ ⟨w.symm,e⟩

include hp hs hm in
lemma glue :
    ∃ n : Section D Z, n.s = s₀ ∧ ∀ k, n.pull (p k) = m k := by
  have H := fun {W : Scheme.{u}} {i : ι} (a : W ⟶ Z) (b : W ⟶ T i) e =>
    localValue p hp m s₀ hs hm a b e
  let n : Section D Z := {
    s := s₀
    val := fun a b e => (H a b e).choose
    fac := fun a b e => (H a b e).choose_spec.1
    compat := by
      intro W i j a b c e e'
      apply (rel_iff _ _).mpr
      apply separated _ (Precoverage.mem_coverings_of_isPullback p hp a
        (fun k => pullback.fst a (p k)) (fun k => pullback.snd a (p k))
        (fun _ => IsPullback.of_hasPullback _ _))
      intro k
      rw [pull_point,pull_point]
      exact ((H a b e).choose_spec.2 k _ _ _ pullback.condition).trans
        ((H a c e').choose_spec.2 k _ _ _ pullback.condition).symm
    nat := by
      intro W U i a b e l
      have e' : (l ≫ a) ≫ s₀ = (l ≫ b) ≫ f i := by simp [e]
      apply point_ext (D := D)
      · apply separated _ (Precoverage.mem_coverings_of_isPullback p hp (l ≫ a)
          (fun k => pullback.fst (l ≫ a) (p k)) (fun k => pullback.snd (l ≫ a) (p k))
          (fun _ => IsPullback.of_hasPullback _ _))
        intro k
        rw [pull_point,pull_point,← Category.assoc]
        exact ((H a b e).choose_spec.2 k _ _ _ (by rw [Category.assoc,pullback.condition])).trans
          ((H _ _ e').choose_spec.2 k _ _ _ pullback.condition).symm
      · rw [Category.assoc, (H a b e).choose_spec.1, (H _ _ e').choose_spec.1] }
  refine ⟨n,rfl,fun k => eq (hs k) ?_⟩
  intro W i a b e e'
  apply point_ext (D := D)
  · rw [val_eq (m k)]
    have r := (H (a ≫ p k) b (by rw [Category.assoc,hs,e'])).choose_spec.2 k W
      (𝟙 _) a (Category.id_comp _)
    rw [Category.id_comp] at r
    exact r
  · rw [fac,fac]

end Section
open Section

structure Chart (D : Datum f X) (g : Y ⟶ S) (A : Aff Y) where
  m : Section D A.obj.left
  base : m.s = A.obj.hom ≫ g
  rep {Z : Scheme.{u}} (n : Section D Z) (b : Z ⟶ Y) :
    n.s = b ≫ g → ∃! x : Z ⟶ A.obj.left, x ≫ A.obj.hom = b ∧ m.pull x = n

def Solves (D : Datum f X) (g : Y ⟶ S) := ∃ A : Aff Y, Nonempty (Chart D g A)

lemma factor (D : Datum f X) (g : Y ⟶ S) (i : ι) (b : Y ⟶ T i) (h : b ≫ f i = g) :
    Solves D g := by
  let A := (affinePull b).obj (X i)
  let q := projection (X i).obj b
  have sq : IsPullback q A.obj.hom (X i).obj.hom b := IsPullback.of_hasPullback _ _
  refine ⟨A, ⟨⟨ofPoint D q, ?_, ?_⟩⟩⟩
  · change q ≫ (X i).obj.hom ≫ f i = _
    rw [← Category.assoc,sq.w,Category.assoc,h]
  intro Z n c e
  have w : 𝟙 Z ≫ n.s = (c ≫ b) ≫ f i := by simp [h,e]
  let x := n.val _ _ w
  have hx : x ≫ (X i).obj.hom = c ≫ b := n.fac _ _ _
  have he : ofPoint D x = n := (val_eq n _ _ w).trans (pull_id _)
  refine ⟨sq.lift _ _ hx, ⟨sq.lift_snd .., ?_⟩, ?_⟩
  · rw [pull_point, sq.lift_fst]; exact he
  rintro y ⟨hy,ey⟩
  apply sq.hom_ext
  · rw [sq.lift_fst]
    rw [pull_point] at ey
    exact point_ext (ey.trans he.symm) (by rw [Category.assoc,sq.w,← Category.assoc,hy,hx])
  · rw [sq.lift_snd,hy]

variable {κ : Type v} {V : κ → Scheme.{u}} {p : ∀ k, V k ⟶ Y}
  {g : Y ⟶ S} {L : ∀ k, Aff (V k)} (C : ∀ k, Chart D (p k ≫ g) (L k))

def chartDatum : Datum p L where
  rel := fun {_ i j} x y => x ≫ (L i).obj.hom ≫ p i = y ≫ (L j).obj.hom ≫ p j ∧
    (C i).m.pull x = (C j).m.pull y
  base := by intros; exact And.left ‹_›
  lift := by
    intro Z i j x b e
    obtain ⟨y,⟨hy,ey⟩,hu⟩ := (C j).rep ((C i).m.pull x) b (by
      change x ≫ (C i).m.s = _
      rw [(C i).base, ← Category.assoc (L i).obj.hom, ← Category.assoc x, e, Category.assoc])
    refine ⟨y, ⟨hy, by rw [← Category.assoc y,hy,e],ey.symm⟩, ?_⟩
    exact fun z hz => hu z ⟨hz.1,hz.2.2.symm⟩
  natural := by
    intro Z W i j x y h a
    exact ⟨by rw [Category.assoc a, h.1, Category.assoc a], by
      rw [← pull_comp, ← pull_comp, h.2]⟩
  symm := by intro Z i j x y h; exact ⟨h.1.symm,h.2.symm⟩
  trans := by intro Z i j k x y z h e; exact ⟨h.1.trans e.1,h.2.trans e.2⟩

variable {A : Aff Y} (P : Solution (chartDatum C) A)
    (hp : Presieve.ofArrows V p ∈ Descent.fpqcPrecoverage Y)

include hp P in
lemma glue_section : ∃ m : Section D A.obj.left, m.s = A.obj.hom ≫ g ∧
    ∀ k, m.pull (P.p k) = (C k).m := by
  apply Section.glue P.p (Precoverage.mem_coverings_of_isPullback p hp A.obj.hom P.p
    (fun i => (L i).obj.hom) P.square)
  · intro k
    rw [← Category.assoc,(P.square k).w,Category.assoc,(C k).base]
  · intro i j Z x y e
    exact ((P.exactRel x y).mpr e).2

include hp P in
lemma glue_chart : Nonempty (Chart D g A) := by
  obtain ⟨m,hm,he⟩ := glue_section C P hp
  refine ⟨⟨m,hm,?_⟩⟩
  intro Z n b e
  let q := fun k => pullback.fst b (p k)
  let r := fun k => pullback.snd b (p k)
  have w (k) : q k ≫ b = r k ≫ p k := pullback.condition
  have hq := Precoverage.mem_coverings_of_isPullback p hp b q r
    (fun _ => IsPullback.of_hasPullback _ _)
  have H (k) := (C k).rep (n.pull (q k)) (r k) (by
    change q k ≫ n.s = _
    rw [e,← Category.assoc,w,Category.assoc])
  let x := fun k => (H k).choose
  have hx (k) : x k ≫ (L k).obj.hom = r k := (H k).choose_spec.1.1
  have ex (k) : (C k).m.pull (x k) = n.pull (q k) := (H k).choose_spec.1.2
  obtain ⟨z,hz,hu⟩ := amalgamate q hq (fun k => x k ≫ P.p k) (by
    intro i j W c d l
    rw [← Category.assoc c, ← Category.assoc d]
    apply (P.exactRel _ _).mp
    constructor
    · simp only [Category.assoc, ← Category.assoc (x _), hx, ← w, ← Category.assoc c, l,
        Category.assoc d]
    · rw [← pull_comp,← pull_comp,ex,ex,pull_comp,pull_comp,l])
  refine ⟨z, ⟨ext_fpqc q hq (fun k => ?_), separated q hq (fun k => ?_)⟩,?_⟩
  · rw [← Category.assoc,hz,Category.assoc,(P.square k).w,← Category.assoc,hx,w]
  · rw [pull_comp,hz,← pull_comp,he,ex]
  rintro t ⟨ht,et⟩
  apply hu
  intro k
  have l : (q k ≫ t) ≫ A.obj.hom = r k ≫ p k := by rw [Category.assoc,ht,w]
  let y := (P.square k).lift _ _ l
  have hy : y ≫ P.p k = q k ≫ t := (P.square k).lift_fst ..
  have ey : y = x k := (H k).choose_spec.2 y
    ⟨(P.square k).lift_snd .., by rw [← he,pull_comp,hy,← pull_comp,et]⟩
  exact hy.symm.trans (by rw [ey])

lemma local_of_cover (p : ∀ k, V k ⟶ Y) (hp : Presieve.ofArrows V p ∈ Descent.fpqcPrecoverage Y)
    (ho : AffineObjects p) (h : ∀ k, Solves D (p k ≫ g)) : Solves D g := by
  choose L hL using h
  let c := fun k => (hL k).some
  obtain ⟨B, ⟨Q⟩⟩ := ho _ (chartDatum c)
  exact ⟨B,glue_chart c Q hp⟩

lemma finish (h : Solves D (𝟙 S)) : ∃ A : Aff S, Nonempty (Solution D A) := by
  obtain ⟨B,⟨c⟩⟩ := h
  have hs : c.m.s = B.obj.hom := c.base.trans (Category.comp_id _)
  have inj {W : Scheme.{u}} {x y : W ⟶ B.obj.left} (e : c.m.pull x = c.m.pull y) : x = y := by
    have h₁ : (c.m.pull x).s = (x ≫ B.obj.hom) ≫ 𝟙 S := by simp [pull,hs]
    apply (c.rep _ _ h₁).unique ⟨rfl,rfl⟩
    refine ⟨?_,e.symm⟩
    simpa [pull,hs] using congrArg Section.s e.symm
  let n := fun i => ofPoint (i := i) D (𝟙 (X i).obj.left)
  have H (i) := c.rep (n i) ((X i).obj.hom ≫ f i) (by simp [n,ofPoint])
  let u := fun i => (H i).choose
  have w (i) : u i ≫ B.obj.hom = (X i).obj.hom ≫ f i := (H i).choose_spec.1.1
  have r {W : Scheme.{u}} {i : ι} (x : W ⟶ (X i).obj.left) :
      c.m.pull (x ≫ u i) = ofPoint D x := by
    rw [← pull_comp, show c.m.pull (u i) = n i from (H i).choose_spec.1.2]
    simp [n,pull_point]
  refine ⟨B,⟨⟨u,fun i => IsPullback.mk' (w i) ?_ ?_,?_⟩⟩⟩
  · intro W x y hx hy
    apply point_ext (D := D) _ hy
    rw [← r,← r,hx]
  · intro W a b e
    have l : a ≫ c.m.s = b ≫ f i := by rw [hs,e]
    refine ⟨c.m.val a b l, inj ?_, c.m.fac _ _ _⟩
    rw [r,val_eq]
  · intro W i j x y
    rw [rel_iff,← r,← r]
    exact ⟨inj,congrArg c.m.pull⟩

def Singleton : Prop :=
  ∀ {R B : CommRingCat.{u}} (φ : R ⟶ B), Flat (Spec.map φ) → Surjective (Spec.map φ) →
    AffineObjects (fun _ : Unit => Spec.map φ)

lemma objects_of_singleton (single : Singleton.{u}) (f : ∀ i, T i ⟶ S)
    (hf : Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S) : AffineObjects f := by
  intro X D
  have opn {Y : Scheme.{u}} (g : Y ⟶ S) (V : Y.OpenCover.{u})
      (h : ∀ k, Solves D (V.f k ≫ g)) : Solves D g :=
    local_of_cover V.f (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ V.mem₀)
      (Zariski.objects V) h
  apply finish
  apply opn _ S.affineCover
  intro i
  apply DesModules.Glue.affine_of_refinement hf (fun {_} g => Solves D g)
    (fun {_} => factor D) (fun {_} => opn) ?_
  intro R B g φ hφ hs h
  have hp : Presieve.ofArrows (fun _ : Unit => Spec B) (fun _ => Spec.map φ) ∈
      Descent.fpqcPrecoverage (Spec R) := by
    rw [Presieve.ofArrows_of_unique]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @Flat) hφ
  exact local_of_cover _ hp (single φ hφ hs) (fun _ => h)

end Matching

theorem effective_of_singleton (single : Matching.Singleton.{u}) :
    Specs.GeoVolumeTwo.DES02.effective.{u,t} :=
  effective_of_objects (Matching.objects_of_singleton single)

/- For one faithfully flat map of affines, apply the transition to the universal pair on Spec (B ⊗[R] C). This gives the coaction ρ. Its equalizer with c ↦ 1 ⊗ c is a subalgebra. Flatness pulls this equalizer through tensoring with B. -/
namespace Single
open TensorProduct Algebra.TensorProduct
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
variable (β : B →ₐ[R] C) (ρ : C →ₐ[R] B ⊗[R] C)
abbrev invariants := AlgHom.equalizer ρ includeRight
abbrev mult (β : B →ₐ[R] C) {U : Type u} [CommRing U] [Algebra R U] (i : U →ₐ[R] C) :=
  Algebra.TensorProduct.lift β i (fun _ _ => Commute.all _ _)
abbrev mu := mult β (invariants ρ).val
abbrev tensor {U V : Type u} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (B : Type u) [CommRing B] [Algebra R B] (a : U →ₐ[R] V) :=
  Algebra.TensorProduct.map (AlgHom.id R B) a

lemma tensor_linear {U V : Type u} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (a : U →ₐ[R] V) (z : B ⊗[R] U) :
    tensor B a z = LinearMap.lTensor B a.toLinearMap z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem mu_bijective [Module.Flat R B]
    (hβ : ρ.comp β = includeLeft)
    (hd : (mult β (AlgHom.id R C)).comp ρ = AlgHom.id R C)
    (hc : (tensor B ρ).comp ρ =
      (tensor B (includeRight : C →ₐ[R] B ⊗[R] C)).comp ρ) :
    Function.Bijective (mu β ρ) := by
  let i := (invariants ρ).val
  have hi (x : B ⊗[R] invariants ρ) : ρ (mu β ρ x) = tensor B i x := by
    induction x using TensorProduct.inductionOn with
    | tmul b c =>
      have hb : ρ (β b) = b ⊗ₜ[R] 1 := DFunLike.congr_fun hβ b
      have h : ρ (i c) = 1 ⊗ₜ[R] i c := c.property
      change ρ (mult β i (b ⊗ₜ[R] c)) = _
      simp only [mult,lift_tmul,map_mul,hb,h,tensor,Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,one_mul]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  constructor
  · intro x y h
    have e := congrArg ρ h
    rw [hi,hi,tensor_linear,tensor_linear] at e
    exact Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap
      (fun _ _ e => Subtype.ext e) e
  intro c
  let r := (includeRight : C →ₐ[R] B ⊗[R] C)
  have hx : ρ c ∈ LinearMap.eqLocus
      (TensorProduct.AlgebraTensorModule.lTensor R B ρ.toLinearMap)
      (TensorProduct.AlgebraTensorModule.lTensor R B r.toLinearMap) := by
    change LinearMap.lTensor B ρ.toLinearMap (ρ c) = LinearMap.lTensor B r.toLinearMap (ρ c)
    rw [← tensor_linear, ← tensor_linear]
    exact DFunLike.congr_fun hc c
  rw [Module.Flat.eqLocus_lTensor_eq] at hx
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  have inj : Function.Injective ρ := Function.LeftInverse.injective
    (g := mult β (AlgHom.id R C)) (fun x => DFunLike.congr_fun hd x)
  apply inj
  rw [hi,tensor_linear]
  exact hz

abbrev sp (R : Type u) [CommRing R] := Spec (CommRingCat.of R)
abbrev sm {U V : Type u} [CommRing U] [CommRing V] (a : U →+* V) :=
  Spec.map (CommRingCat.ofHom a)
abbrev sa {U V : Type u} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (a : U →ₐ[R] V) := sm a.toRingHom
abbrev st (R U : Type u) [CommRing R] [CommRing U] [Algebra R U] := sm (algebraMap R U)
variable {U V W : Type u} [CommRing U] [CommRing V] [CommRing W]
    [Algebra R U] [Algebra R V] [Algebra R W]

lemma sa_comp (a : U →ₐ[R] V) (b : V →ₐ[R] W) : sa (b.comp a) = sa b ≫ sa a := by
  unfold sa sm
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

lemma sa_inj {a b : U →ₐ[R] V} (e : sa a = sa b) : a = b := by
  have h := Spec.map_injective e
  ext x
  exact ConcreteCategory.congr_hom h x

lemma sa_base (a : U →ₐ[R] V) : sa a ≫ st R U = st R V := by
  unfold sa st sm
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg sm (AlgHom.comp_algebraMap a)

lemma as_alg (x : sp V ⟶ sp U) (h : x ≫ st R U = st R V) :
    ∃ a : U →ₐ[R] V, sa a = x := by
  obtain ⟨b,rfl⟩ := Spec.map_surjective x
  unfold st sm at h
  rw [← Spec.map_comp] at h
  exact ⟨{ b.hom with commutes' := fun x => ConcreteCategory.congr_hom (Spec.map_injective h) x },rfl⟩

abbrev left (R B C : Type u) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] : B →ₐ[R] B ⊗[R] C := includeLeft
abbrev right (R B C : Type u) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] : C →ₐ[R] B ⊗[R] C := includeRight

lemma tensor_square :
    IsPullback (sa (left R B C)) (sa (right R B C)) (st R B) (st R C) :=
  IsPullback.of_iso_pullback ⟨by rw [sa_base,sa_base]⟩
    (pullbackSpecIso R B C).symm (pullbackSpecIso_inv_fst ..) (pullbackSpecIso_inv_snd ..)

structure Relation where
  rel {Z : Scheme.{u}} : (Z ⟶ sp C) → (Z ⟶ sp C) → Prop
  base {Z : Scheme.{u}} {x y : Z ⟶ sp C} : rel x y → x ≫ st R C = y ≫ st R C
  lift {Z : Scheme.{u}} (x : Z ⟶ sp C) (b : Z ⟶ sp B) :
    x ≫ st R C = b ≫ st R B → ∃! y, y ≫ sa β = b ∧ rel x y
  natural {Z W : Scheme.{u}} {x y : Z ⟶ sp C} : rel x y → ∀ k : W ⟶ Z, rel (k ≫ x) (k ≫ y)
  symm {Z : Scheme.{u}} {x y : Z ⟶ sp C} : rel x y → rel y x
  trans {Z : Scheme.{u}} {x y z : Z ⟶ sp C} : rel x y → rel y z → rel x z

variable {β} (D : Relation β)
lemma coaction :
    ∃ ρ : C →ₐ[R] B ⊗[R] C, ρ.comp β = left R B C ∧ D.rel (sa (right R B C)) (sa ρ) := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := D.lift (sa (right R B C)) (sa (left R B C))
    (by rw [sa_base,sa_base])
  obtain ⟨ρ,rfl⟩ := as_alg (R := R) x (by rw [← D.base hr,sa_base])
  exact ⟨ρ,sa_inj (by rw [sa_comp,hx]),hr⟩

lemma unique {Z : Scheme.{u}} {x y z : Z ⟶ sp C} (h : D.rel x y) (l : D.rel x z)
    (e : y ≫ sa β = z ≫ sa β) : y = z :=
  (D.lift x (z ≫ sa β) (by rw [Category.assoc,sa_base,D.base l])).unique
    ⟨e,h⟩ ⟨rfl,l⟩

variable {ρ} (hβ : ρ.comp β = left R B C) (hr : D.rel (sa (right R B C)) (sa ρ))

include hr in
lemma move (d : B ⊗[R] C →ₐ[R] U) :
    D.rel (sa (d.comp (right R B C))) (sa (d.comp ρ)) := by
  rw [sa_comp,sa_comp]
  exact D.natural hr _

lemma mult_left (a : B →ₐ[R] C) (i : U →ₐ[R] C) :
    (mult a i).comp (left R B U) = a := by
  ext x
  simp [mult,left]
lemma mult_right (a : B →ₐ[R] C) (i : U →ₐ[R] C) :
    (mult a i).comp (right R B U) = i := by
  ext x
  simp [mult,right]

include hβ hr in
lemma diagonal : (mult β (AlgHom.id R C)).comp ρ = AlgHom.id R C := by
  have e := move D hr (mult β (AlgHom.id R C))
  rw [mult_right] at e
  apply sa_inj
  apply unique D e (D.trans e (D.symm e))
  rw [← sa_comp,← sa_comp, AlgHom.comp_assoc,hβ,mult_left]
  rfl

lemma tensor_left (B : Type u) [CommRing B] [Algebra R B] (a : U →ₐ[R] V) :
    (tensor B a).comp (left R B U) = left R B V := by
  ext x
  simp [tensor,left]
lemma tensor_right (B : Type u) [CommRing B] [Algebra R B] (a : U →ₐ[R] V) :
    (tensor B a).comp (right R B U) = (right R B V).comp a := by
  ext x
  simp [tensor,right]

include hβ hr in
lemma cocycle : (tensor B ρ).comp ρ = (tensor B (right R B C)).comp ρ := by
  have e := move D hr (tensor B ρ)
  have l := move D hr (tensor B (right R B C))
  have t := move D hr (right R B (B ⊗[R] C))
  rw [tensor_right] at e l
  apply sa_inj
  apply unique D (D.trans t e) l
  rw [← sa_comp,← sa_comp, AlgHom.comp_assoc, AlgHom.comp_assoc,hβ,tensor_left,tensor_left]

include hβ hr in
lemma inv_square [Module.Flat R B] :
    IsPullback (sa (invariants ρ).val) (sa β) (st R (invariants ρ)) (st R B) := by
  have hm : IsIso (sa (mu β ρ)) := isIso_SpecMap_iff.mpr
    (mu_bijective β ρ hβ (diagonal D hβ hr) (cocycle D hβ hr))
  apply IsPullback.flip
  refine (tensor_square (R := R) (B := B) (C := invariants ρ)).of_iso
    (asIso (sa (mu β ρ))).symm (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom, Iso.eq_inv_comp,asIso_hom,
      ← sa_comp]
    exact congrArg sa (mult_left _ _)
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom, Iso.eq_inv_comp,asIso_hom,
      ← sa_comp]
    exact congrArg sa (mult_right _ _)
  · simp
  · simp

include hβ hr in
lemma inv_rel [Module.Flat R B] {Z : Scheme.{u}} (x y : Z ⟶ sp C) :
    D.rel x y ↔ x ≫ sa (invariants ρ).val = y ≫ sa (invariants ρ).val := by
  have step {z : Z ⟶ sp C} (e : D.rel x z) :
      x ≫ sa (invariants ρ).val = z ≫ sa (invariants ρ).val := by
    have w : (z ≫ sa β) ≫ st R B = x ≫ st R C := by rw [Category.assoc,sa_base,D.base e]
    have h := tensor_square (R := R) (B := B) (C := C)
    let k := h.lift _ _ w
    have kx : k ≫ sa (right R B C) = x := h.lift_snd ..
    have kb : k ≫ sa (left R B C) = z ≫ sa β := h.lift_fst ..
    have l := D.natural hr k
    rw [kx] at l
    have kz : k ≫ sa ρ = z := unique D l e (by rw [Category.assoc,← sa_comp,hβ,kb])
    have he : (right R B C).comp (invariants ρ).val = ρ.comp (invariants ρ).val :=
      AlgHom.ext (fun c => c.property.symm)
    rw [← kx,← kz,Category.assoc k, Category.assoc k,← sa_comp,← sa_comp,he]
  refine ⟨step,fun e => ?_⟩
  have hw : x ≫ st R C = (y ≫ sa β) ≫ st R B := by
    rw [Category.assoc,sa_base,← sa_base (invariants ρ).val, ← Category.assoc,e,Category.assoc]
  obtain ⟨z,⟨hz,l⟩,_⟩ := D.lift x _ hw
  have t := (inv_square D hβ hr).hom_ext ((step l).symm.trans e) hz
  rwa [← t]

variable {L : Unit → Aff (sp B)}
    (E : Datum (fun _ : Unit => st R B) L)
    (e : sp C ≅ (L ()).obj.left) (w : e.hom ≫ (L ()).obj.hom = sa β)

include w in
def relation : Relation β where
  rel x y := E.rel (x ≫ e.hom) (y ≫ e.hom)
  base := by
    intro Z x y h
    have h' := E.base h
    simpa only [Category.assoc,reassoc_of% w,sa_base] using h'
  lift := by
    intro Z x b he
    obtain ⟨y,⟨hy,ey⟩,hu⟩ := E.lift (x ≫ e.hom) (j := ()) b (by
      simp only [Category.assoc,reassoc_of% w,sa_base,he])
    refine ⟨y ≫ e.inv,⟨?_,?_⟩,?_⟩
    · rw [← w,Category.assoc,Iso.inv_hom_id_assoc,hy]
    · rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      exact ey
    rintro z ⟨hz,ez⟩
    rw [← cancel_mono e.hom, Category.assoc y, Iso.inv_hom_id,Category.comp_id]
    exact hu (z ≫ e.hom) ⟨by rw [Category.assoc,w,hz],ez⟩
  natural := by
    intro Z W x y h k
    rw [Category.assoc k x,Category.assoc k y]
    exact E.natural h _
  symm := by intro Z x y h; exact E.symm h
  trans := by intro Z x y z h l; exact E.trans h l

include w in
lemma solve [Module.Flat R B] : ∃ A : Aff (sp R), Nonempty (Solution E A) := by
  let d := relation E e w
  obtain ⟨r, hb, h⟩ := coaction d
  let A : Aff (sp R) := ⟨Over.mk (st R (invariants r)), inferInstanceAs
    (IsAffineHom (st R (invariants r)))⟩
  let p := e.inv ≫ sa (invariants r).val
  have sq : IsPullback p (L ()).obj.hom A.obj.hom (st R B) := by
    refine (inv_square d hb h).of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
    · simp [p]
    · simpa using w.symm
    · simp [A]
    · simp
  refine ⟨A,⟨⟨fun | () => p,fun | () => sq,?_⟩⟩⟩
  rintro Z ⟨⟩ ⟨⟩ x y
  have t := inv_rel d hb h (x ≫ e.inv) (y ≫ e.inv)
  change E.rel ((x ≫ e.inv) ≫ e.hom) ((y ≫ e.inv) ≫ e.hom) ↔ _ at t
  simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using t

lemma effective [Module.Flat R B] : AffineObjects (fun _ : Unit => st R B) := by
  intro L E
  have : IsAffineHom (L ()).obj.hom := (L ()).property
  have : IsAffine (L ()).obj.left := isAffine_of_isAffineHom (L ()).obj.hom
  let C := Γ((L ()).obj.left, ⊤)
  let e : sp C ≅ (L ()).obj.left := (L ()).obj.left.isoSpec.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.hom ≫ (L ()).obj.hom)
  let : Algebra R C := (φ.hom.comp (algebraMap R B)).toAlgebra
  let a : B →ₐ[R] C := { φ.hom with commutes' := fun _ => rfl }
  exact solve (β := a) E e hφ.symm

end Single

theorem singleton : Matching.Singleton.{u} := by
  intro R B φ hf hs
  let : Algebra R B := φ.hom.toAlgebra
  have : Module.FaithfullyFlat R B := (flat_and_surjective_SpecMap_iff φ).mp ⟨hf,hs⟩
  exact Single.effective (R := R) (B := B)

theorem effective : Specs.GeoVolumeTwo.DES02.effective.{u,t} :=
  effective_of_singleton singleton


include hf in
/-- An equality of the two inverse image ideals is sufficient on each
double overlap. Monicity supplies all coherence for the closed subschemes. -/
theorem ideals (I : ∀ i, (T i).IdealSheafData)
    (h : ∀ i j, (pullback.snd (I i).subschemeι (pullback.fst (f i) (f j))).ker =
      (pullback.snd (I j).subschemeι (pullback.snd (f i) (f j))).ker) :
    ∃! J : S.IdealSheafData, ∀ i, (pullback.snd J.subschemeι (f i)).ker = I i := by
  let X : ∀ i, Aff (T i) := fun i => ⟨Over.mk (I i).subschemeι,
    inferInstanceAs (IsAffineHom (I i).subschemeι)⟩
  have hX (i) : IsClosedImmersion (X i).obj.hom := inferInstanceAs
    (IsClosedImmersion (I i).subschemeι)
  let D : Datum f X := {
    rel := fun {_ i j} x y => x ≫ (X i).obj.hom ≫ f i = y ≫ (X j).obj.hom ≫ f j
    base := by intros; assumption
    natural := by intro Z W i j x y e k; rw [Category.assoc k x,Category.assoc k y,e]
    symm := by intro Z i j x y e; exact e.symm
    trans := by intro Z i j k x y z e l; exact e.trans l
    lift := by
      intro Z i j x b e
      let q := pullback.lift (x ≫ (X i).obj.hom) b ((Category.assoc ..).trans e)
      let u := pullback.snd (X i).obj.hom (pullback.fst (f i) (f j))
      let v := pullback.snd (X j).obj.hom (pullback.snd (f i) (f j))
      let t := pullback.lift x q (pullback.lift_fst ..).symm
      have he : v.ker ≤ u.ker := (h i j).ge
      let y := t ≫ IsClosedImmersion.lift v u he ≫ pullback.fst _ _
      have hy : y ≫ (X j).obj.hom = b := by
        dsimp only [y]
        rw [Category.assoc,Category.assoc,pullback.condition,
          IsClosedImmersion.lift_fac_assoc, ← Category.assoc]
        exact (congrArg (fun l => l ≫ pullback.snd (f i) (f j))
          (show t ≫ u = q from pullback.lift_snd ..)).trans (pullback.lift_snd ..)
      exact ⟨y,⟨hy,by rw [← Category.assoc y,hy,e]⟩,fun z hz =>
        (cancel_mono (X j).obj.hom).mp (hz.1.trans hy.symm)⟩ }
  obtain ⟨A,_,ha,_,he,hu⟩ := closed_of_affine f hf
    (Matching.objects_of_singleton singleton f hf) X D hX
  have hi (i) : (X i).obj.hom.ker = I i := (I i).ker_subschemeι
  have eq (i) : (pullback.snd A.obj.hom (f i)).ker = I i := (he i).trans (hi i)
  let l := A.obj.hom.toImage
  have w : l ≫ A.obj.hom.ker.subschemeι = A.obj.hom := A.obj.hom.toImage_imageι
  have : IsIso l := inferInstanceAs (IsIso A.obj.hom.toImage)
  refine ⟨A.obj.hom.ker,fun i => ?_,fun J hJ => hu J (fun i => (hJ i).trans (hi i).symm)⟩
  let k := pullback.map A.obj.hom (f i) A.obj.hom.ker.subschemeι (f i) l (𝟙 _) (𝟙 _)
    (by simp [w]) (by simp)
  have hk : k ≫ pullback.snd A.obj.hom.ker.subschemeι (f i) = pullback.snd A.obj.hom (f i) :=
    by simp [k]
  rw [← eq i, ← hk, Scheme.Hom.ker_comp_of_isIso]

section Comparison
variable {f} {X Y : ∀ i, Aff (T i)} {D : Datum f X} {E : Datum f Y} {A B : Aff S}

def Solution.comparison (P : Solution D A) (i : ι) :
    X i ≅ (affinePull (f i)).obj A :=
  (affine (T i)).isoMk (Over.isoMk (P.square i).isoPullback
    (P.square i).isoPullback_hom_snd)

lemma Solution.natural (P : Solution D A) (Q : Solution E B) (i : ι)
    (a : X i ⟶ Y i) (b : A ⟶ B) (h : a.hom.left ≫ Q.p i = P.p i ≫ b.hom.left) :
    a ≫ (Q.comparison i).hom = (P.comparison i).hom ≫ (affinePull (f i)).map b := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change a.hom.left ≫ (Q.square i).isoPullback.hom =
    (P.square i).isoPullback.hom ≫ ((Over.pullback (f i)).map b.hom).left
  apply pullback.hom_ext
  · rw [Category.assoc,(Q.square i).isoPullback_hom_fst,Category.assoc,
      show ((Over.pullback (f i)).map b.hom).left ≫ pullback.fst B.obj.hom (f i) =
        pullback.fst A.obj.hom (f i) ≫ b.hom.left from pullback.lift_fst ..,← Category.assoc,
      (P.square i).isoPullback_hom_fst,h]
  · rw [Category.assoc,(Q.square i).isoPullback_hom_snd,Category.assoc,
      show ((Over.pullback (f i)).map b.hom).left ≫ pullback.snd B.obj.hom (f i) =
        pullback.snd A.obj.hom (f i) from pullback.lift_snd ..,(P.square i).isoPullback_hom_snd,Over.w]

end Comparison

section AlgebraComparison
variable {f} [∀ U : Scheme.{u}, (direct U).IsEquivalence]
  {L K : ∀ i, QCAlgebra (T i)} {D : Datum f (fun i => space (L i))}
  {E : Datum f (fun i => space (K i))} {A B : QCAlgebra S}

def Solution.algebraIso (P : Solution D (space A)) (i : ι) :
    (extend (f i)).obj A ≅ L i :=
  (direct (T i)).mapIso (P.comparison i).op ≪≫
    (direct (T i)).asEquivalence.counitIso.app (L i)

lemma Solution.algebra_natural (P : Solution D (space A)) (Q : Solution E (space B))
    (i : ι) (a : K i ⟶ L i) (b : B ⟶ A)
    (h : (spatial a).hom.left ≫ Q.p i = P.p i ≫ (spatial b).hom.left) :
    (extend (f i)).map b ≫ (P.algebraIso i).hom = (Q.algebraIso i).hom ≫ a := by
  have e := congrArg Quiver.Hom.op (P.natural Q i (spatial a) (spatial b) h)
  rw [op_comp,op_comp] at e
  let F := direct (T i)
  let c := F.asEquivalence.counitIso.hom
  have w : F.map (spatial a).op ≫ c.app (L i) = c.app (K i) ≫ a := c.naturality a
  change F.map ((affinePull (f i)).map (spatial b)).op ≫
    F.map (P.comparison i).hom.op ≫ c.app (L i) =
    (F.map (Q.comparison i).hom.op ≫ c.app (K i)) ≫ a
  rw [← F.map_comp_assoc, ← e,F.map_comp,Category.assoc,w,Category.assoc]

end AlgebraComparison

/- Pass from ordinary isomorphisms over pairwise fibre products to their graphs. The triple equation forces symmetry, and preservation of the graphs is equivalent to the usual squares for arbitrary morphisms. -/
namespace Overlap
variable {f} {X : ∀ i, Aff (T i)}
  (θ : ∀ i j, (baseChange (pullback.fst (f i) (f j))).obj (X i).obj ≅
    (baseChange (pullback.snd (f i) (f j))).obj (X j).obj)
  {i j k : ι} {Z : Scheme.{u}}

abbrev fst (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i j : ι) :=
  pullback.fst (X i).obj.hom (pullback.fst (f i) (f j))
abbrev snd (i j : ι) := (θ i j).hom.left ≫
  pullback.fst (X j).obj.hom (pullback.snd (f i) (f j))
abbrev proj (X : ∀ i, Aff (T i)) (f : ∀ i, T i ⟶ S) (i j : ι) :=
  pullback.snd (X i).obj.hom (pullback.fst (f i) (f j))

lemma rightSquare (i j : ι) :
    IsPullback (snd θ i j) (proj X f i j) (X j).obj.hom (pullback.snd (f i) (f j)) := by
  refine (IsPullback.of_hasPullback (X j).obj.hom (pullback.snd (f i) (f j))).of_iso
    ((Over.forget _).mapIso (θ i j).symm) (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · let e := (Over.forget _).mapIso (θ i j)
    change _ ≫ 𝟙 _ = e.inv ≫ e.hom ≫ _
    rw [e.inv_hom_id_assoc, Category.comp_id]
  · rw [Iso.refl_hom,Category.comp_id]
    exact (Over.w (θ i j).inv).symm
  · simp
  · simp

def graph (x : Z ⟶ (X i).obj.left) (y : Z ⟶ (X j).obj.left) : Prop :=
  ∃ z : Z ⟶ pullback (X i).obj.hom (pullback.fst (f i) (f j)),
    z ≫ fst X f i j = x ∧ z ≫ snd θ i j = y

lemma base {x : Z ⟶ (X i).obj.left} {y : Z ⟶ (X j).obj.left} (h : graph θ x y) :
    x ≫ (X i).obj.hom ≫ f i = y ≫ (X j).obj.hom ≫ f j := by
  obtain ⟨z,rfl,rfl⟩ := h
  have w : fst X f i j ≫ (X i).obj.hom = proj X f i j ≫ pullback.fst _ _ :=
    pullback.condition
  rw [Category.assoc z,Category.assoc z,reassoc_of% w,
    (rightSquare θ i j).w_assoc,pullback.condition]

lemma lift (x : Z ⟶ (X i).obj.left) (b : Z ⟶ T j)
    (h : x ≫ (X i).obj.hom ≫ f i = b ≫ f j) :
    ∃! y, y ≫ (X j).obj.hom = b ∧ graph θ x y := by
  let q := pullback.lift (x ≫ (X i).obj.hom) b ((Category.assoc ..).trans h)
  let z := pullback.lift x q (pullback.lift_fst ..).symm
  have hz : z ≫ proj X f i j = q := pullback.lift_snd ..
  refine ⟨z ≫ snd θ i j,⟨?_,z,pullback.lift_fst ..,rfl⟩,?_⟩
  · rw [Category.assoc,(rightSquare θ i j).w,← Category.assoc,hz]
    exact pullback.lift_snd ..
  rintro y ⟨hy,t,ht,rfl⟩
  suffices t = z by rw [this]
  apply pullback.hom_ext
  · exact ht.trans (pullback.lift_fst ..).symm
  · rw [show z ≫ pullback.snd _ _ = q from hz]
    apply pullback.hom_ext
    · rw [Category.assoc,← pullback.condition,← Category.assoc, pullback.lift_fst]
      exact congrArg (fun u => u ≫ (X i).obj.hom) ht
    · rw [Category.assoc, pullback.lift_snd]
      rwa [Category.assoc,(rightSquare θ i j).w] at hy

/-- The triple equation on generalized points. A composable pair of graph
points specifies the three maps to the base changes on the triple overlap. -/
def Cocycle : Prop :=
  ∀ {Z : Scheme.{u}} {i j k : ι} {x : Z ⟶ (X i).obj.left} {y : Z ⟶ (X j).obj.left}
    {z : Z ⟶ (X k).obj.left}, graph θ x y → graph θ y z → graph θ x z

def datum (h : Cocycle θ) : Datum f X where
  rel := fun {_ _ _} => graph θ
  base := by intro Z i j x y e; exact base θ e
  lift := by intro Z i j x b e; exact lift θ x b e
  natural := by
    rintro Z W i j x y ⟨t,rfl,rfl⟩ k
    exact ⟨k ≫ t, Category.assoc .., Category.assoc ..⟩
  symm := by
    intro Z i j x y e
    obtain ⟨z,⟨hz,ez⟩,_⟩ := lift θ y (x ≫ (X i).obj.hom)
      ((base θ e).symm.trans (Category.assoc ..).symm)
    have l := h e ez
    have zz : graph θ z z := by
      obtain ⟨t,⟨ht,et⟩,_⟩ := lift θ z (z ≫ (X i).obj.hom) (Category.assoc ..).symm
      have u : t = z := (lift θ x (x ≫ (X i).obj.hom) (Category.assoc ..).symm).unique
        ⟨ht.trans hz,h l et⟩ ⟨hz,l⟩
      rwa [u] at et
    obtain ⟨t,ht,ht'⟩ := l
    obtain ⟨u,hu,hu'⟩ := zz
    have tu : t = u := by
      apply (rightSquare θ i i).hom_ext (ht'.trans hu'.symm)
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc,
          ← Category.assoc,ht,hu,hz]
      · rw [Category.assoc,Category.assoc,← (rightSquare θ i i).w,← Category.assoc,
          ← Category.assoc u,ht',hu']
    have eq : x = z := ht.symm.trans (by rw [tu,hu])
    rwa [eq]
  trans := by intro Z i j k x y z e l; exact h e l

variable {Y : ∀ i, Aff (T i)}
  (ψ : ∀ i j, (baseChange (pullback.fst (f i) (f j))).obj (Y i).obj ≅
    (baseChange (pullback.snd (f i) (f j))).obj (Y j).obj)

lemma compatible_iff (h : Cocycle θ) (l : Cocycle ψ) (a : ∀ i, X i ⟶ Y i) :
    Compatible (datum θ h) (datum ψ l) a ↔ ∀ i j,
      (baseChange (pullback.fst (f i) (f j))).map (a i).hom ≫ (ψ i j).hom =
      (θ i j).hom ≫ (baseChange (pullback.snd (f i) (f j))).map (a j).hom := by
  let m := fun i j => (baseChange (pullback.fst (f i) (f j))).map (a i).hom
  let n := fun i j => (baseChange (pullback.snd (f i) (f j))).map (a j).hom
  have w (i j) : (m i j).left ≫ fst Y f i j = fst X f i j ≫ (a i).hom.left :=
    pullback.lift_fst ..
  have t (i j) : ((θ i j).hom ≫ n i j).left ≫
      pullback.fst (Y j).obj.hom (pullback.snd (f i) (f j)) = snd θ i j ≫ (a j).hom.left := by
    change ((θ i j).hom.left ≫ (n i j).left) ≫ _ = _
    rw [Category.assoc,show (n i j).left ≫ pullback.fst _ _ = _ from pullback.lift_fst ..]
    exact (Category.assoc ..).symm
  constructor
  · intro e i j
    obtain ⟨z,hz,hz'⟩ := e (fst X f i j) (snd θ i j)
      (show graph θ _ _ from ⟨𝟙 _, Category.id_comp _,Category.id_comp _⟩)
    have eq : z = (m i j).left := by
      apply pullback.hom_ext
      · exact hz.trans (w i j).symm
      · have hm : (m i j).left ≫ proj Y f i j = proj X f i j := Over.w _
        rw [show (m i j).left ≫ pullback.snd _ _ = _ from hm]
        apply pullback.hom_ext
        · rw [Category.assoc, ← pullback.condition, ← Category.assoc,hz,
            Category.assoc,Over.w]
          exact pullback.condition
        · rw [Category.assoc, ← (rightSquare ψ i j).w,← Category.assoc,hz',
            Category.assoc,Over.w]
          exact (rightSquare θ i j).w
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change ((m i j).left ≫ (ψ i j).hom.left) ≫ _ = _
      rw [Category.assoc, ← eq]
      exact hz'.trans (t i j).symm
    · exact (Over.w _).trans (Over.w _).symm
  · rintro e Z i j x y ⟨z,rfl,rfl⟩
    have eq : (m i j).left ≫ snd ψ i j = snd θ i j ≫ (a j).hom.left := by
      rw [← t, show (θ i j).hom ≫ n i j = m i j ≫ (ψ i j).hom from (e i j).symm]
      exact (Category.assoc ..).symm
    exact ⟨z ≫ (m i j).left,by rw [Category.assoc,w,Category.assoc],
      by rw [Category.assoc,eq,Category.assoc z]⟩
end Overlap
end GeoVolumeTwo.DES02
