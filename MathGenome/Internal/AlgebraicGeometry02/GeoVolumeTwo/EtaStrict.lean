import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Polynomial.Lifts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStrict
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHensel
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.EtaStrict

variable {X : Scheme.{u}} {K : Type u} [Field K] (s : Spec (.of K) ⟶ X)

instance : (inclusion s).Faithful where
  map_injective := by
    intro i j a b h
    apply Functor.Elements.Hom.ext
    exact (Scheme.AffineEtale.Spec X).map_injective (congrArg (fun f => f.hom) h)

instance : (inclusion s).Full where
  map_surjective := by
    intro i j a
    obtain ⟨b, hb⟩ := (Scheme.AffineEtale.Spec X).map_surjective a.hom
    refine ⟨⟨b, ?_⟩, Functor.Elements.Hom.ext hb⟩
    change (fiber s).map ((Scheme.AffineEtale.Spec X).map b) i.val = j.val
    rw [hb]
    exact a.map_val

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
lemma refineAffine (x : (fiber s).Elements) : ∃ i, Nonempty ((inclusion s).obj i ⟶ x) := by
  cases x with | @mk U t =>
    cases U with | _ Y f =>
      obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective t
      dsimp at y hy
      obtain ⟨R, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
        (x := y.base default) (U := ⊤) (by simp)
      have h : Set.range y.base ⊆ Set.range j.base := by
        rintro _ ⟨a, rfl⟩
        rwa [Subsingleton.elim a default]
      let z := IsOpenImmersion.lift j y h
      have hz : z ≫ j = y := IsOpenImmersion.lift_fac j y h
      refine ⟨Functor.elementsMk _ (Scheme.AffineEtale.mk (j ≫ f))
        (Over.homMk z (by change z ≫ j ≫ f = s; rw [← Category.assoc, hz]; exact hy)), ?_⟩
      exact ⟨⟨MorphismProperty.Over.homMk j rfl (by simp), by cat_disch⟩⟩

theorem indexing : Specs.GeoVolumeTwo.EtaStrict.indexing.{u} := by
  intro X K _ s
  have : IsCofiltered (fiber s).Elements := Functor.isCofiltered_elements _
  exact ⟨inferInstance, IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (inclusion s) (refineAffine s),
    Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful (inclusion s) (refineAffine s)⟩

lemma affine_hasLimit {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] : HasLimit D := by
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec := D.whiskerLeft ΓSpec.adjunction.unit
  have (i : _) : IsIso (α.app i) := IsAffine.affine
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have : HasLimit ((D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec) :=
    ⟨⟨_, isLimitOfPreserves Scheme.Spec (limit.isLimit (D ⋙ Scheme.Γ.rightOp))⟩⟩
  exact hasLimit_of_iso (asIso α).symm

instance (i : N s) : IsAffine ((diagram s).obj i) :=
  inferInstanceAs (IsAffine (Spec i.obj.left.unop))

def pointCone : Cone (diagram s) where
  pt := Spec (.of K)
  π := { app := liftPoint s
         naturality := fun _ _ a => (Category.id_comp _).trans (pointed s a).symm }

theorem affineLimit : Specs.GeoVolumeTwo.EtaStrict.affineLimit.{u} := by
  intro X K _ s
  let E := (equivSmallModel.{u} (N s)).symm
  have (i : _) : IsAffine ((E.functor ⋙ diagram s).obj i) :=
    inferInstanceAs (IsAffine ((diagram s).obj (E.functor.obj i)))
  have := affine_hasLimit (E.functor ⋙ diagram s)
  have : HasLimit (diagram s) := hasLimit_of_equivalence_comp E
  let c := limit.cone (diagram s)
  have hc : IsLimit c := limit.isLimit _
  have := Scheme.isAffine_of_isLimit c hc
  let h := IsLimit.extendIso c.pt.isoSpec.inv hc
  exact ⟨_, _, h.lift (pointCone s), ⟨h⟩, h.fac (pointCone s)⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
lemma shrink (i : N s) (U : ((diagram s).obj i).Opens) (h : y s i ∈ U) :
    ∃ (j : N s) (a : j ⟶ i), ∀ z, (diagram s).map a z ∈ U := by
  have ht : Etale (base s i) := i.obj.prop
  have hr : Set.range (liftPoint s i).base ⊆ Set.range U.ι.base := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (closedPoint K)]
    exact ⟨⟨_, h⟩, rfl⟩
  let z := IsOpenImmersion.lift U.ι (liftPoint s i) hr
  have hz : z ≫ U.ι = liftPoint s i := IsOpenImmersion.lift_fac _ _ _
  let W : X.Etale := MorphismProperty.Over.mk _ (U.ι ≫ base s i) inferInstance
  let w := (fiber s).elementsMk W (Over.homMk z (by
    change z ≫ U.ι ≫ base s i = s
    rw [← Category.assoc, hz]
    exact Over.w i.val))
  let b : w ⟶ (inclusion s).obj i :=
    ⟨MorphismProperty.Over.homMk U.ι rfl (by simp), by
      apply Over.OverMorphism.ext
      exact hz⟩
  obtain ⟨j, ⟨a⟩⟩ := refineAffine s w
  obtain ⟨c, hc⟩ := (inclusion s).map_surjective (a ≫ b)
  refine ⟨j, c, fun x => ?_⟩
  change ((inclusion s).map c).hom.left x ∈ U
  rw [hc]
  exact (a.hom.left x).property

variable {s} {c : Cone (diagram s)} (hc : IsLimit c)
include hc in
lemma specializesLimit (x : c.pt) (hx : ∀ i, c.π.app i x = y s i) (z : c.pt) : z ⤳ x := by
  have := (indexing s).2.1
  let E := (equivSmallModel.{u} (N s)).symm
  have := IsCofiltered.of_equivalence E.symm
  have (i : _) : IsAffine ((E.functor ⋙ diagram s).obj i) :=
    inferInstanceAs (IsAffine ((diagram s).obj (E.functor.obj i)))
  have h := (Functor.Initial.isLimitWhiskerEquiv E.functor c).symm hc
  have B := isBasis_preimage_isAffineOpen _ _ h
  rw [specializes_iff_forall_open]
  intro U hU hxU
  obtain ⟨_, ⟨i, V, _, rfl⟩, hV, hle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp B (U := ⟨U,hU⟩) hxU
  apply hle
  change c.π.app (E.functor.obj i) x ∈ V at hV
  change c.π.app (E.functor.obj i) z ∈ V
  rw [hx] at hV
  obtain ⟨j, a, ha⟩ := shrink s _ V hV
  rw [← c.w a]
  exact ha _

variable {A : CommRingCat.{u}} {p : (Functor.const (N s)).obj (Spec A) ⟶ diagram s}

lemma limitLocal (h : IsLimit (Cone.mk _ p)) (x : Spec A) (hx : ∀ i, p.app i x = y s i) :
    IsLocalRing A := by
  have le (z : PrimeSpectrum A) : z ≤ (show PrimeSpectrum A from x) :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (specializesLimit h x hx z)
  have eq (m : Ideal A) (hm : m.IsMaximal) : m = x.asIdeal :=
    hm.eq_of_le x.isPrime.ne_top (le ⟨m, hm.isPrime⟩)
  obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal _ x.isPrime.ne_top
  exact IsLocalRing.of_unique_max_ideal ⟨m, hm, fun n hn => (eq n hn).trans (eq m hm).symm⟩

lemma transition_spec {i j : N s} (a : i ⟶ j) :
    Spec.map (transition s a) ≫ ((diagram s).obj j).fromSpecStalk (y s j) =
      ((diagram s).obj i).fromSpecStalk (y s i) ≫ (diagram s).map a := by
  have aux {Y Z : Scheme.{u}} (f : Y ⟶ Z) (x : Y) (z : Z) (e : z = f x) :
      Spec.map (eqToHom (congrArg Z.presheaf.stalk e) ≫ f.stalkMap x) ≫ Z.fromSpecStalk z =
        Y.fromSpecStalk x ≫ f := by
    subst z
    simp
  exact aux ((diagram s).map a) (y s i) (y s j)
    (congrArg (fun f : Spec (.of K) ⟶ (diagram s).obj j => f (closedPoint K))
      (pointed s a).symm)

lemma localLeg [IsLocalRing A] {Y : Scheme.{u}} (f : Spec A ⟶ Y) {z : Y}
    (hz : f (closedPoint A) = z) :
    ∃ g : Y.presheaf.stalk z ⟶ A, IsLocalHom g.hom ∧ Spec.map g ≫ Y.fromSpecStalk z = f := by
  subst z
  exact ⟨Scheme.stalkClosedPointTo f, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

lemma localColimit_of_limit [IsLocalRing A] (h : IsLimit (Cone.mk _ p))
    (hx : ∀ i, p.app i (closedPoint A) = y s i) : localColimit s A p.app := by
  choose g hg eg using fun i => localLeg (p.app i) (hx i)
  refine ⟨g, ?_, fun i => ⟨hg i, eg i⟩, ?_⟩
  · intro i j a
    apply Spec.map_inj.mp
    apply (cancel_mono (((diagram s).obj j).fromSpecStalk (y s j))).mp
    rw [Spec.map_comp, Category.assoc, transition_spec, ← Category.assoc, eg, eg]
    exact (Cone.mk _ p).w a
  · intro T d hd
    let t : Cone (diagram s) :=
      { pt := Spec T
        π := { app := fun i => Spec.map (d i) ≫ ((diagram s).obj i).fromSpecStalk (y s i)
               naturality := by
                 intro i j a
                 refine (Category.id_comp _).trans ?_
                 rw [← hd a, Spec.map_comp, Category.assoc, transition_spec, Category.assoc] } }
    obtain ⟨f, hf⟩ := Spec.map_surjective (show Spec T ⟶ Spec A from h.lift t)
    refine ⟨f, fun i => ?_, fun b hb => ?_⟩
    · apply Spec.map_inj.mp
      apply (cancel_mono (((diagram s).obj i).fromSpecStalk (y s i))).mp
      rw [Spec.map_comp, Category.assoc, eg, hf]
      exact h.fac t i
    · apply Spec.map_inj.mp
      rw [hf]
      apply h.hom_ext
      intro i
      rw [h.fac]
      change Spec.map b ≫ p.app i = Spec.map (d i) ≫ _
      rw [← eg, ← Category.assoc, ← Spec.map_comp, hb]

lemma liftEtale {B : Type u} [CommRing B] [HenselianLocalRing B]
    {Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] (t : Spec (.of B) ⟶ X)
    (r : Spec (.of (ResidueField B)) ⟶ Y)
    (hr : r ≫ f = Spec.map (CommRingCat.ofHom (residue B)) ≫ t) :
    ∃! g : Spec (.of B) ⟶ Y, g ≫ f = t ∧ Spec.map (CommRingCat.ofHom (residue B)) ≫ g = r := by
  let d := Spec.map (CommRingCat.ofHom (residue B))
  obtain ⟨l, ⟨hl, he⟩, hu⟩ := EtaHensel.etaleSection B (pullback.snd f t)
    (pullback.lift r d hr) (pullback.lift_snd _ _ _)
  refine ⟨l ≫ pullback.fst f t, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hl, Category.id_comp]
  · rw [← Category.assoc, he, pullback.lift_fst]
  · rintro g ⟨hg, eg⟩
    have h : g ≫ f = 𝟙 _ ≫ t := by simpa
    have a := hu (pullback.lift g (𝟙 _) h) ⟨pullback.lift_snd _ _ _, by
      apply pullback.hom_ext <;> simp [eg, d]⟩
    rw [← a, pullback.lift_fst]

lemma over {i j : N s} (a : i ⟶ j) : (diagram s).map a ≫ base s j = base s i :=
  Over.w ((Scheme.Etale.forget X).map ((inclusion s).map a).hom)

lemma limitLift (h : IsLimit (Cone.mk _ p)) (t : Spec A ⟶ X)
    (ht : ∀ i, p.app i ≫ base s i = t)
    {B : Type u} [CommRing B] [HenselianLocalRing B]
    (b : Spec (.of B) ⟶ X) (r : Spec (.of (ResidueField B)) ⟶ Spec A)
    (hr : r ≫ t = Spec.map (CommRingCat.ofHom (residue B)) ≫ b) :
    ∃! g : Spec (.of B) ⟶ Spec A, g ≫ t = b ∧
      Spec.map (CommRingCat.ofHom (residue B)) ≫ g = r := by
  have (i : N s) : Etale (base s i) := i.obj.prop
  have ex (i : N s) := liftEtale (base s i) b (r ≫ p.app i)
    (by rw [Category.assoc, ht, hr])
  unfold ExistsUnique at ex
  choose l hl hu using ex
  have w {i j : N s} (a : i ⟶ j) : l i ≫ (diagram s).map a = l j := by
    apply hu
    constructor
    · rw [Category.assoc, over, (hl i).1]
    · rw [← Category.assoc, (hl i).2, Category.assoc, (Cone.mk _ p).w a]
  let d : Cone (diagram s) := ⟨Spec (.of B), ⟨l, fun _ _ a =>
    (Category.id_comp _).trans (w a).symm⟩⟩
  have fac (i) : h.lift d ≫ p.app i = l i := h.fac d i
  refine ⟨h.lift d, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i⟩ := (indexing s).2.1.nonempty
    rw [← ht i, ← Category.assoc, fac, (hl i).1]
  · apply h.hom_ext
    intro i
    rw [Category.assoc, h.fac]
    exact (hl i).2
  · rintro g ⟨hg, eg⟩
    apply h.hom_ext
    intro i
    rw [h.fac]
    exact hu i _ ⟨by change (g ≫ p.app i) ≫ _ = _; rw [Category.assoc, ht, hg],
      by rw [← Category.assoc, eg]⟩

abbrev sp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

lemma sp_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) : sp (g.comp f) = sp g ≫ sp f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

lemma sp_injective {R S : Type u} [CommRing R] [CommRing S] :
    Function.Injective (sp (R := R) (S := S)) := by
  intro a b e
  exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp e)

lemma universal_of_limit [IsLocalRing A] (h : IsLimit (Cone.mk _ p))
    {x : X} (f : X.presheaf.stalk x →+* A) [IsLocalHom f]
    (ht : ∀ i, p.app i ≫ base s i = sp f ≫ X.fromSpecStalk x) : Universal f := by
  intro B _ _ b _ e he
  have hr : (e.comp (residue A)).comp f = (residue B).comp b := by
    ext a
    exact DFunLike.congr_fun he (residue _ a)
  obtain ⟨g, ⟨hg, eg⟩, hu⟩ := limitLift h _ ht (sp b ≫ X.fromSpecStalk x)
    (sp (e.comp (residue A))) (by
      rw [← Category.assoc, ← sp_comp, hr, sp_comp, Category.assoc])
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  refine ⟨a.hom, ⟨sp_injective ?_, sp_injective ?_⟩, ?_⟩
  · rw [sp_comp]
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Category.assoc]
    exact hg
  · rw [sp_comp]
    exact eg
  · rintro d ⟨hd, ed⟩
    apply sp_injective
    apply hu (sp d)
    constructor
    · rw [← Category.assoc, ← sp_comp, hd]
    · exact (sp_comp d (residue B)).symm.trans (congrArg sp ed)

lemma pointLocal [IsLocalRing A] (h : IsLimit (Cone.mk _ p))
    (q : A →+* K) (hq : ∀ i, sp q ≫ p.app i = liftPoint s i) : IsLocalHom q := by
  have hx (i) : p.app i (sp q (closedPoint K)) = y s i := by
    exact congrArg (fun f : Spec (.of K) ⟶ (diagram s).obj i => f (closedPoint K)) (hq i)
  have hl := (PrimeSpectrum.le_iff_specializes (closedPoint A)
    (sp q (closedPoint K))).mpr (specializesLimit h _ hx (closedPoint A))
  constructor
  intro a ha
  by_contra hn
  exact (show ¬ IsUnit (q a) from hl (show a ∈ maximalIdeal A from hn)) ha

lemma commonBase (p : (Functor.const (N s)).obj (Spec A) ⟶ diagram s) :
    ∃ t : Spec A ⟶ X, ∀ i, p.app i ≫ base s i = t := by
  have := (indexing s).2.1
  have aux {i j : N s} (a : i ⟶ j) :
      p.app i ≫ base s i = p.app j ≫ base s j := by
    rw [← over a, ← Category.assoc, (Cone.mk _ p).w a]
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := N s)
  exact ⟨_, fun j => (aux (IsCofiltered.minToRight i j)).symm.trans
    (aux (IsCofiltered.minToLeft i j))⟩

structure Presentation (s : Spec (.of K) ⟶ X) (x : X) where
  ring : CommRingCat.{u}
  [localRing : IsLocalRing ring]
  f : X.presheaf.stalk x →+* ring
  [localMap : IsLocalHom f]
  e : ResidueField ring →+* K
  p : (Functor.const (N s)).obj (Spec ring) ⟶ diagram s
  limit : IsLimit (Cone.mk _ p)
  fac : ∀ i, p.app i ≫ base s i = sp f ≫ X.fromSpecStalk x
  chosen : ∀ i, sp (e.comp (residue ring)) ≫ p.app i = liftPoint s i
  center : ∀ i, p.app i (closedPoint ring) = y s i

attribute [instance] Presentation.localRing Presentation.localMap

lemma presentation_exists (x : X) (hx : s (closedPoint K) = x) :
    Nonempty (Presentation s x) := by
  obtain ⟨A, p, q, ⟨h⟩, hq⟩ := affineLimit s
  obtain ⟨a, rfl⟩ := Spec.map_surjective q
  have hc (i) : p.app i (Spec.map a (closedPoint K)) = y s i :=
    congrArg (fun f : Spec (.of K) ⟶ (diagram s).obj i => f (closedPoint K)) (hq i)
  have := limitLocal h _ hc
  have ha : IsLocalHom a.hom := pointLocal h a.hom hq
  rw [Spec_closedPoint] at hc
  obtain ⟨t, ht⟩ := commonBase p
  obtain ⟨i⟩ := (indexing s).2.1.nonempty
  have he : t (closedPoint A) = x := by
    rw [← ht i]
    change base s i (p.app i (closedPoint A)) = x
    rw [hc, ← hx]
    exact congrArg (fun f : Spec (.of K) ⟶ X => f (closedPoint K))
      (show liftPoint s i ≫ base s i = s from Over.w i.val)
  obtain ⟨f,hf,ef⟩ := localLeg t he
  exact ⟨⟨A, f.hom, ResidueField.lift a.hom, p, h,
    fun j => (ht j).trans ef.symm, hq, hc⟩⟩

namespace Presentation
variable {x : X} (M : Presentation s x)

theorem local_colimit : localColimit s M.ring M.p.app :=
  localColimit_of_limit M.limit M.center

theorem universal : Universal M.f := universal_of_limit M.limit M.f M.fac

theorem point_eq :
    sp (M.e.comp (ResidueField.map M.f)) ≫ X.fromSpecResidueField x = s := by
  obtain ⟨i⟩ := (indexing s).2.1.nonempty
  have e : (M.e.comp (ResidueField.map M.f)).comp (residue (X.presheaf.stalk x)) =
      (M.e.comp (residue M.ring)).comp M.f := by ext; rfl
  change sp _ ≫ sp (residue (X.presheaf.stalk x)) ≫ X.fromSpecStalk x = s
  rw [← Category.assoc, ← sp_comp, e, sp_comp, Category.assoc, ← M.fac i,
    ← Category.assoc, M.chosen]
  exact Over.w i.val

theorem ordinary_residue (Y : Scheme.{u}) (z : Y)
    (P : Presentation (K := Y.residueField z) (Y.fromSpecResidueField z) z) :
    Function.Bijective (ResidueField.map P.f) := by
  have he : P.e.comp (ResidueField.map P.f) = RingHom.id _ := by
    apply sp_injective
    apply (cancel_mono (Y.fromSpecResidueField z)).mp
    refine P.point_eq.trans ?_
    change Y.fromSpecResidueField z = Spec.map (𝟙 (Y.residueField z)) ≫ Y.fromSpecResidueField z
    rw [Spec.map_id, Category.id_comp]
  refine ⟨(ResidueField.map P.f).injective, fun a => ⟨P.e a, P.e.injective ?_⟩⟩
  exact DFunLike.congr_fun he (P.e a)
end Presentation

namespace Presentation
variable {x : X} (M : Presentation s x)

abbrev stage (i : N s) := i.obj.left.unop

def leg (i : N s) : stage i →+* M.ring :=
  (Spec.map_surjective (show Spec M.ring ⟶ Spec (stage i) from M.p.app i)).choose.hom

lemma leg_spec (i : N s) : sp (M.leg i) = M.p.app i :=
  (Spec.map_surjective (show Spec M.ring ⟶ Spec (stage i) from M.p.app i)).choose_spec

lemma covers (a : M.ring) : ∃ i, a ∈ Set.range (M.leg i) := by
  have := (indexing s).2.1
  let E := (equivSmallModel.{u} (N s)).symm
  have := IsCofiltered.of_equivalence E.symm
  have (i : _) : IsAffine ((E.functor ⋙ diagram s).obj i) :=
    inferInstanceAs (IsAffine ((diagram s).obj (E.functor.obj i)))
  have h := (Functor.Initial.isLimitWhiskerEquiv E.functor _).symm M.limit
  obtain ⟨i,b,hb⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit _ _ h
    ((Scheme.ΓSpecIso M.ring).inv a)
  let j := E.functor.obj i
  refine ⟨j, (Scheme.ΓSpecIso (stage j)).hom b, ?_⟩
  change (M.p.app j).appTop b = (Scheme.ΓSpecIso M.ring).inv a at hb
  have e := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (M.leg j))) b
  change (Scheme.ΓSpecIso M.ring).hom ((sp (M.leg j)).appTop b) = _ at e
  erw [M.leg_spec, hb, Iso.inv_hom_id_apply] at e
  exact e.symm

lemma range_mono {i j : N s} (u : i ⟶ j) :
    Set.range (M.leg j) ⊆ Set.range (M.leg i) := by
  obtain ⟨a, ha⟩ := Spec.map_surjective
    (show Spec (stage i) ⟶ Spec (stage j) from (diagram s).map u)
  have e : M.leg j = (M.leg i).comp a.hom := by
    apply sp_injective
    rw [sp_comp]
    refine (M.leg_spec j).trans ?_
    exact ((Cone.mk _ M.p).w u).symm.trans
      (congrArg₂ (· ≫ ·) (M.leg_spec i).symm ha.symm)
  rw [e]
  rintro _ ⟨b,rfl⟩
  exact ⟨_,rfl⟩

open Polynomial
lemma descend (F : Polynomial M.ring) (hF : F.Monic) :
    ∃ i, ∃ G : Polynomial (stage i), G.map (M.leg i) = F ∧ G.Monic := by
  classical
  have := (indexing s).2.1
  choose I hI using M.covers
  obtain ⟨j,hj⟩ := IsCofiltered.inf_objs_exists (F.support.image fun n => I (F.coeff n))
  have hl : F ∈ Polynomial.lifts (M.leg j) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ F.support
    · exact M.range_mono (hj (Finset.mem_image_of_mem _ hn)).some (hI _)
    · exact ⟨0, by simp [notMem_support_iff.mp hn]⟩
  obtain ⟨G,hG,_,hm⟩ := lifts_and_degree_eq_and_monic hl hF
  exact ⟨j,G,hG,hm⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
lemma refineEtale (i : N s) (B : CommRingCat.{u}) (g : Spec B ⟶ (diagram s).obj i)
    (hg : Etale g) (q : Spec (.of K) ⟶ Spec B) (hq : q ≫ g = liftPoint s i) :
    ∃ l : Spec M.ring ⟶ Spec B, l ≫ g = M.p.app i ∧
      sp (M.e.comp (residue M.ring)) ≫ l = q := by
  have : Etale (base s i) := i.obj.prop
  let j := (affineFiber s).elementsMk (Scheme.AffineEtale.mk (g ≫ base s i))
    (Over.homMk q (by
      change q ≫ g ≫ base s i = s
      rw [← Category.assoc, hq]
      exact Over.w i.val))
  let b : (inclusion s).obj j ⟶ (inclusion s).obj i :=
    ⟨MorphismProperty.Over.homMk g rfl (by simp), by
      apply Over.OverMorphism.ext
      exact hq⟩
  obtain ⟨a, ha⟩ := (inclusion s).map_surjective b
  have he : (diagram s).map a = g := congrArg (fun f => f.hom.left) ha
  exact ⟨M.p.app j, he ▸ (Cone.mk _ M.p).w a, M.chosen j⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma liftAlgebra (i : N s) [Algebra (stage i) M.ring]
    (hi : algebraMap (stage i) M.ring = M.leg i)
    [Algebra (stage i) K] (hk : algebraMap (stage i) K =
      (M.e.comp (residue M.ring)).comp (M.leg i))
    (B : Type u) [CommRing B] [Algebra (stage i) B] [Algebra.Etale (stage i) B]
    (q : B →ₐ[stage i] K) :
    ∃ l : B →ₐ[stage i] M.ring, ∀ b, M.e (residue M.ring (l b)) = q b := by
  let g := algebraMap (stage i) B
  have hg : Etale (sp g) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have he : sp q.toRingHom ≫ sp g = liftPoint s i := by
    rw [← sp_comp, show q.toRingHom.comp g = algebraMap (stage i) K from q.comp_algebraMap,
      hk, sp_comp]
    exact (congrArg (_ ≫ ·) (M.leg_spec i)).trans (M.chosen i)
  obtain ⟨l, hl, el⟩ := M.refineEtale i (.of B) (sp g) hg (sp q.toRingHom) he
  obtain ⟨a, rfl⟩ := Spec.map_surjective l
  have ha : a.hom.comp g = algebraMap (stage i) M.ring := by
    apply sp_injective
    rw [sp_comp, hi]
    exact hl.trans (M.leg_spec i).symm
  have ea : (M.e.comp (residue M.ring)).comp a.hom = q.toRingHom :=
    sp_injective ((sp_comp _ _).trans el)
  exact ⟨⟨a.hom, fun r => DFunLike.congr_fun ha r⟩, fun b => DFunLike.congr_fun ea b⟩

lemma simpleRoot (F : Polynomial M.ring) (hF : F.Monic) (a : K)
    (ha : F.eval₂ (M.e.comp (residue M.ring)) a = 0)
    (hd : F.derivative.eval₂ (M.e.comp (residue M.ring)) a ≠ 0) :
    ∃ b : M.ring, F.IsRoot b ∧ M.e (residue M.ring b) = a := by
  obtain ⟨i,G,rfl,hG⟩ := M.descend F hF
  let := (M.leg i).toAlgebra
  let := ((M.e.comp (residue M.ring)).comp (M.leg i)).toAlgebra
  let P : StandardEtalePair (stage i) :=
    ⟨G,hG,G.derivative,1,0,1, by simp⟩
  rw [eval₂_map] at ha
  rw [derivative_map, eval₂_map] at hd
  have hp : P.HasMap a := ⟨ha, isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨l,hl⟩ := M.liftAlgebra i rfl rfl P.Ring (P.lift a hp)
  refine ⟨l P.X, ?_, (hl _).trans (P.lift_X a hp)⟩
  rw [Polynomial.IsRoot, eval_map]
  exact (P.hasMap_X.map l).1

theorem henselian : HenselianLocalRing M.ring := by
  constructor
  intro F hF a ha hd
  let r := M.e.comp (residue M.ring)
  have hr (G : Polynomial M.ring) : G.eval₂ r (r a) = r (G.eval a) :=
    Polynomial.eval₂_at_apply r a
  obtain ⟨b,hb,eb⟩ := M.simpleRoot F hF (r a)
    (by rw [hr]; exact (congrArg M.e ((residue_eq_zero_iff _).mpr ha)).trans (map_zero _))
    (by rw [hr]; exact (hd.map r).ne_zero)
  refine ⟨b,hb,(residue_eq_zero_iff _).mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact M.e.injective eb


theorem sepClosed [IsSepClosed K] : IsSepClosed (ResidueField M.ring) := by
  apply IsSepClosed.of_exists_root
  intro F hF hi hs
  have hl : F ∈ Polynomial.lifts (residue M.ring) :=
    (lifts_iff_coeff_lifts _).mpr fun _ => residue_surjective _
  obtain ⟨G,rfl,_,hm⟩ := lifts_and_degree_eq_and_monic hl hF
  obtain ⟨a,ha⟩ := IsSepClosed.exists_root ((G.map (residue M.ring)).map M.e)
    (by rw [hF.degree_map]; exact (degree_pos_of_irreducible hi).ne') hs.map
  rw [Polynomial.IsRoot, eval_map] at ha
  have hd := hs.eval₂_derivative_ne_zero M.e ha
  rw [eval₂_map] at ha
  rw [derivative_map,eval₂_map] at hd
  obtain ⟨b,hb,-⟩ := M.simpleRoot G hm a ha hd
  exact ⟨residue M.ring b, by rw [eval_map, eval₂_at_apply, show G.eval b = 0 from hb, map_zero]⟩

end Presentation

abbrev fromStalk (i : N s) := ((diagram s).obj i).fromSpecStalk (y s i)

def localDiagram (s : Spec (.of K) ⟶ X) : (N s)ᵒᵖ ⥤ CommRingCat.{u} where
  obj i := stalk s i.unop
  map a := transition s a.unop
  map_id i := by
    apply Spec.map_inj.mp
    apply (cancel_mono (fromStalk i.unop)).mp
    rw [Spec.map_id, Category.id_comp]
    exact (transition_spec (𝟙 i.unop)).trans (by rw [(diagram s).map_id, Category.comp_id])
  map_comp {i j k} a b := by
    apply Spec.map_inj.mp
    apply (cancel_mono (fromStalk i.unop)).mp
    unfold fromStalk
    rw [Spec.map_comp, Category.assoc (Spec.map (transition s b.unop)), transition_spec a.unop, ← Category.assoc, transition_spec b.unop,
        Category.assoc, ← (diagram s).map_comp]
    exact transition_spec (b.unop ≫ a.unop)

lemma local_injective {i j : N s} (a : i ⟶ j) :
    Function.Injective (transition s a) := by
  have : Etale (base s i) := i.obj.prop
  have : Etale (base s j) := j.obj.prop
  have : Etale ((diagram s).map a ≫ base s j) := by rw [over]; infer_instance
  have := Etale.of_comp ((diagram s).map a) (base s j)
  have aux {Y Z : Scheme.{u}} (f : Y ⟶ Z) [Etale f] (x : Y) (z : Z) (e : z = f x) :
      Function.Injective (eqToHom (congrArg Z.presheaf.stalk e) ≫ f.stalkMap x) := by
    subst z
    simp only [eqToHom_refl, Category.id_comp]
    have hf := Flat.stalkMap f x
    algebraize [(f.stalkMap x).hom]
    have : IsLocalHom (algebraMap (Z.presheaf.stalk (f x)) (Y.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Z.presheaf.stalk (f x))
      (B := Y.presheaf.stalk x)
    exact FaithfulSMul.algebraMap_injective _ _
  exact aux ((diagram s).map a) (y s i) (y s j)
    (congrArg (fun f : Spec (.of K) ⟶ (diagram s).obj j => f (closedPoint K))
      (pointed s a).symm)


namespace Presentation
variable {x : X} (M : Presentation s x)

lemma localCocone :
    ∃ d : localDiagram s ⟶ (Functor.const _).obj M.ring,
      Nonempty (IsColimit (Cocone.mk _ d)) ∧
      ∀ i, IsLocalHom (d.app (op i)).hom ∧ Spec.map (d.app (op i)) ≫ fromStalk i = M.p.app i := by
  obtain ⟨g,hg,eg,hu⟩ := M.local_colimit
  let d : localDiagram s ⟶ (Functor.const _).obj M.ring :=
    { app := fun i => g i.unop
      naturality := fun _ _ a => (hg a.unop).trans (Category.comp_id _).symm }
  have h (t : Cocone (localDiagram s)) := hu t.pt (fun i => t.ι.app (op i))
    (fun a => t.w a.op)
  unfold ExistsUnique at h
  choose f hf uf using h
  exact ⟨d, ⟨⟨f, fun t i => hf t i.unop, fun t m hm => uf t m (fun i => hm (op i))⟩⟩, eg⟩

lemma smallFactor {J : Type u} [Category.{u} J] [IsFiltered J] {D : J ⥤ CommRingCat.{u}}
    {t : Cocone D} (h : IsColimit t) (inj : ∀ {i j} (a : i ⟶ j), Function.Injective (D.map a))
    {n : ℕ} (v : Fin n → t.pt) :
    ∃ i, Function.Injective (t.ι.app i) ∧ ∀ j, v j ∈ Set.range (t.ι.app i) := by
  classical
  have H := isColimitOfPreserves (forget CommRingCat) h
  choose I b hb using fun j => Types.jointly_surjective_of_isColimit H (v j)
  obtain ⟨i,hi⟩ := IsFiltered.sup_objs_exists (Finset.univ.image I)
  refine ⟨i, ?_, ?_⟩
  · intro a b hab
    obtain ⟨j,f,hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' H (i := i) a b).mp hab
    exact inj f hf
  · intro j
    let f := (hi (Finset.mem_image_of_mem I (Finset.mem_univ j))).some
    exact ⟨D.map f (b j), (ConcreteCategory.congr_hom (t.w f) (b j)).trans (hb j)⟩

lemma finiteStage {n : ℕ} (v : Fin n → M.ring) :
    ∃ (i : N s) (g : stalk s i ⟶ M.ring),
      IsLocalHom g.hom ∧ Spec.map g ≫ fromStalk i = M.p.app i ∧
      Function.Injective g ∧ ∀ j, v j ∈ Set.range g := by
  classical
  obtain ⟨d,⟨hd⟩,ed⟩ := M.localCocone
  have := (indexing s).2.1
  let E := (equivSmallModel.{u} (N s)).symm
  have := IsCofiltered.of_equivalence E.symm
  have h := (Functor.Final.isColimitWhiskerEquiv E.functor.op _).symm hd
  obtain ⟨i,hi,hv⟩ := smallFactor h (fun a => local_injective (E.functor.map a.unop)) v
  exact ⟨E.functor.obj i.unop, d.app (E.functor.op.obj i), (ed _).1, (ed _).2, hi, hv⟩

abbrev R {X : Scheme.{u}} (x : X) := X.presheaf.stalk x

lemma factor {n : ℕ} (v : Fin n → M.ring) :
    ∃ (S : CommRingCat.{u}) (_ : IsLocalRing S) (a : R x →+* S) (b : S →+* M.ring),
      IsLocalHom a ∧ IsLocalHom b ∧ a.Flat ∧ a.EssFiniteType ∧ a.FormallyUnramified ∧
      b.comp a = M.f ∧ Function.Injective b ∧ ∀ j, v j ∈ Set.range b := by
  obtain ⟨i,g,hg,eg,ig,hv⟩ := M.finiteStage v
  have h : base s i (y s i) = x := by
    have : IsLocalHom (CommRingCat.ofHom M.f).hom := M.localMap
    have e := congrArg (fun t : Spec M.ring ⟶ X => t (closedPoint M.ring)) (M.fac i)
    change base s i (M.p.app i (closedPoint M.ring)) =
      X.fromSpecStalk x (Spec.map (CommRingCat.ofHom M.f) (closedPoint M.ring)) at e
    erw [M.center, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at e
    exact e
  have et : Etale (base s i) := i.obj.prop
  have aux {Y : Scheme.{u}} (t : Y ⟶ X) [Etale t] (z : Y) (x : X) (h : t z = x) :
      ∃ a : R x →+* R z, IsLocalHom a ∧ a.Flat ∧ a.EssFiniteType ∧ a.FormallyUnramified ∧
        sp a ≫ X.fromSpecStalk x = Y.fromSpecStalk z ≫ t := by
    subst x
    exact ⟨(t.stalkMap z).hom, inferInstance, Flat.stalkMap t z, LocallyOfFiniteType.stalkMap t z,
      FormallyUnramified.stalkMap t z, Scheme.SpecMap_stalkMap_fromSpecStalk t⟩
  obtain ⟨a,ha,hf,he,hu,ea⟩ := aux _ _ _ h
  refine ⟨_, inferInstance, a, g.hom, ha, hg, hf, he, hu, ?_, ig, hv⟩
  apply sp_injective
  apply (cancel_mono (X.fromSpecStalk x)).mp
  rw [sp_comp, Category.assoc, ea, ← Category.assoc, ← M.fac i]
  exact congrArg (· ≫ base s i) eg


theorem faithfullyFlat :
    letI := M.f.toAlgebra
    Module.FaithfullyFlat (R x) M.ring := by
  let := M.f.toAlgebra
  have : IsLocalHom (algebraMap (R x) M.ring) := M.localMap
  suffices Module.Flat (R x) M.ring from Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply Module.Flat.of_forall_isTrivialRelation
  intro n r v hv
  obtain ⟨S,_,a,b,_,_,hf,_,_,he,hi,hs⟩ := M.factor v
  algebraize [a]
  choose w hw using hs
  have sm (c : R x) (y : S) : b (c • y) = c • b y := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (· * b y) (DFunLike.congr_fun he c)
  have rel : ∑ i, r i • w i = 0 := by
    apply hi
    rw [map_sum, map_zero]
    simpa only [sm, hw] using hv
  obtain ⟨k,d,y,hy,hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero rel
  exact ⟨k,d,b ∘ y, fun i => by rw [← hw i, hy, map_sum]; simp only [sm, Function.comp_apply], hd⟩

lemma sepStage {D S T : Type u} [CommRing D] [CommRing S] [CommRing T]
    [IsLocalRing D] [IsLocalRing S] [IsLocalRing T]
    (f : D →+* T) [IsLocalHom f] (a : D →+* S) (b : S →+* T)
    [ha : IsLocalHom a] [IsLocalHom b] (he : a.EssFiniteType)
    (hu : a.FormallyUnramified) (h : b.comp a = f) (v : S) :
    letI := (ResidueField.map f).toAlgebra
    IsSeparable (ResidueField D) (residue T (b v)) := by
  let := (ResidueField.map f).toAlgebra
  algebraize [a]
  have : IsLocalHom (algebraMap D S) := ha
  let g : ResidueField S →ₐ[ResidueField D] ResidueField T :=
    ⟨ResidueField.map b, fun y => by
      obtain ⟨r,rfl⟩ := residue_surjective y
      exact congrArg (residue T) (DFunLike.congr_fun h r)⟩
  have hv := Algebra.IsSeparable.isSeparable (ResidueField D) (residue S v)
  have hgv : g (residue S v) = residue T (b v) := ResidueField.map_residue b v
  have t := IsSeparable.map g g.injective hv
  rw [hgv] at t
  exact t


theorem separable :
    letI := (ResidueField.map M.f).toAlgebra
    Algebra.IsSeparable (ResidueField (R x)) (ResidueField M.ring) := by
  let := (ResidueField.map M.f).toAlgebra
  constructor
  intro z
  obtain ⟨u,rfl⟩ := residue_surjective z
  obtain ⟨S,_,a,b,ha,hb,_,he,hu,h,_,hs⟩ := M.factor (fun _ : Fin 1 => u)
  obtain ⟨v,rfl⟩ := hs 0
  exact sepStage M.f a b he hu h v

lemma valuationStage {D S : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [CommRing S] [IsLocalRing S] (a : D →+* S) [IsLocalHom a]
    (he : a.EssFiniteType) (hu : a.FormallyUnramified)
    {π : D} (hπ : Irreducible π) {v : S} (hv : v ≠ 0) :
    ∃ n : ℕ, Associated (a π ^ n) v := by
  algebraize [a]
  have : IsLocalHom (algebraMap D S) := inferInstanceAs (IsLocalHom a)
  have := Algebra.EssFiniteType.isNoetherianRing D S
  have hm : maximalIdeal S = Ideal.span {a π} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := D), hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
    rfl
  have fin : FiniteMultiplicity (a π) v := by
    by_contra! h
    apply hv
    change v ∈ (⊥ : Ideal S)
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S) (Ideal.IsPrime.ne_top inferInstance)]
    apply Ideal.mem_iInf.mpr
    rintro (_|n)
    · simp
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h n
  obtain ⟨c,ec,hc⟩ := fin.exists_eq_pow_mul_and_not_dvd
  have cu : IsUnit c := by
    by_contra hn
    have mem : c ∈ maximalIdeal S := hn
    rw [hm, Ideal.mem_span_singleton] at mem
    exact hc mem
  exact ⟨_,cu.unit,ec.symm⟩

lemma injective : Function.Injective M.f := by
  let := M.f.toAlgebra
  have := M.faithfullyFlat
  exact FaithfulSMul.algebraMap_injective (R x) M.ring

section
variable [IsDomain (R x)] [IsDiscreteValuationRing (R x)]
include M

lemma valuation {π : R x} (hπ : Irreducible π) {v : M.ring} (hv : v ≠ 0) :
    ∃ n : ℕ, Associated (M.f π ^ n) v := by
  obtain ⟨S,_,a,b,ha,_,_,he,hu,h,_,hs⟩ := M.factor (fun _ : Fin 1 => v)
  obtain ⟨w,rfl⟩ := hs 0
  obtain ⟨n,hn⟩ := valuationStage a he hu hπ (v := w) (by rintro rfl; exact hv (map_zero b))
  refine ⟨n, ?_⟩
  rw [← h, RingHom.comp_apply, ← map_pow]
  exact hn.map b

lemma domain : IsDomain M.ring := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R x)
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro v w h
  by_contra! hn
  obtain ⟨n,hv⟩ := M.valuation hπ hn.1
  obtain ⟨m,hw⟩ := M.valuation hπ hn.2
  have e := (hv.mul_mul hw).eq_zero_iff.mpr h
  rw [← pow_add, ← map_pow, ← map_zero M.f] at e
  exact pow_ne_zero _ hπ.ne_zero (M.injective e)

lemma uniformizer [IsDomain M.ring] (π : R x) (hπ : Irreducible π) :
    Irreducible (M.f π) := by
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
  · exact fun h => hπ.ne_zero (M.injective (h.trans (map_zero _).symm))
  apply le_antisymm
  · intro v hv
    by_cases h : v = 0
    · exact h ▸ Ideal.zero_mem _
    obtain ⟨n,hn⟩ := M.valuation hπ h
    rw [Ideal.mem_span_singleton]
    cases n with
    | zero => rw [pow_zero] at hn; exact False.elim (hv (associated_one_iff_isUnit.mp hn.symm))
    | succ n => exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hn.dvd
  · rw [Ideal.span_singleton_le_iff_mem]
    exact fun hu => hπ.not_isUnit (IsLocalHom.map_nonunit π hu)

end

def fracMap {D T : Type u} [CommRing D] [CommRing T] [IsDomain D] [IsDomain T]
    (f : D →+* T) (hf : Function.Injective f) : FractionRing D →+* FractionRing T :=
  IsFractionRing.lift (g := (algebraMap T (FractionRing T)).comp f)
    ((IsFractionRing.injective T (FractionRing T)).comp hf)

lemma fracMap_apply {D T : Type u} [CommRing D] [CommRing T] [IsDomain D] [IsDomain T]
    (f : D →+* T) (hf : Function.Injective f) (d : D) :
    fracMap f hf (algebraMap D (FractionRing D) d) = algebraMap T (FractionRing T) (f d) :=
  IsFractionRing.lift_algebraMap _ d

lemma algebraicStage {D S T : Type u} [CommRing D] [CommRing S] [CommRing T]
    [IsDomain D] [IsDomain T] (f : D →+* T) (hf : Function.Injective f)
    (a : D →+* S) (b : S →+* T) (he : a.EssFiniteType)
    (hu : a.FormallyUnramified) (h : b.comp a = f) (hb : Function.Injective b) (v w : S) :
    letI := (fracMap f hf).toAlgebra
    IsAlgebraic (FractionRing D)
      (algebraMap T (FractionRing T) (b v) / algebraMap T (FractionRing T) (b w)) := by
  have := Function.Injective.isDomain b hb
  have ha : Function.Injective a := by
    intro d e hde
    apply hf
    rw [← h, RingHom.comp_apply, RingHom.comp_apply, hde]
  algebraize [a]
  let := (fracMap f hf).toAlgebra
  let := (fracMap a ha).toAlgebra
  have : IsScalarTower D S (FractionRing S) := inferInstance
  have : IsScalarTower D (FractionRing D) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun d => (fracMap_apply a ha d).symm
  have : Algebra.EssFiniteType S (FractionRing S) :=
    .of_isLocalization _ (nonZeroDivisors S)
  have : Algebra.FormallyUnramified S (FractionRing S) :=
    .of_isLocalization (nonZeroDivisors S)
  have : Algebra.EssFiniteType D (FractionRing S) := .comp _ S _
  have : Algebra.FormallyUnramified D (FractionRing S) := .comp _ S _
  have : Algebra.EssFiniteType (FractionRing D) (FractionRing S) := .of_comp D _ _
  have : Algebra.FormallyUnramified (FractionRing D) (FractionRing S) :=
    .of_restrictScalars D _ _
  have := Algebra.FormallyUnramified.isSeparable (FractionRing D) (FractionRing S)
  have eq : (fracMap b hb).comp (fracMap a ha) = fracMap f hf := by
    apply IsFractionRing.ringHom_ext (A := D)
    intro d
    rw [RingHom.comp_apply, fracMap_apply, fracMap_apply, fracMap_apply]
    exact congrArg _ (DFunLike.congr_fun h d)
  let g : FractionRing S →ₐ[FractionRing D] FractionRing T :=
    ⟨fracMap b hb, fun d => DFunLike.congr_fun eq d⟩
  have alg := IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic
    (R := FractionRing D) (algebraMap S (FractionRing S) v / algebraMap S (FractionRing S) w))
  rw [map_div₀] at alg
  change IsAlgebraic _ (fracMap b hb _ / fracMap b hb _) at alg
  rw [fracMap_apply, fracMap_apply] at alg
  exact alg

theorem dvr : DVR M.f := by
  intro _ _
  have := M.domain
  refine ⟨this, ?_, M.uniformizer, fracMap M.f M.injective,
    RingHom.ext (fracMap_apply M.f M.injective), ?_⟩
  · obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R x)
    exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨M.f π, M.uniformizer π hπ, fun h => M.valuation hπ h⟩
  · let := (fracMap M.f M.injective).toAlgebra
    constructor
    intro z
    obtain ⟨v,w,_,rfl⟩ := IsFractionRing.div_surjective M.ring z
    obtain ⟨S,_,a,b,_,_,_,he,hu,h,hb,hs⟩ :=
      M.factor (fun i : Fin 2 => if i = 0 then v else w)
    obtain ⟨v',hv⟩ := hs 0
    obtain ⟨w',hw⟩ := hs 1
    change b v' = v at hv
    change b w' = w at hw
    rw [← hv, ← hw]
    exact algebraicStage M.f M.injective a b he hu h hb v' w'

end Presentation

theorem ordinary : Specs.GeoVolumeTwo.EtaStrict.ordinary.{u} := by
  intro X x
  obtain ⟨M⟩ := presentation_exists (K := X.residueField x) (s := X.fromSpecResidueField x)
    x (Scheme.fromSpecResidueField_apply _ _)
  exact ⟨M.ring,M.henselian,M.f,M.localMap,M.e,M.p,⟨M.limit⟩,M.fac,M.chosen,
    M.local_colimit,M.faithfullyFlat,M.universal,Presentation.ordinary_residue X x M⟩

theorem strict : Specs.GeoVolumeTwo.EtaStrict.strict.{u} := by
  intro X K _ _ s
  obtain ⟨M⟩ := presentation_exists (s := s) (s (closedPoint K)) rfl
  exact ⟨M.ring,M.henselian,M.f,M.localMap,M.e,M.p,⟨M.limit⟩,M.fac,M.chosen,
    M.local_colimit,M.faithfullyFlat,M.universal,
    show _ ∧ _ ∧ _ from ⟨M.separable,M.sepClosed,M.dvr⟩⟩

end GeoVolumeTwo.EtaStrict
