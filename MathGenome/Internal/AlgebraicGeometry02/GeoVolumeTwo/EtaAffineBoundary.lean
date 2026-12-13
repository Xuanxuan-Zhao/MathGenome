import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SmoothFactorial
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAffineBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Curves
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open Specs.GeoVolumeTwo.EtaAffineBoundary
open private integral_of_smooth_connected from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
open private geometricallyIntegralOfAlgClosed from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

universe u
noncomputable section
namespace GeoVolumeTwo.EtaAffineBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem completion : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u} := by
  intro k _ _ U _ _ hu
  have : SmoothOfRelativeDimension 1 U.hom := hu.2
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  have := integral_of_smooth_connected U.hom
  have hc := (Curves.integralCurve_iff U.hom).mpr ⟨this, hu.1⟩
  obtain ⟨_, hn⟩ := CurveModel.smoothIntegral U.hom hc.2.2.2
  obtain ⟨C, j, hj, ho, hf⟩ := CurveModel.normalOpen U.hom hc hn
  have ne : (Set.range j)ᶜ.Nonempty := by
    by_contra h
    have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
      (TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun x =>
        Classical.byContradiction fun hx => h ⟨x, hx⟩)
    have hp : IsProper U.hom := by rw [← hj]; infer_instance
    have : IsFinite U.hom := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp, inferInstance⟩
    have := IsLocallyArtinian.of_locallyQuasiFinite U.hom
    exact CurveModel.generic_not_closed hc.2.2.2 isClosed_singleton
  let D := ↥(Set.range j)ᶜ
  have hD (x : D) : IsClosed ({x.val} : Set C.scheme) := by
    apply SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint C.isCurve.2.2.2
    intro e
    apply x.property
    rw [e]
    exact ((genericPoint_spec C.scheme).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      (by rw [Set.univ_inter]; exact Set.range_nonempty _)
  let V : SchemeOverRing k := Over.mk C.structureMap
  let p : D → Pt V := fun x => Over.homMk (pointOfClosedPoint C.structureMap x.val (hD x))
    (pointOfClosedPoint_comp C.structureMap x.val (hD x))
  refine ⟨V, Over.homMk j hj, D, hf.to_subtype, ne.to_subtype, p,
    inferInstance, C.isCurve.1, ?_, ho, Subtype.val, Subtype.val_injective,
    Subtype.range_val, fun i => ⟨?_, hD i⟩⟩
  · obtain ⟨n, f, hi⟩ := CurveModel.projective k C
    exact ⟨((Curves.integralCurve_iff _).mp C.isCurve).2,
      CurveModel.smooth C.structureMap C.isCurve C.normal,
      ⟨n, f.left, hi, Over.w f⟩, geometricallyIntegralOfAlgClosed C.structureMap⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact pointOfClosedPoint_apply C.structureMap i.val (hD i) t
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply C.structureMap i.val (hD i) _⟩

section Algebra
variable {A B L : Type*} [CommGroup A] [CommGroup B] [CommGroup L]
  {d : ℕ}

/-- A surjection with divisible kernel induces an isomorphism modulo powers. -/
lemma powers_of_surjective (f : A →* B) (hf : Function.Surjective f)
    (hk : ∀ a, f a = 1 → ∃ x, x ^ d = a) : Powers d f := by
  constructor
  · intro a
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨x, rfl⟩ := hf b
      obtain ⟨y, hy⟩ := hk (a / x ^ d) (by rw [map_div, map_pow, hb, div_self'])
      exact ⟨y * x, by rw [mul_pow, hy, div_mul_cancel]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f x, (map_pow f x d).symm⟩
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, 1, by simp⟩

lemma powers_of_same_lattice (s : A →* B) (v : A →* L) (w : B →* L)
    (hs : w.comp s = v) (hv : Function.Surjective v)
    (ha : Powers d v) (hb : Powers d w) : Powers d s := by
  constructor
  · intro a
    rw [← hb.1, ← ha.1, ← hs]
    rfl
  · intro b
    obtain ⟨a, he⟩ := hv (w b)
    obtain ⟨y, hy⟩ := (hb.1 (b / s a)).mp ⟨1, by
      rw [map_div, ← MonoidHom.comp_apply, hs, he, div_self', one_pow]⟩
    exact ⟨a, y, by rw [hy, mul_div_cancel]⟩

lemma units_roots {k : Type u} [Field k] [IsAlgClosed k] (hd : 1 ≤ d)
    (z : kˣ) : ∃ y : kˣ, y ^ d = z := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z.val hd
  have hn : x ≠ 0 := by
    rintro rfl
    exact z.ne_zero (hx.symm.trans (zero_pow (Nat.ne_of_gt hd)))
  exact ⟨Units.mk0 x hn, Units.ext hx⟩

lemma lattice_quotient {P : Type*} [CommGroup P]
    (c : L →* P) (v : A →* L) (he : v.range = c.ker)
    (hk : ∀ a, v a = 1 → ∃ x, x ^ d = a) :
    ∃ l : A →* c.ker, (∀ a, (l a).val = v a) ∧ Powers d l := by
  let l := v.codRestrict c.ker fun a => by rw [← he]; exact ⟨a, rfl⟩
  refine ⟨l, fun a => rfl, powers_of_surjective l ?_ ?_⟩
  · intro b
    obtain ⟨a, h⟩ := show b.val ∈ v.range from he.symm ▸ b.property
    exact ⟨a, Subtype.ext h⟩
  · exact fun a h => hk a (congrArg Subtype.val h)

variable {P Q : Type*} [CommGroup P] [CommGroup Q]

/-- Descent for Picard groups modulo a common group of boundary divisors.
It suffices to descend roots in the complete curve Picard groups. -/
lemma torsion_of_boundary (c : L →* P) (r : P →* Q)
    (f : P →* A) (g : Q →* B) (s : A →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : f.ker = c.range) (hk' : g.ker = (r.comp c).range)
    (hr : Function.Injective r) (h : ∀ x, s (f x) = g (r x))
    (roots : ∀ y x, y ^ d = r (c x) → ∃ z, r z = y) :
    Torsion d s := by
  have inj : Function.Injective s := by
    apply (injective_iff_map_eq_one s).mpr
    intro a ha
    obtain ⟨x, rfl⟩ := hf a
    rw [h] at ha
    have hx : r x ∈ g.ker := ha
    rw [hk'] at hx
    obtain ⟨z, hz⟩ := hx
    change x ∈ f.ker
    rw [hk]
    exact ⟨z, hr hz⟩
  intro b hb
  obtain ⟨y, rfl⟩ := hg b
  have hy : y ^ d ∈ g.ker := by
    change g (y ^ d) = 1
    rw [map_pow, hb]
  rw [hk'] at hy
  obtain ⟨x, hx⟩ := hy
  obtain ⟨z, rfl⟩ := roots y x hx.symm
  refine ⟨f z, ⟨inj ?_, h z⟩, fun a ha => inj (ha.2.trans (h z).symm)⟩
  rw [map_pow, h, hb, map_one]

lemma divisible_of_surjective {G : Type*} [Group G] (a : G →* A)
    (ha : Function.Surjective a) (hd : ∀ z : G, ∃ x, x ^ d = z) :
    ∀ y : A, ∃ x, x ^ d = y := by
  intro y
  obtain ⟨z, rfl⟩ := ha y
  obtain ⟨x, rfl⟩ := hd z
  exact ⟨a x, (map_pow a x d).symm⟩

end Algebra

open CategoryTheory.Limits
lemma range_square {A B X Y : Scheme.{u}} {f : A ⟶ B} {g : X ⟶ Y}
    {a : A ⟶ X} {b : B ⟶ Y} (sq : IsPullback a f g b) :
    Set.range f = b ⁻¹' Set.range g := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a x, congrArg (fun t : A ⟶ Y => t x) sq.w⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback sq x y hx
    exact ⟨z, hz⟩

variable {k K : Type u} [Field k] [Field K] {U C : SchemeOverRing k}

lemma changeSquare (j : U ⟶ C) (b : Spec (.of K) ⟶ Spec (.of k)) :
    IsPullback (projection U b) ((baseChange b).map j).left j.left (projection C b) := by
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback C.hom b)
  rw [Over.w, pullback.lift_snd]
  exact IsPullback.of_hasPullback _ _

lemma changePoint (p : Pt C) (b : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ q : Pt ((baseChange b).obj C), q.left ≫ projection C b = b ≫ p.left ∧
      Set.range q.left = projection C b ⁻¹' Set.range p.left := by
  let q : Pt ((baseChange b).obj C) := Over.homMk (Rigid.mark p (Over.mk b))
    (Rigid.mark_proj p (Over.mk b))
  have h : q.left ≫ projection C b = b ≫ p.left := pullback.lift_fst _ _ _
  refine ⟨q, h, range_square (a := b) ?_⟩
  apply IsPullback.of_bot _ h.symm (IsPullback.of_hasPullback C.hom b)
  rw [Over.w p, show q.left ≫ pullback.snd C.hom b = 𝟙 _ from Over.w q]
  exact IsPullback.of_id_snd

lemma changeBoundary [IsAlgClosed k] [Algebra k K] {D : Type u} (j : U ⟶ C)
    (p : D → Pt C) (hu : IsSmoothCurve U.hom) (h : Boundary j p) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := baseChange b
    ∃ q : D → Pt (F.obj C), (∀ i, (q i).left ≫ projection C b = b ≫ (p i).left) ∧
      (∀ i, Set.range (q i).left = projection C b ⁻¹' Set.range (p i).left) ∧ Boundary (F.map j) q := by
  intro b F
  obtain ⟨iu, ic, hc, hj, x, hi, hx, hp⟩ := h
  have := hu.1.1
  have := hu.1.2.1
  have gu := geometricallyIntegralOfAlgClosed U.hom
  obtain ⟨cc, sm, pr, gc⟩ := hc
  have := cc.1
  have := cc.2.1
  have ci := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd C.hom b)
  have ui := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd U.hom b)
  choose q hq hr using fun i => changePoint (p i) b
  refine ⟨q, hq, hr, ui, ci, ⟨?_, inferInstanceAs (Smooth (pullback.snd C.hom b)),
    SchemeFoundations.ProjectiveMorphismCalculus.classicallyProjective_baseChange
      (IsPullback.of_hasPullback C.hom b) pr, inferInstanceAs (GeometricallyIntegral
        (pullback.snd C.hom b))⟩, ?_, ?_⟩
  · apply ((Curves.integralCurve_iff (pullback.snd C.hom b)).mp
      ⟨ci, inferInstance, inferInstance, ?_⟩).2
    exact (SchemeFoundations.FieldExtensionDimension.dimension_base_change k K C.hom).trans
      ((Curves.integralCurve_iff C.hom).mpr ⟨ic, cc⟩).2.2.2
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
      (changeSquare j b) hj
  · let y : D → (F.obj C).left := fun i => (q i).left (IsLocalRing.closedPoint K)
    have hy (i : D) : Set.range (q i).left = {y i} := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact congrArg (q i).left (Subsingleton.elim (α := PrimeSpectrum K) t (IsLocalRing.closedPoint K))
      · rintro rfl
        exact ⟨_, rfl⟩
    have he (i : D) : projection C b ⁻¹' {x i} = {y i} := by
      rw [← (hp i).1, ← hr, hy]
    have hxy (i : D) : projection C b (y i) = x i :=
      show y i ∈ projection C b ⁻¹' {x i} by rw [he]; exact Set.mem_singleton _
    refine ⟨y, fun i l e => hi (by rw [← hxy, ← hxy l, e]), ?_, fun i =>
      ⟨hy i, by rw [← he]; exact (hp i).2.preimage (projection C b).continuous⟩⟩
    rw [range_square (changeSquare j b), ← Set.preimage_compl, ← hx]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hxy i).symm⟩
    · rintro ⟨i, e⟩
      have hz : z ∈ projection C b ⁻¹' {x i} := e.symm
      rw [he] at hz
      exact ⟨i, (Set.mem_singleton_iff.mp hz).symm⟩


/-- Points of a finite fibre over a rational point already descend, even
without an étaleness hypothesis. -/
lemma finite_descent [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (z : Spec (.of k) ⟶ Y) (b : Spec (.of K) ⟶ Spec (.of k))
    (y : Spec (.of K) ⟶ X) (hy : y ≫ f = b ≫ z) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ f = z ∧ b ≫ x = y := by
  let T := pullback f z
  let p : T ⟶ Spec (.of k) := pullback.snd f z
  let a : Spec (.of K) ⟶ T := pullback.lift y b hy
  have ha : a ≫ p = b := pullback.lift_snd _ _ _
  have := IsLocallyArtinian.of_locallyQuasiFinite p
  let t := a (IsLocalRing.closedPoint K)
  have ht : IsClosed ({t} : Set T) := isClosed_singleton
  let s := pointOfClosedPoint p t ht
  have hs : b ≫ s = a := by
    let d := T.descResidueField (Scheme.stalkClosedPointTo a)
    have hd : Spec.map d ≫ T.fromSpecResidueField t = a :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T a
    change b ≫ Spec.map (residueFieldIsoBase p t ht).hom ≫ T.fromSpecResidueField t = _
    rw [← ha, ← hd, Category.assoc, Category.assoc,
      ← SpecMap_residueFieldIsoBase_inv_assoc p t ht, ← Category.assoc (Spec.map (residueFieldIsoBase p t ht).inv),
      ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  refine ⟨s ≫ pullback.fst f z, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      show s ≫ pullback.snd f z = 𝟙 _ from pointOfClosedPoint_comp p t ht, Category.id_comp]
  · rw [← Category.assoc, hs]
    exact pullback.lift_fst _ _ _

lemma finite_lift [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [Surjective f] (z : Spec (.of k) ⟶ Y) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ f = z := by
  let p := pullback.snd f z
  obtain ⟨t, _⟩ := p.surjective (IsLocalRing.closedPoint k)
  have := IsLocallyArtinian.of_locallyQuasiFinite p
  have ht : IsClosed ({t} : Set ↥(pullback f z)) := isClosed_singleton
  refine ⟨pointOfClosedPoint p t ht ≫ pullback.fst f z, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    show pointOfClosedPoint p t ht ≫ pullback.snd f z = 𝟙 _ from
      pointOfClosedPoint_comp p t ht, Category.id_comp]

open SchemeFoundations.LineBundles (pullbackPic pullbackPicClass_comp)

lemma units_comparison {D : Type u} {j : U ⟶ C} {p : D → Pt C} {d : ℕ}
    {c : Divs D →* Pic C.left} {v : Reg U.left →* Divs D}
    (b : Spec (.of K) ⟶ Spec (.of k)) {q : D → Pt ((baseChange b).obj C)}
    {w : Reg ((baseChange b).obj U).left →* Divs D}
    (h : Sequence j p d c v)
    (h' : Sequence ((baseChange b).map j) q d ((pullbackPic (projection C b)).comp c) w)
    (hr : Function.Injective (pullbackPic (projection C b)))
    (hw : w.comp (Units.map (projection U b).appTop.hom.toMonoidHom) = v) :
    ((pullbackPic (projection C b)).comp c).ker = c.ker ∧
    Powers d (Units.map (projection U b).appTop.hom.toMonoidHom) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hv, l, hl, ha⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, m, hm, hb⟩ := h'
  have e : ((pullbackPic (projection C b)).comp c).ker = c.ker := by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact ⟨fun h => hr (h.trans (map_one _).symm), fun h => by rw [h, map_one]⟩
  revert hb hm m
  rw [e]
  intro m hm hb
  refine ⟨rfl, powers_of_same_lattice _ l m ?_ ?_ ha hb⟩
  · apply MonoidHom.ext; intro x; apply Subtype.ext
    exact (hm _).trans ((DFunLike.congr_fun hw x).trans (hl x).symm)
  · intro x
    obtain ⟨a, he⟩ := show x.val ∈ v.range from hv.symm ▸ x.property
    exact ⟨a, Subtype.ext ((hl a).trans he)⟩


open MonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj

lemma jacobian_divisible [IsAlgClosed k] {J : SchemeOverRing k} [GrpObj J]
    {D : Type u} {j : U ⟶ C} {c : Divs D →* Pic C.left} {i : D}
    {a : Pt J →* Pic C.left} (ha : Presentation j c i a) (d : ℕ)
    [IsFinite (intMultiplication J d).left] [Surjective (intMultiplication J d).left] :
    ∀ y : Pic U.left, ∃ x, x ^ d = y := by
  apply divisible_of_surjective _ ha.2.2.1
  intro z
  obtain ⟨x, h⟩ := finite_lift (intMultiplication J d).left z.left
  have hx : x ≫ J.hom = 𝟙 _ := by
    rw [← Over.w (intMultiplication J d), ← Category.assoc, h]
    exact Over.w z
  let t : Pt J := Over.homMk x hx
  refine ⟨t, ?_⟩
  have e : t ≫ intMultiplication J d = z := Over.OverMorphism.ext h
  rw [intMultiplication, comp_zpow, Category.comp_id, zpow_natCast] at e
  exact e

lemma torsion_comparison {D : Type u} {j : U ⟶ C} {p : D → Pt C} {d : ℕ}
    {c : Divs D →* Pic C.left} {v : Reg U.left →* Divs D}
    (b : Spec (.of K) ⟶ Spec (.of k)) {q : D → Pt ((baseChange b).obj C)}
    {w : Reg ((baseChange b).obj U).left →* Divs D}
    (h : Sequence j p d c v)
    (h' : Sequence ((baseChange b).map j) q d ((pullbackPic (projection C b)).comp c) w)
    (hr : Function.Injective (pullbackPic (projection C b)))
    {J : SchemeOverRing k} [GrpObj J] {J' : SchemeOverRing K} [GrpObj J']
    {i : D} {a : Pt J →* Pic C.left} {a' : Pt J' →* Pic ((baseChange b).obj C).left}
    (ha : Presentation j c i a)
    (ha' : Presentation ((baseChange b).map j) ((pullbackPic (projection C b)).comp c) i a')
    (roots : ∀ y : Pt J', ∀ z : Pt J, a' (y ^ d) = pullbackPic (projection C b) (a z) →
        ∃ x : Pt J, a' y = pullbackPic (projection C b) (a x)) :
    Torsion d (pullbackPic (projection U b)) := by
  obtain ⟨_, _, _, _, _, _, hf, hk, _⟩ := h
  obtain ⟨_, _, _, _, _, _, hg, hk', _⟩ := h'
  let f := pullbackPic j.left
  let g := pullbackPic ((baseChange b).map j).left
  let r := pullbackPic (projection C b)
  let s := pullbackPic (projection U b)
  have comm (x : Pic C.left) : s (f x) = g (r x) := by
    exact ((pullbackPicClass_comp _ _ x).symm.trans
      (congrArg (fun u => pullbackPic u x) (changeSquare j b).w)).trans
      (pullbackPicClass_comp _ _ x)
  have inj : Function.Injective s := by
    apply (injective_iff_map_eq_one s).mpr
    intro x hx
    obtain ⟨t, rfl⟩ := hf x
    have ht : r t ∈ g.ker := (comm t).symm.trans hx
    rw [show g.ker = (r.comp c).range from hk'] at ht
    obtain ⟨z, hz⟩ := ht
    change t ∈ f.ker
    rw [show f.ker = c.range from hk]
    exact ⟨z, hr hz⟩
  obtain ⟨_, _, _, l, hl, _⟩ := ha
  obtain ⟨_, _, sur, m, hm, ker⟩ := ha'
  have sub : Subgroup.closure (Set.range m) ≤ (r.comp a).range.comap a' := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨t, rfl⟩
    exact ⟨l t, by rw [MonoidHom.comp_apply, hl, map_div, hm]; rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := sur x
  have hy : y ^ d ∈ (g.comp a').ker := by
    change g.comp a' (y ^ d) = 1
    rw [map_pow]
    exact hx
  rw [show (g.comp a').ker = _ from ker] at hy
  obtain ⟨z, hz⟩ := sub hy
  obtain ⟨t, ht⟩ := roots y z hz.symm
  have e : s (f (a t)) = g (a' y) := (comm _).trans (congrArg g ht.symm)
  refine ⟨f (a t), ⟨inj ?_, e⟩, fun u hu => inj (hu.2.trans e.symm)⟩
  rw [map_pow, e, map_one]
  exact hx


section DivisorMaps
open SchemeFoundations.DivisorSpecs (WeilDiv weilCoefficient principalCartierHom functionFieldPullback)
open SchemeFoundations.CartierWeilComparison (toWeil toWeil_equation toWeil_injective toWeil_surjective)
open SchemeFoundations.CartierAndWeilDivisors (pullbackCartier exists_equation pullbackCartier_equation)
open SchemeFoundations.CartierPicard (toPic toPic_ker toPic_surjective)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open private order_eq_of_flat_preimmersion coheight_eq_of_flat_preimmersion
  genericStalkMap_isIso_of_flat_preimmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open SchemeFoundations.CartierAndWeilDivisors (pullAssociatedHom)
open private pullAssociatedHom_isIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
abbrev CD (X : Scheme.{u}) [IsIntegral X] := Multiplicative (CartierDiv X)
abbrev cl (X : Scheme.{u}) [IsIntegral X] : CD X →* Pic X :=
  (toPic X).toMultiplicativeLeft
abbrev principal (X : Scheme.{u}) [IsIntegral X] : X.functionFieldˣ →* CD X :=
  (principalCartierHom X).toMultiplicativeRight
abbrev res (j : X ⟶ Y) [IsDominant j] : CD Y →* CD X :=
  (pullbackCartier j).toMultiplicative
abbrev ff (j : X ⟶ Y) [IsDominant j] : Y.functionFieldˣ →* X.functionFieldˣ :=
  Units.map (functionFieldPullback j).toMonoidHom

lemma cl_surj (X : Scheme.{u}) [IsIntegral X] : Function.Surjective (cl X) := by
  intro l
  obtain ⟨a, ha⟩ := toPic_surjective X (Additive.ofMul l)
  exact ⟨Multiplicative.ofAdd a, congrArg Additive.toMul ha⟩

lemma cl_eq_one (a : CD X) : cl X a = 1 ↔ ∃ f, principal X f = a := by
  change a.toAdd ∈ (toPic X).ker ↔ _
  rw [toPic_ker]
  exact ⟨fun ⟨f, hf⟩ => ⟨f.toMul, congrArg Multiplicative.ofAdd hf⟩,
    fun ⟨f, hf⟩ => ⟨Additive.ofMul f, congrArg Multiplicative.toAdd hf⟩⟩

lemma cl_res (j : X ⟶ Y) [IsDominant j] (a : CD Y) :
    pullbackPic j (cl Y a) = cl X (res j a) := by
  have := pullAssociatedHom_isIso j a.toAdd
  exact Quotient.sound (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X)
    ⟨asIso (pullAssociatedHom j a.toAdd)⟩

lemma res_principal (j : X ⟶ Y) [IsDominant j] (z : Y.functionFieldˣ) :
    res j (principal Y z) = principal X (ff j z) := rfl

lemma ff_bij (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] :
    Function.Bijective (ff j) := by
  have := genericStalkMap_isIso_of_flat_preimmersion j
  let e := (asIso (genericStalkMap j)).commRingCatIsoToRingEquiv
  exact (Units.mapEquiv e.toMulEquiv).bijective

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

abbrev coeff (a : CD X) (x : X) := weilCoefficient (toWeil X a.toAdd) x

lemma coeff_ext (hw : Function.Injective (toWeil X)) {a b : CD X}
    (h : ∀ x : X, coeff a x = coeff b x) : a = b := by
  apply Multiplicative.toAdd.injective
  apply hw
  apply Subtype.ext
  ext x
  exact h x

lemma coeff_res (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] (a : CD Y) (x : X) :
    coeff (res j a) x = coeff a (j x) := by
  obtain ⟨V, hx, z, hz⟩ := exists_equation a.toAdd (j x)
  exact (toWeil_equation (pullbackCartier_equation j _ _ _ hz) ⟨x, hx⟩).trans
    ((order_eq_of_flat_preimmersion j x z).trans (toWeil_equation hz ⟨j x, hx⟩).symm)

lemma coeff_zero (x : X) : coeff (1 : CD X) x = 0 := by
  change weilCoefficient (toWeil X 0) x = 0
  rw [map_zero]
  rfl

lemma coeff_mul (a b : CD X) (x : X) : coeff (a * b) x = coeff a x + coeff b x := by
  change weilCoefficient (toWeil X (a.toAdd + b.toAdd)) x = _
  rw [map_add]
  rfl

lemma lift_coeff (hw : Function.Surjective (toWeil X)) {D : Type u} (x : D → X)
    (hi : Function.Injective x) (m : D → ℤ) (hf : (Function.support m).Finite)
    (hc : ∀ i, m i ≠ 0 → Order.coheight (x i) = 1) :
    ∃ a : CD X, (∀ i, coeff a (x i) = m i) ∧
      ∀ y, y ∉ Set.range x → coeff a y = 0 := by
  let g := Function.extend x m (fun _ => 0)
  have ho (y : X) (hy : y ∉ Set.range x) : g y = 0 :=
    Function.extend_apply' _ _ _ hy
  have hs : Function.support g ⊆ x '' Function.support m := by
    intro y hy
    by_cases h : y ∈ Set.range x
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, fun e => hy ((hi.extend_apply m _ i).trans e), rfl⟩
    exact (hy (ho y h)).elim
  let w : WeilDiv X := ⟨⟨g, Set.subset_univ _, fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, (hf.image x).subset (fun _ h => hs h.2)⟩⟩, by
      intro y hy
      obtain ⟨i, h, rfl⟩ := hs hy
      exact hc i h⟩
  obtain ⟨a, ha⟩ := hw w
  refine ⟨Multiplicative.ofAdd a, ?_⟩
  change (∀ i, weilCoefficient (toWeil X a) (x i) = _) ∧
    ∀ y, _ → weilCoefficient (toWeil X a) y = 0
  rw [ha]
  exact ⟨hi.extend_apply m (fun _ => 0), ho⟩

lemma res_surj [CompactSpace X] (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hx : Function.Injective (toWeil X)) (hy : Function.Surjective (toWeil Y)) :
    Function.Surjective (res j) := by
  intro a
  obtain ⟨b, hb, _⟩ := lift_coeff hy j j.isOpenEmbedding.injective (coeff a)
    (toWeil X a.toAdd).val.finite_support (fun x h =>
      (coheight_eq_of_flat_preimmersion j x).trans ((toWeil X a.toAdd).property h))
  exact ⟨b, coeff_ext hx fun x => (coeff_res j b x).trans (hb x)⟩


section GlobalUnits
omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
open TopCat.Presheaf TopologicalSpace
open SchemeFoundations.DivisorSpecs (localUnits equationClass)
open private functionFieldPullback_stalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

lemma global_of_regular (a : X.functionField) (h : ∀ x : X,
    ∃ t : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField t = a)
    [Nonempty (⊤ : X.Opens)] : ∃ s : Γ(X, ⊤), X.germToFunctionField ⊤ s = a := by
  have e (x : X) : ∃ (V : X.Opens) (hx : x ∈ V) (s : Γ(X,V)),
      algebraMap (X.presheaf.stalk x) X.functionField
        (X.presheaf.germ V x hx s) = a := by
    obtain ⟨t, ht⟩ := h x
    obtain ⟨V, hx, s, hs⟩ := X.presheaf.exists_germ_eq t
    exact ⟨V, hx, s, by rw [hs, ht]⟩
  choose V hv s hs using e
  have hn (x : X) : Nonempty (V x) := ⟨⟨x, hv x⟩⟩
  have he (x : X) : X.germToFunctionField (V x) (s x) = a := by
    rw [← X.algebraMap_germ_eq_germToFunctionField (hv x)]
    exact hs x
  have comp : IsCompatible X.presheaf V s := by
    intro i j
    have hi := ((genericPoint_spec X).mem_open_set_iff (V i).isOpen).mpr
      (by rw [Set.univ_inter]; exact ⟨_, hv i⟩)
    have hj := ((genericPoint_spec X).mem_open_set_iff (V j).isOpen).mpr
      (by rw [Set.univ_inter]; exact ⟨_, hv j⟩)
    apply germ_injective_of_isIntegral X (U := V i ⊓ V j) (genericPoint X) ⟨hi, hj⟩
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact (he i).trans (he j).symm
  obtain ⟨r, hr, _⟩ := X.sheaf.existsUnique_gluing' V ⊤ (fun i => (V i).leTop)
    (fun x _ => Opens.mem_iSup.mpr ⟨x, hv x⟩) s comp
  let x := genericPoint X
  refine ⟨r, ?_⟩
  rw [← X.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.Opens) from trivial),
    ← X.presheaf.germ_res_apply (V x).leTop x (hv x)]
  have ht : X.presheaf.map (V x).leTop.op r = s x := hr x
  rw [ht]
  exact hs x

abbrev rat (X : Scheme.{u}) [IsIntegral X] [Nonempty (⊤ : X.Opens)] :
    Reg X →* X.functionFieldˣ := Units.map (X.germToFunctionField ⊤).hom.toMonoidHom

lemma rat_inj [Nonempty (⊤ : X.Opens)] : Function.Injective (rat X) :=
  fun _ _ h => Units.ext (X.germToFunctionField_injective ⊤ (congrArg Units.val h))

lemma rat_pull [Nonempty (⊤ : X.Opens)] [Nonempty (⊤ : Y.Opens)]
    (j : X ⟶ Y) [IsDominant j] (z : Reg Y) :
    ff j (rat Y z) = rat X (Units.map j.appTop.hom.toMonoidHom z) := by
  apply Units.ext
  let x := genericPoint X
  change functionFieldPullback j (Y.germToFunctionField ⊤ z.val) =
    X.germToFunctionField ⊤ (j.appTop z.val)
  rw [← Y.algebraMap_germ_eq_germToFunctionField (show j x ∈ (⊤ : Y.Opens) from trivial),
    functionFieldPullback_stalk, j.germ_stalkMap_apply]
  exact X.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.Opens) from trivial) _

lemma principal_rat [Nonempty (⊤ : X.Opens)] (z : Reg X) :
    principal X (rat X z) = 1 := by
  apply Subtype.ext
  funext x
  change equationClass x.val (rat X z) = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.map (X.presheaf.germ ⊤ x.val trivial).hom.toMonoidHom z, Units.ext ?_⟩
  exact X.algebraMap_germ_eq_germToFunctionField (show x.val ∈ (⊤ : X.Opens) from trivial) _

lemma rat_of_principal_one [Nonempty (⊤ : X.Opens)] (f : X.functionFieldˣ)
    (h : principal X f = 1) : ∃ z, rat X z = f := by
  have loc (g : X.functionFieldˣ) (hg : principal X g = 1) :
      ∃ s : Γ(X, ⊤), X.germToFunctionField ⊤ s = g.val := by
    apply global_of_regular
    intro x
    have eq : equationClass x g = 1 := congrArg
      (fun a : CD X => a.toAdd.toMul.val ⟨x, trivial⟩) hg
    obtain ⟨u, hu⟩ := show g ∈ localUnits X x from (QuotientGroup.eq_one_iff _).mp eq
    exact ⟨u.val, congrArg Units.val hu⟩
  obtain ⟨s, hs⟩ := loc f h
  obtain ⟨t, ht⟩ := loc f⁻¹ (by rw [map_inv, h, inv_one])
  have e : s * t = 1 := by
    apply X.germToFunctionField_injective ⊤
    rw [map_mul, hs, ht, map_one]
    exact f.val_inv
  exact ⟨⟨s, t, e, (mul_comm _ _).trans e⟩, Units.ext hs⟩


end GlobalUnits
variable {D : Type u}

lemma boundary_map [Finite D] (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hx : Function.Injective (toWeil X)) (hy : Function.Bijective (toWeil Y))
    (x : D → Y) (hi : Function.Injective x) (he : Set.range x = (Set.range j)ᶜ)
    (hc : ∀ i, Order.coheight (x i) = 1) :
    ∃ t : Divs D →* CD Y, Function.Injective t ∧ t.range = (res j).ker ∧
      (∀ a i, coeff (t a) (x i) = a.toAdd i) ∧
      ∀ a y, y ∉ Set.range x → coeff (t a) y = 0 := by
  choose l hl ho using fun a : Divs D => lift_coeff hy.2 x hi a.toAdd
    (Set.toFinite _) (fun i _ => hc i)
  let t : Divs D →* CD Y := {
    toFun := l
    map_one' := by
      apply coeff_ext hy.1
      intro y
      rw [coeff_zero]
      by_cases h : y ∈ Set.range x
      · obtain ⟨i, rfl⟩ := h
        exact hl 1 i
      exact ho _ _ h
    map_mul' := by
      intro a b
      apply coeff_ext hy.1
      intro y
      rw [coeff_mul]
      by_cases h : y ∈ Set.range x
      · obtain ⟨i, rfl⟩ := h
        rw [hl, hl, hl]
        rfl
      rw [ho _ _ h, ho _ _ h, ho _ _ h, zero_add] }
  refine ⟨t, ?_, ?_, hl, ho⟩
  · intro a b h
    apply Multiplicative.toAdd.injective
    funext i
    exact (hl a i).symm.trans ((congrArg (fun z => coeff z (x i)) h).trans (hl b i))
  · ext a
    constructor
    · rintro ⟨b, rfl⟩
      change res j (l b) = 1
      apply coeff_ext hx
      intro z
      rw [coeff_res, coeff_zero]
      exact ho _ _ (by rw [he]; exact fun h => h ⟨z, rfl⟩)
    · intro ha
      change res j a = 1 at ha
      let b := Multiplicative.ofAdd (fun i => coeff a (x i))
      refine ⟨b, coeff_ext hy.1 ?_⟩
      intro y
      by_cases h : y ∈ Set.range x
      · obtain ⟨i, rfl⟩ := h
        exact hl b i
      change coeff (l b) y = _
      rw [ho b y h]
      rw [he, Set.mem_compl_iff, not_not] at h
      obtain ⟨z, rfl⟩ := h
      rw [← coeff_res j, ha, coeff_zero]

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
lemma pic_restriction (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (hs : Function.Surjective (res j)) (t : Divs D →* CD Y)
    (ht : t.range = (res j).ker) :
    Function.Surjective (pullbackPic j) ∧ (pullbackPic j).ker = ((cl Y).comp t).range := by
  constructor
  · intro l
    obtain ⟨a, rfl⟩ := cl_surj X l
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨cl Y b, cl_res j b⟩
  · ext l
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := cl_surj Y l
      change pullbackPic j (cl Y a) = 1 at h
      rw [cl_res, cl_eq_one] at h
      obtain ⟨z, hz⟩ := h
      obtain ⟨w, rfl⟩ := (ff_bij j).2 z
      have ha : a / principal Y w ∈ t.range := by
        rw [ht, MonoidHom.mem_ker, map_div, res_principal, hz, div_self']
      obtain ⟨b, hb⟩ := ha
      refine ⟨b, ?_⟩
      rw [MonoidHom.comp_apply, hb, map_div, (cl_eq_one _).mpr ⟨w, rfl⟩, div_one]
    · rintro ⟨b, rfl⟩
      have h : res j (t b) = 1 := show t b ∈ (res j).ker from ht ▸
        (show t b ∈ t.range from ⟨b, rfl⟩)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, cl_res, h, map_one]

variable [Nonempty (⊤ : X.Opens)] [Nonempty (⊤ : Y.Opens)]
lemma unit_divisors (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j]
    (t : Divs D →* CD Y) (hi : Function.Injective t) (ht : t.range = (res j).ker) :
    ∃ v : Reg X →* Divs D,
      (∀ z, ∃ f, ff j f = rat X z ∧ t (v z) = principal Y f) ∧
      v.ker = (Units.map j.appTop.hom.toMonoidHom).range ∧
      v.range = ((cl Y).comp t).ker := by
  let e := MulEquiv.ofBijective (ff j) (ff_bij j)
  let g : Reg X →* Y.functionFieldˣ := e.symm.toMonoidHom.comp (rat X)
  have hg (z) : ff j (g z) = rat X z := e.apply_symm_apply _
  have he (z) : principal Y (g z) ∈ t.range := by
    rw [ht, MonoidHom.mem_ker, res_principal, hg, principal_rat]
  choose l hl using fun z => (MonoidHom.mem_range.mp (he z))
  let v : Reg X →* Divs D := {
    toFun := l
    map_one' := hi (by rw [hl, map_one, map_one, map_one])
    map_mul' := fun a b => hi (by rw [hl, map_mul, map_mul, map_mul, hl, hl]) }
  have hv (z) : t (v z) = principal Y (g z) := hl z
  refine ⟨v, fun z => ⟨g z, hg z, hv z⟩, ?_, ?_⟩
  · ext z
    rw [MonoidHom.mem_ker, ← hi.eq_iff, hv, map_one]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := rat_of_principal_one _ h
      exact ⟨w, rat_inj (by rw [← rat_pull, hw, hg])⟩
    · rintro ⟨w, rfl⟩
      have h : g (Units.map j.appTop.hom.toMonoidHom w) = rat Y w :=
        (ff_bij j).1 (by rw [hg, rat_pull])
      rw [h, principal_rat]
  · ext a
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, cl_eq_one]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, (hv z).symm⟩
    · rintro ⟨f, hf⟩
      have h : principal X (ff j f) = 1 := by
        rw [← res_principal, hf]
        exact show t a ∈ (res j).ker from ht ▸ (show t a ∈ t.range from ⟨a, rfl⟩)
      obtain ⟨z, hz⟩ := rat_of_principal_one _ h
      have heq : g z = f := (ff_bij j).1 ((hg z).trans hz)
      exact ⟨z, hi (by rw [hv, heq, hf])⟩

end DivisorMaps

open SchemeFoundations.CartierWeilComparison (toWeil toWeil_equation toWeil_injective toWeil_surjective)
open SchemeFoundations.ProjectiveMorphismCalculus (isProper_of_classicallyProjective)
open private regularStalks_of_smooth from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

lemma smooth_weil {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) [Smooth f] : Function.Bijective (toWeil X) := by
  have fac : SchemeFoundations.CartierWeilSpecs.LocallyFactorial X := by
    intro x
    have := regularStalks_of_smooth f x
    exact (SmoothFactorial.factorial _).2
  have hn : X.IsNormal := by
    intro x
    have := fac x
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨toWeil_injective hn, toWeil_surjective hn fac⟩

lemma constant_range (j : U ⟶ C) [IsProper C.hom] [GeometricallyIntegral C.hom] :
    (Units.map j.left.appTop.hom.toMonoidHom).range =
    (Units.map U.hom.appTop.hom.toMonoidHom).range := by
  have := ProperConstants.constants C.hom
  have eq (z : Reg (Spec (.of k))) :
      Units.map U.hom.appTop.hom.toMonoidHom z =
        Units.map j.left.appTop.hom.toMonoidHom
          (Units.map C.hom.appTop.hom.toMonoidHom z) := by
    apply Units.ext
    change U.hom.appTop z.val = j.left.appTop (C.hom.appTop z.val)
    rw [← Over.w j, Scheme.Hom.comp_appTop]
    rfl
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := (Units.mapEquiv (asIso C.hom.appTop).commRingCatIsoToRingEquiv.toMulEquiv).surjective z
    refine ⟨w, ?_⟩
    rw [eq, show Units.map C.hom.appTop.hom.toMonoidHom w = z from hw]
  · rintro ⟨z, rfl⟩
    exact ⟨_, (eq z).symm⟩

lemma constant_roots [IsAlgClosed k] (d : ℕ) (hd : 1 ≤ d) (U : SchemeOverRing k)
    (a : Reg U.left) (ha : a ∈ (Units.map U.hom.appTop.hom.toMonoidHom).range) :
    ∃ z, z ^ d = a := by
  obtain ⟨x, rfl⟩ := ha
  let e := Units.mapEquiv (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  obtain ⟨y, hy⟩ := units_roots (k := k) hd (e x)
  refine ⟨Units.map U.hom.appTop.hom.toMonoidHom (e.symm y), ?_⟩
  rw [← map_pow, ← map_pow, show y ^ d = e x from hy, e.symm_apply_apply]

lemma divisor_sequence [IsAlgClosed k] [Smooth U.hom] [CompactSpace U.left]
    {D : Type u} [Finite D] (j : U ⟶ C) (p : D → Pt C) (h : Boundary j p)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ c v, Sequence j p d c v := by
  obtain ⟨iu, ic, ⟨hc, sc, pc, gc⟩, hj, x, hi, he, hp⟩ := h
  have pr := isProper_of_classicallyProjective C.hom pc
  have := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have dom : IsDominant j.left :=
    ⟨j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have nu : Nonempty (⊤ : U.left.Opens) := ⟨⟨genericPoint U.left, trivial⟩⟩
  have nc : Nonempty (⊤ : C.left.Opens) := ⟨⟨genericPoint C.left, trivial⟩⟩
  have hu := smooth_weil U.hom
  have hw := smooth_weil C.hom
  have hcurve := (Curves.integralCurve_iff _).mpr (And.intro ic hc)
  have hn := (CurveModel.smoothIntegral C.hom hcurve.2.2.2).2
  have height (i : D) : Order.coheight (x i) = 1 :=
    (CurveModel.closedDVR C.hom hcurve hn _ (hp i).2).1
  obtain ⟨t, ti, tr, ht, ho⟩ := boundary_map j.left hu.1 hw x hi he height
  obtain ⟨hs, hk⟩ := pic_restriction j.left (res_surj j.left hu.1 hw.2) t tr
  obtain ⟨v, hv, hker, hr⟩ := unit_divisors j.left t ti tr
  rw [constant_range j] at hker
  refine ⟨(cl C.left).comp t, v, iu, ic, dom, inferInstance, nu,
    ⟨toWeil _, hw, fun _ _ _ h => toWeil_equation h, t, ?_, ?_, ?_, ?_⟩,
    hs, hk, hker, hr, lattice_quotient _ _ hr ?_⟩
  · intro a y h
    apply ho
    rintro ⟨i, rfl⟩
    exact h i (by rw [(hp i).1]; exact Set.mem_singleton _)
  · intro a i y h
    rw [(hp i).1, Set.mem_singleton_iff] at h
    subst y
    exact ht a i
  · exact fun a => ⟨Divisors.associatedLine _ _, rfl⟩
  · intro z
    obtain ⟨f, e, l⟩ := hv z
    exact ⟨f, congrArg Units.val e, congrArg Multiplicative.toAdd l⟩
  · intro a ha
    apply constant_roots d hd U
    rw [← hker]
    exact ha


open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open private residueDegree_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open SchemeFoundations.LineBundles (tensorLineBundle pullbackLineBundle)
open SchemeFoundations.LineBundleSpecs (lineBundleIso)
open SchemeFoundations.DivisorSpecs (weilCoefficient)
open Specs.GeoVolumeTwo.PicOpen (Hyp)

def degree (C : SchemeOverRing k) : Pic C.left → ℤ :=
  Quotient.lift (s := lineBundleIso _) (lineBundleDegree C.hom) (by
    rintro M N ⟨i⟩
    exact congrArg (fun z : ℤ => z - _) (euler_congr C.hom i))

lemma degree_mul (h : Hyp C) (a b : Pic C.left) :
    degree C (a * b) = degree C a + degree C b := by
  have := isProper_of_classicallyProjective C.hom h.2.2.1
  have := h.2.2.2
  have hi := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  refine Quotient.inductionOn₂ (s₁ := lineBundleIso _) (s₂ := lineBundleIso _) a b fun M N => ?_
  exact CurveDegree.additive C.hom ((Curves.integralCurve_iff _).mpr ⟨hi, h.1⟩)
    M N (tensorLineBundle M N).property

def degreeHom (h : Hyp C) : Pic C.left →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (degree C x)
  map_one' := by
    have e := degree_mul h 1 1
    rw [_root_.one_mul] at e
    change Multiplicative.ofAdd (degree C 1) = Multiplicative.ofAdd 0
    congr 1
    omega
  map_mul' x y := congrArg Multiplicative.ofAdd (degree_mul h x y)

lemma degree_change [Algebra k K] (h : Hyp C) (a : Pic C.left) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    degree ((baseChange b).obj C) (pullbackPic (projection C b) a) = degree C a := by
  intro b
  have := isProper_of_classicallyProjective C.hom h.2.2.1
  refine Quotient.inductionOn (s := lineBundleIso _) a fun M => ?_
  exact CurveDegree.fieldExtension (K := K) C.hom M
    (pullbackLineBundle (projection C b) M).property

lemma degree_at [IsAlgClosed k] [IsIntegral C.left] [IsLocallyNoetherian C.left]
    (h : Hyp C) (a : CD C.left) (x : C.left) (hx : IsClosed ({x} : Set C.left))
    (hs : ∀ y, y ≠ x → coeff a y = 0) :
    degree C (cl C.left a) = coeff a x := by
  have := isProper_of_classicallyProjective C.hom h.2.2.1
  have hr : C.hom.residueDegree x = 1 := by
    have H := congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) =>
      g.residueDegree (IsLocalRing.closedPoint k)) (pointOfClosedPoint_comp C.hom x hx)
    rw [residueDegree_comp, pointOfClosedPoint_apply, Scheme.Hom.residueDegree_id] at H
    exact Nat.eq_one_of_dvd_one ⟨_, H.symm⟩
  have e : degree C (cl C.left a) = cartierDegree C.hom a.toAdd :=
    CurveDegree.comparison C.hom ((Curves.integralCurve_iff _).mpr ⟨inferInstance, h.1⟩)
      a.toAdd ⟨_, Divisors.associatedLine _ a.toAdd⟩ ⟨Iso.refl _⟩
  rw [e, CurveDegree.weightedDegree, finsum_eq_single _ x
    (fun y hy => mul_eq_zero_of_right _ (hs y hy)), hr, Nat.cast_one, _root_.one_mul]

variable {D : Type u}

lemma divs_generated [Finite D] (S : Subgroup (Divs D))
    (hs : ∀ i, delta i ∈ S) (a : Divs D) : a ∈ S := by
  classical
  let := Fintype.ofFinite D
  have eq : a = ∏ i : D, (delta i) ^ (a.toAdd i) := by
    apply Multiplicative.toAdd.injective
    funext i
    let ev : Divs D →* Multiplicative ℤ := (Pi.evalAddMonoidHom (fun _ : D => ℤ) i).toMultiplicative
    apply Multiplicative.ofAdd.injective
    change ev a = ev (∏ j : D, delta j ^ (a.toAdd j))
    rw [map_prod, Finset.prod_eq_single i]
    · rw [map_zpow]
      change Multiplicative.ofAdd (a.toAdd i) =
        Multiplicative.ofAdd ((delta i).toAdd i) ^ _
      simp [delta, ← ofAdd_zsmul]
    · intro j _ h
      rw [map_zpow]
      have e : ev (delta j) = 1 := by
        change Multiplicative.ofAdd ((delta j).toAdd i) = 1
        simp [delta, Ne.symm h]
      rw [e, one_zpow]
    · simp
  rw [eq]
  exact S.prod_mem fun i _ => S.zpow_mem (hs i) _

lemma divs_ext [Finite D] {G : Type*} [Group G] {a b : Divs D →* G}
    (h : ∀ i, a (delta i) = b (delta i)) : a = b :=
  MonoidHom.ext fun x => divs_generated (a.eqLocus b) h x

open SchemeFoundations.CartierAndWeilDivisors (exists_equation)
open private equationClass_one_of_ord_zero fiberOrder from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private pullbackFiber from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

def AtPoint {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (a : CD X) (x : X) : Prop :=
  coeff a x = 1 ∧ ∀ y, y ≠ x → coeff a y = 0

lemma away_pull {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (j : X ⟶ Y) [IsDominant j]
    (hn : Y.IsNormal) {a : CD Y} {y : Y} (hy : IsClosed ({y} : Set Y))
    (ha : AtPoint a y) (x : X) (hx : j x ≠ y) :
    coeff (res j a) x = 0 := by
  obtain ⟨V, hv, f, hf⟩ := exists_equation a.toAdd (j x)
  let W : Y.Opens := ⟨_, hy.isOpen_compl⟩
  have e : a.toAdd.toMul.val ⟨j x, trivial⟩ = 1 := by
    rw [hf ⟨j x, hv⟩]
    apply equationClass_one_of_ord_zero hn (U := V ⊓ W) (x := j x) ⟨hv, hx⟩
    intro z
    exact (toWeil_equation hf ⟨z.val, z.property.1⟩).symm.trans
      (ha.2 z.val z.property.2)
  change (fiberOrder x (pullbackFiber j x (a.toAdd.toMul.val ⟨j x, trivial⟩))).toAdd = 0
  rw [e, map_one, map_one]
  rfl

lemma sequence_data [IsIntegral C.left] [IsLocallyNoetherian C.left]
    [IsIntegral U.left] {j : U ⟶ C} [IsDominant j.left] [Nonempty (⊤ : U.left.Opens)]
    {p : D → Pt C} {d : ℕ} {c : Divs D →* Pic C.left} {v : Reg U.left →* Divs D}
    (s : Sequence j p d c v) (h : Boundary j p) :
    ∃ (t : Divs D →* CD C.left) (x : D → C.left),
      (∀ i, Set.range (p i).left = {x i} ∧ IsClosed ({x i} : Set C.left)) ∧
      (∀ i, AtPoint (t (delta i)) (x i)) ∧
      Function.Injective t ∧ (∀ a, cl C.left (t a) = c a) ∧
      ∀ z, ∃ f, ff j.left f = rat U.left z ∧ t (v z) = principal C.left f := by
  obtain ⟨_, _, _, _, x, hi, _, hp⟩ := h
  obtain ⟨_, _, _, _, _, ⟨w, _, hw, t, ho, ht, hc, hv⟩, _⟩ := s
  have eq : w = toWeil C.left := by
    apply AddMonoidHom.ext
    intro a
    apply Subtype.ext
    ext y
    obtain ⟨V, hy, f, hf⟩ := exists_equation a y
    exact (hw _ _ _ hf ⟨y, hy⟩).trans (toWeil_equation hf ⟨y, hy⟩).symm
  subst w
  have he (a) (i) : coeff (t a) (x i) = a.toAdd i :=
    ht a i _ (by rw [(hp i).1]; exact Set.mem_singleton _)
  refine ⟨t, x, hp, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · rw [he]
      simp [delta]
    · intro y hy
      by_cases e : y ∈ Set.range x
      · obtain ⟨l, rfl⟩ := e
        rw [he]
        simp [delta, show l ≠ i from fun h => hy (congrArg x h)]
      exact ho _ _ fun l hl => e ⟨l, (Set.mem_singleton_iff.mp ((hp l).1 ▸ hl : y ∈ ({x l} : Set C.left))).symm⟩
  · intro a b hab
    apply Multiplicative.toAdd.injective
    funext i
    rw [← he a i, ← he b i, hab]
  · intro a
    obtain ⟨_, e⟩ := hc a
    exact e.symm
  · intro z
    obtain ⟨f, hf, ht⟩ := hv z
    exact ⟨f, Units.ext hf, Multiplicative.toAdd.injective ht⟩

lemma degree_delta [IsAlgClosed k] {j : U ⟶ C}
    {p : D → Pt C} {d : ℕ} {c : Divs D →* Pic C.left} {v : Reg U.left →* Divs D}
    (s : Sequence j p d c v) (h : Boundary j p) (i : D) : degree C (c (delta i)) = 1 := by
  have := h.1
  have := h.2.1
  have hj := h.2.2.2.1
  have := h.2.2.1.1.1
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : Nonempty (⊤ : U.left.Opens) := ⟨⟨genericPoint U.left, trivial⟩⟩
  obtain ⟨t, x, hp, ht, _, hc, _⟩ := sequence_data s h
  rw [← hc, degree_at h.2.2.1 _ _ (hp i).2 (ht i).2, (ht i).1]


lemma ff_square {A B X Y : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    [IsIntegral X] [IsIntegral Y] (a : A ⟶ X) (b : B ⟶ Y) (f : A ⟶ B) (g : X ⟶ Y)
    [IsDominant a] [IsDominant b] [IsDominant f] [IsDominant g]
    (h : a ≫ g = f ≫ b) (z : Y.functionFieldˣ) :
    ff f (ff b z) = ff a (ff g z) := by
  apply Units.ext
  have eq : SchemeFoundations.IntegralCurves.genericStalkMap (f ≫ b) =
      SchemeFoundations.IntegralCurves.genericStalkMap (a ≫ g) := by congr 1; exact h.symm
  rw [SchemeFoundations.IntegralCurves.genericStalkMap_comp,
    SchemeFoundations.IntegralCurves.genericStalkMap_comp] at eq
  exact ConcreteCategory.congr_hom eq z.val

lemma point_change [IsAlgClosed k] [IsAlgClosed K] [Algebra k K]
    [IsIntegral C.left] [IsLocallyNoetherian C.left] (h : Hyp C)
    (a : CD C.left) (x : C.left) (hx : IsClosed ({x} : Set C.left)) (ha : AtPoint a x) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (baseChange b).obj C
    ∀ [IsIntegral Y.left] [IsLocallyNoetherian Y.left], Hyp Y →
      ∀ y : Y.left, IsClosed ({y} : Set Y.left) →
      projection C b ⁻¹' {x} = {y} → AtPoint (res (projection C b) a) y := by
  intro b Y _ _ hy y hcy he
  have := h.2.1
  have hn := (CurveModel.smoothIntegral C.hom
    ((Curves.integralCurve_iff C.hom).mpr ⟨inferInstance, h.1⟩).2.2.2).2
  have hs (z : Y.left) (hz : z ≠ y) : coeff (res (projection C b) a) z = 0 := by
    apply away_pull _ hn hx ha
    intro eq
    have hz' : z ∈ projection C b ⁻¹' {x} := eq
    rw [he] at hz'
    exact hz hz'
  refine ⟨?_, hs⟩
  rw [← degree_at hy _ _ hcy hs, ← cl_res]
  exact (degree_change (K := K) h _).trans ((degree_at h a x hx ha.2).trans ha.1)

lemma sequence_change [IsAlgClosed k] [IsAlgClosed K] [Algebra k K] [Finite D]
    {j : U ⟶ C} {p : D → Pt C} {d : ℕ} {c : Divs D →* Pic C.left}
    {v : Reg U.left →* Divs D} (s : Sequence j p d c v) (h : Boundary j p) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := baseChange b
    ∀ {q : D → Pt (F.obj C)} {c' : Divs D →* Pic (F.obj C).left}
      {w : Reg (F.obj U).left →* Divs D},
      Sequence (F.map j) q d c' w → Boundary (F.map j) q →
      (∀ i, Set.range (q i).left = projection C b ⁻¹' Set.range (p i).left) →
      (pullbackPic (projection C b)).comp c = c' ∧
        w.comp (Units.map (projection U b).appTop.hom.toMonoidHom) = v := by
  intro b F q c' w s' h' hr
  have := h.1
  have := h.2.1
  have := h'.1
  have := h'.2.1
  have := h.2.2.1.1.1
  have := h'.2.2.1.1.1
  have := h'.2.2.1.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (F.obj C).hom
  have := h.2.2.2.1
  have := h'.2.2.2.1
  have : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (F.map j).left :=
    ⟨(F.map j).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : Nonempty (⊤ : U.left.Opens) := ⟨⟨genericPoint U.left, trivial⟩⟩
  have : Nonempty (⊤ : (F.obj U).left.Opens) := ⟨⟨genericPoint (F.obj U).left, trivial⟩⟩
  obtain ⟨t, x, hp, ht, _, hc, hv⟩ := sequence_data s h
  obtain ⟨u, y, hq, hu, ui, hc', hw⟩ := sequence_data s' h'
  have eq : (res (projection C b)).comp t = u := by
    apply divs_ext
    intro i
    have he := hr i
    rw [(hp i).1, (hq i).1] at he
    have ha := point_change (K := K) h.2.2.1 _ _ (hp i).2 (ht i)
      h'.2.2.1 (y i) (hq i).2 he.symm
    apply coeff_ext (smooth_weil (F.obj C).hom).1
    intro z
    by_cases hz : z = y i
    · subst z
      exact ha.1.trans (hu i).1.symm
    exact (ha.2 z hz).trans ((hu i).2 z hz).symm
  constructor
  · apply MonoidHom.ext
    intro a
    rw [MonoidHom.comp_apply, ← hc, cl_res, show res (projection C b) (t a) = u a from DFunLike.congr_fun eq a, hc']
  · apply MonoidHom.ext
    intro z
    obtain ⟨f, hf, hm⟩ := hv z
    obtain ⟨g, hg, hn⟩ := hw (Units.map (projection U b).appTop.hom.toMonoidHom z)
    have fg : ff (projection C b) f = g := by
      apply (ff_bij (F.map j).left).1
      rw [ff_square (projection U b) (projection C b) (F.map j).left j.left
        (changeSquare j b).w, hf, rat_pull, hg]
    apply ui
    rw [MonoidHom.comp_apply, hn, ← fg, ← res_principal, ← hm]
    exact DFunLike.congr_fun eq _


lemma presentation [IsAlgClosed k] [Finite D] {j : U ⟶ C}
    {p : D → Pt C} {d : ℕ} {c : Divs D →* Pic C.left} {v : Reg U.left →* Divs D}
    (s : Sequence j p d c v) (h : Boundary j p) (i : D)
    {J : SchemeOverRing k} [GrpObj J] (a : Pt J →* Pic C.left)
    (hi : Function.Injective a) (ha : ∀ y, y ∈ a.range ↔ degree C y = 0) :
    Presentation j c i a := by
  have hd := degree_delta s h
  obtain ⟨_, _, _, _, _, _, sur, ker, _⟩ := s
  let r := pullbackPic j.left
  let m := degreeHom h.2.2.1
  let u := c (delta i)
  let b : Pic C.left →* Pic C.left := {
    toFun := fun y => y / u ^ degree C y
    map_one' := by
      have h0 : degree C 1 = 0 := congrArg Multiplicative.toAdd (map_one m)
      rw [h0, zpow_zero, div_one]
    map_mul' := by
      intro x y
      rw [degree_mul h.2.2.1, zpow_add, div_mul_div_comm] }
  have hb (y) : b y ∈ a.range := by
    rw [ha]
    change (m (y / u ^ degree C y)).toAdd = 0
    rw [map_div, map_zpow, toAdd_div, toAdd_zpow, show (m u).toAdd = 1 from hd i,
      smul_eq_mul, _root_.mul_one]
    exact sub_self _
  have hu (x) : r (c x) = 1 := by
    change c x ∈ (pullbackPic j.left).ker
    rw [ker]
    exact ⟨x, rfl⟩
  have hr (y) : r (b y) = r y := by
    change r (y / c (delta i) ^ degree C y) = _
    rw [map_div, map_zpow, hu, one_zpow, div_one]
  choose l hl using fun z => MonoidHom.mem_range.mp (hb (c (delta z)))
  refine ⟨hi, fun M => ha _, ?_, l, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := sur y
    obtain ⟨x, hx⟩ := hb z
    exact ⟨x, (congrArg r hx).trans ((hr z).trans hz)⟩
  · intro z
    rw [hl]
    change c (delta z) / u ^ degree C (c (delta z)) = _
    rw [hd, zpow_one]
  · apply le_antisymm
    · intro y hy
      have e : a y ∈ (pullbackPic j.left).ker := hy
      rw [ker] at e
      obtain ⟨w, hw⟩ := e
      let H := Subgroup.closure (Set.range l)
      have hx : b (c w) ∈ H.map a :=
        divs_generated ((H.map a).comap (b.comp c))
          (fun z => ⟨l z, Subgroup.subset_closure ⟨z, rfl⟩, hl z⟩) w
      have h0 := (ha (a y)).mp ⟨y, rfl⟩
      change c w / u ^ degree C (c w) ∈ H.map a at hx
      rw [hw, h0, zpow_zero, div_one] at hx
      exact (Subgroup.mem_map_iff_mem hi).mp hx
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨z, rfl⟩
      change r (a (l z)) = 1
      rw [hl, hr, hu]


section Jacobian
open Rigid
open PicFunctor (forgetFrame forget_injective forget_product forget_pull)
open Specs.GeoVolumeTwo.PicCurve (OfDegree)
open Specs.GeoVolumeTwo.PicJac (Stratum)
open SchemeFoundations.LineBundles (pullbackPicClass pullbackPicClass_id)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {P J : SchemeOverRing k} {e : Pt C}
    {R : Representation e P} {m : J ⟶ P}

lemma forgetPoint (b : Spec (.of K) ⟶ Spec (.of k))
    (L : LineBundle (space C (Over.mk b))) :
    forgetFrame (lineClass e (Over.mk b) L) = picClass L := by
  rw [PicFunctor.forget_lineClass, RigidPic.field_pic (K := K)
    (pullbackPicClass (mark e (Over.mk b)) _), inv_one]
  exact (congrArg (picClass L * ·) (map_one (pullbackPic (proj C (Over.mk b))))).trans
    (_root_.mul_one _)

lemma degree_point [IsAlgClosed k] [IsAlgClosed K] (h : Hyp C)
    (b : Spec (.of K) ⟶ Spec (.of k)) (a : PicRigid e (Over.mk b)) :
    OfDegree a 0 ↔ degree ((baseChange b).obj C) (forgetFrame a) = 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  letI : Algebra k K := φ.hom.toAlgebra
  let T : SchemeOverRing k := Over.mk (Spec.map φ)
  let A : Pair e T := Quotient.out (s := relation e T) a
  have ea : classOfPair A = a := Quotient.out_eq (s := relation e T) _
  have el : lineClass e T A.line = a := by
    apply forget_injective
    exact (forgetPoint (Spec.map φ) A.line).trans (congrArg forgetFrame ea)
  obtain ⟨L, hL⟩ := PicCurve.fieldTwist h e K A.line
  have := isProper_of_classicallyProjective C.hom h.2.2.1
  have ho := PicCurve.translated_degree RigidPic.field_pic CurveDegree.additive
    CurveDegree.fieldExtension PicOpen.locus h
    (fun E _ _ _ => PicJac.integralCurve (K := E) h) _ L hL
  change OfDegree (lineClass e T A.line) _ at ho
  rw [el] at ho
  have test (z : ℤ) (hz : OfDegree a z) :
      degree ((baseChange (Spec.map φ)).obj C) (forgetFrame a) = z := by
    have he := hz K (𝟙 T) A (ea.trans (PicFunctor.functorial (𝟙 T) (𝟙 T) a).1.symm)
    rw [← ea]
    exact he
  exact ⟨test 0, fun hz => (show genus C.hom - lineBundleDegree C.hom L = 0 from
    (test _ ho).symm.trans hz) ▸ ho⟩

variable [GrpObj J] [GrpObj P]

def classifyJ (R : Representation e P) (m : J ⟶ P) [IsMonHom m]
    (hm : ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g))
    (T : SchemeOverRing k) : (T ⟶ J) →* Pic (space C T) :=
  let F (x : T ⟶ J) := forgetFrame (R.classify T (x ≫ m))
  have mul (x y) : F (x * y) = F x * F y := by
    unfold F
    rw [MonObj.mul_comp, hm, forget_product]
  { toFun := F
    map_mul' := mul
    map_one' := by
      apply mul_left_cancel (a := F 1)
      rw [← mul, _root_.one_mul, _root_.mul_one] }

lemma classify_image [IsAlgClosed k] [IsAlgClosed K] (h : Hyp C) [IsMonHom m]
    (hm : ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g))
    (hs : Stratum R 0 m) (b : Spec (.of K) ⟶ Spec (.of k)) :
    let a := classifyJ R m hm (Over.mk b)
    Function.Injective a ∧ ∀ y, y ∈ a.range ↔ degree ((baseChange b).obj C) y = 0 := by
  intro a
  have := PicJac.stratumMono hs
  refine ⟨fun x y he => (cancel_mono m).mp ((R.classify _).injective
    (forget_injective he)), ?_⟩
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    exact (degree_point h b _).mp ((hs.2.2.2.2 _ _).mpr ⟨x, rfl⟩)
  · refine Quotient.inductionOn (s := lineBundleIso _) y fun L hy => ?_
    let u := lineClass e (Over.mk b) L
    let f := (R.classify _).symm u
    have hf : forgetFrame (R.classify _ f) = picClass L :=
      (congrArg forgetFrame ((R.classify _).apply_symm_apply u)).trans (forgetPoint b L)
    obtain ⟨x, hx⟩ := (hs.2.2.2.2 _ f).mp ((degree_point h b _).mpr
      (by rw [hf]; exact hy))
    exact ⟨x, (congrArg (fun z => forgetFrame (R.classify _ z)) hx).trans hf⟩


def basePoints (J : SchemeOverRing k) [GrpObj J] (b : Spec (.of K) ⟶ Spec (.of k)) :
    letI := changeGroup J b
    Pt ((baseChange b).obj J) ≃* (Over.mk b ⟶ J) := by
  let A := Over.mapPullbackAdj b
  let T : SchemeOverRing K := Over.mk (𝟙 _)
  let i : (Over.map b).obj T ≅ Over.mk b :=
    Over.isoMk (Iso.refl _) (by simp [T])
  letI := changeGroup J b
  let E : (Over.mk b ⟶ J) ≃ Pt ((baseChange b).obj J) :=
    { toFun := fun x => A.homEquiv T J (i.hom ≫ x)
      invFun := fun y => i.inv ≫ (A.homEquiv T J).symm y
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine MulEquiv.symm { toEquiv := E, map_mul' := ?_ }
  intro x y
  change A.homEquiv T J (i.hom ≫ (x * y)) = A.homEquiv T J (i.hom ≫ x) *
    A.homEquiv T J (i.hom ≫ y)
  rw [MonObj.comp_mul, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  rfl

lemma basePoints_left (b : Spec (.of K) ⟶ Spec (.of k)) (y : Pt ((baseChange b).obj J)) :
    (basePoints J b y).left = y.left ≫ projection J b := by
  change 𝟙 _ ≫ y.left ≫ (𝟙 _ ≫ projection J b) = _
  simp

def specPoint (b : Spec (.of K) ⟶ Spec (.of k)) :
    Over.mk b ⟶ Over.mk (𝟙 _) := Over.homMk b (Category.comp_id _)

omit [GrpObj J] in
lemma point_inj [IsAlgClosed k] [LocallyOfFiniteType J.hom]
    (b : Spec (.of K) ⟶ Spec (.of k)) :
    Function.Injective (fun x : Pt J => specPoint b ≫ x) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply ext_of_apply_closedPoint_eq J.hom (Over.w x) (Over.w y)
  have e : b ≫ x.left = b ≫ y.left := congrArg Over.Hom.left h
  have he := congrArg (fun f : Spec (.of K) ⟶ J.left => f (IsLocalRing.closedPoint K)) e
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Subsingleton.elim (α := PrimeSpectrum k) (b _) (IsLocalRing.closedPoint k)] at he
  exact he

lemma roots_descend [IsAlgClosed k] (b : Spec (.of K) ⟶ Spec (.of k)) (d : ℕ)
    [IsFinite (intMultiplication J d).left] (y : Over.mk b ⟶ J) (z : Pt J)
    (hy : y ^ d = specPoint b ≫ z) : ∃ x : Pt J, y = specPoint b ≫ x := by
  let f := intMultiplication J d
  have e : y ≫ f = specPoint b ≫ z := by
    rw [show f = (𝟙 J) ^ (d : ℤ) from rfl, comp_zpow, Category.comp_id, zpow_natCast, hy]
  obtain ⟨x,hx,he⟩ := finite_descent f.left z.left b y.left (congrArg Over.Hom.left e)
  have h : x ≫ J.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hx]
    exact Over.w z
  exact ⟨Over.homMk x h, Over.OverMorphism.ext he.symm⟩

lemma degree_id (h : Hyp C) (x : Pic C.left) :
    degree ((baseChange (𝟙 _)).obj C) (pullbackPic (projection C (𝟙 _)) x) = degree C x := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) :=
    Spec.map_id _
  rw [← e]
  exact degree_change (K := k) h x

def picId (C : SchemeOverRing k) :
    Pic C.left ≃* Pic ((baseChange (𝟙 _)).obj C).left :=
  let f := projection C (𝟙 _)
  letI : IsIso f := (IsPullback.of_hasPullback C.hom (𝟙 _)).isIso_fst_of_isIso
  { toFun := pullbackPic f
    invFun := pullbackPic (inv f)
    map_mul' := map_mul _
    left_inv := fun x => (pullbackPicClass_comp (inv f) f x).symm.trans
      (by rw [IsIso.inv_hom_id, pullbackPicClass_id])
    right_inv := fun x => (pullbackPicClass_comp f (inv f) x).symm.trans
      (by rw [IsIso.hom_inv_id, pullbackPicClass_id]) }

lemma pic_inj [IsAlgClosed k] [Algebra k K] [LocallyOfFiniteType J.hom]
    (h : Hyp C) (a : Pt J →* Pic C.left)
    (ha : ∀ y, y ∈ a.range ↔ degree C y = 0) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let r := pullbackPic (projection C b)
    ∀ (a' : (Over.mk b ⟶ J) →* Pic ((baseChange b).obj C).left), Function.Injective a' →
    (∀ x, a' (specPoint b ≫ x) = r (a x)) → Function.Injective r := by
  intro b r a' hi he
  apply (injective_iff_map_eq_one r).mpr
  intro y hy
  have hd := degree_change (K := K) h y
  change degree ((baseChange b).obj C) (r y) = degree C y at hd
  have e : degree C y = 0 := hd.symm.trans (by
    rw [hy]
    have hh := degree_change (K := K) h 1
    change degree ((baseChange b).obj C) (r 1) = _ at hh
    rw [map_one] at hh
    exact hh.trans (congrArg Multiplicative.toAdd (map_one (degreeHom h))))
  obtain ⟨x, rfl⟩ := (ha y).mpr e
  have hx : specPoint b ≫ x = specPoint b ≫ (1 : Pt J) :=
    hi (by rw [he, hy, he, map_one, map_one])
  rw [point_inj b hx, map_one]

lemma extended_sequence [IsAlgClosed k] [IsAlgClosed K] [Algebra k K]
    {U : SchemeOverRing k} {D : Type u} [Finite D]
    {j : U ⟶ C} {p : D → Pt C} {d : ℕ} {c : Divs D →* Pic C.left}
    {v : Reg U.left →* Divs D} (hu : IsSmoothCurve U.hom)
    (h : Boundary j p) (hd : 1 ≤ d) (s : Sequence j p d c v) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := baseChange b
    ∃ (q : D → Pt (F.obj C)) (w : Reg (F.obj U).left →* Divs D),
      (∀ t, (q t).left ≫ projection C b = b ≫ (p t).left) ∧
      Boundary (F.map j) q ∧ Sequence (F.map j) q d ((pullbackPic (projection C b)).comp c) w ∧
      w.comp (Units.map (projection U b).appTop.hom.toMonoidHom) = v := by
  intro b F
  obtain ⟨q,hq,hr,h'⟩ := changeBoundary (K := K) j p hu h
  have := hu.1.2.1
  have : SmoothOfRelativeDimension 1 U.hom := hu.2
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  have : Smooth (F.obj U).hom := inferInstanceAs (Smooth (pullback.snd U.hom b))
  have : CompactSpace (F.obj U).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd U.hom b)
  obtain ⟨c',w,s'⟩ := divisor_sequence (F.map j) q h' d hd
  obtain ⟨eq,hw⟩ := sequence_change (K := K) s h s' h' hr
  exact ⟨q, w, hq, h', eq.symm ▸ s', hw⟩

lemma classify_natural [IsMonHom m]
    (hm : ∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g))
    (b : Spec (.of K) ⟶ Spec (.of k)) (x : Pt J) (l : Pic C.left)
    (he : classifyJ R m hm (Over.mk (𝟙 _)) x = picId C l) :
    classifyJ R m hm (Over.mk b) (specPoint b ≫ x) = pullbackPic (projection C b) l := by
  change forgetFrame (R.classify _ ((specPoint b ≫ x) ≫ m)) = _
  change forgetFrame (R.classify _ (x ≫ m)) = pullbackPicClass (projection C (𝟙 _)) l at he
  rw [Category.assoc, R.natural, forget_pull, he, ← pullbackPicClass_comp]
  have eq : testMap C (specPoint b) ≫ projection C (𝟙 _) = projection C b :=
    pullback.lift_fst _ _ _
  rw [eq]
  rfl

end Jacobian

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem comparison : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u} := by
  intro k _ _ U _ _ hu C j D _ p h i d hd _
  have : SmoothOfRelativeDimension 1 U.hom := hu.2
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  obtain ⟨c,v,s⟩ := divisor_sequence j p h d hd
  have hc := h.2.2.1
  obtain ⟨P,gp,R,hm,_,_,J,gj,m,mon,hs,_,_,av,sm,_,_,_,hext⟩ :=
    PicJac.jacobian hc (p i)
  obtain ⟨⟨fin,_⟩,sur,_,_⟩ := MOD03.multiplication J av (genus C.hom)
    hs.2.2.2.1 d hd
  let a₀ := classifyJ R m hm (Over.mk (𝟙 _))
  let a : Pt J →* Pic C.left := (picId C).symm.toMonoidHom.comp a₀
  have eq (x : Pt J) : a₀ x = picId C (a x) := ((picId C).apply_symm_apply _).symm
  obtain ⟨inj,im⟩ := classify_image hc hm hs (𝟙 _)
  have ai : Function.Injective a := (picId C).symm.injective.comp inj
  have ar (y : Pic C.left) : y ∈ a.range ↔ degree C y = 0 := by
    have e : y ∈ a.range ↔ picId C y ∈ a₀.range := by
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x,eq x⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,(picId C).injective ((eq x).symm.trans hx)⟩
    exact e.trans ((im _).trans (iff_of_eq (congrArg (· = 0) (degree_id hc y))))
  have pres := presentation s h i a ai ar
  refine ⟨c,v,s,jacobian_divisible pres d,P,J,gp,gj,R,m,a,hm,mon,av,hs,pres,?_,?_⟩
  · intro x L hx
    apply PicFunctor.forget_injective
    rw [forgetPoint]
    exact (eq x).trans (congrArg (picId C) hx)
  intro K _ _ _ b F r u
  let := changeGroup J b
  let aK := classifyJ R m hm (Over.mk b)
  let E := basePoints J b
  let a' : Pt (F.obj J) →* Pic (F.obj C).left := aK.comp E.toMonoidHom
  have nat (x : Pt J) : aK (specPoint b ≫ x) = r (a x) :=
    classify_natural hm b x (a x) (eq x)
  obtain ⟨injK,imK⟩ := classify_image hc hm hs b
  have ir : Function.Injective r := pic_inj (K := K) hc a ar aK injK nat
  obtain ⟨q,w,hq,h',s',hw⟩ := extended_sequence (K := K) hu h hd s
  have ai' : Function.Injective a' := injK.comp E.injective
  have ar' (y : Pic (F.obj C).left) : y ∈ a'.range ↔ degree (F.obj C) y = 0 := by
    refine Iff.trans ?_ (imK y)
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨E x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨E.symm x,congrArg aK (E.apply_symm_apply x)⟩
  have pres' := presentation s' h' i a' ai' ar'
  have roots (y : Pt (F.obj J)) (z : Pt J) (hy : a' (y ^ d) = r (a z)) :
      ∃ x : Pt J, a' y = r (a x) := by
    have ey : E y ^ d = specPoint b ≫ z := by
      rw [← map_pow]
      exact injK (hy.trans (nat z).symm)
    obtain ⟨x,hx⟩ := roots_descend b d (E y) z ey
    exact ⟨x,(congrArg aK hx).trans (nat x)⟩
  obtain ⟨ker,pow⟩ := units_comparison b s s' ir hw
  refine ⟨hext K,ir,torsion_comparison b s s' ir pres pres' roots,pow,q,w,a',hq,h',s',
    ker,hw,pres',?_,roots⟩
  intro x L hx
  apply PicFunctor.forget_injective
  rw [forgetPoint]
  refine Eq.trans ?_ hx
  change PicFunctor.forgetFrame (R.classify _ (_ ≫ m)) =
    PicFunctor.forgetFrame (R.classify _ (E x ≫ m))
  congr 3

end GeoVolumeTwo.EtaAffineBoundary
