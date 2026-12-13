import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGm
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
@[reducible] def Gm : Specs.GeoVolumeTwo.EtaGm.GmType.{u} := @GeoVolumeTwo.Etale.Gm.{u}
@[reducible] def mu : Specs.GeoVolumeTwo.EtaGm.muType.{u} := @GeoVolumeTwo.Etale.mu.{u}
@[reducible] def tate : Specs.GeoVolumeTwo.EtaGm.tateType.{u} := @GeoVolumeTwo.Etale.tate.{u}
@[reducible] def tateModule : Specs.GeoVolumeTwo.EtaGm.tateModuleType.{u} := @GeoVolumeTwo.Etale.tateModule.{u}
@[reducible] def rootsPull : Specs.GeoVolumeTwo.EtaGm.rootsPullType.{u} := @GeoVolumeTwo.Etale.rootsPull.{u}
open Polynomial
section Algebra
variable (R : Type u) [CommRing R] (n : ℕ)
abbrev poly : R[X] := X ^ n - 1
abbrev A := AdjoinRoot (poly R n)
abbrev t := AdjoinRoot.root (poly R n)
abbrev B := Localization.Away (t R n)
abbrev b := algebraMap (A R n) (B R n) (t R n)

lemma tn : t R n ^ n = 1 := by
  simpa [poly, t, sub_eq_zero] using AdjoinRoot.eval₂_root (poly R n)

lemma bunit : IsUnit (b R n) := IsLocalization.Away.algebraMap_isUnit ..

lemma universal {S : Type u} [CommRing S] (i : R →+* S) (x : Sˣ) (hx : x ^ n = 1) :
    ∃! j : B R n →+* S, j.comp (algebraMap R _) = i ∧ j (b R n) = x.val := by
  have h : (poly R n).eval₂ i x.val = 0 := by
    simp [poly, ← Units.val_pow_eq_pow_val, hx]
  let k := AdjoinRoot.lift i x.val h
  have hk : k (t R n) = x.val := AdjoinRoot.lift_root h
  have hu : IsUnit (k (t R n)) := hk.symm ▸ x.isUnit
  let j : B R n →+* S := IsLocalization.Away.lift (t R n) hu
  have hj (a : A R n) : j (algebraMap _ _ a) = k a :=
    IsLocalization.Away.lift_eq _ _ _
  have hi : j.comp (algebraMap R _) = i := by
    ext a
    change j (algebraMap (A R n) _ (AdjoinRoot.of (poly R n) a)) = _
    rw [hj]
    exact AdjoinRoot.lift_of h
  have he : j (b R n) = x.val := (hj _).trans hk
  refine ⟨j, ⟨hi, he⟩, fun l hl => ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (t R n))
  exact AdjoinRoot.ringHom_ext (hl.1.trans hi.symm) (hl.2.trans he.symm)

def pair (hn : 0 < n) (hu : IsUnit (n : R)) : StandardEtalePair R where
  f := poly R n
  monic_f := by simpa using monic_X_pow_sub_C (1 : R) hn.ne'
  g := X
  cond := by
    refine ⟨C (↑hu.unit⁻¹ : R) * X, 0, n, ?_⟩
    rw [poly, derivative_sub, derivative_one, sub_zero, derivative_X_pow, mul_zero, add_zero]
    have h : (n : R[X]) * C (↑hu.unit⁻¹ : R) = 1 := by
      rw [← map_natCast C, ← map_mul, show (n : R) * ↑hu.unit⁻¹ = 1 from hu.unit.mul_inv, map_one]
    calc
      _ = ((n : R[X]) * C (↑hu.unit⁻¹ : R)) * X ^ (n - 1 + 1) := by rw [pow_succ, map_natCast]; ring
      _ = _ := by rw [h, one_mul, Nat.sub_add_cancel hn]

lemma et (hn : 0 < n) (hu : IsUnit (n : R)) : Algebra.Etale R (B R n) :=
  Algebra.Etale.of_equiv (pair R n hn hu).equivAwayAdjoinRoot

lemma fin (hn : 0 < n) : Module.Finite R (B R n) := by
  have hm : (poly R n).Monic := by simpa [poly] using monic_X_pow_sub_C (1 : R) hn.ne'
  have : Module.Finite R (A R n) := hm.finite_adjoinRoot
  have h : IsUnit (t R n) := isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') (by rw [tn]; exact isUnit_one)
  let e : A R n ≃ₐ[A R n] B R n := IsLocalization.atUnits _ (Submonoid.powers (t R n))
    (by rintro _ ⟨m, rfl⟩; exact h.pow m)
  exact Module.Finite.of_surjective (e.restrictScalars R).toLinearMap e.surjective
end Algebra

variable {T Y Z : Scheme.{u}} {R : Type u} [CommRing R]
def coord (g : T ⟶ Spec (.of R)) : R →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom

lemma coord_inj : Function.Injective (@coord T R _) := by
  intro f g h
  apply ext_to_Spec
  exact CommRingCat.hom_ext h

def realize (i : R →+* Γ(T, ⊤)) : T ⟶ Spec (.of R) :=
  (ΓSpec.adjunction.homEquiv T (op (.of R))) (CommRingCat.ofHom i).op

@[simp] lemma coord_realize (i : R →+* Γ(T, ⊤)) : coord (realize i) = i := by
  unfold coord realize
  rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  rfl

lemma coord_map {S : Type u} [CommRing S] (g : T ⟶ Spec (.of S)) (i : R →+* S) :
    coord (g ≫ Spec.map (CommRingCat.ofHom i)) = (coord g).comp i := by
  unfold coord
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

def root (R : Type u) [CommRing R] (n : ℕ) : Roots n (Spec (.of (B R n))) :=
  Additive.ofMul ⟨Units.map (Scheme.ΓSpecIso (.of (B R n))).inv.hom.toMonoidHom (bunit R n).unit,
    by
      rw [mem_rootsOfUnity, ← map_pow]
      have h : (bunit R n).unit ^ n = 1 := by
        apply Units.ext
        change b R n ^ n = 1
        rw [b, ← map_pow, tn, map_one]
      rw [h, map_one]⟩

abbrev proj (R : Type u) [CommRing R] (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (B R n)))

lemma classify (g : T ⟶ Spec (.of R)) (n : ℕ) (x : Roots n T) :
    ∃! h : T ⟶ Spec (.of (B R n)), h ≫ proj R n = g ∧ resRoot n h (root R n) = x := by
  obtain ⟨j, ⟨hj, he⟩, uniq⟩ := universal R n (coord g) x.toMul.val
    ((mem_rootsOfUnity _ _).mp x.toMul.property)
  refine ⟨realize j, ⟨coord_inj ?_, ?_⟩, ?_⟩
  · rw [proj, coord_map, coord_realize, hj]
  · apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change coord (realize j) (b R n) = x.toMul.val.val
    rw [coord_realize, he]
  · rintro h ⟨hg, hx⟩
    apply coord_inj
    rw [coord_realize]
    apply uniq
    constructor
    · rw [← coord_map, hg]
    · exact congrArg (fun z : Roots n T => z.toMul.val.val) hx

theorem represented : Specs.GeoVolumeTwo.EtaGm.represented.{u} := by
  intro Y n hn hu
  let R := Γ(Y, ⊤)
  let g := realize (RingHom.id R)
  have he : Etale (proj R n) :=
    HasRingHomProperty.Spec_iff (P := @Etale) |>.mpr (RingHom.etale_algebraMap.mpr (et R n hn hu))
  have hf : IsFinite (proj R n) :=
    (IsFinite.SpecMap_iff _) |>.mpr (RingHom.finite_algebraMap.mpr (fin R n hn))
  refine ⟨MorphismProperty.Over.mk ⊤ (pullback.snd (proj R n) g) (by infer_instance),
    (show IsFinite (pullback.snd (proj R n) g) by infer_instance),
    resRoot n (pullback.fst (proj R n) g) (root R n), ?_⟩
  intro T k x
  obtain ⟨l, ⟨hl, hx⟩, uniq⟩ := classify (k ≫ g) n x
  refine ⟨pullback.lift l k hl, ⟨pullback.lift_snd .., ?_⟩, ?_⟩
  · erw [← resRoot_comp, pullback.lift_fst, hx]
  · rintro h ⟨hk, hr⟩
    change h ≫ pullback.snd (proj R n) g = k at hk
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply uniq
      exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hk],
        (resRoot_comp ..).trans hr⟩
    · rw [pullback.lift_snd, hk]

abbrev ZZ := ULift.{u} ℤ

lemma uniqueBase (f g : T ⟶ Spec (.of ZZ)) : f = g := by
  apply coord_inj
  ext ⟨x⟩
  exact DFunLike.congr_fun (RingHom.ext_int
    ((coord f).comp ULift.ringEquiv.symm.toRingHom)
    ((coord g).comp ULift.ringEquiv.symm.toRingHom)) x

def absolute (n : ℕ) : yoneda.obj (Spec (.of (B ZZ.{u} n))) ≅
    rootsBig n ⋙ forget AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun U => Equiv.toIso <| Equiv.ofBijective
    (fun h : U.unop ⟶ Spec (.of (B ZZ n)) => resRoot n h (root ZZ n))
    (by
      let g : U.unop ⟶ Spec (.of ZZ) :=
        realize ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
      constructor
      · intro h k e
        apply (classify g n (resRoot n k (root ZZ n))).unique
        · exact ⟨uniqueBase .., e⟩
        · exact ⟨uniqueBase .., rfl⟩
      · intro x
        obtain ⟨l, hl, _⟩ := classify g n x
        exact ⟨l, hl.2⟩)) (by
          intro U V f
          apply ConcreteCategory.hom_ext
          intro h
          exact resRoot_comp n f.unop h _)

theorem descent : Specs.GeoVolumeTwo.EtaGm.descent.{u} := by
  intro Y n
  have h : Presheaf.IsSheaf Scheme.etaleTopology (rootsBig.{u} n) := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [← Presheaf.isSheaf_of_iso_iff (absolute n), isSheaf_iff_isSheaf_of_type]
    have : Scheme.etaleTopology.Subcanonical :=
      .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have : (Scheme.Etale.forget Y).IsContinuous Y.smallEtaleTopology (Scheme.etaleTopology.over Y) := by
    have : RepresentablyFlat (Scheme.Etale.forget Y) := flat_of_preservesFiniteLimits _
    have : (Scheme.Etale.forget Y).LocallyCoverDense (Scheme.etaleTopology.over Y) :=
      Scheme.locallyCoverDense_of_le Y (P := @Etale.{u}) (Q := @Etale.{u}) le_rfl
    apply Functor.isContinuous_iff_coverPreserving.mpr
    exact Functor.coverPreserving_restrictedTopology (Scheme.Etale.forget Y) (Scheme.etaleTopology.over Y)
  exact (Scheme.Etale.forget Y).op_comp_isSheaf_of_isSheaf Y.smallEtaleTopology (Scheme.etaleTopology.over Y) _ <|
    (Over.forget Y).op_comp_isSheaf_of_isSheaf (Scheme.etaleTopology.over Y) Scheme.etaleTopology _ h

section Extension
variable {X : Scheme.{u}} {n : ℕ} {U : Y.Etale} {r : Roots n U.left}
def Represents (U : Y.Etale) (r : Roots n U.left) : Prop :=
  ∀ (T : Scheme.{u}) (g : T ⟶ Y) (x : Roots n T),
    ∃! h : T ⟶ U.left, h ≫ U.hom = g ∧ resRoot n h r = x

variable (H : Represents U r) (f : X ⟶ Y)
    {c : continuousChange.{u}} {d : rootsDescent.{u}} {F : AbSheaf X}
    (η : rootsSheaf d Y n ⟶ (direct AddCommGrpCat c f).obj F)

include H in
lemma classifyChange (V : X.Etale) (x : Roots n V.left) :
    ∃! l : V ⟶ (change f).obj U, resRoot n l.left
      (resRoot n (pullback.fst U.hom f) r) = x := by
  obtain ⟨h, ⟨hh, hx⟩, uniq⟩ := H V.left (V.hom ≫ f) x
  refine ⟨MorphismProperty.Over.homMk (pullback.lift h V.hom hh) (pullback.lift_snd ..), ?_, ?_⟩
  · refine (resRoot_comp n (pullback.lift h V.hom hh) (pullback.fst U.hom f) r).symm.trans ?_
    rw [pullback.lift_fst]; exact hx
  · intro l hl
    have w : l.left ≫ pullback.snd U.hom f = V.hom := MorphismProperty.Over.w l
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · refine Eq.trans (uniq (l.left ≫ pullback.fst U.hom f) ⟨?_, (resRoot_comp ..).trans hl⟩)
        (pullback.lift_fst ..).symm
      rw [Category.assoc, pullback.condition, ← Category.assoc, w]
    · exact w.trans (pullback.lift_snd ..).symm

def extendVal (H : Represents U r) (V : X.Etale) (x : Roots n V.left) :
    F.obj.obj (op V) :=
  F.obj.map (classifyChange H f V x).choose.op (η.hom.app (op U) r)

include H
lemma extendAlong {V : X.Etale} {W : Y.Etale} (l : V ⟶ (change f).obj W)
    (x : Roots n W.left) :
    extendVal f η H V (resRoot n (l.left ≫ pullback.fst W.hom f) x) =
      F.obj.map l.op (η.hom.app (op W) x) := by
  obtain ⟨h, ⟨hh, hx⟩, _⟩ := H W.left W.hom x
  let k : W ⟶ U := MorphismProperty.Over.homMk h hh
  have nat : F.obj.map ((change f).map k).op (η.hom.app (op U) r) =
      η.hom.app (op W) x := by
    subst x
    exact (ConcreteCategory.congr_hom (η.hom.naturality k.op) r).symm
  let z := resRoot n (l.left ≫ pullback.fst W.hom f) x
  have e : l ≫ (change f).map k = (classifyChange H f V z).choose := by
    apply (classifyChange H f V z).unique _ (classifyChange H f V z).choose_spec.1
    change resRoot n (l.left ≫ ((change f).map k).left)
      (resRoot n (pullback.fst U.hom f) r) = z
    refine (resRoot_comp ..).symm.trans ?_
    have eq : ((change f).map k).left ≫ pullback.fst U.hom f = pullback.fst W.hom f ≫ h := by
      simp [change, k]
    erw [Category.assoc, eq, ← Category.assoc]
    exact (resRoot_comp ..).trans (congrArg (resRoot n _) hx)
  unfold extendVal
  change F.obj.map (classifyChange H f V z).choose.op _ = _
  rw [← e, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, nat]

lemma extendNatural {V W : X.Etale} (l : V ⟶ W) (x : Roots n W.left) :
    extendVal f η H V (resRoot n l.left x) = F.obj.map l.op (extendVal f η H W x) := by
  let k := (classifyChange H f W x).choose
  have e : l ≫ k = (classifyChange H f V (resRoot n l.left x)).choose := by
    apply (classifyChange H f V (resRoot n l.left x)).unique _
      (classifyChange H f V _).choose_spec.1
    exact (resRoot_comp n l.left k.left _).trans
      (congrArg (resRoot n l.left) (classifyChange H f W x).choose_spec.1)
  unfold extendVal
  erw [← e, op_comp, F.obj.map_comp]
  rfl

lemma both (V : X.Etale) (x y : Roots n V.left) :
    ∃ (W : Y.Etale) (l : V ⟶ (change f).obj W) (a b : Roots n W.left),
      resRoot n (l.left ≫ pullback.fst W.hom f) a = x ∧
      resRoot n (l.left ≫ pullback.fst W.hom f) b = y := by
  obtain ⟨i, ⟨hi, hx⟩, _⟩ := H V.left (V.hom ≫ f) x
  obtain ⟨j, ⟨hj, hy⟩, _⟩ := H V.left (V.hom ≫ f) y
  have : Etale U.hom := U.prop
  let W : Y.Etale := MorphismProperty.Over.mk ⊤
    (pullback.fst U.hom U.hom ≫ U.hom) (by infer_instance)
  let k : V.left ⟶ W.left := pullback.lift i j (hi.trans hj.symm)
  have hk : k ≫ W.hom = V.hom ≫ f := (pullback.lift_fst_assoc ..).trans hi
  let l : V ⟶ (change f).obj W :=
    MorphismProperty.Over.homMk (pullback.lift k V.hom hk) (pullback.lift_snd ..)
  have e : l.left ≫ pullback.fst W.hom f = k := pullback.lift_fst ..
  refine ⟨W, l, resRoot n (pullback.fst U.hom U.hom) r,
    resRoot n (pullback.snd U.hom U.hom) r, ?_, ?_⟩
  · erw [e, ← resRoot_comp, show k ≫ pullback.fst U.hom U.hom = i from pullback.lift_fst ..]
    exact hx
  · erw [e, ← resRoot_comp, show k ≫ pullback.snd U.hom U.hom = j from pullback.lift_snd ..]
    exact hy

lemma extendAdd (V : X.Etale) (x y : Roots n V.left) :
    extendVal f η H V (x + y) = extendVal f η H V x + extendVal f η H V y := by
  obtain ⟨W, l, a, b, rfl, rfl⟩ := both H f V x y
  erw [← map_add, extendAlong H f η l (a + b), extendAlong H f η l a, extendAlong H f η l b]
  exact map_add ((η.hom.app (op W)) ≫ F.obj.map l.op).hom a b

def descend (H : Represents U r) : rootsSheaf d X n ⟶ F where
  hom := {
    app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (extendVal f η H V.unop)
      (extendAdd H f η V.unop))
    naturality := by
      intro V W l
      apply ConcreteCategory.hom_ext
      intro x
      exact extendNatural H f η l.unop x }

lemma descend_spec : rootsDirect d c f n ≫ (direct AddCommGrpCat c f).map (descend f η H) = η := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro x
  have h := extendAlong H f η (𝟙 ((change f).obj W.unop)) x
  have e : (𝟙 ((change f).obj W.unop) : _ ⟶ _).left ≫ pullback.fst W.unop.hom f =
      pullback.fst W.unop.hom f := Category.id_comp _
  erw [e, op_id, F.obj.map_id] at h
  exact h

lemma uniqueDescend (g : rootsSheaf d X n ⟶ F)
    (e : rootsDirect d c f n ≫ (direct AddCommGrpCat c f).map g = η) :
    g = descend f η H := by
  subst η
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  let l := (classifyChange H f V.unop x).choose
  let z := resRoot n (pullback.fst U.hom f) r
  have h : (rootsSheaf d X n).obj.map l.op z = x :=
    (classifyChange H f V.unop x).choose_spec.1
  exact (congrArg (g.hom.app V) h.symm).trans
    (ConcreteCategory.congr_hom (g.hom.naturality l.op) z)

lemma pullBijective (a : Adjoints AddCommGrpCat.{u} c) (F : AbSheaf X) :
    Function.Bijective (fun g : rootsSheaf d X n ⟶ F =>
      Etale.rootsPull d (c := c) a f n ≫ g) := by
  have eq (g : rootsSheaf d X n ⟶ F) :
      (a f).homEquiv _ _ (Etale.rootsPull d (c := c) a f n ≫ g) =
        rootsDirect d c f n ≫ (direct AddCommGrpCat c f).map g := by
    rw [Adjunction.homEquiv_naturality_right, Etale.rootsPull, Equiv.apply_symm_apply]
  constructor
  · intro g k h
    have he := (eq g).symm.trans ((congrArg ((a f).homEquiv _ _) h).trans (eq k))
    exact (uniqueDescend H f _ g he).trans (uniqueDescend H f _ k rfl).symm
  · intro g
    refine ⟨descend f ((a f).homEquiv _ _ g) H, ((a f).homEquiv _ _).injective ?_⟩
    exact (eq _).trans (descend_spec H f _)

end Extension

theorem pullIso : Specs.GeoVolumeTwo.EtaGm.pullIso.{u} := by
  intro d c a X Y f n hn hu
  obtain ⟨U, _, r, H⟩ := represented Y n hn hu
  let p := Etale.rootsPull d (c := c) a f n
  have bij (F : AbSheaf X) : Function.Bijective (fun g : rootsSheaf d X n ⟶ F => p ≫ g) :=
    pullBijective (U := U) (r := r) H f a F
  obtain ⟨q, hq⟩ := (bij _).surjective (𝟙 _)
  change p ≫ q = 𝟙 _ at hq
  refine ⟨q, hq, (bij _).injective ?_⟩
  change p ≫ q ≫ p = p ≫ 𝟙 _
  rw [← Category.assoc, hq, Category.id_comp, Category.comp_id]

/-- Forgetting the vacuous zeroth-power equation identifies sections of Gm with units. -/
def unitsEquiv (T : Scheme.{u}) : Roots 0 T ≃+ Additive (Γ(T, ⊤)ˣ) where
  toFun x := Additive.ofMul x.toMul.val
  invFun y := Additive.ofMul ⟨y.toMul, (mem_rootsOfUnity _ _).mpr (pow_zero _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma unitsEquiv_natural (f : T ⟶ Y) (x : Roots 0 Y) :
    unitsEquiv T (resRoot 0 f x) =
      (Units.map f.appTop.hom.toMonoidHom).toAdditive (unitsEquiv Y x) := rfl

end GeoVolumeTwo.EtaGm
