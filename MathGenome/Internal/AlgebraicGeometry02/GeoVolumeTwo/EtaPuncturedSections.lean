import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteFrameDualPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension
import Mathlib.RingTheory.PowerSeries.Ideal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPuncturedSections
import Mathlib.Algebra.Polynomial.Div
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory AdvCommAlg
open Scheme.Modules
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPuncturedSections

theorem polynomialFormula : Specs.GeoVolumeTwo.EtaPuncturedSections.polynomialFormula.{u} := by
  intro D _ n
  constructor
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨PowerSeries.trunc (n+1) f, ?_⟩
    change Ideal.Quotient.mk (ideal D n) (↑(PowerSeries.trunc (n+1) f) : PowerSeries D) = _
    rw [Ideal.Quotient.eq, ideal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro k hk
    simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hk]
  · ext f
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (ideal D n) (↑f : PowerSeries D) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ideal, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_coe]

/-- Identify the ambient ring at order n+1 by polynomial truncation. -/
def polynomialEquiv (D : Type u) [CommRing D] (n : ℕ) :
    (Polynomial D ⧸ Ideal.span {(Polynomial.X : Polynomial D) ^ (n+1)}) ≃+* thickRing D n :=
  (Ideal.quotEquivOfEq (polynomialFormula D n).2.symm).trans
    (RingHom.quotientKerEquivOfSurjective (polynomialFormula D n).1)

theorem levelFactor (D : Type u) [CommRing D] [IsLocalRing D] (i j : ℕ) (h : i ≤ j) :
    ∃ f : (level D i).toScheme ⟶ (level D j).toScheme,
      f ≫ inclusion D j = inclusion D i := by
  have hle : ideal D j ≤ ideal D i :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.succ_le_succ h))
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hle))
  have he : g ≫ quotientSpec D j = quotientSpec D i := by
    unfold g quotientSpec
    rw [← Spec.map_comp]
    rfl
  have hl : level D i ≤ g ⁻¹ᵁ level D j := by
    unfold level
    rw [← Scheme.Hom.comp_preimage, he]
  refine ⟨g.resLE _ _ hl, ?_⟩
  apply (cancel_mono (tube D).ι).mp
  unfold level at hl
  unfold inclusion level
  rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
    ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, he]

section
open PrimeSpectrum
variable {R : Type u} [CommRing R]
private abbrev Sec (W : TopologicalSpace.Opens (PrimeSpectrum R)) := (structureSheafInType R R).obj.obj (.op W)

private def res {U V : TopologicalSpace.Opens (PrimeSpectrum R)} (h : V ≤ U) :
    Sec U →+* Sec V :=
  ((structurePresheafInCommRingCat R).map (homOfLE h).op).hom

private lemma cross {U : TopologicalSpace.Opens (PrimeSpectrum R)} {a b : R}
    (ha : IsLeftRegular a) (hu : basicOpen a ≤ U) (hv : basicOpen b ≤ U)
    (s : Sec U) {m n : ℕ} {x y : R}
    (hx : res hu s * algebraMap R _ a ^ m = algebraMap R _ x)
    (hy : res hv s * algebraMap R _ b ^ n = algebraMap R _ y) :
    ∃ k : ℕ, b ^ k * (b ^ n * x) = b ^ k * (a ^ m * y) := by
  have h₁ : basicOpen (a*b) ≤ basicOpen a := by rw [basicOpen_mul]; exact inf_le_left
  have h₂ : basicOpen (a*b) ≤ basicOpen b := by rw [basicOpen_mul]; exact inf_le_right
  have e₁ := congrArg (res h₁) hx
  have e₂ := congrArg (res h₂) hy
  simp only [map_mul, map_pow] at e₁ e₂
  let φ := algebraMap R (Sec (basicOpen (a*b)))
  change res (h₁.trans hu) s * φ a ^ m = φ x at e₁
  change res (h₁.trans hu) s * φ b ^ n = φ y at e₂
  have e : φ (b ^ n * x) = φ (a ^ m * y) := by
    rw [map_mul, map_pow, map_mul, map_pow, ← e₁, ← e₂]
    ac_rfl
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (a*b) e
  rw [mul_pow, mul_assoc, mul_assoc] at hk
  exact ⟨k, ha.pow k hk⟩

private lemma cancelPowers {a b : R} (ha : IsLeftRegular a)
    (hb : ∀ x, a ∣ b*x → a ∣ x) (m n : ℕ) (x : R) :
    a^m ∣ b^n*x → a^m ∣ x := by
  have h : ∀ z, a ∣ b^n*z → a ∣ z := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      exact ih _ (hb _ hz)
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    intro hx
    obtain ⟨z,rfl⟩ := h x (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) hx)
    obtain ⟨y,hy⟩ := hx
    rw [pow_succ', mul_left_comm, mul_assoc] at hy
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih z ⟨y,ha hy⟩)

/-- Clear denominators first on D(a) and D(b). Comparison on D(ac)
then determines the restriction on every basic open D(c) inside U. -/
theorem fullSections_of_pair {U : TopologicalSpace.Opens (PrimeSpectrum R)} {a b : R}
    (ha : IsLeftRegular a) (hb : ∀ x, a ∣ b*x → a ∣ x)
    (hu : basicOpen a ≤ U) (hv : basicOpen b ≤ U) : fullSections R U := by
  change Function.Bijective (algebraMap R (Sec U))
  constructor
  · intro x y h
    have e : algebraMap R (Sec (basicOpen a)) x = algebraMap R _ y := congrArg (res hu) h
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq a e
    exact ha.pow n hn
  intro s
  obtain ⟨m,x,hx⟩ := IsLocalization.Away.surj a (res hu s)
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj b (res hv s)
  obtain ⟨k,hk⟩ := cross ha hu hv s hx hy
  have hd : a^m ∣ b^(k+n)*x := by
    rw [pow_add, mul_assoc, hk, mul_left_comm]
    exact dvd_mul_right _ _
  obtain ⟨z,rfl⟩ := cancelPowers ha hb m (k+n) x hd
  refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
  obtain ⟨_,⟨c,rfl⟩,hp,hc⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen p.1 p.2
  change basicOpen c ≤ U at hc
  obtain ⟨l,t,ht⟩ := IsLocalization.Away.surj c (res hc s)
  obtain ⟨j,hj⟩ := cross ha hu hc s hx ht
  rw [mul_left_comm (c^l), mul_left_comm, mul_left_comm (c^j) (a^m) t] at hj
  have e := ha.pow m hj
  let φ := algebraMap R (Sec (basicOpen c))
  have he : φ z = res hc s := by
    have ee := congrArg φ e
    simp only [map_mul, map_pow] at ee
    have u : IsUnit (φ c) := IsLocalization.Away.algebraMap_isUnit c
    have h := (u.pow j).mul_left_cancel ee
    change res hc s * φ c ^ l = φ t at ht
    rw [← ht, mul_comm (res hc s)] at h
    exact (u.pow l).mul_left_cancel h
  exact congrArg (fun w : Sec (basicOpen c) => w.val ⟨p.val,hp⟩) he
end

open scoped Pointwise
open RingTheory.Sequence IsLocalRing PrimeSpectrum
variable {D : Type u} [CommRing D]

private lemma pair [IsLocalRing D] (hd : 2 ≤ Depth.depth D D) :
    ∃ a b : D, a ∈ maximalIdeal D ∧ b ∈ maximalIdeal D ∧
      IsLeftRegular a ∧ ∀ x, a ∣ b*x → a ∣ x := by
  have hne : maximalIdeal D • (⊤ : Submodule D D) ≠ ⊤ := by
    change maximalIdeal D * (⊤ : Ideal D) ≠ ⊤
    rw [Ideal.mul_top]
    exact (maximalIdeal.isMaximal D).ne_top
  have h : 1 < Depth.depth D D := lt_of_lt_of_le (by decide) hd
  rw [Depth.depth, Depth.grade_of_smul_ne_top _ _ hne, lt_sSup_iff] at h
  obtain ⟨_,⟨l,hr,hm,rfl⟩,hl⟩ := h
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | a :: b :: t =>
    obtain ⟨ha,h'⟩ := (isWeaklyRegular_cons_iff ..).mp hr.toIsWeaklyRegular
    have hb := ((isWeaklyRegular_cons_iff ..).mp h').1
    refine ⟨a,b,hm _ (by simp),hm _ (by simp),ha,?_⟩
    intro x hx
    let N := a • (⊤ : Submodule D D)
    have he (z : D) : (Submodule.Quotient.mk z : D ⧸ N) = 0 ↔ a ∣ z := by
      rw [Submodule.Quotient.mk_eq_zero]
      change z ∈ a • (⊤ : Submodule D D) ↔ _
      rw [← Submodule.ideal_span_singleton_smul]
      change z ∈ (Ideal.span {a} * (⊤ : Ideal D)) ↔ _
      rw [Ideal.mul_top, Ideal.mem_span_singleton]
    apply (he x).mp
    apply hb
    change b • (Submodule.Quotient.mk x : D ⧸ N) = b • (0 : D ⧸ N)
    rw [smul_zero, ← Submodule.Quotient.mk_smul]
    exact (he _).mpr hx

open PowerSeries

private lemma seriesPair {a b : D} (ha : IsLeftRegular a)
    (hb : ∀ x, a ∣ b*x → a ∣ x) :
    IsLeftRegular (C a) ∧ ∀ x, C a ∣ C b*x → C a ∣ x := by
  constructor
  · intro f g e
    ext i
    apply ha
    simpa only [coeff_C_mul] using congrArg (coeff i) e
  intro f h
  obtain ⟨g,hg⟩ := h
  have he (i : ℕ) : a ∣ coeff i f := by
    apply hb
    exact ⟨coeff i g, by simpa only [coeff_C_mul] using congrArg (coeff i) hg⟩
  choose z hz using he
  exact ⟨mk z, by ext i; rw [coeff_C_mul, coeff_mk, hz]⟩

private lemma levelEq (n : ℕ) (f g : PowerSeries D) :
    Ideal.Quotient.mk (ideal D n) f = Ideal.Quotient.mk (ideal D n) g ↔
      ∀ i < n+1, coeff i f = coeff i g := by
  rw [Ideal.Quotient.eq, ideal, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private lemma levelPair (n : ℕ) {a b : D} (ha : IsLeftRegular a)
    (hb : ∀ x, a ∣ b*x → a ∣ x) :
    let q := Ideal.Quotient.mk (ideal D n)
    IsLeftRegular (q (C a)) ∧ ∀ x, q (C a) ∣ q (C b)*x → q (C a) ∣ x := by
  dsimp only
  constructor
  · intro x y e
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only at e
    rw [← map_mul, ← map_mul, levelEq] at e
    apply (levelEq ..).mpr
    intro i hi
    apply ha
    simpa only [coeff_C_mul] using e i hi
  intro x h
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,hy⟩ := h
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, levelEq] at hy
  have he (i : ℕ) (hi : i < n+1) : a ∣ coeff i f := by
    apply hb
    exact ⟨coeff i g, by simpa only [coeff_C_mul] using hy i hi⟩
  classical
  let z := fun i => if hi : i < n+1 then (he i hi).choose else 0
  refine ⟨Ideal.Quotient.mk _ (mk z), ?_⟩
  rw [← map_mul, levelEq]
  intro i hi
  rw [coeff_C_mul, coeff_mk, show z i = _ from dite_eq_left hi]
  exact (he i hi).choose_spec

private lemma containsBasic [IsLocalRing D] {a : D} (ha : a ∈ maximalIdeal D) :
    basicOpen a ≤ punctured D := by
  intro p hp
  change p ≠ closedPoint D
  rintro rfl
  exact hp ha

private lemma preimageBasic {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {a : A} {U : (Spec (CommRingCat.of A)).Opens}
    (h : basicOpen a ≤ U) : basicOpen (f a) ≤ Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ U := by
  intro p hp
  exact h (show comap f p ∈ basicOpen a from hp)

theorem sections : Specs.GeoVolumeTwo.EtaPuncturedSections.sections.{u} := by
  intro D _ _ _ hd
  obtain ⟨a,b,am,bm,ha,hb⟩ := pair hd
  have ua := containsBasic am
  have ub := containsBasic bm
  have va : basicOpen (C a) ≤ tube D := preimageBasic C ua
  have vb : basicOpen (C b) ≤ tube D := preimageBasic C ub
  obtain ⟨ea,eb⟩ := seriesPair ha hb
  refine ⟨fullSections_of_pair ha hb ua ub, fullSections_of_pair ea eb va vb, fun n => ?_⟩
  obtain ⟨qa,qb⟩ := levelPair n ha hb
  exact fullSections_of_pair qa qb (preimageBasic (Ideal.Quotient.mk _) va)
    (preimageBasic (Ideal.Quotient.mk _) vb)

open SchemeFoundations.LineBundles
open private pullbackSection_comp_hom pullbackUnitIso_section pullbackSection_map from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false

lemma transition_pull {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (M : Z.Modules) (s : global M) :
    transition f g h e M (pullSection g M s) = pullSection h M s := by
  subst h
  exact pullbackSection_comp_hom f g ⊤ s

lemma compatible_pull [IsLocalRing D] (M : (tube D).toScheme.Modules) (s : global M) :
    compatible D M (fun n => pullSection (inclusion D n) M s) :=
  fun _ _ _ f e => transition_pull f _ _ e M s

private abbrev scalars {A : Type u} [CommRing A] (U : (Spec (CommRingCat.of A)).Opens) :=
  global (unit U.toScheme)

private def constSection {A : Type u} [CommRing A] (U : (Spec (CommRingCat.of A)).Opens)
    (a : A) : scalars (A := A) U :=
  U.topIso.inv (algebraMap A ((Spec.structureSheaf A).obj.obj (.op U)) a)

private lemma constBijective {A : Type u} [CommRing A] {U : (Spec (CommRingCat.of A)).Opens}
    (h : fullSections A U) : Function.Bijective (constSection (A := A) U) := by
  exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).comp h

private lemma constMap {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    (U : (Spec (CommRingCat.of A)).Opens) (x : A) :
    let f := Spec.map (CommRingCat.ofHom q)
    (f ∣_ U).app ⊤ (constSection (A := A) U x) =
      constSection (A := B) (f ⁻¹ᵁ U) (q x) := by
  dsimp only [constSection]
  rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_app_top,
    Scheme.Hom.appLE_eq_app]
  simp only [CommRingCat.comp_apply, CategoryTheory.Iso.inv_hom_id_apply]
  exact congrArg _ (StructureSheaf.toOpen_comp_comap_apply q U x)

def globalEquiv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) : global M ≃ global N where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  left_inv x := congr($(e.hom_inv_id).app ⊤ x)
  right_inv x := congr($(e.inv_hom_id).app ⊤ x)

variable [IsLocalRing D]

private lemma pullConst (n : ℕ) (x : PowerSeries D) :
    globalEquiv (pullbackUnitIso (inclusion D n))
      (pullSection (inclusion D n) _ (constSection (A := PowerSeries D) (tube D) x)) =
    constSection (A := thickRing D n) (level D n) (Ideal.Quotient.mk _ x) :=
  (pullbackUnitIso_section (inclusion D n) ⊤ _).trans
    (constMap (Ideal.Quotient.mk (ideal D n)) (tube D) x)

def CompleteSections (M : (tube D).toScheme.Modules) : Prop :=
  ∀ s, compatible D M s → ∃! x : global M, ∀ n, pullSection (inclusion D n) M x = s n

theorem completeUnit [IsNoetherianRing D] (hd : 2 ≤ Depth.depth D D) :
    CompleteSections (unit (tube D).toScheme) := by
  obtain ⟨_,hv,hr⟩ := sections D hd
  let c := constSection (A := PowerSeries D) (tube D)
  let p := fun n => pullSection (inclusion D n) (unit (tube D).toScheme)
  have eqn (n : ℕ) (x y : PowerSeries D) :
      p n (c x) = p n (c y) ↔ ∀ i < n+1, coeff i x = coeff i y := by
    rw [← (globalEquiv (pullbackUnitIso (inclusion D n))).injective.eq_iff]
    unfold p c
    rw [pullConst, pullConst, (constBijective (hr n)).1.eq_iff, levelEq]
  intro s hs
  have surj (n : ℕ) : ∃ x : PowerSeries D, p n (c x) = s n := by
    let e := globalEquiv (pullbackUnitIso (inclusion D n))
    obtain ⟨y,hy⟩ := (constBijective (hr n)).2 (e (s n))
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, e.injective ((pullConst n x).trans hy)⟩
  choose x hx using surj
  have agree (i j : ℕ) (h : i ≤ j) : p i (c (x j)) = s i := by
    obtain ⟨f,hf⟩ := levelFactor D i j h
    exact (transition_pull f _ _ hf _ _).symm.trans
      ((congrArg (transition f _ _ hf _) (hx j)).trans (hs i j h f hf))
  let z := mk (fun i => coeff i (x i))
  refine ⟨c z, ?_, ?_⟩
  · intro n
    refine ((eqn n z (x n)).mpr ?_).trans (hx n)
    intro i hi
    rw [show coeff i z = _ from coeff_mk i _]
    exact (eqn i (x i) (x n)).mp ((hx i).trans (agree i n (Nat.le_of_lt_succ hi)).symm)
      i (Nat.lt_succ_self i)
  · intro y hy
    obtain ⟨w,rfl⟩ := (constBijective hv).2 y
    apply congrArg c
    ext i
    rw [show coeff i z = _ from coeff_mk i _]
    exact (eqn i w (x i)).mp ((hy i).trans (hx i).symm) i (Nat.lt_succ_self i)

theorem CompleteSections.detect {M : (tube D).toScheme.Modules} (h : CompleteSections M)
    {x y : global M} (e : ∀ n, pullSection (inclusion D n) M x =
       pullSection (inclusion D n) M y) : x = y :=
  (h _ (compatible_pull M y)).unique e (fun _ => rfl)

/- For a bundle M, identify sections with maps from its dual to the
structure sheaf. On a thickening use the same dual on V as source, by
pullback of the dual followed by adjunction. -/
section Duality
open Opposite SchemeFoundations.FiniteFrameDualPullback
open private frameOfTrivialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
open private Coordinates coordinatesOfFrame Coordinates.pull Coordinates.dual
  Coordinates.isIso_app_of_vectors dualSection dualSection_asFunctional asFunctional
  asFunctional_dualSection dualCoordinate dualComparison dualComparison_section
  pullFunctional pullFunctional_apply pullLocal_ext restrictTo restrictTo_self restrictTo_comp
  dualSection_restrict topValue topOver within value atOpen
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteFrameDualPullback

variable {X Y : Scheme.{u}} {M : X.Modules}
open private Coordinates.vector Coordinates.coord from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteFrameDualPullback
open SchemeFoundations.LineBundleSpecs (homPresheaf homToSheaf)
set_option maxHeartbeats 800000

private def bidualMap (M : X.Modules) : M ⟶ dual (dual M) where
  val := (PresheafOfModulesOfCommRing.homMk (M₁ := M.val) (M₂ := homPresheaf (dual M) (unit X))
    (fun U => ModuleCat.ofHom (X := M.val.obj U) (Y := (homPresheaf (dual M) (unit X)).obj U)
      { toFun := fun s => dualCoordinate s
        map_add' := by
          intro s t
          apply homOn_ext
          intro V m
          change atOpen (asFunctional m) (topOver V.left)
              (M.presheaf.map V.hom.op (s+t)) =
            atOpen (asFunctional m) (topOver V.left) (M.presheaf.map V.hom.op s) +
            atOpen (asFunctional m) (topOver V.left) (M.presheaf.map V.hom.op t)
          rw [map_add (M.presheaf.map V.hom.op).hom, map_add]
        map_smul' := by
          intro r s
          apply homOn_ext
          intro V m
          change atOpen (asFunctional m) (topOver V.left)
              (M.presheaf.map V.hom.op ((show Γ(X,U.unop) from r) • s)) =
            (show Γ(X,(topOver V.left).left) from X.presheaf.map V.hom.op r) •
              atOpen (asFunctional m) (topOver V.left) (M.presheaf.map V.hom.op s)
          rw [M.map_smul]
          exact (atOpen (asFunctional m) (topOver V.left)).map_smul (X.presheaf.map V.hom.op r) _ })
    (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply homOn_ext
      intro W m
      change topValue (asFunctional m)
          (restrictTo (leOfHom W.hom) (restrictTo (leOfHom i.unop) s)) =
        topValue (asFunctional m) (restrictTo (leOfHom (W.hom ≫ i.unop)) s)
      rw [restrictTo_comp])) ≫ homToSheaf _ _

private lemma bidualIso (hM : IsFiniteLocallyFree M) : IsIso (bidualMap M) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U,hx,n,⟨e⟩⟩ := hM x
  let b := coordinatesOfFrame (frameOfTrivialization e)
  refine ⟨U,hx,fun V hV => ?_⟩
  exact Coordinates.isIso_app_of_vectors b (Coordinates.dual (Coordinates.dual b))
    (bidualMap M) (fun _ => rfl) (within hV)

private lemma dualIso (f : Y ⟶ X) (hM : IsFiniteLocallyFree M) :
    IsIso (dualComparison f M) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U,hx,n,⟨e⟩⟩ := hM (f y)
  let b := coordinatesOfFrame (frameOfTrivialization e)
  refine ⟨f ⁻¹ᵁ U,hx,fun V hV => ?_⟩
  exact Coordinates.isIso_app_of_vectors (Coordinates.pull (Coordinates.dual b) f)
    (Coordinates.dual (Coordinates.pull b f)) _ (fun k =>
      dualComparison_section f (Coordinates.coord b k)) (within hV)

private def dualGlobal (M : X.Modules) : global (dual M) ≃ (M ⟶ unit X) :=
  Equiv.trans
    (show global (dual M) ≃ HomOn M (unit X) ⊤ from
      ⟨asFunctional,dualSection,dualSection_asFunctional,asFunctional_dualSection⟩)
    (globalHomEquiv M (unit X)).symm

private def evaluate (M : X.Modules) (x : global M) : dual M ⟶ unit X :=
  dualGlobal _ ((bidualMap M).app ⊤ x)

private lemma evaluate_app (x : global M) (a : global (dual M)) :
    (evaluate M x).app ⊤ a = (dualGlobal M a).app ⊤ x := by
  change value (asFunctional (dualSection (dualCoordinate x))) (topOver ⊤) a = _
  rw [asFunctional_dualSection]
  change topValue (asFunctional a) (restrictTo le_rfl x) = _
  rw [restrictTo_self]
  rfl

private lemma evaluate_bijective (h : IsIso (bidualMap M)) :
    Function.Bijective (evaluate M) :=
  (dualGlobal _).bijective.comp (globalEquiv (asIso (bidualMap M))).bijective

private lemma pullBidual (f : Y ⟶ X) (hM : IsFiniteLocallyFree M) :
    IsIso (bidualMap ((pullback f).obj M)) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U,hx,n,⟨e⟩⟩ := hM (f y)
  let b := Coordinates.pull (coordinatesOfFrame (frameOfTrivialization e)) f
  refine ⟨f ⁻¹ᵁ U,hx,fun V hV => ?_⟩
  exact Coordinates.isIso_app_of_vectors b (Coordinates.dual (Coordinates.dual b))
    _ (fun _ => rfl) (within hV)

private lemma dualGlobal_pull (f : Y ⟶ X) (a : global (dual M)) :
    dualGlobal _ ((dualComparison f M).app ⊤ (pullSection f (dual M) a)) =
      (pullback f).map (dualGlobal M a) ≫ (pullbackUnitIso f).hom := by
  let l := asFunctional a
  have h : (dualComparison f M).app ⊤ (pullSection f (dual M) a) =
      dualSection (pullFunctional f l) := by
    have e := dualComparison_section f l
    unfold l at e
    rw [dualSection_asFunctional] at e
    exact e
  rw [h]
  change (globalHomEquiv _ _).symm (asFunctional (dualSection _)) = _
  rw [asFunctional_dualSection]
  apply (globalHomEquiv _ _).symm_apply_eq.mpr
  apply pullLocal_ext f
  intro V s
  refine (pullFunctional_apply f l V s).trans ?_
  change f.app V.left ((dualGlobal M a).app V.left s) =
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ V.left)
      (((pullback f).map (dualGlobal M a)).app (f ⁻¹ᵁ V.left) (pullbackSection f s))
  rw [pullbackSection_map]
  exact (pullbackUnitIso_section f _ _).symm

private def pairing (f : Y ⟶ X) (M : X.Modules) (s : global ((pullback f).obj M)) :
    dual M ⟶ (pushforward f).obj (unit Y) :=
  (pullbackPushforwardAdjunction f).homEquiv _ _
    (dualComparison f M ≫ evaluate _ s)

private lemma pairing_injective (f : Y ⟶ X) (hM : IsFiniteLocallyFree M) :
    Function.Injective (pairing f M) := by
  have := dualIso f hM
  intro s t h
  apply (evaluate_bijective (pullBidual f hM)).1
  apply (cancel_epi (dualComparison f M)).mp
  exact ((pullbackPushforwardAdjunction f).homEquiv _ _).injective h

private lemma pairing_app (f : Y ⟶ X) (s : global ((pullback f).obj M))
    (a : global (dual M)) :
    (pairing f M s).app ⊤ a =
      globalEquiv (pullbackUnitIso f) (((pullback f).map (dualGlobal M a)).app ⊤ s) := by
  unfold pairing
  rw [Adjunction.homEquiv_unit]
  change (evaluate _ s).app ⊤ ((dualComparison f M).app ⊤ (pullSection f _ a)) = _
  rw [evaluate_app, dualGlobal_pull]
  rfl
end Duality


section QuasiAffine
open CategoryTheory.Limits TopologicalSpace
open SchemeFoundations.FiniteLocallyFreeDualTensor
open LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension

private lemma dualQC {X : Scheme.{u}} {M : X.Modules} (hM : IsFiniteLocallyFree M) :
    (dual M).IsQuasicoherent := by
  apply internalHom_isQuasicoherent M _ hM
  apply finiteLocallyFree_isQuasicoherent
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := unitIsLineBundle X x
  exact ⟨U,hx,1,⟨e ≪≫ (coproductUniqueIso
    (fun _ : ULift.{u} (Fin 1) => unit U.toScheme)).symm⟩⟩

variable {R : CommRingCat.{u}} {X : Scheme.{u}}

private lemma affineMapBijective (P Q : (Spec R).Modules) (hP : P.IsQuasicoherent) :
    Function.Bijective (fun f : P ⟶ Q => moduleSpecΓFunctor.map f) := by
  let A := tilde.adjunction (R := R)
  let ε := A.counit.app P
  have : IsIso ε := (isQuasicoherent_iff_isIso_fromTildeΓ P).mp hP
  let e := (Iso.homCongr (asIso ε).symm (Iso.refl Q)).trans (A.homEquiv _ Q)
  have eq : (fun f : P ⟶ Q => moduleSpecΓFunctor.map f) = e := by
    funext f
    change moduleSpecΓFunctor.map f = A.homEquiv _ _ (ε ≫ f ≫ 𝟙 _)
    rw [Category.comp_id, Adjunction.homEquiv_naturality_right]
    have h : A.homEquiv _ _ ε = 𝟙 _ := by
      exact (A.homEquiv _ _).eq_symm_apply.mp (A.homEquiv_symm_id P).symm
    rw [h, Category.id_comp]
  rw [eq]
  exact e.bijective

private abbrev sectionFunctor (j : X ⟶ Spec R) := pushforward j ⋙ moduleSpecΓFunctor

private lemma openMapBijective [IsNoetherianRing R] (j : X ⟶ Spec R) [IsOpenImmersion j]
    (P Q : X.Modules) (hP : P.IsQuasicoherent) :
    Function.Bijective (fun f : P ⟶ Q => (sectionFunctor j).map f) := by
  have h := openPushforward_isQuasicoherent_spec j P (NoetherianSpace.isCompact _)
  exact (affineMapBijective _ ((pushforward j).obj Q) h).comp
    ⟨(pushforward j).map_injective, (pushforward j).map_surjective⟩

/-- On a quasi-compact open of a Noetherian affine, lift maps out of a
quasi-coherent source by lifting their values on global sections.
Joint injectivity on sections makes the resulting lift linear. -/
private lemma liftMaps [IsNoetherianRing R] (j : X ⟶ Spec R) [IsOpenImmersion j]
    {P Q : X.Modules} (hP : P.IsQuasicoherent) {T : ℕ → X.Modules}
    (q : ∀ n, Q ⟶ T n) (p : ∀ n, P ⟶ T n)
    (det : ∀ x y : global Q, (∀ n, (q n).app ⊤ x = (q n).app ⊤ y) → x = y)
    (ex : ∀ a : global P, ∃ x : global Q, ∀ n, (q n).app ⊤ x = (p n).app ⊤ a) :
    ∃ f : P ⟶ Q, ∀ n, f ≫ q n = p n := by
  let F := sectionFunctor j
  have ext (x y : F.obj Q) (h : ∀ n, (F.map (q n)).hom x = (F.map (q n)).hom y) : x = y :=
    det x y h
  have he (a : F.obj P) : ∃ x : F.obj Q, ∀ n, (F.map (q n)).hom x = (F.map (p n)).hom a := ex a
  choose l hl using he
  let g : F.obj P ⟶ F.obj Q := ModuleCat.ofHom (X := F.obj P) (Y := F.obj Q)
    { toFun := l
      map_add' := by
        intro a b
        apply ext
        intro n
        rw [hl, map_add, map_add, hl, hl]
      map_smul' := by
        intro r a
        apply ext
        intro n
        rw [hl, RingHom.id_apply, (F.map (p n)).hom.map_smul, (F.map (q n)).hom.map_smul, hl] }
  obtain ⟨f,hf⟩ := (openMapBijective j P Q hP).2 g
  refine ⟨f,fun n => (openMapBijective j P _ hP).1 ?_⟩
  change F.map (f ≫ q n) = F.map (p n)
  change F.map f = g at hf
  rw [F.map_comp, hf]
  exact ModuleCat.hom_ext (LinearMap.ext (fun a => hl a n))
end QuasiAffine

section Comparison
variable {X Y Z : Scheme.{u}}

private lemma transition_map (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h)
    {M N : Z.Modules} (a : M ⟶ N) (s : global ((pullback g).obj M)) :
    transition f g h e N (((pullback g).map a).app ⊤ s) =
      ((pullback h).map a).app ⊤ (transition f g h e M s) := by
  let t := pullbackComp f g ≪≫ pullbackCongr e
  change (t.hom.app N).app ⊤ (pullbackSection f (((pullback g).map a).app ⊤ s)) = _
  rw [← pullbackSection_map]
  exact congr($(t.hom.naturality a).app ⊤ (pullSection f _ s))

private def restrictUnit (f : Y ⟶ X) : unit X ⟶ (pushforward f).obj (unit Y) :=
  (pullbackPushforwardAdjunction f).unit.app (unit X) ≫
    (pushforward f).map (pullbackUnitIso f).hom

private lemma pairing_pull (f : Y ⟶ X) {M : X.Modules} (x : global M) (a : global (dual M)) :
    (pairing f M (pullSection f M x)).app ⊤ a =
      (restrictUnit f).app ⊤ ((evaluate M x).app ⊤ a) := by
  rw [pairing_app, evaluate_app]
  exact congrArg (globalEquiv (pullbackUnitIso f)) (pullbackSection_map f (dualGlobal M a) ⊤ x)

private lemma open_ext {R : CommRingCat.{u}} [IsNoetherianRing R] (j : X ⟶ Spec R)
    [IsOpenImmersion j] {P Q : X.Modules} (hP : P.IsQuasicoherent)
    {g h : P ⟶ Q} (e : ∀ x : global P, g.app ⊤ x = h.app ⊤ x) : g = h :=
  (openMapBijective j P Q hP).1 (ModuleCat.hom_ext (LinearMap.ext (fun x => e x)))

variable [IsNoetherianRing D]
variable {M : (tube D).toScheme.Modules}

private lemma scalar_detect (hd : 2 ≤ Depth.depth D D)
    (x y : global (unit (tube D).toScheme))
    (e : ∀ n, (restrictUnit (inclusion D n)).app ⊤ x =
      (restrictUnit (inclusion D n)).app ⊤ y) : x = y :=
  (completeUnit hd).detect fun n =>
    (globalEquiv (pullbackUnitIso (inclusion D n))).injective (e n)

private lemma pairing_lift (hd : 2 ≤ Depth.depth D D)
    {s : ∀ n, global ((pullback (inclusion D n)).obj M)}
    (hs : compatible D M s) (a : global (dual M)) :
    ∃ x : global (unit (tube D).toScheme), ∀ n,
      (restrictUnit (inclusion D n)).app ⊤ x = (pairing (inclusion D n) M (s n)).app ⊤ a := by
  let b := dualGlobal M a
  let t := fun n => ((pullback (inclusion D n)).map b).app ⊤ (s n)
  have ht : compatible D (unit (tube D).toScheme) t := by
    intro i j h f e
    exact (transition_map f _ _ e b (s j)).trans
      (congrArg (((pullback (inclusion D i)).map b).app ⊤) (hs i j h f e))
  obtain ⟨x,hx,_⟩ := completeUnit hd t ht
  refine ⟨x,fun n => ?_⟩
  rw [pairing_app]
  exact congrArg (globalEquiv (pullbackUnitIso (inclusion D n))) (hx n)

private lemma completeBundle (hd : 2 ≤ Depth.depth D D) (hM : IsFiniteLocallyFree M) :
    CompleteSections M := by
  intro s hs
  have hQ := dualQC hM
  obtain ⟨g,hg⟩ := liftMaps (tube D).ι hQ (fun n => restrictUnit (inclusion D n))
    (fun n => pairing (inclusion D n) M (s n)) (scalar_detect hd) (pairing_lift hd hs)
  obtain ⟨x,rfl⟩ := (evaluate_bijective (bidualIso hM)).2 g
  refine ⟨x,?_,?_⟩
  · intro n
    apply pairing_injective _ hM
    apply open_ext (tube D).ι hQ
    intro a
    exact (pairing_pull _ x a).trans congr($(hg n).app ⊤ a)
  · intro y hy
    apply (evaluate_bijective (bidualIso hM)).1
    apply open_ext (tube D).ι hQ
    intro a
    apply scalar_detect hd
    intro n
    refine (pairing_pull (inclusion D n) y a).symm.trans ?_
    rw [hy n]
    exact (congr($(hg n).app ⊤ a)).symm

end Comparison

theorem comparison : Specs.GeoVolumeTwo.EtaPuncturedSections.comparison.{u} := by
  intro D _ _ _ hd
  exact ⟨levelFactor D, fun M hM => ⟨compatible_pull M, completeBundle hd hM⟩⟩

end GeoVolumeTwo.EtaPuncturedSections
