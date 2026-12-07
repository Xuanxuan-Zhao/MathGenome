import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveSets
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalRegularSheaf
import Mathlib.Data.Fin.SuccPred

/-! Standard charts and the classical sheaf on a projective zero locus. -/

noncomputable section

namespace Specs.SchemeFoundations.ClassicalProjectiveCharts

open CategoryTheory Opposite TopologicalSpace MvPolynomial
open ClassicalProjectiveSets
open ClassicalAffineSets (AlgebraicSet)

universe u
variable {k : Type u} [Field k] {n : ℕ}
variable (J : ProjectiveIdeal k n)

local instance : TopologicalSpace (Point k n) := zariskiTopology k n

abbrev Points := ↥(zeroLocus J)

def chartDomain (i : Fin (n + 1)) : Set (Points J) :=
  Subtype.val ⁻¹' coordinateOpen i

/-- The order-preserving numbering of the coordinates other than `i`. -/
def chartIndex (i : Fin (n + 1)) : Fin n ≃ {j : Fin (n + 1) // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, Fin.succAbove_ne i j⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), by
      intro j
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨a, Subtype.ext ha⟩⟩

def affineIdeal (i : Fin (n + 1)) : Ideal (MvPolynomial (Fin n) k) :=
  (chartIdeal i J).map (renameEquiv k (chartIndex i).symm).toRingHom

/-- The classical zero locus of the dehomogenized ideal in the AFF04 interface. -/
def affineModel (i : Fin (n + 1)) : AlgebraicSet k n :=
  AlgebraicSet.ofIdeal (affineIdeal J i)

def IsChart {J : ProjectiveIdeal k n} (i : Fin (n + 1)) (e : chartDomain J i ≃ₜ (affineModel J i).Points) : Prop :=
  ∀ (x : chartDomain J i) (a : Fin n),
    (e x).val a = normalize i x.val.val (chartIndex i a).val

/-- The embedding of the affine model into the projective zero locus. -/
def chartMap {J : ProjectiveIdeal k n} {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points) :
    C((affineModel J i).Points, Points J) :=
  ⟨fun x => (e.symm x).val, continuous_subtype_val.comp e.symm.continuous⟩

/-- The overlap coordinate in the affine coordinate ring, with the convention `t_i = 1`. -/
def coordinate (i l : Fin (n + 1)) : (affineModel J i).CoordinateRing :=
  Ideal.Quotient.mk _ (if h : l = i then 1 else X ((chartIndex i).symm ⟨l, h⟩))

variable {J}

/-- Change charts by viewing the affine point as a projective point on the common open. -/
def rechart {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points)
    (x : (affineModel J i).Points) (h : chartMap e x ∈ chartDomain J l) :
    (affineModel J l).Points :=
  d ⟨chartMap e x, h⟩

theorem chartMap_rechart {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points)
    (x : (affineModel J i).Points) (h : chartMap e x ∈ chartDomain J l) :
    chartMap d (rechart e d x h) = chartMap e x :=
  congrArg Subtype.val (d.symm_apply_apply ⟨chartMap e x, h⟩)

/-- On the projective zero locus, sections are locally ratios of homogeneous forms
of equal degree, with the denominator nowhere zero on the witnessing open. -/
def IsRegular (U : Opens (Points J)) (f : U → k) : Prop :=
  ∀ x : U, ∃ (V : Opens (Points J)) (hVU : V ≤ U), x.val ∈ V ∧
    ∃ (d : ℕ) (a b : ProjectiveDehomogenization.PolynomialRing k n),
      a.IsHomogeneous d ∧ b.IsHomogeneous d ∧
        ∀ y : V, eval y.val.val.rep b ≠ 0 ∧
          f ⟨y.val, hVU y.property⟩ = eval y.val.val.rep a / eval y.val.val.rep b

private theorem regular_const (U : Opens (Points J)) (c : k) :
    IsRegular U (fun _ => c) :=
  fun x => ⟨U, le_rfl, x.property, 0, C c, 1, isHomogeneous_C _ _,
    isHomogeneous_one _ _, fun y => by simp⟩

private theorem regular_add {U : Opens (Points J)} {f g : U → k}
    (hf : IsRegular U f) (hg : IsRegular U g) : IsRegular U (f + g) := by
  intro x
  obtain ⟨V, hV, hxV, d, a, b, ha, hb, hab⟩ := hf x
  obtain ⟨W, hW, hxW, e, c, t, hc, ht, hct⟩ := hg x
  refine ⟨V ⊓ W, inf_le_left.trans hV, ⟨hxV, hxW⟩, d + e, a * t + b * c, b * t,
    (ha.mul ht).add (hb.mul hc), hb.mul ht, fun y => ?_⟩
  obtain ⟨hb', hab'⟩ := hab ⟨y.val, y.property.1⟩
  obtain ⟨ht', hct'⟩ := hct ⟨y.val, y.property.2⟩
  simp only [Pi.add_apply, map_mul, map_add, hab', hct']
  refine ⟨mul_ne_zero hb' ht', ?_⟩
  simpa only [mul_comm (eval y.val.val.rep c) (eval y.val.val.rep b)] using
    (div_add_div (eval y.val.val.rep a) (eval y.val.val.rep c) hb' ht')

private theorem regular_mul {U : Opens (Points J)} {f g : U → k}
    (hf : IsRegular U f) (hg : IsRegular U g) : IsRegular U (f * g) := by
  intro x
  obtain ⟨V, hV, hxV, d, a, b, ha, hb, hab⟩ := hf x
  obtain ⟨W, hW, hxW, e, c, t, hc, ht, hct⟩ := hg x
  refine ⟨V ⊓ W, inf_le_left.trans hV, ⟨hxV, hxW⟩, d + e, a * c, b * t,
    ha.mul hc, hb.mul ht, fun y => ?_⟩
  obtain ⟨hb', hab'⟩ := hab ⟨y.val, y.property.1⟩
  obtain ⟨ht', hct'⟩ := hct ⟨y.val, y.property.2⟩
  simp only [Pi.mul_apply, map_mul, hab', hct']
  exact ⟨mul_ne_zero hb' ht', div_mul_div_comm _ _ _ _⟩

def regularFunctions (U : Opens (Points J)) : Subalgebra k (U → k) where
  carrier := {f | IsRegular U f}
  zero_mem' := regular_const U 0
  one_mem' := regular_const U 1
  add_mem' := regular_add
  mul_mem' := regular_mul
  algebraMap_mem' := regular_const U

def restrict {U V : Opens (Points J)} (h : V ≤ U) :
    regularFunctions U →ₐ[k] regularFunctions V where
  toFun f := ⟨fun x => f.val ⟨x.val, h x.property⟩, by
    intro x
    obtain ⟨W, _, hxW, d, a, b, ha, hb, hw⟩ := f.property ⟨x.val, h x.property⟩
    exact ⟨V ⊓ W, inf_le_left, ⟨x.property, hxW⟩, d, a, b, ha, hb,
      fun y => hw ⟨y.val, y.property.2⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def regularPresheaf (J : ProjectiveIdeal k n) :
    TopCat.Presheaf (CommAlgCat.{u} k) (TopCat.of (Points J)) where
  obj U := CommAlgCat.of k (regularFunctions U.unop)
  map i := CommAlgCat.ofHom (restrict (leOfHom i.unop))
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

def AffineModelType :=
  ∀ {k : Type u} [Field k] {n : ℕ}, ProjectiveIdeal k n → Fin (n + 1) → AlgebraicSet k n

def RegularPresheafType :=
  ∀ {k : Type u} [Field k] {n : ℕ} (J : ProjectiveIdeal k n),
    TopCat.Presheaf (CommAlgCat.{u} k) (TopCat.of (Points J))

def ChartCover : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (J : ProjectiveIdeal k n),
    (∀ i, IsOpen (chartDomain J i)) ∧ (∀ x : Points J, ∃ i, x ∈ chartDomain J i)

def ChartHomeomorphism : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (J : ProjectiveIdeal k n) (i : Fin (n + 1)),
    ∃ e : chartDomain J i ≃ₜ (affineModel J i).Points, IsChart i e

def ChartCoordinateRing : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (J : ProjectiveIdeal k n) (i : Fin (n + 1)),
    ∃ e : (affineModel J i).CoordinateRing ≃ₐ[k] chartCoordinateRing i J,
      ∀ q : ProjectiveDehomogenization.Coordinates k i,
        e (Ideal.Quotient.mk _ (rename (chartIndex i).symm q)) = Ideal.Quotient.mk _ q

def ChartOverlap : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points), IsChart i e →
    ∀ x : (affineModel J i).Points, chartMap e x ∈ chartDomain J l ↔
      x ∈ AlgebraicSet.distinguishedOpen (coordinate J i l)

def TransitionCoordinates : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points), IsChart i e → IsChart l d →
    ∀ (x : (affineModel J i).Points) (h : chartMap e x ∈ chartDomain J l) (a : Fin n),
      (rechart e d x h).val a =
        AlgebraicSet.eval x (coordinate J i (chartIndex l a).val) /
          AlgebraicSet.eval x (coordinate J i l)

def TransitionInverse : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points)
    (x : (affineModel J i).Points) (h : chartMap e x ∈ chartDomain J l)
    (h' : chartMap d (rechart e d x h) ∈ chartDomain J i),
      rechart d e (rechart e d x h) h' = x

def TransitionCocycle : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i l m : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points)
    (c : chartDomain J m ≃ₜ (affineModel J m).Points)
    (x : (affineModel J i).Points) (h : chartMap e x ∈ chartDomain J l)
    (hm : chartMap e x ∈ chartDomain J m)
    (hm' : chartMap d (rechart e d x h) ∈ chartDomain J m),
      rechart d c (rechart e d x h) hm' = rechart e c x hm

def ChartRegularity : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points), IsChart i e →
    ∀ (U : Opens (Points J)), (↑U : Set (Points J)) ⊆ chartDomain J i →
    ∀ f : U → k, IsRegular U f ↔ AlgebraicSet.IsRegular (Opens.comap (chartMap e) U)
      (fun x => f ⟨chartMap e x.val, x.property⟩)

/-- The transition identifies regular functions on both copies of every overlap open. -/
def TransitionRegularity : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n} {i l : Fin (n + 1)}
    (e : chartDomain J i ≃ₜ (affineModel J i).Points)
    (d : chartDomain J l ≃ₜ (affineModel J l).Points), IsChart i e → IsChart l d →
    ∀ (U : Opens (Points J)), (↑U : Set (Points J)) ⊆ chartDomain J i →
      (↑U : Set (Points J)) ⊆ chartDomain J l →
    ∀ f : U → k,
      AlgebraicSet.IsRegular (Opens.comap (chartMap e) U)
        (fun x => f ⟨chartMap e x.val, x.property⟩) ↔
      AlgebraicSet.IsRegular (Opens.comap (chartMap d) U)
        (fun x => f ⟨chartMap d x.val, x.property⟩)

/-- On every open, sections are exactly the functions whose restrictions to
all the pulled-back chart opens are AFF04-regular. -/
def ChartwiseRegularity : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {J : ProjectiveIdeal k n}
    (e : ∀ i, chartDomain J i ≃ₜ (affineModel J i).Points), (∀ i, IsChart i (e i)) →
    ∀ (U : Opens (Points J)) (f : U → k),
      IsRegular U f ↔ ∀ i, AlgebraicSet.IsRegular (Opens.comap (chartMap (e i)) U)
        (fun x => f ⟨chartMap (e i) x.val, x.property⟩)

def RegularIsSheaf : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (J : ProjectiveIdeal k n), (regularPresheaf J).IsSheaf

end Specs.SchemeFoundations.ClassicalProjectiveCharts
