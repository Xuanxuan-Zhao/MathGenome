import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ResolutionEulerIndependence
import MathGenome.Internal.AlgebraCore.P103.Ch10.Comparison
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Abel

/-! Independence of the Euler class of a finite projective resolution. -/

noncomputable section

open CategoryTheory
open scoped BigOperators

universe u v w

namespace KTheoryFoundations

/-- An exact augmented resolution by finite projectives with only finitely many nonzero terms. -/
abbrev FiniteProjectiveResolution (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] := Specs.FiniteProjectiveResolution R M

namespace FiniteProjectiveResolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The finite projective term of a resolution in the given degree. -/
abbrev term (P : FiniteProjectiveResolution R M) (n : ℕ) : FiniteProjective.{u,max u v} R :=
  ⟨P.resolution.complex.X n, P.finite n, P.projective n⟩

/-- The alternating sum of the resolution terms in the projective Grothendieck group. -/
abbrev euler (P : FiniteProjectiveResolution R M) : KZero R :=
  Specs.FiniteProjectiveResolution.euler P

private theorem class_eq_of_equiv {A : FiniteProjective.{u,v} R}
    {B : FiniteProjective.{u,w} R} (e : A.obj ≃ₗ[Rᵐᵒᵖ] B.obj) :
    KZero.of A = KZero.of B :=
  congrArg KZero.ofClass ((ProjectiveClass.of_eq_iff A B).2 ⟨e⟩)

private theorem class_eq_zero (A : FiniteProjective.{u,w} R) [Subsingleton A.obj] :
    KZero.of A = 0 :=
  (class_eq_of_equiv (B := FiniteProjective.zero.{u,w} R)
    (LinearEquiv.ofSubsingleton _ _)).trans (KZero.of_zero R)

/-- A cutoff beyond the support gives the same Euler class. -/
theorem euler_eq_sum_of_le (P : FiniteProjectiveResolution R M) (n : ℕ) (h : P.length ≤ n) :
    P.euler = ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • KZero.of (P.term j) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have : Subsingleton (P.term n).obj := P.zero_above n hn
    rw [Finset.sum_range_succ, class_eq_zero, smul_zero, add_zero, ← ih]

/-- The identity of the augmented module lifts to a comparison chain map. -/
theorem exists_comparison (P Q : FiniteProjectiveResolution R M) :
    ∃ f : P.resolution.complex ⟶ Q.resolution.complex,
      Q.resolution.ε.comp (f.f 0).hom = P.resolution.ε := by
  obtain ⟨f, hf⟩ := P103.Ch10.Comparison.chain_exists Rᵐᵒᵖ M M
    P.resolution Q.resolution P.projective LinearMap.id
  exact ⟨f, hf.trans (LinearMap.id_comp _)⟩

private abbrev d (P : FiniteProjectiveResolution R M) (n : ℕ) :
    (P.term (n + 1)).obj →ₗ[Rᵐᵒᵖ] (P.term n).obj :=
  (P.resolution.complex.d (n + 1) n).hom

private theorem d_exact (P : FiniteProjectiveResolution R M) (n : ℕ) :
    Function.Exact (d P (n + 1)) (d P n) :=
  LinearMap.exact_iff.2 (P.resolution.exact_succ n).symm

private theorem d_exact_zero (P : FiniteProjectiveResolution R M) :
    Function.Exact (d P 0) P.resolution.ε :=
  LinearMap.exact_iff.2 P.resolution.exact_zero.symm

private theorem d_squared (P : FiniteProjectiveResolution R M) (n : ℕ)
    (x : (P.term (n + 2)).obj) : d P n (d P (n + 1) x) = 0 :=
  (d_exact P n).apply_apply_eq_zero x

section Cone

variable {P Q : FiniteProjectiveResolution R M}
variable (f : P.resolution.complex ⟶ Q.resolution.complex)

/-- Nonnegative mapping cone terms, with the missing degree of `P` represented by zero. -/
private abbrev coneTerm (P Q : FiniteProjectiveResolution R M) :
    ℕ → FiniteProjective.{u,max u v} R
  | 0 => Q.term 0
  | n + 1 => FiniteProjective.directSum (Q.term (n + 1)) (P.term n)

private abbrev atDegree (n : ℕ) : (P.term n).obj →ₗ[Rᵐᵒᵖ] (Q.term n).obj := (f.f n).hom

private theorem map_d (n : ℕ) (x : (P.term (n + 1)).obj) :
    d Q n (atDegree f (n + 1) x) = atDegree f n (d P n x) :=
  congrArg (fun g : (P.term (n + 1)).obj ⟶ (Q.term n).obj => g.hom x)
    (f.comm (n + 1) n)

/-- The cone differential has first component `d q + f p` and second component `-d p`. -/
private def coneD : (n : ℕ) → (coneTerm P Q (n + 1)).obj →ₗ[Rᵐᵒᵖ] (coneTerm P Q n).obj
  | 0 => (d Q 0).coprod (atDegree f 0)
  | n + 1 => ((d Q (n + 1)).coprod (atDegree f (n + 1))).prod
      ((-(d P n)).comp (LinearMap.snd _ _ _))

private theorem coneD_zero_apply (q : (Q.term 1).obj) (p : (P.term 0).obj) :
    coneD f 0 (q, p) = d Q 0 q + atDegree f 0 p := rfl

private theorem coneD_succ_apply (n : ℕ) (q : (Q.term (n + 2)).obj) (p : (P.term (n + 1)).obj) :
    coneD f (n + 1) (q, p) = (d Q (n + 1) q + atDegree f (n + 1) p, -(d P n p)) := rfl

private theorem coneD_squared (n : ℕ) (x : (coneTerm P Q (n + 2)).obj) :
    coneD f n (coneD f (n + 1) x) = 0 := by
  cases n with
  | zero =>
    obtain ⟨q, p⟩ := x
    rw [coneD_succ_apply, coneD_zero_apply, map_add, map_neg, d_squared, zero_add, map_d,
      add_neg_cancel]
  | succ n =>
    obtain ⟨q, p⟩ := x
    rw [coneD_succ_apply, coneD_succ_apply, map_add, map_neg, d_squared, zero_add, map_d,
      add_neg_cancel, map_neg, d_squared, neg_zero, neg_zero]
    rfl

variable (hf : Q.resolution.ε.comp (atDegree f 0) = P.resolution.ε)

include hf in
private theorem coneD_zero_surjective : Function.Surjective (coneD f 0) := by
  intro x
  obtain ⟨p, hp⟩ := P.resolution.surjective (Q.resolution.ε x)
  have h : Q.resolution.ε (x - atDegree f 0 p) = 0 := by
    have augment : Q.resolution.ε (atDegree f 0 p) = P.resolution.ε p :=
      LinearMap.congr_fun hf p
    rw [map_sub, augment, hp, sub_self]
  obtain ⟨q, hq⟩ := (d_exact_zero Q _).mp h
  exact ⟨(q, p), by rw [coneD_zero_apply, hq, sub_add_cancel]⟩

/-- A cone cycle in positive degree is a boundary once its source coordinate
has been lifted through the source differential. -/
private theorem coneD_boundary (n : ℕ) (q : (Q.term (n + 1)).obj) (p : (P.term n).obj)
    (h : d Q n q + atDegree f n p = 0)
    (r : (P.term (n + 1)).obj) (hr : d P n r = -p) :
    ∃ x, coneD f (n + 1) x = (q, p) := by
  have hz : d Q n (q - atDegree f (n + 1) r) = 0 := by
    rw [map_sub, map_d, hr, map_neg, sub_neg_eq_add, h]
  obtain ⟨s, hs⟩ := (d_exact Q n _).mp hz
  exact ⟨(s, r), by rw [coneD_succ_apply, hs, sub_add_cancel, hr, neg_neg]⟩

include hf in
private theorem coneD_exact (n : ℕ) : Function.Exact (coneD f (n + 1)) (coneD f n) := by
  intro x
  constructor
  · intro hx
    cases n with
    | zero =>
      obtain ⟨q, p⟩ := x
      rw [coneD_zero_apply] at hx
      have hp := congrArg Q.resolution.ε hx
      have augment : Q.resolution.ε (atDegree f 0 p) = P.resolution.ε p :=
        LinearMap.congr_fun hf p
      rw [map_add, (d_exact_zero Q).apply_apply_eq_zero, zero_add, augment, map_zero] at hp
      obtain ⟨r, hr⟩ := (d_exact_zero P _).mp hp
      exact coneD_boundary f 0 q p hx (-r) (by rw [map_neg, hr])
    | succ n =>
      obtain ⟨q, p⟩ := x
      rw [coneD_succ_apply] at hx
      have hq : d Q (n + 1) q + atDegree f (n + 1) p = 0 := congrArg Prod.fst hx
      have hp : -(d P n p) = 0 := congrArg Prod.snd hx
      obtain ⟨r, hr⟩ := (d_exact P n _).mp (neg_eq_zero.mp hp)
      exact coneD_boundary f (n + 1) q p hq (-r) (by rw [map_neg, hr])
  · rintro ⟨y, rfl⟩
    exact coneD_squared f n y

private abbrev coneCycles : ℕ → RightModuleCat.{u,max u v} R
  | 0 => (coneTerm P Q 0).obj
  | n + 1 => ModuleCat.of Rᵐᵒᵖ (LinearMap.ker (coneD f n))

private def coneToCycles : (n : ℕ) → (coneTerm P Q (n + 1)).obj →ₗ[Rᵐᵒᵖ] coneCycles f n
  | 0 => coneD f 0
  | n + 1 => (coneD f (n + 1)).codRestrict _ (coneD_squared f n)

include hf in
private theorem coneToCycles_surjective (n : ℕ) : Function.Surjective (coneToCycles f n) := by
  cases n with
  | zero => exact coneD_zero_surjective f hf
  | succ n =>
    intro x
    obtain ⟨y, hy⟩ := (coneD_exact f hf n x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩

private theorem coneToCycles_ker (n : ℕ) :
    LinearMap.ker (coneToCycles f n) = LinearMap.ker (coneD f n) := by
  cases n with
  | zero => rfl
  | succ n => exact LinearMap.ker_codRestrict _ _ _

include hf in
private theorem cone_split (n : ℕ) [Module.Projective Rᵐᵒᵖ (coneCycles f n)] :
    Nonempty ((coneCycles f (n + 1) × coneCycles f n) ≃ₗ[Rᵐᵒᵖ] (coneTerm P Q (n + 1)).obj) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (coneToCycles f n)
    LinearMap.id (coneToCycles_surjective f hf n)
  refine ⟨lequivProdOfRightSplitExact (LinearMap.ker (coneD f n)).injective_subtype ?_ hs⟩
  rw [Submodule.range_subtype, coneToCycles_ker]

include hf in
private theorem coneCycles_finiteProjective (n : ℕ) : IsFiniteProjective R (coneCycles f n) := by
  induction n with
  | zero => exact (Q.term 0).property
  | succ n ih =>
    have : Module.Projective Rᵐᵒᵖ (coneCycles f n) := ih.2
    obtain ⟨e⟩ := cone_split f hf n
    have := (coneTerm P Q (n + 1)).property.1
    have := (coneTerm P Q (n + 1)).property.2
    have := Module.Finite.equiv e.symm
    have := Module.Projective.of_equiv' e.symm
    let π := LinearMap.fst Rᵐᵒᵖ (coneCycles f (n + 1)) (coneCycles f n)
    exact ⟨Module.Finite.of_surjective π Prod.fst_surjective,
      Module.Projective.of_split (LinearMap.inl _ _ _) π (by simp [π])⟩

private def coneCycleTerm (n : ℕ) : FiniteProjective.{u,max u v} R :=
  ⟨coneCycles f n, coneCycles_finiteProjective f hf n⟩

private theorem cone_class_succ (n : ℕ) :
    KZero.of (coneTerm P Q (n + 1)) =
      KZero.of (coneCycleTerm f hf (n + 1)) + KZero.of (coneCycleTerm f hf n) := by
  have : Module.Projective Rᵐᵒᵖ (coneCycles f n) := (coneCycleTerm f hf n).property.2
  obtain ⟨e⟩ := cone_split f hf n
  let S := FiniteProjective.directSum (coneCycleTerm f hf (n + 1)) (coneCycleTerm f hf n)
  exact (class_eq_of_equiv (B := S) e.symm).trans (KZero.of_directSum _ _)

private theorem cone_sum_eq_cycle (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j) • KZero.of (coneTerm P Q j)) =
      ((-1 : ℤ) ^ n) • KZero.of (coneCycleTerm f hf n) := by
  induction n with
  | zero => simp [coneTerm, coneCycleTerm, coneCycles]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, cone_class_succ f hf, smul_add]
    have hsign : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by simp [pow_succ]
    simp only [hsign, neg_smul]
    abel

private theorem cone_sum_eq_sub (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j) • KZero.of (coneTerm P Q j)) =
      (∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j) • KZero.of (Q.term j)) -
        (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • KZero.of (P.term j)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ'
    (fun j => ((-1 : ℤ) ^ j) • KZero.of (Q.term j))]
  simp only [coneTerm, KZero.of_directSum, smul_add, Finset.sum_add_distrib]
  have hshift : (∑ j ∈ Finset.range n, ((-1 : ℤ) ^ (j + 1)) • KZero.of (P.term j)) =
      -(∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • KZero.of (P.term j)) := by
    simp only [pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  rw [hshift]
  abel

private theorem cone_cycle_class_eq_zero (n : ℕ) (hP : P.length ≤ n)
    (hQ : Q.length ≤ n + 1) : KZero.of (coneCycleTerm f hf (n + 1)) = 0 := by
  have : Subsingleton (P.term n).obj := P.zero_above n hP
  have : Subsingleton (Q.term (n + 1)).obj := Q.zero_above (n + 1) hQ
  have : Subsingleton ((Q.term (n + 1)).obj × (P.term n).obj) := inferInstance
  have : Subsingleton (coneCycleTerm f hf (n + 1)).obj :=
    inferInstanceAs (Subsingleton (LinearMap.ker (coneD f n)))
  exact class_eq_zero _

/-- The Euler class of a finite projective resolution depends only on its augmented module. -/
theorem euler_eq (P Q : FiniteProjectiveResolution R M) : P.euler = Q.euler := by
  obtain ⟨g, hg⟩ := exists_comparison P Q
  let n := max P.length Q.length
  have hP : P.length ≤ n := le_max_left _ _
  have hQ : Q.length ≤ n + 1 := (le_max_right _ _).trans (Nat.le_succ _)
  have h := (cone_sum_eq_cycle g hg (n + 1)).symm.trans
    (cone_sum_eq_sub (P := P) (Q := Q) (n + 1))
  rw [cone_cycle_class_eq_zero g hg n hP hQ, smul_zero,
    ← euler_eq_sum_of_le P _ (hP.trans (Nat.le_succ _)),
    ← euler_eq_sum_of_le Q _ (hQ.trans (Nat.le_succ _))] at h
  exact (sub_eq_zero.mp h.symm).symm

end Cone

end FiniteProjectiveResolution

end KTheoryFoundations
