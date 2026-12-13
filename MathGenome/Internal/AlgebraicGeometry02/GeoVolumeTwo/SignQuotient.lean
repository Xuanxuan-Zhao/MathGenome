import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SignQuotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open MvPolynomial
universe u
namespace GeoVolumeTwo.SignQuotient
variable {k : Type u} [Field k]

lemma fixed (a : invRing k) : sign k a.val = a.val := a.property
@[simp] lemma sign_X (i : Fin 3) : sign k (X i) = -X i := by simp [sign]
@[simp] lemma sign_sign (p : P k) : sign k (sign k p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [sign]

lemma sign_coeff (p : P k) (d : Fin 3 →₀ ℕ) :
    (sign k p).coeff d = (-1) ^ Finsupp.degree d * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m a =>
    have h : sign k (monomial m a) = C ((-1 : k) ^ Finsupp.degree m) * monomial m a := by
      rw [sign, aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [Finsupp.prod, show ∀ i : Fin 3, ∀ n : ℕ, (-X i : P k)^n = (-1)^n * X i ^ n from fun _ _ => neg_pow _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        map_pow, map_neg, map_one, Finsupp.degree_apply]
      ring
    rw [h, coeff_C_mul, coeff_monomial]
    split <;> simp_all

theorem invariants : Specs.GeoVolumeTwo.SignQuotient.invariants.{u} := by
  intro k _ _ _ p
  change sign k p = p ↔ _
  constructor
  · intro h d hd
    have e := sign_coeff p d
    rw [h] at e
    exact (neg_one_pow_eq_one_iff_even (show (-1 : k) ≠ 1 by norm_num)).mp
      (mul_right_cancel₀ (mem_support_iff.mp hd) (e.symm.trans (one_mul _).symm))
  · intro h
    ext d
    rw [sign_coeff]
    by_cases hd : d ∈ p.support
    · rw [(h d hd).neg_one_pow, one_mul]
    · simp [notMem_support_iff.mp hd]

variable [CharZero k]

/-- Track the even part of a polynomial and the odd part times each coordinate. -/
lemma invariant_induction (Q : invRing k → Prop)
    (hc : ∀ c, Q (algebraMap k _ c))
    (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hm : ∀ x i j, Q x → Q (x * quad k i j)) (a : invRing k) : Q a := by
  let T (p : P k) := ∃ x : invRing k, x.val = p ∧ Q x
  have aux (p : P k) : T (p + sign k p) ∧ ∀ i, T ((p - sign k p) * X i) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [sign, aeval_C, algebraMap_eq, sub_self, zero_mul, ← map_add]
      exact ⟨⟨_, rfl, hc (c+c)⟩, fun _ => ⟨_, by change C (0 : k) = _; simp, hc 0⟩⟩
    | add p q hp hq =>
      obtain ⟨x,hx,ux⟩ := hp.1
      obtain ⟨y,hy,uy⟩ := hq.1
      constructor
      · refine ⟨x+y, ?_, ha _ _ ux uy⟩
        change x.val + y.val = _
        rw [hx, hy, map_add]; ring
      · intro i
        obtain ⟨z,hz,uz⟩ := hp.2 i
        obtain ⟨w,hw,uw⟩ := hq.2 i
        refine ⟨z+w, ?_, ha _ _ uz uw⟩
        change z.val + w.val = _
        rw [hz, hw, map_add]; ring
    | mul_X p j hp =>
      rw [map_mul, sign_X, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, ← sub_mul, ← add_mul]
      refine ⟨hp.2 j, fun i => ?_⟩
      obtain ⟨x,hx,ux⟩ := hp.1
      refine ⟨_, ?_, hm x j i ux⟩
      change x.val * (X j * X i) = _
      rw [hx, mul_assoc]
  obtain ⟨x,hx,ux⟩ := (aux (C (2 : k)⁻¹ * a.val)).1
  have ex : x = a := by
    apply Subtype.ext
    rw [hx, map_mul, fixed, show sign k (C (2 : k)⁻¹) = C (2 : k)⁻¹ by simp [sign],
      ← add_mul, ← map_add, ← two_mul, mul_inv_cancel₀ (by norm_num), map_one, one_mul]
  exact ex ▸ ux

lemma finiteType (k : Type u) [Field k] [CharZero k] : Algebra.FiniteType k (invRing k) := by
  classical
  let g : Fin 3 × Fin 3 → invRing k := fun p => quad k p.1 p.2
  refine ⟨⟨Finset.univ.image g, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro a _
  exact invariant_induction (fun x => x ∈ Algebra.adjoin k (Set.range g))
    (fun c => Subalgebra.algebraMap_mem _ c) (fun _ _ => add_mem)
    (fun x i j h => mul_mem h (Algebra.subset_adjoin ⟨(i,j),rfl⟩)) a

lemma finiteMap (k : Type u) [Field k] : Module.Finite (invRing k) (P k) := by
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨⟨fun p => ?_⟩, Algebra.FiniteType.of_restrictScalars_finiteType k _ _⟩
  induction p using MvPolynomial.induction_on with
  | C c => exact isIntegral_algebraMap (x := algebraMap k (invRing k) c)
  | add _ _ h g => exact h.add g
  | mul_X _ i h =>
    apply h.mul
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [pow_two]
    exact isIntegral_algebraMap (x := sq k i)

lemma normal_of_division {R S : Type u} [CommRing R] [CommRing S] [IsDomain R]
    [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
    (hi : Function.Injective (algebraMap R S))
    (hd : ∀ (x y : R) (z : S), y ≠ 0 → z * algebraMap R S y = algebraMap R S x →
      ∃ a : R, algebraMap R S a = z) : IsIntegrallyClosed R := by
  let K := FractionRing R
  let L := FractionRing S
  have hinj : Function.Injective (algebraMap R L) := (IsFractionRing.injective S L).comp hi
  let f : K →ₐ[R] L := IsFractionRing.liftAlgHom (g := Algebra.ofId R L) hinj
  apply (isIntegrallyClosed_iff K).mpr
  intro t ht
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral S (f t) from (ht.map f).tower_top)
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective R t
  have hy' := nonZeroDivisors.ne_zero hy
  have ht' := (div_eq_iff (mt IsFractionRing.to_map_eq_zero_iff.mp hy')).mp e
  have he : z * algebraMap R S y = algebraMap R S x := by
    apply IsFractionRing.injective S L
    rw [map_mul, hz, ← IsScalarTower.algebraMap_apply R S L,
      ← IsScalarTower.algebraMap_apply R S L, ← f.commutes, ← f.commutes x, ← map_mul, ← ht']
  obtain ⟨a,ha⟩ := hd x y z hy' he
  exact ⟨a, f.injective (by change f _ = f t; rw [f.commutes, ← hz, ← ha, ← IsScalarTower.algebraMap_apply])⟩

theorem finiteNormal : Specs.GeoVolumeTwo.SignQuotient.finiteNormal.{u} := by
  intro k _ _ _
  refine ⟨normal_of_division (S := P k) Subtype.val_injective ?_, finiteMap k, finiteType k⟩
  intro x y z hy e
  change z * y.val = x.val at e
  refine ⟨⟨z, show sign k z = z from ?_⟩, rfl⟩
  apply mul_right_cancel₀ (show y.val ≠ 0 from fun h => hy (Subtype.ext h))
  rw [e, ← fixed y, ← map_mul, e, fixed]

def aug (k : Type u) [Field k] : invRing k →ₐ[k] k :=
  (aeval (fun _ => (0 : k))).comp (invRing k).val

omit [CharZero k] in
@[simp] lemma aug_quad (i j : Fin 3) : aug k (quad k i j) = 0 := by
  change aeval (fun _ => (0 : k)) (X i * X j : P k) = 0
  simp

lemma origin_eq (k : Type u) [Field k] : origin k = RingHom.ker (aug k) := by
  ext a
  change constantCoeff a.val = 0 ↔ aeval (fun _ => (0 : k)) a.val = 0
  simp

lemma maximal (k : Type u) [Field k] : (origin k).IsMaximal := by
  rw [origin_eq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap k _ x, by simp⟩)

omit [CharZero k] in
lemma quad_rel (i j l : Fin 3) :
    quad k i j * quad k i l = sq k i * quad k j l := by
  apply Subtype.ext
  change X i * X j * (X i * X l) = X i * X i * (X j * X l : P k)
  ring

lemma cover (p : PrimeSpectrum (invRing k)) :
    p.asIdeal ≠ origin k ↔ ∃ i, sq k i ∉ p.asIdeal := by
  constructor
  · contrapose!
    intro h
    refine (maximal k).eq_of_le p.isPrime.ne_top ?_ |>.symm
    intro a ha
    have H := invariant_induction (fun x => x - algebraMap k _ (aug k x) ∈ p.asIdeal)
      (by intro c; simp)
      (by intro x y hx hy; rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy)
      (by
        intro x i j _
        rw [map_mul, aug_quad, mul_zero, map_zero, sub_zero]
        apply Ideal.mul_mem_left
        apply p.isPrime.mem_of_pow_mem 2
        rw [pow_two, quad_rel]
        exact Ideal.mul_mem_right _ _ (h i)) a
    rw [origin_eq, RingHom.mem_ker] at ha
    simpa [ha] using H
  · rintro ⟨i,hi⟩ e
    apply hi
    rw [e, origin_eq, RingHom.mem_ker]
    exact aug_quad _ _

section Root
open QuadraticAlgebra
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {a : R}

def rootLift (x : S) (hx : x ^ 2 = algebraMap R S a) :
    QuadraticAlgebra R a 0 →ₐ[R] S :=
  lift ⟨x, by simp [← pow_two, hx, Algebra.smul_def]⟩

@[simp] lemma rootLift_omega (x : S) (hx : x ^ 2 = algebraMap R S a) :
    rootLift x hx ω = x := by
  change (ω : QuadraticAlgebra R a 0).re • (1 : S) + (ω : QuadraticAlgebra R a 0).im • x = x
  simp

lemma quadratic_etale (ha : IsUnit a) (h2 : IsUnit (2 : R)) :
    Algebra.Etale R (QuadraticAlgebra R a 0) := by
  let p := Polynomial.X ^ 2 - Polynomial.C a
  let E : StandardEtalePair R :=
    ⟨p, Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0), p.derivative, 1, 0, 1, by simp⟩
  have h : E.X ^ 2 = algebraMap R E.Ring a := by
    simpa [E, p, sub_eq_zero] using E.hasMap_X.1
  let g := rootLift E.X h
  have hw : (ω : QuadraticAlgebra R a 0)^2 = algebraMap R _ a := by
    simp [omega_pow_two_eq_add, Algebra.smul_def]
  have hu := (show IsUnit (ω : QuadraticAlgebra R a 0) from
    (IsUnit.mul_iff.mp (show IsUnit ((ω : QuadraticAlgebra R a 0) * ω) by rw [← pow_two,hw]; exact ha.map _)).1)
  have hm : E.HasMap (ω : QuadraticAlgebra R a 0) := by
    refine ⟨by simp [E,p,hw], ?_⟩
    simpa [E,p,one_add_one_eq_two,Polynomial.derivative_X_pow] using (h2.map (algebraMap R (QuadraticAlgebra R a 0))).mul hu
  let f := E.lift _ hm
  have hf : f E.X = ω := E.lift_X _ _
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply QuadraticAlgebra.algHom_ext
    simp [g,hf]
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply StandardEtalePair.hom_ext
    simp [g,hf]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom f g hfg hgf)
end Root

lemma inv_ext {R : Type u} [CommRing R] [Algebra k R] {f g : invRing k →ₐ[k] R}
    (h : ∀ i j, f (quad k i j) = g (quad k i j)) : f = g := by
  apply AlgHom.ext
  exact invariant_induction (fun x => f x = g x) (by simp)
    (by intro x y hx hy; simp [hx,hy]) (by intro x i j hx; simp [hx,h])

section Chart
variable (i : Fin 3) {B : Type u} [CommRing B] [Algebra k B]
    {S : Type u} [CommRing S] [Algebra k S] [Algebra (P k) S] [IsScalarTower k (P k) S]
    [IsLocalization.Away (sq k i).val S]

lemma root_map (f : invRing k →ₐ[k] B) (t : B) (ht : t * t = f (sq k i)) (hu : IsUnit t) :
    ∃ g : S →ₐ[k] B, g (algebraMap (P k) S (X i)) = t ∧
      ∀ a : invRing k, g (algebraMap (P k) S a.val) = f a := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  let F : P k →ₐ[k] B := aeval fun j => b * f (quad k i j)
  have H (j : Fin 3) : t * F (X j) = f (quad k i j) := by
    simp [F, ← mul_assoc, hb]
  have Hi : F (X i) = t := hu.mul_left_cancel ((H i).trans ht.symm)
  have HE : F.comp (invRing k).val = f := by
    apply inv_ext
    intro j l
    change F (X j * X l) = _
    apply (hu.mul hu).mul_left_cancel
    rw [map_mul, mul_mul_mul_comm, H, H, ← map_mul, quad_rel, map_mul, ht]
  have hu' : IsUnit (F (sq k i).val) := by
    change IsUnit (F (X i * X i))
    rw [map_mul, Hi]
    exact hu.mul hu
  let g : S →ₐ[k] B := IsLocalization.Away.liftAlgHom _ hu'
  have hg (p : P k) : g (algebraMap (P k) S p) = F p :=
    IsLocalization.Away.lift_eq _ (g := F.toRingHom) hu' p
  exact ⟨g, (hg _).trans Hi, fun a => (hg _).trans (AlgHom.congr_fun HE a)⟩

omit [CharZero k] in
lemma root_ext {g h : S →ₐ[k] B}
    (e : g (algebraMap (P k) S (X i)) = h (algebraMap (P k) S (X i)))
    (H : ∀ j, g (algebraMap (P k) S (quad k i j).val) =
      h (algebraMap (P k) S (quad k i j).val)) : g = h := by
  have hu : IsUnit (algebraMap (P k) S (X i)) := by
    have he := IsLocalization.Away.algebraMap_isUnit (S := S) (sq k i).val
    change IsUnit (algebraMap (P k) S (X i * X i)) at he
    rw [map_mul] at he
    exact (IsUnit.mul_iff.mp he).1
  apply IsLocalization.algHom_ext (Submonoid.powers (sq k i).val)
  apply MvPolynomial.algHom_ext
  intro j
  apply (hu.map h).mul_left_cancel
  specialize H j
  change g (algebraMap (P k) S (X i * X j)) = h (algebraMap (P k) S (X i * X j)) at H
  rw [map_mul, map_mul, map_mul, e] at H
  exact H
end Chart

open QuadraticAlgebra in
set_option maxHeartbeats 800000 in
lemma chart_aux (i : Fin 3) {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    [Algebra (invRing k) R] [IsScalarTower k (invRing k) R]
    [Algebra (P k) S] [IsScalarTower k (P k) S]
    [IsLocalization.Away (sq k i) R] [IsLocalization.Away (sq k i).val S]
    (f : R →ₐ[k] S) (hf : ∀ a : invRing k, f (algebraMap _ R a) = algebraMap _ S a.val) :
    f.toRingHom.Etale ∧ (algebraMap (P k) S (X i))^2 = f (algebraMap _ R (sq k i)) ∧
    ∀ y : S, ∃! c : R × R, y = f c.1 + f c.2 * algebraMap (P k) S (X i) := by
  let : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let a := algebraMap (invRing k) R (sq k i)
  let x := algebraMap (P k) S (X i)
  have hx : x ^ 2 = algebraMap R S a := by
    change x ^ 2 = f _
    rw [hf, pow_two]
    exact (map_mul (algebraMap (P k) S) (X i) (X i)).symm
  have ha : IsUnit a := IsLocalization.Away.algebraMap_isUnit _
  let D := QuadraticAlgebra R a 0
  let F := rootLift x hx
  let A := IsScalarTower.toAlgHom k (invRing k) R
  let J := IsScalarTower.toAlgHom k R D
  have hw : (ω : D) * ω = J a := by
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]; rfl
  have hu : IsUnit (ω : D) := (IsUnit.mul_iff.mp (hw.symm ▸ ha.map J : IsUnit ((ω : D) * ω))).1
  obtain ⟨G,hG,hGA⟩ := root_map (S := S) i (J.comp A) ω hw hu
  have H : G.comp f = J := by
    apply IsLocalization.algHom_ext (Submonoid.powers (sq k i))
    apply AlgHom.ext
    intro b
    change G (f (algebraMap _ R b)) = _
    rw [hf]
    exact hGA b
  have H' (r : R) : G (algebraMap R S r) = algebraMap R D r := AlgHom.congr_fun H r
  let G' : S →ₐ[R] D := { G.toRingHom with commutes' := H' }
  have h1 : G'.comp F = AlgHom.id _ _ := by
    apply QuadraticAlgebra.algHom_ext
    rw [AlgHom.comp_apply, rootLift_omega]
    exact hG
  have h2 : (F.restrictScalars k).comp G = AlgHom.id _ _ := by
    apply root_ext i
    · change F (G x) = x
      rw [show G x = ω from hG, rootLift_omega]
    · intro j
      change F (G (algebraMap _ S (quad k i j).val)) = _
      rw [hGA]
      change F (algebraMap R D (algebraMap _ R (quad k i j))) = _
      rw [F.commutes]
      exact hf _
  have h3 : F.comp G' = AlgHom.id _ _ := AlgHom.ext fun y => AlgHom.congr_fun h2 y
  let e := AlgEquiv.ofAlgHom F G' h3 h1
  have ht : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : k) ≠ 0 by norm_num)).map (algebraMap k R)
  have := quadratic_etale ha ht
  refine ⟨Algebra.Etale.of_equiv e, hx, ?_⟩
  have E (b c : R) : e ⟨b,c⟩ = f b + f c * x := by
    change b • (1 : S) + c • x = _
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  intro y
  obtain ⟨⟨b,c⟩,rfl⟩ := e.surjective y
  refine ⟨(b,c), E b c, ?_⟩
  rintro ⟨d,l⟩ h
  have he := e.injective (h.trans (E d l).symm)
  cases he
  rfl

theorem charts : Specs.GeoVolumeTwo.SignQuotient.charts.{u} := by
  intro k _ _ _
  refine ⟨fun i => ?_, cover⟩
  have : IsLocalization.Away ((invRing k).val (sq k i)) (Localization.Away (sq k i).val) := by
    change IsLocalization.Away (sq k i).val _
    infer_instance
  let f := IsLocalization.Away.mapₐ (Localization.Away (sq k i))
    (Localization.Away (sq k i).val) (invRing k).val (sq k i)
  refine chart_aux (R := Localization.Away (sq k i)) (S := Localization.Away (sq k i).val) (k := k) i f ?_
  intro a
  simp only [f, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- Substitution of a vector times a formal square root descends to the base ring. -/
lemma rank_one {R : Type u} [CommRing R] [Algebra k R] (t : R) (v : Fin 3 → R) :
    ∃ f : invRing k →ₐ[k] R, ∀ i j, f (quad k i j) = t * v i * v j := by
  let F : invRing k →ₐ[k] (QuadraticAlgebra R t 0) := (aeval (fun i => (⟨0,v i⟩ : (QuadraticAlgebra R t 0)))).comp (invRing k).val
  have H (i j : Fin 3) : F (quad k i j) = (⟨t * v i * v j,0⟩ : (QuadraticAlgebra R t 0)) := by
    change aeval (fun i => (⟨0,v i⟩ : (QuadraticAlgebra R t 0))) (X i * X j : P k) = _
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have Z (a : invRing k) : (F a).im = 0 := by
    refine invariant_induction (fun x => (F x).im = 0) ?_ ?_ ?_ a
    · intro c
      rw [F.commutes]
      rfl
    · intro x y hx hy
      simp [hx,hy]
    · intro x i j hx
      simp [H,hx]
  let g : invRing k →ₐ[k] R :=
    { toFun := fun x => (F x).re
      map_zero' := by simp
      map_one' := by rw [map_one]; rfl
      map_add' := by intros; simp
      map_mul' := by intros; simp [Z]
      commutes' := by intro c; rw [F.commutes]; rfl }
  exact ⟨g, fun i j => congrArg QuadraticAlgebra.re (H i j)⟩

lemma smooth_chart (k : Type u) [Field k] [CharZero k] (i : Fin 3) :
    Algebra.FormallySmooth k (Localization.Away (sq k i)) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let L := Localization.Away (sq k i)
  let A := IsScalarTower.toAlgHom k (invRing k) L
  let π := Ideal.Quotient.mkₐ k I
  let F := f.comp A
  have hu : IsUnit (F (sq k i)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := L) (sq k i)).map f
  choose v hv using fun j => Ideal.Quotient.mkₐ_surjective k I (F (quad k i j))
  have u : IsUnit (v i) := (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
    (show IsUnit (π (v i)) by rw [show π (v i) = _ from hv i]; exact hu)
  obtain ⟨t,ht⟩ := u.exists_right_inv
  obtain ⟨g,hg⟩ := rank_one (k := k) t v
  have hgu : IsUnit (g (sq k i)) := by
    rw [sq, hg, mul_comm t, ht, one_mul]
    exact u
  let G : L →ₐ[k] B := IsLocalization.Away.liftAlgHom _ hgu
  refine ⟨G, ?_⟩
  apply IsLocalization.algHom_ext (Submonoid.powers (sq k i))
  apply inv_ext
  intro j l
  have e (a : invRing k) : G (A a) = g a :=
    IsLocalization.Away.lift_eq _ (g := g.toRingHom) hgu a
  change π (G (A (quad k j l))) = F (quad k j l)
  change ∀ j, π (v j) = _ at hv
  rw [e, hg, mul_assoc, map_mul, map_mul, hv, hv, ← map_mul, quad_rel, map_mul,
    ← mul_assoc, show F (sq k i) = π (v i) from (hv i).symm, ← map_mul, mul_comm t, ht, map_one, one_mul]


lemma tangent (v : Fin 3 → k) :
    ∃ D : invRing k →ₗ[k] k,
      (∀ a b, D (a*b) = aug k a * D b + aug k b * D a) ∧
      ∀ i j, D (quad k i j) = v i * v j := by
  obtain ⟨F,hF⟩ := rank_one (k := k) (⟨0,1⟩ : QuadraticAlgebra k 0 0)
    (fun i => ⟨v i,0⟩)
  have H (i j) : F (quad k i j) = ⟨0,v i * v j⟩ := by
    rw [hF]
    ext <;> simp
  have e (a) : (F a).re = aug k a := by
    refine invariant_induction (fun x => (F x).re = aug k x) ?_ ?_ ?_ a
    · intro c
      rw [F.commutes, (aug k).commutes]
      rfl
    · intro x y hx hy
      simp [hx,hy]
    · intro x i j _
      simp [H]
  let D : invRing k →ₗ[k] k :=
    { toFun := fun x => (F x).im
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨D, ?_, fun i j => congrArg QuadraticAlgebra.im (H i j)⟩
  intro x y
  change (F (x*y)).im = aug k x * (F y).im + aug k y * (F x).im
  simp [e, mul_comm]

/-- Projectivity of differentials would lift the first axis tangent to a ring-valued
    derivation. The second axis tangent then detects a contradiction in a minor. -/
lemma not_smooth (k : Type u) [Field k] [CharZero k] :
    ¬ Algebra.FormallySmooth k (invRing k) := by
  intro h
  obtain ⟨D,hD,d⟩ := tangent ![(1 : k),0,0]
  obtain ⟨T,hT,t⟩ := tangent ![(0 : k),1,0]
  let : Algebra (invRing k) k := (aug k).toRingHom.toAlgebra
  have : IsScalarTower k (invRing k) k :=
    IsScalarTower.of_algebraMap_eq fun c => ((aug k).commutes c).symm
  let δ : Derivation k (invRing k) k :=
    { D with
      map_one_eq_zero' := by
        have e := hD 1 1
        simp at e
        exact e
      leibniz' := hD }
  let π : invRing k →ₗ[invRing k] k := Algebra.linearMap _ _
  obtain ⟨L,hL⟩ := Module.projective_lifting_property π δ.liftKaehlerDifferential
    (fun c => ⟨algebraMap k _ c, (aug k).commutes c⟩)
  let U := KaehlerDifferential.D k (invRing k)
  have E (x : invRing k) : aug k (L (U x)) = D x := by
    change (π.comp L) (U x) = δ x
    rw [hL]
    exact δ.liftKaehlerDifferential_comp_D x
  have rel := congrArg (fun x => T (L (U x))) (quad_rel (k := k) 0 1 1)
  simp only [sq, Derivation.leibniz, map_add, map_smul, smul_eq_mul, hT, aug_quad, E, t, d] at rel
  simp at rel

lemma smooth_iff (p : PrimeSpectrum (invRing k)) :
    Algebra.IsSmoothAt k p.asIdeal ↔ p.asIdeal ≠ origin k := by
  have : Algebra.FinitePresentation k (invRing k) :=
    Algebra.FinitePresentation.of_finiteType.mp (finiteType k)
  have H (q : PrimeSpectrum (invRing k)) (hq : q.asIdeal ≠ origin k) :
      q ∈ Algebra.smoothLocus k (invRing k) := by
    obtain ⟨i,hi⟩ := (cover q).mp hq
    exact (Algebra.basicOpen_subset_smoothLocus_iff (f := sq k i)).mpr (smooth_chart k i) hi
  refine ⟨fun hp e => not_smooth k (Algebra.smoothLocus_eq_univ_iff.mp ?_), H p⟩
  apply Set.eq_univ_of_forall
  intro q
  by_cases h : q.asIdeal = origin k
  · have eq : q = p := PrimeSpectrum.ext (h.trans e.symm)
    exact eq.symm ▸ (show p ∈ Algebra.smoothLocus k (invRing k) from hp)
  exact H q h

def qvec (k : Type u) [Field k] [CharZero k] (i j : Fin 3) : origin k :=
  ⟨quad k i j, by rw [origin_eq, RingHom.mem_ker, aug_quad]⟩

def ij : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]

def six (k : Type u) [Field k] [CharZero k] (n : Fin 6) : origin k :=
  qvec k (ij n).1 (ij n).2

def cot (k : Type u) [Field k] : origin k →ₗ[k] (origin k).Cotangent :=
  (origin k).toCotangent.restrictScalars k

omit [CharZero k] in
lemma mem_origin (x : invRing k) : x ∈ origin k ↔ aug k x = 0 := by
  rw [origin_eq, RingHom.mem_ker]

lemma tangent_zero (D : invRing k →ₗ[k] k)
    (hd : ∀ a b, D (a*b) = aug k a * D b + aug k b * D a)
    (x : origin k) (hx : cot k x = 0) : D x.val = 0 := by
  have h := ((origin k).toCotangent_eq_zero x).mp hx
  rw [pow_two] at h
  change x.val ∈ origin k • (origin k : Submodule (invRing k) (invRing k)) at h
  refine Submodule.smul_induction_on (p := fun a => D a = 0) h ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, hd, (mem_origin a).mp ha, (mem_origin b).mp hb]
    simp
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

/-- Test the six quadratics on the three coordinate vectors and their pairwise sums. -/
lemma six_independent (k : Type u) [Field k] [CharZero k] :
    LinearIndependent k (fun n => cot k (six k n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have H (v : Fin 3 → k) : ∑ n, c n * (v (ij n).1 * v (ij n).2) = 0 := by
    obtain ⟨D,hD,d⟩ := tangent v
    have h : cot k (∑ n, c n • six k n) = 0 := by simpa only [map_sum,map_smul] using hc
    have e := tangent_zero D hD _ h
    let s := (origin k).subtype.restrictScalars k
    change D (s (∑ n, c n • six k n)) = 0 at e
    have hs (n) : s (six k n) = quad k (ij n).1 (ij n).2 := rfl
    simpa only [map_sum, map_smul, hs, d, smul_eq_mul] using e
  have a := H ![1,0,0]
  have b := H ![0,1,0]
  have c' := H ![0,0,1]
  have d := H ![1,1,0]
  have e := H ![1,0,1]
  have f := H ![0,1,1]
  simp [Fin.sum_univ_succ,ij] at a b c'
  simp [Fin.sum_univ_succ,ij,a,b,c'] at d e f
  intro n
  fin_cases n <;> assumption

def center (k : Type u) [Field k] [CharZero k] (x : invRing k) : origin k :=
  ⟨x - algebraMap k _ (aug k x), (mem_origin _).mpr (by simp)⟩

lemma six_span (k : Type u) [Field k] [CharZero k] :
    ⊤ ≤ Submodule.span k (Set.range fun n => cot k (six k n)) := by
  let M := Submodule.span k (Set.range fun n => cot k (six k n))
  have H (n) : cot k (six k n) ∈ M := Submodule.subset_span ⟨n,rfl⟩
  have hq (i j : Fin 3) : cot k (qvec k i j) ∈ M := by
    have swap (a b : Fin 3) : qvec k a b = qvec k b a :=
      Subtype.ext (Subtype.ext (mul_comm _ _))
    fin_cases i <;> fin_cases j
    · exact H 0
    · exact H 3
    · exact H 4
    · rw [swap]; exact H 3
    · exact H 1
    · exact H 5
    · rw [swap]; exact H 4
    · rw [swap]; exact H 5
    · exact H 2
  have hc (x : invRing k) : cot k (center k x) ∈ M := by
    refine invariant_induction (fun a => cot k (center k a) ∈ M) ?_ ?_ ?_ x
    · intro c
      rw [show center k (algebraMap k _ c) = 0 by
        apply Subtype.ext
        simp [center], map_zero]
      exact M.zero_mem
    · intro a b ha hb
      have eq : center k (a+b) = center k a + center k b := by
        apply Subtype.ext
        simp [center,add_sub_add_comm]
      rw [eq, map_add]
      exact M.add_mem ha hb
    · intro a i j _
      have eq : cot k (center k (a * quad k i j)) = cot k (aug k a • qvec k i j) := by
        apply (origin k).toCotangent_eq.mpr
        rw [pow_two]
        have h := Ideal.mul_mem_mul (center k a).property (qvec k i j).property
        simpa [center, qvec, sub_mul, Algebra.smul_def] using h
      rw [eq, map_smul]
      exact M.smul_mem _ (hq i j)
  intro y _
  obtain ⟨x,rfl⟩ := (origin k).toCotangent_surjective y
  have e : center k x.val = x := by
    apply Subtype.ext
    simp [center, (mem_origin x.val).mp x.property]
  exact e ▸ hc x.val

theorem singularity : Specs.GeoVolumeTwo.SignQuotient.singularity.{u} := by
  intro k _ _ _
  refine ⟨maximal k, ?_, smooth_iff⟩
  let b := Module.Basis.mk (six_independent k) (six_span k)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end GeoVolumeTwo.SignQuotient
