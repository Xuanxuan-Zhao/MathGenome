import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortCubicUnit
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Tactic.LinearCombination

universe u
namespace GeoVolumeTwo.ShortCubicUnit

private lemma commonRoot {K : Type u} [Field K] (a b : K) (six : (6 : K) ≠ 0)
    (hd : 4*a^3 + 27*b^2 = 0) :
    ∃ r : K, r^3 + a*r + b = 0 ∧ 3*r^2 + a = 0 := by
  have h23 : (2 : K)*3 ≠ 0 := by norm_num; exact six
  obtain ⟨h2,h3⟩ := mul_ne_zero_iff.mp h23
  by_cases ha : a = 0
  · subst a
    have hb : b^2 = 0 := (mul_eq_zero.mp
      (show (3:K)^3*b^2 = 0 by linear_combination hd)).resolve_left (pow_ne_zero _ h3)
    have : b = 0 := (pow_eq_zero_iff (n := 2) (by decide)).mp hb
    exact ⟨0, by simp [this], by simp⟩
  let r := -3*b/(2*a)
  have hr : r*(2*a) = -3*b := div_mul_cancel₀ _ (mul_ne_zero h2 ha)
  refine ⟨r, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero h2 ha))
    calc
      _ = (r*(2*a))^3 + a*(r*(2*a))*(2*a)^2 + b*(2*a)^3 := by ring
      _ = _ := by rw [hr]; linear_combination -b * hd
  · apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h2 ha))
    calc
      _ = 3*(r*(2*a))^2 + a*(2*a)^2 := by ring
      _ = _ := by rw [hr]; linear_combination hd

private lemma obstruction {B : Type u} [CommRing B] (a b r t c d : B)
    (h : r^3 + a*r + b = 0) (h' : 3*r^2 + a = 0) (ht : t^3 = 0)
    (he : (t + t^2*d)^2 = (r + t^2*c)^3 + a*(r + t^2*c) + b) :
    t^2 = 0 := by
  linear_combination he + h + t^2*c*h' +
    (3*r*t*c^2 + t^3*c^3 - 2*d - t*d^2)*ht

open Polynomial in
private lemma thickening (K : Type u) [Field K] :
    ∃ (B : Type u) (_ : CommRing B) (_ : K →+* B) (t : B), t^3 = 0 ∧ t^2 ≠ 0 := by
  let J : Ideal K[X] := Ideal.span {X^3}
  let q := Ideal.Quotient.mk J
  refine ⟨K[X] ⧸ J, inferInstance, q.comp C, q X, ?_, ?_⟩
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · rw [← map_pow]
    intro e
    have hd : (X : K[X])^3 ∣ X^2 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
    simpa using X_pow_dvd_iff.mp hd 2 (by decide)

variable {R S : Type u} [CommRing R] [CommRing S]

private lemma liftPoint (f : R →+* S) (hf : f.Smooth)
    {B : Type u} [CommRing B] (g : R →+* B) (I : Ideal B) (hi : IsNilpotent I)
    (φ : S →+* B ⧸ I) (e : φ.comp f = (Ideal.Quotient.mk I).comp g) :
    ∃ ψ : S →+* B, ψ.comp f = g ∧ ∀ z, Ideal.Quotient.mk I (ψ z) = φ z := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Algebra.FormallySmooth R S := hf.formallySmooth.toAlgebra
  let p : S →ₐ[R] B ⧸ I :=
    { φ with commutes' := fun z => DFunLike.congr_fun e z }
  let l := Algebra.FormallySmooth.lift I hi p
  exact ⟨l.toRingHom, RingHom.ext (fun z => l.commutes z),
    fun z => Algebra.FormallySmooth.mk_lift I hi p z⟩

/-- Smoothness of an affine chart realizing every solution of the short
Weierstrass equation forces its discriminant factor to be invertible. -/
theorem discriminant_isUnit (a b : R) (six : IsUnit (6 : R))
    (f : R →+* S) (hf : f.Smooth) (x y : S) (eqn : y^2 = x^3 + f a * x + f b)
    (points : ∀ (T : Type u) [CommRing T] (h : R →+* T) (X Y : T),
      Y^2 = X^3 + h a * X + h b →
      ∃ φ : S →+* T, φ.comp f = h ∧ φ x = X ∧ φ y = Y) :
    IsUnit (4*a^3 + 27*b^2) := by
  by_contra hn
  obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  let := Ideal.Quotient.field M
  let k := Ideal.Quotient.mk M
  have hk : (6 : R ⧸ M) ≠ 0 := by simpa only [map_ofNat] using (six.map k).ne_zero
  have hd : k (4*a^3 + 27*b^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simp only [map_add, map_mul, map_pow, map_ofNat] at hd
  obtain ⟨r, hr, dr⟩ := commonRoot (k a) (k b) hk hd
  obtain ⟨B, inst, j, t, ht, nt⟩ := thickening (R ⧸ M)
  let g := j.comp k
  have root : (j r)^3 + g a * j r + g b = 0 := by
    simpa only [g, RingHom.comp_apply, map_add, map_mul, map_pow, map_zero] using
      congrArg j hr
  have deriv : 3*(j r)^2 + g a = 0 := by
    simpa only [g, RingHom.comp_apply, map_add, map_mul, map_pow, map_zero, map_ofNat] using
      congrArg j dr
  let I : Ideal B := Ideal.span {t^2}
  let q := Ideal.Quotient.mk I
  have hi : IsNilpotent I := by
    refine ⟨2, ?_⟩
    have h4 : (t^2)^2 = 0 := by linear_combination t*ht
    rw [show I = Ideal.span {t^2} from rfl, Ideal.span_singleton_pow, h4,
      Ideal.span_singleton_eq_bot.mpr rfl]
    rfl
  have qt : (q t)^2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨φ, e, ex, ey⟩ := points (B ⧸ I) (q.comp g) (q (j r)) (q t) (by
    rw [qt]
    simpa only [RingHom.comp_apply, map_add, map_mul, map_pow, map_zero] using
      congrArg q root.symm)
  obtain ⟨ψ, hψ, lift⟩ := liftPoint f hf g I hi φ e
  have correction (z : S) (u : B) (hz : φ z = q u) : ∃ c, ψ z = u + t^2*c := by
    have mem : ψ z - u ∈ I := Ideal.Quotient.eq.mp ((lift z).trans hz)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp mem
    exact ⟨c, by rw [← hc]; ring⟩
  obtain ⟨c, hc⟩ := correction x (j r) ex
  obtain ⟨d, hd'⟩ := correction y t ey
  apply nt
  apply obstruction (g a) (g b) (j r) t c d root deriv ht
  have compat (z : R) : ψ (f z) = g z := DFunLike.congr_fun hψ z
  simpa only [map_add, map_mul, map_pow, compat, hc, hd'] using congrArg ψ eqn

end GeoVolumeTwo.ShortCubicUnit
