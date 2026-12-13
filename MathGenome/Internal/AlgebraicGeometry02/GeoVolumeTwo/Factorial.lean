import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Factorial
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceLocalFactoriality

open AdvCommAlg.Normality
universe u v
namespace GeoVolumeTwo.Factorial

theorem factorial (R : Type u) [CommRing R] [IsRegularLocalRing R] (hd : ringKrullDim R ≤ 2) :
    IsDomain R ∧ UniqueFactorizationMonoid R :=
  SchemeFoundations.regularLocal_factorial_of_dim_le_two R hd

theorem principal (R : Type u) [CommRing R] [IsRegularLocalRing R] (hd : ringKrullDim R ≤ 2)
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) : p.IsPrincipal := by
  obtain ⟨hD,hU⟩ := factorial R hd
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp

private abbrev DivPrime (R : Type u) [CommRing R] :=
  {p : PrimeSpectrum R // p.asIdeal.height = 1}

variable {R : Type u} [CommRing R] [IsDomain R]
  (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
  (g : DivPrime R → R) (hg : ∀ p, p.val.asIdeal = Ideal.span {g p})

include hg in
private theorem gen_ne (p : DivPrime R) : algebraMap R K (g p) ≠ 0 := by
  apply IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  exact Ideal.ne_bot_of_height_eq_one p.property (by rw [hg, h, Ideal.span_singleton_eq_bot.mpr rfl])

include hg in
private theorem expand [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (z : K) (hz : z ≠ 0) :
    ∃ (d : DivPrime R →₀ ℤ) (a : Rˣ),
      z = algebraMap R K (a : R) * d.prod (fun p n => algebraMap R K (g p) ^ n) := by
  let f := fun (p : DivPrime R) (n : ℤ) => algebraMap R K (g p) ^ n
  have add (d e : DivPrime R →₀ ℤ) : (d + e).prod f = d.prod f * e.prod f :=
    Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun p => zpow_add₀ (gen_ne K g hg p))
  have integral (x : R) : x ≠ 0 → ∃ (d : DivPrime R →₀ ℤ) (a : Rˣ),
      algebraMap R K x = algebraMap R K (a : R) * d.prod f := by
    induction x using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx => exact fun _ => ⟨0, hx.unit, by simp⟩
    | h₃ x y hx hy ih =>
      intro _
      obtain ⟨d,a,ha⟩ := ih hx
      let p : DivPrime R := ⟨⟨Ideal.span {y}, (Ideal.span_singleton_prime hy.ne_zero).mpr hy⟩,
        Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr hy.ne_zero) hy.not_isUnit⟩
      obtain ⟨b,hb⟩ := Ideal.span_singleton_eq_span_singleton.mp
        (show Ideal.span {g p} = Ideal.span {y} from (hg p).symm)
      refine ⟨Finsupp.single p 1 + d, b * a, ?_⟩
      rw [add, Finsupp.prod_single_index (by simp [f]), map_mul, ha, ← hb,
        map_mul, Units.val_mul, map_mul]
      simp only [f, zpow_one]
      ring
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z
  obtain ⟨d,a,ha⟩ := integral x (by rintro rfl; simp at hz)
  obtain ⟨e,b,hb⟩ := integral y (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  refine ⟨d + -e, a * b⁻¹, ?_⟩
  change _ = _ * (d + -e).prod f
  have hinv : (-e).prod f = (e.prod f)⁻¹ := by
    rw [Finsupp.prod_neg_index (by simp [f])]
    simp [Finsupp.prod, f, Finset.prod_inv_distrib]
  rw [add, hinv, ha, hb, Units.val_mul, map_mul, map_units_inv, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem exponent_unique {S : Type u} [CommRing S]
    {L : Type v} [Field L] (i : S →+* L) (hi : Function.Injective i)
    (t : S) (ht : ¬ IsUnit t) (h0 : i t ≠ 0)
    (a b : Sˣ) (m n : ℤ) (h : i a * i t ^ m = i b * i t ^ n) : m = n := by
  have bound (c d : Sˣ) (j k : ℤ) (e : i c * i t ^ j = i d * i t ^ k) : j ≤ k := by
    by_contra! hlt
    have hp : 0 < j - k := sub_pos.mpr hlt
    have he : (c : S) * t ^ (j - k).toNat = d := by
      apply hi
      rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hp.le,
        zpow_sub₀ h0, ← mul_div_assoc, div_eq_iff (zpow_ne_zero _ h0)]
      exact e
    exact ht (isUnit_of_dvd_unit
      ((dvd_pow_self t (show (j-k).toNat ≠ 0 by omega)).trans (dvd_mul_left _ (c : S)))
      (he.symm ▸ d.isUnit : IsUnit ((c : S) * t ^ (j-k).toNat)))
  exact le_antisymm (bound a b m n h) (bound b a n m h.symm)

include hg in
private theorem local_form [IsNoetherianRing R] (d : DivPrime R →₀ ℤ) (a : Rˣ)
    (p : DivPrime R) :
    ∃ b : (Localization.AtPrime p.val.asIdeal)ˣ,
      algebraMap R K (a : R) * d.prod (fun q n => algebraMap R K (g q) ^ n) =
        atPrimeToFractionField R K p.val b * algebraMap R K (g p) ^ d p := by
  classical
  let S := Localization.AtPrime p.val.asIdeal
  let i := atPrimeToFractionField R K p.val
  let f := fun q => algebraMap R K (g q) ^ d q
  have rest (s : Finset (DivPrime R)) (hs : p ∉ s) :
      ∃ u : Sˣ, i u = ∏ q ∈ s, f q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert q s hq ih =>
      have hpq : p ≠ q := fun e => hs (Finset.mem_insert.mpr (.inl e))
      have hps : p ∉ s := fun h => hs (Finset.mem_insert.mpr (.inr h))
      obtain ⟨u,hu⟩ := ih hps
      have hunit : IsUnit (algebraMap R S (g q)) := by
        apply (IsLocalization.AtPrime.isUnit_to_map_iff S p.val.asIdeal _).mpr
        intro hmem
        apply hpq
        apply Subtype.ext
        apply PrimeSpectrum.ext
        symm
        apply Ideal.eq_of_le_of_height_le
        · rw [hg, Ideal.span_singleton_le_iff_mem]
          exact hmem
        · rw [p.property, q.property]
      obtain ⟨w,hw⟩ := hunit
      refine ⟨w ^ d q * u, ?_⟩
      rw [Finset.prod_insert hq, Units.val_mul, map_mul, hu]
      congr 1
      change ((Units.map i.toMonoidHom) (w ^ d q) : Kˣ).val = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      change i (w : S) ^ d q = _
      rw [hw]
      exact congrArg (fun x : K => x ^ d q) (atPrimeToFractionField_algebraMap R K p.val (g q))
  obtain ⟨u,hu⟩ := rest (d.support.erase p) (Finset.notMem_erase _ _)
  have split : d.prod (fun q n => algebraMap R K (g q) ^ n) = f p * i u := by
    rw [hu]
    by_cases h : p ∈ d.support
    · exact (Finset.mul_prod_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h]
      have he : d p = 0 := by simpa using h
      simp [Finsupp.prod, f, he]
  refine ⟨Units.map (algebraMap R S).toMonoidHom a * u, ?_⟩
  rw [split, Units.val_mul, map_mul]
  change _ = i (algebraMap R S (a : R)) * i u * f p
  rw [show i (algebraMap R S (a : R)) = _ from atPrimeToFractionField_algebraMap R K p.val (a : R)]
  ring

theorem factorByOrders (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R ≤ 2) [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (g : {p : PrimeSpectrum R // p.asIdeal.height = 1} → R)
    (hg : ∀ p, p.val.asIdeal = Ideal.span {g p}) (z : K) (hz : z ≠ 0) :
    ∃ (d : {p : PrimeSpectrum R // p.asIdeal.height = 1} →₀ ℤ) (a : Rˣ),
      z = algebraMap R K (a : R) * d.prod (fun p n => algebraMap R K (g p) ^ n) ∧
      ∀ p, ∀ n : ℤ, d p = n ↔
        ∃ b : (Localization.AtPrime p.val.asIdeal)ˣ,
          z = atPrimeToFractionField R K p.val b * algebraMap R K (g p) ^ n := by
  let := (factorial R hd).2
  obtain ⟨d,a,ha⟩ := expand K g hg z hz
  refine ⟨d,a,ha,fun p n => ?_⟩
  obtain ⟨b,hb⟩ := local_form K g hg d a p
  constructor
  · rintro rfl
    exact ⟨b, ha.trans hb⟩
  · rintro ⟨c,hc⟩
    apply exponent_unique (atPrimeToFractionField R K p.val)
      (atPrimeToFractionField_injective R K p.val)
      (algebraMap R (Localization.AtPrime p.val.asIdeal) (g p)) _ _ b c
    · rw [atPrimeToFractionField_algebraMap]
      exact (ha.trans hb).symm.trans hc
    · rw [IsLocalization.AtPrime.isUnit_to_map_iff _ p.val.asIdeal]
      exact fun h => h (show g p ∈ p.val.asIdeal by rw [hg]; exact Ideal.subset_span (by simp))
    · rw [atPrimeToFractionField_algebraMap]
      exact gen_ne K g hg p

end GeoVolumeTwo.Factorial
