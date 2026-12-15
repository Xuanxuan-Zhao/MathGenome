import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFields

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators

namespace OrdinaryV89.ApFields

open Specs.OrdinaryV89.ApFields

theorem polynomialDivision : PolynomialDivision := by
  intro K _ f g hg
  refine ⟨(f / g, f % g), ⟨(EuclideanDomain.div_add_mod f g).symm, degree_mod_lt f hg⟩, ?_⟩
  rintro ⟨q, r⟩ ⟨heq, hdeg⟩
  change f = g * q + r at heq
  change r.degree < g.degree at hdeg
  have hrem : f % g = r := by
    have hd : g ∣ f - r := ⟨q, by rw [heq, add_sub_cancel_right]⟩
    exact (Polynomial.mod_eq_of_dvd_sub hd).trans ((mod_eq_self_iff hg).2 hdeg)
  have hquot : q = f / g := by
    apply mul_left_cancel₀ hg
    apply add_right_cancel (b := r)
    rw [← heq, ← hrem, EuclideanDomain.div_add_mod]
  exact Prod.ext hquot hrem.symm

theorem polynomialBezout : PolynomialBezout := by
  classical
  intro K _ f g
  refine ⟨EuclideanDomain.gcd f g, EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g,
    ?_, EuclideanDomain.gcd_dvd_left f g, EuclideanDomain.gcd_dvd_right f g,
    fun _ hf hg => EuclideanDomain.dvd_gcd hf hg⟩
  simpa only [mul_comm] using EuclideanDomain.gcd_eq_gcd_ab f g

theorem monicFactorization : MonicFactorization := by
  classical
  intro K _ f hf
  refine ⟨normalizedFactors f, ⟨?_, ?_⟩, ?_⟩
  · simpa [hf.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors f
  · intro g hg
    obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).1 hg
    exact ⟨hm, hi⟩
  · intro s hs
    have h := normalizedFactors_prod_eq s (fun g hg => (hs.2 g hg).2)
    rw [hs.1] at h
    have hmap : s.map normalize = s := by
      calc
        s.map normalize = s.map id := Multiset.map_congr rfl fun g hg =>
          (normalize_eq_self_iff_monic (hs.2 g hg).1.ne_zero).2 (hs.2 g hg).1
        _ = s := Multiset.map_id' s
    exact hmap.symm.trans h.symm

theorem polynomialCRT : PolynomialCRT := by
  classical
  intro K _ ι _ f hf
  let I : ι → Ideal K[X] := fun i => Ideal.span {f i}
  have hI : Pairwise (fun i j => IsCoprime (I i) (I j)) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff (f i) (f j)).2 (hf hij)
  have hprod : Ideal.span {∏ i, f i} = ⨅ i, I i := by
    rw [← Ideal.prod_span_singleton]
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
      (fun i _ j _ hij => hI hij)
  refine ⟨(Ideal.quotEquivOfEq hprod).trans (Ideal.quotientInfRingEquivPiQuotient I hI), ?_⟩
  intro g i
  simp [I]

theorem irreducibleQuotient : IrreducibleQuotient := by
  intro K _ f hf
  let : Fact (Irreducible f) := ⟨hf⟩
  exact ⟨Field.toIsField (AdjoinRoot f), (AdjoinRoot.aeval_eq (f := f) f).trans (AdjoinRoot.mk_self (f := f))⟩

theorem finiteSplittingField : FiniteSplittingField := by
  intro K _ f
  exact ⟨inferInstance, inferInstance⟩

theorem commonFiniteSplittingField : CommonFiniteSplittingField := by
  classical
  intro K _ ι _ f hf
  let g := ∏ i, f i
  change Module.Finite K g.SplittingField ∧ IsSplittingField K g.SplittingField g ∧ _
  refine ⟨inferInstance, inferInstance, ?_⟩
  change ∀ i, ((f i).map (algebraMap K g.SplittingField)).Splits
  intro i
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  have hdiv : f i ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  exact (SplittingField.splits g).of_dvd (Polynomial.map_ne_zero hg)
    (map_dvd (Polynomial.mapRingHom (algebraMap K g.SplittingField)) hdiv)

theorem addPowCharacteristic : AddPowCharacteristic := by
  intro K _ p _ _ x y
  exact add_pow_char x y p

theorem finiteFieldRoots : FiniteFieldRoots := by
  intro p n hp hn
  let f : (ZMod p)[X] := X ^ (p ^ n) - X
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn
  have hcast : ((p ^ n : ℕ) : (ZMod p)[X]) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p)[X] p (p ^ n)).2 hdvd
  refine ⟨?_, galois_poly_separable p _ hdvd, ?_, GaloisField.card p n hn⟩
  · change f.derivative = -1
    dsimp only [f]
    rw [derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast, hcast, zero_mul, zero_sub]
  · change f.rootSet (GaloisField p n) = Set.univ
    rw [Set.eq_univ_iff_forall]
    intro x
    have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp.out.one_lt
    rw [mem_rootSet_of_ne hf]
    simp only [f, map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    let := Fintype.ofFinite (GaloisField p n)
    rw [← GaloisField.card p n hn, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x

theorem finiteFieldFrobenius : FiniteFieldFrobenius := by
  intro p n hp _
  let F := GaloisField p n
  let e : F ≃+* F := frobeniusEquiv F p
  have he (a : ZMod p) : e (algebraMap (ZMod p) F a) = algebraMap (ZMod p) F a := by
    change (algebraMap (ZMod p) F a) ^ p = algebraMap (ZMod p) F a
    rw [← map_pow, ZMod.pow_card]
  refine ⟨AlgEquiv.ofRingEquiv he, fun _ => rfl, fun x => ?_⟩
  change x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) F a = x
  constructor
  · intro hx
    have hmem : x ∈ (⊥ : Subfield F) := (Subfield.mem_bot_iff_pow_eq_self F p).2 hx
    obtain ⟨a, ha⟩ := (mem_bot_iff_intCast p F).1 hmem
    exact ⟨a, by simpa only [map_intCast] using ha⟩
  · rintro ⟨a, rfl⟩
    exact he a

end OrdinaryV89.ApFields
