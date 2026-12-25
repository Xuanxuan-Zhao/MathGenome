import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02_Fixed
import Mathlib.LinearAlgebra.Dimension.Finite

open Polynomial PrincipalIdealRing

namespace JointGeometry.Berlekamp

variable {K : Type*} [Field K]

theorem mem_factors {f g : K[X]} (hf : f.Monic) :
    g ∈ factors f ↔ Irreducible g ∧ g.Monic ∧ g ∣ f := by
  classical
  rw [factors, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf.ne_zero]

private theorem prod_factors {f : K[X]} (hf : f.Monic) (hs : Squarefree f) :
    ∏ g ∈ factors f, g = f := by
  classical
  have hn := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
    hf.ne_zero).mp hs
  have hp := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
  rw [Finset.prod_eq_multiset_prod, factors, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hn, Multiset.map_id']
  simpa only [hf.leadingCoeff, map_one, one_mul] using hp

private theorem exists_crt {f : K[X]} (hf : f.Monic) (hs : Squarefree f) :
    ∃ crt : Quotient f ≃ₐ[K] ((i : factors f) → Quotient (i : K[X])),
      ∀ (g : K[X]) (i : factors f), crt (Ideal.Quotient.mk _ g) i = Ideal.Quotient.mk _ g := by
  classical
  let J (g : K[X]) : Ideal K[X] := Ideal.span {g}
  have hcop : (↑(factors f) : Set K[X]).Pairwise (fun g h => IsCoprime (J g) (J h)) := by
    intro g hg h hh hne
    have hg' := (mem_factors hf).mp hg
    have hh' := (mem_factors hf).mp hh
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply Ideal.IsMaximal.coprime_of_ne (isMaximal_of_irreducible hg'.1)
      (isMaximal_of_irreducible hh'.1)
    intro heq
    exact hne (eq_of_monic_of_associated hg'.2.1 hh'.2.1
      (Ideal.span_singleton_eq_span_singleton.mp heq))
  have hprod : J f = ⨅ i : factors f, J i := by
    calc
      J f = ∏ g ∈ factors f, J g := by
        change Ideal.span {f} = ∏ g ∈ factors f, Ideal.span {g}
        rw [Ideal.prod_span_singleton, prod_factors hf hs]
      _ = ⨅ g ∈ factors f, J g := Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
      _ = ⨅ i : factors f, J i := by rw [iInf_subtype']
  let e := (Ideal.quotEquivOfEq hprod).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun i : factors f => J i)
      (fun i j hij => hcop i.property j.property (Subtype.coe_injective.ne hij)))
  exact ⟨AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl), fun _ _ => rfl⟩

variable [Fintype K]

theorem qPower_apply (f : K[X]) (u : Quotient f) : qPower f u = u ^ Fintype.card K := rfl

theorem mem_fixedSpace (f : K[X]) (u : Quotient f) :
    u ∈ fixedSpace f ↔ u ^ Fintype.card K = u := by
  simp [fixedSpace, LinearMap.mem_ker, qPower_apply, sub_eq_zero]

private theorem pow_card_eq_self_iff {L : Type*} [CommRing L] [IsDomain L] [Algebra K L] (x : L) :
    x ^ Fintype.card K = x ↔ ∃ a : K, algebraMap K L a = x := by
  classical
  let p : K[X] := X ^ Fintype.card K - X
  have hcard : p.roots.card = p.natDegree := by
    change (X ^ Fintype.card K - X : K[X]).roots.card = _
    rw [FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ]
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card).symm
  have hroots := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := p) (algebraMap K L).injective hcard
  have hpoly : p.map (algebraMap K L) = X ^ Fintype.card K - X := by simp [p]
  have hne : p.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr
      (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
  constructor
  · intro hx
    have hm : x ∈ (p.map (algebraMap K L)).roots := by
      rw [Polynomial.mem_roots hne, hpoly]
      simpa [Polynomial.IsRoot, sub_eq_zero] using hx
    rw [← hroots] at hm
    obtain ⟨a, _, hax⟩ := Multiset.mem_map.mp hm
    exact ⟨a, hax⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

theorem fixed_coordinates {f : K[X]} (hf : f.Monic) (hs : Squarefree f) :
    ∃ crt : Quotient f ≃ₐ[K] ((i : factors f) → Quotient (i : K[X])),
      (∀ (g : K[X]) (i : factors f), crt (Ideal.Quotient.mk _ g) i = Ideal.Quotient.mk _ g) ∧
      ∃ e : (factors f → K) ≃ₗ[K] fixedSpace f,
        ∀ (a : factors f → K) (i : factors f),
          crt (e a : Quotient f) i = algebraMap K (Quotient (i : K[X])) (a i) := by
  classical
  obtain ⟨crt, hcrt⟩ := exists_crt hf hs
  have factorPrime (i : factors f) : (Ideal.span {(i : K[X])}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime ((mem_factors hf).mp i.property).1.prime
  have coordFixed (i : factors f) (x : Quotient (i : K[X])) :
      x ^ Fintype.card K = x ↔ ∃ a : K, algebraMap K (Quotient (i : K[X])) a = x := by
    have := factorPrime i
    exact pow_card_eq_self_iff x
  let c : (factors f → K) →ₗ[K] ((i : factors f) → Quotient (i : K[X])) :=
    LinearMap.pi fun i =>
      (Algebra.linearMap K (Quotient (i : K[X]))).comp (LinearMap.proj i)
  have hc (a : factors f → K) (i : factors f) :
      c a i = algebraMap K (Quotient (i : K[X])) (a i) := rfl
  let lift : (factors f → K) →ₗ[K] fixedSpace f :=
    (crt.symm.toLinearEquiv.toLinearMap.comp c).codRestrict _ (by
      intro a
      rw [mem_fixedSpace]
      change (crt.symm (c a)) ^ Fintype.card K = crt.symm (c a)
      rw [← map_pow]
      congr 1
      funext i
      exact (coordFixed i (c a i)).mpr ⟨a i, (hc a i).symm⟩)
  have hlift (a : factors f → K) : crt (lift a : Quotient f) = c a :=
    crt.apply_symm_apply (c a)
  have hinj : Function.Injective lift := by
    intro a b hab
    funext i
    have := factorPrime i
    apply (algebraMap K (Quotient (i : K[X]))).injective
    rw [← hc, ← hc, ← hlift, hab, hlift]
  have hsurj : Function.Surjective lift := by
    intro u
    have hfix := (mem_fixedSpace f u).mp u.property
    have hcoord (i : factors f) : (crt (u : Quotient f) i) ^ Fintype.card K = crt u i := by
      have hu := congrArg (fun x : Quotient f => crt x i) hfix
      simpa only [map_pow, Pi.pow_apply] using hu
    choose a ha using fun i => (coordFixed i (crt (u : Quotient f) i)).mp (hcoord i)
    refine ⟨a, Subtype.ext (crt.injective ?_)⟩
    rw [hlift]
    exact funext ha
  exact ⟨crt, hcrt, LinearEquiv.ofBijective lift ⟨hinj, hsurj⟩,
    fun a i => congrFun (hlift a) i⟩

theorem finrank_fixedSpace {f : K[X]} (hf : f.Monic) (hs : Squarefree f) :
    Module.finrank K (fixedSpace f) = (factors f).card := by
  obtain ⟨_, _, e, _⟩ := fixed_coordinates hf hs
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

theorem fixedSpace_one :
    factors (1 : K[X]) = ∅ ∧
      Module.finrank K (Quotient (1 : K[X])) = 0 ∧
      Module.finrank K (fixedSpace (1 : K[X])) = 0 := by
  have hf : factors (1 : K[X]) = ∅ := by
    classical
    simp [factors]
  have : Subsingleton (Quotient (1 : K[X])) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr isUnit_one)
  exact ⟨hf, Module.finrank_zero_of_subsingleton,
    by rw [finrank_fixedSpace monic_one squarefree_one, hf, Finset.card_empty]⟩

end JointGeometry.Berlekamp
