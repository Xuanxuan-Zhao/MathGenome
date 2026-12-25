import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Dimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineDimensionHeight

namespace JointGeometry.GEO02_D03_A02_Dimension

open JointGeometry.Specs.GEO02_D03_A02_Dimension

universe u v

private theorem affineDimensionFinite (K : Type u) (A : Type v)
    [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = d := by
  obtain ⟨d, hd, _⟩ := P103.Ch06.AffineDimension.domain_finite_ranks K A
  exact ⟨d, hd⟩

theorem affinePrimeDimension : affinePrimeDimensionType.{u, v} := by
  intro K A _ _ _ _ _ P _
  obtain ⟨d, h, r, hd, _, hh, hr, hsum⟩ :=
    SchemeFoundations.AffineDimensionHeight.affine_height K A P
  have he := ((FractionRing.algEquiv (A := A ⧸ P) P.ResidueField).restrictScalars K).trdeg_eq
  rw [SchemeFoundations.AffineDimensionHeight.domain_dimension K (A ⧸ P),
    he, hr, Cardinal.toENat_nat, WithBot.coe_natCast, hh, hd]
  exact_mod_cast hsum

theorem polynomialPrimeDimension : polynomialPrimeDimensionType.{u, v} := by
  intro K σ _ _ P _
  simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field] using affinePrimeDimension K (MvPolynomial σ K) P

private theorem quotientPrimeDimension (K : Type u) {A : Type v}
    [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) :
    ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) =
      ringKrullDim (A ⧸ P) := by
  let : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hPQ)
  have h := affinePrimeDimension K (A ⧸ P) (Q.map (Ideal.Quotient.mk P))
  rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)] at h

theorem relativePrimeDimension : relativePrimeDimensionType.{u, v} := by
  intro K A _ _ _ _ _ P Q _ _ hPQ
  have h := quotientPrimeDimension K P Q hPQ
  refine ⟨h, ?_⟩
  obtain ⟨e, he⟩ := affineDimensionFinite K (A ⧸ Q)
  have hsum :
      ((P.height + (Q.map (Ideal.Quotient.mk P)).height : ℕ∞) : WithBot ℕ∞) +
        ringKrullDim (A ⧸ Q) = (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) := by
    rw [WithBot.coe_add, add_assoc, h, affinePrimeDimension K A P, affinePrimeDimension K A Q]
  rw [he, ← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_inj] at hsum
  exact le_antisymm
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top e)).mp hsum.le)
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top e)).mp hsum.ge)

private theorem heightQuotientMapLe {A : Type*} [CommRing A]
    (P Q : Ideal A) [Q.IsPrime] (hPQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk P)).height ≤ Q.height := by
  let f := Ideal.Quotient.mk P
  let Q' := Q.map f
  let : Q'.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [f] using hPQ)
  let q' : PrimeSpectrum (A ⧸ P) := ⟨Q', inferInstance⟩
  let q : PrimeSpectrum A := ⟨Q, inferInstance⟩
  have hcomap : PrimeSpectrum.comap f q' = q := by
    apply PrimeSpectrum.ext
    change (Q.map f).comap f = Q
    rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ]
  rw [q'.height_eq_orderHeight, q.height_eq_orderHeight, ← hcomap]
  exact Order.height_le_height_apply_of_strictMono _ 
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) q'

private theorem heightAddQuotientDimLe {A : Type*} [CommRing A]
    (Q : Ideal A) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) ≤ ringKrullDim A := by
  let q : PrimeSpectrum A := ⟨Q, inferInstance⟩
  let : Nonempty (PrimeSpectrum A) := ⟨q⟩
  have hc : (Order.coheight q : WithBot ℕ∞) = ringKrullDim (A ⧸ Q) := by
    rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient]
    rfl
  rw [← hc, q.height_eq_orderHeight, ← WithBot.coe_add, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun p => Order.height p + Order.coheight p) q)

private theorem equidimensionalPrimeDimension (K : Type u) {A : Type v}
    [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (d : ℕ) (hd : ringKrullDim A = d)
    (hequidim : ∀ P ∈ minimalPrimes A, ringKrullDim (A ⧸ P) = d)
    (Q : Ideal A) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) = d := by
  -- A component through Q gives the lower bound by lifting chains in A ⧸ P.
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) bot_le
  let : P.IsPrime := hP.isPrime
  refine le_antisymm ((heightAddQuotientDimLe Q).trans_eq hd) ?_
  rw [← hequidim P hP, ← quotientPrimeDimension K P Q hPQ]
  exact add_le_add (WithBot.coe_le_coe.mpr (heightQuotientMapLe P Q hPQ)) le_rfl

theorem equidimensionalCodimension : equidimensionalCodimensionType.{u, v} := by
  intro K A _ _ _ _ I d e hI hd hequidim he
  have primeHeight (Q : Ideal A) [Q.IsPrime] :
      ∃ r : ℕ, ringKrullDim (A ⧸ Q) = r ∧ Q.height = (d - r : ℕ) := by
    obtain ⟨r, hr⟩ := affineDimensionFinite K (A ⧸ Q)
    have height_le : Q.height ≤ (d : ℕ∞) := by
      rw [← WithBot.coe_le_coe, WithBot.coe_natCast, ← hd]
      exact Ideal.height_le_ringKrullDim_of_isPrime
    obtain ⟨q, hq, _⟩ := ENat.le_natCast_iff.mp height_le
    have h := equidimensionalPrimeDimension K d hd hequidim Q
    rw [hr, hq, WithBot.coe_natCast, ← Nat.cast_add, Nat.cast_inj] at h
    exact ⟨r, hr, hq.trans (congrArg (fun n : ℕ => (n : ℕ∞)) (by omega))⟩
  apply le_antisymm
  · -- A component of the closed subset attains its full dimension.
    let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    obtain ⟨_, _, hmax⟩ := P103.Ch06.AffineDimension.dimension_maximal_components K (A ⧸ I)
    obtain ⟨Q', hQ', hdim⟩ := hmax.1
    let : Q'.IsPrime := hQ'.isPrime
    let Q := Q'.comap (Ideal.Quotient.mk I)
    let : Q.IsPrime := Ideal.comap_isPrime _ _
    have hIQ : I ≤ Q := by
      intro x hx
      change Ideal.Quotient.mk I x ∈ Q'
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q'.zero_mem
    have hmap : Q.map (Ideal.Quotient.mk I) = Q' :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
    have hQdim : ringKrullDim (A ⧸ Q) = e := by
      rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIQ),
        hmap, ← he]
      exact hdim
    obtain ⟨r, hr, hheight⟩ := primeHeight Q
    have hre : r = e := by exact_mod_cast hr.symm.trans hQdim
    exact (Ideal.height_mono hIQ).trans_eq (hre ▸ hheight)
  · rw [I.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    let : Q.IsPrime := hQ.isPrime
    obtain ⟨r, hr, hheight⟩ := primeHeight Q
    have hre : r ≤ e := by
      have h := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hQ.le)
      have hle := ringKrullDim_quotient_le (Q.map (Ideal.Quotient.mk I))
      rw [h, hr, he] at hle
      exact_mod_cast hle
    rw [hheight]
    exact_mod_cast Nat.sub_le_sub_left hre d

end JointGeometry.GEO02_D03_A02_Dimension
