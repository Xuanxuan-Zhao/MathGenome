import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticNormCharacter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdeals

namespace OrdinaryV89.SexticNormCharacter

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.FixedSpec
open SexticNormCharacterSpec
open scoped BigOperators

noncomputable section

private theorem natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : Integer) ≠ 0 := by
  intro h
  have hcast : (n : ℤ) = 0 := congrArg (fun x : Integer => x.re) h
  exact hn (by exact_mod_cast hcast)

theorem valid_exclusions : validExclusionsStatement := by
  classical
  intro q _ ψ
  apply SexticIdeals.coefficient_exclusions_valid ψ.conductor
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
  · intro I hI
    obtain rfl := Finset.mem_singleton.mp hI
    exact fun h => natCast_ne_zero ψ.conductor_ne_zero (Ideal.span_singleton_eq_bot.mp h)
  · intro I hI P hP hIP
    obtain rfl := Finset.mem_singleton.mp hI
    have hc : (ψ.conductor : Integer) ∈ P := hIP (Ideal.mem_span_singleton_self _)
    let factors : Multiset ℕ := ψ.conductor.primeFactorsList
    have hprod : factors.prod = ψ.conductor := Nat.prod_primeFactorsList ψ.conductor_ne_zero
    have hmem : (factors.map (fun n : ℕ => (n : Integer))).prod ∈ P := by
      rwa [← Nat.cast_multiset_prod, hprod]
    obtain ⟨x, hx, hxP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).mp hmem
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨p, Nat.prime_of_mem_primeFactorsList hp,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactorsList hp) 6, hxP⟩

private abbrev ResidueAlgebra (q : ℕ) :=
  QuadraticAlgebra (ZMod q) ((Int.castRingHom (ZMod q)) (-1)) ((Int.castRingHom (ZMod q)) (-1))

private def reduceCoords (q : ℕ) : Integer →+* ResidueAlgebra q :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod q)) (-1) (-1)

/-- A multiple of the conductor maps to zero after reducing both coordinates. -/
private def quotientCoords {q : ℕ} {M : NonzeroIdeal} (h : M.val ≤ principal (q : Integer)) :
    Integer ⧸ M.val →+* ResidueAlgebra q :=
  Ideal.Quotient.lift M.val (reduceCoords q) fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
    have hq : reduceCoords q (q : Integer) = 0 := by
      ext <;> simp [reduceCoords, QuadraticAlgebra.mapRingHom]
    rw [map_mul, hq, zero_mul]

theorem norm_character : normCharacterStatement := by
  intro q ψ M hm hM
  let ξ : Character M hm :=
    { toFun := fun v => ψ (QuadraticAlgebra.norm (quotientCoords hM
        (v.val : Integer ⧸ M.val)))
      map_zero_eq_one' := by
        change ψ (QuadraticAlgebra.norm (quotientCoords hM 1)) = 1
        rw [map_one, map_one, map_one]
      map_add_eq_mul' := by
        intro v u
        change ψ (QuadraticAlgebra.norm (quotientCoords hM
          ((v.val : Integer ⧸ M.val) * (u.val : Integer ⧸ M.val)))) = _
        rw [map_mul, map_mul, map_mul] }
  refine ⟨ξ, fun I v hv => ?_⟩
  change ψ (QuadraticAlgebra.norm (quotientCoords hM (v.val : Integer ⧸ M.val))) = _
  rw [← hv]
  simp only [quotientCoords, Ideal.Quotient.lift_mk, reduceCoords,
    QuadraticAlgebra.norm_mapRingHom]
  have hn := SexticIdeals.ideal_element_norm I
  change normSquared (embedding (normalizedGenerator I)) = (idealNorm I : ℝ) at hn
  rw [(embedding_norm _).1] at hn
  have hcast : (normalizedGenerator I).norm = (idealNorm I : ℤ) := by exact_mod_cast hn
  rw [hcast]
  change ψ (((idealNorm I : ℤ) : ZMod q)) = _
  rw [Int.cast_natCast]

theorem quotient_expansion : quotientExpansionStatement := by
  intro moduli S M hm hv hM G B hB
  let : Finite (Additive (PrimaryResidues M hm)) :=
    (ZFixed.representatives moduli S M hm hv hM).1
  obtain ⟨c, hc, hG⟩ := ZFixed.expansion moduli S M hm hv hM G B hB
  refine ⟨c, hc, fun v' v => ?_⟩
  have hχ (χ : Character M hm) :
      χ (Additive.ofMul (v' / v)) =
        χ (Additive.ofMul v') * star (χ (Additive.ofMul v)) := by
    rw [div_eq_mul_inv]
    change χ (Additive.ofMul v' + -Additive.ofMul v) =
      χ (Additive.ofMul v') * star (χ (Additive.ofMul v))
    have hnorm : ‖χ (Additive.ofMul v)‖ = 1 :=
      AddChar.norm_apply (G := Additive (PrimaryResidues M hm)) χ (Additive.ofMul v)
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Complex.inv_eq_conj hnorm]
    rfl
  simpa only [hχ] using hG (v' / v)

theorem fixed_residue_data : fixedResidueDataStatement := by
  intro q _ ψ hψ
  change ψ.conductor = q at hψ
  let S := SexticInverseSeriesSpec.excludedIdeals ψ
  let moduli : Finset (Ideal Integer) := {principal (ψ.conductor : Integer)}
  have hv : ValidExclusions moduli S := valid_exclusions ψ
  obtain ⟨M, hM, hm⟩ := ZFixed.modulus moduli S hv
  have hMq : M.val ≤ principal (q : Integer) := by
    rw [← hψ]
    exact hM.2.2.2.1 _ (Finset.mem_singleton_self _)
  obtain ⟨hfinite, hrep, hsurj⟩ := ZFixed.representatives moduli S M hm hv hM
  obtain ⟨ξ, hξ⟩ := norm_character (hm := hm) ψ hMq
  obtain ⟨G, R, hG, hR, hG1, hnorm, hsign, hbilin, hmul, hinv, hdiv⟩ :=
    ZFixed.phases moduli S M hm hv hM
  refine ⟨hv, M, hm, hM, hfinite, hrep, hsurj, ⟨ξ, ?_⟩,
    ZFixed.characters moduli S M hm hv hM, ZFixed.expansion moduli S M hm hv hM,
    G, R, hG, hR, hG1, hnorm, hsign, hbilin, hmul, hinv, hdiv,
    quotient_expansion (hm := hm) hv hM G 1 (fun v => (hnorm v).le)⟩
  intro I hI
  exact hξ I _ (Classical.epsilon_spec (hrep I hI))

end

end OrdinaryV89.SexticNormCharacter
