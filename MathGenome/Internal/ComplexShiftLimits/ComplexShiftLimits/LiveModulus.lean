import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveModulus
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial

namespace ComplexShiftLimits

noncomputable section

abbrev liveModulusPrimes := LiveModulusSpec.liveModulusPrimes
abbrev liveModulus := LiveModulusSpec.liveModulus
abbrev liveResidues := LiveModulusSpec.liveResidues

theorem memLiveModulusPrimes : LiveModulusSpec.memLiveModulusPrimesStatement := by
  classical
  intro B k q p
  unfold LiveModulusSpec.liveModulusPrimes ResidueSpec.primesThrough
  unfold Nat.Primes at B p ⊢
  rw [Finset.mem_filter, Finset.mem_union]
  simp only [Finset.mem_subtype, Nat.mem_primeFactors, p.prop, true_and,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h, hB⟩
    exact ⟨hB, h.imp And.left id⟩
  · rintro ⟨hB, h⟩
    exact ⟨h.imp (fun hq => ⟨hq, q.ne_zero⟩) id, hB⟩

theorem liveModulusFactorization : LiveModulusSpec.liveModulusFactorizationStatement := by
  classical
  intro B k q p
  change
    (∏ r ∈ liveModulusPrimes B k q, r.val ^ max 1 ((q : ℕ).factorization r.val)).factorization
      p.val = _
  rw [Nat.factorization_prod_apply (fun r _ => pow_ne_zero _ r.prop.ne_zero)]
  have offDiagonal (r : Nat.Primes) (hr : r ≠ p) :
      (r.val ^ max 1 ((q : ℕ).factorization r.val)).factorization p.val = 0 := by
    have hval : p.val ≠ r.val := fun h => hr (Subtype.ext h.symm)
    rw [r.prop.factorization_pow, Finsupp.single_eq_of_ne hval]
  by_cases hp : p ∈ liveModulusPrimes B k q
  · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p hp (fun r _ hr => offDiagonal r hr)]
    exact Nat.factorization_pow_self p.prop
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun r hr => offDiagonal r (ne_of_mem_of_not_mem hr hp)

theorem primeDvdLiveModulus : LiveModulusSpec.primeDvdLiveModulusStatement := by
  classical
  intro B k q p
  have hz : (liveModulus B k q : ℕ).factorization p.val = 0 ↔
      ¬p.val ∣ (liveModulus B k q : ℕ) := by
    simp only [Nat.factorization_eq_zero_iff, p.prop, not_true_eq_false,
      (liveModulus B k q).ne_zero, false_or, or_false]
  rw [← not_iff_not, ← hz, liveModulusFactorization B k q p]
  by_cases hp : p ∈ liveModulusPrimes B k q <;> simp [hp]

theorem liveModulusEmpty : LiveModulusSpec.liveModulusEmptyStatement := by
  intro k q
  have hempty : LiveModulusSpec.liveModulusPrimes ∅ k q = ∅ := by
    ext p
    rw [memLiveModulusPrimes ∅ k q p]
    simp
  apply Subtype.ext
  simp [LiveModulusSpec.liveModulus, hempty]

theorem memLiveResiduesIff : LiveModulusSpec.memLiveResiduesIffStatement := by
  classical
  intro B k q z
  let L := liveModulus B k q
  let x := residue (L : ℕ) z
  change IsUnit x ↔ ∀ p ∈ liveModulusPrimes B k q, residue p.val z ≠ 0
  have hunit : IsUnit x ↔ x.val.Coprime (L : ℕ) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have hreduce (p : Nat.Primes) (hp : p.val ∣ (L : ℕ)) :
      residue p.val z = (x.val : ZMod p.val) := by
    have h := (OrdinaryV89.ProfiniteInt.residue_compatible p.val (L : ℕ) hp z).symm
    change residue p.val z = ZMod.castHom hp (ZMod p.val) x at h
    rw [h, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hunit]
  constructor
  · intro h p hp
    have hd := (primeDvdLiveModulus B k q p).2 hp
    rw [hreduce p hd, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hdiv => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p.val, p.prop, hdiv, hd⟩) h
  · intro h
    by_contra hcoprime
    obtain ⟨p, hp, hdiv, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcoprime
    let r : Nat.Primes := ⟨p, hp⟩
    exact h r ((primeDvdLiveModulus B k q r).1 hd)
      ((hreduce r hd).trans ((ZMod.natCast_eq_zero_iff x.val p).2 hdiv))

theorem liveResidueOfLive : LiveModulusSpec.liveResidueOfLiveStatement := by
  intro B k q z hz
  exact (memLiveResiduesIff B k q z).2 fun p hp =>
    hz ⟨p, ((memLiveModulusPrimes B k q p).1 hp).1⟩

end
end ComplexShiftLimits
