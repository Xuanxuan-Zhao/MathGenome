import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible

open MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89

noncomputable section

namespace ApResidues

abbrev profiniteInt : ApResiduesSpec.profiniteIntType := ProfiniteInt
def haar : ApResiduesSpec.haarType := ProfiniteInt.haar
def residue : ApResiduesSpec.residueType := ProfiniteInt.residue
def divides : ApResiduesSpec.dividesType := ProfiniteInt.Divides

end ApResidues

namespace ProfiniteInt

open LocalUniformity.Compatible

theorem residue_primePower (q : ℕ) [NeZero q] (z : ProfiniteInt) (p : q.primeFactors) :
    ZMod.castHom (primePower_dvd q p) (ZMod (primePower q p)) (residue q z) =
      LocalUniformity.Compatible.residue (primeIndex p).val (q.factorization p.val)
        (z (primeIndex p)) := by
  rw [← crt_apply]
  exact congrFun ((crt q).apply_symm_apply (localResidues q z)) p

theorem residue_compatible (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n) (z : ProfiniteInt) :
    ZMod.castHom h (ZMod m) (residue n z) = residue m z := by
  apply (crt m).injective
  funext p
  have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  let p' : n.primeFactors := ⟨p.val, Nat.mem_primeFactors.mpr
    ⟨hp, (Nat.dvd_of_mem_primeFactors p.property).trans h, NeZero.ne n⟩⟩
  have hl : m.factorization p.val ≤ n.factorization p.val :=
    (Nat.factorization_le_iff_dvd (NeZero.ne m) (NeZero.ne n)).mpr h p.val
  have hpow : primePower m p ∣ primePower n p' := pow_dvd_pow p.val hl
  have hcomp :
      (ZMod.castHom (primePower_dvd m p) (ZMod (primePower m p))).comp
          (ZMod.castHom h (ZMod m)) =
        (ZMod.castHom hpow (ZMod (primePower m p))).comp
          (ZMod.castHom (primePower_dvd n p') (ZMod (primePower n p'))) :=
    RingHom.ext_zmod _ _
  rw [crt_apply, crt_apply, ← RingHom.comp_apply, hcomp, RingHom.comp_apply,
    residue_primePower, residue_primePower]
  exact PadicInt.cast_toZModPow _ _ hl (z (primeIndex p))

/-- The residue at a prime-power modulus is the corresponding local coordinate. -/
theorem residue_at_prime_power (p : Nat.Primes) (a : ℕ) (z : ProfiniteInt) :
    residue (p.val ^ a) z = LocalUniformity.Compatible.residue p.val a (z p) := by
  cases a with
  | zero =>
    change (_ : ZMod 1) = _
    exact Subsingleton.elim _ _
  | succ a =>
    have hp : p.val.Prime := p.property
    let q := p.val ^ (a + 1)
    let j : q.primeFactors := ⟨p.val, Nat.mem_primeFactors.mpr
      ⟨hp, dvd_pow_self _ (Nat.succ_ne_zero _), NeZero.ne q⟩⟩
    have identify (b : ℕ) (hb : b = a + 1) (hd : p.val ^ b ∣ q)
        (h : ZMod.castHom hd (ZMod (p.val ^ b)) (residue q z) =
          LocalUniformity.Compatible.residue p.val b (z p)) :
        residue q z = LocalUniformity.Compatible.residue p.val (a + 1) (z p) := by
      subst b
      rw [show ZMod.castHom hd (ZMod q) = RingHom.id (ZMod q) from RingHom.ext_zmod _ _] at h
      exact h
    exact identify (q.factorization p.val) (Nat.factorization_pow_self hp)
      (primePower_dvd q j) (residue_primePower q z j)

/-- Finite residues separate the points of the product. -/
theorem ext_of_residue {x y : ProfiniteInt}
    (h : ∀ (q : ℕ) [NeZero q], residue q x = residue q y) : x = y := by
  funext p
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  exact (residue_at_prime_power p a x).symm.trans
    ((h (p.val ^ a)).trans (residue_at_prime_power p a y))

/-- Every compatible family of residues at positive moduli comes from one point. -/
theorem existsUnique_of_compatible
    (r : ∀ (q : ℕ) [NeZero q], ZMod q)
    (hr : ∀ (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n),
      ZMod.castHom h (ZMod m) (r n) = r m) :
    ∃! z : ProfiniteInt, ∀ (q : ℕ) [NeZero q], residue q z = r q := by
  let localSystem (p : Nat.Primes) (a : ℕ) : ZMod (p.val ^ a) := r (p.val ^ a)
  have hex (p : Nat.Primes) :
      ∃ x : PrimeIntegers p, ∀ a,
        LocalUniformity.Compatible.residue p.val a x = localSystem p a :=
    (Results.residueExistsUnique p.val (localSystem p)
      (fun m n h => hr _ _ (pow_dvd_pow p.val h))).exists
  choose z hz using hex
  have hres (q : ℕ) [NeZero q] : residue q z = r q := by
    apply (crt q).injective
    funext p
    rw [crt_apply, crt_apply, residue_primePower]
    let : NeZero (primePower q p) := ⟨primePower_ne_zero q p⟩
    exact (hz (primeIndex p) _).trans
      (hr (primePower q p) q (primePower_dvd q p)).symm
  exact ⟨z, hres, fun y hy => ext_of_residue fun q => (hy q).trans (hres q).symm⟩

theorem continuous_residue (q : ℕ) [NeZero q] :
    Continuous (residue q : ProfiniteInt → ZMod q) := by
  change Continuous (fun z => (crt q).symm (localResidues q z))
  refine continuous_of_discreteTopology.comp (continuous_pi fun p => ?_)
  exact (Results.residue_continuous (primeIndex p).val _).comp (continuous_apply _)

theorem isClopen_residue_fiber (q : ℕ) [NeZero q] (r : ZMod q) :
    IsClopen {z : ProfiniteInt | residue q z = r} := by
  change IsClopen ((residue q) ⁻¹' {r})
  exact ⟨isClosed_singleton.preimage (continuous_residue q),
    (isOpen_discrete _).preimage (continuous_residue q)⟩

@[simp] theorem one_divides (z : ProfiniteInt) : Divides 1 z :=
  Subsingleton.elim _ _

theorem haar_probability : IsProbabilityMeasure haar := by
  unfold haar
  infer_instance

instance : IsProbabilityMeasure haar := haar_probability

theorem haar_translation (t : ProfiniteInt) :
    Measure.map (fun z : ProfiniteInt => t + z) haar = haar := by
  let μ (p : Nat.Primes) : Measure (PrimeIntegers p) :=
    LocalUniformity.Compatible.haar p.val
  let f (p : Nat.Primes) (x : PrimeIntegers p) := t p + x
  change Measure.map (fun z p => f p (z p)) (Measure.infinitePi μ) = Measure.infinitePi μ
  calc
    _ = Measure.infinitePi (fun p => Measure.map (f p) (μ p)) :=
      Measure.infinitePi_map_pi μ (f := f) fun p =>
        (continuous_const.add continuous_id).measurable
    _ = _ := congrArg Measure.infinitePi (funext fun p => Results.haarTranslation p.val (t p))

instance : haar.IsAddLeftInvariant := ⟨haar_translation⟩

instance : Measure.IsAddHaarMeasure haar :=
  Measure.isAddHaarMeasure_of_isCompact_nonempty_interior haar Set.univ isCompact_univ
    (by simp) (by simp) (by simp)

theorem haar_residue_mass (q : ℕ) [NeZero q] (r : ZMod q) :
    haar {z : ProfiniteInt | residue q z = r} = (q : ℝ≥0∞)⁻¹ := by
  let fiber (s : ZMod q) : Set ProfiniteInt := (residue q) ⁻¹' {s}
  have hm (s : ZMod q) : MeasurableSet (fiber s) :=
    (isClopen_residue_fiber q s).1.measurableSet
  have heq (s : ZMod q) : haar (fiber s) = haar (fiber r) := by
    let t : ProfiniteInt := ((s - r).val : ℕ)
    have ht : residue q t = s - r :=
      (map_natCast (residue q) _).trans (ZMod.natCast_zmod_val _)
    have hpre : (fun z : ProfiniteInt => t + z) ⁻¹' fiber s = fiber r := by
      ext z
      simp only [Set.mem_preimage, fiber, Set.mem_singleton_iff, map_add, ht]
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_left_cancel_iff]
    calc
      haar (fiber s) = Measure.map (fun z : ProfiniteInt => t + z) haar (fiber s) :=
        congrArg (fun μ : Measure ProfiniteInt => μ (fiber s)) (haar_translation t).symm
      _ = haar (fiber r) := by
        exact (Measure.map_apply (f := fun z : ProfiniteInt => t + z)
          (continuous_const.add continuous_id).measurable (hm s)).trans
          (congrArg haar hpre)
  change haar (fiber r) = _
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have hsum := sum_measure_preimage_singleton (μ := haar) (f := residue q)
      Finset.univ (fun s _ => hm s)
  change (∑ s : ZMod q, haar (fiber s)) = _ at hsum
  simpa only [heq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Finset.coe_univ, Set.preimage_univ, measure_univ, mul_comm] using hsum

end ProfiniteInt
end
end OrdinaryV89
