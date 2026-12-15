import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPadic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Compatible
import Mathlib.Data.Fin.Tuple.Take

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.ApPadic

open LocalUniformity.Compatible
open ApPadicSpec

noncomputable section

theorem residueCompatible : residueCompatibleStatement := Results.residueCompatible
theorem residueExistsUnique : residueExistsUniqueStatement := Results.residueExistsUnique
theorem integerEmbedding : integerEmbeddingStatement := Results.integerEmbedding
theorem domain : domainStatement := Results.domain
theorem valuationResidue : valuationResidueStatement := Results.valuationResidue
theorem valuationMul : valuationMulStatement := Results.valuationMul
theorem valuationZero : valuationZeroStatement := Results.valuationZero
theorem fractionValuation : fractionValuationStatement := Results.fractionValuation
theorem haarProbability : haarProbabilityStatement := Results.haarProbability
theorem haarTranslation : haarTranslationStatement := Results.haarTranslation
theorem cylinderMass : cylinderMassStatement := Results.cylinderMass
theorem haarUnique : haarUniqueStatement := Results.haarUnique
theorem singletonNull : singletonNullStatement := Results.singletonNull

theorem residueOperations : residueOperationsStatement := by
  intro p _ m x y
  exact ⟨map_zero _, map_one _, map_add _ _ _, map_neg _ _, map_mul _ _ _⟩

theorem unitDecomposition : unitDecompositionStatement := by
  intro p _ x hx
  obtain ⟨a, u, ha, hu⟩ := Results.unitDecomposition p x hx
  refine ⟨a, u, ha, hu, fun m => residue p m (↑u⁻¹ : ℤ_[p]), ?_, ?_⟩
  · intro m
    rw [← map_mul, Units.mul_inv, map_one]
  · intro m n h
    exact Results.residueCompatible p m n h _

abbrev prefixResidue : prefixResidueType := ApPadicSpec.prefixResidue
abbrev digitLaw : digitLawType := ApPadicSpec.digitLaw

local instance (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
local instance (p n : ℕ) [Fact p.Prime] : NeZero (p ^ n) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

private theorem word_digits_lt {p n : ℕ} (d : Fin n → Fin p) :
    ∀ t ∈ List.ofFn (fun i => (d i).val), t < p := by
  simp [List.mem_ofFn]

private theorem prefix_value {p : ℕ} [Fact p.Prime] {n : ℕ} (d : Fin n → Fin p) :
    (prefixResidue p n d).val = Nat.ofDigits p (List.ofFn fun i => (d i).val) := by
  unfold prefixResidue ApPadicSpec.prefixResidue
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  simpa only [List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length (Fact.out : p.Prime).one_lt (word_digits_lt d)

theorem prefixResidueBijective : prefixResidueBijectiveStatement := by
  classical
  intro p _ n
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [ZMod.card]⟩
  intro d e h
  have hval := congrArg ZMod.val h
  rw [prefix_value, prefix_value] at hval
  have hlist := Nat.ofDigits_inj_of_len_eq (Fact.out : p.Prime).one_lt
      (by simp) (word_digits_lt d) (word_digits_lt e) hval
  have hfun := List.ofFn_injective hlist
  exact funext fun i => Fin.ext (congrFun hfun i)

private theorem prefix_cast {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (d : Fin n → Fin p) :
    (ZMod.cast (prefixResidue p n d) : ZMod (p ^ m)) =
      prefixResidue p m (fun i => d (Fin.castLE h i)) := by
  unfold prefixResidue ApPadicSpec.prefixResidue
  rw [ZMod.cast_natCast (pow_dvd_pow p h), ZMod.natCast_eq_natCast_iff]
  change Nat.ofDigits p (List.ofFn fun i => (d i).val) % p ^ m =
    Nat.ofDigits p (List.ofFn (Fin.take m h (fun i => (d i).val))) % p ^ m
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take m (Fact.out : p.Prime).pos _ (word_digits_lt d),
    Fin.ofFn_take_eq_take_ofFn]
  have hv := ZMod.val_lt (prefixResidue p m (fun i => d (Fin.castLE h i)))
  rw [prefix_value] at hv
  rw [← Fin.ofFn_take_eq_take_ofFn h]
  exact (Nat.mod_eq_of_lt hv).symm

variable (p : ℕ) [Fact p.Prime]

private def prefixEquiv (n : ℕ) : (Fin n → Fin p) ≃ ZMod (p ^ n) :=
  Equiv.ofBijective (prefixResidue p n) (prefixResidueBijective p n)

private def word (x : ℤ_[p]) (n : ℕ) : Fin n → Fin p :=
  (prefixEquiv p n).symm (residue p n x)

private theorem prefix_word (x : ℤ_[p]) (n : ℕ) :
    prefixResidue p n (word p x n) = residue p n x :=
  (prefixEquiv p n).apply_symm_apply _

private theorem word_compatible (x : ℤ_[p]) {m n : ℕ} (h : m ≤ n) :
    (fun i : Fin m => word p x n (Fin.castLE h i)) = word p x m := by
  apply (prefixResidueBijective p m).injective
  change prefixResidue p m (fun i => word p x n (Fin.castLE h i)) =
    prefixResidue p m (word p x m)
  rw [← prefix_cast h (word p x n), prefix_word, prefix_word]
  exact Results.residueCompatible p m n h x

private def digits (x : ℤ_[p]) (i : ℕ) : Fin p :=
  word p x (i + 1) (Fin.last i)

private theorem digits_prefix (x : ℤ_[p]) (n : ℕ) :
    (fun i : Fin n => digits p x i) = word p x n := by
  funext i
  have h := congrFun (word_compatible p x i.isLt) (Fin.last i.val)
  exact h.symm

private theorem decode_exists (d : ℕ → Fin p) :
    ∃ x : ℤ_[p], ∀ n, residue p n x = prefixResidue p n (fun i => d i) := by
  apply ExistsUnique.exists
  apply Results.residueExistsUnique p
  intro m n h
  exact prefix_cast h (fun i => d i)

private def decode (d : ℕ → Fin p) : ℤ_[p] := (decode_exists p d).choose

private theorem residue_decode (d : ℕ → Fin p) (n : ℕ) :
    residue p n (decode p d) = prefixResidue p n (fun i => d i) :=
  (decode_exists p d).choose_spec n

private theorem measurable_digits : Measurable (digits p) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_finite
    (fun r => (prefixEquiv p (i + 1)).symm r (Fin.last i))).comp
      (Results.residue_continuous p (i + 1)).measurable

private theorem measurable_decode : Measurable (decode p) := by
  change @Measurable _ _ _ (borel ℤ_[p]) _
  rw [Results.cylindersGenerate p]
  apply measurable_generateFrom
  rintro _ ⟨n, r, rfl⟩
  have hm : Measurable (fun d : ℕ → Fin p => (fun i : Fin n => d i)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hp := (measurable_of_finite (prefixResidue p n)).comp hm
  convert hp (measurableSet_singleton r) using 1
  ext d
  simp [residue_decode]

private def digitEquiv : (ℕ → Fin p) ≃ᵐ ℤ_[p] where
  toFun := decode p
  invFun := digits p
  left_inv d := by
    funext i
    have h := (prefixResidueBijective p (i + 1)).injective
      ((prefix_word p (decode p d) (i + 1)).trans (residue_decode p d (i + 1)))
    exact congrFun h (Fin.last i)
  right_inv x := PadicInt.ext_of_toZModPow.mp fun n => by
    change residue p n (decode p (digits p x)) = residue p n x
    rw [residue_decode, digits_prefix, prefix_word]
  measurable_toFun := measurable_decode p
  measurable_invFun := measurable_digits p

theorem digitLawHaar : digitLawHaarStatement := by
  intro p _
  refine ⟨digitEquiv p, residue_decode p, ?_⟩
  apply Results.haarUnique p
  intro n r
  rw [Measure.map_apply (digitEquiv p).measurable
    ((Results.residue_continuous p n).measurable (measurableSet_singleton r))]
  let w := (prefixEquiv p n).symm r
  let t (i : ℕ) : Set (Fin p) := if h : i < n then {w ⟨i, h⟩} else univ
  have hset : digitEquiv p ⁻¹' (residue p n ⁻¹' {r}) =
      Set.pi (↑(Finset.range n) : Set ℕ) t := by
    ext d
    change residue p n (decode p d) = r ↔ _
    rw [residue_decode, ← (prefixEquiv p n).apply_symm_apply r]
    change prefixResidue p n _ = prefixResidue p n w ↔ _
    rw [(prefixResidueBijective p n).injective.eq_iff]
    constructor
    · intro h i hi
      have hi' : i < n := Finset.mem_range.mp hi
      simp [t, hi', congrFun h ⟨i, hi'⟩]
    · intro h
      funext i
      have hi := h i.val (Finset.mem_range.mpr i.isLt)
      simpa [t, i.isLt] using hi
  rw [hset]
  change Measure.infinitePi (fun _ : ℕ => uniformOn (univ : Set (Fin p))) _ = _
  rw [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite (t i)).measurableSet)]
  have ht (i : ℕ) (hi : i ∈ Finset.range n) :
      uniformOn (univ : Set (Fin p)) (t i) = (p : ℝ≥0∞)⁻¹ := by
    simp [t, Finset.mem_range.mp hi, uniformOn_univ, div_eq_mul_inv]
  rw [Finset.prod_congr rfl ht]
  simp [ENNReal.inv_pow]

theorem valuationDigits : valuationDigitsStatement := by
  intro p _ x d hd a
  rw [Results.valuationResidue p x a, hd]
  have hzero : prefixResidue p a (fun _ => (0 : Fin p)) = 0 := by
    simp [prefixResidue, ApPadicSpec.prefixResidue, List.ofFn_const, Nat.ofDigits_replicate_zero]
  rw [← hzero, (prefixResidueBijective p a).injective.eq_iff]
  exact ⟨fun h i => congrArg Fin.val (congrFun h i), fun h => funext fun i => Fin.ext (h i)⟩

end
end OrdinaryV89.ApPadic
