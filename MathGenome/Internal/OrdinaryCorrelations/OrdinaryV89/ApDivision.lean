import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivision
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

open Set MeasureTheory Topology
open scoped ENNReal

namespace OrdinaryV89.ApDivision

open ApDivisionSpec ProfiniteInt

private theorem continuous_multiply (c : ℕ) : Continuous (multiply c) :=
  continuous_const.mul continuous_id

private theorem local_multiply_injective (c : ℕ) [NeZero c] (p : Nat.Primes) :
    Function.Injective (fun x : PrimeIntegers p => (c : PrimeIntegers p) * x) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne c)) h

private theorem multiply_injective (c : ℕ) [NeZero c] : Function.Injective (multiply c) := by
  intro x y h
  funext p
  exact local_multiply_injective c p (congrFun h p)

private theorem closedEmbedding_multiply (c : ℕ) [NeZero c] :
    IsClosedEmbedding (multiply c) :=
  (continuous_multiply c).isClosedEmbedding (multiply_injective c)

private theorem clopen_zeroClass (c : ℕ) [NeZero c] : IsClopen (zeroClass c) :=
  isClopen_residue_fiber c 0

private theorem range_multiply (c : ℕ) [NeZero c] : range (multiply c) = zeroClass c := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    change residue c ((c : ProfiniteInt) * z) = 0
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro z hz
    rw [← (closedEmbedding_multiply c).isClosed_range.closure_eq, mem_closure_iff]
    intro U hU hzU
    obtain ⟨_, ⟨hkU, hkE⟩, ⟨k, rfl⟩⟩ :=
      ApResidueLaws.integerDense.2.inter_open_nonempty (U ∩ zeroClass c)
        (hU.inter (clopen_zeroClass c).2) ⟨z, hzU, hz⟩
    change residue c (k : ProfiniteInt) = 0 at hkE
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hkE
    obtain ⟨l, rfl⟩ := hkE
    refine ⟨_, hkU, (mem_range.mpr ⟨(l : ProfiniteInt), ?_⟩)⟩
    simp [multiply, Int.cast_mul]

theorem image : imageStatement :=
  fun c _ => ⟨continuous_multiply c, multiply_injective c, range_multiply c, clopen_zeroClass c⟩

theorem mass : massStatement := fun c _ => haar_residue_mass c 0

/-- Division by a positive integer is the inverse of this homeomorphism. -/
noncomputable def divisionHomeomorph (c : ℕ) [NeZero c] : ProfiniteInt ≃ₜ zeroClass c :=
  (closedEmbedding_multiply c).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_multiply c))

@[simp] theorem divisionHomeomorph_apply (c : ℕ) [NeZero c] (z : ProfiniteInt) :
    ((divisionHomeomorph c z : zeroClass c) : ProfiniteInt) = multiply c z := rfl

theorem inverse : inverseStatement := by
  intro c hc
  let e := divisionHomeomorph c
  refine ⟨e, divisionHomeomorph_apply c, fun z p x => ?_⟩
  have h : (c : PrimeIntegers p) * e.symm z p = z.val p :=
    congrArg (fun w : zeroClass c => w.val p) (e.apply_symm_apply z)
  rw [← h, (local_multiply_injective c p).eq_iff]
  exact eq_comm

/-- A residue of the quotient modulo (q) is read at modulus (cq)
before division. -/
theorem residue_multiply_eq_iff (c q : ℕ) [NeZero c] [NeZero q]
    (z : ProfiniteInt) (r : ZMod q) :
    residue (c * q) (multiply c z) = ((c * r.val : ℕ) : ZMod (c * q)) ↔
      residue q z = r := by
  let a := (residue (c * q) z).val
  have ha : (a : ZMod (c * q)) = residue (c * q) z := ZMod.natCast_zmod_val _
  have hq : (a : ZMod q) = residue q z := by
    let red := ZMod.castHom (dvd_mul_left q c) (ZMod q)
    rw [← map_natCast red a, ha]
    exact residue_compatible q (c * q) (dvd_mul_left q c) z
  rw [multiply, map_mul, map_natCast, ← ha, ← Nat.cast_mul, ← hq]
  conv_rhs => rw [← ZMod.natCast_zmod_val r]
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left_cancel_iff' (NeZero.ne c)

private theorem image_residue_fiber (c q : ℕ) [NeZero c] [NeZero q] (r : ZMod q) :
    multiply c '' {z | residue q z = r} =
      {z | residue (c * q) z = ((c * r.val : ℕ) : ZMod (c * q))} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (residue_multiply_eq_iff c q x r).mpr hx
  · intro hz
    have hres : residue (c * q) z = ((c * r.val : ℕ) : ZMod (c * q)) := hz
    have hzero : z ∈ zeroClass c := by
      change residue c z = 0
      rw [← residue_compatible c (c * q) (dvd_mul_right c q) z, hres, map_natCast,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨x, rfl⟩ := (range_multiply c).symm ▸ hzero
    exact ⟨x, (residue_multiply_eq_iff c q x r).mp hz, rfl⟩

theorem pushforward : pushforwardStatement := by
  intro c hc
  let ν := (c : ℝ≥0∞) • haar
  have hm := (closedEmbedding_multiply c).measurableEmbedding
  have hp : ν.comap (multiply c) = haar := by
    apply (ApResidueLaws.haarCharacterization.2.2 _).mpr
    intro q hq r
    rw [hm.comap_apply, image_residue_fiber, Measure.smul_apply, haar_residue_mass]
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne c
    have hc_top := ENNReal.natCast_ne_top c
    rw [smul_eq_mul, Nat.cast_mul, ENNReal.mul_inv (Or.inl hc0) (Or.inl hc_top),
      ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  calc
    haar.map (multiply c) = (ν.comap (multiply c)).map (multiply c) :=
      congrArg (Measure.map (multiply c)) hp.symm
    _ = ν.restrict (zeroClass c) := by rw [hm.map_comap, range_multiply]
    _ = (c : ℝ≥0∞) • haar.restrict (zeroClass c) := Measure.restrict_smul _ _ _

end OrdinaryV89.ApDivision
