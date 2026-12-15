import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCyclicProjectors
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFourier

open LocalUniformity
open scoped BigOperators InnerProductSpace

namespace OrdinaryV89.ApCyclicProjectors

noncomputable section

open ApCyclicProjectorsSpec hiding projector
local notation "χ" => ApFourierSpec.cyclicCharacters

def projector : projectorType := ApCyclicProjectorsSpec.projector

private theorem sum_residues {d : ℕ} [NeZero d] {A : Type*} [AddCommMonoid A]
    (F : ZMod d → A) :
    (∑ j : ZMod d, F j) = ∑ j ∈ Finset.range d, F (j : ZMod d) := by
  refine Finset.sum_nbij' ZMod.val (fun j : ℕ => (j : ZMod d)) ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr j.val_lt
  · simp
  · intro j _
    exact ZMod.natCast_zmod_val j
  · intro j hj
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro j _
    rw [ZMod.natCast_zmod_val]

private theorem char_phase {d : ℕ} [NeZero d] (a x : ZMod d) :
    χ d a x = additivePhase ((a.val : ℝ) * (x.val : ℝ) / (d : ℝ)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    ApFourier.cyclicPhase d (a.val : ℤ) (x.val : ℤ)

private theorem char_negative_phase {d : ℕ} [NeZero d] (a : ZMod d) (j : ℕ) :
    χ d a (-(j : ZMod d)) = additivePhase (-(a.val : ℝ) * (j : ℝ) / (d : ℝ)) := by
  simpa only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val, neg_mul, mul_neg] using
    ApFourier.cyclicPhase d (a.val : ℤ) (-(j : ℤ))

theorem projectorFormula : projectorFormulaStatement := by
  intro d _ E _ _ U a
  unfold ApCyclicProjectorsSpec.projector
  rw [sum_residues]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [char_negative_phase, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

section Algebra

variable {d : ℕ} [NeZero d] {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (U : Module.End ℂ E)
local notation "P" => ApCyclicProjectorsSpec.projector d U

private theorem apply_projector (a : ZMod d) (f : E) :
    P a f = (d : ℂ)⁻¹ • ∑ j : ZMod d, χ d a (-j) • (U ^ j.val) f := by
  simp [ApCyclicProjectorsSpec.projector, LinearMap.sum_apply]

private theorem eigen (hU : U ^ d = 1) (a : ZMod d) :
    U * P a = χ d a 1 • P a := by
  ext f
  change U (P a f) = χ d a 1 • P a f
  rw [apply_projector, map_smul, map_sum, smul_comm (χ d a 1)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun j => ?_)
  change U (χ d a (-j) • (U ^ j.val) f) =
    χ d a 1 • (χ d a (-(j + 1)) • (U ^ (j + 1).val) f)
  rw [map_smul, smul_smul, ← AddChar.map_add_eq_mul]
  have hindex : (1 : ZMod d) + -(j + 1) = -j := by abel
  have hpow : U * U ^ j.val = U ^ (j + 1).val := by
    rw [← pow_succ', ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod, pow_eq_pow_mod (j.val + 1) hU]
  rw [hindex, ← hpow, Module.End.mul_apply]

private theorem normalized_points (j : ZMod d) :
    (d : ℂ)⁻¹ * (∑ a : ZMod d, χ d a (-j)) = if j = 0 then 1 else 0 := by
  classical
  have h := ApFourier.pointOrthogonality (-j) (0 : ZMod d)
  change (𝔼 ψ : AddChar (ZMod d) ℂ, ψ (-j) * conjugate (ψ 0)) = _ at h
  rw [Fintype.expect_eq_sum_div_card] at h
  simp only [AddChar.map_zero_eq_one, conjugate, star_one, mul_one, neg_eq_zero] at h
  rw [← div_eq_inv_mul]
  rw [← Fintype.card_congr (χ d), ZMod.card] at h
  rw [Fintype.sum_equiv (χ d) (fun a => χ d a (-j)) (fun ψ => ψ (-j))
    (fun _ => rfl)]
  exact h

private theorem resolution : (∑ a : ZMod d, P a) = 1 := by
  classical
  unfold ApCyclicProjectorsSpec.projector
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
  simp_rw [← Finset.sum_smul, smul_smul, normalized_points]
  rw [Finset.sum_eq_single (0 : ZMod d)]
  · simp [ZMod.val_zero]
  · intro j _ hj
    simp [hj]
  · simp

private theorem conj_char (a j : ZMod d) : conjugate (χ d a j) = χ d a (-j) := by
  have h : χ d a j * conjugate (χ d a j) = 1 := by
    simpa [conjugate, ApFourier.unitary (χ d a) j] using Complex.mul_conj' (χ d a j)
  have h' : χ d a j * χ d a (-j) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans h'.symm)

private theorem normalized_characters (a b : ZMod d) :
    (d : ℂ)⁻¹ * (∑ j : ZMod d, χ d a j * χ d b (-j)) =
      if a = b then 1 else 0 := by
  classical
  have h := ApFourier.characterOrthogonality (χ d a) (χ d b)
  change (𝔼 j : ZMod d, χ d a j * conjugate (χ d b j)) = _ at h
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul] at h
  simpa only [conj_char, Equiv.apply_eq_iff_eq] using h

private theorem char_pow (a : ZMod d) (n : ℕ) :
    χ d a (n : ZMod d) = (χ d a 1) ^ n := by
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow]

private theorem composition (hU : U ^ d = 1) (a b : ZMod d) :
    P b * P a = if a = b then P a else 0 := by
  classical
  ext f
  change P b (P a f) = (if a = b then P a else 0) f
  have he : U (P a f) = χ d a 1 • P a f :=
    congrArg (fun A : Module.End ℂ E => A f) (eigen U hU a)
  have hp (n : ℕ) : (U ^ n) (P a f) = (χ d a 1) ^ n • P a f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, he, map_smul, ih,
        pow_succ', smul_smul]
  rw [apply_projector]
  simp_rw [hp, ← char_pow, ZMod.natCast_zmod_val, smul_smul]
  simp_rw [mul_comm (χ d b (-_)) (χ d a _)]
  rw [← Finset.sum_smul, smul_smul, normalized_characters]
  split <;> simp

end Algebra

private theorem char_generator_phase {d : ℕ} [NeZero d] (a : ZMod d) :
    χ d a 1 = additivePhase ((a.val : ℝ) / (d : ℝ)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, mul_one] using
    ApFourier.cyclicPhase d (a.val : ℤ) 1

private theorem char_generator_injective {d : ℕ} [NeZero d] :
    Function.Injective (fun a : ZMod d => χ d a 1) := by
  intro a b hab
  change χ d a 1 = χ d b 1 at hab
  apply (χ d).injective
  ext j
  rw [← ZMod.natCast_zmod_val j, char_pow, char_pow, hab]

theorem periodic : periodicStatement := by
  classical
  intro d _ H _ _ U hinner hU
  let P := ApCyclicProjectorsSpec.projector d U
  have he := eigen U hU
  have hcomp := composition U hU
  have hresolution := resolution (d := d) U
  have hsum (x : H) : ∑ a : ZMod d, P a x = x := by
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using
      congrArg (fun T : Module.End ℂ H => T x) hresolution
  have horth (a b : ZMod d) (hab : a ≠ b) (x y : H) :
      ⟪P a x, P b y⟫_ℂ = 0 := by
    have ha : U (P a x) = χ d a 1 • P a x :=
      congrArg (fun T : Module.End ℂ H => T x) (he a)
    have hb : U (P b y) = χ d b 1 • P b y :=
      congrArg (fun T : Module.End ℂ H => T y) (he b)
    have hone : star (χ d a 1) * χ d a 1 = 1 := by
      simpa [ApFourier.unitary (χ d a) 1] using Complex.conj_mul' (χ d a 1)
    have hne : star (χ d a 1) * χ d b 1 - 1 ≠ 0 := by
      intro h
      exact hab (char_generator_injective
        (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hone)
          (hone.trans (sub_eq_zero.mp h).symm)))
    have hi := hinner (P a x) (P b y)
    rw [ha, hb, inner_smul_left, inner_smul_right] at hi
    apply (mul_eq_zero.mp ?_).resolve_left hne
    change (starRingEnd ℂ (χ d a 1) * χ d b 1 - 1) * ⟪P a x, P b y⟫_ℂ = 0
    rw [sub_mul, one_mul, mul_assoc, hi, sub_self]
  have hsym (a : ZMod d) : (P a).IsSymmetric := by
    intro x y
    calc
      ⟪P a x, y⟫_ℂ = ∑ b : ZMod d, ⟪P a x, P b y⟫_ℂ := by
        rw [← inner_sum, hsum]
      _ = ⟪P a x, P a y⟫_ℂ := by
        refine Finset.sum_eq_single a (fun b _ h => horth a b h.symm x y) (by simp)
      _ = ∑ b : ZMod d, ⟪P b x, P a y⟫_ℂ := by
        symm
        refine Finset.sum_eq_single a (fun b _ h => horth b a h x y) (by simp)
      _ = ⟪x, P a y⟫_ℂ := by rw [← sum_inner, hsum]
  refine ⟨hsym, ?_, hresolution, hcomp, ?_⟩
  · intro a
    simpa only [char_generator_phase] using he a
  · intro f
    have hidem (a : ZMod d) : P a (P a f) = P a f := by
      simpa only [ite_true, Module.End.mul_apply] using
        congrArg (fun T : Module.End ℂ H => T f) (hcomp a a)
    calc
      (∑ a : ZMod d, ‖P a f‖ ^ 2) = ∑ a : ZMod d, Complex.re ⟪P a f, P a f⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro a _
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (P a f)).symm
      _ = Complex.re (∑ a : ZMod d, ⟪f, P a f⟫_ℂ) := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hsym a f (P a f), hidem a]
      _ = ‖f‖ ^ 2 := by
        rw [← inner_sum, hsum]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) f

theorem restrictProjector : restrictProjectorStatement := by
  intro d _ E _ _ U S hS a f
  simp only [apply_projector, Submodule.coe_smul, Submodule.coe_sum,
    Module.End.pow_restrict _ hS, LinearMap.coe_restrict_apply]

theorem hilbertAdjoint : hilbertAdjointStatement := by
  classical
  intro d _ H _ _ _ U h a
  obtain ⟨hsym, _, _, _, hnorm⟩ := h
  let A := ApCyclicProjectorsSpec.projector d U a
  have hbound (x : H) : ‖A x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    have hs := Finset.single_le_sum
      (f := fun b : ZMod d => ‖ApCyclicProjectorsSpec.projector d U b x‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    rw [hnorm] at hs
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  exact ⟨A.mkContinuous 1 hbound, rfl, (hsym a).clm_adjoint_eq⟩

theorem invariantSubspace : invariantSubspaceStatement := by
  intro d _ H _ _ U S hS hperiod
  apply periodic
  · intro x y
    exact U.inner_map_map (x : H) (y : H)
  · ext x
    rw [Module.End.pow_restrict _ hS, LinearMap.coe_restrict_apply]
    exact hperiod x x.property

private theorem mem_fixedSpace {H : Type*} [AddCommGroup H] [Module ℂ H]
    (d : ℕ) (U : Module.End ℂ H) (x : H) :
    x ∈ fixedSpace d U ↔ (U ^ d) x = x := by
  simp [fixedSpace, sub_eq_zero]

theorem fixedSpaceProjectors : fixedSpaceStatement := by
  intro d _ H _ _ U z hz
  dsimp only
  let V : Module.End ℂ H := z • U.toLinearEquiv.toLinearMap
  have hV (x : H) (hx : x ∈ fixedSpace d V) : V x ∈ fixedSpace d V := by
    rw [mem_fixedSpace] at hx ⊢
    change (V ^ d * V) x = V x
    rw [(Commute.refl V).pow_left d |>.eq, Module.End.mul_apply, hx]
  refine ⟨hV, periodic _ _ ?_ ?_⟩
  · intro x y
    change ⟪z • U (x : H), z • U (y : H)⟫_ℂ = ⟪(x : H), (y : H)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, ← mul_assoc,
      show (starRingEnd ℂ) z * z = 1 by simpa [hz] using Complex.conj_mul' z,
      one_mul, U.inner_map_map]
  · ext x
    rw [Module.End.pow_restrict _ hV, LinearMap.coe_restrict_apply]
    exact (mem_fixedSpace d V x).mp x.property

theorem hilbertFixedSpace : hilbertFixedSpaceStatement := by
  intro d _ H _ _ _ U z hz
  obtain ⟨hV, hlaws⟩ := fixedSpaceProjectors d U z hz
  let T : H →L[ℂ] H := z • U.toLinearIsometry.toContinuousLinearMap
  have hker : fixedSpace d (z • U.toLinearEquiv.toLinearMap) = (T ^ d - 1).ker := by
    unfold fixedSpace
    congr 1
    simp [T, ContinuousLinearMap.toLinearMap_pow]
    rfl
  have hclosed : IsClosed (fixedSpace d (z • U.toLinearEquiv.toLinearMap) : Set H) := by
    rw [hker]
    exact (T ^ d - 1).isClosed_ker
  let hComplete := hclosed.completeSpace_coe
  exact ⟨hV, hlaws, hComplete, hilbertAdjoint d _ hlaws⟩

private theorem translate_pow {G : Type*} [AddMonoid G] (s : G) (n : ℕ)
    (f : G → ℂ) (x : G) :
    (translate s ^ n) f x = f (x + n • s) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (translate s ^ n) f (x + s) = f (x + (n + 1) • s)
    rw [ih, succ_nsmul', add_assoc]

private theorem orbit_projector {G : Type*} [AddMonoid G] {d : ℕ} [NeZero d]
    (a : ZMod d) (s : G) (f : G → ℂ) (x : G) (t : ZMod d) (g : ZMod d → ℂ)
    (horbit : ∀ j : ZMod d, f (x + j.val • s) = g (j + t)) :
    ApCyclicProjectorsSpec.projector d (translate s) a f x = fourierTerm d a g t := by
  rw [apply_projector]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translate_pow, horbit]
  unfold fourierTerm
  rw [← char_phase, mul_left_comm, Finset.mul_sum (s := Finset.range d)]
  congr 1
  calc
    (∑ j : ZMod d, χ d a (-j) * g (j + t)) =
        ∑ j : ZMod d, χ d a t * (g j * χ d a (-j)) := by
      refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun j => ?_)
      change χ d a (-j) * g (j + t) = χ d a t * (g (j + t) * χ d a (-(j + t)))
      have h : t + -(j + t) = -j := by abel
      rw [mul_left_comm, ← AddChar.map_add_eq_mul, h, mul_comm]
    _ = ∑ j ∈ Finset.range d, χ d a t * (g (j : ZMod d) *
          additivePhase (-(a.val : ℝ) * (j : ℝ) / (d : ℝ))) := by
      rw [sum_residues]
      simp only [char_negative_phase]

theorem shift : shiftStatement := by
  intro d _ a f x
  apply orbit_projector a 1 f x x f
  intro j
  rw [nsmul_one, ZMod.natCast_zmod_val, add_comm]

theorem shiftFourier : shiftFourierStatement := by
  intro d _ a f x
  rw [shift d a f x]
  unfold fourierTerm
  rw [← char_phase, mul_comm]
  congr 1
  change (d : ℂ)⁻¹ * (∑ j ∈ Finset.range d,
    f (j : ZMod d) * additivePhase (-(a.val : ℝ) * (j : ℝ) / (d : ℝ))) =
      𝔼 j : ZMod d, f j * conjugate (χ d a j)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_inv_mul, sum_residues]
  simp only [conj_char, char_negative_phase]

theorem coordinateShift : coordinateShiftStatement := by
  intro ι _ _ d _ i a f x
  apply orbit_projector a (Pi.single i 1) f x (x i) (fun t => f (Function.update x i t))
  intro j
  congr 1
  funext k
  by_cases h : k = i
  · subst k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self,
      nsmul_one, ZMod.natCast_zmod_val, add_comm]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, nsmul_zero, add_zero,
      Function.update_of_ne h]

end

end OrdinaryV89.ApCyclicProjectors
