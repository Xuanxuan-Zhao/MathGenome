import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PeriodicDifference
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set
open scoped ENNReal ComplexInnerProductSpace

namespace ComplexShiftLimits.PeriodicDifference

open ResidueFourierSpec
open private commonModulus finiteResidue_compatible project_surjective primeModulus
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier

noncomputable section

abbrev difference := PeriodicDifferenceSpec.difference

private def step {d : Depth} (a : Residues d) (f : Residues d → Circle) :
    Residues d → Circle := fun x => f (x + a) / f x

private theorem measurePreserving_translate {d : Depth} (a : Residues d) :
    MeasurePreserving (fun x => x + a) (haar d) (haar d) :=
  measurePreserving_add_right (haar d) a

private theorem aemeasurable_step {d : Depth} (a : Residues d) {f : Residues d → Circle}
    (hf : AEMeasurable f (haar d)) : AEMeasurable (step a f) (haar d) :=
  (hf.comp_quasiMeasurePreserving (measurePreserving_translate a).quasiMeasurePreserving).div hf

private theorem eigen_expansion {d : Depth} {a : Residues d} {f : Residues d → Circle}
    (hf : AEMeasurable f (haar d)) {c : Circle}
    (he : ∀ᵐ x ∂haar d, f (x + a) = c * f x) :
    ∃ (v : Lp ℂ 2 (haar d)) (b : HilbertBasis (Character d) ℂ (Lp ℂ 2 (haar d))),
      (v : Residues d → ℂ) =ᵐ[haar d] (fun x => (f x : ℂ)) ∧
      (∀ χ : Character d, (b χ : Residues d → ℂ) =ᵐ[haar d] fun x => (χ.val x : ℂ)) ∧
      ∀ χ : Character d, χ.val a ≠ c → b.repr v χ = 0 := by
  obtain ⟨_, b, hb, _⟩ := ResidueFourier.fourierBasis d
  have hm : MemLp (fun x => (f x : ℂ)) 2 (haar d) :=
    MemLp.of_bound (Circle.measurable_coe.comp_aemeasurable hf).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simp)
  let v := hm.toLp _
  refine ⟨v, b, hm.coeFn_toLp, hb, fun χ hχ => ?_⟩
  let integrand : Residues d → ℂ := fun x => (starRingEnd ℂ) (χ.val x : ℂ) * (f x : ℂ)
  have hi : b.repr v χ = ∫ x, integrand x ∂haar d := by
    rw [b.repr_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb χ, hm.coeFn_toLp] with x hx hv
    rw [hx, hv]
    exact RCLike.inner_apply' _ _
  let t : Residues d ≃ᵐ Residues d := (Homeomorph.addRight a).toMeasurableEquiv
  have hpres : MeasurePreserving t (haar d) (haar d) := measurePreserving_translate a
  have hshift := hpres.integral_comp' (g := integrand)
  have hscaled :
      (fun x => integrand (x + a)) =ᵐ[haar d]
        fun x => ((starRingEnd ℂ) (χ.val a : ℂ) * (c : ℂ)) • integrand x := by
    filter_upwards [he] with x hx
    dsimp [integrand]
    rw [hx, AddChar.map_add_eq_mul]
    push_cast
    simp only [map_mul]
    ring
  change (∫ x, integrand (x + a) ∂haar d) = _ at hshift
  rw [integral_congr_ae hscaled, integral_smul, ← hi, smul_eq_mul] at hshift
  have hn : (starRingEnd ℂ) (χ.val a : ℂ) * (c : ℂ) ≠ 1 := by
    intro h
    apply hχ
    apply Subtype.ext
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_one] at h
    have h' : (χ.val a)⁻¹ * c = 1 := Subtype.ext h
    exact congrArg (fun z : Circle => (z : ℂ)) (inv_mul_eq_one.mp h')
  exact (mul_eq_zero.mp (show ((starRingEnd ℂ) (χ.val a : ℂ) * (c : ℂ) - 1) * b.repr v χ = 0 by
    rw [sub_mul, one_mul, hshift, sub_self])).resolve_left (sub_ne_zero.mpr hn)

private theorem eigen_sum {d : Depth} {a : Residues d} {f : Residues d → Circle}
    (hf : AEMeasurable f (haar d)) {c : Circle}
    (he : ∀ᵐ x ∂haar d, f (x + a) = c * f x)
    (s : Finset (Character d)) (hs : ∀ χ : Character d, χ.val a = c → χ ∈ s) :
    ∃ A : Character d → ℂ, (fun x => (f x : ℂ)) =ᵐ[haar d]
      fun x => ∑ χ ∈ s, A χ * (χ.val x : ℂ) := by
  obtain ⟨v, b, hv, hb, hz⟩ := eigen_expansion hf he
  have hvsum : (∑ χ ∈ s, b.repr v χ • b χ) = v :=
    (hasSum_sum_of_ne_finset_zero fun χ hχ => by
      rw [hz χ (fun h => hχ (hs χ h)), zero_smul]).unique (b.hasSum_repr v)
  refine ⟨fun χ => b.repr v χ, hv.symm.trans ?_⟩
  calc
    (v : Residues d → ℂ) =ᵐ[haar d]
        ((∑ χ ∈ s, b.repr v χ • b χ : Lp ℂ 2 (haar d)) : Residues d → ℂ) := by
      rw [hvsum]
    _ =ᵐ[haar d] (∑ χ ∈ s, fun x => b.repr v χ * (χ.val x : ℂ)) :=
      (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun χ _ =>
        (Lp.coeFn_smul _ _).trans ((hb χ).const_smul (b.repr v χ : ℂ)))
    _ =ᵐ[haar d] _ := Eventually.of_forall fun x => Finset.sum_apply _ _ _

private def toCircle (z : ℂ) : Circle :=
  if h : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr h⟩ else 1

private theorem toCircle_coe (z : Circle) : toCircle (z : ℂ) = z := by
  apply Circle.ext
  simp [toCircle]

private theorem modulus_prime_power (p : Nat.Primes) (q : Modulus (singleDepth p)) :
    q.val = p.val ^ q.val.primeFactorsList.length := by
  apply Nat.eq_prime_pow_of_unique_prime_dvd q.property.1
  intro r hr hdiv
  by_contra hne
  let rp : Nat.Primes := ⟨r, hr⟩
  have hrp : rp ≠ p := fun h => hne (congrArg Subtype.val h)
  have hzero := q.property.2 rp 0 (by simp [singleDepth, hrp])
  exact (not_lt_of_ge hzero) (hr.factorization_pos_of_dvd q.property.1 hdiv)

private theorem invariant_constant (p : Nat.Primes) (L : ℕ) (hL : ¬ p.val ∣ L)
    {f : Residues (singleDepth p) → Circle} (hf : AEMeasurable f (haar (singleDepth p)))
    (he : ∀ᵐ x ∂haar (singleDepth p), f (x + L • allOnes (singleDepth p)) = f x) :
    ∃ c : Circle, f =ᵐ[haar (singleDepth p)] fun _ => c := by
  classical
  let d := singleDepth p
  let η : Character d := ⟨1, continuous_const⟩
  have hη (χ : Character d) (hχ : χ.val (L • allOnes d) = 1) : χ ∈ ({η} : Finset _) := by
    rw [Finset.mem_singleton]
    apply (ResidueFourier.multiplier d).2.2
    obtain ⟨q, ψ, hψ⟩ := ResidueFourier.characterFactor d χ
    let z := χ.val (allOnes d)
    have hzq : z ^ q.val = 1 := by
      dsimp [z]
      rw [hψ, AddChar.compAddMonoidHom_apply, ← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    have hzL : z ^ L = 1 := (AddChar.map_nsmul_eq_pow _ _ _).symm.trans hχ
    have hcop : q.val.Coprime L := by
      rw [modulus_prime_power p q]
      exact ((p.property.coprime_iff_not_dvd).2 hL).pow_left _
    have horder := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzq) (orderOf_dvd_of_pow_eq_one hzL)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at horder
    exact orderOf_eq_one_iff.mp horder
  obtain ⟨A, hA⟩ := eigen_sum hf
    (by simpa only [one_mul] using he : ∀ᵐ x ∂haar d, f (x + L • allOnes d) = 1 * f x)
    {η} hη
  refine ⟨toCircle (A η), ?_⟩
  filter_upwards [hA] with x hx
  have : (f x : ℂ) = A η := by simpa [η] using hx
  rw [← this, toCircle_coe]

private theorem eigen_finite {d : Depth} {f : Residues d → Circle}
    (hf : AEMeasurable f (haar d)) {n : ℕ} (hn : 0 < n) {c : Circle}
    (he : ∀ᵐ x ∂haar d, f (x + n • allOnes d) = c * f x) :
    ∃ (q : Modulus d) (g : ZMod q.val → Circle),
      f =ᵐ[haar d] fun x => g (finiteResidue q x) := by
  classical
  let S := {χ : Character d | χ.val (n • allOnes d) = c}
  have hS : S.Finite := by
    let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C (c : ℂ)
    apply Set.Finite.of_injOn (f := fun χ : Character d => (χ.val (allOnes d) : ℂ))
      (t := {z | P.IsRoot z}) ?_ ?_
      (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn _))
    · intro χ hχ
      have hpow : χ.val (allOnes d) ^ n = c :=
        (AddChar.map_nsmul_eq_pow _ _ _).symm.trans hχ
      simpa [P, Polynomial.IsRoot, ← Circle.coe_pow] using sub_eq_zero.mpr (congrArg (fun z : Circle => (z : ℂ)) hpow)
    · intro χ _ ψ _ h
      exact (ResidueFourier.multiplier d).2.2 (Circle.coe_injective h)
  let s := hS.toFinset
  obtain ⟨A, hA⟩ := eigen_sum hf he s (fun χ hχ => hS.mem_toFinset.mpr hχ)
  choose q ψ hψ using ResidueFourier.characterFactor d
  obtain ⟨r, hr⟩ := commonModulus (s.image q)
  have hd (χ : Character d) (hχ : χ ∈ s) : (q χ).val ∣ r.val :=
    hr (q χ) (Finset.mem_image_of_mem _ hχ)
  let G (a : ZMod r.val) : ℂ :=
    ∑ χ ∈ s.attach, A χ.val * (ψ χ.val (ZMod.castHom (hd χ.val χ.property) _ a) : ℂ)
  refine ⟨r, fun a => toCircle (G a), ?_⟩
  filter_upwards [hA] with x hx
  have hG : G (finiteResidue r x) = (f x : ℂ) := by
    rw [hx, ← Finset.sum_attach s (fun χ => A χ * (χ.val x : ℂ))]
    apply Finset.sum_congr rfl
    intro χ _
    rw [finiteResidue_compatible, hψ, AddChar.compAddMonoidHom_apply]
  rw [hG, toCircle_coe]

private theorem step_comm {d : Depth} (a b : Residues d) (f : Residues d → Circle) :
    step a (step b f) = step b (step a f) := by
  funext x
  simp only [step, add_assoc]
  rw [add_comm b a, div_div_div_comm]

private theorem step_of_periodic_difference (p : Nat.Primes) (L : ℕ) (hL : ¬ p.val ∣ L)
    {f : Residues (singleDepth p) → Circle}
    (hf : AEMeasurable f (haar (singleDepth p)))
    (hperiod : ∃ (q : Modulus (singleDepth p)) (g : ZMod q.val → Circle),
      step (L • allOnes (singleDepth p)) f =ᵐ[haar (singleDepth p)]
        fun x => g (finiteResidue q x)) :
    ∃ (q : Modulus (singleDepth p)) (g : ZMod q.val → Circle),
      f =ᵐ[haar (singleDepth p)] fun x => g (finiteResidue q x) := by
  obtain ⟨q, g, hg⟩ := hperiod
  let d := singleDepth p
  let a := L • allOnes d
  let b := q.val • a
  have hb : finiteResidue q b = 0 := by
    change finiteResidue q (q.val • a) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hh : step a (step b f) =ᵐ[haar d] fun _ => 1 := by
    rw [step_comm]
    filter_upwards [hg, (measurePreserving_translate b).quasiMeasurePreserving.ae_eq_comp hg]
      with x hx hxb
    change step a f (x + b) = g (finiteResidue q (x + b)) at hxb
    change step a f (x + b) / step a f x = 1
    rw [hxb, hx, map_add, hb, add_zero, div_self']
  obtain ⟨c, hc⟩ := invariant_constant p L hL (aemeasurable_step b hf) (by
    filter_upwards [hh] with x hx
    exact div_eq_one.mp hx)
  have hn : 0 < q.val * L := Nat.mul_pos (Nat.pos_of_ne_zero q.property.1)
    (Nat.pos_of_ne_zero (fun h => hL (h ▸ dvd_zero _)))
  apply eigen_finite hf hn (c := c)
  filter_upwards [hc] with x hx
  rw [Nat.mul_comm q.val L, mul_nsmul]
  exact div_eq_iff_eq_mul.mp hx

private theorem residue_finitePeriod (p : Nat.Primes) (L k : ℕ) (hL : ¬ p.val ∣ L)
    (f : Residues (singleDepth p) → Circle) (hf : AEMeasurable f (haar (singleDepth p)))
    (c : Circle) (hc : (step (L • allOnes (singleDepth p)))^[k + 1] f
      =ᵐ[haar (singleDepth p)] fun _ => c) :
    ∃ (q : Modulus (singleDepth p)) (g : ZMod q.val → Circle),
      f =ᵐ[haar (singleDepth p)] fun x => g (finiteResidue q x) := by
  induction k generalizing f with
  | zero =>
    apply eigen_finite hf (n := L) (Nat.pos_of_ne_zero (fun h => hL (h ▸ dvd_zero _))) (c := c)
    filter_upwards [hc] with x hx
    rw [Function.iterate_one] at hx
    exact div_eq_iff_eq_mul.mp hx
  | succ k ih =>
    apply step_of_periodic_difference p L hL hf
    exact ih _ (aemeasurable_step _ hf) (by rwa [Function.iterate_succ_apply] at hc)

theorem finitePeriod : PeriodicDifferenceSpec.finitePeriodStatement := by
  intro p L k hL H hH h
  obtain ⟨c, hc⟩ := h
  let d := singleDepth p
  obtain ⟨E, hE, hEi, hmp, hproj⟩ := ResidueFourier.primeModel p
  let M : Residues d ≃ᵐ OrdinaryV89.PrimeIntegers p :=
    { E.toEquiv with measurable_toFun := hE.measurable, measurable_invFun := hEi.measurable }
  have hM : MeasurePreserving M (haar d) (LocalUniformity.Compatible.haar p.val) := hmp
  have ha : E (L • allOnes d) = (L : OrdinaryV89.PrimeIntegers p) := by
    rw [map_nsmul]
    change L • E (project d (ResidueSpec.diagonal 1)) = _
    rw [hproj]
    change L • (1 : OrdinaryV89.PrimeIntegers p) = _
    exact nsmul_one L
  have hiterate (j : ℕ) (F : OrdinaryV89.PrimeIntegers p → Circle) :
      (step (L • allOnes d))^[j] (F ∘ E) = ((difference p L)^[j] F) ∘ E := by
    induction j generalizing F with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      -- Commute one difference with the coordinate equivalence.
      have heq : step (L • allOnes d) (F ∘ E) = (difference p L F) ∘ E := by
        funext x
        simp only [step, Function.comp_apply, PeriodicDifferenceSpec.difference, map_add, ha]
      rw [heq, ih]
  have hcomp : (step (L • allOnes d))^[k + 1] (H ∘ E) =ᵐ[haar d] fun _ => c := by
    rw [hiterate]
    exact hM.quasiMeasurePreserving.ae_eq_comp hc
  obtain ⟨q, g, hg⟩ := residue_finitePeriod p L k hL (H ∘ E)
    (hH.comp_quasiMeasurePreserving hM.quasiMeasurePreserving) c hcomp
  obtain ⟨e, he⟩ : ∃ e : ℕ, q.val = p.val ^ e := ⟨_, modulus_prime_power p q⟩
  have hq : q = primeModulus p e (by simp [singleDepth]) := Subtype.ext he
  subst q
  have hres (x : Residues d) : finiteResidue (primeModulus p e (by simp [d, singleDepth])) x =
      LocalUniformity.Compatible.residue p.val e (E x) := by
    obtain ⟨z, rfl⟩ := project_surjective d x
    rw [hproj]
    exact OrdinaryV89.ProfiniteInt.residue_at_prime_power p e z
  have hback := (hM.symm M).quasiMeasurePreserving.ae_eq_comp hg
  refine ⟨e, g, ?_⟩
  filter_upwards [hback] with y hy
  change H (E (E.symm y)) =
    g (finiteResidue (primeModulus p e (by simp [singleDepth])) (E.symm y)) at hy
  rwa [hres, E.apply_symm_apply] at hy

end
end ComplexShiftLimits.PeriodicDifference
