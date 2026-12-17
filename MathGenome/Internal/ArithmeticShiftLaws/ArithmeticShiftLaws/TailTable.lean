import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RegularExtension
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeSpaces
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteRank
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailTable
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev TailTable := TailTableSpec.TailTable
abbrev IsTailTable := TailTableSpec.IsTailTable

private abbrev Coefficients := ℕ →₀ ℂ

private def generator (k : ℕ) : Coefficients := Finsupp.single k 1

private theorem ext_on_generators {ι M : Type} [Finite ι] [AddCommMonoid M] [Module ℂ M]
    {f g : MultilinearMap ℂ (fun _ : ι => Coefficients) M}
    (h : ∀ k : ι → ℕ, f (fun i => generator (k i)) = g (fun i => generator (k i))) :
    f = g :=
  Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    (by simpa only [Finsupp.coe_basisSingleOne, generator] using h)

/-- A relation in one coordinate can be tested with generators in the other coordinates. -/
private theorem zero_on_update {ι M : Type} [Finite ι] [DecidableEq ι]
    [AddCommMonoid M] [Module ℂ M]
    (f : MultilinearMap ℂ (fun _ : ι => Coefficients) M) (p : ι) (c : Coefficients)
    (h : ∀ k : ι → ℕ, f (Function.update (fun i => generator (k i)) p c) = 0)
    (x : ι → Coefficients) : f (Function.update x p c) = 0 := by
  let L : Coefficients →ₗ[ℂ] Coefficients := (Finsupp.lapply 0).smulRight c
  let g : ι → Coefficients →ₗ[ℂ] Coefficients := Function.update (fun _ => LinearMap.id) p L
  have hg (y : ι → Coefficients) :
      (fun i => g i (y i)) = Function.update y p (y p 0 • c) := by
    funext i
    by_cases hi : i = p
    · subst i
      simp [g, L]
    · simp [g, Function.update_of_ne hi]
  have hz : f.compLinearMap g = 0 := by
    apply ext_on_generators
    intro k
    simp only [MultilinearMap.compLinearMap_apply, zero_apply]
    rw [hg, f.map_update_smul, h, smul_zero]
  have he := DFunLike.congr_fun hz (Function.update x p (generator 0))
  simpa [MultilinearMap.compLinearMap_apply, hg, generator, Function.update_idem] using he

/-- Replace the inputs one coordinate at a time, using vanishing on each kernel. -/
private theorem multilinear_congr_of_ker {ι M : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M]
    (f : MultilinearMap ℂ (fun _ : ι => Coefficients) M)
    (E : ι → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (q : ∀ i, Coefficients →ₗ[ℂ] E i)
    (hk : ∀ (p : ι) c, q p c = 0 → ∀ x, f (Function.update x p c) = 0)
    (x y : ι → Coefficients) (hxy : ∀ i, q i (x i) = q i (y i)) : f x = f y := by
  let mixed (s : Finset ι) (i : ι) := if i ∈ s then y i else x i
  have h (s : Finset ι) : f (mixed s) = f x := by
    induction s using Finset.induction_on with
    | empty => simp [mixed]
    | @insert p s hp ih =>
      have he (a : Coefficients) :
          f (Function.update (mixed s) p a) =
            f (Function.update (mixed s) p (x p)) +
              f (Function.update (mixed s) p (a - x p)) := by
        rw [← f.map_update_add, add_sub_cancel]
      have h₁ : mixed (insert p s) = Function.update (mixed s) p (y p) := by
        funext i
        by_cases hi : i = p
        · subst i; simp [mixed]
        · simp [mixed, Finset.mem_insert, hi]
      have h₂ : Function.update (mixed s) p (x p) = mixed s := by
        rw [← Function.update_eq_self p (mixed s)]
        simp [mixed, hp, Function.update_idem]
      rw [h₁, he, h₂, hk p _ (by rw [map_sub, hxy, sub_self]), add_zero, ih]
  simpa [mixed] using (h Finset.univ).symm

private def primeTupleProduct {Q : Finset ℕ} (k : Q → ℕ) : ℕ :=
  ∏ p : Q, p.val ^ k p

private theorem primeTupleProduct_pos {Q : Finset ℕ} (hQ : IsPrimeSet Q) (k : Q → ℕ) :
    0 < primeTupleProduct k :=
  Finset.prod_pos fun p _ => pow_pos (hQ p.val p.property).pos _

private theorem primeTupleProduct_supported {Q : Finset ℕ} (hQ : IsPrimeSet Q) (k : Q → ℕ) :
    SupportedOnPrimes (primeTupleProduct k) Q := by
  intro p hp hd
  obtain ⟨q, _, hq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hQ q.val q.property)).mp (hp.dvd_of_dvd_pow hq)
  exact he ▸ q.property

private theorem exponent_primeTupleProduct {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (k : Q → ℕ) (p : Q) : primeExponent p.val (primeTupleProduct k) = k p := by
  classical
  change (∏ q : Q, q.val ^ k q).factorization p.val = k p
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ (hQ q.val q.property).ne_zero),
    Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (hQ p.val p.property)
  · intro q _ hqp
    rw [(hQ q.val q.property).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hqp (Subtype.ext h.symm)
  · simp

private theorem primeTupleProduct_exponents {Q : Finset ℕ} (s : ℕ)
    (hs : 0 < s) (hsQ : SupportedOnPrimes s Q) :
    primeTupleProduct (fun p : Q => primeExponent p.val s) = s := by
  classical
  change (∏ p : Q, (fun q : ℕ => q ^ s.factorization q) p.val) = s
  refine (Finset.prod_coe_sort Q (fun q : ℕ => q ^ s.factorization q)).trans ?_
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hs.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  symm
  apply Finset.prod_subset
  · intro p hp
    exact hsQ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro p _ hp
    change p ^ s.factorization p = 1
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

private theorem primeTupleProduct_update {Q : Finset ℕ} (k : Q → ℕ) (p : Q) (n : ℕ)
    [DecidableEq Q] :
    primeTupleProduct (Function.update k p n) =
      p.val ^ n * ∏ q ∈ (Finset.univ : Finset Q).erase p, q.val ^ k q := by
  unfold primeTupleProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun q hq => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]

/-- Prescribe the evaluation of each exponent tuple on the free coordinate spaces. -/
private def freeTable (F : ℕ → ℂ) {Q : Finset ℕ} (hQ : IsPrimeSet Q) :
    MultilinearMap ℂ (fun _ : Q => Coefficients) (RowDual F →ₗ[ℂ] ℂ) := by
  classical
  exact (MultilinearMap.fromDFinsuppEquiv (fun _ : Q => ℕ) ℂ (fun k =>
    (MultilinearMap.mkPiRing ℂ Q
      (Module.Dual.eval ℂ (rowSpace F) (row F ⟨primeTupleProduct k, primeTupleProduct_pos hQ k⟩)))))
    |>.compLinearMap (fun _ => (finsuppLequivDFinsupp ℂ).toLinearMap)

private theorem freeTable_generator (F : ℕ → ℂ) {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (k : Q → ℕ) (w : RowDual F) :
    freeTable F hQ (fun p => generator (k p)) w =
      w (row F ⟨primeTupleProduct k, primeTupleProduct_pos hQ k⟩) := by
  classical
  simp [freeTable, generator, Finsupp.toDFinsupp_single]

private theorem freeTable_relation (F : ℕ → ℂ) {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (I : GermsSpec.IntrinsicData F) (h₀ : (Q : Set ℕ) = exceptionalPrimes F)
    (hspan : Submodule.span ℂ {w | ∃ v : ℕ, 0 < v ∧ Avoids v Q ∧ regularTailMap F I Q v = w} = ⊤)
    (p : Q) (c : Coefficients)
    (hc : Finsupp.linearCombination ℂ (primeSpaceLabel F p.val) c = 0)
    (x : Q → Coefficients) : freeTable F hQ (Function.update x p c) = 0 := by
  classical
  apply zero_on_update _ _ _ ?_ x
  intro k
  let f := (freeTable F hQ).toLinearMap (fun i => generator (k i)) p
  change f c = 0
  -- The tail values span the dual, so each relation can be tested at those values.
  apply LinearMap.ext_on hspan
  rintro _ ⟨v, hv, hvQ, rfl⟩
  let a := ∏ q ∈ (Finset.univ : Finset Q).erase p, q.val ^ k q
  have ha : 0 < a := Finset.prod_pos fun q _ => pow_pos (hQ q.val q.property).pos _
  have hpa : ¬ p.val ∣ a := by
    apply (hQ p.val p.property).prime.not_dvd_finsetProd
    intro q hq hd
    have h := (Nat.prime_dvd_prime_iff_eq (hQ p.val p.property) (hQ q.val q.property)).mp
      ((hQ p.val p.property).dvd_of_dvd_pow hd)
    exact Finset.ne_of_mem_erase hq (Subtype.ext h.symm)
  let n : PrimeSliceIndex p.val :=
    ⟨⟨a * v, Nat.mul_pos ha hv⟩, fun hd =>
      ((hQ p.val p.property).dvd_mul.mp hd).elim hpa (hvQ p.val p.property)⟩
  let ev : (RowDual F →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    Module.Dual.eval ℂ (RowDual F) (regularTailMap F I Q v)
  -- With the other coordinates fixed, this is an evaluation of the original prime slice.
  let sliceEv : (PrimeSliceIndex p.val → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj n
  have he : ev.comp f =
      sliceEv.comp (Finsupp.linearCombination ℂ (primeSlice F p.val)) := by
    apply Finsupp.basisSingleOne.ext
    intro j
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
      Finsupp.linearCombination_single, one_smul]
    have hu :
        Function.update (fun i => generator (k i)) p (generator j) =
          fun i => generator ((Function.update k p j) i) := by
      funext i
      by_cases hi : i = p
      · subst i; simp
      · simp [Function.update_of_ne hi]
    change freeTable F hQ (Function.update (fun i => generator (k i)) p (generator j))
      (regularTailMap F I Q v) = F (p.val ^ j * (a * v))
    rw [hu, freeTable_generator, ← regularTailMap_normal F I Q h₀ _
      _ (primeTupleProduct_pos hQ _) (primeTupleProduct_supported hQ _) hv hvQ,
      primeTupleProduct_update, mul_assoc]
  have ht := LinearMap.congr_fun he c
  change (f c) (regularTailMap F I Q v) = 0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, primeSlice_relation F p.val c hc, map_zero] at ht
  exact ht

theorem existsUnique_tailTable : TailTableSpec.existsUnique_tailTableStatement := by
  classical
  intro F _ hr Q h₀
  obtain ⟨_, A, _, _, _, _, V, L, hrep⟩ :=
    (finiteCoprimeRank_iff_inScalarClass F).mp hr
  obtain ⟨P, hP, _⟩ := exists_minimal_stablePrimeSet V
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V P hrep.1 hP
  obtain ⟨U⟩ := exists_tailIdentification F V L P W hW hrep hP
  let I : GermsSpec.IntrinsicData F := ⟨U.algebra, tailAlgebra_regular_mul U hP hrep.1⟩
  have hQ : IsPrimeSet Q := by
    intro p hp
    have he : p ∈ GermsSpec.exceptionalPrimes F := by
      rw [← h₀]
      exact hp
    exact he.1
  have hspan := regularTailMap_span U hP hrep.1 I Q Q h₀ hQ (Finset.Subset.refl Q)
  let q (p : Q) := Finsupp.linearCombination ℂ (primeSpaceLabel F p.val)
  have hsurj (p : Q) : Function.Surjective (q p) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, primeSpaceLabel_span]
  choose j hj using fun p =>
    (q p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hsurj p))
  have hj' (p : Q) (z : PrimeSpace F p.val) : q p (j p z) = z :=
    LinearMap.congr_fun (hj p) z
  let f := freeTable F hQ
  let T : TailTable F Q := f.compLinearMap j
  have hT : IsTailTable F Q T := by
    intro s hs hsQ w
    let k (p : Q) := primeExponent p.val s
    have he := multilinear_congr_of_ker f _ q
      (freeTable_relation F hQ I h₀ hspan)
      (fun p => j p (primeSpaceLabel F p.val (k p))) (fun p => generator (k p))
      (fun p => by simp [hj', q, generator])
    change f (fun p => j p (primeSpaceLabel F p.val (k p))) w = _
    rw [he, freeTable_generator]
    exact congrArg (fun n : ℕ+ => w (row F n))
      (Subtype.ext (primeTupleProduct_exponents s hs hsQ))
  refine ⟨T, hT, fun S hS => ?_⟩
  apply MultilinearMap.compLinearMap_injective q hsurj
  apply ext_on_generators
  intro k
  simp only [MultilinearMap.compLinearMap_apply, q, generator,
    Finsupp.linearCombination_single, one_smul]
  apply LinearMap.ext
  intro w
  have hS' := hS (primeTupleProduct k) (primeTupleProduct_pos hQ k)
    (primeTupleProduct_supported hQ k) w
  have hT' := hT (primeTupleProduct k) (primeTupleProduct_pos hQ k)
    (primeTupleProduct_supported hQ k) w
  simpa only [exponent_primeTupleProduct hQ] using hS'.trans hT'.symm

end
end ArithmeticShiftLaws
