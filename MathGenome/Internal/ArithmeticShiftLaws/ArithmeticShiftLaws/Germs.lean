import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Germs

namespace ArithmeticShiftLaws

noncomputable section

abbrev germNull := GermsSpec.germNull
abbrev Germ := GermsSpec.Germ
abbrev germOf := GermsSpec.germOf
abbrev germEvalOne := GermsSpec.germEvalOne
abbrev germRow := GermsSpec.germRow
abbrev rowSpace := GermsSpec.rowSpace
abbrev row := GermsSpec.row
abbrev RowDual := GermsSpec.RowDual
abbrev rowEvalOne := GermsSpec.rowEvalOne
abbrev PrimeAvoidingIndex := GermsSpec.PrimeAvoidingIndex
abbrev primeAvoidingRow := GermsSpec.primeAvoidingRow
abbrev shiftedRow := GermsSpec.shiftedRow
abbrev IsRegularPrime := GermsSpec.IsRegularPrime
abbrev exceptionalPrimes := GermsSpec.exceptionalPrimes
abbrev regularOperator := GermsSpec.regularOperator
abbrev regularLabel := GermsSpec.regularLabel
abbrev GermAlgebra := GermsSpec.GermAlgebra
abbrev IntrinsicData := GermsSpec.IntrinsicData
abbrev GermAlgebra.toCommRing {F : ℕ → ℂ} (A : GermAlgebra F) :=
  GermsSpec.GermAlgebra.toCommRing A
abbrev GermAlgebra.toAlgebra {F : ℕ → ℂ} (A : GermAlgebra F) :=
  GermsSpec.GermAlgebra.toAlgebra A

theorem germOf_eq_iff (g h : ℕ+ → ℂ) :
    germOf g = germOf h ↔ ∃ S : Finset ℕ, CoreSpec.IsPrimeSet S ∧
      ∀ v : ℕ+, CoreSpec.Avoids (v : ℕ) S → g v = h v := by
  change (Submodule.Quotient.mk g : Germ) = Submodule.Quotient.mk h ↔ _
  rw [Submodule.Quotient.eq]
  change (∃ S : Finset ℕ, CoreSpec.IsPrimeSet S ∧
    ∀ v : ℕ+, CoreSpec.Avoids (v : ℕ) S → (g - h) v = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

@[simp]
theorem germEvalOne_germOf (g : ℕ+ → ℂ) : germEvalOne (germOf g) = g 1 := rfl

@[simp]
theorem rowEvalOne_row (F : ℕ → ℂ) (n : ℕ+) : rowEvalOne F (row F n) = F n := by
  change germEvalOne (germOf (fun v : ℕ+ => F ((n : ℕ) * (v : ℕ)))) = _
  rw [germEvalOne_germOf]
  exact congrArg F (Nat.mul_one (n : ℕ))

/-- Apply the descended operator to a linear combination of its generators. -/
theorem regularOperator_linearCombination (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p)
    (ν : ℕ) (hν : 0 < ν) (c : PrimeAvoidingIndex p →₀ ℂ) :
    regularOperator F p h ν hν (Finsupp.linearCombination ℂ (primeAvoidingRow F p) c) =
      Finsupp.linearCombination ℂ (shiftedRow F p h.choose ν) c := by
  unfold regularOperator GermsSpec.regularOperator
  exact LinearMap.equivOfSurjective_apply (hg := h.choose_spec.2 ν hν) _

@[simp]
theorem regularOperator_apply (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p)
    (ν : ℕ) (hν : 0 < ν) (n : PrimeAvoidingIndex p) :
    regularOperator F p h ν hν (primeAvoidingRow F p n) = shiftedRow F p h.choose ν n := by
  simpa only [Finsupp.linearCombination_single, one_smul] using
    regularOperator_linearCombination F p h ν hν (Finsupp.single n 1)

theorem existsUnique_regularOperator (F : ℕ → ℂ) (p : ℕ) (h : IsRegularPrime F p)
    (ν : ℕ) (hν : 0 < ν) :
    ∃! D : rowSpace F →ₗ[ℂ] rowSpace F,
      ∀ n : PrimeAvoidingIndex p, D (primeAvoidingRow F p n) = shiftedRow F p h.choose ν n := by
  refine ⟨regularOperator F p h ν hν, regularOperator_apply F p h ν hν, ?_⟩
  intro D hD
  have hsurj : Function.Surjective (Finsupp.linearCombination ℂ (primeAvoidingRow F p)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact h.choose_spec.1
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := hsurj x
  rw [regularOperator_linearCombination, Finsupp.apply_linearCombination]
  exact congrArg (fun g => Finsupp.linearCombination ℂ g c) (funext hD)

theorem isRegularPrime_iff (F : ℕ → ℂ) (p : ℕ) (hp : p.Prime) :
    IsRegularPrime F p ↔
      Submodule.span ℂ (Set.range (primeAvoidingRow F p)) = ⊤ ∧
      ∀ ν : ℕ, 0 < ν → ∃ D : rowSpace F →ₗ[ℂ] rowSpace F,
        ∀ n : PrimeAvoidingIndex p, D (primeAvoidingRow F p n) = shiftedRow F p hp ν n := by
  constructor
  · intro h
    exact ⟨h.choose_spec.1, fun ν hν => ⟨_, regularOperator_apply F p h ν hν⟩⟩
  · rintro ⟨hspan, hmap⟩
    refine ⟨hp, hspan, fun ν hν c hc => LinearMap.mem_ker.mpr ?_⟩
    obtain ⟨D, hD⟩ := hmap ν hν
    calc
      Finsupp.linearCombination ℂ (shiftedRow F p hp ν) c =
          D (Finsupp.linearCombination ℂ (primeAvoidingRow F p) c) := by
        rw [Finsupp.apply_linearCombination]
        exact congrArg (fun g => Finsupp.linearCombination ℂ g c) (funext hD).symm
      _ = 0 := by rw [LinearMap.mem_ker.mp hc, map_zero]

end
end ArithmeticShiftLaws
