import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteObstructions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AlgebraEquations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ComplexCompactness
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RepresentationClosure
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Subfield

namespace ArithmeticShiftLaws

open AlgebraEquationsSpec

noncomputable section

abbrev HasPrefixRepresentation := FiniteObstructionsSpec.HasPrefixRepresentation
abbrev prefixMinimumDimension := FiniteObstructionsSpec.prefixMinimumDimension

private theorem prefixRepresentation_pad {F : ℕ → ℂ} {H k D : ℕ}
    (h : HasPrefixRepresentation F H k) (hk : k ≤ D) :
    HasPrefixRepresentation F H D := by
  obtain ⟨A, _, _, _, hdim, V, L, hV, hF⟩ := h
  let B := Fin (D - k) → ℂ
  refine ⟨A × B, inferInstance, inferInstance, inferInstance, ?_,
    fun n => (V n, 1), L.comp (LinearMap.fst ℂ A B), ⟨?_, ?_⟩, hF⟩
  · simp [B, hdim, Nat.add_sub_of_le hk]
  · exact Prod.ext hV.1 rfl
  · intro m n hm hn hcop
    exact Prod.ext (hV.2 m n hm hn hcop) (one_mul (1 : B)).symm

private theorem zeroRepresentation {F : ℕ → ℂ} (hF : EqOnPositive F (fun _ => 0)) :
    HasRepresentationOfDimension F 1 := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, by simp,
    fun _ => 1, 0, ⟨rfl, ?_⟩, hF⟩
  intro m n hm hn hcop
  simp

private def divisorOfIndicator (d n : ℕ) : ℂ :=
  if n ∣ d then 1 else 0

private theorem divisorOfIndicator_multiplicative (d : ℕ) :
    IsMultiplicative (divisorOfIndicator d) := by
  refine ⟨by simp [divisorOfIndicator], ?_⟩
  intro m n hm hn hcop
  have hd : m * n ∣ d ↔ m ∣ d ∧ n ∣ d :=
    ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hm' : m ∣ d <;> by_cases hn' : n ∣ d <;>
    simp [divisorOfIndicator, hd, hm', hn']

/-- The indicators of `n ∣ d` give a triangular interpolation basis, with
the value at the largest index fitted first. -/
private theorem truncated_mem_scalarClass (H : ℕ) (F : ℕ → ℂ) :
    InScalarClass (fun n => if n ≤ H then F n else 0) := by
  induction H generalizing F with
  | zero =>
      exact ⟨1, zeroRepresentation (fun n hn => by simp [Nat.not_le_of_gt hn])⟩
  | succ H ih =>
      let G : ℕ → ℂ := fun n => F n - F (H + 1) * divisorOfIndicator (H + 1) n
      let g : ℕ → ℂ := fun n => if n ≤ H then G n else 0
      obtain ⟨k, A, _, _, _, hdim, V, L, hV, hL⟩ :=
        scalarClass_linearCombination 1 (F (H + 1)) (ih G)
          (scalarClass_multiplicative (divisorOfIndicator_multiplicative (H + 1)))
      refine ⟨k, A, inferInstance, inferInstance, inferInstance, hdim, V, L, hV, ?_⟩
      intro n hn
      rw [← hL n hn]
      change (if n ≤ H + 1 then F n else 0) = 1 * g n +
        F (H + 1) * divisorOfIndicator (H + 1) n
      by_cases h : n ≤ H
      · simp [g, G, h, Nat.le_succ_of_le h]
      · by_cases h' : n ≤ H + 1
        · have he : n = H + 1 := by omega
          simp [g, he, divisorOfIndicator]
        · have hndvd : ¬ n ∣ H + 1 := fun hd => h' (Nat.le_of_dvd (by omega) hd)
          simp [g, h, h', divisorOfIndicator, hndvd]

private theorem prefixRepresentation_exists (F : ℕ → ℂ) (H : ℕ) :
    ∃ k, 0 < k ∧ HasPrefixRepresentation F H k := by
  obtain ⟨k, A, _, _, _, hdim, V, L, hV, hL⟩ := truncated_mem_scalarClass H F
  refine ⟨max 1 k, by omega, prefixRepresentation_pad (k := k) ?_ (le_max_right _ _)⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, hdim, V, L, hV,
    fun n hn hH => by simpa [hH, observe, CoreSpec.observe] using hL n hn⟩

theorem prefixMinimumDimension_attained (F : ℕ → ℂ) (H : ℕ) :
    ∃ k : ℕ, 0 < k ∧ HasPrefixRepresentation F H k ∧
      prefixMinimumDimension F H = (k : ℕ∞) := by
  obtain ⟨k, hk, hfit⟩ := prefixRepresentation_exists F H
  let : Nonempty {k : ℕ // 0 < k ∧ HasPrefixRepresentation F H k} := ⟨⟨k, hk, hfit⟩⟩
  obtain ⟨j, hj⟩ := ENat.exists_eq_iInf
    (fun j : {k : ℕ // 0 < k ∧ HasPrefixRepresentation F H k} => (j.val : ℕ∞))
  exact ⟨j, j.prop.1, j.prop.2, hj.symm⟩

private theorem prefixMinimumDimension_le {F : ℕ → ℂ} {H k : ℕ}
    (hk : 0 < k) (h : HasPrefixRepresentation F H k) :
    prefixMinimumDimension F H ≤ (k : ℕ∞) :=
  iInf_le (fun j : {k : ℕ // 0 < k ∧ HasPrefixRepresentation F H k} => (j.val : ℕ∞))
    ⟨k, hk, h⟩

private theorem aeval_map_rationals {σ : Type} (K : Subfield ℂ)
    (x : σ → ℂ) (q : MvPolynomial σ ℚ) :
    MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℚ K) q) =
      MvPolynomial.aeval x q := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

private theorem globalRepresentation_of_prefixes (F : ℕ → ℂ) (d : ℕ)
    (h : ∀ H : ℕ+, HasPrefixRepresentation F H (d + 1)) :
    HasRepresentationOfDimension F (d + 1) := by
  let values := Set.range (fun n : ℕ+ => F n)
  let K := Subfield.closure values
  have hvalues : values.Countable := Set.countable_range _
  let : Countable values := hvalues
  let : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max values).trans
      (max_le (Cardinal.mk_le_aleph0 (α := values)) le_rfl))
  let coefficient (n : ℕ+) : K :=
    ⟨F n, Subfield.subset_closure (Set.mem_range_self n)⟩
  let equation : AlgebraEquationIndex d ⊕ ℕ+ → MvPolynomial (ObservationVariable d) K
    | .inl e => MvPolynomial.map (algebraMap ℚ K)
        (MvPolynomial.rename Sum.inl (algebraEquation d e))
    | .inr n => MvPolynomial.map (algebraMap ℚ K) (observationPolynomial d n) -
        MvPolynomial.C (coefficient n)
  have evalAlgebra (x : ObservationVariable d → ℂ) (e : AlgebraEquationIndex d) :
      MvPolynomial.aeval x (equation (.inl e)) =
        MvPolynomial.aeval (fun t => x (.inl t)) (algebraEquation d e) := by
    change MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℚ K)
      (MvPolynomial.rename Sum.inl (algebraEquation d e))) = _
    rw [aeval_map_rationals, MvPolynomial.aeval_rename]
    rfl
  have evalObservation (x : ObservationVariable d → ℂ) (n : ℕ+) :
      MvPolynomial.aeval x (equation (.inr n)) =
        MvPolynomial.aeval x (observationPolynomial d n) - F n := by
    change MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℚ K)
      (observationPolynomial d n) - MvPolynomial.C (coefficient n)) = _
    rw [map_sub, aeval_map_rationals, MvPolynomial.aeval_C]
    rfl
  obtain ⟨x, hx⟩ := complexCompactness K _ _ equation (by
    intro s
    let cutoff : AlgebraEquationIndex d ⊕ ℕ+ → ℕ := Sum.elim (fun _ => 0) (fun n => (n : ℕ))
    let H : ℕ+ := ⟨max 1 (s.sup cutoff), by omega⟩
    have hfit := h H
    obtain ⟨c, l, v, hc, hv⟩ :=
      (representationOn_iff_algebraEquations d (Set.Iic (H : ℕ)) F).mp (by
        obtain ⟨A, r, a, fd, hdim, V, L, hV, hF⟩ := hfit
        exact ⟨A, r, a, fd, hdim, V, L, hV, fun n hn hnpos => hF n hnpos hn⟩)
    refine ⟨observationAssignment c l v, ?_⟩
    intro i hi
    cases i with
    | inl e =>
        rw [evalAlgebra]
        exact hc e
    | inr n =>
        have hle : (n : ℕ) ≤ (H : ℕ) :=
          (Finset.le_sup (f := cutoff) hi).trans (le_max_right _ _)
        rw [evalObservation, hv n hle n.pos, sub_self])
  let c : MultiplicationVariable d → ℂ := fun t => x (.inl t)
  let l : Coordinate d → ℂ := fun i => x (.inr (.inl i))
  let v : ℕ → ℕ → Coordinate d → ℂ := fun p k i => x (.inr (.inr (p, k, i)))
  have hassignment : observationAssignment c l v = x := by
    funext t
    rcases t with t | i | ⟨p, k, i⟩ <;> rfl
  obtain ⟨A, r, a, fd, hdim, V, L, hV, hF⟩ :=
    (representationOn_iff_algebraEquations d Set.univ F).mpr
      ⟨c, l, v, fun e => (evalAlgebra x e).symm.trans (hx (.inl e)), by
        intro n _ hn
        rw [hassignment]
        exact sub_eq_zero.mp ((evalObservation x ⟨n, hn⟩).symm.trans (hx (.inr ⟨n, hn⟩)))⟩
  exact ⟨A, r, a, fd, hdim, V, L, hV, fun n hn => hF n (Set.mem_univ _) hn⟩

theorem finiteObstructions (F : ℕ → ℂ) :
    minimumDimension F = ⨆ H : ℕ+, prefixMinimumDimension F H := by
  have hrestrict (k : ℕ) (hk : 0 < k ∧ HasRepresentationOfDimension F k) (H : ℕ) :
      HasPrefixRepresentation F H k := by
    obtain ⟨A, r, a, fd, hdim, V, L, hV, hF⟩ := hk.2
    exact ⟨A, r, a, fd, hdim, V, L, hV, fun n hn _ => hF n hn⟩
  apply le_antisymm
  · by_cases ht : (⨆ H : ℕ+, prefixMinimumDimension F H) = ⊤
    · rw [ht]
      exact le_top
    · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp ht
      have hp (H : ℕ+) : ∃ k : ℕ, 0 < k ∧ HasPrefixRepresentation F H k ∧ k ≤ D := by
        obtain ⟨k, hk, hfit, he⟩ := prefixMinimumDimension_attained F H
        have hle := le_iSup (fun H : ℕ+ => prefixMinimumDimension F H) H
        rw [he, ← hD] at hle
        exact ⟨k, hk, hfit, ENat.natCast_le_natCast.mp hle⟩
      obtain ⟨k, hk, _, hle⟩ := hp 1
      have hpos := hk.trans_le hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hglobal := globalRepresentation_of_prefixes F d (fun H => by
        obtain ⟨j, _, hj, hjD⟩ := hp H
        exact prefixRepresentation_pad hj hjD)
      rw [← hD]
      exact iInf_le_of_le (d + 1) (iInf_le _ ⟨hpos, hglobal⟩)
  · apply iSup_le
    intro H
    apply le_iInf₂
    intro k hk
    exact prefixMinimumDimension_le hk.1 (hrestrict k hk H)

theorem finiteObstructions_zero (F : ℕ → ℂ) (hF : EqOnPositive F (fun _ => 0)) :
    minimumDimension F = 1 ∧ ∀ H : ℕ, prefixMinimumDimension F H = 1 := by
  have hzero := zeroRepresentation hF
  have hprefix (H : ℕ) : HasPrefixRepresentation F H 1 := by
    obtain ⟨A, r, a, fd, hdim, V, L, hV, hL⟩ := hzero
    exact ⟨A, r, a, fd, hdim, V, L, hV, fun n hn _ => hL n hn⟩
  have hminimum (H : ℕ) : prefixMinimumDimension F H = 1 := by
    apply le_antisymm
    · exact prefixMinimumDimension_le Nat.one_pos (hprefix H)
    · apply le_iInf
      intro k
      exact_mod_cast k.prop.1
  exact ⟨by simp [finiteObstructions, hminimum], hminimum⟩

end

end ArithmeticShiftLaws
