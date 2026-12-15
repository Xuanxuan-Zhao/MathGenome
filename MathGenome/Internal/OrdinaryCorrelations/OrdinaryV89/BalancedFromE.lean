import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedFromE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

namespace BalancedFromE

abbrev BalancedCorrelations := OrdinaryV89.BalancedCorrelations
abbrev EvenOrderCorrelations := OrdinaryV89.EvenOrderCorrelations

end BalancedFromE

private theorem zeroExtend_star (b : ArithmeticSequence) (t : ℤ) :
    zeroExtend (fun n => star (b n)) t = star (zeroExtend b t) := by
  by_cases ht : 0 < t
  · rw [zeroExtend_positive _ _ ht, zeroExtend_positive _ _ ht]
  · rw [zeroExtend_nonpositive _ _ (le_of_not_gt ht),
      zeroExtend_nonpositive _ _ (le_of_not_gt ht), star_zero]

/-- Specialize the mixed affine forms to slope one and the given signed shifts. -/
theorem balancedCorrelations_of_E : BalancedFromESpec.balancedOfEStatement := by
  intro b hb hbmul hE m hm h hshift
  let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  let factors : Fin m ⊕ Fin m → ArithmeticSequence :=
    Sum.elim (fun _ => b) (fun _ n => star (b n))
  let F : MixedAffineFamily b (m + m) :=
    { arity_pos := by omega
      forms := fun i => ⟨1, h (e i), by decide⟩
      factors := fun i => factors (e i)
      first_factor := by
        have hz : e ⟨0, by omega⟩ = Sum.inl (⟨0, hm⟩ : Fin m) := by
          apply finSumFinEquiv.injective
          simp [e, finSumFinEquiv_apply_left]
        rw [hz]
        rfl
      oneBounded := by
        intro i
        cases e i with
        | inl j => exact hb
        | inr j =>
          intro n hn
          simpa [factors] using hb n hn
      multiplicative := by
        intro i
        cases e i with
        | inl j => exact hbmul
        | inr j =>
          refine ⟨by simp [factors, hbmul.1], ?_⟩
          intro p q hp hq hpq
          simp [factors, hbmul.2 p q hp hq hpq]
      distinct_ratios := by
        intro i j hij
        apply e.injective
        apply hshift
        change ((h (e i) : ℤ) : ℚ) / 1 = ((h (e j) : ℤ) : ℚ) / 1 at hij
        exact_mod_cast (by simpa only [div_one] using hij :
          ((h (e i) : ℤ) : ℚ) = ((h (e j) : ℤ) : ℚ)) }
  have hlimit := (prefixAverage_tendsto_iff_nat _).mp (hE (m + m) (by omega) F)
  have hproduct (n : ℕ) :
      affineProduct F.forms F.factors (n : ℤ) =
        (∏ i : Fin m, zeroExtend b ((n : ℤ) + h (.inl i))) *
        (∏ i : Fin m, star (zeroExtend b ((n : ℤ) + h (.inr i)))) := by
    calc
      _ = ∏ j : Fin m ⊕ Fin m, zeroExtend (factors j) ((n : ℤ) + h j) := by
        apply Fintype.prod_equiv e
        intro i
        simp [F, AffineForm.eval]
      _ = _ := by
        rw [Fintype.prod_sum_type]
        simp only [factors, Sum.elim_inl, Sum.elim_inr, zeroExtend_star]
  simpa only [hproduct] using hlimit

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt cornerProduct)

/-- Pair even and odd vertices by toggling one fixed coordinate. -/
private def cubeParityEquiv {s : ℕ} (i : Fin s) :
    {w : CubeVertex s // Even w.card} ≃ {w : CubeVertex s // ¬ Even w.card} := by
  let flip (w : CubeVertex s) := if i ∈ w then w.erase i else insert i w
  have hinv (w : CubeVertex s) : flip (flip w) = w := by
    by_cases hi : i ∈ w <;> simp [flip, hi]
  let e : CubeVertex s ≃ CubeVertex s := ⟨flip, flip, hinv, hinv⟩
  apply e.subtypeEquiv
  intro w
  have hparity : Even (flip w).card ↔ ¬ Even w.card := by
    by_cases hi : i ∈ w
    · have hc := Finset.card_erase_add_one hi
      simp only [flip, ite_eq_left hi]
      rw [← hc, Nat.even_add_one, not_not]
    · simp [flip, hi, Finset.card_insert_of_notMem, Nat.even_add_one]
  change Even w.card ↔ ¬ Even (flip w).card
  rw [hparity, not_not]

/-- Enumerate the even vertices and use their partners to enumerate the odd vertices. -/
theorem B_of_balancedCorrelations : BalancedFromESpec.cubeOfBalancedStatement := by
  intro b hb s hs h hshift
  classical
  let V := {w : CubeVertex s // Even w.card}
  let m := Fintype.card V
  let e₀ : Fin m ≃ V := (Fintype.equivFin V).symm
  let e₁ := e₀.trans (cubeParityEquiv (⟨0, by omega⟩ : Fin s))
  let e : Fin m ⊕ Fin m ≃ CubeVertex s :=
    (Equiv.sumCongr e₀ e₁).trans (Equiv.sumCompl (fun w : CubeVertex s => Even w.card))
  have hm : 0 < m :=
    Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩
  let t : Fin m ⊕ Fin m → ℤ := position 0 h ∘ e
  have hlimit := hb m hm t (hshift.comp e.injective)
  have hproduct (n : ℕ) :
      cubeCorrelation b h n =
        (∏ i : Fin m, zeroExtend b ((n : ℤ) + t (.inl i))) *
        (∏ i : Fin m, star (zeroExtend b ((n : ℤ) + t (.inr i)))) := by
    unfold cubeCorrelation cornerProduct
    rw [← Fintype.prod_equiv e
      (fun j => conjugateAt (e j) (zeroExtend b (position (n : ℤ) h (e j)))) _
      (fun _ => rfl), Fintype.prod_sum_type]
    have h₀ (i : Fin m) : Even (e (Sum.inl i)).card := (e₀ i).2
    have h₁ (i : Fin m) : ¬ Even (e (Sum.inr i)).card := (e₁ i).2
    simp [conjugateAt, LocalUniformity.conjugate, position, t, h₀, h₁]
  rw [funext hproduct]
  exact hlimit

theorem B_of_E : BalancedFromESpec.cubeOfEStatement := by
  intro b hb hbmul hE
  exact B_of_balancedCorrelations b (balancedCorrelations_of_E b hb hbmul hE)

/-- Real values make conjugation immaterial, including at nonpositive inputs. -/
theorem balancedCorrelations_iff_evenOrder_of_real :
    BalancedFromESpec.balancedIffEvenOrderOfRealStatement := by
  intro b hb
  have hstar (t : ℤ) : star (zeroExtend b t) = zeroExtend b t := by
    by_cases ht : 0 < t
    · rw [zeroExtend_positive _ _ ht]
      exact Complex.conj_eq_iff_im.mpr (hb _ (by omega))
    · rw [zeroExtend_nonpositive _ _ (le_of_not_gt ht), star_zero]
  have hproduct (m : ℕ) (h : Fin (m + m) → ℤ) (n : ℕ) :
      (∏ i : Fin (m + m), zeroExtend b ((n : ℤ) + h i)) =
        (∏ i : Fin m, zeroExtend b ((n : ℤ) + h (finSumFinEquiv (.inl i)))) *
        (∏ i : Fin m, star (zeroExtend b ((n : ℤ) + h (finSumFinEquiv (.inr i))))) := by
    rw [← Fintype.prod_equiv (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))
      (fun i => zeroExtend b ((n : ℤ) + h (finSumFinEquiv i))) _ (fun _ => rfl),
      Fintype.prod_sum_type]
    simp only [hstar]
  constructor
  · intro hbal k hk heven
    obtain ⟨m, rfl⟩ := heven
    intro h hh
    have hlimit := hbal m (by omega) (h ∘ finSumFinEquiv)
      (hh.comp finSumFinEquiv.injective)
    simpa only [hproduct, Function.comp_apply] using hlimit
  · intro heven m hm h hh
    let f : Fin (m + m) → ℤ := h ∘ finSumFinEquiv.symm
    have hlimit := heven (m + m) (by omega) ⟨m, rfl⟩ f
      (hh.comp finSumFinEquiv.symm.injective)
    simpa only [hproduct, f, Function.comp_apply, Equiv.symm_apply_apply] using hlimit

end OrdinaryV89
