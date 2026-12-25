import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_A03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexEuler

namespace JointGeometry.GEO13_D02_A03

open Set
open Specs.JointGeometry.GEO13_ComplexEuler
open Specs.JointGeometry.GEO13_D02_A03
open Specs.JointGeometry.GEO13_EulerIntegral
open Specs.JointGeometry.GEO13_OMin
open JointGeometry.GEO13 (eulerIntegral_linear eulerFiberIntegral eulerPermutation)
open JointGeometry.GEO13_ComplexEuler (realificationSemialgebraic lastFiberEulerConstructible)
open private indicator_hasLevels from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral
open private levels_reindex levels_linear integral_reindex integral_sum
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerSwap
open private fiber fiber_encard_bound from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexEuler

private def sectionAt {m : ℕ} (S : Set (Fin (m + 1) → ℂ)) (t : ℂ) : Set (Fin m → ℂ) :=
  {x | Fin.cons t x ∈ S}

private theorem sectionAt_constructible {m : ℕ} {S : Set (Fin (m + 1) → ℂ)}
    (hS : IsComplexConstructible S) (t : ℂ) : IsComplexConstructible (sectionAt S t) := by
  let p : Fin (m + 1) → MvPolynomial (Fin m) ℂ :=
    Fin.cons (MvPolynomial.C t) MvPolynomial.X
  have hp : (fun x i => MvPolynomial.eval x (p i)) = (fun x : Fin m → ℂ => Fin.cons t x) := by
    funext x i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [p]
  have h := JointGeometry.GEO13_ComplexEuler.IsComplexConstructible.preimage_polynomial hS p
  rw [hp] at h
  exact h

/-- Move the real part of the last coordinate to just before its imaginary part. -/
private def lastPairIndex (n : ℕ) (i : Fin ((n + 1) + (n + 1))) : Fin ((n + n) + 2) :=
  ⟨if i.val < n then i.val else if i.val = n then n + n
    else if i.val < n + n + 1 then i.val - 1 else i.val, by
    have := i.isLt
    split_ifs <;> omega⟩

private noncomputable def lastPairEquiv (n : ℕ) :
    Fin ((n + 1) + (n + 1)) ≃ Fin ((n + n) + 2) :=
  Equiv.ofBijective (lastPairIndex n) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro i j h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      have hval := congrArg Fin.val h
      simp only [lastPairIndex] at hval
      split_ifs at hval <;> omega,
      by simp; omega⟩

private theorem complexPoint_append_lastPair {n : ℕ} (x : Fin (n + n) → ℝ) (w : Fin 2 → ℝ) :
    complexPoint (Fin.append x w ∘ lastPairEquiv n) =
      Fin.snoc (complexPoint x) (complexPoint w (0 : Fin 1)) := by
  have h₁ (i : Fin n) :
      lastPairEquiv n (Fin.castAdd (n + 1) i.castSucc) =
        Fin.castAdd 2 (Fin.castAdd n i) := by
    apply Fin.ext
    have := i.isLt
    simp [lastPairEquiv, lastPairIndex]
  have h₂ (i : Fin n) :
      lastPairEquiv n (Fin.natAdd (n + 1) i.castSucc) =
        Fin.castAdd 2 (Fin.natAdd n i) := by
    apply Fin.ext
    have := i.isLt
    simp only [lastPairEquiv, Equiv.ofBijective_apply, lastPairIndex, Fin.val_natAdd, Fin.val_castSucc,
      Fin.val_castAdd]
    split_ifs <;> omega
  have h₃ :
      lastPairEquiv n (Fin.castAdd (n + 1) (Fin.last n)) = Fin.natAdd (n + n) (0 : Fin 2) := by
    apply Fin.ext
    simp [lastPairEquiv, lastPairIndex]
  have h₄ :
      lastPairEquiv n (Fin.natAdd (n + 1) (Fin.last n)) = Fin.natAdd (n + n) (1 : Fin 2) := by
    apply Fin.ext
    simp only [lastPairEquiv, Equiv.ofBijective_apply, lastPairIndex, Fin.val_natAdd, Fin.val_last]
    change (if n + 1 + n < n then n + 1 + n else if n + 1 + n = n then n + n
      else if n + 1 + n < n + n + 1 then n + 1 + n - 1 else n + 1 + n) = n + n + 1
    split_ifs <;> omega
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    apply Complex.ext
    · change Fin.append x w (lastPairEquiv n (Fin.castAdd (n + 1) (Fin.last n))) = w 0
      rw [h₃, Fin.append_right]
    · change Fin.append x w (lastPairEquiv n (Fin.natAdd (n + 1) (Fin.last n))) = w 1
      rw [h₄, Fin.append_right]
  · rw [Fin.snoc_castSucc]
    apply Complex.ext
    · change Fin.append x w (lastPairEquiv n (Fin.castAdd (n + 1) j.castSucc)) =
        x (Fin.castAdd n j)
      rw [h₁, Fin.append_left]
    · change Fin.append x w (lastPairEquiv n (Fin.natAdd (n + 1) j.castSucc)) =
        x (Fin.natAdd n j)
      rw [h₂, Fin.append_left]

private theorem realification_definable {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsComplexConstructible S) : Definable (pureExpansion ℝ) (realification S) :=
  (GEO13_Pure.definableIffSemialgebraic _).mpr (realificationSemialgebraic hS)

private theorem complexEuler_lastFiberIntegral {n : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) :
    complexEulerCharacteristic S =
      eulerIntegral (n + n) (fun x => complexEulerCharacteristic (lastFiber S (complexPoint x))) := by
  let f := eulerIndicator (realification S)
  let g : (Fin ((n + n) + 2) → ℝ) → ℤ := fun z => f (z ∘ lastPairEquiv n)
  have hf := indicator_hasLevels (realification_definable hS)
  have hg : HasDefinableLevels (pureExpansion ℝ) g := levels_reindex hf (lastPairEquiv n)
  have hslice (x : Fin (n + n) → ℝ) :
      (fun w => g (Fin.append x w)) =
        eulerIndicator (realification (lastFiber S (complexPoint x))) := by
    funext w
    have hmem : Fin.append x w ∘ lastPairEquiv n ∈ realification S ↔
        w ∈ realification (lastFiber S (complexPoint x)) := by
      change complexPoint (Fin.append x w ∘ lastPairEquiv n) ∈ S ↔
        Fin.snoc (complexPoint x) (complexPoint (n := 1) w 0) ∈ S
      rw [complexPoint_append_lastPair]
    by_cases hw : w ∈ realification (lastFiber S (complexPoint x))
    · simp only [g, f, eulerIndicator, Set.indicator, ite_eq_left hw, ite_eq_left (hmem.mpr hw)]
    · simp only [g, f, eulerIndicator, Set.indicator, ite_eq_right hw, ite_eq_right (hw ∘ hmem.mp)]
  calc
    _ = eulerIntegral ((n + n) + 2) g :=
      (integral_reindex eulerPermutation (GEO13_Pure.pureIsOMinimal ℝ) (by omega)
        (lastPairEquiv n) f hf).symm
    _ = _ := by
      simpa only [hslice, complexEulerCharacteristic, eulerCharacteristic] using
        (eulerFiberIntegral (pureExpansion ℝ) (GEO13_Pure.pureIsOMinimal ℝ) g hg).2

private theorem complexEuler_eq_sum {n k : ℕ} {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsComplexConstructible S) (P : Fin k → Set (Fin n → ℂ)) (c : Fin k → ℤ)
    (hP : ∀ i, IsComplexConstructible (P i))
    (he : ∀ x, complexEulerCharacteristic (lastFiber S x) = ∑ i, c i * eulerIndicator (P i) x) :
    complexEulerCharacteristic S = ∑ i, c i * complexEulerCharacteristic (P i) := by
  classical
  let g (i : Fin k) (x : Fin (n + n) → ℝ) := c i * eulerIndicator (realification (P i)) x
  have hi (i : Fin k) := indicator_hasLevels (realification_definable (hP i))
  have hg (i : Fin k) : HasDefinableLevels (pureExpansion ℝ) (g i) := by
    simpa only [g, zero_mul, add_zero] using levels_linear (hi i) (hi i) (c i) 0
  have hs : (fun x => complexEulerCharacteristic (lastFiber S (complexPoint x))) =
      fun x => ∑ i, g i x := by
    funext x
    simpa only [g, eulerIndicator, Set.indicator, realification, Set.mem_preimage] using
      he (complexPoint x)
  rw [complexEuler_lastFiberIntegral hS, hs,
    (integral_sum (GEO13_Pure.pureIsOMinimal ℝ) Finset.univ g (fun i _ => hg i)).2]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [g, complexEulerCharacteristic, eulerCharacteristic, zero_mul, add_zero] using
    eulerIntegral_linear (GEO13_Pure.pureIsOMinimal ℝ) (hi i) (hi i) (c i) 0

theorem fiberEulerGenericConstancy : FiberEulerGenericConstancy := by
  intro m
  induction m with
  | zero =>
    intro Z hZ
    obtain ⟨D, hD⟩ := fiber_encard_bound hZ
    let A := fiber Z Fin.elim0
    have ht (t : ℂ) (x : Fin 0 → ℂ) : Fin.cons t x = @Fin.snoc 0 (fun _ => ℂ) Fin.elim0 t := by
      funext i
      exact Fin.lastCases rfl (fun j => Fin.elim0 j) i
    rcases hD Fin.elim0 with h | h
    · refine ⟨A, complexEulerCharacteristic (∅ : Set (Fin 0 → ℂ)),
        Set.finite_of_encard_le_coe h, fun t ht' => ?_⟩
      have hsection : sectionAt Z t = ∅ := by
        ext x
        simpa only [sectionAt, A, fiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, ht, iff_false] using ht'
      change complexEulerCharacteristic (sectionAt Z t) = _
      rw [hsection]
    · refine ⟨Aᶜ, complexEulerCharacteristic (Set.univ : Set (Fin 0 → ℂ)),
        Set.finite_of_encard_le_coe h, fun t ht' => ?_⟩
      have hmem : t ∈ A := by simpa only [Set.mem_compl_iff, not_not] using ht'
      have hsection : sectionAt Z t = Set.univ := by
        ext x
        simpa only [sectionAt, A, fiber, Set.mem_ofPred_eq, Set.mem_univ, ht, iff_true] using hmem
      change complexEulerCharacteristic (sectionAt Z t) = _
      rw [hsection]
  | succ m ih =>
    intro Z hZ
    obtain ⟨k, P, c, hP, he⟩ := lastFiberEulerConstructible hZ
    choose F e hF hconst using fun i => ih (hP i)
    refine ⟨⋃ i, F i, ∑ i, c i * e i, Set.finite_iUnion hF, fun t ht => ?_⟩
    have hslice (x : Fin m → ℂ) :
        lastFiber (sectionAt Z t) x = lastFiber Z (Fin.cons t x) := by
      ext w
      simp only [lastFiber, sectionAt, Set.mem_ofPred_eq, Fin.cons_snoc_eq_snoc_cons]
    have hrep (x : Fin m → ℂ) :
        complexEulerCharacteristic (lastFiber (sectionAt Z t) x) =
          ∑ i, c i * eulerIndicator (sectionAt (P i) t) x := by
      rw [hslice]
      exact he (Fin.cons t x)
    change complexEulerCharacteristic (sectionAt Z t) = _
    rw [complexEuler_eq_sum (sectionAt_constructible hZ t) _ c
      (fun i => sectionAt_constructible (hP i) t) hrep]
    exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·)
      (hconst i t (fun hi => ht (Set.mem_iUnion.mpr ⟨i, hi⟩))))

end JointGeometry.GEO13_D02_A03
