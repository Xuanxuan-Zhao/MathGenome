import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilOrbitEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShiftClosure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Iter
import Batteries.Tactic.OpenPrivate

open Set Filter Function LocalUniformity OrdinaryV89.ShiftClosure

namespace OrdinaryV89.NilOrbitEntropy

noncomputable section

open private translate_polynomial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
open private smallTransport GroupTransport.pullNilmanifold GroupTransport.pullBasis
  GroupTransport.quotientModel GroupTransport.fixedObservable GroupTransport.polynomialEquiv
  GroupTransport.nilsequence_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Iter

namespace Implementation

def nilWord.{u,v} : Spec.nilWordType.{u,v} := @NilOrbitEntropy.nilWord.{u,v}

end Implementation

theorem translatePolynomial.{u,v} : Spec.translationStatement.{u,v} := by
  intro N k d M B g r
  exact translate_polynomial B g r

private theorem fixedBounds {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) :
    ∃ R : ℝ, 2 ≤ R ∧ B.structureConstantsHeightAtMost R ∧ B.lipschitzNorm F ≤ R := by
  classical
  choose q hq using Basis.rationalBrackets B
  let h : Fin d × Fin d × Fin d → ℕ := fun a => rationalHeight (q a.1 a.2.1 a.2.2)
  let H := Finset.univ.sup h
  let R := max 2 (max (H : ℝ) (B.lipschitzNorm F))
  refine ⟨R, le_max_left _ _, ?_, (le_max_right _ _).trans (le_max_right _ _)⟩
  intro i j l
  refine ⟨q i j l, hq i j l, ?_⟩
  have hh : rationalHeight (q i j l) ≤ H :=
    Finset.le_sup (f := h) (Finset.mem_univ (i, j, l))
  exact (show (rationalHeight (q i j l) : ℝ) ≤ H by exact_mod_cast hh).trans
    ((le_max_left _ _).trans (le_max_right _ _))

private theorem card_le_polynomial {q C n : ℕ} {E : ℝ}
    (hEC : E ≤ C)
    (hq : Real.log (q : ℝ) ≤ E * (1 + Real.log (1 + (n : ℝ)))) :
    (q : ℝ) ≤ Real.exp E * (1 + (n : ℝ)) ^ C := by
  have hx : 0 < 1 + (n : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hright : 0 < Real.exp E * (1 + (n : ℝ)) ^ C := by positivity
  by_cases hzero : q = 0
  · simp [hzero, hright.le]
  apply (Real.log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hzero) hright).mp
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hx.ne'), Real.log_exp, Real.log_pow]
  calc
    _ ≤ E * (1 + Real.log (1 + (n : ℝ))) := hq
    _ ≤ E + (C : ℝ) * Real.log (1 + (n : ℝ)) := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hEC hlog)

private theorem fixedPrefixCovers {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, ∀ n : ℕ,
      ∃ L : Finset (Fin n → ℂ), PrefixCover (range (nilWord F hF.2.2)) δ n L ∧
        (L.card : ℝ) ≤ A * (1 + (n : ℝ)) ^ C := by
  classical
  -- Work in finite real coordinates to apply the internal net in universe zero.
  let e := smallTransport N
  let M₀ := GroupTransport.pullNilmanifold e M
  let B₀ := GroupTransport.pullBasis e B
  let F₀ : M₀.Quotient → ℂ := F ∘ GroupTransport.quotientModel e M
  have hF₀ : AtomSpec.IsFixedObservable B₀ F₀ := GroupTransport.fixedObservable e B F hF
  let S := range (AtomSpec.nilsequence F₀)
  obtain ⟨R, hR, hheight, hLip⟩ := fixedBounds B₀ F₀
  have hS : ∀ a ∈ S, ControlledSpec.HasTestBounds.{0,0} k d R R a := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, k, le_rfl, M₀, d, B₀, F₀, le_rfl, hheight, hLip,
      hF₀.2.1, hF₀.2.2, g, rfl⟩
  let ζ := min δ 1
  have hζ : 0 < ζ := lt_min hδ zero_lt_one
  obtain ⟨b, hb⟩ := Net.internal_net k
  let E := Real.exp ((2 + (d : ℝ) + Real.log (2 * R / ζ)) ^ b)
  refine ⟨Real.exp E, Real.exp_pos _, ⌈E⌉₊, fun n => ?_⟩
  -- Starting at -1 in the net convention covers the letters 0 through n - 1.
  obtain ⟨q, a, ha, hq⟩ := hb d n R ζ hR hζ (min_le_right _ _) (-1) S hS
  let row (i : Fin q) (j : Fin n) := a i (j.val : ℤ)
  refine ⟨Finset.univ.image row, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨p, rfl⟩ := (GroupTransport.polynomialEquiv e M).surjective g
    have hp : AtomSpec.nilsequence F₀ p ∈ S := mem_range_self p
    obtain ⟨i, hi⟩ := ha.2 _ hp
    refine ⟨row i, Finset.mem_image_of_mem row (Finset.mem_univ i), fun j => ?_⟩
    have hj := (hi j).trans (min_le_left δ 1)
    have hidx : (-1 : ℤ) + (j.val : ℤ) + 1 = j.val := by omega
    rw [hidx, GroupTransport.nilsequence_eq e F p] at hj
    exact hj
  · have hcard : ((Finset.univ.image row).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := row)).trans_eq
        (by simp)
    exact hcard.trans (card_le_polynomial (Nat.le_ceil E) hq)

theorem polynomialCovers.{u,v} : Spec.polynomialCoversStatement.{u,v} := by
  intro N k d M B F hF δ hδ
  obtain ⟨A, hA, C, hC⟩ := fixedPrefixCovers B F hF δ hδ
  refine ⟨A, hA, C, fun n => ?_⟩
  obtain ⟨L, hL, hcard⟩ := hC n
  exact ⟨L, hL.closure, hcard⟩

private theorem eventually_polynomial_le_exp {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (C : ℕ) : ∀ᶠ n : ℕ in atTop, A * (1 + (n : ℝ)) ^ C ≤ Real.exp (ε * n) := by
  have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num))
      tendsto_natCast_atTop_atTop
  let c := ε / (4 * ((C : ℝ) + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto ht).bound hc
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * Real.log A / ε)
  filter_upwards [hlog, eventually_ge_atTop (max 1 m)] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hlogA : Real.log A ≤ ε * n / 2 := by
    have h := (div_le_iff₀ hε).mp (hm.trans hnm)
    linarith
  have hlogn : Real.log (1 + (n : ℝ)) ≤ c * (1 + (n : ℝ)) := by
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 1 + (n : ℝ))] using hn)
  have hC : (C : ℝ) * c ≤ ε / 4 := by
    dsimp [c]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    ring_nf
    linarith
  have hgrowth : (C : ℝ) * Real.log (1 + (n : ℝ)) ≤ ε * n / 2 := by
    calc
      _ ≤ (C : ℝ) * (c * (1 + (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
      _ ≤ ε / 4 * (1 + (n : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ ε * n / 2 := by nlinarith
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul hA.ne' (pow_ne_zero _ (by positivity)), Real.log_pow, Real.log_exp]
  linarith

theorem orbitEntropy.{u,v} : Spec.orbitEntropyStatement.{u,v} := by
  refine ⟨wordMetric, rfl, fun _ _ => rfl, ?_⟩
  intro N k d M B F hF
  let S := range (nilWord F hF.2.2)
  have hS : S.Nonempty := by
    let g : M.AdaptedPolynomial := ⟨fun _ => 0, fun j => by
      obtain ⟨l, _, hl⟩ := B.adapted_tail j
      change (0 : N.Algebra) ∈ M.lieLayer j
      rw [hl]
      exact Submodule.zero_mem _⟩
    exact ⟨_, mem_range_self g⟩
  have hshift : MapsTo leftShift S S := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨q, hq⟩ := translatePolynomial B g 1
    refine ⟨q, funext fun j => Subtype.ext ?_⟩
    simp [nilWord, leftShift, AtomSpec.nilsequence, hq]
  have hcover : HasSubexponentialPrefixCovers S := by
    intro δ hδ ε hε
    obtain ⟨A, hA, C, hC⟩ := fixedPrefixCovers B F hF δ hδ
    filter_upwards [eventually_polynomial_le_exp hA hε C] with n hn
    obtain ⟨L, hL, hcard⟩ := hC n
    exact ⟨L, hL, hcard.trans hn⟩
  refine ⟨closedWords_nonempty hS, closedWordsCompact S, closureShift hshift, fun _ => rfl,
    continuous_closureShift hshift, hasZeroOrbitBallEntropy_closureShift hS hshift hcover,
    (firstCoordinate S).continuous, fun g => ?_⟩
  refine ⟨⟨nilWord F hF.2.2 g, subset_closure (mem_range_self g)⟩, fun j => ?_⟩
  rw [closureShift_iterate_apply, zero_add]
  rfl

end
end OrdinaryV89.NilOrbitEntropy
