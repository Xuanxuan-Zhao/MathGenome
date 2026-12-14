import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMinimalPairCoordinates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvMinimalPairCoordinates

open InvMinimalPairCoordinatesSpec InvPairSpec InvPolySpec InvSizeSpec RatNSpec
open scoped BigOperators Matrix
universe u v
noncomputable section

open private controlled_kernel controlled_section small_mono matrix_height_mul realMap_mul
  q_one_le q_le count_le quotient_forward from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private controlled_span basis_coordinates from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
open private coefficients_ext from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair

private theorem enlargeApproximation {A : ℝ} {C D n j d : ℕ} {x : Fin d → ℝ}
    (hA : 2 ≤ A) (h : C ≤ D) (hx : Rj A C n j x) : Rj A D n j x :=
  (RatN.smallRj A D n j x).mp (small_mono (q_le hA h) ((RatN.smallRj A C n j x).mpr hx))

/-- Rational equation matrices of controlled height have only a controlled
number of values, so one common matrix applies to a dense set of shifts. -/
private theorem constantMatrixOnDenseSet (r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ],
      2 ≤ A → 0 < N → ControlledCount A C (Fintype.card ι) →
      ControlledCount A C (Fintype.card κ) →
      ∀ (H : Finset (Point r)) (T : H → Matrix ι κ ℚ),
        (N : ℝ) ^ r / Q A C ≤ H.card →
        (∀ h i j, (rationalHeight (T h i j) : ℝ) ≤ Q A C) →
        ∃ H' : Finset (Point r), ∃ h₀ : H, H' ⊆ H ∧ h₀.val ∈ H' ∧
          (N : ℝ) ^ r / Q A D ≤ H'.card ∧ ∀ (h : H), h.val ∈ H' → T h = T h₀ := by
  classical
  let K := C + C
  obtain ⟨E, hcount⟩ := RatN.count K
  let P := max C E
  obtain ⟨D, hchoice⟩ := InvPair.commonChoices r P
  refine ⟨D, ?_⟩
  intro A N ι κ _ _ hA hN hi hk H T hH ht
  have hCK : C ≤ K := by dsimp [K]; omega
  have hdim : ControlledCount A K (Fintype.card (ι × κ)) := by
    change ((Fintype.card (ι × κ)) : ℝ) ≤ A ^ (C + C)
    simp only [Fintype.card_prod, Nat.cast_mul, pow_add]
    exact mul_le_mul hi hk (Nat.cast_nonneg _) (by positivity)
  obtain ⟨n, hn, ⟨enc⟩⟩ := hcount A (ι × κ) hA hdim
  have hcard : 0 < (H.card : ℝ) :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hN) r) (Real.exp_pos _)).trans_le hH
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
  let mat (h : H) : {f : ι × κ → ℚ // ∀ i, (rationalHeight (f i) : ℝ) ≤ Q A K} :=
    ⟨fun ij => T h ij.1 ij.2, fun ij => (ht h ij.1 ij.2).trans (q_le hA hCK)⟩
  let f (h : Point r) := if hh : h ∈ H then enc (mat ⟨h, hh⟩) else enc (mat ⟨a, ha⟩)
  obtain ⟨b, hb⟩ := hchoice A N hA hN H n f (hn.trans (q_le hA (le_max_right _ _)))
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (q_le hA (le_max_left _ _))).trans hH)
  let H' := H.filter (fun h => f h = b)
  have hcard' : 0 < (H'.card : ℝ) :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hN) r) (Real.exp_pos _)).trans_le hb
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by exact_mod_cast hcard')
  obtain ⟨hh₀H, he₀⟩ := Finset.mem_filter.mp hh₀
  refine ⟨H', ⟨h₀, hh₀H⟩, Finset.filter_subset _ _, hh₀, hb, ?_⟩
  intro h hh
  have he := (Finset.mem_filter.mp hh).2.trans he₀.symm
  have hf₁ : f h.val = enc (mat h) := by simp [f, h.property]
  have hf₂ : f h₀ = enc (mat ⟨h₀, hh₀H⟩) := by simp [f, hh₀H]
  rw [hf₁, hf₂] at he
  have he' := congrArg Subtype.val (enc.injective he)
  funext i j
  exact congrFun he' (i, j)

/-- Extend an equation system by zero rows to a common row count. -/
private def padRows {l m d : ℕ} (T : Matrix (Fin l) (Fin d) ℚ) : Matrix (Fin m) (Fin d) ℚ :=
  fun i j => if h : i.val < l then T ⟨i.val, h⟩ j else 0

private theorem padRows_apply {l m d : ℕ} (T : Matrix (Fin l) (Fin d) ℚ)
    (x : Fin d → ℝ) (i : Fin m) :
    RatNSpec.realMap (padRows (m := m) T) x i =
      if h : i.val < l then RatNSpec.realMap T x ⟨i.val, h⟩ else 0 := by
  classical
  by_cases h : i.val < l
  · simp only [dite_eq_left h]
    change ∑ j, ((padRows (m := m) T i j : ℚ) : ℝ) * x j = _
    simp only [padRows, dite_eq_left h]
    rfl
  · simp only [dite_eq_right h]
    change ∑ j, ((padRows (m := m) T i j : ℚ) : ℝ) * x j = _
    simp [padRows, h]

private theorem padRows_kernel {l m d : ℕ} (hl : l ≤ m)
    (T : Matrix (Fin l) (Fin d) ℚ) :
    LinearMap.ker (RatNSpec.realMap (padRows (m := m) T)) = LinearMap.ker (RatNSpec.realMap T) := by
  ext x
  simp only [LinearMap.mem_ker, funext_iff]
  constructor
  · intro h i
    have hh := h (Fin.castLE hl i)
    rw [padRows_apply] at hh
    have hi : (Fin.castLE hl i).val < l := i.isLt
    rw [dite_eq_left hi] at hh
    exact hh
  · intro h i
    rw [padRows_apply]
    split
    · exact h _
    · rfl

private theorem padRows_small {l m d : ℕ} (T : Matrix (Fin l) (Fin d) ℚ)
    {x : Fin d → ℝ} {A : ℝ} {C N j : ℕ}
    (h : Rj A C N j (RatNSpec.realMap T x)) :
    Rj A C N j (RatNSpec.realMap (padRows (m := m) T) x) := by
  classical
  obtain ⟨hN, hj, q, a, e, hq, hqb, hrep⟩ := h
  refine ⟨hN, hj, q, (fun i => if hi : i.val < l then a ⟨i.val, hi⟩ else 0),
    (fun i => if hi : i.val < l then e ⟨i.val, hi⟩ else 0), hq, hqb, ?_⟩
  intro i
  rw [padRows_apply]
  by_cases hi : i.val < l
  · simpa only [dite_eq_left hi] using hrep ⟨i.val, hi⟩
  · simp [hi, show 0 ≤ Q A C / (N : ℝ) ^ j by unfold Q; positivity]


/-- Convert a bounded rational linear map on an ambient basis to its matrix. -/
private theorem rationalMatrixOfLinearMap {E : Type u} [AddCommGroup E] [Module ℝ E]
    {ι : Type} {d : ℕ} (B : Module.Basis (Fin d) ℝ E) (f : E →ₗ[ℝ] (ι → ℝ))
    {H : ℝ} (hf : ∀ i j, RationalEntryHeightAtMost (f (B j) i) H) :
    ∃ T : Matrix ι (Fin d) ℚ, (∀ i j, (rationalHeight (T i j) : ℝ) ≤ H) ∧
      ∀ x, RatNSpec.realMap T (B.equivFun x) = f x := by
  classical
  choose T heq hT using hf
  refine ⟨T, hT, ?_⟩
  intro x
  have hs := congrArg f (B.sum_equivFun x)
  rw [map_sum] at hs
  ext i
  rw [← hs]
  change (∑ j, (T i j : ℝ) * B.equivFun x j) = _
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, heq, mul_comm]

/-- Realize the horizontal conclusion by rational equations in the actual
ambient lattice coordinates, using one system for all polynomial coefficients. -/
private theorem horizontalEquations (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d k r s : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d),
      2 ≤ A →
      ∀ (p : AdaptedPolynomial M.toFilteredLieGroup r) (ζ : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
        HorizontalConclusion B A C n s p ζ →
        ∃ (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ),
          ControlledCount A D d ∧ ControlledCount A D m ∧
          (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A D) ∧
          (∀ x, horizontalProjection N x = 0 → RatNSpec.realMap T (B.basis.equivFun x) = 0) ∧
          (∀ β, 0 < totalDegree β.val →
            Rj A D n (totalDegree β.val) (RatNSpec.realMap T (B.basis.equivFun (p.coefficient β)))) ∧
          ∀ X : Fin s → N.Algebra,
            (∀ j, RatNSpec.realMap T (B.basis.equivFun (X j)) = 0) →
            ζ (leftNestedBracket N s X) = 0 := by
  obtain ⟨E, hE⟩ := RatN.quotient C
  let K := max C E
  obtain ⟨F, hF⟩ := RatN.changeCoordinates K
  let D := max F ((K + 3) * 4)
  refine ⟨D, ?_⟩
  intro A n N d k r s M B hA p ζ h
  obtain ⟨W, l, c, hc, hW, hp, hζ⟩ := h
  obtain ⟨m, T, hT⟩ := (hE A l (W.map c.toLinearMap) hA hW).1
  let f := c.toLinearMap.comp (horizontalProjection N)
  obtain ⟨U, hU, heq⟩ := rationalMatrixOfLinearMap B.basis f hc.2.2
  have hCK : C ≤ K := le_max_left _ _
  have hEK : E ≤ K := le_max_right _ _
  have hKD : K ≤ D := (show K ≤ (K + 3) * 4 by omega).trans (le_max_right _ _)
  have hpow {a b : ℕ} (h : a ≤ b) := (InvSize.boundsMonotone A a b hA h).1
  have hTK : IsQuotientCoordinateMap A K (W.map c.toLinearMap) T := by
    obtain ⟨hl, hm, hb, hs, hk⟩ := hT
    exact ⟨hl.trans (hpow hEK), hm.trans (hpow hEK), fun i j => (hb i j).trans (q_le hA hEK), hs, hk⟩
  refine ⟨m, T * U, hc.1.trans (hpow (hCK.trans hKD)), hTK.2.1.trans (hpow hKD),
    ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (matrix_height_mul hA (by
      simpa only [Fintype.card_fin] using (show ControlledCount A K l from hTK.1))
      T U hTK.2.2.1 (fun i j => (hU i j).trans (q_le hA hCK)) i j).trans
        (q_le hA (le_max_right _ _))
  · intro x hx
    rw [realMap_mul, heq]
    change RatNSpec.realMap T (c (horizontalProjection N x)) = 0
    rw [hx, map_zero, map_zero]
  · intro β hβ
    rw [realMap_mul, heq]
    obtain ⟨m₀, T₀, hT₀, hnear⟩ := hp β hβ
    have hT₀K : IsQuotientCoordinateMap A K (W.map c.toLinearMap) T₀ := by
      obtain ⟨hl, hm, hb, hs, hk⟩ := hT₀
      exact ⟨hl.trans (hpow hCK), hm.trans (hpow hCK), fun i j => (hb i j).trans (q_le hA hCK), hs, hk⟩
    apply enlargeApproximation hA (le_max_left F _)
    apply (RatN.smallRj A F n (totalDegree β.val) _).mp
    exact hF A n (totalDegree β.val) l m₀ m hA (W.map c.toLinearMap) T₀ T
      (c (horizontalProjection N (p.coefficient β))) true hT₀K hTK
      (small_mono (q_le hA hCK) ((RatN.smallRj A C n (totalDegree β.val) _).mpr hnear))
  · intro X hX
    apply hζ
    intro i
    have hh := hX i
    rw [realMap_mul, heq] at hh
    have hmem : f (X i) ∈ W.map c.toLinearMap := by
      rw [← hTK.2.2.2.2]
      exact LinearMap.mem_ker.mpr hh
    obtain ⟨w, hw, he⟩ := hmem
    have h := c.injective he
    exact h ▸ hw


/-- Pull the horizontal equations back along the fixed Lie map and select one
system on a dense set. A representative retained functional tests every
bracket of vectors in its kernel. -/
private theorem commonHorizontalEquations (r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n : ℕ) (N : NilpotentLieGroup.{u,v}) (d e k s : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (E : Type u) [LieRing E] [LieAlgebra ℝ E]
      (b : Module.Basis (Fin e) ℝ E) (L : E →ₗ⁅ℝ⁆ N.Algebra),
      2 ≤ A → 0 < n → ControlledCount A C e →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (L (b j)) i) (Q A C)) →
      ∀ (H : Finset (Point r)) (c : H → MultiIndex r k → E)
        (p : H → AdaptedPolynomial M.toFilteredLieGroup r)
        (ζ : H → (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ),
        (n : ℝ) ^ r / Q A C ≤ H.card →
        (∀ h β, L (c h β) = (p h).coefficient β) →
        (∀ h, HorizontalConclusion B A C n s (p h) (ζ h)) →
        ∃ (m : ℕ) (T : Matrix (Fin m) (Fin e) ℚ) (H' : Finset (Point r)) (h₀ : H),
          ControlledCount A D m ∧
          (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A D) ∧
          H' ⊆ H ∧ h₀.val ∈ H' ∧ (n : ℝ) ^ r / Q A D ≤ H'.card ∧
          (∀ x, horizontalProjection N (L x) = 0 → RatNSpec.realMap T (b.equivFun x) = 0) ∧
          (∀ (h : H), h.val ∈ H' → ∀ β, 0 < totalDegree β.val →
            Rj A D n (totalDegree β.val) (RatNSpec.realMap T (b.equivFun (c h β)))) ∧
          ∀ X : Fin s → E, (∀ j, RatNSpec.realMap T (b.equivFun (X j)) = 0) →
            ζ h₀ (leftNestedBracket N s (L ∘ X)) = 0 := by
  classical
  obtain ⟨J, hJ⟩ := horizontalEquations.{u,v} C
  let K := max 1 (max C J)
  let P := (K + 3) * 4
  obtain ⟨F, hF⟩ := constantMatrixOnDenseSet r P
  let D := max P F
  refine ⟨D, ?_⟩
  intro A n N d e k s M B E _ _ b L hA hN he hL H c p ζ hH hcoeff hhor
  have hCK : C ≤ K := (le_max_left C J).trans (le_max_right _ _)
  have hJK : J ≤ K := (le_max_right C J).trans (le_max_right _ _)
  have hKP : K ≤ P := by dsimp [P]; omega
  have hPD : P ≤ D := le_max_left _ _
  have hpow {a b : ℕ} (hab : a ≤ b) := (InvSize.boundsMonotone A a b hA hab).1
  let L' := B.basis.equivFun.toLinearMap.comp L.toLinearMap
  obtain ⟨V, hV, hVeq⟩ := rationalMatrixOfLinearMap b L' hL
  choose m T hd hm hT hkill hsmall hbracket using fun h : H =>
    hJ A n N d k r s M B hA (p h) (ζ h) (hhor h)
  let l := ⌊power A K⌋₊
  have hl : ControlledCount A K l := Nat.floor_le (by unfold power; positivity)
  have hml (h : H) : m h ≤ l := Nat.le_floor ((hm h).trans (hpow hJK))
  let W (h : H) : Matrix (Fin l) (Fin e) ℚ := padRows (T h * V)
  have hW (h : H) (i : Fin l) (j : Fin e) : (InvSizeSpec.rationalHeight (W h i j) : ℝ) ≤ Q A P := by
    have hb := matrix_height_mul hA
      (by simpa only [Fintype.card_fin] using
        (show ControlledCount A K d from (hd h).trans (hpow hJK)))
      (T h) V (fun i j => (hT h i j).trans (q_le hA hJK)) (fun i j => (hV i j).trans (q_le hA hCK))
    by_cases hi : i.val < m h
    · simpa only [W, padRows, dite_eq_left hi] using hb ⟨i.val, hi⟩ j
    · have h₁ := q_one_le hA P
      simpa [W, padRows, hi, InvSizeSpec.rationalHeight] using h₁
  obtain ⟨H', h₀, hsub, hh₀, hdense, hsame⟩ := hF A n (Fin l) (Fin e) hA hN
    (by simpa only [Fintype.card_fin] using (show ControlledCount A P l from hl.trans (hpow hKP)))
    (by simpa only [Fintype.card_fin] using
      (show ControlledCount A P e from he.trans (hpow (hCK.trans hKP))))
    H W ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (q_le hA (hCK.trans hKP))).trans hH) hW
  refine ⟨l, W h₀, H', h₀, hl.trans (hpow (hKP.trans hPD)),
    (fun i j => (hW h₀ i j).trans (q_le hA hPD)), hsub, hh₀,
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (q_le hA (le_max_right _ _))).trans
      hdense, ?_, ?_, ?_⟩
  · intro x hx
    apply LinearMap.mem_ker.mp
    change b.equivFun x ∈ LinearMap.ker (RatNSpec.realMap (padRows (T h₀ * V)))
    rw [padRows_kernel (hml h₀), LinearMap.mem_ker, realMap_mul, hVeq]
    exact hkill h₀ (L x) hx
  · intro h hh β hβ
    rw [← hsame h hh]
    change Rj A D n (totalDegree β.val) (RatNSpec.realMap (padRows (T h * V)) (b.equivFun (c h β)))
    apply padRows_small
    rw [realMap_mul, hVeq]
    change Rj A D n (totalDegree β.val) (RatNSpec.realMap (T h) (B.basis.equivFun (L (c h β))))
    rw [hcoeff]
    exact enlargeApproximation hA (hJK.trans (hKP.trans hPD)) (hsmall h β hβ)
  · intro X hX
    apply hbracket h₀
    intro i
    have hh := LinearMap.mem_ker.mpr (hX i)
    change b.equivFun (X i) ∈ LinearMap.ker (RatNSpec.realMap (padRows (T h₀ * V))) at hh
    rw [padRows_kernel (hml h₀), LinearMap.mem_ker, realMap_mul, hVeq] at hh
    exact hh

/-- Extend a rational map from an injectively parametrized subspace using
a controlled rational section of the coordinate matrix. -/
private theorem extendRationalLinearMap (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (m e : ℕ) (ι : Type) [Fintype ι] (F : Type u) [AddCommGroup F] [Module ℝ F],
      2 ≤ A → ControlledCount A C e →
      ∀ (b : Module.Basis (Fin e) ℝ F) (J : F →ₗ[ℝ] (ι → ℝ))
        (T : Matrix (Fin m) (Fin e) ℚ),
        Function.Injective J →
        (∀ i j, RationalEntryHeightAtMost (J (b j) i) (Q A C)) →
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
        ∃ S : Matrix (Fin m) ι ℚ,
          (∀ i j, (rationalHeight (S i j) : ℝ) ≤ Q A D) ∧
          ∀ x, RatNSpec.realMap S (J x) = RatNSpec.realMap T (b.equivFun x) := by
  let E := (C + 3) * 4
  let D := (E + 3) * 4
  refine ⟨D, ?_⟩
  intro A m e ι _ F _ _ hA he b J T hJ hj hT
  obtain ⟨V, hV, heq⟩ := rationalMatrixOfLinearMap b J hj
  obtain ⟨U, hU, hsec⟩ := controlled_section hA
    (by simpa only [Fintype.card_fin] using he : ControlledCount A C (Fintype.card (Fin e))) V hV
  have hCE : C ≤ E := by dsimp [E]; omega
  have hVE : Function.Injective (RatNSpec.realMap V) := by
    intro x y h
    obtain ⟨x, rfl⟩ := b.equivFun.surjective x
    obtain ⟨y, rfl⟩ := b.equivFun.surjective y
    rw [heq, heq] at h
    exact congrArg b.equivFun (hJ h)
  refine ⟨T * U, ?_, ?_⟩
  · intro i j
    have hcount : ControlledCount A E e := he.trans (InvSize.boundsMonotone A C E hA hCE).1
    exact matrix_height_mul hA (by simpa only [Fintype.card_fin] using hcount)
      T U (fun i j => (hT i j).trans (q_le hA hCE)) hU i j
  · intro x
    have h := hVE (hsec (b.equivFun x))
    rw [heq] at h
    rw [realMap_mul, h]



open private small_map matrixExponent from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private controlled_mono centralSeries_le_layer from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem realMap_column {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Matrix ι κ ℚ) (j : κ) :
    realMap T (Pi.single j 1) = fun i => (T i j : ℝ) := by
  classical
  ext i
  simp [realMap, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

private theorem realMap_range {l d : ℕ} (T : Matrix (Fin l) (Fin d) ℚ) :
    LinearMap.range (realMap T) = Submodule.span ℝ (Set.range (fun j i => (T i j : ℝ))) := by
  rw [realMap, Matrix.range_mulVecLin]
  rfl

private theorem factorMatrix {ι : Type} {A : ℝ} {C d l : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d)
    (F : Matrix (Fin l) (Fin d) ℚ) (G : Matrix ι (Fin d) ℚ)
    (hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A C)
    (hG : ∀ i j, (rationalHeight (G i j) : ℝ) ≤ Q A C)
    (hker : LinearMap.ker (realMap F) ≤ LinearMap.ker (realMap G)) :
    ∃ U : Matrix ι (Fin l) ℚ,
      (∀ i j, (rationalHeight (U i j) : ℝ) ≤ Q A ((((C + 3) * 4) + 3) * 4)) ∧
      ∀ x, realMap U (realMap F x) = realMap G x := by
  let E := (C + 3) * 4
  obtain ⟨V, hV, hFV⟩ := controlled_section hA (by simpa using hd) F hF
  have hCE : C ≤ E := by dsimp [E]; omega
  refine ⟨G * V, matrix_height_mul hA (by simpa using count_le hA hCE hd)
    G V (fun i j => (hG i j).trans (q_le hA hCE)) hV, ?_⟩
  intro x
  have hx : x - realMap V (realMap F x) ∈ LinearMap.ker (realMap F) := by
    rw [LinearMap.mem_ker, map_sub, hFV, sub_self]
  have hy := LinearMap.mem_ker.mp (hker hx)
  rw [map_sub, sub_eq_zero] at hy
  rw [realMap_mul, ← hy]

private theorem projectedKernel (C : ℕ) : ∃ D : ℕ, C ≤ D ∧
    ∀ (A : ℝ) (n e l m : ℕ), 2 ≤ A →
      ControlledCount A C e → ControlledCount A C l → ControlledCount A C m →
      ∀ (T : Matrix (Fin m) (Fin e) ℚ) (F : Matrix (Fin l) (Fin e) ℚ),
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
      (∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A C) →
      let W := (LinearMap.ker (realMap T)).map (realMap F)
      ControlledSubspace A D W ∧
      (∃ U : Matrix (Fin e) (Fin l) ℚ,
        (∀ i j, (rationalHeight (U i j) : ℝ) ≤ Q A D) ∧
        ∀ w ∈ W, realMap T (realMap U w) = 0 ∧ realMap F (realMap U w) = w) ∧
      ∀ j z, Rj A C n j (realMap T z) → ∃ w ∈ W, Rj A D n j (realMap F z - w) := by
  let K := (C + 3) * 7
  let H := (K + 3) * 4
  let I := (H + 3) * 4
  let E := max C (matrixExponent ((C + 3) * 4))
  let D := max ((I + 3) * 4) (matrixExponent E)
  have hCK : C ≤ K := by dsimp [K]; omega
  have hKH : K ≤ H := by dsimp [H]; omega
  have hHI : H ≤ I := by dsimp [I]; omega
  have hID : I ≤ D := (show I ≤ (I + 3) * 4 by omega).trans (le_max_left _ _)
  refine ⟨D, hCK.trans (hKH.trans (hHI.trans hID)), ?_⟩
  intro A n e l m hA he hl hm T F hT hF W
  have hq {a b : ℕ} (hab : a ≤ b) := q_le (A := A) hA hab
  have hcount {a b t : ℕ} (hab : a ≤ b) (ht : ControlledCount A a t) := count_le hA hab ht
  obtain ⟨k, B, _, hk, hB, _, hspan⟩ := controlled_kernel hA (by simpa using hm) he T hT
  change Submodule.span ℝ (Set.range (fun j i => (B i j : ℝ))) = _ at hspan
  have hker : LinearMap.range (realMap B) = LinearMap.ker (realMap T) :=
    (realMap_range B).trans hspan
  let G := F * B
  have hG : ∀ i j, (rationalHeight (G i j) : ℝ) ≤ Q A H :=
    matrix_height_mul hA (by simpa using hcount hCK he) F B
      (fun i j => (hF i j).trans (hq hCK)) hB
  have hGmap : realMap G = (realMap F).comp (realMap B) := LinearMap.ext (realMap_mul F B)
  have hW : LinearMap.range (realMap G) = W := by
    rw [hGmap, LinearMap.range_comp, hker]
  obtain ⟨V, hV, hGV⟩ := controlled_section hA (by simpa using hcount hKH hk) G hG
  refine ⟨?_, ⟨B * V, ?_, ?_⟩, ?_⟩
  · rw [← hW, realMap_range]
    exact controlled_mono hA (hHI.trans hID)
      (controlled_span (hcount (hCK.trans hKH) hl) (fun j i => G i j) (fun j i => hG i j))
  · intro i j
    exact (matrix_height_mul hA (by simpa using hcount (hKH.trans hHI) hk) B V
      (fun i j => (hB i j).trans (hq (hKH.trans hHI))) hV i j).trans (hq (le_max_left _ _))
  · intro w hw
    rw [← hW] at hw
    obtain ⟨x, rfl⟩ := hw
    rw [realMap_mul]
    refine ⟨LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_range_self (realMap B) _), ?_⟩
    rw [← realMap_mul]
    exact hGV x
  · intro j z hz
    obtain ⟨w, hw, hnear⟩ := quotient_forward hA (by simpa using hm) (by simpa using he)
      T hT z ((RatN.smallRj A C n j _).mpr hz)
    refine ⟨realMap F w, ⟨w, hw, rfl⟩, ?_⟩
    rw [← map_sub]
    apply (RatN.smallRj A D n j _).mp
    have hCE : C ≤ E := le_max_left _ _
    exact small_mono (hq (le_max_right _ _)) (small_map hA (by simpa using hcount hCE hl)
      (by simpa using hcount hCE he) F _ (fun i t => (hF i t).trans (hq hCE))
      (small_mono (hq (le_max_right _ _)) hnear))


private def relativeDiagonal {E : Type u} [LieRing E] [LieAlgebra ℝ E]
    {S : LieSubalgebra ℝ (E × E)} (h : ∀ x : E, (x, x) ∈ S) : E →ₗ⁅ℝ⁆ S where
  toFun x := ⟨(x, x), h x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def relativeOffDiagonal {E : Type u} [LieRing E] [LieAlgebra ℝ E]
    {S : LieSubalgebra ℝ (E × E)} {J : LieIdeal ℝ E}
    (h : ∀ x : J, (x.val, 0) ∈ S) : J →ₗ[ℝ] S where
  toFun x := ⟨(x.val, 0), h x⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add 0).symm)
  map_smul' t _ := Subtype.ext (Prod.ext rfl (smul_zero t).symm)

private theorem mem_derived_bracket {E : Type u} [LieRing E] [LieAlgebra ℝ E] (x y : E) :
    ⁅x, y⁆ ∈ LieModule.lowerCentralSeries ℝ E E 1 := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

theorem relativeSquareAbelianization : relativeSquareAbelianizationStatement.{u} := by
  intro E _ _ J S hS z
  let I := ⁅(⊤ : LieIdeal ℝ E), J⁆
  let K := LieModule.lowerCentralSeries ℝ S S 1
  let C := LieModule.lowerCentralSeries ℝ E E 1
  let f := ((LieHom.snd ℝ E E).comp S.incl).toLinearMap
  let diff := ((LieHom.fst ℝ E E).comp S.incl).toLinearMap - f
  change z ∈ K ↔ f z ∈ C ∧ diff z ∈ I
  constructor
  · have hle : K.toSubmodule ≤ C.toSubmodule.comap f ⊓ I.toSubmodule.comap diff := by
      dsimp only [K]
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨a, _, b, _, rfl⟩
      refine ⟨mem_derived_bracket a.val.2 b.val.2, ?_⟩
      change ⁅a.val.1, b.val.1⁆ - ⁅a.val.2, b.val.2⁆ ∈ I
      have ha := (hS a.val).mp a.property
      have hb := (hS b.val).mp b.property
      have h₁ : ⁅a.val.1 - a.val.2, b.val.1⁆ ∈ I := by
        rw [← lie_skew]
        exact I.neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ha)
      have h₂ : ⁅a.val.2, b.val.1 - b.val.2⁆ ∈ I :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hb
      have he : ⁅a.val.1, b.val.1⁆ - ⁅a.val.2, b.val.2⁆ =
          ⁅a.val.1 - a.val.2, b.val.1⁆ + ⁅a.val.2, b.val.1 - b.val.2⁆ := by
        rw [sub_lie, lie_sub]; abel
      rw [he]
      exact I.add_mem h₁ h₂
    exact fun hz => hle hz
  · rintro ⟨hz₁, hz₂⟩
    let diag := relativeDiagonal (fun x => (hS _).mpr (by simp))
    let off := relativeOffDiagonal (fun x : J => (hS _).mpr (by simp [x.property]))
    have hI : I ≤ J := LieSubmodule.lie_le_right J ⊤
    let w : J := ⟨diff z, hI hz₂⟩
    have hd : diag (f z) ∈ K := LieIdeal.map_lowerCentralSeries_le 1
      (LieIdeal.mem_map (f := diag) hz₁)
    have hoff : I.toSubmodule ≤ (K.toSubmodule.comap off).map J.toSubmodule.subtype := by
      change (⁅(⊤ : LieIdeal ℝ E), J⁆).toSubmodule ≤ _
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨a, _, b, hb, rfl⟩
      refine ⟨⟨⁅a, b⁆, J.lie_mem hb⟩, ?_, rfl⟩
      change off ⟨⁅a, b⁆, J.lie_mem hb⟩ ∈ K
      have he : off ⟨⁅a, b⁆, J.lie_mem hb⟩ = ⁅diag a, off ⟨b, hb⟩⁆ :=
        Subtype.ext (Prod.ext rfl (lie_zero a).symm)
      rw [he]
      exact mem_derived_bracket _ _
    obtain ⟨w', hw', he⟩ := hoff hz₂
    have hww : w' = w := Subtype.ext he
    have hsum : diag (f z) + off w = z := by
      apply Subtype.ext
      change (z.val.2 + (z.val.1 - z.val.2), z.val.2 + 0) = z.val
      exact Prod.ext (by abel_nf) (add_zero _)
    rw [← hsum]
    exact K.add_mem hd (hww ▸ hw')

private theorem mappedCoefficients {N P : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredLieGroup N k} {X : FilteredLieGroup P k}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (p : AdaptedPolynomial M r) (g : AdaptedPolynomial X r)
    (f : P.Algebra →ₗ[ℝ] N.Algebra)
    (h : ∀ x, f (g.logPolynomial x) = p.logPolynomial x) :
    ∀ β, f (g.coefficient β) = p.coefficient β := by
  intro β
  apply B.equivFun.injective
  funext i
  apply congrFun (coefficients_ext
    (fun j => B.equivFun (f (g.coefficient j)) i)
    (fun j => B.equivFun (p.coefficient j) i) ?_) β
  intro x
  simpa only [AdaptedPolynomial.logPolynomial, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using congrArg (fun y => B.equivFun y i) (h x)

open private height_add height_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
open private q_square_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
open private power_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem rationalDifference {A : ℝ} {C : ℕ} (hA : 2 ≤ A) {x y : ℝ}
    (hx : RationalEntryHeightAtMost x (Q A C)) (hy : RationalEntryHeightAtMost y (Q A C)) :
    RationalEntryHeightAtMost (x - y) (Q A (C + 2)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  refine ⟨a - b, Rat.cast_sub _ _, ?_⟩
  have hnat : rationalHeight (a - b) ≤ 2 * (rationalHeight a * rationalHeight b) := by
    change RationalOpsSpec.height (a - b) ≤
      2 * (RationalOpsSpec.height a * RationalOpsSpec.height b)
    rw [sub_eq_add_neg, ← height_neg b]
    exact height_add a (-b)
  have h₂ : 2 ≤ Q A (C + 1) := by
    unfold Q
    linarith [Real.add_one_le_exp (power A (C + 1)), power_one_le hA (C + 1)]
  calc
    (rationalHeight (a - b) : ℝ) ≤ 2 * ((rationalHeight a : ℝ) * (rationalHeight b : ℝ)) := by
      exact_mod_cast hnat
    _ ≤ 2 * Q A C ^ 2 := by
      rw [pow_two]
      gcongr
      exact (Real.exp_pos _).le
    _ ≤ Q A (C + 1) ^ 2 := by nlinarith [q_square_le A C hA, sq_nonneg (Q A (C + 1) - 2)]
    _ ≤ Q A (C + 2) := q_square_le A (C + 1) hA

private def secondCoordinates {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) :
    S →ₗ[ℝ] ((Fin d ⊕ Fin d) → ℝ) where
  toFun z := Sum.elim (B.basis.equivFun z.val.2) (B.basis.equivFun (z.val.1 - z.val.2))
  map_add' x y := by
    funext i
    cases i with
    | inl i =>
      change B.basis.equivFun (x.val.2 + y.val.2) i = _
      simp
    | inr i =>
      change B.basis.equivFun (x.val.1 + y.val.1 - (x.val.2 + y.val.2)) i =
        B.basis.equivFun (x.val.1 - x.val.2) i + B.basis.equivFun (y.val.1 - y.val.2) i
      rw [add_sub_add_comm]
      simp
  map_smul' t x := by
    funext i
    cases i with
    | inl i =>
      change B.basis.equivFun (t • x.val.2) i = _
      simp
    | inr i =>
      change B.basis.equivFun (t • x.val.1 - t • x.val.2) i =
        t * B.basis.equivFun (x.val.1 - x.val.2) i
      rw [← smul_sub]
      simp

private theorem secondCoordinates_injective {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) :
    Function.Injective (secondCoordinates B S) := by
  intro x y he
  have h₂ : x.val.2 = y.val.2 := B.basis.equivFun.injective
    (funext fun i => congrFun he (Sum.inl i))
  have hdiff : x.val.1 - x.val.2 = y.val.1 - y.val.2 :=
    B.basis.equivFun.injective (funext fun i => congrFun he (Sum.inr i))
  rw [h₂, sub_left_inj] at hdiff
  exact Subtype.ext (Prod.ext hdiff h₂)

private theorem realMap_split {m d : ℕ} (T : Matrix (Fin m) (Fin d ⊕ Fin d) ℚ)
    (x y : Fin d → ℝ) :
    realMap T (Sum.elim x y) =
      realMap (fun i j => T i (Sum.inl j)) x + realMap (fun i j => T i (Sum.inr j)) y := by
  ext i
  exact Fintype.sum_sum_type (fun j : Fin d ⊕ Fin d => (T i j : ℝ) * Sum.elim x y j)

private def firstCoordinates {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d) :
    N.Algebra →ₗ[ℝ] (Fin j → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj (Fin.castLE hj i)).comp B.basis.equivFun.toLinearMap

private def firstCoordinateLift {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) :
    (Fin j → ℝ) →ₗ[ℝ] N.Algebra :=
  B.basis.equivFun.symm.toLinearMap.comp (LinearMap.pi fun i =>
    if h : i.val < j then LinearMap.proj ⟨i.val, h⟩ else 0)

private theorem firstCoordinateLift_right {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (x : Fin j → ℝ) :
    firstCoordinates B hj (firstCoordinateLift B x) = x := by
  ext i
  change B.basis.equivFun (B.basis.equivFun.symm _) (Fin.castLE hj i) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [i.isLt]

private theorem firstCoordinateLift_basis {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (i : Fin j) :
    firstCoordinateLift B (Pi.single i 1) = B.basis (Fin.castLE hj i) := by
  apply B.basis.equivFun.injective
  ext t
  rw [Module.Basis.equivFun_self]
  change B.basis.equivFun (B.basis.equivFun.symm _) t = _
  rw [LinearEquiv.apply_symm_apply]
  by_cases ht : t.val < j
  · have he : (⟨t.val, ht⟩ : Fin j) = i ↔ t = Fin.castLE hj i := by
      simp only [Fin.ext_iff, Fin.val_castLE]
    simp [ht, Pi.single_apply, he, eq_comm (a := t)]
  · have he : Fin.castLE hj i ≠ t := by
      intro he
      exact ht (he ▸ i.isLt)
    simp [ht, he]

private theorem firstCoordinates_kernel {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    (hTail : M.lieLayer 2 = (basisTail (fun i => B.basis i) j : Set N.Algebra)) (x : N.Algebra) :
    x ∈ M.lieLayer 2 ↔ firstCoordinates B hj x = 0 := by
  rw [hTail, SetLike.mem_coe, mem_tail_iff_coords]
  exact ⟨fun h => funext (fun i => h (Fin.castLE hj i) i.isLt),
    fun h i hi => congrFun h ⟨i.val, hi⟩⟩

private theorem firstCoordinates_height {N : NilpotentLieGroup.{u,v}} {k d j : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hj : j ≤ d)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (i : Fin j) (t : Fin d) :
    RationalEntryHeightAtMost (firstCoordinates B hj (B.basis t) i) (Q A C) := by
  classical
  let q : ℚ := if t = Fin.castLE hj i then 1 else 0
  refine ⟨q, ?_, ?_⟩
  · change (q : ℝ) = B.basis.equivFun (B.basis t) (Fin.castLE hj i)
    rw [Module.Basis.equivFun_self]
    by_cases h : t = Fin.castLE hj i <;> simp [q, h]
  · by_cases h : t = Fin.castLE hj i <;> simpa [q, h, rationalHeight] using q_one_le hA C


set_option maxHeartbeats 1000000 in
theorem pairedCoordinates : pairedCoordinatesStatement.{u,v} := by
  classical
  intro k r C
  obtain ⟨E, hE⟩ := Bracket.layerBases.{u,v} k C
  obtain ⟨G, hG⟩ := commonHorizontalEquations.{u,v} r C
  let K := max (C + 2) (max E G)
  obtain ⟨R, hR⟩ := extendRationalLinearMap.{u} K
  let U := max ((K + 3) * 4) (max R ((((K + 3) * 4) + 3) * 4))
  obtain ⟨Z, hUZ, hZ⟩ := projectedKernel U
  let D := max Z ((((U + 3) * 4) + 3) * 4)
  refine ⟨D, ?_⟩
  intro N d M B p A n s η hA hn _ hd hB data
  have hq {a b : ℕ} (hab : a ≤ b) := q_le (A := A) hA hab
  have hc {a b t : ℕ} (hab : a ≤ b) (ht : ControlledCount A a t) := count_le hA hab ht
  have hCK : C ≤ K := (Nat.le_add_right C 2).trans (le_max_left _ _)
  have hEK : E ≤ K := (le_max_left E G).trans (le_max_right _ _)
  have hGK : G ≤ K := (le_max_right E G).trans (le_max_right _ _)
  have hKU : K ≤ U := (show K ≤ (K + 3) * 4 by omega).trans (le_max_left _ _)
  have hZD : Z ≤ D := le_max_left _ _
  have hUD := hUZ.trans hZD
  have hKD := hKU.trans hUD
  have hCD := hCK.trans hKD
  have hRK : R ≤ U := (le_max_left R _).trans (le_max_right _ _)
  obtain ⟨_, _, l, c, hC, _⟩ := hE B A hA hd hB
  let π := c.toLinearMap.comp (horizontalProjection N)
  obtain ⟨F₀, hF₀, eF₀⟩ := rationalMatrixOfLinearMap B.basis π hC.2.2
  obtain ⟨j, hj, ht⟩ := B.adapted_tail 2
  let J : LieIdeal ℝ N.Algebra :=
    { basisTail (fun i => B.basis i) j with lie_mem := fun h => B.ideal_tail j _ _ h }
  have hJ : (J : Set N.Algebra) = M.lieLayer 2 := ht.symm
  have hderived : N.lowerCentral 2 ≤ J := by
    obtain ⟨f, hf⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
    intro x hx
    change x ∈ (J : Set N.Algebra)
    rw [hJ]
    change x ∈ M.toFilteredLieGroup.lieLayer 2
    rw [← (hf 2).1]
    exact centralSeries_le_layer f 1 hx
  have hS (z : N.Algebra × N.Algebra) : z ∈ data.S ↔ z.1 - z.2 ∈ J := by
    change z ∈ (data.S : Set _) ↔ z.1 - z.2 ∈ (J : Set N.Algebra)
    rw [data.pair_space, hJ]
    change z.2 ∈ M.lieLayer 1 ∧ _ ↔ _
    have htop : z.2 ∈ M.lieLayer 1 := by
      change N.exp z.2 ∈ M.layer 1
      rw [M.layer_one]
      trivial
    simp [htop]
  let π₂ := (LieHom.snd ℝ N.Algebra N.Algebra).comp (data.S.incl.comp data.l.toLieHom)
  have hπ₂ (z : data.P.Algebra) : π₂ z = (data.l z).val.2 := rfl
  have hcoeff₂ (h : data.H) (β : MultiIndex r k) :
      π₂ ((data.g h).coefficient β) = p.coefficient β :=
    mappedCoefficients B.basis p (data.g h) π₂.toLinearMap (fun x => by
      have h := congrArg Prod.snd (data.trajectory h x).1
      exact h.trans ((Bch.diffeomorphism N).1 _)) β
  have hcoeffL (h : data.H) (β : MultiIndex r k) :
      data.L ((data.g h).coefficient β) = (data.p' h).coefficient β :=
    mappedCoefficients data.BY.basis (data.p' h) (data.g h) data.L.toLinearMap
      (fun x => (data.trajectory h x).2) β
  obtain ⟨m, T, H, h₀, hm, hT, hsub, hmem, hdense, hkill, hsmall, hbrackets⟩ :=
    hG A n data.R data.t data.e k (s - 1) data.Y data.BY data.P.Algebra data.BX.basis
      data.L hA hn data.dim_pair data.height_quotient data.H
      (fun h β => (data.g h).coefficient β) data.p' data.ζ data.dense_shifts hcoeffL data.horizontal
  let test := (realMap T).comp data.BX.basis.equivFun.toLinearMap
  let q := data.L.comp data.l.symm.toLieHom
  have hkillDerived (z : data.S) (hz : z ∈ LieModule.lowerCentralSeries ℝ data.S data.S 1) :
      test (data.l.symm z) = 0 := by
    apply hkill
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact LieIdeal.map_lowerCentralSeries_le 1 (LieIdeal.mem_map (f := q) hz)
  let diag := relativeDiagonal (fun x => (hS _).mpr (by simp))
  have hdiag (x : N.Algebra) (hx : horizontalProjection N x = 0) :
      test (data.l.symm (diag x)) = 0 := by
    apply hkillDerived
    exact (relativeSquareAbelianization J data.S hS (diag x)).mpr
      ⟨(Submodule.Quotient.mk_eq_zero _).mp hx, by change x - x ∈ _; simp⟩
  let pair := (secondCoordinates B data.S).comp data.l.toLinearEquiv.toLinearMap
  have hpair : Function.Injective pair := (secondCoordinates_injective B _).comp data.l.injective
  have hpairHt (i : Fin d ⊕ Fin d) (j : Fin data.e) :
      RationalEntryHeightAtMost (pair (data.BX.basis j) i) (Q A K) := by
    cases i with
    | inl i =>
      obtain ⟨q, hqv, hqb⟩ := (data.height_pair j i).2
      exact ⟨q, hqv, hqb.trans (hq hCK)⟩
    | inr i =>
      change RationalEntryHeightAtMost
        (B.basis.equivFun ((data.l (data.BX.basis j)).val.1 - (data.l (data.BX.basis j)).val.2) i) _
      rw [map_sub]
      obtain ⟨q, hqv, hqb⟩ := rationalDifference hA
        (data.height_pair j i).1 (data.height_pair j i).2
      exact ⟨q, hqv, hqb.trans (hq (le_max_left _ _))⟩
  obtain ⟨V, hV, eV⟩ := hR A m data.e (Fin d ⊕ Fin d) data.P.Algebra hA
    (hc hCK data.dim_pair) data.BX.basis pair T hpair hpairHt
    (fun i j => (hT i j).trans (hq hGK))
  let a₀ : Matrix (Fin m) (Fin d) ℚ := fun i j => V i (Sum.inl j)
  let b : Matrix (Fin m) (Fin d) ℚ := fun i j => V i (Sum.inr j)
  have hsplit (x : data.P.Algebra) : test x =
      realMap a₀ (B.basis.equivFun (data.l x).val.2) +
      realMap b (B.basis.equivFun ((data.l x).val.1 - (data.l x).val.2)) :=
    (eV x).symm.trans (realMap_split V _ _)
  have haker : LinearMap.ker (realMap F₀) ≤ LinearMap.ker (realMap a₀) := by
    intro x hx
    obtain ⟨y, rfl⟩ := B.basis.equivFun.surjective x
    rw [LinearMap.mem_ker, eF₀] at hx
    have hy : horizontalProjection N y = 0 := c.injective (by simpa [π] using hx)
    have he := hsplit (data.l.symm (diag y))
    rw [LieEquiv.apply_symm_apply] at he
    change test (data.l.symm (diag y)) = realMap a₀ (B.basis.equivFun y) +
      realMap b (B.basis.equivFun (y - y)) at he
    rw [hdiag y hy, sub_self, map_zero, map_zero, add_zero] at he
    exact LinearMap.mem_ker.mpr he.symm
  obtain ⟨a, ha, ea⟩ := factorMatrix hA (hc (hCK.trans hKU) hd) F₀ a₀
    (fun i j => (hF₀ i j).trans (hq (hEK.trans hKU)))
    (fun i j => (hV i (Sum.inl j)).trans (hq hRK)) haker
  have hsplit' (x : data.P.Algebra) : test x =
      realMap a (π (data.l x).val.2) +
      realMap b (B.basis.equivFun ((data.l x).val.1 - (data.l x).val.2)) := by
    rw [← eF₀, ea]
    exact hsplit x
  have hbkill : (⁅(⊤ : LieIdeal ℝ N.Algebra), J⁆).toSubmodule ≤
      ((realMap b).comp B.basis.equivFun.toLinearMap).ker := by
    intro x hx
    have hxJ : x ∈ J := LieSubmodule.lie_le_right J ⊤ hx
    let z : data.S := ⟨(x, 0), (hS _).mpr (by simpa using hxJ)⟩
    have hz := hkillDerived z ((relativeSquareAbelianization J data.S hS z).mpr
      ⟨by exact zero_mem _, by change x - 0 ∈ _; simpa using hx⟩)
    have he := hsplit (data.l.symm z)
    rw [LieEquiv.apply_symm_apply, hz] at he
    change 0 = realMap a₀ (B.basis.equivFun 0) + realMap b (B.basis.equivFun (x - 0)) at he
    simpa using he.symm
  obtain ⟨K₁, hK₁, eK₁⟩ := rationalMatrixOfLinearMap B.basis (firstCoordinates B hj)
    (firstCoordinates_height B hj hA (C := K))
  have hKker : LinearMap.ker (realMap F₀) ≤ LinearMap.ker (realMap K₁) := by
    intro z hz
    obtain ⟨x, rfl⟩ := B.basis.equivFun.surjective z
    rw [LinearMap.mem_ker, eF₀] at hz
    have hx : horizontalProjection N x = 0 := c.injective (by simpa [π] using hz)
    have hxJ := hderived ((Submodule.Quotient.mk_eq_zero _).mp hx)
    exact LinearMap.mem_ker.mpr ((eK₁ x).trans ((firstCoordinates_kernel B hj ht x).mp (hJ ▸ hxJ)))
  obtain ⟨K₂, hK₂, eK₂⟩ := factorMatrix hA (hc hCK hd) F₀ K₁
    (fun i j => (hF₀ i j).trans (hq hEK)) hK₁ hKker
  obtain ⟨Y, hY, eY⟩ := rationalMatrixOfLinearMap data.BX.basis
    (B.basis.equivFun.toLinearMap.comp π₂.toLinearMap) (fun i j => (data.height_pair j i).2)
  let F := F₀ * Y
  have hF : ∀ i j, (rationalHeight (F i j) : ℝ) ≤ Q A U := by
    intro i j
    exact (matrix_height_mul hA (by simpa using hc hCK hd) F₀ Y
      (fun i j => (hF₀ i j).trans (hq hEK)) (fun i j => (hY i j).trans (hq hCK)) i j).trans
        (hq (le_max_left _ _))
  have eF (x : data.P.Algebra) : realMap F (data.BX.basis.equivFun x) = π (π₂ x) := by
    rw [realMap_mul, eY]
    exact eF₀ _
  obtain ⟨hW, ⟨lift, hLift, eLift⟩, hnear⟩ := hZ A n data.e l m hA
    (hc (hCK.trans hKU) data.dim_pair) (hc (hEK.trans hKU) hC.2.1)
    (hc (hGK.trans hKU) hm) T F (fun i j => (hT i j).trans (hq (hGK.trans hKU))) hF
  let W := (LinearMap.ker (realMap T)).map (realMap F)
  have hWmap : W = (LinearMap.ker test).map (π.comp π₂.toLinearMap) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := data.BX.basis.equivFun.surjective x
      exact ⟨z, hx, (eF z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨data.BX.basis.equivFun z, hz, eF z⟩
  choose comm eComm hComm using fun (i j t : Fin d) => hB i j t
  let Cmat : Matrix (Fin d) (Fin d × Fin d) ℚ := fun t ij => comm ij.1 ij.2 t
  have hCmat (i j : Fin d) : realMap Cmat (Pi.single (i,j) 1) =
      B.basis.equivFun ⁅B.basis i, B.basis j⁆ := by
    rw [realMap_column]
    funext t
    exact eComm i j t
  have hbc : ∀ i j, (rationalHeight ((b * Cmat) i j) : ℝ) ≤ Q A ((U + 3) * 4) :=
    matrix_height_mul hA (by simpa using hc (hCK.trans hKU) hd) b Cmat
      (fun i j => (hV i (Sum.inr j)).trans (hq hRK))
      (fun i j => (hComm j.1 j.2 i).trans (hq (hCK.trans hKU)))
  have hBD : (U + 3) * 4 ≤ D := (by omega : (U + 3) * 4 ≤ ((U + 3) * 4 + 3) * 4).trans
    (le_max_right _ _)
  refine ⟨{
    J := J
    layer_eq := hJ
    derived_le := hderived
    j := j
    hj := hj
    tail_eq := ht
    firstLift := firstCoordinateLift B
    lift_split := ?_
    lift_right := firstCoordinateLift_right B hj
    m := m
    l := l
    c := c
    horizontal_height := ⟨hc (hEK.trans hKD) hC.1, hc (hEK.trans hKD) hC.2.1,
      fun i j => by
        obtain ⟨q, he, hb⟩ := hC.2.2 i j
        exact ⟨q, he, hb.trans (hq (hEK.trans hKD))⟩⟩
    dim_first := hc hCD ((Nat.cast_le.mpr hj).trans hd)
    dim_rows := hc (hGK.trans hKD) hm
    firstMatrix := K₂
    first_height := fun i j => (hK₂ i j).trans
      (hq ((le_max_right R _).trans ((le_max_right _ _).trans hUD)))
    first_eq := fun x => by
      change realMap K₂ (π x) = firstCoordinates B hj x
      rw [← eF₀, eK₂, eK₁]
    T := T
    aMatrix := a
    bMatrix := b
    T_height := fun i j => (hT i j).trans (hq (hGK.trans hKD))
    a_height := fun i j => (ha i j).trans (hq (le_max_right _ _))
    b_height := fun i j => (hV i (Sum.inr j)).trans (hq (hRK.trans hUD))
    b_kills := hbkill
    row_split := hsplit'
    bracket_height := ?_
    H' := H
    representative := h₀
    subset := hsub
    representative_mem := hmem
    dense := (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (hq (hGK.trans hKD))).trans hdense
    residual := fun h hh β hβ => enlargeApproximation hA (hGK.trans hKD) (hsmall h hh β hβ)
    kills_shorter := hbrackets
    W₀ := W
    W₀_controlled := controlled_mono hA hZD hW
    W₀_eq := hWmap
    liftMatrix := lift
    lift_height := fun i j => (hLift i j).trans (hq hZD)
    lift_mem := fun w hw => (eLift w hw).1
    lift_proj := ?_
    coefficient_near := ?_
    lift_exact := ?_
    off_bracket := ?_ }⟩
  · intro x
    change x - firstCoordinateLift B (firstCoordinates B hj x) ∈ (J : Set N.Algebra)
    rw [hJ, firstCoordinates_kernel B hj ht, map_sub, firstCoordinateLift_right B hj, sub_self]
  · intro i j₁ j₂
    rw [firstCoordinateLift_basis B hj, firstCoordinateLift_basis B hj]
    let idx := (Fin.castLE hj j₁, Fin.castLE hj j₂)
    refine ⟨(b * Cmat) i idx, ?_, (hbc i idx).trans (hq hBD)⟩
    have he := congrFun (realMap_mul b Cmat (Pi.single idx 1)) i
    rw [realMap_column, hCmat] at he
    exact he
  · intro w hw
    have he := (eLift w hw).2
    rw [← data.BX.basis.equivFun.apply_symm_apply (realMap lift w), eF] at he
    exact he
  · intro β hβ
    obtain ⟨w, hw, hnear'⟩ := hnear _ (data.BX.basis.equivFun ((data.g h₀).coefficient β))
      (enlargeApproximation hA (hGK.trans hKU) (hsmall h₀ hmem β hβ))
    rw [eF, hcoeff₂] at hnear'
    exact ⟨w, hw, enlargeApproximation hA hZD hnear'⟩
  · intro x hx
    obtain ⟨z, hz, hpz⟩ := hWmap ▸ hx
    change test z = 0 at hz
    change π (π₂ z) = π x at hpz
    let w := x - π₂ z
    have hw : horizontalProjection N w = 0 := by
      apply c.injective
      change π (x - π₂ z) = c 0
      rw [map_sub, hpz, sub_self, map_zero]
    let z' := z + data.l.symm (diag w)
    have hval : data.l z' = data.l z + diag w := by simp [z']
    have hy : (data.l z').val.2 = x := by
      rw [hval]
      change π₂ z + (x - π₂ z) = x
      abel
    refine ⟨z', ?_, hy, ?_⟩
    · change test z' = 0
      rw [map_add, hz, hdiag w hw, add_zero]
    · rw [← hy]
      exact (hS _).mp (data.l z').property
  · intro x y hb
    have hxJ : ⁅x, y⁆ ∈ J := hderived (mem_derived_bracket x y)
    let z : data.S := ⟨(⁅x,y⁆, 0), (hS _).mpr (by simpa using hxJ)⟩
    refine ⟨data.l.symm z, ?_, congrArg Subtype.val (data.l.apply_symm_apply z)⟩
    have he := hsplit' (data.l.symm z)
    rw [LieEquiv.apply_symm_apply] at he
    change test (data.l.symm z) = realMap a (π 0) + realMap b (B.basis.equivFun (⁅x,y⁆ - 0)) at he
    change test (data.l.symm z) = 0
    rw [sub_zero, hb, map_zero, map_zero, add_zero] at he
    exact he

end
end LocalUniformity.InvMinimalPairCoordinates
