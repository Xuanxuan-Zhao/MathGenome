import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteiner
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_05
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open MeasureTheory
open scoped Pointwise
universe u v
namespace A056.Geometry
namespace GSteiner
abbrev intrinsicVolume {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (K : ConvexBody V) : ℝ :=
  A056.Geometry.intrinsicVolume j K

abbrev intrinsicVolumeSet {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : ℕ) (S : Set V) : ℝ :=
  A056.Geometry.intrinsicVolumeSet j S

end GSteiner
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n j : ℕ}

theorem intrinsicVolumeSet_empty (j : ℕ) : intrinsicVolumeSet j (∅ : Set V) = 0 := by
  unfold intrinsicVolumeSet
  split
  · rename_i h
    obtain ⟨K, hk⟩ := h
    exact (K.nonempty.ne_empty hk).elim
  · rfl

theorem intrinsicVolumeSet_coe (j : ℕ) (K : ConvexBody V) :
    intrinsicVolumeSet j (K : Set V) = intrinsicVolume j K := by
  have h : ∃ L : ConvexBody V, (L : Set V) = K := ⟨K,rfl⟩
  unfold intrinsicVolumeSet
  rw [dite_eq_left h, SetLike.coe_injective h.choose_spec]

theorem kappaReal_pos (d : ℕ) : 0 < (κ d).toReal := by
  rw [κ_eq_ω]
  exact ENNReal.toReal_pos (ω_pos d).ne' (ω_lt_top d).ne

theorem intrinsicVolume_coeff (hn : Module.finrank ℝ V = n) {j : ℕ} (_hj : j ≤ n) (K : ConvexBody V) :
    (κ (n-j)).toReal * intrinsicVolume j K =
    (n.choose j : ℝ) * mixedVolume (fun i : Fin n => if i.val < j then K else unitBody V) := by
  subst n
  exact mul_div_cancel₀ _ (kappaReal_pos _).ne'

theorem intrinsicVolume_zero (K : ConvexBody V) : intrinsicVolume 0 K = 1 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have h : volume.real (unitBody V : Set V) = (κ (Module.finrank ℝ V)).toReal := by
    have he := mixedVolume_rigidMotion rfl e 0
      (fun _ => unitBody V) (fun _ => unitBody (E (Module.finrank ℝ V))) (by
        intro i
        simp only [add_zero]
        change Metric.closedBall 0 1 = e '' Metric.closedBall 0 1
        rw [e.image_closedBall, map_zero])
    rw [mixedVolume_diagonal rfl, mixedVolume_diagonal finrank_euclideanSpace_fin] at he
    exact he.symm
  simp only [intrinsicVolume, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.not_lt_zero,
    ↓reduceIte, Nat.sub_zero, mixedVolume_diagonal rfl, h, div_self (kappaReal_pos _).ne']

theorem intrinsicVolume_top (hn : Module.finrank ℝ V = n) (K : ConvexBody V) :
    intrinsicVolume n K = volume.real (K : Set V) := by
  subst n
  simp [intrinsicVolume, κ_zero, mixedVolume_diagonal rfl]

theorem continuous_intrinsicVolume (hn : Module.finrank ℝ V = n) {j : ℕ} (_hj : j ≤ n) :
    Continuous (intrinsicVolume j : ConvexBody V → ℝ) := by
  subst n
  unfold intrinsicVolume
  refine (continuous_const.mul ((continuous_mixedVolume (V := V) rfl).comp
    (continuous_pi fun i => ?_))).div_const _
  by_cases hi : i.val < j
  · simp only [ite_eq_left hi]; exact continuous_id
  · simp only [ite_eq_right hi]; exact continuous_const

theorem intrinsicVolume_nonneg (_hn : Module.finrank ℝ V = n) {j : ℕ} (_hj : j ≤ n)
    (K : ConvexBody V) : 0 ≤ intrinsicVolume j K :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mixedVolume_nonneg rfl _)) (kappaReal_pos _).le

theorem intrinsicVolume_mono (_hn : Module.finrank ℝ V = n) {j : ℕ} (_hj : j ≤ n)
    (K L : ConvexBody V) (h : K ≤ L) : intrinsicVolume j K ≤ intrinsicVolume j L := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mixedVolume_mono rfl _ _ ?_)
    (Nat.cast_nonneg _)) (kappaReal_pos _).le
  intro i
  by_cases hi : i.val < j <;> simp [hi,h]

open private transport from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedCoefficients
theorem intrinsicVolume_rigidMotion (hn : Module.finrank ℝ V = n) {j : ℕ} (_hj : j ≤ n)
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (e : V ≃ₗᵢ[ℝ] W) (b : W) (K : ConvexBody V) (L : ConvexBody W)
    (h : (L : Set W) = (fun x => e x + b) '' (K : Set V)) :
    intrinsicVolume j L = intrinsicVolume j K := by
  apply mul_left_cancel₀ (kappaReal_pos (n-j)).ne'
  rw [intrinsicVolume_coeff (e.toLinearEquiv.finrank_eq.symm.trans hn) _hj,
    intrinsicVolume_coeff hn _hj]
  congr 1
  refine transport hn e _ _ (fun i => if i.val < j then b else 0) ?_
  intro i
  by_cases hi : i.val < j
  · simpa only [ite_eq_left hi] using h
  · simp only [ite_eq_right hi, add_zero]
    change Metric.closedBall 0 1 = e '' Metric.closedBall 0 1
    rw [e.image_closedBall, map_zero]

private lemma firstCard (hj : j ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < j)).card = j := by
  let e : Fin j ↪ Fin n := Fin.castLEEmb hj
  have h : Finset.univ.filter (fun i : Fin n => i.val < j) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · exact fun hi => ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨k,rfl⟩
      exact k.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma scaleSlots (hn : Module.finrank ℝ V = n) (X : Fin n → ConvexBody V)
    (c : ℝ) (hc : 0 ≤ c) (s : Finset (Fin n)) :
    mixedVolume (fun i => if i ∈ s then c • X i else X i) = c^s.card * mixedVolume X := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Y := fun k => if k ∈ s then c • X k else X k
    have h : (fun k => if k ∈ insert i s then c • X k else X k) =
        Function.update Y i (c • Y i) := by
      funext k
      by_cases hk : k = i <;> simp [Y,hk,hi]
    rw [h, mixedVolume_smul hn Y i c hc, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact congrArg (c * ·) ih

theorem intrinsicVolume_smul (hn : Module.finrank ℝ V = n) {j : ℕ} (hj : j ≤ n)
    (K : ConvexBody V) (c : ℝ) (hc : 0 ≤ c) :
    intrinsicVolume j (c • K) = c^j * intrinsicVolume j K := by
  subst n
  have h := scaleSlots rfl (fun i : Fin (Module.finrank ℝ V) =>
    if i.val < j then K else unitBody V) c hc (Finset.univ.filter (fun i => i.val < j))
  rw [firstCard hj] at h
  unfold intrinsicVolume
  simp only
  rw [← mul_div_assoc, mul_left_comm (c ^ j), ← h]
  congr 3
  funext i
  by_cases hi : i.val < j <;> simp [hi]

private lemma mixedSubset (hn : Module.finrank ℝ V = n) (K : ConvexBody V) (s : Finset (Fin n)) :
    mixedVolume (fun i => if i ∈ s then K else unitBody V) =
    mixedVolume (fun i : Fin n => if i.val < s.card then K else unitBody V) := by
  have hs : s.card ≤ n := by simpa using s.card_le_univ
  let e : {i : Fin n // i ∈ s} ≃ {i : Fin n // i.val < s.card} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, firstCard hs]
      simp)
  rw [← mixedVolume_symmetric hn (fun i : Fin n => if i.val < s.card then K else unitBody V)
    e.extendSubtype]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp only [Function.comp_apply, ite_eq_left hi, ite_eq_left (e.extendSubtype_mem i hi)]
  · simp only [Function.comp_apply, ite_eq_right hi, ite_eq_right (e.extendSubtype_not_mem i hi)]

theorem intrinsicVolume_steiner (hn : Module.finrank ℝ V = n) (K : ConvexBody V) (r : ℝ) (hr : 0 ≤ r) :
    volume.real ((K + r • unitBody V : ConvexBody V) : Set V) =
      ∑ j ∈ Finset.range (n+1), (κ (n-j)).toReal * intrinsicVolume j K * r^(n-j) := by
  let X : Fin 2 → ConvexBody V := ![K,unitBody V]
  let t : Fin 2 → ℝ := ![1,r]
  have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> simp [t, hr]
  have h := mixedVolume_expansion hn X t ht
  rw [Fin.sum_univ_two, show t 0 = 1 from rfl, one_smul] at h
  rw [show K + r • unitBody V = X 0 + t 1 • X 1 from rfl, h]
  let F (k : ℕ) := r^(n-k) *
    mixedVolume (fun i : Fin n => if i.val < k then K else unitBody V)
  trans ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, F s.card
  · symm
    let g (s : Finset (Fin n)) (i : Fin n) : Fin 2 := if i ∈ s then 0 else 1
    refine Finset.sum_bij (fun s _ => g s) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      ext i
      have hi := congrFun hab i
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all only [g, ite_eq_left, ite_eq_right,
        zero_ne_one, one_ne_zero, not_false_eq_true, iff_self]
    · intro f _
      refine ⟨Finset.univ.filter (fun i => f i = 0), Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩
      funext i
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
    · intro s _
      have hx : X ∘ g s = (fun i => if i ∈ s then K else unitBody V) := by
        funext i
        by_cases hi : i ∈ s <;> simp [g,hi,X]
      have hp : (∏ i, t (g s i)) = r^(n-s.card) := by
        have ht' (i) : t (g s i) = if i ∈ s then 1 else r := by
          by_cases hi : i ∈ s <;> simp [g,t,hi]
        simp_rw [ht']
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
          show Finset.univ.filter (fun i => i ∉ s) = sᶜ by ext; simp,
          Finset.card_compl, Fintype.card_fin]
      rw [hp,hx,mixedSubset hn]
  · rw [Finset.sum_powerset_apply_card F, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intrinsicVolume_coeff hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), nsmul_eq_mul]
    unfold F
    ring

open Polynomial in
theorem steiner_unique (hn : Module.finrank ℝ V = n) (K : ConvexBody V) (a : ℕ → ℝ)
    (ha : ∀ r : ℝ, 0 ≤ r → volume.real ((K + r • unitBody V : ConvexBody V) : Set V) =
      ∑ j ∈ Finset.range (n+1), (κ (n-j)).toReal * a j * r^(n-j)) :
    ∀ j ≤ n, a j = intrinsicVolume j K := by
  let P (b : ℕ → ℝ) : ℝ[X] := ∑ i ∈ Finset.range (n+1),
    monomial (n-i) ((κ (n-i)).toReal * b i)
  have he : P a = P (fun i => intrinsicVolume i K) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0 : ℝ)).mono
    intro r hr
    simp only [Set.mem_ofPred_eq, P, eval_finsetSum, eval_monomial]
    exact (ha r hr).symm.trans (intrinsicVolume_steiner hn K r hr)
  intro j hj
  have hc (b : ℕ → ℝ) : (P b).coeff (n-j) = (κ (n-j)).toReal * b j := by
    unfold P
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi hij
      have := Finset.mem_range.mp hi
      simp [coeff_monomial, show n-i ≠ n-j by omega]
  apply mul_left_cancel₀ (kappaReal_pos (n-j)).ne'
  rw [← hc a, he, hc]

end A056.Geometry
