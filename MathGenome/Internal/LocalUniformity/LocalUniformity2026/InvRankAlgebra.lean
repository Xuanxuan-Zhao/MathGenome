import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators

set_option maxHeartbeats 600000

namespace LocalUniformity.InvRankAlgebra

noncomputable section

universe u v

open InvRankDataSpec.Filtration InvRankAlgebraSpec
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)

variable {G : NilpotentLieGroup.{u,v}} {t : ℕ} {F : FilteredLieGroup G t}

theorem layer : layerStatement.{u,v} := by
  intro G t F i
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration G t F
  change (Submodule.span ℝ (F.lieLayer i) : Set G.Algebra) = F.lieLayer i
  rw [← (hL i).1]
  exact congrArg (fun S : Submodule ℝ G.Algebra => (S : Set G.Algebra))
    (Submodule.span_eq (L.layer i).toSubmodule)

private theorem layer_antitone (F : FilteredLieGroup G t) :
    Antitone (lieLayerSpace F) := by
  intro i j hij x hx
  rw [← SetLike.mem_coe, layer G t F j] at hx
  rw [← SetLike.mem_coe, layer G t F i]
  exact F.decreasing hij hx

private theorem layer_one (F : FilteredLieGroup G t) : lieLayerSpace F 1 = ⊤ := by
  apply le_antisymm le_top
  intro x _
  rw [← SetLike.mem_coe, layer G t F 1]
  change G.exp x ∈ F.layer 1
  rw [F.layer_one]
  trivial

private theorem layer_bracket {i j : ℕ} {x y : G.Algebra}
    (hx : x ∈ lieLayerSpace F i) (hy : y ∈ lieLayerSpace F j) :
    ⁅x, y⁆ ∈ lieLayerSpace F (i + j) := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration G t F
  rw [← SetLike.mem_coe, layer G t F i, ← (hL i).1] at hx
  rw [← SetLike.mem_coe, layer G t F j, ← (hL j).1] at hy
  rw [← SetLike.mem_coe, layer G t F (i + j), ← (hL (i + j)).1]
  exact L.bracket_mem i j hx hy

private theorem layer_trivial (F : FilteredLieGroup G t) {i : ℕ} (hi : t < i) :
    lieLayerSpace F i = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [← SetLike.mem_coe, layer G t F i] at hx
  change G.exp x ∈ F.layer i at hx
  rw [F.trivial i hi, Subgroup.mem_bot] at hx
  have he : G.exp 0 = 1 := (ExpDerivative.exponential G).1.1
  rw [Submodule.mem_bot]
  exact (Bch.diffeomorphism G).1.injective (hx.trans he.symm)

private abbrev leftBracket (G : NilpotentLieGroup) (l : ℕ) (x : Fin l → G.Algebra) :
    G.Algebra :=
  (InvPolySpec.leftNestedBracket G l x : G.Algebra)

@[simp] private theorem left_one (x : Fin 1 → G.Algebra) : leftBracket G 1 x = x 0 := rfl

private theorem left_succ {n : ℕ} (h : 0 < n) (x : Fin (n + 1) → G.Algebra) :
    leftBracket G (n + 1) x =
      ⁅leftBracket G n (fun i => x i.castSucc), x (Fin.last n)⁆ := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem left_layer (F : FilteredLieGroup G t) :
    ∀ (n : ℕ) (w : Fin n → ℕ) (x : Fin n → G.Algebra),
      (∀ j, x j ∈ lieLayerSpace F (w j)) →
      leftBracket G n x ∈ lieLayerSpace F (∑ j, w j) := by
  intro n
  induction n with
  | zero => intro w x _; exact Submodule.zero_mem _
  | succ n ih =>
    intro w x hx
    cases n with
    | zero => simpa [InvPolySpec.leftNestedBracket] using hx 0
    | succ n =>
      rw [left_succ (by omega), Fin.sum_univ_castSucc]
      exact layer_bracket (ih (fun j => w j.castSucc) (fun j => x j.castSucc)
        (fun j => hx j.castSucc)) (hx (Fin.last (n + 1)))

/-- Left-nested spans with both the arity and total filtration weight specified. -/
private def bracketSpace (F : FilteredLieGroup G t) (n k : ℕ) :
    Submodule ℝ G.Algebra :=
  Submodule.span ℝ {Z | 0 < n ∧
    ∃ (w : Fin n → ℕ) (x : Fin n → G.Algebra),
      (∀ j, 0 < w j ∧ x j ∈ lieLayerSpace F (w j)) ∧
      (∑ j, w j) = k ∧ Z = leftBracket G n x}

private theorem bracketSpace_mem {n k : ℕ} {w : Fin n → ℕ} {x : Fin n → G.Algebra}
    (hn : 0 < n) (hx : ∀ j, 0 < w j ∧ x j ∈ lieLayerSpace F (w j))
    (hw : (∑ j, w j) = k) : leftBracket G n x ∈ bracketSpace F n k :=
  Submodule.subset_span ⟨hn, w, x, hx, hw, rfl⟩

private theorem append_letter {n i j : ℕ} {x y : G.Algebra}
    (hx : x ∈ bracketSpace F n i) (hj : 0 < j) (hy : y ∈ lieLayerSpace F j) :
    ⁅x, y⁆ ∈ bracketSpace F (n + 1) (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hn, w, z, hz, rfl, rfl⟩ := hx
    have h := bracketSpace_mem (F := F) (Nat.zero_lt_succ n)
      (w := Fin.snoc w j) (x := Fin.snoc z y) (k := (∑ a, w a) + j)
      (Fin.lastCases (by simpa using And.intro hj hy) (fun a => by simpa using hz a))
      (by rw [Fin.sum_univ_castSucc]; simp)
    have hz' : (fun a : Fin n => (@Fin.snoc n (fun _ => G.Algebra) z y) a.castSucc) = z := by funext a; simp
    rwa [left_succ hn, Fin.snoc_last, hz'] at h
  | zero => simpa only [zero_lie] using (bracketSpace F (n + 1) (i + j)).zero_mem
  | add x z _ _ hx hz => rw [add_lie]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ _ hx

private theorem bracket_bracketSpace (F : FilteredLieGroup G t) (b : ℕ) :
    ∀ {a i j : ℕ} {x y : G.Algebra}, x ∈ bracketSpace F a i → y ∈ bracketSpace F b j →
      ⁅x, y⁆ ∈ bracketSpace F (a + b) (i + j) := by
  induction b with
  | zero =>
    intro a i j x y hx hy
    have hb : bracketSpace F 0 j = ⊥ := by simp [bracketSpace]
    rw [hb, Submodule.mem_bot] at hy
    rw [hy, lie_zero]
    exact Submodule.zero_mem _
  | succ b ih =>
    intro a i j x y hx hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, w, z, hz, rfl, rfl⟩ := hy
      cases b with
      | zero =>
        simpa [InvPolySpec.leftNestedBracket] using append_letter hx (hz 0).1 (hz 0).2
      | succ b =>
        let w' := fun i : Fin (b + 1) => w i.castSucc
        let z' := fun i : Fin (b + 1) => z i.castSucc
        let v := z (Fin.last (b + 1))
        let j' := w (Fin.last (b + 1))
        have hsum : (∑ i, w i) = (∑ i, w' i) + j' := Fin.sum_univ_castSucc w
        rw [left_succ (by omega), hsum]
        change ⁅x, ⁅leftBracket G (b + 1) z', v⁆⁆ ∈ _
        have hy' := bracketSpace_mem (F := F) (Nat.zero_lt_succ b)
          (w := w') (x := z') (fun j => hz j.castSucc) rfl
        have hv := hz (Fin.last (b + 1))
        have h₁ := append_letter (ih hx hy') hv.1 hv.2
        have h₂ := ih (append_letter hx hv.1 hv.2) hy'
        rw [leibniz_lie, ← lie_skew (leftBracket G (b + 1) z') ⁅x, v⁆]
        exact Submodule.add_mem _ (by
          simpa only [Nat.add_assoc] using h₁) (Submodule.neg_mem _ (by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h₂))
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ _ hy

private theorem word_mem (F : FilteredLieGroup G t) (w : WeightedWord G)
    (hw : w.Admissible F) :
    w.eval (k := ℝ) Prod.snd ∈ bracketSpace F w.length w.weight := by
  induction w with
  | letter z =>
    exact bracketSpace_mem (n := 1) (w := fun _ => z.1) (x := fun _ => z.2)
      Nat.one_pos (fun _ => hw) (by simp [WeightedWord.weight])
  | bracket p q hp hq =>
    exact bracket_bracketSpace F q.length (hp hw.1) (hq hw.2)

private theorem left_word (F : FilteredLieGroup G t) :
    ∀ (n : ℕ), 0 < n → ∀ (w : Fin n → ℕ) (x : Fin n → G.Algebra),
      (∀ j, 0 < w j ∧ x j ∈ lieLayerSpace F (w j)) →
      ∃ W : WeightedWord G, W.Admissible F ∧ W.length = n ∧ W.weight = ∑ j, w j
        ∧ W.eval (k := ℝ) Prod.snd = leftBracket G n x := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn w x hx
    cases n with
    | zero =>
      exact ⟨.letter (w 0, x 0), hx 0, rfl, by simp [WeightedWord.weight], rfl⟩
    | succ n =>
      obtain ⟨W, hW, hl, hw, he⟩ :=
        ih (Nat.zero_lt_succ n) (fun j => w j.castSucc) (fun j => x j.castSucc)
          (fun j => hx j.castSucc)
      refine ⟨.bracket W (.letter (w (Fin.last _), x (Fin.last _))),
        ⟨hW, hx (Fin.last _)⟩, ?_, ?_, ?_⟩
      · simp [Word.length, hl]
      · simp [WeightedWord.weight, hw, Fin.sum_univ_castSucc]
      · rw [left_succ (by omega)]
        simp [Word.eval, he]

theorem allBracketings : allBracketingsStatement.{u,v} := by
  intro G t F l
  change _ = bracketSpace F l t
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl, rfl, rfl⟩
    exact word_mem F w hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨hl, w, x, hx, rfl, rfl⟩
    obtain ⟨W, hW, hl', hw', he⟩ := left_word F l hl w x hx
    exact Submodule.subset_span ⟨W, hW, hl', hw', he.symm⟩

private theorem arity_le_weight (F : FilteredLieGroup G t) (w : WeightedWord G)
    (hw : w.Admissible F) : w.length ≤ w.weight := by
  induction w with
  | letter z => exact hw.1
  | bracket p q hp hq => exact Nat.add_le_add (hp hw.1) (hq hw.2)

private theorem eval_in_layer (F : FilteredLieGroup G t) (w : WeightedWord G)
    (hw : w.Admissible F) :
    w.eval (k := ℝ) Prod.snd ∈ lieLayerSpace F w.weight := by
  induction w with
  | letter z => exact hw.2
  | bracket p q hp hq => exact layer_bracket (hp hw.1) (hq hw.2)

private theorem word_length_pos (w : WeightedWord G) : 0 < w.length := by
  induction w with
  | letter => exact Nat.one_pos
  | bracket p q hp hq => exact Nat.add_pos_left hp _

/-- Merge a pair of sibling leaves without changing the evaluated bracket or its weight. -/
private theorem compress_word (F : FilteredLieGroup G t) (w : WeightedWord G)
    (hw : w.Admissible F) (hn : 1 < w.length) :
    ∃ w' : WeightedWord G, w'.Admissible F ∧ w'.length + 1 = w.length ∧
      w'.weight = w.weight ∧ w'.eval (k := ℝ) Prod.snd = w.eval (k := ℝ) Prod.snd := by
  induction w with
  | letter => simp [Word.length] at hn
  | bracket p q hp hq =>
    by_cases hp' : 1 < p.length
    · obtain ⟨p', ha, hlen, hweight, he⟩ := hp hw.1 hp'
      exact ⟨.bracket p' q, ⟨ha, hw.2⟩, by simp only [Word.length]; omega,
        by simp [WeightedWord.weight, hweight], by simp [Word.eval, he]⟩
    by_cases hq' : 1 < q.length
    · obtain ⟨q', ha, hlen, hweight, he⟩ := hq hw.2 hq'
      exact ⟨.bracket p q', ⟨hw.1, ha⟩, by simp only [Word.length]; omega,
        by simp [WeightedWord.weight, hweight], by simp [Word.eval, he]⟩
    have hp₁ : p.length = 1 := by have := word_length_pos p; omega
    have hq₁ : q.length = 1 := by have := word_length_pos q; omega
    let v : WeightedWord G := .bracket p q
    exact ⟨.letter (v.weight, v.eval (k := ℝ) Prod.snd),
      ⟨lt_of_lt_of_le (word_length_pos v) (arity_le_weight F v hw), eval_in_layer F v hw⟩,
      by simp [Word.length, hp₁, hq₁], rfl, rfl⟩

private theorem bracketSpace_le_layer (F : FilteredLieGroup G t) (l i : ℕ) :
    bracketSpace F l i ≤ lieLayerSpace F i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨hl, w, x, hx, rfl, rfl⟩
  exact left_layer F l w x (fun j => (hx j).2)

theorem lastSpaces : lastSpacesStatement.{u,v} := by
  intro G t F
  refine ⟨le_antisymm (bracketSpace_le_layer F 1 t) ?_, ?_, ?_⟩
  · intro Z hZ
    by_cases ht : 0 < t
    · exact bracketSpace_mem (F := F) (w := fun _ : Fin 1 => t) (x := fun _ => Z)
        Nat.one_pos (fun _ => ⟨ht, hZ⟩) (by simp)
    · have ht' : t = 0 := by omega
      subst t
      have htop := layer_one F
      rw [layer_trivial F (by decide : 0 < 1)] at htop
      have hZ' : Z = 0 := by
        have h : Z ∈ (⊤ : Submodule ℝ G.Algebra) := trivial
        rwa [← htop, Submodule.mem_bot] at h
      rw [hZ']
      exact Submodule.zero_mem _
  · rw [← allBracketings G t F (t + 1)]
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨w, hw, hl, ht, rfl⟩
    have := arity_le_weight F w hw
    omega
  · intro l hl
    refine ⟨?_, bracketSpace_le_layer F l t, ?_⟩
    · rw [← allBracketings G t F (l + 1)]
      apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, hlen, hweight, rfl⟩
      obtain ⟨w', ha, hn, hk, he⟩ := compress_word F w hw (by omega)
      rw [← he]
      have h := word_mem F w' ha
      rw [show w'.length = l by omega, hk, hweight] at h
      exact h
    · intro Z hZ X
      have hb := layer_bracket ((bracketSpace_le_layer F l t) hZ)
        (show X ∈ lieLayerSpace F 1 by rw [layer_one]; trivial)
      rwa [layer_trivial F (by omega : t < t + 1), Submodule.mem_bot] at hb

private theorem lcs_le_layer (F : FilteredLieGroup G t) (n : ℕ) :
    (LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra n).toSubmodule ≤
      lieLayerSpace F (n + 1) := by
  induction n with
  | zero => rw [layer_one]; exact le_top
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, z, _, hz, rfl⟩
    have hx : x ∈ lieLayerSpace F 1 := by rw [layer_one]; trivial
    change _ ∈ lieLayerSpace F (n + 1 + 1)
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact layer_bracket hx (ih hz)

private theorem filtration_nilpotent (F : FilteredLieGroup G t) :
    G.lowerCentral (t + 1) = ⊥ := by
  apply (LieSubmodule.toSubmodule_inj _ _).mp
  change (LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra t).toSubmodule = ⊥
  exact le_antisymm ((lcs_le_layer F t).trans (layer_trivial F (by omega)).le) bot_le

/-- The ordinary logarithmic coefficients are intrinsic to the adapted map. -/
theorem adaptedPolynomial_eval_injective (F : FilteredLieGroup G t) :
    Function.Injective (fun p : F.AdaptedPolynomial => p.eval) := by
  intro p q h
  let b := Module.Basis.ofVectorSpace ℝ G.Algebra
  have hlog (x : ℝ) : (∑ i : Fin (t + 1), x ^ (i : ℕ) • p.coefficient i) =
      (∑ i : Fin (t + 1), x ^ (i : ℕ) • q.coefficient i) :=
    (Bch.diffeomorphism G).1.injective (congrFun h x)
  let P (p : F.AdaptedPolynomial) (j : Module.Basis.ofVectorSpaceIndex ℝ G.Algebra) :=
    ∑ i : Fin (t + 1), Polynomial.monomial (i : ℕ) (b.coord j (p.coefficient i))
  have eqPoly (j : Module.Basis.ofVectorSpaceIndex ℝ G.Algebra) : P p j = P q j := by
    apply Polynomial.funext
    intro x
    have hh := congrArg (b.coord j) (hlog x)
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    simpa only [mul_comm] using hh
  have coeff (p : F.AdaptedPolynomial) (j : Module.Basis.ofVectorSpaceIndex ℝ G.Algebra)
      (i : Fin (t + 1)) : (P p j).coeff i = b.coord j (p.coefficient i) := by
    classical
    change (∑ k : Fin (t + 1), Polynomial.monomial (k : ℕ)
      (b.coord j (p.coefficient k))).coeff i = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same ..
    · intro k _ hk
      exact Polynomial.coeff_monomial_of_ne _ (fun he => hk (Fin.ext he.symm))
    · simp
  have hcoeff : p.coefficient = q.coefficient := by
    funext i
    apply b.repr.injective
    ext j
    exact (coeff p j i).symm.trans ((congrArg (fun a : Polynomial ℝ => a.coeff i)
      (eqPoly j)).trans (coeff q j i))
  cases p
  cases q
  cases hcoeff
  rfl

private def shiftFactor (x : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then (j.choose i : ℝ) * x ^ (j - i) else 0

private theorem sum_shiftFactor (x n : ℝ) (j : Fin (t + 1)) :
    (∑ i : Fin (t + 1), n ^ (i : ℕ) * shiftFactor x i j) = (n + x) ^ (j : ℕ) := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => n ^ i * shiftFactor x i j.val)]
  rw [← Finset.sum_subset (Finset.range_mono (show (j : ℕ) + 1 ≤ t + 1 by omega))
    (fun i _ hi => by
      have h : ¬ i ≤ (j : ℕ) := by simp only [Finset.mem_range] at hi; omega
      simp [shiftFactor, h])]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ (j : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [shiftFactor, h, ↓reduceIte]
  ring

theorem coefficientShift : coefficientShiftStatement.{u,v} := by
  intro G t F p x
  let r : F.AdaptedPolynomial :=
    ⟨fun i => ∑ j : Fin (t + 1), shiftFactor x i j • p.coefficient j, by
      intro i
      rw [← layer G t F i]
      apply Submodule.sum_mem
      intro j _
      by_cases h : (i : ℕ) ≤ j
      · exact Submodule.smul_mem _ _ (layer_antitone F h
          (Submodule.subset_span (p.mem_layer j)))
      · simp [shiftFactor, h]⟩
  refine ⟨r, ?_, ?_⟩
  · intro n
    simp only [FilteredLieGroup.AdaptedPolynomial.eval, r]
    apply congrArg G.exp
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, sum_shiftFactor]
  · intro i
    let K := lieLayerSpace F ((i : ℕ) + 1) ⊔ weightBracketSpace F i
    have hdiff : r.coefficient i - p.coefficient i ∈ K := by
      change (∑ j : Fin (t + 1), shiftFactor x i j • p.coefficient j) - p.coefficient i ∈ K
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [shiftFactor, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_one, one_smul, add_sub_cancel_right]
      apply Submodule.sum_mem
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases hij : (i : ℕ) ≤ j
      · have hlt : (i : ℕ) + 1 ≤ j :=
          Nat.succ_le_of_lt (lt_of_le_of_ne hij (fun h => hne (Fin.ext h.symm)))
        apply (le_sup_left : lieLayerSpace F ((i : ℕ) + 1) ≤ K)
        exact Submodule.smul_mem _ _ (layer_antitone F hlt
          (Submodule.subset_span (p.mem_layer j)))
      · simp [hij]
    unfold projectedCoefficient coefficientProjection
    apply (Submodule.Quotient.eq _).2
    exact hdiff

private def bracketLinear (G : NilpotentLieGroup) :
    G.Algebra →ₗ[ℝ] G.Algebra →ₗ[ℝ] G.Algebra where
  toFun x :=
    { toFun := fun y => ⁅x, y⁆
      map_add' := fun y z => lie_add x y z
      map_smul' := fun c y => lie_smul c x y }
  map_add' x y := by ext z; exact add_lie x y z
  map_smul' c x := by ext z; exact smul_lie c x z

private def leftMultilinear (G : NilpotentLieGroup) :
    (l : ℕ) → MultilinearMap ℝ (fun _ : Fin l => G.Algebra) G.Algebra
  | 0 => 0
  | 1 => MultilinearMap.ofSubsingleton ℝ G.Algebra G.Algebra (0 : Fin 1) LinearMap.id
  | l + 2 =>
    ((bracketLinear G).compMultilinearMap
      (leftMultilinear G (l + 1))).uncurryRight

private theorem leftMultilinear_apply (G : NilpotentLieGroup) (l : ℕ)
    (x : Fin l → G.Algebra) :
    leftMultilinear G l x = leftBracket G l x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    cases l with
    | zero => rfl
    | succ l =>
      rw [left_succ (by omega)]
      change ⁅leftMultilinear G (l + 1) (fun i => x i.castSucc), x (Fin.last (l + 1))⁆ = _
      rw [ih]

private theorem left_mem_bracketSpace (F : FilteredLieGroup G t) :
    ∀ (n : ℕ) (a w : Fin n → ℕ) (x : Fin n → G.Algebra),
    (∀ j, x j ∈ bracketSpace F (a j) (w j)) →
    leftBracket G n x ∈ bracketSpace F (∑ j, a j) (∑ j, w j) := by
  intro n
  induction n with
  | zero => intro a w x _; exact Submodule.zero_mem _
  | succ n ih =>
    intro a w x hx
    cases n with
    | zero => simpa [InvPolySpec.leftNestedBracket] using hx 0
    | succ n =>
      rw [left_succ (by omega), Fin.sum_univ_castSucc a, Fin.sum_univ_castSucc w]
      let j := Fin.last (n + 1)
      exact bracket_bracketSpace F (a j) (a := ∑ k : Fin (n + 1), a k.castSucc)
        (i := ∑ k : Fin (n + 1), w k.castSucc) (j := w j)
        (ih (fun k => a k.castSucc) (fun k => w k.castSucc) (fun k => x k.castSucc)
          (fun k => hx k.castSucc)) (hx j)

private theorem oneBracketSpace (F : FilteredLieGroup G t) {i : ℕ} (hi : 0 < i) :
    lieLayerSpace F i ≤ bracketSpace F 1 i := by
  intro z hz
  exact bracketSpace_mem (F := F) (n := 1) (w := fun _ => i) (x := fun _ => z)
    Nat.one_pos (fun _ => ⟨hi, hz⟩) (by simp)

private theorem twoBracketSpace (F : FilteredLieGroup G t) (i : ℕ) :
    weightBracketSpace F i ≤ bracketSpace F 2 i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, ha, hb, rfl, x, hx, y, hy, rfl⟩
  simpa using append_letter (oneBracketSpace F ha hx) hb hy

private theorem replace_kernel {l : ℕ} (hr : RankAtMost F l)
    (w : Fin l → ℕ) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = t)
    (x : ∀ j, lieLayerSpace F (w j)) (j : Fin l)
    (z : G.Algebra) (hz : z ∈ lieLayerSpace F (w j + 1) ⊔ weightBracketSpace F (w j)) :
    leftBracket G l (Function.update (fun j => (x j : G.Algebra)) j z) = 0 := by
  classical
  let m := (leftMultilinear G l).toLinearMap (fun j => (x j : G.Algebra)) j
  change leftBracket G l _ = 0
  rw [← leftMultilinear_apply]
  change m z = 0
  suffices h : lieLayerSpace F (w j + 1) ⊔ weightBracketSpace F (w j) ≤ m.ker from h hz
  apply sup_le
  · intro y hy
    have h := left_layer F l (Function.update w j (w j + 1))
      (Function.update (fun k => (x k : G.Algebra)) j y) (by
        intro k
        by_cases h : k = j
        · subst k; simpa using hy
        · simp [Function.update_of_ne h, (x k).property])
    have hsum : ∑ k, Function.update w j (w j + 1) k = t + 1 := by
      have hfun : Function.update w j (w j + 1) = w + (fun k => if k = j then 1 else 0) := by
        funext k
        by_cases h : k = j <;> simp [h]
      rw [hfun]
      simp [Finset.sum_add_distrib, hs]
    rw [hsum, layer_trivial F (by omega : t < t + 1), Submodule.mem_bot] at h
    exact (leftMultilinear_apply G l _).trans h
  · intro y hy
    have h := left_mem_bracketSpace F l (Function.update (fun _ => 1) j 2) w
      (Function.update (fun k => (x k : G.Algebra)) j y) (by
        intro k
        by_cases h : k = j
        · subst k; simpa using twoBracketSpace F (w j) hy
        · simpa [Function.update_of_ne h] using oneBracketSpace F (hw k) (x k).property)
    have hsum : ∑ k, Function.update (fun _ => 1) j 2 k = l + 1 := by
      have hfun : Function.update (fun _ => 1) j 2 =
          (fun _ => 1) + (fun k => if k = j then 1 else 0) := by
        funext k
        by_cases h : k = j <;> simp [h]
      rw [hfun]
      simp [Finset.sum_add_distrib]
    rw [hsum, hs] at h
    change bracketSpace F (l + 1) t = ⊥ at hr
    rw [hr, Submodule.mem_bot] at h
    exact (leftMultilinear_apply G l _).trans h

theorem bracketDescent : bracketDescentStatement.{u,v} := by
  classical
  intro G t F l hl hr w hw hs
  let proj := fun j => coefficientProjection F (w j)
  have hproj j : Function.Surjective (proj j) := Submodule.mkQ_surjective _
  let lift := fun j => Function.surjInv (hproj j)
  refine ⟨fun X => leftBracket G l (fun j => (lift j (X j) : G.Algebra)), ?_⟩
  have same (X Y : ∀ j, lieLayerSpace F (w j)) (h : ∀ j, proj j (X j) = proj j (Y j)) :
      leftBracket G l (fun j => (X j : G.Algebra)) =
        leftBracket G l (fun j => (Y j : G.Algebra)) := by
    let f := (leftMultilinear G l).compLinearMap (fun j => (lieLayerSpace F (w j)).subtype)
    have update_same (Z : ∀ j, lieLayerSpace F (w j)) (j : Fin l) :
        f (Function.update Z j (X j)) = f (Function.update Z j (Y j)) := by
      rw [← sub_eq_zero, ← f.map_update_sub]
      have he : (fun k => (Function.update Z j (X j - Y j) k : G.Algebra)) =
          Function.update (fun k => (Z k : G.Algebra)) j ((X j : G.Algebra) - Y j) := by
        funext k
        by_cases hkj : k = j
        · subst k; simp
        · simp [Function.update_of_ne hkj]
      change leftMultilinear G l (fun k => (Function.update Z j (X j - Y j) k : G.Algebra)) = _
      rw [leftMultilinear_apply, he]
      apply replace_kernel hr w hw hs Z j
      exact (Submodule.Quotient.eq (coefficientKernel F (w j))).mp (h j)
    have steps (s : Finset (Fin l)) : f (s.piecewise X Y) = f Y := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.piecewise_insert s X Y, update_same]
        have he : Function.update (s.piecewise X Y) i (Y i) = s.piecewise X Y :=
          Function.update_eq_self_iff.mpr (by simp [Finset.piecewise, hi])
        rw [he, ih]
    simpa [f, leftMultilinear_apply] using steps Finset.univ
  intro X
  exact same (fun j => lift j (proj j (X j))) X
    (fun j => Function.rightInverse_surjInv (hproj j) _)

open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH (coefficientPolynomial truncatedPolynomial inputMap product)
open scoped BchPolynomialSpec

private abbrev Monomial (G : NilpotentLieGroup) := ℕ × G.Algebra

private def evalTerms (n : ℝ) (p : List (Monomial G)) : G.Algebra :=
  (p.map fun z => n ^ z.1 • z.2).sum

private theorem evalTerms_append (n : ℝ) (p q : List (Monomial G)) :
    evalTerms n (p ++ q) = evalTerms n p + evalTerms n q := by
  simp [evalTerms, List.sum_append]

private theorem evalTerms_scale (r n : ℝ) (p : List (Monomial G)) :
    evalTerms n (p.map fun z => (z.1, r • z.2)) = r • evalTerms n p := by
  induction p with
  | nil => simp [evalTerms]
  | cons z p ih =>
    change n ^ z.1 • (r • z.2) + evalTerms n (p.map _) =
      r • (n ^ z.1 • z.2 + evalTerms n p)
    rw [ih, smul_add, smul_comm (n ^ z.1) r]

private def bracketTerms (p q : List (Monomial G)) : List (Monomial G) :=
  p.flatMap fun x => q.map fun y => (x.1 + y.1, ⁅x.2, y.2⁆)

private theorem evalTerms_bracket (n : ℝ) (p q : List (Monomial G)) :
    evalTerms n (bracketTerms p q) = ⁅evalTerms n p, evalTerms n q⁆ := by
  induction p with
  | nil => simp [bracketTerms, evalTerms]
  | cons x p ih =>
    rw [show bracketTerms (x :: p) q =
        (q.map fun y => (x.1 + y.1, ⁅x.2, y.2⁆)) ++ bracketTerms p q from rfl,
      evalTerms_append, ih]
    change evalTerms n (q.map fun y => (x.1 + y.1, ⁅x.2, y.2⁆)) + _ =
      ⁅n ^ x.1 • x.2 + evalTerms n p, evalTerms n q⁆
    rw [add_lie]
    congr 1
    clear ih p
    induction q with
    | nil => simp [evalTerms]
    | cons y q ih =>
      change n ^ (x.1 + y.1) • ⁅x.2, y.2⁆ + evalTerms n (q.map _) =
        ⁅n ^ x.1 • x.2, n ^ y.1 • y.2 + evalTerms n q⁆
      rw [ih, lie_add, smul_lie, lie_smul, pow_add, mul_smul, smul_lie, smul_comm (n ^ x.1) (n ^ y.1)]

private def polynomialTerms (p : F.AdaptedPolynomial) : List (Monomial G) :=
  List.ofFn fun j : Fin (t + 1) => (j, p.coefficient j)

private theorem evalTerms_polynomial (p : F.AdaptedPolynomial) (n : ℝ) :
    evalTerms n (polynomialTerms p) = ∑ i : Fin (t + 1), n ^ (i : ℕ) • p.coefficient i := by
  rw [evalTerms, polynomialTerms, List.map_ofFn, List.sum_ofFn]
  rfl

private def wordTerms (p q : F.AdaptedPolynomial) :
    Word (FormalBCH.Two ℚ) → List (Monomial G)
  | .letter a =>
    (polynomialTerms p).map (fun z => (z.1, (a 0 : ℝ) • z.2)) ++
      (polynomialTerms q).map (fun z => (z.1, (a 1 : ℝ) • z.2))
  | .bracket x y => bracketTerms (wordTerms p q x) (wordTerms p q y)

private theorem evalTerms_word (p q : F.AdaptedPolynomial) (n : ℝ)
    (w : Word (FormalBCH.Two ℚ)) :
    evalTerms n (wordTerms p q w) =
      w.eval (k := ℚ) (inputMap (evalTerms n (polynomialTerms p)) (evalTerms n (polynomialTerms q))) := by
  induction w with
  | letter a =>
    rw [wordTerms, evalTerms_append, evalTerms_scale, evalTerms_scale]
    rfl
  | bracket x y hx hy => rw [wordTerms, evalTerms_bracket, hx, hy, Word.eval]

private theorem mem_wordTerms (p q : F.AdaptedPolynomial) (w : Word (FormalBCH.Two ℚ)) :
    ∀ z ∈ wordTerms p q w, z.2 ∈ lieLayerSpace F z.1 := by
  induction w with
  | letter a =>
    intro z hz
    rw [wordTerms, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨_, hz', rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz'
      exact Submodule.smul_mem _ _ (Submodule.subset_span (p.mem_layer i))
    · obtain ⟨_, hz', rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz'
      exact Submodule.smul_mem _ _ (Submodule.subset_span (q.mem_layer i))
  | bracket x y hx hy =>
    intro z hz
    obtain ⟨a, ha, hz'⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
    exact layer_bracket (hx a ha) (hy b hb)

private def projectedKernel (F : FilteredLieGroup G t) (i : ℕ) :
    Submodule ℝ G.Algebra :=
  lieLayerSpace F (i + 1) ⊔ weightBracketSpace F i

private theorem bracket_in_kernel {i j : ℕ} {x y : G.Algebra}
    (hx : x ∈ lieLayerSpace F i) (hy : y ∈ lieLayerSpace F j) :
    ⁅x, y⁆ ∈ projectedKernel F (i + j) := by
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · exact (le_sup_right : weightBracketSpace F (i + j) ≤ projectedKernel F (i + j))
        (Submodule.subset_span ⟨i, j, hi, hj, rfl, x, hx, y, hy, rfl⟩)
    · have he : j = 0 := by omega
      subst j
      apply (le_sup_left : lieLayerSpace F (i + 0 + 1) ≤ projectedKernel F (i + 0))
      exact layer_bracket hx (by rw [layer_one]; trivial)
  · have he : i = 0 := by omega
    subst i
    apply (le_sup_left : lieLayerSpace F (0 + j + 1) ≤ projectedKernel F (0 + j))
    have h := layer_bracket (show x ∈ lieLayerSpace F 1 by rw [layer_one]; trivial) hy
    rwa [show 1 + j = 0 + j + 1 by omega] at h

private theorem nonlinear_wordTerms (p q : F.AdaptedPolynomial) (w : Word (FormalBCH.Two ℚ))
    (hw : 1 < w.length) : ∀ z ∈ wordTerms p q w, z.2 ∈ projectedKernel F z.1 := by
  cases w with
  | letter a => simp [Word.length] at hw
  | bracket x y =>
    intro z hz
    obtain ⟨a, ha, hz'⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
    exact bracket_in_kernel (mem_wordTerms p q x a ha) (mem_wordTerms p q y b hb)

private abbrev BCHTerms := LieAlgebrasAndRepresentations.NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)

private def correctionTerms (p q : F.AdaptedPolynomial) (P : BCHTerms) :
    List (Monomial G) :=
  P.flatMap fun a => (wordTerms p q a.2).map fun z => (z.1, (a.1 : ℝ) • z.2)

private theorem evalTerms_correction (p q : F.AdaptedPolynomial) (P : BCHTerms) (n : ℝ) :
    evalTerms n (correctionTerms p q P) =
    P.eval (inputMap (k := ℚ) (evalTerms n (polynomialTerms p)) (evalTerms n (polynomialTerms q))) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [correctionTerms, List.flatMap_cons, evalTerms_append, evalTerms_scale, evalTerms_word]
    change (a.1 : ℝ) • _ + evalTerms n (correctionTerms p q P) = _
    rw [ih]
    rfl

private def termsCoefficient (p : List (Monomial G)) (i : ℕ) : G.Algebra :=
  (p.map fun z => if z.1 = i then z.2 else 0).sum

private theorem termsCoefficient_mem (p : List (Monomial G)) (S : ℕ → Submodule ℝ G.Algebra)
    (hp : ∀ z ∈ p, z.2 ∈ S z.1) (i : ℕ) : termsCoefficient p i ∈ S i := by
  apply list_sum_mem
  rintro _ h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  split_ifs with hi
  · exact hi ▸ hp z hz
  · exact Submodule.zero_mem _

private theorem sum_termsCoefficient (p : List (Monomial G)) (n : ℝ)
    (hp : ∀ z ∈ p, z.2 ∈ lieLayerSpace F z.1) :
    (∑ i : Fin (t + 1), n ^ (i : ℕ) • termsCoefficient p i) = evalTerms n p := by
  induction p with
  | nil => simp [termsCoefficient, evalTerms]
  | cons z p ih =>
    simp only [termsCoefficient, evalTerms, List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib]
    have ht := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    rw [show (∑ i : Fin (t + 1), n ^ (i : ℕ) •
        (List.map (fun z : Monomial G => if z.1 = (i : ℕ) then z.2 else 0) p).sum) =
        evalTerms n p from ht]
    change _ + evalTerms n p = _ + evalTerms n p
    congr 1
    by_cases hz : z.1 ≤ t
    · let j : Fin (t + 1) := ⟨z.1, by omega⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro b _ hb
        have hb' : z.1 ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hb']
      · simp
    · have hm := hp z List.mem_cons_self
      rw [layer_trivial F (by omega : t < z.1), Submodule.mem_bot] at hm
      simp [hm]

private theorem bch_remainder (t : ℕ) (ht : 0 < t) (x y : G.Algebra) :
    BchPolynomialSpec.lawValue t x y = x + y +
      NilpotentBCH.Polynomial.eval (inputMap (k := ℚ) x y)
        (((List.range (t - 1)).map (2 + ·)).flatMap (coefficientPolynomial ℚ)) := by
  change (truncatedPolynomial ℚ t).eval (inputMap (k := ℚ) x y) = _
  have hs : t + 1 = 2 + (t - 1) := by omega
  unfold truncatedPolynomial
  rw [hs, List.range_add, List.flatMap_append]
  obtain ⟨h₀, h₁, _⟩ := BchPolynomial.firstTerms x y
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change NilpotentBCH.Polynomial.eval (inputMap (k := ℚ) x y) _ = _
  simp only [NilpotentBCH.Polynomial.eval, List.map_append, List.sum_append] at h₀ h₁ ⊢
  rw [h₀, h₁, zero_add]

theorem coefficientProduct : coefficientProductStatement.{u,v} := by
  intro G t F p q
  by_cases ht : 0 < t
  · let P := ((List.range (t - 1)).map (2 + ·)).flatMap (coefficientPolynomial ℚ)
    let cor := correctionTerms p q P
    have hmem (k : ℕ) (S : ℕ → Submodule ℝ G.Algebra)
        (hw : ∀ a ∈ P, ∀ z ∈ wordTerms p q a.2, z.2 ∈ S z.1) :
        termsCoefficient cor k ∈ S k := by
      apply termsCoefficient_mem
      intro z hz
      obtain ⟨a, ha, hz'⟩ := List.mem_flatMap.mp hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
      exact Submodule.smul_mem _ _ (hw a ha b hb)
    have hu : ∀ z ∈ cor, z.2 ∈ lieLayerSpace F z.1 := by
      intro z hz
      obtain ⟨a, ha, hz'⟩ := List.mem_flatMap.mp hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz'
      exact Submodule.smul_mem _ _ (mem_wordTerms p q a.2 b hb)
    have hk (i : ℕ) : termsCoefficient cor i ∈ projectedKernel F i := by
      apply hmem i
      intro a ha
      obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp ha
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
      exact nonlinear_wordTerms p q a.2 (by
        rw [(LieAlgebrasAndRepresentations.NilpotentBCH.coefficient_spec ℚ (2 + j')).1 a haj]
        omega)
    let r : F.AdaptedPolynomial :=
      ⟨fun i => (p.coefficient i + q.coefficient i) + termsCoefficient cor i, by
        intro i
        rw [← layer G t F i]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span (p.mem_layer i))
          (Submodule.subset_span (q.mem_layer i))) (termsCoefficient_mem cor _ hu i)⟩
    refine ⟨r, ?_, ?_⟩
    · intro n
      simp only [FilteredLieGroup.AdaptedPolynomial.eval, r, smul_add, Finset.sum_add_distrib]
      rw [sum_termsCoefficient (F := F) cor n hu, evalTerms_correction,
        evalTerms_polynomial, evalTerms_polynomial]
      rw [← bch_remainder t ht, BchPolynomial.exponential G t (filtration_nilpotent F)]
    · intro i
      let pr := coefficientProjection F i
      let a : lieLayerSpace F i := ⟨p.coefficient i, Submodule.subset_span (p.mem_layer i)⟩
      let b : lieLayerSpace F i := ⟨q.coefficient i, Submodule.subset_span (q.mem_layer i)⟩
      let c : lieLayerSpace F i := ⟨termsCoefficient cor i, termsCoefficient_mem cor _ hu i⟩
      have hc : pr c = 0 := (Submodule.Quotient.mk_eq_zero (coefficientKernel F i)).mpr (hk i)
      change pr (a + b + c) = pr a + pr b
      simp [hc]
  · have h0 : t = 0 := by omega
    subst t
    have htop := layer_one F
    rw [layer_trivial F (by decide : 0 < 1)] at htop
    have hz (x : G.Algebra) : x = 0 := by
      have h : x ∈ (⊤ : Submodule ℝ G.Algebra) := trivial
      rwa [← htop, Submodule.mem_bot] at h
    have he : G.exp 0 = 1 := (ExpDerivative.exponential G).1.1
    refine ⟨p, ?_, ?_⟩
    · intro n
      simp only [FilteredLieGroup.AdaptedPolynomial.eval, hz (p.coefficient _), hz (q.coefficient _),
        smul_zero, Finset.sum_const_zero, he, mul_one]
    · intro i
      have hh : projectedCoefficient q i = 0 := by
        unfold projectedCoefficient
        rw [show (⟨q.coefficient i, Submodule.subset_span (q.mem_layer i)⟩ :
          lieLayerSpace F i) = 0 from Subtype.ext (hz _), map_zero]
      rw [hh, add_zero]

/-- Additivity for any adapted representative of the pointwise product. -/
theorem projectedCoefficient_mul_of_eval_eq (F : FilteredLieGroup G t)
    (p q r : F.AdaptedPolynomial) (h : ∀ n, r.eval n = p.eval n * q.eval n) :
    ∀ i, projectedCoefficient r i = projectedCoefficient p i + projectedCoefficient q i := by
  obtain ⟨s, hs, hc⟩ := coefficientProduct G t F p q
  have hrs := adaptedPolynomial_eval_injective F (funext fun n => (h n).trans (hs n).symm)
  exact hrs.symm ▸ hc

/-- Shift invariance for any adapted representative of the translated trajectory. -/
theorem projectedCoefficient_shift_of_eval_eq (F : FilteredLieGroup G t)
    (p r : F.AdaptedPolynomial) (x : ℝ) (h : ∀ n, r.eval n = p.eval (n + x)) :
    ∀ i, projectedCoefficient r i = projectedCoefficient p i := by
  obtain ⟨s, hs, hc⟩ := coefficientShift G t F p x
  have hrs := adaptedPolynomial_eval_injective F (funext fun n => (h n).trans (hs n).symm)
  exact hrs.symm ▸ hc

open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
open private entryHeight_mono basis_entry_height entryHeight_sum_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private abbrev budget := GridsSpec.budget

private theorem le_budget (d M C : ℕ) (hM : 1 ≤ M) : M ≤ budget d M C := by
  change M ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
  calc
    M ≤ (d + 2) * M := Nat.le_mul_of_pos_left M (by omega)
    _ ≤ _ := by
      simpa using (Nat.pow_le_pow_right (show 0 < (d + 2) * M by positivity)
        (Nat.one_le_pow (3 * C) (d + 2) (by omega)))

private theorem weightBracketSpace_eq (F : FilteredLieGroup G t) (i : ℕ) :
    weightBracketSpace F i = bracketSpace F 2 i := by
  refine le_antisymm (twoBracketSpace F i) (Submodule.span_le.mpr ?_)
  rintro _ ⟨_, w, x, h, hw, rfl⟩
  apply Submodule.subset_span
  refine ⟨w 0, w 1, (h 0).1, (h 1).1, by simpa [Fin.sum_univ_two] using hw,
    x 0, (h 0).2, x 1, (h 1).2, ?_⟩
  rfl

private def basisBrackets {d : ℕ} (F : FilteredLieGroup G t)
    (B : Module.Basis (Fin d) ℝ G.Algebra) (n k : ℕ) : Set G.Algebra :=
  {z | 0 < n ∧ ∃ (w : Fin n → ℕ) (b : Fin n → Fin d),
    (∀ j, 0 < w j ∧ B (b j) ∈ lieLayerSpace F (w j)) ∧
    (∑ j, w j) = k ∧ z = leftBracket G n (fun j => B (b j))}

private theorem basisBrackets_span {d : ℕ} {X : FilteredNilmanifold G t}
    (B : AdaptedIntegralBasis X d) (n k : ℕ) :
    Submodule.span ℝ (basisBrackets X.toFilteredLieGroup B.basis n k) =
      bracketSpace X.toFilteredLieGroup n k := by
  classical
  let F := X.toFilteredLieGroup
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨hn, w, b, hm, hk, rfl⟩
    exact bracketSpace_mem (F := F) hn hm hk
  · rintro _ ⟨hn, w, x, hx, hk, rfl⟩
    let I (j : Fin n) := (B.basis.repr (x j)).support
    have hsum (j : Fin n) : (∑ b ∈ I j, B.basis.repr (x j) b • B.basis b) = x j := by
      refine (.trans ?_ (B.basis.sum_repr (x j)))
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hz : B.basis.repr (x j) b = 0 := Finsupp.notMem_support_iff.mp hb
      rw [hz, zero_smul]
    have hI (j : Fin n) (b : Fin d) (hb : b ∈ I j) : B.basis b ∈ lieLayerSpace F (w j) := by
      obtain ⟨m, _, hm⟩ := B.adapted_tail (w j)
      have he : lieLayerSpace F (w j) = basisTail (fun i => B.basis i) m :=
        SetLike.coe_injective ((layer G t F (w j)).trans hm)
      rw [he]
      have hmem : x j ∈ lieLayerSpace F (w j) := (hx j).2
      rw [he] at hmem
      have hs : x j ∈ Submodule.span ℝ (B.basis '' {l | m ≤ (l : ℕ)}) := hmem
      have hb' : b ∈ {l : Fin d | m ≤ (l : ℕ)} :=
        B.basis.repr_support_subset_of_mem_span _ hs hb
      exact Submodule.subset_span ⟨b, hb', rfl⟩
    rw [← leftMultilinear_apply]
    rw [show x = (fun j => ∑ b ∈ I j, B.basis.repr (x j) b • B.basis b) from
      funext fun j => (hsum j).symm]
    rw [MultilinearMap.map_sum_finset]
    apply Submodule.sum_mem
    intro b hb
    rw [MultilinearMap.map_smul_univ, leftMultilinear_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (show
      leftBracket G n (fun j => B.basis (b j)) ∈ basisBrackets F B.basis n k from
      ⟨hn, w, b, fun j => ⟨(hx j).1, hI j (b j) (Fintype.mem_piFinset.mp hb j)⟩, hk, rfl⟩))

private theorem basisBracket_height {d M : ℕ} {X : FilteredNilmanifold G t}
    (B : AdaptedIntegralBasis X d) (hM : 1 ≤ M) (hB : B.structureConstantsHeightAtMost M) :
    ∀ (n : ℕ) (b : Fin n → Fin d) (h : Fin d),
      RationalEntryHeightAtMost (B.basis.repr (leftBracket G n (fun j => B.basis (b j))) h)
        (budget d M n) := by
  intro n
  induction n with
  | zero =>
    intro b h
    change RationalEntryHeightAtMost (B.basis.repr 0 h) _
    simp only [map_zero, Finsupp.zero_apply]
    exact entryHeight_mono (hM.trans (le_budget d M 0 hM))
      (show RationalEntryHeightAtMost 0 ((1 : ℕ) : ℝ) from
        ⟨0, by norm_num, by norm_num [rationalHeight]⟩)
  | succ n ih =>
    intro b h
    cases n with
    | zero =>
      rw [left_one]
      exact entryHeight_mono (hM.trans (le_budget d M 1 hM)) (basis_entry_height B.basis (b 0) h)
    | succ n =>
      rw [left_succ (by omega)]
      let U := leftBracket G (n + 1) (fun j => B.basis (b j.castSucc))
      let V := B.basis (b (Fin.last (n + 1)))
      let H := budget d M (n + 1)
      have hMH : M ≤ H := le_budget d M _ hM
      have hH : 1 ≤ H := hM.trans hMH
      have hbr : ⁅U, V⁆ = ∑ j : Fin d, B.basis.repr U j • ⁅B.basis j, V⁆ := by
        conv_lhs => rw [← B.basis.sum_repr U]
        simp only [sum_lie, smul_lie]
      change RationalEntryHeightAtMost (B.basis.repr ⁅U, V⁆ h) _
      rw [hbr]
      change RationalEntryHeightAtMost (B.basis.coord h (∑ j, B.basis.repr U j • ⁅B.basis j, V⁆)) _
      simp only [map_sum, map_smul, smul_eq_mul]
      apply entryHeight_mono ((RationalOps.iteratedGrowth d M (n + 1) d hM le_rfl).1.2.2.1)
      exact entryHeight_sum_mul hH _ _
        (fun j => ih (fun k => b k.castSucc) j)
        (fun j => entryHeight_mono hMH (hB j (b (Fin.last (n + 1))) h))

private theorem span_has_basis_height {d H : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (S : Set G.Algebra)
    (hS : ∀ x ∈ S, ∀ j, RationalEntryHeightAtMost (b.repr x j) H) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (Submodule.span ℝ S)),
      ∀ j h, RationalEntryHeightAtMost (b.repr (a j : G.Algebra) h) H := by
  let := Module.Finite.of_basis b
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  refine ⟨_, (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), ?_⟩
  intro j h
  have he : ((Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan) j : G.Algebra) = f j := by
    simp
  rw [he]
  exact hS (f j) (hf j) h

private theorem bracketSpace_basis {d M : ℕ} {X : FilteredNilmanifold G t}
    (B : AdaptedIntegralBasis X d) (hM : 1 ≤ M) (hB : B.structureConstantsHeightAtMost M)
    (n k C : ℕ) (hC : n ≤ C ∨ k < n) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (bracketSpace X.toFilteredLieGroup n k)),
      ∀ j h, RationalEntryHeightAtMost (B.basis.repr (a j : G.Algebra) h) (budget d M C) := by
  rw [← basisBrackets_span B]
  apply span_has_basis_height
  rintro _ ⟨hn, w, b, hx, rfl, rfl⟩ j
  have hn' : n ≤ ∑ i, w i := by
    simpa using (Finset.sum_le_sum fun (i : Fin n) _ => (hx i).1 :
      (∑ _ : Fin n, 1) ≤ ∑ i, w i)
  have hh : n ≤ C := by omega
  exact entryHeight_mono (budget_mono le_rfl le_rfl hh hM) (basisBracket_height B hM hB n b j)

private def lastIdeal (F : FilteredLieGroup G t) (l : ℕ) : LieIdeal ℝ G.Algebra where
  __ := lastBracketSpace F l
  lie_mem := by
    intro X Z hZ
    change Z ∈ lastBracketSpace F l at hZ
    change ⁅X, Z⁆ ∈ lastBracketSpace F l
    by_cases hl : 0 < l
    · have hz := ((lastSpaces G t F).2.2 l hl).2.2 Z hZ X
      rw [← lie_skew X Z, hz, neg_zero]
      exact Submodule.zero_mem _
    · have he : l = 0 := by omega
      subst l
      have hbot : lastBracketSpace F 0 = ⊥ := by simp [lastBracketSpace]
      rw [hbot, Submodule.mem_bot] at hZ
      rw [hZ, lie_zero]
      exact Submodule.zero_mem _

theorem rationalBracketSpaces : rationalBracketSpacesStatement.{u,v} := by
  intro t
  obtain ⟨C, hC⟩ := Grids.subgroupGrids.{u,v} t t
  refine ⟨max 2 t + C + 1, ?_⟩
  intro G d M X B hM hB
  let H := budget d M (max 2 t)
  have hMH : M ≤ H := le_budget d M _ hM
  have hH : 1 ≤ H := hM.trans hMH
  have hbudget := GridsInducedCoordinates.iteratedBudget_comp
    (d := d) (C := max 2 t) (D := C) hM
  have hBH : ChartSpec.RationalBasis B.basis H :=
    fun i j h => entryHeight_mono hMH (hB i j h)
  constructor
  · intro l
    let I := lastIdeal X.toFilteredLieGroup l
    obtain ⟨e, a, ha⟩ := bracketSpace_basis B hM hB l t (max 2 t) (by omega)
    obtain ⟨U, hU, hRat, _⟩ := hC G d H X B (I.toLieSubalgebra ℝ G.Algebra)
      e a (filtration_nilpotent X.toFilteredLieGroup) hH hBH ha
    refine ⟨U, ⟨hRat, I.toSubmodule, e, a, ?_, ?_⟩, hU⟩
    · ext z
      change z ∈ I.toSubmodule ↔ G.exp z ∈ (U : Set G.G)
      rw [hU]
      exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, he⟩ =>
        (Bch.diffeomorphism G).1.injective he ▸ hw⟩
    · intro j h
      exact entryHeight_mono
        (budget_mono le_rfl le_rfl (by omega : max 2 t ≤ max 2 t + C + 1) hM) (ha j h)
  · intro i
    rw [weightBracketSpace_eq]
    exact bracketSpace_basis B hM hB 2 i _ (Or.inl (by omega))

open private stepCost_mul_right stepCost_nonneg
  chainDistance_le_stepCost quotientDistance_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem coordinate_norm_le {P : NilpotentLieGroup} {a b : ℕ}
    (A : Module.Basis (Fin a) ℝ G.Algebra) (B : Module.Basis (Fin b) ℝ P.Algebra)
    (J : G.Algebra →ₗ[ℝ] P.Algebra) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i j, ‖B.repr (J (A i)) j‖ ≤ H) (z : G.Algebra) :
    ‖(fun j => B.repr (J z) j)‖ ≤ (a * H) * ‖(fun i => A.repr z i)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hcoord : B.repr (J z) j = ∑ i : Fin a, A.repr z i * B.repr (J (A i)) j := by
    conv_lhs => rw [← A.sum_repr z]
    change B.coord j (J (∑ i, A.repr z i • A i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hcoord]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin a, H * ‖(fun i => A.repr z i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, mul_comm]
      exact mul_le_mul (h i j) (norm_le_pi_norm (fun k => A.repr z k) i) (norm_nonneg _) hH
    _ = _ := by simp [mul_assoc]

private theorem norm_le_entryHeight {x M : ℝ} (h : RationalEntryHeightAtMost x M) :
    ‖x‖ ≤ M := by
  obtain ⟨q, rfl, hq⟩ := h
  exact (rational_norm_le_height q).trans hq

private theorem leftBracket_map {P : NilpotentLieGroup} (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra)
    (l : ℕ) (x : Fin l → G.Algebra) :
    L (leftBracket G l x) = leftBracket P l (fun j => L (x j)) := by
  induction l with
  | zero => exact map_zero L
  | succ l ih =>
    cases l with
    | zero => rfl
    | succ l =>
      rw [left_succ (G := G) (by omega) x, left_succ (G := P) (by omega) (fun j => L (x j)),
        LieHom.map_lie, ih]

private theorem rank_quotient {P : NilpotentLieGroup.{u,v}} (Y : FilteredLieGroup P t)
    (l : ℕ) (hl : 0 < l) (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra) (J : P.Algebra →ₗ[ℝ] G.Algebra)
    (hsec : Function.RightInverse J L) (hJ : ∀ i z, z ∈ Y.lieLayer i → J z ∈ F.lieLayer i)
    (hker : L.toLinearMap.ker = lastBracketSpace F l) : RankAtMost Y (l - 1) := by
  change lastBracketSpace Y (l - 1 + 1) = ⊥
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
  refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
  rintro _ ⟨_, w, x, hx, hw, rfl⟩
  have h : leftBracket G l (fun j => J (x j)) ∈ lastBracketSpace F l := by
    apply bracketSpace_mem hl _ hw
    intro j
    refine ⟨(hx j).1, Submodule.subset_span (hJ (w j) (x j) ?_)⟩
    rw [← layer P t Y (w j)]
    exact (hx j).2
  rw [← hker, LinearMap.mem_ker] at h
  change leftBracket P l x ∈ (⊥ : Submodule ℝ P.Algebra)
  rw [Submodule.mem_bot, ← show (fun j => L (J (x j))) = x from funext fun j => hsec (x j),
    ← leftBracket_map]
  exact h

private theorem observableFactors {P : NilpotentLieGroup.{u,v}} {e : ℕ}
    {X : FilteredNilmanifold G t} {Y : FilteredNilmanifold P t}
    (π : G.G →* P.G) (hπ : Function.Surjective π) (hΓ : X.lattice.map π = Y.lattice)
    (hKer : (π.ker : Set G.G) =
      G.exp '' (lastBracketSpace X.toFilteredLieGroup e : Set G.Algebra))
    (f : X.Quotient → ℂ)
    (hf : ∀ Z ∈ lastBracketSpace X.toFilteredLieGroup e, ∀ x : X.Quotient,
      f (G.exp Z • x) = f x) :
    ∃ g : Y.Quotient → ℂ,
      (∀ a : G.G, g (QuotientGroup.mk (π a)) = f (QuotientGroup.mk a)) ∧
      (⨆ y, ‖g y‖) = (⨆ x, ‖f x‖) := by
  let q : G.G → Y.Quotient := fun a => QuotientGroup.mk (π a)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective.comp hπ
  have hfiber (x y : G.G) (h : q x = q y) :
      f (QuotientGroup.mk x) = f (QuotientGroup.mk y) := by
    have hmem : (π y)⁻¹ * π x ∈ Y.lattice := QuotientGroup.eq.mp h.symm
    rw [← hΓ] at hmem
    obtain ⟨γ, hγ, hγ'⟩ := hmem
    let u := x * (y * γ)⁻¹
    have hu : u ∈ (π.ker : Set G.G) := by
      change π (x * (y * γ)⁻¹) = 1
      simp [hγ']
    rw [hKer] at hu
    obtain ⟨Z, hZ, hZu⟩ := hu
    have hh : x = G.exp Z * (y * γ) := by rw [hZu]; exact (inv_mul_cancel_right x (y * γ)).symm
    rw [hh]
    change f (G.exp Z • (QuotientGroup.mk (y * γ) : X.Quotient)) = _
    rw [hf Z hZ, QuotientGroup.mk_mul_of_mem _ hγ]
  let g : Y.Quotient → ℂ := fun y => f (QuotientGroup.mk (Function.surjInv hq y))
  have hg (a : G.G) : g (q a) = f (QuotientGroup.mk a) :=
    hfiber _ _ (Function.rightInverse_surjInv hq _)
  refine ⟨g, hg, ?_⟩
  change sSup _ = sSup _
  congr 1
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := hq y
    exact ⟨QuotientGroup.mk a, congrArg norm (hg a).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨q a, congrArg norm (hg a)⟩

private theorem quotient_lip_of_steps {P : NilpotentLieGroup} {d : ℕ}
    {Y : FilteredNilmanifold P t} (E : AdaptedIntegralBasis Y d)
    (g : Y.Quotient → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ x y : P.G, ‖g (QuotientGroup.mk x) - g (QuotientGroup.mk y)‖ ≤
      K * E.stepCost x y) :
    ∀ x y, ‖g x - g y‖ ≤ K * E.quotientDistance x y := by
  have chain (vs : List P.G) (x y : P.G) :
      ‖g (QuotientGroup.mk x) - g (QuotientGroup.mk y)‖ ≤ K * E.chainCost x vs y := by
    induction vs generalizing x with
    | nil => exact hstep x y
    | cons z vs ih =>
      calc
        _ = ‖(g (QuotientGroup.mk x) - g (QuotientGroup.mk z)) +
            (g (QuotientGroup.mk z) - g (QuotientGroup.mk y))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le ..).trans
          (by simpa only [AdaptedIntegralBasis.chainCost, mul_add] using add_le_add (hstep x z) (ih z))
  have hchain (x y : P.G) :
      ‖g (QuotientGroup.mk x) - g (QuotientGroup.mk y)‖ ≤ K * E.chainDistance x y := by
    by_cases h0 : K = 0
    · simpa [h0] using hstep x y
    have hk : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
    by_contra! hc
    have hlt : E.chainDistance x y < ‖g (QuotientGroup.mk x) - g (QuotientGroup.mk y)‖ / K :=
      (lt_div_iff₀ hk).mpr (by simpa [mul_comm] using hc)
    obtain ⟨vs, hvs⟩ := exists_lt_of_ciInf_lt hlt
    exact ((lt_div_iff₀ hk).mp hvs).not_ge (by simpa [mul_comm] using chain vs x y)
  intro x y
  by_cases h0 : K = 0
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    simpa [h0] using hstep a b
  have hk : 0 < K := lt_of_le_of_ne hK (Ne.symm h0)
  rw [mul_comm K]
  apply (div_le_iff₀ hk).mp
  apply le_csInf
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨E.chainDistance a b, a, b, rfl, rfl, rfl⟩
  · rintro _ ⟨a, b, rfl, rfl, rfl⟩
    exact (div_le_iff₀ hk).mpr (by simpa [mul_comm] using hchain a b)

private def lipConstants {d : ℕ} {X : FilteredNilmanifold G t} (B : AdaptedIntegralBasis X d)
    (f : X.Quotient → ℂ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, ‖f x - f y‖ ≤ L * B.quotientDistance x y}

private theorem optimal_lipConstant {d : ℕ} {X : FilteredNilmanifold G t}
    (B : AdaptedIntegralBasis X d) (f : X.Quotient → ℂ) (hf : B.LipschitzObservable f) :
    sInf (lipConstants B f) ∈ lipConstants B f := by
  have hclosed : IsClosed (lipConstants B f) := by
    have he : lipConstants B f = Set.Ici 0 ∩
        ⋂ x, ⋂ y, {L | ‖f x - f y‖ ≤ L * B.quotientDistance x y} := by
      ext L
      simp [lipConstants]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.csInf_mem hf ⟨0, fun _ h => h.1⟩

private theorem budget_pow_le (d M c n : ℕ) (hM : 1 ≤ M) :
    budget d M c ^ n ≤ budget d M (c + n) := by
  change (((d + 2) * M) ^ ((d + 2) ^ (3 * c))) ^ n ≤
    ((d + 2) * M) ^ ((d + 2) ^ (3 * (c + n)))
  rw [← pow_mul, Nat.mul_add, pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  apply Nat.mul_le_mul_left
  exact (Nat.lt_two_pow_self (n := n)).le.trans
    ((Nat.pow_le_pow_left (show 2 ≤ d + 2 by omega) n).trans
      (Nat.pow_le_pow_right (show 0 < d + 2 by omega) (by omega)))

private theorem budget_bound_dimension (d M C : ℕ) (hM : 1 ≤ M) :
    d + 2 ≤ budget d M C := by
  change d + 2 ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
  have h := Nat.pow_le_pow_right (show 0 < (d + 2) * M by positivity)
    (Nat.one_le_pow (3 * C) (d + 2) (by omega))
  exact (Nat.le_mul_of_pos_right (d + 2) (by omega : 0 < M)).trans (by simpa using h)

private theorem logLiftStep {P : NilpotentLieGroup} {d e : ℕ}
    {X : FilteredNilmanifold G t} {Y : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
    (π : G.G →* P.G) (S : P.G → G.G) (hsec : Function.RightInverse S π) {U : ℝ}
    (hU : 2 ≤ U) (p : ℕ)
    (hlog : ∀ z : P.G, ‖ChartSpec.logCoords E.basis z‖ ≤
      U * E.stepCost 1 z * (1 + E.stepCost 1 z) ^ p)
    (hlift : ∀ z : P.G, ‖ChartSpec.logCoords B.basis (S z)‖ ≤ U ^ 4 *
      ‖ChartSpec.logCoords E.basis z‖)
    (hsmall : ∀ z : G.G, ‖ChartSpec.logCoords B.basis z‖ ≤ 1 →
      B.stepCost 1 z ≤ U * ‖ChartSpec.logCoords B.basis z‖)
    (hdiam : ∀ x y : X.Quotient, B.quotientDistance x y ≤ U)
    (f : X.Quotient → ℂ) (g : Y.Quotient → ℂ)
    (hg : ∀ a : G.G, g (QuotientGroup.mk (π a)) = f (QuotientGroup.mk a))
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * B.quotientDistance x y) :
    ∀ x y : P.G, ‖g (QuotientGroup.mk x) - g (QuotientGroup.mk y)‖ ≤
      (U ^ (p + 6) * C) * E.stepCost x y := by
  intro x y
  let z := y * x⁻¹
  let s := E.stepCost 1 z
  let a := S x
  let b := S z * a
  have ha : π a = x := hsec x
  have hb : π b = y := by simp [b, hsec z, ha, z, mul_assoc]
  have hs : s = E.stepCost x y := by
    simpa [s, z] using (stepCost_mul_right E x y x⁻¹)
  have hs₀ : 0 ≤ s := stepCost_nonneg E 1 z
  have hdist : B.quotientDistance (QuotientGroup.mk a) (QuotientGroup.mk b) ≤ U ^ (p + 6) * s := by
    have hUD : U ≤ U ^ (p + 6) := by
      simpa using (pow_le_pow_right₀ (show 1 ≤ U by linarith) (show 1 ≤ p + 6 by omega))
    by_cases hs₁ : s ≤ 1
    · have hp : (1 + s) ^ p ≤ U ^ p := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hL : ‖ChartSpec.logCoords B.basis (S z)‖ ≤ U ^ (p + 5) * s := by
        refine (hlift z).trans ?_
        calc
          _ ≤ U ^ 4 * (U * s * (1 + s) ^ p) :=
            mul_le_mul_of_nonneg_left (hlog z) (by positivity)
          _ ≤ U ^ 4 * (U * s * U ^ p) := by gcongr
          _ = _ := by rw [pow_add]; ring
      by_cases hs₂ : ‖ChartSpec.logCoords B.basis (S z)‖ ≤ 1
      · calc
          _ ≤ B.chainDistance a b := quotientDistance_le B a b
          _ = B.chainDistance 1 (S z) := by
            simpa [a, b] using ((ChainMetric.groupMetric G t d X B).1 1 (S z) a)
          _ ≤ B.stepCost 1 (S z) := chainDistance_le_stepCost B _ _
          _ ≤ U * ‖ChartSpec.logCoords B.basis (S z)‖ := hsmall _ hs₂
          _ ≤ U * (U ^ (p + 5) * s) := mul_le_mul_of_nonneg_left hL (by positivity)
          _ = _ := by rw [show p + 6 = (p + 5) + 1 by omega, pow_succ]; ring
      · have hbig : 1 ≤ U ^ (p + 5) * s := (le_of_lt (not_le.mp hs₂)).trans hL
        calc
          _ ≤ U := hdiam _ _
          _ ≤ U * (U ^ (p + 5) * s) := le_mul_of_one_le_right (by positivity) hbig
          _ = _ := by rw [show p + 6 = (p + 5) + 1 by omega, pow_succ]; ring
    · exact (hdiam _ _).trans (hUD.trans
        (le_mul_of_one_le_right (by positivity) (le_of_lt (not_le.mp hs₁))))
  have hxg : g (QuotientGroup.mk x) = f (QuotientGroup.mk a) := ha ▸ hg a
  have hyg : g (QuotientGroup.mk y) = f (QuotientGroup.mk b) := hb ▸ hg b
  rw [hxg, hyg, ← hs]
  exact (hf _ _).trans (by
    simpa only [← mul_assoc, mul_comm C (U ^ (p + 6))] using
      mul_le_mul_of_nonneg_left hdist hC)

theorem quotient : quotientStatement.{u,v} := by
  intro t
  obtain ⟨Cq, hq⟩ := Grids.quotientGrids.{u,v} t t
  obtain ⟨p, Ce, he⟩ := ChainMetric.endpoint.{u,v} t t
  obtain ⟨Cs, hsmall⟩ := ChainMetric.singleStep.{u,v} t t
  obtain ⟨Cf, hbox⟩ := Grids.fundamentalBox.{u,v} t t
  let C₀ := max 2 t
  let C₁ := C₀ + Cq + 1
  let C₂ := max Ce (max Cs Cf)
  let C₃ := C₁ + C₂ + 1
  refine ⟨C₃ + (p + 6), ?_⟩
  intro G d M X B l hM hB hl
  let H₀ := budget d M C₀
  let H := budget d M C₁
  let U₀ := budget d H C₂
  let U : ℝ := U₀
  let K : ℝ := U ^ (p + 6)
  let F := X.toFilteredLieGroup
  have hMH₀ : M ≤ H₀ := le_budget d M C₀ hM
  have hH₀ : 1 ≤ H₀ := hM.trans hMH₀
  have hMH : M ≤ H := le_budget d M C₁ hM
  have hH : 1 ≤ H := hM.trans hMH
  have hHH : budget d H₀ Cq ≤ H :=
    GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := C₀) (D := Cq) hM
  have hHU : H ≤ U₀ := le_budget d H C₂ hH
  have hdU' : d + 2 ≤ U₀ := budget_bound_dimension d H C₂ hH
  have hdU : (d : ℝ) ≤ U := by
    change (d : ℝ) ≤ (U₀ : ℝ)
    exact_mod_cast (show d ≤ U₀ by omega)
  have hU : 2 ≤ U := by
    change (2 : ℝ) ≤ (U₀ : ℝ)
    exact_mod_cast (show 2 ≤ U₀ by omega)
  have hK : 1 ≤ K := one_le_pow₀ (by linarith)
  have hKbudget : K ≤ (budget d M (C₃ + (p + 6)) : ℝ) := by
    have h1 : U₀ ≤ budget d M C₃ :=
      GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := C₁) (D := C₂) hM
    change (U₀ : ℝ) ^ (p + 6) ≤ _
    rw [← Nat.cast_pow]
    exact_mod_cast ((Nat.pow_le_pow_left h1 (p + 6)).trans (budget_pow_le d M C₃ (p + 6) hM))
  let I := lastIdeal F l
  obtain ⟨m, A, hA⟩ := bracketSpace_basis B hM hB l t C₀ (by dsimp [C₀]; omega)
  have hs := filtration_nilpotent F
  have hB₀ : ChartSpec.RationalBasis B.basis H₀ := fun i j k => entryHeight_mono hMH₀ (hB i j k)
  obtain ⟨N, hn, hN, _, _, P, Y, fπ, L, J, e, b, hed, hcont, hcont', hP,
    hker, hsec, hexp, hJlayer, hΓ, hF, _, hJ, hdata⟩ :=
    hq G d H₀ X B I m A hs hH₀ hB₀ hA
  obtain ⟨_, _, _, E, hEchange, hEb⟩ := hdata
  let π : G.G →* P.G := fπ.symm.toMonoidHom.comp (QuotientGroup.mk' N)
  have hpπ : ∀ g : G.G, fπ (π g) = QuotientGroup.mk g := fun g => fπ.apply_symm_apply _
  have hπexp (z : G.Algebra) : π (G.exp z) = P.exp (L z) := by
    apply fπ.injective
    rw [hpπ, hexp]
    rfl
  have hπs : Function.Surjective π := fπ.symm.surjective.comp QuotientGroup.mk_surjective
  have hπcont : Continuous π := hcont'.comp QuotientGroup.continuous_mk
  let homeo : P.G ≃ₜ (G.G ⧸ N) :=
    ⟨fπ.toEquiv, hcont, hcont'⟩
  have hπopen : IsOpenMap π := homeo.symm.isOpenMap.comp QuotientGroup.isOpenMap_coe
  have hπker : (π.ker : Set G.G) = G.exp '' (lastBracketSpace F l : Set G.Algebra) := by
    change (π.ker : Set G.G) = G.exp '' (I : Set G.Algebra)
    rw [← hN]
    ext g
    change fπ.symm (QuotientGroup.mk g) = 1 ↔ g ∈ N
    constructor
    · intro h
      exact (QuotientGroup.eq_one_iff g).mp (fπ.symm.injective (h.trans fπ.symm.map_one.symm))
    · intro h
      rw [(QuotientGroup.eq_one_iff g).mpr h, map_one]
  have hπΓ : X.lattice.map π = Y.lattice := by
    apply Subgroup.map_injective (f := fπ.toMonoidHom) fπ.injective
    rw [hΓ, Subgroup.map_map]
    congr 1
    ext x
    exact hpπ x
  have hπF (i : ℕ) : (X.layer i).map π = Y.layer i := by
    apply Subgroup.map_injective (f := fπ.toMonoidHom) fπ.injective
    rw [hF, Subgroup.map_map]
    congr 1
    ext x
    exact hpπ x
  have hEheight : ChartSpec.RationalBasis E.basis H :=
    fun i j k => entryHeight_mono hHH (hEb i j k)
  have hHE : H ≤ budget d M (C₃ + (p + 6)) :=
    budget_mono le_rfl le_rfl (by dsimp [C₃]; omega) hM
  refine ⟨P, Y, e, E, π, L, hed, fun i j k => entryHeight_mono hHE (hEheight i j k),
    hπcont, hπopen, hπs, hπker, hπexp, hπΓ, hπF, rank_quotient Y.toFilteredLieGroup l hl L J
      hsec hJlayer hker, ?_, ?_⟩
  · intro a
    let q : Y.AdaptedPolynomial :=
      ⟨fun i => L (a.coefficient i), by
        intro i
        change P.exp (L (a.coefficient i)) ∈ Y.layer i
        rw [← hπexp, ← hπF]
        exact Subgroup.mem_map_of_mem π (a.mem_layer i)⟩
    refine ⟨q, fun n => ?_⟩
    change P.exp (∑ i : Fin (t + 1), n ^ (i : ℕ) • L (a.coefficient i)) =
      π (G.exp (∑ i : Fin (t + 1), n ^ (i : ℕ) • a.coefficient i))
    rw [hπexp, map_sum]
    simp
  · intro f hf hinv
    obtain ⟨g, hg, hsupp⟩ := observableFactors π hπs hπΓ hπker f hinv
    have hBH : ChartSpec.RationalBasis B.basis H := fun i j k => entryHeight_mono hMH (hB i j k)
    have hCs : (ChainMetricSpec.budget d H Cs) ≤ U := by
      change (budget d H Cs : ℝ) ≤ (U₀ : ℝ)
      have hdepth : Cs ≤ C₂ := by dsimp [C₂]; omega
      exact_mod_cast (budget_mono le_rfl le_rfl hdepth hH)
    have hCe : (ChainMetricSpec.budget e H Ce) ≤ U := by
      change (budget e H Ce : ℝ) ≤ (U₀ : ℝ)
      have hdepth : Ce ≤ C₂ := by dsimp [C₂]; omega
      exact_mod_cast (budget_mono hed le_rfl hdepth hH)
    have hCf : (budget d H Cf : ℝ) ≤ U := by
      change (budget d H Cf : ℝ) ≤ (U₀ : ℝ)
      have hdepth : Cf ≤ C₂ := by dsimp [C₂]; omega
      exact_mod_cast (budget_mono le_rfl le_rfl hdepth hH)
    have hdiam (x y : X.Quotient) : B.quotientDistance x y ≤ U :=
      ((hbox G d H X B hs hH hBH).2.2 x y).trans hCf
    let S : P.G → G.G := fun z => G.exp (J (P.log z))
    have hS : Function.RightInverse S π := by
      intro z
      exact (hπexp _).trans (by rw [hsec, (Bch.diffeomorphism P).2.1 z])
    have hlog (z : P.G) : ‖ChartSpec.logCoords E.basis z‖ ≤
        U * E.stepCost 1 z * (1 + E.stepCost 1 z) ^ p := by
      have hnonneg := stepCost_nonneg E 1 z
      refine (he P e H Y E hP hH hEheight z [] (E.stepCost 1 z) le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hnonneg)
        (pow_nonneg (by linarith) _)
    have hLift (z : P.G) : ‖ChartSpec.logCoords B.basis (S z)‖ ≤
        U ^ 4 * ‖ChartSpec.logCoords E.basis z‖ := by
      let r := P.log z
      have hH' : (H : ℝ) ≤ U := by
        change (H : ℝ) ≤ (U₀ : ℝ)
        exact_mod_cast hHU
      have hbJ (i : Fin e) (j : Fin d) : ‖B.basis.repr (J (b i)) j‖ ≤ U :=
        (norm_le_entryHeight (entryHeight_mono hHH (hJ i j))).trans hH'
      have hbE (i j : Fin e) : ‖b.repr ((LinearMap.id : P.Algebra →ₗ[ℝ] P.Algebra) (E.basis i)) j‖ ≤ U :=
        (norm_le_entryHeight (entryHeight_mono hHH (hEchange.1 i j))).trans hH'
      have heU : (e : ℝ) ≤ U := (by exact_mod_cast hed : (e : ℝ) ≤ d).trans hdU
      have he0 : 0 ≤ (e : ℝ) := by positivity
      have hUr : 0 ≤ U := by linarith
      change ‖(fun j => B.basis.repr (G.log (G.exp (J r))) j)‖ ≤ _
      rw [(Bch.diffeomorphism G).1 (J r)]
      calc
        _ ≤ (e * U) * ‖(fun j => b.repr r j)‖ := coordinate_norm_le b B.basis J hUr hbJ r
        _ ≤ (e * U) * ((e * U) * ‖ChartSpec.logCoords E.basis z‖) :=
          mul_le_mul_of_nonneg_left (coordinate_norm_le E.basis b LinearMap.id hUr hbE r)
            (by positivity)
        _ ≤ (U * U) * ((U * U) * ‖ChartSpec.logCoords E.basis z‖) := by gcongr
        _ = _ := by ring
    have hstepSmall (z : G.G) (hz : ‖ChartSpec.logCoords B.basis z‖ ≤ 1) :
        B.stepCost 1 z ≤ U * ‖ChartSpec.logCoords B.basis z‖ :=
      (hsmall G d H X B hs hH hBH z hz).trans (by gcongr)
    let Lf := sInf (lipConstants B f)
    have hLf : Lf ∈ lipConstants B f := optimal_lipConstant B f hf
    have hLf₀ : 0 ≤ Lf := hLf.1
    have hgLip' : ∀ x y, ‖g x - g y‖ ≤ (K * Lf) * E.quotientDistance x y :=
      quotient_lip_of_steps E g (mul_nonneg (by linarith) hLf₀)
        (logLiftStep B E π S hS hU p hlog hLift hstepSmall hdiam f g hg hLf₀ hLf.2)
    have hgLip : E.LipschitzObservable g := ⟨K * Lf, mul_nonneg (by linarith) hLf₀, hgLip'⟩
    refine ⟨g, hgLip, hg, hsupp, ?_⟩
    have hnorm₀ : 0 ≤ ⨆ x, ‖f x‖ := by
      let a : X.Quotient := QuotientGroup.mk 1
      have hbdd : BddAbove (Set.range fun x => ‖f x‖) := by
        refine ⟨‖f a‖ + Lf * U, ?_⟩
        rintro _ ⟨x, rfl⟩
        calc
          ‖f x‖ ≤ ‖f x - f a‖ + ‖f a‖ := by
            simpa only [sub_add_cancel] using norm_add_le (f x - f a) (f a)
          _ ≤ _ := by
            linarith [(hLf.2 x a).trans (mul_le_mul_of_nonneg_left (hdiam x a) hLf₀)]
      exact (norm_nonneg (f a)).trans (le_ciSup hbdd a)
    have hLg : sInf (lipConstants E g) ≤ K * Lf :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨mul_nonneg (by linarith) hLf₀, hgLip'⟩
    change (⨆ y, ‖g y‖) + sInf (lipConstants E g) ≤
      _ * ((⨆ x, ‖f x‖) + Lf)
    rw [hsupp]
    calc
      _ ≤ (⨆ x, ‖f x‖) + K * Lf := add_le_add le_rfl hLg
      _ ≤ K * (⨆ x, ‖f x‖) + K * Lf := add_le_add
        (le_mul_of_one_le_left hnorm₀ hK) le_rfl
      _ = K * ((⨆ x, ‖f x‖) + Lf) := (mul_add ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hKbudget (add_nonneg hnorm₀ hLf₀)

end

end LocalUniformity.InvRankAlgebra
