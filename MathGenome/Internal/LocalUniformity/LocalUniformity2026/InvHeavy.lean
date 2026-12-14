import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHeavy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvHeavyTightenedModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvHeavyProgressionTransfer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DenseRecurrence
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Multilinear.Curry

open scoped BigOperators

namespace LocalUniformity.InvHeavy

open InvSizeSpec InvHitsSpec

noncomputable section

private theorem productBound {A : ℝ} (hA : 2 ≤ A) (C D : ℕ) :
    Q A C * Q A D ≤ Q A (max C D + 1) := by
  unfold Q power
  rw [← Real.exp_add, Real.exp_le_exp, pow_succ]
  have h₁ := (InvSize.boundsMonotone A C (max C D) hA (le_max_left _ _)).1
  have h₂ := (InvSize.boundsMonotone A D (max C D) hA (le_max_right _ _)).1
  change A ^ C ≤ A ^ max C D at h₁
  change A ^ D ≤ A ^ max C D at h₂
  have hp : 0 ≤ A ^ max C D := pow_nonneg (by linarith) _
  nlinarith

/-- Recurrence with a bounded denominator that can vary from hit to hit.
The numerators of the rational approximations are unrestricted. -/
theorem recurrenceModuloRationals (r k C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n j : ℕ), 2 ≤ A → LongEnough A L n → 0 < j →
    ∀ (c : Exponent r k → ℝ) (H : Finset (Fin r → ℤ)),
      (∀ h ∈ H, InBox n h) →
      (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ h ∈ H, Rj A C n j (fun _ : Fin 1 => evaluate c h)) →
      ∀ β, Rj A D n (j + weight β) (fun _ : Fin 1 => c β) := by
  classical
  obtain ⟨E, hE⟩ := InvPair.commonChoices r C
  obtain ⟨G, L, hrec⟩ := DenseRecurrence.recurrence r k (max E (C + 1))
  refine ⟨max C G + 1, L, ?_⟩
  intro A n j hA hn hj c H hbox hdense hsmall
  have hQ : 0 < Q A C := Real.exp_pos _
  have hQone : 1 ≤ Q A C := Real.one_le_exp (pow_nonneg (by linarith) _)
  let t := ⌊Q A C⌋₊
  have ht : (t : ℝ) ≤ Q A C := Nat.floor_le hQ.le
  have htpos : 0 < t := Nat.floor_pos.mpr hQone
  have approx (h : Fin r → ℤ) (hh : h ∈ H) :
      ∃ q : Fin t, ∃ a : ℤ, ∃ e : ℝ,
        evaluate c h = (a : ℝ) / ((q.val + 1 : ℕ) : ℝ) + e ∧
          |e| ≤ Q A C / (n : ℝ) ^ j := by
    obtain ⟨_, _, q, a, e, hq, hqbound, he⟩ := hsmall h hh
    have hqt : q ≤ t := Nat.le_floor hqbound
    let z : Fin t := ⟨q - 1, by omega⟩
    have hz : z.val + 1 = q := by change q - 1 + 1 = q; omega
    exact ⟨z, a 0, e 0, by rw [hz]; exact he 0⟩
  let f (h : Fin r → ℤ) : Fin t :=
    if hh : h ∈ H then Classical.choose (approx h hh) else ⟨0, htpos⟩
  obtain ⟨z, hz⟩ := hE A n hA hn.1 H t f ht hdense
  let S := H.filter (fun h => f h = z)
  let q := z.val + 1
  have hq : 0 < q := Nat.succ_pos _
  have hqbound : (q : ℝ) ≤ Q A C := (Nat.cast_le.mpr z.isLt).trans ht
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let g (β : Exponent r k) := (q : ℝ) * c β
  have hg (h : Fin r → ℤ) : evaluate g h = (q : ℝ) * evaluate c h := by
    simp only [evaluate, g, Finset.mul_sum, mul_assoc]
  have hdist : ∀ h ∈ S, ScalarLeadingSpec.integerDistance (evaluate g h) ≤
      Q A (max E (C + 1)) / (n : ℝ) ^ j := by
    intro h hh
    obtain ⟨hhH, hf⟩ := Finset.mem_filter.mp hh
    have hchoice : Classical.choose (approx h hhH) = z := by
      simpa [f, hhH] using hf
    obtain ⟨a, e, he, herror⟩ := Classical.choose_spec (approx h hhH)
    rw [hchoice] at he
    change evaluate c h = (a : ℝ) / (q : ℝ) + e at he
    calc
      _ ≤ |evaluate g h - (a : ℝ)| := round_le _ _
      _ = (q : ℝ) * |e| := by
        rw [hg, he, mul_add, mul_div_cancel₀ _ hqr.ne',
          add_sub_cancel_left, abs_mul, abs_of_pos hqr]
      _ ≤ Q A C * (Q A C / (n : ℝ) ^ j) :=
        mul_le_mul hqbound herror (abs_nonneg _) hQ.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          ((by simpa only [max_self] using productBound hA C C : Q A C * Q A C ≤ Q A (C + 1)).trans
            (InvSize.boundsMonotone A (C + 1) (max E (C + 1)) hA (le_max_right _ _)).2)
          (by positivity)
  have hdense' : (n : ℝ) ^ r / Q A (max E (C + 1)) ≤ (S.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (InvSize.boundsMonotone A E (max E (C + 1)) hA (le_max_left _ _)).2).trans hz
  intro β
  obtain ⟨hn', hj', p, a, e, hp, hpbound, he⟩ :=
    hrec A n j hA hn hj g S (fun h hh => hbox h (Finset.mem_filter.mp hh).1)
      hdense' hdist β
  refine ⟨hn', hj', q * p, a, (fun i => e i / (q : ℝ)), Nat.mul_pos hq hp, ?_, ?_⟩
  · push_cast
    exact (mul_le_mul hqbound hpbound (by positivity) hQ.le).trans (productBound hA C G)
  intro i
  refine ⟨?_, ?_⟩
  · have hi := (he i).1
    change (q : ℝ) * c β = (a i : ℝ) / (p : ℝ) + e i at hi
    rw [Nat.cast_mul]
    calc
      c β = ((q : ℝ) * c β) / (q : ℝ) := (mul_div_cancel_left₀ _ hqr.ne').symm
      _ = _ := by rw [hi, add_div, div_div, mul_comm (p : ℝ) (q : ℝ)]
  · rw [abs_div, abs_of_pos hqr]
    apply ((div_le_self (abs_nonneg _) hqone).trans ((he i).2)).trans
    exact div_le_div_of_nonneg_right
      (InvSize.boundsMonotone A G (max C G + 1) hA (by omega)).2 (by positivity)


open InvPolySpec InvPairSpec

universe u v a

private def bracketLinear {E : Type a} [LieRing E] [LieAlgebra ℝ E] :
    E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun x := {
    toFun := fun y => ⁅x, y⁆
    map_add' := fun y z => lie_add x y z
    map_smul' := fun t y => lie_smul t x y }
  map_add' x y := LinearMap.ext fun z => add_lie x y z
  map_smul' t x := LinearMap.ext fun z => smul_lie t x z

/-- The ordinary left-nested bracket as a multilinear map to the algebra. -/
private def nestedMap {E : Type a} [LieRing E] [LieAlgebra ℝ E] :
    (n : ℕ) → MultilinearMap ℝ (fun _ : Fin (n + 1) => E) E
  | 0 => by
    change MultilinearMap ℝ (fun _ : Fin 1 => E) E
    exact MultilinearMap.ofSubsingleton ℝ E E 0 LinearMap.id
  | n + 1 => (bracketLinear.compMultilinearMap (nestedMap n)).uncurryRight

private theorem nestedMap_eq (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (X : Fin (n + 1) → N.Algebra) :
    nestedMap n X = (leftNestedBracket N (n + 1) X : N.Algebra) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⁅nestedMap n (fun i => X i.castSucc), X (Fin.last (n + 1))⁆ =
      ⁅(leftNestedBracket N (n + 1) (fun i => X i.castSucc) : N.Algebra), X (Fin.last (n + 1))⁆
    rw [ih]

private theorem nestedMap_zero_coord (N : NilpotentLieGroup.{u,v}) {s : ℕ}
    (X : Fin s → N.Algebra) (i : Fin s) (hi : X i = 0) :
    leftNestedBracket N s X = 0 := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Subtype.ext
    change (leftNestedBracket N (n + 1) X : N.Algebra) = 0
    rw [← nestedMap_eq]
    exact (nestedMap n).map_coord_zero i hi

private theorem nestedMap_lieHom {P R : NilpotentLieGroup.{u,v}}
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) (s : ℕ) (X : Fin s → P.Algebra) :
    L (leftNestedBracket P s X : P.Algebra) =
      (leftNestedBracket R s (fun j => L (X j)) : R.Algebra) := by
  cases s with
  | zero => simp [leftNestedBracket]
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change L ⁅(leftNestedBracket P (n + 1) (fun j => X j.castSucc) : P.Algebra),
        X (Fin.last (n + 1))⁆ = _
      rw [L.map_lie, ih]
      rfl

private theorem weightSet_bounded {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) :
    BddAbove {w : ℕ | ∃ (i : Fin s → ℕ) (X : Fin s → N.Algebra),
    (∀ j, 0 < i j ∧ X j ∈ M.lieLayer (i j)) ∧
      w = ∑ j, i j ∧ η (leftNestedBracket N s X) ≠ 0} := by
  refine ⟨s * k, ?_⟩
  rintro _ ⟨i, X, hi, rfl, hη⟩
  have hle (j : Fin s) : i j ≤ k := by
    by_contra! hj
    have hzero : N.exp (X j) = 1 := by
      have hmem := (hi j).2
      change N.exp (X j) ∈ M.layer (i j) at hmem
      rw [M.trivial _ hj, Subgroup.mem_bot] at hmem
      exact hmem
    have hxj : X j = 0 := by
      obtain ⟨hl, _⟩ := Bch.diffeomorphism N
      exact hl.injective (hzero.trans (ExpDerivative.exponential N).1.1.symm)
    exact hη (by rw [nestedMap_zero_coord N X j hxj, map_zero])
  calc
    _ ≤ ∑ _j : Fin s, k := Finset.sum_le_sum (fun j _ => hle j)
    _ = s * k := by simp

private def bracketFrequency (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (η : (N.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin (n + 1) => N.Algebra) ℝ :=
  η.compMultilinearMap ((nestedMap n).codRestrict _ (fun X => by
    rw [nestedMap_eq]
    exact (leftNestedBracket N (n + 1) X).property))

private theorem bracketFrequency_apply (N : NilpotentLieGroup.{u,v}) (n : ℕ)
    (η : (N.lowerCentral (n + 1)).toSubmodule →ₗ[ℝ] ℝ) (X : Fin (n + 1) → N.Algebra) :
    bracketFrequency N n η X = η (leftNestedBracket N (n + 1) X) := by
  change η ⟨nestedMap n X, _⟩ = _
  congr 1
  exact Subtype.ext (nestedMap_eq N n X)

/-- Taking the difference of the two bracket evaluations raises the original
filtration weight by at least one in every term of the expansion. -/
theorem pairBracketVanishesAboveWeight {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (i : Fin s → ℕ) (X Y : Fin s → N.Algebra)
    (hi : ∀ j, 0 < i j) (hY : ∀ j, Y j ∈ M.lieLayer (i j))
    (hXY : ∀ j, X j - Y j ∈ M.lieLayer (i j + 1))
    (htop : topCharacterWeight M s η ≤ ∑ j, i j) :
    η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0 := by
  classical
  cases s with
  | zero => simp [leftNestedBracket]
  | succ n =>
    rw [map_sub, sub_eq_zero]
    simp only [← bracketFrequency_apply]
    let T := bracketFrequency N n η
    change T X = T Y
    have hX : X - Y + Y = X := sub_add_cancel X Y
    calc
      T X = T (X - Y + Y) := congrArg T hX.symm
      _ = ∑ J : Finset (Fin (n + 1)), T (J.piecewise (X - Y) Y) := T.map_add_univ _ _
      _ = T Y := by
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro J _ hJ
          let a (j : Fin (n + 1)) := i j + if j ∈ J then 1 else 0
          have ha (j : Fin (n + 1)) : 0 < a j ∧
              J.piecewise (X - Y) Y j ∈ M.lieLayer (a j) := by
            by_cases h : j ∈ J
            · exact ⟨by simp [a, h], by simpa [a, h] using hXY j⟩
            · exact ⟨by simpa [a, h] using hi j, by simpa [a, h] using hY j⟩
          have hlt : ∑ j, i j < ∑ j, a j := by
            obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
            exact Finset.sum_lt_sum (fun j _ => Nat.le_add_right _ _)
              ⟨j, Finset.mem_univ _, by simp [a, hj]⟩
          dsimp only [T]
          rw [bracketFrequency_apply]
          by_contra hne
          have hle : (∑ j, a j) ≤ topCharacterWeight M (n + 1) η :=
            le_csSup (weightSet_bounded M η) ⟨a, _, ha, rfl, hne⟩
          exact (not_lt_of_ge (hle.trans htop)) hlt
        · simp

private theorem weightBracketWitness {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (h : 0 < topCharacterWeight M s η) :
    ∃ (i : Fin s → ℕ) (X : Fin s → N.Algebra),
      (∀ j, 0 < i j ∧ X j ∈ M.lieLayer (i j)) ∧
      topCharacterWeight M s η = ∑ j, i j ∧ η (leftNestedBracket N s X) ≠ 0 := by
  let S := {w : ℕ | ∃ (i : Fin s → ℕ) (X : Fin s → N.Algebra),
    (∀ j, 0 < i j ∧ X j ∈ M.lieLayer (i j)) ∧
      w = ∑ j, i j ∧ η (leftNestedBracket N s X) ≠ 0}
  change sSup S ∈ S
  change 0 < sSup S at h
  have hb : BddAbove S := weightSet_bounded M η
  have hn : S.Nonempty := by
    by_contra! hne
    simp [hne] at h
  exact hn.csSup_mem (Set.finite_Iic _ |>.subset (fun _ hm => hb.choose_spec hm))

/-- The character induced by the pair has a nonzero bracket at the original
class and strictly smaller weight. The layer-lifting hypothesis describes the
quotient filtration, including arbitrary real Lie algebra elements. -/
theorem pairedCharacterWeight {N P R : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (Y : FilteredNilmanifold R k)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) (T : Submodule ℝ R.Algebra) (ξ : T →ₗ[ℝ] ℝ)
    (hs : 2 ≤ s) (hw : s < topCharacterWeight M s η)
    (hcut : R.lowerCentral (s + 1) = ⊥)
    (hS : (S : Set (N.Algebra × N.Algebra)) = pairLayer M 0)
    (hL : ∀ i > 0, ∀ z ∈ Y.lieLayer i, ∃ x : P.Algebra,
      L x = z ∧ (l x).val ∈ pairLayer M i)
    (hT : ∀ (x : P.Algebra), (l x).val.1 ∈ (N.lowerCentral s).toSubmodule →
      (l x).val.2 ∈ (N.lowerCentral s).toSubmodule → L x ∈ T)
    (hξ : ∀ (x : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule) (hz : L x ∈ T),
      (l x).val = (Z₁.val, Z₂.val) → ξ ⟨L x, hz⟩ = η (Z₁ - Z₂)) :
    ∃ hle : (R.lowerCentral s).toSubmodule ≤ T,
      let ηR := ξ.comp (Submodule.inclusion hle)
      ηR ≠ 0 ∧ s ≤ topCharacterWeight Y s ηR ∧
        topCharacterWeight Y s ηR < topCharacterWeight M s η := by
  classical
  have hspos : 0 < s := by omega
  let f₁ := (LieHom.fst (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
    (S.incl.comp l.toLieHom)
  let f₂ := (LieHom.snd (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
    (S.incl.comp l.toLieHom)
  have hpair (X : Fin s → P.Algebra) :
      (l (leftNestedBracket P s X)).val =
        ((leftNestedBracket N s (fun j => f₁ (X j))).val,
          (leftNestedBracket N s (fun j => f₂ (X j))).val) :=
    Prod.ext (nestedMap_lieHom f₁ s X) (nestedMap_lieHom f₂ s X)
  have hZ (X : Fin s → R.Algebra) : ∃ V : Fin s → P.Algebra, ∀ j, L (V j) = X j := by
    have hx (j : Fin s) : X j ∈ Y.lieLayer 1 := by
      change R.exp (X j) ∈ Y.layer 1
      rw [Y.layer_one]
      exact Subgroup.mem_top _
    choose V hV _ using fun j => hL 1 (by decide) (X j) (hx j)
    exact ⟨V, hV⟩
  have hle : (R.lowerCentral s).toSubmodule ≤ T := by
    rw [← Bracket.span R s hspos]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    obtain ⟨V, hV⟩ := hZ X
    have heq := nestedMap_lieHom L s V
    have hfun : (fun j => L (V j)) = X := funext hV
    rw [hfun] at heq
    change (leftNestedBracket R s X : R.Algebra) ∈ T
    rw [← heq]
    exact hT _ ((hpair V).symm ▸ (leftNestedBracket N s (fun j => f₁ (V j))).property)
      ((hpair V).symm ▸ (leftNestedBracket N s (fun j => f₂ (V j))).property)
  refine ⟨hle, ?_⟩
  let ηR := ξ.comp (Submodule.inclusion hle)
  change ηR ≠ 0 ∧ s ≤ topCharacterWeight Y s ηR ∧ _
  have hchar (V : Fin s → P.Algebra) :
      ηR (leftNestedBracket R s (fun j => L (V j))) =
        η (leftNestedBracket N s (fun j => f₁ (V j)) -
          leftNestedBracket N s (fun j => f₂ (V j))) := by
    let Z := leftNestedBracket P s V
    have h := nestedMap_lieHom L s V
    have hz : L Z.val ∈ T := by
      change L (leftNestedBracket P s V : P.Algebra) ∈ T
      rw [h]
      exact hle (leftNestedBracket R s (fun j => L (V j))).property
    exact (congrArg (fun z : T => ξ z) (Subtype.ext h.symm)).trans
      (hξ Z _ _ hz (hpair V))
  have hnonzero : ηR ≠ 0 := by
    obtain ⟨i, X, hi, hsum, hne⟩ := weightBracketWitness M η (by omega)
    have hex : ∃ j, 2 ≤ i j := by
      by_contra! hn
      have he : (∑ j, i j) = s := by
        calc
          _ = ∑ _j : Fin s, 1 := Finset.sum_congr rfl (fun j _ => by
            have := (hi j).1
            have := hn j
            omega)
          _ = s := by simp
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    let Z (j : Fin s) : N.Algebra × N.Algebra := (X j, if j = j₀ then 0 else X j)
    have hmem (j : Fin s) : Z j ∈ S := by
      change Z j ∈ (S : Set (N.Algebra × N.Algebra))
      rw [hS]
      change (Z j).2 ∈ M.lieLayer 1 ∧ (Z j).1 - (Z j).2 ∈ M.lieLayer 2
      constructor
      · change N.exp (Z j).2 ∈ M.layer 1
        rw [M.layer_one]
        exact Subgroup.mem_top _
      · by_cases h : j = j₀
        · subst j
          simp only [Z, ite_eq_left, sub_zero]
          change N.exp (X j₀) ∈ M.layer 2
          exact M.decreasing hj₀ ((hi j₀).2)
        · simp only [Z, ite_eq_right h, sub_self]
          change N.exp 0 ∈ M.layer 2
          rw [(ExpDerivative.exponential N).1.1]
          exact Subgroup.one_mem _
    let V (j : Fin s) := l.symm ⟨Z j, hmem j⟩
    have hV (j : Fin s) : l (V j) = ⟨Z j, hmem j⟩ := l.apply_symm_apply _
    have h₁ : (fun j => f₁ (V j)) = X := by
      funext j
      change (l (V j)).val.1 = X j
      rw [hV]
    have h₂ : f₂ (V j₀) = 0 := by
      change (l (V j₀)).val.2 = 0
      simp [hV, Z]
    have hz := hchar V
    rw [h₁, nestedMap_zero_coord N (fun j => f₂ (V j)) j₀ h₂, sub_zero] at hz
    intro hzero
    exact hne (hz.symm.trans (by simp [hzero]))
  refine ⟨hnonzero, (Bracket.weight Y hspos hcut ηR hnonzero).1, ?_⟩
  apply lt_of_le_of_lt _ (Nat.sub_lt (by omega) (by decide) :
    topCharacterWeight M s η - 1 < topCharacterWeight M s η)
  apply csSup_le
  · exact ⟨_, weightBracketWitness Y ηR (lt_of_lt_of_le hspos
      (Bracket.weight Y hspos hcut ηR hnonzero).1)⟩
  · rintro _ ⟨i, X, hi, rfl, hne⟩
    by_contra! hgt
    choose V hV hVmem using fun j => hL _ (hi j).1 (X j) (hi j).2
    have hf (j : Fin s) : f₂ (V j) ∈ M.lieLayer (i j) ∧
        f₁ (V j) - f₂ (V j) ∈ M.lieLayer (i j + 1) := by
      have h := hVmem j
      change (l (V j)).val.2 ∈ M.lieLayer (max 1 (i j)) ∧
        (l (V j)).val.1 - (l (V j)).val.2 ∈ M.lieLayer (max 1 (i j) + 1) at h
      rwa [max_eq_right (hi j).1] at h
    have hc := hchar V
    rw [funext hV] at hc
    exact hne (hc.trans (pairBracketVanishesAboveWeight M η i _ _ (fun j => (hi j).1)
      (fun j => (hf j).1) (fun j => (hf j).2) (by omega)))

/-- Passage to Lie coordinates in the image filtration of the pair. -/
theorem quotientLayerLift {N P R : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (X : FilteredNilmanifold P k)
    (Y : FilteredNilmanifold R k)
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hq : ∀ x, q (P.exp x) = R.exp (L x))
    (hmap : ∀ i, Y.layer i = (X.layer i).map q)
    (hl : ∀ i z, z ∈ X.lieLayer i ↔ (l z).val ∈ pairLayer M i)
    (i : ℕ) (z : R.Algebra) (hz : z ∈ Y.lieLayer i) :
    ∃ x : P.Algebra, L x = z ∧ (l x).val ∈ pairLayer M i := by
  change R.exp z ∈ Y.layer i at hz
  rw [hmap i] at hz
  obtain ⟨x, hx, heq⟩ := hz
  let v := P.log x
  have hv : P.exp v = x := (Bch.diffeomorphism P).2.1 x
  refine ⟨v, (Bch.diffeomorphism R).1.injective ?_, (hl i v).mp ?_⟩
  · rw [← hq, hv, heq]
  · change P.exp v ∈ X.layer i
    rwa [hv]

/-- Pull the diagonal condition back to the horizontal space. -/
def diagonalHorizontal {N : NilpotentLieGroup.{u,v}}
    (U : Submodule ℝ (HorizontalSpace N × HorizontalSpace N)) :
    Submodule ℝ (HorizontalSpace N) :=
  U.comap (LinearMap.inl ℝ (HorizontalSpace N) (HorizontalSpace N))

/-- The second subspace consists of directions that can be inserted in either
coordinate and are available in the second filtration layer. -/
def offDiagonalHorizontal {N : NilpotentLieGroup.{u,v}}
    (U : Submodule ℝ (HorizontalSpace N × HorizontalSpace N))
    (V₂ : Submodule ℝ (HorizontalSpace N)) : Submodule ℝ (HorizontalSpace N) :=
  diagonalHorizontal U ⊓ V₂ ⊓
    U.comap (LinearMap.inr ℝ (HorizontalSpace N) (HorizontalSpace N))

/-- A single off-diagonal input exposes the original bracket to the paired
character. The other inputs are lifted on the diagonal. -/
theorem mixedBracketVanishes {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (U : Submodule ℝ (HorizontalSpace N × HorizontalSpace N))
    (V₂ : Submodule ℝ (HorizontalSpace N))
    (hV : (V₂ : Set (HorizontalSpace N)) = horizontalLayer M 2)
    (hs : 0 < s) (hcut : N.lowerCentral (s + 1) = ⊥)
    (hU : ∀ X Y : Fin s → N.Algebra,
      (∀ j, (X j, Y j) ∈ pairLayer M 0 ∧
        (horizontalProjection N (Y j), horizontalProjection N (X j - Y j)) ∈ U) →
      η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0)
    (X : Fin s → N.Algebra)
    (hX : ∀ j, horizontalProjection N (X j) ∈ diagonalHorizontal U)
    (t : Fin s) (ht : horizontalProjection N (X t) ∈ offDiagonalHorizontal U V₂) :
    η (leftNestedBracket N s X) = 0 := by
  classical
  have htV : horizontalProjection N (X t) ∈ (V₂ : Set (HorizontalSpace N)) := ht.1.2
  rw [hV] at htV
  obtain ⟨Z, hZ, hZproj⟩ := htV
  let X' (j : Fin s) := if j = t then Z else X j
  let Y (j : Fin s) := if j = t then 0 else X j
  have hproj (j : Fin s) : horizontalProjection N (X' j) = horizontalProjection N (X j) := by
    by_cases hj : j = t
    · subst j
      simpa [X'] using hZproj
    · simp [X', hj]
  have hh := hU X' Y (fun j => by
    constructor
    · change N.exp (Y j) ∈ M.layer 1 ∧ X' j - Y j ∈ M.lieLayer 2
      refine ⟨by rw [M.layer_one]; exact Subgroup.mem_top _, ?_⟩
      by_cases hj : j = t
      · simpa [X', Y, hj] using hZ
      · simp only [X', Y, ite_eq_right hj, sub_self]
        change N.exp 0 ∈ M.layer 2
        rw [(ExpDerivative.exponential N).1.1]
        exact Subgroup.one_mem _
    · by_cases hj : j = t
      · subst j
        have h : (0, horizontalProjection N (X t)) ∈ U := ht.2
        simpa only [X', Y, ite_eq_left, map_zero, sub_zero, hZproj] using h
      · have h : (horizontalProjection N (X j), 0) ∈ U := hX j
        simpa only [X', Y, ite_eq_right hj, sub_self, map_zero] using h)
  rw [nestedMap_zero_coord N Y t (by simp [Y]), sub_zero,
    Bracket.horizontalBracket N s hs hcut X' X hproj] at hh
  exact hh

/-- The horizontal map from the pair records the second entry and the difference. -/
def pairHorizontalProjection (N : NilpotentLieGroup.{u,v}) :
    N.Algebra × N.Algebra →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N :=
  let fst := LinearMap.fst ℝ N.Algebra N.Algebra
  let snd := LinearMap.snd ℝ N.Algebra N.Algebra
  ((horizontalProjection N).comp snd).prod ((horizontalProjection N).comp (fst - snd))

private theorem horizontal_eq_zero {N : NilpotentLieGroup.{u,v}} {x : N.Algebra} :
    horizontalProjection N x = 0 ↔ x ∈ N.lowerCentral 2 :=
  Submodule.Quotient.mk_eq_zero _

/-- The pair's horizontal projection annihilates both the central kernel and
the commutators. It therefore descends to the quotient abelianization. -/
theorem pairHorizontalDescends {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hs : 2 ≤ s) (hL : Function.Surjective L)
    (hker : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η) :
    ∃ Φ : HorizontalSpace R →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N,
      ∀ z, Φ (horizontalProjection R (L z)) = pairHorizontalProjection N (l z).val := by
  let f := (horizontalProjection R).comp L.toLinearMap
  let g := (pairHorizontalProjection N).comp (S.incl.comp l.toLieHom).toLinearMap
  have hf : Function.Surjective f :=
    Submodule.mkQ_surjective _ |>.comp hL
  have gzero (z : P.Algebra)
      (h₁ : (l z).val.1 ∈ N.lowerCentral 2) (h₂ : (l z).val.2 ∈ N.lowerCentral 2) :
      g z = 0 := by
    change (horizontalProjection N (l z).val.2,
      horizontalProjection N ((l z).val.1 - (l z).val.2)) = (0, 0)
    rw [map_sub, horizontal_eq_zero.mpr h₁, horizontal_eq_zero.mpr h₂, sub_zero]
  have gcentral (z : P.Algebra) (hz : L z = 0) : g z = 0 := by
    obtain ⟨a, b, hab, _⟩ := (hker z).mp hz
    have hle : N.lowerCentral s ≤ N.lowerCentral 2 :=
      LieModule.antitone_lowerCentralSeries ℝ N.Algebra N.Algebra (by omega)
    exact gzero z (hab.symm ▸ hle a.property) (hab.symm ▸ hle b.property)
  have glcs (z : P.Algebra) (hz : z ∈ P.lowerCentral 2) : g z = 0 := by
    let f₁ := (LieHom.fst (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
      (S.incl.comp l.toLieHom)
    let f₂ := (LieHom.snd (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
      (S.incl.comp l.toLieHom)
    exact gzero z
      (LieIdeal.map_lowerCentralSeries_le 1 (f := f₁) (LieIdeal.mem_map hz))
      (LieIdeal.map_lowerCentralSeries_le 1 (f := f₂) (LieIdeal.mem_map hz))
  have hfg : LinearMap.ker f ≤ LinearMap.ker g := by
    intro z hz
    have hmem : L z ∈ R.lowerCentral 2 :=
      horizontal_eq_zero.mp (LinearMap.mem_ker.mp hz)
    have hmap : (P.lowerCentral 2).map L = R.lowerCentral 2 :=
      LieIdeal.lowerCentralSeries_map_eq 1 hL
    rw [← hmap] at hmem
    obtain ⟨⟨y, hy⟩, heq⟩ := LieIdeal.mem_map_of_surjective hL hmem
    have hg := gcentral (z - y) (by rw [map_sub, heq, sub_self])
    rw [map_sub, glcs y hy, sub_zero] at hg
    exact LinearMap.mem_ker.mpr hg
  exact ⟨f.liftOfSurjective hf ⟨g, hfg⟩, fun _ =>
    LinearMap.equivOfSurjective_apply hf hfg⟩

/-- The pair-bracket condition passes from the quotient horizontal space to
its image under the two-coordinate projection. -/
theorem projectedBracketVanishes {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    (S : LieSubalgebra ℝ (N.Algebra × N.Algebra)) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) (hL : Function.Surjective L)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (T : Submodule ℝ R.Algebra) (ξ : T →ₗ[ℝ] ℝ)
    (hle : (R.lowerCentral s).toSubmodule ≤ T)
    (hξ : ∀ (x : P.Algebra) (Z₁ Z₂ : (N.lowerCentral s).toSubmodule) (hz : L x ∈ T),
      (l x).val = (Z₁.val, Z₂.val) → ξ ⟨L x, hz⟩ = η (Z₁ - Z₂))
    (hs : 0 < s) (hcut : N.lowerCentral (s + 1) = ⊥)
    (Φ : HorizontalSpace R →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N)
    (hΦ : ∀ z, Φ (horizontalProjection R (L z)) = pairHorizontalProjection N (l z).val)
    (W : Submodule ℝ (HorizontalSpace R))
    (hW : ∀ Z : Fin s → R.Algebra, (∀ j, horizontalProjection R (Z j) ∈ W) →
      ξ (Submodule.inclusion hle (leftNestedBracket R s Z)) = 0)
    (X Y : Fin s → N.Algebra)
    (hXY : ∀ j, pairHorizontalProjection N (X j, Y j) ∈ W.map Φ) :
    η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0 := by
  classical
  have hsurj := (Submodule.mkQ_surjective (R.lowerCentral 2).toSubmodule).comp hL
  have hp (j : Fin s) : ∃ V : P.Algebra, horizontalProjection R (L V) ∈ W ∧
      pairHorizontalProjection N (l V).val = pairHorizontalProjection N (X j, Y j) := by
    obtain ⟨w, hw, hweq⟩ := hXY j
    obtain ⟨V, hV⟩ := hsurj w
    change horizontalProjection R (L V) = w at hV
    exact ⟨V, hV.symm ▸ hw, (hΦ V).symm.trans (hV.symm ▸ hweq)⟩
  choose V hV hVeq using hp
  let f₁ := (LieHom.fst (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
    (S.incl.comp l.toLieHom)
  let f₂ := (LieHom.snd (R := ℝ) (L₁ := N.Algebra) (L₂ := N.Algebra)).comp
    (S.incl.comp l.toLieHom)
  have hy (j : Fin s) : horizontalProjection N (f₂ (V j)) = horizontalProjection N (Y j) :=
    congrArg Prod.fst (hVeq j)
  have hx (j : Fin s) : horizontalProjection N (f₁ (V j)) = horizontalProjection N (X j) := by
    have he : horizontalProjection N (f₁ (V j) - f₂ (V j)) =
        horizontalProjection N (X j - Y j) := congrArg Prod.snd (hVeq j)
    rwa [map_sub, map_sub, hy, sub_left_inj] at he
  rw [← Bracket.horizontalBracket N s hs hcut (fun j => f₁ (V j)) X hx,
    ← Bracket.horizontalBracket N s hs hcut (fun j => f₂ (V j)) Y hy]
  let Z := leftNestedBracket P s V
  have heq : (l Z).val = ((leftNestedBracket N s (fun j => f₁ (V j))).val,
      (leftNestedBracket N s (fun j => f₂ (V j))).val) :=
    Prod.ext (nestedMap_lieHom f₁ s V) (nestedMap_lieHom f₂ s V)
  have hq := nestedMap_lieHom L s V
  have hz : L Z.val ∈ T := by
    change L (leftNestedBracket P s V : P.Algebra) ∈ T
    rw [hq]
    exact hle (leftNestedBracket R s (fun j => L (V j))).property
  calc
    _ = ξ ⟨L Z.val, hz⟩ := (hξ Z _ _ hz heq).symm
    _ = ξ (Submodule.inclusion hle (leftNestedBracket R s (fun j => L (V j)))) :=
      congrArg ξ (Subtype.ext hq)
    _ = 0 := hW _ hV


private theorem index_le {r k : ℕ} (α : MultiIndex r k) (i : Fin r) :
    α.val i ≤ k :=
  (Finset.single_le_sum (f := α.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans α.property

private def differenceExponent {r k : ℕ} (α β : MultiIndex r k) : Exponent r k :=
  fun i => ⟨α.val i - β.val i, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (index_le α i))⟩

private def shiftBinomial {r k : ℕ} (α β : MultiIndex r k) : ℕ :=
  ∏ i, Nat.choose (α.val i) (β.val i)

/-- Coefficients of a scalar equation for the two horizontal coordinates.
The first coordinate contributes the constant. The second coordinate is the
coefficient of the translated polynomial with its untranslated value removed. -/
private def shiftEquation {r k : ℕ} (a b : MultiIndex r k → ℝ)
    (β : MultiIndex r k) (γ : Exponent r k) : ℝ := by
  classical
  exact (if γ = 0 then a β else 0) +
    ∑ α : MultiIndex r k, if α ≠ β ∧ differenceExponent α β = γ then
      (shiftBinomial α β : ℝ) * b α else 0

private theorem shiftBinomial_zero {r k : ℕ} {α β : MultiIndex r k}
    (h : ¬ ∀ i, β.val i ≤ α.val i) : shiftBinomial α β = 0 := by
  classical
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

private theorem shiftEquation_constant {r k : ℕ} (a b : MultiIndex r k → ℝ)
    (β : MultiIndex r k) : shiftEquation a b β 0 = a β := by
  classical
  unfold shiftEquation
  simp only [ite_eq_left, add_eq_left]
  apply Finset.sum_eq_zero
  intro α _
  split
  next h =>
    rw [shiftBinomial_zero, Nat.cast_zero, zero_mul]
    intro hle
    apply h.1
    apply Subtype.ext
    funext i
    have he := congrArg Fin.val (congrFun h.2 i)
    change α.val i - β.val i = 0 at he
    have := hle i
    omega
  next => rfl

private theorem shiftEquation_nonconstant {r k : ℕ} (a b : MultiIndex r k → ℝ)
    (α β : MultiIndex r k) (hne : α ≠ β) (hle : ∀ i, β.val i ≤ α.val i) :
    shiftEquation a b β (differenceExponent α β) = (shiftBinomial α β : ℝ) * b α := by
  classical
  have hγ : differenceExponent α β ≠ 0 := by
    intro he
    apply hne
    apply Subtype.ext
    funext i
    have hh := congrArg Fin.val (congrFun he i)
    change α.val i - β.val i = 0 at hh
    have := hle i
    omega
  unfold shiftEquation
  simp only [ite_eq_right hγ, zero_add]
  rw [Finset.sum_eq_single α]
  · simp [hne]
  · intro α' _ hα'
    split
    next hh =>
      rw [shiftBinomial_zero, Nat.cast_zero, zero_mul]
      intro hh'
      apply hα'
      apply Subtype.ext
      funext i
      have he := congrArg Fin.val (congrFun hh.2 i)
      change α'.val i - β.val i = α.val i - β.val i at he
      have := hle i
      have := hh' i
      omega
    next => rfl
  · simp

private theorem evaluate_shiftEquation {r k : ℕ} (a b : MultiIndex r k → ℝ)
    (β : MultiIndex r k) (h : Fin r → ℤ) :
    evaluate (shiftEquation a b β) h = a β + (translatedCoefficients h b β - b β) := by
  classical
  unfold evaluate shiftEquation
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (0 : Exponent r k)]
  · simp only [ite_eq_left, Pi.zero_apply, Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one]
    rw [Finset.sum_comm]
    unfold translatedCoefficients
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ β)]
    have hdiag : (∏ i, (Nat.choose (β.val i) (β.val i) : ℝ) *
        (h i : ℝ) ^ (β.val i - β.val i)) • b β = b β := by simp
    rw [hdiag, add_sub_cancel_right]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ β)]
    have hzero : (∑ γ : Exponent r k,
        if β ≠ β ∧ differenceExponent β β = γ then
          (shiftBinomial β β : ℝ) * b β * ∏ i, (h i : ℝ) ^ (γ i).val else 0) = 0 := by simp
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro α hα
    have hne := Finset.ne_of_mem_erase hα
    rw [Finset.sum_eq_single (differenceExponent α β)]
    · rw [ite_eq_left ⟨hne, rfl⟩]
      simp only [differenceExponent, shiftBinomial, Nat.cast_prod, smul_eq_mul]
      rw [Finset.prod_mul_distrib]
      ring
    · intro γ _ hγ
      simp [Ne.symm hγ]
    · simp
  · intro γ _ hγ
    simp [hγ]
  · simp

private theorem shiftBinomial_oneStep {r k : ℕ} (α : MultiIndex r k)
    (i : Fin r) (hi : 0 < α.val i) :
    let β : MultiIndex r k :=
      ⟨fun j => α.val j - if j = i then 1 else 0,
        (Finset.sum_le_sum (fun j _ => Nat.sub_le (α.val j) _)).trans α.property⟩
    shiftBinomial α β = α.val i ∧ totalDegree β.val + 1 = totalDegree α.val := by
  classical
  dsimp only
  have hb₁ : α.val i - 1 + 1 = α.val i := by omega
  constructor
  · unfold shiftBinomial
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [ite_eq_left]
    have ho : (∏ j ∈ Finset.univ.erase i,
        Nat.choose (α.val j) (α.val j - if j = i then 1 else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [ho, one_mul, Nat.choose_symm (Nat.succ_le_of_lt hi), Nat.choose_one_right]
  · unfold totalDegree
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ α.val (Finset.mem_univ i)]
    simp only [ite_eq_left]
    rw [add_assoc, hb₁]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]

private theorem weight_differenceExponent {r k : ℕ} (α β : MultiIndex r k)
    (hle : ∀ i, β.val i ≤ α.val i) :
    weight (differenceExponent α β) + totalDegree β.val = totalDegree α.val := by
  simp only [weight, differenceExponent, totalDegree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))

private theorem degree_zero_of_all_zero {r k : ℕ} (α : MultiIndex r k)
    (h : ∀ i, α.val i = 0) : totalDegree α.val = 0 := by
  simp [totalDegree, h]

/-- One scalar equation of the common projected space determines the
untranslated coordinate at every positive order and the difference coordinate
in orders at least two, with uniform losses. -/
theorem separateShiftCoefficients (r k C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n : ℕ), 2 ≤ A → LongEnough A L n →
    ∀ (a b : MultiIndex r k → ℝ) (H : Finset (Fin r → ℤ)),
      (∀ h ∈ H, InBox n h) →
      (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ h ∈ H, ∀ β, 0 < totalDegree β.val →
        Rj A C n (totalDegree β.val)
          (fun _ : Fin 1 => a β + (translatedCoefficients h b β - b β))) →
      (∀ β, 0 < totalDegree β.val → Rj A D n (totalDegree β.val) (fun _ : Fin 1 => a β)) ∧
      ∀ α, 2 ≤ totalDegree α.val → Rj A D n (totalDegree α.val) (fun _ : Fin 1 => b α) := by
  classical
  obtain ⟨G, L, hg⟩ := recurrenceModuloRationals r k C
  let D := max k G + 1
  refine ⟨D, L, ?_⟩
  intro A n hA hn a b H hbox hdense hhit
  have hG := (InvSize.boundsMonotone A G D hA (by dsimp [D]; omega)).2
  have hrec (β : MultiIndex r k) (hβ : 0 < totalDegree β.val) :=
    hg A n (totalDegree β.val) hA hn hβ (shiftEquation a b β) H hbox hdense (fun h hh => by
      simpa only [evaluate_shiftEquation] using hhit h hh β hβ)
  constructor
  · intro β hβ
    obtain ⟨hn', hj, q, z, e, hq, hqbound, he⟩ := hrec β hβ (0 : Exponent r k)
    have hw : weight (0 : Exponent r k) = 0 := by simp [weight]
    simp only [hw, add_zero, shiftEquation_constant] at hj he
    exact ⟨hn', hj, q, z, e, hq, hqbound.trans hG, fun i =>
      ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hG (by positivity))⟩⟩
  · intro α hα
    have hex : ∃ i, 0 < α.val i := by
      by_contra! hh
      have hz := degree_zero_of_all_zero α (fun i => Nat.eq_zero_of_le_zero (hh i))
      omega
    obtain ⟨i, hi⟩ := hex
    let β : MultiIndex r k :=
      ⟨fun j => α.val j - if j = i then 1 else 0,
        (Finset.sum_le_sum (fun j _ => Nat.sub_le (α.val j) _)).trans α.property⟩
    obtain ⟨hbin, hdeg⟩ := shiftBinomial_oneStep α i hi
    change shiftBinomial α β = α.val i at hbin
    change totalDegree β.val + 1 = totalDegree α.val at hdeg
    have hβ : 0 < totalDegree β.val := by omega
    have hne : α ≠ β := by
      intro hh
      rw [hh] at hdeg
      omega
    have hle (j : Fin r) : β.val j ≤ α.val j := Nat.sub_le _ _
    have ht := hrec β hβ (differenceExponent α β)
    rw [shiftEquation_nonconstant a b α β hne hle, hbin,
      add_comm (totalDegree β.val), weight_differenceExponent α β hle] at ht
    obtain ⟨hn', hj, p, z, e, hp, hpbound, he⟩ := ht
    let q := α.val i
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hi
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hi
    have hqbound : (q : ℝ) ≤ Q A k := calc
      _ ≤ (k : ℝ) := Nat.cast_le.mpr (index_le α i)
      _ ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := k)).le
      _ ≤ A ^ k := pow_le_pow_left₀ (by norm_num) hA _
      _ ≤ _ := by unfold Q power; linarith [Real.add_one_le_exp (A ^ k)]
    refine ⟨hn', hj, q * p, z, (fun j => e j / (q : ℝ)), Nat.mul_pos hi hp, ?_, ?_⟩
    · push_cast
      exact (mul_le_mul hqbound hpbound (by positivity) (Real.exp_pos _).le).trans
        (productBound hA k G)
    intro j
    refine ⟨?_, ?_⟩
    · have heq := (he j).1
      change (q : ℝ) * b α = _ at heq
      rw [Nat.cast_mul]
      calc
        b α = ((q : ℝ) * b α) / (q : ℝ) := (mul_div_cancel_left₀ _ hqpos.ne').symm
        _ = _ := by rw [heq, add_div, div_div, mul_comm (p : ℝ) (q : ℝ)]
    · rw [abs_div, abs_of_pos hqpos]
      exact ((div_le_self (abs_nonneg _) hqone).trans (he j).2).trans
        (div_le_div_of_nonneg_right hG (by positivity))


/-- Any surviving character on the subgroup with its smaller higher layers has
weight equal to the class. -/
theorem restrictedCharacterWeight {N R : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (Y : FilteredNilmanifold R k) (J : R.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (W₁ W₂ : Submodule ℝ (HorizontalSpace N))
    (hs : 0 < s) (hcut : R.lowerCentral (s + 1) = ⊥)
    (h₁ : ∀ X, horizontalProjection N (J X) ∈ W₁)
    (h₂ : ∀ i ≥ 2, ∀ X ∈ Y.lieLayer i, horizontalProjection N (J X) ∈ W₂)
    (hMix : ∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W₁) →
      (∃ j, horizontalProjection N (X j) ∈ W₂) → η (leftNestedBracket N s X) = 0) :
    ∃ (K : (R.lowerCentral s).toSubmodule →ₗ[ℝ] (N.lowerCentral s).toSubmodule),
      (∀ X, (K X : N.Algebra) = J X.val) ∧
      (η.comp K ≠ 0 → topCharacterWeight Y s (η.comp K) = s) := by
  have hm : ∀ X ∈ (R.lowerCentral s).toSubmodule,
      J X ∈ (N.lowerCentral s).toSubmodule := fun X hX =>
    LieIdeal.map_lowerCentralSeries_le (s - 1) (f := J) (LieIdeal.mem_map hX)
  let K := J.toLinearMap.restrict hm
  refine ⟨K, (fun _ => rfl), ?_⟩
  intro hne
  have hlo := (Bracket.weight Y hs hcut (η.comp K) hne).1
  apply le_antisymm _ hlo
  obtain ⟨i, X, hi, heq, hdet⟩ := weightBracketWitness Y (η.comp K) (hs.trans_le hlo)
  by_contra! hgt
  have hsome : ∃ j, 2 ≤ i j := by
    by_contra! hall
    have hh : (∑ j, i j) ≤ s := calc
      _ ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => Nat.lt_succ_iff.mp (hall j))
      _ = s := by simp
    omega
  obtain ⟨j, hj⟩ := hsome
  apply hdet
  change η (K (leftNestedBracket R s X)) = 0
  have he : K (leftNestedBracket R s X) = leftNestedBracket N s (fun j => J (X j)) :=
    Subtype.ext (nestedMap_lieHom J s X)
  rw [he]
  exact hMix _ (fun j => h₁ (X j)) ⟨j, h₂ (i j) hj (X j) (hi j).2⟩


open RatNSpec

open private controlled_kernel quotient_forward matrixExponent controlled_section matrix_height_mul
  realMap_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem controlledSubspace_mono {d C D : ℕ} {A : ℝ}
    (hA : 2 ≤ A) (hCD : C ≤ D) {W : Submodule ℝ (Fin d → ℝ)}
    (hW : ControlledSubspace A C W) : ControlledSubspace A D W := by
  obtain ⟨m, B, hd, hm, hB, hl, hspan⟩ := hW
  obtain ⟨hp, hQ⟩ := InvSize.boundsMonotone A C D hA hCD
  exact ⟨m, B, hd.trans hp, hm.trans hp, fun i j => (hB i j).trans hQ, hl, hspan⟩

private theorem controlledCount_mono {n C D : ℕ} {A : ℝ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hn : ControlledCount A C n) : ControlledCount A D n :=
  hn.trans (InvSize.boundsMonotone A C D hA hCD).1

private theorem rj_mono {d C D n j : ℕ} {A : ℝ} {z : Fin d → ℝ}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : Rj A C n j z) : Rj A D n j z := by
  obtain ⟨hn, hj, q, a, e, hq, hqbound, he⟩ := h
  have hQ := (InvSize.boundsMonotone A C D hA hCD).2
  exact ⟨hn, hj, q, a, e, hq, hqbound.trans hQ, fun i =>
    ⟨(he i).1, (he i).2.trans (div_le_div_of_nonneg_right hQ (by positivity))⟩⟩

/-- Small row evaluations give an approximation modulo the actual common
kernel, even for a dependent family of rows. -/
theorem rowKernelApproximation (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n j d : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → 0 < n → 0 < j → ControlledCount A C d →
      ControlledCount A C (Fintype.card ι) →
      ∀ (T : Matrix ι (Fin d) ℚ) (z : Fin d → ℝ),
        (∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) →
        (∀ i, Rj A C n j (fun _ : Fin 1 => realMap T z i)) →
        ControlledSubspace A D (LinearMap.ker (realMap T)) ∧
          RjInQuotient A D n j (LinearMap.ker (realMap T)) z := by
  classical
  obtain ⟨E, hE⟩ := RatN.commonDenominator C
  let F := max C E
  let G := matrixExponent ((F + 3) * 4)
  let J := max ((C + 3) * 7) G
  obtain ⟨K, hK⟩ := RatN.quotientMembership J
  let D := max J K
  refine ⟨D, ?_⟩
  intro A n j d ι _ hA hn hj hd hi T z hT hs
  let eq := Fintype.equivFin ι
  obtain ⟨_, _, q, a, e, hq, hqE, he⟩ := hE A n j (Fintype.card ι) hA hi hn hj
    (fun t => realMap T z (eq.symm t)) (fun t => by
      obtain ⟨_, _, p, b, f, hp, hpC, hf⟩ := hs (eq.symm t)
      exact ⟨p, b 0, f 0, hp, hpC, hf 0⟩)
  have hsmall : Small true A F n j (realMap T z) := by
    have hEF := (InvSize.boundsMonotone A E F hA (le_max_right _ _)).2
    refine ⟨hn, hj, q, a ∘ eq, e ∘ eq, hq, hqE.trans hEF, by simp, ?_⟩
    intro i
    have h := he (eq i)
    simp only [eq.symm_apply_apply] at h
    exact ⟨h.1, h.2.trans (div_le_div_of_nonneg_right hEF (by positivity))⟩
  have hCF := le_max_left C E
  have hCFQ := (InvSize.boundsMonotone A C F hA hCF).2
  obtain ⟨w, hw, hzw⟩ := quotient_forward hA
    (controlledCount_mono hA hCF hi)
    (by simpa using controlledCount_mono hA hCF hd)
    T (fun i t => (hT i t).trans hCFQ) z hsmall
  have hsub : ControlledSubspace A J (LinearMap.ker (realMap T)) :=
    controlledSubspace_mono hA (le_max_left _ _)
      (controlled_kernel hA hi hd T hT)
  have hqj := (hK A n j d hA _ z).2 hsub ⟨w, hw,
    rj_mono hA (le_max_right _ _) ((RatN.smallRj A G n j _).mp hzw)⟩
  obtain ⟨m, S, ⟨hdS, hmS, hS, hsurj, hker⟩, hs⟩ := hqj
  have hKD := le_max_right J K
  exact ⟨controlledSubspace_mono hA (le_max_left _ _) hsub, m, S,
    ⟨controlledCount_mono hA hKD hdS, controlledCount_mono hA hKD hmS,
      fun i t => (hS i t).trans (InvSize.boundsMonotone A K D hA hKD).2, hsurj, hker⟩,
    rj_mono hA hKD hs⟩

private def stackRows {ι κ : Type} {d : ℕ} (T : Matrix ι (Fin d) ℚ)
    (U : Matrix κ (Fin d) ℚ) : Matrix (ι ⊕ κ) (Fin d) ℚ :=
  Sum.elim T U

private theorem controlledCount_three {p q : ℕ} {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hp : ControlledCount A C p) (hq : ControlledCount A C q) :
    ControlledCount A (C + 2) (p + (p + q)) := by
  change (p : ℝ) ≤ A ^ C at hp
  change (q : ℝ) ≤ A ^ C at hq
  change ((p + (p + q) : ℕ) : ℝ) ≤ A ^ (C + 2)
  rw [pow_add, Nat.cast_add, Nat.cast_add]
  have hh : (3 : ℝ) ≤ A ^ 2 := by nlinarith
  have hpow : 0 ≤ A ^ C := by positivity
  calc
    _ ≤ 3 * A ^ C := by linarith
    _ = A ^ C * 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hpow

/-- Stacking the equations for both horizontal slots and the second filtration
layer gives the higher-order subspace and its approximation bounds. -/
theorem separateProjectedRows (r k C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n d t u : ℕ), 2 ≤ A → LongEnough A L n →
    ControlledCount A C d → ControlledCount A C t → ControlledCount A C u →
    ∀ (T U : Matrix (Fin t) (Fin d) ℚ) (V : Matrix (Fin u) (Fin d) ℚ)
      (c : MultiIndex r k → Fin d → ℝ) (H : Finset (Fin r → ℤ)),
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
      (∀ i j, (rationalHeight (U i j) : ℝ) ≤ Q A C) →
      (∀ i j, (rationalHeight (V i j) : ℝ) ≤ Q A C) →
      (∀ h ∈ H, InBox n h) → (n : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ α, 2 ≤ totalDegree α.val → realMap V (c α) = 0) →
      (∀ h ∈ H, ∀ β, 0 < totalDegree β.val → ∀ i,
        Rj A C n (totalDegree β.val) (fun _ : Fin 1 =>
          realMap T (c β) i + realMap U (translatedCoefficients h c β - c β) i)) →
      let W₁ := LinearMap.ker (realMap T)
      let W₂ := W₁ ⊓ LinearMap.ker (realMap U) ⊓ LinearMap.ker (realMap V)
      ControlledSubspace A D W₁ ∧ ControlledSubspace A D W₂ ∧
      (∀ β, 0 < totalDegree β.val → RjInQuotient A D n (totalDegree β.val) W₁ (c β)) ∧
      (∀ α, 2 ≤ totalDegree α.val → RjInQuotient A D n (totalDegree α.val) W₂ (c α)) := by
  classical
  obtain ⟨E, L, hE⟩ := separateShiftCoefficients r k C
  let G := max (C + 2) E
  obtain ⟨D, hD⟩ := rowKernelApproximation G
  refine ⟨D, L, ?_⟩
  intro A n d t u hA hn hd ht hu T U V c H hT hU hV hbox hdense hc hhit
  have hᵣ (i : Fin t) :=
    hE A n hA hn (fun β => realMap T (c β) i) (fun β => realMap U (c β) i)
      H hbox hdense (fun h hh β hβ => by
        have heq : translatedCoefficients h (fun β => realMap U (c β) i) β =
            realMap U (translatedCoefficients h c β) i := by
          simp [translatedCoefficients, map_sum]
        simpa only [heq, map_sub, Pi.sub_apply] using hhit h hh β hβ i)
  let Z := stackRows T (stackRows U V)
  have hCG : C ≤ G := by dsimp [G]; omega
  have hEG : E ≤ G := le_max_right _ _
  have hdG := controlledCount_mono hA hCG hd
  have htG := controlledCount_mono hA hCG ht
  have hcount : ControlledCount A G (Fintype.card (Fin t ⊕ (Fin t ⊕ Fin u))) := by
    simpa using controlledCount_mono hA (le_max_left _ _) (controlledCount_three hA ht hu)
  have heightMono := (InvSize.boundsMonotone A C G hA hCG).2
  have hTG (i : Fin t) (j : Fin d) := (hT i j).trans heightMono
  have hZG (i : Fin t ⊕ (Fin t ⊕ Fin u)) (j : Fin d) :
      (rationalHeight (Z i j) : ℝ) ≤ Q A G := by
    rcases i with i | (i | i)
    · exact hTG i j
    · exact (hU i j).trans heightMono
    · exact (hV i j).trans heightMono
  have hker : LinearMap.ker (realMap Z) =
      LinearMap.ker (realMap T) ⊓ LinearMap.ker (realMap U) ⊓ LinearMap.ker (realMap V) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨⟨funext fun i => congrFun hx (Sum.inl i), ?_⟩, ?_⟩
      · exact funext fun i => congrFun hx (Sum.inr (Sum.inl i))
      · exact funext fun i => congrFun hx (Sum.inr (Sum.inr i))
    · rintro ⟨⟨ha, hb⟩, hv⟩
      funext i
      rcases i with i | (i | i)
      · exact congrFun ha i
      · exact congrFun hb i
      · exact congrFun hv i
  have zeroRj (j : ℕ) (hj : 0 < j) : Rj A G n j (fun _ : Fin 1 => 0) := by
    refine ⟨hn.1, hj, 1, 0, 0, by decide, ?_, fun _ => by
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, add_zero, true_and, abs_zero]
      exact div_nonneg (Real.exp_pos _).le (by positivity)⟩
    exact_mod_cast (Real.one_le_exp (pow_nonneg (by linarith : 0 ≤ A) G))
  have hW₁ := (hD A n 1 d (Fin t) hA hn.1 (by decide) hdG (by simpa using htG)
    T 0 hTG (fun _ => by simpa only [map_zero, Pi.zero_apply] using zeroRj 1 (by decide))).1
  have hW₂ := (hD A n 1 d _ hA hn.1 (by decide) hdG hcount Z 0 hZG
    (fun _ => by simpa only [map_zero, Pi.zero_apply] using zeroRj 1 (by decide))).1
  dsimp only
  rw [← hker]
  refine ⟨hW₁, hW₂, ?_, ?_⟩
  · intro β hβ
    exact (hD A n _ d (Fin t) hA hn.1 hβ hdG (by simpa using htG) T (c β) hTG
      (fun i => rj_mono hA hEG ((hᵣ i).1 β hβ))).2
  · intro α hα
    have hα' : 0 < totalDegree α.val := by omega
    apply (hD A n _ d _ hA hn.1 hα' hdG hcount Z (c α) hZG ?_).2
    intro i
    rcases i with i | (i | i)
    · exact rj_mono hA hEG ((hᵣ i).1 α hα')
    · exact rj_mono hA hEG ((hᵣ i).2 α hα)
    · change Rj A G n (totalDegree α.val) (fun _ : Fin 1 => realMap V (c α) i)
      rw [hc α hα]
      exact zeroRj _ hα'

/-- A linear map descended through a controlled rational surjection has a
controlled rational matrix. The relation is required on all real arguments. -/
theorem rationalDescendedMatrix (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (d m n : ℕ), 2 ≤ A →
      ControlledCount A C d →
      ∀ (T : Matrix (Fin m) (Fin d) ℚ) (U : Matrix (Fin n) (Fin d) ℚ)
        (Φ : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        Function.Surjective (realMap T) →
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
        (∀ i j, (rationalHeight (U i j) : ℝ) ≤ Q A C) →
        (∀ x, Φ (realMap T x) = realMap U x) →
        ∃ V : Matrix (Fin n) (Fin m) ℚ,
          (∀ i j, (rationalHeight (V i j) : ℝ) ≤ Q A D) ∧ realMap V = Φ := by
  let E := (C + 3) * 4
  refine ⟨(E + 3) * 4, ?_⟩
  intro A d m n hA hd T U Φ hsurj hT hU hΦ
  have hCE : C ≤ E := by dsimp [E]; omega
  have hQ := (InvSize.boundsMonotone A C E hA hCE).2
  obtain ⟨S, hS, hTS⟩ := controlled_section hA (by simpa using hd) T hT
  refine ⟨U * S, ?_, ?_⟩
  · exact matrix_height_mul hA (by simpa using controlledCount_mono hA hCE hd)
      U S (fun i j => (hU i j).trans hQ) hS
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [realMap_mul, ← hΦ, hTS]

end


open InvSizeSpec InvPolySpec InvPairSpec InvHeavySpec

noncomputable section
universe u v

open private mem_cube from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem quotientApproximation_mono {d C D n j : ℕ} {A : ℝ}
    {W : Submodule ℝ (Fin d → ℝ)} {x : Fin d → ℝ}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : RjInQuotient A C n j W x) :
    RjInQuotient A D n j W x := by
  obtain ⟨m, T, ⟨hd, hm, hT, hs, hk⟩, h⟩ := h
  exact ⟨m, T, ⟨controlledCount_mono hA hle hd, controlledCount_mono hA hle hm,
    fun i j => (hT i j).trans (InvSize.boundsMonotone A C D hA hle).2, hs, hk⟩,
    rj_mono hA hle h⟩

private theorem horizontalCoordinates_mono {N : NilpotentLieGroup.{u,v}} {k d m C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : ControlledHorizontalCoordinates B A C c) :
    ControlledHorizontalCoordinates B A D c := by
  refine ⟨controlledCount_mono hA hle h.1, controlledCount_mono hA hle h.2.1, ?_⟩
  intro i j
  obtain ⟨q, hq, hbound⟩ := h.2.2 i j
  exact ⟨q, hq, hbound.trans (InvSize.boundsMonotone A C D hA hle).2⟩

private theorem horizontalConclusion_mono {N : NilpotentLieGroup.{u,v}}
    {k r d C D n s : ℕ} {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {p : AdaptedPolynomial M.toFilteredLieGroup r}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : HorizontalConclusion B A C n s p η) :
    HorizontalConclusion B A D n s p η := by
  obtain ⟨W, m, c, hc, hW, happ, hbr⟩ := h
  exact ⟨W, m, c, horizontalCoordinates_mono hA hle hc,
    controlledSubspace_mono hA hle hW,
    fun β hβ => quotientApproximation_mono hA hle (happ β hβ), hbr⟩

private theorem longEnough_mono {A : ℝ} {C D n : ℕ} (hA : 2 ≤ A)
    (hle : C ≤ D) (h : LongEnough A D n) : LongEnough A C n :=
  ⟨h.1, (InvSize.boundsMonotone A C D hA hle).1.trans h.2⟩

private theorem longEnough_subscale {A : ℝ} {C L m n : ℕ} (hA : 2 ≤ A)
    (hn : LongEnough A (max C L + 1) n) (hm : (n : ℝ) / Q A C ≤ m) :
    LongEnough A L m := by
  have hpos : 0 < (n : ℝ) / Q A C := div_pos (Nat.cast_pos.mpr hn.1) (Real.exp_pos _)
  have hmpos : 0 < (m : ℝ) := hpos.trans_le hm
  refine ⟨Nat.cast_pos.mp hmpos, ?_⟩
  have hlog := Real.log_le_log hpos hm
  unfold Q at hlog
  rw [Real.log_div (Nat.cast_ne_zero.mpr hn.1.ne') (Real.exp_ne_zero _)] at hlog
  rw [Real.log_exp] at hlog
  have hpow : power A C + power A L ≤ power A (max C L + 1) := by
    have h₁ := (InvSize.boundsMonotone A C (max C L) hA (le_max_left _ _)).1
    have h₂ := (InvSize.boundsMonotone A L (max C L) hA (le_max_right _ _)).1
    have hnonnegative : 0 ≤ A ^ max C L := by positivity
    unfold power at *
    rw [pow_succ]
    nlinarith
  linarith [hn.2]

private theorem largeMean_mono {A : ℝ} {C D : ℕ} {z : ℂ} (hA : 2 ≤ A)
    (hle : C ≤ D) (h : LargeMean A C z) : LargeMean A D z :=
  (one_div_le_one_div_of_le (Real.exp_pos _) (InvSize.boundsMonotone A C D hA hle).2).trans h

private theorem restrictVerticalFrequency {N : NilpotentLieGroup.{u,v}}
    {k : ℕ} {M : FilteredNilmanifold N k} {S T : Submodule ℝ N.Algebra}
    {F : M.Quotient → ℂ} {ξ : T →ₗ[ℝ] ℝ} (hle : S ≤ T)
    (h : HasVerticalFrequency M ξ F) :
    HasVerticalFrequency M (ξ.comp (Submodule.inclusion hle)) F :=
  ⟨fun z => h.1 (Submodule.inclusion hle z), fun z => h.2.1 (Submodule.inclusion hle z),
    fun z => h.2.2 (Submodule.inclusion hle z)⟩

private theorem map_translatedCoefficients {E G : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid G] [Module ℝ G] {r k : ℕ} (T : E →ₗ[ℝ] G)
    (b : Point r) (c : MultiIndex r k → E) (β : MultiIndex r k) :
    T (translatedCoefficients b c β) = translatedCoefficients b (fun α => T (c α)) β := by
  simp [translatedCoefficients, map_sum]

private def translatedPolynomial {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (b : Point r) : AdaptedPolynomial M.toFilteredLieGroup r where
  coefficient := translatedCoefficients b p.coefficient
  mem_layer β := by
    obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
    rw [← (hL _).1]
    apply (L.layer _).toSubmodule.sum_mem
    intro α _
    by_cases h : ∀ i, β.val i ≤ α.val i
    · apply (L.layer _).smul_mem
      apply L.decreasing (Finset.sum_le_sum (fun i _ => h i))
      change p.coefficient α ∈ (L.layer (totalDegree α.val) : Set N.Algebra)
      rw [(hL _).1]
      exact p.mem_layer α
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]),
        zero_smul]
      exact (L.layer _).zero_mem

private theorem translatedPolynomial_eval {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (b : Point r) (x : Fin r → ℝ) :
    (translatedPolynomial p b).eval x = p.eval (x + realPoint b) :=
  congrArg N.exp (InvPairModel.translated_eval b p.coefficient x)

private def translatedCubeStatement (k r s w C D L : ℕ) : Prop :=
    ∀ (A : ℝ) (n m d : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
      (a : Point r),
      2 ≤ A → LongEnough A L n → 0 < m → m ≤ n → (n : ℝ) / Q A C ≤ m →
      (∀ i, |(a i : ℝ)| ≤ n) →
      ControlledCount A C d → N.lowerCentral (s + 1) = ⊥ →
      B.structureConstantsHeightAtMost (Q A C) →
      η ≠ 0 → topCharacterWeight M s η = w →
      ControlledFrequency B A C η → HasVerticalFrequency M η F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube a m) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      HorizontalConclusion B A D n s p η

/-- Apply one smaller-weight instance on a retained translated cube and
return its coefficient approximations at the original scale and origin. -/
theorem horizontalOnTranslatedCube (k r s w C : ℕ)
    (ih : HorizontalAt.{u,v} k r s w) :
    ∃ D L : ℕ, translatedCubeStatement.{u,v} k r s w C D L := by
  obtain ⟨E, L, h⟩ := ih C
  let G := max C E
  obtain ⟨D, hD⟩ := InvPair.transfer k r G
  refine ⟨max G D, max C L + 1, ?_⟩
  intro A n m d N M B p η F a hA hn hm hmn hd hshift hdB hs hheight hη hw hfreq hvert hF hmean
  let p' := translatedPolynomial p a
  have hm' := longEnough_subscale hA hn hd
  have hmmean : LargeMean A C (mean (cube 0 m) (fun x =>
      F (QuotientGroup.mk (p'.eval (realPoint x))))) := by
    rw [InvPair.mean_cube_translate] at hmean
    convert hmean using 3
    · rename_i x
      have he : realPoint x + realPoint a = realPoint (x + a) := by
        funext i
        simp [realPoint]
      rw [show p'.eval (realPoint x) = _ from translatedPolynomial_eval p a _, he]
  obtain ⟨W, j, c, hc, hW, ha, hb⟩ :=
    h A m d N M B p' η F hA hm' hdB hs hheight hη hw hfreq hvert hF hmmean
  let P := c.toLinearMap.comp (horizontalProjection N)
  have hCG : C ≤ G := le_max_left _ _
  have hEG : E ≤ G := le_max_right _ _
  have hdG : (n : ℝ) / Q A G ≤ (m : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (InvSize.boundsMonotone A C G hA hCG).2).trans hd
  have hr := hD A n m j hA hm hmn hdG a (W.map c.toLinearMap)
    (fun β => P (p.coefficient β)) hshift (fun β hβ => by
      rw [← map_translatedCoefficients]
      exact quotientApproximation_mono hA hEG (ha β hβ))
  have hEmax : E ≤ max G D := hEG.trans (le_max_left _ _)
  exact ⟨W, j, c, horizontalCoordinates_mono hA hEmax hc,
    controlledSubspace_mono hA hEmax hW, fun β hβ =>
      quotientApproximation_mono hA (le_max_right _ _) (hr β hβ), hb⟩

private theorem horizontalOnTranslatedCubes (k r s w C : ℕ)
    (ih : ∀ w' : ℕ, s ≤ w' → w' < w → HorizontalAt.{u,v} k r s w') :
    ∃ D L : ℕ, ∀ w', s ≤ w' → w' < w → translatedCubeStatement.{u,v} k r s w' C D L := by
  classical
  let I := {i : Fin w // s ≤ i.val}
  have h (i : I) := horizontalOnTranslatedCube k r s i.val C (ih _ i.property i.val.isLt)
  choose d l hl using h
  let D := Finset.univ.sup d
  let L := Finset.univ.sup l
  refine ⟨D, L, ?_⟩
  intro w' hlo hhi A n m e N M B p η F a hA hn hm hmn hd ha hcount hs hheight hη hw hfreq hv hF hmean
  let i : I := ⟨⟨w', hhi⟩, hlo⟩
  have hli : l i ≤ L := Finset.le_sup (Finset.mem_univ i)
  have hdi : d i ≤ D := Finset.le_sup (Finset.mem_univ i)
  exact horizontalConclusion_mono hA hdi
    (hl i A n m e N M B p η F a hA (longEnough_mono hA hli hn) hm hmn hd ha hcount hs hheight
      hη hw hfreq hv hF hmean)

private theorem cube_side_le {r n m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {a h : Point r} (ha : cube a m ⊆ overlap n h) (h₀ : ∀ i, 0 ≤ a i) : m ≤ n := by
  let i : Fin r := ⟨0, hr⟩
  have hlast : (fun j => a j + (m : ℤ)) ∈ cube a m := mem_cube.mpr fun j => by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    omega
  have hh := (ha hlast)
  simp only [overlap, box, Fintype.mem_piFinset, Finset.mem_Icc] at hh
  have hle := (hh i).2.trans (min_le_left _ _)
  have := h₀ i
  omega

private theorem height_mono {N : NilpotentLieGroup.{u,v}} {k d C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : B.structureConstantsHeightAtMost (Q A C)) :
    B.structureConstantsHeightAtMost (Q A D) := by
  intro i j l
  obtain ⟨q, hq, hbound⟩ := h i j l
  exact ⟨q, hq, hbound.trans (InvSize.boundsMonotone A C D hA hle).2⟩

private theorem observable_mono {N : NilpotentLieGroup.{u,v}} {k d C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {F : M.Quotient → ℂ} (hA : 2 ≤ A) (hle : C ≤ D)
    (h : ControlledObservable B A C F) : ControlledObservable B A D F := by
  have hb := (InvSize.boundsMonotone A C D hA hle).2
  exact ⟨fun x => (h.1 x).trans hb, fun x y => (h.2 x y).trans
    (mul_le_mul_of_nonneg_right hb (quotientDistance_nonneg B _ _))⟩

private theorem frequency_mono {N : NilpotentLieGroup.{u,v}} {k d C D : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {T : Submodule ℝ N.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : ControlledFrequency B A C ξ) :
    ControlledFrequency B A D ξ := fun z => (h z).trans
      (mul_le_mul_of_nonneg_right (InvSize.boundsMonotone A C D hA hle).2 (norm_nonneg _))


end

open InvSizeSpec InvPolySpec InvPairSpec RatNSpec

noncomputable section

open private controlled_section matrix_height_mul realMap_mul realMap_one small_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private controlled_span from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

private theorem realMap_column {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    realMap T (Pi.single j 1) = fun i => (T i j : ℝ) := by
  funext i
  change ((T.map ((↑) : ℚ → ℝ)).mulVec (Pi.single j 1)) i = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem matrixOfControlledEntries {m n C : ℕ} {A : ℝ}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hf : ∀ i j, RationalEntryHeightAtMost (f (Pi.single j 1) i) (Q A C)) :
    ∃ T : Matrix (Fin m) (Fin n) ℚ,
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) ∧ realMap T = f := by
  classical
  choose a ha hbound using hf
  refine ⟨a, hbound, ?_⟩
  apply LinearMap.ext
  intro x
  have he : (∑ j, x j • (Pi.single j 1 : Fin n → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun v : Fin m → ℝ => x j • v)
    ((realMap_column a j).trans (funext fun i => ha i j))

private theorem mappedSubspace (C : ℕ) : ∃ D : ℕ, ∀ (A : ℝ) (d e : ℕ), 2 ≤ A →
    ControlledCount A C e → ∀ (T : Matrix (Fin e) (Fin d) ℚ)
      (W : Submodule ℝ (Fin d → ℝ)), (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) →
      ControlledSubspace A C W → ControlledSubspace A D (W.map (realMap T)) := by
  let D := (C + 3) * 4
  refine ⟨D, ?_⟩
  intro A d e hA he T W hT hW
  obtain ⟨m, B, hd, hm, hB, hb, hspan⟩ := hW
  have hD : C ≤ D := by dsimp [D]; omega
  have hTB := matrix_height_mul hA (by simpa using hd) T B hT hB
  rw [← hspan, Submodule.map_span, ← Set.range_comp]
  have hcol (j : Fin m) : realMap T (fun i => (B i j : ℝ)) =
      fun i => ((T * B) i j : ℝ) := by
    rw [← realMap_column B, ← realMap_mul, realMap_column]
  change ControlledSubspace A D (Submodule.span ℝ (Set.range fun j : Fin m =>
    realMap T (fun i => (B i j : ℝ))))
  simp only [hcol]
  exact controlled_span (controlledCount_mono hA hD he) (fun j i => (T * B) i j) (fun j i => hTB i j)

private theorem mappedApproximation (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n j d e : ℕ), 2 ≤ A → ControlledCount A C d → ControlledCount A C e →
      ∀ (T : Matrix (Fin e) (Fin d) ℚ) (W : Submodule ℝ (Fin d → ℝ)) (x : Fin d → ℝ),
      (∀ i l, (rationalHeight (T i l) : ℝ) ≤ Q A C) →
      RjInQuotient A C n j W x → ∃ w ∈ W.map (realMap T), Rj A D n j (realMap T x - w) := by
  obtain ⟨E, hE⟩ := RatN.quotientMembership C
  let G := max C E
  obtain ⟨D, hD⟩ := RatN.matrix G
  refine ⟨D, ?_⟩
  intro A n j d e hA hd he T W x hT hx
  obtain ⟨w, hw, happ⟩ := (hE A n j d hA W x).1 hx
  have hCG : C ≤ G := le_max_left _ _
  have hEG : E ≤ G := le_max_right _ _
  refine ⟨realMap T w, ⟨w, hw, rfl⟩, ?_⟩
  rw [← map_sub]
  apply (RatN.smallRj A D n j _).mp
  exact hD A n j (Fin e) (Fin d) hA
    (by simpa using controlledCount_mono hA hCG he)
    (by simpa using controlledCount_mono hA hCG hd) T _ true
    (fun i l => (hT i l).trans (InvSize.boundsMonotone A C G hA hCG).2)
    ((RatN.smallRj A G n j _).mpr (rj_mono hA hEG happ))

/-- A fixed-size system of rational equations for a controlled subspace.
The number of rows is the ambient dimension, even when the rank varies. -/
private theorem fixedWidthEquations (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (d : ℕ) (W : Submodule ℝ (Fin d → ℝ)), 2 ≤ A →
      ControlledSubspace A C W →
      ∃ T : Matrix (Fin d) (Fin d) ℚ,
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A D) ∧ LinearMap.ker (realMap T) = W := by
  classical
  obtain ⟨E, hE⟩ := RatN.quotient C
  let F := (E + 3) * 4
  let G := (F + 3) * 4
  refine ⟨G + 1, ?_⟩
  intro A d W hA hW
  obtain ⟨m, B, hd, hm, hB, hsurj, hker⟩ := (hE A d W hA hW).1
  obtain ⟨S, hS, hBS⟩ := controlled_section hA (by simpa using hd) B hB
  let T := S * B
  have hEF : E ≤ F := by dsimp [F]; omega
  have hG : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A G := by
    exact matrix_height_mul hA (by simpa using controlledCount_mono hA hEF hm) S B hS
      (fun i j => (hB i j).trans (InvSize.boundsMonotone A E F hA hEF).2)
  refine ⟨T, fun i j => (hG i j).trans
    (InvSize.boundsMonotone A G (G + 1) hA (by omega)).2, ?_⟩
  change LinearMap.ker (realMap B) = W at hker
  rw [← hker]
  ext x
  simp only [LinearMap.mem_ker]
  rw [show realMap T x = realMap S (realMap B x) from realMap_mul _ _ _]
  constructor
  · intro hx
    have h := hBS x
    rw [hx, map_zero] at h
    exact h.symm
  · intro hx
    rw [hx, map_zero]


end

open InvPolySpec InvPairSpec

noncomputable section
universe u v

open private idealProjection law_of_lie_eq_zero quotient_cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
open private coefficients_ext from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair

private theorem horizontalLog_mul {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hcut : N.lowerCentral (s + 1) = ⊥) (g h : N.G) :
    horizontalProjection N (N.log (g * h)) =
      horizontalProjection N (N.log g) + horizontalProjection N (N.log h) := by
  let I := N.lowerCentral 2
  change idealProjection I (N.log (g * h)) =
    idealProjection I (N.log g) + idealProjection I (N.log h)
  have hs : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hcut
  rw [Bch.coordinateLaw N s hcut,
    BchPolynomial.naturality s s hs (quotient_cutoff I hs) (idealProjection I)]
  apply law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality (quotient_cutoff I hs)
  rw [← LieHom.map_lie]
  change horizontalProjection N _ = 0
  apply horizontal_eq_zero.mpr
  change ⁅N.log g, N.log h⁆ ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra 1
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

private theorem map_logPolynomial {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {F : FilteredLieGroup N k} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : N.Algebra →ₗ[ℝ] E) (p : AdaptedPolynomial F r) (x : Fin r → ℝ) :
    L (p.logPolynomial x) = ∑ β, monomial β.val x • L (p.coefficient β) := by
  simp [AdaptedPolynomial.logPolynomial, map_sum]

private theorem positiveCoefficients_eq_of_constant {r k d : ℕ}
    (u v : MultiIndex r k → Fin d → ℝ) (a : Fin d → ℝ)
    (he : ∀ x : Fin r → ℝ, (∑ β, monomial β.val x • u β) =
      (∑ β, monomial β.val x • v β) + a)
    (β : MultiIndex r k) (hβ : 0 < totalDegree β.val) :
    u β = v β := by
  classical
  let o : MultiIndex r k := ⟨0, by simp [totalDegree]⟩
  have hne : β ≠ o := fun h => by simp [h, o, totalDegree] at hβ
  let w j := v j + if j = o then a else 0
  have hsum (x : Fin r → ℝ) : (∑ j, monomial j.val x • w j) =
      (∑ j, monomial j.val x • v j) + a := by
    simp only [w, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single o]
    · rw [ite_eq_left rfl]
      have ho : monomial o.val x = 1 := by simp [o, monomial]
      rw [ho, one_smul]
    · intro j _ hj
      simp [hj]
    · simp
  funext i
  have hz := coefficients_ext (fun j => u j i) (fun j => w j i) (fun x => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun ((he x).trans (hsum x).symm) i)
  simpa [w, hne] using congrFun hz β

/-- Positive-order coefficients of the two projected pair coordinates.
The two normalizing factors affect only the constant after abelianization. -/
theorem projectedPairCoefficients {N P R : NilpotentLieGroup.{u,v}}
    {k r d s : ℕ} {M : FilteredNilmanifold N k} {X : FilteredNilmanifold P k}
    {Y : FilteredNilmanifold R k} {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    {U : Subgroup (N.G × N.G)}
    (p : AdaptedPolynomial M.toFilteredLieGroup r) (g : AdaptedPolynomial X.toFilteredLieGroup r)
    (p' : AdaptedPolynomial Y.toFilteredLieGroup r) (b : Point r) (a γ : N.G)
    (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hc : N.lowerCentral (s + 1) = ⊥)
    (hf : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (hq : ∀ z, q (P.exp z) = R.exp (L z))
    (hg : ∀ x, (f (g.eval x)).val = pairTrajectory p b a γ x)
    (hp' : ∀ x, p'.eval x = q (g.eval x))
    (Φ : HorizontalSpace R →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N)
    (hΦ : ∀ z, Φ (horizontalProjection R (L z)) = pairHorizontalProjection N (l z).val)
    (T : HorizontalSpace N × HorizontalSpace N →ₗ[ℝ] (Fin d → ℝ))
    (β : MultiIndex r k) (hβ : 0 < totalDegree β.val) :
    T (Φ (horizontalProjection R (p'.coefficient β))) =
      T (horizontalProjection N (p.coefficient β),
        horizontalProjection N (translatedCoefficients b p.coefficient β - p.coefficient β)) := by
  let π := horizontalProjection N
  let E := T.comp (Φ.comp (horizontalProjection R))
  let v (β : MultiIndex r k) := (π (p.coefficient β),
    π (translatedCoefficients b p.coefficient β - p.coefficient β))
  let z := π (N.log a⁻¹) + π (N.log γ⁻¹)
  apply positiveCoefficients_eq_of_constant (fun j => E (p'.coefficient j)) (fun j => T (v j))
    (T (0, z)) _ β hβ
  intro x
  have hp'log : p'.logPolynomial x = L (g.logPolynomial x) := by
    apply (Bch.diffeomorphism R).1.injective
    exact (hp' x).trans (hq _)
  have hpair : (l (g.logPolynomial x)).val =
      (N.log (pairTrajectory p b a γ x).1, N.log (pairTrajectory p b a γ x).2) := by
    rw [← hg x, AdaptedPolynomial.eval, hf]
    rw [(Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1]
  rw [← map_logPolynomial E p']
  simp only [← map_smul T, ← map_sum]
  change T (Φ (horizontalProjection R (p'.logPolynomial x))) = _
  rw [hp'log, hΦ, hpair, ← map_add]
  have hv : (∑ j, monomial j.val x • v j) =
      (π (p.logPolynomial x), π (p.logPolynomial (x + realPoint b) - p.logPolynomial x)) := by
    apply Prod.ext
    · simpa [v, Prod.fst_sum, Prod.smul_fst] using (map_logPolynomial π p x).symm
    · simp only [v, Prod.snd_sum, Prod.smul_snd, map_sub, smul_sub, Finset.sum_sub_distrib]
      rw [← map_logPolynomial π p x]
      congr 1
      calc
        _ = π (∑ j, monomial j.val x • translatedCoefficients b p.coefficient j) := by
          simp only [map_sum, map_smul]
        _ = _ := congrArg π (InvPairModel.translated_eval b p.coefficient x)
  rw [hv]
  congr 1
  change (π (N.log (pairTrajectory p b a γ x).2),
    π (N.log (pairTrajectory p b a γ x).1 - N.log (pairTrajectory p b a γ x).2)) = _
  apply Prod.ext
  · simp only [Prod.fst_add, add_zero]
    change π (N.log (N.exp (p.logPolynomial x))) = π (p.logPolynomial x)
    rw [(Bch.diffeomorphism N).1]
  · simp only [Prod.snd_add]
    change π (N.log (a⁻¹ * N.exp (p.logPolynomial (x + realPoint b)) * γ⁻¹) -
      N.log (N.exp (p.logPolynomial x))) =
      π (p.logPolynomial (x + realPoint b) - p.logPolynomial x) + z
    rw [map_sub, map_sub, horizontalLog_mul hc, horizontalLog_mul hc,
      (Bch.diffeomorphism N).1, (Bch.diffeomorphism N).1]
    dsimp [z]
    abel


end

noncomputable section
open InvSizeSpec InvPolySpec InvPairSpec InvHeavySpec
universe u v


/-- The dense family of pair conclusions, expressed in the original time
origin. The maps on the pair algebra are recorded for rational coordinates. -/
private def PairCubeConclusion {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (D n s : ℕ) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) : Prop :=
  ∃ (P R : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold R k) (e t : ℕ)
    (BP : Module.Basis (Fin e) ℝ P.Algebra) (BY : AdaptedIntegralBasis Y t)
    (J : P.Algebra →ₗ[ℝ] N.Algebra × N.Algebra)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (ηR : (R.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (Φ : HorizontalSpace R →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N)
    (H : Finset (Point r)),
    ControlledCount A D e ∧ ControlledCount A D t ∧
    Function.Surjective L ∧
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (BP i)).1 j) (Q A D) ∧
      RationalEntryHeightAtMost (B.basis.repr (J (BP i)).2 j) (Q A D)) ∧
    (∀ i j, RationalEntryHeightAtMost (BY.basis.repr (L (BP i)) j) (Q A D)) ∧
    (∀ z, Φ (horizontalProjection R (L z)) = pairHorizontalProjection N (J z)) ∧
    H ⊆ shifts r n ∧ (n : ℝ) ^ r / Q A D ≤ (H.card : ℝ) ∧
    (∀ W : Submodule ℝ (HorizontalSpace R),
      (∀ Z : Fin s → R.Algebra, (∀ j, horizontalProjection R (Z j) ∈ W) →
        ηR (leftNestedBracket R s Z) = 0) →
      ∀ X Y : Fin s → N.Algebra, (∀ j, pairHorizontalProjection N (X j, Y j) ∈ W.map Φ) →
        η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0) ∧
    ∀ h ∈ H, ∃ p' : AdaptedPolynomial Y.toFilteredLieGroup r,
      HorizontalConclusion BY A D n s p' ηR ∧
      ∀ (m : ℕ) (T : HorizontalSpace N × HorizontalSpace N →ₗ[ℝ] (Fin m → ℝ))
        (β : MultiIndex r k), 0 < totalDegree β.val →
        T (Φ (horizontalProjection R (p'.coefficient β))) =
          T (horizontalProjection N (p.coefficient β),
            horizontalProjection N (translatedCoefficients h p.coefficient β - p.coefficient β))

private theorem pairedInductionOnCubes (k r s w C : ℕ) (hr : 0 < r) (hs : 2 ≤ s)
    (hw : s < w)
    (ih : ∀ w' : ℕ, s ≤ w' → w' < w → HorizontalAt.{u,v} k r s w') :
    ∃ D L : ℕ, ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
      η ≠ 0 → topCharacterWeight M s η = w →
      ControlledFrequency B A C η → HasVerticalFrequency M η F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      PairCubeConclusion B A D n s p η := by
  obtain ⟨E, L₀, hsel⟩ := InvPair.selection r C
  obtain ⟨G, hgeo⟩ := InvPair.geometry.{u,v} k r C
  let C' := max E G
  obtain ⟨D₀, L₁, hI⟩ := horizontalOnTranslatedCubes k r s w C' ih
  let D := max C' D₀
  refine ⟨D, max L₀ L₁, ?_⟩
  intro A n d N M B p η F hA hn hd hcut hstr h₀ hp hη hwt hfq hv hF hmean
  let Fp (x : Point r) := F (QuotientGroup.mk (p.eval (realPoint x)))
  obtain ⟨H, m, hH, hdense, hm, hmn, hh⟩ :=
    hsel A n hA (longEnough_mono hA (le_max_left _ _) hn) Fp (fun x _ => hF.1 _) hmean
  obtain ⟨S, U, P, R, X, Y, e, t, BP, BY, f, l, q, L, T, ξ,
    hS, _, _, _, _, hLs, _, hcutR, he, ht, _, hstrR, hJ, hL, hexp, hq, hker, _, _, hLay,
    hpairLay, hT, hξ, hfreq, hgeoTraj⟩ :=
    hgeo A N d s M B hA hd hs hcut hstr p η F h₀ hp hη hfq hv hF
  have hEa : E ≤ C' := le_max_left _ _
  have hGa : G ≤ C' := le_max_right _ _
  have hCD : C' ≤ D := le_max_left _ _
  have hD₀D : D₀ ≤ D := le_max_right _ _
  obtain ⟨hle, hηR, hlow, hhigh⟩ := pairedCharacterWeight M Y η S l L T ξ hs
    (by simpa [hwt] using hw) hcutR hS
    (fun i _ z hz => quotientLayerLift M X Y S l q L hq hLay hpairLay i z hz)
    (fun x h₁ h₂ => by
      change L x ∈ (T : Set R.Algebra)
      rw [hT]
      exact ⟨x, h₁, h₂, rfl⟩) hξ
  let ηR := ξ.comp (Submodule.inclusion hle)
  obtain ⟨Φ, hΦ⟩ := pairHorizontalDescends S l L η hs hLs hker
  let J := (S.incl.comp l.toLieHom).toLinearMap
  have hQD := (InvSize.boundsMonotone A E D hA (hEa.trans hCD)).2
  have hdenseD := (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ r)
    (Real.exp_pos _) hQD).trans hdense
  have hGQ := (InvSize.boundsMonotone A G D hA (hGa.trans hCD)).2
  have hJ' (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (J (BP.basis i)).1 j) (Q A D) ∧
      RationalEntryHeightAtMost (B.basis.repr (J (BP.basis i)).2 j) (Q A D) := by
    obtain ⟨⟨a, ha, haB⟩, ⟨b, hb, hbB⟩⟩ := hJ i j
    exact ⟨⟨a, ha, haB.trans hGQ⟩, ⟨b, hb, hbB.trans hGQ⟩⟩
  have hL' (i : Fin e) (j : Fin t) :
      RationalEntryHeightAtMost (BY.basis.repr (L (BP.basis i)) j) (Q A D) := by
    obtain ⟨a, ha, haB⟩ := hL i j
    exact ⟨a, ha, haB.trans hGQ⟩
  refine ⟨P, R, Y, e, t, BP.basis, BY, J, L, ηR, Φ, H,
    controlledCount_mono hA (hGa.trans hCD) he, controlledCount_mono hA (hGa.trans hCD) ht,
    hLs, hJ', hL', hΦ, hH, hdenseD, ?_, ?_⟩
  · intro W hW X₁ X₂ hX
    exact projectedBracketVanishes S l L hLs η T ξ hle hξ (by omega) hcut Φ hΦ W hW X₁ X₂ hX
  · intro h hhH
    obtain ⟨a, hsub, has, hmeanC⟩ := (hh h hhH).2
    obtain ⟨u, γ, g, Fh, _, hγ, _, _, _, _, hg, ⟨p', hp'⟩, hvh, hFh, heval⟩ := hgeoTraj h
    let wR := topCharacterWeight Y s ηR
    have hhi : wR < w := hhigh.trans_le hwt.le
    have hlo : s ≤ wR := hlow
    have hmean' : LargeMean A E (mean (cube a m) (fun x => Fh (QuotientGroup.mk (p'.eval (realPoint x))))) := by
      rw [show (fun x => Fh (QuotientGroup.mk (p'.eval (realPoint x)))) =
        (fun x => Fh (QuotientGroup.mk (q (g.eval (realPoint x))))) from by simp only [hp']]
      rw [InvPair.mean_pair_eq_correlation p F h u γ hγ f q g Fh hg heval]
      exact hmeanC
    have hm' : (n : ℝ) / Q A C' ≤ (m : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
        (InvSize.boundsMonotone A E C' hA hEa).2).trans hmn
    have ha' (i : Fin r) : |(a i : ℝ)| ≤ (n : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast (has i).1)]
      exact_mod_cast (has i).2
    have hηfreq : ControlledFrequency BY A G ηR :=
      fun z => hfreq (Submodule.inclusion hle z)
    have hcon := hI wR hlo hhi A n m t R Y BY p' ηR Fh a hA
      (longEnough_mono hA (le_max_right _ _) hn) hm
      (cube_side_le hr hm hsub (fun i => (has i).1)) hm' ha'
      (controlledCount_mono hA hGa ht) hcutR (height_mono hA hGa hstrR)
      hηR rfl (frequency_mono hA hGa hηfreq) (restrictVerticalFrequency hle hvh)
      (observable_mono hA hGa hFh) (largeMean_mono hA hEa hmean')
    refine ⟨p', horizontalConclusion_mono hA hD₀D hcon, ?_⟩
    intro m₀ T₀ β hβ
    exact projectedPairCoefficients p g p' h u γ f l q L hcut hexp hq hg
      (fun x => congrFun hp' x) Φ hΦ T₀ β hβ

open RatNSpec
open private matrix_height_mul realMap_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private def pairCoordinates {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin d → ℝ)) :
    (HorizontalSpace N × HorizontalSpace N) ≃ₗ[ℝ] (Fin (d + d) → ℝ) :=
  (c.prodCongr c).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ).symm.trans
      (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) finSumFinEquiv))

@[simp] private theorem pairCoordinates_left {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin d → ℝ)) (x y : HorizontalSpace N) (i : Fin d) :
    pairCoordinates c (x, y) (Fin.castAdd d i) = c x i := by
  simp [pairCoordinates, LinearEquiv.piCongrLeft']

@[simp] private theorem pairCoordinates_right {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin d → ℝ)) (x y : HorizontalSpace N) (i : Fin d) :
    pairCoordinates c (x, y) (Fin.natAdd d i) = c y i := by
  change (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ).symm
    (c x, c y) (finSumFinEquiv.symm (Fin.natAdd d i)) = c y i
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

open private RatN.q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem entry_mono {x A : ℝ} {C D : ℕ} (hA : 2 ≤ A) (hCD : C ≤ D)
    (hx : RationalEntryHeightAtMost x (Q A C)) : RationalEntryHeightAtMost x (Q A D) := by
  obtain ⟨q, hq, hb⟩ := hx
  exact ⟨q, hq, hb.trans (InvSize.boundsMonotone A C D hA hCD).2⟩

private theorem entry_sub {x y A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hx : RationalEntryHeightAtMost x (Q A C)) (hy : RationalEntryHeightAtMost y (Q A C)) :
    RationalEntryHeightAtMost (x - y) (Q A (C + 2)) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  refine ⟨a-b, by push_cast; rfl, ?_⟩
  have h := (RationalOps.arithmetic a b).2.2.1
  change (rationalHeight (a-b) : ℝ) ≤ Q A (C + 2)
  have hbase : (2 : ℝ) ≤ Q A C := by
    have hC := (InvSize.boundsMonotone A 0 C hA (Nat.zero_le C)).2
    have h0 : (2 : ℝ) ≤ Q A 0 := by
      simp only [Q, power, pow_zero]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h0.trans hC
  calc
    _ ≤ 2 * (rationalHeight a : ℝ) * (rationalHeight b : ℝ) := by
      have hh : RationalOpsSpec.height (a-b) ≤
          2 * RationalOpsSpec.height a * RationalOpsSpec.height b := by
        simpa only [Nat.mul_assoc] using h
      exact_mod_cast hh
    _ ≤ Q A C * Q A C * Q A C := by gcongr
    _ ≤ Q A (C + 1) * Q A (C + 1) := by
      exact mul_le_mul (by simpa using productBound hA C C)
        (InvSize.boundsMonotone A C (C + 1) hA (by omega)).2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by simpa [Nat.add_assoc] using productBound hA (C+1) (C+1)

open private unit_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket in
private theorem rationalMatrixInBasis {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d e C : ℕ} {A : ℝ} (B : Module.Basis (Fin d) ℝ E)
    (f : E →ₗ[ℝ] (Fin e → ℝ))
    (hf : ∀ i j, RationalEntryHeightAtMost (f (B j) i) (Q A C)) :
    ∃ T : Matrix (Fin e) (Fin d) ℚ,
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) ∧
        ∀ z, realMap T (B.equivFun z) = f z := by
  let L := f.comp B.equivFun.symm.toLinearMap
  have hL (i : Fin e) (j : Fin d) : RationalEntryHeightAtMost (L (Pi.single j 1) i) (Q A C) := by
    have hs : B.equivFun (B j) = Pi.single j 1 := by
      ext t
      simp [Pi.single_apply, eq_comm]
    change RationalEntryHeightAtMost (f (B.equivFun.symm (Pi.single j 1)) i) _
    rw [← hs, LinearEquiv.symm_apply_apply]
    exact hf i j
  obtain ⟨T, hT, hTL⟩ := matrixOfControlledEntries L hL
  exact ⟨T, hT, fun z => by rw [hTL]; simp [L]⟩


private theorem doubledCount {d C : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) : ControlledCount A (C + 2) (d + d) := by
  simpa using controlledCount_three hA hd
    (show ControlledCount A C 0 from by simpa [ControlledCount, power] using pow_nonneg (by linarith : 0 ≤ A) C)

private theorem pairDescendedMatrix (C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N P R : NilpotentLieGroup.{u,v}) (k d e t m b : ℕ)
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (Y : FilteredNilmanifold R k) (BY : AdaptedIntegralBasis Y t)
      (BP : Module.Basis (Fin e) ℝ P.Algebra)
      (J : P.Algebra →ₗ[ℝ] N.Algebra × N.Algebra)
      (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
      (Φ : HorizontalSpace R →ₗ[ℝ] HorizontalSpace N × HorizontalSpace N)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
      (cR : HorizontalSpace R ≃ₗ[ℝ] (Fin b → ℝ)),
      2 ≤ A → ControlledCount A C e → Function.Surjective L →
      ControlledHorizontalCoordinates B A C c → ControlledHorizontalCoordinates BY A C cR →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (BP i)).1 j) (Q A C) ∧
        RationalEntryHeightAtMost (B.basis.repr (J (BP i)).2 j) (Q A C)) →
      (∀ i j, RationalEntryHeightAtMost (BY.basis.repr (L (BP i)) j) (Q A C)) →
      (∀ z, Φ (horizontalProjection R (L z)) = pairHorizontalProjection N (J z)) →
      ∃ T : Matrix (Fin (m+m)) (Fin b) ℚ,
        (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A D) ∧
        ∀ x, realMap T (cR x) = pairCoordinates c (Φ x) := by
  let E := (C + 3) * 4
  obtain ⟨D, hD⟩ := rationalDescendedMatrix (E + 2)
  refine ⟨D, ?_⟩
  intro A N P R k d e t m b M B Y BY BP J L Φ c cR hA he hLs hc hcR hJ hL hΦ
  let A₀ := c.toLinearMap.comp (horizontalProjection N)
  let A₁ := cR.toLinearMap.comp (horizontalProjection R)
  let J₁ := (LinearMap.fst ℝ N.Algebra N.Algebra).comp J
  let J₂ := (LinearMap.snd ℝ N.Algebra N.Algebra).comp J
  obtain ⟨B₀, hB₀, eB₀⟩ := rationalMatrixInBasis B.basis A₀ hc.2.2
  obtain ⟨B₁, hB₁, eB₁⟩ := rationalMatrixInBasis BY.basis A₁ hcR.2.2
  obtain ⟨U₁, hU₁, eU₁⟩ := rationalMatrixInBasis BP (B.basis.equivFun.toLinearMap.comp J₁)
    (fun i j => (hJ j i).1)
  obtain ⟨U₂, hU₂, eU₂⟩ := rationalMatrixInBasis BP (B.basis.equivFun.toLinearMap.comp J₂)
    (fun i j => (hJ j i).2)
  obtain ⟨L₀, hL₀, eL₀⟩ := rationalMatrixInBasis BP (BY.basis.equivFun.toLinearMap.comp L.toLinearMap)
    (fun i j => hL j i)
  let V := B₁ * L₀
  have hV := matrix_height_mul hA (by simpa using hcR.1) B₁ L₀ hB₁ hL₀
  have eV (z : P.Algebra) : realMap V (BP.equivFun z) = A₁ (L z) := by
    rw [show V = B₁ * L₀ from rfl, realMap_mul, eL₀]
    exact eB₁ (L z)
  let U := (pairCoordinates c).toLinearMap.comp ((pairHorizontalProjection N).comp J)
  have he₀ (i : Fin m) (j : Fin e) : RationalEntryHeightAtMost (A₀ (J₁ (BP j)) i) (Q A E) := by
    use (B₀ * U₁) i j
    refine ⟨?_, matrix_height_mul hA (by simpa using hc.1) B₀ U₁ hB₀ hU₁ i j⟩
    have hr := realMap_column (B₀*U₁) j
    have hr' : BP.equivFun (BP j) = Pi.single j 1 := by
      ext a
      simp [Pi.single_apply, eq_comm]
    rw [← hr', realMap_mul, eU₁] at hr
    exact (congrFun ((eB₀ (J₁ (BP j))).symm.trans hr) i).symm
  have he₁ (i : Fin m) (j : Fin e) : RationalEntryHeightAtMost (A₀ (J₂ (BP j)) i) (Q A E) := by
    use (B₀ * U₂) i j
    refine ⟨?_, matrix_height_mul hA (by simpa using hc.1) B₀ U₂ hB₀ hU₂ i j⟩
    have hr := realMap_column (B₀*U₂) j
    have hr' : BP.equivFun (BP j) = Pi.single j 1 := by
      ext a
      simp [Pi.single_apply, eq_comm]
    rw [← hr', realMap_mul, eU₂] at hr
    exact (congrFun ((eB₀ (J₂ (BP j))).symm.trans hr) i).symm
  have hU (i : Fin (m+m)) (j : Fin e) : RationalEntryHeightAtMost (U (BP j) i) (Q A (E+2)) := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · rw [finSumFinEquiv_apply_left]
      change RationalEntryHeightAtMost (pairCoordinates c
        (horizontalProjection N (J₂ (BP j)), horizontalProjection N (J₁ (BP j) - J₂ (BP j)))
        (Fin.castAdd m i)) _
      rw [pairCoordinates_left]
      exact entry_mono hA (by omega) (he₁ i j)
    · rw [finSumFinEquiv_apply_right]
      change RationalEntryHeightAtMost (pairCoordinates c
        (horizontalProjection N (J₂ (BP j)), horizontalProjection N (J₁ (BP j) - J₂ (BP j)))
        (Fin.natAdd m i)) _
      rw [pairCoordinates_right]
      change RationalEntryHeightAtMost (A₀ (J₁ (BP j) - J₂ (BP j)) i) _
      rw [map_sub, Pi.sub_apply]
      exact entry_sub hA (he₀ i j) (he₁ i j)
  obtain ⟨U₀, hU₀, eU₀⟩ := rationalMatrixInBasis BP U hU
  let Ψ := (pairCoordinates c).toLinearMap.comp (Φ.comp cR.symm.toLinearMap)
  have hsurj : Function.Surjective (realMap V) := by
    intro y
    obtain ⟨z, hz⟩ := (Submodule.mkQ_surjective (R.lowerCentral 2).toSubmodule)
      (cR.symm y)
    obtain ⟨x, rfl⟩ := hLs z
    refine ⟨BP.equivFun x, ?_⟩
    rw [eV]
    change cR (horizontalProjection R (L x)) = y
    exact (congrArg cR hz).trans (cR.apply_symm_apply y)
  have hΨ (x : Fin e → ℝ) : Ψ (realMap V x) = realMap U₀ x := by
    obtain ⟨z, rfl⟩ := BP.equivFun.surjective x
    rw [eV, eU₀]
    change pairCoordinates c (Φ (cR.symm (cR (horizontalProjection R (L z))))) =
      pairCoordinates c (pairHorizontalProjection N (J z))
    rw [LinearEquiv.symm_apply_apply, hΦ]
  obtain ⟨T, hT, eT⟩ := hD A e b (m+m) hA (controlledCount_mono hA (by dsimp [E]; omega) he)
    V U₀ Ψ hsurj (fun i j => (hV i j).trans (InvSize.boundsMonotone A E (E+2) hA (by omega)).2)
    hU₀ hΨ
  exact ⟨T, hT, fun x => by rw [eT]; simp [Ψ]⟩


private theorem commonRowsOnShifts (C r : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n d : ℕ), 2 ≤ A → 0 < n → ControlledCount A C d →
      ∀ (H : Finset (Point r)) (P : Point r → Matrix (Fin d) (Fin d) ℚ → Prop),
        (n : ℝ)^r / Q A C ≤ (H.card : ℝ) →
        (∀ h ∈ H, ∃ T, (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) ∧ P h T) →
        ∃ (T : Matrix (Fin d) (Fin d) ℚ) (H' : Finset (Point r)),
          H' ⊆ H ∧ (n : ℝ)^r / Q A D ≤ (H'.card : ℝ) ∧
          (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C) ∧ ∀ h ∈ H', P h T := by
  classical
  obtain ⟨D, hD⟩ := InvPair.commonRationalChoices r (C+C)
  refine ⟨D, ?_⟩
  intro A n d hA hn hd H P hH hh
  have hcount : ControlledCount A (C+C) (Fintype.card (Fin d × Fin d)) := by
    change (Fintype.card (Fin d × Fin d) : ℝ) ≤ A ^ (C+C)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
    exact mul_le_mul hd hd (by positivity) (by positivity)
  let f (h : Point r) : Matrix (Fin d) (Fin d) ℚ :=
    if hH : h ∈ H then Classical.choose (hh h hH) else 0
  have hf (h : Point r) (i j : Fin d) : (rationalHeight (f h i j) : ℝ) ≤ Q A C := by
    by_cases hH : h ∈ H
    · simpa only [f, dite_eq_left hH] using (Classical.choose_spec (hh h hH)).1 i j
    · simp only [f, dite_eq_right hH, Matrix.zero_apply]
      simpa [rationalHeight, InvSizeSpec.rationalHeight] using RatN.q_one_le hA C
  have hfP (h : Point r) (hH : h ∈ H) : P h (f h) := by
    simpa only [f, dite_eq_left hH] using (Classical.choose_spec (hh h hH)).2
  have hQ := (InvSize.boundsMonotone A C (C+C) hA (by omega)).2
  let g (h : Point r) :
      {b : Fin d × Fin d → ℚ // ∀ i, (rationalHeight (b i) : ℝ) ≤ Q A (C+C)} :=
    ⟨fun j => f h j.1 j.2, fun j => (hf h j.1 j.2).trans hQ⟩
  have hH' := (div_le_div_of_nonneg_left (show 0 ≤ (n : ℝ)^r by positivity)
    (Real.exp_pos _) hQ).trans hH
  obtain ⟨b, hb⟩ := hD A n (Fin d × Fin d) hA hn hcount H g hH'
  let H' := H.filter (fun h => g h = b)
  have hpos : 0 < (H'.card : ℝ) :=
    (div_pos (pow_pos (Nat.cast_pos.mpr hn) _) (Real.exp_pos _)).trans_le hb
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by exact_mod_cast hpos : 0 < H'.card)
  refine ⟨f h₀, H', Finset.filter_subset _ _, hb, hf h₀, ?_⟩
  intro h hH
  obtain ⟨hh, rh⟩ := Finset.mem_filter.mp hH
  have eq : f h = f h₀ := by
    funext i j
    exact congrFun (congrArg Subtype.val (rh.trans (Finset.mem_filter.mp hh₀).2.symm)) (i, j)
  rw [← eq]
  exact hfP h hh

private theorem rj_coordinate {A : ℝ} {C n j d : ℕ} {x : Fin d → ℝ}
    (h : Rj A C n j x) (i : Fin d) :
    Rj A C n j (fun _ : Fin 1 => x i) := by
  obtain ⟨hn, hj, q, a, e, hq, hqA, he⟩ := h
  exact ⟨hn, hj, q, fun _ => a i, fun _ => e i, hq, hqA, fun _ => he i⟩

private def blockLeft {m t : ℕ} (T : Matrix (Fin t) (Fin (m+m)) ℚ) :
    Matrix (Fin t) (Fin m) ℚ := fun i j => T i (Fin.castAdd m j)

private def blockRight {m t : ℕ} (T : Matrix (Fin t) (Fin (m+m)) ℚ) :
    Matrix (Fin t) (Fin m) ℚ := fun i j => T i (Fin.natAdd m j)

private theorem evaluatePairRows {N : NilpotentLieGroup.{u,v}} {m t : ℕ}
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
    (T : Matrix (Fin t) (Fin (m+m)) ℚ) (x y : HorizontalSpace N) (i : Fin t) :
    realMap T (pairCoordinates c (x,y)) i =
      realMap (blockLeft T) (c x) i + realMap (blockRight T) (c y) i := by
  simp only [realMap, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply]
  rw [Fin.sum_univ_add]
  have hh := pairCoordinates_right c x y
  simp only [Fin.natAdd_eq_addNat] at hh
  simp [blockLeft, blockRight, hh]

private def PairRowConclusion {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k}
    (A : ℝ) (D n s : ℕ) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) {m : ℕ}
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∃ (T : Matrix (Fin (m+m)) (Fin (m+m)) ℚ) (H : Finset (Point r)),
    (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A D) ∧
    H ⊆ shifts r n ∧ (n : ℝ)^r / Q A D ≤ (H.card : ℝ) ∧
    (∀ X Y : Fin s → N.Algebra,
      (∀ j, realMap T (pairCoordinates c (horizontalProjection N (Y j),
        horizontalProjection N (X j - Y j))) = 0) →
      η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0) ∧
    ∀ h ∈ H, ∀ β : MultiIndex r k, 0 < totalDegree β.val →
      Rj A D n (totalDegree β.val) (realMap T (pairCoordinates c
        (horizontalProjection N (p.coefficient β),
         horizontalProjection N (translatedCoefficients h p.coefficient β - p.coefficient β))))

private theorem commonProjectedRows (k r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n d s m : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
      2 ≤ A → 0 < n → ControlledHorizontalCoordinates B A C c →
      PairCubeConclusion B A C n s p η → PairRowConclusion A D n s p η c := by
  classical
  obtain ⟨E, hE⟩ := pairDescendedMatrix.{u,v} C
  let C₁ := max (C+2) E
  obtain ⟨F, hF⟩ := mappedSubspace C₁
  obtain ⟨G, hG⟩ := mappedApproximation C₁
  obtain ⟨K, hK⟩ := fixedWidthEquations F
  let C₂ := max C₁ (max K G)
  obtain ⟨U, hU⟩ := RatN.matrix C₂
  let C₃ := max C₂ U
  have hC : C ≤ C₁ := by dsimp [C₁]; omega
  have hC₁ : C₁ ≤ C₂ := le_max_left _ _
  have hC₂ : C₂ ≤ C₃ := le_max_left _ _
  obtain ⟨D, hD⟩ := commonRowsOnShifts C₃ r
  let D₁ := max C₃ D
  refine ⟨D₁, ?_⟩
  intro A n d s m N M B p η c hA hn hc hp
  obtain ⟨P, R, Y, e, t, BP, BY, J, L, ηR, Φ, H, he, ht, hLs, hJ, hL, hΦ, hH, hdense, hbr, Hshift⟩ := hp
  have hm : ControlledCount A C₁ (m+m) :=
    controlledCount_mono hA (le_max_left _ _) (doubledCount hA hc.2.1)
  let pc := (pairCoordinates c).toLinearMap
  have hh (h : Point r) (hhH : h ∈ H) : ∃ T : Matrix (Fin (m+m)) (Fin (m+m)) ℚ,
      (∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C₃) ∧
      (∀ X Y : Fin s → N.Algebra,
        (∀ j, realMap T (pc (horizontalProjection N (Y j),
          horizontalProjection N (X j-Y j))) = 0) →
        η (leftNestedBracket N s X - leftNestedBracket N s Y) = 0) ∧
      ∀ β : MultiIndex r k, 0 < totalDegree β.val →
        Rj A C₃ n (totalDegree β.val) (realMap T (pc
          (horizontalProjection N (p.coefficient β),
           horizontalProjection N (translatedCoefficients h p.coefficient β - p.coefficient β)))) := by
    obtain ⟨p', ⟨W, b, cR, hcR, hW, hnear, hbrW⟩, heq⟩ := Hshift h hhH
    obtain ⟨V, hV, eV⟩ :=
      hE A N P R k d e t m b M B Y BY BP J L Φ c cR hA he hLs hc hcR hJ hL hΦ
    let Z := W.map Φ
    have hmapZ : (W.map cR.toLinearMap).map (realMap V) = Z.map pc := by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      apply LinearMap.ext
      exact eV
    have hE₁ : E ≤ C₁ := le_max_right _ _
    have hV₁ (i : Fin (m+m)) (j : Fin b) := (hV i j).trans (InvSize.boundsMonotone A E C₁ hA hE₁).2
    have hzc := hF A b (m+m) hA hm V (W.map cR.toLinearMap) hV₁
      (controlledSubspace_mono hA hC hW)
    rw [hmapZ] at hzc
    obtain ⟨T, hT, hTZ⟩ := hK A (m+m) (Z.map pc) hA hzc
    have hK₂ : K ≤ C₂ := (le_max_left K G).trans (le_max_right _ _)
    refine ⟨T, fun i j => (hT i j).trans (InvSize.boundsMonotone A K C₃ hA (hK₂.trans hC₂)).2,
      ?_, ?_⟩
    · intro X Y hXY
      apply hbr W hbrW X Y
      intro j
      have hh : pc (horizontalProjection N (Y j), horizontalProjection N (X j - Y j)) ∈ Z.map pc :=
        hTZ ▸ (LinearMap.mem_ker.mpr (hXY j))
      obtain ⟨z, hz, heq⟩ := hh
      change (horizontalProjection N (Y j), horizontalProjection N (X j - Y j)) ∈ Z
      rw [← (pairCoordinates c).injective heq]
      exact hz
    · intro β hβ
      obtain ⟨z, hz, hzsmall⟩ := hG A n (totalDegree β.val) b (m+m) hA
        (controlledCount_mono hA hC hcR.2.1) hm V (W.map cR.toLinearMap) _ hV₁
        (quotientApproximation_mono hA hC (hnear β hβ))
      rw [hmapZ] at hz

      have hTzero : realMap T z = 0 := by
        apply LinearMap.mem_ker.mp
        rwa [hTZ]
      have he : realMap V (cR (horizontalProjection R (p'.coefficient β))) =
          pc (horizontalProjection N (p.coefficient β),
            horizontalProjection N (translatedCoefficients h p.coefficient β - p.coefficient β)) :=
        (eV _).trans (heq (m+m) pc β hβ)
      have hG₂ : G ≤ C₂ := (le_max_right K G).trans (le_max_right _ _)
      have happ := hU A n (totalDegree β.val) (Fin (m+m)) (Fin (m+m)) hA
        (by simpa using controlledCount_mono hA hC₁ hm)
        (by simpa using controlledCount_mono hA hC₁ hm) T _ true
        (fun i j => (hT i j).trans (InvSize.boundsMonotone A K C₂ hA hK₂).2)
        ((RatN.smallRj A C₂ n (totalDegree β.val) _).mpr (rj_mono hA hG₂ hzsmall))
      rw [map_sub, hTzero, sub_zero, he] at happ
      exact rj_mono hA (le_max_right _ _) ((RatN.smallRj A U n (totalDegree β.val) _).mp happ)
  have hm₃ := controlledCount_mono hA (hC₁.trans hC₂) hm
  have hC₃ : C ≤ C₃ := hC.trans (hC₁.trans hC₂)
  have hq := (InvSize.boundsMonotone A C C₃ hA hC₃).2
  obtain ⟨T, H', hsub, hden, hT, hall⟩ :=
    hD A n (m+m) hA hn hm₃ H _ (by
      exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hq).trans hdense) hh
  have hnH : H'.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (div_pos (pow_pos (Nat.cast_pos.mpr hn) r) (Real.exp_pos _)).trans_le hden)
  obtain ⟨h₀, hh₀⟩ := hnH
  have h₃₁ : C₃ ≤ D₁ := le_max_left _ _
  refine ⟨T, H', fun i j => (hT i j).trans (InvSize.boundsMonotone A C₃ D₁ hA h₃₁).2,
    hsub.trans hH, ?_, (hall h₀ hh₀).1, fun h hh β hβ => rj_mono hA h₃₁ ((hall h hh).2 β hβ)⟩
  exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
    (InvSize.boundsMonotone A D D₁ hA (le_max_right _ _)).2).trans hden

private def SeparatedConclusion {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (D n s : ℕ) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) : Prop :=
  ∃ (W₁ W₂ : Submodule ℝ (HorizontalSpace N)) (m : ℕ)
    (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)),
    W₂ ≤ W₁ ∧ ControlledHorizontalCoordinates B A D c ∧
    ControlledSubspace A D (W₁.map c.toLinearMap) ∧
    ControlledSubspace A D (W₂.map c.toLinearMap) ∧
    (∀ β : MultiIndex r k, 0 < totalDegree β.val →
      RjInQuotient A D n (totalDegree β.val)
        (W₁.map c.toLinearMap) (c (horizontalProjection N (p.coefficient β)))) ∧
    (∀ β : MultiIndex r k, 2 ≤ totalDegree β.val →
      RjInQuotient A D n (totalDegree β.val)
        (W₂.map c.toLinearMap) (c (horizontalProjection N (p.coefficient β)))) ∧
    (∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W₁) →
      (∃ j, horizontalProjection N (X j) ∈ W₂) → η (leftNestedBracket N s X) = 0)

private theorem separatedFromRows (k r C : ℕ) : ∃ D L : ℕ,
    ∀ (A : ℝ) (n d s m : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)) (V₂ : Submodule ℝ (Fin m → ℝ)),
      2 ≤ A → LongEnough A L n → 0 < s → N.lowerCentral (s + 1) = ⊥ →
      ControlledHorizontalCoordinates B A C c →
      (V₂ : Set (Fin m → ℝ)) = c '' horizontalLayer M 2 →
      ControlledSubspace A C V₂ →
      PairRowConclusion A C n s p η c → SeparatedConclusion B A D n s p η := by
  obtain ⟨E, hE⟩ := RatN.quotient C
  let G := max (C+2) E
  obtain ⟨D, L, hD⟩ := separateProjectedRows r k G
  let D₁ := max C D
  refine ⟨D₁, L, ?_⟩
  intro A n d s m N M B p η c V₂ hA hn hs hcut hc hv hV hr
  obtain ⟨T, H, hT, hH, hd, hbr, harr⟩ := hr
  obtain ⟨u, V, hvd, hvu, hVm, _, hVk⟩ := (hE A m V₂ hA hV).1
  change LinearMap.ker (realMap V) = V₂ at hVk
  let π := horizontalProjection N
  let a (β : MultiIndex r k) := c (π (p.coefficient β))
  have hCG : C ≤ G := by dsimp [G]; omega
  have hEG : E ≤ G := le_max_right _ _
  have hq := (InvSize.boundsMonotone A C G hA hCG).2
  have happ := hD A n m (m+m) u hA hn
    (controlledCount_mono hA hCG hc.2.1)
    (controlledCount_mono hA (le_max_left _ _) (doubledCount hA hc.2.1))
    (controlledCount_mono hA hEG hvu) (blockLeft T) (blockRight T) V a H
    (fun i j => (hT i _).trans hq) (fun i j => (hT i _).trans hq)
    (fun i j => (hVm i j).trans (InvSize.boundsMonotone A E G hA hEG).2)
    (fun h hh => by
      have hz := hH hh
      simpa only [InvHitsSpec.InBox, shifts, box, Fintype.mem_piFinset, Finset.mem_Icc] using hz)
    ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hq).trans hd)
    (fun α hα => by
      apply LinearMap.mem_ker.mp
      rw [hVk, show a α ∈ V₂ ↔ a α ∈ (V₂ : Set (Fin m → ℝ)) from Iff.rfl, hv]
      exact ⟨π (p.coefficient α), ⟨_, M.decreasing hα (p.mem_layer α), rfl⟩, rfl⟩)
    (fun h hh β hβ i => by
      have hf := rj_coordinate (rj_mono hA hCG (harr h hh β hβ)) i
      rw [evaluatePairRows c T _ _ i] at hf
      let L := c.toLinearMap.comp π
      have he : c (π (translatedCoefficients h p.coefficient β - p.coefficient β)) =
          translatedCoefficients h a β - a β := by
        change L (translatedCoefficients h p.coefficient β - p.coefficient β) = _
        rw [map_sub, map_translatedCoefficients]
        rfl
      rwa [he] at hf)
  let W₁ := (LinearMap.ker (realMap (blockLeft T))).comap c.toLinearMap
  let W₂ := ((LinearMap.ker (realMap (blockLeft T))) ⊓ LinearMap.ker (realMap (blockRight T)) ⊓ V₂).comap c.toLinearMap
  have h₁ : W₁.map c.toLinearMap = LinearMap.ker (realMap (blockLeft T)) :=
    Submodule.map_comap_eq_of_surjective c.surjective _
  have h₂ : W₂.map c.toLinearMap =
      LinearMap.ker (realMap (blockLeft T)) ⊓ LinearMap.ker (realMap (blockRight T)) ⊓ V₂ :=
    Submodule.map_comap_eq_of_surjective c.surjective _
  obtain ⟨hWa, hWb, h1, h2⟩ := happ
  rw [hVk] at hWb h2
  have hDD : D ≤ D₁ := le_max_right _ _
  refine ⟨W₁, W₂, m, c, fun x hx => hx.1.1, horizontalCoordinates_mono hA (le_max_left _ _) hc,
    by rw [h₁]; exact controlledSubspace_mono hA hDD hWa,
    by rw [h₂]; exact controlledSubspace_mono hA hDD hWb,
    fun β hβ => by rw [h₁]; exact quotientApproximation_mono hA hDD (h1 β hβ),
    fun β hβ => by rw [h₂]; exact quotientApproximation_mono hA hDD (h2 β hβ), ?_⟩
  let P := (LinearMap.ker (realMap T)).comap (pairCoordinates c).toLinearMap
  let V' := V₂.comap c.toLinearMap
  have hV' : (V' : Set (HorizontalSpace N)) = horizontalLayer M 2 := by
    ext x
    change c x ∈ (V₂ : Set (Fin m → ℝ)) ↔ x ∈ horizontalLayer M 2
    rw [hv]
    constructor
    · rintro ⟨y, hy, he⟩
      exact c.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  intro X hX htw
  obtain ⟨t, ht⟩ := htw
  apply mixedBracketVanishes M η P V' hV' hs hcut _ X _ t _
  · intro X Y h
    exact hbr X Y (fun j => LinearMap.mem_ker.mp (h j).2)
  · intro j
    change realMap T (pairCoordinates c (π (X j), 0)) = 0
    ext i
    rw [evaluatePairRows]
    have hi : realMap (blockLeft T) (c (π (X j))) = 0 := LinearMap.mem_ker.mp (hX j)
    simp [hi]
  · have h₁ : π (X t) ∈ diagonalHorizontal P := by
      change realMap T (pairCoordinates c (π (X t), 0)) = 0
      ext i
      rw [evaluatePairRows]
      have hi : realMap (blockLeft T) (c (π (X t))) = 0 := LinearMap.mem_ker.mp ht.1.1
      simp [hi]
    have h₂ : (0, π (X t)) ∈ P := by
      change realMap T (pairCoordinates c (0, π (X t))) = 0
      ext i
      rw [evaluatePairRows]
      have hi : realMap (blockRight T) (c (π (X t))) = 0 := LinearMap.mem_ker.mp ht.1.2
      simp [hi]
    exact ⟨⟨h₁, ht.2⟩, h₂⟩

private theorem pairCubeConclusion_mono {N : NilpotentLieGroup.{u,v}} {k r d C D n s : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {p : AdaptedPolynomial M.toFilteredLieGroup r}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : PairCubeConclusion B A C n s p η) :
    PairCubeConclusion B A D n s p η := by
  obtain ⟨P, R, Y, e, t, BP, BY, J, L, ηR, Φ, H, he, ht, hLs, hJ, hL, hΦ, hH, hdense, hbr, Hshift⟩ := h
  refine ⟨P, R, Y, e, t, BP, BY, J, L, ηR, Φ, H, controlledCount_mono hA hle he,
    controlledCount_mono hA hle ht, hLs, fun i j => ⟨entry_mono hA hle (hJ i j).1,
    entry_mono hA hle (hJ i j).2⟩, fun i j => entry_mono hA hle (hL i j),
    hΦ, hH, ?_, hbr, ?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (InvSize.boundsMonotone A C D hA hle).2).trans hdense
  · intro h hh
    obtain ⟨p', hp', hcoef⟩ := Hshift h hh
    exact ⟨p', horizontalConclusion_mono hA hle hp', hcoef⟩

private theorem pairRowConclusion_mono {N : NilpotentLieGroup.{u,v}} {k r C D n s m : ℕ}
    {M : FilteredNilmanifold N k} {A : ℝ} {p : AdaptedPolynomial M.toFilteredLieGroup r}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ} {c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ)}
    (hA : 2 ≤ A) (hle : C ≤ D) (h : PairRowConclusion A C n s p η c) :
    PairRowConclusion A D n s p η c := by
  obtain ⟨T, H, hT, hH, hd, hbr, happ⟩ := h
  have hq := (InvSize.boundsMonotone A C D hA hle).2
  refine ⟨T, H, fun i j => (hT i j).trans hq, hH, ?_, hbr,
    fun h hh β hβ => rj_mono hA hle (happ h hh β hβ)⟩
  exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hq).trans hd

/-- The pair induction yields two controlled horizontal subspaces and kills
mixed longest brackets with an input in the smaller subspace. -/
private theorem pairedSeparatedReduction (k r s w C : ℕ) (hr : 0 < r) (hs : 2 ≤ s)
    (hw : s < w)
    (ih : ∀ w' : ℕ, s ≤ w' → w' < w → HorizontalAt.{u,v} k r s w') :
    ∃ D L : ℕ, ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      2 ≤ A → LongEnough A L n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      p.eval 0 = 1 → (∀ β, ‖B.basis.equivFun (p.coefficient β)‖ ≤ Q A C) →
      η ≠ 0 → topCharacterWeight M s η = w →
      ControlledFrequency B A C η → HasVerticalFrequency M η F →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      SeparatedConclusion B A D n s p η := by
  obtain ⟨C₀, L₀, hpair⟩ := pairedInductionOnCubes k r s w C hr hs hw ih
  obtain ⟨C₁, hcoords⟩ := Bracket.layerBases k C
  let D₀ := max C₀ C₁
  obtain ⟨D₁, hrow⟩ := commonProjectedRows.{u,v} k r D₀
  let E := max D₀ D₁
  obtain ⟨D, L₁, hsplit⟩ := separatedFromRows.{u,v} k r E
  refine ⟨D, max L₀ L₁, ?_⟩
  intro A n d N M B p η F hA hn hd hcut hh h₀ hp hη hwt hfreq hv hf hmean
  have ha := hpair A n d N M B p η F hA (longEnough_mono hA (le_max_left _ _) hn)
    hd hcut hh h₀ hp hη hwt hfreq hv hf hmean
  obtain ⟨_, _, m, c, hc, hV⟩ := hcoords B A hA hd hh
  obtain ⟨V₂, hV₂, hv₂⟩ := hV 2
  have hCD : C₁ ≤ D₀ := le_max_right _ _
  have hc' := horizontalCoordinates_mono hA hCD hc
  have hp' : PairCubeConclusion B A D₀ n s p η := pairCubeConclusion_mono hA (le_max_left _ _) ha
  have hrow' := hrow A n d s m N M B p η c hA hn.1 hc' hp'
  exact hsplit A n d s m N M B p η c V₂ hA
    (longEnough_mono hA (le_max_right _ _) hn) (by omega) hcut
    (horizontalCoordinates_mono hA (le_max_left _ _) hc') hV₂
    (controlledSubspace_mono hA (hCD.trans (le_max_left _ _)) hv₂)
    (pairRowConclusion_mono hA (le_max_right _ _) hrow')

end
section

open InvSizeSpec InvPolySpec InvPairSpec InvFreezeSpec InvOutsideSpec InvHeavySpec

noncomputable section
universe u v

open private mem_cube card_cube from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPair
open private mk_lipschitzNorm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze

private theorem boxAverage_eq_mean {r n : ℕ} (f : Point r → ℂ) :
    boxAverage n (fun i => f (boxPoint i)) = mean (cube 0 n) f := by
  classical
  have ha : (∑ i : Fin r → Fin n, f (boxPoint i)) = ∑ j ∈ cube 0 n, f j := by
    apply Finset.sum_bij (fun i _ => boxPoint i)
    · intro i hi
      apply mem_cube.mpr
      intro j
      have hj := (i j).isLt
      simp only [boxPoint, Pi.zero_apply, zero_add]
      omega
    · intro i _ j _ hij
      funext t
      apply Fin.ext
      have ht := congrFun hij t
      simp only [boxPoint] at ht
      omega
    · intro j hj
      have hj' := mem_cube.mp hj
      let i (t : Fin r) : Fin n := ⟨(j t - 1).toNat, by
        have ht := hj' t
        simp only [Pi.zero_apply, zero_add] at ht
        omega⟩
      refine ⟨i, Finset.mem_univ _, ?_⟩
      funext t
      have ht := hj' t
      simp only [Pi.zero_apply, zero_add] at ht
      change (((j t - 1).toNat : ℕ) : ℤ) + 1 = j t
      omega
    · intros
      rfl
  unfold boxAverage finiteAverage Finset.expect mean
  rw [ha, card_cube]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp [NNRat.smul_def, div_eq_mul_inv, mul_comm]

private def outsideSubspaces {N : NilpotentLieGroup.{u,v}}
    (W₁ W₂ : Submodule ℝ (HorizontalSpace N)) (i : ℕ) : Submodule ℝ (HorizontalSpace N) :=
  if i ≤ 1 then W₁ else W₂

private theorem outsideSubspaces_antitone {N : NilpotentLieGroup.{u,v}}
    {W₁ W₂ : Submodule ℝ (HorizontalSpace N)} (hW : W₂ ≤ W₁) :
    Antitone (outsideSubspaces W₁ W₂) := by
  intro i j hij
  unfold outsideSubspaces
  by_cases hi : i ≤ 1
  · by_cases hj : j ≤ 1
    · simp [hi, hj]
    · simpa [hi, hj] using hW
  · have hj : ¬ j ≤ 1 := by omega
    simp [hi, hj]


/-- The frozen average and the actual twisted test on the middle group.
The middle group's filtration in this construction is inherited from the
ambient group. The tightened Lie layers remain available from the split. -/
private def FrozenSplit {N : NilpotentLieGroup.{u,v}} {k r d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A : ℝ) (D n s : ℕ) (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (W : ℕ → Submodule ℝ (HorizontalSpace N)) (F : M.Quotient → ℂ) : Prop :=
  ∃ (ε u γ : AdaptedPolynomial M.toFilteredLieGroup r)
    (L : ℕ → LieSubalgebra ℝ N.Algebra) (H : Subgroup N.G)
    (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k) (e : ℕ)
    (E : AdaptedIntegralBasis Y e) (f : P.G ≃* H)
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (F₀ : Y.Quotient → ℂ)
    (a : N.G) (q l : ℕ) (b : Point r),
    (∀ i, (L i : Set N.Algebra) = middleLayer M W i) ∧
    L 0 = L 1 ∧ Antitone L ∧ (∀ i, k < i → L i = ⊥) ∧
    (∀ i j (X Y : N.Algebra), X ∈ L i → Y ∈ L j → ⁅X, Y⁆ ∈ L (i+j)) ∧
    (H : Set N.G) = N.exp '' (L 1 : Set N.Algebra) ∧
    SmoothAtScale B A D n ε ∧ RationalPolynomial B A D γ ∧
    (∀ x, p.eval x = ε.eval x * u.eval x * γ.eval x) ∧
    (∀ β, u.coefficient β ∈ L (totalDegree β.val)) ∧
    (∃ hu : ∀ x, u.eval x ∈ H,
      LargeMean A D (boxAverage l (fun i =>
        let x := toReal (progressionPoint b q i)
        F₀ (QuotientGroup.mk (f.symm ⟨u.eval x, hu x⟩))))) ∧
    P.lowerCentral (s+1) = ⊥ ∧ e ≤ d ∧ Continuous f ∧ Continuous f.symm ∧
    Function.Injective J ∧ (∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z)) ∧
    (∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H) ∧
    (∀ y, y ∈ Y.lattice ↔ a⁻¹ * (f y : N.G) * a ∈ M.lattice) ∧
    E.structureConstantsHeightAtMost (Q A D) ∧
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis i)) j) (Q A D)) ∧
    E.LipschitzObservable F₀ ∧ E.lipschitzNorm F₀ ≤ Q A D ∧
    0 < q ∧ (q : ℝ) ≤ Q A D ∧ 0 < l ∧ (n : ℝ) / Q A D ≤ l ∧
    (∀ i : Fin r → Fin l, ∀ j, 1 ≤ progressionPoint b q i j ∧
      progressionPoint b q i j ≤ (n : ℤ)) ∧
    ∀ y, F₀ (QuotientGroup.mk y) =
      F (QuotientGroup.mk (ε.eval (toReal b) * (f y : N.G) * a))

private theorem splitFreeze (s k r C C₀ : ℕ) : ∃ D L₀ : ℕ,
    ∀ (A : ℝ) (n d : ℕ) (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis M d) (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (W : ℕ → Submodule ℝ (HorizontalSpace N)) (F : M.Quotient → ℂ),
      2 ≤ A → LongEnough A L₀ n → ControlledCount A C d →
      B.structureConstantsHeightAtMost (Q A C) → N.lowerCentral (s+1) = ⊥ →
      ControlledObservable B A C F →
      LargeMean A C (mean (cube 0 n) (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))) →
      SplitConclusion B A C₀ n W p → FrozenSplit B A D n s p W F := by
  let E₀ := max (C+1) C₀
  obtain ⟨E₁, hfreeze⟩ := InvFreeze.freeze.{u,v} s k r E₀
  let E₂ := max E₀ E₁
  obtain ⟨E₃, hrestrict⟩ := InvFreeze.restrictedTest.{u,v} s k E₂
  let D := max E₂ E₃
  refine ⟨D, E₁, ?_⟩
  intro A n d N M B p W F hA hn hd hB hs hF hmean hsplit
  obtain ⟨ε, u, γ, L, H, hL, hL₀, hLa, hLt, hLb, hH, hHt, hε, hγ, heq, hu, hug, _⟩ := hsplit
  have hC : C ≤ E₀ := (Nat.le_succ C).trans (le_max_left _ _)
  have hC₀ : C₀ ≤ E₀ := le_max_right _ _
  have hE₀ : E₀ ≤ E₂ := le_max_left _ _
  have hE₁ : E₁ ≤ E₂ := le_max_right _ _
  have hE₂ : E₂ ≤ D := le_max_left _ _
  have hE₃ : E₃ ≤ D := le_max_right _ _
  let mono := fun {i j : ℕ} (h : i ≤ j) => (InvSize.boundsMonotone A i j hA h).2
  have hεmono (i : ℕ) (hi : C₀ ≤ i) : SmoothAtScale B A i n ε := by
    exact ⟨hε.1, fun β j => (hε.2 β j).trans (div_le_div_of_nonneg_right (mono hi) (by positivity))⟩
  have hγmono (i : ℕ) (hi : C₀ ≤ i) : RationalPolynomial B A i γ := by
    obtain ⟨q, hq, hqa, hz⟩ := hγ
    exact ⟨q, hq, hqa.trans (mono hi), hz⟩
  have hHeight : ∀ i, C₀ ≤ i → B.subgroupHeightAtMost H (Q A i) := by
    intro i hi
    obtain ⟨hRat, V, ee, Y, he, hY⟩ := hHt
    refine ⟨hRat, V, ee, Y, he, ?_⟩
    intro j l
    obtain ⟨q, hq, hq'⟩ := hY j l
    exact ⟨q, hq, hq'.trans (mono hi)⟩
  obtain ⟨hLip, hnorm⟩ := mk_lipschitzNorm_le B F (Q A C) (Q A C) (Real.exp_pos _).le hF.1 hF.2
  have hnorm' : B.lipschitzNorm F ≤ Q A E₀ := by
    refine hnorm.trans ((show Q A C + Q A C ≤ Q A (C+1) from ?_).trans (mono (le_max_left _ _)))
    have hx : (2 : ℝ) ≤ Q A C := by
      refine (show (2 : ℝ) ≤ Q A 0 from ?_).trans (mono (Nat.zero_le _))
      simp only [Q, power, pow_zero]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Q A C := by ring
      _ ≤ Q A C * Q A C := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ ≤ _ := by
        have hx := productBound hA C C
        simpa only [max_self] using hx
  have hm : LargeMean A E₀ (boxAverage n (fun i : Fin r → Fin n =>
      let x := toReal (boxPoint i)
      F (QuotientGroup.mk (ε.eval x * u.eval x * γ.eval x)))) := by
    simp only [← heq]
    change LargeMean A E₀ (boxAverage n (fun i : Fin r → Fin n =>
      F (QuotientGroup.mk (p.eval (realPoint (boxPoint i))))))
    rw [boxAverage_eq_mean (fun x => F (QuotientGroup.mk (p.eval (realPoint x))))]
    exact largeMean_mono hA hC hmean
  obtain ⟨q, l, a, b, ⟨hq, hqa, _, hden, ha⟩, hl, hla, hsub, hε₀, hF₁⟩ := hfreeze N d n M B A
    H ε u γ F hs hA (controlledCount_mono hA hC hd) (height_mono hA hC hB)
    (hHeight E₀ hC₀) hug (hεmono E₀ hC₀) (hγmono E₀ hC₀) hLip hnorm' hn hm
  let a₀ := a (residue q b)
  obtain ⟨P, Y, e, E, f, J, F₀, hed, hcut, hf, hfs, hJ, hexp, hlat, hlay,
    hEs, hEJ, hElip, hEnorm, heval, _⟩ :=
    hrestrict N d M B A H (ε.eval (toReal b)) a₀ F hs hA
      (controlledCount_mono hA (hC.trans hE₀) hd) (height_mono hA (hC.trans hE₀) hB)
      (hHeight E₂ (hC₀.trans hE₀)) (hε₀.trans (mono hE₁)) ((ha _).trans (mono hE₁))
      (by obtain ⟨v, hv, hqv, h⟩ := hden
          exact ⟨v, hv, hqv.trans (mono hE₁), h _⟩)
      hLip (hnorm'.trans (mono hE₀))
  refine ⟨ε, u, γ, L, H, P, Y, e, E, f, J, F₀, a₀, q, l, b, hL, hL₀, hLa, hLt, hLb, hH,
    hεmono D (hC₀.trans (hE₀.trans hE₂)), hγmono D (hC₀.trans (hE₀.trans hE₂)), heq, hu,
    ?_, hcut, hed, hf, hfs, hJ, hexp, hlay, hlat, height_mono hA hE₃ hEs, ?_,
    hElip, hEnorm.trans (mono hE₃), hq, hqa.trans (mono (hE₁.trans hE₂)), hl, ?_, hsub, heval⟩
  · refine ⟨hug, ?_⟩
    have hfun : (fun i : Fin r → Fin l =>
      F₀ (QuotientGroup.mk (f.symm ⟨u.eval (toReal (progressionPoint b q i)), hug _⟩))) =
        (fun i => F (QuotientGroup.mk (ε.eval (toReal b) *
          u.eval (toReal (progressionPoint b q i)) * a₀))) := by
      funext i
      rw [heval, f.apply_symm_apply]
    rw [hfun]
    exact largeMean_mono hA (hE₁.trans hE₂) hF₁
  · intro i j
    obtain ⟨v, hv, hb⟩ := hEJ i j
    exact ⟨v, hv, hb.trans (mono hE₃)⟩
  · exact (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (mono (hE₁.trans hE₂))).trans hla


end
end

section

open InvSizeSpec InvPolySpec InvPairSpec InvOutsideSpec InvFreezeSpec

noncomputable section
universe u v

private theorem rangeOfMiddleEmbedding {N P : NilpotentLieGroup.{u,v}}
    (H : Subgroup N.G) (S : LieSubalgebra ℝ N.Algebra) (hH : (H : Set N.G) = N.exp '' (S : Set N.Algebra))
    (f : P.G ≃* H) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hexp : ∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z)) :
    Set.range J = (S : Set N.Algebra) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have h : N.exp (J w) ∈ (H : Set N.G) := hexp w ▸ (f (P.exp w)).property
    rw [hH] at h
    obtain ⟨x, hx, he⟩ := h
    exact (Bch.diffeomorphism N).1.injective he ▸ hx
  · intro hz
    have h : N.exp z ∈ H := by
      change N.exp z ∈ (H : Set N.G)
      rw [hH]
      exact ⟨z, hz, rfl⟩
    let y := f.symm ⟨N.exp z, h⟩
    refine ⟨P.log y, (Bch.diffeomorphism N).1.injective ?_⟩
    rw [← hexp, (Bch.diffeomorphism P).2.1]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨N.exp z, h⟩)

/-- Pull the exact Lie layers of the middle factor back to the realized group.
The resulting filtered Lie group uses the same exponential map. -/
private theorem tightenedFiltration {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (L : ℕ → LieSubalgebra ℝ N.Algebra) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hJ : Function.Injective J) (hJrange : Set.range J = (L 1 : Set N.Algebra))
    (h₀ : L 0 = L 1) (ha : Antitone L) (ht : ∀ i, k < i → L i = ⊥)
    (hb : ∀ i j (x y : N.Algebra), x ∈ L i → y ∈ L j → ⁅x, y⁆ ∈ L (i+j)) :
    ∃ F : FilteredLieGroup P k, ∀ i z, z ∈ F.lieLayer i ↔ J z ∈ L i := by
  let D (i : ℕ) := (L i).comap J
  have h₁ : D 1 = ⊤ := by
    apply top_unique
    intro z _
    change J z ∈ (L 1 : Set N.Algebra)
    rw [show (L 1 : Set N.Algebra) = Set.range J from hJrange.symm]
    exact ⟨z, rfl⟩
  let LG : BchSpec.LieFiltration P k := {
    layer := D
    layer_zero := (congrArg (fun S : LieSubalgebra ℝ N.Algebra => S.comap J) h₀).trans h₁
    layer_one := h₁
    decreasing := fun i j hij z hz => ha hij hz
    trivial i hi := by
      apply le_antisymm _ bot_le
      intro z hz
      change J z ∈ L i at hz
      rw [ht i hi, LieSubalgebra.mem_bot] at hz
      rw [LieSubalgebra.mem_bot]
      exact hJ (hz.trans J.map_zero.symm)
    bracket_mem i j x y hx hy := by
      change J ⁅x, y⁆ ∈ L (i+j)
      rw [J.map_lie]
      exact hb i j _ _ hx hy }
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration P k LG
  refine ⟨F, fun i z => ?_⟩
  rw [(hF i).2]
  rfl

private theorem middlePolynomialLift {N P : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} (F : FilteredLieGroup P k)
    (L : ℕ → LieSubalgebra ℝ N.Algebra) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hJrange : Set.range J = (L 1 : Set N.Algebra))
    (hL₀ : L 0 = L 1) (ha : Antitone L)
    (hF : ∀ i z, z ∈ F.lieLayer i ↔ J z ∈ L i)
    (H : Subgroup N.G) (f : P.G ≃* H)
    (hexp : ∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z))
    (p : AdaptedPolynomial M.toFilteredLieGroup r)
    (hp : ∀ β, p.coefficient β ∈ L (totalDegree β.val)) :
    ∃ p' : AdaptedPolynomial F r,
      (∀ β, J (p'.coefficient β) = p.coefficient β) ∧
      ∀ x, (f (p'.eval x) : N.G) = p.eval x := by
  classical
  have hr (β : MultiIndex r k) : ∃ x, J x = p.coefficient β := by
    have hz : p.coefficient β ∈ (L 1 : Set N.Algebra) := by
      by_cases h : totalDegree β.val = 0
      · have hh := hp β
        rwa [h, hL₀] at hh
      · exact ha (by omega) (hp β)
    rw [← hJrange] at hz
    exact hz
  choose a ha' using hr
  let p' : AdaptedPolynomial F r :=
    ⟨a, fun β => (hF _ _).2 (ha' β ▸ hp β)⟩
  refine ⟨p', ha', ?_⟩
  intro x
  unfold AdaptedPolynomial.eval
  rw [hexp]
  congr 1
  simp [AdaptedPolynomial.logPolynomial, p', map_sum, ha']

/-- The actual induced frequency on the last lower-central term comes from
restriction of the original character under the Lie inclusion. -/
private theorem middleVerticalFrequency {N P : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (hs : N.lowerCentral (s+1) = ⊥)
    (f : P.G →* N.G) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hJ : Function.Injective J) (hexp : ∀ Z, f (P.exp Z) = N.exp (J Z))
    (a b : N.G) (F : M.Quotient → ℂ) (F₀ : Y.Quotient → ℂ)
    (hlat : ∀ y, y ∈ Y.lattice → b⁻¹ * f y * b ∈ M.lattice)
    (heval : ∀ y, F₀ (QuotientGroup.mk y) = F (QuotientGroup.mk (a * f y * b)))
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (hη : HasVerticalFrequency M η F)
    (K : (P.lowerCentral s).toSubmodule →ₗ[ℝ] (N.lowerCentral s).toSubmodule)
    (hK : ∀ z, (K z : N.Algebra) = J z.val) :
    HasVerticalFrequency Y (η.comp K) F₀ := by
  let T := (N.lowerCentral s).toSubmodule
  let S := T.comap J.toLinearMap
  have hS : (P.lowerCentral s).toSubmodule ≤ S := fun z hz => by
    have hh := (K ⟨z,hz⟩).property
    rwa [hK] at hh
  have H := InvFreeze.pullback_verticalFrequency hs f J hJ hexp a b F F₀ hlat heval T η hη
  have H' := restrictVerticalFrequency hS H
  convert H' using 1
  apply LinearMap.ext
  intro z
  change η (K z) = η ⟨J z.val, _⟩
  exact congrArg η (Subtype.ext (hK z))


end
end

section

open InvSizeSpec InvPolySpec InvPairSpec RatNSpec

noncomputable section

universe u v

open private controlled_kernel matrix_height_mul realMap_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private basis_equivFun_symm_single from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem composeCoordinateHeight {N P R : NilpotentLieGroup.{u,v}}
    {d e t C : ℕ} {A : ℝ} (hA : 2 ≤ A) (he : ControlledCount A C e)
    (B : Module.Basis (Fin d) ℝ N.Algebra) (E : Module.Basis (Fin e) ℝ P.Algebra)
    (T : Module.Basis (Fin t) ℝ R.Algebra)
    (f : P.Algebra →ₗ[ℝ] N.Algebra) (g : R.Algebra →ₗ[ℝ] P.Algebra)
    (hf : ∀ i j, RationalEntryHeightAtMost (B.repr (f (E j)) i) (Q A C))
    (hg : ∀ i j, RationalEntryHeightAtMost (E.repr (g (T j)) i) (Q A C)) :
    ∀ i j, RationalEntryHeightAtMost (B.repr (f (g (T j))) i) (Q A ((C+3)*4)) := by
  obtain ⟨F, hF, eF⟩ := rationalMatrixInBasis E (B.equivFun.toLinearMap.comp f) hf
  obtain ⟨G, hG, eG⟩ := rationalMatrixInBasis T (E.equivFun.toLinearMap.comp g) hg
  have hFG := matrix_height_mul hA (by simpa using he) F G hF hG
  intro i j
  refine ⟨(F * G) i j, ?_, hFG i j⟩
  have h := realMap_column (F * G) j
  have eqsingle : T.equivFun (T j) = Pi.single j 1 := by
    rw [← basis_equivFun_symm_single T j, LinearEquiv.apply_symm_apply]
  rw [← eqsingle, realMap_mul, eG] at h
  change realMap F (E.equivFun (g (T j))) = _ at h
  rw [eF] at h
  exact (congrFun h i).symm

private theorem inheritedLieLayer {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (Y : FilteredNilmanifold P k)
    (H : Subgroup N.G) (f : P.G ≃* H) (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
    (hexp : ∀ Z, (f (P.exp Z) : N.G) = N.exp (J Z))
    (hlayer : ∀ i, (Y.layer i).map f.toMonoidHom = (M.layer i).subgroupOf H)
    (i : ℕ) (z : P.Algebra) : z ∈ Y.lieLayer i ↔ J z ∈ M.lieLayer i := by
  change P.exp z ∈ Y.layer i ↔ N.exp (J z) ∈ M.layer i
  rw [← hexp]
  change P.exp z ∈ Y.layer i ↔ f (P.exp z) ∈ (M.layer i).subgroupOf H
  rw [← hlayer]
  constructor
  · exact fun hz => ⟨P.exp z, hz, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact f.injective he ▸ hy

private theorem rationalTightenedLayers (k C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (N P : NilpotentLieGroup.{u,v}) (d e m : ℕ)
      (M : FilteredNilmanifold N k) (Y : FilteredNilmanifold P k)
      (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
      (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
      (W : ℕ → Submodule ℝ (HorizontalSpace N)) (F : FilteredLieGroup P k),
      2 ≤ A → ControlledCount A C e → E.structureConstantsHeightAtMost (Q A C) →
      ControlledHorizontalCoordinates B A C c →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis j)) i) (Q A C)) →
      (∀ i, ControlledSubspace A C ((W i).map c.toLinearMap)) →
      (∀ i z, z ∈ F.lieLayer i ↔ z ∈ Y.lieLayer (max 1 i) ∧
        horizontalProjection N (J z) ∈ W (max 1 i)) →
      ∀ i, ∃ V : Submodule ℝ (Fin e → ℝ), ControlledSubspace A D V ∧
        ∀ z, z ∈ F.lieLayer i ↔ E.basis.equivFun z ∈ V := by
  obtain ⟨C₀, hC₀⟩ := Bracket.layerBases k C
  let C₁ := max C C₀
  obtain ⟨C₂, hC₂⟩ := RatN.quotient C₁
  let C₃ := max (max C C₂) ((C+3)*4)
  let C₄ := (C₃+3)*4
  let C₅ := C₄+2
  refine ⟨(C₅+3)*7, ?_⟩
  intro A N P d e m M Y B E J c W F hA he hE hc hJ hW hF i
  let φ := c.toLinearMap.comp (horizontalProjection N)
  obtain ⟨U, hU, eU⟩ := rationalMatrixInBasis B.basis φ hc.2.2
  obtain ⟨G, hG, eG⟩ := rationalMatrixInBasis E.basis
    (B.basis.equivFun.toLinearMap.comp J.toLinearMap) hJ
  let V := U * G
  have hV := matrix_height_mul hA (by simpa using hc.1) U G hU hG
  have eV (z : P.Algebra) : realMap V (E.basis.equivFun z) = c (horizontalProjection N (J z)) := by
    rw [show V = U * G from rfl, realMap_mul, eG]
    exact eU (J z)
  let j := max 1 i
  obtain ⟨S, hS, hSr⟩ := (hC₀ E A hA he hE).1 j
  obtain ⟨p, T, _, hp, hT, _, hTk⟩ :=
    (hC₂ A e S hA (controlledSubspace_mono hA (le_max_right _ _) hSr)).1
  let W' := (W j).map c.toLinearMap
  obtain ⟨q, R, hm, hq, hR, _, hRk⟩ :=
    (hC₂ A m W' hA (controlledSubspace_mono hA (le_max_left _ _) (hW j))).1
  change LinearMap.ker (realMap T) = S at hTk
  change LinearMap.ker (realMap R) = W' at hRk
  have h23 : C₂ ≤ C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hv3 : (C+3)*4 ≤ C₃ := le_max_right _ _
  have h34 : C₃ ≤ C₄ := by dsimp [C₄]; omega
  have h45 : C₄ ≤ C₅ := by dsimp [C₅]; omega
  have h25 := h23.trans (h34.trans h45)
  have hC5 : C ≤ C₅ := (le_max_left C C₂).trans ((le_max_left _ _).trans (h34.trans h45))
  let K := stackRows T (R * V)
  have hK (a : Fin p ⊕ Fin q) (b : Fin e) : (rationalHeight (K a b) : ℝ) ≤ Q A C₅ := by
    rcases a with a | a
    · exact (hT a b).trans (InvSize.boundsMonotone A C₂ C₅ hA h25).2
    · have bound := matrix_height_mul hA
        (by simpa using controlledCount_mono hA h23 hm) R V
        (fun i j => (hR i j).trans (InvSize.boundsMonotone A C₂ C₃ hA h23).2)
        (fun i j => (hV i j).trans (InvSize.boundsMonotone A ((C+3)*4) C₃ hA hv3).2)
      exact (bound a b).trans (InvSize.boundsMonotone A C₄ C₅ hA h45).2
  have hcount : ControlledCount A C₅ (Fintype.card (Fin p ⊕ Fin q)) := by
    have hp' : (p : ℝ) ≤ A^C₄ := controlledCount_mono hA (h23.trans h34) hp
    have hq' : (q : ℝ) ≤ A^C₄ := controlledCount_mono hA (h23.trans h34) hq
    change (Fintype.card (Fin p ⊕ Fin q) : ℝ) ≤ A ^ (C₄+2)
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, pow_add]
    have hA2 : 2 ≤ A^2 := by nlinarith
    have hA4 : 0 ≤ A^C₄ := by positivity
    calc
      _ ≤ A^C₄ * 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hA2 hA4
  refine ⟨LinearMap.ker (realMap K),
    controlled_kernel hA hcount (controlledCount_mono hA hC5 he) K hK, fun z => ?_⟩
  have hKer (x : Fin e → ℝ) : realMap K x = 0 ↔ realMap T x = 0 ∧ realMap (R * V) x = 0 := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      rcases i with i | i
      · exact congrFun h₁ i
      · exact congrFun h₂ i
  rw [hF, LinearMap.mem_ker, hKer, realMap_mul, eV, ← LinearMap.mem_ker, hTk,
    ← LinearMap.mem_ker, hRk]
  have hzin : z ∈ Y.lieLayer j ↔ E.basis.equivFun z ∈ S := by
    change z ∈ Y.lieLayer j ↔ E.basis.equivFun z ∈ (S : Set (Fin e → ℝ))
    rw [hS]
    constructor
    · intro hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact E.basis.equivFun.injective heq ▸ hx
  have hw' (x : HorizontalSpace N) : x ∈ W j ↔ c x ∈ W' := by
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, heq⟩
      exact c.injective heq ▸ hy
  exact and_congr hzin (hw' _)

end
end

section

open InvPolySpec InvPairSpec InvSizeSpec InvFreezeSpec InvOutsideSpec
open InvHeavyProgressionTransferSpec (lowerCentralMap)

noncomputable section
universe u v

open private coordinateLinearMap coordinateLinearMap_norm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvFreeze
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem frequencyOnMiddle {N P : NilpotentLieGroup.{u,v}} {k d e s C : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (A : ℝ)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hA : 2 ≤ A) (he : ControlledCount A C e) (hη : ControlledFrequency B A C η)
    (hJ : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (E.basis j)) i) (Q A C)) :
    ControlledFrequency E A (C+2) (η.comp (lowerCentralMap J s)) := by
  have hcount : (e : ℝ) ≤ Q A C := he.trans (by
    change A ^ C ≤ Real.exp (A ^ C)
    linarith [Real.add_one_le_exp (A^C)])
  let f := coordinateLinearMap B.basis E.basis J.toLinearMap
  have hf : ‖f‖ ≤ Q A (C+1) := calc
    _ ≤ (e : ℝ) * Q A C := coordinateLinearMap_norm_le B.basis E.basis J.toLinearMap
      _ (Real.exp_pos _).le (fun i j => hJ j i)
    _ ≤ Q A C * Q A C := mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := by simpa only [max_self] using productBound hA C C
  intro z
  have hx := hη (lowerCentralMap J s z)
  change |η (lowerCentralMap J s z)| ≤ Q A C * ‖B.basis.equivFun (J z.val)‖ at hx
  have hfe : f (E.basis.equivFun z.val) = B.basis.equivFun (J z.val) := by
    change B.basis.equivFun (J (E.basis.equivFun.symm (E.basis.equivFun z.val))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← hfe] at hx
  calc
    _ ≤ Q A C * ‖f (E.basis.equivFun z.val)‖ := hx
    _ ≤ Q A C * (Q A (C+1) * ‖E.basis.equivFun z.val‖) :=
      mul_le_mul_of_nonneg_left ((f.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [max_eq_right (Nat.le_succ C), Nat.add_assoc] using productBound hA C (C+1)

/-- Transport the observable by the identity on the same right cosets. -/
private theorem testAfterRefiltration {P : NilpotentLieGroup.{u,v}} {k e C : ℕ}
    {Y Y' : FilteredNilmanifold P k}
    (E : AdaptedIntegralBasis Y e) (E' : AdaptedIntegralBasis Y' e)
    (F₀ : Y.Quotient → ℂ) (A : ℝ) (hA : 2 ≤ A)
    (hΓ : Y'.lattice = Y.lattice)
    (hLip : E.LipschitzObservable F₀) (hNorm : E.lipschitzNorm F₀ ≤ Q A C)
    (hSup : ∀ x, ‖F₀ x‖ ≤ Q A C)
    (hDist : ∀ x y : P.G, E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) ≤
      Q A C * E'.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)) :
    ∃ F₁ : Y'.Quotient → ℂ, ControlledObservable E' A (C+1) F₁ ∧
      ∀ x, F₁ (QuotientGroup.mk x) = F₀ (QuotientGroup.mk x) := by
  let F₁ : Y'.Quotient → ℂ := Quotient.lift (fun x : P.G => F₀ (QuotientGroup.mk x)) (by
    intro x y h
    apply congrArg F₀
    apply QuotientGroup.eq.mpr
    rw [← hΓ]
    exact QuotientGroup.eq.mp (Quotient.sound h))
  let S := {L : ℝ | 0 ≤ L ∧ ∀ x y, ‖F₀ x - F₀ y‖ ≤ L * E.quotientDistance x y}
  have hS : S.Nonempty := hLip
  obtain ⟨L, hL, hL'⟩ := hLip
  have hn : 0 ≤ ⨆ z, ‖F₀ z‖ :=
    (norm_nonneg (F₀ (QuotientGroup.mk 1))).trans
      (le_ciSup (f := fun z : Y.Quotient => ‖F₀ z‖)
        ⟨Q A C, by rintro _ ⟨z, rfl⟩; exact hSup z⟩ (QuotientGroup.mk 1))
  have hI : sInf S ≤ Q A C :=
    (le_add_of_nonneg_left hn).trans hNorm
  have hC : Q A C ≤ Q A (C+1) := (InvSize.boundsMonotone A C (C+1) hA (Nat.le_succ _)).2
  refine ⟨F₁, ⟨?_, ?_⟩, fun x => rfl⟩
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact (hSup _).trans hC
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    let x : Y.Quotient := QuotientGroup.mk a
    let y : Y.Quotient := QuotientGroup.mk b
    change ‖F₀ x - F₀ y‖ ≤ _
    have hxy := quotientDistance_nonneg E x y
    rcases hxy.eq_or_lt with hzero | hpos
    · calc
        ‖F₀ x - F₀ y‖ ≤ 0 := by simpa [← hzero] using hL' x y
        _ ≤ _ := mul_nonneg (Real.exp_pos _).le (quotientDistance_nonneg E' _ _)
    have hbnd : ‖F₀ x - F₀ y‖ ≤ sInf S * E.quotientDistance x y := by
      apply (div_le_iff₀ hpos).mp
      exact le_csInf hS (fun b hb => (div_le_iff₀ hpos).mpr (hb.2 x y))
    calc
      _ ≤ Q A C * E.quotientDistance x y := hbnd.trans (mul_le_mul_of_nonneg_right hI hxy)
      _ ≤ Q A C * (Q A C * E'.quotientDistance (QuotientGroup.mk a) (QuotientGroup.mk b)) :=
        mul_le_mul_of_nonneg_left (hDist a b) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (quotientDistance_nonneg E' _ _)
        simpa only [max_self] using productBound hA C C

private theorem middleCharacter_nonzero {N P : NilpotentLieGroup.{u,v}} {s : ℕ}
    (J : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) (W : Submodule ℝ (HorizontalSpace N))
    (hJ : ∀ X, horizontalProjection N X ∈ W → X ∈ Set.range J)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (h : ¬ ∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W) →
      η (leftNestedBracket N s X) = 0) :
    η.comp (lowerCentralMap J s) ≠ 0 := by
  classical
  push Not at h
  obtain ⟨X, hX, hη⟩ := h
  choose U hU using fun i => hJ (X i) (hX i)
  have he : lowerCentralMap J s (leftNestedBracket P s U) = leftNestedBracket N s X := by
    apply Subtype.ext
    change J (leftNestedBracket P s U) = (leftNestedBracket N s X : N.Algebra)
    rw [nestedMap_lieHom, funext hU]
  intro hzero
  apply hη
  have hz := congrArg (fun f : (P.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ => f (leftNestedBracket P s U)) hzero
  simpa only [LinearMap.comp_apply, he, LinearMap.zero_apply] using hz

private theorem progressionPolynomial {P : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {Y : FilteredNilmanifold P k} (p : AdaptedPolynomial Y.toFilteredLieGroup r)
    (q : ℕ) (b : Point r) :
    ∃ v : AdaptedPolynomial Y.toFilteredLieGroup r, ∀ x,
      v.logPolynomial x = p.logPolynomial (fun i => (q : ℝ) * x i + (b i : ℝ) - (q : ℝ)) := by
  let a : Point r := fun i => b i - q
  let u := translatedPolynomial p a
  let C (β : MultiIndex r k) := (q : ℝ) ^ totalDegree β.val • u.coefficient β
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration P k Y.toFilteredLieGroup
  let v : AdaptedPolynomial Y.toFilteredLieGroup r := ⟨C, fun β => by
    rw [← (hL _).1]
    apply (L.layer _).smul_mem
    change u.coefficient β ∈ (L.layer (totalDegree β.val) : Set P.Algebra)
    rw [(hL _).1]
    exact u.mem_layer β⟩
  refine ⟨v, fun x => ?_⟩
  let y : Fin r → ℝ := fun i => (q : ℝ) * x i
  have hv : v.logPolynomial x = u.logPolynomial y := by
    unfold AdaptedPolynomial.logPolynomial
    apply Finset.sum_congr rfl
    intro β _
    change monomial β.val x • ((q : ℝ) ^ totalDegree β.val • u.coefficient β) =
      monomial β.val y • u.coefficient β
    rw [smul_smul]
    congr 1
    simp only [monomial, y, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, totalDegree]
    exact mul_comm _ _
  rw [hv]
  have he : (y + realPoint a) = (fun i => (q : ℝ) * x i + (b i : ℝ) - (q : ℝ)) := by
    funext i
    simp [y, a, realPoint]
    ring
  rw [← he]
  apply (Bch.diffeomorphism P).1.injective
  exact translatedPolynomial_eval p a y

private theorem boxProgression_point {r l : ℕ} (b : Point r) (q : ℕ)
    (i : Fin r → Fin l) :
    (fun j => (q : ℝ) * realPoint (boxPoint i) j + (b j : ℝ) - (q : ℝ)) =
      toReal (progressionPoint b q i) := by
  funext j
  simp [boxPoint, realPoint, progressionPoint, toReal]
  ring

open InvHeavySpec

private theorem recoverFrozen (k r s C Cf : ℕ) (hs : 0 < s)
    (ih : HorizontalAt.{u,v} k r s s) : ∃ D L₀ : ℕ,
    ∀ (A : ℝ) (n d m : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
      (W₁ W₂ : Submodule ℝ (HorizontalSpace N)),
      2 ≤ A → LongEnough A L₀ n → ControlledCount A C d →
      N.lowerCentral (s + 1) = ⊥ → B.structureConstantsHeightAtMost (Q A C) →
      ControlledFrequency B A C η → HasVerticalFrequency M η F → ControlledObservable B A C F →
      ControlledHorizontalCoordinates B A C c →
      ControlledSubspace A C (W₁.map c.toLinearMap) →
      ControlledSubspace A C (W₂.map c.toLinearMap) →
      (∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W₁) →
        (∃ j, horizontalProjection N (X j) ∈ W₂) → η (leftNestedBracket N s X) = 0) →
      (¬ ∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W₁) →
        η (leftNestedBracket N s X) = 0) →
      FrozenSplit B A Cf n s p (outsideSubspaces W₁ W₂) F →
      HorizontalConclusion B A D n s p η := by
  let C₀ := max C Cf
  obtain ⟨D₀, hD₀⟩ := rationalTightenedLayers.{u,v} k C₀
  let C₁ := max C₀ D₀
  obtain ⟨D₁, hD₁⟩ := InvHeavyTightenedModel.refiltration.{u,v} s k C₁
  let C₂ := max C₁ D₁
  let C₃ := (C₂ + 3) * 4
  let C₄ := C₃ + 2
  obtain ⟨D₂, L₀, hInd⟩ := ih C₄
  let C₅ := max C₄ D₂
  obtain ⟨D, hD⟩ := InvHeavyProgressionTransfer.transfer.{u,v} k r s C₅
  have hC : C ≤ C₀ := le_max_left _ _
  have hCf : Cf ≤ C₀ := le_max_right _ _
  have h01 : C₀ ≤ C₁ := le_max_left _ _
  have hD01 : D₀ ≤ C₁ := le_max_right _ _
  have h12 : C₁ ≤ C₂ := le_max_left _ _
  have hD12 : D₁ ≤ C₂ := le_max_right _ _
  have h23 : C₂ ≤ C₃ := by dsimp [C₃]; omega
  have h34 : C₃ ≤ C₄ := by dsimp [C₄]; omega
  have h45 : C₄ ≤ C₅ := le_max_left _ _
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h04 := h03.trans h34
  have hCf₅ := hCf.trans (h04.trans h45)
  have hC₅ := hC.trans (h04.trans h45)
  refine ⟨D, max Cf L₀ + 1, ?_⟩
  intro A n d m N M B p η F c W₁ W₂ hA hn hd hcut hstr hfreq hv hF hc hW₁ hW₂ hMix hnonzero hfrozen
  obtain ⟨ε, u, γ, L, H, P, Y, e, E, f, J, F₀, a, q, l, b, hL, hL₀, hLa, hLt, hLb, hH,
    hε, hγ, hp, hu, ⟨hug, havg⟩, hcutP, hed, _, _, hJ, hexp, hlay, hlat,
    hEs, hEJ, hElip, hEnorm, hq, hqA, hl, hlA, hsub, heval⟩ := hfrozen
  let W := outsideSubspaces W₁ W₂
  have he : ControlledCount A C₀ e := (Nat.cast_le.mpr hed).trans (controlledCount_mono hA hC hd)
  have hE₀ := height_mono hA hCf hEs
  have hJ₀ (i : Fin d) (j : Fin e) := entry_mono hA hCf (hEJ j i)
  have hJrange := rangeOfMiddleEmbedding H (L 1) hH f J hexp
  obtain ⟨F', hF'⟩ := tightenedFiltration L J hJ hJrange hL₀ hLa hLt hLb
  have hL' (i : ℕ) (z : P.Algebra) : z ∈ F'.lieLayer i ↔ z ∈ Y.lieLayer (max 1 i) ∧
      horizontalProjection N (J z) ∈ W (max 1 i) := by
    rw [hF']
    change J z ∈ (L i : Set N.Algebra) ↔ _
    rw [hL]
    exact and_congr (inheritedLieLayer M Y H f J hexp hlay _ z).symm Iff.rfl
  have hW (i : ℕ) : ControlledSubspace A C₀ ((W i).map c.toLinearMap) := by
    unfold W outsideSubspaces
    split
    · exact controlledSubspace_mono hA hC hW₁
    · exact controlledSubspace_mono hA hC hW₂
  have hLayers := hD₀ A N P d e m M Y B E J c W F' hA he hE₀
    (horizontalCoordinates_mono hA hC hc) hJ₀ hW hL'
  obtain ⟨Y', E', hΓ, hY', hE', hChange, _, hDist⟩ := hD₁ A hA P e Y E F' hcutP
    (controlledCount_mono hA h01 he) (height_mono hA h01 hE₀) (fun i _ => by
      obtain ⟨V, hV, hmem⟩ := hLayers i
      exact ⟨V, controlledSubspace_mono hA hD01 hV, hmem⟩)
  have hL'' (i : ℕ) (z : P.Algebra) : z ∈ Y'.lieLayer i ↔ J z ∈ L i := by
    change P.exp z ∈ Y'.layer i ↔ _
    rw [hY']
    exact hF' i z
  obtain ⟨v₀, hv₀, hv₀g⟩ :=
    middlePolynomialLift Y'.toFilteredLieGroup L J hJrange hL₀ hLa hL'' H f hexp u hu
  obtain ⟨v, hvprog⟩ := progressionPolynomial v₀ q b
  have hive (x : Fin r → ℝ) : J (v.logPolynomial x) =
      u.logPolynomial (fun i => (q : ℝ) * x i + (b i : ℝ) - (q : ℝ)) := by
    rw [hvprog]
    change J.toLinearMap (v₀.logPolynomial _) = _
    rw [map_logPolynomial]
    unfold AdaptedPolynomial.logPolynomial
    apply Finset.sum_congr rfl
    intro β _
    rw [show J.toLinearMap (v₀.coefficient β) = u.coefficient β from hv₀ β]
  have hSup (z : Y.Quotient) : ‖F₀ z‖ ≤ Q A C₂ := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    rw [heval]
    exact (hF.1 _).trans (InvSize.boundsMonotone A C C₂ hA (hC.trans h02)).2
  obtain ⟨F₁, hF₁, hF₁eq⟩ := testAfterRefiltration E E' F₀ A hA hΓ hElip
    (hEnorm.trans (InvSize.boundsMonotone A Cf C₂ hA (hCf.trans h02)).2) hSup (fun x y => by
      exact (hDist x y).trans (mul_le_mul_of_nonneg_right
        (InvSize.boundsMonotone A D₁ C₂ hA hD12).2 (quotientDistance_nonneg E' _ _)))
  have hJ₁ (i : Fin d) (j : Fin e) :
      RationalEntryHeightAtMost (B.basis.repr (J (E'.basis j)) i) (Q A C₃) :=
    composeCoordinateHeight hA (controlledCount_mono hA h02 he) B.basis E.basis E'.basis
      J.toLinearMap LinearMap.id (fun i j => entry_mono hA h02 (hJ₀ i j))
      (fun i j => entry_mono hA hD12 (hChange j i)) i j
  let η₁ := η.comp (lowerCentralMap J s)
  have hη₁ : η₁ ≠ 0 := middleCharacter_nonzero J W₁ (fun X hX => by
    rw [hJrange, hL]
    have h : X ∈ M.lieLayer 1 := by
      change N.exp X ∈ M.layer 1
      rw [M.layer_one]
      exact Subgroup.mem_top _
    exact ⟨h, by simpa [W, outsideSubspaces] using hX⟩) η hnonzero
  have hproj₁ (z : P.Algebra) : horizontalProjection N (J z) ∈ W₁ := by
    have hz : J z ∈ (L 1 : Set N.Algebra) := hJrange ▸ ⟨z, rfl⟩
    rw [hL] at hz
    simpa [W, outsideSubspaces, middleLayer] using hz.2
  have hproj₂ (i : ℕ) (hi : 2 ≤ i) (z : P.Algebra) (hz : z ∈ Y'.lieLayer i) :
      horizontalProjection N (J z) ∈ W₂ := by
    have hz' := (hL'' i z).mp hz
    change J z ∈ (L i : Set N.Algebra) at hz'
    rw [hL] at hz'
    have hij : ¬ max 1 i ≤ 1 := by omega
    simpa [middleLayer, W, outsideSubspaces, hij] using hz'.2
  obtain ⟨K, hK, hwt⟩ := restrictedCharacterWeight Y' J η W₁ W₂ hs hcutP hproj₁ hproj₂ hMix
  have heqK : K = lowerCentralMap J s := by
    apply LinearMap.ext
    exact fun z => Subtype.ext (hK z)
  rw [heqK] at hwt
  have hvert : HasVerticalFrequency Y' η₁ F₁ := by
    let j : P.G →* N.G := H.subtype.comp f.toMonoidHom
    exact middleVerticalFrequency hcut j J hJ hexp (ε.eval (toReal b)) a F F₁
      (fun y hy => (hlat y).mp (hΓ ▸ hy)) (fun y => (hF₁eq y).trans (heval y))
      η hv (lowerCentralMap J s) (fun _ => rfl)
  have hfreq₁ : ControlledFrequency E' A C₄ η₁ :=
    frequencyOnMiddle B E' J A η hA (controlledCount_mono hA h03 he)
      (frequency_mono hA (hC.trans h03) hfreq) hJ₁
  have havg₁ : LargeMean A C₄ (mean (cube 0 l) (fun x =>
      F₁ (QuotientGroup.mk (v.eval (realPoint x))))) := by
    rw [← boxAverage_eq_mean]
    have he (i : Fin r → Fin l) : v.eval (realPoint (boxPoint i)) =
        f.symm ⟨u.eval (toReal (progressionPoint b q i)), hug _⟩ := by
      apply f.injective
      apply Subtype.ext
      rw [f.apply_symm_apply]
      change (f (P.exp (v.logPolynomial (realPoint (boxPoint i)))) : N.G) = u.eval _
      rw [hexp, hive, boxProgression_point]
      rfl
    simp only [he, hF₁eq]
    exact largeMean_mono hA (hCf.trans h04) havg
  have hrecv := hInd A l e P Y' E' v η₁ F₁ hA (longEnough_subscale hA hn hlA)
    (controlledCount_mono hA h04 he) hcutP (height_mono hA (hD12.trans (h23.trans h34)) hE')
    hη₁ (hwt hη₁) hfreq₁ hvert (observable_mono hA (by dsimp [C₃, C₄]; omega) hF₁) havg₁
  have hb (i : Fin r) : |(b i : ℝ) - (q : ℝ)| ≤ Q A C₅ * n := by
    have hi := hsub (fun _ => ⟨0, hl⟩) i
    change (1 : ℤ) ≤ b i + (q : ℤ) * 0 ∧ b i + (q : ℤ) * 0 ≤ (n : ℤ) at hi
    simp only [mul_zero, add_zero] at hi
    have hb0 : (0 : ℝ) ≤ b i := by exact_mod_cast (by omega : 0 ≤ b i)
    have hbn : (b i : ℝ) ≤ n := by exact_mod_cast hi.2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hqA' := hqA.trans (InvSize.boundsMonotone A Cf C₅ hA hCf₅).2
    have hQ1 : 1 ≤ Q A C₅ := Real.one_le_exp (by unfold power; positivity)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have ht : Q A C₅ ≤ Q A C₅ * (n : ℝ) := le_mul_of_one_le_right (Real.exp_pos _).le hn1
      linarith
    · have ht : (n : ℝ) ≤ Q A C₅ * (n : ℝ) := le_mul_of_one_le_left (by positivity) hQ1
      linarith
  have hnq : (n : ℝ) / Q A C₅ ≤ (l : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      (InvSize.boundsMonotone A Cf C₅ hA hCf₅).2).trans hlA
  have hε' : SmoothAtScale B A C₅ n ε :=
    ⟨hε.1, fun β j => (hε.2 β j).trans (div_le_div_of_nonneg_right
      (InvSize.boundsMonotone A Cf C₅ hA hCf₅).2 (by positivity))⟩
  have hγ' : RationalPolynomial B A C₅ γ := by
    obtain ⟨Dγ, hDγ, hDγA, hDγZ⟩ := hγ
    exact ⟨Dγ, hDγ, hDγA.trans (InvSize.boundsMonotone A Cf C₅ hA hCf₅).2, hDγZ⟩
  exact hD N P M Y' d e n l B E' A J p ε u γ v η q b hA hs hcut hcutP
    (controlledCount_mono hA hC₅ hd) (controlledCount_mono hA (h04.trans h45) he)
    (height_mono hA hC₅ hstr) (height_mono hA (hD12.trans (h23.trans (h34.trans h45))) hE')
    (fun i j => entry_mono hA (h34.trans h45) (hJ₁ i j)) hε' hγ' hp hq
    (hqA.trans (InvSize.boundsMonotone A Cf C₅ hA hCf₅).2) hnq hb hive
    (horizontalConclusion_mono hA (le_max_right _ _) hrecv)

private theorem splitWithSubspaces (k r C : ℕ) : ∃ D : ℕ,
    ∀ (A : ℝ) (n d m : ℕ) (N : NilpotentLieGroup.{u,v})
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (p : AdaptedPolynomial M.toFilteredLieGroup r)
      (c : HorizontalSpace N ≃ₗ[ℝ] (Fin m → ℝ))
      (W₁ W₂ : Submodule ℝ (HorizontalSpace N)),
      2 ≤ A → 0 < n → B.structureConstantsHeightAtMost (Q A C) → p.eval 0 = 1 →
      ControlledHorizontalCoordinates B A C c → W₂ ≤ W₁ →
      ControlledSubspace A C (W₁.map c.toLinearMap) →
      ControlledSubspace A C (W₂.map c.toLinearMap) →
      (∀ β, 0 < totalDegree β.val → RjInQuotient A C n (totalDegree β.val)
        (W₁.map c.toLinearMap) (c (horizontalProjection N (p.coefficient β)))) →
      (∀ β, 2 ≤ totalDegree β.val → RjInQuotient A C n (totalDegree β.val)
        (W₂.map c.toLinearMap) (c (horizontalProjection N (p.coefficient β)))) →
      SplitConclusion B A D n (outsideSubspaces W₁ W₂) p := by
  obtain ⟨D, hD⟩ := InvOutside.split.{u,v} k r C
  refine ⟨D, ?_⟩
  intro A n d m N M B p c W₁ W₂ hA hn hB hp hc hle hW₁ hW₂ ha₁ ha₂
  refine hD N M d m n B A c (outsideSubspaces W₁ W₂) p hA hn hB hc
    (outsideSubspaces_antitone hle) ?_ hp ?_
  · intro i _ _
    unfold outsideSubspaces
    split
    · exact hW₁
    · exact hW₂
  · intro β hβ
    unfold outsideSubspaces
    split
    · exact ha₁ β hβ
    · exact ha₂ β (by omega)

open private controlled_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket

/-- The horizontal induction step when the original character sees a bracket
whose filtration weight exceeds the nilpotency class. -/
theorem heavy : heavyStatement.{u,v} := by
  classical
  intro k r s w hs hw hwk ih C
  have hs' : 0 < s := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨D, hD⟩ := Bracket.layerBases k C
    refine ⟨D, 0, ?_⟩
    intro A n d N M B p η F hA hn hd hcut hstr h₀ hp hne hwt hfreq hvert hF havg
    obtain ⟨_, _, m, c, hc, _⟩ := hD B A hA hd hstr
    refine ⟨⊥, m, c, hc, by simpa using controlled_bot hc.2.1, ?_, ?_⟩
    · intro β hβ
      simp [totalDegree] at hβ
    · intro X hX
      have he (j : Fin s) : horizontalProjection N (X j) = horizontalProjection N 0 := by
        rw [map_zero]
        simpa only [Submodule.mem_bot] using hX j
      rw [Bracket.horizontalBracket N s hs' hcut X (fun _ => 0) he,
        nestedMap_zero_coord N _ ⟨0, hs'⟩ rfl, map_zero]
  have ihSame (w' : ℕ) (hlo : s ≤ w') (hhi : w' < w) : HorizontalAt.{u,v} k r s w' :=
    ih s w' hs' hlo (hhi.le.trans hwk) (Or.inr ⟨rfl,hhi⟩)
  obtain ⟨E, L₁, hpair⟩ := pairedSeparatedReduction.{u,v} k r s w C hr hs hw ihSame
  let C₁ := max C E
  obtain ⟨E₁, hSplit⟩ := splitWithSubspaces.{u,v} k r C₁
  obtain ⟨E₂, L₂, hFreeze⟩ := splitFreeze.{u,v} s k r C E₁
  obtain ⟨E₃, L₃, hRecover⟩ := recoverFrozen.{u,v} k r s C₁ E₂ hs' (ihSame s le_rfl hw)
  let D := max E E₃
  refine ⟨D, max L₁ (max L₂ L₃), ?_⟩
  intro A n d N M B p η F hA hn hd hcut hstr h₀ hp hne hwt hfreq hvert hF havg
  obtain ⟨W₁, W₂, m, c, hle, hc, hW₁, hW₂, ha₁, ha₂, hMix⟩ :=
    hpair A n d N M B p η F hA (longEnough_mono hA (le_max_left _ _) hn)
      hd hcut hstr h₀ hp hne hwt hfreq hvert hF havg
  by_cases hgood : ∀ X : Fin s → N.Algebra, (∀ j, horizontalProjection N (X j) ∈ W₁) →
      η (leftNestedBracket N s X) = 0
  · exact horizontalConclusion_mono hA (le_max_left E E₃)
      ⟨W₁, m, c, hc, hW₁, ha₁, hgood⟩
  have hC : C ≤ C₁ := le_max_left _ _
  have hE : E ≤ C₁ := le_max_right _ _
  have hc₁ := horizontalCoordinates_mono hA hE hc
  have hW₁' := controlledSubspace_mono hA hE hW₁
  have hW₂' := controlledSubspace_mono hA hE hW₂
  have hspl := hSplit A n d m N M B p c W₁ W₂ hA hn.1 (height_mono hA hC hstr) h₀
    hc₁ hle hW₁' hW₂' (fun β hb => quotientApproximation_mono hA hE (ha₁ β hb))
    (fun β hb => quotientApproximation_mono hA hE (ha₂ β hb))
  have hfr := hFreeze A n d N M B p (outsideSubspaces W₁ W₂) F hA
    (longEnough_mono hA ((le_max_left L₂ L₃).trans (le_max_right _ _)) hn)
    hd hstr hcut hF havg hspl
  exact horizontalConclusion_mono hA (le_max_right E E₃)
    (hRecover A n d m N M B p η F c W₁ W₂ hA
      (longEnough_mono hA ((le_max_right L₂ L₃).trans (le_max_right _ _)) hn)
      (controlledCount_mono hA hC hd) hcut (height_mono hA hC hstr)
      (frequency_mono hA hC hfreq) hvert (observable_mono hA hC hF) hc₁ hW₁' hW₂'
      hMix hgood hfr)

end
end
end LocalUniformity.InvHeavy
