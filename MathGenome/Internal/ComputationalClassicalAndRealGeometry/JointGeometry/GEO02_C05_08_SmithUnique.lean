import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MatrixForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_SmithUnique
import MathGenome.Internal.D05.M15.DeterminantLine.CauchyBinet

/-! Determinantal ideals and uniqueness of the integer Smith form. -/

namespace JointGeometry.SmithUnique

open scoped BigOperators
open Specs.JointGeometry.SmithUnique
open JointGeometry.MatrixForms

abbrev minorIdeal := @Specs.JointGeometry.SmithUnique.minorIdeal

-- Transfer Cauchy–Binet over the rationals along the injective integer cast.
private theorem minor_mul {m n l k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin l) ℤ) (I : Set.powersetCard (Fin m) k)
    (J : Set.powersetCard (Fin l) k) :
    minor (A * B) I J =
      ∑ S : Set.powersetCard (Fin n) k, minor A I S * minor B S J := by
  classical
  let f := Int.castRingHom ℚ
  have bridge {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ)
      (U : Set.powersetCard (Fin a) k) (V : Set.powersetCard (Fin b) k) :
      f (minor M U V) = minor (M.map f) U V := by
    unfold minor
    exact f.map_det _
  apply (Int.cast_injective (α := ℚ))
  change f (minor (A * B) I J) = f _
  rw [bridge, Matrix.map_mul, map_sum]
  simp_rw [map_mul, bridge]
  have h := D05.M15.DeterminantLine.CauchyBinet.cauchy_binet (A.map f) (B.map f) k I J
  have det_bridge (M : Matrix (Fin k) (Fin k) ℚ) : D05.M05.determinant M = M.det :=
    D05.M05.DetDefinition.matrix_det_bridge M
  simpa only [minor, det_bridge] using h

private theorem minor_mem {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Set.powersetCard (Fin m) k) (J : Set.powersetCard (Fin n) k) :
    minor A I J ∈ minorIdeal A k :=
  Ideal.subset_span ⟨(I, J), rfl⟩

private theorem minorIdeal_mul_le {m n l k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin l) ℤ)
    (L : Ideal ℤ)
    (h : ∀ S : Set.powersetCard (Fin n) k,
      ∀ (I : Set.powersetCard (Fin m) k) (J : Set.powersetCard (Fin l) k),
        minor A I S * minor B S J ∈ L) :
    minorIdeal (A * B) k ≤ L := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨I, J⟩, rfl⟩
  change minor (A * B) I J ∈ L
  rw [minor_mul]
  exact Submodule.sum_mem _ (fun S _ => h S I J)

private theorem minorIdeal_left_le {m n k : ℕ}
    (P : Matrix (Fin m) (Fin m) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    minorIdeal (P * A) k ≤ minorIdeal A k :=
  minorIdeal_mul_le P A _ fun S I J => Ideal.mul_mem_left _ (minor P I S) (minor_mem A S J)

private theorem minorIdeal_right_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) :
    minorIdeal (A * Q) k ≤ minorIdeal A k :=
  minorIdeal_mul_le A Q _ fun S I J => by
    rw [mul_comm]
    exact Ideal.mul_mem_left _ (minor Q S J) (minor_mem A I S)

/-- Left and right unimodular multiplications preserve all determinantal ideals. -/
theorem minorIdeal_invariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnimodular P) (hQ : IsUnimodular Q) (k : ℕ) :
    minorIdeal (P * A * Q) k = minorIdeal A k := by
  obtain ⟨U, _, hUP⟩ := hP
  obtain ⟨V, hQV, _⟩ := hQ
  apply le_antisymm
  · exact (minorIdeal_right_le (P * A) Q).trans (minorIdeal_left_le P A)
  · have h : U * (P * A * Q) * V = A := by
      rw [Matrix.mul_assoc U, Matrix.mul_assoc (P * A) Q V, hQV,
        Matrix.mul_one, ← Matrix.mul_assoc, hUP, Matrix.one_mul]
    calc
      minorIdeal A k = minorIdeal (U * (P * A * Q) * V) k := by rw [h]
      _ ≤ minorIdeal (P * A * Q) k :=
        (minorIdeal_right_le _ _).trans (minorIdeal_left_le _ _)


/-- The rational rank is unchanged by the same transformations. -/
theorem rank_invariant : rankInvariant := by
  intro m n A P Q hP hQ
  let f := Int.castRingHom ℚ
  have det_ne {t : ℕ} (U : Matrix (Fin t) (Fin t) ℤ) (hU : IsUnimodular U) :
      (U.map f).det ≠ 0 := by
    change (f.mapMatrix U).det ≠ 0
    rw [← f.map_det]
    rcases (isUnimodular_iff_det U).mp hU with h | h <;> rw [h] <;> simp [f]
  change ((P * A * Q).map f).rank = (A.map f).rank
  simp only [Matrix.map_mul]
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (det_ne Q hQ),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (det_ne P hP)]

private structure SmithShape {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (r : ℕ) : Prop where
  bound : r ≤ min m n
  positive : ∀ i : ℕ, i < r → 0 < diagonalEntry D i
  step : ∀ i : ℕ, i + 1 < r → diagonalEntry D i ∣ diagonalEntry D (i + 1)
  zero : ∀ (i : Fin m) (j : Fin n), (i.val ≠ j.val ∨ r ≤ i.val) → D i j = 0

private theorem diagonalEntry_eq {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) (h : i.val = j.val) : diagonalEntry D i.val = D i j := by
  have hi : i.val < min m n := lt_min i.isLt (h ▸ j.isLt)
  rw [diagonalEntry, dite_eq_left hi]
  congr 1
  exact Fin.ext h

private theorem smithShape {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : IsSmithForm D) : ∃ r : ℕ, SmithShape D r := by
  obtain ⟨r, hp, hd, hz⟩ := h
  have hr := Nat.le_of_lt_succ r.isLt
  refine ⟨r.val, hr, ?_, ?_, hz⟩
  · intro i hi
    have hi' := hi.trans_le hr
    rw [diagonalEntry, dite_eq_left hi']
    exact hp ⟨i, hi'⟩ hi
  · intro i hi
    have hi' := hi.trans_le hr
    have hi₀ := (Nat.lt_succ_self i).trans hi'
    rw [diagonalEntry, dite_eq_left hi₀, diagonalEntry, dite_eq_left hi']
    exact hd ⟨i, hi₀⟩ ⟨i + 1, hi'⟩ rfl hi

private theorem diagonalEntry_zero {m n r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) {i : ℕ} (hi : r ≤ i) : diagonalEntry D i = 0 := by
  unfold diagonalEntry
  split
  · exact h.zero _ _ (Or.inr hi)
  · rfl

private theorem diagonalEntry_dvd {m n r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) {i j : ℕ} (hij : i ≤ j) :
    diagonalEntry D i ∣ diagonalEntry D j := by
  by_cases hj : j < r
  · induction j, hij using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j hij ih =>
      exact (ih (Nat.lt_of_succ_lt hj)).trans (h.step j hj)
  · rw [diagonalEntry_zero h (Nat.le_of_not_gt hj)]
    exact dvd_zero _

private theorem le_of_increasing {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f)
    (i : Fin k) : i.val ≤ f i := by
  have aux (t : ℕ) (ht : t < k) : t ≤ f ⟨t, ht⟩ := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have ht' : t < k := (Nat.lt_succ_self t).trans ht
      have h := hf (show (⟨t, ht'⟩ : Fin k) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
      have hle := ih ht'
      omega
  exact aux i.val i.isLt

private theorem smith_minor {m n k r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) (I : Set.powersetCard (Fin m) k)
    (J : Set.powersetCard (Fin n) k) :
    minor D I J =
      if ∀ i, (I.val.orderEmbOfFin I.prop i).val = (J.val.orderEmbOfFin J.prop i).val
      then ∏ i, diagonalEntry D (I.val.orderEmbOfFin I.prop i).val else 0 := by
  classical
  let a := I.val.orderEmbOfFin I.prop
  let b := J.val.orderEmbOfFin J.prop
  have ha := Fin.val_strictMono.comp a.strictMono
  have hb := Fin.val_strictMono.comp b.strictMono
  change (D.submatrix a b).det =
    if ∀ i, (a i).val = (b i).val then ∏ i, diagonalEntry D (a i).val else 0
  split_ifs with hab
  · have hdiag : D.submatrix a b = Matrix.diagonal (fun i => diagonalEntry D (a i).val) := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst j
        exact (diagonalEntry_eq D _ _ (hab i)).symm
      · exact h.zero _ _ (Or.inl fun e => hij (ha.injective (e.trans (hab j).symm)))
    rw [hdiag, Matrix.det_diagonal]
  · -- A nonzero Leibniz term would match the sorted positions in order.
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    suffices hp : ∏ i, D (a (σ i)) (b i) = 0 by
      simp only [Matrix.submatrix_apply, hp, mul_zero]
    by_contra hn
    have hσ (i : Fin k) : (a (σ i)).val = (b i).val := by
      by_contra hne
      exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (h.zero _ _ (Or.inl hne)))
    have hmono : StrictMono (σ : Fin k → Fin k) := by
      intro i j hij
      apply ha.lt_iff_lt.mp
      change (a (σ i)).val < (a (σ j)).val
      rw [hσ, hσ]
      exact hb hij
    exact hab (fun i => by simpa only [hmono.apply_eq (x := i)] using hσ i)

private def initialIndices {k n : ℕ} (h : k ≤ n) : Set.powersetCard (Fin n) k :=
  ⟨Finset.univ.map (Fin.castLEOrderEmb h).toEmbedding, by simp⟩

private theorem initialIndices_orderEmb {k n : ℕ} (h : k ≤ n) :
    ((initialIndices h).val.orderEmbOfFin (initialIndices h).prop : Fin k → Fin n) =
      Fin.castLE h := by
  symm
  apply Finset.orderEmbOfFin_unique _ _ (Fin.strictMono_castLE h)
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem minor_initial {m n k r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) (hm : k ≤ m) (hn : k ≤ n) :
    minor D (initialIndices hm) (initialIndices hn) =
      ∏ i ∈ Finset.range k, diagonalEntry D i := by
  classical
  rw [smith_minor h]
  simp only [initialIndices_orderEmb, Fin.val_castLE]
  rw [ite_eq_left (fun _ => True.intro)]
  exact Fin.prod_univ_eq_prod_range (diagonalEntry D) k

private theorem minor_eq_zero_above {m n k r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) (hk : r < k) (I : Set.powersetCard (Fin m) k)
    (J : Set.powersetCard (Fin n) k) : minor D I J = 0 := by
  classical
  rw [smith_minor h]
  split_ifs
  case neg => rfl
  let i : Fin k := ⟨r, hk⟩
  let a := I.val.orderEmbOfFin I.prop
  have hi : r ≤ (a i).val := le_of_increasing _ (Fin.val_strictMono.comp a.strictMono) i
  exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonalEntry_zero h hi)

private theorem prefix_positive {m n r k : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) (hk : k ≤ r) :
    0 < ∏ i ∈ Finset.range k, diagonalEntry D i :=
  Finset.prod_pos fun i hi => h.positive i ((Finset.mem_range.mp hi).trans_le hk)

private theorem minorIdeal_smith {m n k r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) (hk : k ≤ r) :
    minorIdeal D k = Ideal.span {(∏ i ∈ Finset.range k, diagonalEntry D i)} := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨I, J⟩, rfl⟩
    change minor D I J ∈ _
    apply Ideal.mem_span_singleton.mpr
    rw [smith_minor h]
    split_ifs
    · rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      exact diagonalEntry_dvd h
        (le_of_increasing _ (Fin.val_strictMono.comp (I.val.orderEmbOfFin I.prop).strictMono) i)
    · exact dvd_zero _
  · rw [Ideal.span_singleton_le_iff_mem,
      ← minor_initial h (hk.trans (h.bound.trans (Nat.min_le_left _ _)))
        (hk.trans (h.bound.trans (Nat.min_le_right _ _)))]
    exact minor_mem _ _ _


private theorem smithShape_rank {m n r : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (h : SmithShape D r) : (D.map (Int.castRingHom ℚ)).rank = r := by
  let f := Int.castRingHom ℚ
  let A := D.map f
  let hm := h.bound.trans (Nat.min_le_left m n)
  let hn := h.bound.trans (Nat.min_le_right m n)
  let I := initialIndices hm
  let J := initialIndices hn
  apply le_antisymm
  · have hr : Function.support A.row ⊆ I.val := by
      intro i hi
      by_contra hni
      have hir : r ≤ i.val := by
        by_contra hlt
        apply hni
        exact Finset.mem_map.mpr ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      apply hi
      funext j
      change f (D i j) = 0
      rw [h.zero _ _ (Or.inr hir), map_zero]
    exact (A.rank_le_card_of_support_subset I.val hr).trans_eq I.prop
  · let a := I.val.orderEmbOfFin I.prop
    let b := J.val.orderEmbOfFin J.prop
    have hd : (A.submatrix a b).det ≠ 0 := by
      change (f.mapMatrix (D.submatrix a b)).det ≠ 0
      rw [← f.map_det]
      apply (Int.cast_injective (α := ℚ)).ne
      change minor D I J ≠ 0
      rw [minor_initial h hm hn]
      exact (prefix_positive h le_rfl).ne'
    simpa only [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] using A.rank_submatrix_le a b

/-- The diagonal support and the positive generators are determined through the rank. -/
theorem smith_invariants : smithInvariants := by
  intro m n D hD
  obtain ⟨r, h⟩ := smithShape hD
  dsimp only
  rw [smithShape_rank h]
  refine ⟨?_, fun k hk => ⟨prefix_positive h hk, minorIdeal_smith h hk⟩, ?_⟩
  · intro i
    refine ⟨fun hn => Nat.lt_of_not_ge fun hi => hn (diagonalEntry_zero h hi), ?_⟩
    exact fun hi => (h.positive i hi).ne'
  · intro k hk
    apply le_antisymm _ bot_le
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨I, J⟩, rfl⟩
    change minor D I J ∈ (⊥ : Ideal ℤ)
    rw [minor_eq_zero_above h hk]
    exact Ideal.zero_mem _

private theorem smith_eq_of_minorIdeals {m n : ℕ} {D E : Matrix (Fin m) (Fin n) ℤ}
    (hD : IsSmithForm D) (hE : IsSmithForm E) (heq : ∀ k, minorIdeal D k = minorIdeal E k) :
    D = E := by
  obtain ⟨r, hr⟩ := smithShape hD
  obtain ⟨s, hs⟩ := smithShape hE
  have nonzero {A : Matrix (Fin m) (Fin n) ℤ} {t k : ℕ}
      (h : SmithShape A t) (hk : k ≤ t) : minorIdeal A k ≠ ⊥ := by
    intro hz
    have hm := minor_mem A (initialIndices (hk.trans (h.bound.trans (Nat.min_le_left _ _))))
      (initialIndices (hk.trans (h.bound.trans (Nat.min_le_right _ _))))
    rw [hz, minor_initial h] at hm
    exact (prefix_positive h hk).ne' (by simpa only [Ideal.mem_bot] using hm)
  obtain ⟨_, _, hzD⟩ := smith_invariants D hD
  obtain ⟨_, _, hzE⟩ := smith_invariants E hE
  rw [smithShape_rank hr] at hzD
  rw [smithShape_rank hs] at hzE
  have hrs : r = s := by
    rcases lt_trichotomy r s with h | h | h
    · exact (nonzero hs le_rfl ((heq s).symm.trans (hzD s h))).elim
    · exact h
    · exact (nonzero hr le_rfl ((heq r).trans (hzE r h))).elim
  subst s
  have prefix_eq (k : ℕ) (hk : k ≤ r) :
      (∏ i ∈ Finset.range k, diagonalEntry D i) = ∏ i ∈ Finset.range k, diagonalEntry E i := by
    have h := heq k
    rw [minorIdeal_smith hr hk, minorIdeal_smith hs hk] at h
    have hd₁ := Ideal.span_singleton_le_span_singleton.mp h.le
    have hd₂ := Ideal.span_singleton_le_span_singleton.mp h.ge
    have ha := congrArg (fun i : ℕ => (i : ℤ)) (Int.natAbs_eq_of_dvd_dvd hd₂ hd₁)
    simpa only [Int.natAbs_of_nonneg (prefix_positive hr hk).le,
      Int.natAbs_of_nonneg (prefix_positive hs hk).le] using ha
  ext i j
  by_cases hij : i.val = j.val
  · rw [← diagonalEntry_eq D i j hij, ← diagonalEntry_eq E i j hij]
    by_cases hi : i.val < r
    · have h := prefix_eq (i.val + 1) (Nat.succ_le_of_lt hi)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← prefix_eq i.val hi.le] at h
      exact mul_left_cancel₀ (prefix_positive hr hi.le).ne' h
    · rw [diagonalEntry_zero hr (Nat.le_of_not_gt hi),
        diagonalEntry_zero hs (Nat.le_of_not_gt hi)]
  · rw [hr.zero _ _ (Or.inl hij), hs.zero _ _ (Or.inl hij)]

/-- Any two Smith forms certified for one integer matrix are equal. -/
theorem smith_unique : smithUnique := by
  intro m n A D E P P' Q Q' hP hP' hQ hQ' hD hE hsD hsE
  apply smith_eq_of_minorIdeals hsD hsE
  intro k
  rw [hD, hE]
  exact (minorIdeal_invariant A P Q hP hQ k).trans
    (minorIdeal_invariant A P' Q' hP' hQ' k).symm

end JointGeometry.SmithUnique
