import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Residual
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.Ideal

namespace JointGeometry.Residual

noncomputable section

abbrev S := @Specs.JointGeometry.Residual.S
abbrev t := @Specs.JointGeometry.Residual.t
abbrev degreePiece := @Specs.JointGeometry.Residual.degreePiece
abbrev NoChartZero := @Specs.JointGeometry.Residual.NoChartZero
abbrev saturation := @Specs.JointGeometry.Residual.saturation
abbrev J := @Specs.JointGeometry.Residual.J
abbrev I := @Specs.JointGeometry.Residual.I
abbrev A := @Specs.JointGeometry.Residual.A
abbrev Admissible := @Specs.JointGeometry.Residual.Admissible
abbrev cutIdeal := @Specs.JointGeometry.Residual.cutIdeal
abbrev B := @Specs.JointGeometry.Residual.B
abbrev IsDecomposition := @Specs.JointGeometry.Residual.IsDecomposition
abbrev IsIsolated := @Specs.JointGeometry.Residual.IsIsolated
abbrev P := @Specs.JointGeometry.Residual.P
abbrev Q := @Specs.JointGeometry.Residual.Q
abbrev E := @Specs.JointGeometry.Residual.E
abbrev C := @Specs.JointGeometry.Residual.C
abbrev hilbertFunction := @Specs.JointGeometry.Residual.hilbertFunction
abbrev HasHilbertMultiplicity := @Specs.JointGeometry.Residual.HasHilbertMultiplicity
abbrev hilbertMultiplicity := @Specs.JointGeometry.Residual.hilbertMultiplicity
abbrev degree := @Specs.JointGeometry.Residual.degree
abbrev k := @Specs.JointGeometry.Residual.k
abbrev b := @Specs.JointGeometry.Residual.b
abbrev a := @Specs.JointGeometry.Residual.a

variable {K : Type*} [Field K] {n : ℕ}

/-- Contraction from the chart localization is precisely power saturation. -/
theorem mem_saturation_iff {L : Ideal (S K n)} {f : S K n} :
    f ∈ saturation L ↔ ∃ m : ℕ, t K n ^ m * f ∈ L := by
  change algebraMap (S K n) (Localization.Away (t K n)) f ∈
    L.map (algebraMap (S K n) (Localization.Away (t K n))) ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (t K n))]
  constructor
  · rintro ⟨x, hx, hxf⟩
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
    exact ⟨m, hxf⟩
  · rintro ⟨m, hm⟩
    exact ⟨t K n ^ m, (Submonoid.mem_powers_iff _ _).mpr ⟨m, rfl⟩, hm⟩

@[simp] theorem J_zero (G : List (S K n)) : J G 0 = ⊥ := by
  simp [J, Specs.JointGeometry.Residual.J]

@[simp] theorem I_zero (G : List (S K n)) : I G 0 = ⊥ := by
  change saturation (J G 0) = ⊥
  rw [J_zero]
  apply le_antisymm ?_ bot_le
  intro f hf
  obtain ⟨m, hm⟩ := mem_saturation_iff.mp hf
  have ht : t K n ≠ 0 := MvPolynomial.X_ne_zero _
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ ht)

/-- The three classes exhaust the components of the zero ideal. -/
theorem P_inf_Q_inf_E {H : Ideal (S K n)} {s : Finset (Ideal (S K n ⧸ H))}
    (hs : IsDecomposition H s) :
    C (Ideal.Quotient.mk H (t K n)) s ⊓ E (Ideal.Quotient.mk H (t K n)) s = ⊥ := by
  classical
  let τ := Ideal.Quotient.mk H (t K n)
  rw [← hs.2.2.1]
  refine le_antisymm ?_ (hs.2.2.1.symm ▸ bot_le)
  apply Finset.le_inf
  intro D hD
  by_cases hτ : τ ∈ D.radical
  · by_cases hD' : IsIsolated s D
    · have hQ : Q τ s ≤ D := Finset.inf_le (Finset.mem_filter.mpr ⟨hD, hτ, hD'⟩)
      exact (inf_le_left.trans inf_le_right).trans hQ
    · have hE : E τ s ≤ D := Finset.inf_le (Finset.mem_filter.mpr ⟨hD, hτ, hD'⟩)
      exact inf_le_right.trans hE
  · have hP : P τ s ≤ D := Finset.inf_le (Finset.mem_filter.mpr ⟨hD, hτ⟩)
    exact (inf_le_left.trans inf_le_left).trans hP

private theorem eventualPolynomial_unique {h : ℕ → ℕ} {p q : Polynomial ℚ}
    (hp : ∃ N : ℕ, ∀ j ≥ N, (h j : ℚ) = p.eval (j : ℚ))
    (hq : ∃ N : ℕ, ∀ j ≥ N, (h j : ℚ) = q.eval (j : ℚ)) :
    p = q := by
  obtain ⟨N, hN⟩ := hp
  obtain ⟨M, hM⟩ := hq
  let f (i : ℕ) : ℚ := ((max N M + i : ℕ) : ℚ)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (f := f) ?_).mono ?_
  · intro i j hij
    exact Nat.add_left_cancel (Nat.cast_injective hij : max N M + i = max N M + j)
  · rintro _ ⟨i, rfl⟩
    change p.eval (f i) = q.eval (f i)
    exact (hN _ ((le_max_left N M).trans (Nat.le_add_right _ _))).symm.trans
      (hM _ ((le_max_right N M).trans (Nat.le_add_right _ _)))

/-- Once the polynomial formula is established with a natural value, it
identifies the degree used in the exponent accounting. -/
theorem hilbertMultiplicity_eq {h : ℕ → ℕ} {l e : ℕ}
    (he : HasHilbertMultiplicity h l (e : ℚ)) :
    hilbertMultiplicity h l = e := by
  classical
  unfold hilbertMultiplicity Specs.JointGeometry.Residual.hilbertMultiplicity
  have hex : ∃ e' : ℕ, HasHilbertMultiplicity h l (e' : ℚ) := ⟨e, he⟩
  rw [dite_eq_left hex]
  have hc := hex.choose_spec
  obtain ⟨_, p, hp, _, _, hep⟩ := hc
  obtain ⟨_, q, hq, _, _, heq⟩ := he
  apply Nat.cast_injective (R := ℚ)
  rw [eventualPolynomial_unique hp hq] at hep
  exact hep.trans heq.symm

@[simp] theorem hilbertMultiplicity_zero (l : ℕ) : hilbertMultiplicity 0 l = 0 := by
  classical
  unfold hilbertMultiplicity Specs.JointGeometry.Residual.hilbertMultiplicity
  split
  · rename_i hex
    obtain ⟨e, _, q, hq, _, hqne, _⟩ := hex
    exact (hqne (eventualPolynomial_unique hq ⟨0, by simp⟩)).elim
  · rfl

/-- At positive finite dimension the ring degree uses exactly that dimension
in the Hilbert multiplicity formula. -/
theorem degree_eq_hilbertMultiplicity {R : Type*} [CommRing R] [Algebra K R]
    (f : S K n →ₐ[K] R) {l : ℕ} (hl : 0 < l)
    (hdim : ringKrullDim R = (l : WithBot ℕ∞)) :
    degree f = hilbertMultiplicity (hilbertFunction f) l := by
  classical
  have hex : ∃ l' : ℕ, 0 < l' ∧ ringKrullDim R = (l' : WithBot ℕ∞) :=
    ⟨l, hl, hdim⟩
  have heq := hex.choose_spec.2.symm.trans hdim
  have hdim_eq : hex.choose = l := by exact_mod_cast heq
  unfold degree Specs.JointGeometry.Residual.degree
  rw [dite_eq_left hex, hdim_eq]

@[simp] theorem degree_zero_ring {R : Type*} [CommRing R] [Algebra K R] [Subsingleton R]
    (f : S K n →ₐ[K] R) : degree f = 0 := by
  classical
  simp [degree, Specs.JointGeometry.Residual.degree, ringKrullDim_eq_bot_of_subsingleton]

@[simp] theorem b_zero (ks : ℕ → ℕ) : b ks 0 = 0 := rfl

@[simp] theorem a_zero (ks : ℕ → ℕ) : a ks 0 = 0 := rfl

theorem b_succ (ks : ℕ → ℕ) (i : ℕ) : b ks (i + 1) = 3 * b ks i + ks (i + 1) := rfl

theorem a_succ (ks : ℕ → ℕ) (i : ℕ) : a ks (i + 1) = a ks i + ks (i + 1) + b ks i := rfl

end

end JointGeometry.Residual
