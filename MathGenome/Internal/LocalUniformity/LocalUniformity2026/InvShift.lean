import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvShift
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
import Mathlib.LinearAlgebra.Basis.Prod
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
namespace LocalUniformity.InvShift

open InvShiftSpec InvSizeSpec InvExtensionSpec InvMultidegreeDataSpec InvPolySpec
open InvVerticalSpec InvUnitSpec

noncomputable section
universe u v

variable {N : NilpotentLieGroup.{u,v}} {t d : ℕ} {M : FilteredNilmanifold N t}

theorem topLayer_eq (B : AdaptedIntegralBasis M d) :
    (topLayer B : Set N.Algebra) = M.lieLayer t :=
  (B.adapted_tail t).choose_spec.2.symm

theorem topLayer_rational_central (B : AdaptedIntegralBasis M d) :
    IsRationalCentralSpace M (topLayer B) := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N t M.toFilteredLieGroup
  refine ⟨?_, M.layer t, ⟨M.connected t, M.rational t⟩, topLayer_eq B⟩
  intro Z Y
  have hZ : (Z : N.Algebra) ∈ L.layer t := by
    rw [← SetLike.mem_coe, (hL t).1]
    change (Z : N.Algebra) ∈ M.lieLayer t
    rw [← topLayer_eq B]
    exact Z.property
  have hY : Y ∈ L.layer 1 := by rw [L.layer_one]; trivial
  have h := L.bracket_mem t 1 hZ hY
  rw [L.trivial (t + 1) (by omega)] at h
  simpa using h

open private exp_add_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private phase_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit

private theorem conjugate_norm (z : ℂ) : ‖conjugate z‖ = ‖z‖ := by
  simp [conjugate]

theorem shift_degree_one (B : AdaptedIntegralBasis M d) (ht : t = 1)
    (g : M.AdaptedPolynomial) (η : topLayer B →ₗ[ℝ] ℝ) (F F' : M.Quotient → ℂ)
    {s C : ℕ} {A : ℝ} (hA : 2 ≤ A) (hs : N.lowerCentral (s + 1) = ⊥)
    (hF : ControlledObservable B A C F) (hF' : ControlledObservable B A C F')
    (hη : HasVerticalFrequency M η F) (hη' : HasVerticalFrequency M η F') (x : ℤ) :
    ControlledTest.{u,v} A (C + 1) (t - 1) (fun n =>
      F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) *
        conjugate (F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ))))) := by
  subst t
  have hall (Z : N.Algebra) : Z ∈ topLayer B := by
    rw [← SetLike.mem_coe, topLayer_eq B]
    change N.exp Z ∈ M.layer 1
    rw [M.layer_one]
    trivial
  let slope : topLayer B := ⟨g.coefficient 1, hall _⟩
  let eval := FilteredLieGroup.AdaptedPolynomial.eval g
  have ev (r : ℝ) : eval r = N.exp (g.coefficient 0 + r • (slope : N.Algebra)) := by
    simp [eval, FilteredLieGroup.AdaptedPolynomial.eval, Fin.sum_univ_two, slope]
  have ev_add (n y : ℝ) : eval (n + y) = N.exp (((n : ℝ) • slope : topLayer B) : N.Algebra) * eval y := by
    rw [ev, ev, ← exp_add_of_lie_eq_zero N hs (hη.1 (n • slope) _)]
    congr 1
    change _ = n • (slope : N.Algebra) + _
    rw [add_smul]
    abel
  have hnorm : ∀ z : ℝ, additivePhase z * (starRingEnd ℂ) (additivePhase z) = 1 := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    norm_num
  have hq : Q A C * Q A C ≤ Q A (C + 1) := by
    simp only [Q, ← Real.exp_add, Real.exp_le_exp, power, pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ A ^ C by positivity) (show 0 ≤ A - 2 by linarith)]
  obtain ⟨b, l, hb, hl, hbl, hFb, _⟩ := hF
  obtain ⟨b', l', hb', hl', hbl', hFb', _⟩ := hF'
  change ∃ z : ℂ, ‖z‖ ≤ Q A (C + 1) ∧ _
  refine ⟨F (QuotientGroup.mk (eval x)) * conjugate (F' (QuotientGroup.mk (eval 0))), ?_, ?_⟩
  · rw [norm_mul, conjugate_norm]
    exact (mul_le_mul ((hFb _).trans (le_trans (le_add_of_nonneg_right hl) hbl))
      ((hFb' _).trans (le_trans (le_add_of_nonneg_right hl') hbl'))
      (norm_nonneg _) (le_of_lt (Real.exp_pos _))).trans hq
  · intro n
    change F (QuotientGroup.mk (eval ((n + x : ℤ) : ℝ))) *
        conjugate (F' (QuotientGroup.mk (eval (n : ℝ)))) = _
    have ev₀ : eval (n : ℝ) = N.exp (((n : ℝ) • slope : topLayer B) : N.Algebra) * eval 0 := by
      simpa using ev_add (n : ℝ) 0
    rw [Int.cast_add, ev_add (n : ℝ) (x : ℝ), ev₀]
    change F (N.exp (((n : ℝ) • slope : topLayer B) : N.Algebra) • QuotientGroup.mk (eval x)) *
      conjugate (F' (N.exp (((n : ℝ) • slope : topLayer B) : N.Algebra) • QuotientGroup.mk (eval 0))) = _
    rw [hη.2.2, hη'.2.2]
    change (_ * _) * (starRingEnd ℂ) (_ * _) = _
    rw [map_mul]
    rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring]
    rw [hnorm, one_mul]
    rfl

open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem rationalHeight_abs {z H : ℝ} (h : RationalEntryHeightAtMost z H) :
    |z| ≤ H := by
  obtain ⟨q, rfl, hq⟩ := h
  exact (rational_norm_le_height q).trans hq

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) :
    Q A C ≤ Q A D := (InvSize.boundsMonotone A C D hA h).2

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    Q A C * Q A C ≤ Q A (C + 1) := by
  simp only [Q, ← Real.exp_add, Real.exp_le_exp, power, pow_succ]
  nlinarith [mul_nonneg (show 0 ≤ A ^ C by positivity) (show 0 ≤ A - 2 by linarith)]

private theorem one_le_Q {A : ℝ} (hA : 2 ≤ A) (C : ℕ) : 1 ≤ Q A C := by
  unfold Q power
  exact Real.one_le_exp (by positivity)

private theorem ControlledTest.mono {A : ℝ} (hA : 2 ≤ A) {C D t : ℕ} (h : C ≤ D)
    {f : ℤ → ℂ} (hf : ControlledTest.{u,v} A C t f) : ControlledTest.{u,v} A D t f := by
  unfold ControlledTest at *
  split at hf <;> rename_i ht <;> simp only [ht, ite_true, ite_false] at *
  · obtain ⟨z, hz, heq⟩ := hf
    exact ⟨z, hz.trans (Q_mono hA h), heq⟩
  · obtain ⟨N, d, M, B, g, F, ⟨hd, m, hm, hmq, hr⟩, ⟨s, l, hs, hl, hsl, hb, hL⟩, heq⟩ := hf
    exact ⟨N, d, M, B, g, F,
      ⟨hd.trans ((InvSize.boundsMonotone A C D hA h).1), m, hm, hmq.trans (Q_mono hA h), hr⟩,
      ⟨s, l, hs, hl, hsl.trans (Q_mono hA h), hb, hL⟩, heq⟩

private theorem topLayer_basis (B : AdaptedIntegralBasis M d) :
    ∃ e ≤ d, ∃ a : Module.Basis (Fin e) ℝ (topLayer B),
      ∀ i, ∃ j, (a i : N.Algebra) = B.basis j := by
  classical
  let J := {j : Fin d // (B.adapted_tail t).choose ≤ j.val}
  let e := Fintype.card J
  let j : Fin e ≃ J := (Fintype.equivFin J).symm
  have hrange : Set.range (fun i : J => B.basis i.val) =
      B.basis '' {i : Fin d | (B.adapted_tail t).choose ≤ i.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hli : LinearIndependent ℝ (fun i : J => B.basis i.val) :=
    B.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span ℝ (Set.range (fun i : J => B.basis i.val)) = topLayer B := by
    rw [hrange]
    rfl
  let a := (Module.Basis.span hli).reindex j.symm
  refine ⟨e, Fintype.card_le_of_injective Subtype.val Subtype.val_injective |>.trans_eq
    (Fintype.card_fin d), ?_⟩
  refine ⟨a.map (LinearEquiv.ofEq _ _ hspan), ?_⟩
  intro i
  exact ⟨(j i).val, by simp [a]⟩

private theorem coordHeight (B : AdaptedIntegralBasis M d) {A : ℝ} (hA : 2 ≤ A) (C : ℕ) :
    ∀ i j, RationalEntryHeightAtMost (B.basis.repr (B.basis i) j) (Q A C) := by
  classical
  intro i j
  by_cases hij : j = i
  · subst j
    exact ⟨1, by simp, by simpa [rationalHeight] using one_le_Q hA C⟩
  · exact ⟨0, by simp [hij], by simpa [rationalHeight] using one_le_Q hA C⟩

private theorem component_controlled
    (B : AdaptedIntegralBasis M d) {m C : ℕ} {A : ℝ}
    {Θ : M.Quotient → EuclideanSpace ℂ (Fin m)}
    (hΘ : ControlledVectorObservable B A C Θ) (j : Fin m) :
    ControlledObservable B A C (fun z => Θ z j) := by
  obtain ⟨b, l, hb, hl, hbl, hS, hL⟩ := hΘ.2
  refine ⟨b, l, hb, hl, hbl, fun z => (PiLp.norm_apply_le _ j).trans (hS z), ?_⟩
  intro x y
  exact (PiLp.norm_apply_le (Θ x - Θ y) j).trans (hL x y)

private def ShiftAtDegree.{a,b} (s t C : ℕ) : Prop :=
  ∃ D : ℕ,
  ∀ (A : ℝ) (N : NilpotentLieGroup.{a,b}) (d : ℕ) (M : FilteredNilmanifold N t)
    (B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial)
    (η : topLayer B →ₗ[ℝ] ℝ) (F F' : M.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledModel B A C →
    ControlledObservable B A C F → ControlledObservable B A C F' →
    HasVerticalFrequency M η F → HasVerticalFrequency M η F' →
    ∀ x : ℤ, ControlledTest.{a,b} A D (t - 1) (fun n =>
      F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) *
        conjugate (F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))))

private def SplitShiftAtDegree.{a,b} (s t C P : ℕ) : Prop :=
  ∃ D : ℕ,
  ∀ (A : ℝ) (N : NilpotentLieGroup.{a,b}) (d : ℕ) (M : FilteredNilmanifold N t)
    (B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial) (F : M.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledModel B A C →
    ControlledObservable B A C F →
    ∃ (m : ℕ) (b : Fin m → ℤ → ℂ) (c : Fin m → ℤ → ℤ → ℂ),
      (m : ℝ) ≤ Q A D ∧
      (∀ i, ControlledTest.{a,b} A D t (b i)) ∧
      (∀ i x, ControlledTest.{a,b} A D (t - 1) (c i x)) ∧
      ∀ x n : ℤ,
        ‖F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) -
          ∑ i, b i n * c i x n‖ ≤ precision A P

/-- The Fourier approximation and unit-vector insertion lift the degree reduction
for equal frequencies to the splitting assertion for arbitrary observables. -/
private theorem splitShiftAtDegree_of_shift (s t C P : ℕ) (ht : 0 < t)
    (reduce : ∀ J, ShiftAtDegree.{u,v} s t J) : SplitShiftAtDegree.{u,v} s t C P := by
  classical
  unfold SplitShiftAtDegree
  simp only [ShiftAtDegree] at reduce
  obtain ⟨R, hFou⟩ := InvVertical.expansion.{u,v} s t C P
  let K := max C R
  obtain ⟨U, hUnit⟩ := InvUnit.existsUnitVector.{u,v} s t K
  let J := max (C + 1) U
  obtain ⟨V, hReduce⟩ := reduce J
  let D := max (max C U) (max V (max R U + 1))
  refine ⟨D, ?_⟩
  intro A N d M B g F hA hs hB hF
  obtain ⟨e, he, a, ha⟩ := topLayer_basis B
  have hcentr := topLayer_rational_central B
  have haC : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C) := by
    intro i j
    obtain ⟨k, hk⟩ := ha i
    rw [hk]
    exact coordHeight B hA C k j
  have hBr : B.structureConstantsHeightAtMost (Q A C) := by
    obtain ⟨H, _, hH, hBQ⟩ := hB.2
    intro i j k
    obtain ⟨q, hq, hqH⟩ := hBQ i j k
    exact ⟨q, hq, hqH.trans hH⟩
  have hF' : ObservableBounds B (Q A C) (Q A C) F := by
    obtain ⟨b, l, hb, hl, hbl, hbF, hlF⟩ := hF
    exact ⟨fun z => (hbF z).trans (by linarith),
      fun x y => (hlF x y).trans (mul_le_mul_of_nonneg_right (by linarith)
        (quotientDistance_nonneg B _ _))⟩
  obtain ⟨m, η, G, hm, happ, hG, _⟩ :=
    hFou A N d e M B (topLayer B) a F hA hs hcentr ⟨hB.1, hBr, haC⟩ hF'
  have upgrade (T : ℕ) (h : C ≤ T) : ControlledModel B A T := by
    obtain ⟨H, hH, hHQ, hb⟩ := hB.2
    exact ⟨hB.1.trans (InvSize.boundsMonotone A C T hA h).1, H, hH,
      hHQ.trans (Q_mono hA h), hb⟩
  have hcentral : ControlledCentralBasis B A K a := by
    have hcount : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast he
    exact ⟨hcount.trans (upgrade K (le_max_left ..)).1,
      fun i j => let ⟨q, hq, hqh⟩ := haC i j
                 ⟨q, hq, hqh.trans (Q_mono hA (le_max_left C R))⟩, hcentr.1⟩
  have hUnits (i : Fin m) :=
    hUnit A hA N d e M B (topLayer B) a (η i) hs (upgrade K (le_max_left ..))
      hcentral (hG i).1.2.1
      (fun j => (rationalHeight_abs ((hG i).2.1 j)).trans (Q_mono hA (le_max_right C R)))
  choose k Θ hΘ hunit hfreq using hUnits
  have goodG (i : Fin m) : ControlledObservable B A J (G i) := by
    refine ⟨Q A C, Q A C, (Real.exp_pos _).le, (Real.exp_pos _).le, ?_,
      (hG i).2.2.1, (hG i).2.2.2⟩
    calc
      Q A C + Q A C ≤ Q A C * Q A C := by
        have hq : 2 ≤ Q A C := by
          have he := Real.add_one_le_exp (power A C)
          have hp : 1 ≤ A ^ C := one_le_pow₀ (by linarith)
          exact (show 2 ≤ power A C + 1 by unfold power; linarith).trans he
        nlinarith [mul_nonneg (Real.exp_pos (power A C)).le (sub_nonneg.mpr hq)]
      _ ≤ Q A (C + 1) := Q_mul_le hA C
      _ ≤ Q A J := Q_mono hA (le_max_left ..)
  let ι := Σ i : Fin m, Fin (k i)
  let m' := Fintype.card ι
  let j : Fin m' ≃ ι := (Fintype.equivFin ι).symm
  let eval := fun n : ℤ => (QuotientGroup.mk
    (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)) : M.Quotient)
  let b : ι → ℤ → ℂ := fun i n => Θ i.1 (eval n) i.2
  let c : ι → ℤ → ℤ → ℂ := fun i x n => G i.1 (eval (n + x)) * conjugate (b i n)
  refine ⟨m', b ∘ j, c ∘ j, ?_, ?_, ?_, ?_⟩
  · have hcard : (m' : ℝ) = ∑ i : Fin m, (k i : ℝ) := by
      simp [m', ι, Fintype.card_sigma]
    have hE : max R U + 1 ≤ D := le_trans (le_max_right ..) (le_max_right ..)
    rw [hcard]
    calc
      (∑ i : Fin m, (k i : ℝ)) ≤ ∑ _ : Fin m, Q A U :=
        Finset.sum_le_sum fun i _ => (hΘ i).1
      _ = (m : ℝ) * Q A U := by simp
      _ ≤ Q A (max R U) * Q A (max R U) :=
        mul_le_mul (hm.trans (Q_mono hA (le_max_left ..))) (Q_mono hA (le_max_right ..))
          (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ Q A (max R U + 1) := Q_mul_le hA _
      _ ≤ Q A D := Q_mono hA hE
  · intro i
    apply ControlledTest.mono hA (show max C U ≤ D from le_max_left ..)
    unfold ControlledTest
    rw [ite_eq_right (Nat.ne_of_gt ht)]
    refine ⟨N, d, M, B, g, (fun z => Θ (j i).1 z (j i).2), upgrade _ (le_max_left ..), ?_, fun _ => rfl⟩
    obtain ⟨b, l, hb, hl, hbl, hS, hL⟩ := component_controlled B (hΘ (j i).1) (j i).2
    exact ⟨b, l, hb, hl, hbl.trans (Q_mono hA (le_max_right ..)), hS, hL⟩
  · intro i x
    have hc : ControlledObservable B A J (fun z => Θ (j i).1 z (j i).2) := by
      obtain ⟨b, l, hb, hl, hbl, hS, hL⟩ := component_controlled B (hΘ (j i).1) (j i).2
      exact ⟨b, l, hb, hl, hbl.trans (Q_mono hA (le_max_right ..)), hS, hL⟩
    have hη : HasVerticalFrequency M (η (j i).1) (fun z => Θ (j i).1 z (j i).2) :=
      ⟨(hfreq (j i).1).1, (hfreq (j i).1).2.1, fun z y => (hfreq (j i).1).2.2 z y (j i).2⟩
    exact ControlledTest.mono hA (show V ≤ D from le_trans (le_max_left ..) (le_max_right ..))
      (hReduce A N d M B g _ _ _ hA hs (upgrade J (by dsimp [J]; omega))
        (goodG (j i).1) hc (hG (j i).1).1 hη x)
  · intro x n
    have ins (i : Fin m) : G i (eval (n + x)) =
        ∑ r : Fin (k i), (G i (eval (n + x)) * conjugate (Θ i (eval n) r)) * Θ i (eval n) r := by
      exact InvUnit.insertion M.Quotient (k i) (fun _ => G i (eval (n + x))) (Θ i)
        (hunit i) (eval n)
    have hsum : (∑ i : Fin m', (b ∘ j) i n * (c ∘ j) i x n) = ∑ i : Fin m, G i (eval (n + x)) := by
      change (∑ i : Fin m', (fun z : ι => b z n * c z x n) (j i)) = _
      rw [j.sum_comp (fun i : ι => b i n * c i x n)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ins i]
      apply Finset.sum_congr rfl
      intro r _
      exact mul_comm _ _
    change ‖F (eval (n + x)) - ∑ i : Fin m', (b ∘ j) i n * (c ∘ j) i x n‖ ≤ _
    rw [hsum]
    exact happ _

theorem splitShift_of_shift (reduce : shiftStatement.{u,v}) : splitShiftStatement.{u,v} := by
  intro s t C P ht
  exact splitShiftAtDegree_of_shift s t C P ht (fun J => reduce s t J ht)

theorem splitShift_degree_one (s C P : ℕ) : SplitShiftAtDegree.{u,v} s 1 C P :=
  splitShiftAtDegree_of_shift s 1 C P Nat.one_pos fun J =>
    ⟨J + 1, fun _ _ _ _ B g η F F' hA hs _ hF hF' hη hη' x =>
      shift_degree_one B rfl g η F F' hA hs hF hF' hη hη' x⟩

/-- The coefficient of n^i after replacing n by n+x in a logarithmic polynomial. -/
private def translatedCoefficient (g : M.AdaptedPolynomial) (x : ℝ) (i : Fin (t + 1)) :
    N.Algebra :=
  ∑ j : Fin (t + 1), if i ≤ j then
    ((j.val.choose i.val : ℝ) * x ^ (j.val - i.val)) • g.coefficient j else 0

private theorem translatedCoefficient_sub_mem (g : M.AdaptedPolynomial) (x : ℝ)
    (i : Fin (t + 1)) (L : BchSpec.LieFiltration N t)
    (hL : ∀ k, (L.layer k : Set N.Algebra) = M.lieLayer k) :
    translatedCoefficient g x i - g.coefficient i ∈ L.layer (i.val + 1) := by
  classical
  have hdiag : (if i ≤ i then
      ((i.val.choose i.val : ℝ) * x ^ (i.val - i.val)) • g.coefficient i else 0) =
      g.coefficient i := by simp
  unfold translatedCoefficient
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_sub_cancel_right]
  apply Submodule.sum_mem (L.layer (i.val + 1)).toSubmodule
  intro j hj
  split
  · rename_i hij
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hlt : i.val + 1 ≤ j.val := by
      have hc : i.val ≤ j.val := hij
      have hd : i.val ≠ j.val := fun hv => hne (Fin.ext hv.symm)
      omega
    have hm : g.coefficient j ∈ L.layer j.val := by
      rw [← SetLike.mem_coe, hL]
      exact g.mem_layer j
    exact (L.layer (i.val + 1)).toSubmodule.smul_mem _ (L.decreasing hlt hm)
  · exact (L.layer _).zero_mem

/-- The positive layers in the Lie algebra of pairs for a fixed shift. -/
def pairLayer (L : BchSpec.LieFiltration N t) (i : ℕ) :
    Submodule ℝ (N.Algebra × N.Algebra) :=
  ((L.layer i).toSubmodule.comap (LinearMap.snd ℝ N.Algebra N.Algebra)) ⊓
    ((L.layer (i + 1)).toSubmodule.comap
      (LinearMap.fst ℝ N.Algebra N.Algebra - LinearMap.snd ℝ N.Algebra N.Algebra))

theorem pairLayer_bracket_mem (L : BchSpec.LieFiltration N t) {i j : ℕ}
    {X Y : N.Algebra × N.Algebra} (hX : X ∈ pairLayer L i) (hY : Y ∈ pairLayer L j) :
    ⁅X, Y⁆ ∈ pairLayer L (i + j) := by
  change X.2 ∈ L.layer i ∧ X.1 - X.2 ∈ L.layer (i + 1) at hX
  change Y.2 ∈ L.layer j ∧ Y.1 - Y.2 ∈ L.layer (j + 1) at hY
  have hy1 : Y.1 ∈ L.layer j := by
    have he := (L.layer j).add_mem (L.decreasing (Nat.le_succ j) hY.2) hY.1
    simpa using he
  change ⁅X.2, Y.2⁆ ∈ L.layer (i + j) ∧
    ⁅X.1, Y.1⁆ - ⁅X.2, Y.2⁆ ∈ L.layer (i + j + 1)
  refine ⟨L.bracket_mem i j hX.1 hY.1, ?_⟩
  have h1 := L.bracket_mem (i + 1) j hX.2 hy1
  rw [show i + 1 + j = i + j + 1 by omega] at h1
  have h2 := L.bracket_mem i (j + 1) hX.1 hY.2
  have hsum := (L.layer (i + j + 1)).add_mem h1 h2
  simp only [sub_lie, lie_sub] at hsum
  convert hsum using 1
  abel

theorem pairLayer_top (L : BchSpec.LieFiltration N t) (X : N.Algebra × N.Algebra) :
    X ∈ pairLayer L t ↔ X.2 ∈ L.layer t ∧ X.1 = X.2 := by
  change (X.2 ∈ L.layer t ∧ X.1 - X.2 ∈ L.layer (t + 1)) ↔ _
  rw [L.trivial (t + 1) (by omega)]
  simp [sub_eq_zero]

theorem shiftedCoefficients_mem_pairLayer (g : M.AdaptedPolynomial) (x : ℝ)
    (i : Fin (t + 1)) (L : BchSpec.LieFiltration N t)
    (hL : ∀ k, (L.layer k : Set N.Algebra) = M.lieLayer k) :
    (translatedCoefficient g x i, g.coefficient i) ∈ pairLayer L i.val := by
  refine ⟨?_, translatedCoefficient_sub_mem g x i L hL⟩
  change g.coefficient i ∈ L.layer i.val
  rw [← SetLike.mem_coe, hL]
  exact g.mem_layer i

private theorem translatedCoefficient_eval (g : M.AdaptedPolynomial) (x n : ℝ) :
    (∑ i, n ^ (i.val : ℕ) • translatedCoefficient g x i) =
      ∑ j : Fin (t + 1), (n + x) ^ j.val • g.coefficient j := by
  classical
  simp only [translatedCoefficient, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hterm (i : Fin (t + 1)) :
      n ^ i.val • (if i ≤ j then
        ((j.val.choose i.val : ℝ) * x ^ (j.val - i.val)) • g.coefficient j else 0) =
      (if i.val < j.val + 1 then
        n ^ i.val * x ^ (j.val - i.val) * (j.val.choose i.val : ℝ) else 0) •
          g.coefficient j := by
    by_cases h : i ≤ j
    · have h' : i.val < j.val + 1 := Nat.lt_succ_of_le h
      simp only [ite_eq_left h, ite_eq_left h', smul_smul]
      congr 1
      ring
    · have h' : ¬ i.val < j.val + 1 := fun hi => h (Nat.le_of_lt_succ hi)
      simp [h, h']
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val + 1 then
    n ^ i * x ^ (j.val - i) * (j.val.choose i : ℝ) else 0)]
  rw [add_pow]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

section Product

open scoped Manifold
open private realizeBchGroup exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private noncomputable def exponentialHomeomorph (N : NilpotentLieGroup.{u,v}) :
    N.Algebra ≃ₜ N.G :=
  { toFun := N.exp
    invFun := N.log
    left_inv := (Bch.diffeomorphism N).1
    right_inv := (Bch.diffeomorphism N).2.1
    continuous_toFun := (Bch.diffeomorphism N).2.2.1.continuous
    continuous_invFun := (Bch.diffeomorphism N).2.2.2.continuous }

/-- The product exponential in logarithmic coordinates, with both coordinate maps
intertwining the intrinsic exponential. -/
theorem productLieGroup (N : NilpotentLieGroup.{u,v}) {s : ℕ}
    (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* (N.G × N.G))
      (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra)),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2) := by
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let fst : (N.Algebra × N.Algebra) →ₗ⁅ℝ⁆ N.Algebra := LieHom.fst ℝ N.Algebra N.Algebra
  let snd : (N.Algebra × N.Algebra) →ₗ⁅ℝ⁆ N.Algebra := LieHom.snd ℝ N.Algebra N.Algebra
  have hf : Function.Surjective fst := fun z => ⟨(z, 0), rfl⟩
  have hg : Function.Surjective snd := fun z => ⟨(0, z), rfl⟩
  have hprod : LieModule.lowerCentralSeries ℝ (N.Algebra × N.Algebra)
      (N.Algebra × N.Algebra) s = ⊥ := by
    apply bot_unique
    intro z hz
    have hmem {j : (N.Algebra × N.Algebra) →ₗ⁅ℝ⁆ N.Algebra} (hj : Function.Surjective j) :
        j z ∈ (⊥ : LieIdeal ℝ N.Algebra) := by
      rw [← hs', ← LieIdeal.lowerCentralSeries_map_eq s hj]
      exact LieIdeal.mem_map hz
    have h1 : z.1 = 0 := (LieSubmodule.mem_bot _).mp (hmem hf)
    have h2 : z.2 = 0 := (LieSubmodule.mem_bot _).mp (hmem hg)
    exact (LieSubmodule.mem_bot _).mpr (Prod.ext h1 h2)
  let e := (exponentialHomeomorph N).prodCongr (exponentialHomeomorph N)
  refine realizeBchGroup (A := N.Algebra × N.Algebra) (V := N.Model × N.Model) (LinearEquiv.refl ℝ (N.Model × N.Model)) e s hprod ?_ ?_ ?_ ?_
  ·
      intro x y
      apply Prod.ext
      · change N.exp (fst (BchPolynomialSpec.lawValue s x y)) = N.exp x.1 * N.exp y.1
        rw [BchPolynomial.naturality s s hprod hs' fst, BchPolynomial.exponential N s hs]
        rfl
      · change N.exp (snd (BchPolynomialSpec.lawValue s x y)) = N.exp x.2 * N.exp y.2
        rw [BchPolynomial.naturality s s hprod hs' snd, BchPolynomial.exponential N s hs]
        rfl
  · intro x; exact Prod.ext (exp_neg N x.1) (exp_neg N x.2)
  · exact Prod.ext (ExpDerivative.exponential N).1.1 (ExpDerivative.exponential N).1.1
  ·
      have radial (x : N.Algebra) (a b : ℝ) :
          N.exp ((a + b) • x) = N.exp (a • x) * N.exp (b • x) := by
        rw [add_smul, exp_add_of_lie_eq_zero N hs]
        simp [smul_lie, lie_smul]
      intro x a b
      exact Prod.ext (radial x.1 a b) (radial x.2 a b)


open GridsInducedCoordinatesSpec
open GridsInducedCoordinates (mem_tail_iff)

variable {N P : NilpotentLieGroup.{u,v}} {t d : ℕ} {M : FilteredNilmanifold N t}
variable (B : AdaptedIntegralBasis M d)
variable (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))

private def leftIndex (i : Fin d) : Fin (d * 2) := finProdFinEquiv (i, 0)
private def rightIndex (i : Fin d) : Fin (d * 2) := finProdFinEquiv (i, 1)

private def interleave : Fin d ⊕ Fin d ≃ Fin (d * 2) where
  toFun := Sum.elim leftIndex rightIndex
  invFun i := let j := finProdFinEquiv.symm i
    if j.2 = 0 then Sum.inl j.1 else Sum.inr j.1
  left_inv i := by cases i <;> simp [leftIndex, rightIndex]
  right_inv i := by
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases k <;> simp [leftIndex, rightIndex]

private noncomputable def productBasis : Module.Basis (Fin (d * 2)) ℝ P.Algebra :=
  ((B.basis.prod B.basis).reindex interleave).map L.symm.toLinearEquiv

private theorem productBasis_repr_left (z : P.Algebra) (i : Fin d) :
    (productBasis B L).repr z (leftIndex i) = B.basis.repr (L z).1 i := by
  change (productBasis B L).repr z (interleave (Sum.inl i)) = _
  simp [productBasis, show ∀ z, L.symm.toLinearEquiv.symm z = L z from fun _ => rfl]

private theorem productBasis_repr_right (z : P.Algebra) (i : Fin d) :
    (productBasis B L).repr z (rightIndex i) = B.basis.repr (L z).2 i := by
  change (productBasis B L).repr z (interleave (Sum.inr i)) = _
  simp [productBasis, show ∀ z, L.symm.toLinearEquiv.symm z = L z from fun _ => rfl]

private theorem productBasis_apply_left (i : Fin d) :
    L (productBasis B L (leftIndex i)) = (B.basis i, 0) := by
  change L (productBasis B L (interleave (Sum.inl i))) = _
  simp [productBasis]

private theorem productBasis_apply_right (i : Fin d) :
    L (productBasis B L (rightIndex i)) = (0, B.basis i) := by
  change L (productBasis B L (interleave (Sum.inr i))) = _
  simp [productBasis]

private theorem productBasis_rational (H : ℕ) (hH : 1 ≤ H)
    (hB : ChartSpec.RationalBasis B.basis H) :
    ChartSpec.RationalBasis (productBasis B L) H := by
  have h0 : RationalEntryHeightAtMost 0 H := ⟨0, by simp,
    by simpa [rationalHeight] using (show (1 : ℝ) ≤ H by exact_mod_cast hH)⟩
  intro i j k
  obtain ⟨i, rfl⟩ := interleave.surjective i
  obtain ⟨j, rfl⟩ := interleave.surjective j
  obtain ⟨k, rfl⟩ := interleave.surjective k
  have hLie (x y : P.Algebra) : L ⁅x,y⁆ = ⁅L x,L y⁆ := L.toLieHom.map_lie x y
  cases i <;> cases j <;> cases k <;>
    simp [interleave, productBasis_repr_left, productBasis_repr_right, hLie,
      productBasis_apply_left, productBasis_apply_right] <;> first | exact h0 | apply hB

private theorem productBasis_tail (j : ℕ) (z : P.Algebra) :
    z ∈ basisTail (fun i => productBasis B L i) (2 * j) ↔
      (L z).1 ∈ basisTail (fun i => B.basis i) j ∧
      (L z).2 ∈ basisTail (fun i => B.basis i) j := by
  rw [mem_tail_iff, mem_tail_iff B.basis, mem_tail_iff B.basis]
  constructor
  · intro hz
    exact ⟨fun i hi => productBasis_repr_left B L z i ▸ hz (leftIndex i) (by
      simp [leftIndex, finProdFinEquiv_apply_val]; omega),
      fun i hi => productBasis_repr_right B L z i ▸ hz (rightIndex i) (by
      simp [rightIndex, finProdFinEquiv_apply_val]; omega)⟩
  · rintro ⟨h₁, h₂⟩ i hi
    obtain ⟨k, rfl⟩ := interleave.surjective i
    cases k with
    | inl k =>
      change (productBasis B L).repr z (leftIndex k) = _
      rw [productBasis_repr_left]
      apply h₁
      change (leftIndex k).val < 2 * j at hi
      simp [leftIndex, finProdFinEquiv_apply_val] at hi
      omega
    | inr k =>
      change (productBasis B L).repr z (rightIndex k) = _
      rw [productBasis_repr_right]
      apply h₂
      change (rightIndex k).val < 2 * j at hi
      simp [rightIndex, finProdFinEquiv_apply_val] at hi
      omega


private noncomputable def productLieFiltration (D : BchSpec.LieFiltration N t) :
    BchSpec.LieFiltration P t := by
  let U (i : ℕ) : LieSubalgebra ℝ P.Algebra :=
    { (((D.layer i).toSubmodule.prod (D.layer i).toSubmodule).comap L.toLinearEquiv.toLinearMap) with
      lie_mem' := by
        intro x y hx hy
        change ((L ⁅x,y⁆).1 ∈ D.layer i ∧ (L ⁅x,y⁆).2 ∈ D.layer i)
        change ((L x).1 ∈ D.layer i ∧ (L x).2 ∈ D.layer i) at hx
        change ((L y).1 ∈ D.layer i ∧ (L y).2 ∈ D.layer i) at hy
        rw [show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
        exact ⟨(D.layer i).lie_mem hx.1 hy.1, (D.layer i).lie_mem hx.2 hy.2⟩ }
  have hU : ∀ i x, x ∈ U i ↔ (L x).1 ∈ D.layer i ∧ (L x).2 ∈ D.layer i := fun _ _ => Iff.rfl
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · exact top_unique fun x _ => (hU 0 x).mpr (by rw [D.layer_zero]; simp)
  · exact top_unique fun x _ => (hU 1 x).mpr (by rw [D.layer_one]; simp)
  · intro i j hij x hx
    have hx' := (hU j x).mp hx
    exact (hU i x).mpr ⟨D.decreasing hij hx'.1, D.decreasing hij hx'.2⟩
  · intro i hi
    apply bot_unique
    intro x hx
    have hx' := (hU i x).mp hx
    rw [D.trivial i hi] at hx'
    rw [LieSubalgebra.mem_bot]
    apply L.injective
    rw [map_zero]
    change L x = (0, 0)
    exact Prod.ext ((LieSubalgebra.mem_bot _).mp hx'.1) ((LieSubalgebra.mem_bot _).mp hx'.2)
  · intro i j x y hx hy
    have hx' := (hU i x).mp hx
    have hy' := (hU j y).mp hy
    rw [hU, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
    exact ⟨D.bracket_mem i j hx'.1 hy'.1, D.bracket_mem i j hx'.2 hy'.2⟩

private theorem productBasis_isAdaptedFlag (D : BchSpec.LieFiltration N t)
    (hD : ∀ i, (D.layer i : Set N.Algebra) = M.lieLayer i) (F : FilteredLieGroup P t)
    (hF : ∀ i, F.lieLayer i = ((productLieFiltration L D).layer i : Set P.Algebra)) :
    IsAdaptedFlag F (productBasis B L) := by
  have hBase := GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B
  refine ⟨?_, ?_⟩
  · intro j x y hy
    have hj (i : Fin d) : (leftIndex i).val = 2 * i.val ∧
        (rightIndex i).val = 2 * i.val + 1 := by simp [leftIndex, rightIndex, finProdFinEquiv_apply_val, add_comm]
    rw [mem_tail_iff] at hy ⊢
    intro i hi
    have hleft : ∀ (a : Fin d), (leftIndex a).val < j + 1 →
        B.basis.repr ⁅(L x).1, (L y).1⁆ a = 0 := by
      intro a ha
      have hym : (L y).1 ∈ basisTail (fun p => B.basis p) a.val := by
        rw [mem_tail_iff]
        intro b hb
        rw [← productBasis_repr_left]
        exact hy (leftIndex b) (by have ha' := (hj a).1; have hb' := (hj b).1; omega)
      exact (mem_tail_iff _ _ _).mp (hBase.1 _ _ _ hym) a (Nat.lt_succ_self _)
    have hright : ∀ (a : Fin d), (rightIndex a).val < j + 1 →
        B.basis.repr ⁅(L x).2, (L y).2⁆ a = 0 := by
      intro a ha
      have hym : (L y).2 ∈ basisTail (fun p => B.basis p) a.val := by
        rw [mem_tail_iff]
        intro b hb
        rw [← productBasis_repr_right]
        exact hy (rightIndex b) (by have ha' := (hj a).2; have hb' := (hj b).2; omega)
      exact (mem_tail_iff _ _ _).mp (hBase.1 _ _ _ hym) a (Nat.lt_succ_self _)
    obtain ⟨k, rfl⟩ := interleave.surjective i
    cases k with
    | inl k =>
      change (productBasis B L).repr ⁅x,y⁆ (leftIndex k) = _
      rw [productBasis_repr_left, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
      exact hleft k hi
    | inr k =>
      change (productBasis B L).repr ⁅x,y⁆ (rightIndex k) = _
      rw [productBasis_repr_right, show L ⁅x,y⁆ = ⁅L x,L y⁆ from L.toLieHom.map_lie x y]
      exact hright k hi
  · intro i
    obtain ⟨j, hj, hB⟩ := B.adapted_tail i
    refine ⟨2 * j, by omega, ?_⟩
    ext z
    rw [hF, SetLike.mem_coe, SetLike.mem_coe, productBasis_tail]
    change ((_ ∈ D.layer i) ∧ (_ ∈ D.layer i)) ↔ _
    simp only [← SetLike.mem_coe, hD, hB]
    rfl


private theorem productGrid (f : P.G ≃* (N.G × N.G))
    (hex : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    {outer inner : ℕ} (h : GridsSpec.HasLogarithmicGrids B.basis M.lattice outer inner) :
    GridsSpec.HasLogarithmicGrids (productBasis B L)
      ((M.lattice.prod M.lattice).comap f.toMonoidHom) outer inner := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro z
    let V := ChartSpec.fromCoords (productBasis B L) (fun i => (inner : ℝ) * (z i : ℝ))
    change f (P.exp V) ∈ M.lattice.prod M.lattice
    rw [hex, Subgroup.mem_prod]
    have hcoords {Q : NilpotentLieGroup.{u,v}} {e : ℕ}
        (b : Module.Basis (Fin e) ℝ Q.Algebra) (w : Fin e → ℝ) (i : Fin e) :
        b.repr (ChartSpec.fromCoords b w) i = w i := by
      have he : ChartSpec.fromCoords b w = b.equivFun.symm w :=
        (b.equivFun_symm_apply w).symm
      rw [he, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hleft : (L V).1 =
        ChartSpec.fromCoords B.basis (fun i => (inner : ℝ) * (z (leftIndex i) : ℝ)) := by
      apply B.basis.equivFun.injective
      funext i
      simp only [Module.Basis.equivFun_apply]
      rw [← productBasis_repr_left]
      exact (hcoords (productBasis B L) _ _).trans (hcoords B.basis (fun r => (inner : ℝ) * (z (leftIndex r) : ℝ)) i).symm
    have hright : (L V).2 =
        ChartSpec.fromCoords B.basis (fun i => (inner : ℝ) * (z (rightIndex i) : ℝ)) := by
      apply B.basis.equivFun.injective
      funext i
      simp only [Module.Basis.equivFun_apply]
      rw [← productBasis_repr_right]
      exact (hcoords (productBasis B L) _ _).trans (hcoords B.basis (fun r => (inner : ℝ) * (z (rightIndex r) : ℝ)) i).symm
    rw [hleft, hright]
    exact ⟨h.2.2.1 (z ∘ leftIndex), h.2.2.1 (z ∘ rightIndex)⟩
  · intro g hg
    change f g ∈ M.lattice.prod M.lattice at hg
    obtain ⟨h₁,h₂⟩ := Subgroup.mem_prod.mp hg
    obtain ⟨z₁,hz₁⟩ := h.2.2.2 _ h₁
    obtain ⟨z₂,hz₂⟩ := h.2.2.2 _ h₂
    have hgexp : f g = (N.exp (L (P.log g)).1, N.exp (L (P.log g)).2) := by
      exact (congrArg f ((Bch.diffeomorphism P).2.1 g)).symm.trans (hex (P.log g))
    have hleft : (L (P.log g)).1 = N.log (f g).1 := by
      rw [hgexp, (Bch.diffeomorphism N).1]
    have hright : (L (P.log g)).2 = N.log (f g).2 := by
      rw [hgexp, (Bch.diffeomorphism N).1]
    refine ⟨(Sum.elim z₁ z₂) ∘ interleave.symm, ?_⟩
    intro i
    obtain ⟨k, rfl⟩ := interleave.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases k with
    | inl k =>
      change (productBasis B L).repr (P.log g) (leftIndex k) = _
      rw [productBasis_repr_left, hleft]
      exact hz₁ k
    | inr k =>
      change (productBasis B L).repr (P.log g) (rightIndex k) = _
      rw [productBasis_repr_right, hright]
      exact hz₂ k


/-- The product inherits the product lattice and filtration. The interleaved
reference flag keeps dimension and coordinate budgets uniform. -/
theorem productNilmanifold (s t : ℕ) :
    ∃ C₁ C₂ : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
      {M : FilteredNilmanifold N t} (B : AdaptedIntegralBasis M d) (H : ℕ),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ H → ChartSpec.RationalBasis B.basis H →
      let K := max H (budget d H C₁)
      let J := budget (d * 2) K C₂
      ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* (N.G × N.G))
        (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))
        (Y : FilteredNilmanifold P t) (E : AdaptedIntegralBasis Y (d * 2)),
        P.lowerCentral (s + 1) = ⊥ ∧
        (∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) ∧
        Y.lattice = (M.lattice.prod M.lattice).comap f.toMonoidHom ∧
        (∀ i z, z ∈ Y.lieLayer i ↔ (L z).1 ∈ M.lieLayer i ∧ (L z).2 ∈ M.lieLayer i) ∧
        ChartSpec.RationalBasis E.basis J ∧ BoundedChange (productBasis B L) E.basis J := by
  obtain ⟨C₁,hgrids⟩ := Grids.ambientGrids.{u,v} s t
  obtain ⟨C₂,hbasis⟩ := Grids.adaptedBasisFromGrids.{u,v} s t
  refine ⟨C₁,C₂,?_⟩
  intro N d M B H hs hH hB
  dsimp only
  let K := max H (budget d H C₁)
  have hK : 1 ≤ K := hH.trans (le_max_left ..)
  obtain ⟨inner,outer,hi,ho,hΓ,_⟩ := hgrids N d H M B hs hH hB
  obtain ⟨P,f,L,_,_,hP,hex⟩ := productLieGroup N hs
  obtain ⟨D,hD⟩ := Bch.logarithmFiltration N t M.toFilteredLieGroup
  obtain ⟨F,hF⟩ := Bch.exponentiateFiltration P t (productLieFiltration L D)
  have hR := productBasis_rational B L H hH hB
  have hRK : ChartSpec.RationalBasis (productBasis B L) K := by
    intro i j k
    obtain ⟨q,hq,hqh⟩ := hR i j k
    exact ⟨q,hq,hqh.trans (Nat.cast_le.mpr (le_max_left ..))⟩
  obtain ⟨Y,E,hY,hYF,_,hchange,hbasis⟩ :=
    hbasis P (d * 2) K F ((M.lattice.prod M.lattice).comap f.toMonoidHom)
      (productBasis B L) hP hK hRK
      (productBasis_isAdaptedFlag B L D (fun i => (hD i).1) F (fun i => (hF i).2))
      inner outer (hi.trans (le_max_right ..)) (ho.trans (le_max_right ..)) (productGrid B L f hex hΓ)
  refine ⟨P,f,L,Y,E,hP,hex,hY,?_,hbasis,hchange⟩
  intro i z
  change P.exp z ∈ Y.layer i ↔ _
  rw [hYF]
  change z ∈ F.lieLayer i ↔ _
  rw [(hF i).2]
  change ((L z).1 ∈ D.layer i ∧ (L z).2 ∈ D.layer i) ↔ _
  simp only [← SetLike.mem_coe, (hD i).1]


open InvExtensionSpec InvVerticalSpec

private theorem linearMap_coord_norm {m n : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (H : ℝ) (hH : 0 ≤ H) (h : ∀ i j, |T (Pi.single i 1) j| ≤ H) :
    ‖T.toContinuousLinearMap‖ ≤ (m : ℝ) * H := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖T x‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hx : ∑ i : Fin m, x i • Pi.single i (1 : ℝ) = x := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← hx, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
  calc
    ‖∑ i : Fin m, x i • T (Pi.single i 1) j‖ ≤ ∑ i, ‖x i • T (Pi.single i 1) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖x‖ * H := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (h i j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring


private theorem projectedMetric (s t : ℕ) :
    ∃ C : ℕ, ∀ {N P : NilpotentLieGroup.{u,v}} {d e : ℕ} {M : FilteredNilmanifold N t}
      {Y : FilteredNilmanifold P t} (B : AdaptedIntegralBasis M d)
      (E : AdaptedIntegralBasis Y e) (H : ℕ)
      (p : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra),
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (s + 1) = ⊥ → 1 ≤ H →
      ChartSpec.RationalBasis B.basis H → ChartSpec.RationalBasis E.basis H →
      (∀ z, p (P.exp z) = N.exp (L z)) →
      (∀ i j, |B.basis.repr (L (E.basis i)) j| ≤ (H : ℝ)) →
      ∀ hp : Y.lattice ≤ M.lattice.comap p, ∀ x y : Y.Quotient,
        B.quotientDistance (cosetMap p hp x) (cosetMap p hp y) ≤
          (budget (d + e) ((e + 1) * H) C : ℝ) * E.quotientDistance x y := by
  obtain ⟨C, h⟩ := ChainMetric.lieMapComparison.{u,v} s s t t
  refine ⟨C,?_⟩
  intro N P d e M Y B E H p L hN hP hH hB hE hp hL hΓ x y
  let A := B.basis.equivFun.toLinearMap.comp (L.comp E.basis.equivFun.symm.toLinearMap)
  have hA : ‖A.toContinuousLinearMap‖ ≤ (e : ℝ) * (H : ℝ) := by
    apply linearMap_coord_norm A H (Nat.cast_nonneg H)
    intro i j
    change |B.basis.equivFun (L (E.basis.equivFun.symm (Pi.single i 1))) j| ≤ _
    have he : E.basis.equivFun.symm (Pi.single i 1) = E.basis i := by
      apply E.basis.equivFun.injective
      simp [Module.Basis.equivFun_apply, Pi.single_apply, ]
    rw [he]
    exact hL i j
  have hlog (g : P.G) : ChartSpec.logCoords B.basis (p g) =
      A.toContinuousLinearMap (ChartSpec.logCoords E.basis g) := by
    obtain ⟨z, rfl⟩ := (Bch.diffeomorphism P).2.1.surjective g
    have expN (z : N.Algebra) : N.log (N.exp z) = z := (Bch.diffeomorphism N).1 z
    have expP (z : P.Algebra) : P.log (P.exp z) = z := (Bch.diffeomorphism P).1 z
    rw [hp]
    change (fun j => B.basis.repr (N.log (N.exp (L z))) j) =
      B.basis.equivFun (L (E.basis.equivFun.symm (E.basis.equivFun (P.log (P.exp z)))))
    rw [expN, expP, LinearEquiv.symm_apply_apply]
    rfl
  let H' := (e + 1) * H
  have hHH : H ≤ H' := Nat.le_mul_of_pos_left H (by omega)
  have up {Q : NilpotentLieGroup.{u,v}} {f : ℕ}
      (b : Module.Basis (Fin f) ℝ Q.Algebra) (hb : ChartSpec.RationalBasis b H) :
      ChartSpec.RationalBasis b H' := by
    intro i j k
    obtain ⟨q,hq,hqr⟩ := hb i j k
    exact ⟨q,hq,hqr.trans (Nat.cast_le.mpr hHH)⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  exact (h P N e d H' Y M E B hP hN (hH.trans hHH) (up _ hE) (up _ hB) p _
    (hA.trans (by dsimp [H']; push_cast; nlinarith)) hlog hΓ).2 a b |>.trans_eq (by rw [Nat.add_comm e d]; rfl)


end Product

section Descent

variable {P : NilpotentLieGroup.{u,v}} {k l : ℕ} {Y : FilteredNilmanifold P l}

/-- An observable invariant under the kernel descends to the right-coset
space for the image lattice. -/
theorem descendObservable (π : N.G →* P.G) (hπ : Function.Surjective π)
    (hΓ : M.lattice.map π = Y.lattice) (F : M.Quotient → ℂ)
    (hinv : ∀ g, π g = 1 → ∀ x : M.Quotient, F (g • x) = F x) :
    ∃ F' : Y.Quotient → ℂ, ∀ a : N.G,
      F' (QuotientGroup.mk (π a)) = F (QuotientGroup.mk a) := by
  classical
  let q : M.Quotient → Y.Quotient :=
    cosetMap π (fun g hg => hΓ ▸ Subgroup.mem_map_of_mem π hg)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, rfl⟩ := hπ p
    exact ⟨QuotientGroup.mk a, rfl⟩
  have hf {x y : M.Quotient} (he : q x = q y) : F x = F y := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change (QuotientGroup.mk (π a) : Y.Quotient) = QuotientGroup.mk (π b) at he
    have hr := QuotientGroup.leftRel_apply.mp (Quotient.exact' he)
    have hm : π (a⁻¹ * b) ∈ M.lattice.map π := by simpa [hΓ] using hr
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp hm
    let z := b * γ⁻¹ * a⁻¹
    have hz : π z = 1 := by
      simp only [z, map_mul, map_inv] at hγeq ⊢
      rw [hγeq]
      group
    have hcoset : (QuotientGroup.mk (z * a) : M.Quotient) = QuotientGroup.mk b := by
      apply Quotient.sound'
      apply QuotientGroup.leftRel_apply.mpr
      convert hγ using 1
      dsimp [z]
      group
    exact (hinv z hz (QuotientGroup.mk a)).symm.trans (congrArg F hcoset)
  exact ⟨F ∘ Function.invFun q, fun a => hf (Function.rightInverse_invFun hq (q (QuotientGroup.mk a)))⟩


/-- A filtration with trivial last layer can be read with one less degree.
This reuses the same lattice and all the original layers. -/
def lowerDegree {t : ℕ} (M : FilteredNilmanifold N (t + 1))
    (h : M.layer (t + 1) = ⊥) : FilteredNilmanifold N t :=
  { M with
    trivial := by
      intro i hi
      by_cases e : i = t + 1
      · simpa only [e] using h
      · exact M.trivial i (by omega) }

/-- Truncation deletes the zero coefficient forced by a trivial last layer. -/
theorem lowerDegree_eval {t : ℕ} (M : FilteredNilmanifold N (t + 1))
    (h : M.layer (t + 1) = ⊥) (g : M.AdaptedPolynomial) :
    ∃ g' : (lowerDegree M h).AdaptedPolynomial,
      FilteredLieGroup.AdaptedPolynomial.eval g' =
        FilteredLieGroup.AdaptedPolynomial.eval g := by
  refine ⟨⟨fun i => g.coefficient i.castSucc, fun i => g.mem_layer i.castSucc⟩, ?_⟩
  have hz : g.coefficient (Fin.last (t + 1)) = 0 := by
    have hm := g.mem_layer (Fin.last (t + 1))
    change N.exp (g.coefficient (Fin.last (t + 1))) ∈ M.layer (t + 1) at hm
    rw [h, Subgroup.mem_bot] at hm
    apply (Bch.diffeomorphism N).1.injective
    exact hm.trans (ExpDerivative.exponential N).1.1.symm
  funext n
  unfold FilteredLieGroup.AdaptedPolynomial.eval
  rw [Fin.sum_univ_castSucc (n := t + 1) (fun i => n ^ i.val • g.coefficient i),
    hz, smul_zero, add_zero]
  rfl


open private boundedMap_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private chainDistance_le_stepCost quotientDistance_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- A right inverse on the Lie algebras lifts each small radial move. The
descended observable therefore has a uniform bound for the target chain metric. -/
theorem descendedObservableBounds (s k : ℕ) :
    ∃ C : ℕ, ∀ {N P : NilpotentLieGroup.{u,v}} {d e l : ℕ}
      {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
      (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e) (H : ℕ)
      (π : N.G →* P.G) (J : P.Algebra →ₗ[ℝ] N.Algebra)
      (F : M.Quotient → ℂ) (F' : Y.Quotient → ℂ) (S K : ℝ),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ H → ChartSpec.RationalBasis B.basis H →
      Function.Surjective π →
      (∀ z, π (N.exp (J z)) = P.exp z) →
      (∀ i j, |B.basis.repr (J (E.basis i)) j| ≤ (H : ℝ)) →
      (∀ a : N.G, F' (QuotientGroup.mk (π a)) = F (QuotientGroup.mk a)) →
      0 ≤ K → InvVerticalSpec.ObservableBounds B S K F →
      InvVerticalSpec.ObservableBounds E S
        ((e : ℝ) * (K * (RationalOpsSpec.iteratedBudget d H C : ℝ) * (H : ℝ))) F' := by
  obtain ⟨D,C,hChart⟩ := Chart.coordinateChanges.{u,v} s k
  refine ⟨C, ?_⟩
  intro N P d e l M Y B E H π J F F' S K hs hH hR hπ hJ hcoord hF' hK hF
  have hflag : ChartSpec.RespectsFiltration B.basis M.toFilteredLieGroup :=
    fun i => ⟨_, (B.adapted_tail i).choose_spec.2⟩
  obtain ⟨ord,hleft,_,_,hord,_,hzero⟩ :=
    hChart N d H M.toFilteredLieGroup B.basis hs hH hR hflag
  have hident (a : N.G) : ord (ChartSpec.logCoords B.basis a) = B.orderedChart a := by
    conv_lhs => rw [← B.orderedChart.symm_apply_apply a]
    exact hleft _
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x,rfl⟩ := hπ a
    rw [hF']
    exact hF.1 _
  · apply InvMulti.observableLipschitzFromRadial E F' 1 _ one_pos (by positivity)
    intro i r hr p
    obtain ⟨a,rfl⟩ := hπ p
    let z := N.exp (J (r • E.basis i))
    have hz : P.exp (r • E.basis i) = π z := (hJ _).symm
    rw [hz, ← map_mul, hF', hF']
    have hl (j : Fin d) : ChartSpec.logCoords B.basis z j = r * B.basis.repr (J (E.basis i)) j := by
      have hlogexp (Z : N.Algebra) : N.log (N.exp Z) = Z := (Bch.diffeomorphism N).1 Z
      simp [z, ChartSpec.logCoords, hlogexp]
    have hlog : ‖ChartSpec.logCoords B.basis z‖ ≤ (H : ℝ) * |r| := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [hl, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcoord i j) (abs_nonneg _)
    have hlogH : ‖ChartSpec.logCoords B.basis z‖ ≤ (H : ℝ) :=
      hlog.trans (by simpa using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg H))
    have hordz := (boundedMap_bounds hord).2 (ChartSpec.logCoords B.basis z) 0 hlogH (by simp)
    simp only [hzero, hident, sub_zero] at hordz
    have hdist : B.quotientDistance (QuotientGroup.mk (z * a)) (QuotientGroup.mk a) ≤
        ‖B.orderedChart z‖ := by
      apply (quotientDistance_le B _ _).trans
      apply (chainDistance_le_stepCost B _ _).trans
      unfold AdaptedIntegralBasis.stepCost
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      exact min_le_left _ _
    calc
      _ ≤ K * B.quotientDistance (QuotientGroup.mk (z * a)) (QuotientGroup.mk a) := hF.2 _ _
      _ ≤ K * ((RationalOpsSpec.iteratedBudget d H C : ℝ) * ((H : ℝ) * |r|)) :=
        mul_le_mul_of_nonneg_left
          (hdist.trans (hordz.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))) hK
      _ = _ := by ring


end Descent

open private ceil_q q_mul_q budget_ge_height two_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem model_round_height (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ}
    (hB : ControlledModel B A C) : ChartSpec.RationalBasis B.basis ⌈Q A C⌉₊ := by
  obtain ⟨_,H,_,hH,h⟩ := hB
  intro i j k
  obtain ⟨q,hq,hqh⟩ := h i j k
  exact ⟨q,hq,hqh.trans (hH.trans (Nat.le_ceil _))⟩

private def centralTopIdeal (B : AdaptedIntegralBasis M d) : LieIdeal ℝ N.Algebra :=
  { topLayer B with
    lie_mem := by
      intro x y hy
      rw [← lie_skew, (topLayer_rational_central B).1 ⟨y, hy⟩, neg_zero]
      exact (topLayer B).zero_mem }

private theorem exp_image_centralTopIdeal (B : AdaptedIntegralBasis M d) :
    N.exp '' (centralTopIdeal B : Set N.Algebra) = (M.layer t : Set N.G) := by
  rw [show (centralTopIdeal B : Set N.Algebra) = (topLayer B : Set N.Algebra) from rfl,
    topLayer_eq B]
  exact Set.image_preimage_eq _ (Bch.diffeomorphism N).2.1.surjective

private theorem expProject_eval {P : NilpotentLieGroup.{u,v}} {l : ℕ}
    {Y : FilteredNilmanifold P l} (π : N.G →* P.G) (L : N.Algebra →ₗ[ℝ] P.Algebra)
    (hex : ∀ z, π (N.exp z) = P.exp (L z))
    (hLayer : ∀ i, (M.layer i).map π ≤ Y.layer i) (g : M.AdaptedPolynomial) (h : l = t) :
    ∃ g' : Y.AdaptedPolynomial, ∀ n : ℝ,
      FilteredLieGroup.AdaptedPolynomial.eval g' n = π (FilteredLieGroup.AdaptedPolynomial.eval g n) := by
  subst t
  refine ⟨⟨fun i => L (g.coefficient i), ?_⟩, ?_⟩
  · intro i
    change P.exp (L (g.coefficient i)) ∈ Y.layer i.val
    rw [← hex]
    exact hLayer _ (Subgroup.mem_map_of_mem π (g.mem_layer i))
  · intro n
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    rw [hex, map_sum]
    simp only [map_smul]

/-- When the observable is invariant under the last layer, quotienting that
layer out gives a controlled test of one less degree. -/
theorem centralInvariant_degreeReduction (s t C : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v}) (d : ℕ)
      (M : FilteredNilmanifold N (t + 1)) (B : AdaptedIntegralBasis M d)
      (g : M.AdaptedPolynomial) (F : M.Quotient → ℂ),
      2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledModel B A C →
      ControlledObservable B A C F →
      (∀ z : topLayer B, ∀ x : M.Quotient, F (N.exp (z : N.Algebra) • x) = F x) →
      ControlledTest.{u,v} A D t (fun n =>
        F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))) := by
  classical
  obtain ⟨cq,hq⟩ := GridsQuotient.quotientGrids.{u,v} s (t + 1)
  obtain ⟨cl,hl⟩ := descendedObservableBounds.{u,v} s (t + 1)
  obtain ⟨j,hj⟩ := Grids.budget.2.2 cq C (C + 1)
  let U := max (C + 1) (C + 2 + j + j + 3)
  obtain ⟨v,hv⟩ := Grids.budget.2.2 cl C U
  let D := C + C + j + U + v + 8
  refine ⟨D, ?_⟩
  intro A N d M B g F hA hs hB hF hInv
  obtain ⟨b,K,hb,hK,hbK,hFb,hFL⟩ := hF
  let H := ⌈Q A C⌉₊
  have hH := (ceil_q hA C).1
  have hHQ := (ceil_q hA C).2
  let I := centralTopIdeal B
  obtain ⟨e,_,a,ha⟩ := topLayer_basis B
  let aI : Module.Basis (Fin e) ℝ I := a
  have haM (i : Fin e) (j : Fin d) : RationalEntryHeightAtMost (B.basis.repr (aI i : N.Algebra) j) H := by
    obtain ⟨k,hk⟩ := ha i
    change RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H
    rw [hk]
    obtain ⟨q,hq,hqh⟩ := coordHeight B hA C k j
    exact ⟨q,hq,hqh.trans (Nat.le_ceil _)⟩
  obtain ⟨W,hW,hWI,_,_,P,Y,f,L,J,r,E₀,hr,_,_,hP,hker,hJL,hExp,hLog,
    hJY,hΓ,hLayers,hLE,hJE,_,_,_,E,hE₀,hE,_,_,_⟩ :=
      hq N d H M B I e aI hs hH (model_round_height B hB) haM
  let π := f.symm.toMonoidHom.comp (QuotientGroup.mk' W)
  have hp : Function.Surjective π := f.symm.surjective.comp QuotientGroup.mk_surjective
  have hpExp (z : N.Algebra) : π (N.exp z) = P.exp (L z) := by
    change f.symm ((QuotientGroup.mk' W) (N.exp z)) = _
    rw [← hExp, f.symm_apply_apply]
  have hπJ (z : P.Algebra) : π (N.exp (J z)) = P.exp z := by
    rw [hpExp, hJL z]
  have image_lattice : M.lattice.map π = Y.lattice := by
    rw [← Subgroup.map_map, ← hΓ, Subgroup.map_map]
    simp
  have image_layers (i : ℕ) : (M.layer i).map π = Y.layer i := by
    rw [← Subgroup.map_map, ← hLayers, Subgroup.map_map]
    simp
  have hWtop : W = M.layer (t + 1) := SetLike.coe_injective (hWI.trans (exp_image_centralTopIdeal B))
  have hπW (x : N.G) (hx : π x = 1) : x ∈ W := by
    have h := congrArg f hx
    change f (f.symm ((QuotientGroup.mk' W) x)) = f 1 at h
    rw [f.apply_symm_apply, map_one] at h
    exact (QuotientGroup.eq_one_iff _).mp h
  have hYtop : Y.layer (t + 1) = ⊥ := by
    refine bot_unique fun z hz => ?_
    rw [← image_layers] at hz
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hz
    rw [← hWtop] at hx
    have he : (QuotientGroup.mk' W) x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change f.symm ((QuotientGroup.mk' W) x) ∈ (⊥ : Subgroup P.G)
    simp [he]
  obtain ⟨F',hF'⟩ := descendObservable π hp image_lattice F (by
    intro x hx y
    have hxx : x ∈ (W : Set N.G) := hπW x hx
    rw [hWI] at hxx
    obtain ⟨z,hz,rfl⟩ := hxx
    exact hInv ⟨z,hz⟩ y)
  obtain ⟨g',hg'⟩ := expProject_eval π L.toLinearMap hpExp
    (fun i => (image_layers i).le) g rfl
  obtain ⟨q,hqev⟩ := lowerDegree_eval Y hYtop g'
  let B' : AdaptedIntegralBasis (lowerDegree Y hYtop) r :=
    ⟨E.basis, E.ideal_tail, E.adapted_tail, E.bijective, E.integral⟩
  have evaluate (n : ℤ) :
      F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ))) =
        F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ))) := by
    rw [hqev, hg', hF']
  let Z := GridsInducedCoordinatesSpec.budget d H cq
  have hZ : 1 ≤ Z := hH.trans (budget_ge_height d H cq hH)
  have hZQ : (Z : ℝ) ≤ Q A j := hj A d H hA hH hB.1 hHQ
  have hrQ : (r : ℝ) ≤ Q A C := by
    exact ((Nat.cast_le.mpr hr).trans hB.1).trans
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
  by_cases h0 : t = 0
  · simp only [ControlledTest, ite_eq_left h0]
    refine ⟨F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q 0)), ?_, ?_⟩
    · obtain ⟨x,hx⟩ := hp (FilteredLieGroup.AdaptedPolynomial.eval q 0)
      rw [← hx, hF']
      exact (hFb _).trans ((le_trans (le_add_of_nonneg_right hK) hbK).trans (Q_mono hA (by dsimp [D]; omega)))
    · intro n
      rw [evaluate]
      subst t
      simp [FilteredLieGroup.AdaptedPolynomial.eval]
  · unfold ControlledTest
    rw [ite_eq_right h0]
    refine ⟨P,r,lowerDegree Y hYtop,B',q,F', ?_, ?_, evaluate⟩
    · refine ⟨((Nat.cast_le.mpr hr).trans hB.1).trans
          ((InvSize.boundsMonotone A C D hA (by dsimp [D]; omega)).1), Z,hZ,?_,hE⟩
      exact hZQ.trans (Q_mono hA (by dsimp [D]; omega))
    · let H' := max H ((r + 1) * (Z * Z))
      have hHH : H ≤ H' := le_max_left .. 
      have hH' : 1 ≤ H' := hH.trans hHH
      have hH'Q : (H' : ℝ) ≤ Q A U := by
        have hr1 : (r : ℝ) + 1 ≤ Q A (C + 2) := by
          have htwo := one_le_Q hA C
          have hmul : Q A C + 1 ≤ Q A (C + 1) := by
            have he : 2 ≤ Q A C := by
              exact (show 2 ≤ power A C + 1 by
                have hp : 1 ≤ A ^ C := one_le_pow₀ (by linarith)
                unfold power; linarith).trans (Real.add_one_le_exp _)
            exact (show Q A C + 1 ≤ Q A C * Q A C by nlinarith).trans (Q_mul_le hA _)
          exact (show (r : ℝ) + 1 ≤ Q A C + 1 by linarith).trans (hmul.trans (Q_mono hA (show C + 1 ≤ C + 2 by omega)))
        rw [Nat.cast_max, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ]
        exact max_le (hHQ.trans (Q_mono hA (le_max_left ..)))
          ((mul_le_mul hr1 (mul_le_mul hZQ hZQ (Nat.cast_nonneg _) (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le).trans
            ((mul_le_mul_of_nonneg_left (q_mul_q hA j j) (Real.exp_pos _).le).trans
              ((q_mul_q hA (C + 2) (max j j + 1)).trans (Q_mono hA (by dsimp [U]; omega)))))
      have hB'R : ChartSpec.RationalBasis B.basis H' := by
        intro i j k
        obtain ⟨q,hq,hqq⟩ := model_round_height B hB i j k
        exact ⟨q,hq,hqq.trans (Nat.cast_le.mpr hHH)⟩
      have hcoord (i : Fin r) (j : Fin d) : |B.basis.repr (J (E.basis i)) j| ≤ (H' : ℝ) := by
        rw [← E₀.sum_repr (E.basis i), map_sum, map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        calc
          |∑ k, E₀.repr (E.basis i) k * B.basis.repr (J (E₀ k)) j| ≤
              ∑ k : Fin r, |E₀.repr (E.basis i) k * B.basis.repr (J (E₀ k)) j| := by
            simp_rw [← Real.norm_eq_abs]
            exact norm_sum_le _ _
          _ ≤ ∑ _ : Fin r, (Z : ℝ) * Z := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            exact mul_le_mul (rationalHeight_abs (hE₀.1 i k)) (rationalHeight_abs (hJE k j))
              (abs_nonneg _) (Nat.cast_nonneg _)
          _ ≤ (H' : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm : (r : ℝ) ≤ r + 1 := by linarith
            exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (by
              push_cast [H']; exact le_max_right ..)
      have hLip := hl B B' H' π J F F' b K hs hH' hB'R hp hπJ hcoord hF' hK ⟨hFb,hFL⟩
      let K' := (r : ℝ) * (K * (RationalOpsSpec.iteratedBudget d H' cl : ℝ) * (H' : ℝ))
      have hK'q : K' ≤ Q A (C + C + v + U + 3) := by
        have hKq : K ≤ Q A C := (le_add_of_nonneg_left hb).trans hbK
        have hVq : (RationalOpsSpec.iteratedBudget d H' cl : ℝ) ≤ Q A v := hv A d H' hA hH' hB.1 hH'Q
        dsimp [K']
        calc
          _ ≤ Q A C * (Q A C * Q A v * Q A U) := by
            have hCp : 0 ≤ Q A C := (Real.exp_pos _).le
            have hVp : 0 ≤ Q A v := (Real.exp_pos _).le
            have hUp : 0 ≤ Q A U := (Real.exp_pos _).le
            exact mul_le_mul hrQ
              (mul_le_mul (mul_le_mul hKq hVq (Nat.cast_nonneg _) hCp) hH'Q
                (Nat.cast_nonneg _) (mul_nonneg hCp hVp))
              (by positivity) hCp
          _ ≤ _ := by
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (q_mul_q hA C v)
              (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
            exact (mul_le_mul_of_nonneg_left (q_mul_q hA _ _) (Real.exp_pos _).le).trans
              ((q_mul_q hA _ _).trans (Q_mono hA (by omega)))
      refine ⟨b,K',hb,by dsimp [K']; positivity, ?_,hLip.1,
        hLip.2⟩
      have hbig : C + C + v + U + 3 + 1 ≤ D := by dsimp [D]; omega
      have hbq := (le_add_of_nonneg_right hK).trans hbK
      have hq₀ := Q_mono hA (show C ≤ C + C + v + U + 3 by omega)
      let w := C + C + v + U + 3
      calc
        b + K' ≤ Q A w + Q A w := add_le_add (hbq.trans hq₀) hK'q
        _ ≤ Q A w * Q A w := by
          have hp : 1 ≤ A ^ w := one_le_pow₀ (by linarith)
          have he : 2 ≤ Q A w :=
            (show 2 ≤ power A w + 1 by unfold power; linarith).trans (Real.add_one_le_exp _)
          nlinarith
        _ ≤ Q A D := (Q_mul_le hA w).trans (Q_mono hA hbig)

private def diagonalMap (N : NilpotentLieGroup.{u,v}) :
    N.Algebra →ₗ[ℝ] (N.Algebra × N.Algebra) :=
  (LinearMap.id : N.Algebra →ₗ[ℝ] N.Algebra).prod LinearMap.id

private theorem pairLayer_antitone (L : BchSpec.LieFiltration N t) :
    Antitone (pairLayer L) := by
  intro i j hij z hz
  exact ⟨L.decreasing hij hz.1, L.decreasing (Nat.succ_le_succ hij) hz.2⟩

private theorem pairLayer_submodules (L : BchSpec.LieFiltration N t) (i : ℕ) :
    pairLayer L i = ((L.layer i).toSubmodule.map (diagonalMap N)) ⊔
      ((L.layer (i + 1)).toSubmodule.map (LinearMap.inl ℝ N.Algebra N.Algebra)) := by
  ext z
  rw [Submodule.mem_sup]
  constructor
  · intro hz
    refine ⟨(z.2,z.2), ⟨z.2,hz.1,rfl⟩, (z.1 - z.2,0), ⟨z.1 - z.2,hz.2,rfl⟩, ?_⟩
    exact Prod.ext (by change z.2 + (z.1 - z.2) = z.1; abel) (add_zero _)
  · rintro ⟨_, ⟨a,ha,rfl⟩, _, ⟨b,hb,rfl⟩, rfl⟩
    change a + 0 ∈ L.layer i ∧ (a + b) - (a + 0) ∈ L.layer (i + 1)
    simpa [add_sub_cancel_left] using And.intro ha hb

private theorem pairLayer_ideal (L : BchSpec.LieFiltration N t) (i : ℕ)
    (X Y : N.Algebra × N.Algebra) (hY : Y ∈ pairLayer L i) :
    ⁅X,Y⁆ ∈ pairLayer L i := by
  change Y.2 ∈ L.layer i ∧ Y.1 - Y.2 ∈ L.layer (i + 1) at hY
  have ha : X.1 ∈ L.layer 1 := by rw [L.layer_one]; trivial
  have hb : X.2 ∈ L.layer 1 := by rw [L.layer_one]; trivial
  have hd : X.1 - X.2 ∈ L.layer 1 := (L.layer 1).sub_mem ha hb
  change ⁅X.2,Y.2⁆ ∈ L.layer i ∧ ⁅X.1,Y.1⁆ - ⁅X.2,Y.2⁆ ∈ L.layer (i + 1)
  refine ⟨L.decreasing (by omega) (L.bracket_mem 1 i hb hY.1), ?_⟩
  have h₁ : ⁅X.1,Y.1 - Y.2⁆ ∈ L.layer (i + 1) :=
    L.decreasing (by omega) (L.bracket_mem 1 (i + 1) ha hY.2)
  have h₂ : ⁅X.1 - X.2,Y.2⁆ ∈ L.layer (i + 1) := by
    rw [show i + 1 = 1 + i by omega]
    exact L.bracket_mem 1 i hd hY.1
  have hsum := (L.layer (i + 1)).add_mem h₁ h₂
  simp only [lie_sub, sub_lie] at hsum
  convert hsum using 1
  abel

private def oneIndex (t : ℕ) : DegreeSet 1 where
  indices := Set.Iic (fun _ => t)
  downwardClosed := fun _ _ hab hb => hab.trans hb
  bound := t
  totalDegree_le := fun _ h => by simpa [totalDegree] using h 0

private theorem oneIndex_bound (t : ℕ) : (oneIndex t).bound = t := rfl

private def oneIndex_filtration (t : ℕ) (L : BchSpec.LieFiltration N t)
    {P : NilpotentLieGroup.{u,v}} (J : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra)) :
    Filtration P (oneIndex t) := by
  let W := fun i : ℕ => if i = 0 then (⊤ : Submodule ℝ P.Algebra)
    else (pairLayer L i).comap J.toLinearEquiv.toLinearMap
  refine ⟨fun α => W (α 0), by simp [W], ?_, ?_, ?_⟩
  · intro α β h
    have he : α 0 ≤ β 0 := h 0
    by_cases hz : α 0 = 0
    · simp [W, hz]
    · have hz' : β 0 ≠ 0 := by omega
      simp only [W, ite_eq_right hz, ite_eq_right hz']
      exact Submodule.comap_mono (pairLayer_antitone L he)
  · intro α hα
    have hlt : t < α 0 := by
      by_contra! h
      apply hα
      intro i
      simpa only [show i = 0 from Subsingleton.elim _ _] using h
    have hpair : pairLayer L (α 0) = ⊥ := by
      apply bot_unique
      intro z hz
      change z.2 ∈ L.layer (α 0) ∧ z.1 - z.2 ∈ L.layer (α 0 + 1) at hz
      rw [L.trivial _ hlt, L.trivial (α 0 + 1) (by omega)] at hz
      have e₂ := (LieSubalgebra.mem_bot _).mp hz.1
      have e₁ := sub_eq_zero.mp ((LieSubalgebra.mem_bot _).mp hz.2)
      exact (Submodule.mem_bot _).mpr (Prod.ext (e₁.trans e₂) e₂)
    simp only [W, ite_eq_right (show α 0 ≠ 0 by omega), hpair, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr J.injective
  · intro α β X Y hX hY
    change ⁅X,Y⁆ ∈ W (α 0 + β 0)
    change X ∈ W (α 0) at hX
    change Y ∈ W (β 0) at hY
    by_cases hα : α 0 = 0
    · by_cases hβ : β 0 = 0
      · simp [W,hα,hβ]
      · simp only [hα, zero_add, W, ite_eq_right hβ, Submodule.mem_comap] at hY ⊢
        change J ⁅X,Y⁆ ∈ _
        rw [show J ⁅X,Y⁆ = ⁅J X,J Y⁆ from J.toLieHom.map_lie X Y]
        exact pairLayer_ideal L _ _ _ hY
    · by_cases hβ : β 0 = 0
      · simp only [hβ, add_zero, W, ite_eq_right hα, Submodule.mem_comap] at hX ⊢
        change J ⁅X,Y⁆ ∈ _
        rw [show J ⁅X,Y⁆ = ⁅J X,J Y⁆ from J.toLieHom.map_lie X Y, ← lie_skew]
        exact (pairLayer L _).neg_mem (pairLayer_ideal L _ _ _ hX)
      · simp only [W, ite_eq_right hα, ite_eq_right hβ,
          ite_eq_right (show α 0 + β 0 ≠ 0 by omega), Submodule.mem_comap] at hX hY ⊢
        change J ⁅X,Y⁆ ∈ _
        rw [show J ⁅X,Y⁆ = ⁅J X,J Y⁆ from J.toLieHom.map_lie X Y]
        exact pairLayer_bracket_mem L hX hY

private def productObservable {P : NilpotentLieGroup.{u,v}}
    {Y : FilteredNilmanifold P t} (f : P.G ≃* (N.G × N.G))
    (hY : Y.lattice = (M.lattice.prod M.lattice).comap f.toMonoidHom)
    (F F' : M.Quotient → ℂ) : Y.Quotient → ℂ :=
  let p : P.G →* N.G := (MonoidHom.fst N.G N.G).comp f.toMonoidHom
  let q : P.G →* N.G := (MonoidHom.snd N.G N.G).comp f.toMonoidHom
  let hp : Y.lattice ≤ M.lattice.comap p := fun a ha =>
    (Subgroup.mem_prod.mp (show f a ∈ M.lattice.prod M.lattice from by rw [hY] at ha; exact ha)).1
  let hq : Y.lattice ≤ M.lattice.comap q := fun a ha =>
    (Subgroup.mem_prod.mp (show f a ∈ M.lattice.prod M.lattice from by rw [hY] at ha; exact ha)).2
  fun z => F (cosetMap p hp z) * conjugate (F' (cosetMap q hq z))

private theorem productObservable_mk {P : NilpotentLieGroup.{u,v}}
    {Y : FilteredNilmanifold P t} (f : P.G ≃* (N.G × N.G)) (hY)
    (F F' : M.Quotient → ℂ) (z : P.G) :
    productObservable (Y := Y) f hY F F' (QuotientGroup.mk z) =
      F (QuotientGroup.mk (f z).1) * conjugate (F' (QuotientGroup.mk (f z).2)) := rfl

private theorem observable_mul_bound {X : Type*} (F G : X → ℂ) (d : X → X → ℝ)
    {S K : ℝ} (hS : 0 ≤ S)
    (hF : ∀ x, ‖F x‖ ≤ S) (hG : ∀ x, ‖G x‖ ≤ S)
    (hF' : ∀ x y, ‖F x - F y‖ ≤ K * d x y)
    (hG' : ∀ x y, ‖G x - G y‖ ≤ K * d x y) :
    (∀ x, ‖F x * conjugate (G x)‖ ≤ S * S) ∧
    ∀ x y, ‖F x * conjugate (G x) - F y * conjugate (G y)‖ ≤
      (2 * S * K) * d x y := by
  refine ⟨fun x => by
    rw [norm_mul, conjugate_norm]
    exact mul_le_mul (hF x) (hG x) (norm_nonneg _) hS, ?_⟩
  intro x y
  have hdiff : F x * conjugate (G x) - F y * conjugate (G y) =
      F x * conjugate (G x - G y) + (F x - F y) * conjugate (G y) := by
    change _ = F x * (starRingEnd ℂ) (G x - G y) + _
    rw [map_sub]
    change F x * (starRingEnd ℂ) (G x) - F y * (starRingEnd ℂ) (G y) =
      F x * ((starRingEnd ℂ) (G x) - (starRingEnd ℂ) (G y)) +
        (F x - F y) * (starRingEnd ℂ) (G y)
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, conjugate_norm]
  calc
    _ ≤ S * (K * d x y) + (K * d x y) * S :=
      add_le_add (mul_le_mul (hF x) (hG' x y) (norm_nonneg _) hS)
        (mul_le_mul (hF' x y) (hG y) (norm_nonneg _) ((norm_nonneg _).trans (hF' x y)))
    _ = _ := by ring

open GridsInducedCoordinatesSpec

private theorem productObservable_control (s t : ℕ) :
    ∃ C : ℕ, ∀ {N P : NilpotentLieGroup.{u,v}} {d : ℕ}
      {M : FilteredNilmanifold N t} {Y : FilteredNilmanifold P t}
      (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y (d * 2))
      (f : P.G ≃* (N.G × N.G)) (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))
      (hY : Y.lattice = (M.lattice.prod M.lattice).comap f.toMonoidHom)
      (H : ℕ) (S K : ℝ) (F F' : M.Quotient → ℂ),
      N.lowerCentral (s + 1) = ⊥ → P.lowerCentral (s + 1) = ⊥ → 1 ≤ H →
      ChartSpec.RationalBasis B.basis H → ChartSpec.RationalBasis E.basis H →
      (∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) →
      BoundedChange (productBasis B L) E.basis H →
      0 ≤ S → 0 ≤ K → ObservableBounds B S K F → ObservableBounds B S K F' →
      ObservableBounds E (S * S) (2 * S * K *
        (GridsInducedCoordinatesSpec.budget (d + d * 2) ((d * 2 + 1) * H) C : ℝ))
        (productObservable f hY F F') := by
  obtain ⟨C,hC⟩ := projectedMetric.{u,v} s t
  refine ⟨C,?_⟩
  intro N P d M Y B E f L hY H S K F F' hN hP hH hB hE hex hChange hS hK hF hF'
  let p : P.G →* N.G := (MonoidHom.fst N.G N.G).comp f.toMonoidHom
  let q : P.G →* N.G := (MonoidHom.snd N.G N.G).comp f.toMonoidHom
  let Lp := (LinearMap.fst ℝ N.Algebra N.Algebra).comp L.toLinearEquiv.toLinearMap
  let Lq := (LinearMap.snd ℝ N.Algebra N.Algebra).comp L.toLinearEquiv.toLinearMap
  have hp : Y.lattice ≤ M.lattice.comap p := fun a ha =>
    (Subgroup.mem_prod.mp (show f a ∈ M.lattice.prod M.lattice from by rw [hY] at ha; exact ha)).1
  have hq : Y.lattice ≤ M.lattice.comap q := fun a ha =>
    (Subgroup.mem_prod.mp (show f a ∈ M.lattice.prod M.lattice from by rw [hY] at ha; exact ha)).2
  have hpc (i : Fin (d * 2)) (j : Fin d) : |B.basis.repr (Lp (E.basis i)) j| ≤ (H : ℝ) := by
    change |B.basis.repr (L (E.basis i)).1 j| ≤ _
    rw [← productBasis_repr_left]
    exact rationalHeight_abs (hChange.1 i _)
  have hqc (i : Fin (d * 2)) (j : Fin d) : |B.basis.repr (Lq (E.basis i)) j| ≤ (H : ℝ) := by
    change |B.basis.repr (L (E.basis i)).2 j| ≤ _
    rw [← productBasis_repr_right]
    exact rationalHeight_abs (hChange.1 i _)
  have hpd := hC B E H p Lp hN hP hH hB hE (fun z => congrArg Prod.fst (hex z)) hpc hp
  have hqd := hC B E H q Lq hN hP hH hB hE (fun z => congrArg Prod.snd (hex z)) hqc hq
  let R := (GridsInducedCoordinatesSpec.budget (d + d * 2) ((d * 2 + 1) * H) C : ℝ)
  have hps (x y : Y.Quotient) :
      ‖F (cosetMap p hp x) - F (cosetMap p hp y)‖ ≤ (K * R) * E.quotientDistance x y :=
    (hF.2 _ _).trans ((mul_le_mul_of_nonneg_left (hpd x y) hK).trans_eq (by ring))
  have hqs (x y : Y.Quotient) :
      ‖F' (cosetMap q hq x) - F' (cosetMap q hq y)‖ ≤ (K * R) * E.quotientDistance x y :=
    (hF'.2 _ _).trans ((mul_le_mul_of_nonneg_left (hqd x y) hK).trans_eq (by ring))
  have hh := observable_mul_bound (F ∘ cosetMap p hp) (F' ∘ cosetMap q hq)
    E.quotientDistance hS (fun x => hF.1 _) (fun x => hF'.1 _) hps hqs
  refine ⟨hh.1, fun x y => (hh.2 x y).trans_eq ?_⟩
  change 2 * S * (K * R) * E.quotientDistance x y = 2 * S * K * R * E.quotientDistance x y
  ring

private theorem productObservable_invariant {P : NilpotentLieGroup.{u,v}}
    {Y : FilteredNilmanifold P t} (f : P.G ≃* (N.G × N.G))
    (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))
    (hex : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) (hY)
    (B : AdaptedIntegralBasis M d) (η : topLayer B →ₗ[ℝ] ℝ) {F F' : M.Quotient → ℂ}
    (hF : HasVerticalFrequency M η F) (hF' : HasVerticalFrequency M η F')
    (Z : P.Algebra) (hZ : (L Z).1 = (L Z).2) (hT : (L Z).2 ∈ topLayer B)
    (x : Y.Quotient) :
    productObservable f hY F F' (P.exp Z • x) = productObservable f hY F F' x := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change productObservable f hY F F' (QuotientGroup.mk (P.exp Z * x)) = _
  rw [productObservable_mk, productObservable_mk, map_mul, hex, hZ]
  let z : topLayer B := ⟨(L Z).2,hT⟩
  change F (N.exp (z : N.Algebra) • QuotientGroup.mk (f x).1) *
      conjugate (F' (N.exp (z : N.Algebra) • QuotientGroup.mk (f x).2)) = _
  rw [hF.2.2, hF'.2.2]
  let u := additivePhase (η z)
  have hu : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change ((‖additivePhase (η z)‖ ^ 2 : ℝ) : ℂ) = 1
    rw [phase_norm]
    norm_num
  change (u * _) * (starRingEnd ℂ) (u * _) = _
  rw [map_mul, show ∀ a b c d : ℂ, (a*b)*(c*d)=(a*c)*(b*d) by intros; ring, hu, one_mul]
  rfl

private theorem controlled_of_rational_span {I : Type*} {d C : ℕ} {A : ℝ}
    (v : I → Fin d → ℝ) (hc : ControlledCount A C d)
    (hv : ∀ i j, RationalEntryHeightAtMost (v i j) (Q A C)) :
    ControlledSubspace A C (Submodule.span ℝ (Set.range v)) := by
  classical
  let W := Submodule.span ℝ (Set.range v)
  obtain ⟨f,hf,hspan,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range v)
  choose i hi using hf
  have hq (k : Fin (Module.finrank ℝ W)) (j : Fin d) :
      RationalEntryHeightAtMost (f k j) (Q A C) := hi k ▸ hv (i k) j
  choose q hqval hqheight using hq
  have hdim : Module.finrank ℝ W ≤ d := by simpa using Submodule.finrank_le W
  have heq : (fun k j => (q k j : ℝ)) = f := funext fun k => funext (hqval k)
  refine ⟨_, fun j k => q k j, hc, (Nat.cast_le.mpr hdim).trans hc,
    fun j k => hqheight k j, ?_, ?_⟩
  · rw [heq]
    exact hli
  · rw [heq, hspan]

open private controlled_iSup from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem controlled_sup {d C : ℕ} {A : ℝ} {V W : Submodule ℝ (Fin d → ℝ)}
    (hv : ControlledSubspace A C V) (hw : ControlledSubspace A C W) :
    ControlledSubspace A C (V ⊔ W) := by
  have h := controlled_iSup (fun i : Bool => if i then V else W)
    hv.choose_spec.choose_spec.1 (fun i => by cases i <;> simpa)
  simpa [iSup_bool_eq, sup_comm] using h

open private height_add from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

private theorem add_rational_height {x y : ℝ} {J : ℕ}
    (hx : RationalEntryHeightAtMost x J) (hy : RationalEntryHeightAtMost y J) :
    RationalEntryHeightAtMost (x + y) ((2 * (J * J) : ℕ) : ℝ) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  refine ⟨a+b,by push_cast; rfl,?_⟩
  exact_mod_cast (height_add a b).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb)))

private theorem controlledPairFiltration
    {P : NilpotentLieGroup.{u,v}} {Y : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y (d * 2))
    (J : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))
    (L : BchSpec.LieFiltration N t)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    {A : ℝ} {C H : ℕ} (hA : 2 ≤ A) (hH : 1 ≤ H)
    (hHq : ((2 * (H * H) : ℕ) : ℝ) ≤ Q A C)
    (hcount : ControlledCount A C (d * 2))
    (hE : ChartSpec.RationalBasis E.basis H) (hchange : BoundedChange (productBasis B J) E.basis H) :
    ControlledFiltration E A C (oneIndex_filtration t L J) := by
  have hHq' : (H : ℝ) ≤ Q A C := by
    apply le_trans _ hHq
    have hi : (1 : ℝ) ≤ H := by exact_mod_cast hH
    push_cast
    nlinarith
  refine ⟨hcount, ?_, ?_⟩
  · intro i j k
    obtain ⟨r,hr,hrH⟩ := hE i j k
    exact ⟨r,hr,hrH.trans hHq'⟩
  · intro α _
    let i := α 0
    by_cases h0 : i = 0
    · change ControlledSubspace A C
        ((if i = 0 then ⊤ else (pairLayer L i).comap J.toLinearEquiv.toLinearMap).map
          E.basis.equivFun.toLinearMap)
      rw [ite_eq_left h0, Submodule.map_top, LinearMap.range_eq_top.mpr E.basis.equivFun.surjective]
      have hwhole : Submodule.span ℝ (Set.range (fun j : Fin (d * 2) => E.basis.equivFun (E.basis j))) = ⊤ := by
        rw [Set.range_comp']
        change Submodule.span ℝ (E.basis.equivFun.toLinearMap '' Set.range E.basis) = ⊤
        rw [← Submodule.map_span, E.basis.span_eq, Submodule.map_top,
          LinearMap.range_eq_top.mpr E.basis.equivFun.surjective]
      rw [← hwhole]
      exact controlled_of_rational_span _ hcount (fun j k => coordHeight E hA C j k)
    · change ControlledSubspace A C
        ((if i = 0 then ⊤ else (pairLayer L i).comap J.toLinearEquiv.toLinearMap).map
          E.basis.equivFun.toLinearMap)
      rw [ite_eq_right h0, Submodule.comap_equiv_eq_map_symm, pairLayer_submodules,
        Submodule.map_sup, Submodule.map_sup]
      apply controlled_sup
      · obtain ⟨k,_,hk⟩ := B.adapted_tail i
        have hcut : (L.layer i).toSubmodule = basisTail (fun j => B.basis j) k :=
          SetLike.coe_injective ((hL i).trans hk)
        rw [hcut]
        simp only [basisTail, Submodule.map_span, ← Set.image_comp]
        let v (j : {j : Fin d // k ≤ j.val}) := E.basis.equivFun (J.symm (B.basis j, B.basis j))
        let w (j : Fin d) := E.basis.equivFun (J.symm (B.basis j, B.basis j))
        change ControlledSubspace A C (Submodule.span ℝ (w '' {j | k ≤ j.val}))
        have hr : Set.range v = w '' {j | k ≤ j.val} := by
          ext x
          constructor
          · rintro ⟨j,rfl⟩
            exact ⟨j.val,j.property,rfl⟩
          · rintro ⟨j,hj,rfl⟩
            exact ⟨⟨j,hj⟩,rfl⟩
        rw [← hr]
        apply controlled_of_rational_span _ hcount
        intro j l
        have he : J.symm (B.basis j, B.basis j) =
            productBasis B J (leftIndex j) + productBasis B J (rightIndex j) := by
          apply J.injective
          change J (J.symm _) = J (_ + _)
          rw [J.apply_symm_apply, map_add, productBasis_apply_left, productBasis_apply_right]
          simp
        change RationalEntryHeightAtMost (E.basis.repr (J.symm (B.basis j, B.basis j)) l) _
        rw [he, map_add, Finsupp.add_apply]
        obtain ⟨r,hr,hrr⟩ := add_rational_height
          (hchange.2 (leftIndex j) l) (hchange.2 (rightIndex j) l)
        exact ⟨r,hr,hrr.trans hHq⟩
      · obtain ⟨k,_,hk⟩ := B.adapted_tail (i + 1)
        have hcut : (L.layer (i + 1)).toSubmodule = basisTail (fun j => B.basis j) k :=
          SetLike.coe_injective ((hL (i + 1)).trans hk)
        rw [hcut]
        simp only [basisTail, Submodule.map_span, ← Set.image_comp]
        let v (j : {j : Fin d // k ≤ j.val}) := E.basis.equivFun (J.symm (B.basis j, 0))
        let w (j : Fin d) := E.basis.equivFun (J.symm (B.basis j, 0))
        change ControlledSubspace A C (Submodule.span ℝ (w '' {j | k ≤ j.val}))
        have hr : Set.range v = w '' {j | k ≤ j.val} := by
          ext x
          constructor
          · rintro ⟨j,rfl⟩
            exact ⟨j.val,j.property,rfl⟩
          · rintro ⟨j,hj,rfl⟩
            exact ⟨⟨j,hj⟩,rfl⟩
        rw [← hr]
        apply controlled_of_rational_span _ hcount
        intro j l
        have he : J.symm (B.basis j, 0) = productBasis B J (leftIndex j) := by
          apply J.injective
          change J (J.symm _) = J (productBasis B J (leftIndex j))
          rw [J.apply_symm_apply, productBasis_apply_left]
        change RationalEntryHeightAtMost (E.basis.repr (J.symm (B.basis j, 0)) l) _
        rw [he]
        obtain ⟨r,hr,hrr⟩ := hchange.2 (leftIndex j) l
        exact ⟨r,hr,hrr.trans hHq'⟩

private theorem pairTrajectory
    {P : NilpotentLieGroup.{u,v}} (f : P.G ≃* (N.G × N.G))
    (J : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra))
    (L : BchSpec.LieFiltration N t) (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (hex : ∀ z, f (P.exp z) = (N.exp (J z).1, N.exp (J z).2))
    (g : M.AdaptedPolynomial) (x : ℝ) :
    ∃ q : Trajectory (oneIndex_filtration t L J),
      ∀ n : ℝ, f (q.eval (fun _ => n)) =
        (FilteredLieGroup.AdaptedPolynomial.eval g (n + x),
         FilteredLieGroup.AdaptedPolynomial.eval g n) := by
  let D := oneIndex t
  let e : MultiIndex 1 D.bound ≃ Fin (t + 1) :=
    { toFun := fun α => ⟨α.val 0, by
        have h := α.property
        simpa [totalDegree, oneIndex_bound, D] using Nat.lt_succ_of_le h⟩
      invFun := fun i => ⟨fun _ => i.val, by
        simpa [totalDegree, oneIndex_bound, D] using Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun α => Subtype.ext (funext fun j => by rw [show j = 0 from Subsingleton.elim ..])
      right_inv := fun i => Fin.ext rfl }
  let q : Trajectory (oneIndex_filtration t L J) :=
    ⟨fun α => J.symm (translatedCoefficient g x (e α), g.coefficient (e α)), by
      intro α
      change J.symm _ ∈ if α.val 0 = 0 then ⊤ else
        (pairLayer L (α.val 0)).comap J.toLinearEquiv.toLinearMap
      split
      · trivial
      · change J (J.symm _) ∈ pairLayer L (α.val 0)
        rw [J.apply_symm_apply]
        exact shiftedCoefficients_mem_pairLayer g x (e α) L hL⟩
  refine ⟨q, fun n => ?_⟩
  rw [Trajectory.eval, hex]
  have heq : J (q.logPolynomial (fun _ => n)) =
      ∑ i : Fin (t + 1), n ^ i.val • (translatedCoefficient g x i, g.coefficient i) := by
    unfold Trajectory.logPolynomial
    rw [map_sum]
    simp only [monomial, Fin.prod_univ_one, map_smul, q, J.apply_symm_apply]
    exact e.sum_comp (fun i => n ^ i.val • (translatedCoefficient g x i, g.coefficient i))
  rw [heq]
  apply Prod.ext
  · change N.exp ((LinearMap.fst ℝ N.Algebra N.Algebra) _) = _
    rw [map_sum]
    simp only [map_smul, LinearMap.fst_apply, translatedCoefficient_eval,
      FilteredLieGroup.AdaptedPolynomial.eval]
  · change N.exp ((LinearMap.snd ℝ N.Algebra N.Algebra) _) = _
    rw [map_sum]
    simp only [map_smul, LinearMap.snd_apply, FilteredLieGroup.AdaptedPolynomial.eval]

private theorem ordinaryFromMultiIndex
    {P : NilpotentLieGroup.{u,v}} {Y : FilteredNilmanifold P t}
    (p : InvPolySpec.AdaptedPolynomial Y.toFilteredLieGroup 1) :
    ∃ q : Y.AdaptedPolynomial, ∀ x : ℝ,
      FilteredLieGroup.AdaptedPolynomial.eval q x = p.eval (fun _ => x) := by
  let e : Fin (t + 1) ≃ MultiIndex 1 t :=
    { toFun := fun i => ⟨fun _ => i.val, by simpa [totalDegree] using Nat.le_of_lt_succ i.isLt⟩
      invFun := fun α => ⟨α.val 0, by simpa [totalDegree] using Nat.lt_succ_of_le α.property⟩
      left_inv := fun _ => rfl
      right_inv := fun α => Subtype.ext (funext fun j => by rw [show j = 0 from Subsingleton.elim ..]) }
  have he (i : Fin (t + 1)) : (e i).val 0 = i.val := rfl
  refine ⟨⟨fun i => p.coefficient (e i), ?_⟩, ?_⟩
  · intro i
    simpa only [totalDegree, Fin.sum_univ_one, he] using p.mem_layer (e i)
  · intro x
    unfold FilteredLieGroup.AdaptedPolynomial.eval AdaptedPolynomial.eval AdaptedPolynomial.logPolynomial
    congr 1
    simpa [monomial, he] using
      e.sum_comp (fun α => x ^ α.val 0 • p.coefficient α)

private theorem oneIndex_topLayer {P : NilpotentLieGroup.{u,v}}
    (L : Filtration P (oneIndex t)) (ht : 0 < t) :
    InvMultiSpec.totalLayer L t ≤ L.layer (fun _ => t) := by
  unfold InvMultiSpec.totalLayer
  refine iSup_le fun α => iSup_le fun hα => iSup_le fun hc => ?_
  have h₁ : α 0 ≤ t := hα 0
  have h₂ : t ≤ α 0 := by simpa [totalDegree, max_eq_right (show 1 ≤ t by omega)] using hc
  have heq : α = fun _ => t := funext fun i => by
    rw [show i = 0 from Subsingleton.elim ..]
    exact le_antisymm h₁ h₂
  rw [heq]

private theorem model_of_heights {P : NilpotentLieGroup.{u,v}}
    {Y : FilteredNilmanifold P t} {d : ℕ} (B : AdaptedIntegralBasis Y d)
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A) (hd : ControlledCount A C d)
    (hH : B.structureConstantsHeightAtMost (Q A C)) : ControlledModel B A (C + 1) := by
  refine ⟨hd.trans (InvSize.boundsMonotone A C (C + 1) hA (by omega)).1,
    ⌈Q A C⌉₊, (ceil_q hA C).1, (ceil_q hA C).2, ?_⟩
  intro i j k
  obtain ⟨q,hq,hqq⟩ := hH i j k
  exact ⟨q,hq,hqq.trans (Nat.le_ceil _)⟩

private theorem observableBounds_of_controlled (B : AdaptedIntegralBasis M d) {A : ℝ} {C : ℕ}
    {F : M.Quotient → ℂ} (h : ControlledObservable B A C F) :
    ObservableBounds B (Q A C) (Q A C) F := by
  obtain ⟨b,l,hb,hl,hbl,hB,hL⟩ := h
  exact ⟨fun x => (hB x).trans (by linarith),
    fun x y => (hL x y).trans (mul_le_mul_of_nonneg_right (by linarith)
      (quotientDistance_nonneg B _ _))⟩

private theorem count_mul_three {A : ℝ} (hA : 2 ≤ A) {d C : ℕ}
    (hd : ControlledCount A C d) :
    ControlledCount A (C + 2) (d + d * 2) := by
  unfold ControlledCount power at *
  push_cast
  rw [pow_add]
  have hsq : 3 ≤ A ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ A ^ C by positivity)]

private theorem pow_le_Q {A : ℝ} (_hA : 2 ≤ A) (C : ℕ) : A ^ C ≤ Q A C :=
  (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)

/-- Equal-frequency shifted products have controlled degree one below the
original degree, with constants independent of the original shift and coefficients. -/
theorem shift : shiftStatement.{u,v} := by
  intro s t C ht
  cases t with
  | zero => omega
  | succ k =>
    let t := k + 1
    obtain ⟨c₁,c₂,hProd⟩ := productNilmanifold.{u,v} s t
    obtain ⟨c₃,hObs⟩ := productObservable_control.{u,v} s t
    obtain ⟨cK,hGrowth₁⟩ := Grids.budget.2.2 c₁ C (C+1)
    let Kexp := max (C + 1) cK
    obtain ⟨cJ,hGrowth₂⟩ := Grids.budget.2.2 c₂ (C+2) Kexp
    let Texp := max (C + 1) cJ
    let Uexp := max (C + 3) Texp + 1
    obtain ⟨cR,hGrowth₃⟩ := Grids.budget.2.2 c₃ (C+2) Uexp
    let W := C + C + Texp + Texp + cR + 10
    obtain ⟨cN,hNormalize⟩ := InvMulti.restrictTotal.{u,v,0} 1 t s t W
    obtain ⟨R,hReduce⟩ := centralInvariant_degreeReduction.{u,v} s k (cN+1)
    refine ⟨R,?_⟩
    intro A N d M B g η F F' hA hs hB hF hF' hη hη' x
    let H := ⌈Q A C⌉₊
    have hH := (ceil_q hA C).1
    have hHQ := (ceil_q hA C).2
    let K := max H (GridsInducedCoordinatesSpec.budget d H c₁)
    let J := GridsInducedCoordinatesSpec.budget (d * 2) K c₂
    let T := max H J
    have hK : 1 ≤ K := hH.trans (le_max_left ..)
    have hT : 1 ≤ T := hH.trans (le_max_left ..)
    have hKQ : (K : ℝ) ≤ Q A Kexp := by
      rw [Nat.cast_max]
      exact max_le (hHQ.trans (Q_mono hA (le_max_left ..)))
        ((hGrowth₁ A d H hA hH hB.1 hHQ).trans (Q_mono hA (le_max_right ..)))
    have hd₃ := count_mul_three hA hB.1
    have hd₂ : ControlledCount A (C+2) (d * 2) := by
      exact (Nat.cast_le.mpr (Nat.le_add_left (d * 2) d)).trans hd₃
    have hJQ := hGrowth₂ A (d*2) K hA hK hd₂ hKQ
    have hTQ : (T : ℝ) ≤ Q A Texp := by
      rw [Nat.cast_max]
      exact max_le (hHQ.trans (Q_mono hA (le_max_left ..))) (hJQ.trans (Q_mono hA (le_max_right ..)))
    obtain ⟨P,f,L,Y,E,hP,hex,hY,hYlayer,hER,hchange⟩ :=
      hProd B H hs hH (model_round_height B hB)
    have widen {z : ℝ} {h h' : ℕ} (hle : h ≤ h') (hz : RationalEntryHeightAtMost z h) :
        RationalEntryHeightAtMost z h' :=
      ⟨hz.choose,hz.choose_spec.1,hz.choose_spec.2.trans (Nat.cast_le.mpr hle)⟩
    have hER' : ChartSpec.RationalBasis E.basis T := fun i j k =>
      widen (le_max_right H J) (hER i j k)
    have hBR : ChartSpec.RationalBasis B.basis T := fun i j k =>
      widen (le_max_left H J) (model_round_height B hB i j k)
    have hChangeT : BoundedChange (productBasis B L) E.basis T :=
      ⟨fun i j => widen (le_max_right H J) (hchange.1 i j),
       fun i j => widen (le_max_right H J) (hchange.2 i j)⟩
    have hQ0 : 0 ≤ Q A C := (Real.exp_pos _).le
    let O := productObservable f hY F F'
    have hO := hObs B E f L hY T (Q A C) (Q A C) F F' hs hP hT hBR hER' hex hChangeT
      hQ0 hQ0 (observableBounds_of_controlled B hF) (observableBounds_of_controlled B hF')
    have hU : 1 ≤ (d*2+1) * T := Nat.mul_pos (by omega) hT
    have hd₂Q : ((d*2 + 1 : ℕ) : ℝ) ≤ Q A (C+3) := by
      have hd : ((d*2 : ℕ) : ℝ) ≤ Q A (C+2) := hd₂.trans (pow_le_Q hA _)
      push_cast at hd ⊢
      linarith [two_mul_q hA (C+2), one_le_Q hA (C+2)]
    have hUQ : (((d*2+1) * T : ℕ) : ℝ) ≤ Q A Uexp := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hd₂Q hTQ (Nat.cast_nonneg _) (Real.exp_pos _).le).trans (q_mul_q hA _ _)
    let R' := GridsInducedCoordinatesSpec.budget (d+d*2) ((d*2+1)*T) c₃
    have hRQ : (R' : ℝ) ≤ Q A cR := hGrowth₃ A (d+d*2) ((d*2+1)*T) hA hU hd₃ hUQ
    have hO' : ControlledObservable E A W O := by
      refine ⟨_, _, mul_nonneg hQ0 hQ0, by positivity, ?_, hO.1,hO.2⟩
      change Q A C * Q A C + 2 * Q A C * Q A C * (R' : ℝ) ≤ _
      let v := max (C+2) (max cR (C+2) + 1)
      have ha : Q A C * Q A C ≤ Q A v := (Q_mul_le hA C).trans
        (Q_mono hA (by dsimp [v]; omega))
      have hb : 2 * Q A C * Q A C ≤ Q A (C+2) := calc
        _ = 2 * (Q A C * Q A C) := by ring
        _ ≤ 2 * Q A (C+1) := by gcongr; exact Q_mul_le hA C
        _ ≤ _ := two_mul_q hA (C+1)
      have hc : 2 * Q A C * Q A C * (R' : ℝ) ≤ Q A v :=
        (mul_le_mul hb hRQ (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
          ((q_mul_q hA _ _).trans (Q_mono hA (by dsimp [v]; omega)))
      exact (add_le_add ha hc).trans ((by
        rw [← two_mul]
        exact two_mul_q hA v : Q A v + Q A v ≤ Q A (v+1)).trans
          (Q_mono hA (by dsimp [v,W]; omega)))
    obtain ⟨D,hD⟩ := Bch.logarithmFiltration N t M.toFilteredLieGroup
    let LL := oneIndex_filtration t D L
    have hheight : ((2 * (T * T) : ℕ) : ℝ) ≤ Q A W := by
      push_cast
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul hTQ hTQ (Nat.cast_nonneg _) (Real.exp_pos _).le) (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left (Q_mul_le hA Texp) (by norm_num)).trans
          ((two_mul_q hA (Texp+1)).trans (Q_mono hA (by dsimp [W]; omega))))
    have hLL : ControlledFiltration E A W LL :=
      controlledPairFiltration B E L D (fun i => (hD i).1) hA hT hheight
        (hd₂.trans (InvSize.boundsMonotone A (C+2) W hA (by dsimp [W]; omega)).1) hER' hChangeT
    obtain ⟨q,hq⟩ := pairTrajectory f L D (fun i => (hD i).1) hex g (x : ℝ)
    let Obs : Test LL Y ℂ := ⟨q,O⟩
    obtain ⟨H',P',Y',e,B',f',S,l,a,γ,q',p,G,hS,hH',_,_,hP',hfexp,_,hLayer,
      _,he,hBR',_,_,_,_,_,_,_,_,hPull,hG,hEval,hCentral⟩ :=
      hNormalize Y E LL A Obs le_rfl hP hA ⟨hLL,hO'⟩
    have hInv (Z : topLayer B') (y : Y'.Quotient) :
        G (P'.exp (Z : P'.Algebra) • y) = G y := by
      have hZ : (Z : P'.Algebra) ∈ Y'.lieLayer t := (topLayer_eq B' ▸ Z.property)
      have htZ := oneIndex_topLayer LL (show 0 < t by dsimp [t]; omega) ((hLayer t Z).mp hZ)
      have hpair : L (l Z : P.Algebra) ∈ pairLayer D t := by
        change (l Z : P.Algebra) ∈ (if t = 0 then ⊤ else
          (pairLayer D t).comap L.toLinearEquiv.toLinearMap) at htZ
        rw [ite_eq_right (show t ≠ 0 by dsimp [t]; omega)] at htZ
        exact htZ
      obtain ⟨hT,hdiag⟩ := (pairLayer_top D _).mp hpair
      have hT' : (L (l Z : P.Algebra)).2 ∈ topLayer B := by
        rw [← SetLike.mem_coe, topLayer_eq B]
        change (L (l Z : P.Algebra)).2 ∈ M.toFilteredLieGroup.lieLayer t
        rw [← (hD t).1]
        exact hT
      have hcentral : ∀ X : P.Algebra, ⁅(l Z : P.Algebra),X⁆ = 0 := by
        intro X
        apply L.injective
        change L ⁅(l Z : P.Algebra),X⁆ = L 0
        rw [show L ⁅(l Z : P.Algebra),X⁆ = ⁅L (l Z : P.Algebra),L X⁆ from L.toLieHom.map_lie _ _,
          map_zero]
        exact Prod.ext
          (by change ⁅(L (l Z : P.Algebra)).1,(L X).1⁆ = 0
              rw [hdiag]; exact hη.1 ⟨_,hT'⟩ _)
          (hη.1 ⟨_,hT'⟩ _)
      obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective y
      have hinv := (hCentral (l Z : P.Algebra) hcentral Z rfl).2.2 z
      change G (QuotientGroup.mk (P'.exp (Z : P'.Algebra) * z)) = _
      rw [hinv]
      change O (P.exp (l Z : P.Algebra) • QuotientGroup.mk (a * f' z)) = G (QuotientGroup.mk z)
      rw [show O (P.exp (l Z : P.Algebra) • QuotientGroup.mk (a * f' z)) =
        O (QuotientGroup.mk (a * f' z)) from
          productObservable_invariant f L hex hY B η hη hη' _ hdiag hT' _]
      exact (hPull z).symm
    obtain ⟨p',hp'⟩ := ordinaryFromMultiIndex p
    have hGC : ControlledObservable B' A (cN+1) G := by
      obtain ⟨b,l,hb,hl,hbl,hS,hL⟩ := hG
      exact ⟨b,l,hb,hl,hbl.trans (Q_mono hA (by omega)),hS,hL⟩
    have hdec := hReduce A P' e Y' B' p' G hA hP'
      (model_of_heights B' hA he hBR') hGC hInv
    have heval (n : ℤ) :
        G (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval p' (n : ℝ))) =
          F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) *
            conjugate (F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))) := by
      rw [hp']
      have ev := hEval (fun _ => (n : ℝ))
      change G (QuotientGroup.mk (p.eval (fun _ => (n : ℝ)))) =
        O (QuotientGroup.mk (q.eval (fun _ => (n : ℝ)))) at ev
      rw [ev]
      dsimp only [O]
      rw [productObservable_mk, hq, Int.cast_add]
    rw [show k + 1 - 1 = k by omega, ← funext heval]
    exact hdec

theorem splitShift : splitShiftStatement.{u,v} := splitShift_of_shift shift

end
end LocalUniformity.InvShift
