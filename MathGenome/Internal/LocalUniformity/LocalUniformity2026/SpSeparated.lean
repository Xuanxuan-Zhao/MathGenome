import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpSeparated
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Asymptotics NNReal Manifold ContDiff

namespace LocalUniformity.SpSeparated

noncomputable section

open SpSeparatedSpec

universe w u v u' v'

private theorem normalize_lipschitz (x h : ℝ) (hh : 0 < h) :
    LipschitzWith ⟨h⁻¹, inv_nonneg.mpr hh.le⟩ (fun t : ℝ => (t - x) / h) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hh]
  have e : a - x - (b - x) = a - b := by ring
  rw [e, div_eq_mul_inv, mul_comm]
  rfl

theorem restriction : restrictionStatement.{u,v} := by
  intro D k r Q ell I A hell hA
  obtain ⟨hI, b, v, f, ⟨hb, K, hLip, hK⟩, hv, hf, heq⟩ := hA
  let p : ℝ → Set.Icc (0 : ℝ) 1 := fun x => Set.projIcc 0 1 zero_le_one ((x - I.v) / I.length)
  let m : ℝ → ℂ := fun x => b (p x)
  let K' : ℝ≥0 := K * ⟨I.length⁻¹, inv_nonneg.mpr hI.le⟩
  have hp : LipschitzWith ⟨I.length⁻¹, inv_nonneg.mpr hI.le⟩ p := by
    have h := (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).comp
      (normalize_lipschitz I.v I.length hI)
    have e : (1 : ℝ≥0) * ⟨I.length⁻¹, inv_nonneg.mpr hI.le⟩ = ⟨I.length⁻¹, inv_nonneg.mpr hI.le⟩ := one_mul _
    rw [e] at h
    exact h
  have hs : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1, ‖b t‖ := by
    exact (norm_nonneg (b 0)).trans
      (le_ciSup (show BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => ‖b t‖) from
        ⟨1, by rintro _ ⟨t, rfl⟩; exact hb t t.property⟩) ⟨0, le_rfl, zero_le_one⟩)
  have hKQ : (K : ℝ) ≤ Q := by linarith
  refine ⟨(fun n => m (n : ℝ) * v n * f n), ⟨m, v, f, K', r,
    (fun x => hb _ (p x).property), hLip.to_restrict.comp hp, ?_, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · change (K : ℝ) * I.length⁻¹ * ell ≤ max Q (Q * ell / I.length)
    calc
      _ ≤ Q * I.length⁻¹ * ell :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKQ (inv_nonneg.mpr hI.le)) hell.le
      _ = Q * ell / I.length := by ring
      _ ≤ _ := le_max_right _ _
  · obtain ⟨hv, d, hd, hdQ, hp⟩ := hv
    exact ⟨hv, d, hd, hdQ.trans (le_max_left _ _), hp⟩
  · by_cases hr : r = 0
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_left hr] at hf ⊢
      obtain ⟨c, hc, hcQ, hfc⟩ := hf
      exact ⟨c, hc, hcQ.trans (le_max_left _ _), hfc⟩
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_right hr] at hf ⊢
      obtain ⟨hrD, N, M, basis, g, F, hL, hH, hg, hF, hN, h1, hseq⟩ := hf
      refine ⟨hrD, N, M, basis, g, F, hL, ?_, hg, hF, hN.trans (le_max_left _ _), h1, hseq⟩
      intro i j t
      obtain ⟨q, hq, hqQ⟩ := hH i j t
      exact ⟨q, hq, hqQ.trans (le_max_left _ _)⟩
  · intro n hn
    rw [heq n hn]
    have hm : I.v < (n : ℝ) ∧ (n : ℝ) ≤ I.v + I.length := by
      simpa only [ShortInterval.integers, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] using hn
    have hnorm : ((n : ℝ) - I.v) / I.length ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hm.1.le) hI.le, (div_le_iff₀ hI).2 (by linarith [hm.2])⟩
    simp [m, p, Set.projIcc_of_mem zero_le_one hnorm, SpecdefSpec.terminalAtomValue]

private theorem masked_one_bounded {D k : ℕ} {Q ell : ℝ} {A : IntegerSequence}
    (hA : IsMaskedTest.{u,v} D k Q ell A) (n : ℤ) : ‖A n‖ ≤ 1 := by
  obtain ⟨m, v, f, K, r, hm, _, _, hv, hf, heq⟩ := hA
  have hf1 : ‖f n‖ ≤ 1 := by
    by_cases hr : r = 0
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_left hr] at hf
      obtain ⟨c, hc, _, he⟩ := hf
      simpa only [he n] using hc
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_right hr] at hf
      obtain ⟨_, N, M, B, g, F, _, _, _, _, _, h, he⟩ := hf
      rw [he]
      exact h _
  rw [heq, norm_mul, norm_mul]
  calc
    _ ≤ 1 * 1 * 1 :=
      mul_le_mul (mul_le_mul (hm _) (hv.1 n) (norm_nonneg _) zero_le_one)
        hf1 (norm_nonneg _) (by positivity)
    _ = 1 := by norm_num

private theorem norm_conjugateIf (b : Bool) (z : ℂ) :
    ‖conjugateIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjugateIf, conjugate]

theorem test_one_bounded {D k : ℕ} {Q ell : ℝ} {A : IntegerSequence}
    (hA : IsTest.{u,v} D k Q ell A) (n : ℤ) : ‖A n‖ ≤ 1 := by
  rcases hA with ⟨B, hB, c, hn⟩ | ⟨B, C, hB, hC, b, c, hn⟩
  · simpa only [hn, norm_conjugateIf] using masked_one_bounded hB n
  · rw [hn, norm_mul, norm_conjugateIf, norm_conjugateIf]
    simpa using mul_le_mul (masked_one_bounded hB n) (masked_one_bounded hC n)
      (norm_nonneg (C n)) zero_le_one

private theorem constant_test (D k : ℕ) (Q ell : ℝ) (hQ : 1 ≤ Q) :
    IsTest.{u,v} D k Q ell (fun _ => 1) := by
  refine Or.inl ⟨fun _ => 1, ?_, false, fun _ => rfl⟩
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, 0, 0, by simp,
    LipschitzWith.const _, by simpa using zero_le_one.trans hQ, ?_, ?_, by simp⟩
  · exact ⟨by intro n; simp, 1, Nat.one_pos, by simpa using hQ, fun _ => rfl⟩
  · simp [SpecdefSpec.IsTerminalNilsequence, hQ]

private theorem correlation_bound (D k : ℕ) (Q ell : ℝ) (W : ℕ → ℝ) (S : Finset ℤ)
    (hQ : 1 ≤ Q) :
    correlation.{u,v} D k Q ell W S ≤ ∑ n ∈ S, |SpecdefSpec.intervalWeight W n - 1| := by
  unfold correlation
  let : Nonempty {A : IntegerSequence // IsTest.{u,v} D k Q ell A} :=
    ⟨⟨_, constant_test D k Q ell hQ⟩⟩
  apply ciSup_le
  intro A
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (test_one_bounded A.property n) (abs_nonneg _)


open private liftPeriodic circle_lift_bound circle_poly from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- A presentation records an achieved Lipschitz constant. Using achieved constants
makes it possible to add the two constants directly on taking products. -/
private def Presented (k d : ℕ) (Q C : ℝ) (A : IntegerSequence) : Prop :=
  ∃ (N : NilpotentLieGroup.{u,v}) (j : ℕ) (_ : j ≤ k) (M : FilteredNilmanifold N j)
    (e : ℕ) (B : AdaptedIntegralBasis M e) (F : M.Quotient → ℂ)
    (g : M.AdaptedPolynomial),
    e ≤ d ∧ B.structureConstantsHeightAtMost Q ∧
    0 ≤ C ∧ (∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y) ∧
    (∀ x, ‖F x‖ ≤ 1) ∧ ControlledSpec.orbit F g = A

private theorem presented_bounds {k d : ℕ} {Q C : ℝ} {A : IntegerSequence}
    (h : Presented.{u,v} k d Q C A) :
    ControlledSpec.HasTestBounds.{u,v} k d Q (1 + C) A := by
  obtain ⟨N, j, hj, M, e, B, F, g, he, hQ, hC, hLip, hunit, rfl⟩ := h
  refine ⟨N, j, hj, M, e, B, F, by exact_mod_cast he, hQ, ?_,
    ⟨C, hC, hLip⟩, hunit, g, rfl⟩
  exact add_le_add (ciSup_le hunit) (csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hC, hLip⟩)

private theorem presented_mul {k d e : ℕ} {Q C E : ℝ} {A A' : IntegerSequence}
    (hQ : 1 ≤ Q) (h : Presented.{u,v} k d Q C A) (h' : Presented.{u',v'} k e Q E A') :
    Presented.{max u u',max v v'} k (d + e) Q (C + E) (fun n => A n * A' n) := by
  obtain ⟨N, j, hj, M, n, B, F, g, hn, hB, hC, hF, hu, rfl⟩ := h
  obtain ⟨N', j', hj', M', n', B', F', g', hn', hB', hE, hF', hu', rfl⟩ := h'
  obtain ⟨N'', M'', B'', φ, π, π', _, _, _, _, hπ, hπ', hheight, hdist, _, hpoly⟩ :=
    CircleModel.product B B'
  obtain ⟨p, hp⟩ := hpoly g g'
  let G : M''.Quotient → ℂ := fun x => F (π x) * F' (π' x)
  refine ⟨N'', max j j', max_le hj hj', M'', n + n', B'', G, p,
    Nat.add_le_add hn hn', hheight Q hQ hB hB', add_nonneg hC hE, ?_, ?_, ?_⟩
  · intro x y
    have h₁ : ‖F (π x) - F (π y)‖ ≤ C * B''.quotientDistance x y :=
      (hF _ _).trans (mul_le_mul_of_nonneg_left (hdist x y).1 hC)
    have h₂ : ‖F' (π' x) - F' (π' y)‖ ≤ E * B''.quotientDistance x y :=
      (hF' _ _).trans (mul_le_mul_of_nonneg_left (hdist x y).2 hE)
    change ‖F (π x) * F' (π' x) - F (π y) * F' (π' y)‖ ≤ _
    rw [show F (π x) * F' (π' x) - F (π y) * F' (π' y) =
      (F (π x) - F (π y)) * F' (π' x) + F (π y) * (F' (π' x) - F' (π' y)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hu' _)).trans h₁)
      ((mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans h₂)
  · intro x
    rw [show G x = F (π x) * F' (π' x) by rfl, norm_mul]
    simpa using mul_le_mul (hu _) (hu' _) (norm_nonneg _) zero_le_one
  · funext m
    simp only [ControlledSpec.orbit, G, hπ, hπ', hp]

private theorem presented_conjugate {k d : ℕ} {Q C : ℝ} {A : IntegerSequence}
    (h : Presented.{u,v} k d Q C A) (c : Bool) :
    Presented.{u,v} k d Q C (fun n => conjugateIf c (A n)) := by
  cases c
  · exact h
  · obtain ⟨N, j, hj, M, e, B, F, g, he, hQ, hC, hLip, hunit, rfl⟩ := h
    refine ⟨N, j, hj, M, e, B, fun x => conjugate (F x), g, he, hQ, hC,
      ?_, ?_, rfl⟩
    · intro x y
      change ‖star (F x) - star (F y)‖ ≤ _
      rw [← star_sub, norm_star]
      exact hLip x y
    · intro x
      simpa only [conjugate, norm_star] using hunit x

private def foldCircle (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

private theorem foldCircle_periodic : Function.Periodic foldCircle 1 := by
  intro x
  unfold foldCircle
  rw [AddCircle.coe_add_period]

private theorem foldCircle_lipschitz : LipschitzWith 1 foldCircle := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  calc
    _ ≤ ‖(x : UnitAddCircle) - (y : UnitAddCircle)‖ := abs_norm_sub_norm_le _ _
    _ = ‖((x - y : ℝ) : UnitAddCircle)‖ := by rw [AddCircle.coe_sub]
    _ ≤ |x - y| := QuotientAddGroup.norm_mk_le_norm

private theorem foldCircle_eq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    foldCircle x = x := by
  rw [foldCircle, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr,
    abs_of_nonneg hx]
  simpa [abs_of_nonneg hx] using hx'

private theorem presented_smooth (I : ShortInterval) (hI : 0 < I.length)
    (m : ℝ → ℂ) (K : ℝ≥0) (hm : ∀ x, ‖m x‖ ≤ 1) (hK : LipschitzWith K m)
    (k : ℕ) (hk : 1 ≤ k) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ A, Presented.{0,0} k 1 Q (2 * I.length * K) A ∧
      ∀ n ∈ I.integers, A n = m (n : ℝ) := by
  obtain ⟨S, hS⟩ := CircleModel.circle 1 le_rfl
  let f : ℝ → ℂ := fun t => m (I.v + (2 * I.length) * foldCircle t)
  have hf : Function.Periodic f 1 := fun x => by simp only [f, foldCircle_periodic x]
  let F := liftPeriodic S f hf
  let P : Polynomial ℝ :=
    Polynomial.C ((2 * I.length)⁻¹) * Polynomial.X -
      Polynomial.C (I.v / (2 * I.length))
  have hP : P.natDegree ≤ 1 := by
    change (Polynomial.C ((2 * I.length)⁻¹) * Polynomial.X -
      Polynomial.C (I.v / (2 * I.length))).natDegree ≤ 1
    apply Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1)
    · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le ((2 * I.length)⁻¹) 1
    · simp
  obtain ⟨g, hg⟩ := circle_poly S P hP
  refine ⟨ControlledSpec.orbit F g, ⟨_, 1, hk, S.manifold, 1, S.basis, F, g, le_rfl,
    ?_, by positivity, ?_, ?_, rfl⟩, ?_⟩
  · intro i j l
    obtain ⟨q, hq, hq'⟩ := hS i j l
    exact ⟨q, hq, hq'.trans hQ⟩
  · apply circle_lift_bound S f hf _ (by positivity)
    intro a b
    have h := LipschitzWith.dist_le_mul hK
      (I.v + (2 * I.length) * foldCircle a) (I.v + (2 * I.length) * foldCircle b)
    rw [dist_eq_norm] at h
    have hf' := LipschitzWith.dist_le_mul foldCircle_lipschitz a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hf'
    apply h.trans
    rw [Real.dist_eq, show I.v + 2 * I.length * foldCircle a -
      (I.v + 2 * I.length * foldCircle b) =
        (2 * I.length) * (foldCircle a - foldCircle b) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * I.length), ← mul_assoc, mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left hf' (by positivity)
  · intro x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
    exact hm _
  · intro n hn
    have hn' : I.v < (n : ℝ) ∧ (n : ℝ) ≤ I.v + I.length := by
      simpa only [ShortInterval.integers, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] using hn
    have hh : 0 < 2 * I.length := by positivity
    have hp : P.eval (n : ℝ) = ((n : ℝ) - I.v) / (2 * I.length) := by
      simp [P, div_eq_mul_inv]
      ring
    have ha : 0 ≤ ((n : ℝ) - I.v) / (2 * I.length) :=
      div_nonneg (sub_nonneg.mpr hn'.1.le) hh.le
    have hb : ((n : ℝ) - I.v) / (2 * I.length) ≤ 1 / 2 :=
      (div_le_iff₀ hh).2 (by linarith [hn'.2])
    unfold ControlledSpec.orbit
    rw [show FilteredNilmanifold.AdaptedPolynomial.eval S.manifold g (n : ℝ) =
      P.eval (n : ℝ) from hg _]
    change f (P.eval (n : ℝ)) = _
    rw [hp, show f (((n : ℝ) - I.v) / (2 * I.length)) =
      m (I.v + (2 * I.length) * foldCircle (((n : ℝ) - I.v) / (2 * I.length))) by rfl,
      foldCircle_eq ha hb, mul_div_cancel₀ _ hh.ne']
    congr 1
    ring

private theorem presented_periodic {v : IntegerSequence} {k : ℕ} {Q : ℝ}
    (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hv : SpecdefSpec.IsPeriodicMask Q v) :
    Presented.{0,0} k 1 Q (2 * Q) v := by
  obtain ⟨hv, q, hq, hqQ, hp⟩ := hv
  obtain ⟨S, hS⟩ := CircleModel.circle 1 le_rfl
  obtain ⟨F, g, hu, hLip, _, _, he⟩ :=
    CircleModel.periodic S q q 1 v hq le_rfl zero_le_one hv hp
  refine ⟨_, 1, hk, S.manifold, 1, S.basis, F, g, le_rfl, ?_, by positivity,
    ?_, hu, funext he⟩
  · intro i j l
    obtain ⟨c, hc, hc'⟩ := hS i j l
    exact ⟨c, hc, hc'.trans hQ⟩
  · intro x y
    exact (hLip x y).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (quotientDistance_nonneg S.basis x y))

/-- A point model realizes the dimension-zero factor at any carrier universes. -/
private def pointGroup : NilpotentLieGroup.{u,v} := by
  let e := Homeomorph.homeomorphOfUnique PUnit.{v+1} PUnit.{u+1}
  letI := e.isOpenEmbedding.singletonChartedSpace
  refine { Model := PUnit.{u+1}, G := PUnit.{v+1}
           charts := inferInstance
           manifold := e.isOpenEmbedding.isManifold_singleton
           lieGroup := { contMDiff_mul := contMDiff_of_subsingleton
                         contMDiff_inv := contMDiff_of_subsingleton
                         toIsManifold := e.isOpenEmbedding.isManifold_singleton } }

private theorem pointGroup_subsingleton : Subsingleton pointGroup.{u,v}.G := by
  change Subsingleton PUnit.{v+1}
  infer_instance

private theorem pointGroup_algebra_subsingleton : Subsingleton pointGroup.{u,v}.Algebra := by
  change Subsingleton PUnit.{u+1}
  infer_instance

private def pointManifold : FilteredNilmanifold pointGroup.{u,v} 0 := by
  letI := pointGroup_subsingleton.{u,v}
  refine
    { lattice := ⊤
      isLattice := ?_
      layer := fun _ => ⊤
      layer_zero := rfl
      layer_one := rfl
      decreasing := fun _ _ _ => le_rfl
      trivial := fun _ _ => Subsingleton.elim _ _
      commutator_le := fun _ _ => le_top
      closed := fun _ => isClosed_univ
      connected := fun _ => isConnected_univ
      rational := ?_ }
  · constructor <;> infer_instance
  · intro i
    constructor <;> infer_instance

private def pointBasis : AdaptedIntegralBasis pointManifold.{u,v} 0 := by
  letI := pointGroup_subsingleton.{u,v}
  letI := pointGroup_algebra_subsingleton.{u,v}
  refine
    { basis := Module.Basis.empty _
      ideal_tail := fun _ X Z hZ => (Subsingleton.elim ⁅X, Z⁆ Z).symm ▸ hZ
      adapted_tail := ?_
      bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩⟩
      integral := ?_ }
  · intro i
    refine ⟨0, le_rfl, ?_⟩
    ext X
    rw [Subsingleton.elim X 0]
    change pointGroup.{u,v}.exp 0 ∈ (⊤ : Subgroup pointGroup.{u,v}.G) ↔ _
    exact iff_of_true (Subgroup.mem_top _) (Submodule.zero_mem _)
  · ext x
    exact iff_of_true ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩ (Subgroup.mem_top _)

private def comparisonDegree (D k : ℕ) : ℕ := max 1 (D * (k * D.factorial))

private theorem presented_nil {D k r : ℕ} {Q : ℝ} {f : IntegerSequence}
    (hQ : 1 ≤ Q) (hf : SpecdefSpec.IsTerminalNilsequence.{u,v} D k r Q f) :
    Presented.{u,v} (comparisonDegree D k) (D + 1) Q (Q + 1) f := by
  by_cases hr : r = 0
  · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_left hr] at hf
    obtain ⟨c, hc, _, he⟩ := hf
    let g : pointManifold.{u,v}.AdaptedPolynomial :=
      ⟨fun _ => 0, fun _ => Subgroup.mem_top (pointGroup.{u,v}.exp 0)⟩
    refine ⟨pointGroup.{u,v}, 0, Nat.zero_le _, pointManifold.{u,v}, 0, pointBasis.{u,v},
      fun _ => c, g, by omega, fun i => Fin.elim0 i, by positivity, ?_, fun _ => hc,
      funext fun n => (he n).symm⟩
    intro x y
    simp only [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (quotientDistance_nonneg pointBasis.{u,v} x y)
  · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_right hr] at hf
    obtain ⟨hrD, N, M, B, g, F, _, hB, ⟨p, rfl⟩, hLip, hNorm, hunit, hf⟩ := hf
    let T := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
    have hsup : 0 ≤ ⨆ x, ‖F x‖ := by
      obtain ⟨x⟩ := (inferInstance : Nonempty M.Quotient)
      exact (norm_nonneg _).trans (le_ciSup (f := fun y => ‖F y‖) ⟨1, by rintro _ ⟨y, rfl⟩; exact hunit y⟩ x)
    have hlt : sInf T < Q + 1 := by
      change (⨆ x, ‖F x‖) + sInf T ≤ Q at hNorm
      linarith
    obtain ⟨C, hC, hCQ⟩ := exists_lt_of_csInf_lt (show T.Nonempty from hLip) hlt
    refine ⟨N, _, ?_, M, r, B, F, p, by omega, hB, by positivity, ?_, hunit,
      funext fun n => (hf n).symm⟩
    · exact (Nat.mul_le_mul hrD (Nat.div_le_self _ _)).trans (le_max_right _ _)
    · intro x y
      exact (hC.2 x y).trans (mul_le_mul_of_nonneg_right hCQ.le
        (quotientDistance_nonneg B x y))

private theorem presented_masked {D k : ℕ} {Q ell : ℝ} {A : IntegerSequence}
    (I : ShortInterval) (hI : 0 < I.length) (hQ : 1 ≤ Q) (hL : I.length = ell)
    (hA : IsMaskedTest.{u,v} D k Q ell A) :
    ∃ B, Presented.{u,v} (comparisonDegree D k) (D + 3) Q (5 * Q + 1) B ∧
      ∀ n ∈ I.integers, B n = A n := by
  obtain ⟨m, v, f, K, r, hm, hK, hKe, hv, hf, he⟩ := hA
  obtain ⟨a, ha, hae⟩ := presented_smooth I hI m K hm hK _ (le_max_left _ _) Q hQ
  have hp := presented_mul hQ (presented_mul hQ ha (presented_periodic (le_max_left _ _) hQ hv))
    (presented_nil hQ hf)
  refine ⟨fun n => a n * v n * f n, ?_, fun n hn => by simp only [he, hae n hn]⟩
  obtain ⟨N, j, hj, M, e, B, F, g, hd, hB, hC, hF, hunit, hseq⟩ := hp
  refine ⟨N, j, hj, M, e, B, F, g, by omega, hB, by positivity, ?_, hunit, hseq⟩
  intro x y
  apply (hF x y).trans
  apply mul_le_mul_of_nonneg_right _ (quotientDistance_nonneg B x y)
  rw [← hL] at hKe
  nlinarith

private theorem presented_test {D k : ℕ} {Q ell : ℝ} {A : IntegerSequence}
    (I : ShortInterval) (hI : 0 < I.length) (hQ : 1 ≤ Q) (hL : I.length = ell)
    (hA : IsTest.{u,v} D k Q ell A) :
    ∃ B, ControlledSpec.HasTestBounds.{u,v} (comparisonDegree D k)
      (2 * (D + 3 : ℕ) : ℝ) (10 * Q + 3) (10 * Q + 3) B ∧
      ∀ n ∈ I.integers, B n = A n := by
  have hconvert {d : ℕ} {C : ℝ} {B : IntegerSequence}
      (h : Presented.{u,v} (comparisonDegree D k) d Q C B)
      (hd : d ≤ 2 * (D + 3)) (hC : 1 + C ≤ 10 * Q + 3) :
      ControlledSpec.HasTestBounds.{u,v} (comparisonDegree D k)
        (2 * (D + 3 : ℕ) : ℝ) (10 * Q + 3) (10 * Q + 3) B := by
    obtain ⟨N, j, hj, M, e, b, F, he, hQ', hLip, ht⟩ := presented_bounds h
    refine ⟨N, j, hj, M, e, b, F, he.trans (by exact_mod_cast hd), ?_, hLip.trans hC, ht⟩
    intro i j l
    obtain ⟨q, hq, hqQ⟩ := hQ' i j l
    exact ⟨q, hq, hqQ.trans (by linarith)⟩
  rcases hA with ⟨B, hB, c, hAe⟩ | ⟨B, C, hB, hC, b, c, hAe⟩
  · obtain ⟨B', hB', hBe⟩ := presented_masked I hI hQ hL hB
    exact ⟨_, hconvert (presented_conjugate hB' c) (by omega) (by linarith),
      fun n hn => by rw [hAe, hBe n hn]⟩
  · obtain ⟨B', hB', hBe⟩ := presented_masked I hI hQ hL hB
    obtain ⟨C', hC', hCe⟩ := presented_masked I hI hQ hL hC
    exact ⟨_, hconvert (presented_mul hQ (presented_conjugate hB' b) (presented_conjugate hC' c))
      (by omega) (by linarith), fun n hn => by rw [hAe, hBe n hn, hCe n hn]⟩


open private card_div_length_le_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual

private def centered (W : ℕ → ℝ) : IntegerSequence :=
  fun n => ((SpecdefSpec.intervalWeight W n - 1 : ℝ) : ℂ)

private theorem correlation_ge {D k : ℕ} {Q ell : ℝ} {W : ℕ → ℝ} {S : Finset ℤ}
    {A : IntegerSequence} (hA : IsTest.{u,v} D k Q ell A) :
    ‖∑ n ∈ S, centered W n * A n‖ ≤ correlation.{u,v} D k Q ell W S := by
  unfold correlation
  let a : {B : IntegerSequence // IsTest.{u,v} D k Q ell B} := ⟨A, hA⟩
  refine le_ciSup (f := fun B : {B : IntegerSequence // IsTest.{u,v} D k Q ell B} =>
    ‖∑ n ∈ S, centered W n * B.val n‖) ?_ a
  refine ⟨∑ n ∈ S, |SpecdefSpec.intervalWeight W n - 1|, ?_⟩
  rintro _ ⟨B, rfl⟩
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, centered, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (test_one_bounded B.property n) (abs_nonneg _)

private theorem mean_abs_le_correlation {D k : ℕ} {Q ell : ℝ} {W : ℕ → ℝ}
    (I : ShortInterval) (hI : 2 ≤ I.length) (hQ : 1 ≤ Q)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n) :
    (∑ n ∈ I.integers, ‖centered W n‖) / I.length ≤
      correlation.{u,v} D k Q ell W I.integers / I.length + 4 := by
  have hl : 0 < I.length := by linarith
  have hc := correlation_ge (W := W) (S := I.integers) (constant_test D k Q ell hQ)
  simp only [mul_one, centered, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hc
  have hsum : (∑ n ∈ I.integers, ‖centered W n‖) ≤
      correlation.{u,v} D k Q ell W I.integers + 2 * I.integers.card := calc
    _ ≤ ∑ n ∈ I.integers, (SpecdefSpec.intervalWeight W n - 1 + 2) := by
      apply Finset.sum_le_sum
      intro n _
      rw [centered, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hW n]
    _ = (∑ n ∈ I.integers, (SpecdefSpec.intervalWeight W n - 1)) + 2 * I.integers.card := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    _ ≤ _ := add_le_add ((le_abs_self _).trans hc) le_rfl
  calc
    _ ≤ (correlation.{u,v} D k Q ell W I.integers + 2 * I.integers.card) / I.length :=
      div_le_div_of_nonneg_right hsum hl.le
    _ ≤ _ := by
      rw [add_div, mul_div_assoc]
      linarith [card_div_length_le_two I hI]

private theorem local_dual_bound (D k : ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n)
    (Q ζ U : ℝ) (hQ : 1 ≤ Q) (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 2)
    (hdual : ∀ B : IntegerSequence, ControlledSpec.HasTestBounds.{u,v}
      (comparisonDegree D k) (2 * (D + 3 : ℕ) : ℝ) (10 * Q + 3) (10 * Q + 3) B →
      DualSpec.RealLengthEstimate (max 2 (comparisonDegree D k + 1)) ζ U B)
    (I : ShortInterval) (hI : 2 ≤ I.length) :
    correlation.{u,v} D k Q I.length W I.integers / I.length ≤
      8 * ζ + 2 * U * CubeSpec.intervalGowers (max 2 (comparisonDegree D k + 1)) I (centered W) := by
  have hl : 0 < I.length := by linarith
  let j := max 2 (comparisonDegree D k + 1)
  let g := CubeSpec.intervalGowers j I (centered W)
  have hmain : correlation.{u,v} D k Q I.length W I.integers / I.length ≤
      ζ * ((∑ n ∈ I.integers, ‖centered W n‖) / I.length) + U * g := by
    apply (div_le_iff₀ hl).2
    unfold correlation
    let : Nonempty {A : IntegerSequence // IsTest.{u,v} D k Q I.length A} :=
      ⟨⟨_, constant_test D k Q I.length hQ⟩⟩
    apply ciSup_le
    intro A
    obtain ⟨B, hB, hBA⟩ := presented_test I hl hQ rfl A.property
    have h := hdual B hB I (centered W) hI
    simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hl.le] at h
    have he : ∑ n ∈ I.integers, centered W n * B n =
        ∑ n ∈ I.integers, centered W n * A.val n :=
      Finset.sum_congr rfl fun n hn => by rw [hBA n hn]
    rw [he] at h
    exact (div_le_iff₀ hl).1 h
  have h := hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mean_abs_le_correlation (D := D) (k := k) (ell := I.length) I hI hQ hW) hζ.le) le_rfl)
  let c := correlation.{u,v} D k Q I.length W I.integers / I.length
  have hc : 0 ≤ c := div_nonneg ((norm_nonneg _).trans
    (correlation_ge (W := W) (S := I.integers) (constant_test D k Q I.length hQ))) hl.le
  have hz := mul_le_mul_of_nonneg_right hζ' hc
  change c ≤ ζ * (c + 4) + U * g at h
  change c ≤ 8 * ζ + 2 * U * g
  nlinarith

private theorem floor_window_integrable (f : ℤ × ℤ → ℝ) (ell a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => f (⌊x⌋, ⌊x + ell⌋)) volume a b := by
  apply intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.2
  have h : Measurable (fun x : ℝ => f (⌊x⌋, ⌊x + ell⌋)) :=
    (measurable_of_countable f).comp
      (Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const ell)))
  let T := Finset.Icc ⌊a⌋ ⌊b⌋ ×ˢ Finset.Icc ⌊a + ell⌋ ⌊b + ell⌋
  apply IntegrableOn.of_bound (by simp [Real.volume_Ioc]) h.aestronglyMeasurable
    (∑ p ∈ T, ‖f p‖)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  apply Finset.single_le_sum (f := fun p => ‖f p‖) (fun _ _ => norm_nonneg _) 
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨Int.floor_mono hx.1.le, Int.floor_mono hx.2⟩, Finset.mem_Icc.mpr
    ⟨Int.floor_mono (by linarith [hx.1]), Int.floor_mono (by linarith [hx.2])⟩⟩

private theorem gowers_floor (j : ℕ) (W : ℕ → ℝ) (x ell : ℝ) :
    CubeSpec.intervalGowers j ⟨x, ell⟩ (centered W) =
    CubeSpec.intervalGowers j ⟨(⌊x⌋ : ℤ), (⌊x + ell⌋ : ℤ) - (⌊x⌋ : ℤ)⟩ (centered W) := by
  simp [CubeSpec.intervalGowers, CubeSpec.intervalCubeMean, CubeSpec.intervalCubes,
    ShortInterval.integers, ← Int.cast_sub, ← Int.cast_add]

private theorem location_integral (D k : ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n)
    (Q ζ U ell : ℝ) (hQ : 1 ≤ Q) (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 2)
    (hU : 0 ≤ U) (hell : 2 ≤ ell)
    (hdual : ∀ B : IntegerSequence, ControlledSpec.HasTestBounds.{u,v}
      (comparisonDegree D k) (2 * (D + 3 : ℕ) : ℝ) (10 * Q + 3) (10 * Q + 3) B →
      DualSpec.RealLengthEstimate (max 2 (comparisonDegree D k + 1)) ζ U B)
    (R : ShortInterval) (hR : 0 < R.length) (δ : ℝ) (hδ : 0 < δ) :
    let j := max 2 (comparisonDegree D k + 1)
    (∫ x in R.v..(R.v + R.length),
      correlation.{u,v} D k Q ell W (ShortInterval.mk x ell).integers / ell) / R.length ≤
      8 * ζ + 2 * U *
        (δ + SpWeightSpec.gowersLocationMean R ell W j / δ ^ ((2 ^ j : ℕ) - 1)) := by
  dsimp only
  let j := max 2 (comparisonDegree D k + 1)
  let p : ℕ := 2 ^ j
  let g (x : ℝ) := CubeSpec.intervalGowers j ⟨x, ell⟩ (centered W)
  let φ (x : ℝ) := correlation.{u,v} D k Q ell W (ShortInterval.mk x ell).integers / ell
  have hEnds : R.v ≤ R.v + R.length := by linarith
  have hφ : IntervalIntegrable φ volume R.v (R.v + R.length) :=
    floor_window_integrable (fun z => correlation.{u,v} D k Q ell W (Finset.Ioc z.1 z.2) / ell)
      ell R.v (R.v + R.length) hEnds
  have hg : IntervalIntegrable (fun x => g x ^ p / δ ^ (p - 1)) volume R.v (R.v + R.length) := by
    convert floor_window_integrable (fun z => CubeSpec.intervalGowers j
      ⟨(z.1 : ℤ), z.2 - z.1⟩ (centered W) ^ p / δ ^ (p - 1))
      ell R.v (R.v + R.length) hEnds using 1
    funext x
    dsimp only [g]
    rw [gowers_floor j W x ell]
  have hg0 (x : ℝ) : 0 ≤ g x := by
    unfold g CubeSpec.intervalGowers
    exact Real.rpow_nonneg (Box.intervalCube_nonneg (j := j) _ _ (by omega)).2 _
  have hgδ (x : ℝ) : g x ≤ δ + g x ^ p / δ ^ (p - 1) := by
    by_cases h : g x ≤ δ
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg (hg0 x) _) (pow_nonneg hδ.le _)))
    · have hp : p - 1 + 1 = p := by
        have : 0 < p := by dsimp [p]; positivity
        omega
      have he : g x * δ ^ (p - 1) ≤ g x ^ p := calc
        _ ≤ g x * g x ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (le_of_not_ge h) _) (hg0 x)
        _ = _ := by rw [← pow_succ', hp]
      have hd := (le_div_iff₀ (pow_pos hδ (p - 1))).2 he
      exact hd.trans (le_add_of_nonneg_left hδ.le)
  have hmono : (∫ x in R.v..(R.v + R.length), φ x) ≤
      ∫ x in R.v..(R.v + R.length), 8 * ζ + 2 * U * (δ + g x ^ p / δ ^ (p - 1)) := by
    apply intervalIntegral.integral_mono_on hEnds hφ (intervalIntegrable_const.add
      ((intervalIntegrable_const.add hg).const_mul _))
    intro x _
    have hx := local_dual_bound D k W hW Q ζ U hQ hζ hζ' hdual ⟨x, ell⟩ hell
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgδ x) (by positivity)))
  apply (div_le_iff₀ hR).2
  apply hmono.trans_eq
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_const.add hg).const_mul _),
    intervalIntegral.integral_const_mul (2 * U),
    intervalIntegral.integral_add intervalIntegrable_const hg,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_div]
  simp only [add_sub_cancel_left, smul_eq_mul, SpWeightSpec.gowersLocationMean]
  change R.length * (8 * ζ) + (2 * U) *
      (R.length * δ + (∫ x in R.v..(R.v + R.length), g x ^ p) / δ ^ (p - 1)) =
    (8 * ζ + 2 * U * (δ + ((∫ x in R.v..(R.v + R.length), g x ^ p) / R.length) /
      δ ^ (p - 1))) * R.length
  field_simp [hR.ne', hδ.ne']


open SpScaleSpec

private theorem tendsto_L {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) : Tendsto (fun i => L (X i)) l atTop :=
  Real.tendsto_log_atTop.comp hX

private theorem tendsto_tStar {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) : Tendsto (fun i => tStar (X i)) l atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_L hX))

private theorem eventually_spectral_le_logpower {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, spectralEnvelope A (X i) ≤ L (X i) ^ ε := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A 1 zero_lt_one).comp
    (tendsto_tStar hX)).eventually (gt_mem_nhds hε)
  filter_upwards [h, (tendsto_L hX).eventually_gt_atTop 1] with i hi hL
  change tStar (X i) ^ A * Real.exp (-1 * tStar (X i)) < ε at hi
  have hlo : 0 < Real.log (L (X i)) := Real.log_pos hL
  have he : Real.exp (tStar (X i)) = Real.log (L (X i)) := Real.exp_log hlo
  rw [neg_one_mul, Real.exp_neg, he, ← div_eq_mul_inv] at hi
  rw [spectralEnvelope, Real.rpow_def_of_pos (by linarith : 0 < L (X i))]
  exact Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ hlo).1 hi])

private theorem eventual_dual {ι : Type w} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (D k : ℕ) (F A : ℝ) (hF : 0 < F) (_hA : 0 < A) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ i in l,
      let Q := spectralEnvelope F (X i)
      let ζ := Real.exp (-(tStar (X i) ^ A))
      ∀ B : IntegerSequence, ControlledSpec.HasTestBounds.{u,v} (comparisonDegree D k)
        (2 * (D + 3 : ℕ) : ℝ) (10 * Q + 3) (10 * Q + 3) B →
        DualSpec.RealLengthEstimate (max 2 (comparisonDegree D k + 1)) ζ
          (spectralEnvelope (c : ℝ) (X i)) B := by
  let K := ⌈max F A⌉₊ + 1
  have hK : max F A + 1 ≤ (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.le_ceil _) le_rfl
  obtain ⟨c, hc, hdual⟩ := Dual.parameter.{u,v} (comparisonDegree D k) K
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_tStar hX).eventually_ge_atTop
    (max 2 (max (1 + Real.log 13) (2 * (D + 3 : ℕ) : ℝ)))] with i hi
  let t := tStar (X i)
  have ht : 2 ≤ t := (le_max_left _ _).trans hi
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hlog : 1 + Real.log 13 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hi)
  have hd : (2 * (D + 3 : ℕ) : ℝ) ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hi)
  have hpowF : Real.log 13 + t ^ F ≤ t ^ K := by
    rw [← Real.rpow_natCast]
    have h : t ^ (F + 1) ≤ t ^ (K : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith [le_max_left F A])
    rw [Real.rpow_add ht₀, Real.rpow_one] at h
    have htF : 1 ≤ t ^ F := Real.one_le_rpow ht₁ hF.le
    nlinarith [mul_nonneg (sub_nonneg.mpr htF) (show 0 ≤ t - 1 by linarith)]
  have hpowA : t ^ A ≤ t ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith [le_max_right F A])
  have hpowD : t ≤ t ^ K := by
    calc
      t = t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ t ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith [le_max_left F A])
      _ = _ := Real.rpow_natCast _ _
  have hcomplex : 10 * Real.exp (t ^ F) + 3 ≤ Real.exp (t ^ K) := by
    have he := Real.exp_le_exp.mpr hpowF
    rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (13 : ℝ))] at he
    linarith [Real.one_le_exp (show 0 ≤ t ^ F by positivity)]
  dsimp only
  intro B hB
  have hB' : ControlledSpec.HasTestBounds.{u,v} (comparisonDegree D k)
      (t ^ K) (Real.exp (t ^ K)) (Real.exp (t ^ K)) B := by
    obtain ⟨N, j, hj, M, e, b, f, he, hb, hf, hfixed⟩ := hB
    refine ⟨N, j, hj, M, e, b, f, he.trans (hd.trans hpowD), ?_, hf.trans hcomplex, hfixed⟩
    intro x y z
    obtain ⟨q, hq, hq'⟩ := hb x y z
    exact ⟨q, hq, hq'.trans hcomplex⟩
  have hza : 0 < t ^ A := Real.rpow_pos_of_pos ht₀ A
  simpa only [spectralEnvelope, Real.rpow_natCast, t] using (hdual t (Real.exp (-(t ^ A))) B ht (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hza))
    (by rw [← Real.exp_neg, neg_neg]; exact Real.exp_le_exp.mpr hpowA) hB').1

private theorem terminal_nonneg (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ) (b B : ℝ)
    (second : Option (ℝ × ℝ))
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) :
    ∀ W ∈ ({SpecdefSpec.terminalWeight X P ν s b B second,
        SpecdefSpec.intermediateWeight X P ν s second} : Set (ℕ → ℝ)),
      ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n := by
  have hband (S : Finset ℕ) (n : ℕ) : 0 ≤ bandWeight S n := by
    unfold bandWeight harmonicMass
    apply mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg (fun _ _ => by positivity)))
    exact Finset.sum_nonneg fun p _ => by split <;> norm_num
  have hinit (n : ℕ) : 0 ≤ SpecdefSpec.initialWeight P ν s n := by
    unfold SpecdefSpec.initialWeight primeDrawWeight weightedAverage
    apply Finset.sum_nonneg
    intro p hp
    rw [smul_eq_mul]
    exact mul_nonneg (Finset.prod_nonneg fun j _ => hν.1 _ (Fintype.mem_piFinset.mp hp j))
      (by dsimp only; split <;> positivity)
  have hint (n : ℕ) : 0 ≤ SpecdefSpec.intermediateWeight X P ν s second n := by
    cases second with
    | none => exact hinit n
    | some bands => exact mul_nonneg (hinit n) (hband _ _)
  intro W hW n
  unfold SpecdefSpec.intervalWeight
  split
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact mul_nonneg (hint _) (hband _ _)
    · exact hint _
  · exact le_rfl

private theorem locationMean_of_gowers (hgowers : SpWeightSpec.localGowersStatement.{w}) :
    locationMeanStatement.{w,u,v} := by
  intro ι l X P ν a b B s second R hX hdata hR D k F u v hF hu huv A hA
  let j := max 2 (comparisonDegree D k + 1)
  have hj : 0 < j := by simp [j]
  obtain ⟨c, C, hc, hC, hg⟩ := hgowers l X P ν a b B s second R hX hdata hR j hj u v hu huv
  obtain ⟨e, he, hdual⟩ := eventual_dual.{w,u,v} hX D k F A hF hA
  let p : ℕ := 2 ^ j
  have hp : 0 < p := by dsimp [p]; positivity
  let d : ℝ := c / (2 * p)
  have hd : 0 < d := by positivity
  have hdp : d * (2 * p) = c := div_mul_cancel₀ _ (by positivity)
  have hlength : ∀ᶠ i in l, 0 < (R i).length := by
    obtain ⟨K, _, hK⟩ := hR.1
    filter_upwards [hK, (tendsto_L hX).eventually_gt_atTop 0,
      hX.eventually_gt_atTop 0] with i hKi hL hXi
    exact (div_pos_iff_of_pos_right hXi).1 ((Real.rpow_pos_of_pos hL _).trans_le hKi.1)
  have hell : ∀ᶠ i in l, 2 ≤ L (X i) ^ u :=
    ((tendsto_rpow_atTop hu).comp (tendsto_L hX)).eventually_ge_atTop 2
  have hsmall : ∀ᶠ i in l, L (X i) ^ (-(d / 2)) ≤ Real.exp (-(tStar (X i) ^ A)) := by
    filter_upwards [eventually_spectral_le_logpower hX A (d / 2) (by positivity),
      (tendsto_L hX).eventually_gt_atTop 0] with i hi hL
    rw [Real.rpow_neg hL.le, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hi
  refine ⟨8 + 2 * (1 + C), by positivity, ?_⟩
  filter_upwards [hlength, hell, hg, hdual, hsmall, hdata.2.2.2.2.2.2.1,
    eventually_spectral_le_logpower hX (e : ℝ) (d / 2) (by positivity),
    (tendsto_L hX).eventually_ge_atTop 1,
    (tendsto_tStar hX).eventually_ge_atTop 1] with i hRi helli hgi hdi hsi hν hei hLi hti
  intro ell hlo hhi W hW
  let L₀ := L (X i)
  let T := tStar (X i)
  let ζ := Real.exp (-(T ^ A))
  let U := spectralEnvelope (e : ℝ) (X i)
  have hL₀ : 0 < L₀ := by linarith
  have hζ : ζ ≤ 1 / 2 := by
    have hTA : 1 ≤ T ^ A := Real.one_le_rpow hti hA.le
    have hh : Real.exp 1 ≤ Real.exp (T ^ A) := Real.exp_le_exp.mpr hTA
    change Real.exp (-(T ^ A)) ≤ _
    rw [Real.exp_neg]
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hh)
  have hG : SpWeightSpec.gowersLocationMean (R i) ell W j ≤ C * L₀ ^ (-c) := by
    have h := hgi ell hlo hhi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact h.1
    · exact h.2
  have hratio : SpWeightSpec.gowersLocationMean (R i) ell W j / (L₀ ^ (-d)) ^ (p - 1) ≤
      C * L₀ ^ (-d) := calc
    _ ≤ (C * L₀ ^ (-c)) / (L₀ ^ (-d)) ^ (p - 1) :=
      div_le_div_of_nonneg_right hG (by positivity)
    _ = C * L₀ ^ ((-c) - (-d) * (↑(p - 1) : ℝ)) := by
      rw [← Real.rpow_mul_natCast hL₀.le, mul_div_assoc, ← Real.rpow_sub hL₀]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow_of_exponent_le hLi
      have hp' : (↑(p - 1) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      have hcross := mul_le_mul_of_nonneg_left hp' hd.le
      have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hdp' := mul_le_mul_of_nonneg_left hp₁ hd.le
      nlinarith
  have hprod : U * (L₀ ^ (-d) + SpWeightSpec.gowersLocationMean (R i) ell W j /
      (L₀ ^ (-d)) ^ (p - 1)) ≤ (1 + C) * ζ := calc
    _ ≤ U * ((1 + C) * L₀ ^ (-d)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    _ ≤ L₀ ^ (d / 2) * ((1 + C) * L₀ ^ (-d)) :=
      mul_le_mul_of_nonneg_right hei (by positivity)
    _ = (1 + C) * L₀ ^ (-(d / 2)) := by
      rw [← mul_assoc, mul_comm (L₀ ^ (d / 2)) (1 + C), mul_assoc, ← Real.rpow_add hL₀]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsi (by positivity)
  have hm := location_integral D k W (terminal_nonneg _ _ _ _ _ _ _ hν.2.2 W hW)
    (spectralEnvelope F (X i)) ζ U ell
    (Real.one_le_exp (Real.rpow_nonneg (show 0 ≤ T by linarith) _))
    (Real.exp_pos _) hζ (Real.exp_pos _).le (helli.trans hlo) hdi (R i) hRi (L₀ ^ (-d))
    (Real.rpow_pos_of_pos hL₀ _)
  change _ ≤ (8 + 2 * (1 + C)) * ζ
  exact hm.trans (by change 8 * ζ + 2 * U * (L₀ ^ (-d) + _ / _) ≤ _; linarith)


private theorem sample_mem {I : ShortInterval} {n : ℤ} :
    n ∈ I.integers ↔ (n : ℝ) ∈ I.points := by
  simp only [ShortInterval.integers, ShortInterval.points, Finset.mem_Ioc, Set.mem_Ioc,
    Int.floor_lt, Int.le_floor]

private theorem change_mask_scale {D k : ℕ} {Q ell r : ℝ} {A : IntegerSequence}
    (hr : r ≤ ell) (hA : IsTest.{u,v} D k Q ell A) :
    IsTest.{u,v} D k Q r A := by
  have hm {B : IntegerSequence} (hB : IsMaskedTest.{u,v} D k Q ell B) : IsMaskedTest.{u,v} D k Q r B := by
    obtain ⟨m, v, f, K, j, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hB
    exact ⟨m, v, f, K, j, h₁, h₂,
      (mul_le_mul_of_nonneg_left hr K.coe_nonneg).trans h₃, h₄, h₅, h₆⟩
  rcases hA with ⟨B, hB, h⟩ | ⟨B, C, hB, hC, h⟩
  · exact Or.inl ⟨B, hm hB, h⟩
  · exact Or.inr ⟨B, C, hm hB, hm hC, h⟩

private theorem interval_correlation_nonneg {D k : ℕ} {Q ell : ℝ} {W : ℕ → ℝ}
    {S : Finset ℤ} (hQ : 1 ≤ Q) : 0 ≤ correlation.{u,v} D k Q ell W S :=
  (norm_nonneg _).trans (correlation_ge (constant_test D k Q ell hQ))

private theorem integrableOn_window_correlation (D k : ℕ) (Q r : ℝ) (W : ℕ → ℝ)
    (a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers)
      (Set.Icc a b) := by
  have h := floor_window_integrable (fun z => correlation.{u,v} D k Q r W (Finset.Ioc z.1 z.2))
    r a b hab
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp h

/-- Integrating the short moving sum gives each integer sample the same mass.
Only the two strips at the boundaries of the target interval need a positive
weight estimate. -/
private theorem separated_interval_bound (D k : ℕ) (Q ell r : ℝ) (W : ℕ → ℝ)
    (hQ : 1 ≤ Q) (hr : 2 ≤ r) (hre : r ≤ ell)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n)
    (I : ShortInterval) (hI : 0 ≤ I.length) :
    separatedCorrelation.{u,v} D k Q ell W I ≤
      (∫ x in Set.Icc (I.v - r) (I.v + I.length),
        correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers) / r + 8 * r := by
  classical
  let S := Set.Icc (I.v - r) (I.v + I.length)
  let K (x : ℝ) : ShortInterval := ⟨x, r⟩
  let c (x : ℝ) := correlation.{u,v} D k Q r W (K x).integers
  have hr₀ : 0 < r := by linarith
  have hS : MeasurableSet S := measurableSet_Icc
  have hC : IntegrableOn c S := integrableOn_window_correlation D k Q r W _ _ (by linarith)
  unfold separatedCorrelation
  let : Nonempty {J : ShortInterval // J.points ⊆ I.points} := ⟨⟨I, Subset.rfl⟩⟩
  apply ciSup_le
  intro J
  unfold correlation
  let : Nonempty {A : IntegerSequence // IsTest.{u,v} D k Q ell A} := ⟨⟨_, constant_test D k Q ell hQ⟩⟩
  apply ciSup_le
  intro A
  let Z (n : ℤ) := Set.Ico ((n : ℝ) - r) (n : ℝ)
  let f (n : ℤ) : ℝ → ℂ := (Z n).indicator (fun _ => centered W n * A.val n)
  let F (x : ℝ) := ∑ n ∈ J.val.integers, f n x
  let E := Set.Icc (J.val.v - r) J.val.v ∪
    Set.Icc (J.val.v + J.val.length - r) (J.val.v + J.val.length)
  have hE : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hf (n : ℤ) : Integrable (f n) :=
    (integrableOn_const (by simp [Z, Real.volume_Ico]) :
      IntegrableOn (fun _ : ℝ => centered W n * A.val n) (Z n)).integrable_indicator
      measurableSet_Ico
  have hF : IntegrableOn F S :=
    (integrable_finsetSum _ fun n _ => hf n).integrableOn
  have hsub (n : ℤ) (hn : n ∈ J.val.integers) : Z n ⊆ S := by
    have hi := J.property (sample_mem.mp hn)
    intro x hx
    exact ⟨by linarith [hi.1, hx.1], hx.2.le.trans hi.2⟩
  have hInt : (∫ x in S, F x) = (r : ℂ) * ∑ n ∈ J.val.integers, centered W n * A.val n := by
    unfold F
    rw [integral_finsetSum _ (fun n _ => (hf n).integrableOn), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [f]
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr (hsub n hn), setIntegral_const]
    simp [Z, Measure.real, Real.volume_Ico, hr₀.le]
  have hEmeasure : volume.real E ≤ 2 * r := by
    apply (measureReal_union_le _ _).trans
    simp [Measure.real, Real.volume_Icc, hr₀.le, two_mul]
  have hEq (x : ℝ) :
      F x = ∑ n ∈ J.val.integers ∩ (K x).integers, centered W n * A.val n := by
    unfold F
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    have e : x ∈ Z n ↔ n ∈ (K x).integers := by
      rw [sample_mem]
      change ((n : ℝ) - r ≤ x ∧ x < (n : ℝ)) ↔
        (x < (n : ℝ) ∧ (n : ℝ) ≤ x + r)
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    simp [f, Set.indicator_apply, e]
  have hpt (x : ℝ) : ‖F x‖ ≤ c x + E.indicator (fun _ => 4 * r) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, hEq]
      apply (norm_sum_le _ _).trans
      have hmain := mean_abs_le_correlation (D := D) (k := k) (ell := r) (K x) hr hQ hW
      have hmain' := (div_le_iff₀ hr₀).1 hmain
      have hc : (c x / r + 4) * r = c x + 4 * r := by field_simp
      rw [← hc]
      apply le_trans _ hmain'
      have hs : (∑ n ∈ J.val.integers ∩ (K x).integers, ‖centered W n‖) ≤
          ∑ n ∈ (K x).integers, ‖centered W n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right :
          J.val.integers ∩ (K x).integers ⊆ (K x).integers) (fun _ _ _ => norm_nonneg _)
      refine le_trans ?_ hs 
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (test_one_bounded A.property n) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx, add_zero, hEq]
      have h₁ : ¬ (J.val.v - r ≤ x ∧ x ≤ J.val.v) := fun h => hx (Or.inl h)
      have h₂ : ¬ (J.val.v + J.val.length - r ≤ x ∧ x ≤ J.val.v + J.val.length) :=
        fun h => hx (Or.inr h)
      by_cases hinside : J.val.v ≤ x ∧ x + r ≤ J.val.v + J.val.length
      · have hk : (K x).integers ⊆ J.val.integers := by
          intro n hn
          have hp := sample_mem.mp hn
          exact sample_mem.mpr ⟨by linarith [hp.1, hinside.1], by linarith [hp.2, hinside.2]⟩
        rw [Finset.inter_eq_right.mpr hk]
        exact correlation_ge (change_mask_scale hre A.property)
      · have hz : J.val.integers ∩ (K x).integers = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n hn
          obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hn
          have ha' := sample_mem.mp ha
          have hb' := sample_mem.mp hb
          apply hinside
          exact ⟨by by_contra! h; exact h₁ ⟨by linarith [ha'.1, hb'.2], h.le⟩,
            by by_contra! h; exact h₂ ⟨by linarith, by linarith [ha'.2, hb'.1]⟩⟩
        rw [hz, Finset.sum_empty, norm_zero]
        exact interval_correlation_nonneg hQ
  have hEfin : volume E ≠ ⊤ := ((measure_union_le _ _).trans_lt (by simp [Real.volume_Icc])).ne
  have hB : IntegrableOn (E.indicator (fun _ : ℝ => 4 * r)) S :=
    (integrableOn_const hEfin : IntegrableOn (fun _ : ℝ => 4 * r) E).integrable_indicator hE
      |>.integrableOn
  have hBound : ‖∫ x in S, F x‖ ≤ (∫ x in S, c x) + 8 * r * r := calc
    _ ≤ ∫ x in S, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ (∫ x in S, c x) + ∫ x in S, E.indicator (fun _ => 4 * r) x := by
      rw [← integral_add hC hB]
      exact setIntegral_mono_on hF.norm (hC.add hB) hS (fun x _ => hpt x)
    _ ≤ _ := by
      rw [integral_indicator hE, Measure.restrict_restrict hE, setIntegral_const, smul_eq_mul]
      have hm := measureReal_mono (μ := volume) (Set.inter_subset_left (s := E) (t := S))
        hEfin
      nlinarith [mul_le_mul_of_nonneg_right (hm.trans hEmeasure) (show 0 ≤ 4 * r by positivity)]
  rw [hInt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le] at hBound
  change ‖∑ n ∈ J.val.integers, centered W n * A.val n‖ ≤ (∫ x in S, c x) / r + 8 * r
  rw [show (∫ x in S, c x) / r + 8 * r = ((∫ x in S, c x) + 8 * r * r) / r by
    rw [add_div, mul_div_cancel_right₀ _ hr₀.ne']]
  apply (le_div_iff₀ hr₀).2
  simpa only [mul_comm r ‖_‖] using hBound

private theorem endpoint_count {m M : ℕ} {ell : ℝ} {I : Fin m → ShortInterval}
    (hsep : ∀ x : ℝ, ((Finset.univ.filter fun j => (I j).v ∈ Set.Ioc x (x + ell))).card ≤ M)
    (x : ℝ) (N : ℕ) :
    (Finset.univ.filter fun j => (I j).v ∈ Set.Ioc x (x + N * ell)).card ≤ N * M := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    let T := (Finset.univ.filter fun j => (I j).v ∈ Set.Ioc x (x + N * ell))
    let U := (Finset.univ.filter fun j => (I j).v ∈ Set.Ioc (x + N * ell) (x + N * ell + ell))
    have hsub : (Finset.univ.filter fun j => (I j).v ∈ Set.Ioc x (x + (N + 1 : ℕ) * ell)) ⊆ T ∪ U := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      apply Finset.mem_union.mpr
      by_cases h : (I j).v ≤ x + N * ell
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.1, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h, by
          have := hj'.2
          push_cast at this
          linarith⟩)
    calc
      _ ≤ (T ∪ U).card := Finset.card_le_card hsub
      _ ≤ T.card + U.card := Finset.card_union_le _ _
      _ ≤ N.succ * M := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add ih (hsep _)

open Classical in
private theorem cover_integral_bound {m : ℕ} (S : Fin m → Set ℝ) (R : Set ℝ)
    (hS : ∀ j, MeasurableSet (S j)) (hR : MeasurableSet R) (hSR : ∀ j, S j ⊆ R)
    (C : ℕ) (hC : ∀ x : ℝ, (@Finset.filter _ (fun j => x ∈ S j)
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤ C)
    (f : ℝ → ℝ) (hf : IntegrableOn f R) (hpos : ∀ x, 0 ≤ f x) :
    (∑ j, ∫ x in S j, f x) ≤ C * ∫ x in R, f x := by
  classical
  have he (j : Fin m) : ∫ x in S j, f x = ∫ x in R, (S j).indicator f x := by
    rw [integral_indicator (hS j), Measure.restrict_restrict (hS j),
      Set.inter_eq_left.mpr (hSR j)]
  simp_rw [he]
  rw [← integral_finsetSum Finset.univ (fun j _ =>
    (hf.mono_set (hSR j)).integrable_indicator (hS j) |>.integrableOn),
    ← integral_const_mul]
  apply setIntegral_mono_on
  · exact integrable_finsetSum _ fun j _ => (hf.mono_set (hSR j)).integrable_indicator (hS j)
      |>.integrableOn
  · exact hf.const_mul _
  · exact hR
  · intro x _
    simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC x) (hpos x)

private theorem separated_family_bound {m : ℕ} (D k M : ℕ) (H Q ell r : ℝ)
    (W : ℕ → ℝ) (R : ShortInterval) (I : Fin m → ShortInterval)
    (hSep : IsSeparated R ell H M I)
    (hR : 0 < R.length) (hRel : ell ≤ R.length) (hH : 0 < H) (hQ : 1 ≤ Q) (hr : 2 ≤ r) (hre : r ≤ ell)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n) :
    (∑ j, separatedCorrelation.{u,v} D k Q ell W (I j)) / R.length ≤
      ((⌈H⌉₊ + 2) * M : ℕ) *
        ((∫ x in (R.v - r)..(R.v + R.length + H * ell),
          correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers / r) / R.length) +
      (24 * M : ℝ) * (r / ell) := by
  classical
  have hr₀ : 0 < r := by linarith
  have hell : 0 < ell := hr₀.trans_le hre
  let S (j : Fin m) := Set.Icc ((I j).v - r) ((I j).v + (I j).length)
  let a := R.v - r
  let b := R.v + R.length + H * ell
  let f (x : ℝ) := correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers
  let N := ⌈H⌉₊ + 2
  have hN : H + 2 ≤ (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_ofNat] using add_le_add (Nat.le_ceil H) (le_rfl (a := (2 : ℝ)))
  have hSR (j : Fin m) : S j ⊆ Set.Icc a b := by
    intro x hx
    obtain ⟨hv, _, hL⟩ := hSep.1 j
    exact ⟨by linarith [hv.1, hx.1], by linarith [hv.2, hx.2]⟩
  have hs (x : ℝ) : (@Finset.filter _ (fun j => x ∈ S j)
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤ N * M := by
    apply le_trans (Finset.card_le_card (t := Finset.univ.filter
      fun j => (I j).v ∈ Set.Ioc (x - (H + 1) * ell) (x - (H + 1) * ell + N * ell)) ?_)
      (endpoint_count hSep.2 _ _)
    intro j hj
    simp only [Finset.mem_filter] at hj
    have hx := hj.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · nlinarith [(hSep.1 j).2.2, hx.2]
    · have hd := mul_le_mul_of_nonneg_right hN hell.le
      nlinarith [hx.1]
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hcov := cover_integral_bound S (Set.Icc a b) (fun _ => measurableSet_Icc) measurableSet_Icc
    hSR (N * M) hs f (integrableOn_window_correlation D k Q r W a b hab)
    (fun _ => interval_correlation_nonneg hQ)
  have hm : (m : ℝ) ≤ M * (R.length / ell + 2) := by
    let N' := ⌈R.length / ell⌉₊ + 1
    have hlen : R.length / ell ≤ (⌈R.length / ell⌉₊ : ℝ) := Nat.le_ceil _
    have h := endpoint_count hSep.2 (R.v - ell) N'
    have he : (Finset.univ.filter fun j : Fin m => (I j).v ∈
        Set.Ioc (R.v - ell) (R.v - ell + N' * ell)) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hj := (hSep.1 j).1
      have hlen' := (div_le_iff₀ hell).1 hlen
      refine ⟨by linarith [hj.1], ?_⟩
      simp only [N', Nat.cast_add, Nat.cast_one]
      nlinarith [hj.2]
    rw [he, Finset.card_univ, Fintype.card_fin] at h
    calc
      (m : ℝ) ≤ (N' : ℝ) * M := by exact_mod_cast h
      _ ≤ _ := by
        rw [mul_comm (M : ℝ)]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        simp only [N', Nat.cast_add, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (a := R.length / ell) (by positivity)]
  have hsum : (∑ j, separatedCorrelation.{u,v} D k Q ell W (I j)) ≤
      ((N * M : ℕ) : ℝ) * ((∫ x in Icc a b, f x) / r) + (m : ℝ) * (8 * r) := calc
    _ ≤ ∑ j, ((∫ x in S j, f x) / r + 8 * r) :=
      Finset.sum_le_sum fun j _ => separated_interval_bound D k Q ell r W hQ hr hre hW _ (hSep.1 j).2.1
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
      exact add_le_add (div_le_div_of_nonneg_right hcov hr₀.le) le_rfl
  have hterr : (m : ℝ) * (8 * r) / R.length ≤ (24 * M : ℝ) * (r / ell) := by
    have hcount : (m : ℝ) ≤ 3 * M * (R.length / ell) := by
      have hh : (1 : ℝ) ≤ R.length / ell := (le_div_iff₀ hell).2 (by simpa using hRel)
      exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)])
    calc
      _ ≤ (3 * M * (R.length / ell)) * (8 * r) / R.length :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (by positivity)) hR.le
      _ = _ := by field_simp; ring
  apply (div_le_div_of_nonneg_right hsum hR.le).trans
  rw [add_div, mul_div_assoc, intervalIntegral.integral_div,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact add_le_add le_rfl hterr


private theorem terminal_pointwise (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ) (b B : ℝ)
    (second : Option (ℝ × ℝ))
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) :
    ∀ W ∈ ({SpecdefSpec.terminalWeight X P ν s b B second,
        SpecdefSpec.intermediateWeight X P ν s second} : Set (ℕ → ℝ)),
      ∀ n : ℕ, 0 < n → W n ≤ (n : ℝ) ^ 3 := by
  intro W hW n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hband (S : Finset ℕ) : bandWeight S n ≤ n := by
    have hmass : 0 ≤ harmonicMass S := Finset.sum_nonneg fun _ _ => by positivity
    have hs : (∑ p ∈ S, if p ∣ n then (1 : ℝ) else 0) ≤
        (n : ℝ) * harmonicMass S := by
      rw [harmonicMass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∣ n
      · have hd := Nat.le_of_dvd hn hp
        have hpp : 0 < p := Nat.pos_of_ne_zero (fun h => by simp [h, hn.ne'] at hp)
        rw [ite_eq_left hp, mul_one_div]
        exact (le_div_iff₀ (Nat.cast_pos.mpr hpp)).2 (by simpa using (Nat.cast_le.mpr hd : (p : ℝ) ≤ (n : ℝ)))
      · simp only [ite_eq_right hp]; positivity
    unfold bandWeight
    by_cases hz : harmonicMass S = 0
    · simp [hz]
    · calc
        _ ≤ (harmonicMass S)⁻¹ * ((n : ℝ) * harmonicMass S) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hmass)
        _ = _ := by field_simp
  have hi : SpecdefSpec.initialWeight P ν s n ≤ n := by
    unfold SpecdefSpec.initialWeight primeDrawWeight weightedAverage
    simp only [smul_eq_mul]
    calc
      _ ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin s => SpecdefSpec.dyadicPrimeBand P),
          (∏ i, ν (q i)) * (n : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ =>
          hν.1 _ (Fintype.mem_piFinset.mp hq j))
        split
        · exact Nat.cast_le.mpr (Nat.le_of_dvd hn (by assumption))
        · positivity
      _ = _ := by rw [← Finset.sum_mul, ← Finset.prod_univ_sum]; simp [hν.2]
  have hband0 (S : Finset ℕ) : 0 ≤ bandWeight S n := by
    unfold bandWeight harmonicMass
    apply mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity))
    exact Finset.sum_nonneg fun p _ => by split <;> norm_num
  have hint : SpecdefSpec.intermediateWeight X P ν s second n ≤ (n : ℝ) ^ 2 := by
    cases second with
    | none => exact hi.trans (by nlinarith)
    | some p =>
      change _ * bandWeight (SpecdefSpec.logPrimeBand X p.1 p.2) n ≤ _
      exact (mul_le_mul hi (hband _) (hband0 _) (Nat.cast_nonneg _)).trans_eq (by ring)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
  rcases hW with rfl | rfl
  · exact (mul_le_mul hint (hband _) (hband0 _) (by positivity)).trans_eq (by ring)
  · exact hint.trans (by nlinarith)

private theorem negative_location_bound (D k : ℕ) (Q r : ℝ) (W : ℕ → ℝ)
    (hQ : 1 ≤ Q) (hr : 2 ≤ r)
    (hW : ∀ n, 0 ≤ SpecdefSpec.intervalWeight W n)
    (hW' : ∀ n : ℕ, 0 < n → W n ≤ (n : ℝ) ^ 3) :
    (∫ x in (-r)..(0 : ℝ), correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers / r)
      ≤ 2 * r * (r ^ 3 + 1) := by
  have hr₀ : 0 < r := by linarith
  have hi := floor_window_integrable (fun z =>
    correlation.{u,v} D k Q r W (Finset.Ioc z.1 z.2) / r) r (-r) 0 (by linarith)
  calc
    _ ≤ ∫ x in (-r)..(0 : ℝ), 2 * (r ^ 3 + 1) := by
      apply intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      intro x hx
      let I : ShortInterval := ⟨x, r⟩
      have hc := card_div_length_le_two I hr
      apply (div_le_div_of_nonneg_right (correlation_bound D k Q r W I.integers hQ) hr₀.le).trans
      have hb (n : ℤ) (hn : n ∈ I.integers) :
          |SpecdefSpec.intervalWeight W n - 1| ≤ r ^ 3 + 1 := by
        have h := sample_mem.mp hn
        have hv : SpecdefSpec.intervalWeight W n ≤ r ^ 3 := by
          unfold SpecdefSpec.intervalWeight
          split
          · rename_i hp
            have hn' : 0 < n.toNat := Int.pos_iff_toNat_pos.mp hp
            have hnr : (n.toNat : ℝ) ≤ r := by
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
              linarith [h.2, hx.2]
            exact (hW' _ hn').trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnr 3)
          · positivity
        rw [abs_le]
        have hp : 0 ≤ r ^ 3 := by positivity
        constructor <;> linarith [hW n]
      calc
        _ ≤ (∑ n ∈ I.integers, (r ^ 3 + 1)) / r :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hb) hr₀.le
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hc (show 0 ≤ r ^ 3 + 1 by positivity)
    _ = _ := by simp [intervalIntegral.integral_const]; ring

private theorem logpower_div_long_le_small {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    (hX : Tendsto X l atTop) (hY : IsLogarithmicScale l X Y) (K A : ℝ) :
    ∀ᶠ i in l, 0 < Y i ∧ L (X i) ^ K / Y i ≤ Real.exp (-(tStar (X i) ^ A)) := by
  obtain ⟨C, _, hC⟩ := hY
  have hlog := ((isLittleO_log_rpow_rpow_atTop (K + 1 + C) (s := 1) zero_lt_one)
    |>.comp_tendsto hX).def (c := 1) zero_lt_one
  filter_upwards [hC, hlog, eventually_spectral_le_logpower hX A 1 zero_lt_one,
    hX.eventually_gt_atTop 0, (tendsto_L hX).eventually_gt_atTop 0] with i hCi hpi hsi hXi hLi
  have hyl : X i * L (X i) ^ (-C) ≤ Y i :=
    (mul_comm _ _).le.trans ((le_div_iff₀ hXi).1 hCi.1)
  have hy : 0 < Y i := (by positivity : 0 < X i * L (X i) ^ (-C)).trans_le hyl
  have hp : L (X i) ^ (K + 1 + C) ≤ X i := by
    have hh : |L (X i) ^ (K + 1 + C)| ≤ X i := by
      simpa [L, Real.norm_of_nonneg hXi.le, Real.norm_eq_abs] using hpi
    exact (le_abs_self _).trans hh
  refine ⟨hy, ?_⟩
  have hq : L (X i) ^ (K + 1) ≤ Y i := calc
    _ = (L (X i) ^ (K + 1 + C)) * L (X i) ^ (-C) := by
      rw [← Real.rpow_add hLi]
      congr 1
      ring
    _ ≤ X i * L (X i) ^ (-C) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := hyl
  rw [Real.exp_neg, ← spectralEnvelope]
  apply (div_le_iff₀ hy).2
  apply (le_inv_mul_iff₀' (Real.exp_pos _)).2
  calc
    _ ≤ L (X i) ^ K * L (X i) ^ (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa [spectralEnvelope] using hsi) (by positivity)
    _ = _ := (Real.rpow_add hLi _ _).symm
    _ ≤ _ := hq

private theorem split_location_integral (f : ℤ × ℤ → ℝ) (r a b u v : ℝ)
    (hr : 0 ≤ r) (h₁ : -r ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ v) (h₄ : 0 ≤ u)
    (h₅ : u ≤ v) (hu : u ≤ max 0 a)
    (hf : ∀ x : ℝ, 0 ≤ f (⌊x⌋, ⌊x + r⌋)) :
    let g := fun x : ℝ => f (⌊x⌋, ⌊x + r⌋)
    (∫ x in a..b, g x) ≤ (∫ x in (-r)..0, g x) + (∫ x in u..v, g x) := by
  dsimp only
  let g := fun x : ℝ => f (⌊x⌋, ⌊x + r⌋)
  have hmono {p q y z : ℝ} (hp : y ≤ p) (hq : p ≤ q) (hz : q ≤ z) :
      (∫ x in p..q, g x) ≤ ∫ x in y..z, g x :=
    intervalIntegral.integral_mono_interval hp hq hz (Eventually.of_forall hf)
      (floor_window_integrable _ _ _ _ (hp.trans (hq.trans hz)))
  by_cases ha : 0 ≤ a
  · have h := hmono (show u ≤ a by simpa [max_eq_right ha] using hu) h₂ h₃
    exact h.trans (le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by linarith)
      fun x _ => hf x))
  · have uz : u = 0 := le_antisymm (by simpa [max_eq_left (le_of_not_ge ha)] using hu) h₄
    have hneg : -r ≤ (0 : ℝ) := by linarith
    have hv : 0 ≤ v := by linarith
    rw [uz, intervalIntegral.integral_add_adjacent_intervals
      (floor_window_integrable _ _ _ _ hneg) (floor_window_integrable _ _ _ _ hv)]
    exact hmono h₁ h₂ h₃

private theorem separated_of_locationMean
    (hmean : locationMeanStatement.{w,u,v}) : separatedStatement.{w,u,v} := by
  intro ι l X P ν a b B s second R hX hdata hR D k M H F u v hH hF hu huv A hA
  let Y := fun i => (R i).length
  let L₁ := fun i => L (X i) ^ v
  let R' := fun i => ShortInterval.mk (max 0 ((R i).v - L₁ i))
    ((R i).v + Y i + H * L₁ i - max 0 ((R i).v - L₁ i))
  have hY := hR.1
  have hRcomp : ∀ᶠ i in l, 0 < Y i ∧ L₁ i ≤ Y i ∧
      Y i ≤ (R' i).length ∧ (R' i).length ≤ (H + 2) * Y i := by
    filter_upwards [logpower_div_long_le_small hX hY v 1, hR.2,
      (tendsto_L hX).eventually_gt_atTop 0, (tendsto_tStar hX).eventually_ge_atTop 1]
      with i ⟨hy, hyl⟩ hleft hL hT
    have hE : Real.exp (-(tStar (X i) ^ (1 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith) _))
    have hy' := (div_le_iff₀ hy).1 (hyl.trans hE)
    have hLv : 0 ≤ L₁ i := Real.rpow_nonneg hL.le _
    refine ⟨hy, by simpa using hy', ?_, ?_⟩
    · dsimp only [R']
      have hm : max 0 ((R i).v - L₁ i) ≤ (R i).v := max_le hleft (by linarith)
      nlinarith
    · dsimp only [R']
      have hm := le_max_right (0 : ℝ) ((R i).v - L₁ i)
      have hprod := mul_le_mul_of_nonneg_left hy' hH.le
      nlinarith
  have hlR' : SpWeightSpec.IsLongInterval l X R' := by
    refine ⟨?_, Eventually.of_forall fun i => le_max_left _ _⟩
    obtain ⟨K, hK, hKR⟩ := hY
    refine ⟨K + 1, by positivity, ?_⟩
    filter_upwards [hKR, hRcomp, hX.eventually_gt_atTop 0,
      (tendsto_L hX).eventually_ge_atTop (max 1 (H + 2))] with i hi hc hXi hLi
    have hL : 1 ≤ L (X i) := (le_max_left _ _).trans hLi
    refine ⟨?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith : -(K + 1) ≤ -K)).trans
        (hi.1.trans (div_le_div_of_nonneg_right hc.2.2.1 hXi.le))
    · calc
        _ ≤ ((H + 2) * Y i) / X i := div_le_div_of_nonneg_right hc.2.2.2 hXi.le
        _ ≤ (L (X i)) * L (X i) ^ K := by
          rw [mul_div_assoc]
          exact mul_le_mul ((le_max_right _ _).trans hLi) hi.2 (div_nonneg hc.1.le hXi.le) (by linarith)
        _ = _ := by rw [Real.rpow_add (by linarith : 0 < L (X i)), Real.rpow_one, mul_comm]
  obtain ⟨C, hC, hlong⟩ := hmean l X P ν a b B s second R' hX hdata hlR'
    D k F (u / 2) v hF (by positivity) (by linarith) A hA
  let C₁ : ℝ := ((⌈H⌉₊ + 2) * M : ℕ)
  refine ⟨C₁ * (4 + C * (H + 2)) + 24 * M + 1, by positivity, ?_⟩
  have hmin : ∀ᶠ i in l, 2 ≤ L (X i) ^ (u / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < u / 2)).comp (tendsto_L hX)).eventually_ge_atTop 2
  filter_upwards [hRcomp, hR.2, hlong, hmin, (tendsto_L hX).eventually_ge_atTop 1,
    (tendsto_tStar hX).eventually_ge_atTop 1,
    eventually_spectral_le_logpower hX A (u / 2) (by positivity),
    logpower_div_long_le_small hX hY (4 * v) A, hdata.2.2.2.2.2.2.1] with
    i hc hleft hlong' hmin' hL hT hen htail hν
  intro ell hlo hhi m I hSep W hW
  let Q := spectralEnvelope F (X i)
  let ζ := Real.exp (-(tStar (X i) ^ A))
  let r := ell * ζ
  have hL₀ : 0 < L (X i) := by linarith
  have hell : 0 < ell := (Real.rpow_pos_of_pos hL₀ u).trans_le hlo
  have hQ : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg (by linarith : 0 ≤ tStar (X i)) _)
  have hr₁ : L (X i) ^ (u / 2) ≤ r := calc
    _ = L (X i) ^ u * (L (X i) ^ (u / 2))⁻¹ := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub hL₀]
      congr 1
      ring
    _ ≤ r := mul_le_mul hlo (by
      change _ ≤ Real.exp (-(tStar (X i) ^ A))
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hen) (by positivity) hell.le
  have hr : 2 ≤ r := hmin'.trans hr₁
  have hr₀ : 0 < r := by linarith
  have hζ : ζ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (show 0 ≤ tStar (X i) by linarith) _))
  have hre : r ≤ ell := mul_le_of_le_one_right hell.le hζ
  have hrv := hre.trans hhi
  have hW₀ := terminal_nonneg _ _ _ _ _ _ _ hν.2.2 W hW
  have hW₁ := terminal_pointwise _ _ _ _ _ _ _ hν.2.2 W hW
  let g (x : ℝ) := correlation.{u,v} D k Q r W (ShortInterval.mk x r).integers / r
  have hcomp := separated_family_bound D k M H Q ell r W (R i) I hSep hc.1
    (hhi.trans hc.2.1) hH hQ hr hre hW₀
  have heq : r / ell = ζ := by dsimp only [r]; field_simp
  have ha : (R i).v - r ≤ (R i).v + (R i).length + H * ell := by
    have hy : 0 < (R i).length := hc.1
    nlinarith
  have hs : (∫ x in ((R i).v - r)..((R i).v + (R i).length + H * ell), g x) ≤
      (∫ x in (-r)..(0 : ℝ), g x) + (∫ x in (R' i).v..((R' i).v + (R' i).length), g x) := by
    apply split_location_integral (fun z => correlation.{u,v} D k Q r W (Finset.Ioc z.1 z.2) / r)
      r _ _ _ _ hr₀.le (by linarith) ha
    · dsimp only [R']
      have h := mul_le_mul_of_nonneg_left hhi hH.le
      change _ ≤ _ + (_ + _ + H * L₁ i - _)
      linarith
    · exact le_max_left _ _
    · dsimp only [R']
      have hrr : 0 < (R' i).length := hc.1.trans_le hc.2.2.1
      linarith
    · exact max_le_max le_rfl (sub_le_sub_left hrv _)
    · intro x
      exact div_nonneg (interval_correlation_nonneg hQ) hr₀.le
  have hneg : (∫ x in (-r)..(0 : ℝ), g x) / (R i).length ≤ 4 * ζ := calc
    _ ≤ (2 * r * (r ^ 3 + 1)) / Y i :=
      div_le_div_of_nonneg_right (negative_location_bound D k Q r W hQ hr hW₀ hW₁) hc.1.le
    _ ≤ 4 * (L (X i) ^ (4 * v) / Y i) := by
      rw [← mul_div_assoc, show L (X i) ^ (4 * v) = (L₁ i) ^ 4 by
        simpa [L₁, mul_comm] using Real.rpow_mul_natCast hL₀.le v 4]
      apply div_le_div_of_nonneg_right _ hc.1.le
      have hp : 1 ≤ r ^ 3 := one_le_pow₀ (by linarith)
      have hh : r ^ 4 ≤ (L₁ i) ^ 4 := pow_le_pow_left₀ hr₀.le hrv _
      nlinarith [mul_le_mul_of_nonneg_left hp hr₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left htail.2 (by norm_num)
  have hpos : (∫ x in (R' i).v..((R' i).v + (R' i).length), g x) / (R i).length ≤
      C * (H + 2) * ζ := by
    have hpos₀ : 0 < (R' i).length := hc.1.trans_le hc.2.2.1
    have hh := (div_le_iff₀ hpos₀).1 (hlong' r hr₁ hrv W hW)
    apply (div_le_iff₀ hc.1).2
    exact hh.trans (by
      have h := mul_le_mul_of_nonneg_left hc.2.2.2 (show 0 ≤ C * ζ by positivity)
      dsimp only [Y] at h
      linarith)
  have hh := div_le_div_of_nonneg_right hs hc.1.le
  rw [add_div] at hh
  have hintegral := hh.trans (add_le_add hneg hpos)
  have hf := hcomp.trans (add_le_add
    (mul_le_mul_of_nonneg_left hintegral (show 0 ≤ C₁ from Nat.cast_nonneg _))
    (le_of_eq (congrArg (fun z : ℝ => 24 * M * z) heq)))
  exact hf.trans (by dsimp only [C₁] at *; nlinarith [Real.exp_pos (-(tStar (X i) ^ A))])


/-- Prime division uses only positivity of the integer divisor. The rescaled
test still evaluates the smooth mask on its original normalized coordinate. -/
private theorem terminal_atom_divide {D k r : ℕ} {Q : ℝ}
    {I : ShortInterval} {A : IntegerSequence} {p : ℕ} (hp : 0 < p)
    (hA : SpecdefSpec.IsTerminalAtom.{u,v} D k r Q I A) :
    SpecdefSpec.IsTerminalAtom.{u,v} D k r Q (I.divide (p : ℝ))
      (fun n => A ((p : ℤ) * n)) := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  obtain ⟨hI, b, v, f, hb, hv, hf, hA⟩ := hA
  refine ⟨div_pos hI hp₀, b, (fun n => v ((p : ℤ) * n)), (fun n => f ((p : ℤ) * n)),
    hb, ?_, ?_, ?_⟩
  · obtain ⟨hv, q, hq, hqQ, hvp⟩ := hv
    exact ⟨fun n => hv _, q, hq, hqQ, fun n => by
      change v ((p : ℤ) * (n + q)) = v ((p : ℤ) * n)
      rw [mul_add]
      exact (hvp.int_mul (p : ℤ)) _⟩
  · by_cases hr : r = 0
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_left hr] at hf ⊢
      obtain ⟨c, hc, hcQ, he⟩ := hf
      exact ⟨c, hc, hcQ, fun _ => he _⟩
    · simp only [SpecdefSpec.IsTerminalNilsequence, ite_eq_right hr] at hf ⊢
      obtain ⟨hrD, N, M, B, g, F, hL, hH, ⟨q, rfl⟩, hF, hnorm, hu, he⟩ := hf
      let q' : M.AdaptedPolynomial :=
        ⟨fun i => ((p : ℝ) ^ (i : ℕ)) • q.coefficient i,
          fun i => by
            obtain ⟨T, _, hT⟩ := B.adapted_tail i
            have hm := q.mem_layer i
            change q.coefficient i ∈ M.lieLayer (i : ℕ) at hm
            change (p : ℝ) ^ (i : ℕ) • q.coefficient i ∈ M.lieLayer (i : ℕ)
            rw [hT] at hm ⊢
            exact Submodule.smul_mem _ _ hm⟩
      have hq (t : ℝ) :
          FilteredLieGroup.AdaptedPolynomial.eval q' t =
            FilteredLieGroup.AdaptedPolynomial.eval q ((p : ℝ) * t) := by
        unfold FilteredLieGroup.AdaptedPolynomial.eval
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [q', smul_smul, mul_pow, mul_comm]
      refine ⟨hrD, N, M, B, _, F, hL, hH, ⟨q', rfl⟩, hF, hnorm, hu, ?_⟩
      intro n
      rw [he, hq, Int.cast_mul, Int.cast_natCast]
  · intro n hn
    have hn' : ((p : ℤ) * n) ∈ I.integers := by
      have h := sample_mem.mp hn
      change I.v / (p : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ I.v / (p : ℝ) + I.length / (p : ℝ) at h
      rw [← add_div] at h
      rw [sample_mem, ShortInterval.points, Set.mem_Ioc, Int.cast_mul, Int.cast_natCast, mul_comm]
      exact ⟨(div_lt_iff₀ hp₀).1 h.1, (le_div_iff₀ hp₀).1 h.2⟩
    change A ((p : ℤ) * n) = _
    rw [hA _ hn']
    have heq : (((p : ℝ) * (n : ℝ)) - I.v) / I.length =
        ((n : ℝ) - I.v / (p : ℝ)) / (I.length / (p : ℝ)) := by
      field_simp
    simp only [SpecdefSpec.terminalAtomValue, ShortInterval.divide, Int.cast_mul, Int.cast_natCast, heq]

/-- The test after positive integer division is controlled on every overlap
using the divided interval's full length in the mask bound. -/
theorem divided_restriction {D k r : ℕ} {Q ell : ℝ} {I : ShortInterval} {A : IntegerSequence}
    {p : ℕ} (hp : 0 < p) (hell : 0 < ell)
    (hA : SpecdefSpec.IsTerminalAtom.{u,v} D k r Q I A) :
    ∃ A', IsMaskedTest.{u,v} D k (max Q (Q * ell / (I.length / (p : ℝ)))) ell A' ∧
      ∀ n ∈ (I.divide (p : ℝ)).integers, A' n = A ((p : ℤ) * n) :=
  restriction D k r Q ell _ _ hell (terminal_atom_divide hp hA)


theorem measurable_correlation (D k : ℕ) (Q ell : ℝ) (W : ℕ → ℝ) :
    Measurable fun x : ℝ => correlation.{u,v} D k Q ell W (ShortInterval.mk x ell).integers := by
  let g : ℤ × ℤ → ℝ := fun z => correlation.{u,v} D k Q ell W (Finset.Ioc z.1 z.2)
  change Measurable (g ∘ fun x : ℝ => (⌊x⌋, ⌊x + ell⌋))
  exact (measurable_of_countable g).comp
    (Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const ell)))

theorem locationMean : locationMeanStatement.{w,u,v} :=
  locationMean_of_gowers SpWeight.localGowers

theorem separated : separatedStatement.{w,u,v} :=
  separated_of_locationMean locationMean

end

end LocalUniformity.SpSeparated
