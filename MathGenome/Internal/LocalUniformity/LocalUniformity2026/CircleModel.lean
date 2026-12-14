import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CircleModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Homotopy.Product
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Data.Finset.Sort
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Manifold ContDiff commutatorElement

namespace LocalUniformity.CircleModel

open CircleModelSpec

noncomputable section

set_option linter.style.haveILetI false

private abbrev toReal (x : realLine.G) : ℝ := x

private theorem exp_realLine (x : realLine.Algebra) : realLine.exp x = x := by
  have he : realLine.IsExponential (fun X => X) := by
    refine ⟨rfl, fun X => ?_⟩
    let a : ℝ := X
    refine ⟨?_, ?_⟩
    · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t * a)
      exact (contDiff_id.mul contDiff_const).contMDiff
    · intro t
      change
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s * a) t ((NormedSpace.fromTangentSpace t).symm 1) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t * a + s) 0 a
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => s * a) t 1 = fderiv ℝ (fun s : ℝ => t * a + s) 0 a
      have h₁ : fderiv ℝ (fun s : ℝ => s * a) t = ContinuousLinearMap.toSpanSingleton ℝ a := by
        simpa using ((hasDerivAt_id t).mul_const a).hasFDerivAt.fderiv
      have h₂ : fderiv ℝ (fun s : ℝ => t * a + s) 0 =
          ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (t * a)).hasFDerivAt.fderiv
      rw [h₁, h₂]
      simp
  exact (congrFun ((ExpDerivative.exponential realLine).2 _ he) x).symm

private theorem mem_integerLattice (x : realLine.G) :
    x ∈ integerLattice ↔ ∃ n : ℤ, (n : ℝ) = x := by
  let y : ℝ := x
  change y ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ ∃ n : ℤ, (n : ℝ) = y
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem integerLattice_isLattice : IsLattice integerLattice := by
  refine ⟨?_, ?_⟩
  · change DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ))
    infer_instance
  · change CompactSpace (AddCircle (1 : ℝ))
    letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    infer_instance

open private lattice_comap from MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupFiltration in
private theorem isLattice_subgroupOf_top {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) (hΓ : IsLattice Γ) : IsLattice (Γ.subgroupOf ⊤) := by
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  apply lattice_comap e continuous_subtype_val _ Γ hΓ
  exact continuous_id.subtype_mk _

private def circleManifold (k : ℕ) (hk : 1 ≤ k) :
    FilteredNilmanifold realLine k where
  lattice := integerLattice
  isLattice := integerLattice_isLattice
  layer i := if i ≤ k then ⊤ else ⊥
  layer_zero := ite_eq_left (Nat.zero_le _)
  layer_one := ite_eq_left hk
  decreasing i j hij := by
    dsimp only
    split_ifs with hj hi
    · rfl
    · exact (hi (hij.trans hj)).elim
    · exact bot_le
    · rfl
  trivial _ hi := ite_eq_right hi.not_ge
  commutator_le i j := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have h : ⁅x, y⁆ = 1 := by
      let a : ℝ := x
      let b : ℝ := y
      change a + b + -a + -b = 0
      ring
    rw [h]
    exact Subgroup.one_mem _
  closed i := by
    split_ifs
    · exact isClosed_univ
    · simpa only [Subgroup.coe_bot] using (isClosed_singleton : IsClosed {(1 : realLine.G)})
  connected i := by
    split_ifs
    · exact isConnected_univ (α := ℝ)
    · simpa only [Subgroup.coe_bot] using (isConnected_singleton (x := (1 : realLine.G)))
  rational i := by
    by_cases hi : i ≤ k
    · rw [ite_eq_left hi]
      exact isLattice_subgroupOf_top _ integerLattice_isLattice
    · rw [ite_eq_right hi]
      constructor <;> infer_instance

private def lineBasis : Module.Basis (Fin 1) ℝ realLine.Algebra :=
  Module.Basis.singleton (Fin 1) ℝ

private theorem lineBasis_apply (i : Fin 1) : lineBasis i = (show ℝ from 1) := by
  exact Module.Basis.singleton_apply (Fin 1) ℝ i

private theorem circle_orderedExp (t : Fin 1 → ℝ) :
    orderedExponential (fun i => lineBasis i) t = t 0 := by
  rw [orderedExponential, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    exp_realLine, lineBasis_apply]
  change t 0 * 1 = t 0
  ring

private theorem lineTail (j : ℕ) :
    basisTail (fun i => lineBasis i) j = if j = 0 then ⊤ else ⊥ := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [basisTail]
  · simp [basisTail, hj]

private def circleBasis (k : ℕ) (hk : 1 ≤ k) :
    AdaptedIntegralBasis (circleManifold k hk) 1 where
  basis := lineBasis
  ideal_tail j X Z hz := by
    rw [lineTail] at hz ⊢
    split_ifs at hz ⊢
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at hz ⊢
      simp [hz]
  adapted_tail i := by
    by_cases hi : i ≤ k
    · refine ⟨0, by decide, ?_⟩
      simp [FilteredNilmanifold.lieLayer, FilteredLieGroup.lieLayer,
        FilteredNilmanifold.toFilteredLieGroup, circleManifold, hi, lineTail]
    · refine ⟨1, by decide, ?_⟩
      ext X
      simp only [FilteredNilmanifold.lieLayer, FilteredLieGroup.lieLayer,
        FilteredNilmanifold.toFilteredLieGroup, circleManifold, ite_eq_right hi,
        Set.mem_preimage, Subgroup.coe_bot, exp_realLine,
        lineTail, Nat.one_ne_zero, ite_false]
      rfl
  bijective := by
    rw [show orderedExponential (fun i => lineBasis i) =
      (fun t : Fin 1 → ℝ => t 0) from funext circle_orderedExp]
    refine ⟨fun a b hab => funext fun i => ?_, fun x => ⟨fun _ => x, rfl⟩⟩
    rw [Subsingleton.elim i 0]
    exact hab
  integral := by
    ext x
    change (∃ z : Fin 1 → ℤ, _) ↔ x ∈ integerLattice
    simp only [circle_orderedExp, mem_integerLattice]
    exact ⟨fun ⟨z, hz⟩ => ⟨z 0, hz⟩, fun ⟨n, hn⟩ => ⟨fun _ => n, hn⟩⟩

theorem circle : circleStatement := by
  intro k hk
  have hchart (x : ℝ) : (circleBasis k hk).orderedChart x 0 = x := by
    rw [← circle_orderedExp ((circleBasis k hk).orderedChart x)]
    exact (circleBasis k hk).orderedChart.symm_apply_apply x
  refine ⟨⟨circleManifold k hk, circleBasis k hk, rfl, fun _ => rfl, hchart⟩, ?_⟩
  intro i j l
  rw [Subsingleton.elim j i, lie_self, map_zero, Finsupp.zero_apply]
  exact ⟨0, by simp, by simp [rationalHeight]⟩

private theorem circle_poly {k : ℕ} (S : StandardCircle k) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ k) :
    ∃ g : S.manifold.AdaptedPolynomial, ∀ t : ℝ,
      FilteredLieGroup.AdaptedPolynomial.eval g t = P.eval t := by
  refine ⟨⟨fun i => P.coeff i, fun i => ?_⟩, ?_⟩
  · change realLine.exp _ ∈ S.manifold.layer i
    simpa only [S.layer_eq, ite_eq_left (show (i : ℕ) ≤ k by omega)] using
      (Subgroup.mem_top (x := realLine.exp (P.coeff i)))
  · intro t
    rw [FilteredLieGroup.AdaptedPolynomial.eval, exp_realLine, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le hP)]
    change (∑ i : Fin (k + 1), t ^ (i : ℕ) * P.coeff i) = _
    simp_rw [mul_comm (t ^ _)]
    exact Fin.sum_univ_eq_sum_range (fun i => P.coeff i * t ^ i) (k + 1)

private theorem circle_linear (S : StandardCircle 1) (a : ℝ) :
    ∃ g : S.manifold.AdaptedPolynomial, ∀ t : ℝ,
      FilteredLieGroup.AdaptedPolynomial.eval g t = a * t := by
  obtain ⟨g, hg⟩ := circle_poly S (Polynomial.C a * Polynomial.X)
    (by simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le a 1)
  exact ⟨g, fun t => by simpa using hg t⟩

private def liftPeriodic {k : ℕ} (S : StandardCircle k) (f : ℝ → ℂ)
    (hf : Function.Periodic f 1) : S.manifold.Quotient → ℂ :=
  Quotient.lift f (by
    intro x y h
    have hxy := QuotientGroup.leftRel_apply.mp h
    rw [S.lattice_eq] at hxy
    obtain ⟨n, hn⟩ := (mem_integerLattice _).mp hxy
    change (n : ℝ) = -toReal x + toReal y at hn
    have hy : toReal x + (n : ℝ) * 1 = toReal y := by linarith
    change f (toReal x) = f (toReal y)
    rw [← hy]
    exact ((hf.int_mul n) (toReal x)).symm)

private theorem circle_chainDistance {k : ℕ} (S : StandardCircle k) (x y : realLine.G) :
    S.basis.chainDistance x y = dist (toReal x) (toReal y) := by
  have hnorm (a : realLine.G) : ‖S.basis.orderedChart a‖ = ‖toReal a‖ := by
    have hc : S.basis.orderedChart a (0 : Fin 1) = toReal a := S.orderedChart_eq (toReal a)
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      rw [Subsingleton.elim i 0, hc]
    · simpa only [hc] using norm_le_pi_norm (S.basis.orderedChart a) 0
  have hstep (a b : realLine.G) : S.basis.stepCost a b = dist (toReal a) (toReal b) := by
    unfold AdaptedIntegralBasis.stepCost
    rw [hnorm, hnorm]
    change min ‖toReal a + -toReal b‖ ‖toReal b + -toReal a‖ = _
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm (toReal b) (toReal a), min_self]
  have hchain (l : List realLine.G) (a b : realLine.G) :
      dist (toReal a) (toReal b) ≤ S.basis.chainCost a l b := by
    induction l generalizing a with
    | nil => exact (hstep a b).ge
    | cons c l ih =>
      rw [AdaptedIntegralBasis.chainCost, hstep]
      exact (dist_triangle (toReal a) (toReal c) (toReal b)).trans (add_le_add_right (ih c) _)
  apply le_antisymm
  · exact (ciInf_le ⟨_, by rintro _ ⟨l, rfl⟩; exact hchain l x y⟩ []).trans
      (hstep x y).le
  · exact le_ciInf fun l => hchain l x y

private theorem circle_lift_bound {k : ℕ} (S : StandardCircle k)
    (f : ℝ → ℂ) (hf : Function.Periodic f 1) (C : ℝ) (hc₀ : 0 ≤ C)
    (h : ∀ a b, ‖f a - f b‖ ≤ C * dist a b) (x y : S.manifold.Quotient) :
    ‖liftPeriodic S f hf x - liftPeriodic S f hf y‖ ≤ C * S.basis.quotientDistance x y := by
  by_cases hc : 0 < C
  · rw [mul_comm C]
    apply (div_le_iff₀ hc).1
    apply le_csInf
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨_, a, b, rfl, rfl, rfl⟩
    · rintro r ⟨a, b, rfl, rfl, rfl⟩
      apply (div_le_iff₀ hc).2
      rw [circle_chainDistance, mul_comm]
      exact h (toReal a) (toReal b)
  · have hC : C = 0 := le_antisymm (le_of_not_gt hc) hc₀
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change ‖f (toReal a) - f (toReal b)‖ ≤ _
    simpa [hC] using h (toReal a) (toReal b)

private theorem phase_add (x y : ℝ) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_periodic : Function.Periodic additivePhase 1 := by
  intro x
  have h : additivePhase 1 = 1 := by
    simp [additivePhase]
  rw [phase_add, h, mul_one]

private theorem phase_norm (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_bound (x y : ℝ) :
    ‖additivePhase x - additivePhase y‖ ≤ (2 * Real.pi) * dist x y := by
  have hx : additivePhase x = additivePhase (x - y) * additivePhase y := by
    rw [← phase_add, sub_add_cancel]
  rw [hx, show additivePhase (x - y) * additivePhase y - additivePhase y =
    (additivePhase (x - y) - 1) * additivePhase y by ring, norm_mul, phase_norm, mul_one]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  simpa only [additivePhase, mul_comm _ Complex.I, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity), Real.dist_eq] using h

theorem polynomialPhase : polynomialPhaseStatement := by
  intro k hk S
  let F := liftPeriodic S additivePhase phase_periodic
  refine ⟨F, ⟨hk, ⟨2 * Real.pi, by positivity, circle_lift_bound S _ _ _ (by positivity) phase_bound⟩, ?_⟩,
    fun _ => rfl, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact (phase_norm (toReal x)).le
  · intro P hP
    obtain ⟨g, hg⟩ := circle_poly S P hP
    refine ⟨g, hg, fun n => ?_⟩
    rw [AtomSpec.nilsequence, hg]
    rfl

theorem cyclicCharacter : cyclicCharacterStatement := by
  intro S
  obtain ⟨F, hF, hphase, _⟩ := polynomialPhase 1 le_rfl S
  refine ⟨F, hF, hphase, ?_⟩
  intro d _ a
  obtain ⟨g, hg⟩ := circle_linear S ((a : ℝ) / (d : ℝ))
  refine ⟨g, fun n => ⟨?_, ?_⟩⟩
  · rw [hg]
    change (a : ℝ) / (d : ℝ) * (n : ℝ) = (a : ℝ) * (n : ℝ) / (d : ℝ)
    ring
  · rw [AtomSpec.nilsequence, hg]
    rw [show (a : ℝ) / (d : ℝ) * n = (a : ℝ) * n / (d : ℝ) by ring]
    exact hphase _

/-- Linear interpolation of the values on the integer grid of the real line. -/
private def interpolate (w : IntegerSequence) (x : ℝ) : ℂ :=
  (1 - Int.fract x) • w ⌊x⌋ + Int.fract x • w (⌊x⌋ + 1)

private theorem interpolate_onCell (w : IntegerSequence) (n : ℤ) (s : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    interpolate w ((n : ℝ) + s) = (1 - s) • w n + s • w (n + 1) := by
  rcases eq_or_lt_of_le hs' with rfl | hlt
  · rw [← Int.cast_one, ← Int.cast_add]
    simp [interpolate, Int.fract]
  · have hfloor : ⌊(n : ℝ) + s⌋ = n :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    simp [interpolate, Int.fract, hfloor]

private theorem interpolate_norm (w : IntegerSequence) (A : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ A) (x : ℝ) : ‖interpolate w x‖ ≤ A := by
  have h₀ := Int.fract_nonneg x
  have h₁ := (Int.fract_lt_one x).le
  calc
    _ ≤ (1 - Int.fract x) * ‖w ⌊x⌋‖ + Int.fract x * ‖w (⌊x⌋ + 1)‖ := by
      unfold interpolate
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀,
        abs_of_nonneg (sub_nonneg.mpr h₁)] using norm_add_le
          ((1 - Int.fract x) • w ⌊x⌋) (Int.fract x • w (⌊x⌋ + 1))
    _ ≤ (1 - Int.fract x) * A + Int.fract x * A := by gcongr <;> apply hw
    _ = A := by ring

private theorem interpolation_cell_bound (w : IntegerSequence) (A : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ A) (n : ℤ) (x y : ℝ)
    (hx₀ : (n : ℝ) ≤ x) (hxy : x ≤ y) (hy₁ : y ≤ (n : ℝ) + 1) :
    ‖interpolate w y - interpolate w x‖ ≤ (2 * A) * (y - x) := by
  have hxform : interpolate w x =
      (1 - (x - n)) • w n + (x - n) • w (n + 1) := by
    simpa only [add_sub_cancel] using
      interpolate_onCell w n (x - n) (by linarith) (by linarith)
  have hyform : interpolate w y =
      (1 - (y - n)) • w n + (y - n) • w (n + 1) := by
    simpa only [add_sub_cancel] using
      interpolate_onCell w n (y - n) (by linarith) (by linarith)
  rw [hxform, hyform]
  have hidentity :
      (1 - (y - n)) • w n + (y - n) • w (n + 1) -
      ((1 - (x - n)) • w n + (x - n) • w (n + 1)) =
        (y - x) • (w (n + 1) - w n) := by
    module
  rw [hidentity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hb := (norm_sub_le (w (n + 1)) (w n)).trans (add_le_add (hw _) (hw _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy)

private theorem interpolation_ordered_bound (w : IntegerSequence) (A : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ A) (x y : ℝ) (hxy : x ≤ y) :
    ‖interpolate w y - interpolate w x‖ ≤ (2 * A) * (y - x) := by
  let m := ⌊x⌋
  have hm₀ : (m : ℝ) ≤ x := Int.floor_le x
  have hm₁ : x ≤ (m : ℝ) + 1 := (Int.lt_floor_add_one x).le
  have haux (q : ℕ) : ∀ z : ℝ, x ≤ z →
      ((m + (q : ℤ) : ℤ) : ℝ) ≤ z → z ≤ ((m + (q : ℤ) : ℤ) : ℝ) + 1 →
      ‖interpolate w z - interpolate w x‖ ≤ (2 * A) * (z - x) := by
    induction q with
    | zero =>
        intro z hxz _ hz
        exact interpolation_cell_bound w A hw m x z hm₀ hxz (by simpa using hz)
    | succ q ih =>
        intro z _ hz₀ hz₁
        let n : ℤ := m + (q + 1 : ℕ)
        have hn : (n : ℝ) = ((m + (q : ℤ) : ℤ) : ℝ) + 1 := by
          dsimp [n]
          push_cast
          ring
        have hxn : x ≤ (n : ℝ) := by rw [hn]; push_cast; linarith
        have hprev := ih (n : ℝ) hxn (by linarith) hn.le
        have hnext := interpolation_cell_bound w A hw n n z le_rfl hz₀ hz₁
        calc
          _ ≤ ‖interpolate w z - interpolate w n‖ +
              ‖interpolate w n - interpolate w x‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ (2 * A) * (z - n) + (2 * A) * ((n : ℝ) - x) := add_le_add hnext hprev
          _ = _ := by ring
  have hmn : m ≤ ⌊y⌋ := Int.floor_mono hxy
  let q := (⌊y⌋ - m).toNat
  have hq : m + (q : ℤ) = ⌊y⌋ := by
    dsimp [q]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hmn)]
    omega
  exact haux q y hxy (hq ▸ Int.floor_le y) (hq ▸ (Int.lt_floor_add_one y).le)

private theorem interpolation_periodic (w : IntegerSequence) (d : ℕ)
    (hw : Function.Periodic w (d : ℤ)) :
    Function.Periodic (fun t : ℝ => interpolate w ((d : ℝ) * t)) 1 := by
  intro t
  have hmul : (d : ℝ) * (t + 1) = (d : ℝ) * t + d := by ring
  change interpolate w ((d : ℝ) * (t + 1)) = interpolate w ((d : ℝ) * t)
  rw [hmul]
  unfold interpolate
  rw [Int.floor_add_natCast]
  have hfract (x : ℝ) : Int.fract (x + (d : ℝ)) = Int.fract x := by
    simp only [Int.fract, Int.floor_add_natCast, Int.cast_add, Int.cast_natCast]
    ring
  rw [hfract, hw, add_right_comm _ (d : ℤ), hw]

theorem periodic : periodicStatement := by
  intro S D d A w hd hD hA hw hper
  let f (t : ℝ) := interpolate w ((d : ℝ) * t)
  let F := liftPeriodic S f (interpolation_periodic w d hper)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hD' : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨g, hg⟩ := circle_linear S ((d : ℝ)⁻¹)
  have hgt (t : ℝ) : FilteredLieGroup.AdaptedPolynomial.eval g t = t / (d : ℝ) := by
    rw [hg, div_eq_mul_inv, mul_comm]
  have haff (n : ℤ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      F (S.point (((n : ℝ) + s) / d)) = (1 - s) • w n + s • w (n + 1) := by
    change interpolate w ((d : ℝ) * (((n : ℝ) + s) / d)) = _
    rw [← mul_div_assoc, mul_comm (d : ℝ), mul_div_cancel_right₀ _ hd'.ne']
    exact interpolate_onCell w n s hs hs'
  refine ⟨F, g, ?_, ?_, haff, hgt, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact interpolate_norm w A hw _
  · apply circle_lift_bound S f _ _ (by positivity)
    have hordered (x y : ℝ) (hxy : x ≤ y) : ‖f y - f x‖ ≤ (2 * D * A) * dist y x := by
      have h := interpolation_ordered_bound w A hw ((d : ℝ) * x) ((d : ℝ) * y)
        (mul_le_mul_of_nonneg_left hxy hd'.le)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
      calc
        _ ≤ (2 * A) * ((d : ℝ) * y - (d : ℝ) * x) := h
        _ = (2 * d * A) * (y - x) := by ring
        _ ≤ _ := by gcongr
    intro x y
    rcases le_total y x with h | h
    · exact hordered y x h
    · rw [norm_sub_rev, dist_comm]
      exact hordered x y h
  · intro n
    rw [AtomSpec.nilsequence, hgt]
    simpa using haff n 0 le_rfl zero_le_one


/-- Extend a positive arithmetic weight using representatives from 1 through d. -/
private def extendPeriodic (w : ArithmeticSequence) (d : ℕ) : IntegerSequence :=
  fun n => w (((n - 1) % (d : ℤ)).toNat + 1)

private theorem extendPeriodic_periodic (w : ArithmeticSequence) (d : ℕ) :
    Function.Periodic (extendPeriodic w d) (d : ℤ) := by
  intro n
  unfold extendPeriodic
  rw [show n + (d : ℤ) - 1 = (n - 1) + d by omega, Int.add_emod_right]

private theorem extendPeriodic_eq (w : ArithmeticSequence) (d n : ℕ) (hn : 0 < n)
    (hw : ∀ m : ℕ, 0 < m → w (m + d) = w m) : extendPeriodic w d n = w n := by
  let m := (n - 1) % d + 1
  have he : extendPeriodic w d n = w m := by
    unfold extendPeriodic
    rw [← Int.natCast_one, ← Int.natCast_sub (by omega), ← Int.natCast_emod]
    rfl
  have hm (q : ℕ) : w (m + q * d) = w m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hw _ (by dsimp [m]; omega), ih]
  have hnm : m + ((n - 1) / d) * d = n := by
    have h := Nat.mod_add_div' (n - 1) d
    dsimp [m]
    omega
  rw [he, ← hm ((n - 1) / d), hnm]

theorem arithmeticPeriodic : arithmeticPeriodicStatement := by
  intro S D d A w hd hD hA hw hp
  obtain ⟨F, g, hF, hLip, haff, hg, hn⟩ :=
    periodic S D d A (extendPeriodic w d) hd hD hA
      (fun n => hw _ (Nat.succ_pos _)) (extendPeriodic_periodic w d)
  refine ⟨F, g, hF, hLip, ?_, hg, fun n hpos => (hn n).trans (extendPeriodic_eq w d n hpos hp)⟩
  intro n s hpos hs hs'
  have h := haff (n : ℤ) s hs hs'
  rw [extendPeriodic_eq w d n hpos hp, ← Int.natCast_one, ← Int.natCast_add,
    extendPeriodic_eq w d (n + 1) (by omega) hp] at h
  simpa only [Int.cast_natCast] using h

universe u₁ u₂ v₁ v₂

set_option backward.isDefEq.respectTransparency false

private theorem simplyConnected_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance, ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩
  constructor
  intro p q
  open Path.Homotopic in
  calc
    p = prod (projLeft p) (projRight p) := (prod_projLeft_projRight p).symm
    _ = prod (projLeft q) (projRight q) := by
      rw [Subsingleton.elim (projLeft p) (projLeft q),
        Subsingleton.elim (projRight p) (projRight q)]
    _ = q := prod_projLeft_projRight q

private abbrev productGroup (N₁ : NilpotentLieGroup.{u₁,v₁}) (N₂ : NilpotentLieGroup.{u₂,v₂}) :
    NilpotentLieGroup where
  Model := ModelProd N₁.Model N₂.Model
  modelNorm := inferInstanceAs (NormedAddCommGroup (N₁.Model × N₂.Model))
  modelScalar := inferInstanceAs (NormedSpace ℝ (N₁.Model × N₂.Model))
  finiteDimensional := inferInstanceAs (FiniteDimensional ℝ (N₁.Model × N₂.Model))
  G := N₁.G × N₂.G
  charts := prodChartedSpace N₁.Model N₁.G N₂.Model N₂.G
  manifold := by
    have h := IsManifold.prod (I := 𝓘(ℝ, N₁.Model)) (I' := 𝓘(ℝ, N₂.Model))
      (n := ∞) N₁.G N₂.G
    rw [← modelWithCornersSelf_prod] at h
    exact h
  lieGroup := by
    have h := Prod.instLieGroup (I := 𝓘(ℝ, N₁.Model)) (I' := 𝓘(ℝ, N₂.Model)) (n := ∞)
      (G := N₁.G) (G' := N₂.G)
    rw [← modelWithCornersSelf_prod] at h
    exact h
  simplyConnected := simplyConnected_prod

section Product

variable (N₁ : NilpotentLieGroup.{u₁,v₁}) (N₂ : NilpotentLieGroup.{u₂,v₂})

local instance : ChartedSpace (N₁.Model × N₂.Model) (N₁.G × N₂.G) :=
  prodChartedSpace N₁.Model N₁.G N₂.Model N₂.G

private theorem prod_mfderiv_map (f : N₁.G → N₁.G) (g : N₂.G → N₂.G) (x : N₁.G × N₂.G)
    (hf : MDifferentiableAt 𝓘(ℝ, N₁.Model) 𝓘(ℝ, N₁.Model) f x.1)
    (hg : MDifferentiableAt 𝓘(ℝ, N₂.Model) 𝓘(ℝ, N₂.Model) g x.2) :
    mfderiv 𝓘(ℝ, N₁.Model × N₂.Model) 𝓘(ℝ, N₁.Model × N₂.Model)
      (show (productGroup N₁ N₂).G → (productGroup N₁ N₂).G from Prod.map f g) x =
      (mfderiv 𝓘(ℝ, N₁.Model) 𝓘(ℝ, N₁.Model) f x.1).prodMap
        (mfderiv 𝓘(ℝ, N₂.Model) 𝓘(ℝ, N₂.Model) g x.2) := by
  change mfderiv 𝓘(ℝ, N₁.Model × N₂.Model) 𝓘(ℝ, N₁.Model × N₂.Model) (Prod.map f g) x = _
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prodMap hf hg

private theorem exp_product (X : (productGroup N₁ N₂).Algebra) :
    (productGroup N₁ N₂).exp X = (N₁.exp X.1, N₂.exp X.2) := by
  let E : (productGroup N₁ N₂).Algebra → (productGroup N₁ N₂).G :=
    fun X => (N₁.exp X.1, N₂.exp X.2)
  have he₁ := (ExpDerivative.exponential N₁).1
  have he₂ := (ExpDerivative.exponential N₂).1
  have he : (productGroup N₁ N₂).IsExponential E := by
    refine ⟨Prod.ext he₁.1 he₂.1, ?_⟩
    intro Z
    have h₁ := he₁.2 Z.1
    have h₂ := he₂.2 Z.2
    constructor
    · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, N₁.Model × N₂.Model) 1
        (fun t : ℝ => (N₁.exp (t • Z.1), N₂.exp (t • Z.2)))
      rw [modelWithCornersSelf_prod]
      exact h₁.1.prodMk h₂.1
    · intro t
      unfold mulInvariantVectorField
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, N₁.Model × N₂.Model)
          (fun s : ℝ => (N₁.exp (s • Z.1), N₂.exp (s • Z.2))) t
          ((NormedSpace.fromTangentSpace t).symm 1) = _
      have hl :
          (fun g : (productGroup N₁ N₂).G => E (t • Z) * g) =
          Prod.map (fun x : N₁.G => N₁.exp (t • Z.1) * x)
            (fun y : N₂.G => N₂.exp (t • Z.2) * y) := rfl
      have hd₁ : MDifferentiableAt 𝓘(ℝ, N₁.Model) 𝓘(ℝ, N₁.Model)
          (fun x : N₁.G => N₁.exp (t • Z.1) * x) 1 :=
        (contMDiff_const.mul contMDiff_id : ContMDiff _ _ ∞ _).mdifferentiableAt (by simp)
      have hd₂ : MDifferentiableAt 𝓘(ℝ, N₂.Model) 𝓘(ℝ, N₂.Model)
          (fun y : N₂.G => N₂.exp (t • Z.2) * y) 1 :=
        (contMDiff_const.mul contMDiff_id : ContMDiff _ _ ∞ _).mdifferentiableAt (by simp)
      rw [hl]
      have hr := prod_mfderiv_map N₁ N₂ _ _ (1, 1) hd₁ hd₂
      have hleft := mfderiv_prodMk
        (h₁.1.mdifferentiableAt (x := t) one_ne_zero)
        (h₂.1.mdifferentiableAt (x := t) one_ne_zero)
      rw [← modelWithCornersSelf_prod] at hleft
      erw [hr, hleft]
      exact Prod.ext (h₁.2 t) (h₂.2 t)
  exact (congrFun ((ExpDerivative.exponential (productGroup N₁ N₂)).2 E he) X).symm

private theorem adjoint_product (g : (productGroup N₁ N₂).G) (Z : (productGroup N₁ N₂).Algebra) :
    ExpDerivative.adjoint (productGroup N₁ N₂) g Z =
      (ExpDerivative.adjoint N₁ g.1 Z.1, ExpDerivative.adjoint N₂ g.2 Z.2) := by
  unfold ExpDerivative.adjoint
  have hd₁ : MDifferentiableAt 𝓘(ℝ, N₁.Model) 𝓘(ℝ, N₁.Model)
      (fun x : N₁.G => g.1 * x * g.1⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff _ _ ∞ _).mdifferentiableAt (by simp)
  have hd₂ : MDifferentiableAt 𝓘(ℝ, N₂.Model) 𝓘(ℝ, N₂.Model)
      (fun y : N₂.G => g.2 * y * g.2⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff _ _ ∞ _).mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, N₁.Model × N₂.Model) 𝓘(ℝ, N₁.Model × N₂.Model)
    (Prod.map (fun x : N₁.G => g.1 * x * g.1⁻¹) (fun y : N₂.G => g.2 * y * g.2⁻¹)) (1, 1)) Z = _
  rw [prod_mfderiv_map N₁ N₂ _ _ _ hd₁ hd₂]
  rfl

private theorem bracket_product (X Z : (productGroup N₁ N₂).Algebra) :
    ⁅X, Z⁆ = (LieAlgebra.ad ℝ N₁.Algebra X.1 Z.1,
      LieAlgebra.ad ℝ N₂.Algebra X.2 Z.2) := by
  have h := ExpDerivative.hasDerivAt_adjoint_exp_zero (productGroup N₁ N₂) X Z
  have h₁ := ExpDerivative.hasDerivAt_adjoint_exp_zero N₁ X.1 Z.1
  have h₂ := ExpDerivative.hasDerivAt_adjoint_exp_zero N₂ X.2 Z.2
  have hh : ∀ t : ℝ,
      ExpDerivative.adjoint (productGroup N₁ N₂) ((productGroup N₁ N₂).exp (t • X)) Z =
      (ExpDerivative.adjoint N₁ (N₁.exp (t • X.1)) Z.1,
        ExpDerivative.adjoint N₂ (N₂.exp (t • X.2)) Z.2) := by
    intro t
    rw [exp_product, adjoint_product]
    rfl
  have H := h₁.prodMk h₂
  exact HasDerivAt.unique (F := N₁.Model × N₂.Model) h
    (H.congr_of_eventuallyEq (Filter.Eventually.of_forall hh))

private theorem lattice_prod {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (Γ : Subgroup G) (Λ : Subgroup H) (hΓ : IsLattice Γ) (hΛ : IsLattice Λ) :
    IsLattice (Γ.prod Λ) := by
  letI := hΓ.1
  letI := hΛ.1
  letI := hΓ.2
  letI := hΛ.2
  constructor
  · let e : ↥(Γ.prod Λ) ≃ₜ Γ × Λ :=
      { (Γ.prodEquiv Λ).toEquiv with
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    exact e.isEmbedding.discreteTopology
  · let E := QuotientGroup.prodEquiv Γ Λ
    apply E.symm.surjective.compactSpace
    apply ((QuotientGroup.isOpenQuotientMap_mk (N := Γ)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := Λ))).continuous_comp_iff.mp
    exact QuotientGroup.continuous_mk

open private lattice_comap from MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupFiltration in
private theorem lattice_prod_layer {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (Γ K : Subgroup G) (Λ L : Subgroup H)
    (hG : IsLattice (Γ.subgroupOf K)) (hH : IsLattice (Λ.subgroupOf L)) :
    IsLattice ((Γ.prod Λ).subgroupOf (K.prod L)) := by
  let e := K.prodEquiv L
  have heq : (Γ.prod Λ).subgroupOf (K.prod L) =
      ((Γ.subgroupOf K).prod (Λ.subgroupOf L)).comap e.toMonoidHom := by
    ext x
    rfl
  rw [heq]
  apply lattice_comap e _ _ _ (lattice_prod _ _ hG hH)
  · exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  · exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def productManifold {k₁ k₂ : ℕ}
    (M₁ : FilteredNilmanifold N₁ k₁) (M₂ : FilteredNilmanifold N₂ k₂) :
    FilteredNilmanifold (productGroup N₁ N₂) (max k₁ k₂) where
  lattice := M₁.lattice.prod M₂.lattice
  isLattice := lattice_prod _ _ M₁.isLattice M₂.isLattice
  layer i := (M₁.layer i).prod (M₂.layer i)
  layer_zero := by rw [M₁.layer_zero, M₂.layer_zero, Subgroup.top_prod_top]
  layer_one := by rw [M₁.layer_one, M₂.layer_one, Subgroup.top_prod_top]
  decreasing _ _ hij _ hx := ⟨M₁.decreasing hij hx.1, M₂.decreasing hij hx.2⟩
  trivial i hi := by
    rw [M₁.trivial i ((le_max_left _ _).trans_lt hi),
      M₂.trivial i ((le_max_right _ _).trans_lt hi), Subgroup.bot_prod_bot]
  commutator_le i j := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact ⟨Subgroup.commutator_le.mp (M₁.commutator_le i j) x.1 hx.1 y.1 hy.1,
      Subgroup.commutator_le.mp (M₂.commutator_le i j) x.2 hx.2 y.2 hy.2⟩
  closed i := (M₁.closed i).prod (M₂.closed i)
  connected i := (M₁.connected i).prod (M₂.connected i)
  rational i := lattice_prod_layer _ _ _ _ (M₁.rational i) (M₂.rational i)

private theorem lieLayer_prod {k₁ k₂ : ℕ}
    (M₁ : FilteredNilmanifold N₁ k₁) (M₂ : FilteredNilmanifold N₂ k₂)
    (i : ℕ) (X : (productGroup N₁ N₂).Algebra) :
    X ∈ (productManifold N₁ N₂ M₁ M₂).lieLayer i ↔
      X.1 ∈ M₁.lieLayer i ∧ X.2 ∈ M₂.lieLayer i := by
  change (productGroup N₁ N₂).exp X ∈ (M₁.layer i).prod (M₂.layer i) ↔ _
  rw [exp_product]
  rfl

end Product

section Shuffle

private theorem mem_basisTail_iff {N : NilpotentLieGroup}
    {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (j : ℕ) (x : N.Algebra) :
    x ∈ basisTail (fun i => b i) j ↔ ∀ i : Fin d, (i : ℕ) < j → b.repr x i = 0 := by
  rw [basisTail, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
  exact ⟨fun h i hi => not_not.mp fun hn => (not_le_of_gt hi) (h i hn),
    fun h i hi => le_of_not_gt fun hj => hi (h i hj)⟩

private theorem basis_mem_tail_iff {N : NilpotentLieGroup}
    {d : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra) (j : ℕ) (i : Fin d) :
    b i ∈ basisTail (fun l => b l) j ↔ j ≤ (i : ℕ) := by
  rw [basisTail, Module.Basis.mem_span_image]
  simp [Finsupp.support_single]

private theorem exists_tail {d : ℕ} {p : Fin d → Prop}
    (hp : ∀ ⦃i j : Fin d⦄, i ≤ j → p i → p j) :
    ∃ j ≤ d, ∀ i : Fin d, p i ↔ j ≤ (i : ℕ) := by
  classical
  by_cases hex : ∃ v : ℕ, ∃ i : Fin d, (i : ℕ) = v ∧ p i
  · obtain ⟨i, hi, hpi⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, by omega, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact Nat.find_min' hex ⟨l, rfl, hl⟩
    · exact hp (Fin.le_iff_val_le_val.mpr (hi ▸ hl)) hpi
  · refine ⟨d, le_rfl, fun i => ?_⟩
    have hn : ¬ p i := fun hi => hex ⟨i, i, rfl, hi⟩
    exact iff_of_false hn (not_le_of_gt i.isLt)

private theorem coefficient_missing {N : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (j : Fin d) :
    ∃ i : ℕ, B.basis j ∉ M.lieLayer i := by
  refine ⟨k + 1, fun h => ?_⟩
  change N.exp (B.basis j) ∈ M.layer (k + 1) at h
  rw [M.trivial _ (Nat.lt_succ_self _), Subgroup.mem_bot] at h
  exact B.basis.ne_zero j ((Bch.diffeomorphism N).1.injective
    (h.trans (ExpDerivative.exponential N).1.1.symm))

/-- The first filtration layer that omits a given basis vector. -/
private def firstMissing {N : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (j : Fin d) : ℕ := by
  classical
  exact Nat.find (coefficient_missing B j)

private theorem basis_mem_layer_iff {N : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (j : Fin d) (i : ℕ) :
    B.basis j ∈ M.lieLayer i ↔ i < firstMissing B j := by
  classical
  constructor
  · intro h
    by_contra! hn
    exact (Nat.find_spec (coefficient_missing B j))
      (M.decreasing hn h)
  · intro h
    exact not_not.mp (Nat.find_min (coefficient_missing B j) h)

private theorem firstMissing_mono {N : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) :
    Monotone (firstMissing B) := by
  intro i j hij
  by_contra! hh
  have h := (basis_mem_layer_iff B i _).mpr hh
  obtain ⟨m, -, hm⟩ := B.adapted_tail (firstMissing B j)
  rw [hm, SetLike.mem_coe, basis_mem_tail_iff] at h
  have hj : B.basis j ∈ M.lieLayer (firstMissing B j) := by
    rw [hm, SetLike.mem_coe, basis_mem_tail_iff]
    exact h.trans hij
  exact (lt_irrefl _) ((basis_mem_layer_iff B j _).mp hj)

private structure BasisShuffle {d₁ d₂ : ℕ} (w₁ : Fin d₁ → ℕ) (w₂ : Fin d₂ → ℕ) where
  order : Fin (d₁ + d₂) ≃ (Fin d₁ ⊕ Fin d₂)
  left : StrictMono (fun i => order.symm (Sum.inl i))
  right : StrictMono (fun i => order.symm (Sum.inr i))
  weight : Monotone (fun i => Sum.elim w₁ w₂ (order i))

/-- Merge the bases by filtration layer, preserving the order within each factor. -/
private def basisShuffle {d₁ d₂ : ℕ} (w₁ : Fin d₁ → ℕ) (w₂ : Fin d₂ → ℕ)
    (h₁ : Monotone w₁) (h₂ : Monotone w₂) : BasisShuffle w₁ w₂ := by
  let key : Fin d₁ ⊕ Fin d₂ → ℕ ×ₗ Fin (d₁ + d₂) :=
    fun i => toLex (Sum.elim w₁ w₂ i, finSumFinEquiv i)
  have hk : Function.Injective key :=
    fun x y h => finSumFinEquiv.injective (congrArg (fun z => (ofLex z).2) h)
  let s := Finset.univ.map ⟨key, hk⟩
  have hc : s.card = d₁ + d₂ := by simp [s]
  let E := s.orderIsoOfFin hc
  let K : (Fin d₁ ⊕ Fin d₂) ≃ s :=
    Equiv.ofBijective (fun i => ⟨key i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => hk (congrArg Subtype.val h), by
        rintro ⟨x, hx⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨i, rfl⟩⟩
  let e := E.toEquiv.trans K.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i j hij
    change E.symm (K (.inl i)) < E.symm (K (.inl j))
    apply E.symm.strictMono
    change key (Sum.inl i) < key (Sum.inl j)
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (h₁ hij.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hij⟩
  · intro i j hij
    change E.symm (K (.inr i)) < E.symm (K (.inr j))
    apply E.symm.strictMono
    change key (Sum.inr i) < key (Sum.inr j)
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (h₂ hij.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simpa using hij⟩
  · intro i j hij
    have h : (E i).val ≤ (E j).val := E.monotone hij
    have hE (l) : key (e l) = (E l).val := congrArg Subtype.val (K.apply_symm_apply (E l))
    rw [← hE i, ← hE j] at h
    exact ((Prod.Lex.toLex_le_toLex.mp h).elim (fun h => h.le) fun h => h.1.le)

private theorem shuffle_leftList {d₁ d₂ : ℕ} {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) :
    (List.ofFn S.order).filterMap Sum.getLeft? = List.finRange d₁ := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · rw [List.pairwise_filterMap, List.pairwise_ofFn]
    intro a b hab i hi j hj
    have hia : S.order a = Sum.inl i := by cases h : S.order a <;> simp_all
    have hjb : S.order b = Sum.inl j := by cases h : S.order b <;> simp_all
    apply S.left.lt_iff_lt.mp
    rw [← hia, ← hjb, S.order.symm_apply_apply, S.order.symm_apply_apply]
    exact hab
  · exact (List.sortedLT_finRange _).pairwise
  · intro a
    simp only [List.mem_filterMap, List.mem_ofFn, List.mem_finRange, iff_true]
    exact ⟨Sum.inl a, ⟨S.order.symm (.inl a), S.order.apply_symm_apply _⟩, rfl⟩

private theorem shuffle_rightList {d₁ d₂ : ℕ} {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) :
    (List.ofFn S.order).filterMap Sum.getRight? = List.finRange d₂ := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · rw [List.pairwise_filterMap, List.pairwise_ofFn]
    intro a b hab i hi j hj
    have hia : S.order a = Sum.inr i := by cases h : S.order a <;> simp_all
    have hjb : S.order b = Sum.inr j := by cases h : S.order b <;> simp_all
    apply S.right.lt_iff_lt.mp
    rw [← hia, ← hjb, S.order.symm_apply_apply, S.order.symm_apply_apply]
    exact hab
  · exact (List.sortedLT_finRange _).pairwise
  · intro a
    simp only [List.mem_filterMap, List.mem_ofFn, List.mem_finRange, iff_true]
    exact ⟨Sum.inr a, ⟨S.order.symm (.inr a), S.order.apply_symm_apply _⟩, rfl⟩

private theorem prod_splitList {ι κ G H : Type*} [Monoid G] [Monoid H]
    (f : ι → G) (g : κ → H) (l : List (ι ⊕ κ)) :
    (l.map (Sum.elim (fun i => (f i, 1)) (fun i => (1, g i)))).prod =
      (((l.filterMap Sum.getLeft?).map f).prod, ((l.filterMap Sum.getRight?).map g).prod) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [Sum.getLeft?, Sum.getRight?, ih]

end Shuffle

section ProductBasis

variable (N₁ : NilpotentLieGroup.{u₁,v₁}) (N₂ : NilpotentLieGroup.{u₂,v₂})
variable {k₁ k₂ d₁ d₂ : ℕ} {M₁ : FilteredNilmanifold N₁ k₁} {M₂ : FilteredNilmanifold N₂ k₂}
variable (B₁ : AdaptedIntegralBasis M₁ d₁) (B₂ : AdaptedIntegralBasis M₂ d₂)

private def combinedBasis {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) : Module.Basis (Fin (d₁ + d₂)) ℝ (productGroup N₁ N₂).Algebra :=
  (B₁.basis.prod B₂.basis).reindex S.order.symm

private theorem combinedBasis_repr_left {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) (x : (productGroup N₁ N₂).Algebra) (i : Fin d₁) :
    (combinedBasis N₁ N₂ B₁ B₂ S).repr x (S.order.symm (.inl i)) = B₁.basis.repr x.1 i := by
  change ((B₁.basis.prod B₂.basis).reindex S.order.symm).repr (x.1, x.2)
    (S.order.symm (.inl i)) = _
  simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Module.Basis.prod_repr_inl]

private theorem combinedBasis_repr_right {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) (x : (productGroup N₁ N₂).Algebra) (i : Fin d₂) :
    (combinedBasis N₁ N₂ B₁ B₂ S).repr x (S.order.symm (.inr i)) = B₂.basis.repr x.2 i := by
  change ((B₁.basis.prod B₂.basis).reindex S.order.symm).repr (x.1, x.2)
    (S.order.symm (.inr i)) = _
  simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Module.Basis.prod_repr_inr]

private theorem combinedBasis_tails {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) (j j₁ j₂ : ℕ)
    (h₁ : ∀ i : Fin d₁, j₁ ≤ (i : ℕ) ↔ j ≤ (S.order.symm (.inl i) : ℕ))
    (h₂ : ∀ i : Fin d₂, j₂ ≤ (i : ℕ) ↔ j ≤ (S.order.symm (.inr i) : ℕ))
    (x : (productGroup N₁ N₂).Algebra) :
    x ∈ basisTail (fun i => combinedBasis N₁ N₂ B₁ B₂ S i) j ↔
      x.1 ∈ basisTail (fun i => B₁.basis i) j₁ ∧ x.2 ∈ basisTail (fun i => B₂.basis i) j₂ := by
  rw [mem_basisTail_iff (N := productGroup N₁ N₂), mem_basisTail_iff (N := N₁),
    mem_basisTail_iff (N := N₂)]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [← combinedBasis_repr_left N₁ N₂ B₁ B₂ S x i]
      exact h _ (lt_of_not_ge fun hj => hi.not_ge ((h₁ i).mpr hj))
    · rw [← combinedBasis_repr_right N₁ N₂ B₁ B₂ S x i]
      exact h _ (lt_of_not_ge fun hj => hi.not_ge ((h₂ i).mpr hj))
  · rintro ⟨hle, hri⟩ i hi
    obtain ⟨a | a, rfl⟩ := S.order.symm.surjective i
    · rw [combinedBasis_repr_left]
      exact hle _ (lt_of_not_ge fun h => hi.not_ge ((h₁ a).mp h))
    · rw [combinedBasis_repr_right]
      exact hri _ (lt_of_not_ge fun h => hi.not_ge ((h₂ a).mp h))

/-- The ordered product projects to the original ordered products in both factors. -/
private theorem orderedExponential_combined {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) (t : Fin (d₁ + d₂) → ℝ) :
    orderedExponential (fun i => combinedBasis N₁ N₂ B₁ B₂ S i) t =
      (orderedExponential (fun i => B₁.basis i) (fun i => t (S.order.symm (.inl i))),
        orderedExponential (fun i => B₂.basis i) (fun i => t (S.order.symm (.inr i)))) := by
  let f i := N₁.exp (t (S.order.symm (.inl i)) • B₁.basis i)
  let g i := N₂.exp (t (S.order.symm (.inr i)) • B₂.basis i)
  have h (j : Fin (d₁ + d₂)) :
      (productGroup N₁ N₂).exp (t j • combinedBasis N₁ N₂ B₁ B₂ S j) =
        Sum.elim (fun i => (f i, 1)) (fun i => (1, g i)) (S.order j) := by
    rw [exp_product]
    have hj : S.order.symm (S.order j) = j := S.order.symm_apply_apply j
    have hb : combinedBasis N₁ N₂ B₁ B₂ S j = (B₁.basis.prod B₂.basis) (S.order j) := by
      exact Module.Basis.reindex_apply _ _ _
    cases hs : S.order j with
    | inl i =>
      change (N₁.exp (t j • (combinedBasis N₁ N₂ B₁ B₂ S j).1),
        N₂.exp (t j • (combinedBasis N₁ N₂ B₁ B₂ S j).2)) = (f i, 1)
      have hj' : S.order.symm (.inl i) = j := hs ▸ hj
      rw [hb, hs]
      simp [f, hj', (ExpDerivative.exponential N₂).1.1]
    | inr i =>
      change (N₁.exp (t j • (combinedBasis N₁ N₂ B₁ B₂ S j).1),
        N₂.exp (t j • (combinedBasis N₁ N₂ B₁ B₂ S j).2)) = (1, g i)
      have hj' : S.order.symm (.inr i) = j := hs ▸ hj
      rw [hb, hs]
      simp [g, hj', (ExpDerivative.exponential N₁).1.1]
  simp only [orderedExponential, h]
  change (List.ofFn ((Sum.elim (fun i => (f i, 1)) (fun i => (1, g i))) ∘ S.order)).prod =
    ((List.ofFn f).prod, (List.ofFn g).prod)
  rw [← List.map_ofFn, prod_splitList, shuffle_leftList, shuffle_rightList,
    List.ofFn_eq_map, List.ofFn_eq_map]

private def productShuffle : BasisShuffle (firstMissing B₁) (firstMissing B₂) :=
  basisShuffle _ _ (firstMissing_mono B₁) (firstMissing_mono B₂)

private def splitCoordinates {R : Type*} {w₁ : Fin d₁ → ℕ} {w₂ : Fin d₂ → ℕ}
    (S : BasisShuffle w₁ w₂) : (Fin (d₁ + d₂) → R) ≃ (Fin d₁ → R) × (Fin d₂ → R) where
  toFun t := (fun i => t (S.order.symm (.inl i)), fun i => t (S.order.symm (.inr i)))
  invFun z i := Sum.elim z.1 z.2 (S.order i)
  left_inv t := by
    funext i
    obtain ⟨j | j, rfl⟩ := S.order.symm.surjective i <;> simp
  right_inv z := by
    apply Prod.ext <;> funext i <;> simp

private def productBasis : AdaptedIntegralBasis (productManifold N₁ N₂ M₁ M₂) (d₁ + d₂) := by
  let S := productShuffle N₁ N₂ B₁ B₂
  let b := combinedBasis N₁ N₂ B₁ B₂ S
  have hs (t : Fin (d₁ + d₂) → ℝ) :
      orderedExponential (fun i => b i) t =
        Prod.map (orderedExponential (fun i => B₁.basis i))
          (orderedExponential (fun i => B₂.basis i)) (splitCoordinates S t) :=
    orderedExponential_combined N₁ N₂ B₁ B₂ S t
  refine
    { basis := b
      ideal_tail := ?_
      adapted_tail := ?_
      bijective := ?_
      integral := ?_ }
  · intro j X Z hz
    obtain ⟨j₁, -, h₁⟩ := exists_tail (p := fun i : Fin d₁ =>
      j ≤ (S.order.symm (.inl i) : ℕ)) fun _ _ hij hm => hm.trans (S.left.monotone hij)
    obtain ⟨j₂, -, h₂⟩ := exists_tail (p := fun i : Fin d₂ =>
      j ≤ (S.order.symm (.inr i) : ℕ)) fun _ _ hij hm => hm.trans (S.right.monotone hij)
    have ht := combinedBasis_tails N₁ N₂ B₁ B₂ S j j₁ j₂
      (fun i => (h₁ i).symm) (fun i => (h₂ i).symm)
    have hZ := (ht Z).mp hz
    apply (ht _).mpr
    rw [bracket_product]
    exact ⟨B₁.ideal_tail j₁ X.1 Z.1 hZ.1, B₂.ideal_tail j₂ X.2 Z.2 hZ.2⟩
  · intro i
    obtain ⟨j₁, -, h₁⟩ := B₁.adapted_tail i
    obtain ⟨j₂, -, h₂⟩ := B₂.adapted_tail i
    obtain ⟨j, hj, hcut⟩ := exists_tail (p := fun l =>
      i < Sum.elim (firstMissing B₁) (firstMissing B₂) (S.order l)) fun _ _ hll hi =>
        hi.trans_le (S.weight hll)
    have hcut₁ (l : Fin d₁) : j₁ ≤ (l : ℕ) ↔ j ≤ (S.order.symm (.inl l) : ℕ) := by
      have hh := hcut (S.order.symm (.inl l))
      rw [S.order.apply_symm_apply] at hh
      rw [← hh]
      exact ((basis_mem_tail_iff B₁.basis j₁ l).symm.trans
        ((Set.ext_iff.mp h₁ (B₁.basis l)).symm.trans (basis_mem_layer_iff B₁ l i)))
    have hcut₂ (l : Fin d₂) : j₂ ≤ (l : ℕ) ↔ j ≤ (S.order.symm (.inr l) : ℕ) := by
      have hh := hcut (S.order.symm (.inr l))
      rw [S.order.apply_symm_apply] at hh
      rw [← hh]
      exact ((basis_mem_tail_iff B₂.basis j₂ l).symm.trans
        ((Set.ext_iff.mp h₂ (B₂.basis l)).symm.trans (basis_mem_layer_iff B₂ l i)))
    refine ⟨j, hj, ?_⟩
    ext X
    rw [lieLayer_prod, h₁, h₂]
    exact (combinedBasis_tails N₁ N₂ B₁ B₂ S j j₁ j₂ hcut₁ hcut₂ X).symm
  · rw [funext hs]
    exact (B₁.bijective.prodMap B₂.bijective).comp (splitCoordinates S).bijective
  · ext x
    change (∃ t : Fin (d₁ + d₂) → ℤ, orderedExponential (fun i => b i) (fun i => (t i : ℝ)) = x) ↔
      x.1 ∈ (M₁.lattice : Set N₁.G) ∧ x.2 ∈ (M₂.lattice : Set N₂.G)
    rw [← B₁.integral, ← B₂.integral]
    constructor
    · rintro ⟨t, rfl⟩
      rw [orderedExponential_combined N₁ N₂ B₁ B₂ S]
      exact ⟨⟨fun i => t (S.order.symm (.inl i)), rfl⟩,
        ⟨fun i => t (S.order.symm (.inr i)), rfl⟩⟩
    · rintro ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
      refine ⟨(splitCoordinates S).symm (t₁, t₂), ?_⟩
      rw [orderedExponential_combined N₁ N₂ B₁ B₂ S]
      have H₁ : (fun i => (((splitCoordinates S).symm (t₁, t₂)) (S.order.symm (.inl i)) : ℝ)) =
          fun i => (t₁ i : ℝ) := by funext i; simp [splitCoordinates]
      have H₂ : (fun i => (((splitCoordinates S).symm (t₁, t₂)) (S.order.symm (.inr i)) : ℝ)) =
          fun i => (t₂ i : ℝ) := by funext i; simp [splitCoordinates]
      rw [H₁, H₂]
      exact Prod.ext h₁ h₂

private theorem orderedChart_product (x : (productGroup N₁ N₂).G) :
    let S := productShuffle N₁ N₂ B₁ B₂
    let B := productBasis N₁ N₂ B₁ B₂
    (∀ i : Fin d₁, B.orderedChart x (S.order.symm (.inl i)) = B₁.orderedChart x.1 i) ∧
    (∀ i : Fin d₂, B.orderedChart x (S.order.symm (.inr i)) = B₂.orderedChart x.2 i) := by
  dsimp only
  let S := productShuffle N₁ N₂ B₁ B₂
  let B := productBasis N₁ N₂ B₁ B₂
  let t := B.orderedChart x
  have hx : orderedExponential (fun i => combinedBasis N₁ N₂ B₁ B₂ S i) t = x :=
    B.orderedChart.symm_apply_apply x
  rw [orderedExponential_combined N₁ N₂ B₁ B₂ S] at hx
  constructor
  · have h := B₁.bijective.1 ((congrArg Prod.fst hx).trans
      (B₁.orderedChart.symm_apply_apply x.1).symm)
    exact congrFun h
  · have h := B₂.bijective.1 ((congrArg Prod.snd hx).trans
      (B₂.orderedChart.symm_apply_apply x.2).symm)
    exact congrFun h

private theorem orderedChart_product_norm (x : (productGroup N₁ N₂).G) :
    ‖B₁.orderedChart x.1‖ ≤ ‖(productBasis N₁ N₂ B₁ B₂).orderedChart x‖ ∧
    ‖B₂.orderedChart x.2‖ ≤ ‖(productBasis N₁ N₂ B₁ B₂).orderedChart x‖ := by
  obtain ⟨h₁, h₂⟩ := orderedChart_product N₁ N₂ B₁ B₂ x
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_⟩
  · rw [← h₁ i]
    exact norm_le_pi_norm _ _
  · rw [← h₂ i]
    exact norm_le_pi_norm _ _

private theorem product_height (Q : ℝ) (hQ : 1 ≤ Q)
    (h₁ : B₁.structureConstantsHeightAtMost Q) (h₂ : B₂.structureConstantsHeightAtMost Q) :
    (productBasis N₁ N₂ B₁ B₂).structureConstantsHeightAtMost Q := by
  let S := productShuffle N₁ N₂ B₁ B₂
  let b := combinedBasis N₁ N₂ B₁ B₂ S
  have hb₁ (i : Fin d₁) : b (S.order.symm (.inl i)) = (B₁.basis i, 0) := by
    change ((B₁.basis.prod B₂.basis).reindex S.order.symm) (S.order.symm (.inl i)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact Prod.ext (Module.Basis.prod_apply_inl_fst ..) (Module.Basis.prod_apply_inl_snd ..)
  have hb₂ (i : Fin d₂) : b (S.order.symm (.inr i)) = (0, B₂.basis i) := by
    change ((B₁.basis.prod B₂.basis).reindex S.order.symm) (S.order.symm (.inr i)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact Prod.ext (Module.Basis.prod_apply_inr_fst ..) (Module.Basis.prod_apply_inr_snd ..)
  have hzero : RationalEntryHeightAtMost 0 Q := ⟨0, by simp, by simpa [rationalHeight] using hQ⟩
  intro i j l
  change RationalEntryHeightAtMost (b.repr ⁅b i, b j⁆ l) Q
  obtain ⟨i | i, rfl⟩ := S.order.symm.surjective i <;>
    obtain ⟨j | j, rfl⟩ := S.order.symm.surjective j <;>
    obtain ⟨l | l, rfl⟩ := S.order.symm.surjective l <;>
    simp only [hb₁, hb₂, bracket_product] <;>
    dsimp only [b] <;>
    simp only [combinedBasis_repr_left N₁ N₂ B₁ B₂ S, combinedBasis_repr_right N₁ N₂ B₁ B₂ S,
      LieAlgebra.ad_apply, lie_zero, zero_lie, map_zero, LinearMap.zero_apply,
      Finsupp.zero_apply] <;>
    first | exact h₁ i j l | exact h₂ i j l | exact hzero

end ProductBasis

open private chainDistance_le_chainCost quotientDistance_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric in
private theorem quotientDistance_le_of_chart {N P : NilpotentLieGroup} {k m d e : ℕ}
    {M : FilteredNilmanifold N k} {Y : FilteredNilmanifold P m}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis Y e)
    (f : N.G →* P.G) (q : M.Quotient → Y.Quotient)
    (hq : ∀ x, q (QuotientGroup.mk x) = QuotientGroup.mk (f x))
    (h : ∀ x, ‖E.orderedChart (f x)‖ ≤ ‖B.orderedChart x‖) (x y : M.Quotient) :
    E.quotientDistance (q x) (q y) ≤ B.quotientDistance x y := by
  have hstep (x y : N.G) : E.stepCost (f x) (f y) ≤ B.stepCost x y := by
    unfold AdaptedIntegralBasis.stepCost
    simp only [← map_inv, ← map_mul]
    exact min_le_min (h _) (h _)
  have hchain (l : List N.G) (x y : N.G) :
      E.chainCost (f x) (l.map f) (f y) ≤ B.chainCost x l y := by
    induction l generalizing x with
    | nil => exact hstep x y
    | cons z l ih => exact add_le_add (hstep x z) (ih z)
  apply le_csInf
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨_, a, b, rfl, rfl, rfl⟩
  · rintro r ⟨a, b, rfl, rfl, rfl⟩
    rw [hq, hq]
    refine (quotientDistance_le E _ _).trans (le_ciInf fun l => ?_)
    exact (chainDistance_le_chainCost E _ _ _).trans (hchain l a b)

private theorem product_observable {N₁ N₂ N : NilpotentLieGroup} {k₁ k₂ d₁ d₂ d : ℕ}
    {M₁ : FilteredNilmanifold N₁ k₁} {M₂ : FilteredNilmanifold N₂ k₂}
    {M : FilteredNilmanifold N (max k₁ k₂)}
    {B₁ : AdaptedIntegralBasis M₁ d₁} {B₂ : AdaptedIntegralBasis M₂ d₂}
    {B : AdaptedIntegralBasis M d}
    (π₁ : M.Quotient → M₁.Quotient) (π₂ : M.Quotient → M₂.Quotient)
    (hπ : ∀ x y, B₁.quotientDistance (π₁ x) (π₁ y) ≤ B.quotientDistance x y ∧
      B₂.quotientDistance (π₂ x) (π₂ y) ≤ B.quotientDistance x y)
    (F₁ : M₁.Quotient → ℂ) (F₂ : M₂.Quotient → ℂ)
    (h₁ : AtomSpec.IsFixedObservable B₁ F₁) (h₂ : AtomSpec.IsFixedObservable B₂ F₂) :
    AtomSpec.IsFixedObservable B (fun x => F₁ (π₁ x) * F₂ (π₂ x)) := by
  obtain ⟨hpos, ⟨C₁, hC₁, hLip₁⟩, hnorm₁⟩ := h₁
  obtain ⟨_, ⟨C₂, hC₂, hLip₂⟩, hnorm₂⟩ := h₂
  refine ⟨hpos.trans (le_max_left _ _), ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩, ?_⟩
  · intro x y
    dsimp only
    have heq : F₁ (π₁ x) * F₂ (π₂ x) - F₁ (π₁ y) * F₂ (π₂ y) =
        (F₁ (π₁ x) - F₁ (π₁ y)) * F₂ (π₂ x) +
          F₁ (π₁ y) * (F₂ (π₂ x) - F₂ (π₂ y)) := by ring
    rw [heq]
    calc
      _ ≤ ‖(F₁ (π₁ x) - F₁ (π₁ y)) * F₂ (π₂ x)‖ +
          ‖F₁ (π₁ y) * (F₂ (π₂ x) - F₂ (π₂ y))‖ := norm_add_le _ _
      _ ≤ ‖F₁ (π₁ x) - F₁ (π₁ y)‖ + ‖F₂ (π₂ x) - F₂ (π₂ y)‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hnorm₂ _))
          (mul_le_of_le_one_left (norm_nonneg _) (hnorm₁ _))
      _ ≤ C₁ * B.quotientDistance x y + C₂ * B.quotientDistance x y := by
        exact add_le_add ((hLip₁ _ _).trans (mul_le_mul_of_nonneg_left (hπ x y).1 hC₁))
          ((hLip₂ _ _).trans (mul_le_mul_of_nonneg_left (hπ x y).2 hC₂))
      _ = _ := (add_mul ..).symm
  · intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm₂ _)).trans (hnorm₁ _)



private def paddedCoefficient {N : NilpotentLieGroup} {k : ℕ}
    {M : FilteredNilmanifold N k} (g : M.AdaptedPolynomial) (i : ℕ) : N.Algebra :=
  if h : i < k + 1 then g.coefficient ⟨i, h⟩ else 0

private theorem paddedCoefficient_mem {N : NilpotentLieGroup} {k : ℕ}
    {M : FilteredNilmanifold N k} (g : M.AdaptedPolynomial) (i : ℕ) :
    paddedCoefficient g i ∈ M.lieLayer i := by
  unfold paddedCoefficient
  split_ifs with h
  · exact g.mem_layer ⟨i, h⟩
  · change N.exp 0 ∈ M.layer i
    rw [(ExpDerivative.exponential N).1.1]
    exact Subgroup.one_mem _

private theorem sum_paddedCoefficient {N : NilpotentLieGroup} {k : ℕ}
    {M : FilteredNilmanifold N k} (g : M.AdaptedPolynomial) (K : ℕ)
    (hK : k ≤ K) (t : ℝ) :
    (∑ i : Fin (K + 1), t ^ (i : ℕ) • paddedCoefficient g i) =
      ∑ i : Fin (k + 1), t ^ (i : ℕ) • g.coefficient i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => t ^ i • paddedCoefficient g i)]
  calc
    _ = ∑ i ∈ Finset.range (k + 1), t ^ i • paddedCoefficient g i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hK))
      intro i hi hi'
      simp [paddedCoefficient, Finset.mem_range.not.mp hi']
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => t ^ i • paddedCoefficient g i)]
      apply Finset.sum_congr rfl
      intro i _
      simp [paddedCoefficient, i.isLt]

private theorem product_polynomial (N₁ : NilpotentLieGroup.{u₁,v₁})
    (N₂ : NilpotentLieGroup.{u₂,v₂}) {k₁ k₂ : ℕ}
    {M₁ : FilteredNilmanifold N₁ k₁} {M₂ : FilteredNilmanifold N₂ k₂}
    (g₁ : M₁.AdaptedPolynomial) (g₂ : M₂.AdaptedPolynomial) :
    ∃ g : (productManifold N₁ N₂ M₁ M₂).AdaptedPolynomial, ∀ t : ℝ,
      FilteredLieGroup.AdaptedPolynomial.eval g t =
        (FilteredLieGroup.AdaptedPolynomial.eval g₁ t, FilteredLieGroup.AdaptedPolynomial.eval g₂ t) := by
  let C (i : Fin (max k₁ k₂ + 1)) : (productGroup N₁ N₂).Algebra :=
    (paddedCoefficient g₁ i, paddedCoefficient g₂ i)
  let g : (productManifold N₁ N₂ M₁ M₂).AdaptedPolynomial :=
    ⟨C, fun i => (lieLayer_prod N₁ N₂ M₁ M₂ i (C i)).mpr
      ⟨paddedCoefficient_mem g₁ i, paddedCoefficient_mem g₂ i⟩⟩
  refine ⟨g, fun t => ?_⟩
  rw [FilteredLieGroup.AdaptedPolynomial.eval, exp_product]
  apply Prod.ext
  · have h : (∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • C i).1 = ∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • paddedCoefficient g₁ i :=
      map_sum (AddMonoidHom.fst N₁.Algebra N₂.Algebra) _ _
    change N₁.exp (∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • C i).1 = _
    rw [h, sum_paddedCoefficient g₁ _ (le_max_left _ _)]
    rfl
  · have h : (∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • C i).2 = ∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • paddedCoefficient g₂ i :=
      map_sum (AddMonoidHom.snd N₁.Algebra N₂.Algebra) _ _
    change N₂.exp (∑ i : Fin (max k₁ k₂ + 1), t ^ (i : ℕ) • C i).2 = _
    rw [h, sum_paddedCoefficient g₂ _ (le_max_right _ _)]
    rfl

theorem product : CircleModelSpec.productStatement.{u₁,v₁,u₂,v₂} := by
  intro N₁ N₂ k₁ k₂ d₁ d₂ M₁ M₂ B₁ B₂
  let N := productGroup N₁ N₂
  let M := productManifold N₁ N₂ M₁ M₂
  let B := productBasis N₁ N₂ B₁ B₂
  let e := QuotientGroup.prodEquiv M₁.lattice M₂.lattice
  let π₁ (x : M.Quotient) := (e x).1
  let π₂ (x : M.Quotient) := (e x).2
  have hπ₁ (x : N.G) : π₁ (QuotientGroup.mk x) = QuotientGroup.mk x.1 := rfl
  have hπ₂ (x : N.G) : π₂ (QuotientGroup.mk x) = QuotientGroup.mk x.2 := rfl
  have hdist (x y : M.Quotient) :
      B₁.quotientDistance (π₁ x) (π₁ y) ≤ B.quotientDistance x y ∧
      B₂.quotientDistance (π₂ x) (π₂ y) ≤ B.quotientDistance x y :=
    ⟨quotientDistance_le_of_chart B B₁ (MonoidHom.fst _ _) π₁ hπ₁
      (fun x => (orderedChart_product_norm N₁ N₂ B₁ B₂ x).1) x y,
    quotientDistance_le_of_chart B B₂ (MonoidHom.snd _ _) π₂ hπ₂
      (fun x => (orderedChart_product_norm N₁ N₂ B₁ B₂ x).2) x y⟩
  exact ⟨N, M, B, MulEquiv.refl _, π₁, π₂, continuous_id, continuous_id,
    fun _ => Iff.rfl, fun _ _ => Iff.rfl, hπ₁, hπ₂, product_height N₁ N₂ B₁ B₂,
    hdist, product_observable π₁ π₂ hdist,
    product_polynomial N₁ N₂⟩

end

end LocalUniformity.CircleModel
