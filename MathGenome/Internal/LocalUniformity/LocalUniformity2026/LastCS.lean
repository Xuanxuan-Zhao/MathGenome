import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LastCS
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.IntU
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Swap
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvDualAverage
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.IntU
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Polar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Swap
open scoped BigOperators

namespace LocalUniformity.LastCS

open Finset InvSizeSpec InvRankDataSpec InvMultidegreeDataSpec
  InvPolarizeSpec PolarSpec IntUSpec RealizeSpec SplittingSpec

open private controlledModel_class map_initialSegment truncate_bounded from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvIsolate
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private rationalHeight_abs Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvShift

open private initialIntegers from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvDualAverage

noncomputable section

/-- Insert two unit vectors into a scalar while retaining both coordinate indices. -/
theorem unitExpansion {m : ℕ} (x y : EuclideanSpace ℂ (Fin m))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z = ∑ a, ∑ b, (x a * conjugate (y b)) *
      (z * conjugate (x a) * y b) := by
  have unit (v : EuclideanSpace ℂ (Fin m)) (hv : ‖v‖ = 1) :
      ∑ a, conjugate (v a) * v a = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m => ℂ) v
    rw [hv, one_pow] at h
    simp only [conjugate, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h.symm
  calc
    z = z * (∑ a, conjugate (x a) * x a) * (∑ b, conjugate (y b) * y b) := by
      rw [unit x hx, unit y hy, mul_one, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Control the error when replacing each of the two-index factors by its
integrated approximation. -/
theorem norm_unitExpansion_error {m : ℕ} (x y : EuclideanSpace ℂ (Fin m))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (w z : ℂ) {K ε : ℝ}
    (hw : ‖w‖ ≤ K) (E : Fin m → Fin m → ℂ)
    (hE : ∀ a b, ‖z * conjugate (x a) * y b - E a b‖ ≤ ε) :
    ‖w * z - ∑ a, ∑ b, (w * (x a * conjugate (y b))) * E a b‖ ≤
      (m : ℝ)^2 * (K * ε) := by
  have hK : 0 ≤ K := (norm_nonneg w).trans hw
  let W (a b : Fin m) := w * (x a * conjugate (y b))
  have hW a b : ‖W a b‖ ≤ K := by
    have ha := (PiLp.norm_apply_le x a).trans (le_of_eq hx)
    have hb := (PiLp.norm_apply_le y b).trans (le_of_eq hy)
    have hp : ‖x a * conjugate (y b)‖ ≤ 1 := by
      rw [norm_mul, show conjugate (y b) = star (y b) from rfl, norm_star]
      simpa using mul_le_mul ha hb (norm_nonneg _) (zero_le_one (α := ℝ))
    exact (norm_mul_le _ _).trans ((mul_le_mul hw hp (norm_nonneg _) hK).trans (mul_one _).le)
  have heq : w * z = ∑ a, ∑ b, W a b * (z * conjugate (x a) * y b) := by
    calc
      w * z = w * (∑ a, ∑ b, (x a * conjugate (y b)) *
        (z * conjugate (x a) * y b)) := congrArg (w * ·) (unitExpansion x y hx hy z)
      _ = _ := by simp only [W, Finset.mul_sum, mul_assoc]
  rw [heq]
  change ‖(∑ a, ∑ b, W a b * (z * conjugate (x a) * y b)) -
    ∑ a, ∑ b, W a b * E a b‖ ≤ _
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ a : Fin m, ∑ b : Fin m, ‖W a b * (z * conjugate (x a) * y b - E a b)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, K * ε :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (norm_mul_le _ _).trans (mul_le_mul (hW a b) (hE a b) (norm_nonneg _) hK)
    _ = _ := by simp [pow_two, mul_assoc]

/-- A uniform pointwise error also bounds the error in the interval mean. -/
theorem norm_mean_sub_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f g : α → ℂ} {ε : ℝ} (herr : ∀ x ∈ S, ‖f x - g x‖ ≤ ε) :
    ‖finiteAverage S f - finiteAverage S g‖ ≤ ε := by
  simp only [finiteAverage, ← Finset.expect_sub_distrib]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le hS herr)

/-- Retain one summand after averaging the norms of the base correlations over shifts.
The factor `J.card + 1` also makes the estimate valid for an empty index set. -/
theorem retainSummand {α β ι : Type*} (S : Finset α) (H : Finset β) (J : Finset ι)
    (hS : S.Nonempty) (hH : H.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (F : β → α → ℂ) (T : ι → β → α → ℂ)
    (hcorr : ∀ h ∈ H, δ ≤ ‖finiteAverage S (F h)‖)
    (herr : ∀ h ∈ H, ∀ n ∈ S, ‖F h n - ∑ j ∈ J, T j h n‖ ≤ δ / 2) :
    ∃ j ∈ J, δ / (2 * ((J.card : ℝ) + 1)) ≤
      finiteAverage H (fun h => ‖finiteAverage S (T j h)‖) := by
  have hinner (h : β) (hh : h ∈ H) :
      δ / 2 ≤ ∑ j ∈ J, ‖finiteAverage S (T j h)‖ := by
    let g : α → ℂ := fun n => ∑ j ∈ J, T j h n
    have herror := norm_mean_sub_le hS (f := F h) (g := g) (herr h hh)
    have hnorm := norm_add_le (finiteAverage S (F h) - finiteAverage S g)
      (finiteAverage S g)
    rw [sub_add_cancel] at hnorm
    have hsum : finiteAverage S g = ∑ j ∈ J, finiteAverage S (T j h) :=
      Finset.expect_sum_comm S J (fun n j => T j h n)
    have hbound := norm_sum_le J (fun j => finiteAverage S (T j h))
    rw [← hsum] at hbound
    linarith [hcorr h hh]
  have havg : δ / 2 ≤ ∑ j ∈ J, finiteAverage H (fun h => ‖finiteAverage S (T j h)‖) := by
    simp only [finiteAverage]
    rw [← Finset.expect_sum_comm H J]
    exact Finset.le_expect hH hinner
  by_contra! h
  let ρ : ℝ := δ / (2 * ((J.card : ℝ) + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hupper : (∑ j ∈ J, finiteAverage H (fun h => ‖finiteAverage S (T j h)‖)) ≤
      (J.card : ℝ) * ρ := by
    calc
      _ ≤ ∑ _j ∈ J, ρ := Finset.sum_le_sum fun j hj => (h j hj).le
      _ = _ := by simp
  have hscale : 2 * ((J.card : ℝ) + 1) * ρ = δ := by
    dsimp [ρ]
    field_simp
  linarith

/-- The lost density is exactly the ratio of the sizes of the two shift sets. -/
theorem mean_extend_zero {β : Type*} [DecidableEq β] {H U : Finset β}
    (hHU : H ⊆ U) (r : β → ℝ) :
    finiteAverage U (fun h => if h ∈ H then r h else 0) =
      ((H.card : ℝ) / (U.card : ℝ)) * finiteAverage H r := by
  by_cases hH : H = ∅
  · simp [hH, finiteAverage]
  · have hcard : (H.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hH)
    have hs : (∑ h ∈ U, if h ∈ H then r h else 0) = ∑ h ∈ H, r h := by
      rw [← Finset.sum_filter]
      congr 1
      ext h
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hh => ⟨hHU hh, hh⟩⟩
    simp only [finiteAverage, Finset.expect_eq_sum_div_card, hs]
    field_simp


/-- Agreement on the interval suffices for the interval cube average. -/
theorem intervalGowers_congr {s : ℕ} {I : ShortInterval} {a b : IntegerSequence}
    (hab : ∀ n ∈ I.integers, a n = b n) :
    CubeSpec.intervalGowers s I a = CubeSpec.intervalGowers s I b := by
  have hmean : CubeSpec.intervalCubeMean (j := s) I (fun _ => a) =
      CubeSpec.intervalCubeMean (j := s) I (fun _ => b) := by
    unfold CubeSpec.intervalCubeMean
    apply Finset.expect_congr rfl
    rintro ⟨x, u⟩ hu
    unfold CubeSpec.cornerProduct
    exact Finset.prod_congr rfl fun ω _ =>
      congrArg (CubeSpec.conjugateAt ω) (hab _ (Cube.mem_intervalCubes.mp hu ω))
  unfold CubeSpec.intervalGowers
  rw [hmean]

/-- Apply dual averaging to the truncated first factor and return the norm of
the original product on the interval. -/
theorem gowersOfDualCorrelation (t K : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → 0 < N →
      let I : ShortInterval := ⟨0, N⟩
      ∀ (f d a₂ : IntegerSequence) (c : ℤ → IntegerSequence),
        OneBoundedOnSegment N f → OneBoundedOnIntegers d →
        OneBoundedOnIntegers a₂ → (∀ n ∉ I.integers, a₂ n = 0) →
        (∀ h ∈ I.integers,
          ControlledSpec.HasTestBounds.{0,0} (t - 1) (power A K) (Q A K) (Q A K) (c h)) →
        precision A K ≤ finiteAverage I.integers (fun h =>
          ‖finiteAverage I.integers (fun n =>
            (truncateToSegment N f (n + h) * d (n + h)) * a₂ n * c h n)‖) →
        precision A C ≤ CubeSpec.intervalGowers (t + 1) I (fun n => f n * d n) := by
  obtain ⟨C, hdual⟩ := InvDualAverage.dualAverage.{0,0} t K ht
  refine ⟨C, ?_⟩
  intro A N hA hN I f d a₂ c hf hd ha₂ hs₂ hc hcorr
  let a₁ : IntegerSequence := fun n => truncateToSegment N f n * d n
  have hmem (n : ℤ) : n ∈ I.integers ↔ 1 ≤ n ∧ n ≤ (N : ℤ) := by
    change n ∈ (⟨0, (N : ℝ)⟩ : ShortInterval).integers ↔ _
    rw [initialIntegers, Finset.mem_Ioc]
    omega
  have hbounded : OneBoundedOnIntegers a₁ := by
    intro n
    have hb : ‖truncateToSegment N f n‖ ≤ 1 := by
      unfold truncateToSegment
      split_ifs with hn
      · have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        rw [← he]
        exact hf _ (by simp only [initialSegment, Finset.mem_Icc]; omega)
      · simp
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hb (hd n) (norm_nonneg _) (zero_le_one (α := ℝ)))
  have hsupport : ∀ n ∉ I.integers, a₁ n = 0 := by
    intro n hn
    simp [a₁, truncateToSegment, mt (hmem n).mpr hn]
  have heq : CubeSpec.intervalGowers (t + 1) I a₁ =
      CubeSpec.intervalGowers (t + 1) I (fun n => f n * d n) :=
    intervalGowers_congr fun n hn => by simp [a₁, truncateToSegment, (hmem n).mp hn]
  rw [← heq]
  exact hdual A N hA hN a₁ a₂ c hbounded ha₂ hsupport hs₂ hc hcorr

private theorem precision_pos (A : ℝ) (C : ℕ) : 0 < precision A C := by
  unfold precision Q
  positivity

private theorem precision_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (hCD : C ≤ D) :
    precision A D ≤ precision A C :=
  one_div_le_one_div_of_le (Real.exp_pos _) (Q_mono hA hCD)

private theorem longEnough_mono {A : ℝ} (hA : 2 ≤ A) {L L' N : ℕ} (hL : L ≤ L')
    (hN : LongEnough A L' N) : LongEnough A L N :=
  ⟨hN.1, ((InvSize.boundsMonotone A L L' hA hL).1).trans hN.2⟩

private theorem observable_mono {G : NilpotentLieGroup} {k d C D : ℕ} {A : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {F : M.Quotient → E}
    (hA : 2 ≤ A) (hCD : C ≤ D) (hF : ControlledObservable B A C F) :
    ControlledObservable B A D F := by
  obtain ⟨s, l, hs, hl, hsl, hf, hLip⟩ := hF
  exact ⟨s, l, hs, hl, hsl.trans (Q_mono hA hCD), hf, hLip⟩

private theorem height_mono {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {X Y : ℝ}
    (hXY : X ≤ Y) (hB : B.structureConstantsHeightAtMost X) :
    B.structureConstantsHeightAtMost Y := by
  intro i j l
  obtain ⟨r, hr, hb⟩ := hB i j l
  exact ⟨r, hr, hb.trans hXY⟩

private theorem norm_observable_le {G : NilpotentLieGroup} {k d C : ℕ} {A : ℝ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {F : M.Quotient → ℂ}
    (hF : ControlledObservable B A C F) (x : M.Quotient) : ‖F x‖ ≤ Q A C := by
  obtain ⟨s, l, _, hl, hsl, hf, _⟩ := hF
  exact (hf x).trans (by linarith)

/-- The ordinary one-variable index is the exponent of the sole variable. -/
private def singleIndex (k : ℕ) : Fin (k + 1) ≃ InvPolySpec.MultiIndex 1 k where
  toFun i := ⟨fun _ => i.val, by simpa [InvPolySpec.totalDegree] using Nat.le_of_lt_succ i.isLt⟩
  invFun β := ⟨β.val 0, Nat.lt_succ_of_le (by simpa [InvPolySpec.totalDegree] using β.property)⟩
  left_inv _ := rfl
  right_inv β := Subtype.ext (funext fun j => by fin_cases j; rfl)

private def ordinaryTrajectory {G : NilpotentLieGroup} {k : ℕ}
    {M : FilteredNilmanifold G k} (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup 1) :
    M.AdaptedPolynomial where
  coefficient i := p.coefficient (singleIndex k i)
  mem_layer i := by
    have he : InvPolySpec.totalDegree (singleIndex k i).val = i.val := by
      rw [InvPolySpec.totalDegree, Fin.sum_univ_one]
      rfl
    rw [← he]
    exact p.mem_layer (singleIndex k i)

private theorem ordinaryTrajectory_eval {G : NilpotentLieGroup} {k : ℕ}
    {M : FilteredNilmanifold G k} (p : InvPolySpec.AdaptedPolynomial M.toFilteredLieGroup 1)
    (x : ℝ) : (ordinaryTrajectory p).eval M x = p.eval (fun _ => x) := by
  change G.exp (∑ i, x ^ i.val • p.coefficient (singleIndex k i)) = _
  unfold InvPolySpec.AdaptedPolynomial.eval InvPolySpec.AdaptedPolynomial.logPolynomial
  congr 1
  rw [← (singleIndex k).sum_comp (fun β => InvPolySpec.monomial β.val (fun _ => x) • p.coefficient β)]
  apply Finset.sum_congr rfl
  intro i _
  rw [InvPolySpec.monomial, Fin.prod_univ_one]
  rfl

private theorem ordinaryFactor_model {k C : ℕ} {A : ℝ} {f : ℝ → ℂ}
    (hf : IsOrdinaryFactor k A C f) :
    ∃ B : Nilsequence.{0,0} k, B.IsControlled A C ∧ ∀ x : ℝ,
      B.observable (QuotientGroup.mk (B.trajectory.eval B.manifold x)) = f x := by
  obtain ⟨G, M, d, B, p, F, hd, hh, hF, he⟩ := hf
  exact ⟨⟨G, M, d, B, ordinaryTrajectory p, F⟩, ⟨hd, hh, hF⟩,
    fun x => by simpa only [ordinaryTrajectory_eval] using he x⟩

private theorem ordinaryFactor_norm {k C : ℕ} {A : ℝ} {f : ℝ → ℂ}
    (hf : IsOrdinaryFactor k A C f) (x : ℝ) : ‖f x‖ ≤ Q A C := by
  obtain ⟨G, M, d, B, p, F, _, _, hF, he⟩ := hf
  rw [← he]
  exact norm_observable_le hF _

private theorem normalized_observable {G : NilpotentLieGroup} {k d C : ℕ} {A : ℝ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {F : M.Quotient → ℂ}
    (hq : 0 < Q A C) (hF : ControlledObservable B A C F) :
    (∀ x, ‖(Q A C : ℂ)⁻¹ * F x‖ ≤ 1) ∧
    (∀ x y, ‖(Q A C : ℂ)⁻¹ * F x - (Q A C : ℂ)⁻¹ * F y‖ ≤ B.quotientDistance x y) := by
  obtain ⟨s, l, hs, hl, hsl, hsup, hLip⟩ := hF
  have hn : ‖(Q A C : ℂ)⁻¹‖ = (Q A C)⁻¹ := by simp [abs_of_pos hq]
  constructor
  · intro x
    rw [norm_mul, hn, inv_mul_le_iff₀ hq]
    have := hsup x
    linarith
  · intro x y
    rw [← mul_sub, norm_mul, hn, inv_mul_le_iff₀ hq]
    exact (hLip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (quotientDistance_nonneg B x y))

/-- Multiply two tests of the same ordinary degree after normalizing their
observables on the full quotient. This also applies in degree zero. -/
private theorem normalizedProduct {k E : ℕ} {A : ℝ} (hA : 2 ≤ A)
    (U V : Nilsequence.{0,0} k) (hU : U.IsControlled A E) (hV : V.IsControlled A E) :
    ControlledSpec.HasTestBounds.{0,0} k (power A (E + 4)) (Q A (E + 4)) (Q A (E + 4))
      (fun n => (Q A E : ℂ)⁻¹ * U.eval n * ((Q A E : ℂ)⁻¹ * V.eval n)) := by
  obtain ⟨G, M, B, φ, π₁, π₂, _, _, _, _, hp₁, hp₂, hheight, hdist, _, hpoly⟩ :=
    CircleModel.product.{0,0,0,0} U.basis V.basis
  obtain ⟨p, hp⟩ := hpoly U.trajectory V.trajectory
  let q := Q A E
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : 1 ≤ q := Real.one_le_exp (by unfold power; positivity)
  let F (x : M.Quotient) := ((q : ℂ)⁻¹ * U.observable (π₁ x)) *
    ((q : ℂ)⁻¹ * V.observable (π₂ x))
  obtain ⟨hu, hlu⟩ := normalized_observable hq hU.2.2
  obtain ⟨hv, hlv⟩ := normalized_observable hq hV.2.2
  have hF x : ‖F x‖ ≤ 1 := by
    simpa [F, norm_mul] using mul_le_mul (hu (π₁ x)) (hv (π₂ x)) (norm_nonneg _) zero_le_one
  have hLip x y : ‖F x - F y‖ ≤ 2 * B.quotientDistance x y := by
    let u z := (q : ℂ)⁻¹ * U.observable (π₁ z)
    let v z := (q : ℂ)⁻¹ * V.observable (π₂ z)
    change ‖u x * v x - u y * v y‖ ≤ _
    rw [show u x * v x - u y * v y = (u x - u y) * v x + u y * (v x - v y) by ring]
    apply (norm_add_le _ _).trans
    rw [two_mul]
    apply add_le_add
    · rw [norm_mul]
      refine le_trans ?_ (hdist x y).1
      simpa only [mul_one] using mul_le_mul (hlu (π₁ x) (π₁ y)) (hv (π₂ x))
        (norm_nonneg (v x)) (quotientDistance_nonneg U.basis (π₁ x) (π₁ y))
    · rw [norm_mul]
      refine le_trans ?_ (hdist x y).2
      simpa only [one_mul] using mul_le_mul (hu (π₁ y)) (hlv (π₂ x) (π₂ y))
        (norm_nonneg (v x - v y)) zero_le_one
  refine ⟨G, max k k, by simp, M, _, B, F, ?_, ?_, ?_, ⟨2, by norm_num, hLip⟩, hF, ⟨p, ?_⟩⟩
  · have hd := hU.1
    have he := hV.1
    unfold ControlledCount at hd he
    rw [Nat.cast_add]
    apply (add_le_add hd he).trans
    have hh := (InvSize.boundsMonotone A (E + 1) (E + 4) hA (by omega)).1
    apply le_trans _ hh
    unfold power
    rw [pow_succ]
    nlinarith [mul_nonneg (show 0 ≤ A ^ E by positivity) (show 0 ≤ A - 2 by linarith)]
  · exact height_mono (Q_mono hA (by omega)) (hheight q hq₁ hU.2.1 hV.2.1)
  · unfold AdaptedIntegralBasis.lipschitzNorm
    have hInf : sInf {c : ℝ | 0 ≤ c ∧ ∀ x y,
        ‖F x - F y‖ ≤ c * B.quotientDistance x y} ≤ 2 :=
      csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨by norm_num, hLip⟩
    apply (add_le_add (ciSup_le hF) hInf).trans
    change 1 + 2 ≤ Real.exp (power A (E + 4))
    have hpow : 2 ≤ power A (E + 4) := by
      exact hA.trans (by simpa [power] using
        (pow_le_pow_right₀ (show 1 ≤ A by linarith) (show 1 ≤ E + 4 by omega)))
    linarith [Real.add_one_le_exp (power A (E + 4))]
  · funext n
    simp only [ControlledSpec.orbit, F, hp₁, hp₂, hp, Nilsequence.eval]
    rfl

private theorem zero_of_test {k : ℕ} {D M L : ℝ} {f : IntegerSequence}
    (hL : 0 ≤ L) (hf : ControlledSpec.HasTestBounds.{0,0} k D M L f) :
    ControlledSpec.HasTestBounds.{0,0} k D M L (fun _ => 0) := by
  obtain ⟨G, j, hj, X, d, B, F, hd, hB, _, _, _, p, _⟩ := hf
  have hLip : ∀ x y : X.Quotient, ‖(0 : ℂ) - 0‖ ≤ 0 * B.quotientDistance x y := by simp
  refine ⟨G, j, hj, X, d, B, fun _ => 0, hd, hB, ?_, ⟨0, le_rfl, hLip⟩,
    fun _ => by simp, ⟨p, rfl⟩⟩
  unfold AdaptedIntegralBasis.lipschitzNorm
  exact (add_le_add (ciSup_le fun _ => norm_zero.le)
    (csInf_le (s := {c : ℝ | 0 ≤ c ∧ ∀ x y : X.Quotient,
      ‖(0 : ℂ) - 0‖ ≤ c * B.quotientDistance x y}) ⟨0, fun _ hx => hx.1⟩
      ⟨le_rfl, hLip⟩)).trans (by simpa using hL)

private theorem transported_input {G : NilpotentLieGroup} {k d t C : ℕ} {A : ℝ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    {D : DegreeSet 2} (hD : D = inputDegree t)
    {L : Filtration G D} (F : ScalarTest L M)
    (η : L.layer (inputTop t) →ₗ[ℝ] ℝ)
    (hc : F.IsControlled B A C) (hv : InvPolySpec.HasVerticalFrequency M η F.observable)
    (hb : ∃ (m : ℕ) (Y : Module.Basis (Fin m) ℝ (L.layer (inputTop t))),
      ControlledCount A C m ∧
      (∀ j i, RationalEntryHeightAtMost (B.basis.repr (Y j : G.Algebra) i) (Q A C)) ∧
      ∀ j, RationalEntryHeightAtMost (η (Y j)) (Q A C)) :
    ∃ (L₀ : Filtration G (inputDegree t)) (F₀ : ScalarTest L₀ M)
      (η₀ : L₀.layer (inputTop t) →ₗ[ℝ] ℝ) (m : ℕ)
      (Y : Module.Basis (Fin m) ℝ (L₀.layer (inputTop t))),
      F₀.IsControlled B A C ∧ InvUnitSpec.ControlledCentralBasis B A C Y ∧
      InvPolySpec.HasVerticalFrequency M η₀ F₀.observable ∧
      (∀ j, |η₀ (Y j)| ≤ Q A C) ∧ F₀.eval = F.eval := by
  subst D
  obtain ⟨m, Y, hm, hY, hη⟩ := hb
  exact ⟨L, F, η, m, Y, hc, ⟨hm, hY, hv.1⟩, hv, fun j => rationalHeight_abs (hη j), rfl⟩

private theorem average_initial {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (N : ℕ) (F : ℤ → E) :
    finiteAverage (⟨0, (N : ℝ)⟩ : ShortInterval).integers F =
      finiteAverage (initialSegment N) (fun n => F (n : ℤ)) := by
  have he : (⟨0, (N : ℝ)⟩ : ShortInterval).integers = InvRectangleSpec.interval N := by
    rw [initialIntegers]
    ext n
    simp only [InvRectangleSpec.interval, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he, ← map_initialSegment N]
  simp only [finiteAverage, Finset.expect, Finset.sum_map, Finset.card_map]
  rfl

open private q_pow q_ge_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvIsolate

private theorem insertion_precision {A : ℝ} (hA : 2 ≤ A) (C P : ℕ) {m : ℕ}
    (hm : (m : ℝ) ≤ Q A P) :
    (m : ℝ)^2 * (Q A C * precision A (max C P + 3)) ≤ precision A C / 2 := by
  let E := max C P
  let q := Q A E
  have hq : 2 ≤ q := q_ge_two A E hA
  have hm' := hm.trans (Q_mono hA (le_max_right C P))
  have hC := Q_mono hA (le_max_left C P)
  have hp := q_pow A E 3 hA
  change q ^ (2 ^ 3 : ℕ) ≤ Q A (E + 3) at hp
  norm_num at hp
  have hQ : 0 < Q A C := Real.exp_pos _
  rw [precision, precision, div_div, mul_one_div, mul_div_assoc',
    div_le_div_iff₀ (show 0 < Q A (E + 3) from Real.exp_pos _) (by positivity)]
  rw [one_mul]
  calc
    _ ≤ q ^ 4 * 2 := by
      calc
        _ ≤ q ^ 2 * q * (q * 2) := by gcongr
        _ = _ := by ring
    _ ≤ q ^ 8 := by
      have hq4 : 2 ≤ q ^ 4 := hq.trans (by simpa using
        (pow_le_pow_right₀ (show 1 ≤ q by linarith) (show 1 ≤ (4 : ℕ) by decide)))
      calc
        _ ≤ q ^ 4 * q ^ 4 := mul_le_mul_of_nonneg_left hq4 (by positivity)
        _ = _ := by ring
    _ ≤ _ := hp

private theorem retained_precision {A : ℝ} (hA : 2 ≤ A) {C E J : ℕ} (hCE : C ≤ E)
    (hJ : (J : ℝ) ≤ Q A E ^ 3) :
    precision A (E + 4) ≤
      precision A C * (precision A C / (2 * ((J : ℝ) + 1))) / Q A E ^ 3 := by
  let q := Q A E
  have hq : 2 ≤ q := q_ge_two A E hA
  have hq₀ : 0 < q := by linarith
  have hC := precision_mono hA hCE
  have h := q_pow A E 4 hA
  change q ^ (2 ^ 4 : ℕ) ≤ Q A (E + 4) at h
  norm_num at h
  calc
    _ ≤ 1 / q ^ 16 := one_div_le_one_div_of_le (by positivity) h
    _ ≤ 1 / (q ^ 2 * (2 * ((J : ℝ) + 1)) * q ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ (by linarith)
      calc
        _ ≤ q ^ 2 * (2 * (q ^ 3 + 1)) * q ^ 3 := by gcongr
        _ ≤ q ^ 2 * (q ^ 2 * q ^ 3) * q ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_nonneg (show 0 ≤ q ^ 3 by positivity) (show 0 ≤ q ^ 2 - 4 by nlinarith)]
        _ = q ^ 10 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    _ = precision A E * (precision A E / (2 * ((J : ℝ) + 1))) / q ^ 3 := by
      unfold precision q
      field_simp
    _ ≤ _ := by
      have := (precision_pos A E).le
      have := (precision_pos A C).le
      gcongr

private theorem nilsequence_mono {k C E : ℕ} {A : ℝ} {U : Nilsequence.{0,0} k}
    (hA : 2 ≤ A) (hCE : C ≤ E) (hU : U.IsControlled A C) : U.IsControlled A E :=
  ⟨hU.1.trans (InvSize.boundsMonotone A C E hA hCE).1,
    height_mono (Q_mono hA hCE) hU.2.1, observable_mono hA hCE hU.2.2⟩

set_option maxHeartbeats 1000000 in
private theorem integrated_gowers {t k C Pexp D E out N : ℕ} {A : ℝ}
    {G : NilpotentLieGroup} {M : FilteredNilmanifold G k}
    {L : Filtration G (inputDegree t)} {F : ScalarTest L M}
    {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} (P : PolarizedTests F η A Pexp)
    (hA : 2 ≤ A) (hN : 0 < N) (f : IntegerSequence) (H : Finset ℕ)
    (hf : OneBoundedOnSegment N f) (hH : H ⊆ initialSegment N) (hd : Dense A C H.card N)
    (U : ℕ → Nilsequence.{0,0} (t - 1)) (hU : ∀ h ∈ H, (U h).IsControlled A C)
    (hcorr : ∀ h ∈ H, LargeMean A C (finiteAverage (initialSegment N) fun n =>
      derivative N f h n * F.eval ![(h : ℝ), (n : ℝ)] * (U h).eval n))
    (hCE : C ≤ E) (hPE : Pexp ≤ E) (hDE : D ≤ E)
    (hInt : IntegratedOnSegment P N (max C Pexp + 3) D)
    (hdual : ∀ (f d a₂ : IntegerSequence) (c : ℤ → IntegerSequence),
      OneBoundedOnSegment N f → OneBoundedOnIntegers d →
      OneBoundedOnIntegers a₂ → (∀ n ∉ (⟨0, (N : ℝ)⟩ : ShortInterval).integers, a₂ n = 0) →
      (∀ h ∈ (⟨0, (N : ℝ)⟩ : ShortInterval).integers,
        ControlledSpec.HasTestBounds.{0,0} (t - 1) (power A (E + 4)) (Q A (E + 4))
          (Q A (E + 4)) (c h)) →
      precision A (E + 4) ≤ finiteAverage (⟨0, (N : ℝ)⟩ : ShortInterval).integers (fun h =>
        ‖finiteAverage (⟨0, (N : ℝ)⟩ : ShortInterval).integers (fun n =>
          (truncateToSegment N f (n + h) * d (n + h)) * a₂ n * c h n)‖) →
      precision A out ≤ CubeSpec.intervalGowers (t + 1) ⟨0, (N : ℝ)⟩ (fun n => f n * d n)) :
    ∃ a : Fin P.m₀, precision A out ≤ CubeSpec.intervalGowers (t + 1) ⟨0, (N : ℝ)⟩
      (fun n => f n * rescaledValue P (fun _ => (n : ℝ)) a) := by
  classical
  let S := initialSegment N
  let I : ShortInterval := ⟨0, N⟩
  let q := Q A E
  have hq : 0 < q := Real.exp_pos _
  have hqC : Q A C ≤ q := Q_mono hA hCE
  have hqD : Q A D ≤ q := Q_mono hA hDE
  have hqP : Q A Pexp ≤ q := Q_mono hA hPE
  have hm := P.controlled_χ₀.1
  have hS : S.Nonempty := ⟨1, by simp [S, initialSegment]; omega⟩
  have hHne : H.Nonempty := Finset.card_pos.mp (by
    have hx : 0 < (N : ℝ) / Q A C := div_pos (Nat.cast_pos.mpr hN) (Real.exp_pos _)
    exact_mod_cast hx.trans_le hd.2.2)
  let V (x : ℝ) := rescaledValue P (fun _ => x)
  have hV (x : ℝ) : ‖V x‖ = 1 := P.unit_χ₀ _
  have hcoord (x : ℝ) (a : Fin P.m₀) : ‖V x a‖ ≤ 1 :=
    (PiLp.norm_apply_le (V x) a).trans (hV x).le
  choose m b c hcount hb hc herror using fun i : Fin P.m₀ × Fin P.m₀ => hInt i.1 i.2
  let J := (Finset.univ : Finset (Fin P.m₀ × Fin P.m₀)).sigma
    (fun i => (Finset.univ : Finset (Fin (m i))))
  have hJ : (J.card : ℝ) ≤ q ^ 3 := by
    simp only [J, Finset.card_sigma, Nat.cast_sum, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ ∑ _i : Fin P.m₀ × Fin P.m₀, q :=
        Finset.sum_le_sum fun i _ => (hcount i).trans hqD
      _ = (P.m₀ : ℝ)^2 * q := by simp [Fintype.card_prod, pow_two]
      _ ≤ q ^ 3 := by
        rw [show q ^ 3 = q ^ 2 * q by ring]
        gcongr
        exact hm.trans hqP
  let W (h n : ℕ) := derivative N f h n * (U h).eval n
  let T (j : Σ i, Fin (m i)) (h n : ℕ) :=
    (W h n * (V ((h : ℝ) + n) j.1.1 * conjugate (V n j.1.2))) *
      (b j.1 j.2 n * c j.1 j.2 h n)
  have htr (n : ℤ) : ‖truncateToSegment N f n‖ ≤ 1 := truncate_bounded hf n
  have hW h (hh : h ∈ H) n : ‖W h n‖ ≤ Q A C := by
    have hder : ‖derivative N f h n‖ ≤ 1 := by
      simp only [derivative, norm_mul, show ∀ z : ℂ, ‖conjugate z‖ = ‖z‖ from norm_star]
      simpa only [one_mul] using mul_le_mul (htr _) (htr _) (norm_nonneg _) zero_le_one
    rw [show W h n = derivative N f h n * (U h).eval n from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hder |>.trans (norm_observable_le (hU h hh).2.2 _)
  have herr h (hh : h ∈ H) n (hn : n ∈ S) :
      ‖derivative N f h n * F.eval ![(h : ℝ), (n : ℝ)] * (U h).eval n -
        ∑ j ∈ J, T j h n‖ ≤ precision A C / 2 := by
    have hi := norm_unitExpansion_error (V ((h : ℝ) + n)) (V n) (hV _) (hV _)
      (W h n) (F.eval ![(h : ℝ), (n : ℝ)]) (hW h hh n)
      (fun a b₀ => ∑ j, b (a,b₀) j n * c (a,b₀) j h n)
      (fun a b₀ => herror (a,b₀) h (hH hh) n hn)
    have heq : (∑ j ∈ J, T j h n) =
        ∑ a, ∑ b₀, (W h n * (V ((h : ℝ) + n) a * conjugate (V n b₀))) *
          ∑ j, b (a,b₀) j n * c (a,b₀) j h n := by
      simp only [J, Finset.sum_sigma, ← Finset.univ_product_univ, Finset.sum_product, T,
        Finset.mul_sum]
    rw [heq, show derivative N f h n * F.eval ![(h : ℝ), (n : ℝ)] * (U h).eval n =
      W h n * F.eval ![(h : ℝ), (n : ℝ)] by dsimp [W]; ring]
    exact hi.trans (insertion_precision hA C Pexp hm)
  obtain ⟨j, _, hj⟩ := retainSummand S H J hS hHne (precision_pos A C) _ T hcorr herr
  let a₁ (n : ℤ) := truncateToSegment N f n * V (n : ℝ) j.1.1
  let a₂ (n : ℤ) := conjugate (truncateToSegment N f n) * conjugate (V (n : ℝ) j.1.2) *
    ((q : ℂ)⁻¹ * b j.1 j.2 (n : ℝ))
  let Z (h n : ℤ) := if h.toNat ∈ H then
    (q : ℂ)⁻¹ * c j.1 j.2 h.toNat (n : ℝ) * ((q : ℂ)⁻¹ * (U h.toNat).eval n) else 0
  have ha₂ : OneBoundedOnIntegers a₂ := by
    intro n
    have hb₀ := (ordinaryFactor_norm (hb j.1 j.2) (n : ℝ)).trans hqD
    simp only [a₂, norm_mul, show ∀ z : ℂ, ‖conjugate z‖ = ‖z‖ from norm_star,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    have hfirst : ‖truncateToSegment N f n‖ * ‖V (n : ℝ) j.1.2‖ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (htr n) (hcoord (n : ℝ) j.1.2)
        (norm_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul hfirst ((inv_mul_le_one₀ hq).mpr hb₀)
      (by positivity) zero_le_one
  have has₂ : ∀ n ∉ I.integers, a₂ n = 0 := by
    intro n hn
    have hnot : ¬ (1 ≤ n ∧ n ≤ (N : ℤ)) := by
      simp only [I, initialIntegers, Finset.mem_Ioc] at hn
      omega
    simp [a₂, truncateToSegment, hnot, conjugate]
  have htest h (hh : h ∈ H) :
      ControlledSpec.HasTestBounds.{0,0} (t - 1) (power A (E + 4)) (Q A (E + 4))
        (Q A (E + 4)) (fun n => (q : ℂ)⁻¹ * c j.1 j.2 h (n : ℝ) *
          ((q : ℂ)⁻¹ * (U h).eval n)) := by
    obtain ⟨B, hB, hEq⟩ := ordinaryFactor_model (hc j.1 j.2 h (hH hh))
    have he (n : ℤ) : B.eval n = c j.1 j.2 h (n : ℝ) := hEq _
    simpa only [he] using normalizedProduct hA B (U h) (nilsequence_mono hA hDE hB)
      (nilsequence_mono hA hCE (hU h hh))
  -- The model of any retained shift also supplies a zero observable off the shift set.
  have hZ h : ControlledSpec.HasTestBounds.{0,0} (t - 1) (power A (E + 4)) (Q A (E + 4))
      (Q A (E + 4)) (Z h) := by
    by_cases hh : h.toNat ∈ H
    · simpa only [Z, ite_eq_left hh] using htest _ hh
    · obtain ⟨h₀, hh₀⟩ := hHne
      simpa only [Z, ite_eq_right hh] using zero_of_test (show 0 ≤ Q A (E + 4) from (Real.exp_pos _).le) (htest _ hh₀)
  have hs : (S.card : ℝ) = N := by simp [S, initialSegment]
  have hd' : precision A C ≤ (H.card : ℝ) / S.card := by
    rw [hs, precision, div_le_div_iff₀ (show 0 < Q A C from Real.exp_pos _) (by positivity)]
    simpa using (div_le_iff₀ (show 0 < Q A C from Real.exp_pos _)).mp hd.2.2
  have he (h : ℕ) :
      ‖finiteAverage I.integers (fun n => a₁ (n + h) * a₂ n * Z h n)‖ =
        if h ∈ H then ‖finiteAverage S (T j h)‖ / q ^ 3 else 0 := by
    by_cases hh : h ∈ H
    · rw [ite_eq_left hh, average_initial]
      have ht (n : ℕ) : a₁ ((n : ℤ) + h) * a₂ n * Z h n =
          ((q : ℂ)⁻¹)^3 * T j h n := by
        simp only [a₁, a₂, Z, Int.toNat_natCast, ite_eq_left hh, T, W, derivative, Int.cast_natCast,
          Int.cast_add]
        rw [add_comm (n : ℤ) (h : ℤ), add_comm (n : ℝ) (h : ℝ)]
        ring
      simp only [ht, finiteAverage, ← Finset.mul_expect, norm_mul, norm_pow, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      ring
    · simp [Z, hh, finiteAverage]
  have hbound : precision A (E + 4) ≤
      finiteAverage I.integers (fun h => ‖finiteAverage I.integers (fun n =>
        a₁ (n + h) * a₂ n * Z h n)‖) := by
    rw [average_initial]
    simp only [he]
    change _ ≤ finiteAverage S (fun h => if h ∈ H then ‖finiteAverage S (T j h)‖ / q^3 else 0)
    rw [mean_extend_zero hH]
    have hdiv : finiteAverage H (fun h => ‖finiteAverage S (T j h)‖ / q^3) =
        (finiteAverage H (fun h => ‖finiteAverage S (T j h)‖)) / q^3 := by
      simp only [finiteAverage, div_eq_mul_inv, Finset.expect_mul]
    rw [hdiv, mul_div_assoc']
    exact (retained_precision hA hCE hJ).trans (by
      have := (precision_pos A C).le
      gcongr)
  exact ⟨j.1.1, hdual f (fun n => V (n : ℝ) j.1.1) a₂ Z hf (fun _ => hcoord _ _)
    ha₂ has₂ (fun h _ => hZ h) hbound⟩

private def Conclusion (t D : ℕ) (A : ℝ) (N : ℕ) (f : IntegerSequence) : Prop :=
  ∃ (G : NilpotentLieGroup.{0,0}) (M : FilteredNilmanifold G (t + 1))
    (d m : ℕ) (B : AdaptedIntegralBasis M d) (q : M.AdaptedPolynomial)
    (F : M.Quotient → EuclideanSpace ℂ (Fin m)) (a : Fin m),
    ControlledCount A D d ∧ B.structureConstantsHeightAtMost (Q A D) ∧
    ControlledVectorObservable B A D F ∧ IsUnitVectorObservable F ∧
    precision A D ≤ CubeSpec.intervalGowers (t + 1) ⟨0, (N : ℝ)⟩
      (fun n => f n * F (QuotientGroup.mk (q.eval M (n : ℝ))) a)

private theorem conclusion_mono {t C D N : ℕ} {A : ℝ} {f : IntegerSequence}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : Conclusion t C A N f) : Conclusion t D A N f := by
  obtain ⟨G, M, d, m, B, q, F, a, hd, hB, hF, hu, hn⟩ := h
  have ⟨hp, hq⟩ := InvSize.boundsMonotone A C D hA hCD
  exact ⟨G, M, d, m, B, q, F, a, hd.trans hp, height_mono hq hB,
    ⟨hF.1.trans hq, observable_mono hA hCD hF.2⟩, hu, (precision_mono hA hCD).trans hn⟩

set_option maxHeartbeats 1000000 in
private theorem at_ambient_degree (hpol : PolarSpec.polarizationStatement.{0,0})
    (hswap : SwapSpec.swapStatement) (hint : IntUSpec.integratedStatement.{0,0})
    (t k C : ℕ) (ht : 1 ≤ t) :
    ∃ D length : ℕ, ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence) (H : Finset ℕ)
      (φ : ShiftTest.{0,0} t), 2 ≤ A → LongEnough A length N →
      φ.ambientDegree = k → PostReductionOn A C N f H φ → Conclusion t D A N f := by
  obtain ⟨Cmean, Lmean, hmean⟩ := Mixed.mixedProduct.{0,0} t C ht
  obtain ⟨Pexp, Ecancel, hp⟩ := hpol t k k C (t + 2)
    (8 * 2 ^ (t - 1) + 2 * t.factorial + (3 + 2 * t + 2 ^ (t + 1))) 0
  obtain ⟨Eswap, Lswap, hs⟩ := hswap t k C Pexp Ecancel Cmean ht
  obtain ⟨D, hi⟩ := hint t k Pexp Ecancel Eswap (max C Pexp + 3) ht
  let E := max C (max Pexp D)
  obtain ⟨out, hdual⟩ := gowersOfDualCorrelation t (E + 4) ht
  refine ⟨max Pexp out, max Lmean Lswap, ?_⟩
  intro A N f H φ hA hN hk hpost
  subst k
  obtain ⟨hf, hH, hd, hφ, hcorr⟩ := hpost
  have hMixed := hmean A N hA (longEnough_mono hA (le_max_left ..) hN) f H φ hf hH hd hφ hcorr
  obtain ⟨L, F, η, m, Y, hF, hY, hη, hηY, hEval⟩ :=
    transported_input φ.basis (inputDegree_eq_tupleDegreeSet t).symm
      φ.test φ.frequency hφ.1 hφ.2.1 hφ.2.2
  obtain ⟨P, _, _, hCancel⟩ := hp φ.manifold φ.basis L A F Y η ht hA
    (controlledModel_class φ.manifold) hF hY hη hηY
  have hcancel : InverseCancellation P Ecancel :=
    fun r hr n hn => (hCancel r hr n hn).1
  have hMixed' : InvMixedDataSpec.HasLargeMixedMean t
      (castScalarTest (inputDegree_eq_tupleDegreeSet t) F) A Cmean N := by
    have he : InvMixedDataSpec.integerEval (castScalarTest (inputDegree_eq_tupleDegreeSet t) F) =
        InvMixedDataSpec.integerEval φ.test := by
      funext h n
      exact (castScalarTest_eval (inputDegree_eq_tupleDegreeSet t) F _).trans (congrFun hEval _)
    unfold InvMixedDataSpec.HasLargeMixedMean at hMixed ⊢
    rw [he]
    exact hMixed
  have hSwap := hs A N hA (longEnough_mono hA (le_max_right ..) hN) φ.basis P hF hcancel hMixed'
  obtain ⟨q, hq, hInt⟩ := hi A N hA hN.1 P hcancel hSwap
  classical
  have hHne : H.Nonempty := Finset.card_pos.mp (by
    have hx : 0 < (N : ℝ) / Q A C := div_pos (Nat.cast_pos.mpr hN.1) (Real.exp_pos _)
    exact_mod_cast hx.trans_le hd.2.2)
  obtain ⟨h₀, hh₀⟩ := hHne
  let U (h : ℕ) := if hh : h ∈ H then (hcorr h hh).choose else (hcorr h₀ hh₀).choose
  have hU h (hh : h ∈ H) : (U h).IsControlled A C := by
    simpa only [U, dite_eq_left hh] using (hcorr h hh).choose_spec.1
  have hcorr' h (hh : h ∈ H) : LargeMean A C (finiteAverage (initialSegment N) fun n =>
      derivative N f h n * F.eval ![(h : ℝ), (n : ℝ)] * (U h).eval n) := by
    have hEq (n : ℕ) : F.eval ![(h : ℝ), (n : ℝ)] = φ.eval (h : ℤ) (n : ℤ) := by
      refine (congrFun hEval ![(h : ℝ), (n : ℝ)]).trans ?_
      unfold ShiftTest.eval
      congr 1
    simp only [U, dite_eq_left hh, hEq]
    exact (hcorr h hh).choose_spec.2
  obtain ⟨a, ha⟩ := integrated_gowers P hA hN.1 f H hf hH hd U hU hcorr'
    (show C ≤ E from le_max_left ..)
    (show Pexp ≤ E from (le_max_left ..).trans (le_max_right ..))
    (show D ≤ E from (le_max_right ..).trans (le_max_right ..))
    hInt (hdual A N hA hN.1)
  have ho : Conclusion t (max Pexp out) A N f := by
    have hle : Pexp ≤ max Pexp out := le_max_left ..
    have ⟨hpw, hQ⟩ := InvSize.boundsMonotone A Pexp (max Pexp out) hA hle
    refine ⟨P.grid.group, P.grid.space, P.grid.dim, P.m₀, P.grid.basis, q, P.χ₀, a,
      P.controlled_filtration.1.trans hpw, height_mono hQ P.controlled_filtration.2.1,
      ⟨P.controlled_χ₀.1.trans hQ, observable_mono hA hle P.controlled_χ₀.2⟩,
      P.unit_χ₀, ?_⟩
    apply (precision_mono hA (le_max_right Pexp out)).trans
    refine ha.trans_eq ?_
    congr 1
    funext n
    exact congrArg (fun x => f n * P.χ₀ (QuotientGroup.mk x) a) (hq (n : ℝ)).symm
  exact ho

/-- Appendix U's final correlation argument with the three upstream results
provided at their frozen interfaces. -/
theorem lastCS_conditional
    (hpol : PolarSpec.polarizationStatement.{0,0})
    (hswap : SwapSpec.swapStatement)
    (hint : IntUSpec.integratedStatement.{0,0}) : LastCSSpec.statement := by
  intro t k C ht
  classical
  choose D L h using fun j : ℕ => at_ambient_degree hpol hswap hint t j C ht
  -- Each ordinary degree has its own budgets, so take their finite maxima.
  let B := Finset.range (k + 1)
  refine ⟨B.sup D, B.sup L, ?_⟩
  intro A N f H φ hA hN hk hpost
  have hj : φ.ambientDegree ∈ B := Finset.mem_range.mpr (by omega)
  apply conclusion_mono hA (Finset.le_sup hj)
  exact h φ.ambientDegree A N f H φ hA
    (longEnough_mono hA (Finset.le_sup hj) hN) rfl hpost

end

end LocalUniformity.LastCS

theorem _root_.«LocalUniformity».«LastCS».«lastCS» : _root_.«LocalUniformity».«LastCSSpec».«statement» :=
  @_root_.«LocalUniformity».«LastCS».«lastCS_conditional» (@_root_.«LocalUniformity».«Polar».«polarization».{0, 0}) (@_root_.«LocalUniformity».«Swap».«swap») (@_root_.«LocalUniformity».«IntU».«integrated».{0, 0})
