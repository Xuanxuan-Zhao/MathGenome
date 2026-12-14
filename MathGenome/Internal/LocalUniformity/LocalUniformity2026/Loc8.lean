import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loc8
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Covering.Vitali

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LocalUniformity.Loc8

noncomputable section

universe u v

open AtomSpec Loc8Spec SpecdefSpec

private instance {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k} :
    Nonempty M.AdaptedPolynomial :=
  ⟨⟨fun _ => 0, fun i => by
    change N.exp 0 ∈ M.layer i
    rw [(ExpDerivative.exponential N).1.1]
    exact (M.layer i).one_mem⟩⟩

private theorem norm_conjugate (z : ℂ) : ‖conjugate z‖ = ‖z‖ :=
  Complex.norm_conj z

private def correlationSum (w : ℤ → ℝ) (ρ : ArithmeticSequence)
    (J : Finset ℤ) (A : IntegerSequence) : ℂ :=
  ∑ n ∈ J, (w n : ℂ) * (zeroExtend ρ n * conjugate (A n))

private def atomCorrelation {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (w : ℤ → ℝ) (ρ : ArithmeticSequence) (J : Finset ℤ) : ℝ :=
  ⨆ g : M.AdaptedPolynomial, ‖correlationSum w ρ J (nilsequence F g)‖

private theorem zeroExtend_norm_le {ρ : ArithmeticSequence} (hρ : OneBounded ρ) (n : ℤ) :
    ‖zeroExtend ρ n‖ ≤ 1 := by
  unfold zeroExtend
  split
  · exact hρ _ (Int.pos_iff_toNat_pos.mp ‹0 < n›)
  · simp

private theorem correlationSum_le {w : ℤ → ℝ} {ρ : ArithmeticSequence}
    (hw : ∀ n, 0 ≤ w n) (hρ : OneBounded ρ)
    (J : Finset ℤ) {A : IntegerSequence} (hA : ∀ n ∈ J, ‖A n‖ ≤ 1) :
    ‖correlationSum w ρ J A‖ ≤ ∑ n ∈ J, w n := by
  unfold correlationSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n), norm_conjugate]
  apply mul_le_of_le_one_right (hw n)
  calc
    _ ≤ ‖A n‖ := mul_le_of_le_one_left (norm_nonneg _) (zeroExtend_norm_le hρ n)
    _ ≤ 1 := hA n hn

private theorem atomCorrelation_bounds {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ}
    (hF : ∀ x, ‖F x‖ ≤ 1) {w : ℤ → ℝ} {ρ : ArithmeticSequence}
    (hw : ∀ n, 0 ≤ w n) (hρ : OneBounded ρ) (J : Finset ℤ) :
    0 ≤ atomCorrelation F w ρ J ∧ atomCorrelation F w ρ J ≤ ∑ n ∈ J, w n := by
  exact ⟨Real.iSup_nonneg fun _ => norm_nonneg _, ciSup_le fun _ =>
    correlationSum_le hw hρ J (fun _ _ => hF _)⟩

private theorem hullCorrelation_eq {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M r} {F : M.Quotient → ℂ}
    (hF : IsFixedObservable B F) {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    (hw : ∀ n, 0 ≤ intervalWeight W n) (hρ : OneBounded ρ)
    (I : ShortInterval) (hI : 0 < I.length) :
    hullCorrelation F W ρ I = atomCorrelation F (intervalWeight W) ρ I.integers / I.length := by
  classical
  let w := intervalWeight W
  let T : IntervalSample I →L[ℝ] ℂ :=
    ∑ n : I.integers,
      (((w n : ℂ) * zeroExtend ρ n) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.proj n)
  have hT (A : IntervalSample I) :
      T A = ∑ n : I.integers, (w n : ℂ) * (zeroExtend ρ n * conjugate (A n)) := by
    simp [T, conjugate, mul_assoc]
  have hsample (A : IntegerSequence) : T (sampleOn I A) = correlationSum w ρ I.integers A := by
    rw [hT, correlationSum]
    exact Finset.sum_coe_sort I.integers
      (fun n : ℤ => (w n : ℂ) * (zeroExtend ρ n * conjugate (A n)))
  let R := atomCorrelation F w ρ I.integers
  have hR := atomCorrelation_bounds hF.2.2 hw hρ I.integers
  have hbound : BddAbove (range fun g : M.AdaptedPolynomial =>
      ‖correlationSum w ρ I.integers (nilsequence F g)‖) :=
    ⟨∑ n ∈ I.integers, w n, forall_mem_range.mpr fun g =>
      correlationSum_le hw hρ _ (fun _ _ => hF.2.2 _)⟩
  have hatom : atomSet F I ⊆ T ⁻¹' Metric.closedBall 0 R := by
    intro A hA
    rcases hA with hA | ⟨c, g, hc, rfl⟩
    · have hAz : A = 0 := hA
      simpa [hAz, Metric.mem_closedBall, R] using hR.1
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, hsample]
    have hmul : correlationSum w ρ I.integers (fun n => c * nilsequence F g n) =
        conjugate c * correlationSum w ρ I.integers (nilsequence F g) := by
      simp only [correlationSum, Finset.mul_sum, conjugate, star_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, norm_mul, norm_conjugate]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (le_ciSup hbound g)
  have hhull : closedAtomHull F I ⊆ T ⁻¹' Metric.closedBall 0 R :=
    closure_minimal (convexHull_min hatom ((convex_closedBall (0 : ℂ) R).linear_preimage
      T.toLinearMap)) (Metric.isClosed_closedBall.preimage T.continuous)
  letI : Nonempty (closedAtomHull F I) :=
    ⟨⟨0, subset_closure (subset_convexHull ℝ _ (Or.inl (by simp)))⟩⟩
  change (⨆ A : closedAtomHull F I,
    ‖(∑ n : I.integers, (w n : ℂ) * (zeroExtend ρ n * conjugate (A.1 n))) /
      (I.length : ℂ)‖) = _
  simp_rw [← hT, norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le]
  change _ = R / I.length
  have hupper (A : closedAtomHull F I) : ‖T A.1‖ / I.length ≤ R / I.length := by
    apply div_le_div_of_nonneg_right _ hI.le
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hhull A.2
  have hiSup := ciSup_le hupper
  apply le_antisymm hiSup
  apply (div_le_iff₀ hI).2
  apply ciSup_le
  intro g
  let A : closedAtomHull F I := ⟨sampleOn I (nilsequence F g),
    subset_closure (subset_convexHull ℝ _ (Or.inr ⟨1, g, by simp, by simp⟩))⟩
  have hle := le_ciSup (show BddAbove (range fun A : closedAtomHull F I =>
    ‖T A.1‖ / I.length) from ⟨R / I.length, forall_mem_range.mpr hupper⟩) A
  rw [← div_le_iff₀ hI]
  simpa only [A, hsample] using hle

private theorem atomCorrelation_le_of_subset {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ}
    (hF : ∀ x, ‖F x‖ ≤ 1) {w : ℤ → ℝ} {ρ : ArithmeticSequence}
    (hw : ∀ n, 0 ≤ w n) (hρ : OneBounded ρ) {J K : Finset ℤ} (hJK : J ⊆ K) :
    atomCorrelation F w ρ K ≤ atomCorrelation F w ρ J + ∑ n ∈ K \ J, w n := by
  classical
  unfold atomCorrelation
  apply ciSup_le
  intro g
  have hbounded : BddAbove (range fun g : M.AdaptedPolynomial =>
      ‖correlationSum w ρ J (nilsequence F g)‖) :=
    ⟨∑ n ∈ J, w n, forall_mem_range.mpr fun g =>
      correlationSum_le hw hρ _ (fun _ _ => hF _)⟩
  have heq : correlationSum w ρ K (nilsequence F g) =
      correlationSum w ρ (K \ J) (nilsequence F g) +
        correlationSum w ρ J (nilsequence F g) :=
    (Finset.sum_sdiff hJK).symm
  rw [heq, add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (le_ciSup hbounded g) (correlationSum_le hw hρ _ (fun _ _ => hF _)))

private theorem measurable_atomCorrelation {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (w : ℤ → ℝ) (ρ : ArithmeticSequence) (I : ℝ → ShortInterval)
    (hv : Measurable fun y => (I y).v) (hl : Measurable fun y => (I y).length) :
    Measurable fun y => atomCorrelation F w ρ (I y).integers := by
  let endpoints : ℝ → ℤ × ℤ := fun y => (⌊(I y).v⌋, ⌊(I y).v + (I y).length⌋)
  have he : Measurable endpoints :=
    (Int.measurable_floor.comp hv).prodMk (Int.measurable_floor.comp (hv.add hl))
  let g : ℤ × ℤ → ℝ := fun p => atomCorrelation F w ρ (Finset.Ioc p.1 p.2)
  have hg : Measurable g := measurable_of_countable g
  change Measurable (g ∘ endpoints)
  exact hg.comp he

private def mass (w : ℤ → ℝ) (I : ShortInterval) : ℝ :=
  (∑ n ∈ I.integers, w n) / I.length

private theorem intervalAverage_one_re (w : ℤ → ℝ) (I : ShortInterval) :
    (I.average (fun _ => 1) w).re = mass w I := by
  simp [ShortInterval.average, mass, ← Complex.ofReal_sum, ← Complex.ofReal_div]

private theorem integral_finite_sum_interval (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (T : Finset ℤ) (K : Set ℝ) (E : ℤ → Set ℝ) (d : ℝ)
    (hE : ∀ n ∈ T, MeasurableSet (E n))
    (hfinite : ∀ n ∈ T, volume (E n) < ⊤)
    (hd : ∀ n ∈ T, volume.real (E n) ≤ d) :
    (∫ y in K, ∑ n ∈ T, (E n).indicator (fun _ => w n) y) ≤
      d * ∑ n ∈ T, w n := by
  classical
  have hint n (hn : n ∈ T) :
      Integrable ((E n).indicator (fun _ : ℝ => w n)) :=
    integrable_indicator_iff (hE n hn) |>.2 (integrableOn_const (hfinite n hn).ne)
  rw [integral_finsetSum T fun n hn => (hint n hn).integrableOn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  calc
    _ ≤ ∫ y : ℝ, (E n).indicator (fun _ => w n) y := by
      apply setIntegral_le_integral (hint n hn)
      exact Eventually.of_forall (fun y => indicator_nonneg (fun _ _ => hw n) y)
    _ = volume.real (E n) * w n := by
      rw [integral_indicator (hE n hn), setIntegral_const, smul_eq_mul]
    _ ≤ d * w n := mul_le_mul_of_nonneg_right (hd n hn) (hw n)

/-- A bounded set of starts has a finite separated sublist whose expanded
intervals cover the set. -/
private theorem separated_starts {ell a b : ℝ} (he : 0 < ell)
    {G : Set ℝ} (hG : G ⊆ Icc a b) :
    ∃ (m : ℕ) (y : Fin m → ℝ), (∀ i, y i ∈ G) ∧
      Pairwise (fun i j => Disjoint (ShortInterval.mk (y i) ell).points
        (ShortInterval.mk (y j) ell).points) ∧
      volume.real G ≤ (m : ℝ) * (8 * ell) := by
  obtain ⟨T, hT, hsep, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall G id
      (fun _ => ell) ell (fun _ _ => le_rfl) 4 (by norm_num)
  have hdist {x z : ℝ} (hx : x ∈ T) (hz : z ∈ T) (hne : x ≠ z) :
      ell < |x - z| := by
    by_contra! h
    exact (Set.disjoint_left.mp (hsep hx hz hne))
      (Metric.mem_closedBall_self he.le) (by simpa [Real.dist_eq] using h)
  let j := fun x : ℝ => ⌊x / ell⌋
  have hj : MapsTo j T (Icc ⌊a / ell⌋ ⌊b / ell⌋) := by
    intro x hx
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (hG (hT hx)).1 he.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hG (hT hx)).2 he.le)⟩
  have hinj : InjOn j T := by
    intro x hx z hz hjxz
    by_contra hne
    have h := hdist hx hz hne
    have hx₀ := (le_div_iff₀ he).mp (Int.floor_le (x / ell))
    have hz₀ := (le_div_iff₀ he).mp (Int.floor_le (z / ell))
    have hx₁ := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (x / ell))
    have hz₁ := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (z / ell))
    change ⌊x / ell⌋ = ⌊z / ell⌋ at hjxz
    rw [hjxz] at hx₀ hx₁
    have : |x - z| ≤ ell := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hf : T.Finite := Set.Finite.of_injOn hj hinj (finite_Icc _ _)
  letI : Fintype T := hf.fintype
  let e := (Fintype.equivFin T).symm
  let y := fun i => ((e i : T) : ℝ)
  refine ⟨Fintype.card T, y, fun i => hT (e i).2, ?_, ?_⟩
  · intro i j hij
    have hne : y i ≠ y j := fun heq => hij (e.injective (Subtype.ext heq))
    have hh : ell < |y i - y j| := hdist (e i).2 (e j).2 hne
    rw [ShortInterval.points, ShortInterval.points, Set.disjoint_left]
    intro x hx hx'
    change x ∈ Ioc (y i) (y i + ell) at hx
    change x ∈ Ioc (y j) (y j + ell) at hx'
    have : |y i - y j| ≤ ell := abs_le.mpr ⟨by linarith [hx.2, hx'.1],
      by linarith [hx.1, hx'.2]⟩
    linarith
  · let V := fun i : Fin (Fintype.card T) => Metric.closedBall (y i) (4 * ell)
    have hsub : G ⊆ ⋃ i, V i := by
      intro x hx
      obtain ⟨z, hz, hz'⟩ := hcover x hx
      refine mem_iUnion.mpr ⟨e.symm ⟨z, hz⟩, ?_⟩
      have h := hz' (Metric.mem_closedBall_self he.le)
      simpa [V, y] using h
    have hfinite : volume (⋃ i, V i) ≠ ⊤ := by
      refine ((measure_iUnion_fintype_le volume V).trans_lt ?_).ne
      exact ENNReal.sum_lt_top.mpr (fun i _ => by dsimp [V]; rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)
    calc
      _ ≤ volume.real (⋃ i, V i) := measureReal_mono hsub hfinite
      _ ≤ ∑ i, volume.real (V i) := measureReal_iUnion_fintype_le V
      _ = _ := by
        simp only [V, Real.volume_real_closedBall (show 0 ≤ 4 * ell by positivity),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem mem_integer_window (I : ShortInterval) (n : ℤ) :
    n ∈ I.integers ↔ I.v < (n : ℝ) ∧ (n : ℝ) ≤ I.v + I.length := by
  simp [ShortInterval.integers, Int.floor_lt, Int.le_floor]

private theorem length_mesh {a b d : ℝ} (hd : 0 < d) (hab : a ≤ b) :
    ∃ (m : ℕ) (ell : Fin m → ℝ),
      (m : ℝ) ≤ (b - a) / d + 1 ∧
      (∀ j, ell j ∈ Icc a b) ∧
      ∀ l ∈ Icc a b, ∃ j, ell j ≤ l ∧ l - ell j < d := by
  let m := ⌊(b - a) / d⌋₊ + 1
  let ell : Fin m → ℝ := fun i => a + (i : ℝ) * d
  refine ⟨m, ell, ?_, ?_, ?_⟩
  · simpa [m, Nat.cast_add, Nat.cast_one] using
      add_le_add_right (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hd.le)) 1
  · intro j
    have hj : (j : ℕ) ≤ ⌊(b - a) / d⌋₊ := Nat.lt_succ_iff.mp j.isLt
    have hj' : (j : ℝ) ≤ (b - a) / d :=
      (by exact_mod_cast hj : (j : ℝ) ≤ (⌊(b - a) / d⌋₊ : ℕ)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hd.le))
    have hm := (le_div_iff₀ hd).mp hj'
    exact ⟨by dsimp [ell]; exact le_add_of_nonneg_right (by positivity), by dsimp [ell]; linarith⟩
  · intro l hl
    let j : Fin m := ⟨⌊(l - a) / d⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hl.2 a) hd.le))⟩
    have hj := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hl.1) hd.le))
    have hj' := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((l - a) / d))
    exact ⟨j, by dsimp [ell, j]; linarith, by dsimp [ell, j]; linarith⟩

/-- A strip of width d at the moving right endpoint is seen for at most d units
of starting-point measure for each integer, since the endpoint's slope is at least one. -/
private theorem right_endpoint_strip (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (T : Finset ℤ) (K : Set ℝ) {d c t : ℝ} (hd : 0 < d) (hc : 1 ≤ c) :
    let tail : ℝ → ℝ := fun y => ∑ n ∈ T,
      (Icc (((n : ℝ) - t) / c) (((n : ℝ) + d - t) / c)).indicator (fun _ => w n) y
    IntegrableOn tail K ∧
    (∫ y in K, tail y) ≤ d * ∑ n ∈ T, w n := by
  dsimp
  have hcp : 0 < c := by linarith
  have hle n : ((n : ℝ) - t) / c ≤ ((n : ℝ) + d - t) / c := by gcongr; linarith
  constructor
  · apply (integrable_finsetSum T fun n _ => ?_).integrableOn
    exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  · apply integral_finite_sum_interval w hw T K _ d (fun _ _ => measurableSet_Icc)
      (fun _ _ => measure_Icc_lt_top)
    intro n _
    rw [Real.volume_real_Icc_of_le (hle n), ← sub_div]
    apply (div_le_iff₀ hcp).2
    nlinarith

private theorem discarded_mass_le_strip (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (T : Finset ℤ) {y l ell d c t : ℝ}
    (hsub : (ShortInterval.mk y l).integers ⊆ T)
    (hl : l - ell < d) (hend : y + l = c * y + t) (hc : 0 < c) :
    (∑ n ∈ (ShortInterval.mk y l).integers \ (ShortInterval.mk y ell).integers, w n) ≤
      ∑ n ∈ T, (Icc (((n : ℝ) - t) / c) (((n : ℝ) + d - t) / c)).indicator
        (fun _ => w n) y := by
  classical
  have hs : (ShortInterval.mk y l).integers \ (ShortInterval.mk y ell).integers ⊆ T :=
    Finset.sdiff_subset.trans hsub
  calc
    _ = ∑ n ∈ (ShortInterval.mk y l).integers \ (ShortInterval.mk y ell).integers,
        (Icc (((n : ℝ) - t) / c) (((n : ℝ) + d - t) / c)).indicator (fun _ => w n) y := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn, hn'⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hv, hu⟩ := (mem_integer_window _ _).mp hn
      have hne : y + ell < (n : ℝ) := by
        by_contra! hne
        exact hn' ((mem_integer_window _ _).mpr ⟨hv, hne⟩)
      apply (indicator_of_mem (f := fun _ => w n) ?_).symm
      exact ⟨(div_le_iff₀ hc).2 (by dsimp at hu; nlinarith),
        (le_div_iff₀ hc).2 (by nlinarith)⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ =>
      indicator_nonneg (fun _ _ => hw n) y

private theorem large_good_set {m : ℕ} (hm : 0 < m)
    {K : Set ℝ} (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    {G : Fin m → Set ℝ} (hG : ∀ j, MeasurableSet (G j)) (hGK : ∀ j, G j ⊆ K)
    {f tail : ℝ → ℝ} {err : Fin m → ℝ → ℝ} {κ ε : ℝ}
    (hκ : 0 < κ) (hε : volume.real K * ε ≤ κ / 4)
    (hmain : κ ≤ ∫ y in K, f y)
    (hTail : IntegrableOn tail K) (htail : (∫ y in K, tail y) ≤ κ / 4)
    (hErr : ∀ j, IntegrableOn (err j) K)
    (herr : 2 * (∑ j, ∫ y in K, err j y) ≤ κ / 4)
    (hdom : ∀ y ∈ K, f y ≤
      (ε + 2 * (∑ j, (G j).indicator 1 y) + 2 * (∑ j, err j y)) + tail y) :
    ∃ j, κ / (8 * m) ≤ volume.real (G j) := by
  have hf : IntegrableOn f K := by
    by_contra hn
    rw [integral_undef hn] at hmain
    linarith
  let good : ℝ → ℝ := fun y => ∑ j, (G j).indicator 1 y
  let error : ℝ → ℝ := fun y => ∑ j, err j y
  have hg (j : Fin m) : IntegrableOn ((G j).indicator (1 : ℝ → ℝ)) K := by
    exact ((integrable_indicator_iff (hG j)).2
      (integrableOn_const (ne_top_of_le_ne_top hKfin (measure_mono (hGK j))))).integrableOn
  have hgood : IntegrableOn good K := integrable_finsetSum _ (fun j _ => hg j)
  have herror : IntegrableOn error K := integrable_finsetSum _ (fun j _ => hErr j)
  have hconst : IntegrableOn (fun _ => ε) K := integrableOn_const hKfin
  have hgint : (∫ y in K, good y) = ∑ j, volume.real (G j) := by
    change (∫ y in K, ∑ j, (G j).indicator (1 : ℝ → ℝ) y) = _
    rw [integral_finsetSum _ (fun j _ => hg j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_one (hG j), measureReal_restrict_apply (hG j),
      inter_eq_left.mpr (hGK j)]
  have heint : (∫ y in K, error y) = ∑ j, ∫ y in K, err j y :=
    integral_finsetSum _ (fun j _ => hErr j)
  have htrans := hmain.trans
    (setIntegral_mono_on hf (((hconst.add (hgood.const_mul 2)).add
      (herror.const_mul 2)).add hTail) hK hdom)
  rw [integral_add' ((hconst.add (hgood.const_mul 2)).add (herror.const_mul 2)) hTail,
    integral_add' (hconst.add (hgood.const_mul 2)) (herror.const_mul 2),
    integral_add' hconst (hgood.const_mul 2), setIntegral_const, smul_eq_mul,
    integral_const_mul, integral_const_mul, hgint, heint] at htrans
  have hsum : κ / 8 ≤ ∑ j, volume.real (G j) := by linarith
  by_contra! hn
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (fun j _ => hn j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (m : ℝ) * (κ / (8 * m)) = κ / 8 by field_simp] at hh
  linarith

private theorem measurable_window_integers (ell : ℝ) :
    Measurable (fun y : ℝ => (ShortInterval.mk y ell).integers) := by
  let endpoints : ℝ → ℤ × ℤ := fun y => (⌊y⌋, ⌊y + ell⌋)
  have he : Measurable endpoints :=
    Int.measurable_floor.prodMk (Int.measurable_floor.comp (measurable_id.add_const ell))
  let g : ℤ × ℤ → Finset ℤ := fun p => Finset.Ioc p.1 p.2
  have hg : Measurable g := measurable_of_countable g
  change Measurable (g ∘ endpoints)
  exact hg.comp he

private theorem mass_measurable (ell : ℝ) (w : ℤ → ℝ) :
    Measurable fun y : ℝ => mass w ⟨y, ell⟩ := by
  let f : Finset ℤ → ℝ := fun J => (∑ n ∈ J, w n) / ell
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (measurable_window_integers ell)

private theorem mass_error_integrable (ell a b : ℝ) (w : ℤ → ℝ)
    (he : 0 < ell) (hw : ∀ n, 0 ≤ w n) :
    IntegrableOn (fun y => (mass w ⟨y, ell⟩ - 1)^2) (Icc a b) := by
  let T := (ShortInterval.mk a (b + ell - a)).integers
  have hbound (y : ℝ) (hy : y ∈ Icc a b) :
      0 ≤ mass w ⟨y, ell⟩ ∧ mass w ⟨y, ell⟩ ≤ (∑ n ∈ T, w n) / ell := by
    have hs : (ShortInterval.mk y ell).integers ⊆ T := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := (mem_integer_window _ _).mp hn
      exact (mem_integer_window _ _).mpr ⟨by dsimp [T] at *; linarith [hy.1],
        by dsimp [T] at *; linarith [hy.2]⟩
    exact ⟨div_nonneg (Finset.sum_nonneg fun n _ => hw n) he.le,
      div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ => hw n)
        he.le⟩
  have hmeas : Measurable (fun y => (mass w ⟨y, ell⟩ - 1)^2) :=
    ((mass_measurable ell w).sub measurable_const).pow_const 2
  refine IntegrableOn.of_bound (C := ((∑ n ∈ T, w n) / ell + 1)^2)
    measure_Icc_lt_top hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [] with y hy
  obtain ⟨h0, h1⟩ := hbound y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (mass w ⟨y, ell⟩ - 1)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2

private theorem get_atom {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ}
    {w : ℤ → ℝ} {ρ : ArithmeticSequence} {y ell ε : ℝ} (he : 0 < ell)
    (hgood : ε < atomCorrelation F w ρ (ShortInterval.mk y ell).integers / ell) :
    ∃ g : M.AdaptedPolynomial,
      ε < ‖(ShortInterval.mk y ell).average
        (fun n => zeroExtend ρ n * conjugate (nilsequence F g n)) w‖ := by
  unfold atomCorrelation at hgood
  rw [lt_div_iff₀ he] at hgood
  obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup hgood
  refine ⟨g, ?_⟩
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg he.le,
    lt_div_iff₀ he]
  exact hg

set_option maxHeartbeats 1500000 in
/-- Finite-scale selection from the long total mass and fixed-length mean-square error. -/
private theorem select_windows {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {M : FilteredNilmanifold N k} {bas : AdaptedIntegralBasis M r} {F : M.Quotient → ℂ}
    (hF : IsFixedObservable bas F) {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    (hw : ∀ n, 0 ≤ intervalWeight W n) (hρ : OneBounded ρ)
    (prop : Bool) {Y h lo hi δ : ℝ} (hY : 0 < Y) (hh : 0 < h) (hhY : h ≤ Y)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbias : δ ≤ ∫ y in Icc (lo * Y) (hi * Y),
      hullCorrelation F W ρ (movingWindow prop Y h y) / y) :
    let a := min lo 1
    let b := max hi 1
    let U := hi + b + 1
    let T := (ShortInterval.mk 0 (U * Y)).integers
    let R := 8 * U * (b - a) / (lo * a) + 1
    (∑ n ∈ T, intervalWeight W n) ≤ 2 * (U * Y) →
    (∀ ell ∈ Icc (a * h) (b * h),
      (∫ y in Icc (lo * Y) (hi * Y), (mass (intervalWeight W) ⟨y, ell⟩ - 1)^2) ≤
        lo * δ^2 * Y / (8 * R)) →
    ∃ (ell : ℝ) (m : ℕ) (y : Fin m → ℝ),
      ell ∈ Icc (a * h) (b * h) ∧
      lo * δ^2 * Y / (64 * R * ell) ≤ (m : ℝ) ∧
      Pairwise (fun i j => Disjoint (ShortInterval.mk (y i) ell).points
        (ShortInterval.mk (y j) ell).points) ∧
      ∀ i, y i ∈ Icc (lo * Y) (hi * Y) ∧ mass (intervalWeight W) ⟨y i, ell⟩ ≤ 2 ∧
        ∃ g : M.AdaptedPolynomial, lo * δ / (4 * (1 + hi - lo)) ≤
          ‖(ShortInterval.mk (y i) ell).average
            (fun n => zeroExtend ρ n * conjugate (nilsequence F g n)) (intervalWeight W)‖ := by
  classical
  dsimp only
  let a := min lo 1
  let b := max hi 1
  let U := hi + b + 1
  let T := (ShortInterval.mk 0 (U * Y)).integers
  let R := 8 * U * (b - a) / (lo * a) + 1
  let w := intervalWeight W
  let K := Icc (lo * Y) (hi * Y)
  let d := lo * a * h * δ / (8 * U)
  let ε := lo * δ / (4 * (1 + hi - lo))
  intro hmass herror
  change (∑ n ∈ T, w n) ≤ 2 * (U * Y) at hmass
  change (∀ ell ∈ Icc (a * h) (b * h),
    (∫ y in K, (mass w ⟨y, ell⟩ - 1)^2) ≤ lo * δ^2 * Y / (8 * R)) at herror
  have ha : 0 < a := lt_min hlo zero_lt_one
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hU : 0 < U := by dsimp [U, b]; linarith [le_max_right hi (1 : ℝ)]
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hε₀ : 0 < ε := by
    have : 0 < 1 + hi - lo := by linarith
    dsimp [ε]; positivity
  obtain ⟨jCount, ell, hellCount, hellBounds, hnear⟩ :=
    length_mesh hd (mul_le_mul_of_nonneg_right hab hh.le)
  have hlen (j) : 0 < ell j := (mul_pos ha hh).trans_le (hellBounds j).1
  have hjpos : 0 < jCount := by
    obtain ⟨j, _⟩ := hnear (a * h) ⟨le_rfl, mul_le_mul_of_nonneg_right hab hh.le⟩
    exact Nat.zero_lt_of_lt j.isLt
  have hjCount : (jCount : ℝ) ≤ R / δ := by
    refine hellCount.trans ?_
    dsimp [d, R]
    have hpos : 0 < lo * a := mul_pos hlo ha
    rw [show (b * h - a * h) / (lo * a * h * δ / (8 * U)) =
      (8 * U * (b - a) / (lo * a)) / δ by
        field_simp <;> ring]
    rw [add_div]
    exact add_le_add_right (show 1 ≤ 1 / δ from (le_div_iff₀ hδ).mpr (by simpa using hδ₁)) _
  let c := if prop then 1 + h / Y else 1
  let t := if prop then 0 else h
  have hc : 1 ≤ c := by cases prop <;> simp [c, div_nonneg hh.le hY.le]
  have hcp : 0 < c := by linarith
  have hend (y : ℝ) : y + (movingWindow prop Y h y).length = c * y + t := by
    cases prop <;> simp [movingWindow, c, t] <;> ring
  have hbounds (y : ℝ) (hy : y ∈ K) :
      (movingWindow prop Y h y).length ∈ Icc (a * h) (b * h) := by
    cases prop
    · have hlo' : a ≤ 1 := min_le_right _ _
      have hhi' : 1 ≤ b := le_max_right _ _
      simpa [movingWindow] using ⟨mul_le_of_le_one_left hh.le hlo',
        le_mul_of_one_le_left hh.le hhi'⟩
    · change a * h ≤ y * h / Y ∧ y * h / Y ≤ b * h
      refine ⟨(le_div_iff₀ hY).mpr ?_, (div_le_iff₀ hY).mpr ?_⟩
      · have hy' : a * Y ≤ y := (mul_le_mul_of_nonneg_right (min_le_left _ _) hY.le).trans hy.1
        nlinarith [mul_le_mul_of_nonneg_right hy' hh.le]
      · have hy' : y ≤ b * Y := hy.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hY.le)
        nlinarith [mul_le_mul_of_nonneg_right hy' hh.le]
  let tail : ℝ → ℝ := fun y => ∑ n ∈ T,
    (Icc (((n : ℝ) - t) / c) (((n : ℝ) + d - t) / c)).indicator (fun _ => w n) y
  obtain ⟨htailInt, htail⟩ := right_endpoint_strip w hw T K hd hc
  have htail' : (∫ y in K, tail y / (a * h)) ≤ lo * Y * δ / 4 := by
    rw [integral_div]
    apply (div_le_iff₀ (mul_pos ha hh)).2
    calc
      _ ≤ d * ∑ n ∈ T, w n := htail
      _ ≤ d * (2 * (U * Y)) := mul_le_mul_of_nonneg_left hmass hd.le
      _ = _ := by dsimp [d]; field_simp <;> ring
  let good : Fin jCount → Set ℝ := fun j =>
    K ∩ {y | mass w ⟨y, ell j⟩ ≤ 2 ∧
      ε < atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers / ell j}
  have hgood (j) : MeasurableSet (good j) := by
    have hc' := (measurable_atomCorrelation F w ρ (fun y => ⟨y, ell j⟩)
      measurable_id measurable_const).div_const (ell j)
    exact measurableSet_Icc.inter
      ((measurableSet_le (mass_measurable (ell j) w) measurable_const).inter
        (measurableSet_lt measurable_const hc'))
  let err : Fin jCount → ℝ → ℝ := fun j y => (mass w ⟨y, ell j⟩ - 1)^2
  have harr : 2 * (∑ j, ∫ y in K, err j y) ≤ lo * Y * δ / 4 := by
    calc
      _ ≤ 2 * (∑ _j : Fin jCount, lo * δ^2 * Y / (8 * R)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => herror _ (hellBounds j)) (by norm_num)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          _ ≤ 2 * (R / δ * (lo * δ ^ 2 * Y / (8 * R))) := by gcongr
          _ = _ := by field_simp <;> ring
  have hdom y (hy : y ∈ K) :
      (lo * Y) * (hullCorrelation F W ρ (movingWindow prop Y h y) / y) ≤
        ε + 2 * (∑ j, (good j).indicator 1 y) + 2 * (∑ j, err j y) +
          tail y / (a * h) := by
    let l := (movingWindow prop Y h y).length
    have hl := hbounds y hy
    have hlp : 0 < l := (mul_pos ha hh).trans_le hl.1
    obtain ⟨j, hj, hj'⟩ := hnear l hl
    have hsub : (ShortInterval.mk y (ell j)).integers ⊆ (ShortInterval.mk y l).integers := by
      intro n hn
      obtain ⟨hn', hn''⟩ := (mem_integer_window _ _).mp hn
      exact (mem_integer_window _ _).mpr ⟨hn', by dsimp at *; linarith⟩
    have hT : (ShortInterval.mk y l).integers ⊆ T := by
      intro n hn
      obtain ⟨hn', hn''⟩ := (mem_integer_window _ _).mp hn
      have hy₀ : 0 < y := (mul_pos hlo hY).trans_le hy.1
      have hlen' : b * h ≤ b * Y := mul_le_mul_of_nonneg_left hhY
        ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _))
      exact (mem_integer_window _ _).mpr ⟨hy₀.trans hn', by
        dsimp [T, U]
        dsimp at hn''
        nlinarith [hy.2, hl.2]⟩
    have hdisc := discarded_mass_le_strip w hw T hT hj' (hend y) hcp
    have hsplit := (atomCorrelation_le_of_subset hF.2.2 hw hρ hsub).trans
      (add_le_add_right hdisc _)
    have h0 := (atomCorrelation_bounds hF.2.2 hw hρ (ShortInterval.mk y l).integers).1
    have h1 := atomCorrelation_bounds hF.2.2 hw hρ (ShortInterval.mk y (ell j)).integers
    have htail0 : 0 ≤ tail y := Finset.sum_nonneg (fun n _ =>
      indicator_nonneg (fun _ _ => hw n) y)
    rw [hullCorrelation_eq hF hw hρ _ hlp]
    change (lo * Y) * (atomCorrelation F w ρ (ShortInterval.mk y l).integers / l / y) ≤ _
    have hle₀ : (lo * Y) * (atomCorrelation F w ρ (ShortInterval.mk y l).integers / l / y) ≤
        atomCorrelation F w ρ (ShortInterval.mk y l).integers / l := by
      rw [show (lo * Y) * (atomCorrelation F w ρ (ShortInterval.mk y l).integers / l / y) =
        (atomCorrelation F w ρ (ShortInterval.mk y l).integers / l) * ((lo * Y) / y) by ring]
      exact mul_le_of_le_one_right (div_nonneg h0 hlp.le)
        ((div_le_one ((mul_pos hlo hY).trans_le hy.1)).mpr hy.1)
    have hfirst : atomCorrelation F w ρ (ShortInterval.mk y l).integers / l ≤
        atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers / ell j +
          tail y / (a * h) := by
      calc
        _ ≤ (atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers + tail y) / l :=
          div_le_div_of_nonneg_right hsplit hlp.le
        _ ≤ _ := by
          rw [add_div]
          exact add_le_add (div_le_div_of_nonneg_left h1.1 (hlen j) hj)
            (div_le_div_of_nonneg_left htail0 (mul_pos ha hh) hl.1)
    have hmassj : atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers / ell j ≤
        mass w ⟨y, ell j⟩ := div_le_div_of_nonneg_right h1.2 (hlen j).le
    have hsingle : atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers / ell j ≤
        ε + 2 * (good j).indicator 1 y + 2 * err j y := by
      by_cases hG : y ∈ good j
      · rw [indicator_of_mem hG, Pi.one_apply, mul_one]
        have hm : mass w ⟨y, ell j⟩ ≤ 2 := hG.2.1
        nlinarith [sq_nonneg (mass w ⟨y, ell j⟩ - 1)]
      · rw [indicator_of_notMem hG, mul_zero, add_zero]
        by_cases hm : mass w ⟨y, ell j⟩ ≤ 2
        · have hh : atomCorrelation F w ρ (ShortInterval.mk y (ell j)).integers / ell j ≤ ε :=
            le_of_not_gt (fun hb => hG ⟨hy, hm, hb⟩)
          nlinarith [sq_nonneg (mass w ⟨y, ell j⟩ - 1)]
        · have hh : 0 ≤ (mass w ⟨y, ell j⟩ - 2) * (2 * mass w ⟨y, ell j⟩ - 1) := by
            apply mul_nonneg <;> linarith
          change _ ≤ ε + 2 * (mass w ⟨y, ell j⟩ - 1)^2
          nlinarith
    have hgSum : (good j).indicator 1 y ≤ ∑ i, (good i).indicator 1 y :=
      Finset.single_le_sum (f := fun i => (good i).indicator (1 : ℝ → ℝ) y)
        (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) y) (Finset.mem_univ j)
    have heSum : err j y ≤ ∑ i, err i y :=
      Finset.single_le_sum (f := fun i => err i y)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    linarith [hle₀.trans hfirst]
  have hε : volume.real K * ε ≤ lo * Y * δ / 4 := by
    rw [Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_right hhi hY.le)]
    have hpos : 0 < 4 * (1 + hi - lo) := by linarith
    dsimp [ε]
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    calc
      _ ≤ (hi * Y - lo * Y + Y) * (lo * δ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.le) (mul_pos hlo hδ).le
      _ = _ := by ring
  have hmain : lo * Y * δ ≤ ∫ y in K,
      (lo * Y) * (hullCorrelation F W ρ (movingWindow prop Y h y) / y) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbias (mul_pos hlo hY).le
  obtain ⟨j, hj⟩ := large_good_set hjpos measurableSet_Icc measure_Icc_lt_top.ne hgood
    (fun _ => inter_subset_left) (by positivity : 0 < lo * Y * δ) hε hmain
    (htailInt.div_const _) htail' (fun j => mass_error_integrable _ _ _ w (hlen j) hw) harr hdom
  obtain ⟨m, y, hy, hsep, hcard⟩ :=
    separated_starts (hlen j) (G := good j) inter_subset_left
  refine ⟨ell j, m, y, hellBounds j, ?_, hsep, ?_⟩
  · have hm : 0 < (jCount : ℝ) := by exact_mod_cast hjpos
    have H := (div_le_iff₀ (show 0 < 8 * (jCount : ℝ) by positivity)).mp (hj.trans hcard)
    have H' : lo * Y * δ ≤ (m : ℝ) * (8 * ell j) * (8 * (R / δ)) := by
      exact H.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hjCount (by norm_num)) (by have := hlen j; positivity))
    change lo * δ^2 * Y / (64 * R * ell j) ≤ (m : ℝ)
    apply (div_le_iff₀ (show 0 < 64 * R * ell j by have := hlen j; positivity)).2
    have H'' := mul_le_mul_of_nonneg_right H' hδ.le
    rw [show (m : ℝ) * (8 * ell j) * (8 * (R / δ)) * δ =
      (m : ℝ) * (64 * R * ell j) by field_simp <;> ring] at H''
    convert H'' using 1 <;> ring
  · intro i
    have hi' := hy i
    exact ⟨hi'.1, hi'.2.1, by
      obtain ⟨g, hg⟩ := get_atom (hlen j) hi'.2.2
      exact ⟨g, hg.le⟩⟩

private theorem centeredGowers_one_eq (W : ℕ → ℝ) (I : ShortInterval) :
    SpWeightSpec.centeredGowers W 1 I.v I.length =
      ((∑ n ∈ I.integers, (intervalWeight W n - 1)) / I.integers.card)^2 := by
  classical
  let w : ℤ → ℝ := fun n => intervalWeight W n - 1
  let e : (ℤ × (Fin 1 → ℤ)) ≃ (ℤ × ℤ) :=
    { toFun := fun p => (p.1, p.1 + p.2 0)
      invFun := fun p => (p.1, fun _ => p.2 - p.1)
      left_inv := fun p => Prod.ext rfl (funext fun j => by
        have : j = 0 := Subsingleton.elim _ _
        rw [this]
        dsimp
        omega)
      right_inv := fun p => Prod.ext rfl (by dsimp; omega) }
  have hvertices : (Finset.univ : Finset (CubeVertex 1)) = {∅, {0}} := by decide
  have hcubes : (CubeSpec.intervalCubes 1 I).map e.toEmbedding = I.integers ×ˢ I.integers := by
    ext p
    have hmap : p ∈ (CubeSpec.intervalCubes 1 I).map e.toEmbedding ↔
        e.symm p ∈ CubeSpec.intervalCubes 1 I := by simp
    rw [hmap, Finset.mem_product]
    rcases p with ⟨x, z⟩
    change (x, fun _ => z - x) ∈ CubeSpec.intervalCubes 1 I ↔ _
    rw [Cube.mem_intervalCubes]
    have h0 : CubeSpec.position x (fun _ : Fin 1 => z - x) ∅ = x := by simp [CubeSpec.position]
    have h1 : CubeSpec.position x (fun _ : Fin 1 => z - x) {0} = z := by
      simp [CubeSpec.position]
    constructor
    · intro h
      exact ⟨h0 ▸ h ∅, h1 ▸ h {0}⟩
    · rintro ⟨hx, hz⟩ ω
      have hh : ω ∈ (Finset.univ : Finset (CubeVertex 1)) := Finset.mem_univ _
      rw [hvertices] at hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · simpa [h0] using hx
      · obtain rfl := Finset.mem_singleton.mp hh
        rwa [h1]
  have hcard : (CubeSpec.intervalCubes 1 I).card = I.integers.card ^ 2 := by
    rw [← Finset.card_map e.toEmbedding, hcubes, Finset.card_product, pow_two]
  have hcorner (p : ℤ × (Fin 1 → ℤ)) :
      CubeSpec.cornerProduct (fun _ => fun n => (w n : ℂ)) p.1 p.2 =
        ((w (e p).1 * w (e p).2 : ℝ) : ℂ) := by
    rw [CubeSpec.cornerProduct, hvertices, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [CubeSpec.position, CubeSpec.conjugateAt, e, conjugate]
  have hmean :
      (CubeSpec.intervalCubeMean (j := 1) I (fun _ => fun n => (w n : ℂ))).re =
        ((∑ n ∈ I.integers, w n) / I.integers.card)^2 := by
    unfold CubeSpec.intervalCubeMean finiteAverage
    rw [Finset.expect_eq_sum_div_card]
    simp_rw [hcorner, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re, hcard]
    have hs := Finset.sum_map (CubeSpec.intervalCubes 1 I) e.toEmbedding
      (fun p : ℤ × ℤ => w p.1 * w p.2)
    change _ = ∑ p ∈ CubeSpec.intervalCubes 1 I, w (e p).1 * w (e p).2 at hs
    rw [← hs, hcubes]
    rw [Finset.sum_product, Nat.cast_pow, div_pow, pow_two (∑ n ∈ I.integers, w n),
      Finset.sum_mul]
    simp [Finset.mul_sum]
  unfold SpWeightSpec.centeredGowers CubeSpec.intervalGowers
  rw [show (ShortInterval.mk I.v I.length) = I by cases I; rfl]
  change ((CubeSpec.intervalCubeMean (j := 1) I (fun _ => fun n => (w n : ℂ))).re ^
    (2 ^ (1 : ℕ) : ℝ)⁻¹) ^ (2 ^ (1 : ℕ)) = _
  rw [hmean]
  norm_num only [pow_one, one_div]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (sq_nonneg _)]

private theorem mass_error_le (W : ℕ → ℝ) {y ell : ℝ} (he : 1 ≤ ell) :
    (mass (intervalWeight W) ⟨y, ell⟩ - 1)^2 ≤
      8 * SpWeightSpec.centeredGowers W 1 y ell + 2 / ell^2 := by
  let I := ShortInterval.mk y ell
  let w := intervalWeight W
  let n : ℝ := I.integers.card
  have hep : 0 < ell := by linarith
  have hf := Int.floor_mono (show y ≤ y + ell by linarith)
  have hN : n = (⌊y + ell⌋ : ℝ) - (⌊y⌋ : ℝ) := by
    have hN' : (I.integers.card : ℤ) = ⌊y + ell⌋ - ⌊y⌋ := Int.card_Ioc_of_le _ _ hf
    simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hN'
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlo := Int.lt_floor_add_one (y + ell)
  have hhi := Int.lt_floor_add_one y
  have hf₁ := Int.floor_le (y + ell)
  have hf₂ := Int.floor_le y
  have hdiff : |n - ell| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnp : 0 < n := by linarith
  have hnell : n / ell ≤ 2 := (div_le_iff₀ hep).2 (by linarith)
  let z := (∑ j ∈ I.integers, (w j - 1)) / n
  have hdecomp : mass w I - 1 = (n / ell) * z + (n - ell) / ell := by
    dsimp only [mass, I]
    change (∑ j ∈ I.integers, w j) / ell - 1 = _
    dsimp [z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    change (∑ j ∈ I.integers, w j) / ell - 1 =
      n / ell * (((∑ j ∈ I.integers, w j) - n) / n) + (n - ell) / ell
    field_simp
    <;> ring
  have heq := centeredGowers_one_eq W I
  change SpWeightSpec.centeredGowers W 1 y ell = z^2 at heq
  rw [show (ShortInterval.mk y ell) = I by rfl, hdecomp, heq]
  have hzn : ((n / ell) * z)^2 ≤ 4 * z^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (show (n / ell)^2 ≤ 4 from (pow_le_pow_left₀ (div_nonneg hn hep.le) hnell 2).trans_eq
        (by norm_num)) (sq_nonneg _)
  have hdiff' : ((n - ell) / ell)^2 ≤ 1 / ell^2 := by
    rw [div_pow, ← sq_abs (n - ell)]
    exact div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
  calc
    _ ≤ 2 * ((n / ell) * z)^2 + 2 * ((n - ell) / ell)^2 := by
      nlinarith only [sq_nonneg ((n / ell) * z - (n - ell) / ell)]
    _ ≤ 2 * (4 * z^2) + 2 * (1 / ell^2) := by gcongr
    _ = _ := by ring

private theorem terminalWeight_nonneg {X P : ℝ} {ν : ℕ → ℝ} {s : ℕ}
    {b B : ℝ} {second : Option (ℝ × ℝ)}
    (hν : IsProbabilityWeight (dyadicPrimeBand P) ν) :
    ∀ n, 0 ≤ intervalWeight (terminalWeight X P ν s b B second) n := by
  have hband (b₁ B₁ : ℝ) (n : ℕ) : 0 ≤ logPrimeBandWeight X b₁ B₁ n := by
    unfold logPrimeBandWeight bandWeight harmonicMass
    positivity
  have hinit n : 0 ≤ initialWeight P ν s n := by
    unfold initialWeight primeDrawWeight weightedAverage
    apply Finset.sum_nonneg
    intro ps hp
    simp only [smul_eq_mul]
    apply mul_nonneg (Finset.prod_nonneg (fun i _ => hν.1 _ (Fintype.mem_piFinset.mp hp i)))
    split_ifs <;> positivity
  intro n
  unfold intervalWeight
  split_ifs with hn
  · unfold terminalWeight intermediateWeight
    cases second with
    | none => exact mul_nonneg (hinit _) (hband _ _ _)
    | some x => exact mul_nonneg (mul_nonneg (hinit _) (hband _ _ _)) (hband _ _ _)
  · exact le_rfl

private theorem terminalWeight_eq_subproduct (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ)
    (b B : ℝ) (second : Option (ℝ × ℝ)) :
    SpWeightSpec.subproduct Finset.univ X P ν s b B second = terminalWeight X P ν s b B second := by
  funext n
  cases second <;> simp [SpWeightSpec.subproduct, Fin.prod_univ_three, SpWeightSpec.weightFactor,
    terminalWeight, intermediateWeight, mul_right_comm]

open SpScaleSpec (L tStar spectralEnvelope)

private theorem logPower_le_self (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, L x ^ K ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop K one_pos).def (c := 1) one_pos
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with x hx hl hx₁
  simpa [L, Real.norm_eq_abs, Real.rpow_nonneg (zero_le_one.trans hl), abs_of_nonneg,
    hx₁.trans' zero_le_one] using hx

private theorem spectral_sq_le_logPower (C e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, spectralEnvelope C x ^ 2 ≤ L x ^ e := by
  have ht : Tendsto tStar atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hd := (isLittleO_rpow_exp_atTop C).def (half_pos he)
  filter_upwards [ht.eventually hd, ht.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with x hx htx hl
  have hlog : 0 < Real.log (L x) := Real.log_pos hl
  have ht' : Real.exp (tStar x) = Real.log (L x) := Real.exp_log hlog
  have hh : tStar x ^ C ≤ e / 2 * Real.log (L x) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans htx) _),
      abs_of_pos (Real.exp_pos _), ht', abs_of_pos hlog] using hx
  unfold spectralEnvelope
  rw [← Real.exp_nat_mul, ← Real.exp_log (Real.rpow_pos_of_pos (show 0 < L x from zero_lt_one.trans hl) e),
    Real.log_rpow (show 0 < L x from zero_lt_one.trans hl), Real.exp_le_exp]
  change (2 : ℝ) * tStar x ^ C ≤ e * Real.log (L x)
  calc
    _ ≤ 2 * (e / 2 * Real.log (L x)) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

private theorem scaled_long_interval {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    (hX : Tendsto X l atTop) (hY : SpScaleSpec.IsLogarithmicScale l X Y)
    {U : ℝ} (hU : 0 < U) :
    SpWeightSpec.IsLongInterval l X (fun i => ⟨0, U * Y i⟩) := by
  obtain ⟨K, hK, hYK⟩ := hY
  refine ⟨⟨K + 1, by linarith, ?_⟩, Eventually.of_forall (fun _ => le_rfl)⟩
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  filter_upwards [hYK, hL.eventually_ge_atTop (max 1 (max U U⁻¹))] with i hi hl
  have h1 : 1 ≤ L (X i) := (le_max_left _ _).trans hl
  have hp : 0 < L (X i) := zero_lt_one.trans_le h1
  change L (X i) ^ (-K) ≤ Y i / X i ∧ Y i / X i ≤ L (X i) ^ K at hi
  change L (X i) ^ (-(K + 1)) ≤ (U * Y i) / X i ∧ _ ≤ L (X i) ^ (K + 1)
  rw [mul_div_assoc]
  constructor
  · rw [show -(K + 1) = -1 + -K by ring, Real.rpow_add hp, Real.rpow_neg_one]
    have hInv : (L (X i))⁻¹ ≤ U :=
      (inv_le_comm₀ hp hU).mpr ((le_max_right U U⁻¹).trans ((le_max_right _ _).trans hl))
    exact (mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hp.le _)).trans
      (mul_le_mul_of_nonneg_left hi.1 hU.le)
  · rw [Real.rpow_add hp, Real.rpow_one, mul_comm (L (X i) ^ K)]
    exact mul_le_mul ((le_max_left U U⁻¹).trans ((le_max_right _ _).trans hl)) hi.2
      ((Real.rpow_pos_of_pos hp _).le.trans hi.1) hp.le

private theorem scale_short_bounds {ι : Type*} {l : Filter ι} {X Y h : ι → ℝ} {B : ℝ}
    (hB : 1 < B) (hsc : IsTerminalScale l B X Y h)
    {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ v : ℝ, 1 ≤ v ∧ ∀ᶠ i in l, 0 < Y i ∧ 0 < h i ∧ h i ≤ Y i ∧
      L (X i) ≤ a * h i ∧ b * h i ≤ L (X i) ^ v := by
  obtain ⟨hX, ⟨K, hK, hYK⟩, C, hC, hH⟩ := hsc
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hYK, hH, hX.eventually_gt_atTop 0,
    hL.eventually_ge_atTop (max 1 (max a⁻¹ b)), hX.eventually (logPower_le_self (C + K))]
    with i hi hhi hx hL' hXK
  let L₀ := L (X i)
  have h1 : 1 ≤ L₀ := (le_max_left _ _).trans hL'
  have hp : 0 < L₀ := zero_lt_one.trans_le h1
  have hy := (le_div_iff₀ hx).mp hi.1
  have h2 : L₀ ^ (2 : ℕ) ≤ h i := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)).trans hhi.1
  have hA : a⁻¹ ≤ L₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have hA' : 1 ≤ a * L₀ := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ ha).mp hA
  refine ⟨(mul_pos (Real.rpow_pos_of_pos hp _) hx).trans_le hy,
    (Real.rpow_pos_of_pos hp _).trans_le hhi.1, ?_, ?_, ?_⟩
  · refine hhi.2.trans (?_ : L₀ ^ C ≤ Y i)
    rw [Real.rpow_add hp] at hXK
    rw [Real.rpow_neg hp.le] at hy
    refine le_trans ?_ hy
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp K)).2 (by rwa [mul_comm])
  · have hle := mul_le_mul_of_nonneg_right hA' hp.le
    exact (by simpa [pow_two, mul_assoc] using hle : L₀ ≤ a * L₀^2).trans
      (mul_le_mul_of_nonneg_left h2 ha.le)
  · rw [Real.rpow_add hp, Real.rpow_one, mul_comm (L₀ ^ C)]
    exact mul_le_mul ((le_max_right _ _).trans ((le_max_right _ _).trans hL')) hhi.2
      ((Real.rpow_pos_of_pos hp _).le.trans hhi.1) hp.le

private theorem centeredGowers_one_integrable (W : ℕ → ℝ) {ell a b : ℝ} :
    IntegrableOn (fun y => SpWeightSpec.centeredGowers W 1 y ell) (Icc a b) := by
  let f : Finset ℤ → ℝ := fun T => ((∑ n ∈ T, (intervalWeight W n - 1)) / T.card)^2
  have h (y : ℝ) : SpWeightSpec.centeredGowers W 1 y ell =
      f (ShortInterval.mk y ell).integers := centeredGowers_one_eq W ⟨y, ell⟩
  simp_rw [h]
  have hm : Measurable f := measurable_of_countable f
  let T := (ShortInterval.mk a (b + ell - a)).integers
  let M := ∑ n ∈ T, ‖intervalWeight W n - 1‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine IntegrableOn.of_bound (C := M^2) measure_Icc_lt_top
    (hm.comp (measurable_window_integers ell)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [] with y hy
  let S := (ShortInterval.mk y ell).integers
  have hs : S ⊆ T := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := (mem_integer_window _ _).mp hn
    exact (mem_integer_window _ _).mpr ⟨by dsimp [T] at *; linarith [hy.1],
      by dsimp [T] at *; linarith [hy.2]⟩
  change ‖f S‖ ≤ _
  have hh : ‖∑ n ∈ S, (intervalWeight W n - 1)‖ ≤ M :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ => norm_nonneg _)
  change ‖((∑ n ∈ S, (intervalWeight W n - 1)) / (S.card : ℝ))^2‖ ≤ M^2
  rw [norm_pow, norm_div, Real.norm_natCast]
  apply pow_le_pow_left₀ (by positivity) _ 2
  by_cases h₀ : S.card = 0
  · simp [h₀, hM]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h₀ : (0 : ℝ) < S.card)).2
    exact hh.trans (le_mul_of_one_le_right hM (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀))

private theorem mass_error_integral_le (W : ℕ → ℝ) (hw : ∀ n, 0 ≤ intervalWeight W n)
    {ell lo hi Y U E : ℝ} (hY : 0 < Y) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hU : hi ≤ U) (hEll : 1 ≤ ell)
    (hG : SpWeightSpec.gowersLocationMean ⟨0, U * Y⟩ ell W 1 ≤ E) :
    (∫ y in Icc (lo * Y) (hi * Y), (mass (intervalWeight W) ⟨y, ell⟩ - 1)^2) ≤
      (8 * E + 2 / ell^2) * (U * Y) := by
  let K := Icc (lo * Y) (hi * Y)
  let g := fun y => SpWeightSpec.centeredGowers W 1 y ell
  have hg₀ y : 0 ≤ g y := by dsimp [g]; rw [centeredGowers_one_eq W ⟨y, ell⟩]; positivity
  have hgK : IntegrableOn g K := centeredGowers_one_integrable W
  have hconst : IntegrableOn (fun _ : ℝ => 2 / ell^2) K :=
    integrableOn_const measure_Icc_lt_top.ne
  have hsub : K ⊆ Icc 0 (U * Y) := by
    intro y hy
    exact ⟨(mul_pos hlo hY).le.trans hy.1, hy.2.trans (mul_le_mul_of_nonneg_right hU hY.le)⟩
  have hUY : 0 < U * Y := mul_pos (hlo.trans_le (hhi.trans hU)) hY
  have hG' : (∫ y in Icc 0 (U * Y), g y) ≤ E * (U * Y) := by
    unfold SpWeightSpec.gowersLocationMean at hG
    simp only [zero_add] at hG
    rw [intervalIntegral.integral_of_le hUY.le, ← integral_Icc_eq_integral_Ioc] at hG
    exact (div_le_iff₀ hUY).mp hG
  let f : ℝ → ℝ := (fun y : ℝ => 8 * g y) + (fun _ : ℝ => 2 / ell^2)
  have hfi : IntegrableOn f K := (hgK.const_mul 8).add hconst
  calc
    _ ≤ ∫ y in K, f y :=
      setIntegral_mono_on (mass_error_integrable ell _ _ _ (by linarith) hw)
        hfi measurableSet_Icc (fun y _ => mass_error_le W hEll)
    _ = 8 * (∫ y in K, g y) + volume.real K * (2 / ell^2) := by
      dsimp only [f]
      rw [integral_add' (hgK.const_mul 8) hconst, integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ 8 * (E * (U * Y)) + U * Y * (2 / ell^2) := by
      have hKg := (setIntegral_mono_set (s := K) (centeredGowers_one_integrable W)
        (Eventually.of_forall hg₀) (Eventually.of_forall (fun _ hx => hsub hx))).trans hG'
      have hKm : volume.real K ≤ U * Y := by
        rw [Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_right hhi hY.le)]
        have := mul_le_mul_of_nonneg_right hU hY.le
        linarith [mul_pos hlo hY]
      gcongr
    _ = _ := by ring

private theorem terminalAtom_of_nilsequence {D k r : ℕ} {Q : ℝ} {I : ShortInterval}
    {f : IntegerSequence} (hQ : 1 ≤ Q) (hI : 0 < I.length)
    (hf : IsTerminalNilsequence.{u,v} D k r Q f) :
    IsTerminalAtom.{u,v} D k r Q I f := by
  refine ⟨hI, fun _ => 1, fun _ => 1, f, ?_, ?_, hf, ?_⟩
  · refine ⟨fun _ _ => by simp, 0, LipschitzWith.const _ |>.lipschitzOnWith, ?_⟩
    simp only [norm_one, NNReal.coe_zero, add_zero]
    exact ciSup_le (fun _ => hQ)
  · exact ⟨fun _ => by simp, 1, by omega, by simpa using hQ, fun _ => rfl⟩
  · intro n _
    simp [terminalAtomValue]

private theorem terminalNilsequence_mono {D k r : ℕ} {Q Q' : ℝ} {f : IntegerSequence}
    (h : Q ≤ Q') (hf : IsTerminalNilsequence.{u,v} D k r Q f) :
    IsTerminalNilsequence.{u,v} D k r Q' f := by
  unfold IsTerminalNilsequence at *
  split_ifs at hf ⊢
  · obtain ⟨z, hz, hzQ, he⟩ := hf
    exact ⟨z, hz, hzQ.trans h, he⟩
  · obtain ⟨hr, N, M, basis, g, F, hM, hb, hg, hF, hLip, hnorm, he⟩ := hf
    refine ⟨hr, N, M, basis, g, F, hM, ?_, hg, hF, hLip.trans h, hnorm, he⟩
    intro i j l
    obtain ⟨q, hq, hq'⟩ := hb i j l
    exact ⟨q, hq, hq'.trans h⟩

private theorem mass_error_eventually {ι : Type*} {l : Filter ι}
    {X Y h : ι → ℝ} {W : ι → ℕ → ℝ} {a b lo hi U C R c M : ℝ}
    (hX : Tendsto X l atTop) (hlo : 0 < lo) (hhi : lo ≤ hi) (hU : hi ≤ U)
    (hR : 0 < R) (hc : 0 < c) (hM : 0 < M)
    (hw : ∀ᶠ i in l, ∀ n, 0 ≤ intervalWeight (W i) n)
    (hY : ∀ᶠ i in l, 0 < Y i)
    (hLower : ∀ᶠ i in l, L (X i) ≤ a * h i)
    (hG : ∀ᶠ i in l, ∀ ell ∈ Icc (a * h i) (b * h i),
      SpWeightSpec.gowersLocationMean ⟨0, U * Y i⟩ ell (W i) 1 ≤ M * L (X i) ^ (-c)) :
    ∀ᶠ i in l, ∀ ell ∈ Icc (a * h i) (b * h i),
      (∫ y in Icc (lo * Y i) (hi * Y i), (mass (intervalWeight (W i)) ⟨y, ell⟩ - 1)^2) ≤
        lo * ((spectralEnvelope C (X i))⁻¹)^2 * Y i / (8 * R) := by
  let d := min c 2
  let K := (8 * M + 2) * U * (8 * R) / lo
  have hd : 0 < d := lt_min hc (by norm_num)
  have hU' : 0 < U := hlo.trans_le (hhi.trans hU)
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hT : Tendsto (fun i => K * L (X i) ^ (-(d / 2))) l (𝓝 (0 : ℝ)) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos hd)).comp hL).const_mul K
  filter_upwards [hX.eventually (spectral_sq_le_logPower C (d / 2) (half_pos hd)),
    hL.eventually_ge_atTop 1, hT.eventually (eventually_le_nhds zero_lt_one), hw, hY, hLower, hG]
    with i hQ hLi hK hwi hYi hLoweri hGi ell hell
  let L₀ := L (X i)
  let Q := spectralEnvelope C (X i)
  have hQp : 0 < Q := Real.exp_pos _
  have hLp : 0 < L₀ := zero_lt_one.trans_le hLi
  have hEll : 1 ≤ ell := hLi.trans (hLoweri.trans hell.1)
  have hdecay : L₀ ^ (-c) ≤ L₀ ^ (-d) :=
    Real.rpow_le_rpow_of_exponent_le hLi (neg_le_neg (min_le_left _ _))
  have hlen : 2 / ell^2 ≤ 2 * L₀ ^ (-d) := by
    have hPow : L₀^2 ≤ ell^2 := pow_le_pow_left₀ hLp.le (hLoweri.trans hell.1) 2
    calc
      _ ≤ 2 / L₀^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hPow
      _ = 2 * L₀ ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hLp.le]; norm_num [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hLi (neg_le_neg (min_le_right c 2))) (by norm_num)
  have hbnd : (8 * (M * L₀ ^ (-c)) + 2 / ell ^ 2) * (U * Y i) ≤
      ((8 * M + 2) * U * Y i) * L₀ ^ (-d) := by
    calc
      _ ≤ (8 * (M * L₀ ^ (-d)) + 2 * L₀ ^ (-d)) * (U * Y i) := by gcongr
      _ = _ := by ring
  have hcomp : Q^2 * L₀ ^ (-d) ≤ L₀ ^ (-(d / 2)) := by
    calc
      _ ≤ L₀ ^ (d / 2) * L₀ ^ (-d) :=
        mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hLp.le _)
      _ = _ := by rw [← Real.rpow_add hLp, show d / 2 + -d = -(d / 2) by ring]
  have hK' : K * (Q^2 * L₀ ^ (-d)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hcomp (by dsimp [K]; positivity)).trans hK
  refine (mass_error_integral_le (W i) hwi hYi hlo hhi hU hEll (hGi ell hell)).trans
    (hbnd.trans ?_)
  change ((8 * M + 2) * U * Y i) * L₀ ^ (-d) ≤
    lo * Q⁻¹ ^ 2 * Y i / (8 * R)
  have hden : 0 < (8 * R) * Q^2 := by positivity
  have hbase := (mul_le_mul_of_nonneg_right hK' (mul_nonneg hlo.le hYi.le))
  rw [show K * (Q^2 * L₀ ^ (-d)) * (lo * Y i) =
    (((8 * M + 2) * U * Y i) * L₀ ^ (-d)) * ((8 * R) * Q^2) by
    dsimp [K]; field_simp <;> ring, one_mul] at hbase
  calc
    _ ≤ lo * Y i / ((8 * R) * Q^2) := (le_div_iff₀ hden).mpr hbase
    _ = _ := by field_simp <;> ring

set_option maxHeartbeats 1500000 in
private theorem biasedLists_of_estimates.{w} (hLong : SpWeightSpec.longMeanStatement.{w})
    (hLocal : SpWeightSpec.localGowersStatement.{w})
    (hInitial : SpTestsSpec.initialTestsStatement.{u,v})
    (hZero : SpTestsSpec.zeroDimensionStatement.{u,v}) (hLoss : SpTestsSpec.spectralLossStatement) :
    biasedListsStatement.{u,v,w} := by
  classical
  intro ι l D k r hD hk hr N M basis F hF X Y h P ν a b B s second hdata hscale ρ hρ
    prop lo hi C hlo hhi hC W hbias
  let a₀ := min lo 1
  let b₀ := max hi 1
  let U := hi + b₀ + 1
  let R := 8 * U * (b₀ - a₀) / (lo * a₀) + 1
  let J : ι → ShortInterval := fun i => ⟨0, U * Y i⟩
  have ha₀ : 0 < a₀ := lt_min hlo zero_lt_one
  have hb₀ : 1 ≤ b₀ := le_max_right _ _
  have hab : a₀ ≤ b₀ := (min_le_right _ _).trans hb₀
  have hU : hi ≤ U := by dsimp [U]; linarith
  have hUp : 0 < U := hlo.trans_le (hhi.trans hU)
  have hR : 0 < R := by dsimp [R]; positivity
  have hX := hscale.1
  have hJ : SpWeightSpec.IsLongInterval l X J := scaled_long_interval hX hscale.2.1 hUp
  obtain ⟨v, hv, hsc⟩ := scale_short_bounds (hdata.2.2.1.trans hdata.2.2.2.1) hscale ha₀ hb₀
  obtain ⟨c, E, hc, hE, hG⟩ := hLocal l X P ν a b B s second J hX hdata hJ 1 (by omega)
    1 v one_pos hv
  have hG' : ∀ᶠ i in l, ∀ ell ∈ Icc (a₀ * h i) (b₀ * h i),
      SpWeightSpec.gowersLocationMean (J i) ell (W i) 1 ≤ E * L (X i) ^ (-c) := by
    filter_upwards [hsc, hG] with i hi hGi ell hell
    exact (hGi ell (by simpa using hi.2.2.2.1.trans hell.1) (hell.2.trans hi.2.2.2.2)).1
  have hw : ∀ᶠ i in l, ∀ n, 0 ≤ intervalWeight (W i) n := by
    filter_upwards [hdata.2.2.2.2.2.2.1] with i hi
    exact terminalWeight_nonneg hi.2.2
  have hlong := hLong l X P ν a b B s second J hX hdata hJ Finset.univ (1 / 2) (by norm_num)
  obtain ⟨K, hKp, hK⟩ := hlong.exists_pos
  have hdec : Tendsto (fun i => K * (X i) ^ (-(1 / 2 : ℝ))) l (𝓝 (0 : ℝ)) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hX).const_mul K
  have hlong' : ∀ᶠ i in l, (∑ n ∈ (J i).integers, intervalWeight (W i) n) ≤ 2 * (U * Y i) := by
    filter_upwards [hK.bound, hdec.eventually (eventually_le_nhds zero_lt_one), hsc,
      hX.eventually_gt_atTop 0] with i hi hdi hsi hxi
    have hdi' : |SpWeightSpec.weightMoment (J i) (W i) 1 - 1| ≤ 1 := by
      have hz := hi
      change ‖SpWeightSpec.weightMoment (J i)
        (SpWeightSpec.subproduct Finset.univ (X i) (P i) (ν i) s b B second) 1 - 1‖ ≤
        K * ‖X i ^ (-1 + 1 / 2 : ℝ)‖ at hz
      rw [show (-1 + 1 / 2 : ℝ) = -(1 / 2) by norm_num, terminalWeight_eq_subproduct,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxi.le _)] at hz
      exact (show
        |SpWeightSpec.weightMoment (J i) (W i) 1 - 1| ≤ K * (X i) ^ (-(1 / 2 : ℝ)) from hz).trans hdi
    have hm : SpWeightSpec.weightMoment (J i) (W i) 1 ≤ 2 := by
      linarith [(abs_le.mp hdi').2]
    simpa [SpWeightSpec.weightMoment, J] using
      (div_le_iff₀ (mul_pos hUp hsi.1)).mp (by simpa [SpWeightSpec.weightMoment, J] using hm :
      (∑ n ∈ (J i).integers, intervalWeight (W i) n) / (U * Y i) ≤ 2)
  have hErr := mass_error_eventually (C := C) hX hlo hhi hU hR hc hE hw
    (hsc.mono fun _ hi => hi.1) (hsc.mono fun _ hi => hi.2.2.2.1) hG'
  obtain ⟨Qbase, hbase, hNil⟩ : ∃ Qbase : ℝ, 2 ≤ Qbase ∧ ∀ g : M.AdaptedPolynomial,
      IsTerminalNilsequence.{u,v} D k r Qbase (nilsequence F g) := by
    by_cases hz : r = 0
    · subst r
      refine ⟨2, le_rfl, ?_⟩
      intro g
      simp only [IsTerminalNilsequence, if_pos rfl]
      refine ⟨F (QuotientGroup.mk (1 : N.G)), hF.2.2 _, (hF.2.2 _).trans (by norm_num), ?_⟩
      exact hZero N k M ⟨basis⟩ (fun n => FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)) F
    · exact hInitial D k r hk (Nat.pos_of_ne_zero hz) hr N M basis F hF.2.1 hF.2.2
  let K' := max (64 * R * b₀ / lo) (max (4 * (1 + hi - lo) / lo) Qbase)
  have hKbase : Qbase ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  have ht : Tendsto tStar atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hQ : Tendsto (spectralEnvelope C) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hC).comp ht)
  refine ⟨C + 1, by linarith, lo, hi, a₀, b₀, ?_⟩
  filter_upwards [hsc, hρ, hw, hbias, hlong', hErr, hX.eventually (hLoss 2 C hC),
    hX.eventually (hQ.eventually_ge_atTop K')] with i hsi hρi hwi hbi hMi hEi hLi hQi
  let Q := spectralEnvelope C (X i)
  let Q' := spectralEnvelope (C + 1) (X i)
  let δ := Q⁻¹
  have hQp : 0 < Q := by dsimp [Q, spectralEnvelope]; positivity
  have hδ : 0 < δ := inv_pos.mpr hQp
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hLi.1])
  have hQ' : K' * Q^2 ≤ Q' := by
    refine le_trans (mul_le_mul_of_nonneg_right hQi (sq_nonneg Q)) (le_trans ?_ hLi.2)
    nlinarith [mul_nonneg hQp.le (sq_nonneg Q)]
  have hbase' : Qbase ≤ Q' := by
    exact hKbase.trans ((le_mul_of_one_le_right (by linarith [hbase, hKbase])
      (one_le_pow₀ (by linarith [hLi.1] : 1 ≤ Q))).trans hQ')
  have hQp' : 0 < Q' := by dsimp [Q', spectralEnvelope]; positivity
  obtain ⟨ell, m, y, hell, hcount, hsep, H⟩ :=
    select_windows hF hwi hρi prop hsi.1 hsi.2.1 hsi.2.2.1 hlo hhi hδ hδ₁ hbi hMi hEi
  let I := fun j : Fin m => ShortInterval.mk (y j) ell
  choose g hg using fun j => (H j).2.2
  refine ⟨ell, m, I, fun j => nilsequence F (g j), hsi.2.1, hsi.1, hQp', hlo,
    hhi, ha₀, hell.1, hell.2, ?_, hsep, ?_⟩
  · refine le_trans ?_ hcount
    have hconst : 64 * R * b₀ / lo ≤ K' := le_max_left _ _
    have hQ'' : (64 * R * b₀ / lo) * Q^2 ≤ Q' :=
      (mul_le_mul_of_nonneg_right hconst (sq_nonneg Q)).trans hQ'
    have hellp : 0 < ell := (mul_pos ha₀ hsi.2.1).trans_le hell.1
    apply (div_le_div_iff₀ hQp' (show 0 < 64 * R * ell by positivity)).2
    have hprod : 64 * R * ell ≤ lo * δ^2 * h i * Q' := by
      calc
        _ ≤ 64 * R * (b₀ * h i) := mul_le_mul_of_nonneg_left hell.2 (by positivity)
        _ = lo * δ^2 * h i * ((64 * R * b₀ / lo) * Q^2) := by
          dsimp [δ]
          field_simp
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ'' (by have := hsi.2.1; positivity)
    calc
      _ ≤ (Y i / h i) * (lo * δ^2 * h i * Q') :=
        mul_le_mul_of_nonneg_left hprod (div_nonneg hsi.1.le hsi.2.1.le)
      _ = _ := by field_simp [hsi.2.1.ne'] <;> ring
  · intro j
    have hellp : 0 < ell := (mul_pos ha₀ hsi.2.1).trans_le hell.1
    refine ⟨(H j).1.1, (H j).1.2, rfl,
      ⟨r, terminalAtom_of_nilsequence (by linarith [hbase, hbase']) hellp
        (terminalNilsequence_mono hbase' (hNil (g j)))⟩, ?_, ?_⟩
    · rw [intervalAverage_one_re]
      exact (H j).2.1
    · refine le_trans ?_ (hg j)
      have hk' : 4 * (1 + hi - lo) / lo ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
      have hQsmall : (4 * (1 + hi - lo) / lo) * Q ≤ Q' := by
        refine le_trans (mul_le_mul_of_nonneg_right hk' hQp.le) (le_trans ?_ hQ')
        have h0 : 1 ≤ Q := by linarith [hLi.1]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ h0 (by norm_num)) (by linarith [hKbase])
      apply (inv_le_iff_one_le_mul₀ hQp').2
      have hf' : 0 < 4 * (1 + hi - lo) := by linarith
      change 1 ≤ (lo * δ / (4 * (1 + hi - lo))) * Q'
      rw [div_mul_eq_mul_div, le_div_iff₀ hf', one_mul]
      calc
        _ = lo * δ * ((4 * (1 + hi - lo) / lo) * Q) := by dsimp [δ]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hQsmall (by positivity)

/-- The weighted lower bound on the moving atom hull yields a common-length list
of biased windows, with an increased fixed spectral exponent. -/
theorem biasedLists.{w} : biasedListsStatement.{u,v,w} :=
  biasedLists_of_estimates SpWeight.longMean SpWeight.localGowers SpTests.initialTests
    SpTests.zeroDimension SpTests.spectralLoss

end

end LocalUniformity.Loc8
