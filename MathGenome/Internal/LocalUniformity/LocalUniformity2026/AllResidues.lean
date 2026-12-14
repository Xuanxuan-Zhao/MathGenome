import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AllResidues
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DenseBoxes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Concatenation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultI
import Mathlib.Data.Int.GCD
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ResultI
open Filter
open scoped BigOperators Finset

namespace LocalUniformity.AllResidues

noncomputable section

open DenseBoxesSpec
open CubeSpec (DirectionDraw)
open private corners_reindex derivative derivative_mul derivative_star derivative_translate
  derivative_sum_unit finSumUnitEquiv finSumUnit_left finSumUnit_right
  corners derivative_origin norm_corners_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Concatenation
open private cornerProduct_eq_zero_of_corner from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem corner_snoc {k : ℕ} (f : IntegerSequence) (v : Fin k → ℤ) (x y : ℤ) :
    CubeSpec.cornerProduct (fun _ => f) x (Fin.snoc (α := fun _ => ℤ) v (y-x)) =
      CubeSpec.cornerProduct (fun _ => f) x v *
        conjugate (CubeSpec.cornerProduct (fun _ => f) y v) := by
  let e := finSumUnitEquiv k
  change derivative (Fin.snoc (α := fun _ => ℤ) v (y-x)) f x = derivative v f x * star (derivative v f y)
  have he := corners_reindex e (fun _ => f) (Fin.snoc (α := fun _ => ℤ) v (y-x)) x
  change derivative (fun i => Fin.snoc (α := fun _ => ℤ) v (y-x) (e i)) f x = derivative (Fin.snoc v (y-x)) f x at he
  rw [← he]
  have hx : (fun i => Fin.snoc (α := fun _ => ℤ) v (y-x) (e i)) = Sum.elim v (fun _ : Unit => y-x) := by
    funext i
    cases i with
    | inl j => simp [e, finSumUnit_left]
    | inr j => simp [e, finSumUnit_right]
  rw [hx, derivative_sum_unit]
  change derivative (f := fun n => f n * star (f (n + (y-x)))) v x = _
  rw [derivative_mul, derivative_star, derivative_translate]
  rw [show x + (y-x) = y by omega]

private theorem sample_mem_bounds {N : ℕ} {n : ℤ} :
    n ∈ (sample N).integers ↔ 0 < n ∧ n ≤ (N : ℤ) := by
  simp [sample, ShortInterval.integers]

private def sampleShifts (k N : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

private def baseSum {k : ℕ} (N : ℕ) (f : IntegerSequence) (v : Fin k → ℤ) : ℂ :=
  ∑ x ∈ (sample N).integers, CubeSpec.cornerProduct (fun _ => f) x v

/-- The squared base sums over all admissible shifts are exactly the
unnormalized interval cube count with the function at each vertex. -/
private theorem sum_squared_bases {k N : ℕ} (f : IntegerSequence)
    (hf : ∀ n ∉ (sample N).integers, f n = 0) :
    (∑ v ∈ sampleShifts k N, ‖baseSum N f v‖ ^ 2 : ℝ) =
      (∑ c ∈ CubeSpec.intervalCubes (k+1) (sample N),
        CubeSpec.cornerProduct (fun _ => f) c.1 c.2).re := by
  classical
  let I := (sample N).integers
  let S := sampleShifts k N ×ˢ (I ×ˢ I)
  let e (t : (Fin k → ℤ) × (ℤ × ℤ)) : ℤ × (Fin (k+1) → ℤ) :=
    (t.2.1, Fin.snoc t.1 (t.2.2 - t.2.1))
  have he : Function.Injective e := by
    rintro ⟨v,x,y⟩ ⟨w,z,u⟩ h
    have hx := congrArg Prod.fst h
    change x = z at hx
    subst z
    have hw := congrArg Prod.snd h
    change Fin.snoc (α := fun _ => ℤ) v (y-x) = Fin.snoc (α := fun _ => ℤ) w (u-x) at hw
    have huv := congrFun hw (Fin.last k)
    have hvw (j : Fin k) := congrFun hw j.castSucc
    simp only [Fin.snoc_last] at huv
    simp only [Fin.snoc_castSucc] at hvw
    rw [funext hvw, (sub_left_inj.mp huv)]
  have hsub : CubeSpec.intervalCubes (k+1) (sample N) ⊆ S.image e := by
    intro c hc
    have hall := Cube.mem_intervalCubes.mp hc
    let v : Fin k → ℤ := fun j => c.2 j.castSucc
    let y := c.1 + c.2 (Fin.last k)
    have hx : c.1 ∈ I := by simpa [I] using hall ∅
    have hy : y ∈ I := by simpa [I, y] using hall {Fin.last k}
    have hmem : (v,c.1,y) ∈ S := by
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hx, hy⟩⟩
      apply Fintype.mem_piFinset.mpr
      intro j
      have hxy : c.1 + c.2 j.castSucc ∈ I := by simpa [I] using hall {j.castSucc}
      have hx' := sample_mem_bounds.mp hx
      have hxy' := sample_mem_bounds.mp hxy
      simp only [Finset.mem_Icc, v]
      omega
    refine Finset.mem_image.mpr ⟨(v,c.1,y), hmem, Prod.ext rfl ?_⟩
    change Fin.snoc (α := fun _ => ℤ) v (y-c.1) = c.2
    funext i
    induction i using Fin.lastCases with
    | last => simp [y]
    | cast j => simp [v]
  let F (c : ℤ × (Fin (k+1) → ℤ)) := CubeSpec.cornerProduct (fun _ => f) c.1 c.2
  have hsum : ∑ c ∈ CubeSpec.intervalCubes (k+1) (sample N), F c = ∑ t ∈ S, F (e t) := by
    rw [← Finset.sum_image he.injOn]
    refine Finset.sum_subset hsub (fun c _ hc => ?_)
    rw [Cube.mem_intervalCubes] at hc
    push Not at hc
    obtain ⟨ω, hω⟩ := hc
    exact cornerProduct_eq_zero_of_corner _ _ _ ω (hf _ hω)
  have hpoint (v : Fin k → ℤ) :
      ((‖baseSum N f v‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ I, ∑ y ∈ I, F (e (v,x,y)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    unfold baseSum
    change (∑ x ∈ I, CubeSpec.cornerProduct (fun _ => f) x v) *
      (starRingEnd ℂ) (∑ y ∈ I, CubeSpec.cornerProduct (fun _ => f) y v) = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (corner_snoc f v x y).symm
  have H : ((∑ v ∈ sampleShifts k N, ‖baseSum N f v‖ ^ 2 : ℝ) : ℂ) =
      ∑ c ∈ CubeSpec.intervalCubes (k+1) (sample N), F c := by
    rw [Complex.ofReal_sum, hsum]
    dsimp only [S]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_product]
    exact hpoint v
  exact_mod_cast congrArg Complex.re H
/-- A progression fiber has at most one point in each block of length
the reduced absolute second coefficient. -/
private theorem linear_fiber_card (c c' v : ℤ) (hc : c ≠ 0) (hc' : c' ≠ 0) (L : ℕ) :
    (((initialSegment L) ×ˢ (initialSegment L)).filter
      (fun ab => c * (ab.1 : ℤ) - c' * (ab.2 : ℤ) = v)).card ≤
      L / (c'.natAbs / Int.gcd c c') + 1 := by
  classical
  let g := Int.gcd c c'
  let d := c'.natAbs / g
  have hg : 0 < g := Nat.pos_of_ne_zero (by intro hz; exact hc ((Int.gcd_eq_zero_iff.mp hz).1))
  have hgd : g ∣ c'.natAbs := Int.natAbs_dvd_natAbs.mpr (by simpa [g] using Int.gcd_dvd_right c c')
  have hdg : d * g = c'.natAbs := Nat.div_mul_cancel hgd
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := Nat.eq_zero_of_le_zero h
    exact hc' (Int.natAbs_eq_zero.mp (by simpa [this] using hdg.symm))
  let S := ((initialSegment L) ×ˢ (initialSegment L)).filter
    (fun ab => c * (ab.1 : ℤ) - c' * (ab.2 : ℤ) = v)
  have hmem (ab : ℕ × ℕ) (h : ab ∈ S) :
      ab.1 ≤ L ∧ c * (ab.1 : ℤ) - c' * (ab.2 : ℤ) = v := by
    have h' := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp h'.1).1).2, h'.2⟩
  refine (Finset.card_le_card_of_injOn (s := S) (t := Finset.range (L / d + 1))
    (fun ab => ab.1 / d) ?_ ?_).trans_eq (Finset.card_range _)
  · intro ab hab
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hmem ab hab).1))
  · intro x hx y hy hxy
    have hp := (hmem x hx).2
    have hq := (hmem y hy).2
    have hEq : c * ((x.1 : ℤ) - y.1) = c' * ((x.2 : ℤ) - y.2) := by linarith
    have hdvd : c' ∣ (g : ℤ) * ((x.1 : ℤ) - y.1) := by
      refine ⟨Int.gcdA c c' * ((x.2 : ℤ) - y.2) + Int.gcdB c c' * ((x.1 : ℤ) - y.1), ?_⟩
      change (Int.gcd c c' : ℤ) * ((x.1 : ℤ) - y.1) = _
      rw [Int.gcd_eq_gcd_ab]
      linear_combination Int.gcdA c c' * hEq
    have hb : (d : ℤ) ∣ (x.1 : ℤ) - y.1 := by
      apply (Int.mul_dvd_mul_iff_left (a := (g : ℤ)) (by exact_mod_cast hg.ne')).mp
      rw [mul_comm (g : ℤ) (d : ℤ), ← Nat.cast_mul, hdg, Int.natAbs_dvd]
      exact hdvd
    have hxq : (x.1 : ℤ) / d = (y.1 : ℤ) / d := by exact_mod_cast hxy
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    have hm := Int.modEq_iff_dvd.mpr hb
    change (y.1 : ℤ) % d = (x.1 : ℤ) % d at hm
    have ha : (x.1 : ℤ) = y.1 := by
      have h₁ := Int.emod_add_mul_ediv (x.1 : ℤ) (d : ℤ)
      have h₂ := Int.emod_add_mul_ediv (y.1 : ℤ) (d : ℤ)
      rw [hm, ← hxq] at h₂
      omega
    have hz : c' * ((x.2 : ℤ) - y.2) = 0 := by rw [← hEq, ha, sub_self, mul_zero]
    have hz' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc')
    exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hz')

/-- An exceptional set of small product probability can be deleted
from an average of quantities bounded above by the interval length. -/
private theorem exists_good_of_expect {I : Type*} [Fintype I] [Nonempty I]
    {N δ ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (f : I → ℝ)
    (hf : ∀ i, f i ≤ N) (good : I → Prop) [DecidablePred good]
    (hmean : δ * N ≤ 𝔼 i, f i)
    (hbad : (𝔼 i, if good i then (0 : ℝ) else 1) ≤ ε) (hδ : 2 * ε < δ) :
    ∃ i, good i ∧ (δ / 2) * N ≤ f i := by
  by_contra! h
  have hpoint (i : I) : f i ≤ δ / 2 * N + N * (if good i then 0 else 1) := by
    by_cases hi : good i
    · simpa [hi] using (h i hi).le
    · simp only [hi, ite_false, mul_one]
      exact (hf i).trans (by nlinarith)
  have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at he
  nlinarith [mul_le_mul_of_nonneg_left hbad hN.le]

/-- A bound on point masses transfers a uniform draw average to an
unnormalized square sum over the output space. -/
private theorem expect_sq_le_of_fiber_bound {A V : Type*} [Fintype A] [Nonempty A] [DecidableEq V]
    (S : Finset V) (φ : A → V) (F : V → ℝ) (b : ℝ)
    (hzero : ∀ v ∉ S, F v = 0)
    (hb : ∀ v ∈ S, (((Finset.univ.filter fun a => φ a = v).card : ℕ) : ℝ) ≤
      b * (Fintype.card A : ℝ)) :
    (𝔼 a, F (φ a)) ^ 2 ≤ b * ∑ v ∈ S, F v ^ 2 := by
  classical
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A => (1 : ℝ))
    (F ∘ φ)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Function.comp_apply] at hCS
  have he : (∑ a : A, F (φ a) ^ 2) ≤ (Fintype.card A : ℝ) * (b * ∑ v ∈ S, F v ^ 2) := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun a => φ a ∈ S)
      (f := fun a => F (φ a) ^ 2) (by
        intro a _ ha
        by_contra h
        exact ha (by simp [hzero _ h])),
      ← Finset.sum_fiberwise_eq_sum_filter Finset.univ S φ,
      ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    calc
      _ = ((Finset.univ.filter fun a => φ a = v).card : ℝ) * F v ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ ≤ _ := by
        rw [mul_comm (Fintype.card A : ℝ) b]
        exact mul_le_mul_of_nonneg_right (hb v hv) (sq_nonneg _)
  rw [div_pow, div_le_iff₀ (pow_pos hc _)]
  calc
    _ ≤ (Fintype.card A : ℝ) * ∑ a : A, F (φ a) ^ 2 := hCS
    _ ≤ (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) * (b * ∑ v ∈ S, F v ^ 2)) :=
      mul_le_mul_of_nonneg_left he hc.le
    _ = _ := by ring

open private expect_re from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Concatenation

private theorem card_sample (N : ℕ) : (sample N).integers.card = N := by
  simp [sample, ShortInterval.integers, Int.card_Ioc]

private theorem truncate_apply (N : ℕ) (f : IntegerSequence) (n : ℤ) :
    truncate N f n = if n ∈ (sample N).integers then f n else 0 := rfl

private theorem baseSum_zero_of_shift {k N : ℕ} {f : IntegerSequence}
    (hf : ∀ n ∉ (sample N).integers, f n = 0) {v : Fin k → ℤ}
    (hv : v ∉ sampleShifts k N) : baseSum N f v = 0 := by
  classical
  have hh : ∃ j, v j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simpa only [sampleShifts, Fintype.mem_piFinset, not_forall] using hv
  obtain ⟨j, hj⟩ := hh
  unfold baseSum
  apply Finset.sum_eq_zero
  intro x hx
  apply cornerProduct_eq_zero_of_corner _ _ _ {j}
  simp only [Cube.position_singleton]
  apply hf
  rw [sample_mem_bounds] at hx ⊢
  rw [Finset.mem_Icc] at hj
  omega

private theorem box_eq_expect_base {k N : ℕ} (H : Fin k → Multiset ℤ) (g : ℤ →₀ ℂ)
    (hg : ∀ n ∉ (sample N).integers, g n = 0) :
    CubeSpec.integerBox H g =
      𝔼 ab : DirectionDraw H × DirectionDraw H, baseSum N g (CubeSpec.boxShifts H ab.1 ab.2) := by
  classical
  change CubeSpec.integerBoxMixed H (fun _ => g) = _
  rw [Cube.integerBox_eq_sum]
  have hs : g.support ⊆ (sample N).integers := by
    intro n hn
    by_contra h
    exact (Finsupp.mem_support_iff.mp hn) (hg n h)
  let K (n : ℤ) := 𝔼 ab : DirectionDraw H × DirectionDraw H,
    CubeSpec.cornerProduct (fun _ => (g : ℤ → ℂ)) n (CubeSpec.boxShifts H ab.1 ab.2)
  change ∑ n ∈ g.support, K n = _
  calc
    _ = ∑ n ∈ (sample N).integers, K n := by
      refine Finset.sum_subset hs fun n _ hn => ?_
      apply Finset.expect_eq_zero
      intro ab _
      exact cornerProduct_eq_zero_of_corner _ _ _ ∅ (by
        simpa using (Finsupp.notMem_support_iff.mp hn))
    _ = _ := (Finset.expect_sum_comm _ _ _).symm

private theorem intervalCubeMean_re_eq {k N : ℕ} (f : IntegerSequence) :
    (CubeSpec.intervalCubeMean (j := k) (sample N) (fun _ => f)).re =
      (∑ c ∈ CubeSpec.intervalCubes k (sample N),
        CubeSpec.cornerProduct (fun _ => f) c.1 c.2).re /
        ((CubeSpec.intervalCubes k (sample N)).card : ℝ) := by
  unfold CubeSpec.intervalCubeMean finiteAverage
  rw [Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- A positive box value in directions with bounded point masses controls
the normalized Gowers moment one order higher. -/
private theorem gowers_moment_of_box {k N : ℕ} (hN : 0 < N) (H : Fin k → Multiset ℤ)
    (f : IntegerSequence) (b η : ℝ) (hb : 0 ≤ b) (hη : 0 ≤ η)
    [Nonempty (DirectionDraw H × DirectionDraw H)]
    (hm : η * N ≤ (CubeSpec.integerBox H (truncate N f)).re)
    (hfib : ∀ v : Fin k → ℤ,
      ((Finset.univ.filter (fun ab : DirectionDraw H × DirectionDraw H =>
        CubeSpec.boxShifts H ab.1 ab.2 = v)).card : ℝ) ≤
        b * (Fintype.card (DirectionDraw H × DirectionDraw H) : ℝ)) :
    η ^ 2 ≤ b * (N : ℝ) ^ k * (CubeSpec.intervalCubeMean (j := k+1)
      (sample N) (fun _ => f)).re := by
  classical
  let g := truncate N f
  have hzero (x : ℤ) (hx : x ∉ (sample N).integers) : g x = 0 := by
    simp [g, truncate_apply, hx]
  have hbox := box_eq_expect_base H g hzero
  change η * N ≤ (CubeSpec.integerBox H g).re at hm
  rw [hbox, expect_re] at hm
  have hA := expect_sq_le_of_fiber_bound (sampleShifts k N)
    (fun ab : DirectionDraw H × DirectionDraw H => CubeSpec.boxShifts H ab.1 ab.2)
    (fun v => ‖baseSum N g v‖) b
    (fun v hv => by rw [baseSum_zero_of_shift hzero hv, norm_zero]) (fun v _ => hfib v)
  have hB : η * N ≤ 𝔼 ab : DirectionDraw H × DirectionDraw H,
      ‖baseSum N g (CubeSpec.boxShifts H ab.1 ab.2)‖ :=
    hm.trans (Finset.expect_le_expect fun _ _ => Complex.re_le_norm _)
  have hmoment := (pow_le_pow_left₀ (mul_nonneg hη (Nat.cast_nonneg _)) hB 2).trans hA
  rw [sum_squared_bases g hzero] at hmoment
  let T := CubeSpec.intervalCubes (k+1) (sample N)
  have hsum : (∑ c ∈ T, CubeSpec.cornerProduct (fun _ => g) c.1 c.2) =
      ∑ c ∈ T, CubeSpec.cornerProduct (fun _ => f) c.1 c.2 := by
    apply Finset.sum_congr rfl
    intro c hc
    have hh := Cube.mem_intervalCubes.mp hc
    unfold CubeSpec.cornerProduct
    apply Finset.prod_congr rfl
    intro ω _
    simp [g, truncate_apply, hh ω]
  change (η * (N : ℝ)) ^ 2 ≤ b * (∑ c ∈ T,
    CubeSpec.cornerProduct (fun _ => (g : ℤ → ℂ)) c.1 c.2).re at hmoment
  rw [hsum] at hmoment
  have hcard : 0 < T.card := by
    let z : ℤ × (Fin (k+1) → ℤ) := (1, fun _ => 0)
    apply Finset.card_pos.mpr
    refine ⟨z, Cube.mem_intervalCubes.mpr fun ω => ?_⟩
    have hh : (1 : ℤ) ≤ N := by exact_mod_cast hN
    simp [CubeSpec.position, sample_mem_bounds, hh]
  have hmean := intervalCubeMean_re_eq (k := k+1) (N := N) f
  change _ = (∑ c ∈ T, CubeSpec.cornerProduct (fun _ => f) c.1 c.2).re /
    (T.card : ℝ) at hmean
  have hsumre := (eq_div_iff (by positivity : (T.card : ℝ) ≠ 0)).mp hmean
  rw [← hsumre] at hmoment
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcount : (T.card : ℝ) ≤ (N : ℝ) ^ (k+2) := by
    have h := (Cube.intervalCube_count (k+1) (sample N) (by simpa [card_sample] using hN)).2
    rw [card_sample] at h
    exact_mod_cast h
  have hpos := (Box.intervalCube_nonneg (f := f) (I := sample N) (by omega : 0 < k+1)).2
  -- Cancel the square of the interval length after dividing by the cube count.
  rw [mul_pow] at hmoment
  have hmoment' := hmoment.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcount hpos) hb)
  have hcancel : η ^ 2 ≤ b * (N : ℝ) ^ k *
      (CubeSpec.intervalCubeMean (j := k+1) (sample N) (fun _ => f)).re := by
    apply le_of_mul_le_mul_right ?_ (pow_pos hn 2)
    · simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using hmoment'
  exact hcancel


open private Draw drawValue drawDifference difference_draws from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Concatenation
open private multiset_map_draws from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem fiber_card_equiv {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq V]
    (e : A ≃ B) (f : A → V) (g : B → V) (h : ∀ a, f a = g (e a)) (v : V) :
    (Finset.univ.filter fun a => f a = v).card = (Finset.univ.filter fun b => g b = v).card := by
  apply Finset.card_equiv e
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using fun a => by rw [h a]

private theorem direction_draw_equiv (c : ℤ) (L : ℕ) :
    ∃ e : (initialSegment L) ≃ Draw (direction c L),
      ∀ a, drawValue (direction c L) (e a) = c * (a.val : ℤ) := by
  obtain ⟨e, he⟩ := multiset_map_draws (fun a : ℕ => c * (a : ℤ)) (initialSegment L).val
  change ∃ e : (initialSegment L) ≃ Fin ((initialSegment L).val.map
    (fun a : ℕ => c * (a : ℤ))).toList.length, _
  let S := initialSegment L
  let r : Draw S.val → S := fun i => ⟨S.val.toList.get i, by
    change S.val.toList.get i ∈ S.val
    exact Multiset.mem_toList.mp (List.get_mem _ _)⟩
  have hinj : Function.Injective r := by
    intro a b hab
    exact List.Nodup.get_inj_iff S.nodup_toList |>.mp (congrArg Subtype.val hab)
  have hsurj : Function.Surjective r := by
    intro a
    have hm : a.val ∈ S.val.toList := Multiset.mem_toList.mpr a.prop
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i, Subtype.ext hi⟩
  let er : Draw S.val ≃ S := Equiv.ofBijective r ⟨hinj, hsurj⟩
  refine ⟨er.symm.trans e, fun a => ?_⟩
  change ((initialSegment L).val.map (fun a : ℕ => c * (a : ℤ))).toList.get
    (e (er.symm a)) = _
  rw [he]
  exact congrArg (fun n : S => c * (n.val : ℤ)) (er.apply_symm_apply a)

private theorem direction_difference_mass (c c' v : ℤ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    {L : ℕ} (b : ℝ)
    (hb : (L / (c'.natAbs / Int.gcd c c') + 1 : ℕ) ≤ b * (L : ℝ) ^ 2) :
    let T := ConcatenationSpec.multisetDifference (direction c L) (direction c' L)
    ((Finset.univ.filter (fun a : Draw T => drawValue T a = v)).card : ℝ) ≤
      b * (Fintype.card (Draw T) : ℝ) := by
  classical
  let S := initialSegment L
  obtain ⟨e₁, he₁⟩ := direction_draw_equiv c L
  obtain ⟨e₂, he₂⟩ := direction_draw_equiv c' L
  obtain ⟨e₃, he₃⟩ := difference_draws (direction c L) (direction c' L)
  let e := (e₁.prodCongr e₂).trans e₃
  have he (a : S × S) :
      c * (a.1.val : ℤ) - c' * (a.2.val : ℤ) = drawValue _ (e a) := by
    simp [e, he₃, he₁, he₂]
  dsimp only
  rw [← fiber_card_equiv e _ _ he, ← Fintype.card_congr e, Fintype.card_prod]
  have hcard : Fintype.card (↥S) = L := by rw [Fintype.card_coe]; simp [S, initialSegment, Nat.card_Icc]
  rw [hcard, Nat.cast_mul, ← pow_two]
  apply le_trans ?_ hb
  exact_mod_cast (show (Finset.univ.filter (fun a : S × S =>
    c * (a.1.val : ℤ) - c' * (a.2.val : ℤ) = v)).card ≤ _ from by
    refine le_trans (Finset.card_le_card_of_injOn
      (fun a : S × S => (a.1.val, a.2.val)) ?_ ?_) (linear_fiber_card c c' v hc hc' L)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.1.prop, a.2.prop⟩,
        (Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ hab
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab)))

/-- Point masses multiply for independent coordinate draws. -/
private theorem product_fiber_card {J : Type*} [Fintype J] [DecidableEq J] {A : J → Type*}
    [∀ j, Fintype (A j)] (φ : ∀ j, A j → ℤ) (v : J → ℤ) :
    ((Finset.univ.filter (fun a : (j : J) → A j => (fun j => φ j (a j)) = v)).card) =
      ∏ j, (Finset.univ.filter (fun a => φ j a = v j)).card := by
  classical
  rw [← Fintype.card_piFinset]
  congr 1
  ext a
  simp [funext_iff]

/-- Dropping one independent translated draw cannot increase a uniform
point-mass bound for the difference of two draws. -/
private theorem difference_fiber_bound {A : Type*} [Fintype A]
    (φ : A → ℤ) (v : ℤ) (b : ℝ)
    (hb : ∀ z, ((Finset.univ.filter (fun a => φ a = z)).card : ℝ) ≤
      b * (Fintype.card A : ℝ)) :
    ((Finset.univ.filter (fun ab : A × A => φ ab.1 - φ ab.2 = v)).card : ℝ) ≤
      b * (Fintype.card (A × A) : ℝ) := by
  classical
  have heq : (Finset.univ.filter (fun ab : A × A => φ ab.1 - φ ab.2 = v)).card =
      ∑ a : A, (Finset.univ.filter (fun a' => φ a' = v + φ a)).card := by
    have hS : (Finset.univ.filter (fun ab : A × A => φ ab.1 - φ ab.2 = v)) =
        (Finset.univ.sigma (fun a => Finset.univ.filter (fun a' => φ a' = v + φ a))).map
          ((Equiv.sigmaEquivProd A A).trans (Equiv.prodComm A A)).toEmbedding := by
      ext ab
      simp
      constructor
      · intro h
        exact ⟨ab.2, ab.1, by omega, rfl⟩
      · rintro ⟨a, a', ha, hab⟩
        have h1 := congrArg Prod.fst hab
        have h2 := congrArg Prod.snd hab
        dsimp at h1 h2
        subst a'
        subst a
        omega
    rw [hS, Finset.card_map, Finset.card_sigma]
  rw [heq, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ _ : A, b * (Fintype.card A : ℝ) := Finset.sum_le_sum fun a _ => hb (v + φ a)
    _ = _ := by simp; ring

/-- Restricting independent coordinates to prescribed fibers gives the joint
point-mass bound with one factor for each coordinate. -/
private theorem product_fiber_bound {k : ℕ} {A : Fin k → Type*}
    [∀ j, Fintype (A j)] (φ : ∀ j, A j → ℤ) (v : Fin k → ℤ) (b : ℝ)
    (hb : ∀ j z, ((Finset.univ.filter (fun a => φ j a = z)).card : ℝ) ≤
      b * (Fintype.card (A j) : ℝ)) :
    ((Finset.univ.filter (fun a : (j : Fin k) → A j => (fun j => φ j (a j)) = v)).card : ℝ)
      ≤ b ^ k * (Fintype.card ((j : Fin k) → A j) : ℝ) := by
  rw [product_fiber_card, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
  calc
    _ ≤ ∏ j, b * (Fintype.card (A j) : ℝ) := Finset.prod_le_prod₀
      (fun _ _ => Nat.cast_nonneg _) (fun j _ => hb j (v j))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- One bound for the point masses of every multiset of directions controls
the joint distribution of the independent difference shifts of the box. -/
private theorem boxShift_mass {k : ℕ} (H : Fin k → Multiset ℤ) (b : ℝ)
    (hb : ∀ j v, ((Finset.univ.filter (fun a : Draw (H j) => drawValue (H j) a = v)).card : ℝ) ≤
      b * (Fintype.card (Draw (H j)) : ℝ)) (v : Fin k → ℤ) :
    ((Finset.univ.filter (fun ab : DirectionDraw H × DirectionDraw H =>
      CubeSpec.boxShifts H ab.1 ab.2 = v)).card : ℝ) ≤
      b ^ k * (Fintype.card (DirectionDraw H × DirectionDraw H) : ℝ) := by
  let e : DirectionDraw H × DirectionDraw H ≃ ((j : Fin k) → Draw (H j) × Draw (H j)) :=
    ⟨fun ab j => (ab.1 j, ab.2 j), fun g => (fun j => (g j).1, fun j => (g j).2),
      fun ab => by cases ab; rfl, fun g => by funext j; exact Prod.eta _⟩
  let φ (j : Fin k) := drawDifference (H j)
  have hφ (ab : DirectionDraw H × DirectionDraw H) :
      CubeSpec.boxShifts H ab.1 ab.2 = fun j => φ j (e ab j) := rfl
  rw [fiber_card_equiv e _ (fun g j => φ j (g j)) hφ, Fintype.card_congr e]
  exact product_fiber_bound φ v b (fun j z => difference_fiber_bound _ z b (hb j))

/-- From a single dispersed choice of directions to an interval Gowers moment.
The concentration bound concerns the direction itself, before taking two
independent draws in that direction. -/
theorem gowers_moment_of_dispersed_box {k N : ℕ} (hN : 0 < N) (H : Fin k → Multiset ℤ)
    (hH : ∀ j, H j ≠ 0) (f : IntegerSequence) (q η : ℝ) (hq : 0 ≤ q) (hη : 0 ≤ η)
    (hm : η * N ≤ (CubeSpec.integerBox H (truncate N f)).re)
    (hfib : ∀ j v, ((Finset.univ.filter (fun a : Draw (H j) => drawValue (H j) a = v)).card : ℝ) ≤
      (q / N) * (Fintype.card (Draw (H j)) : ℝ)) :
    η ^ 2 ≤ q ^ k * (CubeSpec.intervalCubeMean (j := k+1) (sample N) (fun _ => f)).re := by
  have (j : Fin k) : Nonempty (Draw (H j)) := by
    apply Fin.pos_iff_nonempty.mp
    simpa only [Multiset.length_toList] using Multiset.card_pos.mpr (hH j)
  have : Nonempty (DirectionDraw H × DirectionDraw H) := inferInstance
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := gowers_moment_of_box hN H f ((q/N)^k) η (by positivity) hη hm
    (boxShift_mass H (q/N) hfib)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hn)] at h
  exact h

/-- The reduced divisor gives a bound on the mass of any integer under the
difference law. The second coefficient may have either sign. -/
private theorem direction_difference_mass_bound (c c' : ℤ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    {L : ℕ} (hL : 0 < L) (v : ℤ) :
    let T := ConcatenationSpec.multisetDifference (direction c L) (direction c' L)
    ((Finset.univ.filter (fun a : Draw T => drawValue T a = v)).card : ℝ) ≤
      ((L : ℝ)⁻¹ ^ 2 + (Int.gcd c c' : ℝ) / ((L : ℝ) * c'.natAbs)) *
        (Fintype.card (Draw T) : ℝ) := by
  let d := c'.natAbs / Int.gcd c c'
  have hd : 0 < (d : ℝ) := by exact_mod_cast Int.natAbs_div_gcd_pos_of_ne_zero_right c hc'
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hc'' : 0 < (c'.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hc'
  have hdg : (d : ℝ) * (Int.gcd c c' : ℝ) = (c'.natAbs : ℝ) := by
    have hh : (Int.gcd c c') ∣ c'.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (by simpa using Int.gcd_dvd_right c c')
    exact_mod_cast Nat.div_mul_cancel hh
  apply direction_difference_mass c c' v hc hc'
  have hdiv : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / d := by
    rw [le_div_iff₀ hd]
    exact_mod_cast (show (L / d) * d ≤ L by rw [Nat.mul_comm]; exact Nat.mul_div_le L d)
  have heq : (L : ℝ) / d + 1 =
      ((L : ℝ)⁻¹ ^ 2 + (Int.gcd c c' : ℝ) / ((L : ℝ) * c'.natAbs)) * (L : ℝ) ^ 2 := by
    rw [← hdg]
    have hg : (Int.gcd c c' : ℝ) ≠ 0 := by
      exact_mod_cast (Int.gcd_pos_of_ne_zero_left c' hc).ne'
    field_simp
    ring
  rw [← heq, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left hdiv 1

private theorem distinct_primes_mass {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (hne : q ≠ q')
    {P : ℝ} {N : ℕ} (hP : 1 ≤ P) (hH : P ≤ (N : ℝ) / P) (hq'P : P ≤ (q' : ℝ))
    (v : ℤ) :
    let L := ⌊3 * ((N : ℝ) / P)⌋₊
    let T := ConcatenationSpec.multisetDifference (direction q L) (direction q' L)
    ((Finset.univ.filter (fun a : Draw T => drawValue T a = v)).card : ℝ) ≤
      (2 / (N : ℝ)) * (Fintype.card (Draw T) : ℝ) := by
  have hP' : 0 < P := by linarith
  let H := (N : ℝ) / P
  have hH' : 1 ≤ H := hP.trans hH
  have hn : H * P = (N : ℝ) := div_mul_cancel₀ _ hP'.ne'
  let L := ⌊3 * H⌋₊
  have hHL : H ≤ (L : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (3 * H)
    change 3 * H < (L : ℝ) + 1 at hfloor
    linarith
  have hL : 0 < L := by exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have hgcd : Int.gcd (q : ℤ) (q' : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hq.coprime_iff_not_dvd.2 fun h => hne ((Nat.dvd_prime hq').1 h |>.resolve_left hq.ne_one)).gcd_eq_one
  have h1 : (L : ℝ)⁻¹ ^ 2 ≤ (N : ℝ)⁻¹ := by
    rw [inv_pow]
    apply inv_anti₀ (by rw [← hn]; positivity)
    calc
      (N : ℝ) = H * P := hn.symm
      _ ≤ (L : ℝ) * L := mul_le_mul hHL (hH.trans hHL) hP'.le (by positivity)
      _ = _ := (pow_two _).symm
  have h2 : (1 : ℝ) / ((L : ℝ) * q') ≤ (N : ℝ)⁻¹ := by
    rw [one_div]
    apply inv_anti₀ (by rw [← hn]; positivity)
    rw [← hn]
    exact mul_le_mul hHL hq'P hP'.le (by positivity)
  have hm := direction_difference_mass_bound (q : ℤ) (q' : ℤ)
    (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hq'.ne_zero) hL v
  simp only [hgcd, Nat.cast_one, Int.natAbs_natCast] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  simp only [div_eq_mul_inv, one_mul] at h2 ⊢
  linarith


/-- Evaluation at distinct coordinates of a uniform vector is a pair
of independent uniform draws, even when other coordinates repeat elsewhere. -/
private theorem expect_independent_pair {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [Nonempty I] {a b : J} (hab : a ≠ b)
    (F : I × I → ℝ) :
    (𝔼 z : J → I, F (z a, z b)) = 𝔼 p : I × I, F p := by
  classical
  let b' : {j : J // j ≠ a} := ⟨b, hab.symm⟩
  let e₁ := Equiv.piSplitAt a (fun _ : J => I)
  let e₂ := Equiv.piSplitAt b' (fun _ : {j : J // j ≠ a} => I)
  let e := e₁.trans ((Equiv.refl I).prodCongr e₂)
  have h (z : J → I) : F (z a, z b) = F ((e z).1, (e z).2.1) := rfl
  rw [Fintype.expect_equiv e _ (fun p => F (p.1, p.2.1)) h, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [← Finset.univ_product_univ (α := I) (β := {j : {j : J // j ≠ a} // j ≠ b'} → I)]
  simp only [Finset.expect_product]
  simp
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- Finite union bound in the uniform expectation convention. -/
private theorem expect_bad_union {J I : Type*} [Fintype J] [Fintype I]
    (bad : J → I → Prop) [DecidableRel bad] {ε : ℝ}
    (hb : ∀ j, (𝔼 i, if bad j i then (1 : ℝ) else 0) ≤ ε) :
    (𝔼 i, if ∃ j, bad j i then (1 : ℝ) else 0) ≤ Fintype.card J * ε := by
  classical
  have hn (i : I) :
      (if ∃ j, bad j i then (1 : ℝ) else 0) ≤ ∑ j, if bad j i then 1 else 0 := by
    split
    · obtain ⟨j, hj⟩ := ‹∃ j, bad j i›
      simpa [hj] using (Finset.single_le_sum
        (f := fun j => if bad j i then (1 : ℝ) else 0)
        (fun i _ => by split <;> norm_num) (Finset.mem_univ j))
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  calc
    _ ≤ 𝔼 i, ∑ j, if bad j i then (1 : ℝ) else 0 := Finset.expect_le_expect fun i _ => hn i
    _ = _ := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _ : J, ε := Finset.sum_le_sum fun j _ => hb j
    _ = _ := by simp

private theorem expect_coincidence {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] :
    (𝔼 p : I × I, if p.1 = p.2 then (1 : ℝ) else 0) = (Fintype.card I : ℝ)⁻¹ := by
  classical
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have he (a : I) : (𝔼 b : I, if a = b then (1 : ℝ) else 0) = (Fintype.card I : ℝ)⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [one_div]
  simp only [he, Fintype.expect_const]

private theorem truncate_oneBound {N : ℕ} {f : IntegerSequence}
    (hf : ∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1) :
    OneBoundedOnIntegers (truncate N f) := by
  intro n
  rw [truncate_apply]
  split
  · exact hf n ‹_›
  · simp

private theorem truncate_support {N : ℕ} {f : IntegerSequence} :
    (truncate N f).support ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
  intro n hn
  have hp := Finsupp.mem_support_iff.mp hn
  rw [truncate_apply] at hp
  have h : n ∈ (sample N).integers := by
    by_contra h; exact hp (ite_eq_right h)
  have hh := sample_mem_bounds.mp h
  exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩

private theorem integerBox_re_le_length {k N : ℕ} (H : Fin k → Multiset ℤ)
    (f : IntegerSequence) (hf : ∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1) :
    (CubeSpec.integerBox H (truncate N f)).re ≤ (N : ℝ) := by
  classical
  let g := truncate N f
  have hg (x : ℤ) (hx : x ∉ (sample N).integers) : g x = 0 := by simp [g, truncate_apply, hx]
  rw [box_eq_expect_base H g hg, expect_re]
  have hpoint (v : Fin k → ℤ) : (baseSum N g v).re ≤ (N : ℝ) := by
    unfold baseSum
    change Complex.reAddGroupHom (∑ x ∈ (sample N).integers,
      CubeSpec.cornerProduct (fun _ => (g : ℤ → ℂ)) x v) ≤ _
    rw [map_sum]
    change ∑ x ∈ (sample N).integers,
      (CubeSpec.cornerProduct (fun _ => (g : ℤ → ℂ)) x v).re ≤ _
    calc
      _ ≤ ∑ _ ∈ (sample N).integers, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        exact (Complex.re_le_norm _).trans (norm_corners_le _ _ _ fun _ =>
          truncate_oneBound hf)
      _ = _ := by simp [card_sample]
  by_cases hab : Nonempty (DirectionDraw H × DirectionDraw H)
  · letI := hab
    exact (Finset.expect_le_expect fun ab _ => hpoint (CubeSpec.boxShifts H ab.1 ab.2)).trans_eq
      (Fintype.expect_const _)
  · haveI : IsEmpty (DirectionDraw H × DirectionDraw H) := not_nonempty_iff.mp hab
    rw [Finset.univ_eq_empty, Finset.expect_empty]
    positivity

/-- A uniform exceptional probability for each pair of input directions
controls the exceptional probability of every concatenated direction. -/
private theorem concatenated_moment (s : ℕ) (hs : 0 < s) (C : ℝ) (hC : 0 ≤ C) :
    ∃ (D p : ℕ) (c : ℝ), 0 < p ∧ 0 < c ∧
      ∀ {I : Type} [Fintype I] [Nonempty I] (N : ℕ) (_hN : 0 < N)
        (H : Fin s → I → Multiset ℤ) (f : IntegerSequence),
        (∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1) →
        (∀ j i, H j i ≠ 0) →
        (∀ j i x, x ∈ H j i → (|x| : ℝ) ≤ C * N) →
        ∀ δ ε q : ℝ, 0 ≤ δ → 0 ≤ ε → 0 ≤ q →
        δ * N ≤ (𝔼 i, (CubeSpec.integerBox (fun j => H j i) (truncate N f)).re) →
        2 * (D * ε) < c * δ ^ p →
        ∀ (ok : Fin s → I × I → Prop) [DecidableRel ok],
        (∀ j, (𝔼 p : I × I, if ok j p then (0 : ℝ) else 1) ≤ ε) →
        (∀ j ij, ok j ij → ∀ v,
          let T := ConcatenationSpec.multisetDifference (H j ij.1) (H j ij.2)
          ((Finset.univ.filter (fun a : Draw T => drawValue T a = v)).card : ℝ) ≤
            (q / N) * (Fintype.card (Draw T) : ℝ)) →
        ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
          (c * δ ^ p / 2) ^ 2 ≤ q ^ k *
            (CubeSpec.intervalCubeMean (j := k+1) (sample N) (fun _ => f)).re := by
  classical
  obtain ⟨D,p,hp,hC'⟩ := Concatenation.concatenation.{0} s hs
  obtain ⟨c,hc,hconcat⟩ := hC' C hC
  refine ⟨D,p,c,hp,hc,?_⟩
  intro I _ _ N hN H f hf hHne hsize δ ε q hδ hε hq hmean hlarge ok _ hbad hmass
  obtain ⟨k,m,hk,hkD,_,j,α,β,hdist,he⟩ :=
    hconcat N H _ (truncate_oneBound hf) truncate_support hHne hsize δ hδ hmean
  let T (z : Fin m → I) (r : Fin k) := ConcatenationSpec.multisetDifference
    (H (j r) (z (α r))) (H (j r) (z (β r)))
  let good (z : Fin m → I) := ∀ r : Fin k, ok (j r) (z (α r), z (β r))
  have hb' (r : Fin k) :
      (𝔼 z : Fin m → I, if ¬ok (j r) (z (α r), z (β r)) then (1 : ℝ) else 0) ≤ ε := by
    rw [expect_independent_pair (hdist r) (fun p : I × I =>
      if ¬ok (j r) p then (1 : ℝ) else 0)]
    simpa only [ite_not] using hbad (j r)
  have hbad' : (𝔼 z : Fin m → I, if good z then (0 : ℝ) else 1) ≤ D * ε := by
    have h := expect_bad_union (fun r : Fin k => fun z : Fin m → I =>
      ¬ok (j r) (z (α r), z (β r))) hb'
    have h' : (𝔼 z : Fin m → I, if good z then (0 : ℝ) else 1) ≤
        (Fintype.card (Fin k) : ℝ) * ε := by
      convert h using 1
      apply Finset.expect_congr rfl
      intro z _
      by_cases hg : good z
      · have he : ¬∃ r : Fin k, ¬ok (j r) (z (α r), z (β r)) := fun ⟨r, hr⟩ => hr (hg r)
        simp [hg, he]
      · have he : ∃ r : Fin k, ¬ok (j r) (z (α r), z (β r)) := by
          simpa [good, not_forall] using hg
        simp [hg, he]
    exact h'.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by simpa using hkD : Fintype.card (Fin k) ≤ D)) hε)
  obtain ⟨z,hgood,hbox⟩ := exists_good_of_expect (N := (N : ℝ)) (by exact_mod_cast hN)
    (mul_nonneg (Nat.cast_nonneg _) hε)
    (fun z => (CubeSpec.integerBox (T z) (truncate N f)).re)
    (fun z => integerBox_re_le_length (T z) f hf) good he hbad' hlarge
  have hT (r : Fin k) : T z r ≠ 0 := by
    have hS := hHne (j r) (z (α r))
    have hT := hHne (j r) (z (β r))
    intro hzero
    have hcard := congrArg Multiset.card hzero
    change (((H (j r) (z (α r))).product (H (j r) (z (β r)))).map
      (fun p => p.1 - p.2)).card = 0 at hcard
    simp only [Multiset.card_map, show ∀ A B : Multiset ℤ, (A.product B).card = A.card * B.card
      from fun A B => Multiset.card_product A B, mul_eq_zero, Multiset.card_eq_zero] at hcard
    exact hcard.elim hS hT
  refine ⟨k,hk,hkD,gowers_moment_of_dispersed_box hN (T z) hT f q _ hq
    (by positivity) hbox ?_⟩
  exact fun r v => hmass (j r) (z (α r), z (β r)) (hgood r) v

/-- Concatenation and dispersion when the progression length is at least the prime scale. -/
theorem long_gowers_moment (s : ℕ) (hs : 0 < s) :
    ∃ (D p : ℕ) (c : ℝ), 0 < p ∧ 0 < c ∧
      ∀ (N : ℕ) (P : ℝ) (primes : Finset ℕ), 0 < N → 1 ≤ P → P ≤ (N : ℝ) / P →
      primes.Nonempty →
      (∀ q ∈ primes, q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * P) →
      ∀ (f : IntegerSequence), (∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1) →
      ∀ δ : ℝ, 0 ≤ δ →
        δ * N ≤ finiteAverage primes (fun q => longBox s q ((N : ℝ) / P) (truncate N f)) →
        2 * (D / ((primes.card : ℕ) : ℝ)) < c * δ ^ p →
        ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
          (c * δ ^ p / 2) ^ 2 ≤ (2 : ℝ) ^ k *
            (CubeSpec.intervalCubeMean (j := k+1) (sample N) (fun _ => f)).re := by
  classical
  obtain ⟨D,p,c,hp,hc,happly⟩ := concatenated_moment s hs 6 (by norm_num)
  refine ⟨D,p,c,hp,hc,?_⟩
  intro N P primes hN hP hH hne hband f hf δ hδ hm hlarge
  let I := (↥primes)
  have : Nonempty I := hne.to_subtype
  let L := ⌊3 * ((N : ℝ) / P)⌋₊
  let H (_ : Fin s) (q : I) := direction (q.val : ℤ) L
  have hP' : 0 < P := by linarith
  have hL : 0 < L := by
    have ht := Nat.lt_floor_add_one (3 * ((N : ℝ) / P))
    change 3 * ((N : ℝ) / P) < (L : ℝ) + 1 at ht
    exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have hHne (j : Fin s) (q : I) : H j q ≠ 0 := by
    have h : (q.val : ℤ) ∈ H j q := by
      apply Multiset.mem_map.mpr
      refine ⟨1, (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)), ?_⟩
      simp
    exact fun he => by simp [he] at h
  have hsize (j : Fin s) (q : I) (x : ℤ) (hx : x ∈ H j q) : (|x| : ℝ) ≤ 6 * N := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have ha' := (Finset.mem_Icc.mp (Finset.mem_val.mp ha)).2
    push_cast
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hfl := Nat.floor_le (show 0 ≤ 3 * ((N : ℝ) / P) by positivity)
    have hq := (hband q.val q.prop).2.2
    calc
      (q.val : ℝ) * a ≤ (2 * P) * (3 * ((N : ℝ) / P)) :=
        mul_le_mul hq ((Nat.cast_le.mpr ha').trans hfl) (Nat.cast_nonneg _) (by positivity)
      _ = 6 * N := by
        field_simp
        ring
  have hmean : δ * N ≤ 𝔼 q : I, (CubeSpec.integerBox (fun j => H j q) (truncate N f)).re := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    change δ * ↑N ≤ (∑ q : (↥primes), longBox s q.val ((N : ℝ) / P) (truncate N f)) /
      (primes.card : ℝ)
    have hc := Finset.sum_coe_sort primes (fun q => longBox s q ((N : ℝ) / P) (truncate N f))
    refine le_trans ?_ (le_of_eq (congrArg (fun x : ℝ => x / primes.card) hc.symm))
    unfold finiteAverage at hm
    rw [Finset.expect_eq_sum_div_card] at hm
    exact hm
  refine happly N hN H f hf hHne hsize δ ((primes.card : ℝ)⁻¹) 2 hδ
    (by positivity) (by norm_num) hmean (by simpa [div_eq_mul_inv] using hlarge)
    (fun _ ij => ij.1 ≠ ij.2) ?_ ?_
  · intro j
    simpa [not_not, ite_not, I, Fintype.card_coe] using
      (expect_coincidence (I := I)).le
  · intro j ij hne v
    obtain ⟨hq, _, _⟩ := hband ij.1.val ij.1.prop
    obtain ⟨hq', hq'P, _⟩ := hband ij.2.val ij.2.prop
    exact distinct_primes_mass hq hq' (fun he => hne (Subtype.ext he)) hP hH hq'P v

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem inverseTest_to_test {D : ℕ} {t C : ℝ} {G : IntegerSequence}
    (hG : ControlledSpec.IsInverseTestAt.{0,0} D t C G) :
    ControlledSpec.IsTestAt.{0,0} D t C G := by
  obtain ⟨N, j, hj, X, d, A, F, M, hM, hd, hheight, hlog, hF⟩ := hG
  have hLip : 0 ≤ A.lipschitzNorm F := by
    obtain ⟨hL, hb, _⟩ := hF
    unfold AdaptedIntegralBasis.lipschitzNorm
    apply add_nonneg
    · apply le_ciSup_of_le (f := fun x => ‖F x‖) ⟨1, fun _ ⟨x, hx⟩ => hx ▸ hb x⟩
        (QuotientGroup.mk 1)
      exact norm_nonneg _
    · apply le_csInf
      · obtain ⟨L, hL, hLip⟩ := hL
        exact ⟨L, hL, hLip⟩
      · exact fun _ hc => hc.1
  have hsum : 2 + M + A.lipschitzNorm F ≤ Real.exp (t ^ C) := by
    rw [← Real.exp_log (by linarith : 0 < 2 + M + A.lipschitzNorm F)]
    exact Real.exp_le_exp.mpr hlog
  exact ⟨N, j, hj, X, d, A, F, hd,
    fun i j k => let ⟨a, ha, hh⟩ := hheight i j k; ⟨a, ha, hh.trans (by linarith)⟩,
    by linarith, hF⟩

private theorem length_enough {ι : Type*} {l : Filter ι} {t h P : ι → ℝ} {N : ι → ℕ}
    (hs : QuantSpec.GrowthRegime l t h P) {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 1 ≤ j)
    (hN : ∀ᶠ i in l, c * (h i * P i ^ j) ≤ (N i : ℝ)) (C : ℕ) :
    ∀ᶠ i in l, InvSizeSpec.LongEnough (t i) C (N i) := by
  have hp : Tendsto P l atTop := by
    have hh : Tendsto h l atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [log_h_ge_rpow hs 1, hs.1.eventually_ge_atTop (Real.log (max 1 b)), hs.2.1] with i hi ht hpos
      rw [Real.rpow_one] at hi
      have he := Real.exp_le_exp.mpr (ht.trans hi)
      rw [Real.exp_log (by positivity : 0 < max 1 b), Real.exp_log (by linarith [hpos.1] : 0 < h i)] at he
      exact (le_max_right _ _).trans he
    have hs' := LocalUniformity.Quant.comparison_length l t h P hs
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hh.eventually_ge_atTop b, hs.2.1,
      (tendsto_order.mp hs').2 1 zero_lt_one] with i hib hpos hdiv
    exact hib.trans ((div_lt_iff₀ (by linarith [hpos.2])).mp hdiv |>.le.trans_eq (one_mul _))
  filter_upwards [hN, hp.eventually_ge_atTop (max 1 c⁻¹), hs.2.1,
    log_h_ge_rpow hs (C : ℝ)] with i hn hp hh hlog
  have hPpow : c⁻¹ ≤ P i ^ j := by
    exact (le_max_right _ _).trans (hp.trans (le_self_pow₀ hh.2.le (by omega)))
  have hle : h i ≤ (N i : ℝ) := by
    calc
      h i = c * (h i * c⁻¹) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPpow
        (by linarith [hh.1])) hc.le).trans hn
  have hnpos : 0 < (N i : ℝ) := (zero_lt_one.trans hh.1).trans_le hle
  exact ⟨by exact_mod_cast hnpos,
    by simpa [InvSizeSpec.power, Real.rpow_natCast] using
      hlog.trans (Real.log_le_log (zero_lt_one.trans hh.1) hle)⟩

/-- The final inverse step, allowing the successful box dimension (and hence
the Gowers order) to vary within a fixed finite range. -/
theorem controlled_of_gowers.{w} (inverse : ResultISpec.movingThresholdStatement)
    {ι : Type w} {l : Filter ι} {t : ι → ℝ} {N : ι → ℕ} {f : ι → IntegerSequence}
    {D p : ℕ} (ht : Tendsto t l atTop)
    (hN : ∀ C : ℕ, ∀ᶠ i in l, InvSizeSpec.LongEnough (t i) C (N i))
    (hf : ∀ᶠ i in l, ∀ n ∈ (sample (N i)).integers, ‖f i n‖ ≤ 1)
    (hg : ∀ᶠ i in l, ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      Real.exp (-(t i ^ p)) ≤ CubeSpec.intervalGowers (k + 1) (sample (N i)) (f i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ G : IntegerSequence,
      ControlledSpec.IsTestAt.{0,0} D (t i) C G ∧
      (Real.exp (t i ^ C))⁻¹ ≤
        ‖finiteAverage (sample (N i)).integers (fun n => f i n * conjugate (G n))‖ := by
  classical
  have hInv : ∀ k : Fin D, ∃ C : ℕ,
      ∀ t' : ℝ, 2 ≤ t' → ∀ δ : ℝ, Real.exp (-(t' ^ (p+1))) ≤ δ → δ < 1 / 2 →
      ∀ (N' : ℕ) (r : ℤ), InvSizeSpec.LongEnough t' C N' →
        ∀ b : IntegerSequence,
        (∀ n ∈ (ShortInterval.mk (r : ℝ) (N' : ℝ)).integers, ‖b n‖ ≤ 1) →
        δ ≤ CubeSpec.intervalGowers (k.val + 2) ⟨(r : ℝ), (N' : ℝ)⟩ b →
        ∃ a : IntegerSequence,
          ControlledSpec.IsInverseTestAt.{0,0} (k.val + 2 - 1) t' (C : ℝ) a ∧
          Real.exp (-InvSizeSpec.power t' C) ≤
            ‖finiteAverage (ShortInterval.mk (r : ℝ) (N' : ℝ)).integers
              (fun n => b n * conjugate (a n))‖ :=
    fun k => inverse (k.val + 2) (by omega) (p+1)
  choose C hC using hInv
  let Cmax := (Finset.univ.sup C) + 1
  refine ⟨Cmax, by exact_mod_cast (show 0 < Cmax by unfold Cmax; omega), ?_⟩
  have hAll : ∀ᶠ i in l, ∀ k : Fin D, InvSizeSpec.LongEnough (t i) (C k) (N i) :=
    eventually_all.mpr fun k => hN (C k)
  filter_upwards [hAll, hf, hg, ht.eventually_ge_atTop 2] with i hi hb hu hti
  obtain ⟨k, hk, hkd, hgu⟩ := hu
  let k' : Fin D := ⟨k-1, by omega⟩
  have hk' : k'.val + 2 = k+1 := by dsimp [k']; omega
  let δ := Real.exp (-(t i ^ (p+1)))
  have hpow : t i ^ p ≤ t i ^ (p+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hsmall : δ < 1 / 2 := by
    have hp : (1 : ℝ) ≤ t i ^ p := one_le_pow₀ (by linarith)
    have he : (2 : ℝ) < Real.exp (t i ^ (p+1)) := by
      have hm := Real.add_one_lt_exp (show t i ^ (p+1) ≠ 0 by linarith)
      linarith
    dsimp [δ]
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 he
  have hgu' : δ ≤ CubeSpec.intervalGowers (k'.val + 2)
      ⟨((0 : ℤ) : ℝ), (N i : ℝ)⟩ (f i) := by
    rw [hk']
    simpa [sample] using (Real.exp_le_exp.mpr (neg_le_neg hpow)).trans hgu
  obtain ⟨G, hG, hcorr⟩ := hC k' (t i) hti δ le_rfl hsmall (N i) 0 (hi k')
    (f i) (by simpa [sample] using hb) hgu'
  have hCmax : C k' ≤ Cmax := (Finset.le_sup (f := C) (Finset.mem_univ k')).trans (by
    dsimp [Cmax]; omega)
  have hdeg : k'.val + 2 - 1 ≤ D := by omega
  obtain ⟨Ni, j, hj, X, d, A, F, hd, hheight, hLip, hF⟩ := inverseTest_to_test hG
  have hpow' : t i ^ (C k' : ℝ) ≤ t i ^ (Cmax : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by linarith) hCmax
  refine ⟨G, ⟨Ni, j, hj.trans hdeg, X, d, A, F, hd.trans hpow',
    ?_, hLip.trans (Real.exp_le_exp.mpr hpow'), hF⟩, ?_⟩
  · intro a b c
    obtain ⟨x, hx, hh⟩ := hheight a b c
    exact ⟨x, hx, hh.trans (Real.exp_le_exp.mpr hpow')⟩
  · rw [← Real.exp_neg]
    apply (Real.exp_le_exp.mpr (neg_le_neg hpow')).trans
    simpa [sample, InvSizeSpec.power, Real.rpow_natCast] using hcorr


/-- A cube coefficient that contains a coordinate with multiplier one has
point masses bounded by the reciprocal size of that coordinate's range. -/
private theorem cube_coefficient_fiber {s : ℕ} (A : Finset ℤ) (ω : CubeVertex s)
    (j : Fin s) (hj : j ∈ ω) (v : ℤ) :
    ((Finset.univ.filter (fun u : Fin s → (↥A) =>
      coefficient (fun i => (u i).val) ω = v)).card : ℝ) * (A.card : ℝ) ≤
      (Fintype.card (Fin s → (↥A)) : ℝ) := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin s => (↥A))
  let R := (i : {i : Fin s // i ≠ j}) → (↥A)
  let S := Finset.univ.filter (fun u : Fin s → (↥A) =>
    coefficient (fun i => (u i).val) ω = v)
  have hcard : S.card ≤ Fintype.card R := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun u => (e u).2)
    · exact fun _ _ => Finset.mem_univ _
    · intro a ha b hb hab
      have hrest (i : Fin s) (hi : i ≠ j) : (a i).val = (b i).val :=
        congrArg Subtype.val (congrFun hab ⟨i, hi⟩)
      have hc : coefficient (fun i => (a i).val) ω = coefficient (fun i => (b i).val) ω :=
        ((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm
      unfold coefficient at hc
      have hsum : ∑ i ∈ ω.erase j, (a i).val = ∑ i ∈ ω.erase j, (b i).val :=
        Finset.sum_congr rfl (fun i hi => hrest i (Finset.ne_of_mem_erase hi))
      rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj, hsum] at hc
      funext i
      by_cases hi : i = j
      · subst i
        exact Subtype.ext (add_right_cancel hc)
      · exact Subtype.ext (hrest _ hi)
  have hc : (Fintype.card (Fin s → (↥A)) : ℝ) =
      (A.card : ℝ) * (Fintype.card R : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  rw [hc, mul_comm (A.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

/-- The first-coordinate direction of the short box has the same point-mass
bound as any coefficient from a nonempty vertex. -/
private theorem short_first_fiber {s : ℕ} (hs : 0 < s) (A : Finset ℤ) (v : ℤ) :
    ((Finset.univ.filter (fun u : Fin s → (↥A) => (u ⟨0, hs⟩).val = v)).card : ℝ) *
      (A.card : ℝ) ≤ (Fintype.card (Fin s → (↥A)) : ℝ) := by
  simpa [coefficient] using cube_coefficient_fiber A ({⟨0, hs⟩} : CubeVertex s) ⟨0, hs⟩
    (Finset.mem_singleton_self _) v


/-- Fixed additive and multiplicative losses on the logarithmic scale are
absorbed by a single larger power of the temperature. -/
private theorem eventual_absorb_power {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (a b r s K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ i in l, a * t i ^ r + b * t i ^ s + K ≤ t i ^ (max 0 (max r s) + 1) := by
  let u := max 0 (max r s)
  have hu : 0 ≤ u := le_max_left _ _
  have hr : r ≤ u := (le_max_left r s).trans (le_max_right _ _)
  have hs : s ≤ u := (le_max_right r s).trans (le_max_right _ _)
  filter_upwards [ht.eventually_ge_atTop (max 1 (a + b + max K 0))] with i hi
  have hi1 := (le_max_left 1 _).trans hi
  have hti : 0 < t i := zero_lt_one.trans_le hi1
  have hiK : K ≤ max K 0 * t i ^ u := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow hi1 hu) (le_max_right K 0)
    rw [mul_one] at hh
    exact (le_max_left K 0).trans hh
  change _ ≤ t i ^ (u+1)
  rw [Real.rpow_add hti, Real.rpow_one]
  calc
    _ ≤ a * t i ^ u + b * t i ^ u + max K 0 * t i ^ u :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi1 hr) ha)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi1 hs) hb)) hiK
    _ = (t i ^ u) * (a + b + max K 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hi) (Real.rpow_nonneg hti.le _)

private theorem band_card_large {ι : Type*} {l : Filter ι} {t h P X : ι → ℝ}
    {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : QuantSpec.LocalScale l t h P X primes ν)
    (R : ℝ) : ∀ᶠ i in l, Real.exp (t i ^ R) ≤ (primes i).card := by
  obtain ⟨hg, C, _, hband⟩ := hs
  filter_upwards [hband, hg.2.1, log_h_ge_rpow hg (max 0 (max R C) + 1),
    (tendsto_order.mp (LocalUniformity.Quant.comparison_length l t h P hg)).2 1 zero_lt_one,
    eventual_absorb_power hg.1 1 1 R C 0 zero_le_one zero_le_one] with i hb hp hh hratio hpow
  have hP : 0 < P i := zero_lt_one.trans hp.2
  have hle : h i ≤ P i := by
    have hh' := (div_lt_iff₀ hP).mp hratio
    simpa using hh'.le
  have hlog := hh.trans (Real.log_le_log (zero_lt_one.trans hp.1) hle)
  have hE : Real.exp (t i ^ R + t i ^ C) ≤ P i := by
    rw [← Real.exp_log hP]
    apply Real.exp_le_exp.mpr
    exact (by simpa using hpow : t i ^ R + t i ^ C ≤ _).trans hlog
  rw [Real.exp_add] at hE
  calc
    Real.exp (t i ^ R) ≤ P i * Real.exp (-(t i ^ C)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hE
    _ ≤ _ := hb.2.2.2

private theorem intervalGowers_ge_moment {k N : ℕ} (f : IntegerSequence)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hm : η ≤ (CubeSpec.intervalCubeMean (j := k) (sample N) (fun _ => f)).re) :
    η ≤ CubeSpec.intervalGowers k (sample N) f := by
  have hk : 0 < (2 ^ k : ℝ) := by positivity
  have hh : (2 ^ k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact ((Real.rpow_one η).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge' hη hη1 (by positivity) hh)).trans
    (Real.rpow_le_rpow hη hm (inv_nonneg.mpr hk.le))

private theorem eventual_exp_lower {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (C p A : ℝ) (hp : 0 ≤ p) (hA : 0 < A) :
    ∃ k : ℕ, ∀ᶠ i in l, Real.exp (-(t i ^ k)) < A * Real.exp (-(p * t i ^ C)) := by
  let E := max 0 (max C 0) + 1
  obtain ⟨k,hk⟩ := exists_nat_ge E
  refine ⟨k, ?_⟩
  filter_upwards [eventual_absorb_power ht p 0 C 0 (1 - Real.log A) hp le_rfl,
    ht.eventually_ge_atTop 1] with i hi ht1
  have he : t i ^ E ≤ t i ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hk
  rw [← Real.exp_log hA, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  simp only [zero_mul, add_zero] at hi
  linarith [hi.trans he]

/-- The long box lower bound implies a Gowers lower bound in the local scale. -/
private theorem long_regime_gowers.{w,u,v} (longBoxes : DenseBoxesSpec.longBoxesStatement.{w,u,v})
    (d₀ : ℕ) : ∃ D : ℕ, ∀ {ι : Type w} {l : Filter ι} {t h P X : ι → ℝ}
    {N : ι → ℕ} {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} {J j : ℕ}
    {f : ι → IntegerSequence} {B : ι → ℕ → IntegerSequence},
    DenseBoxesSpec.hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
    ∃ R : ℕ, ∀ᶠ i in l, P i ≤ (N i : ℝ) / P i → ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      Real.exp (-(t i ^ R)) ≤ CubeSpec.intervalGowers (k+1) (sample (N i)) (f i) := by
  let s := max 2 (d₀+1)
  obtain ⟨D,p,c,_,hc,hgeom⟩ := long_gowers_moment s (by dsimp [s]; omega)
  refine ⟨D, ?_⟩
  intro ι l t h P X N primes ν J j f B H
  obtain ⟨C, hC, hboxes⟩ := longBoxes l t h P X N primes ν d₀ J j f B H
  obtain ⟨hs, C₀, hC₀, hband⟩ := H.1
  obtain ⟨a, b, ha, hab, hlength⟩ := H.2.2.2.1
  obtain ⟨Cf, _, hfn⟩ := H.2.2.2.2
  obtain ⟨R₁, hR₁⟩ := eventual_exp_lower hs.1 C p (c / (2 * (D + 1))) (Nat.cast_nonneg _)
    (by positivity)
  obtain ⟨R, hR⟩ := eventual_exp_lower hs.1 C (2 * p) ((c / 2)^2 / (2:ℝ)^D) (by positivity)
    (by positivity)
  refine ⟨R, ?_⟩
  filter_upwards [hboxes, hfn, hs.2.1, hband, length_enough hs ha H.2.1
    (hlength.mono fun _ hi => hi.1) 0, hR₁, hR, band_card_large H.1 R₁,
    hs.1.eventually_ge_atTop 1] with i hbox hfb hpos hb hn hsmall hthreshold hM hti hlong
  let δ := Real.exp (-(t i ^ C))
  have hx : δ ^ p = Real.exp (-((p : ℝ) * t i ^ C)) := by
    dsimp [δ]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hM0 : 0 < ((primes i).card : ℝ) := (Real.exp_pos _).trans_le hM
  have hne : (primes i).Nonempty := Finset.card_pos.mp (by exact_mod_cast hM0)
  have hmass : 2 * ((D : ℝ) / (primes i).card) < c * δ ^ p := by
    rw [← hx] at hsmall
    have hI := (inv_anti₀ (Real.exp_pos _) hM).trans_lt (by simpa [Real.exp_neg] using hsmall)
    have h' : (2 * ((D : ℝ) + 1)) * ((primes i).card : ℝ)⁻¹ < c * δ ^ p := by
      calc
        _ < (2 * ((D : ℝ) + 1)) * (c / (2 * ((D : ℝ) + 1)) * δ ^ p) :=
          mul_lt_mul_of_pos_left hI (by positivity)
        _ = _ := by field_simp
    exact lt_of_le_of_lt (by rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hM0.le]) h'
  have hbox' : δ * (N i : ℝ) ≤ finiteAverage (primes i) (fun q =>
      longBox s q ((N i : ℝ) / P i) (truncate (N i) (f i))) := by
    simpa [δ, Real.exp_neg, div_eq_mul_inv, mul_comm] using hbox hlong
  obtain ⟨k,hk,hkD,hm⟩ := hgeom (N i) (P i) (primes i) hn.1 hpos.2.le hlong hne
    (fun q hq => let hh := hb.2.2.1.2 q hq; ⟨hh.1, hh.2.1, hh.2.2.1⟩) (f i) hfb.1
    δ (Real.exp_pos _).le hbox' hmass
  refine ⟨k,hk,hkD,intervalGowers_ge_moment _ (Real.exp_pos _).le ?_ ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans hti) _))
  · have hmean := (Box.intervalCube_nonneg (I := sample (N i)) (f := f i)
      (j := k+1) (by omega)).2
    have hm' := hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkD) hmean)
    apply hthreshold.le.trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^D)).mpr
    calc
      _ = (c * δ ^ p / 2) ^ 2 := by
        rw [hx, show -(2 * (p : ℝ) * t i ^ C) = (-((p : ℝ) * t i ^ C)) + (-((p : ℝ) * t i ^ C)) by ring,
          Real.exp_add]
        field_simp
      _ ≤ _ := by simpa only [mul_comm] using hm'

private theorem nonzero_multiples_card (D d : ℕ) (_hd : 0 < d) :
    ((Finset.Icc (-(D : ℤ)) (D : ℤ)).filter
      (fun x => x ≠ 0 ∧ (d : ℤ) ∣ x)).card ≤ 2 * (D / d) := by
  classical
  let S := (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun x => x ≠ 0 ∧ (d : ℤ) ∣ x)
  let T := (Finset.univ : Finset Bool) ×ˢ initialSegment (D / d)
  have hT : T.card = 2 * (D / d) := by simp [T, initialSegment, Nat.card_Icc]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (s := S)
    (fun x => (decide (0 < x), x.natAbs / d)) ?_ ?_
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    have hD := Finset.mem_Icc.mp hh.1
    have hna : x.natAbs ≤ D := by omega
    have hdvd : d ∣ x.natAbs := Int.ofNat_dvd_left.mp hh.2.2
    have hmul := Nat.div_mul_cancel hdvd
    have hpos : 0 < x.natAbs / d := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, zero_mul] at hmul
      exact hh.2.1 (Int.natAbs_eq_zero.mp hmul.symm)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr
      ⟨hpos, Nat.div_le_div_right hna⟩⟩
  · intro a ha b hb hab
    have ha' : d ∣ a.natAbs := Int.ofNat_dvd_left.mp (Finset.mem_filter.mp ha).2.2
    have hb' : d ∣ b.natAbs := Int.ofNat_dvd_left.mp (Finset.mem_filter.mp hb).2.2
    have hda := Nat.div_mul_cancel ha'
    have hdb := Nat.div_mul_cancel hb'
    have hquot : a.natAbs / d = b.natAbs / d := congrArg Prod.snd hab
    rw [hquot] at hda
    have hna := hda.symm.trans hdb
    have hsgn : decide (0 < a) = decide (0 < b) := congrArg Prod.fst hab
    have he : (0 < a ↔ 0 < b) := by simpa only [decide_eq_decide] using hsgn
    omega

private theorem inverse_square_tail (B D : ℕ) (hB : 0 < B) :
    (∑ d ∈ Finset.Ioc B D, ((d : ℝ)⁻¹)^2) ≤ (B : ℝ)⁻¹ := by
  have hstep (d : ℕ) (hd : d ∈ Finset.Ioc B D) :
      ((d : ℝ)⁻¹)^2 ≤ ((d-1 : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    have hlt := (Finset.mem_Ioc.mp hd).1
    have hd₁ : 1 < d := lt_of_le_of_lt hB hlt
    have hp : 0 < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd₁)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hd' : 0 < (d : ℝ) := by positivity
    field_simp [hp.ne', hd'.ne']
    nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  by_cases hBD : B ≤ D
  · have he : ∑ d ∈ Finset.Ioc B D, (((d-1 : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹) =
        (B : ℝ)⁻¹ - (D : ℝ)⁻¹ := by
      clear hstep
      induction D, hBD using Nat.le_induction with
      | base => simp
      | succ d hd ih =>
        have heq : Finset.Ioc B (d+1) = insert (d+1) (Finset.Ioc B d) := by
          ext a
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [heq, Finset.sum_insert (by simp), ih]
        simp
    rw [he]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem expect_indicator_eq_card {I : Type*} [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    (𝔼 i : I, if p i then (1 : ℝ) else 0) =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card I : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

private theorem expect_mem_le {I : Type*} [Fintype I] (φ : I → ℤ)
    (ρ : ℝ) (hφ : ∀ z, (𝔼 i, if φ i = z then (1 : ℝ) else 0) ≤ ρ) (S : Finset ℤ) :
    (𝔼 i, if φ i ∈ S then (1 : ℝ) else 0) ≤ (S.card : ℝ) * ρ := by
  have hpoint (i : I) : (if φ i ∈ S then (1 : ℝ) else 0) =
      ∑ z ∈ S, if φ i = z then 1 else 0 := by
    simp [Finset.sum_ite_eq]
  simp_rw [hpoint, Finset.expect_sum_comm]
  exact (Finset.sum_le_sum fun z _ => hφ z).trans_eq (by simp)

private theorem divisibility_probability {I : Type*} [Fintype I] (φ : I → ℤ) (D : ℕ)
    (hD : ∀ i, -(D : ℤ) ≤ φ i ∧ φ i ≤ (D : ℤ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hφ : ∀ z, (𝔼 i, if φ i = z then (1 : ℝ) else 0) ≤ ρ) {d : ℕ} (hd : 0 < d) :
    (𝔼 i, if φ i ≠ 0 ∧ (d : ℤ) ∣ φ i then (1 : ℝ) else 0) ≤ (2 * D * ρ) / d := by
  let S := (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun x => x ≠ 0 ∧ (d : ℤ) ∣ x)
  have h (i : I) : (if φ i ≠ 0 ∧ (d : ℤ) ∣ φ i then (1 : ℝ) else 0) =
      if φ i ∈ S then 1 else 0 := by
    simp [S, Finset.mem_Icc.mpr (hD i)]
  simp_rw [h]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := by
    rw [le_div_iff₀ hd']
    exact_mod_cast (show (D / d) * d ≤ D by rw [Nat.mul_comm]; exact Nat.mul_div_le D d)
  calc
    _ ≤ (S.card : ℝ) * ρ := expect_mem_le φ ρ hφ S
    _ ≤ (2 * ((D / d : ℕ) : ℝ)) * ρ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast nonzero_multiples_card D d hd) hρ
    _ ≤ _ := by
      calc
        _ ≤ 2 * ((D : ℝ) / d) * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hρ
        _ = _ := by ring

/-- The large gcd tail for two independent nonzero integer labels of
bounded support and uniformly bounded atom probabilities. -/
private theorem large_gcd_probability {I : Type*} [Fintype I] [Nonempty I]
    (φ : I → ℤ) (D B : ℕ) (hB : 0 < B) (hD : ∀ i, -(D : ℤ) ≤ φ i ∧ φ i ≤ (D : ℤ))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hφ : ∀ z, (𝔼 i, if φ i = z then (1 : ℝ) else 0) ≤ ρ) :
    (𝔼 p : I × I, if φ p.1 ≠ 0 ∧ φ p.2 ≠ 0 ∧ B < Int.gcd (φ p.1) (φ p.2)
      then (1 : ℝ) else 0) ≤ (2 * D * ρ)^2 / B := by
  classical
  let Ds := Finset.Ioc B D
  let test (d : ℕ) (i : I) : ℝ := if φ i ≠ 0 ∧ (d : ℤ) ∣ φ i then 1 else 0
  have hpoint (p : I × I) :
      (if φ p.1 ≠ 0 ∧ φ p.2 ≠ 0 ∧ B < Int.gcd (φ p.1) (φ p.2) then (1 : ℝ) else 0) ≤
        ∑ d ∈ Ds, test d p.1 * test d p.2 := by
    have hnon (d : ℕ) (i : I) : 0 ≤ test d i := by dsimp [test]; split <;> norm_num
    split
    · rename_i h
      obtain ⟨hp,hq,hg⟩ := h
      let g := Int.gcd (φ p.1) (φ p.2)
      have hgD : g ≤ D := by
        have hm : g ∣ (φ p.1).natAbs := Int.natAbs_dvd_natAbs.mpr
          (by simpa using Int.gcd_dvd_left (φ p.1) (φ p.2))
        exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hp) hm).trans (by have := hD p.1; omega)
      have htest₁ : test g p.1 = 1 := by simp [test, g, hp, Int.gcd_dvd_left]
      have htest₂ : test g p.2 = 1 := by simp [test, g, hq, Int.gcd_dvd_right]
      simpa only [htest₁, htest₂, one_mul] using
        Finset.single_le_sum (f := fun d => test d p.1 * test d p.2)
          (fun d _ => mul_nonneg (hnon d _) (hnon d _)) (Finset.mem_Ioc.mpr ⟨hg, hgD⟩ :
            g ∈ Ds)
    · exact Finset.sum_nonneg (fun d _ => mul_nonneg (hnon d _) (hnon d _))
  have hprod (d : ℕ) :
      (𝔼 p : I × I, test d p.1 * test d p.2) = (𝔼 i, test d i)^2 := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp_rw [← Finset.mul_expect, ← Finset.expect_mul]
    rw [pow_two]
  calc
    _ ≤ 𝔼 p : I × I, ∑ d ∈ Ds, test d p.1 * test d p.2 :=
      Finset.expect_le_expect fun p _ => hpoint p
    _ = ∑ d ∈ Ds, (𝔼 i, test d i)^2 := by rw [Finset.expect_sum_comm]; simp_rw [hprod]
    _ ≤ ∑ d ∈ Ds, (2 * D * ρ)^2 * ((d : ℝ)⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← mul_pow, ← div_eq_mul_inv]
      refine pow_le_pow_left₀ (Finset.expect_nonneg fun i _ => ?_) ?_ 2
      · dsimp [test]; split <;> norm_num
      · exact divisibility_probability φ D hD ρ hρ hφ
          (hB.trans (Finset.mem_Ioc.mp hd).1)
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inverse_square_tail B D hB) (sq_nonneg _)

private def coefficientInterval (H : ℝ) : Finset ℤ := Finset.Icc ⌈-2 * H⌉ ⌊2 * H⌋

private theorem coefficientInterval_card {H : ℝ} (hH : 1 ≤ H) :
    H ≤ ((coefficientInterval H).card : ℝ) := by
  have he : coefficientInterval H = Finset.Icc (-⌊2 * H⌋) ⌊2 * H⌋ := by
    simp [coefficientInterval, ← Int.ceil_neg]
  rw [he, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg]
  · have ht := Int.lt_floor_add_one (2 * H)
    push_cast
    linarith
  · have hh : 0 ≤ ⌊2 * H⌋ := Int.floor_nonneg.mpr (by linarith)
    omega

private def shortCoefficient {s : ℕ} (hs : 0 < s)
    (j : Option {ω : CubeVertex s // ω ≠ ∅}) (u : Fin s → ℤ) : ℤ :=
  j.elim (u ⟨0, hs⟩) (fun ω => coefficient u ω.val)

private theorem shortCoefficient_fiber {s : ℕ} (hs : 0 < s) (A : Finset ℤ)
    (j : Option {ω : CubeVertex s // ω ≠ ∅}) (v : ℤ) :
    ((Finset.univ.filter (fun u : Fin s → (↥A) =>
      shortCoefficient hs j (fun i => (u i).val) = v)).card : ℝ) * (A.card : ℝ) ≤
      (Fintype.card (Fin s → (↥A)) : ℝ) := by
  cases j with
  | none => exact short_first_fiber hs A v
  | some ω =>
    obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ω.prop
    exact cube_coefficient_fiber A ω.val j hj v

private theorem shortCoefficient_abs {s : ℕ} (hs : 0 < s) {H : ℝ} (hH : 0 ≤ H)
    (j : Option {ω : CubeVertex s // ω ≠ ∅}) (u : Fin s → (↥(coefficientInterval H))) :
    |(shortCoefficient hs j (fun i => (u i).val) : ℝ)| ≤ 2 * s * H := by
  have hcoord (i : Fin s) : |((u i).val : ℝ)| ≤ 2 * H := by
    have hu := Finset.mem_Icc.mp (u i).prop
    exact abs_le.mpr ⟨(Int.le_ceil _).trans (Int.cast_le.mpr hu.1) |>.trans_eq' (by ring),
      (Int.cast_le.mpr hu.2).trans (Int.floor_le _)⟩
  cases j with
  | none =>
    exact (hcoord _).trans (by
      have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith)
  | some ω =>
    change |((∑ i ∈ ω.val, (u i).val : ℤ) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ ∑ i ∈ ω.val, |((u i).val : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ ω.val, 2 * H := Finset.sum_le_sum fun i _ => hcoord i
      _ ≤ _ := by
        have hc : (ω.val.card : ℝ) ≤ s := by
          exact_mod_cast (Finset.card_le_univ (s := ω.val) |>.trans_eq (Fintype.card_fin _))
        simp
        nlinarith

private def shortPairGood (H : ℝ) (B : ℕ) (z z' : ℤ) : Prop :=
  z ≠ 0 ∧ H / B ≤ |(z' : ℝ)| ∧ Int.gcd z z' ≤ B

open Classical in
private theorem short_pair_bad {s : ℕ} (hs : 0 < s) {H : ℝ} (hH : 1 ≤ H)
    (B : ℕ) (hB : 0 < B) (hBH : (B : ℝ) ≤ H)
    (j : Option {ω : CubeVertex s // ω ≠ ∅}) :
    let I := Fin s → (↥(coefficientInterval H))
    let φ (u : I) := shortCoefficient hs j (fun i => (u i).val)
    (𝔼 p : I × I, if shortPairGood H B (φ p.1) (φ p.2) then (0 : ℝ) else 1) ≤
      (16 * (s : ℝ)^2 + 4) / B := by
  classical
  let A := coefficientInterval H
  let I := Fin s → (↥A)
  let φ (u : I) := shortCoefficient hs j (fun i => (u i).val)
  have hA : 0 < (A.card : ℝ) := (zero_lt_one.trans_le hH).trans_le (coefficientInterval_card hH)
  have hne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA)
  have : Nonempty I := ⟨fun _ => hne.to_subtype.some⟩
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hφ z : (𝔼 u : I, if φ u = z then (1 : ℝ) else 0) ≤ H⁻¹ := by
    rw [expect_indicator_eq_card, div_le_iff₀ hcard]
    have h := shortCoefficient_fiber hs A j z
    have h' := mul_le_mul_of_nonneg_left (coefficientInterval_card hH)
      (show 0 ≤ ((Finset.univ.filter (fun u : I => φ u = z)).card : ℝ) by positivity)
    exact (le_inv_mul_iff₀ (zero_lt_one.trans_le hH)).2
      (by simpa only [mul_comm] using h'.trans h)
  let D := ⌊2 * (s : ℝ) * H⌋₊
  have hD (u : I) : -(D : ℤ) ≤ φ u ∧ φ u ≤ (D : ℤ) := by
    have h := shortCoefficient_abs hs (zero_le_one.trans hH) j u
    have hh : (φ u).natAbs ≤ D := Nat.le_floor (by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact h)
    omega
  have hDle : (D : ℝ) ≤ 2 * s * H := Nat.floor_le (by positivity)
  let a := H / (B : ℝ)
  let S : Finset ℤ := Finset.Icc (-⌊a⌋) ⌊a⌋
  have ha : 0 < a := by positivity
  have hS (v : ℤ) (hv : |(v : ℝ)| < a) : v ∈ S := by
    have h := Int.le_floor.mpr (by simpa only [Int.cast_abs] using hv.le : ((|v| : ℤ) : ℝ) ≤ a)
    exact Finset.mem_Icc.mpr (abs_le.mp h)
  have hScard : (S.card : ℝ) ≤ 2 * a + 1 := by
    dsimp [S]
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by have h := Int.floor_nonneg.mpr ha.le; omega)]
    push_cast
    linarith [Int.floor_le a]
  have hsmall : (𝔼 u : I, if |(φ u : ℝ)| < a then (1 : ℝ) else 0) ≤
      (2 * a + 1) * H⁻¹ := by
    calc
      _ ≤ 𝔼 u : I, if φ u ∈ S then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun u _ => by
          split <;> rename_i h
          · simp [hS _ h]
          · split <;> norm_num
      _ ≤ _ := (expect_mem_le φ _ hφ S).trans (mul_le_mul_of_nonneg_right hScard (by positivity))
  have hpoint (p : I × I) :
      (if shortPairGood H B (φ p.1) (φ p.2) then (0 : ℝ) else 1) ≤
        (if φ p.1 = 0 then 1 else 0) + (if |(φ p.2 : ℝ)| < a then 1 else 0) +
        (if φ p.1 ≠ 0 ∧ φ p.2 ≠ 0 ∧ B < Int.gcd (φ p.1) (φ p.2) then 1 else 0) := by
    by_cases h1 : φ p.1 = 0
    · simp [shortPairGood, h1]; split <;> norm_num
    by_cases h2 : |(φ p.2 : ℝ)| < a
    · have hng : ¬shortPairGood H B (φ p.1) (φ p.2) := fun h => h2.not_ge h.2.1
      simp [hng, h1, h2]; split <;> norm_num
    have h2' : φ p.2 ≠ 0 := by
      intro he
      exact h2 (by simpa [he] using ha)
    by_cases h3 : Int.gcd (φ p.1) (φ p.2) ≤ B
    · simp [shortPairGood, h1, h2, le_of_not_gt h2, h3, a] at ⊢
      split <;> norm_num
    · simp [shortPairGood, h1, h2, h2', h3, lt_of_not_ge h3]
  have h1 : (𝔼 p : I × I, if φ p.1 = 0 then (1 : ℝ) else 0) ≤ H⁻¹ := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    change (𝔼 u : I, 𝔼 _v : I, if φ u = 0 then (1 : ℝ) else 0) ≤ _
    simp_rw [Fintype.expect_const]
    exact hφ 0
  have h2 : (𝔼 p : I × I, if |(φ p.2 : ℝ)| < a then (1 : ℝ) else 0) ≤ (2*a+1)*H⁻¹ := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    change (𝔼 _u : I, 𝔼 v : I, if |(φ v : ℝ)| < a then (1 : ℝ) else 0) ≤ _
    rw [Fintype.expect_const]
    exact hsmall
  have h3 := large_gcd_probability φ D B hB hD H⁻¹ (by positivity) hφ
  have h := Finset.expect_le_expect (s := Finset.univ) (fun p _ => hpoint p)
  simp only [Finset.expect_add_distrib] at h
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hHi : H⁻¹ ≤ (B : ℝ)⁻¹ := inv_anti₀ hB' hBH
  have hterm : (2*a+1)*H⁻¹ = 2 / B + H⁻¹ := by dsimp [a]; field_simp
  have hterm' : (2 * (D : ℝ) * H⁻¹)^2 / B ≤ 16 * (s : ℝ)^2 / B := by
    apply div_le_div_of_nonneg_right _ hB'.le
    have hmul : 2 * (D : ℝ) * H⁻¹ ≤ 4 * (s : ℝ) := by
      calc
        _ ≤ 2 * (2 * s * H) * H⁻¹ := by gcongr
        _ = _ := by field_simp; ring
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (D : ℝ) * H⁻¹) hmul 2]
  dsimp only
  refine h.trans ?_
  have hfinal := add_le_add (add_le_add h1 h2) (h3.trans hterm')
  rw [hterm] at hfinal
  exact hfinal.trans (by simp only [div_eq_mul_inv] at *; linarith)


private theorem short_pair_mass {N : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (hH : 1 ≤ (N : ℝ) / P) (hHP : (N : ℝ) / P < P) {B : ℕ} (hB : 0 < B)
    {z z' : ℤ} (hg : shortPairGood ((N : ℝ) / P) B z z') (v : ℤ) :
    let T := ConcatenationSpec.multisetDifference (direction z ⌊P⌋₊) (direction z' ⌊P⌋₊)
    ((Finset.univ.filter (fun a : Draw T => drawValue T a = v)).card : ℝ) ≤
      ((6 * (B : ℝ)^2) / (N : ℝ)) * (Fintype.card (Draw T) : ℝ) := by
  let H := (N : ℝ) / P
  let L := ⌊P⌋₊
  have hP' : 0 < P := by linarith
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn : H * P = (N : ℝ) := div_mul_cancel₀ _ hP'.ne'
  have hn' : 0 < (N : ℝ) := hn ▸ mul_pos hH' hP'
  have hL₀ : P / 2 ≤ (L : ℝ) := by
    have hh := Nat.lt_floor_add_one P
    change P < (L : ℝ) + 1 at hh
    linarith
  have hL' : 0 < (L : ℝ) := by linarith
  have hL : 0 < L := by exact_mod_cast hL'
  obtain ⟨hz,hz'₀,hg'⟩ := hg
  have hz' : z' ≠ 0 := by
    intro he
    exact (div_pos hH' hB').not_ge (by simpa [he] using hz'₀)
  have hz'' : H / B ≤ (z'.natAbs : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, H] using hz'₀
  refine (direction_difference_mass_bound z z' hz hz' hL v).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : (L : ℝ)⁻¹ ^ 2 ≤ 4 / (N : ℝ) := by
    rw [inv_pow]
    have hp : (N : ℝ) / 4 ≤ (L : ℝ)^2 := by
      have hm := mul_le_mul hL₀ hL₀ (by positivity : 0 ≤ P / 2) hL'.le
      rw [← hn]
      nlinarith [mul_le_mul_of_nonneg_right hHP.le hP'.le]
    rw [show (4 : ℝ) / N = ((N : ℝ) / 4)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hp
  have h2 : (Int.gcd z z' : ℝ) / ((L : ℝ) * z'.natAbs) ≤ 2 * (B : ℝ)^2 / N := by
    have hden : (N : ℝ) / (2*B) ≤ (L : ℝ) * z'.natAbs := by
      rw [← hn, show H * P / (2 * (B : ℝ)) = (P/2) * (H/B) by ring]
      exact mul_le_mul hL₀ hz'' (by positivity) hL'.le
    have he : (B : ℝ) / ((N : ℝ) / (2*B)) = 2 * (B : ℝ)^2 / N := by field_simp
    rw [← he]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hg') (by positivity)).trans
      (div_le_div_of_nonneg_left hB'.le (by positivity) hden)
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  nlinarith

/-- The exact product sample underlying the short-regime boxes. -/
private def shortVectorEquiv (s : ℕ) (H : ℝ) :
    (↥(vectors s H)) ≃ (Fin s → (↥(coefficientInterval H))) where
  toFun u i := ⟨u.val i, Fintype.mem_piFinset.mp u.prop i⟩
  invFun u := ⟨fun i => (u i).val, Fintype.mem_piFinset.mpr fun i => (u i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem short_gowers_moment (s : ℕ) (hs : 0 < s) :
    ∃ (D p : ℕ) (c : ℝ), 0 < p ∧ 0 < c ∧
      ∀ (N : ℕ) (P : ℝ) (B : ℕ), 0 < N → 2 ≤ P → 0 < B →
      (B : ℝ) ≤ (N : ℝ) / P → (N : ℝ) / P < P →
      ∀ (f : IntegerSequence), (∀ n ∈ (sample N).integers, ‖f n‖ ≤ 1) →
      ∀ δ : ℝ, 0 ≤ δ →
        δ * N ≤ finiteAverage (vectors s ((N : ℝ) / P)) (fun u => shortBox s hs P u (truncate N f)) →
        2 * (D * ((16*(s : ℝ)^2+4) / B)) < c * δ ^ p →
        ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
          (c * δ ^ p / 2) ^ 2 ≤ (6 * (B : ℝ)^2) ^ k *
            (CubeSpec.intervalCubeMean (j := k+1) (sample N) (fun _ => f)).re := by
  classical
  let J := Option {ω : CubeVertex s // ω ≠ ∅}
  let e := Fintype.equivFin J
  obtain ⟨D,p,c,hp,hc,happly⟩ := concatenated_moment (Fintype.card J)
    Fintype.card_pos (2*s) (by positivity)
  refine ⟨D,p,c,hp,hc,?_⟩
  intro N P B hN hP hB hBH hHP f hf δ hδ hm hlarge
  let H := (N : ℝ) / P
  have hH : 1 ≤ H := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans hBH
  let A := coefficientInterval H
  let I := Fin s → (↥A)
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast ((zero_lt_one.trans_le hH).trans_le (coefficientInterval_card hH))
  have : Nonempty I := ⟨fun _ => hA.to_subtype.some⟩
  let coeff (j : Fin (Fintype.card J)) (u : I) := shortCoefficient hs (e.symm j) (fun i => (u i).val)
  let K (j : Fin (Fintype.card J)) (u : I) := direction (coeff j u) ⌊P⌋₊
  have hL : 0 < ⌊P⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hne (j : Fin (Fintype.card J)) (u : I) : K j u ≠ 0 := by
    have h : coeff j u ∈ K j u := by
      apply Multiset.mem_map.mpr
      refine ⟨1, Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩), ?_⟩
      simp
    exact fun he => by simp [he] at h
  have hsize (j : Fin (Fintype.card J)) (u : I) (x : ℤ) (hx : x ∈ K j u) :
      (|x| : ℝ) ≤ 2*s*N := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have ha' := (Finset.mem_Icc.mp (Finset.mem_val.mp ha)).2
    have hP' : 0 < P := by linarith
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
    calc
      _ ≤ (2 * s * H) * P := mul_le_mul (shortCoefficient_abs hs (by positivity) (e.symm j) u)
        ((Nat.cast_le.mpr ha').trans (Nat.floor_le hP'.le)) (by positivity) (by positivity)
      _ = _ := by dsimp [H]; field_simp
  have hmean : δ * N ≤ 𝔼 u : I, (CubeSpec.integerBox (fun j => K j u) (truncate N f)).re := by
    let V := vectors s H
    let e' := shortVectorEquiv s H
    rw [← Fintype.expect_equiv e' (fun u => shortBox s hs P u.val (truncate N f)) _
      (fun u => rfl)]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    have he := Finset.sum_coe_sort V (fun u => shortBox s hs P u (truncate N f))
    refine le_trans ?_ (le_of_eq (congrArg (fun x : ℝ => x / V.card) he.symm))
    rw [finiteAverage, Finset.expect_eq_sum_div_card] at hm
    exact hm
  refine happly N hN K f hf hne hsize δ _ _ hδ (by positivity) (by positivity) hmean hlarge
    (fun j p => shortPairGood H B (coeff j p.1) (coeff j p.2)) ?_ ?_
  · intro j
    exact short_pair_bad hs hH B hB hBH (e.symm j)
  · intro j p hp v
    exact short_pair_mass hP hH hHP hB hp v


private theorem window_quotient_large {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    {N : ι → ℕ} (hs : QuantSpec.GrowthRegime l t h P) {a : ℝ} (ha : 0 < a) {j : ℕ}
    (hj : 1 ≤ j) (hN : ∀ᶠ i in l, a * (h i * P i ^ j) ≤ (N i : ℝ)) (R : ℝ) :
    ∀ᶠ i in l, Real.exp (t i ^ R) ≤ (N i : ℝ) / P i := by
  filter_upwards [hN, hs.2.1, log_h_ge_rpow hs (max 0 (max R 0)+1),
    eventual_absorb_power hs.1 1 0 R 0 (-Real.log a) zero_le_one le_rfl] with i hN hp hh hR
  have hP : 0 < P i := zero_lt_one.trans hp.2
  have hwin : a * h i ≤ (N i : ℝ) / P i := by
    rw [le_div_iff₀ hP, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hp.2.le (by omega)) (by linarith [hp.1])) ha.le).trans hN
  refine le_trans ?_ hwin
  rw [← Real.exp_log ha, ← Real.exp_log (zero_lt_one.trans hp.1), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [one_mul, zero_mul, add_zero] at hR
  linarith [hR.trans hh]

private theorem short_regime_gowers.{w,u,v} (shortBoxes : DenseBoxesSpec.shortBoxesStatement.{w,u,v})
    (d₀ : ℕ) : ∃ D : ℕ, ∀ {ι : Type w} {l : Filter ι} {t h P X : ι → ℝ}
    {N : ι → ℕ} {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} {J j : ℕ}
    {f : ι → IntegerSequence} {B : ι → ℕ → IntegerSequence},
    DenseBoxesSpec.hypotheses.{w,u,v} l t h P X N primes ν d₀ J j f B →
    ∃ R : ℕ, ∀ᶠ i in l, (N i : ℝ) / P i < P i → ∃ k : ℕ, 0 < k ∧ k ≤ D ∧
      Real.exp (-(t i ^ R)) ≤ CubeSpec.intervalGowers (k+1) (sample (N i)) (f i) := by
  let s := max 2 (d₀+1)
  have hs : 0 < s := by dsimp [s]; omega
  obtain ⟨D,p,c,_,hc,hgeom⟩ := short_gowers_moment s hs
  refine ⟨D, ?_⟩
  intro ι l t h P X N primes ν J j f B H
  obtain ⟨C, hC, hboxes⟩ := shortBoxes l t h P X N primes ν d₀ J j f B H
  have hg := H.1.1
  obtain ⟨a, b, ha, hab, hlength⟩ := H.2.2.2.1
  obtain ⟨Cf, _, hfn⟩ := H.2.2.2.2
  let K : ℝ := 16 * (s : ℝ)^2 + 4
  obtain ⟨R₁, hR₁⟩ := eventual_exp_lower hg.1 C p (c / (4 * (D + 1) * K))
    (Nat.cast_nonneg _) (by dsimp [K]; positivity)
  let U := max C (R₁ : ℝ)
  obtain ⟨R, hR⟩ := eventual_exp_lower hg.1 U (2 * p + 2 * D)
    ((c / 2)^2 / (6:ℝ)^D) (by positivity) (by positivity)
  have hPlarge : ∀ᶠ i in l, 2 ≤ P i := by
    filter_upwards [(tendsto_order.mp (LocalUniformity.Quant.comparison_length l t h P hg)).2 1
        zero_lt_one, hg.2.1, log_h_ge_rpow hg 1, hg.1.eventually_ge_atTop 2]
      with i hratio hi hh ht
    change h i / P i < 1 at hratio
    rw [Real.rpow_one] at hh
    have hht := Real.exp_le_exp.mpr (ht.trans hh)
    rw [Real.exp_log (zero_lt_one.trans hi.1)] at hht
    have hP' := (div_lt_iff₀ (zero_lt_one.trans hi.2)).mp hratio
    rw [one_mul] at hP'
    linarith [Real.add_one_le_exp 2]
  refine ⟨R, ?_⟩
  filter_upwards [hboxes, hfn, hPlarge, length_enough hg ha H.2.1
    (hlength.mono fun _ hi => hi.1) 0, hR₁, hR,
    window_quotient_large hg ha H.2.1 (hlength.mono fun _ hi => hi.1) R₁,
    hg.1.eventually_ge_atTop 1] with i hbox hfb hP hn hsmall hthreshold hwin hti hshort
  let δ := Real.exp (-(t i ^ C))
  let E := Real.exp (t i ^ R₁)
  let L := ⌊E⌋₊
  have hE : 2 ≤ E := by
    have hh : (1 : ℝ) ≤ t i ^ R₁ := one_le_pow₀ hti
    exact (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hh)
  have hEL : E/2 ≤ (L : ℝ) := by
    have hh := Nat.lt_floor_add_one E
    change _ < (L : ℝ) + 1 at hh
    linarith
  have hL : 0 < L := by exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have hLE : (L : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
  have hx : δ ^ p = Real.exp (-((p : ℝ) * t i ^ C)) := by
    dsimp [δ]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlarge : 2 * ((D : ℝ) * (K / L)) < c * δ ^ p := by
    rw [← hx] at hsmall
    have hL0 : 0 < (L : ℝ) := by exact_mod_cast hL
    have hK : 0 < K := by dsimp [K]; positivity
    calc
      _ = (2 * D * K) * (L : ℝ)⁻¹ := by ring
      _ ≤ (2 * D * K) * (E/2)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by linarith) hEL) (by positivity)
      _ = (4 * (D : ℝ) * K) * E⁻¹ := by ring
      _ ≤ (4 * ((D : ℝ)+1) * K) * E⁻¹ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by dsimp [E]; positivity)
      _ < _ := by
        have hh := mul_lt_mul_of_pos_left (by simpa [E, Real.exp_neg] using hsmall :
          E⁻¹ < c / (4 * ((D : ℝ)+1) * K) * δ ^ p)
          (show 0 < 4 * ((D : ℝ)+1) * K by positivity)
        exact hh.trans_eq (by field_simp)
  have hbox' : δ * (N i : ℝ) ≤ finiteAverage (vectors s ((N i : ℝ) / P i)) (fun u =>
      shortBox s hs (P i) u (truncate (N i) (f i))) := by
    simpa [δ, Real.exp_neg, div_eq_mul_inv, mul_comm] using hbox hshort
  obtain ⟨k,hk,hkD,hm⟩ := hgeom (N i) (P i) L hn.1 hP hL (hLE.trans (by simpa [E, Real.rpow_natCast] using hwin)) hshort
    (f i) hfb.1 δ (Real.exp_pos _).le hbox' hlarge
  refine ⟨k,hk,hkD,intervalGowers_ge_moment _ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans hti) _))) ?_⟩
  let mean := (CubeSpec.intervalCubeMean (j := k+1) (sample (N i)) (fun _ => f i)).re
  have hmean : 0 ≤ mean := (Box.intervalCube_nonneg (I := sample (N i)) (f := f i)
      (j := k+1) (by omega)).2
  have hQ : (6 * (L : ℝ)^2)^k ≤ (6 : ℝ)^D * Real.exp (2 * D * t i ^ (R₁ : ℝ)) := by
    have hQ' : 6 * (L : ℝ)^2 ≤ 6 * E^2 := by gcongr
    calc
      _ ≤ (6 * E^2)^k := pow_le_pow_left₀ (by positivity) hQ' k
      _ ≤ (6 * E^2)^D := pow_le_pow_right₀ (by nlinarith) hkD
      _ = _ := by
        rw [mul_pow, ← pow_mul, Real.rpow_natCast, show E = Real.exp (t i ^ R₁) from rfl,
          ← Real.exp_nat_mul]
        push_cast
        ring
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hQ hmean)
  have htC := Real.rpow_le_rpow_of_exponent_le hti (le_max_left C (R₁:ℝ))
  have htR := Real.rpow_le_rpow_of_exponent_le hti (le_max_right C (R₁:ℝ))
  refine hthreshold.le.trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (6:ℝ)^D)).mpr
  have hE₀ : 0 < Real.exp (2 * (D : ℝ) * t i ^ (R₁ : ℝ)) := Real.exp_pos _
  apply le_of_mul_le_mul_right _ hE₀
  calc
    _ ≤ (c * δ ^ p / 2) ^ 2 := by
      rw [hx, show (c * Real.exp (-((p : ℝ) * t i ^ C)) / 2)^2 =
          (c/2)^2 * Real.exp (-(2 * (p:ℝ) * t i ^ C)) by
        rw [show -(2 * (p:ℝ) * t i ^ C) =
          (-((p:ℝ) * t i ^ C)) + (-((p:ℝ) * t i ^ C)) by ring, Real.exp_add]
        ring]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ _ := by simpa only [mul_comm, mul_left_comm, mul_assoc] using hm'


/-- Lemma 3.1 with the moving-threshold inverse theorem as an explicit premise. -/
theorem all_residues_conditional.{w,u,v} (inverse : ResultISpec.movingThresholdStatement) :
    AllResiduesSpec.allResiduesStatement.{w,u,v} := by
  intro d₀
  obtain ⟨D₁, h₁⟩ := long_regime_gowers.{w,u,v} DenseBoxes.long_boxes d₀
  obtain ⟨D₂, h₂⟩ := short_regime_gowers.{w,u,v} DenseBoxes.short_boxes d₀
  refine ⟨max D₁ D₂, ?_⟩
  intro ι l t h P X N primes ν J j f B H
  obtain ⟨R₁, hlong⟩ := h₁ H
  obtain ⟨R₂, hshort⟩ := h₂ H
  obtain ⟨a, b, ha, hab, hlength⟩ := H.2.2.2.1
  obtain ⟨Cf, _, hf⟩ := H.2.2.2.2
  have hg := H.1.1
  have hnorm : ∀ᶠ i in l, ∃ k : ℕ, 0 < k ∧ k ≤ max D₁ D₂ ∧
      Real.exp (-(t i ^ max R₁ R₂)) ≤ CubeSpec.intervalGowers (k+1)
        (sample (N i)) (f i) := by
    filter_upwards [hlong, hshort, hg.1.eventually_ge_atTop 1] with i hl hs hi
    by_cases h : P i ≤ (N i : ℝ) / P i
    · obtain ⟨k, hk, hkD, hn⟩ := hl h
      exact ⟨k, hk, hkD.trans (le_max_left _ _),
        (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hi (le_max_left _ _)))).trans hn⟩
    · obtain ⟨k, hk, hkD, hn⟩ := hs (lt_of_not_ge h)
      exact ⟨k, hk, hkD.trans (le_max_right _ _),
        (Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hi (le_max_right _ _)))).trans hn⟩
  exact controlled_of_gowers inverse hg.1
    (length_enough hg ha H.2.1 (hlength.mono fun _ hi => hi.1))
    (hf.mono fun _ hi => hi.1) hnorm


end
end LocalUniformity.AllResidues

universe v8_closure_6a8d1700163fa56d_u0 v8_closure_6a8d1700163fa56d_u1 v8_closure_6a8d1700163fa56d_u2
theorem _root_.«LocalUniformity».«AllResidues».«all_residues» : _root_.«LocalUniformity».«AllResiduesSpec».«allResiduesStatement».{v8_closure_6a8d1700163fa56d_u0, v8_closure_6a8d1700163fa56d_u1, v8_closure_6a8d1700163fa56d_u2} :=
  @_root_.«LocalUniformity».«AllResidues».«all_residues_conditional».{v8_closure_6a8d1700163fa56d_u0, v8_closure_6a8d1700163fa56d_u1, v8_closure_6a8d1700163fa56d_u2} (@_root_.«LocalUniformity».«ResultI».«movingThreshold»)
