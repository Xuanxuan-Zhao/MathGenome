import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Walk
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpClosed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SelfComparison
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PolynomialCRT
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Walk

open SpClosedSpec SpRecordsSpec Filter CoefSpec
open FilteredNilmanifold (dilate)

universe u v w z

noncomputable section

open private eventually_band_logs from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpClosed
open private coeffHeight_le nat_le_base_pow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
open private height_mul grid_multiple grid_dilate grid_mul grid_inv
  log_coords_coeff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SelfComparison

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

private theorem rescaledHeight (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) {H M : ℝ} {f : ℝ → N.G}
    (hf : F.IsAdapted f) (h : height k basis H f ≤ M) :
    HasRescaledHeightAtMost F basis H M f := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨hM, hc⟩ := coeffHeight_le.mp h
  refine ⟨hM, ⟨p, rfl⟩, fun i => H ^ (i : ℕ) • p.coefficient i, ?_, ?_⟩
  · intro i l
    specialize hc i (Nat.le_of_lt_succ i.isLt) l
    rw [log_coords_coeff basis F p i l] at hc
    simpa [mul_comm] using hc
  · intro t
    rw [FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism N).1]
    simp [mul_pow, mul_comm H, mul_smul]

/-- The transition between the left factors equals a product of the right
factors on the whole real line, and hence samples on the product grid. -/
private theorem edgeConstant
    (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (A H M : ℝ)
    (hmodel : GridDSpec.ControlledModel X Λ basis A)
    {p q m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {T₁ T₂ ρ₁ ρ₂ E γ : ℝ → N.G}
    (hρ₁ : X.OnGrid (m₁ : ℝ) Λ ρ₁) (hρ₂ : X.OnGrid (m₂ : ℝ) Λ ρ₂)
    (hγ : X.OnGrid 1 Λ γ)
    (hcompare : ∀ t, dilate (q : ℝ) T₁ t * dilate (q : ℝ) ρ₁ t =
        E t * (dilate (p : ℝ) T₂ t * dilate (p : ℝ) ρ₂ t) * γ t)
    (hheight : height k basis H ((dilate (p : ℝ) T₂)⁻¹ * E⁻¹ * dilate (q : ℝ) T₁) ≤ M)
    (hH : A * (k.factorial : ℝ) * (m₁ : ℝ) * (m₂ : ℝ) * M < H)
    (hM : 0 ≤ M) :
    ∃ edgeValue : Λ, ∀ t,
      dilate (q : ℝ) T₁ t = E t * dilate (p : ℝ) T₂ t * (edgeValue : N.G) ∧
      dilate (q : ℝ) ρ₁ t = (edgeValue : N.G)⁻¹ * dilate (p : ℝ) ρ₂ t * γ t := by
  let F := X.toFilteredLieGroup
  let L := (dilate (p : ℝ) T₂)⁻¹ * E⁻¹ * dilate (q : ℝ) T₁
  let m := m₁ * m₂
  have hEq (t : ℝ) : L t =
      dilate (p : ℝ) ρ₂ t * γ t * (dilate (q : ℝ) ρ₁ t)⁻¹ := by
    change (dilate (p : ℝ) T₂ t)⁻¹ * (E t)⁻¹ * dilate (q : ℝ) T₁ t = _
    convert congrArg (fun x => (dilate (p : ℝ) T₂ t)⁻¹ * (E t)⁻¹ * x *
      (dilate (q : ℝ) ρ₁ t)⁻¹) (hcompare t) using 1 <;> group
  have h₁ := grid_dilate F Λ m₁ q ρ₁ hρ₁
  have h₂ := grid_dilate F Λ m₂ p ρ₂ hρ₂
  have h₁' := grid_multiple F Λ m₁ m (dvd_mul_right m₁ m₂) _ h₁
  have h₂' := grid_multiple F Λ m₂ m (dvd_mul_left m₂ m₁) _ h₂
  have hγ' := grid_multiple F Λ 1 m (one_dvd m) γ (by simpa using hγ)
  have hgrid : F.OnGrid (m : ℝ) Λ L := by
    rw [show L = dilate (p : ℝ) ρ₂ * γ * (dilate (q : ℝ) ρ₁)⁻¹ from funext hEq]
    exact grid_mul F Λ m _ _ (grid_mul F Λ m _ _ h₂' hγ') (grid_inv F Λ m _ h₁')
  obtain ⟨b₀, _, hb₀, hcoeff⟩ := Coef.ambientGrid X Λ basis A hmodel
  have hthreshold : ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H := by
    refine lt_of_le_of_lt ?_ hH
    push_cast [m]
    have h := mul_le_mul_of_nonneg_right hb₀
      (show 0 ≤ (k.factorial : ℝ) * (m₁ : ℝ) * (m₂ : ℝ) * M by positivity)
    simpa only [mul_assoc] using h
  have hconst := (hcoeff m L (Nat.mul_pos hm₁ hm₂) hgrid).2 H M hheight hthreshold
  have hΛ : L 0 ∈ Λ := by simpa using hgrid.2 0
  refine ⟨⟨L 0, hΛ⟩, fun t => ⟨?_, ?_⟩⟩
  · have h := congrArg (fun x => E t * dilate (p : ℝ) T₂ t * x) (hconst t)
    change E t * dilate (p : ℝ) T₂ t *
      ((dilate (p : ℝ) T₂ t)⁻¹ * (E t)⁻¹ * dilate (q : ℝ) T₁ t) = _ at h
    convert h using 1
    group
  · have h := congrArg (fun x => (L 0)⁻¹ * x * dilate (q : ℝ) ρ₁ t)
      ((hconst t).symm.trans (hEq t))
    convert h using 1
    group

set_option maxHeartbeats 800000 in
theorem split : WalkSpec.statement.{u,v,w,z} := by
  classical
  intro k d C' hC'
  obtain ⟨L, hwalk⟩ := SpClosed.selfComparison.{u,v,w,z} k d C' hC'
  obtain ⟨Cself, Dself, hself⟩ := SelfComparison.selfComparison.{u,v} k d
  obtain ⟨Q, hmul⟩ := height_mul.{u,v} k d
  obtain ⟨Cerr, _, herr⟩ := Coef.liftedError.{u,v} k
  let s := (L + 1) * Dself
  let l := 2 * k + s
  let r := 2 + 2 * k
  let b := ((l + r + 3) * Q + l + 3) * Q
  let limit := 1 + k.factorial + s + s + b
  let C_h := max ((L + 1) * Cself) (limit + 1)
  refine ⟨C_h, s, ?_⟩
  intro K c C C_V P B hc hV hB
  filter_upwards [hwalk K c C C_V P B hc hV hB, eventually_band_logs K, hB 1 zero_lt_one,
      eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (P.upper + 3),
      eventually_ge_atTop Cerr] with n hw hlogs hb hn₂ hnP hnC
  intro N X V E _ _ G A δ modelHeight j hN hcard hR hj hmin hmodel hmodelB hsmooth hlarge
  let H := liftLength A
  let F := X.toFilteredLieGroup
  have hn : 1 < n := hR.1
  have hn₀ : 0 ≤ n := by linarith
  have hH : 0 < H := mul_pos (by exact_mod_cast A.factor_pos) G.windows.length_pos
  have hT : 1 < G.T := hR.2.1
  have hTn : G.T ≤ n := by
    obtain ⟨_, hh⟩ := hlogs G.T hR.2.2.1 hR.2.2.2.1
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp
      (by linarith [Real.log_pos hT])
  have hB₁ : 1 ≤ B n := by linarith [hmodel.1]
  have hBn : B n ≤ n := by
    rw [Real.rpow_one] at hb
    exact hb.trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < n by linarith)])
  have hAn := hmodelB.trans hBn
  have hPow (i j : ℕ) (hij : i ≤ j) : n ^ i ≤ n ^ j := pow_le_pow_right₀ hn.le hij
  have hU : 2 ≤ n ^ (L + 1) :=
    hn₂.trans (by simpa using hPow 1 (L + 1) (by omega))
  have hAU : modelHeight ≤ n ^ (L + 1) :=
    hAn.trans (by simpa using hPow 1 (L + 1) (by omega))
  have hUH : (n ^ (L + 1)) ^ Cself ≤ H := by
    rw [← pow_mul]
    exact (hPow _ C_h (le_max_left _ _)).trans hlarge
  have hvertex (a : V) : ∃ (T ρ : ℝ → N.G) (m : ℕ),
      X.IsAdapted T ∧ height k G.basis H T ≤ n ^ s ∧
      IsLeastSamplingInteger F G.lattice ρ m ∧ (m : ℝ) ≤ n ^ s ∧
      ∀ t, A.trajectory a t = T t * ρ t := by
    obtain ⟨p, q, E₀, R, hp, hq, hpq, hpB, hqB, hE₀, heB, hR₀, hcomp⟩ :=
      hw X G A δ modelHeight j hN hcard hR hj hmin hmodel hmodelB hsmooth a
    have hLU := hPow L (L + 1) (by omega)
    obtain ⟨T, ρ, m, hTad, hTb, hm, hmB, hρ, hsplit⟩ :=
      hself X G.lattice G.basis modelHeight (n ^ (L + 1)) H p q 1
        (A.trajectory a) E₀ R hmodel hU hAU hUH hp hq hpq
        (hpB.trans hLU) (hqB.trans hLU) (by decide)
        (by simpa using (show (1 : ℝ) ≤ n ^ (L + 1) from by linarith))
        (A.adapted a) hE₀ (heB.trans hLU) (by simpa using hR₀) hcomp
    obtain ⟨m', hm', hρ', hleast, _⟩ :=
      PolynomialCRT.leastSamplingInteger F G.lattice ρ ⟨m, hm, hρ⟩
    refine ⟨T, ρ, m', hTad, ?_, ⟨hm', hρ', hleast⟩, ?_, hsplit⟩
    · simpa only [← pow_mul] using hTb
    · exact (Nat.cast_le.mpr (hleast m hm hρ)).trans (by simpa only [← pow_mul] using hmB)
  choose T ρ m had hheight hleast hm hfactor using hvertex
  have hEdge (e : E) : ∃ edgeValue : G.lattice, ∀ t,
      dilate (G.incidence.q e : ℝ) (T (G.incidence.src e)) t =
        liftError A e t * dilate (G.incidence.p e : ℝ) (T (G.incidence.dst e)) t * (edgeValue : N.G) ∧
      dilate (G.incidence.q e : ℝ) (ρ (G.incidence.src e)) t =
        (edgeValue : N.G)⁻¹ * dilate (G.incidence.p e : ℝ) (ρ (G.incidence.dst e)) t * A.rightFactor e t := by
    let src := G.incidence.src e
    let dst := G.incidence.dst e
    let q := G.incidence.q e
    let p := G.incidence.p e
    let err := liftError A e
    have hqpos : 0 < q := (G.comparison e).2.1.1.pos
    have hqT : (q : ℝ) ≤ 2 * G.T := (G.comparison e).2.1.2.2.le
    have hpT : (p : ℝ) ≤ 2 * G.T := (G.comparison e).1.2.2.le
    have h2T : 2 * G.T ≤ n ^ 2 := by nlinarith
    have hy := G.positions src
    rw [← hN] at hy
    let y := SpRelationSpec.position G.windows src
    have hypos : 0 ≤ y := (mul_nonneg P.lower_pos.le hn₀).trans hy.1
    have hybound : |y| ≤ P.upper * n := (abs_of_nonneg hypos).trans_le hy.2
    have hP : 0 < P.upper := P.lower_pos.trans_le P.lower_le_upper
    have hW : 1 + P.upper * n + 2 * G.T ≤ n ^ 2 := by nlinarith
    have herrB : height k G.basis H err ≤ n ^ r := by
      calc
        _ ≤ Cerr * B n * (1 + P.upper * n + 2 * G.T) ^ k :=
          herr F G.basis H (B n) y (P.upper * n) G.T q err hH hB₁ (by positivity)
            hybound (by exact_mod_cast hqpos) hqT (hsmooth e).1 (hsmooth e).2
        _ ≤ (n * n) * (n ^ 2) ^ k :=
          mul_le_mul (mul_le_mul hnC hBn (by linarith) hn₀)
            (pow_le_pow_left₀ (by positivity) hW _) (by positivity) (by positivity)
        _ = _ := by dsimp [r]; rw [pow_add, pow_mul, pow_two n]
    let left := dilate (p : ℝ) (T dst)
    let right := dilate (q : ℝ) (T src)
    have hleft : X.IsAdapted left := by
      change F.IsAdapted (fun t => T dst ((p : ℝ) * t))
      simpa only [add_zero] using Word.affine N k F (p : ℝ) 0 (T dst) (had dst)
    have hright : X.IsAdapted right := by
      change F.IsAdapted (fun t => T src ((q : ℝ) * t))
      simpa only [add_zero] using Word.affine N k F (q : ℝ) 0 (T src) (had src)
    have hdil (a : V) (z : ℕ) (hz : (z : ℝ) ≤ n ^ 2) :
        height k G.basis H (dilate (z : ℝ) (T a)) ≤ n ^ l := by
      refine (Coef.dilation F G.basis H z _ hH (had a)).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n ^ 2) ^ k * n ^ s :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ hn.le) hz) k)
            (hheight a) (zero_le_one.trans (le_max_left _ _)) (by positivity)
        _ = _ := by simp only [l, pow_add, pow_mul]
    have hg := Word.adaptedGroup N k F
    have hlInv := hg.2.2 _ hleft
    have heInv := hg.2.2 _ (hsmooth e).1
    have hlB : height k G.basis H left⁻¹ ≤ n ^ l := by
      rw [Coef.inverse F G.basis H left hH hleft]
      exact hdil dst p (hpT.trans h2T)
    have heB : height k G.basis H err⁻¹ ≤ n ^ r := by
      rw [Coef.inverse F G.basis H err hH (hsmooth e).1]
      exact herrB
    have hmuls := hmul X G.lattice G.basis modelHeight n H hmodel hAn hH
    have hprod := hmuls _ _ l r hlInv heInv hlB heB
    have hbound : height k G.basis H (left⁻¹ * err⁻¹ * right) ≤ n ^ b :=
      hmuls _ _ ((l + r + 3) * Q) l (hg.2.1 _ _ hlInv heInv) hright hprod
        (hdil src q (hqT.trans h2T))
    have hcut : modelHeight * (k.factorial : ℝ) * (m src : ℝ) * (m dst : ℝ) * n ^ b < H := by
      calc
        _ ≤ n * n ^ k.factorial * n ^ s * n ^ s * n ^ b :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul hAn (nat_le_base_pow hn₂ k.factorial) (by positivity) hn₀)
                (hm src) (by positivity) (by positivity))
              (hm dst) (by positivity) (by positivity))
            (by positivity)
        _ = n ^ limit := by simp only [limit, pow_add, pow_one]
        _ < n ^ (limit + 1) := pow_lt_pow_right₀ hn (by omega)
        _ ≤ H := (hPow _ C_h (le_max_right _ _)).trans hlarge
    refine edgeConstant X G.lattice G.basis modelHeight H (n ^ b) hmodel
      (hleast src).1 (hleast dst).1 (hleast src).2.1 (hleast dst).2.1 (A.sampled e)
      ?_ hbound hcut (by positivity)
    intro t
    have hcomp := A.comparison e t
    change A.trajectory src ((q : ℝ) * t) =
      err t * A.trajectory dst ((p : ℝ) * t) * A.rightFactor e t at hcomp
    simpa only [dilate, hfactor] using hcomp
  choose edgeValue hedge using hEdge
  refine ⟨T, ρ, m, edgeValue, ?_, hedge⟩
  intro a
  rw [← hN]
  exact ⟨rescaledHeight F G.basis (had a) (hheight a), hleast a, hm a, hfactor a⟩

end

end LocalUniformity.Walk
