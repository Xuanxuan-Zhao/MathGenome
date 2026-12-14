import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpReconstruct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositiveApproximation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.SpReconstruct

open SpReconstructSpec SpRecordsSpec
open scoped BigOperators

universe u v w z

noncomputable section

theorem returnToWindows : returnToWindowsStatement.{u,v,w,z} := by
  intro N k d X V E _ _ C G A labels Δ hcomp a q W c H L ρ hc hL hρ hflow
  dsimp only
  let P := (A.factor : ℝ)
  have hP : 0 < P := Nat.cast_pos.mpr A.factor_pos
  have hwindow (t : ℝ) (ht : t ∈ (SpRelationSpec.window G.windows a).points) :
      P * t ∈ (liftWindow A a).points := by
    have he : liftLength A * SpRelationSpec.position G.windows a = P * G.windows.left a := by
      unfold liftLength SpRelationSpec.position
      change P * G.windows.length * (G.windows.left a / G.windows.length) = _
      field_simp [G.windows.length_pos.ne']
    change G.windows.left a < t ∧ t ≤ G.windows.left a + G.windows.length at ht
    change liftLength A * SpRelationSpec.position G.windows a < P * t ∧
      P * t ≤ liftLength A * SpRelationSpec.position G.windows a + liftLength A
    rw [he]
    change P * G.windows.left a < P * t ∧
      P * t ≤ P * G.windows.left a + P * G.windows.length
    rw [← mul_add]
    exact ⟨mul_lt_mul_of_pos_left ht.1 hP, mul_le_mul_of_nonneg_left ht.2 hP.le⟩
  have hΔ := hcomp.2.2 a
  refine ⟨mul_pos hP hc, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨L', hder, hcoord⟩ := hL _ (hwindow t ht)
    have hlinear : HasDerivAt (fun t : ℝ => P * t) P t := by
      simpa using (hasDerivAt_id t).const_mul P
    have hder' : HasDerivAt (fun s : ℝ => (N.log (L s) : N.Model)) L' (P * t) := hder
    have hcompDeriv := HasDerivAt.scomp (F := N.Model) t hder' hlinear
    refine ⟨P • L', hcompDeriv, fun i => ⟨(hcoord i).1, ?_⟩⟩
    have hbound := (hcoord i).2
    change P * G.windows.length * |G.basis.repr L' i| ≤ H at hbound
    change G.windows.length * |G.basis.repr (P • L') i| ≤ H
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hP,
      mul_left_comm G.windows.length P, mul_assoc] using hbound
  · refine ⟨?_, ?_⟩
    · have ha := Word.affine N k X.toFilteredLieGroup P 0 ρ hρ.1
      simp only [add_zero] at ha
      exact (Word.adaptedGroup N k X.toFilteredLieGroup).2.1 _ _ ha
        ((Word.adaptedGroup N k X.toFilteredLieGroup).2.2 _ hΔ.1.1)
    · intro n
      apply G.lattice.mul_mem
      · have hp := hρ.2 ((A.factor : ℤ) * n)
        convert hp using 2
        push_cast
        ring
      · apply G.lattice.inv_mem
        have hp := hΔ.1.2 ((q : ℤ) * n)
        simpa using hp
  · intro t ht
    have hg := hΔ.2 t
    change A.trajectory a (P * t) = G.windows.trajectory a t * Δ a t at hg
    have hf := hflow _ (hwindow t ht)
    calc
      G.windows.trajectory a t = A.trajectory a (P * t) * (Δ a t)⁻¹ := by rw [hg]; simp
      _ = _ := by rw [hf, ← mul_assoc c P t, mul_comm c P, mul_assoc]

theorem decorationDenominator : decorationDenominatorStatement.{u,v,w,z} := by
  intro N k d X V E _ _ C G q b hq hb hlog σ hσ
  obtain ⟨p, hp⟩ := hσ.1
  refine ⟨p, hp, ?_⟩
  let c (j : ℕ) (i : Fin d) : ℝ :=
    if hj : j < k + 1 then G.basis.repr (p.coefficient ⟨j, hj⟩) i else 0
  have hc (t : ℝ) (i : Fin d) :
      NewtonGridSpec.evalCoefficients k c t i = G.basis.repr (N.log (σ t)) i := by
    rw [← hp]
    change _ = G.basis.repr (N.log (N.exp (∑ j : Fin (k + 1),
      t ^ (j : ℕ) • p.coefficient j))) i
    rw [(Bch.diffeomorphism N).1]
    simp only [NewtonGridSpec.evalCoefficients, Finset.sum_apply, Pi.smul_apply,
      map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by dsimp [c]; rw [ite_eq_left j.isLt]
  have hl (n : ℤ) (i : Fin d) :
      (b : ℝ) * NewtonGridSpec.evalCoefficients k c ((q : ℝ) * n) i ∈
        NewtonGridSpec.integerLattice := by
    rw [hc]
    obtain ⟨m, hm⟩ := hlog _ (hσ.2 n) i
    exact ⟨m, hm.symm⟩
  have hd := NewtonGrids.coefficientDenominators k d b q c hb hq hl
  intro j i
  obtain ⟨m, hm⟩ := hd j (Nat.lt_succ_iff.mp j.isLt) i
  have he : (m : ℝ) = ((b * q ^ k * k.factorial : ℕ) : ℝ) *
      G.basis.repr (p.coefficient j) i := by
    change (m : ℝ) = _ * c j i at hm
    dsimp [c] at hm
    rwa [ite_eq_left j.isLt] at hm
  refine ⟨m, ?_⟩
  rw [eq_div_iff (by positivity)]
  rw [he, mul_comm]

theorem decorationPeriod : decorationPeriodStatement.{u,v} := by
  intro s k
  obtain ⟨C, hcover⟩ := NormalSublattice.cover.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M X B b hs hM hB hb q hq
  obtain ⟨Xstar, Xplus, Bstar, Bplus, hFstar, _, hstar, hplus, hnormal, hfinite,
    hgrid, _, _, hchange, _, hrat, _, _, hperbound, hper, _⟩ :=
    hcover N d M X B b hs hM hB hb q hq
  let P := k.factorial * (Xstar.lattice.subgroupOf Xplus.lattice).index
  let _ := hfinite
  have hP : 0 < P := Nat.mul_pos (Nat.factorial_pos _)
    (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  refine ⟨Xstar, Xplus, Bstar, P, hFstar, hstar, hplus, hnormal, hfinite,
    hrat, hchange, hP, hperbound, ?_⟩
  intro p hp
  have hOn : X.OnGrid 1 Xplus.lattice p.eval := by
    refine ⟨⟨p, rfl⟩, fun n => ?_⟩
    let x := b.equivFun (∑ j : Fin (k + 1), (n : ℝ) ^ (j : ℕ) • p.coefficient j)
    have hx : x ∈ GridsSpec.DenominatorGrid d q := by
      intro i
      choose z hz using fun j => hp j i
      refine ⟨∑ j : Fin (k + 1), n ^ (j : ℕ) * z j, ?_⟩
      dsimp only [x, Module.Basis.equivFun_apply]
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, hz]
      apply Finset.sum_congr rfl
      intro j _
      have hq' : (q : ℝ) ≠ 0 := by positivity
      field_simp
    simpa [FilteredLieGroup.AdaptedPolynomial.eval, GridsSpec.expCoords, x] using (hgrid x hx).2
  exact ⟨hOn, hper p.eval hOn⟩

theorem groupedCoefficient : groupedCoefficientStatement := by
  classical
  intro Ω c hbound a ha
  let f (b x : ℝ) : ℂ := Complex.exp (((b - a : ℝ) : ℂ) * Complex.I * (x : ℂ))
  let R := ∑ b ∈ Ω.erase a, ‖c b‖ * (2 / |b - a|)
  let I (T b : ℝ) := ∫ x in (0 : ℝ)..T, c b * f b x
  have hcont (b : ℝ) : Continuous (fun x => c b * f b x) := by
    dsimp [f]
    fun_prop
  have hmod (x : ℝ) : (∑ b ∈ Ω, c b * f b x) =
      (∑ b ∈ Ω, c b * realTwist b (Real.exp x)) *
        Complex.exp ((-(a : ℂ)) * Complex.I * (x : ℂ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [realTwist, Real.log_exp, mul_assoc, ← Complex.exp_add]
    congr 1
    dsimp [f]
    congr 1
    push_cast
    ring
  have hsum (T : ℝ) (hT : 0 ≤ T) : ‖∑ b ∈ Ω, I T b‖ ≤ T := by
    rw [← intervalIntegral.integral_finsetSum (fun b _ => (hcont b).intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (C := 1) (f := fun x => ∑ b ∈ Ω, c b * f b x) (fun x _ => by
        rw [hmod, norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
        exact hbound _ (Real.exp_pos x))
    simpa [abs_of_nonneg hT] using h
  have hrest (T : ℝ) : ‖∑ b ∈ Ω.erase a, I T b‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b hb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb)
    have hne : ((b - a : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hba) Complex.I_ne_zero
    dsimp only [I]
    rw [intervalIntegral.integral_const_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp [f]
    rw [integral_exp_mul_complex hne, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (norm_sub_le _ _).trans_eq
    norm_num [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hdiag (T : ℝ) (hT : 0 ≤ T) : ‖I T a‖ = T * ‖c a‖ := by
    simp [I, f, intervalIntegral.integral_const, Real.norm_eq_abs, abs_of_nonneg hT, mul_comm]
  have hmain (T : ℝ) (hT : 0 ≤ T) : T * ‖c a‖ ≤ T + R := by
    rw [← hdiag T hT]
    have he : I T a = (∑ b ∈ Ω, I T b) - ∑ b ∈ Ω.erase a, I T b :=
      eq_sub_of_add_eq (Finset.add_sum_erase Ω (I T) ha)
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hsum T hT) (hrest T))
  by_contra! hgt
  have hpos : 0 < ‖c a‖ - 1 := sub_pos.mpr hgt
  let T := (|R| + 1) / (‖c a‖ - 1)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have h := hmain T hT
  have he : T * (‖c a‖ - 1) = |R| + 1 := div_mul_cancel₀ _ hpos.ne'
  nlinarith [le_abs_self R]

section Torus

open MeasureTheory
open AN06.Fourier.TorusSpec PositiveApproximationSpec
open scoped NNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Restrict the positive Fejér mean to the logarithmic flow and group
all modes inducing the same real frequency. -/
theorem fejerOnFlow :
    ∃ A : ℝ, 0 < A ∧
    ∀ (e J : ℕ) (ω : Fin e → ℝ) (c : ℝ) (_hc : 0 < c)
      (F : UnitTorus e → ℂ) (K : ℝ≥0),
      LipschitzWith K F → (∀ x, ‖F x‖ ≤ 1) →
      let freq (m : Frequency e) := -(2 * Real.pi * ∑ j, (m j : ℝ) * ω j)
      let Ω := (frequencyBox e J).image freq
      ∃ a : ℝ → ℂ,
        (∀ τ ∈ Ω, ‖a τ‖ ≤ 1) ∧
        ∀ t : ℝ, 0 < t →
          let p := ∑ τ ∈ Ω, a τ * realTwist τ t
          let z : UnitTorus e := fun j => (ω j * Real.log (c * t) : PositiveApproximationSpec.Circle)
          ‖p‖ ≤ 1 ∧ ‖p - conjugate (F z)‖ ≤ A * (e : ℝ) * K * rate J := by
  classical
  obtain ⟨A, hA, hApprox⟩ := PositiveApproximation.approximation
  refine ⟨A, hA, ?_⟩
  intro e J ω c hc F K hLip hF
  dsimp only
  let modeFrequency (m : Frequency e) : ℝ := 2 * Real.pi * ∑ j, (m j : ℝ) * ω j
  let freq (m : Frequency e) := -modeFrequency m
  let Ω := (frequencyBox e J).image freq
  let fourierCoeff (m : Frequency e) : ℂ :=
    (∏ j, (PositiveApproximationSpec.weight J (m j) : ℂ)) * coefficient 1 e F m
  let a (m : Frequency e) := conjugate (fourierCoeff m) * realTwist (freq m) c
  let g (τ : ℝ) := ∑ m ∈ (frequencyBox e J).filter (fun m => freq m = τ), a m
  have hInt : Integrable F (haar 1 e) := hLip.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hEval (t : ℝ) (ht : 0 < t) :
      (∑ τ ∈ Ω, g τ * realTwist τ t) =
        conjugate (mean e J F (fun j => (ω j * Real.log (c * t) : PositiveApproximationSpec.Circle))) := by
    rw [PositiveApproximation.polynomial e J F hInt]
    unfold conjugate
    rw [star_sum]
    trans ∑ m ∈ frequencyBox e J, a m * realTwist (freq m) t
    · dsimp only [g, Ω]
      simp_rw [Finset.sum_mul]
      trans ∑ τ ∈ (frequencyBox e J).image freq,
          ∑ m ∈ (frequencyBox e J).filter (fun m => freq m = τ),
            a m * realTwist (freq m) t
      · apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intro m hm
        rw [(Finset.mem_filter.mp hm).2]
      exact Finset.sum_fiberwise_of_maps_to (s := frequencyBox e J) (g := freq)
        (fun m hm => Finset.mem_image_of_mem freq hm)
        (fun m => a m * realTwist (freq m) t)
    · apply Finset.sum_congr rfl
      intro m hm
      change a m * realTwist (freq m) t = star (fourierCoeff m *
        AN06.Fourier.mode 1 e m (fun j => (ω j * Real.log (c * t) : PositiveApproximationSpec.Circle)))
      rw [AN06.Fourier.mode_formula, star_mul', show a m = star (fourierCoeff m) *
        realTwist (freq m) c from rfl, mul_assoc]
      congr 1
      rw [realTwist, realTwist, ← Complex.exp_add, Complex.star_def, ← Complex.exp_conj]
      congr 1
      have hdot : (∑ j, (m j : ℝ) * (ω j * Real.log (c * t))) =
          (∑ j, (m j : ℝ) * ω j) * Real.log (c * t) := by
        simp_rw [Finset.sum_mul, mul_assoc]
      rw [hdot, Real.log_mul hc.ne' ht.ne']
      simp only [Complex.ofReal_one, div_one, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, freq, modeFrequency, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_add, map_add, Complex.ofReal_ofNat]
      ring
  have hSup (t : ℝ) (ht : 0 < t) : ‖∑ τ ∈ Ω, g τ * realTwist τ t‖ ≤ 1 := by
    rw [hEval t ht]
    simpa [conjugate] using PositiveApproximation.supBound e J
      ⟨F, hLip.continuous⟩ 1 hF (fun j => (ω j * Real.log (c * t) : PositiveApproximationSpec.Circle))
  refine ⟨g, groupedCoefficient Ω g hSup, fun t ht => ⟨hSup t ht, ?_⟩⟩
  rw [hEval t ht, conjugate, conjugate, ← star_sub, norm_star]
  exact hApprox e J F K hLip _

end Torus

section NormalQuotient

variable {G₀ : Type*} [Group G₀] {Γ Γstar Γplus : Subgroup G₀}

/-- Left multiplication preserves equality of the right cosets of the
decoration in the normal sublattice. -/
theorem decoration_coset_eq (hstar : Γstar ≤ Γ)
    {a b : G₀} (hab : (QuotientGroup.mk a : G₀ ⧸ Γstar) = QuotientGroup.mk b)
    (g : G₀) : (QuotientGroup.mk (g * a) : G₀ ⧸ Γ) = QuotientGroup.mk (g * b) := by
  apply QuotientGroup.eq.mpr
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hstar (QuotientGroup.eq.mp hab)

/-- A torus representative can be changed by an element of the intersection
with the normal sublattice, even with the right decoration present. -/
theorem move_normal_sublattice (hstar : Γstar ≤ Γ) (hplus : Γ ≤ Γplus)
    (hn : (Γstar.subgroupOf Γplus).Normal) {γ σ : G₀}
    (hγ : γ ∈ Γstar) (hσ : σ ∈ Γplus) (g : G₀) :
    (QuotientGroup.mk (g * (γ * σ)) : G₀ ⧸ Γ) = QuotientGroup.mk (g * σ) := by
  have hγinv : γ⁻¹ ∈ Γstar := Γstar.inv_mem hγ
  have hnorm : σ⁻¹ * γ⁻¹ * σ ∈ Γstar := by
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      hn.conj_mem ⟨γ⁻¹, hplus (hstar hγinv)⟩ hγinv (⟨σ, hσ⟩ : Γplus)⁻¹
  apply QuotientGroup.eq.mpr
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hstar hnorm

end NormalQuotient

section Freezing

open private basis_respectsFiltration chainDistance_le_stepCost quotientDistance_le
  orderedChart_apply_orderedExponential
  exp_neg_eq_inv fromCoords_log
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- The chain metric on a bounded log box is controlled by the difference
of logarithmic coordinates, with constants from the rational charts. -/
theorem chainDistance_le_logDifference :
    ∀ s k : ℕ, ∃ C₁ C₂ : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ x y : N.G, ‖ChartSpec.logCoords B.basis x‖ ≤ (M : ℝ) →
        ‖ChartSpec.logCoords B.basis y‖ ≤ (M : ℝ) →
        B.chainDistance x y ≤ (GridsSpec.budget d (GridsSpec.budget d M C₁) C₂ : ℝ) *
          ((GridsSpec.budget d M C₁ : ℕ) : ℝ) *
          ‖ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y‖ := by
  intro s k
  obtain ⟨D₁, C₁, hMul⟩ := Chart.multiplication.{u,v} s
  obtain ⟨D₂, C₂, hChart⟩ := Chart.coordinateChanges.{u,v} s k
  refine ⟨C₁, C₂, ?_⟩
  intro N d M X B hs hM hB x y hx hy
  let H₁ := GridsSpec.budget d M C₁
  let H₂ := GridsSpec.budget d H₁ C₂
  have hMH : M ≤ H₁ := by
    change M ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C₁))
    calc
      M = 1 * M := (one_mul _).symm
      _ ≤ (d + 2) * M := Nat.mul_le_mul_right M (by omega)
      _ ≤ _ := by
        have hp := Nat.one_le_pow (3 * C₁) (d + 2) (by omega)
        have hb : 0 < (d + 2) * M := by positivity
        simpa using Nat.pow_le_pow_right hb hp
  have hH : 1 ≤ H₁ := hM.trans hMH
  have hrat : ChartSpec.RationalBasis B.basis H₁ := by
    intro i j l
    obtain ⟨a, ha, hb⟩ := hB i j l
    exact ⟨a, ha, hb.trans (by exact_mod_cast hMH)⟩
  obtain ⟨toOrdered, hLeft, _, _, hOrd, _, hZero⟩ :=
    hChart N d H₁ X.toFilteredLieGroup B.basis hs hH hrat (basis_respectsFiltration B)
  let f : (Fin 2 × Fin d → ℝ) → Fin d → ℝ := fun x =>
    ChartSpec.logCoords B.basis
      (N.exp (ChartSpec.fromCoords B.basis (fun i => x (0, i))) *
        N.exp (ChartSpec.fromCoords B.basis (fun i => x (1, i))))
  let pack (a b : Fin d → ℝ) : Fin 2 × Fin d → ℝ := fun p => if p.1 = 0 then a p.2 else b p.2
  let u := pack (ChartSpec.logCoords B.basis y) (-ChartSpec.logCoords B.basis y)
  let v := pack (ChartSpec.logCoords B.basis x) (-ChartSpec.logCoords B.basis y)
  have hpack (a b : Fin d → ℝ) (ha : ‖a‖ ≤ (M : ℝ)) (hb : ‖b‖ ≤ (M : ℝ)) :
      pack a b ∈ Metric.closedBall 0 (M : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr fun p => ?_
    by_cases hp : p.1 = 0
    · simpa [pack, hp] using (norm_le_pi_norm a p.2).trans ha
    · simpa [pack, hp] using (norm_le_pi_norm b p.2).trans hb
  have hu : u ∈ Metric.closedBall 0 (M : ℝ) := hpack _ _ hy (by simpa using hy)
  have hv : v ∈ Metric.closedBall 0 (M : ℝ) := hpack _ _ hx (by simpa using hy)
  obtain ⟨_, _, _, _, _, hF⟩ := (hMul N d M B.basis hs hM hB).1
  obtain ⟨_, _, _, _, _, hOrd'⟩ := hOrd
  let F := toOrdered ∘ f
  have hDeriv (a : Fin 2 × Fin d → ℝ) (ha : a ∈ Metric.closedBall 0 (M : ℝ)) :
      DifferentiableAt ℝ F a ∧ ‖fderiv ℝ F a‖ ≤ (H₂ : ℝ) * H₁ := by
    obtain ⟨hb, L, hL, hLn⟩ := hF a (by simpa [Metric.mem_closedBall, dist_zero_right] using ha)
    obtain ⟨_, K, hK, hKn⟩ := hOrd' (f a) hb
    have hDer := hK.comp a hL
    exact ⟨hDer.differentiableAt, hDer.fderiv.symm ▸
      (ContinuousLinearMap.opNorm_comp_le K L).trans (by gcongr)⟩
  have hmv := (convex_closedBall (0 : Fin 2 × Fin d → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (hDeriv a ha).1) (fun a ha => (hDeriv a ha).2) hu hv
  have hf (a b : N.G) :
      f (pack (ChartSpec.logCoords B.basis a) (-ChartSpec.logCoords B.basis b)) =
        ChartSpec.logCoords B.basis (a * b⁻¹) := by
    have h₀ : (fun i => pack (ChartSpec.logCoords B.basis a) (-ChartSpec.logCoords B.basis b) (0, i)) =
        ChartSpec.logCoords B.basis a := rfl
    have h₁ : (fun i => pack (ChartSpec.logCoords B.basis a) (-ChartSpec.logCoords B.basis b) (1, i)) =
        -ChartSpec.logCoords B.basis b := by funext i; simp [pack]
    dsimp only [f]
    rw [h₀, h₁, fromCoords_log B]
    have hn : ChartSpec.fromCoords B.basis (-ChartSpec.logCoords B.basis b) = -N.log b := by
      rw [← fromCoords_log B b]
      unfold ChartSpec.fromCoords
      simp [neg_smul, Finset.sum_neg_distrib]
    rw [hn, exp_neg_eq_inv, (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1]
  have hOrdered (z : N.G) : toOrdered (ChartSpec.logCoords B.basis z) = B.orderedChart z := by
    obtain ⟨w, rfl⟩ := B.bijective.2 z
    rw [orderedChart_apply_orderedExponential B]
    exact hLeft w
  have hStart : F u = 0 := by
    change toOrdered (f u) = 0
    rw [hf, mul_inv_cancel]
    have h₀ : ChartSpec.logCoords B.basis 1 = 0 := by
      rw [← (ExpDerivative.exponential N).1.1]
      funext i
      change B.basis.repr (N.log (N.exp 0)) i = 0
      rw [(Bch.diffeomorphism N).1]
      simp
    exact h₀ ▸ hZero
  have hend : F v = B.orderedChart (x * y⁻¹) := by
    change toOrdered (f v) = _
    rw [hf, hOrdered]
  have hsub : ‖v - u‖ ≤ ‖ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p => ?_
    by_cases hp : p.1 = 0
    · simpa only [v, u, pack, Pi.sub_apply, ite_eq_left hp] using
        norm_le_pi_norm (ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y) p.2
    · simp [v, u, pack, hp]
  rw [hStart, hend, sub_zero] at hmv
  exact (chainDistance_le_stepCost B x y).trans
    ((min_le_left _ _).trans (hmv.trans (mul_le_mul_of_nonneg_left hsub (by positivity))))

end Freezing

section LeftFactor

open private quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

variable {N : NilpotentLieGroup.{u,v}} {d d' k : ℕ} {X : FilteredNilmanifold N k}

/-- The derivative assumption controls the oscillation of the logarithm
on the entire half-open interval. -/
theorem leftFactor_log_difference
    (b : Module.Basis (Fin d) ℝ N.Algebra) (I : ShortInterval)
    (H : ℝ) (L : ℝ → N.G) (hI : 0 < I.length) (hH : 0 ≤ H)
    (hL : HasControlledLeftFactor b I H L) {t u : ℝ}
    (ht : t ∈ I.points) (hu : u ∈ I.points) :
    ‖ChartSpec.logCoords b (L u) - ChartSpec.logCoords b (L t)‖ ≤ H / I.length * ‖u - t‖ := by
  let b' : Module.Basis (Fin d) ℝ N.Model := b
  let ℓ := b'.equivFunL.toContinuousLinearMap
  let f (x : ℝ) : Fin d → ℝ := ℓ (N.log (L x))
  have hD (x : ℝ) (hx : x ∈ I.points) :
      DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ H / I.length := by
    obtain ⟨v, hv, hbd⟩ := hL x hx
    have hv' : HasDerivAt (fun s : ℝ => (N.log (L s) : N.Model)) v x := hv
    have hd : HasDerivAt f (ℓ v) x := ℓ.hasFDerivAt.comp_hasDerivAt x hv'
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hH hI.le)).mpr
    intro i
    change ‖b.repr v i‖ ≤ H / I.length
    rw [Real.norm_eq_abs, le_div_iff₀ hI, mul_comm]
    exact (hbd i).2
  exact (convex_Ioc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hD x hx).1) (fun x hx => (hD x hx).2) ht hu

/-- The smooth mask and the left factor can be frozen independently of
the flow point and of the right decoration. -/
theorem freezeProduct (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (b : ℝ → ℂ) (R : ℂ) (x y a : N.G) (s t C : ℝ)
    (hR : ‖R‖ ≤ 1) (hB : ‖b t‖ ≤ 1)
    (hF : ∀ z, ‖F z‖ ≤ 1)
    (hLip : ∀ z w, ‖F z - F w‖ ≤ C * B.quotientDistance z w)
    (hC : 0 ≤ C) :
    ‖b s * R * F (QuotientGroup.mk (x * a)) -
        b t * R * F (QuotientGroup.mk (y * a))‖ ≤
      ‖b s - b t‖ + C * B.chainDistance x y := by
  let fx := F (QuotientGroup.mk (x * a))
  let fy := F (QuotientGroup.mk (y * a))
  have hsplit : b s * R * fx - b t * R * fy =
      (b s - b t) * R * fx + b t * R * (fx - fy) := by ring
  change ‖b s * R * fx - b t * R * fy‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul]
    calc
      ‖b s - b t‖ * ‖R‖ * ‖fx‖ ≤ ‖b s - b t‖ * 1 * 1 := by
        gcongr
        exact hF _
      _ = _ := by simp
  · rw [norm_mul, norm_mul]
    have hcast : ‖fx - fy‖ ≤ C * B.chainDistance x y := by
      apply (hLip _ _).trans
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← ChainMetric.chainDistance_mul_right B x y a]
      exact quotientDistance_le B _ _
    calc
      ‖b t‖ * ‖R‖ * ‖fx - fy‖ ≤ 1 * 1 * ‖fx - fy‖ := by gcongr
      _ ≤ _ := by simpa using hcast

end LeftFactor

section TorusDescent

open scoped NNReal
open PositiveApproximationSpec (UnitTorus)

open private quotientDistance_le chainDistance_comm chainDistance_mul_le chainDistance_self
  chainDistance_le_stepCost from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

variable {N : NilpotentLieGroup.{u,v}} {k d e : ℕ} {X : FilteredNilmanifold N k}

/-- A quantitative radial bound holds at every radius by subdivision. -/
theorem radialDistance
    (B : AdaptedIntegralBasis X d) (M C : ℕ)
    (hstep : ∀ g, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.stepCost 1 g ≤ ChainMetricSpec.budget d M C * ‖ChartSpec.logCoords B.basis g‖)
    (x : N.Algebra) :
    B.chainDistance 1 (N.exp x) ≤ ChainMetricSpec.budget d M C * ‖B.basis.equivFun x‖ := by
  let r := ‖B.basis.equivFun x‖
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hn' : 0 < (n : ℝ) := (norm_nonneg _).trans_lt hn
  let g := N.exp ((n : ℝ)⁻¹ • x)
  have hg : ‖ChartSpec.logCoords B.basis g‖ = (n : ℝ)⁻¹ * r := by
    have he : ChartSpec.logCoords B.basis g = (n : ℝ)⁻¹ • B.basis.equivFun x := by
      funext i
      change B.basis.repr (N.log (N.exp ((n : ℝ)⁻¹ • x))) i = _
      rw [(Bch.diffeomorphism N).1]
      simp [Module.Basis.equivFun_apply]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsmall : ‖ChartSpec.logCoords B.basis g‖ ≤ 1 := by
    rw [hg, inv_mul_eq_div, div_le_iff₀ hn', one_mul]
    exact hn.le
  have hd := (chainDistance_le_stepCost B 1 g).trans (hstep g hsmall)
  have hpow (m : ℕ) : B.chainDistance 1 (g ^ m) ≤
      (m : ℝ) * (ChainMetricSpec.budget d M C * ((n : ℝ)⁻¹ * r)) := by
    induction m with
    | zero => simp [chainDistance_self]
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (chainDistance_mul_le B _ _).trans (add_le_add ih (hg ▸ hd))
  have hExp (m : ℕ) : N.exp (((m : ℝ) * (n : ℝ)⁻¹) • x) = g ^ m := by
    induction m with
    | zero => simp [(ExpDerivative.exponential N).1.1]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, (ExpDerivative.oneParameter N x).2, ih, pow_succ]
  have he := hExp n
  rw [mul_inv_cancel₀ hn'.ne', one_smul] at he
  rw [he]
  convert hpow n using 1
  field_simp
  rfl

private theorem circle_norm_representative (x : AddCircle (1 : ℝ)) :
    ∃ y : ℝ, (y : AddCircle (1 : ℝ)) = x ∧ |y| = ‖x‖ := by
  refine Quotient.inductionOn' x (fun a => ?_)
  let b : ℝ := a - (round a : ℤ)
  refine ⟨b, ?_, ?_⟩
  · change (b : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ))
    rw [AddCircle.coe_sub, show (((round a : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 from ?_, sub_zero]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨round a, by simp⟩
  · change |b| = ‖(a : AddCircle (1 : ℝ))‖
    simp [b, AddCircle.norm_eq]

/-- Descent of the frozen observable to the torus of a log lattice.
The coordinate map can also use a full sublattice of that log lattice. -/
theorem frozenTorus (B : AdaptedIntegralBasis X d)
    (Γstar Γplus : Subgroup N.G) (hstar : Γstar ≤ X.lattice) (hplus : X.lattice ≤ Γplus)
    (hn : (Γstar.subgroupOf Γplus).Normal) (σ E : N.G) (hσ : σ ∈ Γplus)
    (φ : (Fin e → ℝ) → N.G) (hadd : ∀ a b, φ (a + b) = φ a * φ b)
    (hint : ∀ z : Fin e → ℤ, φ (fun i => (z i : ℝ)) ∈ Γstar)
    (K₁ K₂ K₃ : ℝ≥0)
    (hrad : ∀ x, B.chainDistance 1 (φ x) ≤ (K₁ : ℝ) * ‖x‖)
    (hleft : ∀ x y, B.chainDistance (E * x) (E * y) ≤ (K₂ : ℝ) * B.chainDistance x y)
    (F : X.Quotient → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (hF : ∀ q, ‖F q‖ ≤ 1)
    (hLip : ∀ p q, ‖F p - F q‖ ≤ (K₃ : ℝ) * B.quotientDistance p q) :
    ∃ f : UnitTorus e → ℂ, LipschitzWith (K₃ * K₂ * K₁) f ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x : Fin e → ℝ, f (fun j => (x j : AddCircle (1 : ℝ))) =
        a * F (QuotientGroup.mk (E * φ x * σ)) := by
  classical
  let coe (x : Fin e → ℝ) : UnitTorus e := fun j => (x j : AddCircle (1 : ℝ))
  have hsurj : Function.Surjective coe := by
    intro x
    choose y hy _ using fun j => circle_norm_representative (x j)
    exact ⟨y, funext hy⟩
  let g (x : Fin e → ℝ) : ℂ := a * F (QuotientGroup.mk (E * φ x * σ))
  have hEq (x y : Fin e → ℝ) (hxy : coe x = coe y) : g x = g y := by
    have hd (j : Fin e) : ((x - y) j : AddCircle (1 : ℝ)) = 0 := by
      change ((x j - y j : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_sub, show (x j : AddCircle (1 : ℝ)) = (y j : AddCircle (1 : ℝ)) from congrFun hxy j,
        sub_self]
    choose n hn' using fun j => (AddCircle.coe_eq_zero_iff _).mp (hd j)
    have hdif : x - y = fun j => (n j : ℝ) := by
      funext j
      simpa [zsmul_eq_mul] using (hn' j).symm
    have hm := move_normal_sublattice hstar hplus hn (hdif ▸ hint n) hσ (E * φ y)
    have hxy' : y + (x - y) = x := by abel
    rw [← mul_assoc (E * φ y), mul_assoc E (φ y), ← hadd, hxy'] at hm
    exact congrArg (fun p => a * F p) hm
  let f (z : UnitTorus e) := g ((hsurj z).choose)
  have hf (x : Fin e → ℝ) : f (coe x) = g x :=
    hEq _ _ (hsurj (coe x)).choose_spec
  refine ⟨f, LipschitzWith.of_dist_le_mul fun z w => ?_, ?_, hf⟩
  · obtain ⟨x, rfl⟩ := hsurj w
    choose y hy hny using fun j => circle_norm_representative ((z - coe x) j)
    have he : coe (x + y) = z := by
      funext j
      simp only [coe, Pi.add_apply, AddCircle.coe_add]
      rw [hy j]
      change coe x j + (z j - coe x j) = z j
      abel
    have hny' : ‖y‖ ≤ ‖z - coe x‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      rw [Real.norm_eq_abs, hny j]
      exact norm_le_pi_norm _ j
    rw [← he, hf, hf, he, dist_eq_norm, dist_eq_norm]
    dsimp only [g]
    rw [← mul_sub, norm_mul]
    have hdist : B.chainDistance (φ (x + y)) (φ x) = B.chainDistance 1 (φ y) := by
      rw [show x + y = y + x by abel, hadd]
      calc
        _ = B.chainDistance (φ y * φ x) (1 * φ x) := by simp
        _ = _ := by rw [ChainMetric.chainDistance_mul_right, chainDistance_comm]
    have h := (hLip (QuotientGroup.mk (E * φ (x + y) * σ))
      (QuotientGroup.mk (E * φ x * σ))).trans
      (mul_le_mul_of_nonneg_left (quotientDistance_le B (E * φ (x + y) * σ) (E * φ x * σ))
        K₃.coe_nonneg)
    rw [ChainMetric.chainDistance_mul_right] at h
    rw [NNReal.coe_mul, NNReal.coe_mul]
    calc
      ‖a‖ * ‖F (QuotientGroup.mk (E * φ (x + y) * σ)) - F (QuotientGroup.mk (E * φ x * σ))‖ ≤
          ‖F (QuotientGroup.mk (E * φ (x + y) * σ)) - F (QuotientGroup.mk (E * φ x * σ))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) ha
      _ ≤ (K₃ : ℝ) * B.chainDistance (E * φ (x + y)) (E * φ x) := h
      _ ≤ (K₃ : ℝ) * ((K₂ : ℝ) * B.chainDistance (φ (x + y)) (φ x)) :=
        mul_le_mul_of_nonneg_left (hleft _ _) K₃.coe_nonneg
      _ ≤ _ := by
        rw [hdist]
        have hb := mul_le_mul_of_nonneg_left
          ((hrad y).trans (mul_le_mul_of_nonneg_left hny' K₁.coe_nonneg))
          (mul_nonneg K₃.coe_nonneg K₂.coe_nonneg)
        simpa only [mul_assoc] using hb
  · intro z
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hf, show g x = _ from rfl, norm_mul]
    exact (mul_le_mul ha (hF _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end TorusDescent

section Residues

open scoped NNReal
open PositiveApproximationSpec (UnitTorus)
open AN06.Fourier.TorusSpec

/-- A periodic table depends only on the residue even at negative samples. -/
theorem periodic_eq_of_intCast_eq {A : Type*} {q Q : ℕ} (hdiv : q ∣ Q)
    (f : ℤ → A) (hf : Function.Periodic f (q : ℤ)) {a b : ℤ}
    (hab : (a : ZMod Q) = (b : ZMod Q)) : f b = f a := by
  have hd : (q : ℤ) ∣ b - a := by
    exact (by exact_mod_cast hdiv : (q : ℤ) ∣ (Q : ℤ)).trans
      ((ZMod.intCast_eq_intCast_iff_dvd_sub a b Q).mp hab)
  obtain ⟨m, hm⟩ := hd
  have hb : b = a + m * q := by linarith [hm.trans (mul_comm _ _)]
  rw [hb]
  exact (hf.int_mul m) a

/-- Residue tables of frozen torus functions produce simultaneous spectral
polynomials with the same frequencies and the same error bound. -/
theorem spectralOfFrozenTables :
    ∃ A : ℝ, 0 < A ∧
    ∀ {J e Q : ℕ} {ι : Type*} (ω : Fin e → ℝ)
      (c : ι → ℝ) (_hc : ∀ i, 0 < c i)
      (f : ι → ZMod Q → UnitTorus e → ℂ) (K : ℝ≥0),
      (∀ i a, LipschitzWith K (f i a)) → (∀ i a z, ‖f i a z‖ ≤ 1) →
      let freq (m : Frequency e) := -(2 * Real.pi * ∑ j, (m j : ℝ) * ω j)
      let Ω := (PositiveApproximationSpec.frequencyBox e J).image freq
      ∃ coeff : ι → ZMod Q → ℝ → ℂ,
        ∀ i a, (∀ τ ∈ Ω, ‖coeff i a τ‖ ≤ 1) ∧
          ∀ t : ℝ, 0 < t →
            let z : UnitTorus e := fun j => (ω j * Real.log (c i * t) : AddCircle (1 : ℝ))
            ‖spectralValue Ω (coeff i) a t‖ ≤ 1 ∧
              ‖spectralValue Ω (coeff i) a t - conjugate (f i a z)‖ ≤
                A * (e : ℝ) * K * PositiveApproximationSpec.rate J := by
  classical
  obtain ⟨A, hA, hFejer⟩ := fejerOnFlow
  refine ⟨A, hA, ?_⟩
  intro J e Q ι ω c hc f K hLip hF
  choose a ha using fun i r => hFejer e J ω (c i) (hc i) (f i r) K (hLip i r) (hF i r)
  exact ⟨a, ha⟩

end Residues

section AbelianFlow

open private law_of_lie_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch

variable {N : NilpotentLieGroup.{u,v}} {d k : ℕ} {X : FilteredNilmanifold N k}

/-- A connected rational abelian subgroup has an abelian logarithmic
subalgebra, and exponentiation converts addition on it to multiplication. -/
theorem abelianLogSubalgebra (B : AdaptedIntegralBasis X d)
    (K : Subgroup N.G) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (hK : IsRationalSubgroup X.lattice K)
    (hcomm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) :
    ∃ U : LieSubalgebra ℝ N.Algebra,
      (U : Set N.Algebra) = N.exp ⁻¹' (K : Set N.G) ∧
      ∀ x y : U, N.exp ((x + y : U) : N.Algebra) = N.exp (x : N.Algebra) * N.exp (y : N.Algebra) := by
  obtain ⟨U, hU⟩ := HaarSubgroupGeometry.subgroup_log_lieSubalgebra B K
    (HaarSubgroupGeometry.rationalSubgroup_isClosed X K hK) hK.1
  refine ⟨U, hU, fun x y => ?_⟩
  have hKU : (K : Set N.G) = N.exp '' (U : Set N.Algebra) := by
    rw [hU]
    exact (Set.image_preimage_eq _ (Bch.diffeomorphism N).2.1.surjective).symm
  have hbot : ((⊥ : Subgroup N.G) : Set N.G) =
      N.exp '' ((⊥ : LieIdeal ℝ N.Algebra) : Set N.Algebra) := by
    simp [(ExpDerivative.exponential N).1.1]
  have hKbot : ⁅K, K⁆ ≤ (⊥ : Subgroup N.G) := by
    rw [le_bot_iff, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a ha
    exact Subgroup.mem_centralizer_iff.mpr fun b hb => hcomm b hb a ha
  have hLie := (Bch.bracketBridge N K K ⊥ U U ⊥ hKU hKU hbot).mp hKbot
  have hzero : ⁅(x : N.Algebra), (y : N.Algebra)⁆ = 0 :=
    by simpa using hLie x.property y.property
  have hLaw := Bch.coordinateLaw N s hs (N.exp (x : N.Algebra)) (N.exp (y : N.Algebra))
  have hs' : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  have hl := (Bch.diffeomorphism N).1
  rw [hl, hl, law_of_lie_eq_zero BchPolynomial.firstTerms BchPolynomial.naturality hs' hzero] at hLaw
  exact ((Bch.diffeomorphism N).2.1.injective
    (by rw [hl, hLaw]; rfl)).symm

end AbelianFlow

section Pieces

/-- The right endpoint, used as a freezing point, belongs to the original
half-open interval. All sample points in the piece are at distance at most
its length from the endpoint. -/
theorem pieceGeometry (I : ShortInterval) (hI : 0 < I.length) (M : ℕ) (j : Fin M) :
    let P := piece I M j
    let t := P.v + P.length
    t ∈ I.points ∧ ∀ n ∈ P.points, n ∈ I.points ∧ |t - n| ≤ I.length / M := by
  dsimp only
  let R := I.length / (M : ℝ)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (j.isLt.pos)
  have hR : 0 < R := div_pos hI hM
  have hj : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  have hEnd : I.v + (j : ℝ) * R + R ≤ I.v + I.length := by
    calc
      _ = I.v + ((j : ℝ) + 1) * R := by ring
      _ ≤ I.v + (M : ℝ) * R := by gcongr
      _ = _ := by dsimp [R]; field_simp
  have hStart : I.v ≤ I.v + (j : ℝ) * R := le_add_of_nonneg_right (by positivity)
  refine ⟨⟨by dsimp [piece]; linarith, hEnd⟩, ?_⟩
  intro n hn
  change I.v + (j : ℝ) * R < n ∧ n ≤ I.v + (j : ℝ) * R + R at hn
  refine ⟨⟨hStart.trans_lt hn.1, hn.2.trans hEnd⟩, ?_⟩
  rw [abs_of_nonneg]
  · dsimp [piece]
    linarith
  · exact sub_nonneg.mpr hn.2

open AN06.Fourier.TorusSpec PositiveApproximationSpec

/-- The common signed frequencies have the cutoff cardinality and the
pointwise bound from the real coordinates of the common vector. -/
theorem signedFrequencyBounds {e J : ℕ} (ω : Fin e → ℝ)
    (letFreq : Frequency e → ℝ)
    (hf : ∀ m, letFreq m = -(2 * Real.pi * ∑ j, (m j : ℝ) * ω j)) :
    let Ω := (frequencyBox e J).image letFreq
    Ω.card ≤ (2 * J + 1) ^ e ∧
    ∀ τ ∈ Ω, |τ| ≤ 2 * Real.pi * e * J * ‖ω‖ := by
  classical
  dsimp only
  constructor
  · apply Finset.card_image_le.trans
    apply le_of_eq
    have haux : ((J : ℤ) + 1 + J).toNat = 2 * J + 1 := by omega
    simp [frequencyBox, Int.card_Icc, haux]
  · intro τ hτ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hτ
    rw [hf, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    have hb (j : Fin e) : |(m j : ℝ)| ≤ J := by
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm j)
      rw [abs_le]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc
      _ ≤ 2 * Real.pi * (∑ j : Fin e, |(m j : ℝ) * ω j|) := by
        gcongr
        simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j : Fin e => (m j : ℝ) * ω j)
      _ ≤ 2 * Real.pi * (∑ _j : Fin e, (J : ℝ) * ‖ω‖) := by
        gcongr with j hj
        rw [abs_mul]
        exact mul_le_mul (hb j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω j)
          (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp; ring

end Pieces

section Cutoff

open PositiveApproximationSpec (rate)

/-- A fixed power cutoff attains an inverse-square error, uniformly when
the dimension is fixed and the Lipschitz norm grows at most polynomially. -/
theorem chooseFejerCutoff
    (D p : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ m : ℕ, ∀ L : ℝ, 2 ≤ L →
      let J := Nat.ceil (L ^ (2 * m))
      (J : ℝ) ≤ L ^ (2 * m + 1) ∧ A * D * L ^ p * rate J ≤ (L ^ (2 : ℕ))⁻¹ / 2 := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (8 * A * D) (by norm_num : 1 < (2 : ℝ))
  refine ⟨p + 2 + b, fun L hL => ?_⟩
  dsimp only
  let m := p + 2 + b
  let T := L ^ (2 * m)
  let J := Nat.ceil T
  have hL' : 1 ≤ L := by linarith
  have hT : 1 ≤ T := one_le_pow₀ hL'
  have hJ : T ≤ (J : ℝ) := Nat.le_ceil _
  have hJup : (J : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hT)).le
  have hx : 1 ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have hroot : L ^ m ≤ Real.sqrt ((J : ℝ) + 1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    calc
      (L ^ m) ^ 2 = T := by rw [← pow_mul, mul_comm m]
      _ ≤ _ := by linarith
  have hr (x : ℝ) (hx : 1 ≤ x) : Real.log (2 * x) / x ≤ 4 / Real.sqrt x := by
    have hp : 0 < Real.sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
    have hs : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg _)
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : 0 < 2 * x))
    rw [Real.log_sqrt (by positivity)] at hlog
    have hs' := Real.sq_sqrt (zero_le_one.trans hx)
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hx) hp]
    calc
      _ ≤ (4 * Real.sqrt x) * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        linarith
      _ = _ := by nlinarith
  change (J : ℝ) ≤ L ^ (2 * m + 1) ∧ _
  constructor
  · rw [pow_succ]
    change (J : ℝ) ≤ T * L
    nlinarith
  · have hpow : 8 * A * D ≤ L ^ b := hb.le.trans (pow_le_pow_left₀ (by norm_num) hL _)
    have hp : 0 < L ^ m := by positivity
    have hRate : rate J ≤ 4 / L ^ m := (hr _ hx).trans
      (div_le_div_of_nonneg_left (by norm_num) hp hroot)
    calc
      A * D * L ^ p * rate J ≤ A * D * L ^ p * (4 / L ^ m) :=
        mul_le_mul_of_nonneg_left hRate (by positivity)
      _ = (8 * A * D * L ^ p) / (2 * L ^ m) := by ring
      _ ≤ (L ^ b * L ^ p) / (2 * L ^ m) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = (L ^ (2 : ℕ))⁻¹ / 2 := by
        dsimp [m]
        rw [pow_add, pow_add]
        field_simp

end Cutoff

section Assembly

open scoped NNReal
open PositiveApproximationSpec (UnitTorus frequencyBox rate)
open AN06.Fourier.TorusSpec (Frequency)

/-- Complete the uniform quantitative approximation once each frozen test
has descended to the common torus and residue table. -/
theorem assembleSpectralApproximation :
    ∀ (D p v : ℕ), ∃ C₀ C₁ : ℕ, 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ {ι : Type*} (Q e : ℕ) (L Y : ℝ) (ω : Fin e → ℝ)
      (c : ι → ℝ) (_hc : ∀ i, 0 < c i)
      (f : ι → ZMod Q → UnitTorus e → ℂ) (K : ℝ≥0)
      (test : ι → IntegerSequence) (samples : ι → Finset ℤ),
      e ≤ D → 2 ≤ L → 2 ≤ Y → L ≤ Y ^ (2 : ℕ) →
      (K : ℝ) ≤ L ^ p → ‖ω‖ ≤ Y ^ v →
      (∀ i a, LipschitzWith K (f i a)) → (∀ i a z, ‖f i a z‖ ≤ 1) →
      (∀ i n, n ∈ samples i → 0 < n) →
      (∀ i n, n ∈ samples i →
        let z : UnitTorus e := fun j => (ω j * Real.log (c i * (n : ℝ)) : AddCircle (1 : ℝ))
        ‖f i (n : ZMod Q) z - test i n‖ ≤ (L ^ (2 : ℕ))⁻¹ / 2) →
      ∃ (Ω : Finset ℝ) (coeff : ι → ZMod Q → ℝ → ℂ),
        (Ω.card : ℝ) ≤ L ^ C₀ ∧ (∀ τ ∈ Ω, |τ| ≤ Y ^ C₁) ∧
        ∀ i a, (∀ τ ∈ Ω, ‖coeff i a τ‖ ≤ 1) ∧
          (∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff i) a t‖ ≤ 1) ∧
          ∀ n ∈ samples i, a = (n : ZMod Q) →
            ‖spectralValue Ω (coeff i) a (n : ℝ) - conjugate (test i n)‖ ≤ (L ^ (2 : ℕ))⁻¹ := by
  classical
  obtain ⟨A, hA, hTables⟩ := spectralOfFrozenTables
  intro D p v
  obtain ⟨m, hm⟩ := chooseFejerCutoff D p A hA.le
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 * Real.pi * D) (by norm_num : 1 < (2 : ℝ))
  let C₀ := (2 * m + 3) * D + 2
  let C₁ := r + 2 * (2 * m + 1) + v + 2
  refine ⟨C₀, C₁, by dsimp [C₀]; omega, by dsimp [C₁]; omega, ?_⟩
  intro ι Q e L Y ω c hc f K test samples he hL hY hLY hK hω hLip hF hpos hfreeze
  let J := Nat.ceil (L ^ (2 * m))
  let freq (u : Frequency e) := -(2 * Real.pi * ∑ j, (u j : ℝ) * ω j)
  let Ω := (frequencyBox e J).image freq
  obtain ⟨coef, hcoef⟩ := hTables (J := J) ω c hc f K hLip hF
  have hL' : 1 ≤ L := by linarith
  have hY' : 1 ≤ Y := by linarith
  have hJ := (hm L hL).1
  have hLpow : 1 ≤ L ^ (2 * m + 1) := one_le_pow₀ hL'
  have hcard : (2 * (J : ℝ) + 1) ≤ L ^ (2 * m + 3) := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]
    have hL2 : 3 ≤ L ^ (2 : ℕ) := by nlinarith
    nlinarith
  obtain ⟨hcardΩ, hτ⟩ := signedFrequencyBounds ω freq (fun _ => rfl) (J := J)
  refine ⟨Ω, coef, ?_, ?_, ?_⟩
  · calc
      (Ω.card : ℝ) ≤ (2 * (J : ℝ) + 1) ^ e := by exact_mod_cast hcardΩ
      _ ≤ (L ^ (2 * m + 3)) ^ D :=
        (pow_le_pow_left₀ (by positivity) hcard _).trans
          (pow_le_pow_right₀ (one_le_pow₀ hL') he)
      _ ≤ L ^ C₀ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hL' (by dsimp [C₀]; omega)
  · intro τ hτ'
    have hr' : 2 * Real.pi * (e : ℝ) ≤ Y ^ r := calc
      _ ≤ 2 * Real.pi * D := by gcongr
      _ ≤ (2 : ℝ) ^ r := hr.le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hY _
    have hJ' : (J : ℝ) ≤ Y ^ (2 * (2 * m + 1)) := by
      rw [pow_mul]
      exact hJ.trans (pow_le_pow_left₀ (by positivity) hLY _)
    calc
      |τ| ≤ 2 * Real.pi * e * J * ‖ω‖ := hτ τ hτ'
      _ ≤ Y ^ r * Y ^ (2 * (2 * m + 1)) * Y ^ v := by gcongr
      _ ≤ Y ^ C₁ := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hY' (by dsimp [C₁]; omega)
  · intro i a
    refine ⟨(hcoef i a).1, fun t ht => ((hcoef i a).2 t ht).1, ?_⟩
    intro n hn h
    subst a
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hpos i n hn
    let z : UnitTorus e := fun j => (ω j * Real.log (c i * (n : ℝ)) : AddCircle (1 : ℝ))
    let S := spectralValue Ω (coef i) (n : ZMod Q) (n : ℝ)
    have hrnonneg : 0 ≤ rate J := by
      exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])) (by positivity)
    have happ : ‖S - conjugate (f i (n : ZMod Q) z)‖ ≤ (L ^ (2 : ℕ))⁻¹ / 2 :=
      (((hcoef i (n : ZMod Q)).2 (n : ℝ) hn').2.trans
        (by
          calc
            A * e * K * rate J ≤ A * D * L ^ p * rate J := by gcongr
            _ ≤ _ := (hm L hL).2))
    have hfrozen : ‖conjugate (f i (n : ZMod Q) z) - conjugate (test i n)‖ ≤
        (L ^ (2 : ℕ))⁻¹ / 2 := by
      simpa only [conjugate, ← star_sub, norm_star] using hfreeze i n hn
    exact (norm_sub_le_norm_sub_add_norm_sub _ (conjugate (f i (n : ZMod Q) z)) _).trans
      (by linarith)
end Assembly

section FrozenResidueTable

open scoped NNReal
open PositiveApproximationSpec (UnitTorus)

variable {N : NilpotentLieGroup.{u,v}} {k d e : ℕ} {X : FilteredNilmanifold N k}

/-- Descend all right decorations and all mask values to the common period.
The torus norm bound and Lipschitz constant are uniform in the residue. -/
theorem frozenResidueTable (B : AdaptedIntegralBasis X d)
    (Γstar Γplus : Subgroup N.G) (hstar : Γstar ≤ X.lattice) (hplus : X.lattice ≤ Γplus)
    (hn : (Γstar.subgroupOf Γplus).Normal)
    (P q Q : ℕ) (hP : P ∣ Q) (hq : q ∣ Q) (Qpos : 0 < Q)
    (σ : ℤ → N.G) (hσ : ∀ n, σ n ∈ Γplus)
    (hPeriod : NormalSublatticeSpec.HasPeriod Γstar P σ)
    (v₀ : IntegerSequence) (hv : OneBoundedOnIntegers v₀) (hvPer : Function.Periodic v₀ (q : ℤ))
    (E : N.G) (φ : (Fin e → ℝ) → N.G) (hadd : ∀ a b, φ (a + b) = φ a * φ b)
    (hint : ∀ z : Fin e → ℤ, φ (fun i => (z i : ℝ)) ∈ Γstar)
    (K₁ K₂ K₃ : ℝ≥0)
    (hrad : ∀ x, B.chainDistance 1 (φ x) ≤ (K₁ : ℝ) * ‖x‖)
    (hleft : ∀ x y, B.chainDistance (E * x) (E * y) ≤ (K₂ : ℝ) * B.chainDistance x y)
    (F : X.Quotient → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (hF : ∀ z, ‖F z‖ ≤ 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ (K₃ : ℝ) * B.quotientDistance x y) :
    ∃ f : ZMod Q → UnitTorus e → ℂ,
      (∀ r, LipschitzWith (K₃ * K₂ * K₁) (f r)) ∧ (∀ r z, ‖f r z‖ ≤ 1) ∧
      ∀ (n : ℤ) (x : Fin e → ℝ), f (n : ZMod Q) (fun j => (x j : AddCircle (1 : ℝ))) =
        a * v₀ n * F (QuotientGroup.mk (E * φ x * σ n)) := by
  classical
  let _ : NeZero Q := ⟨Qpos.ne'⟩
  let R (r : ZMod Q) : ℤ := (r.val : ℤ)
  have ha' (r : ZMod Q) : ‖a * v₀ (R r)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha (hv _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  choose f hLip' hF' he using fun r : ZMod Q =>
    frozenTorus B Γstar Γplus hstar hplus hn (σ (R r)) E (hσ _) φ hadd hint
      K₁ K₂ K₃ hrad hleft F (a * v₀ (R r)) (ha' r) hF hLip
  refine ⟨f, hLip', hF', fun n x => ?_⟩
  rw [he]
  have hmod : (R (n : ZMod Q) : ZMod Q) = (n : ZMod Q) := by
    simp [R, ZMod.natCast_val]
  rw [← periodic_eq_of_intCast_eq hq v₀ hvPer hmod]
  have heq := periodic_eq_of_intCast_eq hP (fun j => (QuotientGroup.mk (σ j) : N.G ⧸ Γstar))
    hPeriod hmod
  rw [decoration_coset_eq hstar heq.symm (E * φ x)]

end FrozenResidueTable

section FreezeSamples

open scoped NNReal

open private quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}

/-- Quantitative freezing in the original window. The log coordinate
oscillation and the normalized mask oscillation both scale with the
piece length divided by the original length. -/
theorem freezeSample
    (B : AdaptedIntegralBasis X d) (basis : Module.Basis (Fin d) ℝ N.Algebra)
    (I : ShortInterval) (hI : 0 < I.length)
    (E : ℝ → N.G) (W : ℝ) (hW : 0 ≤ W)
    (hE : HasControlledLeftFactor basis I W E)
    (D : ℝ) (hD : 0 ≤ D)
    (hChange : ∀ x y : N.G,
      ‖ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y‖ ≤
        D * ‖ChartSpec.logCoords basis x - ChartSpec.logCoords basis y‖)
    (C : ℝ) (hC : 0 ≤ C)
    (hChain : ∀ s ∈ I.points, ∀ t ∈ I.points, B.chainDistance (E s) (E t) ≤
      C * ‖ChartSpec.logCoords B.basis (E s) - ChartSpec.logCoords B.basis (E t)‖)
    (F : X.Quotient → ℂ) (K : ℝ) (hK : 0 ≤ K) (hF : ∀ z, ‖F z‖ ≤ 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ K * B.quotientDistance x y)
    (b : ℝ → ℂ) (H : ℝ≥0)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖b s‖ ≤ 1)
    (hbLip : LipschitzOnWith H b (Set.Icc (0 : ℝ) 1))
    (r : ℂ) (hr : ‖r‖ ≤ 1) (a : N.G) (M : ℕ) (j : Fin M)
    (n : ℝ) (hn : n ∈ (piece I M j).points) :
    let t := (piece I M j).v + (piece I M j).length
    let b₁ := b ((n - I.v) / I.length)
    let b₂ := b ((t - I.v) / I.length)
    ‖b₁ * r * F (QuotientGroup.mk (E n * a)) -
      b₂ * r * F (QuotientGroup.mk (E t * a))‖ ≤ ((H : ℝ) + K * C * D * W) / (M : ℝ) := by
  let t := (piece I M j).v + (piece I M j).length
  have ht := (pieceGeometry I hI M j).1
  obtain ⟨hnI, hdist⟩ := (pieceGeometry I hI M j).2 n hn
  have hnorm {x : ℝ} (hx : x ∈ I.points) : (x - I.v) / I.length ∈ Set.Icc (0 : ℝ) 1 := by
    change I.v < x ∧ x ≤ I.v + I.length at hx
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1.le) hI.le, (div_le_iff₀ hI).mpr (by linarith [hx.2])⟩
  have hdist' : ‖n - t‖ ≤ I.length / (M : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_sub_comm n t] using hdist
  have hlog := leftFactor_log_difference basis I W E hI hW hE ht hnI
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (j.isLt.pos)
  have hFactor : B.chainDistance (E n) (E t) ≤ C * D * W / (M : ℝ) := by
    calc
      _ ≤ C * ‖ChartSpec.logCoords B.basis (E n) - ChartSpec.logCoords B.basis (E t)‖ :=
        hChain n hnI t ht
      _ ≤ C * (D * ‖ChartSpec.logCoords basis (E n) - ChartSpec.logCoords basis (E t)‖) := by
        exact mul_le_mul_of_nonneg_left (hChange _ _) hC
      _ ≤ C * (D * (W / I.length * (I.length / M))) := by
        gcongr
        exact hlog.trans (mul_le_mul_of_nonneg_left hdist' (by positivity))
      _ = _ := by field_simp
  have hMask : ‖b ((n - I.v) / I.length) - b ((t - I.v) / I.length)‖ ≤ (H : ℝ) / M := by
    have hm := hbLip.dist_le_mul _ (hnorm hnI) _ (hnorm ht)
    rw [dist_eq_norm, dist_eq_norm, ← sub_div] at hm
    have he : n - I.v - (t - I.v) = n - t := by ring
    rw [he, norm_div, Real.norm_eq_abs I.length, abs_of_pos hI] at hm
    calc
      _ ≤ (H : ℝ) * (‖n - t‖ / I.length) := hm
      _ ≤ (H : ℝ) * ((I.length / (M : ℝ)) / I.length) := by gcongr
      _ = _ := by field_simp
  dsimp only
  apply (freezeProduct B F b r (E n) (E t) a _ _ K hr (hb _ (hnorm ht)) hF hLip hK).trans
  rw [add_div]
  apply add_le_add hMask
  simpa only [mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hFactor hK

end FreezeSamples

section Coordinates

/-- The absolute size of a real rational entry is at most its height. -/
theorem abs_le_height {x H : ℝ} (hx : RationalEntryHeightAtMost x H) : |x| ≤ H := by
  obtain ⟨q, rfl, hq⟩ := hx
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |(q : ℝ)| = (q.num.natAbs : ℝ) / q.den := by
      rw [Rat.cast_def, abs_div, abs_of_nonneg (a := (q.den : ℝ)) (Nat.cast_nonneg q.den), ← Int.cast_abs, ← Int.natCast_natAbs]
      norm_cast
      exact NNRat.cast_divNat_of_ne_zero _ (by positivity)
    _ ≤ (q.num.natAbs : ℝ) := div_le_self (by positivity) hden
    _ ≤ (rationalHeight q : ℝ) := by exact_mod_cast le_max_left q.num.natAbs q.den
    _ ≤ H := hq

/-- Entrywise bounds on a linear map bound the sup norm in the chosen
coordinates. -/
theorem linearMap_supNorm_le {d e : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)) (H : ℝ) (hH : 0 ≤ H)
    (h : ∀ i j, |A (Pi.single i 1) j| ≤ H) (x : Fin d → ℝ) :
    ‖A x‖ ≤ (d : ℝ) * H * ‖x‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hx : x = ∑ i : Fin d, x i • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ i : Fin d, ‖x i * A (Pi.single i 1) j‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, H * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm H, norm_mul, Real.norm_eq_abs (A _ _)]
      exact mul_le_mul (norm_le_pi_norm x i) (h i j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

/-- Quantitative change of coordinates for differences of log vectors. -/
theorem logCoordinateChange (B b : Module.Basis (Fin d) ℝ N.Algebra)
    (H : ℝ) (hH : 0 ≤ H)
    (h : ∀ i j, RationalEntryHeightAtMost (B.repr (b i) j) H) (x y : N.G) :
    ‖ChartSpec.logCoords B x - ChartSpec.logCoords B y‖ ≤
      ((d : ℝ) * H) * ‖ChartSpec.logCoords b x - ChartSpec.logCoords b y‖ := by
  let A := B.equivFun.toLinearMap.comp b.equivFun.symm.toLinearMap
  have hA (i j : Fin d) : |A (Pi.single i 1) j| ≤ H := by
    have he : b.equivFun (b i) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [← he]
    change |B.equivFun (b.equivFun.symm (b.equivFun (b i))) j| ≤ H
    rw [b.equivFun.symm_apply_apply]
    exact abs_le_height (h i j)
  have he (z : N.G) : A (ChartSpec.logCoords b z) = ChartSpec.logCoords B z := by
    change B.equivFun (b.equivFun.symm (b.equivFun (N.log z))) = _
    rw [b.equivFun.symm_apply_apply]
    rfl
  simpa only [map_sub, he] using linearMap_supNorm_le A H hH hA
    (ChartSpec.logCoords b x - ChartSpec.logCoords b y)

end Coordinates

section Decorations

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  {G : ComparisonGraph X d V E C}

open GridsSpec

/-- Apply the sampled-grid denominator and the normal quotient to all of the
returned right factors at once. -/
theorem normalDecorationReturn
    (s k : ℕ) :
    ∃ Ccover : ℕ,
      ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (A : Lift G) (labels : Finset ℕ) (Δ : V → ℝ → N.G),
      IsCompositeLift A labels Δ →
      ∀ (U : Finset V) (Hgroup Hgrid Hvector Hleft : ℕ),
        HasCommonFlow A U Hgroup Hgrid Hvector Hleft →
        ∀ (B : AdaptedIntegralBasis X d) (M b : ℕ),
          N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
          (∀ i j, RationalEntryHeightAtMost (B.basis.repr (G.basis i) j) M) →
          0 < b →
          (∀ x ∈ G.lattice, ChartSpec.logCoords G.basis x ∈ DenominatorGrid d b) →
          let n₀ := SpScaleSpec.N G.Y G.windows.length
          let S := SpScaleSpec.S G.Y G.windows.length
          ∃ (K : Subgroup N.G) (W : N.Algebra) (q P : ℕ)
            (Xstar Xplus : FilteredNilmanifold N k) (Bstar : AdaptedIntegralBasis Xstar d),
            IsRationalAbelianAtHeight X.lattice K G.basis (S ^ Hgroup) ∧ N.exp W ∈ K ∧
            (∀ i, |G.basis.repr W i| ≤ n₀ ^ Hvector) ∧
            0 < q ∧ (q : ℝ) ≤ S ^ Hgrid ∧
            Xstar.lattice ≤ X.lattice ∧ X.lattice ≤ Xplus.lattice ∧
            (Xstar.lattice.subgroupOf Xplus.lattice).Normal ∧
            Finite (Xplus.lattice ⧸ Xstar.lattice.subgroupOf Xplus.lattice) ∧
            let Bbudget := budget d (M * (b * q ^ k * k.factorial)) Ccover
            ChartSpec.RationalBasis Bstar.basis Bbudget ∧
            BoundedChange G.basis Bstar.basis Bbudget ∧
            0 < P ∧ P ≤ Bbudget ∧
            ∀ a ∈ U, ∃ (c : ℝ) (L σ : ℝ → N.G),
              0 < c ∧
              HasControlledLeftFactor G.basis (SpRelationSpec.window G.windows a) (S ^ Hleft) L ∧
              X.OnGrid (q : ℝ) G.lattice σ ∧ X.OnGrid 1 Xplus.lattice σ ∧
              NormalSublatticeSpec.HasPeriod Xstar.lattice P (fun n : ℤ => σ n) ∧
              ∀ t ∈ (SpRelationSpec.window G.windows a).points,
                G.windows.trajectory a t = L t * N.exp (Real.log (c * t) • W) * σ t := by
  obtain ⟨Ccover, hCover⟩ := decorationPeriod.{u,v} s k
  refine ⟨Ccover, ?_⟩
  intro N d X V E _ _ C G A labels Δ hcomp U Hgroup Hgrid Hvector Hleft hFlow B M b hs hM hB hba hb hlog
  obtain ⟨K, W, q, hK, hW, hsize, hq, hqsize, hData⟩ := hFlow
  have hden : 0 < b * q ^ k * k.factorial := by positivity
  obtain ⟨Xstar, Xplus, Bstar, P, _, hstar, hplus, hNormal, hfinite, hRat,
    hChange, hP, hPsize, hperiod⟩ :=
    hCover N d M X B G.basis hs hM hB hba _ hden
  refine ⟨K, W, q, P, Xstar, Xplus, Bstar, hK, hW, hsize, hq, hqsize, hstar, hplus,
    hNormal, hfinite, hRat, hChange, hP, hPsize, ?_⟩
  intro a ha
  obtain ⟨c, L, ρ, hc, hL, hρ, hflow⟩ := hData a ha
  let σ (t : ℝ) := ρ ((A.factor : ℝ) * t) * (Δ a t)⁻¹
  obtain ⟨hc', hL', hσ, hflow'⟩ := returnToWindows G A labels Δ hcomp a q W c _ L ρ hc hL hρ hflow
  obtain ⟨p, hp, hden⟩ := decorationDenominator G q b hq hb hlog σ hσ
  obtain ⟨hOn, hPeriod⟩ := hperiod p hden
  rw [hp] at hOn hPeriod
  exact ⟨(A.factor : ℝ) * c, fun t => L ((A.factor : ℝ) * t), σ,
    hc', hL', hσ, hOn, hPeriod, hflow'⟩
end Decorations

section RationalCoordinates

open RationalOpsSpec
open scoped Matrix

/-- For an injective coordinate embedding with rational entries of bounded
height, a bounded rational section recovers the source coordinates. -/
theorem boundedCoordinateInverse {d e : ℕ}
    (A : Matrix (Fin d) (Fin e) ℚ) (M : ℕ)
    (hM : 1 ≤ M) (hA : MatrixBounded M A)
    (hInj : Function.Injective (fun x : Fin e → ℝ => A.map ((↑) : ℚ → ℝ) *ᵥ x)) :
    ∀ x : Fin e → ℝ, ‖x‖ ≤ (d : ℝ) * (inverseBound e M : ℝ) *
      ‖A.map ((↑) : ℚ → ℝ) *ᵥ x‖ := by
  obtain ⟨S, hS, hproj, _⟩ := RationalOps.section A M hM hA
  have hReal : (A.map ((↑) : ℚ → ℝ)) * (S.map ((↑) : ℚ → ℝ)) * (A.map ((↑) : ℚ → ℝ)) =
      A.map ((↑) : ℚ → ℝ) := by
    have h := congrArg (fun a : Matrix (Fin d) (Fin e) ℚ => a.map (Rat.castHom ℝ)) hproj
    simp only [Matrix.map_mul] at h
    simpa only [Rat.coe_castHom] using h
  intro x
  have hI : S.map ((↑) : ℚ → ℝ) *ᵥ (A.map ((↑) : ℚ → ℝ) *ᵥ x) = x := by
    apply hInj
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg (fun a => a *ᵥ x) hReal
  have h := RationalOps.realSize S _ hS (A.map ((↑) : ℚ → ℝ) *ᵥ x)
  rw [hI] at h
  simpa using h

/-- The rational height of each coordinate after changing ambient basis. -/
theorem changeBasisHeight {d e : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b B : Module.Basis (Fin d) ℝ V) (a : Fin e → V) (M H : ℕ)
    (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hB : ∀ i j, RationalEntryHeightAtMost (B.repr (b i) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) H) :
    ∀ i j, RationalEntryHeightAtMost (B.repr (a i) j) (sumBound d (M * H)) := by
  classical
  choose C hC hCbound using hB
  choose Z hZ hZbound using ha
  let U : Matrix (Fin d) (Fin d) ℚ := fun j i => C i j
  let W : Matrix (Fin d) (Fin e) ℚ := fun j i => Z i j
  have hU : MatrixBounded M U := by
    intro j i
    exact_mod_cast hCbound i j
  have hV : MatrixBounded H W := by
    intro j i
    exact_mod_cast hZbound i j
  have hp := RationalOps.matrixProduct U W M H hM hH hU hV
  intro i j
  refine ⟨(U * W) j i, ?_, ?_⟩
  · have he : B.repr (a i) j = ∑ l : Fin d, b.repr (a i) l * B.repr (b l) j := by
      conv_lhs => rw [← b.sum_repr (a i)]
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [he, Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    rw [show (U j l : ℝ) = _ from hC l j, show (W l i : ℝ) = _ from hZ i l, mul_comm]
  · have h := hp j i
    simp only [Fintype.card_fin] at h
    exact_mod_cast h

end RationalCoordinates

section QuantitativeAbelianFlow

open RationalOpsSpec GridsSpec
open scoped Matrix

variable {N : NilpotentLieGroup.{u,v}} {d e k : ℕ} {X : FilteredNilmanifold N k}

theorem abelianTorusGrid (s k : ℕ) : ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d e M R : ℕ) (Xstar : FilteredNilmanifold N k)
      (Bstar : AdaptedIntegralBasis Xstar d)
      (b : Module.Basis (Fin d) ℝ N.Algebra)
      (U : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ U)
      (_hs : N.lowerCentral (s + 1) = ⊥) (_hM : 1 ≤ M) (_hR : 1 ≤ R),
      ChartSpec.RationalBasis Bstar.basis M →
      (∀ i j, RationalEntryHeightAtMost (Bstar.basis.repr (b i) j) M) →
      (∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) R) →
      ∃ m : ℕ, 0 < m ∧ m ≤ budget d (M + sumBound d (M * R)) C ∧
        ∀ x ∈ Grid e m, N.exp (a.equivFun.symm x : U) ∈ Xstar.lattice := by
  obtain ⟨C, hsub⟩ := Grids.subgroupGrids.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d e M R Xstar Bstar b U a hs hM hR hB hb ha
  let H := M + sumBound d (M * R)
  have hH : 1 ≤ H := hM.trans (Nat.le_add_right _ _)
  have hr : ChartSpec.RationalBasis Bstar.basis H := by
    intro i j l
    obtain ⟨q, hq, hq'⟩ := hB i j l
    exact ⟨q, hq, hq'.trans (by exact_mod_cast Nat.le_add_right M (sumBound d (M * R)))⟩
  have ha' (i : Fin e) (j : Fin d) : RationalEntryHeightAtMost (Bstar.basis.repr (a i : N.Algebra) j) H := by
    obtain ⟨q, hq, hq'⟩ := changeBasisHeight b Bstar.basis (fun i => (a i : N.Algebra)) M R hM hR hb ha i j
    exact ⟨q, hq, hq'.trans (by exact_mod_cast Nat.le_add_left (sumBound d (M * R)) M)⟩
  obtain ⟨_, _, _, _, ⟨inner, _, hInner, _, hInnerSize, _, hgrid, _⟩, _⟩ :=
    hsub N d H Xstar Bstar U e a hs hH hr ha'
  exact ⟨inner, hInner, hInnerSize, hgrid⟩

/-- Height bounds on a rational basis of the abelian subalgebra give
both the upper norm bound on its parameterization and the inverse
bound needed for the frequencies. -/
theorem flowCoordinatesNorm
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (U : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ U)
    (M : ℕ) (hM : 1 ≤ M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    e ≤ d ∧
    (∀ x : Fin e → ℝ, ‖b.equivFun (a.equivFun.symm x : U)‖ ≤ (e : ℝ) * M * ‖x‖) ∧
    ∀ W : U, ‖a.equivFun W‖ ≤ (d : ℝ) * (inverseBound e M : ℝ) * ‖b.equivFun (W : N.Algebra)‖ := by
  classical
  choose A hA hm using ha
  let B : Matrix (Fin d) (Fin e) ℚ := fun j i => A i j
  have hB : MatrixBounded M B := by
    intro j i
    exact_mod_cast hm i j
  have he (x : Fin e → ℝ) :
      B.map ((↑) : ℚ → ℝ) *ᵥ x = b.equivFun (a.equivFun.symm x : U) := by
    funext j
    change (∑ i, (B j i : ℝ) * x i) = b.repr (a.equivFun.symm x : U) j
    have hx : a.equivFun.symm x = ∑ i, x i • a i := by
      simpa only [a.equivFun.apply_symm_apply] using (a.sum_equivFun (a.equivFun.symm x)).symm
    rw [hx]
    have hsum : ((∑ i, x i • a i : U) : N.Algebra) = ∑ i, x i • (a i : N.Algebra) := by
      change U.subtype (∑ i, x i • a i) = _
      simp
    rw [hsum, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (B j i : ℝ) = _ from hA i j]
    simp [mul_comm]
  have hi : Function.Injective (fun x : Fin e → ℝ => B.map ((↑) : ℚ → ℝ) *ᵥ x) := by
    intro x y h
    dsimp only at h
    rw [he, he] at h
    exact a.equivFun.symm.injective (Subtype.ext (b.equivFun.injective h))
  have hDim : Module.finrank ℝ U ≤ Module.finrank ℝ N.Algebra := Submodule.finrank_le U.toSubmodule
  have hDim' : e ≤ d := by
    rwa [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis b, Fintype.card_fin,
      Fintype.card_fin] at hDim
  refine ⟨hDim', ?_, ?_⟩
  · intro x
    have h := RationalOps.realSize B M hB x
    simpa only [he, Fintype.card_fin] using h
  · intro W
    simpa only [he, a.equivFun.symm_apply_apply] using
      boundedCoordinateInverse B M hM hB hi (a.equivFun W)

end QuantitativeAbelianFlow

section FromChart

open scoped NNReal
open PositiveApproximationSpec (UnitTorus)

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}

/-- Assemble the approximation on the original integer samples using the
controlled parameters of the common torus chart. -/
theorem spectralFromChart (d p v : ℕ) :
    ∃ C₀ C₁ : ℕ, 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} {X : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis X d) {ι : Type w} (e : ℕ) (L Y : ℝ) (I : ι → ShortInterval)
      (test : ι → IntegerSequence)
      (Γstar Γplus : Subgroup N.G) (_hstar : Γstar ≤ X.lattice) (_hplus : X.lattice ≤ Γplus)
      (_hn : (Γstar.subgroupOf Γplus).Normal)
      (P q : ℕ) (_hP : 0 < P) (_hq : 0 < q)
      (σ : ι → ℝ → N.G)
      (φ : (Fin e → ℝ) → N.G) (ω : Fin e → ℝ)
      (c : ι → ℝ) (E : ι → ℝ → N.G)
      (b : ι → ℝ → ℂ) (v₀ : ι → IntegerSequence) (F : ι → X.Quotient → ℂ)
      (basis : Module.Basis (Fin d) ℝ N.Algebra) (W D C : ℝ) (K₁ K₂ K₃ H : ℝ≥0),
      e ≤ d → 2 ≤ L → 2 ≤ Y → L ≤ Y ^ (2 : ℕ) →
      (P : ℝ) * q ≤ L ^ p → ‖ω‖ ≤ Y ^ v →
      ((K₃ * K₂ * K₁ : ℝ≥0) : ℝ) ≤ L ^ p →
      (H : ℝ) + (K₃ : ℝ) * C * D * W ≤ L ^ p →
      0 ≤ W → 0 ≤ D → 0 ≤ C →
      (∀ a, 0 < (I a).length ∧ 0 ≤ (I a).v ∧ 0 < c a) →
      (∀ a n, σ a (n : ℤ) ∈ Γplus) →
      (∀ a, NormalSublatticeSpec.HasPeriod Γstar P (fun n : ℤ => σ a n)) →
      (∀ x y, φ (x + y) = φ x * φ y) →
      (∀ z : Fin e → ℤ, φ (fun i => (z i : ℝ)) ∈ Γstar) →
      (∀ x, B.chainDistance 1 (φ x) ≤ (K₁ : ℝ) * ‖x‖) →
      (∀ a, HasControlledLeftFactor basis (I a) W (E a)) →
      (∀ x y : N.G,
        ‖ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y‖ ≤
          D * ‖ChartSpec.logCoords basis x - ChartSpec.logCoords basis y‖) →
      (∀ a, ∀ s ∈ (I a).points, ∀ t ∈ (I a).points, B.chainDistance (E a s) (E a t) ≤
        C * ‖ChartSpec.logCoords B.basis (E a s) - ChartSpec.logCoords B.basis (E a t)‖) →
      (∀ a, ∀ t ∈ (I a).points, ∀ x y, B.chainDistance (E a t * x) (E a t * y) ≤
        (K₂ : ℝ) * B.chainDistance x y) →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖b a s‖ ≤ 1) →
      (∀ a, LipschitzOnWith H (b a) (Set.Icc (0 : ℝ) 1)) →
      (∀ a, OneBoundedOnIntegers (v₀ a) ∧ Function.Periodic (v₀ a) (q : ℤ)) →
      (∀ a z, ‖F a z‖ ≤ 1) →
      (∀ a x y, ‖F a x - F a y‖ ≤ (K₃ : ℝ) * B.quotientDistance x y) →
      (∀ a, ∀ n ∈ (I a).integers, test a n = b a (((n : ℝ) - (I a).v) / (I a).length) *
        v₀ a n * F a (QuotientGroup.mk
          (E a (n : ℝ) * φ (Real.log (c a * n) • ω) * σ a (n : ℝ)))) →
      ∀ Cpieces : ℕ, C₀ ≤ Cpieces →
      let M := Nat.ceil (L ^ Cpieces)
      ∃ (Q : ℕ) (Ω : Finset ℝ) (coeff : ι → Fin M → ZMod Q → ℝ → ℂ),
        0 < Q ∧ q ∣ Q ∧ (Q : ℝ) ≤ L ^ Cpieces ∧
        (Ω.card : ℝ) ≤ L ^ Cpieces ∧ (∀ τ ∈ Ω, |τ| ≤ Y ^ C₁) ∧
        ∀ a j,
          (∀ r : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff a j) r t‖ ≤ 1) ∧
          (∀ r : ZMod Q, ∀ τ ∈ Ω, ‖coeff a j r τ‖ ≤ 1) ∧
          ∀ n ∈ (piece (I a) M j).integers,
            ‖spectralValue Ω (coeff a j) (n : ZMod Q) (n : ℝ) -
              conjugate (test a n)‖ ≤ (L ^ (2 : ℕ))⁻¹ := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hAsm⟩ := assembleSpectralApproximation d p v
  refine ⟨max C₀ (p + 3), C₁, hC₀.trans (le_max_left ..), hC₁, ?_⟩
  intro N k X B ι e L Y I test Γstar Γplus hstar hplus hn P q hP hq σ φ ω c E b v₀ F basis W D C K₁ K₂ K₃ H
    he hL hY hLY hPeriod hω hTorus hFreeze hW hD hCnonneg hI hσ hσper hadd hint hrad
    hE hChange hChain hleft hb hbLip hv hF hLip hTest Cpieces hC
  let Q := P.lcm q
  let M := Nat.ceil (L ^ Cpieces)
  have hQ : 0 < Q := Nat.lcm_pos hP hq
  have hL' : 1 ≤ L := by linarith
  have hpow : p + 3 ≤ Cpieces := (le_max_right _ _).trans hC
  have hM : L ^ Cpieces ≤ (M : ℝ) := Nat.le_ceil _
  have hM' : 0 < (M : ℝ) := (by positivity : 0 < L ^ Cpieces).trans_le hM
  let anchor (i : ι × Fin M) := let J := piece (I i.1) M i.2; J.v + J.length
  have hAnchor (i : ι × Fin M) : anchor i ∈ (I i.1).points :=
    (pieceGeometry (I i.1) (hI i.1).1 M i.2).1
  have hNorm (i : ι × Fin M) : (anchor i - (I i.1).v) / (I i.1).length ∈ Set.Icc (0 : ℝ) 1 := by
    have ht := hAnchor i
    change (I i.1).v < anchor i ∧ anchor i ≤ (I i.1).v + (I i.1).length at ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1.le) (hI i.1).1.le,
      (div_le_iff₀ (hI i.1).1).mpr (by linarith [ht.2])⟩
  let c' (i : ι × Fin M) := c i.1
  let samples (i : ι × Fin M) := (piece (I i.1) M i.2).integers
  choose f hLf hFf hEq using fun i : ι × Fin M =>
    frozenResidueTable B Γstar Γplus hstar hplus hn P q Q (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
      hQ (fun n => σ i.1 n) (hσ i.1) (hσper i.1) (v₀ i.1) (hv i.1).1 (hv i.1).2
      (E i.1 (anchor i)) φ hadd hint K₁ K₂ K₃ hrad (hleft i.1 _ (hAnchor i)) (F i.1)
      (b i.1 ((anchor i - (I i.1).v) / (I i.1).length)) (hb i.1 _ (hNorm i))
      (hF i.1) (hLip i.1)
  have hmem (i : ι × Fin M) (n : ℤ) (hni : n ∈ samples i) :
      (n : ℝ) ∈ (I i.1).points := (pieceGeometry (I i.1) (hI i.1).1 M i.2).2 _
        ((mem_integers _ _).mp hni) |>.1
  have hpos (i : ι × Fin M) (n : ℤ) (hni : n ∈ samples i) : 0 < n := by
    have hn' := (hI i.1).2.1.trans_lt (hmem i n hni).1
    exact_mod_cast hn'
  have hErr (i : ι × Fin M) (n : ℤ) (hni : n ∈ samples i) :
      let z : UnitTorus e := fun j => (ω j * Real.log (c' i * (n : ℝ)) : AddCircle (1 : ℝ))
      ‖f i (n : ZMod Q) z - test i.1 n‖ ≤ (L ^ (2 : ℕ))⁻¹ / 2 := by
    have htest := hTest i.1 n ((mem_integers _ _).mpr (hmem i n hni))
    dsimp only
    have hz (j : Fin e) : ω j * Real.log (c' i * (n : ℝ)) =
        (Real.log (c i.1 * n) • ω) j := by simp [c', mul_comm]
    simp_rw [hz]
    rw [hEq, htest, norm_sub_rev]
    have hf := freezeSample B basis (I i.1) (hI i.1).1 (E i.1) W hW (hE i.1) D hD hChange
      C hCnonneg (hChain i.1) (F i.1) K₃ K₃.coe_nonneg (hF i.1) (hLip i.1) (b i.1) H (hb i.1)
      (hbLip i.1) (v₀ i.1 n) ((hv i.1).1 n) (φ (Real.log (c i.1 * n) • ω) * σ i.1 n)
      M i.2 n ((mem_integers _ _).mp hni)
    have hBound : L ^ p / (M : ℝ) ≤ (L ^ (2 : ℕ))⁻¹ / 2 := by
      have hLL : 2 * L ^ (2 : ℕ) * L ^ p ≤ (M : ℝ) := calc
        _ = 2 * (L ^ p * L ^ (2 : ℕ)) := by ring
        _ ≤ L * (L ^ p * L ^ (2 : ℕ)) := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ (p + 3) := by rw [pow_add, pow_succ L 2]; ring
        _ ≤ _ := (pow_le_pow_right₀ hL' hpow).trans hM
      rw [inv_eq_one_div, div_div]
      exact (div_le_div_iff₀ hM' (by positivity)).mpr (by nlinarith)
    simpa only [anchor, mul_assoc] using hf.trans ((div_le_div_of_nonneg_right hFreeze hM'.le).trans hBound)
  obtain ⟨Ω, coeff, hCard, hFreq, hCoe⟩ :=
    hAsm Q e L Y ω c' (fun i => (hI i.1).2.2) f (K₃ * K₂ * K₁)
      (fun i => test i.1) samples he hL hY hLY hTorus hω hLf hFf hpos hErr
  have hCQ : (Q : ℝ) ≤ L ^ Cpieces := by
    have h : (Q : ℝ) ≤ (P : ℝ) * q := by exact_mod_cast Nat.lcm_le_mul hP hq
    exact h.trans (hPeriod.trans (pow_le_pow_right₀ hL' (by omega)))
  refine ⟨Q, Ω, fun a j => coeff (a, j), hQ, Nat.dvd_lcm_right .., hCQ,
    hCard.trans (pow_le_pow_right₀ hL' ((le_max_left ..).trans hC)), hFreq, ?_⟩
  intro a j
  exact ⟨fun r => (hCoe (a, j) r).2.1, fun r => (hCoe (a, j) r).1,
    fun n hn' => (hCoe (a, j) (n : ZMod Q)).2.2 n hn' rfl⟩

end FromChart

section StructuralPowers

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- Every fixed coefficient in a polynomial scale bound can be absorbed
into a fixed power uniformly for scales at least two. -/
theorem absorbScaleConstant (A : ℝ) (a : ℕ) :
    ∃ b : ℕ, ∀ L : ℝ, 2 ≤ L → A * L ^ a ≤ L ^ b := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt A (by norm_num : 1 < (2 : ℝ))
  refine ⟨c + a, fun L hL => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (hc.le.trans (pow_le_pow_left₀ (by norm_num) hL c)) (by positivity)

/-- The log-scale bounds in the Specs imply the inequalities used by the
Fourier cutoff and the final frequency estimate. -/
theorem frequencyScale (L Y h : ℝ)
    (_hL : 2 ≤ L) (hS : 2 ≤ SpScaleSpec.S Y h)
    (hLS : L / 2 ≤ SpScaleSpec.S Y h) (hh : 1 ≤ h) (hY : 0 < Y) :
    2 ≤ Y ∧ L ≤ Y ^ (2 : ℕ) ∧ SpScaleSpec.N Y h ≤ Y := by
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hN : 0 < SpScaleSpec.N Y h := div_pos hY hh'
  have hNY : SpScaleSpec.N Y h ≤ Y := div_le_self hY.le hh
  have hlog := Real.log_le_sub_one_of_pos hN
  change Real.log (SpScaleSpec.N Y h) ≤ SpScaleSpec.N Y h - 1 at hlog
  unfold SpScaleSpec.S at hS hLS
  have h2Y : 2 ≤ Y := by linarith
  refine ⟨h2Y, ?_, hNY⟩
  nlinarith [sq_nonneg (Y - 1)]

/-- A coordinate Lipschitz norm can be enlarged to a concrete constant
from the infimum definition used in the terminal test. -/
theorem observableLipschitz {N : NilpotentLieGroup.{u,v}} {d k : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (H : ℝ) (hH : 0 < H)
    (hF : B.LipschitzObservable F) (hNorm : B.lipschitzNorm F ≤ H)
    (hSup : ∀ x, ‖F x‖ ≤ 1) :
    ∀ x y, ‖F x - F y‖ ≤ (2 * H) * B.quotientDistance x y := by
  let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
  have hNE : S.Nonempty := hF
  have hsup : 0 ≤ ⨆ x : X.Quotient, ‖F x‖ := by
    have hbd : BddAbove (Set.range fun x : X.Quotient => ‖F x‖) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact hSup x⟩
    exact (norm_nonneg (F (QuotientGroup.mk 1))).trans
      (le_ciSup hbd (QuotientGroup.mk 1))
  have hInf : sInf S ≤ H := by
    change (⨆ x : X.Quotient, ‖F x‖) + sInf S ≤ H at hNorm
    linarith
  obtain ⟨C, hC, hc⟩ := exists_lt_of_csInf_lt hNE (show sInf S < 2 * H by linarith)
  intro x y
  exact (hC.2 x y).trans (mul_le_mul_of_nonneg_right hc.le (quotientDistance_nonneg B x y))

end StructuralPowers

section CommonTorusChart

open RationalOpsSpec GridsSpec

/-- Quantitative coordinates for the common abelian flow after passing to
the normal sublattice. The inner lattice grid gives a finite cover of
the subgroup torus, and the observable on this cover descends by normality. -/
theorem commonTorusChart (s k : ℕ) :
    ∃ C : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (d M R : ℕ)
      (X Xstar : FilteredNilmanifold N k) (_B : AdaptedIntegralBasis X d)
      (Bstar : AdaptedIntegralBasis Xstar d) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (K : Subgroup N.G) (W : N.Algebra),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → 1 ≤ R →
      ChartSpec.RationalBasis Bstar.basis M →
      (∀ i j, RationalEntryHeightAtMost (Bstar.basis.repr (b i) j) M) →
      IsRationalAbelianAtHeight X.lattice K b R → N.exp W ∈ K →
      ∃ (e : ℕ) (ψ : (Fin e → ℝ) →ₗ[ℝ] N.Algebra) (ω : Fin e → ℝ),
        e ≤ d ∧
        (∀ x y, N.exp (ψ (x + y)) = N.exp (ψ x) * N.exp (ψ y)) ∧
        (∀ z : Fin e → ℤ, N.exp (ψ (fun i => (z i : ℝ))) ∈ Xstar.lattice) ∧
        ψ ω = W ∧
        (∀ x, ‖b.equivFun (ψ x)‖ ≤
          (e : ℝ) * R * (budget d (M + sumBound d (M * R)) C : ℝ) * ‖x‖) ∧
        ‖ω‖ ≤ (d : ℝ) * (inverseBound e R : ℝ) * ‖b.equivFun W‖ := by
  obtain ⟨C, hc⟩ := abelianTorusGrid.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M R X Xstar B Bstar b K W hs hM hR hB hb hK hW
  obtain ⟨U, hU, hAdd⟩ := abelianLogSubalgebra B K s hs hK.1 hK.2.1
  obtain ⟨T, e, a, hT, hA⟩ := hK.2.2
  have hEq : T = U.toSubmodule := by
    ext z
    change z ∈ (T : Set N.Algebra) ↔ z ∈ (U : Set N.Algebra)
    rw [hT, hU]
  subst T
  let a' : Module.Basis (Fin e) ℝ U := a
  obtain ⟨m, hm, hmsize, hGrid⟩ := hc N d e M R Xstar Bstar b U a' hs hM hR hB hb hA
  obtain ⟨he, hf, hInv⟩ := flowCoordinatesNorm b U a' R hR hA
  have hWU : W ∈ U := by
    change W ∈ (U : Set N.Algebra)
    rw [hU]
    exact hW
  let W' : U := ⟨W, hWU⟩
  let ψ : (Fin e → ℝ) →ₗ[ℝ] N.Algebra :=
    U.subtype.comp ((m : ℝ) • a'.equivFun.symm.toLinearMap)
  let ω : Fin e → ℝ := (m : ℝ)⁻¹ • a'.equivFun W'
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hψ (x : Fin e → ℝ) : ψ x = (a'.equivFun.symm ((m : ℝ) • x) : U) := by
    change ((m : ℝ) • a'.equivFun.symm x : U).val = _
    rw [map_smul]
  refine ⟨e, ψ, ω, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [hψ, smul_add, map_add]
    exact hAdd _ _
  · intro z
    rw [hψ]
    exact hGrid _ ⟨z, rfl⟩
  · rw [hψ, show (m : ℝ) • ω = a'.equivFun W' from smul_inv_smul₀ hm'.ne' _,
      a'.equivFun.symm_apply_apply]
  · intro x
    rw [hψ]
    calc
      _ ≤ (e : ℝ) * R * ‖(m : ℝ) • x‖ := hf _
      _ = (e : ℝ) * R * m * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm']
        ring
      _ ≤ _ := by gcongr
  · have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm₁
    calc
      ‖ω‖ = (m : ℝ)⁻¹ * ‖a'.equivFun W'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ 1 * ‖a'.equivFun W'‖ := mul_le_mul_of_nonneg_right hmi (norm_nonneg _)
      _ ≤ _ := by simpa using hInv W'

end CommonTorusChart

section Growth

private def PowerBound (f : ℝ → ℝ) : Prop :=
  ∃ p : ℕ, ∀ x : ℝ, 2 ≤ x → 0 ≤ f x ∧ f x ≤ x ^ p

private theorem powerBound_const {r : ℝ} (hr : 0 ≤ r) : PowerBound (fun _ => r) := by
  obtain ⟨p, hp⟩ := absorbScaleConstant r 0
  exact ⟨p, fun x hx => ⟨hr, by simpa using hp x hx⟩⟩

private theorem powerBound_id : PowerBound (fun x => x) :=
  ⟨1, fun x hx => ⟨by linarith, by simp⟩⟩

private theorem powerBound_mul {f g : ℝ → ℝ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, fun x hx => ⟨mul_nonneg (hp x hx).1 (hq x hx).1, ?_⟩⟩
  rw [pow_add]
  exact mul_le_mul (hp x hx).2 (hq x hx).2 (hq x hx).1 (by positivity)

private theorem powerBound_add {f g : ℝ → ℝ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨max p q + 1, fun x hx => ⟨add_nonneg (hp x hx).1 (hq x hx).1, ?_⟩⟩
  have hx' : 1 ≤ x := by linarith
  have hp' := (hp x hx).2.trans (pow_le_pow_right₀ hx' (le_max_left p q))
  have hq' := (hq x hx).2.trans (pow_le_pow_right₀ hx' (le_max_right p q))
  rw [pow_succ]
  refine (add_le_add hp' hq').trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

private theorem powerBound_pow {f : ℝ → ℝ} (hf : PowerBound f) (p : ℕ) :
    PowerBound (fun x => f x ^ p) := by
  obtain ⟨q, hq⟩ := hf
  refine ⟨q * p, fun x hx => ⟨pow_nonneg (hq x hx).1 _, ?_⟩⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (hq x hx).1 (hq x hx).2 _

private theorem powerBound_ceil {f : ℝ → ℝ} (hf : PowerBound f) :
    PowerBound (fun x => (Nat.ceil (f x) : ℝ)) := by
  obtain ⟨q, hq⟩ := powerBound_add hf (powerBound_const (r := 1) zero_le_one)
  obtain ⟨p, hp⟩ := hf
  exact ⟨q, fun x hx => ⟨by positivity, (Nat.ceil_lt_add_one (hp x hx).1).le.trans (hq x hx).2⟩⟩

private theorem powerBound_budget {f : ℝ → ℕ}
    (hf : PowerBound (fun x => (f x : ℝ))) (d C : ℕ) :
    PowerBound (fun x => (GridsSpec.budget d (f x) C : ℝ)) := by
  have h := powerBound_pow (powerBound_mul (powerBound_const (r := ((d + 2 : ℕ) : ℝ))
    (by positivity)) hf) ((d + 2) ^ (3 * C))
  convert h using 2
  simp [RationalOpsSpec.iteratedBudget]

private theorem powerBound_inverse {f : ℝ → ℕ}
    (hf : PowerBound (fun x => (f x : ℝ))) (d : ℕ) :
    PowerBound (fun x => (RationalOpsSpec.inverseBound d (f x) : ℝ)) := by
  have h :=
    powerBound_mul (powerBound_pow hf (d*d)) <|
      powerBound_mul (powerBound_const (r := (d.factorial : ℝ)) (by positivity))
        (powerBound_pow (powerBound_pow hf (d*d+1)) d)
  convert h using 2
  simp [RationalOpsSpec.inverseBound, RationalOpsSpec.detBound]

private theorem budget_mono_mass (d c : ℕ) {n m : ℕ} (h : n ≤ m) :
    GridsSpec.budget d n c ≤ GridsSpec.budget d m c := by
  change ((d + 2) * n) ^ _ ≤ ((d + 2) * m) ^ _
  gcongr

private theorem entryHeight_mono {x A B : ℝ} (h : RationalEntryHeightAtMost x A) (hAB : A ≤ B) :
    RationalEntryHeightAtMost x B := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hAB⟩

end Growth

open scoped NNReal

open private inverseBound_mono_size from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

set_option maxHeartbeats 1500000 in
theorem spectralReconstruction : spectralReconstructionStatement.{u,v,w,z} := by
  classical
  intro s k d hm hg hq hv hl
  obtain ⟨Cc, hDec⟩ := normalDecorationReturn.{u,v,w,z} s k
  obtain ⟨Cg, hTor⟩ := commonTorusChart.{u,v} s k
  obtain ⟨C₁, C₂, hDiff⟩ := chainDistance_le_logDifference.{u,v} s k
  obtain ⟨Cs, hStep⟩ := ChainMetric.singleStep.{u,v} s k
  obtain ⟨Ct, hTranslate⟩ := ChainMetric.translationComparison.{u,v} s k
  let B := GridsSpec.budget d
  let Hmax (x : ℝ) := (2 * x) ^ hm
  let Wmax (x : ℝ) := (2 * x) ^ hl
  let Qmax (x : ℝ) := Nat.ceil ((2 * x) ^ hq)
  let R (x : ℝ) := Nat.ceil ((2 * x) ^ hg)
  let D (x : ℝ) := (d : ℝ) * Hmax x
  let M (x : ℝ) := Nat.ceil (1 + Hmax x + D x * Wmax x)
  let BC (x : ℝ) := B (M x * (Nat.ceil (Hmax x) * Qmax x ^ k * k.factorial)) Cc
  let BT (x : ℝ) := B (BC x + RationalOpsSpec.sumBound d (BC x * R x)) Cg
  let C (x : ℝ) := (B (B (M x) C₁) C₂ : ℝ) * (B (M x) C₁ : ℝ)
  let K₁ (x : ℝ) := (B (M x) Cs : ℝ) * D x * d * R x * BT x
  let K₂ (x : ℝ) := (B (M x) Ct : ℝ)
  let K₃ (x : ℝ) := 2 * Hmax x
  have hBase := powerBound_mul (powerBound_const (r := 2) (by norm_num)) powerBound_id
  have hHmax : PowerBound Hmax := powerBound_pow hBase hm
  have hWmax : PowerBound Wmax := powerBound_pow hBase hl
  have hQmax : PowerBound (fun x => (Qmax x : ℝ)) := powerBound_ceil (powerBound_pow hBase hq)
  have hR : PowerBound (fun x => (R x : ℝ)) := powerBound_ceil (powerBound_pow hBase hg)
  have hD : PowerBound D := powerBound_mul (powerBound_const (by positivity)) hHmax
  have hM : PowerBound (fun x => (M x : ℝ)) := powerBound_ceil
    (powerBound_add (powerBound_add (powerBound_const (by positivity)) hHmax) (powerBound_mul hD hWmax))
  have hBC : PowerBound (fun x => (BC x : ℝ)) := by
    apply powerBound_budget _ d Cc
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact powerBound_mul hM (powerBound_mul (powerBound_mul (powerBound_ceil hHmax)
      (powerBound_pow hQmax k)) (powerBound_const (r := (k.factorial : ℝ)) (by positivity)))
  have hBT : PowerBound (fun x => (BT x : ℝ)) := by
    apply powerBound_budget _ d Cg
    simp only [Nat.cast_add, RationalOpsSpec.sumBound, Nat.cast_mul, Nat.cast_pow]
    exact powerBound_add hBC (powerBound_mul (powerBound_const (by positivity))
      (powerBound_pow (powerBound_mul hBC hR) d))
  have hC : PowerBound C := powerBound_mul (powerBound_budget (powerBound_budget hM d C₁) d C₂)
    (powerBound_budget hM d C₁)
  have hK₁ : PowerBound K₁ := powerBound_mul (powerBound_mul
    (powerBound_mul (powerBound_mul (powerBound_budget hM d Cs) hD)
      (powerBound_const (by positivity))) hR) hBT
  have hK₂ : PowerBound K₂ := powerBound_budget hM d Ct
  have hK₃ : PowerBound K₃ := powerBound_mul (powerBound_const (by norm_num)) hHmax
  obtain ⟨p, hp⟩ := powerBound_add (powerBound_add (powerBound_mul hBC hHmax)
      (powerBound_mul (powerBound_mul hK₃ hK₂) hK₁))
    (powerBound_add hHmax (powerBound_mul (powerBound_mul (powerBound_mul hK₃ hC) hD) hWmax))
  obtain ⟨pv, hpv⟩ := powerBound_mul (powerBound_const (r := (d : ℝ)) (by positivity))
    (powerBound_inverse hR d)
  obtain ⟨CP, CV, hCP, hCV, hFinish⟩ := spectralFromChart.{u,v,w} d p (2 * pv + hv)
  refine ⟨CP, CV, hCP, hCV, ?_⟩
  intro N X V E _ _ Cpos G A labels Δ U x Borig H b v₀ f test qmask weight r
    L h n₀ S hs hh hL hS hLS hSL hH hHsize hModel hChange hB hComposite hFlow hCard hqmask hqmaskSize hTest
    Cpieces hPieces
  have hLpos : 0 < L := by linarith
  have hSpos : 0 < S := by linarith
  have hHmax' : H ≤ Hmax L := hHsize.trans (pow_le_pow_left₀ hSpos.le hSL _)
  have hW : S ^ hl ≤ Wmax L := pow_le_pow_left₀ hSpos.le hSL _
  have hRsize : S ^ hg ≤ (R L : ℝ) :=
    (pow_le_pow_left₀ hSpos.le hSL _).trans (Nat.le_ceil _)
  have hR1 : 1 ≤ R L := Nat.one_le_ceil_iff.mpr (pow_pos (by positivity : 0 < 2 * L) hg)
  have hM1 : 1 ≤ M L := Nat.one_le_ceil_iff.mpr (by dsimp [M, D, Hmax, Wmax]; positivity)
  have hHM : H ≤ (M L : ℝ) := by
    have h : 0 ≤ D L * Wmax L := by dsimp [D, Hmax, Wmax]; positivity
    have h' : 1 + Hmax L + D L * Wmax L ≤ (M L : ℝ) := Nat.le_ceil _
    linarith
  have hB' : ChartSpec.RationalBasis Borig.basis (M L) := fun i j l => entryHeight_mono (hB i j l) hHM
  have hbM : ∀ i j, RationalEntryHeightAtMost (Borig.basis.repr (G.basis i) j) (M L) :=
    fun i j => entryHeight_mono (hChange i j).1 hHM
  obtain ⟨outer, inner, houter, _, hgrid⟩ := hModel.2.2.2.2.2.2.2.1
  have hLog (g : N.G) (hg' : g ∈ G.lattice) :
      ChartSpec.logCoords G.basis g ∈ GridsSpec.DenominatorGrid d outer := by
    intro i
    obtain ⟨z, hz⟩ := hgrid.2.2.2 g hg'
    refine ⟨z i, ?_⟩
    have ho : (outer : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgrid.1.ne'
    rw [hz]
    field_simp
  obtain ⟨K, W, q, P, Xstar, Xplus, Bstar, hK, hWmem, hWvec, hqpos, hqsize,
    hStar, hPlus, hNormal, hFinite, hRat, hChanges, hP, hPsize, hData⟩ :=
    hDec G A labels Δ hComposite U hg hq hv hl hFlow Borig (M L) outer hs hM1 hB' hbM
      hgrid.1 hLog
  have houter' : outer ≤ Nat.ceil (Hmax L) := by exact_mod_cast houter.trans (hHmax'.trans (Nat.le_ceil _))
  have hq' : q ≤ Qmax L := by
    exact_mod_cast hqsize.trans ((pow_le_pow_left₀ hSpos.le hSL _).trans (Nat.le_ceil _))
  have hBC' : B (M L * (outer * q ^ k * k.factorial)) Cc ≤ BC L := by
    apply budget_mono_mass
    gcongr
  have hP' := hPsize.trans hBC'
  have hBCpos : 1 ≤ BC L := hP.trans_le hP'
  have hK' : IsRationalAbelianAtHeight X.lattice K G.basis (R L) := by
    obtain ⟨hKr, hComm, T, e, a, hT, ha⟩ := hK
    exact ⟨hKr, hComm, T, e, a, hT, fun i j => entryHeight_mono (ha i j) hRsize⟩
  obtain ⟨e, ψ, ω, he, hφadd, hφgrid, hψ, hψnorm, hωnorm⟩ :=
    hTor N d (BC L) (R L) X Xstar Borig Bstar G.basis K W hs hBCpos hR1
      (fun i j l => entryHeight_mono (hRat i j l) (by exact_mod_cast hBC'))
      (fun i j => entryHeight_mono (hChanges.2 i j) (by exact_mod_cast hBC')) hK' hWmem
  let φ (y : Fin e → ℝ) := N.exp (ψ y)
  choose c Left σ hc hLeft hσq hσplus hσper hIdentity using fun a : ↥U => hData a a.property
  have hLeft' (a : ↥U) : HasControlledLeftFactor G.basis (SpRelationSpec.window G.windows a)
      (Wmax L) (Left a) := fun t ht => by
    obtain ⟨V', hd, h⟩ := hLeft a t ht
    exact ⟨V', hd, fun i => ⟨(h i).1.trans hW, (h i).2.trans hW⟩⟩
  have hChange' := logCoordinateChange Borig.basis G.basis (Hmax L) (by dsimp [Hmax]; positivity)
    (fun i j => entryHeight_mono (hChange i j).1 hHmax')
  have hLogOne (a : Module.Basis (Fin d) ℝ N.Algebra) : ChartSpec.logCoords a 1 = 0 := by
    have h := (Bch.diffeomorphism N).1 0
    rw [(ExpDerivative.exponential N).1.1] at h
    funext i
    change a.repr (N.log 1) i = 0
    rw [h, map_zero]
    rfl
  have hLogNorm (g : N.G) :
      ‖ChartSpec.logCoords Borig.basis g‖ ≤ D L * ‖ChartSpec.logCoords G.basis g‖ := by
    simpa only [hLogOne, sub_zero] using hChange' g 1
  have hLogBox (a : ↥U) (t : ℝ) (ht : t ∈ (SpRelationSpec.window G.windows a).points) :
      ‖ChartSpec.logCoords Borig.basis (Left a t)‖ ≤ (M L : ℝ) := by
    have h := hLogNorm (Left a t)
    obtain ⟨_, _, hcoord⟩ := hLeft' a t ht
    have h' : ‖ChartSpec.logCoords G.basis (Left a t)‖ ≤ Wmax L :=
      (pi_norm_le_iff_of_nonneg (show 0 ≤ Wmax L by dsimp [Wmax]; positivity)).mpr
        (fun i => by
          change ‖G.basis.repr (N.log (Left a t)) i‖ ≤ Wmax L
          rw [Real.norm_eq_abs]
          exact (hcoord i).1)
    exact h.trans ((mul_le_mul_of_nonneg_left h' (by dsimp [D, Hmax]; positivity)).trans
      (by linarith [Nat.le_ceil (1 + Hmax L + D L * Wmax L)]))
  have hKrad (y : Fin e → ℝ) : Borig.chainDistance 1 (φ y) ≤ K₁ L * ‖y‖ := by
    apply (radialDistance Borig (M L) Cs (hStep N d (M L) X Borig hs hM1 hB') (ψ y)).trans
    have h := hLogNorm (N.exp (ψ y))
    change ‖Borig.basis.equivFun (N.log (N.exp (ψ y)))‖ ≤
      D L * ‖G.basis.equivFun (N.log (N.exp (ψ y)))‖ at h
    rw [(Bch.diffeomorphism N).1] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left (hψnorm y) (by dsimp [D, Hmax]; positivity))
    have he' : (e : ℝ) * (R L : ℝ) * (BT L : ℝ) * ‖y‖ ≤
        (d : ℝ) * (R L : ℝ) * (BT L : ℝ) * ‖y‖ := by gcongr
    have ht := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he'
      (by dsimp [D, Hmax]; positivity))) (Nat.cast_nonneg (B (M L) Cs))
    change (B (M L) Cs : ℝ) * ‖Borig.basis.equivFun (ψ y)‖ ≤
      ((B (M L) Cs : ℝ) * D L * d * R L * BT L) * ‖y‖
    simpa only [mul_assoc] using ht
  obtain ⟨hY2, hLY, hNY⟩ := frequencyScale L G.Y G.windows.length hL hS hLS hh G.Y_pos
  have hω' : ‖ω‖ ≤ G.Y ^ (2 * pv + hv) := by
    have hVec : ‖G.basis.equivFun W‖ ≤ SpScaleSpec.N G.Y G.windows.length ^ hv :=
      (pi_norm_le_iff_of_nonneg (by unfold SpScaleSpec.N; positivity)).mpr fun i => by
        simpa [Module.Basis.equivFun_apply, Real.norm_eq_abs] using hWvec i
    have hinv := inverseBound_mono_size he hR1
    calc
      _ ≤ (d : ℝ) * (RationalOpsSpec.inverseBound e (R L) : ℝ) * ‖G.basis.equivFun W‖ := hωnorm
      _ ≤ L ^ pv * G.Y ^ hv := by
        refine mul_le_mul ?_ (hVec.trans (pow_le_pow_left₀ (by unfold SpScaleSpec.N; positivity) hNY _))
          (norm_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hinv) (Nat.cast_nonneg d)).trans (hpv L hL).2
      _ ≤ _ := by
        rw [pow_add, pow_mul]
        gcongr
  let K₁' : ℝ≥0 := ⟨K₁ L, (hK₁.choose_spec L hL).1⟩
  let K₂' : ℝ≥0 := ⟨K₂ L, (hK₂.choose_spec L hL).1⟩
  let K₃' : ℝ≥0 := ⟨K₃ L, (hK₃.choose_spec L hL).1⟩
  let HM : ℝ≥0 := ⟨Hmax L, (hHmax.choose_spec L hL).1⟩
  have hI (a : ↥U) : 0 < (SpRelationSpec.window G.windows a).length ∧
      0 ≤ (SpRelationSpec.window G.windows a).v ∧ 0 < c a := by
    refine ⟨G.windows.length_pos, ?_, hc a⟩
    have h := (G.positions a).1
    change _ ≤ G.windows.left a / G.windows.length at h
    have hdiv : 0 ≤ G.windows.left a / G.windows.length :=
      (mul_nonneg Cpos.lower_pos.le (by unfold SpScaleSpec.N; positivity)).trans h
    change 0 ≤ G.windows.left a
    simpa using (le_div_iff₀ G.windows.length_pos).mp hdiv
  have hMask (a : ↥U) := (hTest a a.property).2.1
  have hSmooth (a : ↥U) : LipschitzOnWith HM (b a) (Set.Icc 0 1) := by
    obtain ⟨K', hk', hk⟩ := (hMask a).2
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs'
    apply (hk'.dist_le_mul t ht s hs').trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    have hsup : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1, ‖b a t‖ := by
      have hbd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => ‖b a t‖) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hMask a).1 t t.property⟩
      exact (norm_nonneg _).trans (le_ciSup hbd ⟨0, by simp⟩)
    change (K' : ℝ) ≤ Hmax L
    linarith
  have hObs (a : ↥U) := (hTest a a.property).2.2.2.2
  have hLip (a : ↥U) (y z : X.Quotient) : ‖f a y - f a z‖ ≤ (K₃' : ℝ) * Borig.quotientDistance y z :=
    (observableLipschitz Borig (f a) H (by linarith) (hObs a).1 (hObs a).2.1 (hObs a).2.2.1 y z).trans
      (mul_le_mul_of_nonneg_right (show 2 * H ≤ 2 * Hmax L by linarith)
        (quotientDistance_nonneg Borig y z))
  have hEquality (a : ↥U) (n : ℤ) (hn : n ∈ (SpRelationSpec.window G.windows a).integers) :
      test a n = b a (((n : ℝ) - (SpRelationSpec.window G.windows a).v) /
        (SpRelationSpec.window G.windows a).length) * v₀ a n *
        f a (QuotientGroup.mk (Left a n * φ (Real.log (c a * n) • ω) * σ a n)) := by
    have h := (hObs a).2.2.2 n hn
    have heq := hIdentity a (n : ℝ) ((mem_integers _ _).mp hn)
    dsimp only [SpecdefSpec.terminalAtomValue] at h
    rw [heq] at h
    simpa [SpecdefSpec.terminalAtomValue, φ, map_smul, hψ] using h
  have hTotal := (hp L hL).2
  change (BC L : ℝ) * Hmax L + K₃ L * K₂ L * K₁ L +
    (Hmax L + K₃ L * C L * D L * Wmax L) ≤ L ^ p at hTotal
  have hBudget₁ : (P : ℝ) * qmask ≤ L ^ p := by
    apply le_trans _ hTotal
    have hP'' : (P : ℝ) ≤ BC L := by exact_mod_cast hP'
    have hq'' := hqmaskSize.trans hHmax'
    nlinarith [mul_nonneg (hK₃.choose_spec L hL).1
      (mul_nonneg (hK₂.choose_spec L hL).1 (hK₁.choose_spec L hL).1),
      mul_nonneg (hK₃.choose_spec L hL).1 (mul_nonneg (hC.choose_spec L hL).1
        (mul_nonneg (hD.choose_spec L hL).1 (hWmax.choose_spec L hL).1))]
  have hBudget₂ : ((K₃' * K₂' * K₁' : ℝ≥0) : ℝ) ≤ L ^ p := by
    change K₃ L * K₂ L * K₁ L ≤ L ^ p
    exact le_trans (by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (BC L)) (hHmax.choose_spec L hL).1,
        mul_nonneg (hK₃.choose_spec L hL).1 (mul_nonneg (hC.choose_spec L hL).1
          (mul_nonneg (hD.choose_spec L hL).1 (hWmax.choose_spec L hL).1))]) hTotal
  have hBudget₃ : (HM : ℝ) + (K₃' : ℝ) * C L * D L * Wmax L ≤ L ^ p := by
    exact le_trans (by
      change Hmax L + K₃ L * C L * D L * Wmax L ≤ _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (BC L)) (hHmax.choose_spec L hL).1,
        mul_nonneg (hK₃.choose_spec L hL).1
          (mul_nonneg (hK₂.choose_spec L hL).1 (hK₁.choose_spec L hL).1)]) hTotal
  obtain ⟨Q, Ω, coeff, hQ, hQdiv, hQsize, hΩsize, hFreq, hFin⟩ :=
    hFinish Borig e L G.Y (fun a : ↥U => SpRelationSpec.window G.windows a) (fun a => test a)
      Xstar.lattice Xplus.lattice hStar hPlus hNormal P qmask hP hqmask σ φ ω c Left
      (fun a => b a) (fun a => v₀ a) (fun a => f a) G.basis (Wmax L) (D L) (C L) K₁' K₂' K₃' HM
      he hL hY2 hLY hBudget₁ hω' hBudget₂ hBudget₃ (hWmax.choose_spec L hL).1
      (hD.choose_spec L hL).1 (hC.choose_spec L hL).1 hI
      (fun a n => by simpa using (hσplus a).2 n) hσper hφadd hφgrid hKrad hLeft' hChange'
      (fun a s hs' t ht' => hDiff N d (M L) X Borig hs hM1 hB' _ _ (hLogBox a s hs') (hLogBox a t ht'))
      (fun a t ht y z => (hTranslate N d (M L) X Borig hs hM1 hB' _ (hLogBox a t ht)).1 y z |>.1)
      (fun a => (hMask a).1) hSmooth
      (fun a => ⟨(hTest a a.property).2.2.1, (hTest a a.property).2.2.2.1⟩)
      (fun a => (hObs a).2.2.1) hLip hEquality Cpieces hPieces
  let coeff' (a : V) := if ha : a ∈ U then coeff ⟨a, ha⟩ else fun _ _ _ => 0
  refine ⟨Q, Ω, coeff', hQ, hQdiv, hQsize, hΩsize, hFreq, ?_⟩
  intro a ha j
  simpa only [coeff', dite_eq_left ha] using hFin ⟨a, ha⟩ j

end

end LocalUniformity.SpReconstruct
