import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpCommutator
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
import Batteries.Tactic.OpenPrivate

open Filter
open scoped ContDiff Manifold

namespace LocalUniformity.SpCommutator

open SpInvariantSpec SpInterpolateSpec SpCommutatorSpec

universe w u v

noncomputable section

open private root_nilpotency eventual_mul_bound logCoords_inv_norm sample_in_window
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInterpolate
open private radial_deriv_at_zero contMDiff_conjugation curve_unique radial_eq_curve
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l : Filter ι}

private def sample (A : DescentData R) (U : ι → ℝ) (i : ι)
    (e₀ e : ↥(A.retained i)) (j : ℕ) : (R.group i).G :=
  A.latticeConstant i e ^ j *
    (R.group i).exp ((-((j : ℝ) * sigma A U i e)) • W A U i e₀)

private theorem cross_samples {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hU : IsSelected l A D U)
    (hL : Controlled l R (L₁ A U)) (q : ℕ) :
    ∃ b : ℕ, ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis
        (L₀ A U i e₀ ((j : ℝ) * sigma A U i e))‖ ≤ Real.log (R.scale i) ^ b := by
  obtain ⟨K, hK, hwin⟩ := sample_in_window hA.1 hU q
  obtain ⟨b, hb⟩ := hL K hK 0
  obtain ⟨B, hR⟩ := hA.1.2.1
  obtain ⟨C, hsel⟩ := hU
  have hlog := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1
  refine ⟨b, ?_⟩
  filter_upwards [hR, hsel, hwin, hb, hlog] with i hr hs hw hc hl
  have hn := zero_lt_one.trans hr.1.2.1
  have hy := (div_pos hn (zero_lt_one.trans_le hr.1.1)).trans_le hr.2.1
  have hu : 0 < U i :=
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hr.1.2.1) _) (by norm_num)).trans_le
      hs.1.2.2.1
  intro e₀ e j hj
  let x := (j : ℝ) * sigma A U i e
  let t := R.root i * Real.exp (U i / R.scale i * x)
  have harg : R.scale i / U i * Real.log (t / R.root i) = x := by
    have ht : t / R.root i = Real.exp (U i / R.scale i * x) := by
      dsimp [t]
      field_simp
    rw [ht, Real.log_exp]
    field_simp
  have hL₀ : L₁ A U i e₀ t = L₀ A U i e₀ x := by rw [L₁, harg]
  rw [← hL₀]
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hl) b)).2
  intro m
  simpa only [iteratedDeriv_zero, Real.norm_eq_abs, Function.comp_apply] using
    (hc e₀ t (hw e j hj) m).2

private theorem bounded_samples {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hU : IsSelected l A D U) (q : ℕ) :
    ∃ b : ℕ, ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      ‖ChartSpec.logCoords (R.basis i).basis (sample A U i e₀ e j)‖ ≤
        Real.log (R.scale i) ^ b := by
  obtain ⟨_, _, hDiag, hL⟩ := SpInterpolate.descent_interpolation l R A D U hA hU
  obtain ⟨c, hc⟩ := cross_samples hA hU hL q
  obtain ⟨a, ha⟩ := hDiag q
  have hP := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop (R.dimension + 2 : ℝ)
  let I (i : ι) := ↥(A.retained i) × ↥(A.retained i) × Fin (q + 1)
  let x (i : ι) (p : I i) := (L₀ A U i p.2.1 ((p.2.2 : ℕ) * sigma A U i p.2.1))⁻¹
  let y (i : ι) (p : I i) := L₀ A U i p.1 ((p.2.2 : ℕ) * sigma A U i p.2.1)
  obtain ⟨b, hb⟩ := eventual_mul_bound hP hA.1.2.2 x y
    ⟨a, ha.mono fun i h p => by
      dsimp only [x]
      rw [logCoords_inv_norm]
      exact h p.2.1 p.2.2 (by have := p.2.2.isLt; omega)⟩
    ⟨c, hc.mono fun i h p => h p.1 p.2.1 p.2.2 (by have := p.2.2.isLt; omega)⟩
  obtain ⟨_, hs⟩ := hU
  refine ⟨b, ?_⟩
  filter_upwards [hb, hs] with i hi hsel
  intro e₀ e j hj
  let p : I i := (e₀, e, ⟨j, Nat.lt_succ_of_le hj⟩)
  have hσ : 0 < sigma A U i e := zero_lt_one.trans_le (hsel.2 e).1
  have hscalar : -((j : ℝ) * sigma A U i e) * (sigma A U i e)⁻¹ = -(j : ℝ) := by
    field_simp
  have he : (R.group i).exp ((-((j : ℝ) * sigma A U i e)) • W A U i e) =
      (A.latticeConstant i e ^ j)⁻¹ := by
    rw [W, smul_smul, hscalar]
    simpa [NilpotentLieGroup.realPower] using
      Bch.integerPower (R.group i) (A.latticeConstant i e) (-(j : ℤ))
  have hxy : x i p * y i p = sample A U i e₀ e j := by
    dsimp [x, y, p]
    simp only [L₀, he, sample]
    group
  exact hxy ▸ hi p

private theorem conjugation_samples {A : DescentData R} {D : ℕ} {U : ι → ℝ}
    (hA : IsDescentState l R A) (hU : IsSelected l A D U) (q : ℕ) :
    ∃ b : ℕ, ∀ᶠ i in l, ∀ (e₀ e : ↥(A.retained i)) (j : ℕ), j ≤ q →
      let a := (R.group i).exp ((j : ℝ) • (sigma A U i e • W A U i e₀))
      ‖ChartSpec.logCoords (R.basis i).basis (a * discrepancy A U i e₀ e * a⁻¹)‖ ≤
        Real.log (R.scale i) ^ b := by
  obtain ⟨a, ha⟩ := bounded_samples hA hU (q + 1)
  have hP := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop (R.dimension + 2 : ℝ)
  let I (i : ι) := ↥(A.retained i) × ↥(A.retained i) × Fin (q + 1)
  let x (i : ι) (p : I i) := (sample A U i p.1 p.2.1 ((p.2.2 : ℕ) + 1))⁻¹
  let y (i : ι) (p : I i) := sample A U i p.1 p.2.1 p.2.2
  obtain ⟨b, hb⟩ := eventual_mul_bound hP hA.1.2.2 x y
    ⟨a, ha.mono fun i h p => by
      dsimp only [x]
      rw [logCoords_inv_norm]
      exact h p.1 p.2.1 _ (by have := p.2.2.isLt; omega)⟩
    ⟨a, ha.mono fun i h p => h p.1 p.2.1 _ (by have := p.2.2.isLt; omega)⟩
  refine ⟨b, hb.mono fun i hi e₀ e j hj => ?_⟩
  let p : I i := (e₀, e, ⟨j, Nat.lt_succ_of_le hj⟩)
  let G := R.group i
  let X := sigma A U i e • W A U i e₀
  have hinv (t : ℝ) : G.exp ((-t) • X) = (G.exp (t • X))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← (ExpDerivative.oneParameter G X).2, neg_add_cancel, zero_smul,
      (ExpDerivative.exponential G).1.1]
  have hxy : x i p * y i p =
      G.exp ((j : ℝ) • X) * discrepancy A U i e₀ e * (G.exp ((j : ℝ) • X))⁻¹ := by
    dsimp [x, y, p, sample, discrepancy]
    simp only [← smul_smul, ← neg_mul]
    change ((A.latticeConstant i e ^ (j + 1) * G.exp
      ((-((j + 1 : ℕ) : ℝ)) • X))⁻¹ *
      (A.latticeConstant i e ^ j * G.exp ((-(j : ℝ)) • X))) = _
    rw [hinv, hinv, mul_inv_rev, inv_inv, Nat.cast_add, Nat.cast_one,
      (ExpDerivative.oneParameter G X).2, one_smul, pow_succ']
    change _ = G.exp ((j : ℝ) • X) * (G.exp X * (A.latticeConstant i e)⁻¹) *
      (G.exp ((j : ℝ) • X))⁻¹
    group
  change ‖ChartSpec.logCoords (R.basis i).basis
    (G.exp ((j : ℝ) • X) * discrepancy A U i e₀ e * (G.exp ((j : ℝ) • X))⁻¹)‖ ≤ _
  rw [← hxy]
  exact hi p

set_option backward.isDefEq.respectTransparency false in
/-- A smooth one-parameter subgroup follows the left-invariant field determined
by its initial tangent. -/
private theorem log_conjugation (G : NilpotentLieGroup.{u,v}) (g b : G.G) :
    G.log (g * b * g⁻¹) = ExpDerivative.adjoint G g (G.log b) := by
  let I := 𝓘(ℝ, G.Model)
  let J := 𝓘(ℝ, ℝ)
  let Y := G.log b
  let c := fun z : G.G => g * z * g⁻¹
  let r := fun t : ℝ => G.exp (t • Y)
  let γ := c ∘ r
  let Z := ExpDerivative.adjoint G g Y
  have hzero : r 0 = 1 := by simp [r, (ExpDerivative.exponential G).1.1]
  have hγ₀ : γ 0 = 1 := by simp [γ, c, hzero]
  have hr : ContMDiff J I ∞ r := (ExpDerivative.oneParameter G Y).1
  have hc : ContMDiff I I ∞ c := contMDiff_conjugation G g
  have hγ : ContMDiff J I ∞ γ := hc.comp hr
  have hγadd (t s : ℝ) : γ (t + s) = γ t * γ s := by
    change c (r (t + s)) = c (r t) * c (r s)
    rw [show r (t + s) = r t * r s from (ExpDerivative.oneParameter G Y).2 t s]
    exact conj_mul.symm
  have hd₀ : (show G.Model from mfderiv J I γ 0 (1 : ℝ)) = (show G.Model from Z) := by
    change (mfderiv J I (c ∘ r) 0 (1 : ℝ) : G.Model) = (Z : G.Model)
    rw [mfderiv_comp 0 (hc.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
    let T : G.Model →L[ℝ] G.Model := mfderiv I I c (r 0)
    change T (mfderiv J I r 0 (1 : ℝ)) = Z
    have hT : T Y = Z := by
      change (mfderiv I I c (r 0) Y : G.Model) = Z
      rw [hzero]
      rfl
    exact (congrArg T (radial_deriv_at_zero G Y)).trans hT
  have hfield : IsMIntegralCurve γ (mulInvariantVectorField Z) := by
    intro t
    have hs : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hcomp := mfderiv_comp (I' := J) 0
      (hγ.mdifferentiableAt (by simp) (x := t + 0))
      hs.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hleft : MDifferentiableAt I I (fun z : G.G => γ t * z) (γ 0) :=
      contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hcomp' := mfderiv_comp 0 hleft (hγ.mdifferentiableAt (by simp))
    have hf : γ ∘ (fun s : ℝ => t + s) = (fun z : G.G => γ t * z) ∘ γ :=
      funext (hγadd t)
    have htranslation : (mfderiv J J (fun s : ℝ => t + s) 0 (1 : ℝ) : ℝ) = 1 := by
      rw [mfderiv_eq_fderiv, hs.hasFDerivAt.fderiv]
      change (1 : ℝ) * 1 = 1
      exact one_mul 1
    rw [hf, hcomp', add_zero, hγ₀] at hcomp
    let T : ℝ →L[ℝ] G.Model := mfderiv J I γ t
    let L : G.Model →L[ℝ] G.Model := mfderiv I I (fun z : G.G => γ t * z) 1
    have hvel : L (mfderiv J I γ 0 (1 : ℝ)) =
        T (mfderiv J J (fun s : ℝ => t + s) 0 (1 : ℝ)) :=
      DFunLike.congr_fun hcomp (1 : ℝ)
    have hvelocity : L Z = T 1 :=
      (congrArg L hd₀).symm.trans (hvel.trans (congrArg T htranslation))
    have heq : mfderiv J I γ t =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField Z (γ t)) := by
      ext1
      change T 1 = ((1 : ℝ →L[ℝ] ℝ).smulRight (L Z)) 1
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      exact hvelocity.symm
    exact heq ▸ (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  have heq : γ = fun t : ℝ => G.exp (t • Z) :=
    (curve_unique G Z hγ₀ hfield).trans
      (radial_eq_curve G (ExpDerivative.exponential G).1 Z).symm
  have h := congrFun heq 1
  change g * G.exp ((1 : ℝ) • Y) * g⁻¹ = G.exp ((1 : ℝ) • Z) at h
  rw [one_smul, one_smul, (Bch.diffeomorphism G).2.1 b] at h
  rw [h, (Bch.diffeomorphism G).1]

private theorem conjugation_polynomial (G : NilpotentLieGroup.{u,v}) {d : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (s : ℕ) (hs : G.lowerCentral (s + 2) = ⊥)
    (X : G.Algebra) (b : G.G) (m : Fin d) :
    let f := fun t : ℝ =>
      ChartSpec.logCoords B (G.exp (t • X) * b * (G.exp (t • X))⁻¹) m
    let a := fun j : ℕ =>
      B.equivFun (((1 / (j.factorial : ℝ)) • ((LieAlgebra.ad ℝ G.Algebra X) ^ j)
        (G.log b))) m
    f = fun t => ∑ j : Fin (s + 1), a j * t ^ (j : ℕ) := by
  dsimp
  funext t
  rw [ChartSpec.logCoords, log_conjugation]
  change B.equivFun (ExpDerivative.adjoint G (G.exp (t • X)) (G.log b)) m = _
  have h := Bch.adjoint G (s + 1) hs (t • X) (G.log b)
  change ExpDerivative.adjoint G (G.exp (t • X)) (G.log b) = _ at h
  rw [h, map_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, smul_pow, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.equivFun_apply, Finsupp.smul_apply]
  ring

private theorem polynomial_derivative {s : ℕ} (hs : 1 ≤ s) (a : ℕ → ℝ) :
    iteratedDeriv 1 (fun t : ℝ => ∑ j : Fin (s + 1), a j * t ^ (j : ℕ)) 0 = a 1 := by
  let k : Fin (s + 1) := ⟨1, by omega⟩
  have hd (j : Fin (s + 1)) :
      HasDerivAt (fun t : ℝ => a j * t ^ (j : ℕ))
        (if j = k then a 1 else 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow (j : ℕ)).const_mul (a j)
    by_cases hj : j = k
    · subst j
      simpa [k] using h
    · have hval : (j : ℕ) ≠ 1 := fun he => hj (Fin.ext he)
      rcases Nat.eq_zero_or_pos (j : ℕ) with hzero | hpos
      · simpa [hzero, hj] using h
      · have hp : (j : ℕ) - 1 ≠ 0 := by omega
        simpa [hj, zero_pow hp] using h
  rw [iteratedDeriv_one]
  simpa using (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).deriv

theorem commutator_bounds : commutatorBoundsStatement.{w,u,v} := by
  intro ι l R A D U hA hU
  let s := R.filtrationDegree + 1
  obtain ⟨a, ha⟩ := conjugation_samples hA hU s
  obtain ⟨η, hη, hI⟩ := SpInterpolate.scalar_interpolation s 0
  obtain ⟨C, hC, hCbound⟩ := hI 1
  have hlarge := (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop (max 1 (1 + C))
  obtain ⟨_, hsel⟩ := hU
  refine ⟨a + 1, ?_⟩
  filter_upwards [ha, hlarge, hsel] with i hi hS hs
  intro e₀ e
  let G := R.group i
  let B := (R.basis i).basis
  let b := discrepancy A U i e₀ e
  let σ := sigma A U i e
  let X := σ • W A U i e₀
  let S := Real.log (R.scale i)
  have hS₁ : 1 ≤ S := (le_max_left ..).trans hS
  have hσ : 1 ≤ σ := (hs.2 e).1
  have hnil : G.lowerCentral (s + 2) = ⊥ := by
    rw [(ExpDerivative.lowerCentral G).2 (s + 1) (by omega)]
    have hn := root_nilpotency R i
    change G.lowerCentral s = ⊥ at hn
    rw [(ExpDerivative.lowerCentral G).2 s (by dsimp [s]; omega), hn, LieSubmodule.lie_bot,
      LieSubmodule.lie_bot]
  have hsample (j : ℕ) (hj : j ≤ s) :=
    hi e₀ e j hj
  have hb : ‖ChartSpec.logCoords B b‖ ≤ S ^ a := by
    simpa [G, X, σ, B, b, S, (ExpDerivative.exponential (R.group i)).1.1] using
      hsample 0 (Nat.zero_le s)
  have hbracket : ‖B.equivFun ⁅W A U i e₀, G.log b⁆‖ ≤ C * S ^ a := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro m
    let f := fun t : ℝ =>
      ChartSpec.logCoords B (G.exp (t • X) * b * (G.exp (t • X))⁻¹) m
    let p := fun j : ℕ =>
      B.equivFun (((1 / (j.factorial : ℝ)) • ((LieAlgebra.ad ℝ G.Algebra X) ^ j)
        (G.log b))) m
    have hf : f = fun t => ∑ j : Fin (s + 1), p j * t ^ (j : ℕ) :=
      conjugation_polynomial G B s hnil X b m
    have hp : ExponentialPolynomial s 0 0 f := by
      refine ⟨fun j _ => p j, fun t => ?_⟩
      rw [hf]
      simp
    have hder := hCbound 0 (S ^ a) 1 f (by simpa using hη.le) (by positivity) le_rfl
      (by simp) hp (fun j hj => by
        have hj' : j ≤ s := by simp at hj; omega
        exact (norm_le_pi_norm _ m).trans (hsample j hj')) 0 (by simp)
    rw [hf, polynomial_derivative (by dsimp [s]; omega) p] at hder
    have hp₁ : p 1 = σ * B.equivFun ⁅W A U i e₀, G.log b⁆ m := by
      simp [p, X, LieAlgebra.ad_apply]
    rw [hp₁, abs_mul, abs_of_nonneg (zero_le_one.trans hσ)] at hder
    rw [Real.norm_eq_abs]
    simpa only [one_pow, mul_one] using
      (le_mul_of_one_le_left (abs_nonneg (B.equivFun ⁅W A U i e₀, G.log b⁆ m)) hσ).trans hder
  change ‖ChartSpec.logCoords B b‖ + ‖B.equivFun ⁅W A U i e₀, G.log b⁆‖ ≤ S ^ (a + 1)
  calc
    _ ≤ S ^ a + C * S ^ a := add_le_add hb hbracket
    _ = (1 + C) * S ^ a := by ring
    _ ≤ S ^ (a + 1) := by
      rw [pow_succ, mul_comm (1 + C)]
      exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans hS)
        (pow_nonneg (zero_le_one.trans hS₁) a)

end

end LocalUniformity.SpCommutator
