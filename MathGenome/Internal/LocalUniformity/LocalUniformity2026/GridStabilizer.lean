import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridStabilizer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridD
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Manifold ContDiff Polynomial

namespace LocalUniformity.GridStabilizer

open GridDSpec NewtonGridSpec

universe u v

noncomputable section

open private scalarPolynomial scalarPolynomial_eval scalarPolynomial_degree
  integerLattice_eq_of_abs_sub_lt_one eval_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem eval_affine (k : ℕ) (c : ℕ → ℝ) (a r : ℝ) :
    HasDegreeAtMost k (fun t => evalCoefficients k c (a + r * t)) := by
  let p := (scalarPolynomial k c).comp (Polynomial.C a + Polynomial.C r * Polynomial.X)
  have hlin : (Polynomial.C a + Polynomial.C r * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (by simpa using Polynomial.natDegree_C_mul_X_pow_le r 1))
  have hp : p.natDegree ≤ k := by
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul (scalarPolynomial_degree k c) hlin).trans (by simp))
  refine ⟨p.coeff, fun t => ?_⟩
  have ht : p.eval t = evalCoefficients k c (a + r * t) := by
    simp [p, scalarPolynomial_eval]
  change evalCoefficients k c (a + r*t) = _
  rw [← ht, Polynomial.eval_eq_sum_range' (n := k + 1) (by omega : p.natDegree < k+1) t]
  simp [evalCoefficients, smul_eq_mul, mul_comm]

private theorem degree_affine {k : ℕ} {f : ℝ → ℝ} (hf : HasDegreeAtMost k f)
    (a r : ℝ) : HasDegreeAtMost k (fun t => f (a + r * t)) := by
  obtain ⟨c, hc⟩ := hf
  simpa only [hc] using eval_affine k c a r

private theorem normalized_degree {k : ℕ} {v h A : ℝ} {f : ℝ → ℝ}
    (hh : 0 < h) (hf : NormalizedCoefficientBound k v h A f) :
    HasDegreeAtMost k f := by
  obtain ⟨c, hc, _⟩ := hf
  convert eval_affine k c (-v / h) h⁻¹ using 1
  funext t
  rw [← hc]
  congr 1
  field_simp
  ring

private theorem degree_linear_eval {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : Fin (k+1) → V) (L : V →ₗ[ℝ] ℝ) :
    HasDegreeAtMost k (fun t => L (∑ i : Fin (k+1), t ^ (i : ℕ) • c i)) := by
  refine ⟨fun j => if hj : j < k+1 then L (c ⟨j,hj⟩) else 0, ?_⟩
  intro t
  change L (∑ i : Fin (k+1), t ^ (i : ℕ) • c i) = _
  rw [map_sum, evalCoefficients]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

private theorem degree_sub {k : ℕ} {f g : ℝ → ℝ}
    (hf : HasDegreeAtMost k f) (hg : HasDegreeAtMost k g) :
    HasDegreeAtMost k (fun t => f t - g t) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨fun j => c j - e j, fun t => ?_⟩
  simp only [hc, he, evalCoefficients, smul_sub, Finset.sum_sub_distrib]

private theorem sample_mem {k : ℕ} {m : ℝ} (hm : 0 < m) (I : ShortInterval)
    (hlen : 2 * ((k : ℝ) + 1) * m ≤ I.length) {j : ℕ} (hj : j ≤ k) :
    m * ((⌊I.v / m⌋ + 1 + (j : ℤ) : ℤ) : ℝ) ∈
      Set.Ioc I.v (I.v + I.length / 2) := by
  have hlow := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one (I.v / m))
  have hhigh := (le_div_iff₀ hm).mp (Int.floor_le (I.v / m))
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hj₀ : 0 ≤ (j : ℝ) := by positivity
  constructor <;> push_cast
  · nlinarith only [hlow, mul_nonneg hm.le hj₀]
  · nlinarith only [hhigh, hlen, mul_le_mul_of_nonneg_left hj' hm.le]

private theorem grid_of_consecutive {k : ℕ} {m : ℝ} (hm : 0 < m)
    {P : ℝ → ℝ} (hP : HasDegreeAtMost k P) (z₀ : ℤ)
    (hs : ∀ j : ℕ, j ≤ k → P (m * ((z₀ + (j : ℤ) : ℤ) : ℝ)) ∈ integerLattice) :
    GridValued integerLattice m P := by
  let Q : ℝ → ℝ := fun t => P (m * (z₀ : ℝ) + t)
  have hQ : HasDegreeAtMost k Q := by
    simpa [Q] using degree_affine hP (m * (z₀ : ℝ)) 1
  have hg : GridValued integerLattice m Q := by
    apply (NewtonGrids.firstSamples integerLattice k m Q hm hQ).mpr
    intro j hj
    convert hs j hj using 1
    simp [Q, mul_add]
  intro z
  convert hg (z - z₀) using 1
  simp [Q, mul_sub]

private theorem constant_of_small_samples {k : ℕ} {m : ℝ} (hm : 0 < m)
    (I : ShortInterval) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q)
    (hcount : 2 * ((k : ℝ) + 1) * m ≤ I.length)
    (hsize : 8 * q * A * m ≤ I.length)
    {f : ℝ → ℝ} (hf : NormalizedCoefficientBound k I.v I.length A f)
    (hg : ∀ z : ℤ, m * (z : ℝ) ∈ I.points → q * f (m * (z : ℝ)) ∈ integerLattice) :
    ∀ t, f t = f (m * ((⌊I.v / m⌋ + 1 : ℤ) : ℝ)) := by
  obtain ⟨c, hc, hcb⟩ := hf
  have hh : 0 < I.length := lt_of_lt_of_le (by positivity) hcount
  let z₀ : ℤ := ⌊I.v / m⌋ + 1
  let x := fun j : ℕ => m * ((z₀ + (j : ℤ) : ℤ) : ℝ)
  let s := fun j : ℕ => (x j - I.v) / I.length
  have hxs (j : ℕ) : I.v + I.length * s j = x j := by
    dsimp [s]
    field_simp
    ring
  have hx (j : ℕ) (hj : j ≤ k) := sample_mem hm I hcount hj
  have hs (j : ℕ) (hj : j ≤ k) : |s j| ≤ 1/2 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hx j hj).1.le) hh.le)]
    exact (div_le_iff₀ hh).mpr (by linarith [(hx j hj).2])
  have hsstep (j : ℕ) : s (j+1) - s j = m / I.length := by
    simp only [s, x, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast]
    ring
  have hsgrid (j : ℕ) (hj : j ≤ k) : q * f (x j) ∈ integerLattice := by
    apply hg
    exact ⟨(hx j hj).1, by linarith [(hx j hj).2]⟩
  have hstep (j : ℕ) (hj : j < k) : f (x (j+1)) = f (x j) := by
    apply (mul_left_cancel₀ hq.ne')
    apply integerLattice_eq_of_abs_sub_lt_one (hsgrid _ hj) (hsgrid _ hj.le)
    have hdiff := (eval_bounds k c A hA hcb (s (j+1)) (s j) (hs _ hj) (hs _ hj.le)).2
    rw [← hc, ← hc, hxs, hxs, hsstep, abs_of_pos (div_pos hm hh)] at hdiff
    have hhalf : q * (4 * A * (m / I.length)) ≤ 1/2 := by
      rw [show q * (4 * A * (m / I.length)) = (4 * q * A * m) / I.length by ring,
        div_le_iff₀ hh]
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left hdiff hq.le).trans_lt (hhalf.trans_lt (by norm_num))
  have heq (j : ℕ) (hj : j ≤ k) : f (x j) = f (x 0) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep j (by omega)).trans (ih (by omega))
  have hpoly : scalarPolynomial k c = Polynomial.C (f (x 0)) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun j : Fin (k+1) => s j)
    · intro i j hij
      apply Fin.ext
      have hxx := (div_left_inj' hh.ne').mp hij
      have hmul : m * ((z₀ : ℝ) + (i.val : ℝ)) =
          m * ((z₀ : ℝ) + (j.val : ℝ)) := by
        simpa [x] using (sub_left_inj.mp hxx)
      have hjj : (i.val : ℝ) = (j.val : ℝ) := add_left_cancel (mul_left_cancel₀ hm.ne' hmul)
      exact_mod_cast hjj
    · intro j
      rw [scalarPolynomial_eval, Polynomial.eval_C, ← hc, hxs]
      exact heq _ (by omega)
    · simpa using Nat.lt_succ_of_le ((max_le_iff).2
        ⟨scalarPolynomial_degree k c, by simp⟩ :
          max (scalarPolynomial k c).natDegree (Polynomial.C (f (x 0))).natDegree ≤ k)
  intro t
  have ht := congrArg (Polynomial.eval ((t-I.v)/I.length)) hpoly
  rw [scalarPolynomial_eval, Polynomial.eval_C, ← hc,
    show I.v + I.length * ((t-I.v)/I.length) = t by field_simp; ring] at ht
  simpa [x, z₀] using ht

variable {N : NilpotentLieGroup.{u,v}}

open private exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private radial_deriv_at_zero contMDiff_conjugation left_translate_hasMFDerivAt
  curve_unique radial_eq_curve from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

local notation "𝕀" => 𝓘(ℝ, N.Model)
local notation "𝕁" => 𝓘(ℝ, ℝ)

set_option backward.isDefEq.respectTransparency false in
private theorem log_conjugate (a g : N.G) :
    N.log (g * a * g⁻¹) = ExpDerivative.adjoint N g (N.log a) := by
  let V := N.log a
  let θ : ℝ → N.G := fun t => g * N.exp (t • V) * g⁻¹
  let W := ExpDerivative.adjoint N g V
  have hθ0 : θ 0 = 1 := by simp [θ, (ExpDerivative.exponential N).1.1]
  have hθadd (t s : ℝ) : θ (t+s) = θ t * θ s := by
    dsimp only [θ]
    rw [(ExpDerivative.oneParameter N V).2]
    group
  have hθdiff : ContMDiff 𝕁 𝕀 ∞ θ :=
    (contMDiff_conjugation N g).comp (ExpDerivative.oneParameter N V).1
  have hθvel : (show N.Model from mfderiv 𝕁 𝕀 θ 0 (1 : ℝ)) = W := by
    have h := mfderiv_comp (I' := 𝕀) (0 : ℝ)
      ((contMDiff_conjugation N g).mdifferentiableAt (by simp))
      ((ExpDerivative.oneParameter N V).1.mdifferentiableAt (by simp))
    change mfderiv 𝕁 𝕀 θ 0 = _ at h
    refine (congrArg (fun L => (show N.Model from L (1 : ℝ))) h).trans ?_
    change (show N.Model from mfderiv 𝕀 𝕀 (fun z : N.G => g * z * g⁻¹)
      (N.exp ((0 : ℝ) • V)) (mfderiv 𝕁 𝕀 (fun t : ℝ => N.exp (t • V)) 0 (1 : ℝ))) = W
    have hv := radial_deriv_at_zero N V
    have he0 : N.exp ((0 : ℝ) • V) = (1 : N.G) := by
      rw [zero_smul, (ExpDerivative.exponential N).1.1]
    have haux := congrArg (fun z : N.G => (show N.Model →L[ℝ] N.Model from
      mfderiv 𝕀 𝕀 (fun z : N.G => g * z * g⁻¹) z)) he0
    exact (congrArg (fun L : N.Model →L[ℝ] N.Model => L _) haux).trans
      (congrArg (fun v : N.Model => (ExpDerivative.adjoint N g) v) hv)

  have hθder : HasMFDerivAt 𝕁 𝕀 θ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField W (θ 0))) := by
    have hd : mfderiv 𝕁 𝕀 θ 0 =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField W (θ 0)) := by
      ext1
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      have hv : (show N.Model from mulInvariantVectorField W (θ 0)) = W := by
        have hv1 : (show N.Model from mulInvariantVectorField W (1 : N.G)) = W := by
          have h : (fun z : N.G => (1 : N.G) * z) = id := by funext z; simp
          change (show N.Model from mfderiv 𝕀 𝕀 (fun z : N.G => (1 : N.G)*z) 1 W) = W
          rw [h, mfderiv_id]
          rfl
        exact (congrArg (fun z : N.G => (show N.Model from mulInvariantVectorField W z)) hθ0).trans hv1
      exact hθvel.trans hv.symm
    rw [← hd]
    exact (hθdiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hcurve : IsMIntegralCurve θ (mulInvariantVectorField W) := by
    intro t
    have h := left_translate_hasMFDerivAt N W (θ t) hθder
    rw [hθ0, mul_one] at h
    have he : (fun s => θ t * θ s) = (fun s => θ (s + t)) := by
      funext s
      rw [add_comm, hθadd]
    rw [he] at h
    have hsF : HasFDerivAt (fun s : ℝ => s - t) (1 : ℝ →L[ℝ] ℝ) t :=
      (hasFDerivAt_id t).sub_const t
    have hshift := hsF.hasMFDerivAt
    have hgen (s : ℝ) (hs : s = 0) : HasMFDerivAt 𝕁 𝕀 (fun s => θ (s+t)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField W (θ t))) := by
      subst s
      exact h
    have hc := HasMFDerivAt.comp (f := fun s : ℝ => s-t) t (hgen (t-t) (sub_self t)) hshift
    have he' : (fun s => θ (s+t)) ∘ (fun s : ℝ => s-t) = θ := by
      funext s
      simp
    rw [he'] at hc
    exact hc.congr_mfderiv (by ext; rfl)
  have hrad := radial_eq_curve N (ExpDerivative.exponential N).1 W
  have hcurveeq := curve_unique N W hθ0 hcurve
  have hval := congrFun (hcurveeq.trans hrad.symm) 1
  change g * N.exp ((1 : ℝ) • N.log a) * g⁻¹ = N.exp ((1 : ℝ) • W) at hval
  rw [one_smul, one_smul, (Bch.diffeomorphism N).2.1 a] at hval
  rw [hval]
  exact (Bch.diffeomorphism N).1 W

private theorem bracket_lower_step (j : ℕ) (hj : 1 ≤ j) (x : N.Algebra)
    {v : N.Algebra} (hv : v ∈ N.lowerCentral j) :
    ⁅x, v⁆ ∈ N.lowerCentral (j+1) := by
  rw [(ExpDerivative.lowerCentral N).2 j hj]
  exact LieSubmodule.lie_mem_lie (by trivial : x ∈ (⊤ : LieIdeal ℝ N.Algebra)) hv

private theorem bracket_layer (j : ℕ) (hj : 1 ≤ j)
    {x v : N.Algebra} (hv : ⁅x, v⁆ ∈ N.lowerCentral j) :
    (N.lowerCentral (j+1)).mkQ
      ((ExpDerivative.adjoint N (N.exp (-x))) v) =
    (N.lowerCentral (j+1)).mkQ (v - ⁅x, v⁆) := by
  obtain ⟨s₀, hs₀⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp
    (ExpDerivative.nilpotentAlgebra N)
  let s := s₀ + 2
  have hs : N.lowerCentral (s+1) = ⊥ := by
    apply le_bot_iff.mp
    rw [← hs₀]
    exact LieModule.antitone_lowerCentralSeries _ _ _ (by simp [s])
  let L := (N.lowerCentral (j+1)).mkQ
  let ad := LieAlgebra.ad ℝ N.Algebra (-x)
  have hterm₁ : ad v = -⁅x, v⁆ := by
    change ⁅-x, v⁆ = _
    exact neg_lie _ _
  have hvanish (n : ℕ) : (ad ^ (n+2)) v ∈ N.lowerCentral (j+1) := by
    induction n with
    | zero =>
      rw [show 0+2 = 1+1 by decide, pow_succ', Module.End.mul_apply, pow_one, hterm₁]
      exact bracket_lower_step j hj (-x) ((N.lowerCentral j).neg_mem hv)
    | succ n ih =>
      rw [show n+1+2 = n+2+1 by omega, pow_succ', Module.End.mul_apply]
      exact (N.lowerCentral (j+1)).lie_mem ih
  have he := Bch.adjoint N s hs (-x) v
  change (ExpDerivative.adjoint N (N.exp (-x))) v =
    ∑ n ∈ Finset.range s, (1 / (n.factorial : ℝ)) • (ad ^ n) v at he
  change L _ = L _
  rw [he, map_sum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, Nat.zero_add, pow_one, Nat.factorial_one, hterm₁, map_sub, map_neg]
  rw [Finset.sum_eq_zero]
  · abel
  · intro n hn
    rw [map_smul, show L ((ad ^ (n+1+1)) v) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (by simpa [Nat.add_assoc] using hvanish n), smul_zero]


private theorem proj_eq_iff (J : LieIdeal ℝ N.Algebra) (x y : N.Algebra) :
    J.mkQ x = J.mkQ y ↔ x - y ∈ J := by
  change Submodule.Quotient.mk (p := J.toSubmodule) x =
    Submodule.Quotient.mk (p := J.toSubmodule) y ↔ _
  exact Submodule.Quotient.eq J.toSubmodule

private theorem conjugation_layer (j : ℕ) (hj : 1 ≤ j) (a g : N.G)
    (h : ∀ x : N.Algebra, ⁅x, N.log a⁆ ∈ N.lowerCentral j) :
    (N.lowerCentral (j+1)).mkQ (N.log (g⁻¹ * a * g)) =
      (N.lowerCentral (j+1)).mkQ (N.log a - ⁅N.log g, N.log a⁆) := by
  have hlog : N.log (g⁻¹ * a * g) = ExpDerivative.adjoint N g⁻¹ (N.log a) := by
    simpa only [inv_inv] using log_conjugate a g⁻¹
  have hinv : g⁻¹ = N.exp (-N.log g) := by
    rw [exp_neg Bch.diffeomorphism Bch.integerPower, (Bch.diffeomorphism N).2.1 g]
  rw [hlog, hinv]
  exact bracket_layer j hj (h (N.log g))

private theorem conjugation_mod (j : ℕ) (hj : 1 ≤ j) (a g : N.G)
    (h : ∀ x : N.Algebra, ⁅x, N.log a⁆ ∈ N.lowerCentral j) :
    (N.lowerCentral j).mkQ (N.log (g⁻¹ * a * g)) = (N.lowerCentral j).mkQ (N.log a) := by
  have hz := (proj_eq_iff _ _ _).mp (conjugation_layer j hj a g h)
  have hle : N.lowerCentral (j+1) ≤ N.lowerCentral j :=
    LieModule.antitone_lowerCentralSeries _ _ _ (Nat.sub_le_sub_right (Nat.le_succ j) 1)
  apply (proj_eq_iff _ _ _).mpr
  rw [show N.log (g⁻¹*a*g) - N.log a =
      (N.log (g⁻¹*a*g) - (N.log a - ⁅N.log g,N.log a⁆)) - ⁅N.log g,N.log a⁆ by abel]
  exact (N.lowerCentral j).sub_mem (hle hz) (h (N.log g))

private theorem cut_exists (N : NilpotentLieGroup.{u,v}) :
    ∃ s : ℕ, N.lowerCentral (s+1) = ⊥ := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp
    (ExpDerivative.nilpotentAlgebra N)
  exact ⟨s, by simpa [NilpotentLieGroup.lowerCentral] using hs⟩

private theorem mem_center_of_log (a : N.G) (h : ∀ x : N.Algebra, ⁅x, N.log a⁆ = 0) :
    a ∈ Subgroup.center N.G := by
  obtain ⟨s, hs⟩ := cut_exists N
  apply Subgroup.mem_center_iff.mpr
  intro g
  have he := conjugation_mod (s+1) (by omega) a g (by simp [h])
  have hz := (proj_eq_iff _ _ _).mp he
  rw [hs] at hz
  have hlog : N.log (g⁻¹ * a * g) = N.log a :=
    sub_eq_zero.mp ((LieSubmodule.mem_bot _).mp hz)
  have hconj := (Bch.diffeomorphism N).2.1.injective hlog
  have hh := congrArg (g * ·) hconj
  simpa [← mul_assoc] using hh.symm

private theorem bracketMap_eq {j : ℕ} (hj : 1 ≤ j)
    {a b x : N.Algebra} (h : (N.lowerCentral j).mkQ a = (N.lowerCentral j).mkQ b) :
    (N.lowerCentral (j+1)).mkQ ⁅x,a⁆ = (N.lowerCentral (j+1)).mkQ ⁅x,b⁆ := by
  apply (proj_eq_iff _ _ _).mpr
  rw [← lie_sub]
  exact bracket_lower_step j hj _ ((proj_eq_iff _ _ _).mp h)

private theorem linear_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (L : V →ₗ[ℝ] ℝ) (v : V) :
    L v = ∑ i, L (b i) * b.repr v i := by
  calc
    L v = L (∑ i, b.repr v i • b i) := congrArg L (b.sum_repr v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem normalized_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d k : ℕ} (b : Module.Basis (Fin d) ℝ V) (L : V →ₗ[ℝ] ℝ)
    {T B v h : ℝ} (hT : 0 ≤ T) (_hB : 0 ≤ B) (hL : ∀ i, |L (b i)| ≤ T)
    (f : ℝ → V)
    (hf : ∀ i, NormalizedCoefficientBound k v h B (fun t => b.repr (f t) i)) :
    NormalizedCoefficientBound k v h ((d : ℝ) * T * B) (fun t => L (f t)) := by
  classical
  choose c hc hcb using hf
  refine ⟨fun j => ∑ i, L (b i) * c i j, ?_, ?_⟩
  · intro t
    change L (f (v+h*t)) = _
    rw [linear_coordinates b]
    simp only [hc, evalCoefficients, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro j hj
    calc
      _ ≤ ∑ i, |L (b i) * c i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, T * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hL i) (hcb i j hj) (abs_nonneg _) hT
      _ = _ := by simp [mul_assoc]

private theorem real_abs_le_of_height {x H : ℝ} (h : RationalEntryHeightAtMost x H) :
    |x| ≤ H := by
  obtain ⟨a, rfl, ha⟩ := h
  exact (rational_norm_le_height a).trans ha

private theorem value_bound {k : ℕ} {v h B t : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : NormalizedCoefficientBound k v h B f) (hB : 0 ≤ B)
    (ht : t ∈ Set.Ioc v (v+h/2)) : |f t| ≤ 2*B := by
  obtain ⟨c, hc, hcb⟩ := hf
  let s := (t-v)/h
  have hs : |s| ≤ 1/2 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1.le) hh.le), div_le_iff₀ hh]
    linarith [ht.2]
  have hts : v+h*s = t := by dsimp [s]; field_simp; ring
  rw [← hts, hc]
  exact (eval_bounds k c B hB hcb s s hs hs).1

private theorem abs_scaled_int_height {x A : ℝ} (hA : 1 ≤ A)
    (hint : x ∈ integerLattice) (h : |x| ≤ A) : RationalEntryHeightAtMost x A := by
  obtain ⟨z, rfl⟩ := hint
  refine ⟨(z : ℚ), by simp, ?_⟩
  simpa [rationalHeight, max_le_iff, Nat.cast_natAbs, Int.cast_abs] using And.intro h hA

private theorem clear_denominators {ι : Type*} [Fintype ι]
    (f : ι → ℝ) {H : ℝ} (hf : ∀ i, RationalEntryHeightAtMost (f i) H) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ H ^ Fintype.card ι ∧
      ∀ i, (D : ℝ) * f i ∈ integerLattice := by
  classical
  choose a ha hh using hf
  let D := ∏ i, (a i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (a i).den_pos), ?_, ?_⟩
  · rw [show H ^ Fintype.card ι = ∏ _ : ι, H by simp, show (D : ℝ) = ∏ i, ((a i).den : ℝ) by simp [D]]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => (by exact_mod_cast le_max_right (a i).num.natAbs (a i).den : 
        ((a i).den : ℝ) ≤ (rationalHeight (a i) : ℝ)).trans (hh i))
  · intro i
    obtain ⟨n, hn⟩ := Finset.dvd_prod_of_mem (fun l => (a l).den) (Finset.mem_univ i)
    refine ⟨(n : ℤ) * (a i).num, ?_⟩
    change (((n : ℤ) * (a i).num : ℤ) : ℝ) = _
    push_cast
    rw [← ha i, Rat.cast_def]
    have hd : ((a i).den : ℝ) ≠ 0 := by positivity
    have hn' : (D : ℝ) = ((a i).den : ℝ) * n := by exact_mod_cast hn
    rw [hn']
    field_simp

private theorem grid_linear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (L : V →ₗ[ℝ] ℝ)
    {a r : ℝ} (v : V)
    (hL : ∀ i, a * L (b i) ∈ integerLattice)
    (hv : ∀ i, r * b.repr v i ∈ integerLattice) :
    a * r * L v ∈ integerLattice := by
  rw [linear_coordinates b, Finset.mul_sum]
  apply AddSubgroup.sum_mem
  intro i hi
  obtain ⟨n, hn⟩ := hL i
  obtain ⟨z, hz⟩ := hv i
  refine ⟨(n*z : ℤ), ?_⟩
  change ((n*z : ℤ) : ℝ) = _
  rw [Int.cast_mul, show (n : ℝ) = _ from hn, show (z : ℝ) = _ from hz]
  ring

private def bracketForm (L : N.Algebra →ₗ[ℝ] ℝ) (v : N.Algebra) :
    N.Algebra →ₗ[ℝ] ℝ where
  toFun x := L ⁅x,v⁆
  map_add' x y := by simp
  map_smul' r x := by simp [smul_lie]

private theorem bracketForm_apply (L : N.Algebra →ₗ[ℝ] ℝ) (v x : N.Algebra) :
    bracketForm L v x = L ⁅x,v⁆ := rfl

private theorem abs_linear_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (L : V →ₗ[ℝ] ℝ)
    (v : V) {a r : ℝ} (ha : 0 ≤ a)
    (hL : ∀ i, |L (b i)| ≤ a) (hv : ∀ i, |b.repr v i| ≤ r) :
    |L v| ≤ (d : ℝ) * a * r := by
  rw [linear_coordinates b]
  calc
    _ ≤ ∑ i, |L (b i) * b.repr v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, a*r := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hL i) (hv i) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]


set_option maxHeartbeats 600000 in
/-- A polynomial that is sampled in a conjugate lattice either stays at one
central lattice point or yields a bounded horizontal character on the grid. -/
theorem stabilizer : GridStabilizerSpec.stabilizerStatement.{u,v} := by
  classical
  intro k d
  let M : ℝ := 8 * ((k : ℝ) + 1) * ((d : ℝ) + 1)^2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 4)
  let e := d^3 + d + 5
  refine ⟨n+e, ?_⟩
  intro C hC N X Λ b H B I m K g hmodel hB hm hK hg hsample hlength
  obtain ⟨hH, _, hsub, _, hbr, _, _, hΛ, hquot⟩ := hmodel
  obtain ⟨q, qi, hqH, _, hq, _, _, houter⟩ := hΛ
  let R := H*B
  let r : ℝ := m
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hm
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hH₀ : 0 ≤ H := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hR : 4 ≤ R := by dsimp [R]; nlinarith
  have hHR : H ≤ R := by dsimp [R]; nlinarith
  have hBR : B ≤ R := by dsimp [R]; nlinarith
  have hA : 1 ≤ R^C := one_le_pow₀ (by linarith)
  have hBudget : M * R^e ≤ R^C := by
    calc
      _ ≤ R^n * R^e := mul_le_mul_of_nonneg_right
        (hn.le.trans (pow_le_pow_left₀ (by norm_num) hR _)) (by positivity)
      _ = R^(n+e) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hC
  have hbudget {a : ℝ} {j : ℕ} (ha : a ≤ M) (hj : j ≤ e) : a * R^j ≤ R^C :=
    (mul_le_mul ha (pow_le_pow_right₀ (by linarith) hj) (by positivity)
      (by dsimp [M]; positivity)).trans hBudget
  have hMk : 8 * ((k : ℝ)+1) ≤ M := by
    dsimp [M]
    calc
      _ = 8 * ((k : ℝ)+1) * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg d))
  have hMd : 8 * ((d : ℝ)+1)^2 ≤ M := by
    dsimp [M]
    calc
      _ = 8 * 1 * ((d : ℝ)+1)^2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hsteps : 2 * ((k : ℝ)+1) * r ≤ I.length := by
    have hh := hbudget (j := 0) (a := 2 * ((k : ℝ)+1)) (by linarith [hMk]) (by omega)
    rw [pow_zero, mul_one] at hh
    exact (mul_le_mul_of_nonneg_right hh hr.le).trans (by simpa [r, R, mul_comm] using hlength)
  have hh : 0 < I.length := lt_of_lt_of_le (by positivity) hsteps
  let z₀ : ℤ := ⌊I.v/r⌋ + 1
  let t₀ := r * (z₀ : ℝ)
  let A := fun t => N.log (K t)
  let Y := fun t => (g t)⁻¹ * K t * g t
  have ht₀ : t₀ ∈ Set.Ioc I.v (I.v + I.length/2) := by
    simpa [t₀, z₀] using sample_mem hr I hsteps (Nat.zero_le k)
  have hY₀ : Y t₀ ∈ Λ := hsample z₀ ⟨ht₀.1, by linarith [ht₀.2]⟩
  have hout (a : N.G) (ha : a ∈ Λ) (i : Fin d) :
      (q : ℝ) * b.repr (N.log a) i ∈ integerLattice := by
    obtain ⟨z, hz⟩ := houter a ha
    refine ⟨z i, ?_⟩
    change (z i : ℝ) = _
    have hi : b.repr (N.log a) i = _ := hz i
    rw [hi, mul_div_cancel₀ _ hqpos.ne']
  by_cases hcentral : ∀ (t : ℝ) (x : N.Algebra), ⁅x, A t⁆ = 0
  · left
    have hc (t : ℝ) := mem_center_of_log (K t) (hcentral t)
    have heq (t : ℝ) : Y t = K t := by
      dsimp [Y]
      rw [Subgroup.mem_center_iff.mp (hc t) (g t)⁻¹]
      simp [mul_assoc]
    refine ⟨K t₀, ⟨heq t₀ ▸ hY₀, hc t₀⟩, ?_⟩
    intro t
    apply (Bch.diffeomorphism N).2.1.injective
    apply b.repr.injective
    ext i
    apply constant_of_small_samples (q := (q : ℝ)) hr I hB₀ hqpos hsteps ?_ (hK i) _ t
    · have h1 : 8 * (q : ℝ) * B ≤ 8 * R := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqH hB₀)
          (by norm_num : (0 : ℝ) ≤ 8)
      have h2 : 8 * R ≤ R^C := by
        simpa using hbudget (j := 1) (a := 8) (by linarith [hMk]) (by dsimp [e]; omega)
      exact (mul_le_mul_of_nonneg_right (h1.trans h2) hr.le).trans (by simpa [r, R, mul_comm] using hlength)
    · intro z hz
      rw [← heq (r * z)]
      exact hout _ (hsample z hz) i
  right
  -- The last layer containing all the brackets is immediately before the first failure.
  let Fail := fun j : ℕ => ∃ (t : ℝ) (x : N.Algebra), ⁅x,A t⁆ ∉ N.lowerCentral (j+1)
  have hFail : ∃ j, Fail j := by
    obtain ⟨s, hs⟩ := cut_exists N
    push Not at hcentral
    obtain ⟨t, x, htx⟩ := hcentral
    exact ⟨s, t, x, by simpa [hs] using htx⟩
  let j := Nat.find hFail
  have hj : 1 ≤ j := by
    by_contra! h
    have h0 : j = 0 := by omega
    have hbad : Fail j := Nat.find_spec hFail
    rw [h0] at hbad
    simp [Fail, (ExpDerivative.lowerCentral N).1] at hbad
  have hlevel (t : ℝ) (x : N.Algebra) : ⁅x,A t⁆ ∈ N.lowerCentral j := by
    by_contra hf
    have h := Nat.find_min hFail (show j-1 < j by omega)
    exact h ⟨t, x, by rwa [show j-1+1 = j by omega]⟩
  have hYproj (t : ℝ) : (N.lowerCentral j).mkQ (N.log (Y t)) =
      (N.lowerCentral j).mkQ (A t) :=
    conjugation_mod j hj (K t) (g t) (hlevel t)
  obtain ⟨p, a, _, _, hproj, _, _, _, qgrids⟩ := hquot j
  obtain ⟨o, oi, ho, _, hoH, _, _, hqouter⟩ := qgrids
  have hquotconst (t : ℝ) : (N.lowerCentral j).mkQ (A t) =
      (N.lowerCentral j).mkQ (N.log (Y t₀)) := by
    rw [hYproj t₀]
    apply a.repr.injective
    ext i
    let L := (a.coord i).comp (N.lowerCentral j).mkQ
    have hL (l : Fin d) : |L (b l)| ≤ H := real_abs_le_of_height (hproj l i)
    have hnorm := normalized_linear b L hH₀ hB₀ hL A hK
    have h8 : 8 * (o : ℝ) * ((d : ℝ)*H*B) * r ≤ I.length := by
      have h1 : 8 * (o : ℝ) * ((d : ℝ)*H*B) ≤ (8*(d : ℝ)) * R^2 := by
        calc
          _ = (8*(d : ℝ)) * ((o : ℝ) * R) := by dsimp [R]; ring
          _ ≤ _ := by rw [pow_two]; gcongr; exact hoH.trans hHR
      have h2 := hbudget (j := 2) (a := 8*(d : ℝ)) (by nlinarith only [hMd, sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]) (by dsimp [e]; omega)
      exact (mul_le_mul_of_nonneg_right (h1.trans h2) hr.le).trans (by simpa [r, R, mul_comm] using hlength)
    apply constant_of_small_samples hr I (by positivity) (by exact_mod_cast ho) hsteps h8 hnorm _ t
    intro z hz
    have hz' : (N.lowerCentral j).mkQ (A (r*z)) ∈
        (fun y => (N.lowerCentral j).mkQ (N.log y)) '' (Λ : Set N.G) :=
      ⟨Y (r*z), hsample z hz, hYproj _⟩
    obtain ⟨n, hn⟩ := hqouter _ hz' i
    exact ⟨n, hn.symm⟩
  obtain ⟨p', a', _, _, hproj', _, _, _, qgrids'⟩ := hquot (j+1)
  obtain ⟨o', oi', ho', _, hoH', _, _, hqouter'⟩ := qgrids'
  let U := N.lowerCentral (j+1)
  -- A lattice sample supplies the denominators. Its bracket modulo U is the
  -- same as that of A t₀, so the height estimate uses the smooth value A t₀.
  let A₀ := N.log (Y t₀)
  have hbrconst (t : ℝ) (x : N.Algebra) :
      U.mkQ ⁅x,A t⁆ = U.mkQ ⁅x,A₀⁆ := bracketMap_eq hj (hquotconst t)
  obtain ⟨t', x', hwit⟩ := (Nat.find_spec hFail : Fail j)
  have hdet : U.mkQ ⁅x',A₀⁆ ≠ 0 := by
    rw [← hbrconst t']
    exact fun he => hwit ((Submodule.Quotient.mk_eq_zero U.toSubmodule).mp he)
  have hcoord : ∃ i, a'.repr (U.mkQ ⁅x',A₀⁆) i ≠ 0 := by
    by_contra! h
    apply hdet
    apply a'.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hcoord
  let L := (a'.coord i).comp U.mkQ
  have hL (l : Fin d) : |L (b l)| ≤ H := real_abs_le_of_height (hproj' l i)
  obtain ⟨D, hD, hDH, hDL⟩ := clear_denominators (fun l : Fin d => L (b l)) (fun l => hproj' l i)
  obtain ⟨F, hF, hFH, hFbr⟩ := clear_denominators
    (fun ijl : Fin d × Fin d × Fin d => b.repr ⁅b ijl.1,b ijl.2.1⁆ ijl.2.2)
    (fun ijl => hbr ijl.1 ijl.2.1 ijl.2.2)
  let S : ℝ := (o' : ℝ) * q^2 * D * F
  let ell : N.Algebra →ₗ[ℝ] ℝ := S • L
  let χ := bracketForm ell A₀
  have hS : 0 < S := by dsimp [S]; positivity
  have hSbound : S ≤ R^(e-2) := by
    have hF' : (F : ℝ) ≤ H^(d^3) := by simpa [Fintype.card_prod, pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm] using hFH
    have hD' : (D : ℝ) ≤ H^d := by simpa using hDH
    calc
      S ≤ H * H^2 * H^d * H^(d^3) := by dsimp [S]; gcongr
      _ = H^(e-2) := by
        have hE : e-2 = 1 + 2 + d + d^3 := by dsimp [e]; omega
        rw [hE, pow_add, pow_add, pow_add, pow_one]
      _ ≤ _ := pow_le_pow_left₀ hH₀ hHR _
  have hχne : χ ≠ 0 := by
    intro hz
    have hx := LinearMap.congr_fun hz x'
    change S * a'.repr (U.mkQ ⁅x',A₀⁆) i = 0 at hx
    exact hi ((mul_eq_zero.mp hx).resolve_left hS.ne')
  have hχhorizontal : IsHorizontal χ := by
    intro x y
    change S * a'.repr (U.mkQ ⁅⁅x,y⁆,A₀⁆) i = 0
    have hA₀ (z : N.Algebra) : ⁅z,A₀⁆ ∈ N.lowerCentral j := by
      have hf := (proj_eq_iff _ _ _).mp (hquotconst t₀)
      rw [← sub_sub_self (⁅z,A t₀⁆) (⁅z,A₀⁆), ← lie_sub]
      exact (N.lowerCentral j).sub_mem (hlevel t₀ z) ((N.lowerCentral j).lie_mem hf)
    have hb : ⁅⁅x,y⁆,A₀⁆ ∈ U := by
      rw [lie_lie]
      exact U.sub_mem (bracket_lower_step j hj x (hA₀ y)) (bracket_lower_step j hj y (hA₀ x))
    rw [show U.mkQ ⁅⁅x,y⁆,A₀⁆ = 0 from (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr hb]
    simp
  have hLint (l l' : Fin d) : (D : ℝ) * F * L ⁅b l,b l'⁆ ∈ integerLattice :=
    grid_linear_apply b L _ hDL (fun w => hFbr (l,l',w))
  have hχbase (l : Fin d) : (D : ℝ) * F * q * L ⁅b l,A₀⁆ ∈ integerLattice := by
    let L' := L.comp (LieAlgebra.ad ℝ N.Algebra (b l))
    exact grid_linear_apply b L' A₀ (fun l' => hLint l l') (hout _ hY₀)
  have hχint : IntegralOn χ Λ := by
    intro γ hγ
    let χ' := bracketForm L A₀
    obtain ⟨z, hz⟩ := grid_linear_apply b χ' (N.log γ)
      (fun l => hχbase l) (hout _ hγ)
    refine ⟨(o' : ℤ)*z, ?_⟩
    change (((o' : ℤ)*z : ℤ) : ℝ) = S * L ⁅N.log γ,A₀⁆
    push_cast
    rw [show (z : ℝ) = _ from hz]
    dsimp [S, χ']
    rw [bracketForm_apply]
    ring
  have hχheight (l : Fin d) : RationalEntryHeightAtMost (χ (b l)) (R^C) := by
    have hbr' (w : Fin d) : |L ⁅b l,b w⁆| ≤ (d : ℝ)*H*H :=
      abs_linear_apply b L _ hH₀ hL (fun z => real_abs_le_of_height (hbr l w z))
    have ha₀ (w : Fin d) : |b.repr (A t₀) w| ≤ 2*B := value_bound hh (hK w) hB₀ ht₀
    have hχbound : |χ (b l)| ≤ (2*(d : ℝ)^2) * R^e := by
      change |S * L ⁅b l,A₀⁆| ≤ _
      rw [show L ⁅b l,A₀⁆ = L ⁅b l,A t₀⁆ from congrArg (a'.coord i) (hbrconst t₀ _).symm,
        abs_mul, abs_of_pos hS]
      have hb := abs_linear_apply b (L.comp (LieAlgebra.ad ℝ N.Algebra (b l)))
        (A t₀) (by positivity : 0 ≤ (d : ℝ)*H*H) hbr' ha₀
      calc
        _ ≤ R^(e-2) * ((d : ℝ)*((d : ℝ)*H*H)*(2*B)) := mul_le_mul hSbound hb (abs_nonneg _) (by positivity)
        _ ≤ R^(e-2) * ((2*(d : ℝ)^2) * R^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hHB : H^2 * B ≤ R^2 := by
            calc
              _ ≤ H^2 * B^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg H)
              _ = R^2 := by dsimp [R]; ring
          rw [show (d : ℝ)*((d : ℝ)*H*H)*(2*B) = (2*(d : ℝ)^2)*(H^2*B) by ring]
          exact mul_le_mul_of_nonneg_left hHB (by positivity)
        _ = (2*(d : ℝ)^2) * (R^(e-2) * R^2) := by ring
        _ = _ := by rw [← pow_add, show e-2+2 = e by dsimp [e]; omega]

    have hb := hbudget (j := e) (a := 2*(d : ℝ)^2) (by nlinarith only [hMd, sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]) le_rfl
    apply abs_scaled_int_height hA ?_ (hχbound.trans hb)
    obtain ⟨z, hz⟩ := hχbase l
    refine ⟨(q : ℤ)*(o' : ℤ)*z, ?_⟩
    change (((q : ℤ)*(o' : ℤ)*z : ℤ) : ℝ) = S * L ⁅b l,A₀⁆
    push_cast
    rw [show (z : ℝ) = _ from hz]
    dsimp [S]
    ring
  let E : ℝ → ℝ := fun t => ell (A t)
  let P : ℝ → ℝ := fun t => characterValue χ (g t) - E t
  have hEnorm : NormalizedCoefficientBound k I.v I.length (R^C) E := by
    have hL' (l : Fin d) : |ell (b l)| ≤ S * H := by
      change |S * L (b l)| ≤ _
      rw [abs_mul, abs_of_pos hS]
      exact mul_le_mul_of_nonneg_left (hL l) hS.le
    obtain ⟨c, hc, hb⟩ := normalized_linear b ell (by positivity) hB₀ hL' A hK
    refine ⟨c, hc, fun l hl => (hb l hl).trans ?_⟩
    calc
      _ = (d : ℝ) * S * R := by dsimp [R]; ring
      _ ≤ (d : ℝ) * R^(e-2) * R := by gcongr
      _ = (d : ℝ) * R^(e-1) := by
        rw [show e-1 = (e-2)+1 by dsimp [e]; omega, pow_succ]; ring
      _ ≤ R^C := hbudget (by nlinarith only [hMd, sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]) (Nat.sub_le ..)
  have hE := normalized_degree hh hEnorm
  have hchar : HasDegreeAtMost k (fun t => characterValue χ (g t)) := by
    obtain ⟨gpoly, heval⟩ := hg
    rw [← heval]
    convert degree_linear_eval gpoly.coefficient χ using 1
    funext t
    apply congrArg χ
    exact (Bch.diffeomorphism N).1 _
  have hP : HasDegreeAtMost k P := degree_sub hchar hE
  refine ⟨χ, hm, hh, hA, hg, hχne, hχhorizontal, GridD.integralOfLe _ _ _ hsub hχint,
    hχheight, E, P, hE, hP, hEnorm, ?_, fun t => by dsimp [P]; ring⟩
  apply grid_of_consecutive hr hP z₀
  intro l hl
  let t := r * ((z₀ + (l : ℤ) : ℤ) : ℝ)
  have ht : t ∈ I.points := by
    have hx := sample_mem hr I hsteps hl
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hY : Y t ∈ Λ := hsample _ ht
  have hLgrid : (o' : ℝ) * L (N.log (Y t)) ∈ integerLattice := by
    obtain ⟨n, hn⟩ := hqouter' _ ⟨Y t, hY, rfl⟩ i
    exact ⟨n, hn.symm⟩
  have hconj := congrArg (a'.coord i) (conjugation_layer j hj (K t) (g t) (hlevel t))
  have heq : L (N.log (Y t)) = L (A t) - L ⁅N.log (g t),A₀⁆ := by
    change L (N.log (Y t)) = L (A t - ⁅N.log (g t), A t⁆) at hconj
    rw [hconj, map_sub]
    exact congrArg (L (A t) - ·) (congrArg (a'.coord i) (hbrconst t _))
  obtain ⟨z, hz⟩ := hLgrid
  refine ⟨-(q : ℤ)^2*(D : ℤ)*(F : ℤ)*z, ?_⟩
  change ((-(q : ℤ)^2*(D : ℤ)*(F : ℤ)*z : ℤ) : ℝ) =
    S * L ⁅N.log (g t),A₀⁆ - S * L (A t)
  push_cast
  rw [show (z : ℝ) = _ from hz, heq]
  dsimp [S]
  ring

end

end LocalUniformity.GridStabilizer
