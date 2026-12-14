import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterTest
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gaps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpGaussian
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gaps
open Filter Set MeasureTheory
open scoped RealInnerProductSpace MatrixOrder Topology

namespace LocalUniformity.CharacterTest

open SpGaussianSpec SpGapsSpec CharacterTestSpec
open scoped BigOperators

noncomputable section

private theorem gram_limit {ι : Type*} {l : Filter ι} {D : ℕ} {Δ : ℝ}
    {N T : ι → ℝ} (hN : Tendsto N l atTop)
    (h : SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T) :
    Tendsto (fun i => GramSpec.kappa Δ (N i) (T i) *
      Real.log (N i) ^ (2 * (SpScaleSpec.A1 D : ℝ))) l (𝓝 0) := by
  have hs := Real.tendsto_log_atTop.comp hN
  apply (Asymptotics.IsLittleO.tendsto_div_nhds_zero h).congr'
  filter_upwards [hs.eventually_ge_atTop 1] with i hi
  change 1 ≤ Real.log (N i) at hi
  change SpScaleSpec.gramError Δ (Real.log (N i)) (T i) /
    Real.log (N i) ^ (-(2 * (SpScaleSpec.A1 D : ℝ))) = _
  rw [Real.rpow_neg (by linarith : 0 ≤ Real.log (N i)), div_inv_eq_mul]
  rfl

private theorem primeBand_nonempty {T : ℝ} (hT : 2 ≤ T) :
    (primeBand T).Nonempty := by
  let n := ⌈T⌉₊ - 1
  have hceil : 2 ≤ ⌈T⌉₊ := by
    exact_mod_cast hT.trans (Nat.le_ceil T)
  have hn : n + 1 = ⌈T⌉₊ := by dsimp [n]; omega
  have hn' : (n : ℝ) < T := by
    apply (Nat.lt_ceil).mp
    omega
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hTp : T ≤ (p : ℝ) :=
    (Nat.le_ceil T).trans (by exact_mod_cast (show ⌈T⌉₊ ≤ p by omega))
  have hpt : (p : ℝ) < 2 * T :=
    (by exact_mod_cast hp2n : (p : ℝ) ≤ 2 * (n : ℝ)).trans_lt (by linarith)
  refine ⟨p, ?_⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor hpt.le⟩, hp⟩, hTp, hpt⟩

private theorem positions_of_retained {n : ℕ} {K N T r : ℝ} {z : Fin n → ℝ}
    {E : Finset (Record n)} (h : IsRetainedList K N T r z E) :
    GapsSpec.Positions (1 / K) K N ⌈K * r⌉₊ z := by
  rcases h with ⟨hK, hN, hT, hn, hr, hr', hnN, hz, hocc, hE, hgap⟩
  constructor
  · intro v
    simpa only [div_eq_mul_inv, one_mul, mul_comm K⁻¹ N] using hz v
  · intro y
    have hM : unitOccupancy z y ≤ ⌈K * r⌉₊ := by
      exact_mod_cast (hocc y).trans (Nat.le_ceil _)
    refine le_trans (Finset.card_le_card ?_) hM
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, hv.2.le⟩

private theorem theta_lattice_add {d : ℕ} (A D : Mat d) (B : ℝ)
    (x : Space d) (k : Indices d) :
    theta A D B (x + latticePoint A k) = theta A D B x := by
  have hk (n : Indices d) : latticePoint A (k + n) = latticePoint A k + latticePoint A n := by
    rw [latticePoint, latticePoint, latticePoint, ← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    funext j
    exact Int.cast_add (k j) (n j)
  simp only [theta, add_assoc, ← hk]
  exact (Equiv.addLeft k).tsum_eq (fun n => gaussian D B (x + latticePoint A n))

private theorem theta_at_zero_ge_one {d : ℕ} {A D : Mat d} {B : ℝ}
    (hA : A.det ≠ 0) (hD : D.PosDef) (hB : 0 < B) :
    1 ≤ theta A D B 0 := by
  have hsum := (SpGaussian.expansion d A D B hA hD hB 0).1
  have hle := hsum.sum_le_tsum ({0} : Finset (Indices d)) (fun n _ => Real.exp_nonneg _)
  have hz : integerVector (0 : Indices d) = 0 := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [integerVector]
  have h0 : gaussian D B (0 + latticePoint A 0) = 1 := by
    simp [latticePoint, hz, gaussian]
  change (∑ n ∈ ({0} : Finset (Indices d)), gaussian D B (0 + latticePoint A n)) ≤
    theta A D B 0 at hle
  simpa only [Finset.sum_singleton, h0] using hle

private theorem finite_frequencies {d : ℕ} {A D : Mat d} {B R : ℝ}
    (hA : A.det ≠ 0) (hD : D.PosDef) (hB : 0 < B) (hR : 0 ≤ R) :
    {k : Indices d | frequencySize D B (dualPoint A k) ≤ R}.Finite := by
  obtain ⟨hθ, _, hsum, _, _, _⟩ := SpGaussian.normalized d A D B hA hD hB
  let η := B ^ d / (covolume A * D.det) / theta A D B 0 *
    Real.exp (-Real.pi * R ^ 2)
  have hη : 0 < η := by
    have hc : 0 < covolume A := abs_pos.mpr hA
    have hd : 0 < D.det := hD.det_pos
    dsimp [η]
    positivity
  have he := hsum.tendsto_cofinite_zero.eventually_lt_const hη
  have hf : {k | ¬ normalizedCoefficient A D B k < η}.Finite := Filter.mem_cofinite.mp he
  refine hf.subset fun k hk => not_lt.mpr ?_
  have hk' : frequencySize D B (dualPoint A k) ≤ R := hk
  have hkn : 0 ≤ frequencySize D B (dualPoint A k) := by
    unfold frequencySize
    positivity
  have he' : Real.exp (-Real.pi * R ^ 2) ≤
      Real.exp (-Real.pi * frequencySize D B (dualPoint A k) ^ 2) := by
    rw [Real.exp_le_exp]
    have hsq := (sq_le_sq₀ hkn hR).mpr hk'
    exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr Real.pi_pos.le)
  have hc : 0 < covolume A := abs_pos.mpr hA
  have hd : 0 < D.det := hD.det_pos
  unfold normalizedCoefficient coefficient
  dsimp only [η]
  rw [show ∀ a b c : ℝ, a * b / c = (a / c) * b by intros; ring]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

private theorem matrix_mul_apply {d m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin d) ℝ)
    (x : Space d) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toLpLin_mul 2 2 2]
  rfl

private theorem matrix_inverse_apply {d : ℕ} {A : Mat d} (hA : A.det ≠ 0) (x : Space d) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
  rw [← matrix_mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
  change Matrix.toLpLin 2 2 (1 : Mat d) x = x
  rw [Matrix.toLpLin_one]
  rfl

private theorem gaussian_matrix {d m : ℕ} (M : Space d →L[ℝ] Space m) :
    ∃ P : Mat d, P.PosDef ∧
      ∀ x : Space d, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2 := by
  let B : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.toEuclideanLin.symm M.toLinearMap
  have hB : B.toEuclideanLin = M.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply M.toLinearMap
  let G : Mat d := 1 + B.conjTranspose * B
  have hG : G.PosDef := Matrix.PosDef.add_posSemidef Matrix.PosDef.one
    (Matrix.posSemidef_conjTranspose_mul_self B)
  let P := CFC.sqrt G
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hPsq : P * P = G := by
    simpa only [P, sq] using CFC.sq_sqrt G hG.posSemidef.nonneg
  have hdet : P.det ≠ 0 := by
    intro hd
    have h := congrArg Matrix.det hPsq
    rw [Matrix.det_mul, hd, zero_mul] at h
    exact hG.det_pos.ne' h.symm
  refine ⟨P, hP.posDef_iff_det_ne_zero.mpr hdet, fun x => ?_⟩
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hmap : G.toEuclideanLin x = x + M.toLinearMap.adjoint (M x) := by
    change Matrix.toEuclideanLin (1 + B.conjTranspose * B) x = _
    rw [map_add, LinearMap.add_apply, matrix_mul_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB]
    simp [Matrix.toLpLin_one]
  calc
    ‖P.toEuclideanLin x‖ ^ 2 = inner ℝ (P.toEuclideanLin x) (P.toEuclideanLin x) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (G.toEuclideanLin x) := by
      rw [hsym x (P.toEuclideanLin x), ← matrix_mul_apply, hPsq]
    _ = ‖x‖ ^ 2 + ‖M x‖ ^ 2 := by
      rw [hmap, inner_add_right, LinearMap.adjoint_inner_right]
      simp only [real_inner_self_eq_norm_sq, ContinuousLinearMap.coe_coe]

private theorem gaussian_defect_bound {d m : ℕ} {P : Mat d}
    {M : Space d →L[ℝ] Space m} {x : Space d} {B : ℝ}
    (hP : ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    (hx : ‖x‖ + ‖M x‖ ≤ B) :
    ‖P.toEuclideanLin x‖ ≤ B := by
  have hn : 0 ≤ ‖x‖ + ‖M x‖ := by positivity
  refine le_trans ((sq_le_sq₀ (norm_nonneg _) hn).mp ?_) hx
  rw [hP]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (M x))]

private theorem dual_pairing_bound {d : ℕ} {P : Mat d} (hP : P.PosDef)
    (χ x : Space d) :
    |inner ℝ χ x| ≤ ‖P⁻¹.toEuclideanLin χ‖ * ‖P.toEuclideanLin x‖ := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have he := hs (P⁻¹.toEuclideanLin χ) x
  rw [matrix_inverse_apply hP.det_pos.ne'] at he
  rw [he]
  exact abs_real_inner_le_norm _ _

private theorem dualPoint_injective {d : ℕ} {A : Mat d} (hA : A.det ≠ 0) :
    Function.Injective (dualPoint A) := by
  intro j k hjk
  have hdet : A⁻¹.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    simpa only [Ring.inverse_eq_inv] using inv_ne_zero hA
  have hz := congrArg (A⁻¹.transpose)⁻¹.toEuclideanLin hjk
  change (A⁻¹.transpose)⁻¹.toEuclideanLin (A⁻¹.transpose.toEuclideanLin (integerVector j)) =
    (A⁻¹.transpose)⁻¹.toEuclideanLin (A⁻¹.transpose.toEuclideanLin (integerVector k)) at hz
  rw [← matrix_mul_apply, ← matrix_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] at hz
  change Matrix.toLpLin 2 2 (1 : Mat d) _ = _ at hz
  rw [Matrix.toLpLin_one] at hz
  funext i
  exact Int.cast_injective (congrArg (fun x : Space d => x.ofLp i) hz)

private theorem dual_sub_character {d : ℕ} {A : Mat d} (hA : A.det ≠ 0)
    (j k : Indices d) : IsCharacter A (dualPoint A j - dualPoint A k) := by
  have hint (p : Indices d) : IsCharacter A (dualPoint A p) :=
    (SpGaussian.dualCoordinates d A hA (dualPoint A p)).mpr
      ⟨p, rfl, fun _ h => dualPoint_injective hA h⟩
  intro a
  obtain ⟨v, hv⟩ := hint j a
  obtain ⟨w, hw⟩ := hint k a
  exact ⟨v - w, by rw [inner_sub_left, hv, hw, Int.cast_sub]⟩

private theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem gaussian_truncation {d : ℕ} {A P : Mat d} {B R : ℝ}
    (hA : A.det ≠ 0) (hP : P.PosDef) (hB : 0 < B) (hR : 0 ≤ R)
    (F : Finset (Indices d))
    (hF : ∀ k, k ∈ F ↔ frequencySize P B (dualPoint A k) ≤ R) (x : Space d) :
    ‖((theta A P B x / theta A P B 0 : ℝ) : ℂ) -
      ∑ k ∈ F, (normalizedCoefficient A P B k : ℂ) *
        additivePhase (inner ℝ (dualPoint A k) x)‖ ≤
        2 ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2) := by
  classical
  obtain ⟨_, hnon, hsum, _, hfourier, htail⟩ := SpGaussian.normalized d A P B hA hP hB
  let f (k : Indices d) := (normalizedCoefficient A P B k : ℂ) *
    additivePhase (inner ℝ (dualPoint A k) x)
  have hfnorm (k : Indices d) : ‖f k‖ = normalizedCoefficient A P B k := by
    dsimp only [f]
    rw [norm_mul, norm_additivePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hnon k)]
  have hfs : Summable (fun k => ‖f k‖) := hsum.congr (fun k => (hfnorm k).symm)
  rw [hfourier]
  change ‖(∑' k, f k) - ∑ k ∈ F, f k‖ ≤ _
  rw [← hfs.of_norm.sum_add_tsum_subtype_compl F, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hfs.subtype _)).trans ?_
  let S : Set (Indices d) := {k | k ∉ F}
  change (∑' k : ↥S, ‖f k‖) ≤ _
  rw [tsum_subtype S (fun k => ‖f k‖)]
  have he (k : Indices d) :
      S.indicator (fun k => ‖f k‖) k =
        if R < frequencySize P B (dualPoint A k) then normalizedCoefficient A P B k else 0 := by
    by_cases hk : k ∈ F
    · have hk' := (hF k).mp hk
      simp [S, hk, not_lt.mpr hk']
    · have hk' : R < frequencySize P B (dualPoint A k) := lt_of_not_ge (mt (hF k).mpr hk)
      simp [S, hk, hk', hfnorm]
  simp_rw [he]
  exact htail R hR

private theorem retained_gaussian_lower {d : ℕ} {A P : Mat d} {B : ℝ}
    (hA : A.det ≠ 0) (hP : P.PosDef) (hB : 0 < B) (x : Space d)
    (k : Indices d) (hx : ‖P.toEuclideanLin (x - latticePoint A k)‖ ≤ B / 10) :
    Real.exp (-Real.pi / 100) ≤ theta A P B x / theta A P B 0 := by
  have hθ := (SpGaussian.normalized d A P B hA hP hB).1
  rw [le_div_iff₀ hθ]
  have he : theta A P B x = theta A P B (x - latticePoint A k) := by
    simpa only [sub_add_cancel] using theta_lattice_add A P B (x - latticePoint A k) k
  rw [he]
  refine le_trans ?_ (SpGaussian.lowerBound d A P B hA hP hB _)
  apply mul_le_mul_of_nonneg_right _ hθ.le
  unfold gaussian
  rw [Real.exp_le_exp, le_div_iff₀ (sq_pos_of_pos hB)]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ B / 10)).mpr hx
  nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

private theorem sub_frequency_evaluation {d : ℕ} {A P : Mat d} {B R : ℝ}
    (hP : P.PosDef) (hB : 0 < B) (j k : Indices d) (x : Space d)
    (hj : frequencySize P B (dualPoint A j) ≤ R)
    (hk : frequencySize P B (dualPoint A k) ≤ R)
    (hx : ‖P.toEuclideanLin x‖ ≤ B / 10) :
    |inner ℝ (dualPoint A j - dualPoint A k) x| ≤ R / 5 := by
  have hj' : ‖P⁻¹.toEuclideanLin (dualPoint A j)‖ ≤ R / B :=
    (le_div_iff₀ hB).mpr (by simpa only [frequencySize, mul_comm] using hj)
  have hk' : ‖P⁻¹.toEuclideanLin (dualPoint A k)‖ ≤ R / B :=
    (le_div_iff₀ hB).mpr (by simpa only [frequencySize, mul_comm] using hk)
  have hdiff : ‖P⁻¹.toEuclideanLin (dualPoint A j - dualPoint A k)‖ ≤ R / B + R / B := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hj' hk')
  calc
    _ ≤ ‖P⁻¹.toEuclideanLin (dualPoint A j - dualPoint A k)‖ * ‖P.toEuclideanLin x‖ :=
      dual_pairing_bound hP _ _
    _ ≤ (R / B + R / B) * (B / 10) :=
      mul_le_mul hdiff hx (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans hj')
        ((norm_nonneg _).trans hk'))
    _ = _ := by field_simp; ring


/-- A scale estimate for all cofinal functions also applies to data along an
arbitrary filter. A bad cofinal sequence can be interpolated at its distinct scales. -/
private theorem eventual_scale_estimate {ι : Type*} {l : Filter ι}
    (N T : ι → ℝ) (err : ℝ → ℝ → ℝ) (P : ℝ → ℝ → Prop)
    (fallback : ℝ → ℝ) (hf₂ : ∀ᶠ x in atTop, 2 ≤ fallback x)
    (hf₀ : Tendsto (fun x => err x (fallback x)) atTop (𝓝 0))
    (h : ∀ F : ℝ → ℝ, (∀ᶠ x in atTop, 2 ≤ F x) →
      Tendsto (fun x => err x (F x)) atTop (𝓝 0) → ∀ᶠ x in atTop, P x (F x))
    (hN : Tendsto N l atTop) (hT : ∀ᶠ i in l, 2 ≤ T i)
    (h₀ : Tendsto (fun i => err (N i) (T i)) l (𝓝 0)) :
    ∀ᶠ i in l, P (N i) (T i) := by
  classical
  by_contra hn
  have hbad : ∃ᶠ i in l, ¬ P (N i) (T i) := not_eventually.mp hn
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hsel (j : ℕ) : ∃ i : ι, (j : ℝ) ≤ N i ∧
      |err (N i) (T i)| < a j ∧ 2 ≤ T i ∧ ¬ P (N i) (T i) := by
    have hev := (hN.eventually_ge_atTop (j : ℝ)).and
      (((Metric.tendsto_nhds.mp h₀ (a j) (ha j)).mono fun i hi => by
        simpa only [Real.dist_eq, sub_zero] using hi).and hT)
    exact (hbad.and_eventually hev).exists.imp fun i hi => ⟨hi.2.1, hi.2.2.1, hi.2.2.2, hi.1⟩
  choose pick hp using hsel
  have hpN : Tendsto (fun j => N (pick j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hp j).1) tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, hφN⟩ := strictMono_subseq_of_tendsto_atTop hpN
  let x (j : ℕ) := N (pick (φ j))
  let y (j : ℕ) := T (pick (φ j))
  have hx : StrictMono x := hφN
  have hxN : Tendsto x atTop atTop := hpN.comp hφ.tendsto_atTop
  have hy (j : ℕ) : 2 ≤ y j := (hp (φ j)).2.2.1
  have hyerr : Tendsto (fun j => err (x j) (y j)) atTop (𝓝 0) := by
    have ha₀ : Tendsto a atTop (𝓝 0) := by
      convert (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop using 1
      funext j
      exact one_div _
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := (Metric.tendsto_nhds.mp (ha₀.comp hφ.tendsto_atTop)) ε hε
    filter_upwards [he] with j hj
    have hj' : a (φ j) < ε := by
      simpa only [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_pos (ha (φ j))] using hj
    simpa only [Real.dist_eq, sub_zero] using ((hp (φ j)).2.1).trans hj'
  let F (s : ℝ) : ℝ :=
    if s ∈ Set.range x then y (Function.invFun x s) else fallback s
  have hFx (j : ℕ) : F (x j) = y j := by
    simp only [F, mem_range_self, ite_true, Function.leftInverse_invFun hx.injective j]
  have hF₂ : ∀ᶠ s in atTop, 2 ≤ F s := by
    filter_upwards [hf₂] with s hs
    by_cases hm : s ∈ Set.range x
    · obtain ⟨j, rfl⟩ := hm
      rw [hFx]
      exact hy j
    · dsimp only [F]
      rw [ite_eq_right hm]
      exact hs
  have hF₀ : Tendsto (fun s => err s (F s)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j, hj⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hyerr ε hε)
    filter_upwards [eventually_ge_atTop (x j), Metric.tendsto_nhds.mp hf₀ ε hε] with s hs hs'
    by_cases hm : s ∈ Set.range x
    · obtain ⟨k, rfl⟩ := hm
      rw [hFx]
      exact hj k (hx.le_iff_le.mp hs)
    · dsimp only [F]
      rw [ite_eq_right hm]
      exact hs'
  have hfinal := hxN.eventually (h F hF₂ hF₀)
  obtain ⟨j, hj⟩ := hfinal.exists
  change P (x j) (F (x j)) at hj
  rw [hFx] at hj
  exact (hp (φ j)).2.2.2 hj


/-- Counting a separated set in a coordinate box by floors at a common mesh. -/
private theorem card_le_box_product {d : ℕ} {ι : Type*} (F : Finset ι)
    (v : ι → Fin d → ℝ) (L : Fin d → ℝ) (hL : ∀ i, 0 ≤ L i) {a : ℝ}
    (ha : 0 < a) (hv : ∀ j ∈ F, ∀ i, |v j i| ≤ L i)
    (hsep : ∀ j ∈ F, ∀ k ∈ F, (∀ i, |v j i - v k i| < a) → j = k) :
    (F.card : ℝ) ≤ ∏ i, (2 * L i / a + 2) := by
  classical
  let f (j : ι) (i : Fin d) := ⌊v j i / a⌋
  let box (i : Fin d) := Finset.Icc ⌊-L i / a⌋ ⌊L i / a⌋
  have hf : ∀ j ∈ F, f j ∈ Fintype.piFinset box := by
    intro j hj
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := abs_le.mp (hv j hj i)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right h.1 ha.le),
      Int.floor_mono (div_le_div_of_nonneg_right h.2 ha.le)⟩
  have hinj : ∀ j ∈ F, ∀ k ∈ F, f j = f k → j = k := by
    intro j hj k hk he
    apply hsep j hj k hk
    intro i
    have h := congrFun he i
    change ⌊v j i / a⌋ = ⌊v k i / a⌋ at h
    have hj₁ := Int.floor_le (v j i / a)
    have hj₂ := Int.lt_floor_add_one (v j i / a)
    rw [h] at hj₁ hj₂
    have hk₁ := Int.floor_le (v k i / a)
    have hk₂ := Int.lt_floor_add_one (v k i / a)
    have hh : |v j i / a - v k i / a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos ha, div_lt_iff₀ ha, one_mul] at hh
    exact hh
  have hcard : F.card ≤ (Fintype.piFinset box).card :=
    Finset.card_le_card_of_injOn f hf hinj
  calc
    (F.card : ℝ) ≤ ((Fintype.piFinset box).card : ℝ) := by exact_mod_cast hcard
    _ = ∏ i, ((box i).card : ℝ) := by simp only [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ i, (2 * L i / a + 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro i _
      have hle : ⌊-L i / a⌋ ≤ ⌊L i / a⌋ + 1 := by
        exact (Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hL i]) ha.le)).trans
          (by omega : ⌊L i / a⌋ ≤ ⌊L i / a⌋ + 1)
      have hc := Int.card_Icc_of_le _ _ hle
      have hc' : ((box i).card : ℝ) = (⌊L i / a⌋ : ℝ) + 1 - (⌊-L i / a⌋ : ℝ) := by
        exact_mod_cast hc
      rw [hc']
      have hl := Int.lt_floor_add_one (-L i / a)
      have hu := Int.floor_le (L i / a)
      have hh : -L i / a = -(L i / a) := neg_div _ _
      rw [mul_div_assoc, two_mul]
      linarith [hh]


private theorem eigen_apply {d : ℕ} {P : Mat d} (hP : P.IsHermitian) (i : Fin d) :
    P.toEuclideanLin (hP.eigenvectorBasis i) = hP.eigenvalues i • hP.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    hP.mulVec_eigenvectorBasis i

private theorem eigen_coordinate {d : ℕ} {P : Mat d} (hP : P.IsHermitian)
    (x : Space d) (i : Fin d) :
    inner ℝ (hP.eigenvectorBasis i) (P.toEuclideanLin x) =
      hP.eigenvalues i * inner ℝ (hP.eigenvectorBasis i) x := by
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP) (hP.eigenvectorBasis i) x,
    eigen_apply, real_inner_smul_left]

private theorem eigen_ge_one {d m : ℕ} {P : Mat d} (hP : P.PosDef)
    (M : Space d →L[ℝ] Space m)
    (hquad : ∀ x, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    (i : Fin d) : 1 ≤ hP.isHermitian.eigenvalues i := by
  have h := hquad (hP.isHermitian.eigenvectorBasis i)
  rw [eigen_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hP.eigenvalues_pos i),
    OrthonormalBasis.norm_eq_one, mul_one] at h
  have hpos := hP.eigenvalues_pos i
  nlinarith [sq_nonneg ‖M (hP.isHermitian.eigenvectorBasis i)‖,
    mul_nonneg hpos.le (show 0 ≤ 1 by norm_num)]

private theorem exists_large_eigenvalue {d m : ℕ} {P : Mat d} (hP : P.PosDef)
    (M : Space d →L[ℝ] Space m)
    (hquad : ∀ x, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    {Q : ℝ} (hQ : 0 ≤ Q) (hM : Q < ‖M‖) :
    ∃ i : Fin d, Q < hP.isHermitian.eigenvalues i := by
  by_contra! hall
  apply hM.not_ge
  apply M.opNorm_le_bound hQ
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hQ (norm_nonneg _))).mp
  calc
    ‖M x‖ ^ 2 ≤ ‖P.toEuclideanLin x‖ ^ 2 := by rw [hquad]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ = ∑ i, ‖inner ℝ (hP.isHermitian.eigenvectorBasis i) (P.toEuclideanLin x)‖ ^ 2 :=
      ((hP.isHermitian.eigenvectorBasis).sum_sq_norm_inner_right _).symm
    _ ≤ ∑ i, Q ^ 2 * ‖inner ℝ (hP.isHermitian.eigenvectorBasis i) x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [eigen_coordinate, norm_mul, Real.norm_eq_abs (hP.isHermitian.eigenvalues i),
        abs_of_pos (hP.eigenvalues_pos i), mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (hP.eigenvalues_pos i).le hQ).mpr (hall i)) (sq_nonneg _)
    _ = (Q * ‖x‖) ^ 2 := by
      rw [← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right, mul_pow]

private theorem truncated_coordinate_bound {d : ℕ} {P : Mat d} (hP : P.PosDef)
    {B R : ℝ} (hB : 0 < B) (ξ : Space d) (hξ : frequencySize P B ξ ≤ R) (i : Fin d) :
    |inner ℝ (hP.isHermitian.eigenvectorBasis i) ξ| ≤
      (R / B) * hP.isHermitian.eigenvalues i := by
  have hbnd : ‖P⁻¹.toEuclideanLin ξ‖ ≤ R / B :=
    (le_div_iff₀ hB).mpr (by simpa only [frequencySize, mul_comm] using hξ)
  have he := eigen_coordinate hP.isHermitian (P⁻¹.toEuclideanLin ξ) i
  rw [matrix_inverse_apply hP.det_pos.ne'] at he
  rw [he, abs_mul, abs_of_pos (hP.eigenvalues_pos i), mul_comm (R / B)]
  apply mul_le_mul_of_nonneg_left _ (hP.eigenvalues_pos i).le
  exact (abs_real_inner_le_norm _ _).trans (by simpa using hbnd)

private theorem norm_sub_le_of_close_coordinates {d : ℕ}
    (basis : OrthonormalBasis (Fin d) ℝ (Space d)) {Q : ℝ} (hQ : 0 ≤ Q)
    (x y : Space d) (h : ∀ i, |inner ℝ (basis i) x - inner ℝ (basis i) y| <
      Q / ((d : ℝ) + 1)) :
    ‖x - y‖ ≤ Q := by
  calc
    ‖x - y‖ ≤ ∑ i, |inner ℝ (basis i) x - inner ℝ (basis i) y| := by
      conv_lhs => rw [← basis.sum_repr' (x - y)]
      simpa only [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one,
        inner_sub_right] using norm_sum_le Finset.univ
          (fun i => inner ℝ (basis i) (x - y) • basis i)
    _ ≤ ∑ _i : Fin d, Q / ((d : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (h i).le
    _ ≤ Q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)]
      nlinarith


private theorem translated_pair_small {d : ℕ} (W ξ η : Space d)
    {U r N ε t : ℝ} (hU : 0 < U) (hr : 0 < r) (hN : 0 < N)
    (hε : |ε| = 1)
    (hx : |t - - (2 * Real.pi * ε * (N / U) * inner ℝ ξ W)| ≤ N / r)
    (hy : |t - - (2 * Real.pi * ε * (N / U) * inner ℝ η W)| ≤ N / r) :
    |inner ℝ (ξ - η) W| ≤ (1 / Real.pi) * (U / r) := by
  let k : ℝ := 2 * Real.pi * ε * (N / U)
  have hk : |k| = 2 * Real.pi * (N / U) := by
    simp only [k, abs_mul, hε, mul_one, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (div_pos hN hU)]
  have hsub : |(t - -(k * inner ℝ ξ W)) - (t - -(k * inner ℝ η W))| ≤ 2 * (N / r) := by
    exact (abs_sub _ _).trans (by linarith [hx, hy])
  rw [show (t - -(k * inner ℝ ξ W)) - (t - -(k * inner ℝ η W)) =
    k * (inner ℝ ξ W - inner ℝ η W) by ring, abs_mul, hk] at hsub
  rw [inner_sub_left]
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * Real.pi * (N / U) by positivity)).mp
  calc
    _ ≤ 2 * (N / r) := hsub
    _ = _ := by field_simp [Real.pi_pos.ne', hU.ne', hr.ne']

private theorem normalizedCoefficient_le_prefactor {d : ℕ} {A P : Mat d} {B : ℝ}
    (hA : A.det ≠ 0) (hP : P.PosDef) (hB : 0 < B) (k : Indices d) :
    normalizedCoefficient A P B k ≤ B ^ d / (covolume A * P.det) := by
  have hθ := theta_at_zero_ge_one hA hP hB
  have hp : 0 ≤ B ^ d / (covolume A * P.det) := by
    have hcov : 0 < covolume A := abs_pos.mpr hA
    have hdet := hP.det_pos
    positivity
  unfold normalizedCoefficient coefficient
  apply div_le_of_le_mul₀ (by linarith : 0 ≤ theta A P B 0) hp
  calc
    _ ≤ B ^ d / (covolume A * P.det) * 1 := by
      apply mul_le_mul_of_nonneg_left _ hp
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ hp

/-- Under failure of the character conclusion, the frequencies contributing at
one point are separated by the target Euclidean norm bound. -/
private theorem window_frequency_separation {d : ℕ} {A P : Mat d} {B R Q : ℝ}
    (hA : A.det ≠ 0) (hP : P.PosDef) (hB : 0 < B)
    (W : Space d) {U r N ε t : ℝ} (hU : 0 < U) (hr : 0 < r) (hN : 0 < N)
    (hε : |ε| = 1) (X : Set (Space d)) (hX : ∀ x ∈ X, ‖P.toEuclideanLin x‖ ≤ B / 10)
    (hfail : ¬ ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter A χ ∧ ‖χ‖ ≤ Q ∧
      |inner ℝ χ W| ≤ (1 / Real.pi) * (U / r) ∧
      ∀ x ∈ X, |inner ℝ χ x| ≤ R / 5)
    (j k : Indices d) (hj : frequencySize P B (dualPoint A j) ≤ R)
    (hk : frequencySize P B (dualPoint A k) ≤ R)
    (hjw : |t - - (2 * Real.pi * ε * (N / U) * inner ℝ (dualPoint A j) W)| ≤ N / r)
    (hkw : |t - - (2 * Real.pi * ε * (N / U) * inner ℝ (dualPoint A k) W)| ≤ N / r)
    (hdist : ‖dualPoint A j - dualPoint A k‖ ≤ Q) : j = k := by
  by_contra hne
  refine hfail ⟨dualPoint A j - dualPoint A k, ?_, dual_sub_character hA j k, hdist,
    translated_pair_small W _ _ hU hr hN hε hjw hkw, ?_⟩
  · exact sub_ne_zero.mpr (fun h => hne (dualPoint_injective hA h))
  · intro x hx
    exact sub_frequency_evaluation hP hB j k x hj hk (hX x hx)


private theorem rho_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < WidthSpec.rho0 Δ :=
  lt_min (by linarith) (by norm_num)

private theorem gram_eventually_two {ι : Type*} {l : Filter ι} {D : ℕ} {Δ : ℝ}
    {N T : ι → ℝ} (hΔ : 0 < Δ) (hN : Tendsto N l atTop)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hlim : Tendsto (fun i => GramSpec.kappa Δ (N i) (T i) *
      Real.log (N i) ^ (2 * (SpScaleSpec.A1 D : ℝ))) l (𝓝 0)) :
    ∀ᶠ i in l, 2 ≤ T i := by
  let ρ := WidthSpec.rho0 Δ
  have hρ : 0 < ρ := rho_pos hΔ
  let q : ℝ := 2 ^ (-ρ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hev := Metric.tendsto_nhds.mp hlim q hq
  filter_upwards [hev, hT, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with i hi hTi hs
  change 1 ≤ Real.log (N i) at hs
  have hk : GramSpec.kappa Δ (N i) (T i) *
      Real.log (N i) ^ (2 * (SpScaleSpec.A1 D : ℝ)) < q := by
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hi)
  by_contra! ht
  have hpow : q ≤ T i ^ (-ρ) := Real.rpow_le_rpow_of_nonpos hTi ht.le (neg_nonpos.mpr hρ.le)
  have hlarge : 1 ≤ Real.log (N i) ^ (2 * (SpScaleSpec.A1 D : ℝ)) :=
    Real.one_le_rpow hs (by positivity)
  have hκ : q ≤ GramSpec.kappa Δ (N i) (T i) := by
    change q ≤ Real.log (N i) * T i ^ (-ρ) + _
    calc
      q ≤ 1 * T i ^ (-ρ) := by simpa only [one_mul] using hpow
      _ ≤ Real.log (N i) * T i ^ (-ρ) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  exact (not_le_of_gt hk) (hκ.trans (le_mul_of_one_le_right (hq.le.trans hκ) hlarge))

private theorem gram_fixed_scale_limit {Δ : ℝ} (hΔ : 0 < Δ) (x a : ℝ) :
    Tendsto (fun T => GramSpec.kappa Δ x T * Real.log x ^ (2 * a)) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_neg_atTop (rho_pos hΔ)).const_mul (Real.log x)
  have h₂ : Tendsto (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.log (2 * t) ^ 2)
      atTop (𝓝 0) := by
    have h := Asymptotics.IsLittleO.tendsto_div_nhds_zero
      (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num))
    have ht := (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    have ht' := (h.comp ht).const_mul ((2 : ℝ) ^ (1 / 2 : ℝ))
    rw [mul_zero] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    simp only [Function.comp_apply, id_eq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
    rw [Real.rpow_neg ht0.le]
    have hh : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
    exact Real.rpow_two _
  simpa only [GramSpec.kappa, mul_zero, zero_mul, zero_add] using (h₁.add h₂).mul_const (Real.log x ^ (2 * a))

private theorem gram_fallback {Δ : ℝ} (hΔ : 0 < Δ) (a : ℝ) :
    ∃ T : ℝ → ℝ, (∀ᶠ x in atTop, 2 ≤ T x) ∧
      Tendsto (fun x => GramSpec.kappa Δ x (T x) * Real.log x ^ (2 * a)) atTop (𝓝 0) := by
  let e (x : ℝ) := (max 1 x)⁻¹
  have hpos (x : ℝ) : 0 < e x := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hx (x : ℝ) : ∃ T : ℝ, 2 ≤ T ∧
      |GramSpec.kappa Δ x T * Real.log x ^ (2 * a)| < e x := by
    have h := Metric.tendsto_nhds.mp (gram_fixed_scale_limit hΔ x a) (e x) (hpos x)
    obtain ⟨T, hT, he⟩ := ((eventually_ge_atTop (2 : ℝ)).and h).exists
    exact ⟨T, hT, by simpa only [Real.dist_eq, sub_zero] using he⟩
  choose T hT using hx
  refine ⟨T, Eventually.of_forall fun x => (hT x).1, ?_⟩
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun x : ℝ => le_max_right (1 : ℝ) x) tendsto_id).inv_tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp he ε hε] with x hx
  simp only [Real.dist_eq, sub_zero] at hx ⊢
  exact (hT x).2.trans_le ((le_abs_self _).trans hx.le)


private theorem overlap_product {d : ℕ} {B R Q : ℝ} (hB : 0 < B) (hR : 0 ≤ R)
    (hQ : 1 ≤ Q) (s : Fin d → ℝ) (hs : ∀ i, 1 ≤ s i) (j : Fin d) (hj : Q ≤ s j) :
    (∏ i, (2 * (R / B * s i) / (Q / ((d : ℝ) + 1)) + 2)) *
      (B ^ d / ∏ i, s i) ≤ (2 * (R * ((d : ℝ) + 1) + B)) ^ d / Q := by
  classical
  have hb (i : Fin d) : 0 < s i := zero_lt_one.trans_le (hs i)
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  let K := 2 * (R * ((d : ℝ) + 1) + B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let f (i : Fin d) := (2 * (R / B * s i) / (Q / ((d : ℝ) + 1)) + 2) * (B / s i)
  have hf (i : Fin d) : f i = 2 * (R * ((d : ℝ) + 1) / Q + B / s i) := by
    dsimp [f]
    field_simp [(hb i).ne', hq.ne', hB.ne', show (d : ℝ) + 1 ≠ 0 by positivity]
  have hf0 (i : Fin d) : 0 ≤ f i := by
    have hi := hb i
    rw [hf]
    positivity
  have hmono (i : Fin d) : f i ≤ K := by
    rw [hf]
    dsimp only [K]
    gcongr
    · exact div_le_self (by positivity) hQ
    · exact div_le_self hB.le (hs i)
  have hj' : f j ≤ K / Q := by
    rw [hf]
    dsimp only [K]
    rw [mul_div_assoc (2 : ℝ), add_div]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_left hB.le hq hj) _) (by norm_num)
  have heq : (∏ i, f i) =
      (∏ i, (2 * (R / B * s i) / (Q / ((d : ℝ) + 1)) + 2)) *
      (B ^ d / ∏ i, s i) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← heq, ← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  calc
    _ ≤ (∏ _i ∈ Finset.univ.erase j, K) * (K / Q) := by
      apply mul_le_mul (Finset.prod_le_prod₀ (fun i _ => hf0 i) (fun i _ => hmono i)) hj'
      · exact hf0 j
      · exact Finset.prod_nonneg (fun _ _ => hK)
    _ = K ^ d / Q := by
      rw [← mul_div_assoc, Finset.prod_erase_mul _ (fun _ => K) (Finset.mem_univ j)]
      simp

/-- The truncated coefficient mass through a window is small when the
operator is large and no two contributing frequencies are close. -/
private theorem truncated_weight_bound {d m : ℕ} {A P : Mat d} {B R Q : ℝ}
    (hA : A.det ≠ 0) (hP : P.PosDef) (hB : 0 < B) (hR : 0 ≤ R) (hQ : 1 ≤ Q)
    (M : Space d →L[ℝ] Space m) (hM : Q < ‖M‖)
    (hquad : ∀ x, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    (F : Finset (Indices d))
    (hF : ∀ k ∈ F, frequencySize P B (dualPoint A k) ≤ R)
    (hsep : ∀ j ∈ F, ∀ k ∈ F, ‖dualPoint A j - dualPoint A k‖ ≤ Q → j = k) :
    ∑ k ∈ F, normalizedCoefficient A P B k ≤
      (2 * (R * ((d : ℝ) + 1) + B)) ^ d / (covolume A * Q) := by
  classical
  let s := hP.isHermitian.eigenvalues
  let v (k : Indices d) (i : Fin d) := inner ℝ (hP.isHermitian.eigenvectorBasis i) (dualPoint A k)
  have hs (i : Fin d) : 1 ≤ s i := eigen_ge_one hP M hquad i
  have hL (i : Fin d) : 0 ≤ R / B * s i :=
    mul_nonneg (div_nonneg hR hB.le) (zero_le_one.trans (hs i))
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hc := card_le_box_product F v (fun i => R / B * s i) hL
    (div_pos hq (by positivity : 0 < (d : ℝ) + 1))
    (fun k hk i => truncated_coordinate_bound hP hB _ (hF k hk) i)
    (fun j hj k hk hd =>
      hsep j hj k hk (norm_sub_le_of_close_coordinates _ hq.le _ _ hd))
  have hcov : 0 < covolume A := abs_pos.mpr hA
  have hdet := hP.det_pos
  have hdiv : 0 ≤ B ^ d / (covolume A * P.det) := by positivity
  obtain ⟨j, hj⟩ := exists_large_eigenvalue hP M hquad hq.le hM
  calc
    _ ≤ ∑ _k ∈ F, B ^ d / (covolume A * P.det) :=
      Finset.sum_le_sum fun k _ => normalizedCoefficient_le_prefactor hA hP hB k
    _ = (F.card : ℝ) * (B ^ d / (covolume A * P.det)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ i, (2 * (R / B * s i) / (Q / ((d : ℝ) + 1)) + 2)) *
        (B ^ d / (covolume A * P.det)) := mul_le_mul_of_nonneg_right hc hdiv
    _ = ((∏ i, (2 * (R / B * s i) / (Q / ((d : ℝ) + 1)) + 2)) *
        (B ^ d / ∏ i, s i)) / covolume A := by
      have heq : P.det = ∏ i, s i := hP.isHermitian.det_eq_prod_eigenvalues
      rw [← heq]
      ring
    _ ≤ _ := by
      rw [mul_comm (covolume A), ← div_div]
      exact div_le_div_of_nonneg_right (overlap_product hB hR hQ s hs j hj.le) hcov.le


open scoped FourierTransform ComplexConjugate

open private angular_eq_fourierInv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare

private theorem expPhase_mul_expPhase (t a b : ℝ) :
    GapsSpec.phase t a * GapsSpec.phase t b = GapsSpec.phase t (a + b) := by
  unfold GapsSpec.phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_pair (t a b : ℝ) :
    GapsSpec.phase t a * conj (GapsSpec.phase t b) = GapsSpec.phase t (a - b) := by
  unfold GapsSpec.phase
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem norm_phase (t a : ℝ) : ‖GapsSpec.phase t a‖ = 1 := by
  unfold GapsSpec.phase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_sum_squared {ι : Type*} (F : Finset ι) (w : ι → ℝ) (t : ℝ) :
    (∑ j ∈ F, ∑ k ∈ F, GapsSpec.phase t (w j - w k)) =
      (‖∑ j ∈ F, GapsSpec.phase t (w j)‖ ^ 2 : ℝ) := by
  simp_rw [← phase_pair]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact (Finset.mul_sum _ _ _).symm

private theorem majorant_fourier_window {ι : Type*} (F : Finset ι)
    (ω : ι → ℝ) (Φ : SchwartzMap ℝ ℝ)
    (hΦ : ∀ t, 0 ≤ Φ t)
    (hsupp : tsupport (GinvSpec.angularFourier fun t => (Φ t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    {V : ℝ} (hV : 0 < V) (β : ℝ) :
    ‖∑ j ∈ F, ∑ k ∈ F, (Φ (-V * (ω j - ω k)) : ℂ) *
      GapsSpec.phase β (ω j - ω k)‖ ≤
    ((∫ x : ℝ, Φ x) / (2 * Real.pi * V)) *
      ∫ t in Icc (β - V) (β + V), ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 := by
  let Φc : SchwartzMap ℝ ℂ := Φ.postcompCLM Complex.ofRealCLM
  let f : SchwartzMap ℝ ℂ := 𝓕⁻ Φc
  let p := 2 * Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  let J := Icc (β - V) (β + V)
  let g (t : ℝ) := f ((t - β) / (p * V))
  have hg_eq (t : ℝ) : g t = GinvSpec.angularFourier (fun x => (Φ x : ℂ)) ((t - β) / V) := by
    rw [angular_eq_fourierInv]
    change g t = (𝓕⁻ (Φc : ℝ → ℂ)) ((t - β) / V / (2 * Real.pi))
    rw [← SchwartzMap.fourierInv_coe]
    have he : (t - β) / V / (2 * Real.pi) = (t - β) / (p * V) := by
      dsimp [p]
      ring
    rw [he]
  have hg0 (t : ℝ) (ht : t ∉ J) : g t = 0 := by
    rw [hg_eq]
    by_contra h
    have hmem := hsupp (subset_closure h)
    apply ht
    change _ ∈ Icc (β - V) (β + V)
    exact ⟨by linarith [(le_div_iff₀ hV).mp hmem.1], by linarith [(div_le_iff₀ hV).mp hmem.2]⟩
  have hgNorm (t : ℝ) : ‖g t‖ ≤ ∫ x : ℝ, Φ x := by
    rw [hg_eq, GinvSpec.angularFourier]
    apply (norm_integral_le_integral_norm _).trans_eq
    congr 1
    funext x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΦ x),
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgcont : Continuous g := f.continuous.comp (by fun_prop)
  let fδ (δ t : ℝ) := g t * GapsSpec.phase t δ
  have hfδ (δ : ℝ) : Integrable (fδ δ) := by
    have hc : Continuous (fδ δ) := hgcont.mul (by unfold GapsSpec.phase; fun_prop)
    rw [show fδ δ = J.indicator (fδ δ) from funext fun t => by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]; simp [fδ, hg0 t ht]]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hidentity (δ : ℝ) :
      (Φ (-V * δ) : ℂ) * GapsSpec.phase β δ = (1 / (p * V) : ℝ) • ∫ t, fδ δ t := by
    have hf := congrArg (fun h : SchwartzMap ℝ ℂ => h (-V * δ))
      (show (𝓕 f : SchwartzMap ℝ ℂ) = Φc from FourierTransform.fourier_fourierInv_eq Φc)
    change (𝓕 f : SchwartzMap ℝ ℂ) (-V * δ) = (Φ (-V * δ) : ℂ) at hf
    rw [← integral_add_right_eq_self β (f := fδ δ)]
    let H (w : ℝ) := f w * GapsSpec.phase (w * (p * V) + β) δ
    have hH (t : ℝ) : fδ δ (t + β) = H (t / (p * V)) := by
      have he : t / (p * V) * (p * V) = t :=
        div_mul_cancel₀ _ (mul_ne_zero hp.ne' hV.ne')
      simp [fδ, g, H, he]
    simp_rw [hH, Measure.integral_comp_div, abs_of_pos (mul_pos hp hV),
      smul_smul, one_div, inv_mul_cancel₀ (mul_ne_zero hp.ne' hV.ne'), one_smul]
    rw [← hf, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with w
    simp only [H, GapsSpec.phase, Real.inner_apply, smul_eq_mul]
    rw [mul_comm (Complex.exp _) (f w), mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [p]
    push_cast
    ring
  have hsum :
      (∑ j ∈ F, ∑ k ∈ F, (Φ (-V * (ω j - ω k)) : ℂ) * GapsSpec.phase β (ω j - ω k)) =
        (1 / (p * V) : ℝ) • ∫ t, g t * (‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 : ℝ) := by
    simp_rw [hidentity, ← Finset.smul_sum]
    have hs (j : ι) : (∑ k ∈ F, ∫ t, fδ (ω j - ω k) t) =
        ∫ t, ∑ k ∈ F, fδ (ω j - ω k) t :=
      (integral_finsetSum _ fun k _ => hfδ _).symm
    simp_rw [hs]
    rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hfδ _)]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [← phase_sum_squared]
    simp only [Finset.mul_sum, fδ]
  have hGcont : Continuous (fun t => ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2) := by
    unfold GapsSpec.phase
    fun_prop
  rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (p * V))]
  have hz : ∀ t ∉ J, g t * (‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 : ℝ) = 0 := by
    intro t ht
    rw [hg0 t ht, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ (1 / (p * V)) * ∫ t in J, ‖g t * (‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 : ℝ)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (p * V)) * ∫ t in J, (∫ x : ℝ, Φ x) *
        ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine setIntegral_mono_on ?_ ?_ (show MeasurableSet J from measurableSet_Icc) ?_
      · exact (hgcont.mul (Complex.continuous_ofReal.comp hGcont)).norm.continuousOn.integrableOn_compact isCompact_Icc
      · exact (continuous_const.mul hGcont).continuousOn.integrableOn_compact isCompact_Icc
      · intro t _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hgNorm t) (sq_nonneg _)
    _ = _ := by dsimp only [p, J]; rw [integral_const_mul]; ring


/-- The retained Gaussian mass is controlled by Fourier windows. The tail is
estimated against the unshifted window using the same nonnegative majorant. -/
private theorem gaussian_mass_le_windows {ι : Type*} {d : ℕ} (F : Finset ι)
    (ω : ι → ℝ) (E : Finset (ι × ι)) (hE : E ⊆ F ×ˢ F)
    (Φ : SchwartzMap ℝ ℝ) (hΦ : ∀ t, 0 ≤ Φ t)
    (hsupp : tsupport (GinvSpec.angularFourier fun t => (Φ t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    {V C R B : ℝ} (hV : 0 < V) (hR : 0 ≤ R) (hB : 0 < B)
    (hmajor : ∀ t ∈ Icc (-C) C, 1 ≤ Φ t)
    (hgap : ∀ e ∈ E, -V * (ω e.1 - ω e.2) ∈ Icc (-C) C)
    (A P : Mat d) (hA : A.det ≠ 0) (hP : P.PosDef)
    (W : Space d) (η γ : ℝ) (latticeIndex : ι × ι → Indices d)
    (hdefect : ∀ e ∈ E, ‖P.toEuclideanLin
        ((η * (ω e.1 - ω e.2) + γ) • W - latticePoint A (latticeIndex e))‖ ≤ B / 10)
    (K : Finset (Indices d))
    (hK : ∀ k, k ∈ K ↔ frequencySize P B (dualPoint A k) ≤ R) :
    Real.exp (-Real.pi / 100) * (E.card : ℝ) ≤
      ((∫ x : ℝ, Φ x) / (2 * Real.pi * V)) *
      ((∑ k ∈ K, normalizedCoefficient A P B k *
        ∫ t in Icc (2 * Real.pi * η * inner ℝ (dualPoint A k) W - V)
          (2 * Real.pi * η * inner ℝ (dualPoint A k) W + V),
          ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2) +
        ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2)) *
          ∫ t in Icc (-V) V, ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2) := by
  classical
  obtain ⟨hθ, hcoeff, _, _, _, _⟩ := SpGaussian.normalized d A P B hA hP hB
  let δ (e : ι × ι) := ω e.1 - ω e.2
  let ψ (e : ι × ι) := Φ (-V * δ e)
  let u (e : ι × ι) := (η * δ e + γ) • W
  let a := normalizedCoefficient A P B
  let θ (x : Space d) := theta A P B x / theta A P B 0
  let τ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2)
  let L := Real.exp (-Real.pi / 100)
  let β (k : Indices d) := 2 * Real.pi * η * inner ℝ (dualPoint A k) W
  let I (b : ℝ) := ∫ t in Icc (b - V) (b + V), ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2
  let Bnd := (∫ t : ℝ, Φ t) / (2 * Real.pi * V)
  let Ξ (k : Indices d) (e : ι × ι) := (ψ e : ℂ) *
    additivePhase (inner ℝ (dualPoint A k) (u e))
  have hψ (e : ι × ι) : 0 ≤ ψ e := hΦ _
  have hθnon (x : Space d) : 0 ≤ θ x :=
    div_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le)) hθ.le
  have hsum1 : L * (E.card : ℝ) ≤ ∑ e ∈ F ×ˢ F, ψ e * θ (u e) := by
    calc
      _ = ∑ _e ∈ E, L := by simp [mul_comm L]
      _ ≤ ∑ e ∈ E, ψ e * θ (u e) := by
        apply Finset.sum_le_sum
        intro e he
        have hl : L ≤ θ (u e) := retained_gaussian_lower hA hP hB _ _ (hdefect e he)
        calc
          L ≤ θ (u e) := hl
          _ ≤ ψ e * θ (u e) := by
            exact le_mul_of_one_le_left (hθnon _) (hmajor _ (hgap e he))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hE
        (fun e _ _ => mul_nonneg (hψ e) (hθnon _))
  have hpoint (e : ι × ι) : ψ e * θ (u e) ≤
      (∑ k ∈ K, (a k : ℂ) * Ξ k e).re + ψ e * τ := by
    have h := gaussian_truncation hA hP hB hR K hK (u e)
    have hre := Complex.re_le_norm
      ((θ (u e) : ℂ) - ∑ k ∈ K, (a k : ℂ) * additivePhase (inner ℝ (dualPoint A k) (u e)))
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    have hl : θ (u e) ≤ (∑ k ∈ K, (a k : ℂ) *
        additivePhase (inner ℝ (dualPoint A k) (u e))).re + τ := by
      linarith [hre.trans h]
    have heq : (∑ k ∈ K, (a k : ℂ) * Ξ k e).re =
        ψ e * (∑ k ∈ K, (a k : ℂ) * additivePhase (inner ℝ (dualPoint A k) (u e))).re := by
      have hh : (∑ k ∈ K, (a k : ℂ) * Ξ k e) =
          (ψ e : ℂ) * ∑ k ∈ K, (a k : ℂ) * additivePhase (inner ℝ (dualPoint A k) (u e)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by dsimp only [Ξ]; ring
      rw [hh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [heq, ← mul_add]
    exact mul_le_mul_of_nonneg_left hl (hψ e)
  have hf (k : Indices d) : ‖∑ e ∈ F ×ˢ F, Ξ k e‖ ≤ Bnd * I (β k) := by
    let φ := additivePhase (γ * inner ℝ (dualPoint A k) W)
    have he (e : ι × ι) : Ξ k e = φ * ((ψ e : ℂ) * GapsSpec.phase (β k) (δ e)) := by
      simp only [Ξ, u, real_inner_smul_right, φ, additivePhase, GapsSpec.phase, β]
      rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he, ← Finset.mul_sum, norm_mul, show ‖φ‖ = 1 from norm_additivePhase _, one_mul,
      Finset.sum_product]
    exact majorant_fourier_window F ω Φ hΦ hsupp hV (β k)
  have hmass₀ : (∑ e ∈ F ×ˢ F, ψ e) ≤ Bnd * I 0 := by
    have h := majorant_fourier_window F ω Φ hΦ hsupp hV 0
    simp only [show ∀ w, GapsSpec.phase 0 w = 1 by simp [GapsSpec.phase], mul_one,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
    rw [Finset.sum_product]
    exact (le_abs_self _).trans (by simpa only [ψ, δ, I, Bnd, zero_sub, zero_add] using h)
  calc
    _ ≤ ∑ e ∈ F ×ˢ F, ψ e * θ (u e) := hsum1
    _ ≤ ∑ e ∈ F ×ˢ F, ((∑ k ∈ K, (a k : ℂ) * Ξ k e).re + ψ e * τ) :=
      Finset.sum_le_sum (fun e _ => hpoint e)
    _ = (∑ k ∈ K, (a k : ℂ) * ∑ e ∈ F ×ˢ F, Ξ k e).re +
        (∑ e ∈ F ×ˢ F, ψ e) * τ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      change (∑ e ∈ F ×ˢ F, Complex.reCLM (∑ k ∈ K, (a k : ℂ) * Ξ k e)) =
        Complex.reCLM (∑ k ∈ K, (a k : ℂ) * ∑ e ∈ F ×ˢ F, Ξ k e)
      rw [← map_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ (∑ k ∈ K, a k * (Bnd * I (β k))) + (Bnd * I 0) * τ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_right hmass₀ (by dsimp [τ]; positivity))
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeff k)]
      exact mul_le_mul_of_nonneg_left (hf k) (hcoeff k)
    _ = _ := by
      rw [← show I 0 = ∫ t in Icc (-V) V, ‖∑ j ∈ F, GapsSpec.phase t (ω j)‖ ^ 2 by simp [I]]
      change (∑ k ∈ K, a k * (Bnd * I (β k))) + Bnd * I 0 * τ =
        Bnd * ((∑ k ∈ K, a k * I (β k)) + τ * I 0)
      simp_rw [mul_left_comm (a _) Bnd, ← Finset.mul_sum]
      ring


private theorem norm_det_le_factorial {d : ℕ} (A : Mat d) {L : ℝ} (_hL : 0 ≤ L)
    (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ L) :
    |A.det| ≤ (d.factorial : ℝ) * L ^ d := by
  classical
  have hentry (i j : Fin d) : ‖A i j‖ ≤ L := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have he : A i j = (A.toEuclideanLin (e j)).ofLp i := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, show (e j).ofLp = Pi.single j (1 : ℝ) by
          rw [EuclideanSpace.basisFun_apply]; rfl,
        Matrix.mulVec_single_one, Matrix.col_apply]
    rw [he]
    exact (PiLp.norm_apply_le _ _).trans
      ((A.toEuclideanLin.toContinuousLinearMap.le_of_opNorm_le hA (e j)).trans_eq (by simp))
  rw [← Real.norm_eq_abs, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin d), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤
        ∑ _σ : Equiv.Perm (Fin d), L ^ d := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_units_zsmul, norm_prod, show L ^ d = ∏ _i : Fin d, L by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hentry _ _)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem inv_covolume_le {d : ℕ} {A : Mat d} {L : ℝ} (hL : 0 ≤ L)
    (hi : ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ L) :
    (covolume A)⁻¹ ≤ (d.factorial : ℝ) * L ^ d := by
  have h := norm_det_le_factorial A⁻¹ hL hi
  rwa [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv] at h

private theorem band_eq (T : ℝ) : SpGapsSpec.primeBand T = GramSpec.primeBand T true false := rfl

private theorem prime_mem_pos {T : ℝ} {p : ℕ} (hp : p ∈ SpGapsSpec.primeBand T) :
    (0 : ℝ) < p := by
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  exact_mod_cast h.pos

private theorem prime_twist_eq_phase {p : ℕ} (hp : (0 : ℝ) < p) (t : ℝ) :
    GramSpec.twist p t = GapsSpec.phase t (Real.log p) := by
  rw [GramSpec.twist, GapsSpec.phase, Complex.cpow_def]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [ite_eq_right hp', ← Complex.natCast_log]
  congr 1
  ring

private abbrev positionLabel (n : ℕ) := Fin n × ℕ

private def recordPairs (n : ℕ) : Record n ≃ (positionLabel n × positionLabel n) where
  toFun e := ((e.1, e.2.2.1), (e.2.1, e.2.2.2))
  invFun e := (e.1.1, e.2.1, e.1.2, e.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem record_gap_eq {n : ℕ} {z : Fin n → ℝ} (hz : ∀ v, 0 < z v)
    {N T : ℝ} (e : Record n) (he : e ∈ recordUniverse n T) :
    gap N z e = -N * ((Real.log (z (recordPairs n e).1.1) + Real.log (recordPairs n e).1.2) -
      (Real.log (z (recordPairs n e).2.1) + Real.log (recordPairs n e).2.2)) := by
  rcases e with ⟨v,w,p,q⟩
  have hp : 0 < (p : ℝ) := prime_mem_pos (Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_product.mp he).2).2).1
  have hq : 0 < (q : ℝ) := prime_mem_pos (Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_product.mp he).2).2).2
  change N * Real.log ((q * z w) / (p * z v)) =
    -N * ((Real.log (z v) + Real.log p) - (Real.log (z w) + Real.log q))
  rw [Real.log_div (mul_ne_zero hq.ne' (hz w).ne') (mul_ne_zero hp.ne' (hz v).ne'),
    Real.log_mul hq.ne' (hz w).ne', Real.log_mul hp.ne' (hz v).ne']
  ring

private theorem phase_sum_prime_position {n : ℕ} (T : ℝ) (z : Fin n → ℝ) (t : ℝ) :
    (∑ j ∈ (Finset.univ : Finset (Fin n)) ×ˢ SpGapsSpec.primeBand T,
      GapsSpec.phase t (Real.log (z j.1) + Real.log j.2)) =
      GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t := by
  rw [Finset.sum_product, GapsSpec.positionalSum, GapsSpec.primeSum, ← band_eq, Finset.sum_mul]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [prime_twist_eq_phase (prime_mem_pos hp), expPhase_mul_expPhase]


private def translatedBound (L K a H C N T : ℝ) : Prop :=
  ∀ (n M m : ℕ) (z : Fin n → ℝ) (u b : Fin m → ℝ) (V : ℝ),
    GapsSpec.Positions L K N M z → 1 ≤ V →
    (∀ i, Icc (u i - V) (u i + V) ⊆ Icc (-(N ^ H)) (N ^ H)) →
    (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 →
    (∑ i, b i * ∫ t in Icc (u i - V) (u i + V),
      ‖GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t‖ ^ 2)
      ≤ C * (primeCount T : ℝ) ^ 2 *
        (M * (V + N) * n * Real.log N ^ (-2 * a) +
          GapsSpec.overlap (fun i => Icc (u i - V) (u i + V)) b *
            (n : ℝ) ^ 2 * Real.log N ^ (2 * a))

private theorem eventual_translatedBound (windows : GapsSpec.translatedWindowsStatement)
    {D : ℕ} {Δ L K H : ℝ} (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta)
    (hL : 0 < L) (hK : L ≤ K) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (l : Filter ι) (N T : ι → ℝ),
      Tendsto N l atTop → (∀ᶠ i in l, 0 < T i) →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
      ∀ᶠ i in l, translatedBound L K (SpScaleSpec.A1 D) H C (N i) (T i) := by
  let a : ℝ := SpScaleSpec.A1 D
  have ha : 100 ≤ a := by dsimp [a, SpScaleSpec.A1]; norm_cast; omega
  obtain ⟨C, hC, h⟩ := windows Δ a L K H hΔ hΔ' ha hL hK hH
  obtain ⟨fallback, hf₂, hf₀⟩ := gram_fallback hΔ a
  refine ⟨C, hC, fun l N T hN hT hGram => ?_⟩
  have hg := gram_limit hN hGram
  refine eventual_scale_estimate N T (fun x y => GramSpec.kappa Δ x y * Real.log x ^ (2 * a))
    (translatedBound L K a H C) fallback hf₂ hf₀ ?_ hN (gram_eventually_two hΔ hN hT hg) hg
  intro F hF₂ hF₀
  filter_upwards [h F hF₂ hF₀] with x hx
  intro n M m z u b V hpos hV hbnd hb hsum
  simpa only [primeCount, ← band_eq, neg_mul] using hx true false n M z (fun _ => 1)
    m (fun j => Icc (u j - V) (u j + V)) u b V hpos (fun _ => by simp) hV
    (fun j => ⟨Ioo_subset_Icc_self, Subset.rfl, hbnd j⟩) hb hsum

private theorem translatedBound_with_weights {ι : Type*} [Fintype ι]
    {L K a H C N T : ℝ} (hw : translatedBound L K a H C N T)
    {n M : ℕ} (z : Fin n → ℝ) (u b : ι → ℝ) (V : ℝ)
    (hpos : GapsSpec.Positions L K N M z) (hV : 1 ≤ V) (hlog : 0 ≤ Real.log N)
    (hbnd : ∀ j, Icc (u j - V) (u j + V) ⊆ Icc (-(N ^ H)) (N ^ H))
    (hb : ∀ j, 0 ≤ b j) {O : ℝ} (hO : 0 ≤ O) (hC : 0 < C)
    (hoverlap : ∀ t : ℝ, ∑ j, (Icc (u j - V) (u j + V)).indicator (fun _ => b j) t ≤ O) :
    (∑ j, b j * ∫ t in Icc (u j - V) (u j + V),
      ‖GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t‖ ^ 2)
      ≤ C * (primeCount T : ℝ) ^ 2 * ((∑ j, b j) *
        (M * (V + N) * n * Real.log N ^ (-2 * a)) +
          O * (n : ℝ) ^ 2 * Real.log N ^ (2 * a)) := by
  classical
  let s := ∑ j, b j
  have hs : 0 ≤ s := Finset.sum_nonneg (fun j _ => hb j)
  by_cases hz : s = 0
  · have hb0 (j : ι) : b j = 0 := by
      have hbj : b j ≤ s := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)
      exact (hbj.trans_eq hz).antisymm (hb j)
    simp only [hb0, zero_mul, Finset.sum_const_zero, zero_add]
    positivity
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
  let e := (Fintype.equivFin ι).symm
  have hsum' : ∑ i, b (e i) / s = 1 := by
    rw [← Finset.sum_div, e.sum_comp b, div_self hz]
  let J (i : Fin (Fintype.card ι)) := Icc (u (e i) - V) (u (e i) + V)
  have hov : GapsSpec.overlap J (fun i => b (e i) / s) ≤ O / s := by
    apply ciSup_le
    intro t
    have hpoint (i : Fin (Fintype.card ι)) :
        (J i).indicator (fun _ => b (e i) / s) t =
          ((Icc (u (e i) - V) (u (e i) + V)).indicator (fun _ => b (e i)) t) / s := by
      by_cases ht : t ∈ J i
      · simp only [J] at ht
        rw [indicator_of_mem ht, indicator_of_mem ht]
      · simp only [J] at ht
        rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_div]
    simp_rw [hpoint]
    rw [← Finset.sum_div, e.sum_comp (fun j =>
      (Icc (u j - V) (u j + V)).indicator (fun _ => b j) t)]
    exact div_le_div_of_nonneg_right (hoverlap t) hs
  have h := hw n M (Fintype.card ι) z (u ∘ e) (fun i => b (e i) / s) V hpos hV
    (fun i => hbnd (e i)) (fun i => div_nonneg (hb _) hs) hsum'
  let f (j : ι) := ∫ t in Icc (u j - V) (u j + V),
    ‖GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t‖ ^ 2
  change (∑ i, b (e i) / s * f (e i)) ≤ _ at h
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, e.sum_comp (fun j => b j * f j)] at h
  have h' := (div_le_iff₀ hspos).mp h
  have he : C * (primeCount T : ℝ) ^ 2 *
      (M * (V + N) * n * Real.log N ^ (-2 * a) +
        (O / s) * (n : ℝ) ^ 2 * Real.log N ^ (2 * a)) * s =
      C * (primeCount T : ℝ) ^ 2 * (s * (M * (V + N) * n * Real.log N ^ (-2 * a)) +
        O * (n : ℝ) ^ 2 * Real.log N ^ (2 * a)) := by
    field_simp
  rw [← he]
  apply h'.trans
  apply mul_le_mul_of_nonneg_right _ hs
  gcongr
  exact hov


private theorem gaussian_window_failure_bound {d m n : ℕ} {K N T r c ε U a H C B R Q : ℝ}
    {A P : Mat d} (hA : A.det ≠ 0) (hP : P.PosDef)
    (hw : translatedBound (1 / K) K a H C N T)
    (hC : 0 < C) (hB : 0 < B) (hR : 0 ≤ R) (hQ : 1 ≤ Q) (hU : 0 < U)
    (hε : |ε| = 1) (hlog : 0 ≤ Real.log N) (hV : 1 ≤ N / r)
    (z : Fin n → ℝ) (E : Finset (Record n)) (hE : IsRetainedList K N T r z E)
    (Φ : SchwartzMap ℝ ℝ) (hΦ : ∀ t, 0 ≤ Φ t) (hmajor : ∀ t ∈ Icc (-K) K, 1 ≤ Φ t)
    (hsupp : tsupport (GinvSpec.angularFourier fun t => (Φ t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    (W : Space d) (M : Space d →L[ℝ] Space m) (hM : Q < ‖M‖)
    (latticeIndex : Record n → Indices d)
    (hquad : ∀ x, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    (hdefect : ∀ e ∈ E, ‖P.toEuclideanLin (defect N z c ε U A W latticeIndex e)‖ ≤ B / 10)
    (hheight₀ : N / r ≤ N ^ H)
    (hheight : ∀ ξ : Space d, frequencySize P B ξ ≤ R →
      |-(2 * Real.pi * ε * (N / U) * inner ℝ ξ W)| + N / r ≤ N ^ H)
    (hfail : ¬ ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter A χ ∧ ‖χ‖ ≤ Q ∧
      |inner ℝ χ W| ≤ (1 / Real.pi) * (U / r) ∧
      ∀ e ∈ E, |inner ℝ χ (defect N z c ε U A W latticeIndex e)| ≤ R / 5) :
    let τ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2)
    let cap := (2 * (R * ((d : ℝ) + 1) + B)) ^ d / (covolume A * Q)
    Real.exp (-Real.pi / 100) * (E.card : ℝ) ≤
      ((∫ x : ℝ, Φ x) / (2 * Real.pi * (N / r))) *
        (C * (primeCount T : ℝ) ^ 2 *
          ((1 + τ) * ((⌈K * r⌉₊ : ℕ) * (N / r + N) * n * Real.log N ^ (-2 * a)) +
            (cap + τ) * (n : ℝ) ^ 2 * Real.log N ^ (2 * a))) := by
  classical
  let V := N / r
  let τ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2)
  let cap := (2 * (R * ((d : ℝ) + 1) + B)) ^ d / (covolume A * Q)
  let β (k : Indices d) := -(2 * Real.pi * ε * (N / U) * inner ℝ (dualPoint A k) W)
  let F := (Finset.univ : Finset (Fin n)) ×ˢ SpGapsSpec.primeBand T
  let v (j : positionLabel n) : ℝ := Real.log (z j.1) + Real.log j.2
  let E' := E.map (recordPairs n).toEmbedding
  let e' := (recordPairs n).symm
  let Xi (e : Record n) := defect N z c ε U A W latticeIndex e
  let X : Set (Space d) := Xi '' (↑E : Set (Record n))
  let G := (finite_frequencies hA hP hB hR).toFinset
  have hG (k : Indices d) : k ∈ G ↔ frequencySize P B (dualPoint A k) ≤ R :=
    Set.Finite.mem_toFinset _
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hcovol : 0 < covolume A := abs_pos.mpr hA
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hlist := hE
  obtain ⟨hK, hN', _, _, hr', _, _, hz', _, hsub, hgap⟩ := hlist
  have hN : 0 < N := zero_lt_one.trans hN'
  have hr : 0 < r := zero_lt_one.trans_le hr'
  have hz (j : Fin n) : 0 < z j :=
    (div_pos hN (zero_lt_one.trans_le hK)).trans_le (hz' j).1
  have he (j : positionLabel n × positionLabel n) (hj : j ∈ E') : e' j ∈ E := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hj
    simpa [e'] using he
  have hE' : E' ⊆ F ×ˢ F := by
    intro j hj
    rcases j with ⟨⟨v,p⟩, w,q⟩
    have ht := hsub (he _ hj)
    change (v, w, p, q) ∈ recordUniverse n T at ht
    simp only [F, recordUniverse, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  have hg (j : positionLabel n × positionLabel n) (hj : j ∈ E') :
      gap N z (e' j) = -N * (v j.1 - v j.2) := by
    have hg' := record_gap_eq (N := N) hz (e' j) (hsub (he j hj))
    simpa only [e', Equiv.apply_symm_apply, v] using hg'
  let η := -(ε * (N / U))
  let γ := -(ε * c / U)
  have hdef (j : positionLabel n × positionLabel n) (hj : j ∈ E') :
      (η * (v j.1 - v j.2) + γ) • W - latticePoint A (latticeIndex (e' j)) = Xi (e' j) := by
    dsimp only [Xi, defect, normalizedGap, η, γ]
    rw [hg j hj]
    congr 2
    ring
  have hmass := gaussian_mass_le_windows F v E' hE' Φ hΦ hsupp
    (div_pos hN hr) hR hB hmajor
    (fun j hj => by
      have hm := hgap (e' j) (he j hj)
      rw [hg j hj] at hm
      apply abs_le.mp
      change |-V * (v j.1 - v j.2)| ≤ K
      rw [show -V * (v j.1 - v j.2) = (-N * (v j.1 - v j.2)) / r by dsimp [V]; ring, abs_div,
        abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr hm)
    A P hA hP W η γ (latticeIndex ∘ e')
    (fun j hj => by
      change ‖P.toEuclideanLin ((η * (v j.1 - v j.2) + γ) • W -
        latticePoint A (latticeIndex (e' j)))‖ ≤ B / 10
      rw [hdef j hj]
      exact hdefect _ (he j hj)) G hG
  let b : Option ↥G → ℝ := fun j => j.elim τ (fun k => normalizedCoefficient A P B k)
  let u : Option ↥G → ℝ := fun j => j.elim 0 (fun k => β k)
  obtain ⟨_, hcoeff, hsum, hsum1, _, _⟩ := SpGaussian.normalized d A P B hA hP hB
  have hb (j : Option ↥G) : 0 ≤ b j := by
    cases j with
    | none => exact hτ
    | some k => exact hcoeff k
  have hb1 : (∑ j, b j) ≤ 1 + τ := by
    rw [Fintype.sum_option]
    change τ + (∑ k : ↥G, normalizedCoefficient A P B k) ≤ _
    rw [← Finset.attach_eq_univ, Finset.sum_attach, add_comm τ]
    exact add_le_add_left ((hsum.sum_le_tsum G fun k _ => hcoeff k).trans_eq hsum1) _
  have hO (t : ℝ) :
      (∑ j, (Icc (u j - V) (u j + V)).indicator (fun _ => b j) t) ≤ cap + τ := by
    let Gt := G.filter (fun k => t ∈ Icc (β k - V) (β k + V))
    have hcb := truncated_weight_bound hA hP hB hR hQ M hM hquad Gt
      (fun k hk => (hG _).mp (Finset.mem_filter.mp hk).1)
      (fun j hj k hk hd => by
        have hX (x : Space d) (hx : x ∈ X) : ‖P.toEuclideanLin x‖ ≤ B / 10 := by
          obtain ⟨e, he, rfl⟩ := hx
          exact hdefect e he
        have hfail' : ¬ ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter A χ ∧ ‖χ‖ ≤ Q ∧
            |inner ℝ χ W| ≤ (1 / Real.pi) * (U / r) ∧
            ∀ x ∈ X, |inner ℝ χ x| ≤ R / 5 := by
          rintro ⟨χ, hne, hχ, hq, hww, hx⟩
          exact hfail ⟨χ, hne, hχ, hq, hww, fun e he => hx _ ⟨e, he, rfl⟩⟩
        have hwin (k : Indices d) (hk : k ∈ Gt) : |t - β k| ≤ N / r := by
          have ht := (Finset.mem_filter.mp hk).2
          change β k - V ≤ t ∧ t ≤ β k + V at ht
          change |t - β k| ≤ V
          exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact window_frequency_separation hA hP hB W hU hr hN hε X hX hfail'
          j k ((hG _).mp (Finset.mem_filter.mp hj).1) ((hG _).mp (Finset.mem_filter.mp hk).1)
          (hwin j hj) (hwin k hk) hd)
    rw [Fintype.sum_option]
    change (Icc (0 - V) (0 + V)).indicator (fun _ => τ) t +
      (∑ k : ↥G, (Icc (β k - V) (β k + V)).indicator
        (fun _ => normalizedCoefficient A P B k) t) ≤ _
    rw [← Finset.attach_eq_univ, Finset.sum_attach G (f := fun k =>
      (Icc (β k - V) (β k + V)).indicator (fun _ => normalizedCoefficient A P B k) t)]
    simp only [indicator, ← Finset.sum_filter]
    exact (add_le_add (by split <;> linarith) hcb).trans_eq (add_comm τ cap)
  have hJ (j : Option ↥G) : Icc (u j - V) (u j + V) ⊆ Icc (-(N ^ H)) (N ^ H) := by
    intro t ht
    have hbd : |u j| + V ≤ N ^ H := by
      cases j with
      | none => simpa [u, V] using hheight₀
      | some k => exact hheight _ ((hG _).mp k.2)
    exact ⟨by linarith [ht.1, neg_abs_le (u j)], by linarith [ht.2, le_abs_self (u j)]⟩
  have hupper := translatedBound_with_weights hw z u b V (positions_of_retained hE)
    hV hlog hJ hb (add_nonneg hcap hτ) hC hO
  rw [Fintype.sum_option] at hupper
  change τ * (∫ t in Icc (0 - V) (0 + V), _) +
    (∑ k : ↥G, normalizedCoefficient A P B k * ∫ t in Icc (β k - V) (β k + V), _)
    ≤ _ at hupper
  rw [← Finset.attach_eq_univ, Finset.sum_attach G (f := fun k =>
    normalizedCoefficient A P B k * ∫ t in Icc (β k - V) (β k + V),
      ‖GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t‖ ^ 2),
    zero_sub, zero_add, add_comm] at hupper
  have hβ (k : Indices d) : 2 * Real.pi * η * inner ℝ (dualPoint A k) W = β k := by
    dsimp [η, β]
    ring
  have hcard : E'.card = E.card := Finset.card_map _
  rw [hcard] at hmass
  simp_rw [hβ] at hmass
  simp_rw [show ∀ t, (∑ j ∈ F, GapsSpec.phase t (v j)) =
      GapsSpec.positionalSum z (fun _ => 1) t * GapsSpec.primeSum T true false t
        from phase_sum_prime_position T z] at hmass
  have hΦint : 0 ≤ ∫ x : ℝ, Φ x := integral_nonneg hΦ
  refine hmass.trans (mul_le_mul_of_nonneg_left (hupper.trans ?_) (by positivity))
  gcongr


private theorem window_height {d m : ℕ} {P : Mat d} (hP : P.PosDef)
    {B R R₀ N U r ε H k : ℝ} (hB : 0 < B) (hR : R ≤ R₀ * B)
    (hR₀ : 0 ≤ R₀) (hN : 1 ≤ N) (hH : 0 ≤ H) (hk : 0 ≤ k)
    (hU : 0 < U) (hinv : U⁻¹ ≤ 2 * N ^ k) (hr : 1 ≤ r) (hε : |ε| = 1)
    (hlarge : 8 * Real.pi * R₀ + 1 ≤ N)
    (W : Space d) (M : Space d →L[ℝ] Space m) (hW : ‖W‖ ≤ N ^ H)
    (hM : ‖M‖ ≤ N ^ H)
    (hquad : ∀ x, ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖M x‖ ^ 2)
    (ξ : Space d) (hξ : frequencySize P B ξ ≤ R) :
    |-(2 * Real.pi * ε * (N / U) * inner ℝ ξ W)| + N / r ≤ N ^ (2 * H + k + 2) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hNH := Real.one_le_rpow hN hH
  have hq : ‖P⁻¹.toEuclideanLin ξ‖ ≤ R₀ := by
    apply (mul_le_mul_iff_left₀ hB).mp
    exact (by simpa only [frequencySize, mul_comm] using hξ : _ ≤ R).trans hR
  let x := P⁻¹.toEuclideanLin ξ
  have hnorm : ‖ξ‖ ≤ 2 * N ^ H * R₀ := by
    rw [← matrix_inverse_apply hP.det_pos.ne' ξ]
    have h := gaussian_defect_bound (hquad x) (le_rfl : ‖x‖ + ‖M x‖ ≤ _)
    refine h.trans ?_
    calc
      ‖x‖ + ‖M x‖ ≤ 1 * ‖x‖ + N ^ H * ‖x‖ := by
        rw [one_mul]
        exact add_le_add_right (M.le_of_opNorm_le hM x) _
      _ = (1 + N ^ H) * ‖x‖ := by ring
      _ ≤ 2 * N ^ H * R₀ := mul_le_mul (by linarith) hq (norm_nonneg _) (by positivity)
  have hinner : |inner ℝ ξ W| ≤ (2 * N ^ H * R₀) * N ^ H :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hnorm hW (norm_nonneg _) (by positivity))
  have hnr : N / r ≤ N := div_le_self hN0.le hr
  let q := 2 * H + k + 1
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  calc
    _ = 2 * Real.pi * (N / U) * |inner ℝ ξ W| + N / r := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, hε, mul_one,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos (div_pos hN0 hU)]
    _ ≤ 2 * Real.pi * (N * (2 * N ^ k)) * ((2 * N ^ H * R₀) * N ^ H) + N := by
      rw [div_eq_mul_inv]
      gcongr
    _ = 8 * Real.pi * R₀ * N ^ q + N := by
      dsimp only [q]
      have h2 : N ^ (2 * H) = (N ^ H) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_two]
      rw [Real.rpow_add hN0, Real.rpow_one, Real.rpow_add hN0, h2]
      ring
    _ ≤ (8 * Real.pi * R₀ + 1) * N ^ q := by
      have hpow := Real.self_le_rpow_of_one_le hN hq1
      nlinarith
    _ ≤ N ^ (2 * H + k + 2) := by
      have he : N ^ (2 * H + k + 2) = N * N ^ q := by
        rw [show 2 * H + k + 2 = 1 + q by dsimp [q]; ring, Real.rpow_add hN0, Real.rpow_one]
      rw [he]
      exact mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le _)

private theorem sqrt_log_le {s : ℝ} (hs : 1 ≤ s) : Real.sqrt (Real.log s) ≤ s := by
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hs)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hs)).mp
  rw [Real.sq_sqrt (Real.log_nonneg hs)]
  nlinarith [mul_nonneg (zero_le_one.trans hs) (sub_nonneg.mpr hs)]

private theorem scaled_mass_bound {s N r n K c0 a a0 g P τ cap Kτ Kcap : ℝ}
    (hs : 1 ≤ s) (hN : 0 < N) (hr : 1 ≤ r) (hrS : r ≤ K * s)
    (hn : 0 < n) (hnN : n ≤ K * N) (hK : 1 ≤ K) (hP : 0 < P)
    (hc0 : 0 ≤ c0)
    (hKτ : 0 ≤ Kτ) (hKcap : 0 ≤ Kcap) (hg : 0 ≤ g)
    (hτ' : τ ≤ Kτ * s ^ (-g)) (hcap' : cap ≤ Kcap * s ^ (-g))
    (hgdef : g = a0 + 2 * a + 4) :
    let mass := s ^ (-a0) * n * P ^ 2
    c0 * (r / N) * P ^ 2 * ((1 + τ) *
      ((⌈K * r⌉₊ : ℕ) * (N / r + N) * n * s ^ (-2 * a)) +
      (cap + τ) * n ^ 2 * s ^ (2 * a)) ≤
      mass * (c0 * (2 * (1 + Kτ) * (K + 1) * K ^ 2 * s ^ (a0 + 2 - 2 * a) +
        K ^ 2 * (Kcap + Kτ) * s ^ (-3 : ℝ))) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hτb : τ ≤ Kτ :=
    hτ'.trans (mul_le_of_le_one_right hKτ (Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr hg)))
  have hceil : (⌈K * r⌉₊ : ℝ) ≤ (K + 1) * r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ K * r by positivity)
    nlinarith
  have hV : N / r + N ≤ 2 * N := by linarith [div_le_self hN.le hr]
  have hcapb : cap + τ ≤ (Kcap + Kτ) * s ^ (-g) := by
    rw [add_mul]
    exact add_le_add hcap' hτ'
  have hfirst : (1 + τ) * (↑⌈K * r⌉₊ * (N / r + N) * n * s ^ (-2 * a)) ≤
      (1 + Kτ) * (((K + 1) * r) * (2 * N) * n * s ^ (-2 * a)) := by gcongr
  have hsecond : (cap + τ) * n ^ 2 * s ^ (2 * a) ≤
      ((Kcap + Kτ) * s ^ (-g)) * (n * (K * N)) * s ^ (2 * a) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs0.le _)
    exact mul_le_mul hcapb (by rw [sq]; gcongr) (sq_nonneg _) (by positivity)
  dsimp only
  calc
    _ ≤ c0 * (r / N) * P ^ 2 * ((1 + Kτ) * (((K + 1) * r) * (2 * N) * n * s ^ (-2 * a)) +
      ((Kcap + Kτ) * s ^ (-g)) * (n * (K * N)) * s ^ (2 * a)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = s ^ (-a0) * n * P ^ 2 * (c0 * (2 * (1 + Kτ) * (K + 1) * r ^ 2 * s ^ (a0 - 2 * a) +
        r * K * (Kcap + Kτ) * s ^ (-4 : ℝ))) := by
      have h₁ : s ^ (-a0) * s ^ (a0 - 2 * a) = s ^ (-2 * a) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      have h₂ : s ^ (-g) * s ^ (2 * a) = s ^ (-a0) * s ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, hgdef]; congr 1; ring
      calc
        _ = c0 * P ^ 2 * n * (2 * (1 + Kτ) * (K + 1) * r ^ 2 * s ^ (-2 * a) +
          r * K * (Kcap + Kτ) * (s ^ (-g) * s ^ (2 * a))) := by
          field_simp [hN.ne']
        _ = _ := by rw [← h₁, h₂]; ring
    _ ≤ s ^ (-a0) * n * P ^ 2 * (c0 * (2 * (1 + Kτ) * (K + 1) * (K * s) ^ 2 *
        s ^ (a0 - 2 * a) + (K * s) * K * (Kcap + Kτ) * s ^ (-4 : ℝ))) := by
      gcongr
    _ = _ := by
      have h₁ : s ^ (2 : ℕ) * s ^ (a0 - 2 * a) = s ^ (a0 + 2 - 2 * a) := by
        rw [← Real.rpow_two, ← Real.rpow_add hs0]; congr 1; ring
      have h₂ : s * s ^ (-4 : ℝ) = s ^ (-3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one s]
        rw [← Real.rpow_add hs0]; norm_num
      linear_combination
        (s ^ (-a0) * n * P ^ 2 * c0 * 2 * (1 + Kτ) * (K + 1) * K ^ 2) * h₁ +
        (s ^ (-a0) * n * P ^ 2 * c0 * K ^ 2 * (Kcap + Kτ)) * h₂


private theorem cutoff_cap {d : ℕ} (A : Mat d) {s b C a₀ a R R₀ : ℝ}
    (hA : A.det ≠ 0) (hs : 1 ≤ s) (hb : 1 ≤ b) (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a)
    (hC : 2 * (d : ℝ) + 4 ≤ C) (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) (hRs : R ≤ R₀ * s ^ b)
    (hAi : ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ s ^ b) :
    (2 * (R * ((d : ℝ) + 1) + 10 * s ^ b)) ^ d /
        (covolume A * s ^ (C * (1 + b + a₀ + a))) ≤
      (d.factorial : ℝ) * (2 * (R₀ * ((d : ℝ) + 1) + 10)) ^ d *
        s ^ (-(a₀ + 2 * a + 4)) := by
  have hs0 := zero_lt_one.trans_le hs
  have hcov : 0 < covolume A := abs_pos.mpr hA
  let Qe := C * (1 + b + a₀ + a)
  let G := 2 * (R₀ * ((d : ℝ) + 1) + 10)
  let v := 2 * (R * ((d : ℝ) + 1) + 10 * s ^ b)
  have hu : v ≤ G * s ^ b := by
    calc
      v ≤ 2 * ((R₀ * s ^ b) * ((d : ℝ) + 1) + 10 * s ^ b) := by dsimp only [v]; gcongr
      _ = _ := by dsimp only [G]; ring
  have hd := inv_covolume_le (L := s ^ b) (by positivity) hAi
  have hce : 2 * b * (d : ℝ) - Qe ≤ -(a₀ + 2 * a + 4) := by
    have hm := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 + b + a₀ + a by linarith)
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    dsimp only [Qe]
    nlinarith [mul_nonneg hd0 ha₀, mul_nonneg hd0 ha]
  have hpow : (s ^ b) ^ d * (s ^ b) ^ d * (s ^ Qe)⁻¹ =
      s ^ (2 * b * (d : ℝ) - Qe) := by
    simp_rw [← Real.rpow_mul_natCast hs0.le, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
    congr 1
    ring
  change v ^ d / (covolume A * s ^ Qe) ≤ _
  calc
    _ = v ^ d * (covolume A)⁻¹ * (s ^ Qe)⁻¹ := by ring
    _ ≤ (G * s ^ b) ^ d * ((d.factorial : ℝ) * (s ^ b) ^ d) * (s ^ Qe)⁻¹ := by
      have hv : 0 ≤ v := by dsimp [v]; positivity
      gcongr
    _ = (d.factorial : ℝ) * G ^ d * s ^ (2 * b * (d : ℝ) - Qe) := by
      rw [mul_pow, ← hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hce) (by
      dsimp [G]; positivity)

universe u

set_option maxHeartbeats 1200000 in
/-- The character test conditional on the translated-window estimate. -/
theorem characterTest_conditional (windows : GapsSpec.translatedWindowsStatement) :
    characterTestStatement.{u} := by
  classical
  intro d
  refine ⟨2 * (d : ℝ) + 4, by positivity, ?_⟩
  intro m D Δ b C K H hD hΔ hΔmax hb hC hK hH
  let a₀ : ℝ := SpScaleSpec.a0 D
  let a : ℝ := SpScaleSpec.A1 D
  let k : ℝ := SpScaleSpec.K0 D
  let g := a₀ + 2 * a + 4
  let R₀ := Real.sqrt (2 * g / Real.pi)
  let Qe := C * (1 + b + a₀ + a)
  let J := 2 * H + k + 2
  let Kτ := (2 : ℝ) ^ ((d : ℝ) / 2)
  let Kcap := (d.factorial : ℝ) * (2 * (R₀ * ((d : ℝ) + 1) + 10)) ^ d
  have ha₀ : 0 ≤ a₀ := Nat.cast_nonneg _
  have ha : a = 100 + 10 * a₀ := by
    simp only [a, a₀, SpScaleSpec.A1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have ha' : 0 ≤ a := by linarith
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hg : 0 < g := by dsimp [g]; linarith
  have hR₀ : 0 < R₀ := Real.sqrt_pos.2 (by positivity)
  have hQe : 0 ≤ Qe := by
    have hc' : 0 ≤ C := le_trans (by positivity) hC
    dsimp only [Qe]
    positivity
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hL : 1 / K ≤ K := (div_le_self zero_le_one hK).trans hK
  obtain ⟨L, hLpos, hwin⟩ :=
    eventual_translatedBound windows hΔ hΔmax (one_div_pos.mpr hKp) hL
      (zero_le_one.trans hJ)
  obtain ⟨Φ, hΦ, hmajor, hsupp⟩ := PositionalSquare.bandlimitedMajorant (-K) K
  let c₀ := (∫ x : ℝ, Φ x) / (2 * Real.pi) * L
  have hc₀ : 0 ≤ c₀ := by
    have hi : 0 ≤ ∫ x : ℝ, Φ x := integral_nonneg hΦ
    dsimp [c₀]
    positivity
  refine ⟨1 / Real.pi, R₀ / 5, by positivity, by positivity, ?_⟩
  intro ι l N T r c ε U n z E A W M latticeIndex hN hGram hdata
  have hT : ∀ᶠ i in l, 0 < T i := hdata.mono fun i hi => hi.1.1.2.2.1
  have hS := Real.tendsto_log_atTop.comp hN
  have hrₙ : ∀ᶠ x : ℝ in atTop, K * Real.log x ≤ x :=
    ((Real.isLittleO_log_id_atTop.def (show 0 < K⁻¹ by positivity)).and
      (eventually_ge_atTop 1)).mono fun x ⟨hx, hx1⟩ => by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hx1)] at hx
      exact (le_inv_mul_iff₀ hKp).mp hx
  have hs₁ := (tendsto_rpow_neg_atTop (show 0 < -(a₀ + 2 - 2 * a) by linarith)).comp hS
  have hs₁' : Tendsto (fun i => Real.log (N i) ^ (a₀ + 2 - 2 * a)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using hs₁
  have hs₂ : Tendsto (fun i => Real.log (N i) ^ (-3 : ℝ)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 by norm_num)).comp hS
  let F (s : ℝ) := c₀ * (2 * (1 + Kτ) * (K + 1) * K ^ 2 * s ^ (a₀ + 2 - 2 * a) +
      K ^ 2 * (Kcap + Kτ) * s ^ (-3 : ℝ))
  have hF : Tendsto (fun i => F (Real.log (N i))) l (𝓝 0) := by
    simpa only [F, mul_zero, zero_add] using
      ((hs₁'.const_mul (2 * (1 + Kτ) * (K + 1) * K ^ 2)).add
        (hs₂.const_mul (K ^ 2 * (Kcap + Kτ)))).const_mul c₀
  have hFsmall : ∀ᶠ i in l, F (Real.log (N i)) < Real.exp (-Real.pi / 100) := by
    exact (Metric.tendsto_nhds.mp hF _ (Real.exp_pos _)).mono fun i hi =>
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hi)
  filter_upwards [hdata, hwin l N T hN hT hGram, gram_eventually_two hΔ hN hT (gram_limit hN hGram),
      hS.eventually_ge_atTop 1, hN.eventually hrₙ, hFsmall,
      hN.eventually_ge_atTop (8 * Real.pi * R₀ + 1)] with i hi hwindow hTi hs hrn hsmall hbound
  let s := Real.log (N i)
  let Q := s ^ Qe
  have hs1 : 1 ≤ s := hs
  have hs0 := zero_lt_one.trans_le hs1
  have hq : 1 ≤ Q := Real.one_le_rpow hs1 hQe
  change ‖M i‖ ≤ Q ∨ _
  by_cases hMq : ‖M i‖ ≤ Q
  · exact Or.inl hMq
  right
  by_contra hfail
  obtain ⟨hlist, hselection, hmass, hσ⟩ := hi.1
  rcases hi.2 with ⟨hA, hAop, hAiop, hWbound, hMbound, hdef⟩
  have hretained := hlist
  obtain ⟨_, hNi, _, hn', hr1, hrS, hnN, _⟩ := hretained
  have hN0 := zero_lt_one.trans hNi
  have hr0 := zero_lt_one.trans_le hr1
  have hrN : r i ≤ N i := hrS.trans hrn
  have hn : 0 < (n i : ℝ) := by exact_mod_cast hn'
  have hprime : 0 < (primeCount (T i) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (primeBand_nonempty hTi)
  have hε : |ε i| = 1 := hselection.2.1.elim (fun h => by rw [h, abs_one])
    (fun h => by rw [h, abs_neg, abs_one])
  have hU' : s ^ (-k) / 2 ≤ U i := hselection.2.2.1
  have hU : 0 < U i := (div_pos (Real.rpow_pos_of_pos hs0 _) (by norm_num)).trans_le hU'
  have hsinv : (U i)⁻¹ ≤ 2 * (N i) ^ k := by
    have hsn : s ≤ N i := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
    have hl := inv_anti₀ (show 0 < s ^ (-k) / 2 by positivity) hU'
    rw [Real.rpow_neg hs0.le, inv_div, div_inv_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hsn hk) (by norm_num))
  let B := 10 * s ^ b
  let R := R₀ * Real.sqrt (Real.log s)
  let τ := Kτ * Real.exp (-Real.pi * R ^ 2 / 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRs : R ≤ R₀ * s ^ b :=
    mul_le_mul_of_nonneg_left ((sqrt_log_le hs1).trans (Real.self_le_rpow_of_one_le hs1 hb)) hR₀.le
  have hRB : R ≤ R₀ * B := hRs.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity : 0 ≤ s ^ b) (by norm_num : (1 : ℝ) ≤ 10)) hR₀.le)
  obtain ⟨P, hP, hquad⟩ := gaussian_matrix (M i)
  let cap := (2 * (R * ((d : ℝ) + 1) + B)) ^ d / (covolume (A i) * Q)
  have hcov : 0 < covolume (A i) := abs_pos.mpr hA
  have hτ' : τ = Kτ * s ^ (-g) := by
    dsimp only [τ, R, R₀]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.log_nonneg hs1),
      Real.rpow_def_of_pos hs0]
    congr 2
    field_simp [Real.pi_pos.ne']
  have hcap : cap ≤ Kcap * s ^ (-g) :=
    cutoff_cap (A i) hA hs1 hb ha₀ ha' hC hR hR₀.le hRs hAiop
  have hfail' : ¬ ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter (A i) χ ∧ ‖χ‖ ≤ Q ∧
      |inner ℝ χ (W i)| ≤ 1 / Real.pi * (U i / r i) ∧
      ∀ e ∈ E i, |inner ℝ χ (defect (N i) (z i) (c i) (ε i) (U i)
        (A i) (W i) (latticeIndex i) e)| ≤ R / 5 := by
    rintro ⟨χ, hχ, hdual, hnorm, hχW, hχe⟩
    refine hfail ⟨χ, hχ, hdual, hnorm, hχW, fun e he => ?_⟩
    convert hχe e he using 1
    dsimp [R]
    ring
  have height₀ : N i / r i ≤ (N i) ^ J :=
    (div_le_self hN0.le hr1).trans (Real.self_le_rpow_of_one_le hNi.le hJ)
  have hupper := gaussian_window_failure_bound hA hP hwindow hLpos hB hR hq hU hε
    hs0.le ((le_div_iff₀ hr0).mpr (by simpa using hrN))
    (z i) (E i) hlist Φ hΦ hmajor hsupp (W i) (M i) (lt_of_not_ge hMq)
    (latticeIndex i) hquad
    (fun e he => gaussian_defect_bound (hquad _) (by
      dsimp only [B]
      rw [show 10 * s ^ b / 10 = s ^ b by ring]
      exact hdef e he))
    height₀
    (fun ξ hξ => window_height hP hB hRB hR₀.le hNi.le hH hk hU hsinv hr1 hε
      hbound (W i) (M i) hWbound hMbound hquad ξ hξ) hfail'
  have hscaled := scaled_mass_bound hs1 hN0 hr1 hrS hn
    hnN hK hprime hc₀ (by dsimp [Kτ]; positivity)
    (by dsimp [Kcap]; positivity) hg.le hτ'.le hcap rfl
  let mass := s ^ (-a₀) * (n i : ℝ) * (primeCount (T i) : ℝ) ^ 2
  have hm0 : 0 < mass := by dsimp only [mass]; positivity
  have hlower : Real.exp (-Real.pi / 100) * mass ≤ Real.exp (-Real.pi / 100) * (E i).card :=
    mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le
  have hrhs :
      (∫ x : ℝ, Φ x) / (2 * Real.pi * (N i / r i)) *
        (L * (primeCount (T i) : ℝ) ^ 2) =
      c₀ * (r i / N i) * (primeCount (T i) : ℝ) ^ 2 := by
    dsimp only [c₀]
    field_simp
  dsimp only at hupper
  rw [← mul_assoc, hrhs] at hupper
  have hle : Real.exp (-Real.pi / 100) * mass ≤ mass * F s :=
    hlower.trans (hupper.trans hscaled)
  exact (not_le_of_gt hsmall) ((mul_le_mul_iff_left₀ hm0).mp (by simpa only [mul_comm] using hle))


end

end LocalUniformity.CharacterTest

universe v8_closure_95b037092263dee6_u0
theorem _root_.«LocalUniformity».«CharacterTest».«characterTest» : _root_.«LocalUniformity».«CharacterTestSpec».«characterTestStatement».{v8_closure_95b037092263dee6_u0} :=
  @_root_.«LocalUniformity».«CharacterTest».«characterTest_conditional».{v8_closure_95b037092263dee6_u0} (@_root_.«LocalUniformity».«Gaps».«translatedWindows»)
