import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaussian
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PoissonSummation
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFixedMaximal
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Algebra.Module.ZLattice.Covolume

namespace LocalUniformity.SpGaussian

open SpGaussianSpec
open scoped FourierTransform RealInnerProductSpace
open MeasureTheory (Measure volume)
open ExpandedFA.Fourier ExpandedFA.PartIV.PoissonSummation

noncomputable section

/-- Every full lattice has the matrix presentation used in the Gaussian formulas,
with the same covolume as its Lebesgue fundamental domain. -/
theorem latticePresentation {d : ℕ} (L : Submodule ℤ (Space d))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A : Mat d, A.det ≠ 0 ∧
      Set.range (latticePoint A) = (L : Set (Space d)) ∧
      covolume A = ZLattice.covolume L volume := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let z : Module.Basis (Fin d) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ,
        finrank_euclideanSpace]))
  let v := z.ofZLatticeBasis ℝ L
  let e := o.toBasis.equiv v (Equiv.refl _)
  let A := o.toBasis.toMatrix v
  have he : o.toBasis.constr ℕ v = e.toLinearMap := by
    apply o.toBasis.ext
    intro i
    rw [Module.Basis.constr_basis]
    exact (o.toBasis.equiv_apply i v (Equiv.refl _)).symm
  have hA : A = LinearMap.toMatrix o.toBasis o.toBasis e.toLinearMap := by
    change o.toBasis.toMatrix v = _
    rw [Module.Basis.toMatrix_eq_toMatrix_constr, he]
  have hlin : A.toEuclideanLin = e.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, hA]
    exact (Matrix.toLin o.toBasis o.toBasis).apply_symm_apply _
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hA, LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' e).ne_zero
  · have hmap : Submodule.map (e.restrictScalars ℤ).toLinearMap
        (Submodule.span ℤ (Set.range o.toBasis)) = L := by
      rw [ZSpan.map, show o.toBasis.map e = v by simp [e, Module.Basis.map_equiv]]
      exact z.ofZLatticeBasis_span ℝ
    rw [← hmap]
    ext x
    change (∃ n : Indices d, latticePoint A n = x) ↔
      ∃ y ∈ Submodule.span ℤ (Set.range o.toBasis), e y = x
    have hy (y : Space d) :
        y ∈ Submodule.span ℤ (Set.range o.toBasis) ↔ ∃ n : Indices d, integerVector n = y := by
      rw [o.toBasis.mem_span_iff_repr_mem ℤ y]
      simp only [Set.mem_range, show ∀ i, o.toBasis.repr y i = y.ofLp i by
        intro i
        exact EuclideanSpace.basisFun_repr (Fin d) ℝ y i]
      constructor
      · intro h
        choose n hn using h
        refine ⟨n, WithLp.ofLp_injective 2 (funext hn)⟩
      · rintro ⟨n, rfl⟩ i
        exact ⟨n i, rfl⟩
    simp only [hy]
    constructor
    · rintro ⟨n, hn⟩
      rw [latticePoint, hlin] at hn
      exact ⟨integerVector n, ⟨n, rfl⟩, hn⟩
    · rintro ⟨y, ⟨n, rfl⟩, hn⟩
      exact ⟨n, by rw [latticePoint, hlin]; exact hn⟩
  · rw [ZLattice.covolume_eq_det_mul_measureReal L volume z o.toBasis,
      MeasureTheory.measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      MeasureTheory.measureReal_def, OrthonormalBasis.coe_toBasis, o.volume_parallelepiped,
      ENNReal.toReal_one, mul_one, Module.Basis.det_apply]
    have hv : (v : Fin d → Space d) = Subtype.val ∘ z :=
      funext (z.ofZLatticeBasis_apply ℝ L)
    exact congrArg (fun w => |(o.toBasis.toMatrix w).det|) hv

private lemma integerVector_injective {d : ℕ} : Function.Injective (@integerVector d) := by
  intro n m h
  funext i
  exact Int.cast_injective (congrArg (fun x : Space d => x.ofLp i) h)

theorem dualCoordinates : dualCoordinatesStatement := by
  intro d A hA ξ
  let E := matrixEquiv A hA
  let F := E.symm.toLinearMap.adjoint
  have hF (x : Space d) : F x = A⁻¹.transpose.toEuclideanLin x :=
    matrixEquiv_inverse_adjoint A hA x
  have hp (x y : Space d) : inner ℝ (F x) (E y) = inner ℝ x y := by
    rw [real_inner_comm, show inner ℝ (E y) (F x) = inner ℝ (E.symm (E y)) x
      from LinearMap.adjoint_inner_right E.symm.toLinearMap _ _,
      E.symm_apply_apply, real_inner_comm]
  have hFi : Function.Injective F := by
    intro y z h
    apply (matrixEquiv A⁻¹.transpose (by simpa using inv_ne_zero hA)).injective
    simpa only [matrixEquiv_apply, matrixAction, ← hF] using h
  constructor
  · intro h
    have hcoord (i : Fin d) : ∃ m : ℤ, (E.toLinearMap.adjoint ξ).ofLp i = (m : ℝ) := by
      obtain ⟨m, hm⟩ := h (Pi.single i 1)
      refine ⟨m, ?_⟩
      rw [← hm]
      have hsingle : integerVector (Pi.single i 1) = EuclideanSpace.single i 1 := by
        apply (WithLp.ofLp_injective 2)
        funext j
        by_cases hij : j = i <;> simp [integerVector, Pi.single_apply, hij]
      calc
        _ = inner ℝ (integerVector (Pi.single i 1)) (E.toLinearMap.adjoint ξ) := by
          rw [hsingle, EuclideanSpace.inner_single_left]
          simp
        _ = inner ℝ (E (integerVector (Pi.single i 1))) ξ :=
          LinearMap.adjoint_inner_right E.toLinearMap _ _
        _ = _ := real_inner_comm ξ _
    choose n hn using hcoord
    have hvec : integerVector n = E.toLinearMap.adjoint ξ := by
      apply (WithLp.ofLp_injective 2)
      funext i
      exact (hn i).symm
    have hinv : F (E.toLinearMap.adjoint ξ) = ξ := by
      change (E.symm.toLinearMap.adjoint ∘ₗ E.toLinearMap.adjoint) ξ = ξ
      rw [← LinearMap.adjoint_comp]
      simp
    have heq : dualPoint A n = ξ := by
      change A⁻¹.transpose.toEuclideanLin (integerVector n) = ξ
      rwa [← hF, hvec]
    refine ⟨n, heq, ?_⟩
    intro m hm
    apply integerVector_injective
    apply hFi
    simpa only [hF, dualPoint, latticePoint] using hm.trans heq.symm
  · rintro ⟨n, hn, -⟩ m
    rw [← hn]
    change ∃ k : ℤ, inner ℝ (A⁻¹.transpose.toEuclideanLin (integerVector n))
      (E (integerVector m)) = (k : ℝ)
    rw [← hF, hp]
    refine ⟨∑ i, m i * n i, ?_⟩
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, integerVector]

private lemma radial_fourier {d : ℕ} {b : ℝ} (hb : 0 < b) (w : Space d) :
    𝓕 (fun v : Space d => (Real.exp (-(Real.pi / b ^ 2) * ‖v‖ ^ 2) : ℂ)) w =
      ((b ^ d : ℝ) : ℂ) * (Real.exp (-Real.pi * (b * ‖w‖) ^ 2) : ℂ) := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hc : 0 < Real.pi / b ^ 2 := div_pos Real.pi_pos hb2
  have h := fourier_gaussian_innerProductSpace
    (b := ((Real.pi / b ^ 2 : ℝ) : ℂ)) (by rwa [Complex.ofReal_re]) w
  have hpow : (b ^ 2 : ℝ) ^ ((d : ℝ) / 2) = b ^ d := by
    rw [Real.rpow_div_two_eq_sqrt _ hb2.le, Real.sqrt_sq hb.le, Real.rpow_natCast]
  have harg : -Real.pi ^ 2 * ‖w‖ ^ 2 / (Real.pi / b ^ 2) =
      -Real.pi * (b * ‖w‖) ^ 2 := by
    field_simp [Real.pi_ne_zero, hb.ne']
  have hbase : Real.pi / (Real.pi / b ^ 2) = b ^ 2 := by
    field_simp [Real.pi_ne_zero, hb.ne']
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, finrank_euclideanSpace,
    Fintype.card_fin] at h
  rw [h, harg, hbase, ← Complex.ofReal_natCast,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow hb2.le, hpow]

private lemma fourier_translate {d : ℕ} (f : Space d → ℂ) (x w : Space d) :
    𝓕 (fun y => f (y + x)) w = 𝓕 f w * additivePhase (inner ℝ w x) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure (Space d)) (innerₗ (Space d)) f x) w
  change 𝓕 (fun y => f (y + x)) w = Real.fourierChar (inner ℝ x w) • 𝓕 f w at h
  rw [h, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm,
    real_inner_comm x w]
  rfl

theorem expansion : expansionStatement := by
  intro d A D b hA hD hb x
  have hDpos := hD.det_pos
  have hDs := (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).eq
  let U := matrixEquiv D hDpos.ne'
  have hc : 0 < Real.pi / b ^ 2 := by positivity
  obtain ⟨g, hg⟩ :=
    ExpandedFA.PartIV.HardyFixedMaximal.exists_scaled_gaussian_schwartz (𝕜 := ℂ) d _ hc
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U.toContinuousLinearEquiv g
  let fx := SchwartzMap.compCLMOfAntilipschitz ℂ
    (show (fun y : Space d => y + x).HasTemperateGrowth by fun_prop)
    (IsometryEquiv.addRight x).isometry.antilipschitzWith f
  have hf (y : Space d) : f y = (gaussian D b y : ℂ) := by
    change g (D.toEuclideanLin y) = _
    rw [hg]
    unfold ExpandedFA.PartIV.HardyFixedMaximalSpec.gaussian gaussian
    congr 2
    ring
  have hfx (y : Space d) : fx y = (gaussian D b (x + y) : ℂ) := by
    change f (y + x) = _
    rw [hf, add_comm y x]
  have hFour (w : Space d) : schwartzFourier fx w =
      ((b ^ d / D.det : ℝ) : ℂ) *
        (Real.exp (-Real.pi * frequencySize D b w ^ 2) : ℂ) *
        additivePhase (inner ℝ w x) := by
    change 𝓕 (fun y => f (y + x)) w = _
    rw [fourier_translate]
    have hr := ExpandedFA.PartIV.FourierChange.fourier_comp_linearEquiv U g w
    change 𝓕 (f : Space d → ℂ) w = _ at hr
    rw [hr, matrixEquiv_det, abs_of_pos hDpos, matrixEquiv_inverse_adjoint,
      Matrix.transpose_nonsing_inv, hDs]
    have hg' : (g : Space d → ℂ) =
        fun v => (Real.exp (-(Real.pi / b ^ 2) * ‖v‖ ^ 2) : ℂ) := funext hg
    rw [hg', radial_fourier hb]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv]
    unfold frequencySize matrixAction
    ring
  have hp := lattice_formula d fx A hA
  have hleft (n : Indices d) : fx (matrixAction A (integerPoint n)) =
      (gaussian D b (x + latticePoint A n) : ℂ) := hfx _
  have hright (n : Indices d) :
      (|A.det|⁻¹ : ℝ) • schwartzFourier fx (matrixAction A⁻¹.transpose (integerPoint n)) =
      (coefficient A D b n : ℂ) * additivePhase (inner ℝ (dualPoint A n) x) := by
    rw [hFour]
    change _ = ((b ^ d / (|A.det| * D.det) *
      Real.exp (-Real.pi * frequencySize D b (dualPoint A n) ^ 2) : ℝ) : ℂ) * _
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    change _ * (_ * (Real.exp (-Real.pi * frequencySize D b (dualPoint A n) ^ 2) : ℂ) * _) = _
    simp only [div_eq_mul_inv, mul_inv_rev, matrixAction, integerPoint, dualPoint,
      latticePoint, integerVector]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hleft, gaussian, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hp.1
  · have hnorm (n : Indices d) :
        |A.det|⁻¹ * ‖schwartzFourier fx (matrixAction A⁻¹.transpose (integerPoint n))‖ =
          ‖(coefficient A D b n : ℂ) * additivePhase (inner ℝ (dualPoint A n) x)‖ := by
      rw [← hright, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
    simpa only [hnorm] using hp.2.1.mul_left |A.det|⁻¹
  · unfold theta
    rw [Complex.ofReal_tsum]
    simp_rw [← hleft]
    rw [hp.2.2, ← tsum_const_smul'' _]
    exact tsum_congr hright


private lemma latticePoint_neg {d : ℕ} (A : Mat d) (n : Indices d) :
    latticePoint A (-n) = -latticePoint A n := by
  have hn : integerVector (-n) = -integerVector n := by
    apply (WithLp.ofLp_injective 2)
    funext i
    simp [integerVector]
  simp only [latticePoint, hn, map_neg]

private lemma gaussian_pair {d : ℕ} (D : Mat d) (b : ℝ) (x v : Space d) :
    gaussian D b x * gaussian D b v ≤
      (gaussian D b (x + v) + gaussian D b (x - v)) / 2 := by
  let t := -Real.pi * (2 * inner ℝ (D.toEuclideanLin x) (D.toEuclideanLin v)) / b ^ 2
  have hp : gaussian D b (x + v) = gaussian D b x * gaussian D b v * Real.exp t := by
    unfold gaussian
    rw [map_add, norm_add_sq_real, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hm : gaussian D b (x - v) = gaussian D b x * gaussian D b v * Real.exp (-t) := by
    unfold gaussian
    rw [map_sub, norm_sub_sq_real, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have h : 2 ≤ Real.exp t + Real.exp (-t) := by
    linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  rw [hp, hm, ← mul_add, mul_div_assoc]
  exact le_mul_of_one_le_right (by unfold gaussian; positivity) (by linarith)

theorem lowerBound : lowerBoundStatement := by
  intro d A D b hA hD hb x
  have s0 := (expansion d A D b hA hD hb 0).1
  simp only [zero_add] at s0
  have sx := (expansion d A D b hA hD hb x).1
  have sm : Summable (fun n : Indices d => gaussian D b (x + latticePoint A (-n))) :=
    (Equiv.neg (Indices d)).summable_iff.mpr sx
  have hm := (Equiv.neg (Indices d)).tsum_eq (fun n => gaussian D b (x + latticePoint A n))
  have h := (s0.mul_left (gaussian D b x)).tsum_le_tsum
    (g := fun n : Indices d =>
      (gaussian D b (x + latticePoint A n) + gaussian D b (x + latticePoint A (-n))) / 2)
    (fun n => by simpa only [latticePoint_neg, ← sub_eq_add_neg] using
      gaussian_pair D b x (latticePoint A n))
    ((sx.add sm).div_const 2)
  rw [tsum_mul_left, tsum_div_const, sx.tsum_add sm] at h
  change (∑' n : Indices d, gaussian D b (x + latticePoint A (-n))) = theta A D b x at hm
  rw [hm] at h
  simpa only [theta, zero_add, add_self_div_two] using h

private lemma coefficient_nonneg {d : ℕ} {A D : Mat d} {b : ℝ}
    (hD : D.PosDef) (hb : 0 < b) (n : Indices d) : 0 ≤ coefficient A D b n := by
  have hd := hD.det_pos
  unfold coefficient covolume
  positivity

private lemma coefficient_sum {d : ℕ} {A D : Mat d} {b : ℝ}
    (hA : A.det ≠ 0) (hD : D.PosDef) (hb : 0 < b) :
    Summable (coefficient A D b) ∧ (∑' n, coefficient A D b n) = theta A D b 0 := by
  obtain ⟨_, hs, he⟩ := expansion d A D b hA hD hb 0
  simp only [inner_zero_right, additivePhase, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one] at hs he
  have h := Complex.ofReal_injective ((Complex.ofReal_tsum (coefficient A D b)).trans he.symm)
  exact ⟨by simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (coefficient_nonneg hD hb _)] using hs, h⟩

theorem normalized : normalizedStatement := by
  intro d A D b hA hD hb
  obtain ⟨hc, hcs⟩ := coefficient_sum hA hD hb
  have hs := (expansion d A D b hA hD hb 0).1
  have hθ : 0 < theta A D b 0 := by
    have h0 := hs.le_tsum (0 : Indices d) (fun n _ => (Real.exp_pos _).le)
    exact (Real.exp_pos _).trans_le h0
  have hn (n : Indices d) : 0 ≤ normalizedCoefficient A D b n :=
    div_nonneg (coefficient_nonneg hD hb n) hθ.le
  refine ⟨hθ, hn, hc.div_const _, ?_, ?_, ?_⟩
  · unfold normalizedCoefficient
    rw [tsum_div_const, hcs, div_self hθ.ne']
  · intro x
    have hx := (expansion d A D b hA hD hb x).2.2
    simp only [normalizedCoefficient, Complex.ofReal_div, div_mul_eq_mul_div]
    rw [tsum_div_const, hx]
  · intro R hR
    -- The smaller spatial width halves the frequency exponent.
    let s : ℝ := Real.sqrt 2
    let b' := b / s
    let K : ℝ := s ^ d
    let E := Real.exp (-Real.pi * R ^ 2 / 2)
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs1 : 1 ≤ s := by nlinarith
    have hb' : 0 < b' := div_pos hb hs0
    have hb'le : b' ≤ b := (div_le_iff₀ hs0).mpr (le_mul_of_one_le_right hb.le hs1)
    obtain ⟨hc', hcs'⟩ := coefficient_sum hA hD hb'
    have hmono : theta A D b' 0 ≤ theta A D b 0 := by
      unfold theta
      apply Summable.tsum_le_tsum _ (expansion d A D b' hA hD hb' 0).1 hs
      intro n
      unfold gaussian
      apply Real.exp_le_exp.mpr
      simp only [neg_mul, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    have htail (n : Indices d) :
        (if R < frequencySize D b (dualPoint A n) then normalizedCoefficient A D b n else 0)
          ≤ E * K / theta A D b 0 * coefficient A D b' n := by
      have hK : 0 ≤ K := by positivity
      have hE : 0 ≤ E := (Real.exp_pos _).le
      split_ifs with h
      · let r := frequencySize D b (dualPoint A n)
        have hr : R ≤ r := h.le
        have hrsq : R ^ 2 ≤ r ^ 2 := by gcongr
        have hr' : frequencySize D b' (dualPoint A n) ^ 2 = r ^ 2 / 2 := by
          unfold frequencySize r b'
          rw [div_mul_eq_mul_div, div_pow, hs2]
          rfl
        have hk : K * (b' ^ d / (covolume A * D.det)) =
            b ^ d / (covolume A * D.det) := by
          dsimp [K, b']
          rw [div_pow]
          have hsPow : s ^ d ≠ 0 := pow_ne_zero _ hs0.ne'
          rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (s ^ d) (b ^ d),
            mul_div_cancel_right₀ _ hsPow]
        have he : Real.exp (-Real.pi * r ^ 2) ≤
            E * Real.exp (-Real.pi * (r ^ 2 / 2)) := by
          dsimp [E]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hrsq)]
        have hpref : 0 ≤ b ^ d / (covolume A * D.det) := by
          have hd := hD.det_pos
          unfold covolume
          positivity
        unfold normalizedCoefficient coefficient
        rw [hr']
        rw [show E * K / theta A D b 0 * (b' ^ d / (covolume A * D.det) *
            Real.exp (-Real.pi * (r ^ 2 / 2))) =
            (E * K * (b' ^ d / (covolume A * D.det) *
              Real.exp (-Real.pi * (r ^ 2 / 2)))) / theta A D b 0 by ring]
        apply div_le_div_of_nonneg_right _ hθ.le
        calc
          b ^ d / (covolume A * D.det) * Real.exp (-Real.pi * r ^ 2) ≤
              (b ^ d / (covolume A * D.det)) * (E * Real.exp (-Real.pi * (r ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left he hpref
          _ = E * K * (b' ^ d / (covolume A * D.det) *
                Real.exp (-Real.pi * (r ^ 2 / 2))) := by rw [← hk]; ring
      · exact mul_nonneg (div_nonneg (mul_nonneg hE hK) hθ.le) (coefficient_nonneg hD hb' n)
    have hss := hc'.mul_left (E * K / theta A D b 0)
    have hmain := (Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [hn])
      htail hss).tsum_le_tsum htail hss
    rw [tsum_mul_left, hcs'] at hmain
    refine hmain.trans ?_
    have hkpow : K = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), Real.rpow_natCast]
    rw [← hkpow, mul_comm K]
    exact (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ E * K / theta A D b 0)).trans
      (by rw [div_mul_cancel₀ _ hθ.ne'])

end
end LocalUniformity.SpGaussian
