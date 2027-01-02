import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CommutantResolvent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Predual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone

noncomputable section
namespace IndexGeometry.AN10.D03
open Star.Spec Modular.Spec TraceClass TraceDual
open ExpandedFA.SpectralMeasure.PolarDecomposition
open scoped InnerProductSpace ComplexConjugate
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ExpandedFA.SpectralMeasure.PolarDecomposition.Spec
open ContinuousLinearMap
set_option maxHeartbeats 800000

private lemma polar_comm (y T : Operator H) (hy : Commute T y)
    (hs : Commute T (star y)) : Commute T (polarFactor y) := by
  have hm : Commute T (modulusValue y) :=
    positiveSqrt_commutes _ _ (hs.mul_right hy)
  have he (x : H) : polarFactor y (modulusValue y x) = y x :=
    congrArg (fun A : Operator H => A x) (polarFactor_comp_modulus y)
  change T.comp (polarFactor y) = (polarFactor y).comp T
  apply ext_of_comp_modulus_eq y
  · ext x
    simp only [comp_apply, he]
    rw [show T (modulusValue y x) = modulusValue y (T x) from
      congrArg (fun A : Operator H => A x) hm.eq, he]
    exact congrArg (fun A : Operator H => A x) hy.eq
  · intro x hx
    have hz : polarFactor y x = 0 := by
      change x ∈ (polarFactor y).ker
      rwa [polarFactor_ker]
    rw [comp_apply, hz, map_zero, comp_apply, eq_comm]
    change T x ∈ (polarFactor y).ker
    rw [polarFactor_ker]
    change y (T x) = 0
    rw [show y (T x) = T (y x) from congrArg (fun A : Operator H => A x) hy.eq.symm,
      show y x = 0 from hx, map_zero]

private lemma adj_polar (y : Operator H) :
    y.adjoint * polarFactor y = modulusValue y := by
  obtain ⟨_,hsq,_⟩ := modulus_properties ℂ H H y
  apply ext_of_comp_modulus_eq y
  · change (y.adjoint * polarFactor y) * modulusValue y = modulusValue y * modulusValue y
    rw [mul_assoc, show polarFactor y * modulusValue y = y from polarFactor_comp_modulus y]
    exact hsq.symm
  · intro x hx
    have hz : polarFactor y x = 0 := by
      change x ∈ (polarFactor y).ker
      rwa [polarFactor_ker]
    change y.adjoint (polarFactor y x) = modulusValue y x
    rw [hz, map_zero, eq_comm]
    change x ∈ (modulusValue y).ker
    rwa [modulus_ker]

private lemma polar_norm (y : Operator H) : ‖polarFactor y‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  simp only [polarFactor, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _

private def test (Ω : H) (l : ℂ) (x y : Operator H) :=
  ⟪Ω, x (y Ω)⟫_ℂ + l * ⟪Ω, y (x Ω)⟫_ℂ

private lemma angle_bound (l : ℂ) (hl : ‖l‖ = 1) (hp : 0 < 1 + l.re) (p q : ℝ) :
    p*q ≤ (‖1 + conj l‖ / (1 + l.re)) * ‖(p : ℂ)^2 + l * (q : ℂ)^2‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, ← norm_mul]
  apply le_trans _ (Complex.re_le_norm _)
  have h : l.re*l.re + l.im*l.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hl, one_pow]
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im]
  have h' : 0 ≤ p*p + q*q - p*q := by nlinarith [sq_nonneg (p-q), sq_nonneg p, sq_nonneg q]
  linarith only [mul_nonneg h' hp.le, congrArg (fun r : ℝ => r*q*q) h]

private lemma estimate (Ω : H) (l : ℂ) (hl : ‖l‖ = 1) (hp : 0 < 1 + l.re)
    (y b : Operator H) (hy : Commute b y) (hs : Commute b (star y)) :
    ‖⟪Ω, y (b Ω)⟫_ℂ‖ ≤ ‖b‖ * (‖1 + conj l‖ / (1 + l.re)) *
      ‖test Ω l (star (polarFactor y)) y‖ := by
  let U := polarFactor y
  let R := positiveSqrtValue (modulusValue y)
  obtain ⟨hm,_,_⟩ := modulus_properties ℂ H H y
  obtain ⟨hr,hsq⟩ := positiveSqrt_properties _ hm
  have hb : Commute b R := positiveSqrt_commutes _ _ (positiveSqrt_commutes _ _ (hs.mul_right hy))
  have hm' (x : H) : R (R x) = modulusValue y x :=
    congrArg (fun A : Operator H => A x) hsq
  have he (x : H) : U (R (R x)) = y x := by
    rw [hm']
    exact congrArg (fun A : Operator H => A x) (polarFactor_comp_modulus y)
  have h1 : ⟪Ω, U.adjoint (y Ω)⟫_ℂ = (‖R Ω‖ : ℂ)^2 := by
    rw [adjoint_inner_right, ← adjoint_inner_left y,
      show y.adjoint (U Ω) = modulusValue y Ω from
        congrArg (fun A : Operator H => A Ω) (adj_polar y),
      ← hm', hr.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]
    rfl
  have h2 (x : H) : ⟪Ω, y x⟫_ℂ = ⟪R (U.adjoint Ω), R x⟫_ℂ := by
    rw [hr.inner_left_eq_inner_right, adjoint_inner_left, he]
  unfold test
  rw [star_eq_adjoint]
  change _ ≤ _ * ‖⟪Ω, U.adjoint (y Ω)⟫_ℂ + l * ⟪Ω, y (U.adjoint Ω)⟫_ℂ‖
  rw [h1, h2, h2, inner_self_eq_norm_sq_to_K, mul_assoc,
    show R (b Ω) = b (R Ω) from congrArg (fun A : Operator H => A Ω) hb.eq.symm]
  apply le_trans (norm_inner_le_norm _ _)
  apply le_trans (mul_le_mul_of_nonneg_left (b.le_opNorm _) (norm_nonneg _))
  rw [mul_left_comm, mul_comm ‖(R (U.adjoint Ω))‖]
  exact mul_le_mul_of_nonneg_left (angle_bound l hl hp _ _) (norm_nonneg _)

private lemma factor {V Q : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : V →ₗ[ℂ] Q) (g : V →ₗ[ℂ] ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, ‖g y‖ ≤ c * ‖F y‖) :
    ∃ G : Q →L[ℂ] ℂ, ∀ y, G (F y) = g y := by
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have he (q : F.range) : F (s q) = q.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs q)
  let f := (g.comp s).mkContinuous c (fun q => by
    change ‖g (s q)‖ ≤ _
    have hh := h (s q)
    rw [he] at hh
    exact hh)
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq F.range f
  refine ⟨G,fun y => ?_⟩
  refine (hG (F.rangeRestrict y)).trans ?_
  change g (s (F.rangeRestrict y)) = g y
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  apply (h _).trans
  rw [map_sub, he, show (F.rangeRestrict y).val = F y from rfl, sub_self, norm_zero, mul_zero]

private lemma solve (M : StarSubalgebra ℂ (Operator H)) (hM : C05.Spec.isVonNeumann H M)
    (Ω : H) (l : ℂ) (hl : ‖l‖ = 1) (hp : 0 < 1 + l.re)
    (b : Operator H) (hb : b ∈ Set.centralizer (M : Set (Operator H))) :
    ∃ x : M, ∀ y : M, test Ω l x.val y.val = ⟪Ω, y.val (b Ω)⟫_ℂ := by
  obtain ⟨N,_,_,_,_,⟨D,J,hd,hj,_,_⟩,_⟩ := C05.concretePredual H M hM
  let f (y : M) := N.mkQ (theta (y.val Ω) Ω + l • theta Ω (y.val.adjoint Ω))
  have hd' (x : M) (s : S₁ H) : D x (N.mkQ s) = pairing x.val s := hd x s
  have hf (x y : M) : D x (f y) = test Ω l x.val y.val := by
    unfold f test
    rw [hd', map_add, map_smul, pairing_theta, pairing_theta, adjoint_inner_left, smul_eq_mul]
  have extq (q r : S₁ H ⧸ N) (h : ∀ x, D x q = D x r) : q = r := by
    apply J.injective
    ext x
    rw [hj, hj, h]
  let F : M →ₗ[ℂ] (S₁ H ⧸ N) :=
    { toFun := f
      map_add' := by
        intro y z
        apply extq
        intro x
        rw [map_add, hf, hf, hf]
        change test Ω l x.val (y.val + z.val) = _
        simp only [test, add_apply, map_add, inner_add_right, mul_add]
        ring
      map_smul' := by
        intro c y
        apply extq
        intro x
        rw [map_smul, hf, hf, RingHom.id_apply]
        change test Ω l x.val (c • y.val) = _
        simp only [test, smul_apply, map_smul, inner_smul_right, smul_eq_mul]
        ring }
  let g : M →ₗ[ℂ] ℂ :=
    { toFun := fun y => ⟪Ω, y.val (b Ω)⟫_ℂ
      map_add' := fun y z => inner_add_right _ _ _
      map_smul' := fun c y => inner_smul_right _ _ _ }
  let c := ‖b‖ * (‖1 + conj l‖ / (1 + l.re))
  have hc : 0 ≤ c := by unfold c; positivity
  have bound (y : M) : ‖g y‖ ≤ c * ‖F y‖ := by
    have hu : polarFactor y.val ∈ (M : Set (Operator H)) := by
      rw [(C05.isVonNeumann_iff_bicommutant H M).mp hM, Set.mem_centralizer_iff]
      intro T hT
      exact (polar_comm y.val T (Set.mem_centralizer_iff.mp hT _ y.property).symm
        (Set.mem_centralizer_iff.mp hT _ (star_mem y.property)).symm).eq
    let x : M := ⟨star (polarFactor y.val), star_mem hu⟩
    apply le_trans (estimate Ω l hl hp y.val b (Set.mem_centralizer_iff.mp hb _ y.property).symm
      (Set.mem_centralizer_iff.mp hb _ (star_mem y.property)).symm)
    apply mul_le_mul_of_nonneg_left _ hc
    change ‖test Ω l x.val y.val‖ ≤ ‖f y‖
    rw [← hf]
    apply (D x).le_opNorm _ |>.trans
    rw [D.norm_map]
    apply mul_le_of_le_one_left (norm_nonneg _)
    change ‖star (polarFactor y.val)‖ ≤ 1
    rw [norm_star]
    exact polar_norm _
  obtain ⟨G,hG⟩ := factor F g c hc bound
  obtain ⟨x,rfl⟩ := D.surjective G
  exact ⟨x,fun y => (hf x y).symm.trans (hG y)⟩

theorem commutantResolvent : IndexGeometry.AN10.D03.Spec.commutantResolvent.{u} := by
  intro H _ _ _ M Ω h θ h₁ h₂ b hb
  let l := Complex.exp (Complex.I * θ)
  have hl : ‖l‖ = 1 := by
    unfold l
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hp : 0 < 1 + l.re := by
    have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl
      (abs_lt.mpr ⟨h₁,h₂⟩)
    rw [Real.cos_abs, Real.cos_pi] at ht
    unfold l
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    linarith
  obtain ⟨x,hx⟩ := solve M h.1 Ω l hl hp b hb
  refine ⟨x, (star x.val) Ω, subset_closure ⟨x,rfl⟩, ?_⟩
  intro q hq
  change ⟪(star x.val) Ω, q.2⟫_ℂ = ⟪q.1, b Ω - l • x.val Ω⟫_ℂ
  refine closure_minimal (s := S₀ H M Ω)
    (t := {p : H × H | ⟪(star x.val) Ω, p.2⟫_ℂ = ⟪p.1, b Ω - l • x.val Ω⟫_ℂ})
    ?_ (isClosed_eq (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)) hq
  rintro _ ⟨z,rfl⟩
  change ⟪(star x.val) Ω, (star z.val) Ω⟫_ℂ = ⟪z.val Ω, b Ω - l • x.val Ω⟫_ℂ
  have hz := hx (star z)
  change test Ω l x.val (star z.val) = ⟪Ω, (star z.val) (b Ω)⟫_ℂ at hz
  unfold test at hz
  rw [star_eq_adjoint, adjoint_inner_right, adjoint_inner_right] at hz
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_inner_left, inner_sub_right,
    inner_smul_right, eq_sub_iff_add_eq]
  exact hz

end IndexGeometry.AN10.D03
