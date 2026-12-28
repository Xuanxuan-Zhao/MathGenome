import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Dilation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_05

namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem defectPositive (T : H →L[ℂ] H) (h : ‖T‖ ≤ 1) :
    (1 - T.adjoint * T).IsPositive := by
  apply nonneg_iff_isPositive.mp
  change 0 ≤ 1 - star T * T
  rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg T)]
  exact (norm_mul_le _ _).trans (by rw [norm_star]; exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by rwa [one_mul]))

private theorem energy (T D : H →L[ℂ] H) (hd : D.IsPositive)
    (hs : D ^ 2 = 1 - T.adjoint * T) (x : H) :
    ‖T x‖ ^ 2 + ‖D x‖ ^ 2 = ‖x‖ ^ 2 := by
  have he : D.adjoint * D = 1 - T.adjoint * T := by
    rw [show D.adjoint = D from hd.isSelfAdjoint.star_eq, ← sq, hs]
  have hi := congrArg (fun A : H →L[ℂ] H => ⟪A x, x⟫_ℂ) he
  change ⟪D.adjoint (D x), x⟫_ℂ = ⟪x - T.adjoint (T x), x⟫_ℂ at hi
  rw [inner_sub_left, adjoint_inner_left, adjoint_inner_left] at hi
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), hi, map_sub, add_sub_cancel]

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
local notation "Seq₂" => lp (fun _ : ℕ => L) 2
local notation "Space₂" => WithLp 2 (H × Seq₂)

private def prepend₂ (a : L) (f : Seq₂) : Seq₂ :=
  ⟨fun n => Nat.casesOn n a (fun i => f i), by
    apply memℓp_gen
    apply (summable_nat_add_iff 1).mp
    exact (lp.hasSum_norm (by norm_num) f).summable⟩

omit [InnerProductSpace ℂ L] [CompleteSpace L] in
private theorem prepend_norm (a : L) (f : Seq₂) :
    ‖prepend₂ a f‖ ^ 2 = ‖f‖ ^ 2 + ‖a‖ ^ 2 := by
  have h (g : Seq₂) : HasSum (fun n => ‖g n‖ ^ 2) (‖g‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num) g
  apply (h (prepend₂ a f)).unique
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one, show prepend₂ a f 0 = a from rfl, add_sub_cancel_right]
  exact h f

private def embed₂ : H →ₗᵢ[ℂ] Space₂ where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext rfl (zero_add (0 : Seq₂)).symm)
  map_smul' c x := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c : c • (0 : Seq₂) = 0).symm)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

private def shift₂ (T : H →L[ℂ] H) (d : H →ₗ[ℂ] L)
    (he : ∀ x, ‖T x‖ ^ 2 + ‖d x‖ ^ 2 = ‖x‖ ^ 2) : Space₂ →ₗᵢ[ℂ] Space₂ where
  toFun x := WithLp.toLp 2 (T x.fst, prepend₂ (d x.fst) x.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (map_add T _ _) (lp.ext (funext fun n => ?_))
    cases n with
    | zero => exact map_add d _ _
    | succ => rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (map_smul T _ _) (lp.ext (funext fun n => ?_))
    cases n with
    | zero => exact map_smul d _ _
    | succ => rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2 x]
    change ‖T x.fst‖ ^ 2 + ‖prepend₂ (d x.fst) x.snd‖ ^ 2 = _
    rw [prepend_norm]
    rw [add_comm (‖x.snd‖ ^ 2), ← add_assoc, he]

private theorem shift_minimal (T : H →L[ℂ] H) (d : H →ₗ[ℂ] L)
    (he : ∀ x, ‖T x‖ ^ 2 + ‖d x‖ ^ 2 = ‖x‖ ^ 2)
    (hd : ∀ a : L, (∀ x, ⟪d x, a⟫_ℂ = 0) → a = 0) :
    MinimalIsometricPowerDilationValue T embed₂ (shift₂ T d he) := by
  let V := shift₂ T d he
  let j : H →ₗᵢ[ℂ] Space₂ := embed₂
  have hf (n : ℕ) (x : H) : ((V ^ n) (j x)).fst = (T ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' T]
      exact congrArg T ih
  constructor
  · intro n x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left]
    change ⟪(V ^ n) (j x), WithLp.toLp 2 (y, (0 : Seq₂))⟫_ℂ = _
    simp [WithLp.prod_inner_apply, hf]
  let e (n : ℕ) (x : H) : Space₂ :=
    WithLp.toLp 2 (0, lp.single (E := fun _ : ℕ => L) 2 n (d x))
  have h0 (x : H) : V (j x) - j (T x) = e 0 x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (sub_self (T x)) ?_
    change prepend₂ (d x) (0 : Seq₂) - 0 = lp.single 2 0 (d x)
    rw [sub_zero]
    apply lp.ext
    funext i
    cases i with
    | zero => simp [lp.single_apply, prepend₂]
    | succ i => simp [lp.single_apply, prepend₂]
  have hs (n : ℕ) (x : H) : V (e n x) = e (n+1) x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (map_zero T) ?_
    change prepend₂ (d 0) (lp.single 2 n (d x)) = lp.single 2 (n+1) (d x)
    apply lp.ext
    funext i
    cases i with
    | zero => simp [lp.single_apply, prepend₂]
    | succ i =>
      by_cases hi : i = n
      · subst i; simp [lp.single_apply, prepend₂]
      · simp [lp.single_apply, prepend₂, hi, Pi.single_eq_of_ne]
  have horbit (n : ℕ) (x : H) :
      (V ^ (n+1)) (j x) - (V ^ n) (j (T x)) = e n x := by
    induction n with
    | zero => simpa using h0 x
    | succ n ih =>
      rw [pow_succ' V (n+1), pow_succ' V n]
      rw [pow_succ' V n] at ih
      exact (map_sub V _ _).symm.trans ((congrArg V ih).trans (hs n x))
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro z hz
  have ho (n : ℕ) (x : H) : ⟪(V ^ n) (j x), z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨n, x, rfl⟩)
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ (lp.ext (funext fun n => ?_))
  · have h : ⟪WithLp.toLp 2 (z.fst, (0 : Seq₂)), z⟫_ℂ = 0 := ho 0 z.fst
    change z.fst = 0
    simpa [WithLp.prod_inner_apply] using h
  · apply hd
    intro x
    have h : ⟪e n x, z⟫_ℂ = 0 := by
      rw [← horbit, inner_sub_left, ho, ho, sub_zero]
    simpa [e, WithLp.prod_inner_apply, lp.inner_single_left] using h

theorem defectSpaceDilation : Specs.FourVolumeAnalysis.AN09.defectSpaceDilation := by
  intro H _ _ _ T hT D L K
  obtain ⟨hp, hs, _⟩ := positiveSquareRoot _ (defectPositive T hT)
  let d : H →ₗ[ℂ] L := D.toLinearMap.codRestrict L fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  have he : ∀ x, ‖T x‖ ^ 2 + ‖d x‖ ^ 2 = ‖x‖ ^ 2 := energy T D hp hs
  refine ⟨hp, hs, embed₂, shift₂ T d he, fun _ => rfl,
    fun _ => ⟨rfl, rfl, fun _ => rfl⟩, shift_minimal T d he ?_⟩
  intro a ha
  have h : (a : H) ∈ Lᗮ := by
    unfold L
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    exact ha x
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal L _).mp h _ a.property))

end
end FourVolumeAnalysis.AN09
