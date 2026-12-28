import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Dilation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.UnitaryExtension

namespace FourVolumeAnalysis.AN09
open scoped InnerProductSpace
noncomputable section
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private abbrev Seq₂ (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ => E) 2
variable {E : Type*} [NormedAddCommGroup E]

private def dropHead (d : Seq₂ E) : Seq₂ E :=
  ⟨fun n => d (n+1), (memℓp_gen_iff (by simp)).2
    ((summable_nat_add_iff 1).2 (d.2.summable (by simp)))⟩

private def prepend (a : E) (d : Seq₂ E) : Seq₂ E :=
  ⟨fun n => Nat.casesOn (motive := fun _ => E) n a d, by
    apply (memℓp_gen_iff (by simp)).2
    apply (summable_nat_add_iff 1).1
    exact d.2.summable (by simp)⟩

private lemma splitNorm (d : Seq₂ E) : ‖d‖^2 = ‖d 0‖^2 + ‖dropHead d‖^2 := by
  have h (x : Seq₂ E) : ‖x‖^2 = ∑' n, ‖x n‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by simp) x
  rw [h, h]
  have hs : Summable fun n => ‖d n‖^2 := by simpa using d.2.summable (by simp)
  exact hs.tsum_eq_zero_add

variable (V : K →ₗᵢ[ℂ] K)

private lemma coord_ext {x y : ExtensionSpace V}
    (h : x.fst = y.fst) (g : ∀ n : ℕ, x.snd n = y.snd n) : x = y :=
  (WithLp.equiv 2 _).injective (Prod.ext h (lp.ext (funext g)))

private def inc : K →ₗᵢ[ℂ] ExtensionSpace V where
  toFun k := WithLp.toLp 2 (k, 0)
  map_add' x y := by apply coord_ext V <;> simp
  map_smul' c x := by apply coord_ext V <;> simp
  norm_map' k := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

private def step : ExtensionSpace V →ₗᵢ[ℂ] ExtensionSpace V where
  toFun x := WithLp.toLp 2 (V x.fst + (x.snd 0 : K), dropHead x.snd)
  map_add' x y := by
    apply coord_ext V
    · simp [add_add_add_comm]
    · intro n; rfl
  map_smul' c x := by
    apply coord_ext V
    · simp [smul_add]
    · intro n; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, splitNorm x.snd]
    change ‖V x.fst + (x.snd 0 : K)‖^2 + ‖dropHead x.snd‖^2 = _
    have ho : inner ℂ (V x.fst) (x.snd 0 : K) = 0 :=
      (V.range.mem_orthogonal _).mp (x.snd 0).property _ ⟨_, rfl⟩
    simp only [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
      V.norm_map, Submodule.norm_coe, add_assoc]

variable [CompleteSpace K]

private lemma onto : Function.Surjective (step V) := by
  let _ : CompleteSpace V.range :=
    V.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  intro x
  have hx : x.fst ∈ V.range ⊔ V.rangeᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨_, ⟨k, rfl⟩, a, ha, he⟩ := Submodule.mem_sup.mp hx
  exact ⟨WithLp.toLp 2 (k, prepend (⟨a, ha⟩ : V.rangeᗮ) x.snd),
    coord_ext V he (fun _ => rfl)⟩

omit [CompleteSpace K] in
private lemma total {s : Set K} (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (x : K) (h : ∀ y ∈ s, inner ℂ y x = 0) : x = 0 := by
  have hx : x ∈ (Submodule.span ℂ s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ a b => rw [inner_add_left, a, b, add_zero]
    | smul c y _ a => rw [inner_smul_left, a, mul_zero]
  rwa [← Submodule.orthogonal_closure, hs, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hx

private def unitaryStep : ExtensionSpace V ≃ₗᵢ[ℂ] ExtensionSpace V :=
  LinearIsometryEquiv.ofSurjective (step V) (onto V)

private lemma forward (k : K) (n : ℕ) :
    (unitaryStep V ^ n) (inc V k) = inc V ((V ^ n) k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change unitaryStep V ((unitaryStep V ^ n) (inc V k)) = _
    rw [ih]
    apply coord_ext V
    · change V ((V ^ n) k) + (0 : K) = V ((V ^ n) k)
      rw [add_zero]
    · intro t; rfl

private lemma zero_of_shift (P : ExtensionSpace V → Prop)
    (stable : ∀ x, P x → P (unitaryStep V x))
    (first : ∀ x, P x → x.fst = 0) (x : ExtensionSpace V) (hx : P x) : x = 0 := by
  apply coord_ext V (first x hx)
  intro n
  induction n generalizing x with
  | zero =>
    have h := first _ (stable x hx)
    change V x.fst + (x.snd 0 : K) = 0 at h
    rw [first _ hx, map_zero, zero_add] at h
    exact Subtype.ext h
  | succ n ih => exact ih _ (stable x hx)

omit [CompleteSpace K] in
private lemma shift_inner (U : K ≃ₗᵢ[ℂ] K) (x y : K) (n : ℤ) :
    inner ℂ ((U ^ n) y) (U x) = inner ℂ ((U ^ (n-1)) y) x := by
  have e : U ^ n = U * U ^ (n-1) := by
    calc
      _ = U ^ (1 + (n-1)) := by rw [show 1 + (n-1) = n by omega]
      _ = _ := by rw [zpow_add, zpow_one]
  rw [e]
  exact U.inner_map_map _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma minimal (j : H →ₗᵢ[ℂ] K)
    (hs : (Submodule.span ℂ {y : K | ∃ (n : ℕ) (h : H), (V ^ n) (j h) = y}).topologicalClosure = ⊤) :
    (Submodule.span ℂ {y : ExtensionSpace V | ∃ (n : ℤ) (h : H),
      (unitaryStep V ^ n) (inc V (j h)) = y}).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices h : (Submodule.span ℂ {y : ExtensionSpace V | ∃ (n : ℤ) (h : H),
      (unitaryStep V ^ n) (inc V (j h)) = y})ᗮ = ⊥ by
    rw [h, Submodule.bot_orthogonal_eq_top]
  apply eq_bot_iff.mpr
  intro x hx
  apply zero_of_shift V (fun z => ∀ (n : ℤ) (h : H),
    inner ℂ ((unitaryStep V ^ n) (inc V (j h))) z = 0) _ _ x
  · exact fun n h => (Submodule.mem_orthogonal _ _).mp hx _
      (Submodule.subset_span ⟨n, h, rfl⟩)
  · intro z hz n h
    rw [shift_inner]
    exact hz _ _
  · intro z hz
    apply total hs
    rintro _ ⟨n, h, rfl⟩
    have a := hz n h
    rw [zpow_natCast, forward, WithLp.prod_inner_apply] at a
    change inner ℂ ((V ^ n) (j h)) z.fst + inner ℂ 0 z.snd = 0 at a
    simpa using a

theorem unitaryExtension {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (V : K →ₗᵢ[ℂ] K)
    (_hT : ‖T‖ ≤ 1) (hV : MinimalIsometricPowerDilation T j V) :
    ∃ (i : K →ₗᵢ[ℂ] ExtensionSpace V) (U : ExtensionSpace V ≃ₗᵢ[ℂ] ExtensionSpace V),
      (∀ k, i k = WithLp.toLp 2 (k, 0)) ∧
      (∀ x, (U x).fst = V x.fst + (x.snd 0 : K)) ∧
      (∀ x (n : ℕ), (U x).snd n = x.snd (n+1)) ∧
      MinimalUnitaryPowerDilation T (i.comp j) U := by
  obtain ⟨hc, hs⟩ := hV
  refine ⟨inc V, unitaryStep V, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    ?_, minimal V j hs⟩
  intro n h
  apply ext_inner_right ℂ
  intro k
  rw [← hc n h, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ ((unitaryStep V ^ n) (inc V (j h))) (inc V (j k)) = _
  rw [forward, (inc V).inner_map_map]
  rfl

end
end FourVolumeAnalysis.AN09
