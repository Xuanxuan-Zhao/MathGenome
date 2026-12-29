import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RowCharts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AFFINE_PIECES
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
open Set Function Module Submodule
namespace A056
noncomputable section
variable {n k : ℕ}

private theorem select_coords (K : Submodule ℝ (E n)) (d : ℕ) (hd : finrank ℝ K = d) :
    ∃ σ : Fin d ↪ Fin n, ∀ x : K, (∀ i, x.val (σ i) = 0) → x = 0 := by
  classical
  let c : Fin n → Dual ℝ K := fun j =>
    (EuclideanSpace.proj j).toLinearMap.comp K.subtype
  have hb : (span ℝ (range c)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x ∈ ((span ℝ (range c)).dualCoannihilator : Set K) at hx
    rw [coe_dualCoannihilator_span] at hx
    apply (Submodule.mem_bot ℝ).mpr
    apply Subtype.ext
    ext j
    exact hx _ (mem_range_self j)
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq (span ℝ (range c))
  rw [hb, finrank_bot, add_zero, hd] at hdim
  have ex := exists_fun_fin_finrank_span_eq ℝ (range c)
  rw [hdim] at ex
  obtain ⟨b, h, hs, hi⟩ := ex
  choose σ hσ using h
  refine ⟨⟨σ, fun i j e => hi.injective (by rw [← hσ, ← hσ j, e])⟩, ?_⟩
  intro x hx
  apply (Submodule.mem_bot ℝ).mp
  rw [← hb, ← hs]
  change x ∈ ((span ℝ (range b)).dualCoannihilator : Set K)
  rw [coe_dualCoannihilator_span]
  rintro _ ⟨i,rfl⟩
  rw [← hσ]
  exact hx i

private theorem surj_borel :
    MeasurableSet {A : E n →L[ℝ] E k | Surjective A} := by
  have eq : {A : E n →L[ℝ] E k | Surjective A} =
      ContinuousLinearMap.adjoint ⁻¹' {B : E k →L[ℝ] E n | Injective B} := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage]
    refine (LinearMap.range_eq_top (f := A.toLinearMap)).symm.trans ?_
    refine (Submodule.orthogonal_eq_bot_iff (K := A.range)).symm.trans ?_
    rw [ContinuousLinearMap.orthogonal_range]
    exact LinearMap.ker_eq_bot
  rw [eq]
  exact (ContinuousLinearMap.isOpen_injective.preimage
    (ContinuousLinearMap.adjoint.continuous)).measurableSet

private structure Frame (n k : ℕ) where
  A : E n →L[ℝ] E k
  onto : Surjective A
  σ : Fin (n-k) ↪ Fin n
  p : E n →L[ℝ] E (n-k)
  coord : ∀ x j, p x j = x (σ j)
  T : E n ≃L[ℝ] E k × E (n-k)
  act : ∀ x, T x = (A x, p x)

private theorem frame_exists (hk : k ≤ n) (A : E n →L[ℝ] E k) (ha : Surjective A) :
    ∃ i : Frame n k, i.A = A := by
  let K := LinearMap.ker A.toLinearMap
  have dim : finrank ℝ K = n-k := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    unfold K
    omega
  obtain ⟨σ,hs⟩ := select_coords K _ dim
  let p₀ : E n →ₗ[ℝ] E (n-k) :=
    { toFun := fun x => WithLp.toLp 2 (fun j => x (σ j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let p := p₀.toContinuousLinearMap
  let F := (A.prod p).toLinearMap
  have inj : Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hx₁ : A x = 0 := congrArg Prod.fst hx
    have hx₂ : p x = 0 := congrArg Prod.snd hx
    have hz := hs ⟨x,hx₁⟩ (fun j => congrArg (fun y : E (n-k) => y j) hx₂)
    exact congrArg Subtype.val hz
  have dim' : finrank ℝ (E n) = finrank ℝ (E k × E (n-k)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, Nat.add_sub_of_le hk]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim').mp inj
  exact ⟨⟨A, ha, σ, p, fun _ _ => rfl,
    (LinearEquiv.ofBijective F ⟨inj,sur⟩).toContinuousLinearEquiv, fun _ => rfl⟩, rfl⟩

private def Frame.B (i : Frame n k) : E k →L[ℝ] E n :=
  i.T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

private theorem chart_tolerance {L : ℝ} (hL : 1 < L) (i : Frame n k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : E n) (e : E k), ‖e‖ ≤ ε * ‖v‖ →
      L⁻¹ * ‖v‖ ≤ ‖v + i.B e‖ ∧ ‖v + i.B e‖ ≤ L * ‖v‖ := by
  let δ := min (1 - L⁻¹) (L - 1)
  have hd : 0 < δ := lt_min (sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)) (sub_pos.mpr hL)
  have hK : 0 < ‖i.B‖ + 1 := by positivity
  refine ⟨δ / (‖i.B‖ + 1), div_pos hd hK, ?_⟩
  intro v e he
  have h : ‖v + i.B e - v‖ ≤ δ * ‖v‖ := by
    rw [add_sub_cancel_left]
    refine (i.B.le_opNorm e).trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
      he (norm_nonneg e) hK.le).trans ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']
  obtain ⟨lo,hi⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ 1 - L⁻¹ from min_le_left _ _) (norm_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ L - 1 from min_le_right _ _) (norm_nonneg v)
  rw [sub_mul, one_mul] at h₁ h₂
  constructor <;> linarith

private def Frame.chart (i : Frame n k) (f : E n → E k) (x : E n) :=
  x + i.B (f x - i.A x)

private theorem Frame.chart_eq (i : Frame n k) (f : E n → E k) (x : E n) :
    i.T (i.chart f x) = (f x, i.p x) := by
  unfold chart
  rw [map_add, i.act]
  change (i.A x, i.p x) + i.T (i.T.symm (f x - i.A x, 0)) = _
  rw [i.T.apply_symm_apply]
  exact Prod.ext (add_sub_cancel _ _) (add_zero _)

theorem row_charts : RowChartsSpec.row_charts := by
  classical
  intro n k _ hk U f hU hf L hL
  let S := (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Surjective (fderiv ℝ f x)}
  obtain ⟨hm,hd⟩ := borel_derivative hU hf
  have hS : MeasurableSet S := hm.inter (surj_borel.preimage hd)
  choose ε hε control using fun i : Frame n k => chart_tolerance hL i
  have cov : ∀ x ∈ S, ∃ i : Frame n k, ‖fderiv ℝ f x - i.A‖ < ε i / 2 := by
    intro x hx
    obtain ⟨i,hi⟩ := frame_exists hk (fderiv ℝ f x) hx.2
    refine ⟨i, ?_⟩
    rw [hi, sub_self, norm_zero]
    exact half_pos (hε i)
  obtain ⟨P,m,dis,u,est⟩ :=
    affine_pieces hU hf hS inter_subset_left Frame.A ε hε cov
  refine ⟨P,m,dis,u,?_⟩
  intro j hj
  obtain ⟨i,der,sec⟩ := est j hj
  let T := i.T.trans (WithLp.prodContinuousLinearEquiv 2 ℝ (E k) (E (n-k))).symm
  refine ⟨i.σ,i.p,T,i.A,i.chart f,i.coord,?_,i.onto,?_,?_,?_,?_⟩
  · intro x
    change i.A x = (i.T x).1
    rw [i.act]
  · intro x
    apply i.T.injective
    change i.T (i.chart f x) = i.T (i.T.symm (f x, i.p x))
    rw [i.T.apply_symm_apply, i.chart_eq]
  · intro x
    have h := i.chart_eq f x
    rw [i.act] at h
    exact (congrArg Prod.fst h).symm
  · intro x hx
    have hxs : x ∈ S := u ▸ mem_iUnion.mpr ⟨j,hx⟩
    have df : DifferentiableAt ℝ f x := hxs.1.2
    have dh : HasFDerivAt (i.chart f)
        (ContinuousLinearMap.id ℝ (E n) + i.B.comp (fderiv ℝ f x - i.A)) x :=
      (ContinuousLinearMap.id ℝ (E n)).hasFDerivAt.add
        (i.B.hasFDerivAt.comp x (df.hasFDerivAt.sub i.A.hasFDerivAt))
    have bounds : ∀ v, L⁻¹ * ‖v‖ ≤ ‖fderiv ℝ (i.chart f) x v‖ ∧
        ‖fderiv ℝ (i.chart f) x v‖ ≤ L * ‖v‖ := by
      intro v
      rw [dh.fderiv]
      exact control i v ((fderiv ℝ f x - i.A) v)
        (((fderiv ℝ f x - i.A).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (der x hx) (norm_nonneg v)))
    refine ⟨dh.differentiableAt, ?_, bounds⟩
    let D := (fderiv ℝ (i.chart f) x).toLinearMap
    have inj : Injective D := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hv'
      have pos := mul_pos (inv_pos.mpr (zero_lt_one.trans hL)) (norm_pos_iff.mpr hv')
      have hh : 0 < ‖D v‖ := pos.trans_le (bounds v).1
      rw [hv, norm_zero] at hh
      exact lt_irrefl _ hh
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  · intro x hx y hy
    have eq : i.chart f x - i.chart f y =
        x - y + i.B (f x - f y - i.A (x-y)) := by
      unfold Frame.chart
      rw [map_sub i.A, map_sub i.B, map_sub i.B, map_sub i.B, map_sub i.B, map_sub i.B]
      abel
    rw [eq]
    exact control i _ _ (sec x hx y hy)

end
end A056
