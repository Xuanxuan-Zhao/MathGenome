import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Components
import MathGenome.Internal.LinearPDE.P201.Elliptic.NonsymmetricResolvent
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet

/-! All constructions and helpers below serve R057-P2-01-059. -/
noncomputable section
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic.Nonsymmetric
open scoped ENNReal Matrix.Norms.Elementwise ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace NotesR057.P201.U059
variable {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
  (hA : MemLp A ∞ (domainMeasure Ω))

include hA in
private theorem coeff :
    P201Specs.Nonsymmetric.Bounded Ω (P201Specs.Nonsymmetric.complexify
      (A, 0, 0, 0)) :=
  bounded_complexify ⟨hA, MemLp.zero, MemLp.zero, MemLp.zero⟩

include hA in
theorem B_bounded :
    ∃ T : Vℂ Ω →L[ℂ] Vℂ Ω →L⋆[ℂ] ℂ, ∀ u v, T u v = B Ω A u v :=
  ⟨principalForm Ω _ (coeff Ω A hA), principal_apply Ω _ (coeff Ω A hA)⟩

include hA in
theorem B_integrable (u v : Vℂ Ω) (i j : Fin (m+1)) :
    Integrable (fun x => complexMatrix A x i j * hFirstDerivative u.val j x *
      conj (hFirstDerivative v.val i x)) (domainMeasure Ω) :=
  principal_summand_integrable Ω _ (coeff Ω A hA) u v i j

private theorem B_real (u v : Vℝ Ω) :
    B Ω A (ofRealV Ω u) (ofRealV Ω v) = ((ellipticEnergyForm Ω A u.val v.val : ℝ) : ℂ) := by
  unfold B Specs.NotesR057.P201.U059.B ellipticEnergyForm P201Specs.ellipticEnergyForm
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ofRealV_first_ae Ω u, ofRealV_first_ae Ω v] with x hu hv
  simp only [hu, hv, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial,
    Complex.star_def, Complex.conj_ofReal]

include hA in
theorem B_split (u v : Vℂ Ω) :
    let R := fun x y : Vℝ Ω => ellipticEnergyForm Ω A x.val y.val
    B Ω A u v =
      ((R (reV Ω u) (reV Ω v) + R (imV Ω u) (imV Ω v) : ℝ) : ℂ) +
      Complex.I * ((R (imV Ω u) (reV Ω v) - R (reV Ω u) (imV Ω v) : ℝ) : ℂ) := by
  obtain ⟨T, hT⟩ := B_bounded Ω A hA
  have hr (x y : Vℝ Ω) := (hT (ofRealV Ω x) (ofRealV Ω y)).trans (B_real Ω A x y)
  dsimp only
  rw [← hT]
  conv_lhs => rw [reconstructV Ω u, reconstructV Ω v]
  simp only [pairV, Specs.NotesR057.P201.U059.pairV, map_add, map_smul,
    add_apply, smul_apply, map_smulₛₗ,
    Complex.conj_I, smul_eq_mul, hr, Complex.ofReal_add, Complex.ofReal_sub]
  ring_nf
  simp only [Complex.I_sq]
  <;> ring

include hA in
private theorem real_sym (hs : Symmetric Ω A) (x y : Vℝ Ω) :
    ellipticEnergyForm Ω A x.val y.val = ellipticEnergyForm Ω A y.val x.val := by
  rw [← Dirichlet.form_apply Ω A hA, ← Dirichlet.form_apply Ω A hA]
  exact Dirichlet.form_symmetric Ω A hA hs _ _

include hA in
theorem B_hermitian (hs : Symmetric Ω A) (u v : Vℂ Ω) :
    conj (B Ω A u v) = B Ω A v u := by
  rw [B_split Ω A hA, B_split Ω A hA]
  dsimp only
  rw [real_sym Ω A hA hs (reV Ω u) (reV Ω v),
    real_sym Ω A hA hs (imV Ω u) (imV Ω v),
    real_sym Ω A hA hs (imV Ω u) (reV Ω v),
    real_sym Ω A hA hs (reV Ω u) (imV Ω v)]
  simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

include hA in
theorem B_diagonal (hs : Symmetric Ω A) (u : Vℂ Ω) :
    B Ω A u u = ((ellipticEnergyForm Ω A (reV Ω u).val (reV Ω u).val +
      ellipticEnergyForm Ω A (imV Ω u).val (imV Ω u).val : ℝ) : ℂ) := by
  rw [B_split Ω A hA]
  dsimp only
  rw [real_sym Ω A hA hs (imV Ω u) (reV Ω u), sub_self, Complex.ofReal_zero,
    mul_zero, add_zero]

theorem B_coercive (hb : Bornology.IsBounded (Ω : Set (Space (m+1)))) :
    ∃ C : ℝ, 0 < C ∧ (∀ u : Vℝ Ω, ‖u‖ ≤ C * ‖hGradient u.val‖) ∧
      ∀ A : MatrixField (m+1), MemLp A ∞ (domainMeasure Ω) →
      ∀ κ : ℝ, 0 < κ → Elliptic Ω A κ →
      0 < κ / C ^ 2 ∧ ∀ u, (κ / C ^ 2) * ‖u‖ ^ 2 ≤ (B Ω A u u).re := by
  obtain ⟨C, hc, hgrad, h⟩ := Dirichlet.form_bridge (Nat.succ_pos m) Ω hb
  refine ⟨C, hc, hgrad, ?_⟩
  intro A hA κ hk he
  obtain ⟨T, ht, _, hlo⟩ := h A hA
  refine ⟨by positivity, ?_⟩
  intro u
  rw [norm_sq_V Ω u, mul_add, B_split Ω A hA]
  dsimp only
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  unfold ellipticEnergyForm
  rw [← ht, ← ht]
  exact add_le_add (hlo κ hk he _) (hlo κ hk he _)

/- The type copy separates the two norm instances. -/
private def EnergyCopy (V : Type) := V

private theorem hilbert_of_bounds {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (T : V →L[ℂ] V →L⋆[ℂ] ℂ)
    (hs : ∀ u v, conj (T u v) = T v u)
    (c : ℝ) (hc : 0 < c) (hl : ∀ x, c * ‖x‖ ^ 2 ≤ (T x x).re) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (e : V ≃L[ℂ] E), ∀ u v, inner ℂ (e v) (e u) = T u v := by
  letI : AddCommGroup (EnergyCopy V) := inferInstanceAs (AddCommGroup V)
  letI : Module ℂ (EnergyCopy V) := inferInstanceAs (Module ℂ V)
  let j : EnergyCopy V ≃ₗ[ℂ] V :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let core : InnerProductSpace.Core ℂ (EnergyCopy V) :=
    { inner := fun x y => T (j y) (j x)
      conj_inner_symm := fun x y => hs (j x) (j y)
      re_inner_nonneg := fun x => le_trans (mul_nonneg hc.le (sq_nonneg _)) (hl (j x))
      add_left := by
        intro x y z
        rw [map_add, map_add]
      smul_left := by
        intro x y r
        rw [map_smul, map_smulₛₗ]
        rfl
      definite := by
        intro x hx
        change T (j x) (j x) = 0 at hx
        apply j.injective
        rw [map_zero]
        by_contra hn
        have hp := lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hn))) (hl (j x))
        rw [hx, Complex.zero_re] at hp
        exact lt_irrefl _ hp }
  letI : NormedAddCommGroup (EnergyCopy V) :=
    letI : InnerProductSpace.Core ℂ (EnergyCopy V) := core
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (EnergyCopy V) := InnerProductSpace.ofCore { core with }
  have hn (x : EnergyCopy V) : ‖x‖ ^ 2 = (T (j x) (j x)).re :=
    @norm_sq_eq_re_inner ℂ _ _ _ _ x
  let e := j.toContinuousLinearEquivOfBounds (Real.sqrt c)⁻¹ (Real.sqrt ‖T‖)
    (by
      intro x
      have h : Real.sqrt c * ‖j x‖ ≤ ‖x‖ := by
        apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
        rw [mul_pow, Real.sq_sqrt hc.le, hn]
        exact hl _
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by rwa [mul_comm]))
    (by
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hn, LinearEquiv.apply_symm_apply, mul_pow, Real.sq_sqrt (norm_nonneg T),
        sq, ← mul_assoc]
      exact (Complex.re_le_norm _).trans (T.le_opNorm₂ x x))
  let u : EnergyCopy V ≃ᵤ V :=
    { toEquiv := e.toLinearEquiv.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact ⟨EnergyCopy V, inferInstance, inferInstance, u.completeSpace_iff.mpr inferInstance,
    e.symm, fun _ _ => rfl⟩

theorem B_hilbert (hb : Bornology.IsBounded (Ω : Set (Space (m+1))))
    (A : MatrixField (m+1)) (ha : MemLp A ∞ (domainMeasure Ω)) (hs : Symmetric Ω A)
    (κ : ℝ) (hk : 0 < κ) (he : Elliptic Ω A κ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (e : Vℂ Ω ≃L[ℂ] E), ∀ u v, inner ℂ (e v) (e u) = B Ω A u v := by
  obtain ⟨C, _, _, h⟩ := B_coercive Ω hb
  obtain ⟨hc, hl⟩ := h A ha κ hk he
  obtain ⟨T, hT⟩ := B_bounded Ω A ha
  have ht : ∀ u v, conj (T u v) = T v u := by
    intro u v
    rw [hT, hT, B_hermitian Ω A ha hs]
  obtain ⟨E, g, i, d, e, hi⟩ := hilbert_of_bounds T ht _ hc
    (fun x => by rw [hT]; exact hl x)
  exact ⟨E, g, i, d, e, fun u v => (hi u v).trans (hT u v)⟩

end NotesR057.P201.U059
