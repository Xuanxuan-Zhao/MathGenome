import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR_DEFINITION
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace JointExpansions.AN13.Periodic
open Polynomial
open scoped ComplexConjugate

theorem complexTrig_finrank (n : ℕ) :
    Module.finrank ℂ (complexTrigDegree n) = 2 * n + 1 := by
  have hi : LinearIndependent ℂ mode :=
    LinearIndependent.of_comp (ContinuousMap.toLp (E := ℂ) 2 haar ℂ).toLinearMap
      (orthonormal_fourier (T := 2 * Real.pi)).linearIndependent
  unfold complexTrigDegree
  rw [Set.image_eq_range, finrank_span_eq_card (b := fun x : Set.Icc (-(n : ℤ)) (n : ℤ) => mode x) (hi.comp _ Subtype.val_injective)]
  rw [Fintype.card_Icc, Int.card_Icc]
  omega

private lemma mode_pow (m : ℕ) (x : Circle) :
    mode 1 x ^ m = mode m x := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, mode, fourier_zero]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, mode, fourier_add]

private lemma shifted (n : ℕ) {f : C(Circle, ℂ)} (hf : f ∈ complexTrigDegree n) :
    ∃ p : ℂ[X], p.natDegree ≤ 2 * n ∧
      ∀ x : Circle, p.eval (mode 1 x) = mode n x * f x := by
  unfold complexTrigDegree at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, ⟨hl, hu⟩, rfl⟩ := hg
    refine ⟨X ^ ((n : ℤ) + k).toNat, by rw [natDegree_X_pow]; omega, fun x => ?_⟩
    rw [eval_pow, eval_X, mode_pow, Int.toNat_of_nonneg (by omega), mode, fourier_add]
  | zero => exact ⟨0, by simp, by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨p, hp, ep⟩ := hg
    obtain ⟨q, hq, eq⟩ := hh
    exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun x => by
      rw [eval_add, ep, eq, ContinuousMap.add_apply, mul_add]⟩
  | smul a g _ hg =>
    obtain ⟨p, hp, ep⟩ := hg
    exact ⟨a • p, (natDegree_smul_le a p).trans hp, fun x => by
      rw [eval_smul, ep, ContinuousMap.smul_apply, mul_smul_comm]⟩

theorem complexTrig_zeros (n : ℕ) (v : complexTrigDegree n) (hv : v ≠ 0) :
    {x : Circle | v.val x = 0}.encard ≤ ↑(2 * n) := by
  classical
  obtain ⟨p, hp, ep⟩ := shifted n v.property
  have hn : p ≠ 0 := by
    intro he
    apply hv
    apply Subtype.ext
    ext x
    have hz := ep x
    rw [he, eval_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (show mode n x ≠ 0 from
      _root_.Circle.coe_ne_zero _)
  have hi : Function.Injective (mode 1) := by
    intro x y e
    change fourier 1 x = fourier 1 y at e
    rw [fourier_one, fourier_one] at e
    exact AddCircle.injective_toCircle (by positivity) (Subtype.ext e)
  rw [← hi.encard_image]
  calc
    _ ≤ (↑p.roots.toFinset : Set ℂ).encard := by
      apply Set.encard_mono
      rintro _ ⟨x, hx, rfl⟩
      change v.val x = 0 at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hn, IsRoot, ep, hx, mul_zero]
    _ ≤ _ := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr (p.roots.toFinset_card_le.trans ((card_roots' p).trans hp))

lemma lift_realTrig (n : ℕ) {f : C(Circle, ℝ)} (hf : f ∈ realTrigDegree n) :
    ∃ g : complexTrigDegree n, ∀ x, g.val x = ↑(f x) := by
  have hm (k : ℤ) (h : -(n : ℤ) ≤ k ∧ k ≤ n) : mode k ∈ complexTrigDegree n :=
    Submodule.subset_span ⟨k, h, rfl⟩
  unfold realTrigDegree at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | (⟨k, ⟨hl, hu⟩, rfl⟩ | ⟨k, ⟨hl, hu⟩, rfl⟩)
    · exact ⟨⟨_, hm 0 (by omega)⟩, fun x => by
        change fourier 0 x = ((1 : ℝ) : ℂ)
        rw [fourier_zero, Complex.ofReal_one]⟩
    · refine ⟨⟨_, (complexTrigDegree n).smul_mem (2⁻¹ : ℂ)
        (Submodule.add_mem _ (hm k (by omega)) (hm (-k) (by omega)))⟩, fun x => ?_⟩
      change (2⁻¹ : ℂ) * (fourier (k : ℤ) x + fourier (-(k : ℤ)) x) =
        ((fourier (k : ℤ) x).re : ℂ)
      rw [fourier_neg, Complex.add_conj]
      push_cast
      ring
    · refine ⟨⟨_, (complexTrigDegree n).smul_mem (-Complex.I / 2)
        (Submodule.sub_mem _ (hm k (by omega)) (hm (-k) (by omega)))⟩, fun x => ?_⟩
      change -Complex.I / 2 * (fourier (k : ℤ) x - fourier (-(k : ℤ)) x) =
        ((fourier (k : ℤ) x).im : ℂ)
      rw [fourier_neg, Complex.sub_conj]
      push_cast
      linear_combination -((fourier (k : ℤ) x).im : ℂ) * Complex.I_sq
  | zero => exact ⟨0, fun x => by simp⟩
  | add _ _ _ _ h j =>
    obtain ⟨g, eg⟩ := h
    obtain ⟨u, eu⟩ := j
    exact ⟨g + u, fun x => by simp [eg, eu]⟩
  | smul a _ _ h =>
    obtain ⟨g, eg⟩ := h
    exact ⟨(a : ℂ) • g, fun x => by simp [eg]⟩

theorem realTrig_zeros (n : ℕ) (v : realTrigDegree n) (hv : v ≠ 0) :
    {x : Circle | v.val x = 0}.encard ≤ ↑(2 * n) := by
  obtain ⟨g, eg⟩ := lift_realTrig n v.property
  have hn : g ≠ 0 := by
    intro he
    apply hv
    apply Subtype.ext
    ext x
    simpa [he] using (eg x).symm
  simpa only [eg, Complex.ofReal_eq_zero] using complexTrig_zeros n g hn

private lemma realPart_aux (n : ℕ) {g : C(Circle, ℂ)} (hg : g ∈ complexTrigDegree n) :
    ∀ a : ℂ, ∃ f : realTrigDegree n, ∀ x, f.val x = (a * g x).re := by
  have h1 : (1 : C(Circle, ℝ)) ∈ realTrigDegree n :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hc (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : cosMode k ∈ realTrigDegree n :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨k, hk, rfl⟩))
  have hs (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) : sinMode k ∈ realTrigDegree n :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨k, hk, rfl⟩))
  unfold complexTrigDegree at hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, ⟨hl, hr⟩, rfl⟩ := hu
    intro a
    rcases lt_trichotomy k 0 with h | rfl | h
    · let j := k.natAbs
      have hj : 1 ≤ j ∧ j ≤ n := by unfold j; omega
      have e : k = -(j : ℤ) := by unfold j; omega
      rw [e]
      refine ⟨a.re • (⟨_, hc j hj⟩ : realTrigDegree n) +
        a.im • (⟨_, hs j hj⟩ : realTrigDegree n), fun x => ?_⟩
      change a.re * (fourier (j : ℤ) x).re + a.im * (fourier (j : ℤ) x).im =
        (a * fourier (-(j : ℤ)) x).re
      rw [fourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    · refine ⟨a.re • (⟨1, h1⟩ : realTrigDegree n), fun x => ?_⟩
      change a.re * 1 = (a * fourier 0 x).re
      rw [fourier_zero, mul_one, mul_one]
    · have hj : 1 ≤ k.toNat ∧ k.toNat ≤ n := by omega
      refine ⟨a.re • (⟨_, hc _ hj⟩ : realTrigDegree n) -
        a.im • (⟨_, hs _ hj⟩ : realTrigDegree n), fun x => ?_⟩
      change a.re * (mode k.toNat x).re - a.im * (mode k.toNat x).im = _
      rw [Int.toNat_of_nonneg h.le, Complex.mul_re]
  | zero => exact fun _ => ⟨0, by simp⟩
  | add _ _ _ _ h j =>
    intro a
    obtain ⟨f, ef⟩ := h a
    obtain ⟨u, eu⟩ := j a
    exact ⟨f + u, fun x => by simp [ef, eu, mul_add]⟩
  | smul b _ _ h =>
    intro a
    obtain ⟨f, ef⟩ := h (a * b)
    exact ⟨f, fun x => by simp [ef, mul_assoc]⟩

lemma realPart_trig (n : ℕ) (g : complexTrigDegree n) :
    ∃ f : realTrigDegree n, ∀ x, f.val x = (g.val x).re := by
  simpa using realPart_aux n g.property 1

private lemma eval_injective {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n : ℕ} (x : Fin (2 * n + 1) → Circle) (hx : Function.Injective x)
    (V : Submodule 𝕜 C(Circle, 𝕜))
    (hz : ∀ v : V, v ≠ 0 → {y : Circle | v.val y = 0}.encard ≤ ↑(2 * n))
    (L : V →ₗ[𝕜] (Fin (2 * n + 1) → 𝕜))
    (e : ∀ v i, L v i = v.val (x i)) : Function.Injective L := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  by_contra hn
  have h : ↑(2 * n + 1) ≤ {y : Circle | v.val y = 0}.encard := by
    refine (Set.le_encard_iff_exists_fin_injective _ _).mpr ⟨x, fun i => ?_, hx⟩
    change v.val (x i) = 0
    rw [← e, LinearMap.mem_ker.mp hv]
    rfl
  exact (Nat.not_succ_le_self _) (Nat.cast_le.mp (h.trans (hz v hn)))

theorem complexTrig_interpolate (n : ℕ) (x : Fin (2 * n + 1) → Circle)
    (hx : Function.Injective x) (a : Fin (2 * n + 1) → ℂ) :
    ∃ g : complexTrigDegree n, ∀ i, g.val (x i) = a i := by
  let L : complexTrigDegree n →ₗ[ℂ] (Fin (2 * n + 1) → ℂ) :=
    { toFun := fun g i => g.val (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi := eval_injective x hx _ (complexTrig_zeros n) L (fun _ _ => rfl)
  haveI : Module.Finite ℂ (complexTrigDegree n) :=
    Module.finite_of_finrank_pos (by rw [complexTrig_finrank]; omega)
  have he : Module.finrank ℂ (complexTrigDegree n) =
      Module.finrank ℂ (Fin (2 * n + 1) → ℂ) := by
    rw [complexTrig_finrank, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi a
  exact ⟨g, congrFun hg⟩

theorem realTrig_haar (n : ℕ) : IsHaar (realTrigDegree n) (2 * n + 1) := by
  intro x hx
  refine ⟨eval_injective x hx _ (realTrig_zeros n) _ (fun _ _ => rfl), ?_⟩
  intro a
  obtain ⟨g, hg⟩ := complexTrig_interpolate n x hx (fun i => ↑(a i))
  obtain ⟨f, hf⟩ := realPart_trig n g
  refine ⟨f, funext fun i => ?_⟩
  change f.val (x i) = a i
  rw [hf, hg, Complex.ofReal_re]

theorem circle_infinite : Infinite Circle := by
  haveI := Set.Ico.infinite (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
  exact Infinite.of_injective _ (AddCircle.equivIco (2 * Real.pi) 0).symm.injective

theorem realTrig_finrank (n : ℕ) :
    Module.finrank ℝ (realTrigDegree n) = 2 * n + 1 := by
  haveI := circle_infinite
  obtain ⟨x, _, hx⟩ := (Set.le_encard_iff_exists_fin_injective
    (Set.univ : Set Circle) (2 * n + 1)).mp (by rw [Set.infinite_univ.encard_eq]; exact le_top)
  rw [(LinearEquiv.ofBijective _ (realTrig_haar n x hx)).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

end JointExpansions.AN13.Periodic
