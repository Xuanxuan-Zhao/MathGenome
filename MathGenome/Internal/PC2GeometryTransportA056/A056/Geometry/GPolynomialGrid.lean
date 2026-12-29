import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolynomialGrid
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MvPolynomial Filter Topology
namespace A056.Geometry.PolynomialGrid
noncomputable section
variable {m n : ℕ}

private theorem vanishes (S : Fin m → Finset ℝ) (hc : ∀ i, (S i).card = n + 1)
    {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous n)
    (h : ∀ x : Fin m → ℝ, (∀ i, x i ∈ S i) → eval x p = 0) : p = 0 :=
  eq_zero_of_eval_zero_at_prod_finset p S (fun i => by
    rw [hc]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree p i).trans hp.totalDegree_le)) h

private theorem reconstruct (S : Fin m → Finset ℝ) (hc : ∀ i, (S i).card = n + 1) :
    ∃ L : (((i : Fin m) → ↥(S i)) → ℝ) →ₗ[ℝ] MvPolynomial (Fin m) ℝ,
      (∀ v, (L v).IsHomogeneous n) ∧
      ∀ p : MvPolynomial (Fin m) ℝ, p.IsHomogeneous n →
        L (fun x => eval (fun i => (x i).val) p) = p := by
  let H := homogeneousSubmodule (Fin m) ℝ n
  let E : H →ₗ[ℝ] (((i : Fin m) → ↥(S i)) → ℝ) :=
    LinearMap.pi fun x => (aeval (R := ℝ) (fun i => (x i).val)).toLinearMap.comp H.subtype
  have he (p : H) (x : (i : Fin m) → ↥(S i)) :
      E p x = eval (fun i => (x i).val) p.val := by
    rw [← aeval_eq_eval]
    rfl
  have hinj : E.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro p h
    apply Subtype.ext
    apply vanishes S hc (p := p.val) p.property
    intro x hx
    exact (he p (fun i => ⟨x i, hx i⟩)).symm.trans (congrFun h _)
  obtain ⟨D, hd⟩ := E.exists_leftInverse_of_injective hinj
  refine ⟨H.subtype.comp D, fun v => (D v).property, ?_⟩
  intro p hp
  have e : (fun x : (i : Fin m) → ↥(S i) => eval (fun i => (x i).val) p) =
      E ⟨p, hp⟩ := funext fun x => (he ⟨p, hp⟩ x).symm
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hd (⟨p, hp⟩ : H))

private theorem expandLinear {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  have hv : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L v = L (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg L hv.symm
    _ = _ := by simp [map_sum, mul_comm]

theorem coefficients :
  ∀ {m n : ℕ} (S : Fin m → Finset ℝ), (∀ i, (S i).card = n + 1) →
    (∀ i, ∀ a ∈ S i, 0 ≤ a) →
    ∃ w : (Fin m →₀ ℕ) → ((i : Fin m) → ↥(S i)) → ℝ,
      ∀ p : MvPolynomial (Fin m) ℝ, p.IsHomogeneous n →
        ∀ d, p.coeff d = ∑ x : (i : Fin m) → ↥(S i), w d x * eval (fun i => (x i).val) p := by
  classical
  intro m n S hc _
  obtain ⟨L, _, hL⟩ := reconstruct S hc
  refine ⟨fun d x => (L (Pi.single x 1)).coeff d, ?_⟩
  intro p hp d
  have h := expandLinear ((lcoeff ℝ d).comp L)
    (fun x => eval (fun i => (x i).val) p)
  rw [LinearMap.comp_apply, hL p hp] at h
  exact h

theorem uniqueness :
  ∀ {m n : ℕ} {p q : MvPolynomial (Fin m) ℝ}, p.IsHomogeneous n → q.IsHomogeneous n →
    (∀ x : Fin m → ℝ, (∀ i, 0 < x i) → eval x p = eval x q) → p = q := by
  intro m n p q hp hq h
  let S : Fin m → Finset ℝ := fun _ =>
    (Finset.range (n + 1)).image (fun k : ℕ => (k : ℝ) + 1)
  have hc : ∀ i, (S i).card = n + 1 := by
    intro i
    unfold S
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    exact Nat.cast_injective (add_right_cancel hab)
  apply sub_eq_zero.mp
  apply vanishes S hc ((homogeneousSubmodule (Fin m) ℝ n).sub_mem hp hq)
  intro x hx
  rw [map_sub, sub_eq_zero]
  apply h x
  intro i
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hx i)
  rw [← hk]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one

theorem convergence :
  ∀ {m n : ℕ} (S : Fin m → Finset ℝ), (∀ i, (S i).card = n + 1) →
    (∀ i, ∀ a ∈ S i, 0 ≤ a) →
    ∀ {α : Type} {l : Filter α} [l.NeBot] (p : α → MvPolynomial (Fin m) ℝ),
    (∀ a, (p a).IsHomogeneous n) →
    ∀ g : ((i : Fin m) → ↥(S i)) → ℝ,
    (∀ x, Tendsto (fun a => eval (fun i => (x i).val) (p a)) l (𝓝 (g x))) →
    ∃ q : MvPolynomial (Fin m) ℝ, q.IsHomogeneous n ∧
      (∀ x : (i : Fin m) → ↥(S i), eval (fun i => (x i).val) q = g x) ∧
      (∀ d, Tendsto (fun a => (p a).coeff d) l (𝓝 (q.coeff d))) ∧
      (∀ x, Tendsto (fun a => eval x (p a)) l (𝓝 (eval x q))) := by
  intro m n S hc _ α l _ p hp g hg
  obtain ⟨L, hhom, hL⟩ := reconstruct S hc
  let v : α → ((i : Fin m) → ↥(S i)) → ℝ :=
    fun a x => eval (fun i => (x i).val) (p a)
  have hv : Tendsto v l (𝓝 g) := tendsto_pi_nhds.mpr hg
  have ht (F : MvPolynomial (Fin m) ℝ →ₗ[ℝ] ℝ) :
      Tendsto (fun a => F (p a)) l (𝓝 (F (L g))) := by
    have he : (fun a => F (p a)) = (F.comp L) ∘ v :=
      funext fun a => congrArg F (hL (p a) (hp a)).symm
    rw [he]
    exact ((F.comp L).continuous_of_finiteDimensional.tendsto g).comp hv
  have heval (x : Fin m → ℝ) :
      Tendsto (fun a => eval x (p a)) l (𝓝 (eval x (L g))) := by
    simp only [← aeval_eq_eval]
    exact ht (aeval x).toLinearMap
  exact ⟨L g, hhom g, fun x => tendsto_nhds_unique (heval (fun i => (x i).val)) (hg x),
    fun d => ht (lcoeff ℝ d), heval⟩

end
end A056.Geometry.PolynomialGrid
