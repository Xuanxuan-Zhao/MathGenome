import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KMSUnique
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KMSExistence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.GaussianOrbit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StripGluing
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec PositivePowers Complex Filter Topology
open scoped InnerProductSpace
open private U from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
open private fixedVector from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KMSExistence
open private strong both from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
universe u
set_option maxHeartbeats 800000
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {Ω : H} {φ : M →L[ℂ] ℂ}
  {α σ : ℝ → M ≃⋆ₐ[ℂ] M} {hM : C05.Spec.isVonNeumann H M}

private structure Orbit (α : ℝ → M ≃⋆ₐ[ℂ] M) (X : ℂ → M) : Prop where
  diff : Differentiable ℂ X
  real_val : ∀ t : ℝ, X t = α t (X 0)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖X z‖ ≤ B

private lemma smooth (ha : Spec.IsUpperKMS H M hM φ α) (x : M) :
    ∃ X : ℕ → ℂ → M, (∀ n, 0 < n → Orbit α (X n)) ∧
      Tendsto (fun n => (X n 0).val) atTop (@nhds _ (C05.Spec.strongStar H) x.val) := by
  obtain ⟨X,hX,_,hl⟩ := (GaussianOrbit.gaussianOrbit H M hM α ha.2.1.1
    ha.2.1.2.1 ha.2.1.2.2 x).2
  refine ⟨X, fun n hn => ?_, hl⟩
  obtain ⟨_,hd,hb,hr⟩ := hX n hn
  refine ⟨hd, fun t => by simpa using hr t 0,
    Real.exp n * ‖x‖, by positivity, fun z hz hz' => (hb z).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (by nlinarith))

private lemma boundary (ha : Spec.IsUpperKMS H M hM φ α)
    {X : ℂ → M} (hx : Orbit α X) (t : ℝ) (b : M) :
    φ (X (t + I) * b) = φ (b * X t) := by
  obtain ⟨f,_,hc,hd,hb⟩ := ha.2.2 (X 0) b
  have d : Differentiable ℂ (fun z => φ (X z * b)) :=
    φ.differentiable.comp (hx.diff.mul (differentiable_const b))
  have e := StripGluing.unique 0 1 zero_lt_one f _ hc hd d.continuous.continuousOn
    d.differentiableOn (.inl (by
      intro z hz
      have he : (z.re : ℂ) = z := Complex.ext rfl hz.symm
      exact (congrArg f he.symm).trans ((hb z.re).1.trans (by rw [← hx.real_val, he]))))
  exact (e (show (t : ℂ) + I ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} by simp)).symm.trans
    ((hb t).2.trans (by rw [hx.real_val]))

private lemma mixedSmooth (ha : Spec.IsUpperKMS H M hM φ α)
    (hs : Spec.IsUpperKMS H M hM φ σ) {X Y : ℂ → M}
    (hx : Orbit α X) (hy : Orbit σ Y) (t : ℝ) :
    φ (α t (X 0) * σ t (Y 0)) = φ (X 0 * Y 0) := by
  rw [← hx.real_val, ← hy.real_val]
  have d : Differentiable ℂ (fun z => φ (X z * Y z)) :=
    φ.differentiable.comp (hx.diff.mul hy.diff)
  refine StripGluing.constant _ ?_ d.continuous.continuousOn d.differentiableOn ?_
    t (by simp) (by simp)
  · obtain ⟨A,hA,hx'⟩ := hx.bound
    obtain ⟨B,_,hy'⟩ := hy.bound
    refine ⟨‖φ‖ * (A * B), fun z u v => (φ.le_opNorm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hx' z u v) (hy' z u v) (norm_nonneg _) hA)) (norm_nonneg _)
  · intro s
    exact ((boundary ha hx s (Y (s + I))).trans (boundary hs hy s (X s))).symm

private lemma coeffEq (he : ∀ a, φ a = phi H M Ω a) (a b : M) :
    ⟪a.val Ω,b.val Ω⟫_ℂ = φ (star a * b) := by
  rw [he]
  exact (ContinuousLinearMap.adjoint_inner_right a.val Ω (b.val Ω)).symm

private lemma preservesInner (he : ∀ a, φ a = phi H M Ω a)
    (ha : Spec.IsUpperKMS H M hM φ α) (t : ℝ) (a b : M) :
    ⟪(α t a).val Ω,(α t b).val Ω⟫_ℂ = ⟪a.val Ω,b.val Ω⟫_ℂ := by
  rw [coeffEq he, coeffEq he, ← map_star, ← map_mul]
  exact StripGluing.invariant H M hM φ α ha t _

private lemma movedLimit (he : ∀ a, φ a = phi H M Ω a)
    (ha : Spec.IsUpperKMS H M hM φ α) (t : ℝ) {a : ℕ → M} {x : M}
    (hl : Tendsto (fun n => (a n).val Ω) atTop (𝓝 (x.val Ω))) :
    Tendsto (fun n => (α t (a n)).val Ω) atTop (𝓝 ((α t x).val Ω)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (tendsto_iff_norm_sub_tendsto_zero.mp hl).congr' (Eventually.of_forall fun n => ?_)
  have h := preservesInner he ha t (a n - x) (a n - x)
  rw [map_sub, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hs : ‖(α t (a n) - α t x).val Ω‖ ^ 2 = ‖(a n - x).val Ω‖ ^ 2 := by
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs.symm

private lemma mixed (he : ∀ a, φ a = phi H M Ω a)
    (ha : Spec.IsUpperKMS H M hM φ α) (hs : Spec.IsUpperKMS H M hM φ σ)
    (t : ℝ) (x y : M) : φ (α t x * σ t y) = φ (x * y) := by
  obtain ⟨X,hX,lX⟩ := smooth ha x
  obtain ⟨Y,hY,lY⟩ := smooth hs y
  have lx : Tendsto (fun n => (star (X n 0)).val Ω) atTop (𝓝 ((star x).val Ω)) :=
    strong.mp ((both (C05.Spec.sot H)).mp lX).2 Ω
  have ly : Tendsto (fun n => (Y n 0).val Ω) atTop (𝓝 (y.val Ω)) :=
    strong.mp ((both (C05.Spec.sot H)).mp lY).1 Ω
  have l := (movedLimit he ha t (a := fun n => star (X n 0)) (x := star x) lx).inner (𝕜 := ℂ)
    (movedLimit he hs t (a := fun n => Y n 0) (x := y) ly)
  have r := lx.inner (𝕜 := ℂ) ly
  have e : ∀ a b : M, ⟪(α t (star a)).val Ω,(σ t b).val Ω⟫_ℂ = φ (α t a * σ t b) := by
    intro a b
    rw [coeffEq he, map_star, star_star]
  rw [← e]
  have q (a b : M) : ⟪(star a).val Ω,b.val Ω⟫_ℂ = φ (a * b) := by
    rw [coeffEq he, star_star]
  rw [← q]
  refine tendsto_nhds_unique_of_eventuallyEq l r ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (e _ _).trans ((mixedSmooth ha hs (hX n hn) (hY n hn) t).trans (q _ _).symm)

theorem kmsUnique : Spec.kmsUnique.{u} := by
  intro H _ _ _ M Ω h φ he σ hg hi α ha
  have hs := kmsExistence H M Ω h φ he σ hg hi
  have hm := mixed he ha hs
  have eq : α = σ := by
    funext t
    apply StarAlgEquiv.ext
    intro a
    let d := α t a - σ t a
    obtain ⟨b,hb⟩ := (σ t).surjective d
    have hz : ⟪d.val Ω,d.val Ω⟫_ℂ = 0 := by
      have e := hm t (star a) b
      rw [map_star] at e
      have e' := (coeffEq he _ _).trans (e.trans (coeffEq he a b).symm)
      have e'' := e'.trans (preservesInner he hs t a b).symm
      change σ t b = d at hb
      rw [hb] at e''
      change ⟪(α t a).val Ω - (σ t a).val Ω,d.val Ω⟫_ℂ = 0
      rw [inner_sub_left, e'', sub_self]
    exact Subtype.ext (sub_eq_zero.mp (h.2.2.1 d.val d.property (inner_self_eq_zero.mp hz)))
  refine ⟨hm, ?_, eq⟩
  obtain ⟨E,C,J,hE,hd,_,_,_,_,_,ho,_,_,_,_,_,hu⟩ := hi
  refine ⟨E,C,hE,hd,?_⟩
  rw [hd] at ho
  intro t x
  rw [eq, hu, mul_apply_eq_comp, mul_apply_eq_comp, ← Complex.ofReal_neg]
  change U C t (x.val (U C (-t) Ω)) = _
  rw [fixedVector C ho]

end IndexGeometry.AN10.D03
