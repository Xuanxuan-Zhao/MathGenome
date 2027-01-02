import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GrowthContractions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory Set
namespace IndexGeometry.GEO12.GrowthContractions
open Geometry RicciFlow ReducedLength TensorCalculus

private theorem adapted {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ v w, G v w = G w v) (hp : ∀ v, v ≠ 0 → 0 < G v v) (v : E) :
    ∃ e : Module.Basis (Fin n) ℝ E,
      (∀ i j, G (e i) (e j) = if i = j then 1 else 0) ∧
      (v ≠ 0 → ∃ i, ∃ c : ℝ, v = c • e i) := by
  classical
  letI core : InnerProductSpace.Core ℝ E := {
    inner := fun u w => G u w
    conj_inner_symm := fun u w => hs w u
    re_inner_nonneg := by
      intro u
      change 0 ≤ G u u
      by_cases h : u = 0
      · simp [h]
      exact (hp u h).le
    add_left := by intros; simp
    smul_left := by intros; simp
    definite := fun u hu => by by_contra h; exact (hp u h).ne' hu }
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let s : Set (Fin n) := {i | v ≠ 0 ∧ i.val = 0}
  let f : Fin n → E := fun _ => ‖v‖⁻¹ • v
  have ho : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun i => ?_, fun i j h => False.elim (h ?_)⟩
    · change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr i.property.1)]
    · exact Subtype.ext (Fin.ext (i.property.2.trans j.property.2.symm))
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis b)
  refine ⟨e.toBasis, ?_, fun hv => ?_⟩
  · rw [OrthonormalBasis.coe_toBasis]
    exact orthonormal_iff_ite.mp e.orthonormal
  have hn : 0 < n := by
    by_contra! h
    have : IsEmpty (Fin n) := ⟨fun i => (Nat.not_lt_zero i.val) (lt_of_lt_of_le i.isLt h)⟩
    exact hv (by simpa using (b.sum_repr v).symm)
  let i : Fin n := ⟨0, hn⟩
  refine ⟨i, ‖v‖, ?_⟩
  rw [OrthonormalBasis.coe_toBasis, he i ⟨hv,rfl⟩]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm

variable {M : Manifold} (g : RiemannianMetric M) {x : M} (e : Frame M x)
    (he : ∀ i j, g.g x (e i) (e j) = if i = j then 1 else 0)

include he in
theorem trace_frame (B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ) :
    traceMetric g x (fun u v => B u v) = ∑ k, B (e k) (e k) := by
  have exp (u v : Tangent M x) :
      B u v = ∑ k, g.g x (e k) v * B u (e k) := by
    have h (k) : g.g x (e k) v = e.repr v k := by
      conv_lhs => rw [← e.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, he]
      simp
    simp_rw [h]
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
  unfold traceMetric
  simp_rw [exp (basis x _) (basis x _), Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => lhs; rw [← (basis x).sum_repr (e k)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.Basis.coord_apply, coord_inverse g, Finset.sum_mul]
  simp only [mul_assoc]

private theorem trace_sum {ι : Type} [Fintype ι] (B : ι → Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => ∑ i, B i u v) = ∑ i, traceMetric g x (B i) := by
  simp only [traceMetric, Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

include he in
private theorem product_trace (f h : Cotangent M x) :
    traceMetric g x (fun u v => f u * h v) = ∑ i, f (e i) * h (e i) :=
  trace_frame g e he (f.smulRight h)

include he in
theorem norm_frame :
    rmNorm g x = Real.sqrt (∑ l, ∑ k, ∑ j, ∑ i, rm g x (e i) (e j) (e k) (e l) ^ 2) := by
  have hd (a b c A B C : Tangent M x) :
      traceMetric g x (fun d D => rm g x a b c d * rm g x A B C D) =
        ∑ l, rm g x a b c (e l) * rm g x A B C (e l) :=
    product_trace g e he
      (g.g x (curvature g (extend x a) (extend x b) (extend x c) x))
      (g.g x (curvature g (extend x A) (extend x B) (extend x C) x))
  have hc (a b A B d : Tangent M x) :
      traceMetric g x (fun c C => rm g x a b c d * rm g x A B C d) =
        ∑ k, rm g x a b (e k) d * rm g x A B (e k) d := by
    have hp := pair_of_last_skew g (x := x) (lastSkew g)
    simp_rw [hp a b, hp A B]
    exact product_trace g e he (rmFirst g d a b) (rmFirst g d A B)
  have hb (a A c d : Tangent M x) :
      traceMetric g x (fun b B => rm g x a b c d * rm g x A B c d) =
        ∑ j, rm g x a (e j) c d * rm g x A (e j) c d := by
    simp_rw [firstSkew M g x a, firstSkew M g x A, neg_mul_neg]
    exact product_trace g e he (rmFirst g a c d) (rmFirst g A c d)
  have ha (b c d : Tangent M x) :
      traceMetric g x (fun a A => rm g x a b c d * rm g x A b c d) =
        ∑ i, rm g x (e i) b c d * rm g x (e i) b c d :=
    product_trace g e he (rmFirst g b c d) (rmFirst g b c d)
  unfold rmNorm
  simp_rw [hd, trace_sum, hc, trace_sum, hb, trace_sum, ha, sq]

include he in
theorem component_le (i j k l : Fin M.dim) :
    |rm g x (e i) (e j) (e k) (e l)| ≤ rmNorm g x := by
  rw [norm_frame g e he, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ l))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ k))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  exact fun _ _ => sq_nonneg _

private theorem sum_bound {n : ℕ} (f : Fin n → ℝ) (a : ℝ) (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ n * a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

include he in
theorem ricci_component (j : Fin M.dim) :
    |ricci g x (e j) (e j)| ≤ M.dim * rmNorm g x := by
  have h := trace_frame g e he (curvatureSlice g (extend x (e j)) (extend x (e j)) x)
  let w := extend x (e j) x
  change traceMetric g x (fun u z => rm g x u w w z) = ∑ i, rm g x (e i) w w (e i) at h
  have hw : w = e j := Transport.Native.extend_self _ _
  rw [hw] at h
  unfold ricci
  rw [h]
  exact sum_bound _ _ fun i => component_le g e he i j j i

theorem scalar_le (x : M) :
    |scalar g x| ≤ M.dim * (M.dim * rmNorm g x) := by
  obtain ⟨b, hb, _⟩ := adapted (basis x) (g.g x) (g.symm x) (g.positive x) 0
  change |traceMetric g x (fun u v => ricciForm g x u v)| ≤ _
  rw [trace_frame g b hb]
  exact sum_bound _ _ (ricci_component g b hb)

theorem ricci_le (v : Tangent M x) :
    |ricci g x v v| ≤ M.dim * rmNorm g x * g.g x v v := by
  change |ricciForm g x v v| ≤ _
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨b, hb, h⟩ := adapted (basis x) (g.g x) (g.symm x) (g.positive x) v
  obtain ⟨i, c, rfl⟩ := h hv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb, ite_true, mul_one]
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg c), mul_comm (c*c)]
  exact mul_le_mul_of_nonneg_right (ricci_component g b hb i) (mul_self_nonneg c)

theorem contract : Specs.IndexGeometry.GEO12.GrowthContractions.contract := by
  intro M G T C _ _ _ h
  let n : ℝ := M.dim
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨(n * n + n) * |C|, by positivity, ?_, ?_⟩
  · intro s hs y
    have ht := sub_pos.mpr hs.2
    refine (scalar_le (G s) y).trans ?_
    change n * (n * rmNorm (G s) y) ≤ _
    rw [← mul_assoc, mul_div_assoc]
    exact mul_le_mul (le_add_of_nonneg_right hn)
      ((h s hs y).trans (div_le_div_of_nonneg_right (le_abs_self C) ht.le))
      (Real.sqrt_nonneg _) (by positivity)
  · intro s hs y v
    have ht := sub_pos.mpr hs.2
    refine (ricci_le (G s) v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [mul_div_assoc]
      exact mul_le_mul (le_add_of_nonneg_left (mul_self_nonneg n))
        ((h s hs y).trans (div_le_div_of_nonneg_right (le_abs_self C) ht.le))
        (Real.sqrt_nonneg _) (by positivity)
    · by_cases hv : v = 0
      · simp [hv]
      exact ((G s).positive y v hv).le

end IndexGeometry.GEO12.GrowthContractions
