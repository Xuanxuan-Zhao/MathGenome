import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Pullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SolitonFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace IndexGeometry.GEO12.SolitonFlow
open Geometry RicciFlow IndexGeometry.GEO12.Pullback
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {f : ℝ → M → ℝ}
  {τ : ℝ → ℝ} {a b T : ℝ}

lemma constant_on_strip {F : ℝ → ℝ} (hab : a < b)
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt F 0 (Icc a b) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : F s = F t := by
  apply (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun u hu => (hd u hu).differentiableWithinAt) _ hs ht
  intro u hu
  simp [← toSpanSingleton_derivWithin, (hd u hu).derivWithin (uniqueDiffOn_Icc hab u hu)]

lemma normalized_constant (H : Strip g f τ a b) {F : ℝ → ℝ}
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt F (-F u / τ u) (Icc a b) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : F s / τ s = F t / τ t := by
  apply constant_on_strip (F := fun u => F u / τ u) H.lt _ hs ht
  intro u hu
  have hz := (H.pos u hu).ne'
  convert (hd u hu).fun_div (H.rate u hu) hz using 1
  field_simp
  ring

lemma Flat.ricci_zero {h : RiemannianMetric M} (hf : Flat h)
    (x : M) (v w : Tangent M x) : ricci h x v w = 0 := by
  simp [ricci, traceMetric, show ∀ x u v w z, rm h x u v w z = 0 from hf]

lemma stationary (H : Strip g f τ a b) (hf : ∀ u ∈ Icc a b, Flat (g u))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : M) (v w : Tangent M x) : (g s).g x v w = (g t).g x v w := by
  apply constant_on_strip (F := fun u => (g u).g x v w) H.lt _ hs ht
  intro u hu
  simpa only [(hf u hu).ricci_zero, mul_zero] using H.flow.2 u hu x v w

lemma flat_endpoint (ha : a < T)
    (H : ∀ b ∈ Ioo a T, Strip g f (fun t => T - t) a b)
    (hc : ∀ (x : M) (v w : Tangent M x),
      ContinuousWithinAt (fun t => (g t).g x v w) (Icc a T) T)
    (hf : ∀ u ∈ Ico a T, Flat (g u)) : Flat (g T) := by
  have eq : (g T).g = (g a).g := by
    ext x v w
    have hlim := (hc x v w).mono Ioo_subset_Icc_self
    have he : ∀ᶠ u in 𝓝[Ioo a T] T, (g u).g x v w = (g a).g x v w := by
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      exact stationary (H u hu) (fun r hr => hf r ⟨hr.1,hr.2.trans_lt hu.2⟩)
        ⟨hu.1.le,le_rfl⟩ ⟨le_rfl,hu.1.le⟩ x v w
    have : NeBot (𝓝[Ioo a T] T) := by rw [nhdsWithin_Ioo_eq_nhdsLT ha]; infer_instance
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  have e : g T = g a := by
    generalize g T = k, g a = l at eq ⊢
    cases k
    cases l
    congr
  rw [e]
  exact hf a ⟨le_rfl,ha⟩

lemma vanish_of_scaled_bound {r C s : ℝ} (hs : s < T) (hr : 0 ≤ r)
    (h : ∀ t ∈ Ioo s T, (T - s) * r ≤ (T - t) * C) : r = 0 := by
  have : NeBot (𝓝[Ioo s T] T) := by rw [nhdsWithin_Ioo_eq_nhdsLT hs]; infer_instance
  have hd : Continuous (fun t : ℝ => (T - t) * C) := by fun_prop
  have he : (T - s) * r ≤ (T - T) * C :=
    ge_of_tendsto (hd.continuousWithinAt (s := Ioo s T) (x := T))
      (eventually_mem_nhdsWithin.mono h)
  rw [sub_self, zero_mul] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he (sub_pos.mpr hs)) hr

open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def pair (A : Matrix ι ι ℝ) (u v : ι → ℝ) :=
  ∑ i, ∑ j, A i j * (u i * v j)

lemma pair_kronecker (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (u v : ι × κ → ℝ) :
    pair (A ⊗ₖ B) u v = ∑ i, ∑ j, A i j *
      pair B (fun k => u (i,k)) (fun l => v (j,l)) := by
  simp only [pair, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

lemma zero_of_pair (A : Matrix ι ι ℝ) (hA : A.PosDef) (u : ι → ℝ)
    (h : Real.sqrt (pair A u u) = 0) : u = 0 := by
  by_contra hn
  have hp : 0 < pair A u u := by
    simpa only [pair, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
      mul_left_comm, mul_comm, mul_assoc] using hA.dotProduct_mulVec_pos hn
  exact (Real.sqrt_pos.2 hp).ne' h

end

open TensorCalculus in
lemma flat_of_norm (h : RiemannianMetric M) (hz : ∀ x, rmNorm h x = 0) : Flat h := by
  intro x u v w z
  let A := (gram h x (basis x))⁻¹
  let R : Fin M.dim × Fin M.dim × Fin M.dim × Fin M.dim → ℝ :=
    fun p => rm h x (basis x p.1) (basis x p.2.1) (basis x p.2.2.1) (basis x p.2.2.2)
  have ha : A.PosDef := (Transport.Native.gramPositive h x _).inv
  have he : R = 0 := by
    apply zero_of_pair _ (ha.kronecker (ha.kronecker (ha.kronecker ha)))
    simp only [pair_kronecker]
    exact hz x
  rw [rm_first_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  rw [rm_second_sum]
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  rw [rm_third_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  rw [(curvatureIdentities M h x _ _ _ z).2.1, rm_second_sum]
  apply Finset.sum_eq_zero
  intro l _
  exact mul_eq_zero_of_right _ (congrFun he (k,l,i,j))

theorem flat_of_similarity
    (self : Specs.IndexGeometry.GEO12.SolitonFlow.selfSimilar)
    (scaling : ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {τ : ℝ → ℝ}
      {s t : ℝ} {φ : Auto M}, 0 < τ s → 0 < τ t → Similar g τ s t φ →
      ∀ x, τ s * rmNorm (g s) x = τ t * rmNorm (g t) (φ x)) :
    Specs.IndexGeometry.GEO12.SolitonFlow.flatThroughZero := by
  intro M g f a T ha H hc hb
  obtain ⟨C,hC⟩ := hb
  have hf : ∀ s ∈ Ico a T, Flat (g s) := by
    intro s hs
    apply flat_of_norm
    intro x
    apply vanish_of_scaled_bound (C := C) hs.2 (Real.sqrt_nonneg _)
    intro t ht
    have K := H t ⟨hs.1.trans_lt ht.1,ht.2⟩
    have hs' : s ∈ Icc a t := ⟨hs.1,ht.1.le⟩
    have ht' : t ∈ Icc a t := ⟨hs.1.trans ht.1.le, le_rfl⟩
    obtain ⟨φ,_,_,_,hφ⟩ := self K s hs'
    exact (scaling (K.pos s hs') (K.pos t ht') (hφ t ht') x).trans_le
      (mul_le_mul_of_nonneg_left (hC t ⟨ht'.1,ht.2⟩ (φ t x)) (K.pos t ht').le)
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h
  · exact flat_endpoint ha H hc hf
  · exact hf t ⟨ht.1,h⟩

section Scaling
open Transport.Native TensorCalculus
variable {h k : RiemannianMetric M} {c : ℝ}

lemma nabla_scale (e : ∀ x v w, k.g x v w = c * h.g x v w)
    {x : M} (X : TangentField M) {Y : TangentField M} (hy : DiffField x Y) :
    nabla k X Y x = nabla h X Y x := by
  have dd {U V : TangentField M} (hu : DiffField x U) (hv : DiffField x V)
      (v : Tangent M x) :
      d (fun y => k.g y (U y) (V y)) x v =
        c * d (fun y => h.g y (U y) (V y)) x v := by
    simp_rw [e]
    rw [d_mul (f := fun _ => c) mdifferentiableAt_const (metric_diff h hu hv)]
    simp [d, mfderiv_const]
    exact mul_zero _
  apply metric_ext k x
  intro i
  unfold nabla leviCivita
  rw [sharp_basis, e, sharp_basis]
  unfold koszul
  dsimp only
  rw [dd hy (diff_extend _), dd (diff_extend _) (diff_extend _), dd (diff_extend _) hy]
  simp only [e]
  ring

lemma rm_scale (e : ∀ x v w, k.g x v w = c * h.g x v w)
    (x : M) (u v w z : Tangent M x) : rm k x u v w z = c * rm h x u v w z := by
  have twice (p q : Tangent M x) :
      nabla k (extend x p) (nabla k (extend x q) (extend x w)) x =
      nabla h (extend x p) (nabla h (extend x q) (extend x w)) x := by
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx := mem_extChartAt_source (I := M.model) x
    refine (nabla_congr k (extend x p) ?_).trans
      (nabla_scale e _ (diff_of_smooth ho hx
        (nabla_smooth h ho (extend_smooth x q) (extend_smooth x w))))
    filter_upwards [ho.mem_nhds hx] with y hy
    exact nabla_scale e _ (diff_of_smooth ho hy (extend_smooth x w))
  unfold rm curvature
  rw [e, twice, twice, nabla_scale e _ (diff_extend w)]

lemma rm_isometry (φ : Auto M) (hi : TensorCalculus.Isometric h k φ)
    (x : M) (u v w z : Tangent M x) :
    rm h (φ x) (Pullback.push φ x u) (Pullback.push φ x v)
      (Pullback.push φ x w) (Pullback.push φ x z) = rm k x u v w z := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have no (p q : Tangent M x) : secondForm h k φ (extend x p) (extend x q) x = 0 := by
    let n := secondForm h k φ (extend x p) (extend x q) x
    have hn := second_normal h k hi ho hx (extend_smooth x p) (extend_smooth x q)
    by_contra hne
    have hz : h.g (φ x) n (Pullback.push φ x ((Pullback.push φ x).symm n)) = 0 := hn _
    rw [ContinuousLinearEquiv.apply_symm_apply] at hz
    exact (h.positive _ _ hne).ne' hz
  have H := gauss_identity h k hi ho hx (extend_smooth x u) (extend_smooth x v)
    (extend_smooth x w) (extend_smooth x z)
  simp only [no, alongPair, map_zero, add_zero, sub_zero,
    TensorCalculus.push, Transport.pushed, extend_self] at H
  exact H
end Scaling

lemma Similar.rm {s t : ℝ} {φ : Auto M} (H : Similar g τ s t φ)
    (hs : 0 < τ s) (ht : 0 < τ t) (x : M) (u v w z : Tangent M x) :
    Geometry.rm (g t) (φ x) (push φ x u) (push φ x v) (push φ x w) (push φ x z) =
      (τ t / τ s) * Geometry.rm (g s) x u v w z := by
  obtain ⟨k,hk⟩ := TensorCalculus.induced M M φ (g t)
    ⟨φ.contMDiff, fun y => (push φ y).injective⟩
  rw [rm_isometry φ hk]
  apply rm_scale
  intro y p q
  rw [← hk.2]
  have he := (div_eq_div_iff ht.ne' hs.ne').mp (H y p q)
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne', mul_comm (τ t)]
  exact he

section Trace
open Transport.Native TensorCalculus
variable {x y : M} {h k : RiemannianMetric M} {c : ℝ}

def TraceCovariant (x : M) (B : Tangent M x → Tangent M x → ℝ) : Prop :=
  ∀ (h k : RiemannianMetric M) (y : M) (L : Tangent M y ≃ₗ[ℝ] Tangent M x)
    (c : ℝ), (∀ u v, h.g x (L u) (L v) = c * k.g y u v) →
    traceMetric k y (fun u v => B (L u) (L v)) = c * traceMetric h x B

lemma trace_product (h : RiemannianMetric M) (α β : Cotangent M x) :
    traceMetric h x (fun u v => α u * β v) = α (sharp h x β) := by
  simp only [traceMetric, sharp, map_sum, map_smul, smul_eq_mul, mul_comm,
    mul_left_comm]

lemma product_covariant (α β : Cotangent M x) :
    TraceCovariant x (fun u v => α u * β v) := by
  intro h k y L c e
  let A := α.comp L.toLinearMap
  let B := β.comp L.toLinearMap
  change traceMetric k y (fun u v => A u * B v) = _
  rw [trace_product, trace_product]
  have he : L (sharp k y B) = c • sharp h x β := by
    apply metric_ext h x
    intro i
    obtain ⟨v,hv⟩ := L.surjective (basis x i)
    rw [← hv,e,metricDual M,map_smul,metricDual M]
    rfl
  change α (L (sharp k y B)) = _
  rw [he,map_smul,smul_eq_mul]

lemma trace_covariant (h : RiemannianMetric M)
    (F : Tangent M x → Tangent M x → Tangent M y → Tangent M y → ℝ)
    (hf : ∀ a b, TraceCovariant x (fun u v => F u v a b)) :
    TraceCovariant x (fun u v => traceMetric h y (F u v)) := by
  intro g k z L c e
  simp only [traceMetric, Finset.mul_sum]
  conv_lhs => enter [2,i,2,j]; rw [← Fintype.sum_prod_type']
  conv_rhs => enter [2,i,2,j]; rw [← Fintype.sum_prod_type']
  conv_lhs => rw [← Fintype.sum_prod_type', Finset.sum_comm]
  conv_rhs => rw [← Fintype.sum_prod_type', Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he := hf (basis y p.1) (basis y p.2) g k z L c e
  simp only [traceMetric, Finset.mul_sum] at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mul_left_comm _ ((gram h y (basis y))⁻¹ p.1 p.2), ← Finset.mul_sum]
  rw [he]
  simp only [Finset.mul_sum]

lemma trace_mul (h : RiemannianMetric M) (r : ℝ)
    (B : Tangent M x → Tangent M x → ℝ) :
    traceMetric h x (fun u v => r * B u v) = r * traceMetric h x B := by
  simp only [traceMetric, Finset.mul_sum, mul_left_comm]

lemma rm_slot₂ (h : RiemannianMetric M) (a b d : Tangent M x) :
    ∃ α : Cotangent M x, ∀ u, rm h x a u b d = α u :=
  ⟨-rmFirst h a b d, fun u => firstSkew M h x a u b d⟩

lemma rm_slot₃ (h : RiemannianMetric M) (a b d : Tangent M x) :
    ∃ α : Cotangent M x, ∀ u, rm h x a b u d = α u :=
  ⟨rmFirst h d a b, fun u => (curvatureIdentities M h x a b u d).2.1⟩

lemma rm_slot₄ (h : RiemannianMetric M) (a b d : Tangent M x) :
    ∃ α : Cotangent M x, ∀ u, rm h x a b d u = α u :=
  ⟨h.g x (curvature h (extend x a) (extend x b) (extend x d) x), fun _ => rfl⟩

def contraction4 (h : RiemannianMetric M) (x : M)
    (R : Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ) :=
  traceMetric h x fun a a' => traceMetric h x fun b b' =>
    traceMetric h x fun d d' => traceMetric h x fun e e' =>
      R a b d e * R a' b' d' e'

set_option maxHeartbeats 1200000 in
lemma pull_contraction (L : Tangent M y ≃ₗ[ℝ] Tangent M x)
    (E : ∀ u v, h.g x (L u) (L v) = c * k.g y u v) :
    contraction4 k y (fun a b d e => rm h x (L a) (L b) (L d) (L e)) =
      c ^ 4 * contraction4 h x (rm h x) := by
  unfold contraction4
  calc
    _ = c * (traceMetric k y fun a a' => traceMetric k y fun b b' => traceMetric k y fun d d' => traceMetric h x fun e e' => rm h x (L a) (L b) (L d) e * rm h x (L a') (L b') (L d') e') := by
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext a a'
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext b b'
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext d d'
      refine (show TraceCovariant x (fun e e' => rm h x (L a) (L b) (L d) e * rm h x (L a') (L b') (L d') e') from ?_) h k y L c E
      obtain ⟨α,hα⟩ := rm_slot₄ h (L a) (L b) (L d)
      obtain ⟨β,hβ⟩ := rm_slot₄ h (L a') (L b') (L d')
      simp_rw [hα,hβ]
      exact product_covariant α β
    _ = c * (c * (traceMetric k y fun a a' => traceMetric k y fun b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x (L a) (L b) d e * rm h x (L a') (L b') d' e')) := by
      apply congrArg (c * ·)
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext a a'
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext b b'
      refine (show TraceCovariant x (fun d d' => traceMetric h x fun e e' => rm h x (L a) (L b) d e * rm h x (L a') (L b') d' e') from ?_) h k y L c E
      apply trace_covariant h (fun d d' e e' => rm h x (L a) (L b) d e * rm h x (L a') (L b') d' e')
      intro e e'
      obtain ⟨α,hα⟩ := rm_slot₃ h (L a) (L b) e
      obtain ⟨β,hβ⟩ := rm_slot₃ h (L a') (L b') e'
      simp_rw [hα,hβ]
      exact product_covariant α β
    _ = c * (c * (c * (traceMetric k y fun a a' => traceMetric h x fun b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x (L a) b d e * rm h x (L a') b' d' e'))) := by
      apply congrArg (c * ·)
      apply congrArg (c * ·)
      rw [← trace_mul]
      apply congrArg (traceMetric k y)
      funext a a'
      refine (show TraceCovariant x (fun b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x (L a) b d e * rm h x (L a') b' d' e') from ?_) h k y L c E
      apply trace_covariant h (fun b b' d d' => traceMetric h x fun e e' => rm h x (L a) b d e * rm h x (L a') b' d' e')
      intro d d'
      apply trace_covariant h (fun b b' e e' => rm h x (L a) b d e * rm h x (L a') b' d' e')
      intro e e'
      obtain ⟨α,hα⟩ := rm_slot₂ h (L a) d e
      obtain ⟨β,hβ⟩ := rm_slot₂ h (L a') d' e'
      simp_rw [hα,hβ]
      exact product_covariant α β
    _ = c * (c * (c * (c * (traceMetric h x fun a a' => traceMetric h x fun b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x a b d e * rm h x a' b' d' e')))) := by
      apply congrArg (c * ·)
      apply congrArg (c * ·)
      apply congrArg (c * ·)
      refine (show TraceCovariant x (fun a a' => traceMetric h x fun b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x a b d e * rm h x a' b' d' e') from ?_) h k y L c E
      apply trace_covariant h (fun a a' b b' => traceMetric h x fun d d' => traceMetric h x fun e e' => rm h x a b d e * rm h x a' b' d' e')
      intro b b'
      apply trace_covariant h (fun a a' d d' => traceMetric h x fun e e' => rm h x a b d e * rm h x a' b' d' e')
      intro d d'
      apply trace_covariant h (fun a a' e e' => rm h x a b d e * rm h x a' b' d' e')
      intro e e'
      exact product_covariant (rmFirst h b d e) (rmFirst h b' d' e')
    _ = _ := by ring

lemma contraction_scale (h : RiemannianMetric M) (x : M) (c : ℝ) :
    contraction4 h x (fun a b d e => c * rm h x a b d e) =
      c ^ 2 * contraction4 h x (rm h x) := by
  have eq (u v : ℝ) : c * u * (c * v) = c ^ 2 * (u * v) := by ring
  unfold contraction4
  simp only [eq, trace_mul]

end Trace

lemma norm_scaling {s t : ℝ} {φ : Auto M} (hs : 0 < τ s) (ht : 0 < τ t)
    (H : Similar g τ s t φ) (x : M) :
    τ s * rmNorm (g s) x = τ t * rmNorm (g t) (φ x) := by
  let c := τ t / τ s
  have hc : 0 < c := div_pos ht hs
  let L := (push φ x).toLinearEquiv
  have he (u v : Tangent M x) :
      (g t).g (φ x) (L u) (L v) = c * (g s).g x u v := by
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff hs.ne',mul_comm (τ t)]
    exact (div_eq_div_iff ht.ne' hs.ne').mp (H x u v)
  have eq := pull_contraction L he
  have hr (a b d e : Tangent M x) :
      rm (g t) (φ x) (L a) (L b) (L d) (L e) = c * rm (g s) x a b d e :=
    H.rm hs ht x a b d e
  simp_rw [hr] at eq
  rw [contraction_scale] at eq
  have hh : contraction4 (g s) x (rm (g s) x) =
      c ^ 2 * contraction4 (g t) (φ x) (rm (g t) (φ x)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    rw [eq]
    ring
  change τ s * Real.sqrt (contraction4 (g s) x (rm (g s) x)) =
    τ t * Real.sqrt (contraction4 (g t) (φ x) (rm (g t) (φ x)))
  rw [hh, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, ← mul_assoc,
    show τ s * c = τ t from mul_div_cancel₀ _ hs.ne']

theorem flat_of_selfSimilar (self : Specs.IndexGeometry.GEO12.SolitonFlow.selfSimilar) :
    Specs.IndexGeometry.GEO12.SolitonFlow.flatThroughZero :=
  flat_of_similarity self (fun hs ht H => norm_scaling hs ht H)

section Variation
open TensorCalculus
lemma levi_neg_field (h : RiemannianMetric M) (Y : TangentField M) (x : M) (v : Tangent M x) :
    leviCivita h (-Y) x v = -leviCivita h Y x v := by
  have he (w : Tangent M x) : koszul h (-Y) x v w = -koszul h Y x v w := by
    simp only [koszul, Pi.neg_apply, map_neg, LinearMap.neg_apply,
      bracket_neg_left, bracket_neg_right, d_neg, d_neg_dir]
    ring
  simp only [leviCivita,sharp,he,mul_neg,neg_smul,Finset.sum_neg_distrib]

def MovingMetricRule : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}
    {X : ℝ → TangentField M} {φ : ℝ → Auto M},
    M.model.boundary M = ∅ → a < b → IsFlow g (Icc a b) →
    SmoothField (Icc a b) X → Generates (Icc a b) X φ →
    ∀ t ∈ Icc a b, ∀ (x : M) (v w : Tangent M x),
    let y := φ t x
    let V := Pullback.push (φ t) x v
    let W := Pullback.push (φ t) x w
    HasDerivWithinAt (fun u => (g u).g (φ u x) (Pullback.push (φ u) x v) (Pullback.push (φ u) x w))
      (-2 * ricci (g t) y V W + (g t).g y (leviCivita (g t) (X t) y V) W +
        (g t).g y (leviCivita (g t) (X t) y W) V) (Icc a b) t

theorem selfSimilar_of_rule (rule : MovingMetricRule) :
    Specs.IndexGeometry.GEO12.SolitonFlow.selfSimilar := by
  intro M g f τ a b H s hs
  obtain ⟨φ,hφ,hid,hinv⟩ := Pullback.existence M H.boundary a b H.lt (drift g f)
    H.smooth (.inr H.growth) s hs
  refine ⟨φ,hφ,hid,hinv,?_⟩
  intro t ht x v w
  let F := fun u => (g u).g (φ u x) (Pullback.push (φ u) x v) (Pullback.push (φ u) x w)
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt F (-F u / τ u) (Icc a b) u := by
    have he (y : M) (V W : Tangent M y) :
        -2 * ricci (g u) y V W + (g u).g y (leviCivita (g u) (drift g f u) y V) W +
          (g u).g y (leviCivita (g u) (drift g f u) y W) V = -(g u).g y V W / τ u := by
      change -2 * _ + (g u).g y (leviCivita (g u) (-gradient (g u) (f u)) y V) W +
        (g u).g y (leviCivita (g u) (-gradient (g u) (f u)) y W) V = _
      rw [levi_neg_field,levi_neg_field,map_neg,map_neg,LinearMap.neg_apply,LinearMap.neg_apply]
      have hw := H.equation u hu y W V
      rw [(g u).symm y W V, (curvatureIdentities M (g u) y W V V W).2.2.2] at hw
      have hv := H.equation u hu y V W
      rw [div_mul_eq_div_div] at hv hw
      simp only [div_eq_mul_inv] at hv hw ⊢
      linarith
    exact (he _ _ _) ▸ rule H.boundary H.lt H.flow H.smooth.within hφ u hu x v w
  refine (normalized_constant H hd ht hs).trans ?_
  have he : φ s = Diffeomorph.refl M.model M ∞ := by ext y; exact hid y
  unfold F
  rw [he]
  change (g s).g x (mfderiv M.model M.model id x v) (mfderiv M.model M.model id x w) / τ s = _
  rw [mfderiv_id]
  rfl
end Variation

section Mixed
variable {t : ℝ}

lemma mixed_derivative (hab : a < b) (ht : t ∈ Icc a b) (F : ℝ × ℝ → ℝ)
    (hf : ContDiffWithinAt ℝ ∞ F (Icc a b ×ˢ univ) (t,0))
    (P Q : ℝ → ℝ)
    (hp : ∀ᶠ u in 𝓝[Icc a b] t, HasDerivAt (fun r => F (u,r)) (P u) 0)
    (hq : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivWithinAt (fun u => F (u,r)) (Q r) (Icc a b) t) :
    HasDerivWithinAt P (deriv Q 0) (Icc a b) t := by
  let S := Icc a b ×ˢ (univ : Set ℝ)
  let D := fderivWithin ℝ F S
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hm : (t, (0 : ℝ)) ∈ S := ⟨ht,mem_univ _⟩
  have hi : (t, (0 : ℝ)) ∈ closure (interior S) := by
    simpa [S, interior_prod_eq, closure_prod_eq, closure_Ioo hab.ne] using hm
  have hs := hf.isSymmSndFDerivWithinAt (by simp) hu hi hm
  have hd : DifferentiableWithinAt ℝ D S (t,0) :=
    (hf.fderivWithin_right hu (m := 1) (by simp) hm).differentiableWithinAt (by simp)
  have h₁ (r : ℝ) : HasDerivWithinAt (fun u => (u,r)) (1,0) (Icc a b) t :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have h₂ (u : ℝ) : HasDerivWithinAt (fun r => (u,r)) (0,1) univ (0 : ℝ) :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  have hev := (hf.of_le (m := 1) (by simp)).eventually (by simp)
  rw [insert_eq_of_mem hm] at hev
  have hp' : P =ᶠ[𝓝[Icc a b] t] fun u => D (u,0) (0,1) := by
    have lim : Tendsto (fun u => (u,(0 : ℝ))) (𝓝[Icc a b] t) (𝓝[S] (t,0)) :=
      (h₁ 0).continuousWithinAt.tendsto_nhdsWithin (fun u h => ⟨h,mem_univ _⟩)
    filter_upwards [hp,lim.eventually hev,eventually_mem_nhdsWithin]
      with u h hu' hum
    exact h.unique (hasDerivWithinAt_univ.mp
      ((hu'.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun r => (u,r)) 0 (h₂ u) (fun _ _ => ⟨hum,mem_univ _⟩)))
  have hq' : Q =ᶠ[𝓝 (0 : ℝ)] fun r => D (t,r) (1,0) := by
    have lim : Tendsto (fun r => (t,r)) (𝓝 (0 : ℝ)) (𝓝[S] (t,0)) := by
      rw [← nhdsWithin_univ]
      exact (h₂ t).continuousWithinAt.tendsto_nhdsWithin (fun _ _ => ⟨ht,mem_univ _⟩)
    filter_upwards [hq,lim.eventually hev] with r h hr
    have e := (hr.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun u => (u,r)) t (h₁ r) (fun _ h => ⟨h,mem_univ _⟩)
    exact (h.derivWithin (uniqueDiffOn_Icc hab _ ht)).symm.trans
      (e.derivWithin (uniqueDiffOn_Icc hab _ ht))
  have d₁ := (hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun u => (u,0)) t
    (h₁ 0) (fun _ h => ⟨h,mem_univ _⟩)).clm_apply (hasDerivWithinAt_const _ _ ((0,1) : ℝ × ℝ))
  have d₂ := (hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun r => (t,r)) 0
    (h₂ t) (fun _ _ => ⟨ht,mem_univ _⟩)).clm_apply (hasDerivWithinAt_const _ _ ((1,0) : ℝ × ℝ))
  simp only [Function.comp_def,map_zero,add_zero] at d₁ d₂
  rw [hq'.deriv_eq,(hasDerivWithinAt_univ.mp d₂).deriv,hs (0,1) (1,0)]
  exact d₁.congr_of_eventuallyEq hp' (hp'.eq_of_nhdsWithin ht)

set_option backward.isDefEq.respectTransparency false in
lemma test_curve (hb : M.model.boundary M = ∅) (x : M) (v : Tangent M x) :
    ∃ c : ℝ → M, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ c 0 ∧ c 0 = x ∧
      (mfderiv 𝓘(ℝ,ℝ) M.model c 0 (1 : ℝ) : Model M) = v := by
  have : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
  let e := extChartAt M.model x
  have hz : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  let V : Model M := v
  let l := fun r : ℝ => e x + r • V
  have hl : l 0 = e x := by simp [l]
  have hd : HasDerivAt l V 0 := by
    simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add (e x)
  have hsm : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have he : ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ e.symm (l 0) := by
    rw [hl]
    exact (contMDiffWithinAt_extChartAt_symm_target x (mem_of_mem_nhds hz)).contMDiffAt hz
  refine ⟨e.symm ∘ l,he.comp _ hsm.contMDiff.contMDiffAt,?_,?_⟩
  · rw [Function.comp_apply,hl,e.left_inv (mem_extChartAt_source x)]
  rw [mfderiv_comp_apply _ (he.mdifferentiableAt (by simp))
    (hsm.contMDiff.mdifferentiable (by simp) 0), mfderiv_eq_fderiv, hl]
  have hh := mfderivWithin_range_extChartAt_symm (I := M.model) (x := x)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hz (extChartAt_target_subset_range x))] at hh
  erw [hh]
  exact hd.deriv

lemma scalar_path {c : ℝ → M} {p : M → ℝ} {I : Set ℝ}
    (hu : UniqueDiffWithinAt ℝ I t)
    (hc : MDifferentiableWithinAt 𝓘(ℝ,ℝ) M.model c I t)
    (hp : MDifferentiableAt M.model 𝓘(ℝ,ℝ) p (c t)) :
    HasDerivWithinAt (fun u => p (c u)) (d p (c t) (velocity c I t)) I t := by
  have hh := mfderiv_comp_mfderivWithin t hp hc
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
  rw [mfderivWithin_eq_fderivWithin] at hh
  have hd := (hp.comp_mdifferentiableWithinAt t hc).differentiableWithinAt
  rw [show d p (c t) (velocity c I t) = fderivWithin ℝ (p ∘ c) I t 1 from
    (DFunLike.congr_fun hh _).symm]
  exact hd.hasFDerivWithinAt.hasDerivWithinAt

end Mixed

section Motion
open Transport.Native TensorCalculus
variable {t : ℝ} {X : ℝ → TangentField M} {φ : ℝ → Auto M}

lemma motion_smooth (H : Generates (Icc a b) X φ) (x : M) :
    ContMDiffOn 𝓘(ℝ,ℝ) M.model ∞ (fun u => φ u x) (Icc a b) := by
  have h := H.1
  unfold Family at h
  exact h.comp (f := fun u => (u,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
    (fun _ hu => ⟨hu,mem_univ _⟩)

lemma field_slice (h : SmoothField (Icc a b) X) (ht : t ∈ Icc a b) :
    VectorFieldOn M univ (X t) := by
  unfold SmoothField at h
  exact h.comp (f := fun y => (t,y)) (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun _ hu => ⟨ht,hu⟩)

lemma chart_scalar (p : M) (i : Fin M.dim) {y : M}
    (hy : y ∈ (extChartAt M.model p).source) :
    ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun z => extChartAt M.model p z i) y ∧
    ∀ v : Tangent M y, d (fun z => extChartAt M.model p z i) y v = coframe p i y v := by
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model p) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  refine ⟨π.contMDiff.contMDiffAt.comp y he,?_⟩
  intro v
  change mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ extChartAt M.model p) y v = _
  rw [mfderiv_comp_apply y (π.differentiable.differentiableAt.mdifferentiableAt)
    (he.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,π.fderiv]
  rfl

lemma scalar_curve {c : ℝ → M} {p : M → ℝ}
    (hc : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ c 0)
    (hp : MDifferentiableAt M.model 𝓘(ℝ,ℝ) p (c 0)) :
    HasDerivAt (fun u => p (c u)) (d p (c 0) (mfderiv 𝓘(ℝ,ℝ) M.model c 0 (1 : ℝ))) 0 := by
  have h := scalar_path (t := 0) (uniqueDiffOn_univ _ (mem_univ _))
    (hc.mdifferentiableAt (by simp)).mdifferentiableWithinAt hp
  rwa [velocity,mfderivWithin_univ,hasDerivWithinAt_univ] at h

set_option maxHeartbeats 1500000 in
lemma push_derivative (hb : M.model.boundary M = ∅) (hab : a < b)
    (ht : t ∈ Icc a b) (hX : SmoothField (Icc a b) X) (H : Generates (Icc a b) X φ)
    (x : M) (v : Tangent M x) (i : Fin M.dim) :
    HasDerivWithinAt
      (fun u => coframe (φ t x) i (φ u x) (Pullback.push (φ u) x v))
      (d (fun y => coframe (φ t x) i y (X t y)) (φ t x) (Pullback.push (φ t) x v))
      (Icc a b) t := by
  obtain ⟨c,hc,rfl,hv⟩ := test_curve hb x v
  subst v
  let p := φ t (c 0)
  let q := fun y => extChartAt M.model p y i
  let R := fun y => coframe p i y (X t y)
  let Q := fun r => R (φ t (c r))
  have hp := mem_extChartAt_source (I := M.model) p
  have ho := isOpen_extChartAt_source (I := M.model) p
  have hs := field_slice hX ht
  have hR : MDifferentiableAt M.model 𝓘(ℝ,ℝ) R p :=
    ((coframe_smooth i _ ho Subset.rfl (X t) (hs.mono (subset_univ _))).contMDiffAt
      (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have hQ : deriv Q 0 = d R p (Pullback.push (φ t) (c 0)
      (mfderiv 𝓘(ℝ,ℝ) M.model c 0 (1 : ℝ))) := by
    have h := (scalar_curve (((φ t).contMDiff (c 0)).comp 0 hc) hR).deriv
    erw [mfderiv_comp_apply 0 ((φ t).mdifferentiable (by simp) (c 0))
      (hc.mdifferentiableAt (by simp))] at h
    exact h
  rw [← hQ]
  apply mixed_derivative hab ht (fun z => q (φ z.1 (c z.2)))
  · have h := H.1
    unfold Family at h
    have hg : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ).prod M.model) ∞
        (fun z : ℝ × ℝ => (z.1,c z.2)) (t,0) :=
      contDiffAt_fst.contMDiffAt.prodMk (hc.comp (t,(0 : ℝ)) (f := Prod.snd) contDiffAt_snd.contMDiffAt)
    have hh := (h (t,c 0) ⟨ht,mem_univ _⟩).comp (t,0)
      (s := Icc a b ×ˢ (univ : Set ℝ)) (f := fun z : ℝ × ℝ => (z.1,c z.2))
      hg.contMDiffWithinAt (fun _ hz => ⟨hz.1,mem_univ _⟩)
    exact ((chart_scalar p i hp).1.comp_contMDiffWithinAt (t,(0 : ℝ)) (f := fun z : ℝ × ℝ => φ z.1 (c z.2)) hh).contDiffWithinAt
  · filter_upwards [(motion_smooth H (c 0) t ht).continuousWithinAt (ho.mem_nhds hp)]
      with u hu
    have h := scalar_curve (((φ u).contMDiff (c 0)).comp 0 hc)
      ((chart_scalar p i hu).1.mdifferentiableAt (by simp))
    erw [mfderiv_comp_apply 0 ((φ u).mdifferentiable (by simp) (c 0))
      (hc.mdifferentiableAt (by simp)), (chart_scalar p i hu).2] at h
    exact h
  · filter_upwards [(((φ t).contMDiff (c 0)).comp 0 hc).continuousAt (ho.mem_nhds hp)]
      with r hr
    have h := scalar_path (uniqueDiffOn_Icc hab t ht)
      ((motion_smooth H (c r) t ht).mdifferentiableWithinAt (by simp))
      ((chart_scalar p i hr).1.mdifferentiableAt (by simp))
    erw [H.2 t ht, (chart_scalar p i hr).2] at h
    exact h

lemma coframe_reconstruct (h : RiemannianMetric M) (x : M) (v : Tangent M x)
    (Y : TangentField M) (hy : VectorFieldOn M univ Y) :
    ∑ i, (d (fun y => coframe x i y (Y y)) x v • basis x i +
      coframe x i x v • leviCivita h (coordField x i) x (Y x)) =
       leviCivita h Y x v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hp := mem_extChartAt_source (I := M.model) x
  have span (u : Tangent M x) : ∑ i, coframe x i x u • basis x i = u := by
    simpa only [coordField,extend_self] using coframe_span hp u
  have conn (p q : Tangent M x) :
      ∑ i, coframe x i x p • leviCivita h (coordField x i) x q =
        leviCivita h (extend x q) x p := by
    have hh := congrArg (leviLinear h (diff_extend q)) (span p)
    simp only [map_sum,map_smul] at hh
    unfold coordField
    simp_rw [coordinate_symmetry h x q]
    exact hh
  rw [Finset.sum_add_distrib,conn,coordinate_symmetry h x v]
  apply coframe_ext
  intro i
  have he := covectorD_eval h ho hp (coframe_smooth i) (extend_smooth x v)
    (hy.mono (subset_univ _))
  simp only [dualD,nabla,extend_self] at he
  have eq : covectorD h (extend x v) (coframe x i) x (Y x) =
      -coframe x i x (leviCivita h (extend x v) x (Y x)) := by
    conv_lhs => rw [← span (Y x)]
    rw [← conn]
    simp only [map_sum,map_smul,covectorD_coframe,smul_neg,Finset.sum_neg_distrib]
  rw [eq] at he
  have hi (j) : coframe x i x (basis x j) = if j = i then 1 else 0 := by
    simpa only [coordField, extend_self] using coframe_basis hp i j
  rw [map_add]
  simp only [map_sum,map_smul,smul_eq_mul,hi,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  linarith

lemma double_variation {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (E A : ι → V) (G R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P Q : ι → ℝ → ℝ) (D F : ι → ℝ) (B : ι → ι → ℝ → ℝ)
    (hp : ∀ i, HasDerivWithinAt (P i) (D i) (Icc a b) t)
    (hq : ∀ i, HasDerivWithinAt (Q i) (F i) (Icc a b) t)
    (he : ∀ i j, B i j t = G (E i) (E j))
    (hb : ∀ i j, HasDerivWithinAt (B i j)
      (-2 * R (E i) (E j) + (G (A i) (E j) + G (E i) (A j))) (Icc a b) t) :
    let V₁ := ∑ i, P i t • E i
    let V₂ := ∑ j, Q j t • E j
    let W₁ := ∑ i, (D i • E i + P i t • A i)
    let W₂ := ∑ j, (F j • E j + Q j t • A j)
    HasDerivWithinAt (fun u => ∑ i, ∑ j, P i u * (Q j u * B i j u))
      (-2 * R V₁ V₂ + G W₁ V₂ + G V₁ W₂) (Icc a b) t := by
  dsimp only
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      (hp i).mul ((hq j).mul (hb i j))
  convert h using 1
  simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.mul_apply, he,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1200000 in
lemma metric_along (hab : a < b) (ht : t ∈ Icc a b) (hg : IsFlow g (Icc a b))
    (H : Generates (Icc a b) X φ) (x : M) (i j : Fin M.dim) :
    let y := φ t x
    let A := fun l => leviCivita (g t) (coordField y l) y (X t y)
    HasDerivWithinAt (fun u => (g u).g (φ u x) (coordField y i (φ u x)) (coordField y j (φ u x)))
      (-2 * ricci (g t) y (basis y i) (basis y j) +
        ((g t).g y (A i) (basis y j) + (g t).g y (basis y i) (A j))) (Icc a b) t := by
  let y := φ t x
  let U := (extChartAt M.model y).source
  let I := Icc a b
  let c := fun u => φ u x
  let Y := coordField y i
  let Z := coordField y j
  let F := fun r : ℝ × ℝ => (g r.1).g (c r.2) (Y (c r.2)) (Z (c r.2))
  have ho : IsOpen U := isOpen_extChartAt_source _
  have hy : y ∈ U := mem_extChartAt_source _
  have hY : VectorFieldOn M U Y := extend_smooth _ _
  have hZ : VectorFieldOn M U Z := extend_smooth _ _
  have hc := motion_smooth H x t ht
  have hu := uniqueDiffOn_Icc hab t ht
  have hd : DifferentiableWithinAt ℝ F (I ×ˢ I) (t,t) := by
    let K := fun r : ℝ × ℝ => (r.1,c r.2)
    have hk : ContMDiffWithinAt 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ).prod M.model) ∞ K
        (I ×ˢ I) (t,t) :=
      contDiffAt_fst.contMDiffAt.contMDiffWithinAt.prodMk
        (hc.comp (t,t) (f := Prod.snd) contDiffAt_snd.contMDiffAt.contMDiffWithinAt
          (fun _ hr => hr.2))
    have hm := hg.1 U ho Y Z hY hZ (t,y) ⟨ht,hy⟩
    have hh : ContMDiffWithinAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ) ∞ F (I ×ˢ I) (t,t) := by
      apply ContMDiffWithinAt.mono_of_mem_nhdsWithin
        (hm.comp (t,t) (f := K) (hk.mono (inter_subset_left (t := K ⁻¹' (I ×ˢ U))))
          (fun _ hr => hr.2))
      filter_upwards [eventually_mem_nhdsWithin,
        hk.continuousWithinAt (prod_mem_nhds (univ_mem) (ho.mem_nhds hy))]
        with r hr hr'
      exact ⟨hr,hr.1,hr'.2⟩
    exact hh.contDiffWithinAt.differentiableWithinAt (by simp)
  have hr := diagonal_derivative F I t hu ht hd
  have he : derivWithin (fun u => F (u,t)) I t =
      -2 * ricci (g t) y (Y y) (Z y) := (hg.2 t ht y (Y y) (Z y)).derivWithin hu
  have hs := (scalar_path hu (hc.mdifferentiableWithinAt (by simp))
    (diff_scalar_on ho hy ((g t).smooth U ho Y Z hY hZ))).derivWithin hu
  change derivWithin (fun u => F (t,u)) I t =
    d (fun z => (g t).g z (Y z) (Z z)) y (velocity c I t) at hs
  rw [he,hs,show velocity c I t = X t y from H.2 t ht x,compatible_coord] at hr
  have hi : Y y = basis y i := extend_self _ _
  have hj : Z y = basis y j := extend_self _ _
  rw [hi,hj] at hr
  exact hr

set_option maxHeartbeats 1800000 in
theorem movingMetric : MovingMetricRule := by
  intro M g a b X φ hb hab hg hX H t ht x v w
  let c := fun u => φ u x
  let y := c t
  let V := fun (v : Tangent M x) u => Pullback.push (φ u) x v
  let P := fun (v : Tangent M x) i u => coframe y i (c u) (V v u)
  let D := fun (v : Tangent M x) i =>
    d (fun z => coframe y i z (X t z)) y (V v t)
  let E := fun i => coordField y i
  let B := fun i j u => (g u).g (c u) (E i (c u)) (E j (c u))
  let A := fun i => leviCivita (g t) (E i) y (X t y)
  have he (i j) : B i j t = (g t).g y (basis y i) (basis y j) := by
    change (g t).g y (E i y) (E j y) = _
    simp only [E,coordField,extend_self]
  have h := double_variation (fun i => basis y i) A ((g t).g y) (ricciForm (g t) y)
    (P v) (P w) (D v) (D w) B
    (push_derivative hb hab ht hX H x v) (push_derivative hb hab ht hX H x w)
    he (metric_along hab ht hg H x)
  have hv (z : Tangent M x) : ∑ i, P z i t • basis y i = V z t := by
    simpa only [coordField,extend_self] using coframe_span (mem_extChartAt_source
      (I := M.model) y) (V z t)
  have hd (z : Tangent M x) : ∑ i, (D z i • basis y i + P z i t • A i) =
      leviCivita (g t) (X t) y (V z t) :=
    coframe_reconstruct (g t) y (V z t) (X t) (field_slice hX ht)
  dsimp only at h
  rw [hv,hv,hd,hd,(g t).symm y (V v t) (leviCivita (g t) (X t) y (V w t))] at h
  have heq : (fun u => (g u).g (c u) (V v u) (V w u)) =ᶠ[𝓝[Icc a b] t]
      fun u => ∑ i, ∑ j, P v i u * (P w j u * B i j u) := by
    filter_upwards [(motion_smooth H x t ht).continuousWithinAt
      (extChartAt_source_mem_nhds (I := M.model) y)] with u hu
    rw [← coframe_span hu (V v u), ← coframe_span hu (V w u)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_left_comm _ _ _
  exact h.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin ht)

end Motion

theorem selfSimilar : Specs.IndexGeometry.GEO12.SolitonFlow.selfSimilar :=
  selfSimilar_of_rule movingMetric

theorem flatThroughZero : Specs.IndexGeometry.GEO12.SolitonFlow.flatThroughZero :=
  flat_of_selfSimilar selfSimilar

end IndexGeometry.GEO12.SolitonFlow
