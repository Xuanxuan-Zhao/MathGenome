import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularFibreEvaluation
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularRadialInvariance
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularRadialGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianVariation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularFibreEvaluation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularRadialInvariance
/-! The connection preserving the tautological unit section and the angular transgression. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularForm

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.FrameData SmoothManifolds.MapData
open SmoothManifolds.TangentData (GlobalSmooth)
open P202.ConnectionData
open Geo0702.BundleData (IsMetricCompatible IsParallelSection)
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.ExteriorCalculus
  Specs.Geo0702.Euler.Pfaffian Specs.Geo0702.Euler.PfaffianAlgebra
  Specs.Geo0702.Euler.PfaffianVariation
open Geo0702.Euler.PfaffianLocalAlgebra (evalForm eval_injective)
open P202.Geometry.ConnectionForms (section_ext mulSection_apply section_add_apply
  section_smul_apply scalarDerivative_global act_one)
open Geo0702.Euler.AngularRadialGeometry
  (nonzeroSet_open projection_smooth pullbackMetric tautologicalSection
    metricPairing normalizedSection normalizedSection_isUnit sphereBundleGeometry)
open Module
open scoped Topology

universe u v

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

theorem correction_skew (g : SmoothFiberMetric B) (D : Connection B) (s : Section B)
    (X : Field S) (p : M) (x y : E p) :
    g.form p (correction g D s X p x) y = -g.form p x (correction g D s X p y) := by
  let θ := (D.cov X s).val p
  simp only [correction, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  change g.form p θ x * g.form p (s.val p) y - g.form p (s.val p) x * g.form p θ y =
    -(g.form p θ y * g.form p x (s.val p) - g.form p (s.val p) y * g.form p x θ)
  rw [g.symmetric p x (s.val p), g.symmetric p x θ]
  ring

theorem correction_on_unit (g : SmoothFiberMetric B) (D : Connection B)
    (hD : IsMetricCompatible D g.form) (s : Section B) (hs : ∀ p, g.form p (s.val p) (s.val p) = 1)
    (X : Field S) (p : M) :
    correction g D s X p (s.val p) = -(D.cov X s).val p := by
  have h := hD X s s p
  rw [show (fun q => g.form q (s.val q) (s.val q)) = (1 : GlobalSmooth S).val from
    funext hs, scalarDerivative_global, act_one] at h
  change 0 = g.form p ((D.cov X s).val p) (s.val p) +
    g.form p (s.val p) ((D.cov X s).val p) at h
  rw [← g.symmetric p ((D.cov X s).val p) (s.val p)] at h
  have hz : g.form p ((D.cov X s).val p) (s.val p) = 0 := by linarith
  simp [correction, hs p, hz]

section OrientationPullback

open Geo0702.FrameData (BundleOrientation)
open SmoothManifolds.BundleOperationsData (PullbackBundle)

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N} {f : N → M}

/-- A locally positive frame pulls back to a locally positive frame. -/
def pullbackOrientation (hf : IsSmoothMap T S f) (P : PullbackBundle B T f)
    (o : BundleOrientation B) : letI := P.space.topology; BundleOrientation P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun q => o.fiber (f q), ?_⟩
  intro q
  obtain ⟨U, hU, hq, e, he⟩ := o.local_positive (f q)
  let e' := P202.Geometry.PullbackConnections.pullFrame B f hf P hU e
  exact ⟨f ⁻¹' U, _, hq, e', fun z => he ⟨f z.val, z.property⟩⟩

end OrientationPullback

private def correctionSection (g : SmoothFiberMetric B) (s θ t : Section B) : Section B :=
  mulSection (metricPairing g θ t) s - mulSection (metricPairing g s t) θ

private theorem correctionSection_apply (g : SmoothFiberMetric B) (s θ t : Section B) (p : M) :
    (correctionSection g s θ t).val p =
      g.form p (θ.val p) (t.val p) • s.val p - g.form p (s.val p) (t.val p) • θ.val p := rfl

private def correctionLinear (g : SmoothFiberMetric B) (s : Section B) :
    Section B →ₗ[ℝ] Section B →ₗ[ℝ] Section B where
  toFun θ :=
    { toFun := correctionSection g s θ
      map_add' := by
        intro f h
        apply section_ext
        intro p
        simp only [correctionSection_apply, section_add_apply, map_add, add_smul]
        abel
      map_smul' := by
        intro c f
        apply section_ext
        intro p
        simp only [correctionSection_apply, section_smul_apply, map_smul, smul_eq_mul,
          mul_smul, RingHom.id_apply, smul_sub] }
  map_add' := by
    intro θ η
    apply LinearMap.ext
    intro f
    apply section_ext
    intro p
    change (correctionSection g s (θ + η) f).val p =
      ((correctionSection g s θ f) + (correctionSection g s η f)).val p
    simp only [correctionSection_apply, section_add_apply, map_add, LinearMap.add_apply,
      add_smul, smul_add]
    abel
  map_smul' := by
    intro c θ
    apply LinearMap.ext
    intro f
    apply section_ext
    intro p
    change (correctionSection g s (c • θ) f).val p = (c • correctionSection g s θ f).val p
    simp only [correctionSection_apply, section_smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_smul, smul_sub]
    simp only [← smul_assoc, smul_eq_mul, mul_comm]

private theorem correctionLinear_field_mul (g : SmoothFiberMetric B)
    (s θ t : Section B) (f : GlobalSmooth S) :
    correctionLinear g s (mulSection f θ) t = mulSection f (correctionLinear g s θ t) := by
  apply section_ext
  intro p
  change (correctionSection g s (mulSection f θ) t).val p =
    (mulSection f (correctionSection g s θ t)).val p
  simp only [correctionSection_apply, mulSection_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_smul, smul_sub]
  simp only [← smul_assoc, smul_eq_mul, mul_comm]

private theorem correctionLinear_section_mul (g : SmoothFiberMetric B)
    (s θ t : Section B) (f : GlobalSmooth S) :
    correctionLinear g s θ (mulSection f t) = mulSection f (correctionLinear g s θ t) := by
  apply section_ext
  intro p
  change (correctionSection g s θ (mulSection f t)).val p =
    (mulSection f (correctionSection g s θ t)).val p
  simp only [correctionSection_apply, mulSection_apply, map_smul, smul_eq_mul, mul_smul, smul_sub]

/-- Correct a connection by the skew endomorphism-valued form of a section. -/
def correctedConnection (g : SmoothFiberMetric B) (D : Connection B) (s : Section B) :
    Connection B where
  cov := D.cov + (correctionLinear g s).comp (D.cov.flip s)
  linear_field := by
    intro f X t
    change D.cov (mulSection f X) t + correctionLinear g s (D.cov (mulSection f X) s) t =
      mulSection f (D.cov X t + correctionLinear g s (D.cov X s) t)
    rw [D.linear_field, D.linear_field, correctionLinear_field_mul]
    apply section_ext
    intro p
    simp only [mulSection_apply, section_add_apply, smul_add]
  leibniz := by
    intro X f t
    change D.cov X (mulSection f t) + correctionLinear g s (D.cov X s) (mulSection f t) =
      mulSection (act S X f) t + mulSection f (D.cov X t + correctionLinear g s (D.cov X s) t)
    rw [D.leibniz, correctionLinear_section_mul]
    apply section_ext
    intro p
    simp only [mulSection_apply, section_add_apply, smul_add, add_assoc]

theorem correctedConnection_apply (g : SmoothFiberMetric B) (D : Connection B) (s : Section B)
    (X : Field S) (t : Section B) (p : M) :
    ((correctedConnection g D s).cov X t).val p =
      (D.cov X t).val p + correction g D s X p (t.val p) := rfl

theorem correctedConnection_metric (g : SmoothFiberMetric B) (D : Connection B)
    (hD : IsMetricCompatible D g.form) (s : Section B) :
    IsMetricCompatible (correctedConnection g D s) g.form := by
  intro X t v p
  rw [hD X t v p, correctedConnection_apply, correctedConnection_apply]
  simp only [map_add, LinearMap.add_apply, correction_skew]
  ring

theorem correctedConnection_parallel (g : SmoothFiberMetric B) (D : Connection B)
    (hD : IsMetricCompatible D g.form) (s : Section B)
    (hs : ∀ p, g.form p (s.val p) (s.val p) = 1) :
    IsParallelSection (correctedConnection g D s) s := by
  intro X
  apply section_ext
  intro p
  rw [correctedConnection_apply, correction_on_unit g D hD s hs]
  simp

private def metricDefect (g : SmoothFiberMetric B) (D : Connection B) (X : Field S)
    (p : M) (s t : Section B) : ℝ :=
  (act S X (metricPairing g s t)).val p -
    (g.form p ((D.cov X s).val p) (t.val p) + g.form p (s.val p) ((D.cov X t).val p))

private theorem metricDefect_symm (g : SmoothFiberMetric B) (D : Connection B)
    (X : Field S) (p : M) (s t : Section B) :
    metricDefect g D X p s t = metricDefect g D X p t s := by
  have h : metricPairing g s t = metricPairing g t s := Subtype.ext (funext fun q =>
    g.symmetric q _ _)
  unfold metricDefect
  rw [h, g.symmetric p ((D.cov X s).val p), g.symmetric p (s.val p)]
  ring

private theorem metricDefect_congr (g : SmoothFiberMetric B) (D : Connection B)
    (X : Field S) (p : M) {s s' t : Section B}
    (h : ∀ᶠ q in 𝓝 p, s.val q = s'.val q) :
    metricDefect g D X p s t = metricDefect g D X p s' t := by
  have hs : (D.cov X s).val p = (D.cov X s').val p := by
    rw [← P202.Geometry.ConnectionForms.pointDerivative_global B D,
      ← P202.Geometry.ConnectionForms.pointDerivative_global B D]
    rw [P202.Geometry.ConnectionForms.pointDerivative_congr B D _ _ p
      ⟨s, Filter.Eventually.of_forall fun _ => rfl⟩ h]
  unfold metricDefect
  rw [hs, h.self_of_nhds]
  rw [P202.Geometry.ConnectionForms.act_congr X (metricPairing g s t)
    (metricPairing g s' t) p]
  filter_upwards [h] with q hq
  change g.form q (s.val q) (t.val q) = g.form q (s'.val q) (t.val q)
  rw [hq]

private theorem metricDefect_add (g : SmoothFiberMetric B) (D : Connection B)
    (X : Field S) (p : M) (s s' t : Section B) :
    metricDefect g D X p (s+s') t = metricDefect g D X p s t + metricDefect g D X p s' t := by
  have h : metricPairing g (s+s') t = metricPairing g s t + metricPairing g s' t := by
    apply Subtype.ext
    funext q
    change g.form q (s.val q + s'.val q) (t.val q) =
      g.form q (s.val q) (t.val q) + g.form q (s'.val q) (t.val q)
    simp
  unfold metricDefect
  rw [h, map_add, map_add]
  simp only [section_add_apply, map_add, LinearMap.add_apply, Subalgebra.coe_add, Pi.add_apply]
  ring

private theorem metricDefect_mul (g : SmoothFiberMetric B) (D : Connection B)
    (X : Field S) (p : M) (f : GlobalSmooth S) (s t : Section B) :
    metricDefect g D X p (mulSection f s) t = f.val p * metricDefect g D X p s t := by
  have h : metricPairing g (mulSection f s) t = f * metricPairing g s t := by
    apply Subtype.ext
    funext q
    change g.form q (f.val q • s.val q) (t.val q) = f.val q * g.form q (s.val q) (t.val q)
    simp
  unfold metricDefect
  rw [h, Derivation.leibniz, D.leibniz]
  simp only [section_add_apply, mulSection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  change f.val p * (act S X (metricPairing g s t)).val p +
    g.form p (s.val p) (t.val p) * (act S X f).val p - _ = _
  ring

private theorem metricDefect_sum_zero (g : SmoothFiberMetric B) (D : Connection B)
    (X : Field S) (p : M) {κ : Type*} (I : Finset κ) (s : κ → Section B) (t : Section B)
    (hs : ∀ j ∈ I, metricDefect g D X p (s j) t = 0) :
    metricDefect g D X p (∑ j ∈ I, s j) t = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h := metricDefect_add g D X p 0 0 t
    simp only [zero_add] at h
    simp only [Finset.sum_empty]
    linarith
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, metricDefect_add, hs j (Finset.mem_insert_self _ _),
      ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)), zero_add]

section MetricPullback

open SmoothManifolds.BundleOperationsData (PullbackBundle)
open P202.Geometry.PullbackConnections (pullSection pullScalar scalar_chain section_germ_expansion)

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N} {f : N → M}

theorem pullback_metricCompatible (hf : IsSmoothMap T S f) (P : PullbackBundle B T f)
    (g : SmoothFiberMetric B) (C : Connection B) (hC : IsMetricCompatible C g.form) :
    letI := P.space.topology
    IsMetricCompatible (P202.Geometry.PullbackConnections.pullback B f hf P C)
      (pullbackMetric hf P g).form := by
  let := P.space.topology
  let D := P202.Geometry.PullbackConnections.pullback B f hf P C
  let g' := pullbackMetric hf P g
  intro X s t p
  change scalarDerivative T (metricPairing g' s t).val p (X.val p) = _
  rw [scalarDerivative_global]
  apply sub_eq_zero.mp
  change metricDefect g' D X p s t = 0
  have on_pull (e e' : Section B) : metricDefect g' D X p
      (pullSection B f hf P e) (pullSection B f hf P e') = 0 := by
    have hp : metricPairing g' (pullSection B f hf P e) (pullSection B f hf P e') =
        pullScalar f hf (metricPairing g e e') := rfl
    let v := SmoothManifolds.differential T S f hf p (X.val p)
    obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle S) (f p) v
    have hpull (w : Section B) : (D.cov X (pullSection B f hf P w)).val p =
        (C.cov Y w).val (f p) := by
      have h := (P202.Geometry.PullbackConnections.pullback_isPullback B f hf P C)
        X w (pullSection B f hf P w) (fun _ => rfl) p
      rw [← show Y.val (f p) = SmoothManifolds.differential T S f hf p (X.val p) from hY,
        P202.Geometry.ConnectionForms.pointDerivative_global] at h
      exact h
    unfold metricDefect
    rw [hp, scalar_chain, hpull, hpull]
    change scalarDerivative S (metricPairing g e e').val (f p)
      (SmoothManifolds.differential T S f hf p (X.val p)) - _ = 0
    rw [← show Y.val (f p) = SmoothManifolds.differential T S f hf p (X.val p) from hY]
    exact sub_eq_zero.mpr (hC Y e e' (f p))
  obtain ⟨c, e, hs⟩ := section_germ_expansion B f hf P s p
  rw [metricDefect_congr g' D X p hs]
  apply metricDefect_sum_zero
  intro i _
  rw [metricDefect_mul, metricDefect_symm]
  obtain ⟨c', e', ht⟩ := section_germ_expansion B f hf P t p
  rw [metricDefect_congr g' D X p ht]
  suffices hzero : metricDefect g' D X p (∑ j, mulSection (c' j) (pullSection B f hf P (e' j)))
      (pullSection B f hf P (e i)) = 0 by rw [hzero, mul_zero]
  apply metricDefect_sum_zero
  intro j _
  rw [metricDefect_mul, on_pull, mul_zero]

end MetricPullback

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian
open private eval_wedge eval_wedgeProduct eval_degree_cast pairEquiv pairEquiv_left pairEquiv_right
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

theorem pfaffian_eq_zero_of_zero_row_column {m : ℕ} (F : SquareForms S (2*m) 2)
    (j : Fin (2*m)) (hr : ∀ i, F j i = 0) (hc : ∀ i, F i j = 0) :
    pfaffianValue F = 0 := by
  apply eval_injective
  intro p
  unfold pfaffianValue
  let hdeg : (∑ _ : Fin m, 2) = 2*m := by simp [Nat.mul_comm]
  rw [eval_degree_cast p hdeg]
  simp only [polarizedPfaffianValue, map_smul, map_sum, map_zero, eval_wedgeProduct]
  suffices hz : ∀ σ : Equiv.Perm (Fin (2*m)),
      (List.ofFn fun i => evalForm p 2 (F (σ (rowOfPair i)) (σ (columnOfPair i)))).prod = 0 by
    simp [hz]
  intro σ
  obtain ⟨⟨i,k⟩, hi⟩ := (pairEquiv m).surjective (σ.symm j)
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨i, ?_⟩
  fin_cases k
  · change pairEquiv m ⟨i, (0 : Fin 2)⟩ = σ.symm j at hi
    have h : σ (rowOfPair i) = j := by
      rw [← pairEquiv_left, hi, σ.apply_symm_apply]
    simp [h, hr]
  · change pairEquiv m ⟨i, (1 : Fin 2)⟩ = σ.symm j at hi
    have h : σ (columnOfPair i) = j := by
      rw [← pairEquiv_right, hi, σ.apply_symm_apply]
    simp [h, hc]

theorem connectionMatrix_zero_column {U : Set M} {hU : IsOpen U}
    (D : Connection B) (s : Section B) (hs : IsParallelSection D s)
    (e : LocalFrame B U hU) (j : Fin r) (he : ∀ p : U, e.section_ j p = s.val p)
    (i : Fin r) : connectionMatrixValue D e i j = 0 := by
  apply Subtype.ext
  funext p
  have hderiv : pointDerivative D s.val p.val = 0 := by
    ext v
    obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle S) p.val v
    rw [← hX, P202.Geometry.ConnectionForms.pointDerivative_global, hs X]
    rfl
  have hcongr : pointDerivative D (SmoothManifolds.SectionExtension.totalSection (E := E) (e.section_ j))
      p.val = pointDerivative D s.val p.val := by
    have h : ∀ᶠ q in 𝓝 p.val,
        s.val q = SmoothManifolds.SectionExtension.totalSection (E := E) (e.section_ j) q := by
      filter_upwards [hU.mem_nhds p.property] with q hq
      rw [SmoothManifolds.SectionExtension.totalSection_of_mem (E := E) _ q hq, he]
    exact P202.Geometry.ConnectionForms.pointDerivative_congr B D _ _ p.val ⟨s, h⟩ (Filter.Eventually.mono h fun _ hq => hq.symm)
  change (exteriorPower.oneEquiv ℝ _).symm
    ((connectionForm D e p i j).comp _) = 0
  simp [connectionForm, hcongr, hderiv]

/-- In a positive orthonormal frame containing a parallel section, the
curvature has both a zero row and a zero column. -/
theorem pfaffian_zero_in_parallel_frame {m : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E} {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric A) (o : Geo0702.FrameData.BundleOrientation A)
    (D : Connection A) (hD : IsMetricCompatible D g.form) (s : Section A)
    (hs : IsParallelSection D s) (e : LocalFrame A U hU)
    (he : isPositiveOrthonormalValue g o e) (j : Fin (2*m))
    (hj : ∀ p : U, e.section_ j p = s.val p) :
    pfaffianValue (curvatureMatrixValue (connectionMatrixValue D e)) = 0 := by
  have hc := fun i => connectionMatrix_zero_column D s hs e j hj i
  have hr (i : Fin (2*m)) : connectionMatrixValue D e j i = 0 := by
    rw [Geo0702.Euler.Pfaffian.connectionMatrix_skew g o D hD e he j i, hc]
    exact neg_zero (G := smoothFormValue (frameDomainValue S U hU).manifold 1)
  apply pfaffian_eq_zero_of_zero_row_column _ j
  · intro i
    apply eval_injective
    intro p
    simp [curvatureMatrixValue, matrixWedgeValue, hr]
    apply Finset.sum_eq_zero
    intro k _
    change evalForm p (1+1) (wedgeValue (0 : smoothFormValue _ 1)
      (connectionMatrixValue D e k i)) = 0
    rw [eval_wedge, map_zero, zero_mul]
  · intro i
    apply eval_injective
    intro p
    simp [curvatureMatrixValue, matrixWedgeValue, hc]
    apply Finset.sum_eq_zero
    intro k _
    change evalForm p (1+1) (wedgeValue (connectionMatrixValue D e i k)
      (0 : smoothFormValue _ 1)) = 0
    rw [eval_wedge, map_zero, mul_zero]

section AdaptedFrame

open private restrictLocalFrame gramVector_eq gramVector_ne_zero normalizedBasis
  normalizedBasis_apply normalizedBasis_orientation normalizedBasis_ortho gramVector
  gramSection_smoothAt smoothMetric_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private theorem det_replace_column {V : Type u} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin r) ℝ V) (j : Fin r) (w : V) :
    e.det (Function.update e j w) = e.repr w j := by
  rw [Basis.det_apply, Basis.toMatrix_update, Basis.toMatrix_self]
  have h (k : Fin r) : ∑ i : Fin r, e.repr w i • (1 : Matrix (Fin r) (Fin r) ℝ) k i =
      e.repr w k := by simp [Matrix.one_apply, smul_eq_mul]
  conv_lhs => rw [← funext h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private def replaceFrameColumn {V : Type u} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin r) ℝ V) (j : Fin r) (w : V) (hw : e.repr w j ≠ 0) :
    {b : Basis (Fin r) ℝ V // (b : Fin r → V) = Function.update e j w} := by
  let f := Function.update (e : Fin r → V) j w
  have hdet : (e.toMatrix f).det ≠ 0 := by
    rw [← Basis.det_apply, det_replace_column]
    exact hw
  have hf : LinearIndependent ℝ f := by
    have hc : (e.toMatrix f).col = fun i => e.equivFun (f i) := by
      funext i k
      rfl
    have hi := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    rw [hc] at hi
    exact hi.of_comp e.equivFun.toLinearMap
  letI := e.finiteDimensional_of_finite
  have hdim : Fintype.card (Fin r) = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis e).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' f hf hdim,
    coe_basisOfLinearIndependentOfCardEqFinrank' f hf hdim⟩

private def reindexLocalFrame {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) (τ : Equiv.Perm (Fin r)) : LocalFrame B U hU :=
  ⟨fun j => e.section_ (τ.symm j), fun q => (e.basis q).reindex τ,
    fun q j => by simpa using e.basis_eq q (τ.symm j), fun j => e.smooth (τ.symm j)⟩

private def normalizeFrame {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (e : LocalFrame B U hU) : LocalFrame B U hU := by
  let N (q : U) := normalizedBasis (g.form q.val) (g.symmetric q.val) (g.positive q.val)
    (e.basis q)
  refine ⟨fun j q => N q j, N, fun _ _ => rfl, ?_⟩
  intro j q
  obtain ⟨i, hi⟩ := B.covers q.val
  apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates B U hU i _ q hi
  let s (y : U) := gramVector (g.form y.val) (g.symmetric y.val) (g.positive y.val) (e.basis y) j
  let a (y : U) := g.form y.val (s y) (s y)
  have hs := gramSection_smoothAt g e hi j
  have ha := smoothMetric_apply (g := g) hi hs hs
  have hinv : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U hU)
      (fun y => (Real.sqrt (a y))⁻¹) q :=
    ha.postcompOn (h := fun x => (Real.sqrt x)⁻¹) (s := Set.Ioi 0) isOpen_Ioi
      (g.positive q.val _ (gramVector_ne_zero _ _ _ _ _)) (fun x hx =>
        ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv (ne_of_gt (Real.sqrt_pos.2 hx))).contDiffWithinAt)
  apply ((hinv.prod hs).postcomp (contDiff_fst.smul contDiff_snd)).congr
  have hOpen : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
    (B.trivialization i).open_baseSet
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hi)]
    with y hy
  let L := B.fiberCoordinates i y.val hy
  change (Real.sqrt (a y))⁻¹ • L (s y) = L (N y j)
  rw [normalizedBasis_apply, map_smul]

private theorem normalizeFrame_orientation {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (e : LocalFrame B U hU) (q : U) :
    ((normalizeFrame g e).basis q).orientation = (e.basis q).orientation :=
  normalizedBasis_orientation _ _ _ _

private theorem normalizeFrame_first {U : Set M} {hU : IsOpen U}
    [NeZero r] (g : SmoothFiberMetric B) (e : LocalFrame B U hU) (q : U)
    (hq : g.form q.val (e.basis q 0) (e.basis q 0) = 1) :
    (normalizeFrame g e).basis q 0 = e.basis q 0 := by
  change normalizedBasis _ _ _ _ 0 = _
  rw [normalizedBasis_apply]
  have h : gramVector (g.form q.val) (g.symmetric q.val) (g.positive q.val) (e.basis q) 0 =
      e.basis q 0 := by
    have he : Finset.Iio (0 : Fin r) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi =>
      Fin.not_lt_zero i (Finset.mem_Iio.mp hi))
    rw [gramVector_eq, he, Finset.sum_empty, sub_zero]
  rw [h, hq, Real.sqrt_one, inv_one, one_smul]

/-- Near each point, a positive orthonormal frame contains a parallel unit
section, with the choice of sign made on that neighborhood. -/
private theorem adaptedParallelFrame {m : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric A) (o : Geo0702.FrameData.BundleOrientation A)
    (D : Connection A) (s : Section A) (hs : IsParallelSection D s)
    (hu : ∀ q, g.form q (s.val q) (s.val q) = 1) (p : M) :
    ∃ (U : Set M) (hU : IsOpen U) (_ : p ∈ U)
      (e : LocalFrame A U hU) (j : Fin (2*m)) (t : Section A),
      IsParallelSection D t ∧ isPositiveOrthonormalValue g o e ∧
        ∀ q : U, e.section_ j q = t.val q := by
  classical
  let _ : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨U, hU, hp, e, he⟩ := o.local_positive p
  let x : U := ⟨p, hp⟩
  have hsne : s.val p ≠ 0 := by
    intro h
    simpa [h] using hu p
  obtain ⟨j, hj⟩ : ∃ j, (e.basis x).repr (s.val p) j ≠ 0 := by
    by_contra! h
    exact hsne ((e.basis x).repr.injective (by ext i; simpa using h i))
  let c : ℝ := if 0 < (e.basis x).repr (s.val p) j then 1 else -1
  let t : Section A := c • s
  have hc : c * c = 1 := by dsimp [c]; split <;> norm_num
  have ht : IsParallelSection D t := by
    intro X
    change D.cov X (c • s) = 0
    rw [map_smul, hs X, smul_zero]
  have htu (q : M) : g.form q (t.val q) (t.val q) = 1 := by
    change g.form q ((c • s).val q) ((c • s).val q) = 1
    rw [section_smul_apply]
    simp [map_smul, LinearMap.smul_apply, hu q, smul_eq_mul, hc]
  let f (q : U) := (e.basis q).repr (t.val q.val) j
  have hf : Continuous f := by
    have hts := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
      S.smoothStructure.val A.totalManifold.smoothStructure.val
      (fun p => (⟨p, t.val p⟩ : Bundle.TotalSpace (Euclidean (2*m)) E)) U hU).mp
      (fun p _ => t.property p)
    have h := (SmoothManifolds.Frames.smooth_section_iff_coefficients A U hU e
      (fun q => t.val q.val)).mp hts j
    exact continuous_iff_continuousAt.mpr (fun q => (h q).1)
  have hfx : 0 < f x := by
    change 0 < (e.basis x).repr ((c • s).val p) j
    rw [section_smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    dsimp [c]
    split <;> rename_i h
    · simpa using h
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hj)
  let W : Set U := f ⁻¹' Set.Ioi 0
  have hW : IsOpen W := isOpen_Ioi.preimage hf
  let V : Set M := Subtype.val '' W
  have hV : IsOpen V := hU.isOpenMap_subtype_val W hW
  have hpV : p ∈ V := ⟨x, hfx, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact z.property
  let b := restrictLocalFrame (hV := hV) e hVU
  have hpos (q : V) : 0 < (b.basis q).repr (t.val q.val) j := by
    obtain ⟨z, hz, heq⟩ := q.property
    have hq : (⟨q.val, hVU q.property⟩ : U) = z := Subtype.ext heq.symm
    change 0 < f ⟨q.val, hVU q.property⟩
    rwa [hq]
  let a (q : V) := replaceFrameColumn (b.basis q) j (t.val q.val) (hpos q).ne'
  let d : LocalFrame A V hV := {
    section_ := fun k q => (a q).val k
    basis := fun q => (a q).val
    basis_eq := fun _ _ => rfl
    smooth := by
      intro k
      by_cases hk : k = j
      · subst k
        have h : (fun q : V => (a q).val j) = fun q : V => t.val q.val := by
          funext q
          exact (congrFun (a q).property j).trans (Function.update_self _ _ _)
        have heq : (fun q : V => (⟨q.val, (a q).val j⟩ :
            Bundle.TotalSpace (Euclidean (2*m)) E)) =
            (fun q : V => ⟨q.val, t.val q.val⟩) := by
          funext q
          rw [congrFun h q]
        rw [heq]
        exact (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
          S.smoothStructure.val A.totalManifold.smoothStructure.val
          (fun p => (⟨p, t.val p⟩ : Bundle.TotalSpace (Euclidean (2*m)) E)) V hV).mp
          (fun p _ => t.property p)
      · have h : (fun q : V => (a q).val k) = b.section_ k := by
          funext q
          exact (congrFun (a q).property k).trans
            ((Function.update_of_ne hk _ _).trans (b.basis_eq q k))
        have heq : (fun q : V => (⟨q.val, (a q).val k⟩ :
            Bundle.TotalSpace (Euclidean (2*m)) E)) =
            (fun q : V => ⟨q.val, b.section_ k q⟩) := by
          funext q
          rw [congrFun h q]
        rw [heq]
        exact b.smooth k }
  have hd (q : V) : (d.basis q).orientation = o.fiber q.val := by
    have hh : 0 < (b.basis q).det (d.basis q) := by
      change 0 < (b.basis q).det (a q).val
      rw [(a q).property, det_replace_column]
      exact hpos q
    exact ((Basis.orientation_eq_iff_det_pos _ _).2 hh).symm.trans
      (he ⟨q.val, hVU q.property⟩)
  let σ := Equiv.swap j (0 : Fin (2*m))
  have hσ : σ j = 0 := Equiv.swap_apply_left _ _
  have hσ' : σ.symm 0 = j := σ.symm_apply_eq.mpr hσ.symm
  let d' := reindexLocalFrame d σ
  let d'' := normalizeFrame g d'
  let k := reindexLocalFrame d'' σ.symm
  refine ⟨V, hV, hpV, k, j, t, ht, ?_, ?_⟩
  · intro q
    constructor
    · intro i l
      change g.form q.val (((d''.basis q).reindex σ.symm) i)
        (((d''.basis q).reindex σ.symm) l) = _
      simp only [Basis.reindex_apply, Equiv.symm_symm]
      rw [show g.form q.val (d''.basis q (σ i)) (d''.basis q (σ l)) =
          if σ i = σ l then 1 else 0 from normalizedBasis_ortho _ _ _ _ _ _]
      simp
    · change ((d''.basis q).reindex σ.symm).orientation = _
      rw [Basis.orientation_reindex, normalizeFrame_orientation]
      change Orientation.reindex ℝ (E q.val) σ.symm ((d.basis q).reindex σ).orientation = _
      rw [← Basis.orientation_reindex]
      have hre : ((d.basis q).reindex σ).reindex σ.symm = d.basis q := by
        ext i
        simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      rw [hre]
      exact hd q
  · intro q
    have hh : d'.basis q 0 = t.val q.val := by
      change ((d.basis q).reindex σ) 0 = _
      rw [Basis.reindex_apply, hσ']
      exact (congrFun (a q).property j).trans (Function.update_self _ _ _)
    change d''.basis q (σ j) = _
    rw [hσ, normalizeFrame_first g d' q (by rw [hh, htu]), hh]

end AdaptedFrame

section EulerDerivative

open Geo0702.FrameData (BundleOrientation)
open Geo0702.Euler.EulerGlobalAssembly (positiveDomain_cover globalEuler)
open Geo0702.Euler.EulerFrameComparison (ambientField_pullback ambientField)

/-- A cover by positive orthonormal frames containing a parallel section
forces the Pfaffian to vanish in every positive orthonormal frame. -/
theorem pfaffian_zero_of_parallel_frame_cover {m : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric A) (o : BundleOrientation A) (D : Connection A)
    (hD : IsMetricCompatible D g.form)
    (hcover : ∀ p : M, ∃ (U : Set M) (hU : IsOpen U) (_ : p ∈ U)
      (e : LocalFrame A U hU) (j : Fin (2*m)) (s : Section A),
      IsParallelSection D s ∧ isPositiveOrthonormalValue g o e ∧
        ∀ q : U, e.section_ j q = s.val q) :
    ∀ U hU (e : LocalFrame A U hU), isPositiveOrthonormalValue g o e →
      pfaffianValue (curvatureMatrixValue (connectionMatrixValue D e)) = 0 := by
  obtain ⟨η, ⟨hη, _⟩, _⟩ := globalEuler hm g o D hD
  have hzero : η = 0 := by
    apply Subtype.ext
    funext p
    obtain ⟨U, hU, hp, e, j, s, hs, he, hsec⟩ := hcover p
    let O := frameDomainValue S U hU
    have hr := hη U hU e he
    change pullbackValue Subtype.val O.smooth_inclusion (2*m) η =
      eulerFormValue (curvatureMatrixValue (connectionMatrixValue D e)) at hr
    rw [eulerFormValue, pfaffian_zero_in_parallel_frame g o D hD s hs e he j hsec, smul_zero] at hr
    have hr' := hr.trans ((pullbackValue Subtype.val O.smooth_inclusion (2*m)).map_zero.symm)
    have h := (ambientField_pullback (U := ⟨U,hU⟩) O η).symm.trans
      ((congrArg (fun γ => ambientField (U := ⟨U,hU⟩) O γ) hr').trans
        (ambientField_pullback (U := ⟨U,hU⟩) O 0))
    exact congrFun h ⟨p,hp⟩
  intro U hU e he
  have h := hη U hU e he
  change _ = ((2 * Real.pi)^m)⁻¹ • pfaffianValue
    (curvatureMatrixValue (connectionMatrixValue D e)) at h
  rw [hzero, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (inv_ne_zero (pow_ne_zero m (mul_ne_zero two_ne_zero Real.pi_ne_zero)))

/-- A metric connection preserving a unit section has zero Euler Pfaffian. -/
theorem pfaffian_zero_of_parallel_unit {m : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric A) (o : BundleOrientation A)
    (D : Connection A) (hD : IsMetricCompatible D g.form)
    (s : Section A) (hs : IsParallelSection D s)
    (hu : ∀ q, g.form q (s.val q) (s.val q) = 1) :
    ∀ U hU (e : LocalFrame A U hU), isPositiveOrthonormalValue g o e →
      pfaffianValue (curvatureMatrixValue (connectionMatrixValue D e)) = 0 :=
  pfaffian_zero_of_parallel_frame_cover hm g o D hD (adaptedParallelFrame hm g o D s hs hu)

private theorem eq_of_positive_frame_restrictions {m k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E}
    (g : SmoothFiberMetric A) (o : BundleOrientation A) {α β : smoothFormValue S k}
    (h : ∀ (U : Set M) (hU : IsOpen U) (e : LocalFrame A U hU),
      isPositiveOrthonormalValue g o e →
      pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion k α =
        pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion k β) :
    α = β := by
  apply Subtype.ext
  funext p
  obtain ⟨i, hp⟩ := positiveDomain_cover g o p
  let O := frameDomainValue S i.1 i.1.isOpen
  have h' := congrArg (fun γ => ambientField O γ) (h i.1 i.1.isOpen i.2.val i.2.property)
  rw [ambientField_pullback, ambientField_pullback] at h'
  exact congrFun h' ⟨p, hp⟩

private theorem transgression_neg_pullback_of_pfaffian_zero
    {n l m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold l b N} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {A : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric A) (o : BundleOrientation A)
    (C : Connection A) (hC : IsMetricCompatible C g.form)
    (f : N → M) (hf : IsSmoothMap T S f) :
    let P := P202.PullbackData.bundle A T f hf
    letI := P.space.topology
    let D := P202.Geometry.PullbackConnections.pullback A f hf P C
    ∀ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
      (D₁ : Connection P.space.bundle),
      IsMetricCompatible D g'.form → IsMetricCompatible D₁ g'.form →
      (∀ q, g'.form q = g.form (f q)) →
      (∀ q, o'.fiber q = o.fiber (f q)) →
      (∀ U hU (e : LocalFrame P.space.bundle U hU), isPositiveOrthonormalValue g' o' e →
        pfaffianValue (curvatureMatrixValue (connectionMatrixValue D₁ e)) = 0) →
      ∃ (ω : smoothFormValue S (2*m)) (Ψ : smoothFormValue T (2*m-1)),
        IsEulerForm hm g o C hC ω ∧
        (∀ U hU (e : LocalFrame P.space.bundle U hU), isPositiveOrthonormalValue g' o' e →
          IsPolynomialIntegral (2*m-1) (fun t =>
            let A₀ := connectionMatrixValue D e
            let A₁ := connectionMatrixValue D₁ e
            angularIntegrand hm (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t)))
            (pullbackValue Subtype.val (frameDomainValue T U hU).smooth_inclusion (2*m-1) Ψ)) ∧
        cast (congrArg (smoothFormValue T) (by omega : (2*m-1)+1 = 2*m))
          (exteriorDerivativeValue T (2*m-1) Ψ) = -pullbackValue f hf (2*m) ω := by
  let P := P202.PullbackData.bundle A T f hf
  let := P.space.topology
  dsimp only
  intro g' o' D₁ hD hD₁ hg ho hpf
  obtain ⟨ω, ⟨hω, _⟩, _⟩ := globalEuler hm g o C hC
  have hn := Geo0702.Euler.EulerPullbackNaturality.naturalEuler hm g o C hC f hf
    g' o' hD hg ho ω hω
  obtain ⟨e₀, e₁, _, _, Ψ, he₀, he₁, hΨ, hd, _⟩ :=
    Geo0702.Euler.PfaffianVariation.transgression hm g' o' _ D₁ hD hD₁
  have h0 : e₀ = pullbackValue f hf (2*m) ω := by
    apply eq_of_positive_frame_restrictions g' o'
    intro U hU e he
    exact (he₀ U hU e he).trans (hn U hU e he).symm
  have h1 : e₁ = 0 := by
    apply eq_of_positive_frame_restrictions g' o'
    intro U hU e he
    rw [he₁ U hU e he, map_zero]
    change ((2 * Real.pi)^m)⁻¹ • pfaffianValue
      (curvatureMatrixValue (connectionMatrixValue D₁ e)) = 0
    rw [hpf U hU e he, smul_zero]
  refine ⟨ω, Ψ, hω, ?_, ?_⟩
  · intro U hU e he
    cases m with
    | zero => omega
    | succ m =>
      simpa only [angularIntegrand] using hΨ U hU e he
  · rw [hd, h0, h1]
    exact zero_sub (pullbackValue f hf (2*m) ω)

end EulerDerivative

set_option maxHeartbeats 1500000 in
/-- Assemble the angular transgression from the tautological connection and the
fibre evaluation and radial invariance statements. -/
theorem angularForm_conditional
    (fibreEvaluation :
      Specs.Geo0702.Euler.AngularFibreEvaluation.angularFibreAreaType.{u,v})
    (radialInvariance :
      Specs.Geo0702.Euler.AngularRadialInvariance.radialPullbackEqType.{u,v}) :
    angularFormType.{u,v} := by
  intro n m a M _ S ι E _ _ _ B hm g o C hC
  let hU := nonzeroSet_open B
  let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
  let p : Punctured (r := 2*m) (E := E) → M := projection
  let hp : IsSmoothMap T S p := projection_smooth B hU
  let P := P202.PullbackData.bundle B T p hp
  let := P.space.topology
  let g' := pullbackMetric hp P g
  let o' := pullbackOrientation hp P o
  let D := P202.Geometry.PullbackConnections.pullback B p hp P C
  have hD : IsMetricCompatible D g'.form := pullback_metricCompatible hp P g C hC
  let s₀ := tautologicalSection hU P
  have hs₀ : ∀ z, s₀.val z ≠ 0 := fun z => z.property
  let s := normalizedSection g' s₀ hs₀
  let D₁ := correctedConnection g' D s
  have hD₁ : IsMetricCompatible D₁ g'.form := correctedConnection_metric g' D hD s
  have hg : ∀ z, g'.form z = g.form (projection z) := fun _ => rfl
  have ho : ∀ z, o'.fiber z = o.fiber (projection z) := fun _ => rfl
  have hs : ∀ z, s.val z = normalizedVector g z := fun _ => rfl
  have hskew := correction_skew g' D s
  have hcorr := correctedConnection_apply g' D s
  have hunit : ∀ z, g'.form z (s.val z) (s.val z) = 1 :=
    normalizedSection_isUnit g' s₀ hs₀
  have hparallel : IsParallelSection D₁ s := correctedConnection_parallel g' D hD s hunit
  have hpf (U : Set (Punctured (r := 2*m) (E := E))) (hV : IsOpen U)
      (e : LocalFrame P.space.bundle U hV) (he : isPositiveOrthonormalValue g' o' e) :
      pfaffianValue (m := m) (curvatureMatrixValue (connectionMatrixValue D₁ e)) = 0 :=
    pfaffian_zero_of_parallel_unit hm g' o' D₁ hD₁ s hparallel hunit U hV e he
  refine ⟨hU, hp, g', o', s, D₁, hD, hD₁, hg, ho, hs, hskew, hcorr, hparallel, hpf, ?_⟩
  have htrans :=
    transgression_neg_pullback_of_pfaffian_zero (S := S) (T := T) (A := B) hm g o C hC p hp
      g' o' D₁ hD hD₁ hg ho hpf
  rcases htrans with ⟨ω, Ψ, hω, hintegral, hd⟩
  refine ⟨ω, Ψ, hω, hintegral, hd, ?_, ?_⟩
  · have hSphere := sphereBundleGeometry (B := B) hm g hU
    rcases hSphere with ⟨Q, hQ, hr⟩
    have hInv := radialInvariance (B := B) hm g o C hU hp g' o' s D₁ Ψ hg ho hs hcorr hintegral
    rcases hInv with ⟨hrr, hinv⟩
    let ψ : smoothFormValue Q (2*m-1) := pullbackValue Subtype.val hQ.1 (2*m-1) Ψ
    refine ⟨Q, hQ, hr, ψ, ?_⟩
    exact hinv.trans (Geo0702.Euler.EulerFrameComparison.pullback_comp_equality
      (S := T) (T := Q) (D := T) (radialProjection g) Subtype.val hr hQ.1 hrr (2*m-1) Ψ).symm
  · exact fibreEvaluation (B := B) hm g o C hU hp g' o' s D₁ Ψ hg ho hs hcorr hintegral

end Geo0702.Euler.AngularForm

universe v8_closure_44cfaa79b044e67a_u0 v8_closure_44cfaa79b044e67a_u1
theorem _root_.«Geo0702».«Euler».«AngularForm».«angularForm» : _root_.«Specs».«Geo0702».«Euler».«AngularForm».«angularFormType».{v8_closure_44cfaa79b044e67a_u0, v8_closure_44cfaa79b044e67a_u1} :=
  @_root_.«Geo0702».«Euler».«AngularForm».«angularForm_conditional».{v8_closure_44cfaa79b044e67a_u0, v8_closure_44cfaa79b044e67a_u1} (@_root_.«Geo0702».«Euler».«AngularFibreEvaluation».«angularFibreArea».{v8_closure_44cfaa79b044e67a_u0, v8_closure_44cfaa79b044e67a_u1}) (@_root_.«Geo0702».«Euler».«AngularRadialInvariance».«radialPullback_eq».{v8_closure_44cfaa79b044e67a_u0, v8_closure_44cfaa79b044e67a_u1})
