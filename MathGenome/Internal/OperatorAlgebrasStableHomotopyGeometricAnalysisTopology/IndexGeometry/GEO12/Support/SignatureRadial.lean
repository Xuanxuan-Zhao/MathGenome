import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatNormalRadius
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureRadial
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace IndexGeometry.GEO12.SignatureRadial
open Getzler Geometry Matrix
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Elementwise Matrix
variable {n : ℕ}
set_option maxHeartbeats 800000

def dualLinear (n : ℕ) : Spin.Rotation n →L[ℝ] Coef (rank n) :=
  LinearMap.toContinuousLinearMap {
    toFun := dual
    map_add' := by
      intro A B
      simp [dual, LocalSpinForms.lift, Matrix.map_apply, add_smul, Finset.sum_add_distrib,
        Matrix.reindex_apply, Matrix.submatrix_add, add_comm]
    map_smul' := by
      intro t A
      ext i j
      simp [dual, LocalSpinForms.lift, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.sum_apply, Complex.real_smul, Finset.mul_sum, mul_assoc, mul_left_comm] }

theorem dual_skew (hn : Even n) {A : Spin.Rotation n} (h : Aᵀ = -A) :
    (dual A)ᴴ = -dual A := by
  have hs (i : Fin n) : (Spin.generator n i)ᴴ = -Spin.generator n i := by
    obtain ⟨m, hm⟩ := hn
    rw [Spin.generator, ite_eq_left (by omega)]
    unfold Spin.paired
    split <;> simp [sub_eq_add_neg, add_comm]
  have ha (i j : Fin n) : A i j = -A j i := congrArg (fun M => M j i) h
  have hl : (LocalSpinForms.lift (A.map Complex.ofReal))ᴴ =
      -LocalSpinForms.lift (A.map Complex.ofReal) := by
    simp only [LocalSpinForms.lift, Matrix.map_apply, conjTranspose_smul,
      conjTranspose_sum, conjTranspose_mul, hs, neg_mul_neg, star_div₀, star_one,
      star_ofNat, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_comm, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ha i j, Complex.ofReal_neg, neg_smul]
  ext i j
  let e := (Fintype.equivFin (Spin.Word n)).symm
  have he := congrArg (fun M => M (e j) (e i)) hl
  simp only [dual, conjTranspose_apply, reindex_apply, submatrix_apply,
    ] at he ⊢
  exact congrArg Neg.neg he

open scoped Matrix.Norms.Operator in
private theorem smoothInverse (n : ℕ) :
    ContDiffAt ℝ ∞ (fun A : Spin.Rotation n => A⁻¹) 1 := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ (1 : (Spin.Rotation n)ˣ)

private theorem changeNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : F → F)
    (x : E) (h : ContDiffAt ℝ ∞ f (e x)) :
    ContDiffAt ℝ ∞ (fun y => e.symm (f (e y))) x :=
  e.symm.contDiff.contDiffAt.comp x (h.comp x e.contDiff.contDiffAt)

private theorem inverseAt {θ : X n → Spin.Rotation n} (h : ContDiffAt ℝ ∞ θ 0)
    (hz : θ 0 = 1) :
    ContDiffAt ℝ ∞ (fun x => (θ x)⁻¹) 0 ∧ ∀ᶠ x in 𝓝 0, θ x * (θ x)⁻¹ = 1 := by
  constructor
  · have hi : ContDiffAt ℝ ∞ (fun A : Spin.Rotation n => A⁻¹) (θ 0) := by
      rw [hz]
      exact @changeNorm (Spin.Rotation n) (Spin.Rotation n) _ _
        Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
        (ContinuousLinearEquiv.refl ℝ _) (fun A => A⁻¹) 1 (smoothInverse n)
    exact hi.comp 0 h
  · have hd : ContinuousAt (fun x => (θ x).det) 0 :=
      (continuous_id.matrix_det.continuousAt.comp h.continuousAt)
    filter_upwards [hd.eventually_ne (show (θ 0).det ≠ 0 by simp [hz])] with x hx
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx)

structure Coframe (n : ℕ) where
  even : Even n
  θ : X n → Spin.Rotation n
  LC : Fin n → X n → Spin.Rotation n
  smooth : ContDiffAt ℝ ∞ θ 0 ∧ ∀ i, ContDiffAt ℝ ∞ (LC i) 0
  origin : θ 0 = 1
  skew : ∀ᶠ x in 𝓝 0, ∀ i, (LC i x)ᵀ = -LC i x
  torsion : ∀ᶠ x in 𝓝 0, ∀ i j b,
    pd i θ x b j + (∑ a, LC i x b a * θ x a j) =
    pd j θ x b i + (∑ a, LC j x b a * θ x a i)
  radial : ∀ᶠ x in 𝓝 0, (θ x).mulVec x = x ∧ (∑ i, x i • LC i x) = 0

def Coframe.ball (C : Coframe n) : Ball n (rank n) where
  even := C.even
  θ := C.θ
  LC := C.LC
  W := fun i x => dual (C.LC i x)
  L := 0
  e := fun x => (C.θ x)⁻¹
  smooth := ⟨C.smooth.1, (inverseAt C.smooth.1 C.origin).1, fun i =>
    ⟨C.smooth.2 i, (dualLinear n).contDiff.contDiffAt.comp 0 (C.smooth.2 i),
      contDiffAt_const⟩⟩
  origin := C.origin
  dual := (inverseAt C.smooth.1 C.origin).2
  skew := C.skew.mono fun _ hx i => ⟨hx i, dual_skew C.even (hx i), by simp⟩
  torsion := C.torsion
  radial := by
    filter_upwards [C.radial] with x hx
    refine ⟨hx.1, hx.2, ?_, by simp⟩
    change ∑ i, x i • dualLinear n (C.LC i x) = 0
    simp only [← map_smul, ← map_sum, hx.2, map_zero]
variable {M : Manifold}

theorem orient (g : RiemannianMetric M) (o : Orientation M) (p : M)
    (hp : 0 < M.dim) (b : Frame M p) (hb : orthonormal g p b) :
    ∃ c : Frame M p, orthonormal g p c ∧ o.sign p c = 1 := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit p b) with h|h
  · exact ⟨b,hb,h⟩
  let i : Fin M.dim := ⟨0,hp⟩
  let w := fun j : Fin M.dim => if j = i then (-1 : ℝˣ) else 1
  refine ⟨b.unitsSMul w, ?_, ?_⟩
  · have hgram (j k : Fin M.dim) : g.g p (b j) (b k) = if j = k then 1 else 0 := by
      change gram g p b j k = _
      rw [show gram g p b = 1 from hb, Matrix.one_apply]
    ext j k
    simp only [gram, Matrix.of_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
      map_smul, LinearMap.smul_apply, hgram, Matrix.one_apply, smul_eq_mul]
    by_cases he : j = k
    · subst k
      by_cases hi : j = i <;> simp [w, hi]
    simp [he]
  · have hd : (b.toMatrix (b.unitsSMul w)).det = -1 := by
      rw [Module.Basis.toMatrix_unitsSMul, Matrix.det_diagonal]
      simp [w, apply_ite]
    rw [o.change p b, hd, h]
    norm_num

lemma metricOfColumns {g : RiemannianMetric M} {p : M}
    (b : Frame M p) (hb : orthonormal g p b) (dim : n = M.dim)
    (d : X n →L[ℝ] Tangent M p) (T : Spin.Rotation n)
    (hd : ∀ i : Fin n, d (Pi.single i 1) = ∑ a, T a i • b (Fin.cast dim a))
    (u v : X n) : g.g p (d u) (d v) = ∑ i, T.mulVec u i * T.mulVec v i := by
  have he (i j : Fin n) : g.g p (b (Fin.cast dim i)) (b (Fin.cast dim j)) =
      if i = j then 1 else 0 := by
    change gram g p b _ _ = _
    rw [show gram g p b = 1 from hb, Matrix.one_apply]
    simp
  have h (w : X n) : d w = ∑ a, T.mulVec w a • b (Fin.cast dim a) := by
    calc
      d w = d (∑ i, w i • Pi.single i 1) := congrArg d (pi_eq_sum_univ' w)
      _ = _ := by
        simp only [map_sum, map_smul, hd, Finset.smul_sum, smul_smul, mulVec, dotProduct,
          Finset.sum_smul]
        rw [Finset.sum_comm]
        simp [mul_comm]
  rw [h u, h v]
  simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, he, mul_comm]

structure Realization (g : RiemannianMetric M) (o : Orientation M) (p : M) (n : ℕ) where
  dim : n = M.dim
  C : Coframe n
  chart : OpenPartialHomeomorph (X n) M
  center : chart 0 = p
  mem : 0 ∈ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, X n) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, X n) ∞ chart.symm chart.target
  b : ∀ y : M, Frame M y
  frame : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ FrameOn M U b ∧
    ∀ y ∈ U, orthonormal g y (b y) ∧ o.sign y (b y) = 1
  differential : ∀ᶠ x in 𝓝 0, ∀ i : Fin n,
    mfderiv 𝓘(ℝ, X n) M.model chart x (Pi.single i 1) =
      ∑ a, C.θ x a i • b (chart x) (Fin.cast dim a)
  connection : ∀ᶠ x in 𝓝 0, ∀ i a j,
    C.LC i x a j = g.g (chart x)
      (leviCivita g (fun y => b y (Fin.cast dim j)) (chart x)
        (mfderiv 𝓘(ℝ, X n) M.model chart x (Pi.single i 1)))
      (b (chart x) (Fin.cast dim a))
  curvature : ∀ i j a d,
    pd i (C.LC j) 0 a d - pd j (C.LC i) 0 a d =
      g.g p (Geometry.curvature g (extend p (b p (Fin.cast dim i)))
        (extend p (b p (Fin.cast dim j))) (extend p (b p (Fin.cast dim d))) p)
        (b p (Fin.cast dim a))

def Realization.model {g : RiemannianMetric M} {o : Orientation M} {p : M} {k : ℕ}
    (R : Realization g o p (2*(2*k))) : Model g o k p where
  dim := R.dim
  Q := R.C.ball
  chart := R.chart
  center := R.center
  mem := R.mem
  smooth := R.smooth
  inverse := R.inverse
  b := R.b
  frame := R.frame
  differential := R.differential
  connection := R.connection
  curvature := R.curvature
  detLine := rfl
  twist := Filter.Eventually.of_forall fun _ _ => rfl
  metric := by
    obtain ⟨U,ho,hp,_,hb⟩ := R.frame
    have hu : ∀ᶠ x in 𝓝 0, R.chart x ∈ U :=
      R.chart.continuousAt R.mem (ho.mem_nhds (R.center.symm ▸ hp))
    filter_upwards [hu,R.differential] with x hx hd
    exact metricOfColumns _ (hb _ hx).1 R.dim
      (mfderiv 𝓘(ℝ, X (2*(2*k))) M.model R.chart x) (R.C.θ x) hd

/-- Normal coordinates with initial velocities measured in an oriented orthonormal basis. -/
structure NormalChart (g : RiemannianMetric M) (o : Orientation M) (p : M) where
  initial : Frame M p
  orth : orthonormal g p initial
  pos : o.sign p initial = 1
  chart : OpenPartialHomeomorph (X M.dim) M
  center : chart 0 = p
  mem : 0 ∈ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, X M.dim) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, X M.dim) ∞ chart.symm chart.target
  exp : ∀ v ∈ chart.source, expGraph g p (initial.equivFun.symm v) (chart v)

theorem normalOfExp (g : RiemannianMetric M) (o : Orientation M) (p : M)
    (hp : 0 < M.dim) (b : Frame M p) (hb : orthonormal g p b)
    (e : OpenPartialHomeomorph (X M.dim) M) (h0 : e 0 = p) (hm : 0 ∈ e.source)
    (hexp : ∀ v ∈ e.source, expGraph g p v (e v))
    (hs : ContMDiffOn 𝓘(ℝ, X M.dim) M.model ∞ e e.source)
    (hi : ContMDiffOn M.model 𝓘(ℝ, X M.dim) ∞ e.symm e.target) :
    Nonempty (NormalChart g o p) := by
  obtain ⟨c,hc,hpos⟩ := orient g o p hp b hb
  let F := (show X M.dim ≃ₗ[ℝ] X M.dim from c.equivFun.symm).toContinuousLinearEquiv
  let E := F.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨⟨c,hc,hpos,E,?_,?_,?_,?_,?_⟩⟩
  · change e (F 0) = p
    rwa [map_zero]
  · exact ⟨trivial, show F 0 ∈ e.source by rwa [map_zero]⟩
  · exact hs.comp F.contDiff.contMDiff.contMDiffOn (fun _ h => h.2)
  · change ContMDiffOn M.model 𝓘(ℝ, X M.dim) ∞ (F.symm ∘ e.symm) E.target
    exact F.symm.contDiff.contMDiff.comp_contMDiffOn (hi.mono (fun _ h => h.1))
  · exact fun v hv => hexp (F v) hv.2

theorem modelOfRealization {g : RiemannianMetric M} {o : Orientation M} {p : M}
    {k : ℕ} (hd : M.dim = 4*k) (h : Nonempty (Realization g o p M.dim)) :
    Nonempty (Model g o k p) := by
  have h' : Nonempty (Realization g o p (2*(2*k))) := by
    rwa [show 2*(2*k) = M.dim by omega]
  exact h'.map Realization.model

theorem coefficientDerivative {E : OpenPartialHomeomorph (X n) M}
    (hs : ContMDiffOn 𝓘(ℝ, X n) M.model ∞ E E.source)
    {U : Set M} {x : X n} (hx : x ∈ E.source) (hu : U ∈ 𝓝 (E x))
    {f : M → ℝ} (hf : ScalarOn M U f) {A : X n → Spin.Rotation n}
    (hA : DifferentiableAt ℝ A x) (i a j : Fin n)
    (ha : (fun y => A y a j) =ᶠ[𝓝 x] f ∘ E) :
    pd i A x a j = d f (E x) (mfderiv 𝓘(ℝ, X n) M.model E x (Pi.single i 1)) := by
  let L := (Matrix.entryLinearMap ℝ ℝ a j).toContinuousLinearMap
  have he : (fun y => L (A y)) =ᶠ[𝓝 x] f ∘ E := ha
  have ht := (L.hasFDerivAt.comp x hA.hasFDerivAt).congr_of_eventuallyEq he.symm
  have h₁ := (hf.contMDiffAt hu).mdifferentiableAt (by simp)
  have h₂ := (hs.contMDiffAt (E.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  unfold d
  erw [← mfderiv_comp_apply x h₁ h₂, mfderiv_eq_fderiv, ht.fderiv]
  rfl

theorem frameExpansion (g : RiemannianMetric M) {p : M} (b : Frame M p)
    (hb : orthonormal g p b) (v : Tangent M p) :
    v = ∑ a, g.g p v (b a) • b a := by
  have h (i j : Fin M.dim) : g.g p (b i) (b j) = if i = j then 1 else 0 := by
    change gram g p b i j = _
    rw [show gram g p b = 1 from hb, Matrix.one_apply]
  have hh (a) : g.g p v (b a) = b.equivFun v a := by
    conv_lhs => rw [← b.equivFun.symm_apply_apply v, Module.Basis.equivFun_symm_apply]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, h, smul_eq_mul]
    simp
  simp_rw [hh]
  rw [← Module.Basis.equivFun_symm_apply, b.equivFun.symm_apply_apply]

open TensorCalculus Transport.Native

section
variable (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
  {p : M} (hp : p ∈ U) {b : ∀ y, Frame M y} (hb : FrameOn M U b)
  (hor : ∀ y ∈ U, orthonormal g y (b y))

include ho hp hb hor in
lemma connectionSkew {Y : TangentField M} (hY : VectorFieldOn M U Y)
    (a j : Fin M.dim) :
    g.g p (nabla g Y (fun y => b y j) p) (b p a) =
      -g.g p (nabla g Y (fun y => b y a) p) (b p j) := by
  have h := compatible M g U ho _ _ _ hY (hb j) (hb a) p hp
  have he : (fun y => g.g y (b y j) (b y a)) =ᶠ[𝓝 p] fun _ =>
      (1 : Spin.Rotation M.dim) j a :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hp) fun y hy =>
      congrArg (fun A : Spin.Rotation M.dim => A j a) (hor y hy)
  rw [d_congr he, g.symm p (b p j)] at h
  simp only [d, mfderiv_const, _root_.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

include ho hp hb hor in
lemma coframeDerivative {Y Z : TangentField M} (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (a : Fin M.dim) :
    d (fun y => g.g y (Z y) (b y a)) p (Y p) +
      ∑ j, g.g p (nabla g Y (fun y => b y j) p) (b p a) * g.g p (Z p) (b p j) =
      g.g p (nabla g Y Z p) (b p a) := by
  rw [compatible M g U ho _ _ _ hY hZ (hb a) p hp, add_assoc]
  suffices g.g p (Z p) (nabla g Y (fun y => b y a) p) =
      -(∑ j, g.g p (nabla g Y (fun y => b y j) p) (b p a) * g.g p (Z p) (b p j)) by
    rw [this, neg_add_cancel, add_zero]
  conv_lhs => rw [g.symm, frameExpansion g (b p) (hor p hp) (nabla g Y (fun y => b y a) p)]
  rw [map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, g.symm p (b p j),
    connectionSkew g ho hp hb hor hY j a, neg_mul]

include ho hp in
lemma curvatureAtFields {Y Z V : TangentField M} (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hV : VectorFieldOn M U V) :
    curvature g Y Z V p =
      curvature g (extend p (Y p)) (extend p (Z p)) (extend p (V p)) p := by
  have h := ho.inter (isOpen_extChartAt_source (I := M.model) p)
  have hx : p ∈ U ∩ (extChartAt M.model p).source := ⟨hp,mem_extChartAt_source p⟩
  have hu (T : TangentField M) := (extend_smooth p (T p)).mono
    (Set.inter_subset_right (s := U))
  have y := hY.mono (Set.inter_subset_left (t := (extChartAt M.model p).source))
  have z := hZ.mono (Set.inter_subset_left (t := (extChartAt M.model p).source))
  have v := hV.mono (Set.inter_subset_left (t := (extChartAt M.model p).source))
  rw [curvature_pointwise_left g h hx y (hu Y) z v (extend_self p _).symm,
    curvature_swap g p (extend p (Y p)) Z,
    curvature_pointwise_left g h hx z (hu Z) (hu Y) v (extend_self p _).symm,
    curvature_swap g p (extend p (Z p)) (extend p (Y p)), neg_neg,
    curvature_pointwise_right g h hx (hu Y) (hu Z) v (hu V) (extend_self p _).symm]

include ho hp hb in
lemma curvatureDerivative {Y Z : TangentField M} (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hbr : bracket Y Z p = 0)
    (a j : Fin M.dim)
    (h₁ : nabla g Y (fun y => b y a) p = 0)
    (h₂ : nabla g Z (fun y => b y a) p = 0) :
    d (fun y => g.g y (nabla g Z (fun z => b z j) y) (b y a)) p (Y p) -
    d (fun y => g.g y (nabla g Y (fun z => b z j) y) (b y a)) p (Z p) =
      g.g p (curvature g (extend p (Y p)) (extend p (Z p))
        (extend p (b p j)) p) (b p a) := by
  have hz : nabla g (bracket Y Z) (fun y => b y j) p = 0 := by
    change leviLinear g (diff_of_smooth ho hp (hb j)) (bracket Y Z p) = 0
    rw [hbr, map_zero]
  rw [← curvatureAtFields g ho hp hY hZ (hb j), curvature, hz, sub_zero,
    compatible M g U ho _ _ _ hY (nabla_smooth g ho hZ (hb j)) (hb a) p hp,
    compatible M g U ho _ _ _ hZ (nabla_smooth g ho hY (hb j)) (hb a) p hp,
    h₁, h₂, map_zero, map_zero, add_zero, add_zero, map_sub, LinearMap.sub_apply]
end

open Heat.Radial.C0303 in
theorem normalChartExists (g : RiemannianMetric M) (o : Orientation M)
    (cl : Closed M) (hp : 0 < M.dim) (p : M) : Nonempty (NormalChart g o p) := by
  obtain ⟨U,r,_,hu,hr,h⟩ := Heat.Radial.NormalConstruction.nearby g cl p
  obtain ⟨E,he,hexp,hs,hi⟩ := h p hu r le_rfl
  obtain ⟨b,_,hb⟩ := chart_orthonormal_frame g p
  have hm : 0 ∈ E.source := by
    rw [he]
    change Real.sqrt (g.g p (0 : Tangent M p) 0) < r
    simpa using hr
  apply normalOfExp g o p hp (b p) (hb p) E _ hm hexp hs hi
  obtain ⟨c,hc,⟨h0,hv⟩,h1⟩ := hexp 0 hm
  have hz : velocity c Geometry.unitInterval 0 = 0 := by
    exact (show ∀ (q : M) (e : c 0 = q),
      e ▸ velocity c Geometry.unitInterval 0 = (0 : Tangent M q) →
      velocity c Geometry.unitInterval 0 = 0 from by rintro _ rfl; exact id) p h0 hv
  have ht := lift_trajectory hc
  have ht' := ht.affine 0 0 (by intro _ _; simp [Geometry.unitInterval])
  have hinit : liftPath c 0 = dilate 0 (liftPath c (0*0+0)) := by
    rw [mul_zero,zero_add]
    exact Prod.ext rfl (show (velocity c Geometry.unitInterval 0 : X M.dim) = (0:ℝ) • (velocity c Geometry.unitInterval 0 : X M.dim) by rw [zero_smul]; exact hz)
  have hfin := congrArg Prod.fst (ht.unique cl ht' hinit
    (Set.right_mem_Icc.mpr zero_le_one))
  simpa only [liftPath,dilate,zero_mul,zero_add,h1,h0] using hfin

lemma smoothEntries {E : OpenPartialHomeomorph (X n) M}
    (hs : ContMDiffOn 𝓘(ℝ, X n) M.model ∞ E E.source)
    {U : Set M} {x : X n} (hx : x ∈ E.source) (hu : U ∈ 𝓝 (E x))
    (f : Fin n → Fin n → M → ℝ) (hf : ∀ a j, ScalarOn M U (f a j)) :
    ContDiffAt ℝ ∞ (fun y => Matrix.of fun a j => f a j (E y)) x := by
  let L : (Fin n → Fin n → ℝ) ≃L[ℝ] Spin.Rotation n :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  apply L.contDiff.contDiffAt.comp x (f := fun y a j => f a j (E y))
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun j => ?_
  exact contMDiffAt_iff_contDiffAt.mp
    (((hf a j).contMDiffAt hu).comp x (hs.contMDiffAt (E.open_source.mem_nhds hx)))

/-- The geometric data before passing to connection matrices. -/
structure RadialFrame (g : RiemannianMetric M) (o : Orientation M) (p : M)
    extends NormalChart g o p where
  U : Set M
  opened : IsOpen U
  memU : p ∈ U
  Y : Fin M.dim → TangentField M
  coord : ∀ i, VectorFieldOn M U (Y i)
  deriv : ∀ᶠ x in 𝓝 0, ∀ i, mfderiv 𝓘(ℝ, X M.dim) M.model chart x (Pi.single i 1) =
    Y i (chart x)
  commute : ∀ y ∈ U, ∀ i j, bracket (Y i) (Y j) y = 0
  b : ∀ y, Frame M y
  smoothB : FrameOn M U b
  ortho : ∀ y ∈ U, orthonormal g y (b y)
  positive : ∀ y ∈ U, o.sign y (b y) = 1
  init : ∀ i, Y i p = b p i
  speed : ∀ᶠ x in 𝓝 0, ∑ i, x i • Y i (chart x) = ∑ i, x i • b (chart x) i
  parallel : ∀ᶠ x in 𝓝 0, ∀ j, ∑ i, x i • nabla g (Y i) (fun y => b y j) (chart x) = 0

namespace RadialFrame
variable {g : RiemannianMetric M} {o : Orientation M} {p : M} (F : RadialFrame g o p)

def col (Z : Fin M.dim → TangentField M) (x : X M.dim) : Spin.Rotation M.dim :=
  Matrix.of fun a j => g.g (F.chart x) (Z j (F.chart x)) (F.b (F.chart x) a)

def db (i j : Fin M.dim) := nabla g (F.Y i) (fun y => F.b y j)

lemma smoothDB (i j) : VectorFieldOn M F.U (F.db i j) :=
  nabla_smooth g F.opened (F.coord i) (F.smoothB j)

lemma near : ∀ᶠ x in 𝓝 0, x ∈ F.chart.source ∧ F.chart x ∈ F.U :=
  Filter.Eventually.and (F.chart.open_source.mem_nhds F.mem)
    (F.chart.continuousAt F.mem (F.opened.mem_nhds (F.center.symm ▸ F.memU)))

lemma smoothCol {Z : Fin M.dim → TangentField M} (hZ : ∀ i, VectorFieldOn M F.U (Z i))
    {x : X M.dim} (hx : x ∈ F.chart.source ∧ F.chart x ∈ F.U) :
    ContDiffAt ℝ ∞ (F.col Z) x :=
  smoothEntries F.smooth hx.1 (F.opened.mem_nhds hx.2)
    (fun a j y => g.g y (Z j y) (F.b y a))
    (fun a j => g.smooth _ F.opened _ _ (hZ j) (F.smoothB a))

lemma pdCol {Z : Fin M.dim → TangentField M} (hZ : ∀ i, VectorFieldOn M F.U (Z i))
    {x : X M.dim} (hx : x ∈ F.chart.source ∧ F.chart x ∈ F.U)
    (i a j : Fin M.dim)
    (hi : mfderiv 𝓘(ℝ, X M.dim) M.model F.chart x (Pi.single i 1) = F.Y i (F.chart x)) :
    pd i (F.col Z) x a j =
      d (fun y => g.g y (Z j y) (F.b y a)) (F.chart x) (F.Y i (F.chart x)) := by
  rw [← hi]
  exact coefficientDerivative F.smooth hx.1 (F.opened.mem_nhds hx.2)
    (g.smooth _ F.opened _ _ (hZ j) (F.smoothB a))
    ((F.smoothCol hZ hx).differentiableAt (by simp)) i a j Filter.EventuallyEq.rfl

lemma pairSum (x : X M.dim) (Z : Fin M.dim → TangentField M) (a : Fin M.dim) :
    (F.col Z x).mulVec x a =
      g.g (F.chart x) (∑ i, x i • Z i (F.chart x)) (F.b (F.chart x) a) := by
  simp [col, mulVec, dotProduct, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, mul_comm]

lemma gramB (y : M) (hy : y ∈ F.U) (i j) :
    g.g y (F.b y i) (F.b y j) = if i = j then 1 else 0 := by
  change gram g y (F.b y) i j = _
  rw [show gram g y (F.b y) = 1 from F.ortho y hy, Matrix.one_apply]

def coframe (he : Even M.dim) : Coframe M.dim where
  even := he
  θ := F.col F.Y
  LC := fun i => F.col (F.db i)
  smooth := ⟨F.smoothCol F.coord F.near.self_of_nhds, fun i =>
    F.smoothCol (F.smoothDB i) F.near.self_of_nhds⟩
  origin := by
    ext a j
    change (fun y => g.g y (F.Y j y) (F.b y a)) (F.chart 0) = _
    exact (congrArg (fun y => g.g y (F.Y j y) (F.b y a)) F.center).trans (by
      rw [F.init, F.gramB p F.memU, Matrix.one_apply]
      simp only [eq_comm])
  skew := by
    filter_upwards [F.near] with x hx i
    ext a j
    exact connectionSkew g F.opened hx.2 F.smoothB F.ortho (F.coord i) j a
  torsion := by
    filter_upwards [F.near,F.deriv] with x hx hd i j a
    rw [F.pdCol F.coord hx i a j (hd i), F.pdCol F.coord hx j a i (hd j)]
    have h := (torsionFree M g F.U F.opened _ _ (F.coord i) (F.coord j)
      _ hx.2).trans (F.commute _ hx.2 i j)
    exact (coframeDerivative g F.opened hx.2 F.smoothB F.ortho (F.coord i) (F.coord j) a).trans
      ((congrArg (fun v => g.g _ v (F.b (F.chart x) a)) (sub_eq_zero.mp h)).trans
        (coframeDerivative g F.opened hx.2 F.smoothB F.ortho (F.coord j) (F.coord i) a).symm)
  radial := by
    filter_upwards [F.near,F.speed,F.parallel] with x hx hv hp
    constructor
    · funext a
      rw [F.pairSum, hv]
      simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        F.gramB _ hx.2]
    · ext a j
      have h := congrArg (fun v => g.g (F.chart x) v (F.b (F.chart x) a)) (hp j)
      simpa [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        Matrix.sum_apply, col, db] using h

lemma coframeZero {n : ℕ} (C : Coframe n) (i : Fin n) : C.LC i 0 = 0 := by
  let f := fun t : ℝ => t • (Pi.single i 1 : X n)
  have hf : Continuous f := continuous_id.smul continuous_const
  have h0 : f 0 = 0 := zero_smul _ _
  have ht : Filter.Tendsto f (𝓝[>] 0) (𝓝 0) := h0 ▸ hf.continuousWithinAt (x := 0)
  have hz : (C.LC i ∘ f) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [ht.eventually C.radial, eventually_mem_nhdsWithin] with t h hpos
    have h' : t • C.LC i (f t) = 0 := by
      simpa [f, Pi.single_apply, ite_smul] using h.2
    exact (smul_eq_zero.mp h').resolve_left (ne_of_gt hpos)
  exact tendsto_nhds_unique ((C.smooth.2 i).continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr' hz.symm)

lemma dbZero (he : Even M.dim) (i j) : F.db i j (F.chart 0) = 0 := by
  have h (a) : g.g (F.chart 0) (F.db i j (F.chart 0)) (F.b (F.chart 0) a) = 0 :=
    congrArg (fun A : Spin.Rotation M.dim => A a j) (coframeZero (F.coframe he) i)
  rw [frameExpansion g _ (F.ortho _ F.near.self_of_nhds.2) (F.db i j (F.chart 0))]
  simp [h]

def realize (he : Even M.dim) : Realization g o p M.dim where
  dim := rfl
  C := F.coframe he
  chart := F.chart
  center := F.center
  mem := F.mem
  smooth := F.smooth
  inverse := F.inverse
  b := F.b
  frame := ⟨F.U,F.opened,F.memU,F.smoothB,fun y hy => ⟨F.ortho y hy,F.positive y hy⟩⟩
  differential := by
    filter_upwards [F.near,F.deriv] with x hx hd i
    rw [hd i]
    exact frameExpansion g _ (F.ortho _ hx.2) _
  connection := by
    filter_upwards [F.deriv] with x hd i a j
    rw [hd i]
    rfl
  curvature := by
    intro i j a l
    change pd i (F.col (F.db j)) 0 a l - pd j (F.col (F.db i)) 0 a l = _
    have hx := F.near.self_of_nhds
    have hd := F.deriv.self_of_nhds
    rw [F.pdCol (F.smoothDB j) hx i a l (hd i), F.pdCol (F.smoothDB i) hx j a l (hd j)]
    have h := curvatureDerivative g F.opened hx.2 F.smoothB (F.coord i) (F.coord j)
      (F.commute _ hx.2 i j) a l (F.dbZero he i a) (F.dbZero he j a)
    refine h.trans ?_
    exact (congrArg (fun y => g.g y (curvature g (extend y (F.Y i y)) (extend y (F.Y j y))
      (extend y (F.b y l)) y) (F.b y a)) F.center).trans (by rw [F.init,F.init]; rfl)
end RadialFrame

namespace NormalChart
open VectorField
variable {g : RiemannianMetric M} {o : Orientation M} {p : M} (C : NormalChart g o p)
local notation "V" => X M.dim

theorem diff : C.chart.MDifferentiable 𝓘(ℝ, V) M.model :=
  ⟨C.smooth.mdifferentiableOn (by simp), C.inverse.mdifferentiableOn (by simp)⟩

def constant (v : V) (x : V) : TangentSpace 𝓘(ℝ, V) x := v

lemma constSmooth (v x : V) :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun y => (⟨y, constant (M := M) v y⟩ : TangentBundle 𝓘(ℝ, V) V)) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

def field (i : Fin M.dim) : TangentField M :=
  mpullback M.model 𝓘(ℝ, V) C.chart.symm (constant (M := M) (Pi.single i 1))

lemma fieldSmooth (i) : VectorFieldOn M C.chart.target (C.field i) := by
  intro y hy
  have hi : (mfderiv M.model 𝓘(ℝ, V) C.chart.symm y).IsInvertible :=
    ⟨C.diff.symm.mfderiv hy, rfl⟩
  exact ((constSmooth (M := M) (Pi.single i 1) _).mpullback_vectorField_preimage
    (C.inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)) hi (by simp)).contMDiffWithinAt

lemma fieldDeriv {x : V} (hx : x ∈ C.chart.source) (i) :
    mfderiv 𝓘(ℝ, V) M.model C.chart x (Pi.single i 1) = C.field i (C.chart x) := by
  have hi : (mfderiv M.model 𝓘(ℝ, V) C.chart.symm (C.chart x)).IsInvertible :=
    ⟨C.diff.symm.mfderiv (C.chart.map_source hx), rfl⟩
  symm
  apply hi.inverse_apply_eq.mpr
  exact ((C.diff.mfderiv hx).symm_apply_apply (Pi.single i 1)).symm

lemma fieldCommute (y : M) (hy : y ∈ C.chart.target) (i j) :
    bracket (C.field i) (C.field j) y = 0 := by
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have hf (k : Fin M.dim) := (constSmooth (M := M) (Pi.single k 1)
    (C.chart.symm y)).mdifferentiableAt (by simp)
  refine (mpullback_mlieBracket (hf i) (hf j)
    (C.inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)) (by simp)).symm.trans ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  simp [mpullback, lieBracketWithin, constant]
  have hz (k : Fin M.dim) :
      fderivWithin ℝ (constant (M := M) (Pi.single k 1)) Set.univ (C.chart.symm y) = 0 := by
    change fderivWithin ℝ (fun _ : V => (Pi.single k 1 : V)) Set.univ (C.chart.symm y) = 0
    simp
  rw [hz,hz]
  change (mfderiv M.model 𝓘(ℝ, V) C.chart.symm y).inverse (0 - 0) = 0
  rw [sub_zero,map_zero]

open Heat.Radial.C0303
local notation "J" => Geometry.unitInterval

lemma trajectory {v : V} (hv : v ∈ C.chart.source) :
    ∃ c, geodesic g c J ∧ liftPath c 0 = (p,C.initial.equivFun.symm v) ∧ c 1 = C.chart v := by
  obtain ⟨c,hc,⟨h0,hv'⟩,h1⟩ := C.exp v hv
  refine ⟨c,hc,Prod.ext h0 ?_,h1⟩
  have ht {x y : M} (e : x = y) (w : Tangent M x) :
      (show V from (show Tangent M y from e ▸ w)) = (show V from w) := by
    subst y
    rfl
  exact (ht h0 _).symm.trans hv'

lemma alongRay (cl : Closed M) (v : V) (c : ℝ → M) (hc : geodesic g c J)
    (h0 : liftPath c 0 = (p,C.initial.equivFun.symm v)) {s : ℝ} (hs : s ∈ J)
    (hm : s • v ∈ C.chart.source) : C.chart (s • v) = c s := by
  obtain ⟨q,hq,hq0,hq1⟩ := C.trajectory hm
  have ht := (lift_trajectory hc).affine s 0 (by
    intro t h
    simp only [add_zero]
    exact ⟨mul_nonneg hs.1 h.1,(mul_le_of_le_one_left h.1 hs.2).trans h.2⟩)
  have e : liftPath q 0 = dilate s (liftPath c (s*0+0)) := by
    rw [hq0, mul_zero, add_zero, h0, map_smul]
    rfl
  have h := congrArg Prod.fst ((lift_trajectory hq).unique cl ht e
    (Set.right_mem_Icc.mpr zero_le_one))
  simpa only [liftPath,dilate,mul_one,add_zero,hq1] using h

lemma velocityRay (cl : Closed M) (v : V) (c : ℝ → M) (hc : geodesic g c J)
    (h0 : liftPath c 0 = (p,C.initial.equivFun.symm v)) {s : ℝ} (hs : s ∈ J)
    (hm : s • v ∈ C.chart.source) :
    (show V from velocity c J s) = (show V from ∑ i, v i • C.field i (c s)) := by
  let f : ℝ → V := fun t => t • v
  have hf : HasDerivAt f v s := by simpa using! (hasDerivAt_id' s).smul_const v
  have he : C.chart ∘ f =ᶠ[𝓝[J] s] c := by
    filter_upwards [self_mem_nhdsWithin,hf.continuousAt.continuousWithinAt
      (C.chart.open_source.mem_nhds hm)] with t ht ht'
    exact C.alongRay cl v c hc h0 ht ht'
  have hder := he.mfderivWithin_eq_of_mem (I := 𝓘(ℝ,ℝ)) (I' := M.model) hs
  have hf' := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
    (hf.differentiableAt.differentiableWithinAt (s := J))
  have hcomp := mfderiv_comp_mfderivWithin s (C.diff.mdifferentiableAt hm) hf'
    (unitUnique hs).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  have hd : fderivWithin ℝ f J s 1 = v := hf.hasDerivWithinAt.derivWithin (unitUnique hs)
  let D : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) M.model C.chart (s • v)
  have hvel : (show V from velocity c J s) = D (fderivWithin ℝ f J s 1) :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace M.model ((C.chart ∘ f) s) =>
      @id V (L (1 : ℝ))) (hder.symm.trans hcomp)
  rw [hvel,hd]
  refine (congrArg D (pi_eq_sum_univ' v)).trans ?_
  rw [map_sum]
  refine Eq.trans ?_ (congrArg (fun y => (show V from ∑ i, v i • C.field i y))
    (C.alongRay cl v c hc h0 hs hm))
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun w : V => v i • w) (C.fieldDeriv hm i)

lemma smallRays {U : Set M} (ho : IsOpen U) (hp : p ∈ U) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ s ∈ J, s • v ∈ C.chart.source ∧ C.chart (s • v) ∈ U := by
  have hn : ∀ᶠ v in 𝓝 (0 : V), v ∈ C.chart.source ∧ C.chart v ∈ U :=
    Filter.Eventually.and (C.chart.open_source.mem_nhds C.mem)
      (C.chart.continuousAt C.mem (ho.mem_nhds (C.center.symm ▸ hp)))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds (0 : V) hr] with v hv s hs
  apply hsub
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv

lemma constantPair (g : RiemannianMetric M) {c : ℝ → M} (hc : geodesic g c J)
    {U : Set M} (ho : IsOpen U) (hu : ∀ s ∈ J, c s ∈ U) {W : TangentField M}
    (hw : VectorFieldOn M U W) (hpar : ∀ s ∈ J,
      leviCivita g W (c s) (velocity c J s) = 0) :
    g.g (c 1) (velocity c J 1) (W (c 1)) = g.g (c 0) (velocity c J 0) (W (c 0)) := by
  have h (s : ℝ) (hs : s ∈ J) :
      HasDerivWithinAt (fun t => g.g (c t) (velocity c J t) (W (c t))) 0 J s := by
    have hh := test_velocity hc hs ho (hu s hs) hw
    rwa [hpar s hs, map_zero] at hh
  exact constant_of_derivWithin_zero
    (f := fun t => g.g (c t) (velocity c J t) (W (c t)))
    (fun s hs => (h s hs).differentiableWithinAt)
    (fun s hs => (h s (Set.Ico_subset_Icc_self hs)).derivWithin
      (unitUnique (Set.Ico_subset_Icc_self hs))) 1 (Set.right_mem_Icc.mpr zero_le_one)

def speedField (v : V) : TangentField M := fun y => ∑ i, v i • C.field i y

lemma fieldInit (cl : Closed M) (i : Fin M.dim) : C.field i p = C.initial i := by
  let v : V := Pi.single i 1
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, s • v ∈ C.chart.source :=
    (continuous_id.smul (continuous_const (y := v))).continuousWithinAt
      (C.chart.open_source.mem_nhds (by simpa using C.mem))
  obtain ⟨s,hs,hv⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨c,hc,h0,_⟩ := C.trajectory hv
  have hmem : (0:ℝ) • s • v ∈ C.chart.source := by simpa using C.mem
  have hz := C.velocityRay cl _ c hc h0 (Set.left_mem_Icc.mpr zero_le_one) hmem
  have hbase : c 0 = p := congrArg Prod.fst h0
  have hvel : (show V from velocity c J 0) = C.initial.equivFun.symm (s • v) :=
    congrArg Prod.snd h0
  have hh : C.initial.equivFun.symm (s • v) = C.speedField (s • v) p :=
    hvel.symm.trans (hz.trans (congrArg (fun y => (show V from C.speedField (s • v) y)) hbase))
  have h' : s • C.initial i = s • C.field i p := by
    simpa [speedField,v,Pi.single_apply,ite_smul,Module.Basis.equivFun_symm_apply] using hh
  exact (smul_right_injective (Tangent M p) (ne_of_gt (show 0 < s from hs))) h'.symm

structure ParallelBasis (C : NormalChart g o p) where
  b : ∀ y, Frame M y
  U : Set M
  opened : IsOpen U
  mem : p ∈ U
  smooth : FrameOn M U b
  orth : ∀ y ∈ U, orthonormal g y (b y)
  initial : b p = C.initial
  par : ∀ᶠ v in 𝓝 (0 : V), ∀ s ∈ J, ∀ j,
    leviCivita g (fun y => b y j) (C.chart (s • v)) (C.speedField v (C.chart (s • v))) = 0

lemma ParallelBasis.speed (cl : Closed M) (B : ParallelBasis C) :
    ∀ᶠ v in 𝓝 (0 : V), C.speedField v (C.chart v) = ∑ i, v i • B.b (C.chart v) i := by
  filter_upwards [C.smallRays B.opened B.mem,B.par] with v hu hpar
  have h1 := hu 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at h1
  obtain ⟨c,hc,h0,hend⟩ := C.trajectory h1.1
  have ray (s : ℝ) (hs : s ∈ J) := C.alongRay cl v c hc h0 hs (hu s hs).1
  have cu (s : ℝ) (hs : s ∈ J) : c s ∈ B.U := (ray s hs) ▸ (hu s hs).2
  have vel (s : ℝ) (hs : s ∈ J) : velocity c J s = C.speedField v (c s) :=
    C.velocityRay cl v c hc h0 hs (hu s hs).1
  have hbase : c 0 = p := congrArg Prod.fst h0
  have hpair (i : Fin M.dim) :
      g.g (C.chart v) (C.speedField v (C.chart v)) (B.b (C.chart v) i) = v i := by
    have h := constantPair g hc B.opened cu (B.smooth i) (by
      intro s hs
      rw [vel s hs, ← ray s hs]
      exact hpar s hs i)
    let f := fun y => g.g y (C.speedField v y) (B.b y i)
    have hh : f (c 1) = f (c 0) := by
      rw [vel 1 (Set.right_mem_Icc.mpr zero_le_one), vel 0 (Set.left_mem_Icc.mpr zero_le_one)] at h
      exact h
    rw [hend,hbase] at hh
    refine hh.trans ?_
    have hg (a j) : g.g p (C.initial a) (C.initial j) = if a = j then 1 else 0 := by
      change gram g p C.initial a j = _
      rw [show gram g p C.initial = 1 from C.orth, Matrix.one_apply]
    simp [f,speedField,C.fieldInit cl,B.initial,map_sum,LinearMap.sum_apply,
      map_smul,LinearMap.smul_apply,hg]
  exact (frameExpansion g _ (B.orth _ h1.2) _).trans (by simp_rw [hpair])

theorem radial (cl : Closed M) (B : ParallelBasis C) : Nonempty (RadialFrame g o p) := by
  have hs := (o.continuous B.U B.opened B.b B.smooth).continuousAt (B.opened.mem_nhds B.mem)
  have hn : ∀ᶠ y in 𝓝 p, 0 < o.sign y (B.b y) :=
    hs.eventually (lt_mem_nhds (by simp [B.initial,C.pos] : (0:ℝ) < o.sign p (B.b p)))
  have ht : p ∈ C.chart.target := (congrArg (fun y => y ∈ C.chart.target) C.center).mp (C.chart.map_source C.mem)
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp (Filter.inter_mem (B.opened.mem_nhds B.mem)
    (Filter.inter_mem (C.chart.open_target.mem_nhds ht) hn))
  refine ⟨⟨C,W,ho,hp,C.field,fun i => (C.fieldSmooth i).mono (fun _ h => (hw h).2.1),
    ?_,fun y hy => C.fieldCommute y (hw hy).2.1,B.b,
    fun i => (B.smooth i).mono (fun _ h => (hw h).1),
    fun y hy => B.orth y (hw hy).1,?_,?_,B.speed C cl,?_⟩⟩
  · filter_upwards [C.chart.open_source.mem_nhds C.mem] with x hx
    exact C.fieldDeriv hx
  · intro y hy
    simpa only [abs_of_pos (show 0 < o.sign y (B.b y) from (hw hy).2.2)] using o.unit y (B.b y)
  · intro i
    rw [B.initial,C.fieldInit cl]
  · filter_upwards [B.par, C.chart.continuousAt C.mem
      (B.opened.mem_nhds (C.center.symm ▸ B.mem))] with v hv hm j
    have h := hv 1 (Set.right_mem_Icc.mpr zero_le_one) j
    rw [one_smul] at h
    let L := leviLinear g (diff_of_smooth B.opened hm (B.smooth j))
    change L (∑ i, v i • C.field i (C.chart v)) = 0 at h
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h

end NormalChart

theorem modelExistsOfParallel
    (h : ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {p : M},
      Closed M → ∀ C : NormalChart g o p, Nonempty C.ParallelBasis) : modelExistsType := by
  intro M cl g o k hd hp p
  obtain ⟨C⟩ := normalChartExists g o cl hp p
  obtain ⟨B⟩ := h cl C
  obtain ⟨F⟩ := C.radial cl B
  exact modelOfRealization hd ⟨F.realize ⟨2*k,by omega⟩⟩

namespace Ray
open Heat.Radial.C0303 Set Filter
local notation "J" => Geometry.unitInterval
abbrev State (n : ℕ) := X n × X n × X n
variable (A : X n → X n → X n → X n)

def rhs (q : State n) : State n := (q.2.1,0,A q.1 q.2.1 q.2.2)

def scale (s : ℝ) : State n →L[ℝ] State n :=
  let P := ContinuousLinearMap.snd ℝ (X n) (X n × X n)
  (ContinuousLinearMap.fst ℝ (X n) (X n × X n)).prod
    ((s • ((ContinuousLinearMap.fst ℝ (X n) (X n)).comp P)).prod
      ((ContinuousLinearMap.snd ℝ (X n) (X n)).comp P))

structure Equation (A : X n → X n → X n → X n) where
  U : Set (X n)
  op : IsOpen U
  zero : 0 ∈ U
  homogeneous : ∀ x v z (t : ℝ), A x (t • v) z = t • A x v z
  smooth : ∀ q : State n, q.1 ∈ U → ContDiffAt ℝ ∞ (rhs A) q

variable {A} (E : Equation A)
structure Sol (E : Equation A) (v z : X n) (q : ℝ → State n) : Prop where
  init : q 0 = (0,v,z)
  mem : ∀ t ∈ J, (q t).1 ∈ E.U
  deriv : ∀ t ∈ J, HasDerivWithinAt q (rhs A (q t)) J t

variable {E} {v z : X n} {q r : ℝ → State n}

theorem Sol.unique (h : Sol E v z q) (k : Sol E v z r) {t} (ht : t ∈ J) : q t = r t := by
  refine propagate isPreconnected_Icc (fun s => q s = r s) ?_
    (left_mem_Icc.mpr zero_le_one) ht (h.init.trans k.init.symm)
  intro s hs
  by_cases he : q s = r s
  · have hh := unique_germ (rhs A) q r hs he ((E.smooth _ (h.mem s hs)).of_le (by simp))
      (eventually_mem_nhdsWithin.mono h.deriv) (eventually_mem_nhdsWithin.mono k.deriv)
    exact hh.mono fun _ ha => iff_of_true ha he
  · exact (eventually_different (h.deriv s hs).continuousWithinAt
      (k.deriv s hs).continuousWithinAt he).mono fun _ ha => iff_of_false ha he

theorem Sol.reparam (h : Sol E v z q) {s} (hs : s ∈ J) :
    Sol E (s • v) z (fun t => scale s (q (s*t))) := by
  have hm : MapsTo (fun t => s*t) J J := fun _ ht =>
    ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  refine ⟨by rw [mul_zero,h.init]; rfl, fun t ht => h.mem _ (hm ht), ?_⟩
  intro t ht
  have hd : HasDerivAt (fun r => s*r) s t := by simpa using (hasDerivAt_id' t).const_mul s
  have hq := (h.deriv _ (hm ht)).scomp t hd.hasDerivWithinAt hm
  have he (p : State n) : rhs A (scale s p) = scale s (s • rhs A p) := by
    change (s • p.2.1,0,A p.1 (s • p.2.1) p.2.2) =
      (s • p.2.1,s • s • (0 : X n),s • A p.1 p.2.1 p.2.2)
    rw [E.homogeneous,smul_zero,smul_zero]
  rw [he]
  exact (scale s).hasFDerivAt.comp_hasDerivWithinAt t hq

theorem Sol.components (h : Sol E v z q) {s} (hs : s ∈ J) :
    (q s).1 = s • v ∧ (q s).2.1 = v := by
  let P : State n →L[ℝ] X n := (ContinuousLinearMap.fst ℝ (X n) (X n)).comp
    (ContinuousLinearMap.snd ℝ (X n) (X n × X n))
  have hv (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (fun r => (q r).2.1) 0 J t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
  have hvel (t : ℝ) (ht : t ∈ J) : (q t).2.1 = v := by
    have he := constant_of_derivWithin_zero (f := fun r => (q r).2.1)
      (fun r hr => (hv r hr).differentiableWithinAt)
      (fun r hr => (hv r (Ico_subset_Icc_self hr)).derivWithin
        (unitUnique (Ico_subset_Icc_self hr))) t ht
    rwa [h.init] at he
  have hx (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt (fun r => (q r).1 - r • v) 0 J t := by
    have ha : HasDerivWithinAt (fun r => (q r).1) (q t).2.1 J t :=
      (ContinuousLinearMap.fst ℝ (X n) (X n × X n)).hasFDerivAt.comp_hasDerivWithinAt t
        (h.deriv t ht)
    simpa [hvel t ht] using! ha.sub ((hasDerivAt_id' t).smul_const v).hasDerivWithinAt
  have he := constant_of_derivWithin_zero (f := fun r => (q r).1 - r • v)
    (fun r hr => (hx r hr).differentiableWithinAt)
    (fun r hr => (hx r (Ico_subset_Icc_self hr)).derivWithin
      (unitUnique (Ico_subset_Icc_self hr))) s hs
  exact ⟨sub_eq_zero.mp (by simpa [h.init] using he), hvel s hs⟩

theorem path (E : Equation A) (z : X n) :
    ∃ q : X n → ℝ → State n, ∀ᶠ v in 𝓝 0,
      Sol E v z (q v) ∧ ContDiffAt ℝ ∞ (fun w => q w 1) v := by
  let D := {q : State n | q.1 ∈ E.U}
  obtain ⟨Φ,T,U,hT,hU,H⟩ := chart_flow (rhs A) D (E.op.preimage continuous_fst)
    (fun p hp => (E.smooth p hp).contDiffWithinAt) (0,0,z) E.zero
  obtain ⟨l,b,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨k,hk,hb⟩ := exists_between ht.2
  have hT' (s : ℝ) (hs : s ∈ J) : k*s ∈ T :=
    hsub ⟨ht.1.trans_le (mul_nonneg hk.le hs.1), (mul_le_of_le_one_right hk.le hs.2).trans_lt hb⟩
  let init := fun w : X n => ((0 : X n),k⁻¹ • w,z)
  have hi : ContDiff ℝ ∞ init := by
    have hlin : ContDiff ℝ ∞ (fun w : X n => k⁻¹ • w) :=
      (k⁻¹ • ContinuousLinearMap.id ℝ (X n)).contDiff
    exact contDiff_const.prodMk (hlin.prodMk contDiff_const)
  refine ⟨fun w t => scale k (Φ (k*t) (init w)), ?_⟩
  have hu : ∀ᶠ w in 𝓝 (0 : X n), init w ∈ U :=
    hi.continuous.continuousAt (by simpa [init] using hU)
  filter_upwards [hu] with w hw
  have h := H _ hw
  refine ⟨⟨?_,fun t ht => (h.2 _ (hT' t ht)).1,?_⟩,?_⟩
  · rw [mul_zero,h.1]
    exact Prod.ext rfl (Prod.ext (smul_inv_smul₀ hk.ne' w) rfl)
  · intro t ht
    have hd : HasDerivAt (fun r => k*r) k t := by simpa using (hasDerivAt_id' t).const_mul k
    have hq := (h.2 _ (hT' t ht)).2.1.scomp t hd
    have he (p : State n) : rhs A (scale k p) = scale k (k • rhs A p) := by
      change (k • p.2.1,0,A p.1 (k • p.2.1) p.2.2) =
        (k • p.2.1,k • k • (0 : X n),k • A p.1 p.2.1 p.2.2)
      rw [E.homogeneous,smul_zero,smul_zero]
    rw [he]
    exact ((scale k).hasFDerivAt.comp_hasDerivAt t hq).hasDerivWithinAt
  · exact (scale k).contDiff.contDiffAt.comp w
      (((h.2 _ (hT' 1 (right_mem_Icc.mpr zero_le_one))).2.2).comp w hi.contDiffAt)

theorem solve (E : Equation A) (z : X n) :
    ∃ u : X n → X n, u 0 = z ∧ (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ u v) ∧
      ∀ᶠ v in 𝓝 0, ∀ s ∈ J,
        HasDerivWithinAt (fun t => u (t • v)) (A (s • v) v (u (s • v))) J s := by
  obtain ⟨q,hq⟩ := path E z
  let P := (ContinuousLinearMap.snd ℝ (X n) (X n)).comp
    (ContinuousLinearMap.snd ℝ (X n) (X n × X n))
  let u := fun v => P (q v 1)
  have he (v : X n) (hv : Sol E v z (q v)) (t : ℝ) (ht : t ∈ J)
      (h : Sol E (t • v) z (q (t • v))) : u (t • v) = P (q v t) := by
    have hh := h.unique (hv.reparam ht) (right_mem_Icc.mpr zero_le_one)
    rw [mul_one] at hh
    exact (congrArg P hh).trans rfl
  refine ⟨u, ?_, hq.mono (fun v h => P.contDiff.contDiffAt.comp v h.2), ?_⟩
  · have h := hq.self_of_nhds.1
    have h0 := he 0 h 0 (left_mem_Icc.mpr zero_le_one) (by simpa using h)
    rw [zero_smul,h.init] at h0
    exact h0
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hq
  filter_upwards [Metric.ball_mem_nhds (0 : X n) hr] with v hv s hs
  have h := (hsub hv).1
  have ht (t : ℝ) (ht : t ∈ J) : u (t • v) = P (q v t) := by
    apply he v h t ht
    have hm : t • v ∈ Metric.ball (0 : X n) r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      rw [Metric.mem_ball,dist_zero_right] at hv
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
    exact (hsub hm).1
  have hd : HasDerivWithinAt (fun t => P (q v t))
      (A (q v s).1 (q v s).2.1 (P (q v s))) J s :=
    P.hasFDerivAt.comp_hasDerivWithinAt s (h.deriv s hs)
  rw [(h.components hs).1,(h.components hs).2,← ht s hs] at hd
  exact hd.congr_of_mem ht hs
end Ray

namespace NormalChart
open Heat.Radial.C0303 Set Filter
variable {g : RiemannianMetric M} {o : Orientation M} {p : M} (C : NormalChart g o p)
local notation "V" => X M.dim
local notation "J" => Geometry.unitInterval

structure Gauge (C : NormalChart g o p) where
  U : Set M
  op : IsOpen U
  mem : p ∈ U
  sub : U ⊆ C.chart.target
  b : ∀ y, Frame M y
  sm : FrameOn M U b
  orth : ∀ y ∈ U, orthonormal g y (b y)

theorem gauge : Nonempty C.Gauge := by
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame g p
  have ht : p ∈ C.chart.target :=
    (congrArg (fun y => y ∈ C.chart.target) C.center).mp (C.chart.map_source C.mem)
  exact ⟨⟨_, (isOpen_extChartAt_source (I := M.model) p).inter C.chart.open_target,
    ⟨mem_extChartAt_source _,ht⟩,inter_subset_right,b,fun i => (hb i).mono inter_subset_left,
    fun y _ => ho y⟩⟩

namespace Gauge
variable {C} (G : Gauge C)
def coeff (i a j : Fin M.dim) (y : M) : ℝ :=
  g.g y (nabla g (C.field i) (fun r => G.b r j) y) (G.b y a)

lemma smoothCoeff (i a j) : ScalarOn M G.U (G.coeff i a j) :=
  g.smooth _ G.op _ _ (nabla_smooth g G.op ((C.fieldSmooth i).mono G.sub) (G.sm j)) (G.sm a)

def A (x v u : V) : V := fun a =>
  -(∑ i, v i * ∑ j, G.coeff i a j (C.chart x) * u j)

def equation : Ray.Equation G.A where
  U := C.chart.source ∩ C.chart ⁻¹' G.U
  op := C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source G.op
  zero := ⟨C.mem,show C.chart 0 ∈ G.U by rw [C.center]; exact G.mem⟩
  homogeneous := by
    intro x v z t
    funext a
    simp [A,Finset.mul_sum,mul_assoc]
  smooth := by
    intro q hq
    have hcoef (i a j) : ContDiffAt ℝ ∞ (fun w : Ray.State M.dim =>
        G.coeff i a j (C.chart w.1)) q := by
      have hf := contMDiffAt_iff_contDiffAt.mp
        (((G.smoothCoeff i a j).contMDiffAt (G.op.mem_nhds hq.2)).comp q.1
          (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hq.1)))
      exact hf.comp q contDiffAt_fst
    have h₁ : ContDiffAt ℝ ∞ (fun w : Ray.State M.dim => w.2.1) q :=
      contDiffAt_snd.fst
    have h₂ : ContDiffAt ℝ ∞ (fun w : Ray.State M.dim => w.2.2) q :=
      contDiffAt_snd.snd
    refine h₁.prodMk (contDiffAt_const.prodMk (contDiffAt_pi.mpr fun a => ?_))
    exact (ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp h₁ i).mul
      (ContDiffAt.sum (fun j _ => (hcoef i a j).mul (contDiffAt_pi.mp h₂ j))))).neg

def sectionOf (u : V → V) : TangentField M :=
  fun y => ∑ j, u (C.chart.symm y) j • G.b y j

lemma sectionSmooth {u : V → V} {W : Set M} (h : W ⊆ G.U)
    (hu : ∀ y ∈ W, ContDiffAt ℝ ∞ u (C.chart.symm y)) :
    VectorFieldOn M W (G.sectionOf u) := by
  apply ContMDiffOn.sum_section
  intro j _
  have hc : ScalarOn M W (fun y => u (C.chart.symm y) j) := by
    intro y hy
    exact ((contMDiffAt_iff_contDiffAt.mpr (contDiffAt_pi.mp (hu y hy) j)).comp y
      (C.inverse.contMDiffAt (C.chart.open_target.mem_nhds (G.sub (h hy))))).contMDiffWithinAt
  exact hc.smul_section ((G.sm j).mono h)

lemma pair (u : V → V) {y : M} (hy : y ∈ G.U) (a) :
    g.g y (G.sectionOf u y) (G.b y a) = u (C.chart.symm y) a := by
  have hg (j) : g.g y (G.b y j) (G.b y a) = if j = a then 1 else 0 := by
    change gram g y (G.b y) j a = _
    rw [show gram g y (G.b y) = 1 from G.orth y hy, Matrix.one_apply]
  simp [sectionOf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,hg]

lemma covEq (u : V → V) {W : Set M} (ho : IsOpen W) (h : W ⊆ G.U)
    (hw : VectorFieldOn M W (G.sectionOf u)) {y : M} (hy : y ∈ W)
    (v : V) (a : Fin M.dim) :
    g.g y (leviCivita g (G.sectionOf u) y (C.speedField v y)) (G.b y a) =
    d (fun r => g.g r (G.sectionOf u r) (G.b r a)) y (C.speedField v y) +
      ∑ i, v i * ∑ j, G.coeff i a j y * u (C.chart.symm y) j := by
  have hY : VectorFieldOn M W (C.speedField v) :=
    ContMDiffOn.sum_section fun i _ =>
      (contMDiffOn_const (c := v i)).smul_section ((C.fieldSmooth i).mono (h.trans G.sub))
  have hb : FrameOn M W G.b := fun i => (G.sm i).mono h
  refine (coframeDerivative g ho hy hb (fun r hr => G.orth r (h hr)) hY hw a).symm.trans ?_
  congr 1
  simp_rw [G.pair u (h hy), Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => v i * (G.coeff i a j y * u (C.chart.symm y) j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  let L := leviLinear g (diff_of_smooth ho hy (hb j))
  change g.g y (L (∑ i, v i • C.field i y)) (G.b y a) * _ = _
  rw [map_sum, map_sum, LinearMap.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  rfl

include G in
lemma parallelOne (cl : Closed M) (w : Tangent M p) :
    ∃ Z : TangentField M, Z p = w ∧ (∃ W : Set M, IsOpen W ∧ p ∈ W ∧ VectorFieldOn M W Z) ∧
      ∀ᶠ v in 𝓝 (0 : V), ∀ s ∈ J, leviCivita g Z (C.chart (s • v))
        (C.speedField v (C.chart (s • v))) = 0 := by
  let z : V := fun i => g.g p w (G.b p i)
  obtain ⟨u,hu,hs,hd⟩ := Ray.solve G.equation z
  have hp : C.chart.symm p = 0 :=
    (congrArg C.chart.symm C.center).symm.trans (C.chart.left_inv C.mem)
  have hn : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ u (C.chart.symm y) :=
    (C.chart.symm.continuousAt (G.sub G.mem)).eventually (by rwa [hp])
  obtain ⟨W,hW,ho,hmem⟩ := mem_nhds_iff.mp (inter_mem (G.op.mem_nhds G.mem) hn)
  have h : W ⊆ G.U := fun _ hy => (hW hy).1
  have hw := G.sectionSmooth (u := u) h (fun _ hy => (hW hy).2)
  refine ⟨G.sectionOf u, ?_, ⟨W,ho,hmem,hw⟩, ?_⟩
  · unfold sectionOf
    rw [hp,hu]
    exact (frameExpansion g (G.b p) (G.orth p G.mem) w).symm
  filter_upwards [C.smallRays ho hmem,hd] with v hv hder s hs
  have hm := hv 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at hm
  obtain ⟨c,hc,h0,_⟩ := C.trajectory hm.1
  have ray (t) (ht : t ∈ J) := C.alongRay cl v c hc h0 ht (hv t ht).1
  have hy : c s ∈ W := (ray s hs) ▸ (hv s hs).2
  have vel : velocity c J s = C.speedField v (c s) :=
    C.velocityRay cl v c hc h0 hs (hv s hs).1
  rw [ray s hs]
  rw [frameExpansion g (G.b (c s)) (G.orth _ (h hy))
    (leviCivita g (G.sectionOf u) (c s) (C.speedField v (c s)))]
  apply Finset.sum_eq_zero
  intro a _
  have hsc := curve_scalar (ho.mem_nhds hy)
    (g.smooth _ ho _ _ hw ((G.sm a).mono h)) hc hs
  have hd' := (hasDerivWithinAt_pi.mp (hder s hs)) a
  have hh : HasDerivWithinAt (fun t => g.g (c t) (G.sectionOf u (c t)) (G.b (c t) a))
      (G.A (s • v) v (u (s • v)) a) J s := by
    refine hd'.congr_of_mem ?_ hs
    intro t ht
    rw [← ray t ht,G.pair u (h (hv t ht).2),C.chart.left_inv (hv t ht).1]
  have eq := (unitUnique hs).eq_deriv J hsc hh
  rw [vel] at eq
  rw [G.covEq u ho h hw hy, eq]
  have e : C.chart.symm (c s) = s • v := by rw [← ray s hs,C.chart.left_inv (hv s hs).1]
  simp only [A,ray s hs,e,neg_add_cancel,zero_smul]

end Gauge

def ParallelGerm (Z : TangentField M) : Prop :=
  ∀ᶠ v in 𝓝 (0 : V), ∀ s ∈ J,
    leviCivita g Z (C.chart (s • v)) (C.speedField v (C.chart (s • v))) = 0

lemma pairConstant (cl : Closed M) {U : Set M} (ho : IsOpen U) (hp : p ∈ U)
    {Y Z : TangentField M} (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z)
    (pa : C.ParallelGerm Y) (pb : C.ParallelGerm Z) :
    ∀ᶠ y in 𝓝 p, g.g y (Y y) (Z y) = g.g p (Y p) (Z p) := by
  have hchart : ∀ᶠ v in 𝓝 (0 : V),
      g.g (C.chart v) (Y (C.chart v)) (Z (C.chart v)) = g.g p (Y p) (Z p) := by
    filter_upwards [C.smallRays ho hp,pa,pb] with v hv ha hb
    have hm := hv 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul] at hm
    obtain ⟨c,hc,h0,hend⟩ := C.trajectory hm.1
    let f := fun y => g.g y (Y y) (Z y)
    have h (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt (fun t => f (c t)) 0 J s := by
      have e := C.alongRay cl v c hc h0 hs (hv s hs).1
      have hy : c s ∈ U := e ▸ (hv s hs).2
      have vv : velocity c J s = C.speedField v (c s) :=
        C.velocityRay cl v c hc h0 hs (hv s hs).1
      have hsc := curve_scalar (ho.mem_nhds hy) (g.smooth _ ho _ _ hY hZ) hc hs
      have hx := compatible M g _ (ho.inter (isOpen_extChartAt_source (I := M.model) (c s)))
        (extend (c s) (velocity c J s)) Y Z ((extend_smooth _ _).mono inter_subset_right)
        (hY.mono inter_subset_left) (hZ.mono inter_subset_left) _ ⟨hy,mem_extChartAt_source _⟩
      simp only [nabla,extend_self] at hx
      rw [hx,vv,← e,ha s hs,hb s hs,map_zero,LinearMap.zero_apply,map_zero,add_zero] at hsc
      exact hsc
    have hh := constant_of_derivWithin_zero (f := fun t => f (c t))
      (fun s hs => (h s hs).differentiableWithinAt)
      (fun s hs => (h s (Ico_subset_Icc_self hs)).derivWithin
        (unitUnique (Ico_subset_Icc_self hs))) 1 (right_mem_Icc.mpr zero_le_one)
    have hbase : c 0 = p := congrArg Prod.fst h0
    rw [hend,hbase] at hh
    exact hh
  have ht : p ∈ C.chart.target :=
    (congrArg (fun y => y ∈ C.chart.target) C.center).mp (C.chart.map_source C.mem)
  have he : C.chart.symm p = 0 :=
    (congrArg C.chart.symm C.center).symm.trans (C.chart.left_inv C.mem)
  have ht' := C.chart.symm.continuousAt ht
  have ht'' : Tendsto C.chart.symm (𝓝 p) (𝓝 0) := by simpa only [he] using ht'.tendsto
  filter_upwards [ht''.eventually hchart,C.chart.open_target.mem_nhds ht] with y hy hym
  rwa [C.chart.right_inv hym] at hy

lemma basisFromGram {y : M} (z : Fin M.dim → Tangent M y)
    (h : ∀ i j, g.g y (z i) (z j) = if i = j then 1 else 0) :
    ∃ b : Frame M y, ∀ i, b i = z i := by
  have hi : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (fun v => g.g y v (z i)) ha
    simpa [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,h] using hh
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' z hi
    (Module.finrank_eq_card_basis (basis y)).symm, fun _ => by rw [coe_basisOfLinearIndependentOfCardEqFinrank']⟩

theorem parallelExists (cl : Closed M) : Nonempty C.ParallelBasis := by
  classical
  obtain ⟨G⟩ := C.gauge
  choose Z hz hs ha using fun i => G.parallelOne cl (C.initial i)
  choose U ho hp hu using hs
  have hU : ∀ᶠ y in 𝓝 p, ∀ i, y ∈ U i :=
    eventually_all.mpr fun i => (ho i).mem_nhds (hp i)
  have hpair : ∀ᶠ y in 𝓝 p, ∀ i j, g.g y (Z i y) (Z j y) = if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [C.pairConstant cl ((ho i).inter (ho j)) ⟨hp i,hp j⟩
      ((hu i).mono inter_subset_left) ((hu j).mono inter_subset_right) (ha i) (ha j)] with y hy
    rw [hy,hz,hz]
    change gram g p C.initial i j = _
    rw [show gram g p C.initial = 1 from C.orth, Matrix.one_apply]
  obtain ⟨W,hW,hopen,hpW⟩ := mem_nhds_iff.mp (hU.and hpair)
  have hw (y : M) (hy : y ∈ W) : ∀ i j, g.g y (Z i y) (Z j y) = if i = j then 1 else 0 :=
    (hW hy).2
  have hex (y : M) : ∃ b : Frame M y, y ∈ W → ∀ i, b i = Z i y := by
    by_cases hy : y ∈ W
    · obtain ⟨b,hb⟩ := basisFromGram (g := g) (fun i => Z i y) (hw y hy)
      exact ⟨b,fun _ => hb⟩
    exact ⟨basis y,fun h => (hy h).elim⟩
  choose b hb using hex
  refine ⟨⟨b,W,hopen,hpW,?_,?_,?_,?_⟩⟩
  · intro i
    have hs : W ⊆ U i := fun _ hy => (hW hy).1 i
    apply ((hu i).mono hs).congr
    intro y hy
    simp only [hb y hy i]
  · intro y hy
    unfold orthonormal
    ext i j
    simp only [gram,Matrix.of_apply,hb y hy,hw y hy,Matrix.one_apply]
  · exact DFunLike.ext _ _ fun i => (hb p hpW i).trans (hz i)
  · have hpar : ∀ᶠ v in 𝓝 (0 : V), ∀ i, ∀ s ∈ J, leviCivita g (Z i)
        (C.chart (s • v)) (C.speedField v (C.chart (s • v))) = 0 :=
      eventually_all.mpr ha
    filter_upwards [C.smallRays hopen hpW,hpar] with v hv h s hs i
    have he : (fun y => b y i) =ᶠ[𝓝 (C.chart (s • v))] Z i :=
      eventuallyEq_of_mem (hopen.mem_nhds (hv s hs).2) fun y hy => hb y hy i
    exact (nabla_congr g (C.speedField v) he).trans (h i s hs)

end NormalChart

theorem modelExists : modelExistsType :=
  modelExistsOfParallel fun cl C => C.parallelExists cl

end IndexGeometry.GEO12.SignatureRadial
