import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PlaneProjection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set MeasureTheory
open IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.TangentFlow
namespace IndexGeometry.GEO12.PlaneProjection
abbrev FrameMap (m : ℕ) := ((Fin m → ℝ) × ℝ) ≃L[ℝ] Ambient m
open Geometry Matrix
variable {M L : Manifold} {m : ℕ}
abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
section GraphLimit
variable {U : Set (Base m)} {z : Base m} {u : Base m → ℝ} {v : ℕ → Base m → ℝ}
    (A : FrameMap m) (a : Ambient m)
    (ho : IsOpen U) (hz : z ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hl : ∀ k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j))
      (iteratedFDeriv ℝ k u) atTop U)

include ho hz hu hl

theorem graphJet_tendsto (k : ℕ) :
    Tendsto (fun p : ℕ × Base m => iteratedFDeriv ℝ k (v p.1) p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (iteratedFDeriv ℝ k u z)) := by
  have d := (hu.contDiffAt (ho.mem_nhds hz)).continuousAt_iteratedFDeriv
    (show (k : ℕ∞ω) ≤ ∞ by simp)
  exact (d.tendsto.comp tendsto_snd).congr_uniformity
    (ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (hl k) z hz)

end GraphLimit
open private gramChange from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

def liftDiff (p : Model M → M) (w : Model M) : Model M →ₗ[ℝ] Tangent M (p w) :=
  (mfderiv 𝓘(ℝ, Model M) M.model p w).toLinearMap

theorem lift_jacobian (f : M → Ambient m) {p : Model M → M} {w : Model M}
    (hp : MDifferentiableAt 𝓘(ℝ, Model M) M.model p w)
    (hinj : Function.Injective (liftDiff p w)) {a : M} (ha : p w ∈ (extChartAt M.model a).source) :
    |(fderiv ℝ ((extChartAt M.model a) ∘ p) w).det| *
      Real.sqrt (inducedGram f (p w) (chartFrame a (p w))).det =
    Real.sqrt (inducedGram f (p w)
      (fun i => liftDiff p w (Pi.basisFun ℝ (Fin M.dim) i))).det := by
  let B := Pi.basisFun ℝ (Fin M.dim)
  have fd : Module.finrank ℝ (Model M) = Module.finrank ℝ (Tangent M (p w)) := by
    rw [Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis (basis (p w))]
  let C := LinearEquiv.ofBijective (liftDiff p w)
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mp hinj⟩
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt ha
  let b := B.map e.symm.toLinearEquiv
  let c := B.map C
  let D := fderiv ℝ ((extChartAt M.model a) ∘ p) w
  have hb : ⇑b = chartFrame a (p w) := by
    funext i
    unfold chartFrame Geometry.extend components
    rw [mfderiv_extChartAt_self, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  have de : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) (p w) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using ha)
  have eq := mfderiv_comp w (de.mdifferentiableAt (by simp)) hp
  rw [mfderiv_eq_fderiv, ← he] at eq
  have em : b.toMatrix c = LinearMap.toMatrix B B D.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    have d : D (B j) = e (c j) := DFunLike.congr_fun eq (B j)
    change B.repr (e (c j)) i = B.repr (D (B j)) i
    rw [d]
  rw [← hb]
  change |D.det| * _ = Real.sqrt (inducedGram f (p w) c).det
  rw [gramChange f (p w) b c,em,LinearMap.det_toMatrix, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

def graphArea (A : FrameMap m) (d : (Fin m → ℝ) →L[ℝ] ℝ) : ℝ :=
  let B := Pi.basisFun ℝ (Fin m)
  Real.sqrt (Matrix.gram ℝ (fun i => A (B i, d (B i)))).det

theorem graphArea_pos (A : FrameMap m) (d : (Fin m → ℝ) →L[ℝ] ℝ) :
    0 < graphArea A d := by
  let B := Pi.basisFun ℝ (Fin m)
  let T := A.toLinearEquiv.toLinearMap.comp ((LinearMap.id (R := ℝ)).prod d.toLinearMap)
  have hi : Function.Injective T := fun x y h => congrArg Prod.fst (A.injective h)
  exact Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent
    (B.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hi))).det_pos

theorem graph_area_formula {w : Model M} {p : Model M → M}
    {f : M → Ambient M.dim} (hf : hypersurface f)
    (hp : MDifferentiableAt 𝓘(ℝ, Model M) M.model p w)
    {u : Model M → ℝ} (hu : DifferentiableAt ℝ u w)
    {A : FrameMap M.dim} {y : Ambient M.dim} {R : ℝ} (hr : 0 < R)
    (he : ∀ᶠ v in 𝓝 w, R • f (p v) = y + A (v,u v))
    {a : M} (ha : p w ∈ (extChartAt M.model a).source) :
    R ^ M.dim * (|(fderiv ℝ ((extChartAt M.model a) ∘ p) w).det| *
      Real.sqrt (inducedGram f (p w) (chartFrame a (p w))).det) =
    graphArea A (fderiv ℝ u w) := by
  have df := hf.2.2.1.mdifferentiable (by simp) (p w)
  have eq := mfderiv_comp w df hp
  rw [mfderiv_eq_fderiv] at eq
  have d := (mdifferentiableAt_iff_differentiableAt.mp (df.comp w hp)).hasFDerivAt
  have d' := (A.toContinuousLinearMap.hasFDerivAt.comp w
    ((hasFDerivAt_id w).prodMk hu.hasFDerivAt)).const_add y
  have ev : R • (f ∘ p) =ᶠ[𝓝 w] (fun v => y + (A.toContinuousLinearMap ∘ (fun v => (id v,u v))) v) := he
  have ed := (d.const_smul R).fderiv.symm.trans (ev.fderiv_eq.trans d'.fderiv)
  have e (b : Model M) : R • differential f (p w) (liftDiff p w b) =
      A (b,fderiv ℝ u w b) := by
    have e' : fderiv ℝ (f ∘ p) w b = differential f (p w) (liftDiff p w b) :=
      DFunLike.congr_fun eq b
    rw [← e']
    exact DFunLike.congr_fun ed b
  have hi : Function.Injective (liftDiff p w) := by
    intro b c h
    exact congrArg Prod.fst (A.injective ((e b).symm.trans (by rw [h,e])))
  rw [lift_jacobian f hp hi ha]
  let B := Pi.basisFun ℝ (Fin M.dim)
  have eg : Matrix.gram ℝ (fun i => A (B i, fderiv ℝ u w (B i))) =
      (R ^ 2) • inducedGram f (p w) (fun i => liftDiff p w (B i)) := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, ← e, real_inner_smul_left, real_inner_smul_right,
      Matrix.smul_apply, smul_eq_mul, inducedGram]
    ring
  unfold graphArea
  dsimp only
  rw [eg, Matrix.det_smul,Fintype.card_fin,pow_right_comm,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ R ^ M.dim)]


abbrev Space (m : ℕ) := Fin m → ℝ
abbrev std (m : ℕ) := Pi.basisFun ℝ (Fin m)

def graphGram (A : FrameMap m) (d : Space m →L[ℝ] ℝ) :=
  Matrix.of (fun i j => ⟪A (std m i,d (std m i)), A (std m j,d (std m j))⟫_ℝ)

def fixedTime (s : ℝ) : Space m → Base m := fun w => (s,w)

lemma fixedTime_smooth (s : ℝ) (w : Space m) :
    ContDiffAt ℝ ∞ (fixedTime s) w := contDiffAt_const.prodMk contDiffAt_id

lemma fixedTime_deriv (s : ℝ) (w : Space m) :
    fderiv ℝ (fixedTime s) w = (0 : Space m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Space m)) :=
  ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w)).fderiv

structure Projection (n : Ambient m) where
  T : Ambient m →L[ℝ] Space m
  short : ∀ x, ‖WithLp.toLp 2 (T x)‖ ≤ ‖x‖
  pair : ∀ x y, ⟪x,n⟫_ℝ = 0 → ⟪y,n⟫_ℝ = 0 →
    ⟪WithLp.toLp 2 (T x),WithLp.toLp 2 (T y)⟫_ℝ = ⟪x,y⟫_ℝ
  ker : ∀ x, T x = 0 → ∃ b : ℝ, b • n = x

open Submodule in
theorem planeProjection_exists {n : Ambient m} (hn : ‖n‖ = 1) :
    Nonempty (Projection n) := by
  have ne : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have : Fact (Module.finrank ℝ (Ambient m) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let K := (ℝ ∙ n)ᗮ
  let e : K ≃ₗᵢ[ℝ] Euc m := (OrthonormalBasis.fromOrthogonalSpanSingleton m ne).repr
  let J := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  refine ⟨⟨J.toContinuousLinearMap.comp
    (e.toContinuousLinearEquiv.toContinuousLinearMap.comp K.orthogonalProjectionOnto),?_,?_,?_⟩⟩
  · intro x
    change ‖e (K.orthogonalProjectionOnto x)‖ ≤ ‖x‖
    rw [e.norm_map]
    exact K.norm_orthogonalProjectionOnto_apply_le _
  · intro x y hx hy
    change ⟪e (K.orthogonalProjectionOnto x),e (K.orthogonalProjectionOnto y)⟫_ℝ = _
    have a : x ∈ K := mem_orthogonal_singleton_iff_inner_left.mpr hx
    have b : y ∈ K := mem_orthogonal_singleton_iff_inner_left.mpr hy
    rw [e.inner_map_map,
      show K.orthogonalProjectionOnto x = ⟨x,a⟩ from orthogonalProjectionOnto_mem_subspace_eq_self (⟨x,a⟩ : K),
      show K.orthogonalProjectionOnto y = ⟨y,b⟩ from orthogonalProjectionOnto_mem_subspace_eq_self (⟨y,b⟩ : K)]
    rfl
  · intro x hx
    change J (e (K.orthogonalProjectionOnto x)) = 0 at hx
    have h := orthogonalProjectionOnto_eq_zero_iff.mp
      (e.injective ((J.injective (hx.trans J.map_zero.symm)).trans e.map_zero.symm))
    unfold K at h
    rw [orthogonal_orthogonal] at h
    exact mem_span_singleton.mp h

variable {n : Ambient m} (Pj : Projection n)

def graphMap (A : FrameMap m) (d : Space m →L[ℝ] ℝ) : Space m →L[ℝ] Ambient m :=
  A.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ (Space m)).prod d)

include Pj in
theorem projection_det (A : FrameMap m) (d : Space m →L[ℝ] ℝ)
    (hn : ∀ b, ⟪A (b,d b),n⟫_ℝ = 0) :
    |(Pj.T.comp (graphMap A d)).det| = graphArea A d := by
  let D := Pj.T.comp (graphMap A d)
  let B := LinearMap.toMatrix (std m) (std m) D.toLinearMap
  have eg : graphGram A d = Bᵀ * B := by
    ext i j
    rw [graphGram,Matrix.of_apply,← Pj.pair _ _ (hn _) (hn _),
      EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
    simp only [dotProduct,Pi.star_apply,star_trivial, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    change D (std m j) k * D (std m i) k = B k i * B k j
    rw [mul_comm]
    simp [B,std]
  change |D.det| = Real.sqrt (graphGram A d).det
  rw [eg,Matrix.det_mul,Matrix.det_transpose, ← sq,Real.sqrt_sq_eq_abs]
  unfold B
  rw [LinearMap.det_toMatrix]

/-- Scalar mean value along a segment realizes a graph chord as a tangent vector,
    so it suffices to test the projected differential on the convex patch. -/
theorem injective_graph {D : Set (Space m)} (hc : Convex ℝ D)
    {u : Space m → ℝ} {A : FrameMap m} {a : Ambient m}
    (hu : ∀ b ∈ D, DifferentiableAt ℝ u b)
    (hd : ∀ b ∈ D, (Pj.T.comp (graphMap A (fderiv ℝ u b))).det ≠ 0) :
    InjOn (fun b => Pj.T (a + A (b,u b))) D := by
  intro x hx y hy he
  let l : ℝ → Space m := AffineMap.lineMap x y
  have sub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ D := hc.lineMap_mem hx hy ht
  have deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (u ∘ l) (fderiv ℝ u (l t) (y - x)) t :=
    (hu _ (sub _ ht)).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (u ∘ l)
    (fun t => fderiv ℝ u (l t) (y-x)) zero_lt_one
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => deriv t (Ioo_subset_Icc_self ht))
  simp [l] at eq
  let B := Pj.T.comp (graphMap A (fderiv ℝ u (l t)))
  have hi : Function.Injective B.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    exact not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (hd _ (sub _ (Ioo_subset_Icc_self ht))))
  have eb : B.toLinearMap (y-x) = 0 := by
    change Pj.T (A (y-x,fderiv ℝ u (l t) (y-x))) = 0
    rw [map_sub,eq,show ((y-x,u y-u x) : Space m × ℝ) = (y,u y) - (x,u x) from rfl,
      map_sub, map_sub]
    simp only [map_add,add_right_inj] at he
    rw [he,sub_self]
  exact (sub_eq_zero.mp (hi (eb.trans B.toLinearMap.map_zero.symm))).symm

lemma eventual_compact {X : Type} [TopologicalSpace X] {S : Set X} (hc : IsCompact S)
    (p : ℕ → X → Prop)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y ∈ U, p j y) :
    ∀ᶠ j in atTop, ∀ y ∈ S, p j y := by
  apply hc.induction_on (p := fun T => ∀ᶠ j in atTop, ∀ y ∈ T, p j y)
  · exact Eventually.of_forall (by simp)
  · intro s t hst ht
    filter_upwards [ht] with j hj y hy
    exact hj y (hst hy)
  · intro s t hs ht
    filter_upwards [hs,ht] with j hj hk y hy
    exact hy.elim (hj y) (hk y)
  · intro x hx
    obtain ⟨U,hU,he⟩ := h x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,he⟩

def JacBound (T : Ambient m →L[ℝ] Space m) (ε : ℝ) (A : FrameMap m)
    (d : Space m →L[ℝ] ℝ) :=
  graphArea A d < (1+ε) * |(T.comp (graphMap A d)).det|

theorem jacBound_open (T : Ambient m →L[ℝ] Space m) (ε : ℝ) (A : FrameMap m) :
    IsOpen {d | JacBound T ε A d} := by
  have ag : Continuous (graphArea A) := by
    unfold graphArea
    apply Continuous.sqrt
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    dsimp [Matrix.gram]
    fun_prop
  apply isOpen_lt ag
  apply continuous_const.mul
  apply Continuous.abs
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (std m)]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix_apply, std, Pi.basisFun_repr]
  change Continuous (fun d : Space m →L[ℝ] ℝ => T (A (std m j,d (std m j))) i)
  fun_prop

lemma spatial_slope {u : Base m → ℝ} {z : Base m} (h : DifferentiableAt ℝ u z) :
    fderiv ℝ (u ∘ fixedTime z.1) z.2 =
      (fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ ℝ (Space m)) := by
  rw [fderiv_comp z.2 h ((fixedTime_smooth z.1 z.2).differentiableAt (by simp)),
    fixedTime_deriv]
  rfl

lemma jacBound_patch {U : Set (Base m)} {u : Base m → ℝ}
    {v : ℕ → Base m → ℝ} {z : Base m} (ho : IsOpen U) (hz : z ∈ U)
    (hu : ContDiffOn ℝ ∞ u U)
    (hl : ∀ k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (v j))
      (iteratedFDeriv ℝ k u) atTop U)
    {A : FrameMap m} {ε : ℝ}
    (hb : JacBound Pj.T ε A (fderiv ℝ (u ∘ fixedTime z.1) z.2)) :
    ∃ W ∈ 𝓝 z, ∀ᶠ j in atTop, ∀ w ∈ W,
      JacBound Pj.T ε A ((fderiv ℝ (v j) w).comp (ContinuousLinearMap.inr ℝ ℝ (Space m))) := by
  let C := continuousMultilinearCurryFin1 ℝ (Base m) ℝ
  have e (f : Base m → ℝ) (w : Base m) : C (iteratedFDeriv ℝ 1 f w) = fderiv ℝ f w := by
    apply ContinuousLinearMap.ext; intro b
    simp [C]
  have d := (C.continuous.tendsto _).comp (graphJet_tendsto ho hz hu hl 1)
  simp only [Function.comp_def,e] at d
  have c : Continuous (fun F : Base m →L[ℝ] ℝ =>
      F.comp (ContinuousLinearMap.inr ℝ ℝ (Space m))) := by fun_prop
  rw [spatial_slope ((hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))] at hb
  obtain ⟨p,hp,b,hb',he⟩ := eventually_prod_iff.mp
    (((c.tendsto _).comp d).eventually ((jacBound_open Pj.T ε A).mem_nhds hb))
  exact ⟨{w | b w},hb',hp.mono fun _ hj _ hw => he hj hw⟩

lemma plane_slope {u : Space m → ℝ} {a : Ambient m} {A : FrameMap m}
    {c : ℝ} (hu : DifferentiableAt ℝ u 0)
    (he : ∀ᶠ b in 𝓝 0, ⟪a + A (b,u b),n⟫_ℝ = c) (b : Space m) :
    ⟪A (b,fderiv ℝ u 0 b),n⟫_ℝ = 0 := by
  let B := innerSL ℝ n
  have d := B.hasFDerivAt.comp 0 ((A.toContinuousLinearMap.hasFDerivAt.comp 0
    ((hasFDerivAt_id _).prodMk hu.hasFDerivAt)).const_add a)
  have e := d.unique ((hasFDerivAt_const (𝕜 := ℝ) c (0 : Space m)).congr_of_eventuallyEq (by
    filter_upwards [he] with w hw
    exact (real_inner_comm _ _).trans hw))
  rw [real_inner_comm]
  exact DFunLike.congr_fun e b

def Good (T : Ambient M.dim →L[ℝ] Model M) (ε : ℝ) (f : M → Ambient M.dim) (x : M) :=
  ∀ a : M, x ∈ (extChartAt M.model a).source →
    Real.sqrt (inducedGram f x (chartFrame a x)).det ≤ (1+ε) *
      |(fderiv ℝ (T ∘ f ∘ (extChartAt M.model a).symm) (extChartAt M.model a x)).det|

lemma proj_diff {f : M → Ambient M.dim} (hf : hypersurface f)
    (T : Ambient M.dim →L[ℝ] Model M) {a : M} {z : Model M}
    (hz : z ∈ (extChartAt M.model a).target) :
    DifferentiableAt ℝ (T ∘ f ∘ (extChartAt M.model a).symm) z := by
  have hb := ModelWithCorners.Boundaryless.of_boundary_eq_empty hf.2.1
  have ht : (extChartAt M.model a).target ∈ 𝓝 z := by
    let e := extChartAt M.model a
    have hs := (extChartAt M.model a).map_target hz
    rw [extChartAt_source] at hs
    rw [← e.right_inv hz]
    exact mem_interior_iff_mem_nhds.mp ((M.model.isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (chart_mem_atlas _ a) hs).mp BoundarylessManifold.isInteriorPoint)
  have de := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a z hz).contMDiffAt
    ht).mdifferentiableAt (by simp)
  exact T.differentiableAt.comp z (mdifferentiableAt_iff_differentiableAt.mp
    ((hf.2.2.1.mdifferentiable (by simp) _).comp z de))

lemma graph_good {w : Model M} {p : Model M → M}
    {f : M → Ambient M.dim} (hf : hypersurface f)
    (hp : MDifferentiableAt 𝓘(ℝ, Model M) M.model p w)
    {u : Model M → ℝ} (hu : DifferentiableAt ℝ u w)
    {A : FrameMap M.dim} {y : Ambient M.dim} {ε : ℝ}
    {T : Ambient M.dim →L[ℝ] Model M}
    (he : ∀ᶠ v in 𝓝 w, f (p v) = y + A (v,u v))
    (hb : JacBound T ε A (fderiv ℝ u w)) : Good T ε f (p w) := by
  intro a ha
  have eq := graph_area_formula hf hp hu (A := A) (y := y) one_pos (by simpa using he) ha
  rw [one_pow,one_mul] at eq
  let e := extChartAt M.model a
  let D := fderiv ℝ (e ∘ p) w
  let H := T ∘ f ∘ e.symm
  have pos : 0 < |D.det| := by
    have h := graphArea_pos A (fderiv ℝ u w)
    rw [← eq] at h
    exact pos_of_mul_pos_left h (Real.sqrt_nonneg _)
  have de : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e (p w) :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using ha)
  have d := (proj_diff hf T (e.map_source ha)).hasFDerivAt.comp w
    (mdifferentiableAt_iff_differentiableAt.mp ((de.mdifferentiableAt (by simp)).comp w hp)).hasFDerivAt
  have dh : HasFDerivAt (H ∘ (e ∘ p)) (T.comp (graphMap A (fderiv ℝ u w))) w := by
    apply (T.hasFDerivAt.comp w ((A.toContinuousLinearMap.hasFDerivAt.comp w
      ((hasFDerivAt_id w).prodMk hu.hasFDerivAt)).const_add y)).congr_of_eventuallyEq
    filter_upwards [he,hp.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with v hv hv'
    change T (f (e.symm (e (p v)))) = T (y + A (v,u v))
    rw [e.left_inv hv',hv]
  have det : (T.comp (graphMap A (fderiv ℝ u w))).det =
      (fderiv ℝ H (e (p w))).det * D.det := by
    rw [dh.unique d]
    exact LinearMap.det_comp _ _
  unfold JacBound at hb
  rw [det,abs_mul,← mul_assoc,mul_comm _ |D.det|,← eq] at hb
  exact (lt_of_mul_lt_mul_left hb pos.le).le

lemma vertical_ne {A : FrameMap m} {d : Space m →L[ℝ] ℝ} (hn : ‖n‖ = 1)
    (hd : ∀ b, ⟪A (b,d b),n⟫_ℝ = 0) : ⟪A (0,1),n⟫_ℝ ≠ 0 := by
  intro h
  obtain ⟨⟨b,t⟩,e⟩ := A.surjective n
  have hz : ⟪n,n⟫_ℝ = 0 := by
    conv_lhs => lhs; rw [← e]
    rw [show (b,t) = (b,d b) + (t - d b) • ((0,1) : Space m × ℝ) by
          ext <;> simp, map_add,map_smul,inner_add_left,hd,real_inner_smul_left,h]
    ring
  simp [hn] at hz

lemma plane_inj (hn : ‖n‖ = 1) {x y : Ambient m}
    (he : ⟪x,n⟫_ℝ = ⟪y,n⟫_ℝ) (ht : Pj.T x = Pj.T y) : x = y := by
  obtain ⟨b,hb⟩ := Pj.ker (x-y) (by rw [map_sub,ht,sub_self])
  have h : ⟪x-y,n⟫_ℝ = 0 := by rw [inner_sub_left,he,sub_self]
  rw [← hb,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at h
  exact sub_eq_zero.mp (by rw [← hb,h,zero_smul])

section Local
variable {ν : Ambient M.dim} (P : Projection ν)
  {G : ℕ → ℝ → M → Ambient M.dim} {N : ℝ → L → Ambient M.dim}
  {J : ℕ → Set ℝ} {ε c : ℝ}

/-- Over a plane point all limit branches pass through the same center.
    Parameter injectivity and multiplicity one then give a single approximating lift. -/
lemma patch {a : Ambient M.dim} (hn : ‖ν‖ = 1)
    (hi : Function.Injective (N (-1))) (hr : range (N (-1)) = {x | ⟪x,ν⟫_ℝ = c})
    (ha : a ∈ range (N (-1))) (hg : immersedGraphSheets G N 1 a (-1))
    (hf : ∀ᶠ j in atTop, hypersurface (G j (-1))) (hε : 0 < ε) :
    ∃ W ∈ 𝓝 a, ∀ᶠ j in atTop, InjOn (P.T ∘ G j (-1)) (G j (-1) ⁻¹' W) ∧
      ∀ x, G j (-1) x ∈ W → Good P.T ε (G j (-1)) x := by
  obtain ⟨k,A,U,V,u,v,hk,ho,h0,_,hv,hv0,⟨p,hp,hq⟩,hs,hl⟩ := hg
  let i : Fin k := ⟨0,hk⟩
  let t : Model M → Base M.dim := fixedTime (-1)
  have ht (w : Model M) : ContDiffAt ℝ ∞ t w := fixedTime_smooth _ _
  have hu : U ∈ 𝓝 (t 0) := ho.mem_nhds h0
  have ep (b : Model M) (hb : t b ∈ U) (l : Fin k) :
      ⟪a + A (b,u l (t b)),ν⟫_ℝ = c := by
    have h : a + A (b,u l (t b)) ∈ range (N (-1)) :=
      ⟨p l (t b),( (hq _ hb).2.1 l).2⟩
    rw [hr] at h
    exact h
  have du := (((hp i).2.contDiffAt hu).comp 0 (ht 0)).differentiableAt (by simp)
  have slope := plane_slope (n := ν) (a := a) (A := A) (c := c) du
    (((ht 0).continuousAt.eventually (eventually_mem_set.mpr hu)).mono fun b hb => ep b hb i)
  have vert := vertical_ne hn slope
  have center (l : Fin k) : N (-1) (p l (t 0)) = a := by
    have h := ep 0 h0 l
    have ea : ⟪a,ν⟫_ℝ = c := by rwa [hr] at ha
    rw [inner_add_left,ea,add_eq_left,
      show ((0,u l (t 0)) : Model M × ℝ) = u l (t 0) • ((0,1) : Model M × ℝ) by simp,
      map_smul,real_inner_smul_left] at h
    have e : u l (t 0) = 0 := (mul_eq_zero.mp h).resolve_right vert
    change N (t 0).1 (p l (t 0)) = a
    rw [((hq (t 0) h0).2.1 l).2]
    simp [t,fixedTime] at e ⊢
    simp [e]
  let r : Fin k × Fin 1 := (i,0)
  have uniq (l : Fin k × Fin 1) : l = r :=
    Prod.ext ((hq _ h0).1 (hi ((center l.1).trans (center i).symm))) (Subsingleton.elim _ _)
  have hb : JacBound P.T ε A (fderiv ℝ (u i ∘ t) 0) := by
    unfold JacBound
    rw [projection_det P A _ slope]
    exact lt_mul_of_one_lt_left (graphArea_pos _ _) (by linarith)
  obtain ⟨B,hB,hj⟩ := jacBound_patch P ho h0 (hp i).2 (hl r) hb
  obtain ⟨δ,hδ,hD⟩ := Metric.mem_nhds_iff.mp
    ((ht 0).continuousAt.preimage_mem_nhds (inter_mem hu hB))
  let D : Set (Model M) := Metric.ball 0 δ
  let W := (fun y => A.symm (y - a)) ⁻¹' (D ×ˢ V)
  have hw : W ∈ 𝓝 a := by
    apply (show ContinuousAt (fun y => A.symm (y - a)) a by fun_prop).preimage_mem_nhds
    apply (Metric.isOpen_ball.prod hv).mem_nhds
    simp [hv0,hδ]
  refine ⟨W,hw,?_⟩
  filter_upwards [hs,hj,hf] with j hs hj hf
  obtain ⟨q,hq',he⟩ := hs
  let g := G j (-1)
  let l := q r ∘ t
  let w := v j r ∘ t
  have mem (b) (h : b ∈ D) : t b ∈ U := (hD h).1
  have eq (b) (h : b ∈ D) : g (l b) = a + A (b,w b) :=
    ((he _ (mem b h)).2.1 r).2
  have lift (x) (h : g x ∈ W) : ∃ b ∈ D, l b = x := by
    let z := A.symm (g x - a)
    have hz : z ∈ D ×ˢ V := h
    have e : g x = a + A (z.1,z.2) := by
      change g x = a + A (A.symm (g x - a))
      rw [A.apply_symm_apply,add_comm,sub_add_cancel]
    obtain ⟨s,hs⟩ := (he _ (mem _ hz.1)).2.2 x z.2 hz.2 e
    rw [uniq s] at hs
    exact ⟨_,hz.1,hs⟩
  have dv (b) (h : b ∈ D) : DifferentiableAt ℝ (v j r) (t b) :=
    ((hq' r).2.contDiffAt (ho.mem_nhds (mem b h))).differentiableAt (by simp)
  have dw (b) (h : b ∈ D) : DifferentiableAt ℝ w b :=
    (dv b h).comp b ((ht b).differentiableAt (by simp))
  have bound (b) (h : b ∈ D) : JacBound P.T ε A (fderiv ℝ w b) := by
    have e : fderiv ℝ w b = _ := spatial_slope (dv b h)
    rw [e]
    exact hj _ (hD h).2
  constructor
  · have det (b) (h : b ∈ D) : (P.T.comp (graphMap A (fderiv ℝ w b))).det ≠ 0 := by
      intro e
      have bad := bound b h
      unfold JacBound at bad
      rw [e,abs_zero,mul_zero] at bad
      exact (graphArea_pos _ _).not_gt bad
    have inj := injective_graph P (a := a) (convex_ball (0 : Model M) δ) dw det
    intro x hx y hy h
    obtain ⟨b,hb,rfl⟩ := lift x hx
    obtain ⟨d,hd,rfl⟩ := lift y hy
    change P.T (g (l b)) = P.T (g (l d)) at h
    rw [eq b hb,eq d hd] at h
    exact congrArg l (inj hb hd h)
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := lift x hx
    have dl : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ l b :=
      ((hq' r).1.contMDiffAt (ho.mem_nhds (mem b hb))).comp b
        (contMDiffAt_iff_contDiffAt.mpr (ht b))
    exact graph_good hf (dl.mdifferentiableAt (by simp)) (dw b hb) (y := a)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) eq) (bound b hb)

lemma absent (hc : smoothLocalImmersionConvergence J G N 1) {a : Ambient M.dim}
    (ha : a ∉ range (N (-1))) :
    ∃ W ∈ 𝓝 a, ∀ᶠ j in atTop, ∀ x, G j (-1) x ∉ W := by
  obtain ⟨V,hV,he⟩ := (hc.2.2 (-1) (by norm_num) a).2 ha
  refine ⟨(fun y => ((-1 : ℝ),y)) ⁻¹' V,
    (show ContinuousAt (fun y => ((-1 : ℝ),y)) a by fun_prop).preimage_mem_nhds hV,?_⟩
  filter_upwards [he] with j hj x hx
  exact hj (-1,G j (-1) x) hx (by norm_num) ⟨x,rfl⟩

end Local

theorem eventual_projection : Specs.IndexGeometry.GEO12.eventualProjection := by
  intro M L G N J _ hc hs hf R _ ε hε
  obtain ⟨hi,ν,c,hn,hr⟩ := hs
  obtain ⟨P⟩ := planeProjection_exists hn
  let B := Metric.closedBall (0 : Ambient M.dim) R
  have compact : IsCompact B := isCompact_closedBall _ _
  -- The diagonal also carries the Jacobian estimate, so one compact cover suffices.
  have localPair (z : Ambient M.dim × Ambient M.dim) (_ : z ∈ B ×ˢ B) :
      ∃ W ∈ 𝓝 z, ∀ᶠ j in atTop, ∀ y ∈ W, ∀ x x' : M,
        G j (-1) x = y.1 → G j (-1) x' = y.2 →
        P.T y.1 = P.T y.2 → x = x' ∧ Good P.T ε (G j (-1)) x := by
    obtain ⟨a,b⟩ := z
    by_cases ha : a ∈ range (N (-1))
    · by_cases hb : b ∈ range (N (-1))
      · by_cases e : a = b
        · subst b
          obtain ⟨V,hV,he⟩ := patch P hn hi hr ha ((hc.2.2 _ (by norm_num) a).1 ha) hf hε
          refine ⟨V ×ˢ V,prod_mem_nhds hV hV,?_⟩
          filter_upwards [he] with j hj y hy x x' hx hx' et
          have h1 : G j (-1) x ∈ V := hx.symm ▸ hy.1
          have h2 : G j (-1) x' ∈ V := hx'.symm ▸ hy.2
          exact ⟨hj.1 h1 h2 (by simp only [Function.comp_apply,hx,hx',et]),hj.2 _ h1⟩
        · rw [hr] at ha hb
          have ne : P.T a ≠ P.T b := fun h => e (plane_inj P hn
            ((show ⟪a,ν⟫_ℝ = c from ha).trans (Eq.symm hb)) h)
          have ho : IsOpen {y : Ambient M.dim × Ambient M.dim | P.T y.1 ≠ P.T y.2} :=
            isOpen_ne_fun (P.T.continuous.comp continuous_fst) (P.T.continuous.comp continuous_snd)
          exact ⟨_,ho.mem_nhds ne,Eventually.of_forall fun _ _ hy _ _ _ _ he => (hy he).elim⟩
      · obtain ⟨V,hV,he⟩ := absent hc hb
        refine ⟨univ ×ˢ V,prod_mem_nhds univ_mem hV,?_⟩
        filter_upwards [he] with j hj y hy x x' _ hx' _
        exact (hj x' (hx'.symm ▸ hy.2)).elim
    · obtain ⟨V,hV,he⟩ := absent hc ha
      refine ⟨V ×ˢ univ,prod_mem_nhds hV univ_mem,?_⟩
      filter_upwards [he] with j hj y hy x x' hx _ _
      exact (hj x (hx.symm ▸ hy.1)).elim
  filter_upwards [eventual_compact (compact.prod compact) _ localPair] with j hj
  refine ⟨P.T,P.short,?_,?_⟩
  · intro x hx y hy e
    exact (hj (_,_) ⟨hx,hy⟩ x y rfl rfl e).1
  · intro x hx
    exact (hj (_,_) ⟨hx,hx⟩ x x rfl rfl rfl).2

end IndexGeometry.GEO12.PlaneProjection
