import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCompact
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.Concentration
open Geometry Gauge GaugeCompact BoundaryHodge Support.CompactnessEquation
open private md transformedSmooth pullField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation
open private mulLimit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCompact
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
  {q : ∀ i, GaugeSequence S (C i)} {c : LocalChart M} {a : X → One r}
  {x : M} {z : X}

private def descend (c : LocalChart M) (a : X → One r) : Gauge.Form M r 1 := fun x =>
  AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    ((a (c.e.symm x)).toLinearMap.comp (mfderiv M.model 𝓘(ℝ,X) c.e.symm x).toLinearMap)

private lemma descend_pull (c : LocalChart M) (a : X → One r) :
    Pulls c (descend c a) a := by
  intro y hy v
  change a y v = a (c.e.symm (c.e y)) (((md c).mfderiv hy).symm (((md c).mfderiv hy) v))
  rw [c.e.left_inv hy, ContinuousLinearEquiv.symm_apply_apply]

private lemma descend_smooth (ha : ContDiffOn ℝ ∞ a c.e.source) :
    SmoothOnForm c.e.target (descend c a) := by
  intro U ho hs Y hY i j y hy
  have he := c.inverse.contMDiffAt (c.e.open_target.mem_nhds (hs hy))
  have ht := he.contMDiffAt_tangentMap (X := (⟨y, Y 0 y⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  have hv : ContMDiffAt M.model 𝓘(ℝ,X) ∞ (fun p => mfderiv M.model 𝓘(ℝ,X) c.e.symm p (Y 0 p)) y := (contMDiff_snd_tangentBundle_modelSpace X 𝓘(ℝ,X) (n := ∞)).contMDiffAt.comp y
    (ht.comp (g := tangentMap M.model 𝓘(ℝ,X) c.e.symm) (I' := M.model.tangent) y ((hY 0).contMDiffAt (ho.mem_nhds hy)))
  have h := (ha.contDiffAt (c.e.open_source.mem_nhds (c.e.map_target (hs hy)))).contMDiffAt.comp y he
  let P := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact (P.contDiff.contMDiff.contMDiffAt.comp y (h.clm_apply hv)).contMDiffWithinAt

private lemma transSmooth {d : LocalChart M} {t : X → Mat r}
    (ht : ContDiffOn ℝ ∞ t (c.e.source ∩ c.e ⁻¹' d.e.target)) :
    SmoothMatrix (c.e.target ∩ d.e.target) (t ∘ c.e.symm) := by
  intro i j y hy
  have ho := c.e.continuousOn.isOpen_inter_preimage c.e.open_source d.e.open_target
  have hx : c.e.symm y ∈ c.e.source ∩ c.e ⁻¹' d.e.target :=
    ⟨c.e.map_target hy.1,show c.e (c.e.symm y) ∈ d.e.target by rw [c.e.right_inv hy.1]; exact hy.2⟩
  let P := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact ((P.contDiff.contDiffAt.comp _ (ht.contDiffAt (ho.mem_nhds hx))).contMDiffAt.comp y
    (c.inverse.contMDiffAt (c.e.open_target.mem_nhds hy.1))).contMDiffWithinAt

private lemma diffTrans {t : X → Mat r} (ht : DifferentiableAt ℝ t (c.e.symm x))
    (hx : x ∈ c.e.target) (v : Tangent M x) :
    Gauge.diff (t ∘ c.e.symm) x v =
      fderiv ℝ t (c.e.symm x) (mfderiv M.model 𝓘(ℝ,X) c.e.symm x v) := by
  ext i j
  let P := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have h := mfderiv_comp_apply x (P.differentiableAt.comp _ ht).mdifferentiableAt
    ((md c).mdifferentiableAt_symm hx) v
  rw [mfderiv_eq_fderiv, (P.hasFDerivAt.comp _ ht.hasFDerivAt).fderiv] at h
  exact h



private lemma overlap (i j : I) (hx : x ∈ (C i).e.target ∩ (C j).e.target) :
    (C i).e.symm x ∈ (chartCover C).overlap i j :=
  ⟨(C i).e.map_target hx.1,show (C i).e ((C i).e.symm x) ∈ (C j).e.target by
    rw [(C i).e.right_inv hx.1]; exact hx.2⟩

private lemma descend_change (H : AtlasLimit q) (i j : I)
    (hx : x ∈ (C i).e.target ∩ (C j).e.target) (v : Tangent M x) :
    part (descend (C j) (H.A j)) x v =
      transform (descend (C i) (H.A i)) (H.t i j ∘ (C i).e.symm) x v := by
  obtain ⟨y,hy,rfl⟩ := (C i).e.image_source_eq_target.symm.subset hx.1
  obtain ⟨w,rfl⟩ := (md (C i)).mfderiv_surjective hy v
  have h : y ∈ (chartCover C).overlap i j := ⟨hy,hx.2⟩
  have ht := (((H.compat.2.1 i j).1.contDiffAt
    ((chartCover C).op i j |>.mem_nhds h))).differentiableAt (by simp)
  have ht' := ht
  rw [← (C i).e.left_inv hy] at ht'
  have chain := mfderiv_comp_apply y ((md (C j)).mdifferentiableAt_symm hx.2)
    ((md (C i)).mdifferentiableAt hy) w
  rw [mfderiv_eq_fderiv] at chain
  have eq := H.compat.2.2.2.2 i j y h w
  change fderiv ℝ (H.t i j) y w = H.t i j y * H.A j ((C j).e.symm ((C i).e y))
    (fderiv ℝ ((C j).e.symm ∘ (C i).e) y w) - H.A i y w * H.t i j y at eq
  change fderiv ℝ ((C j).e.symm ∘ (C i).e) y w = _ at chain
  rw [chain] at eq
  rw [transform, diffTrans ht' hx.1, ← descend_pull (C i) (H.A i) y hy w,
    Function.comp_apply,(C i).e.left_inv hy]
  have inv : mfderiv M.model 𝓘(ℝ,X) (C i).e.symm ((C i).e y)
      (mfderiv 𝓘(ℝ,X) M.model (C i).e y w) = w := ((md (C i)).mfderiv hy).symm_apply_apply w
  erw [inv,eq,mul_sub,← mul_assoc,(G.unitary _ ((H.compat.2.1 i j).2 y h)).1,
    one_mul,← mul_assoc,add_sub_cancel]
  rfl

private lemma covariant {U : Set M} {A B : Gauge.Form M r 1} {F K : Gauge.Form M r 2}
    {u : M → Mat r} (ho : IsOpen U) (hs : SmoothOnForm U A) (hu : FrameChange U u)
    (he : ∀ y ∈ U, ∀ v, part B y v = transform A u y v)
    (hf : ∀ y ∈ U, ∀ v, F y v = curvatureAt A y (v 0) (v 1))
    (hk : ∀ y ∈ U, ∀ v, K y v = curvatureAt B y (v 0) (v 1))
    (hx : x ∈ U) (v : Fin 2 → Tangent M x) :
    K x v = (u x)ᴴ * F x v * u x := by
  have e (Y : TangentField M) : C601.ev B Y =ᶠ[𝓝 x] C601.ev (C601.transformed A u) Y :=
    (ho.eventually_mem hx).mono fun y hy => he y hy _
  rw [hk x hx,hf x hx]
  refine Eq.trans ?_ ((C601.cov ho hs hx hu (v 0) (v 1)).trans ?_)
  · simp only [C601.curv,C601.Rext,C601.dir_congr (e _),(e _).self_of_nhds]
  · rw [C601.Fe ho hs hx,Matrix.cons_val_zero,Matrix.cons_val_one,C601.curv]
    rfl



section Jets
variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : ℕ → X → E} {b : X → E} {u : ℕ → X → F} {w : X → F}

private structure Jet (z : X) (f : ℕ → X → E) (b : X → E) : Prop where
  old : ∀ n, DifferentiableAt ℝ (f n) z
  new : DifferentiableAt ℝ b z
  val : Tendsto (fun n => f n z) atTop (𝓝 (b z))
  der : ∀ v, Tendsto (fun n => fderiv ℝ (f n) z v) atTop (𝓝 (fderiv ℝ b z v))

private lemma Jet.map (h : Jet z f b) (P : E → F) (hp : ContDiff ℝ ∞ P) :
    Jet z (fun n y => P (f n y)) (fun y => P (b y)) := by
  have d := hp.differentiable (by simp)
  refine ⟨fun n => (d _).comp z (h.old n), (d _).comp z h.new,
    (hp.continuous.tendsto _).comp h.val,fun v => ?_⟩
  have eq {l : X → E} (hl : DifferentiableAt ℝ l z) :
      fderiv ℝ (fun y => P (l y)) z v = fderiv ℝ P (l z) (fderiv ℝ l z v) :=
    DFunLike.congr_fun ((d _).hasFDerivAt.comp z hl.hasFDerivAt).fderiv v
  simp only [eq h.new,fun n => eq (h.old n)]
  exact ((hp.continuous_fderiv_apply (by simp)).tendsto _).comp (h.val.prodMk_nhds (h.der v))

private lemma Jet.prod (h : Jet z f b) (j : Jet z u w) :
    Jet z (fun n y => (f n y,u n y)) (fun y => (b y,w y)) := by
  refine ⟨fun n => (h.old n).prodMk (j.old n),h.new.prodMk j.new,
    h.val.prodMk_nhds j.val,fun v => ?_⟩
  have eq {l : X → E} {k : X → F} (hl : DifferentiableAt ℝ l z) (hk : DifferentiableAt ℝ k z) :
      fderiv ℝ (fun y => (l y,k y)) z v = (fderiv ℝ l z v,fderiv ℝ k z v) :=
    DFunLike.congr_fun (hl.hasFDerivAt.prodMk hk.hasFDerivAt).fderiv v
  simp only [eq h.new j.new,fun n => eq (h.old n) (j.old n)]
  exact (h.der v).prodMk_nhds (j.der v)

private lemma jetSum {p : D → ℕ → X → E} {l : D → X → E} (h : ∀ i, Jet z (p i) (l i)) :
    Jet z (fun n y => ∑ i, p i n y) (fun y => ∑ i, l i y) := by
  refine ⟨fun n => DifferentiableAt.fun_sum fun i _ => (h i).old n,
    DifferentiableAt.fun_sum fun i _ => (h i).new,
    tendsto_finsetSum _ (fun i _ => (h i).val),fun v => ?_⟩
  simp only [fderiv_fun_sum (fun i _ => (h i).new),
    fun n => fderiv_fun_sum (A := fun i => p i n) (u := Finset.univ) (fun i _ => (h i).old n),sum_apply]
  exact tendsto_finsetSum _ (fun i _ => (h i).der v)

private lemma jets {U : Set X} (ho : IsOpen U) (hz : z ∈ U)
    (hs : ∀ n, ContDiffOn ℝ ∞ (f n) U) (h : SmoothLimit U f b) :
    Jet z f b ∧ Jet z (fun n => fderiv ℝ (f n)) (fderiv ℝ b) := by
  have d {l : X → E} (hl : ContDiffOn ℝ ∞ l U) :=
    (hl.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have d' {l : X → E} (hl : ContDiffOn ℝ ∞ l U) :=
    ((hl.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
      (ho.mem_nhds hz)).differentiableAt (by simp)
  have t (k : ℕ) : Tendsto (fun n => iteratedFDeriv ℝ k (fderiv ℝ (f n)) z)
      atTop (𝓝 (iteratedFDeriv ℝ k (fderiv ℝ b) z)) := by
    have H := ((continuousMultilinearCurryRightEquiv' ℝ k X E).continuous.tendsto _).comp
      ((h.2 (k+1)).tendsto_at hz)
    simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_right,
      LinearIsometryEquiv.apply_symm_apply] using H
  refine ⟨⟨fun n => d (hs n),d h.1,h.point hz,h.deriv hz⟩,
    fun n => d' (hs n),d' h.1,?_,fun v => ?_⟩
  · simpa only [Function.comp_def,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
      using ((continuousMultilinearCurryFin0 ℝ X (X →L[ℝ] E)).continuous.tendsto _).comp (t 0)
  · have ev : Continuous (fun p : X [×1]→L[ℝ] (X →L[ℝ] E) => p (fun _ => v)) := by fun_prop
    simpa only [Function.comp_def,iteratedFDeriv_one_apply] using (ev.tendsto _).comp (t 1)
end Jets


open private promote from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCurvatureSup
open private smoothWeight from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorFirst

variable (H : AtlasLimit q)
private lemma localJets (i : I) (hz : z ∈ (C i).e.source) :
    Jet z (fun n => (q i).a (H.ψ n)) (H.A i) ∧
    Jet z (fun n => fderiv ℝ ((q i).a (H.ψ n))) (fderiv ℝ (H.A i)) :=
  jets (C i).e.open_source hz (fun n => ((q i).rep (H.ψ n)).potential.1) (H.pot i)

private lemma fieldJet (i : I) (hz : z ∈ (C i).e.source) (k l : D) :
    Jet z (fun n y => field ((q i).a (H.ψ n)) y k l) (fun y => field (H.A i) y k l) := by
  obtain ⟨b,d⟩ := localJets H i hz
  let B := promote (LinearMap.mul ℝ (Mat r))
  exact (b.prod d).map (fun p => p.2 (vec k) (vec l) - p.2 (vec l) (vec k) +
    (B (p.1 (vec k)) (p.1 (vec l)) - B (p.1 (vec l)) (p.1 (vec k)))) (by fun_prop)

private lemma fluxJet (i : I) (hz : z ∈ (C i).e.source) (k l : D) :
    let m := (q i).metric
    let _ := m.top
    Jet z (fun n => flux m.m m.t ((q i).a (H.ψ n)) k l) (flux m.m m.t (H.A i) k l) := by
  intro m inst
  let W (u v : D) (y : X) := m.m.density m.t y * m.m.inv m.t y k u * m.m.inv m.t y l v
  have hw (u v) : Jet z (fun _ => W u v) (W u v) := by
    have h : ContDiffOn ℝ ∞ (W u v) ball :=
      (smoothWeight m.m m.t k u).mul ((m.m.smooth m.t l v).mono Metric.ball_subset_closedBall)
    have d := (h.contDiffAt (ball.isOpen.mem_nhds (m.sub hz))).differentiableAt (by simp)
    exact ⟨fun _ => d,d,tendsto_const_nhds,fun _ => tendsto_const_nhds⟩
  exact jetSum fun u => jetSum fun v =>
    ((hw u v).prod (fieldJet H i hz u v)).map (fun p => p.1 • p.2) (by fun_prop)

private lemma fluxLimit (hc : Closed M) (dim : M.dim = 4) (i : I) :
    FluxOn (q i).metric (H.A i) := by
  let m := (q i).metric
  let _ := m.top
  intro y hy j
  let term (b : X → One r) (k : D) :=
    fderiv ℝ (flux m.m m.t b k j) y (vec k) +
      (b y (vec k) * flux m.m m.t b k j y - flux m.m m.t b k j y * b y (vec k))
  have lim (k : D) : Tendsto (fun n => term ((q i).a (H.ψ n)) k) atTop
      (𝓝 (term (H.A i) k)) := by
    have f := fluxJet H i hy k j
    have e := (localJets H i hy).1.map (fun p => p (vec k)) (by fun_prop)
    exact (f.der (vec k)).add ((mulLimit e.val f.val).sub (mulLimit f.val e.val))
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun k _ => lim k))
  exact tendsto_const_nhds.congr fun n =>
    (representedFlux hc dim (S (H.ψ n)) m ((q i).rep (H.ψ n)) y hy j).symm


open private frame expandLeft from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactnessEquation

private lemma representedField {s : Solution g G} {u : M → M → Mat r}
    (h : Concentration.Represents s c u a) (hz : z ∈ c.e.source) (i j : D) :
    let x := c.e z
    field a z i j = (u x x)ᴴ * s.F x x ![frame hz i,frame hz j] * u x x := by
  intro x
  have o := c.e.open_target.inter (s.B.opened x)
  have hu : FrameChange (c.e.target ∩ s.B.patch x) (u x) :=
    ⟨(h.frame.1 x).1,fun y hy => G.unitary _ ((h.frame.1 x).2 y hy)⟩
  have hA : SmoothOnForm (c.e.target ∩ s.B.patch x) (s.A x) :=
    fun _ hv hs => (s.ym.1.1 x).1 _ hv (hs.trans inter_subset_right)
  have hx : c.e z ∈ c.e.target ∩ s.B.patch x := ⟨c.e.map_source hz,s.B.covers x⟩
  refine (pullField o (transformedSmooth o hA hu) hz hx h.potential.1
    (fun y hy hy' => h.formula y hy x hy'.2) i j).trans ?_
  have ef (k : D) : frame hz k = mfderiv 𝓘(ℝ,X) M.model c.e z (vec k) := by
    rw [frame,Module.Basis.map_apply,show (EuclideanSpace.basisFun D ℝ).toBasis k = vec k by simp [vec]]
    rfl
  rw [ef,ef,C601.cov o hA hx hu,C601.Fe o hA hx,(s.curvature x).2 _ hx.2,C601.curv]

private lemma extendLeft (b : Module.Basis D ℝ (Tangent M x)) (u : ℕ → Mat r)
    (B : ℕ → Gauge.Form M r 2) (F : Gauge.Form M r 2) (w : Tangent M x)
    (h : ∀ i, Tendsto (fun n => (u n)ᴴ * B n x ![b i,w] * u n) atTop (𝓝 (F x ![b i,w])))
    (v : Tangent M x) :
    Tendsto (fun n => (u n)ᴴ * B n x ![v,w] * u n) atTop (𝓝 (F x ![v,w])) := by
  have e (A : Gauge.Form M r 2) := expandLeft A v w (b.repr v) b (b.sum_repr v).symm
  simp only [e,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  exact tendsto_finsetSum _ (fun i _ => (h i).const_smul _)

private def U (i : I) (x : M) (n : ℕ) := (q i).u (H.ψ n) x x

private lemma curvatureLimit (i : I) (hx : x ∈ (C i).e.target) {F : Gauge.Form M r 2}
    (hf : Curvature (C i).e.target (descend (C i) (H.A i)) F)
    (v : Fin 2 → Tangent M x) :
    Tendsto (fun n => (U H i x n)ᴴ * (S (H.ψ n)).F x x v * U H i x n) atTop (𝓝 (F x v)) := by
  obtain ⟨y,hy,rfl⟩ := (C i).e.image_source_eq_target.symm.subset hx
  let p := (C i).e y
  let b := frame hy
  let B := fun n => (S (H.ψ n)).F p
  have h (j k : D) : Tendsto (fun n => (U H i p n)ᴴ * B n p ![b j,b k] * U H i p n)
      atTop (𝓝 (F p ![b j,b k])) := by
    have ef (l : D) : b l = mfderiv 𝓘(ℝ,X) M.model (C i).e y (vec l) := by
      rw [show b = frame hy from rfl,frame,Module.Basis.map_apply,show (EuclideanSpace.basisFun D ℝ).toBasis l = vec l by simp [vec]]
      rfl
    have e : field (H.A i) y j k = F p ![b j,b k] := by
      rw [hf.2 p hx,ef,ef]
      exact pullField (C i).e.open_target (descend_smooth (H.pot i).1) hy hx (H.pot i).1
        (fun t ht _ => descend_pull (C i) (H.A i) t ht) j k
    rw [← e]
    exact (fieldJet H i hy j k).val.congr fun n =>
      representedField ((q i).rep (H.ψ n)) hy j k
  have flip (v w : Tangent M p)
      (t : Tendsto (fun n => (U H i p n)ᴴ * B n p ![v,w] * U H i p n) atTop (𝓝 (F p ![v,w]))) :
      Tendsto (fun n => (U H i p n)ᴴ * B n p ![w,v] * U H i p n) atTop (𝓝 (F p ![w,v])) := by
    simp only [fun n => C601.flip2 (B n) v w,C601.flip2 F v w,mul_neg,neg_mul]
    exact t.neg
  rw [C601.alt2 F v]
  refine Tendsto.congr (fun n => congrArg (fun m => (U H i p n)ᴴ * m * U H i p n) (C601.alt2 (B n) v).symm) ?_
  exact flip _ _ (extendLeft b (U H i p) B F (v 0)
    (fun k => flip _ _ (extendLeft b (U H i p) B F (b k) (fun j => h j k) (v 0))) (v 1))


private lemma curvatureLieOn {V : Set M} {A : Gauge.Form M r 1} {F : Gauge.Form M r 2}
    (ho : IsOpen V) (hs : SmoothOnForm V A) (hl : ∀ y ∈ V, ∀ v, part A y v ∈ G.lie)
    (hf : Curvature V A F) (hx : x ∈ V) (v : Fin 2 → Tangent M x) : F x v ∈ G.lie := by
  rw [C601.alt2 F v]
  exact YM.CurvatureEstimate.curvature_mem G ho hs hl hf hx _ _

private lemma energyLimit (i : I) (hx : x ∈ (C i).e.target) {F : Gauge.Form M r 2}
    (hf : Curvature (C i).e.target (descend (C i) (H.A i)) F) :
    Tendsto (fun n => formPair g (fun u v => G.inner u v)
      ((S (H.ψ n)).F x) ((S (H.ψ n)).F x) x) atTop
      (𝓝 (formPair g (fun u v => G.inner u v) F F x)) := by
  have h (v w : Fin 2 → Tangent M x) :
      Tendsto (fun n => G.inner ((S (H.ψ n)).F x x v) ((S (H.ψ n)).F x x w))
        atTop (𝓝 (G.inner (F x v) (F x w))) := by
    let L : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner)
    have hc : Continuous (fun p : Mat r × Mat r => L p.1 p.2) := by fun_prop
    refine ((hc.tendsto _).comp ((curvatureLimit H i hx hf v).prodMk_nhds
      (curvatureLimit H i hx hf w))).congr fun n => ?_
    let s := S (H.ψ n)
    have mem := curvatureLieOn (G := G) (s.B.opened x) (s.ym.1.1 x).1
      (s.ym.1.1 x).2 (s.curvature x) (s.B.covers x)
    exact G.invariant _ ((((q i).rep (H.ψ n)).frame.1 x).2 x ⟨hx,s.B.covers x⟩)
      _ (mem v) _ (mem w)
  unfold formPair
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun _ _ =>
    tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (h _ _))

private lemma asdLimit (i : I) (hx : x ∈ (C i).e.target) {F : Gauge.Form M r 2}
    (hf : Curvature (C i).e.target (descend (C i) (H.A i)) F)
    (d : M.dim = 4) (o : Orientation M) (ha : ∀ n, (S n).asd d o) :
    hodgeStar g o x (show 2+2 = M.dim from d.symm) (F x) (-F x) := by
  intro b hb
  let h : 2+2 = M.dim := d.symm
  let v := fun j : Fin 2 => b (Fin.cast h (Fin.natAdd 2 j))
  let w := fun j : Fin 2 => b (Fin.cast h (Fin.castAdd 2 j))
  apply tendsto_nhds_unique (curvatureLimit H i hx hf v).neg
  refine ((curvatureLimit H i hx hf w).const_smul (o.sign x b)).congr fun n => ?_
  have e : -((S (H.ψ n)).F x x v) = o.sign x b • (S (H.ψ n)).F x x w :=
    ha (H.ψ n) x x ((S (H.ψ n)).B.covers x) b hb
  rw [← smul_mul_assoc,← mul_smul_comm,← e,mul_neg,neg_mul]

theorem exteriorLimit : Specs.IndexGeometry.GEO12.exteriorLimitType := by
  intro M hc dim g r G S I C q H
  let A := fun i => descend (C i) (H.A i)
  let t := fun i j => H.t i j ∘ (C i).e.symm
  have s (i) : SmoothOnForm (C i).e.target (A i) := descend_smooth (H.pot i).1
  have l (i) (x) (hx : x ∈ (C i).e.target) (v : Tangent M x) : part (A i) x v ∈ G.lie :=
    (H.compat.1 i).2 _ ((C i).e.map_target hx) (mfderiv M.model 𝓘(ℝ,X) (C i).e.symm x v)
  have sm (i j) : SmoothMatrix ((C i).e.target ∩ (C j).e.target) (t i j) :=
    transSmooth (c := C i) (d := C j) (H.compat.2.1 i j).1
  have gr (i j x) (hx : x ∈ (C i).e.target ∩ (C j).e.target) : t i j x ∈ G.carrier :=
    (H.compat.2.1 i j).2 _ (overlap i j hx)
  let F := fun i => C601.F (C i).e.open_target (s i)
  have cur (i) : Curvature (C i).e.target (A i) (F i) :=
    canonicalCurvature (C i).e.open_target (s i)
  refine ⟨⟨A,F,t,sm,gr,?_,?_,fun _ _ _ _ => rfl,s,l,fun i j _ hx => descend_change H i j hx,
    fun i y hy v => (descend_pull (C i) (H.A i) y hy v).symm,?_,cur,
    fun i _ hx => curvatureLieOn (C i).e.open_target (s i) (l i) (cur i) hx,?_,
    fun d o ha i _ hx => asdLimit H i hx (cur i) d o ha,
    fun i _ hx => energyLimit H i hx (cur i)⟩⟩
  · exact fun i x hx => H.compat.2.2.1 i _ ((C i).e.map_target hx)
  · intro i j k x hx
    have e := H.compat.2.2.2.1 i j k _ ⟨overlap i j hx.1,overlap i k ⟨hx.1.1,hx.2⟩⟩
    change H.t i j _ * H.t j k ((C j).e.symm ((C i).e ((C i).e.symm x))) = _ at e
    rw [(C i).e.right_inv hx.1.1] at e
    exact e
  · exact fun i => (localYM_iff dim (q i).metric (A i) (H.A i) (s i)
      (descend_pull _ _)).mpr (fluxLimit H hc dim i)
  · intro i j x hx v
    exact covariant (A := A i) (B := A j) (u := t i j)
      ((C i).e.open_target.inter (C j).e.open_target)
      (fun V ho hs => s i V ho (hs.trans inter_subset_left))
      ⟨sm i j,fun y hy => G.unitary _ (gr i j y hy)⟩
      (fun y hy => descend_change H i j hy)
      (fun y hy => (cur i).2 y hy.1) (fun y hy => (cur j).2 y hy.2) hx v

end IndexGeometry.GEO12.Concentration

