import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeExpFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeNormalCoefficients
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.ExponentialData
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry TensorCalculus Transport.Native
set_option maxHeartbeats 1200000
variable {M : Manifold} {x : M} {n : ℕ}

private def coordinate (n : ℕ) (i : Fin n) : Flat n := EuclideanSpace.basisFun (Fin n) ℝ i
private def firstPartial (v : Flat n → ℝ) (i : Fin n) (z : Flat n) :=
  fderiv ℝ v z (coordinate n i)
private def secondPartial (v : Flat n → ℝ) (i k : Fin n) := firstPartial (firstPartial v k) i

private lemma coordinate_chain {L : M → Flat n} (hL : MDifferentiableAt M.model 𝓘(ℝ, Flat n) L x)
    {v : Flat n → ℝ} (hv : DifferentiableAt ℝ v (L x)) (u : Tangent M x) :
    d (v ∘ L) x u = ∑ i, firstPartial v i (L x) * d (fun y => L y i) x u := by
  let w := mvfderiv M.model L x u
  have he (i : Fin n) : d (fun y => L y i) x u = w i := by
    let p : Flat n →L[ℝ] ℝ := EuclideanSpace.proj i
    change mvfderiv M.model (p ∘ L) x u = _
    rw [mvfderiv_comp_apply x p.differentiableAt.mdifferentiableAt hL,
      mvfderiv_eq_fderiv,p.hasFDerivAt.fderiv]
    rfl
  change mvfderiv M.model (v ∘ L) x u = _
  rw [mvfderiv_comp_apply x hv.mdifferentiableAt hL,mvfderiv_eq_fderiv]
  change fderiv ℝ v (L x) w = _
  have hexp : ∑ i : Fin n, w i • coordinate n i = w :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  conv_lhs => rw [← hexp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,he,mul_comm]; rfl

private lemma divergence_sum (g : RiemannianMetric M) {ι : Type} (I : Finset ι)
    (X : ι → TangentField M) (h : ∀ i, DiffField x (X i)) :
    DiffField x (∑ i ∈ I, X i) ∧
    divergence g (∑ i ∈ I, X i) x = ∑ i ∈ I, divergence g (X i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : VectorFieldOn M Set.univ (0 : TangentField M) :=
      (Bundle.contMDiff_zeroSection ℝ (Tangent M)).contMDiffOn
    exact ⟨diff_of_smooth isOpen_univ (Set.mem_univ x) h0,Conformal.div_zero g .rfl⟩
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih.2]
    refine ⟨mdifferentiableAt_add_section (h i) ih.1,?_⟩
    have he (u : Tangent M x) : leviCivita g (X i + ∑ k ∈ I, X k) x u =
        leviCivita g (X i) x u + leviCivita g (∑ k ∈ I, X k) x u := by
      simpa only [nabla, extend_self] using nabla_add_right g (diff_extend u) (h i) ih.1
    simp only [Geometry.divergence,he,map_add,LinearMap.add_apply,Conformal.tr_add]

private def principalMatrix (g : RiemannianMetric M) (L : M → Flat n) (z : M) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => d (fun y => L y i) z (gradient g (fun y => L y k) z)

private def coordinateDrift (g : RiemannianMetric M) (L : M → Flat n) (z : M) : Flat n :=
  WithLp.toLp 2 fun k => laplacian g (fun y => L y k) z

private lemma laplacian_chain (g : RiemannianMetric M) {L : M → Flat n} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hL : ContMDiffOn M.model 𝓘(ℝ, Flat n) ∞ L U)
    {v : Flat n → ℝ} (hv : ContDiffAt ℝ 2 v (L x))
    {f : M → ℝ} (hf : f =ᶠ[𝓝 x] v ∘ L) :
    laplacian g f x =
      (∑ i, ∑ k, principalMatrix g L x i k * secondPartial v i k (L x)) +
      ∑ k, coordinateDrift g L x k * firstPartial v k (L x) := by
  let X := fun k : Fin n => gradient g (fun y => L y k)
  let b := fun k : Fin n => firstPartial v k ∘ L
  have dl := hL.mdifferentiableOn (by simp)
  have dx := dl.mdifferentiableAt (ho.mem_nhds hx)
  have hX (k) : DiffField x (X k) := by
    have hs : ScalarOn M U (fun y => L y k) :=
      (EuclideanSpace.proj k : Flat n →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hL
    apply diff_of_smooth ho hx
    apply smooth_of_metric g ho
    intro B hB hBU Z hz
    simp only [X,Conformal.grad_pair]
    exact directional_smooth hB (hs.mono hBU) hz
  have dh (k) : DifferentiableAt ℝ (firstPartial v k) (L x) :=
    ((hv.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := coordinate n k))).differentiableAt one_ne_zero
  have db (k) : DiffScalar x (b k) := (dh k).mdifferentiableAt.comp x dx
  have he : gradient g f =ᶠ[𝓝 x] ∑ k, b k • X k := by
    filter_upwards [ho.mem_nhds hx,hf.eventuallyEq_nhds,
      dx.continuousAt.eventually (hv.eventually (by simp))] with z hz hfz hvz
    apply metric_ext g z
    intro i
    rw [Conformal.grad_pair,d_congr hfz]
    erw [Finset.sum_apply, map_sum]
    simp only [Pi.smul_apply', map_smul,smul_eq_mul,
      X,Conformal.grad_pair]
    exact coordinate_chain (dl.mdifferentiableAt (ho.mem_nhds hz))
      (hvz.differentiableAt (by norm_num)) _
  erw [Geometry.laplacian,Conformal.div_congr g he,
    (divergence_sum g Finset.univ (fun k => b k • X k)
      (fun k => (db k).smul_section (hX k))).2,Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Conformal.div_mul g (db k) (hX k)]
  unfold b
  rw [coordinate_chain dx (dh k)]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

-- The parameter block is the identity. The spatial block is invertible by exp_family.
private lemma joint_inverse {t : Params n} {H : Params n × Flat n → Euclidean n}
    (h : ContDiffAt ℝ ∞ H (t,0))
    (hb : Function.Bijective (fderiv ℝ (fun z => H (t,z)) 0)) :
    ∃ K : Params n × Euclidean n → Flat n, ContDiffAt ℝ ∞ K (t,H (t,0)) ∧
      ∀ᶠ p in 𝓝 (t,(0 : Flat n)), K (p.1,H p) = p.2 := by
  let F := fun p : Params n × Flat n => (p.1,H p)
  let D := fderiv ℝ H (t,0)
  have hd : HasFDerivAt H D (t,0) := (h.differentiableAt (by simp)).hasFDerivAt
  have hz := hd.comp (0 : Flat n)
    ((hasFDerivAt_const (𝕜 := ℝ) t (0 : Flat n)).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))
  change Function.Bijective (fderiv ℝ (H ∘ fun z => (t,z)) 0) at hb
  rw [hz.fderiv] at hb
  change Function.Bijective (fun z => D (0,z)) at hb
  let A := (ContinuousLinearMap.fst ℝ (Params n) (Flat n)).prod D
  have ha : Function.Bijective A := by
    have e (a : Params n) (z : Flat n) : D (a,z) = D (a,0) + D (0,z) := by
      rw [← map_add]; simp
    constructor
    · rintro ⟨a,z⟩ ⟨b,w⟩ he
      change (a,D (a,z)) = (b,D (b,w)) at he
      obtain ⟨rfl,hz'⟩ := Prod.mk.inj he
      rw [e,e a w] at hz'
      rw [hb.1 (add_left_cancel hz')]
    · rintro ⟨a,b⟩
      obtain ⟨z,hz'⟩ := hb.2 (b - D (a,0))
      change D (0,z) = b - D (a,0) at hz'
      exact ⟨(a,z),Prod.ext rfl ((e a z).trans (by rw [hz',add_comm,sub_add_cancel]))⟩
  let B := (LinearEquiv.ofBijective A.toLinearMap ha).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ∞ F (t,0) := contDiffAt_fst.prodMk h
  have hf' : HasFDerivAt F (B : _ →L[ℝ] _) (t,0) :=
    hasFDerivAt_fst.prodMk hd
  let b := hf.toOpenPartialHomeomorph F hf' (by simp)
  refine ⟨fun q => (b.symm q).2,(hf.to_localInverse hf' (by simp)).snd,?_⟩
  filter_upwards [b.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hf' (by simp))]
    with p hp
  exact congrArg Prod.snd (b.left_inv hp)

private lemma principal_chain (g : RiemannianMetric M) {L : M → Flat n}
    (hL : MDifferentiableAt M.model 𝓘(ℝ, Flat n) L x)
    {v w : Flat n → ℝ} (hv : DifferentiableAt ℝ v (L x)) (hw : DifferentiableAt ℝ w (L x))
    {f h : M → ℝ} (hf : f =ᶠ[𝓝 x] v ∘ L) (hh : h =ᶠ[𝓝 x] w ∘ L) :
    d f x (gradient g h x) = ∑ i, firstPartial v i (L x) *
      ∑ k, firstPartial w k (L x) * principalMatrix g L x k i := by
  rw [d_congr hf,coordinate_chain hL hv]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [← Conformal.grad_pair g,g.symm,Conformal.grad_pair,d_congr hh,coordinate_chain hL hw]
  rfl

-- Extend the bilinear form by zero. Only its values on U enter the contraction.
private lemma local_div (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    {X : TangentField M} (hX : VectorFieldOn M U X) : ScalarOn M U (divergence g X) := by
  classical
  let B : BilinearField M := fun y => if hy : y ∈ U then
    (g.g y).comp (leviLinear g (diff_of_smooth ho hy hX)) else 0
  have hB : bilinearOn U B := by
    intro V hv hs Y Z hy hz
    apply (g.smooth V hv _ _ (nabla_smooth g hv hy (hX.mono hs)) hz).congr
    intro y h
    dsimp [B]
    rw [dif_pos (hs h)]
    rfl
  apply (contraction_smooth g B ho hB).congr
  intro y hy
  unfold contraction
  dsimp [B]
  rw [dif_pos hy]
  rfl

private lemma partial_smooth {V : Params n → Flat n → ℝ} {q : Params n × Flat n}
    (h : ContDiffAt ℝ ∞ (Function.uncurry V) q) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p : Params n × Flat n => firstPartial (V p.1) i p.2) q := by
  have h' : ContDiffAt ℝ ∞ (Function.uncurry (fun p : Params n × Flat n => V p.1))
      (q,q.2) := by
    exact h.comp (q,q.2) (f := fun p : (Params n × Flat n) × Flat n => (p.1.1,p.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f := fun p : Params n × Flat n => V p.1)
    h' contDiffAt_snd (m := ∞) (by simp)).clm_apply contDiffAt_const

variable {P : ChartPartition M} {g₀ : RiemannianMetric M} {s : Slices P g₀}
  {c : TangentIndex s.normal.S} {o : M} {W : Fin M.dim → Euclidean M.dim}
  {A B : ℕ → Flat M.dim → ℝ}

private lemma Represents.mul (ha : Represents s c o W A) (hb : Represents s c o W B) :
    Represents s c o W (fun j z => A j z * B j z) := by
  obtain ⟨G,hg,eg⟩ := ha
  obtain ⟨H,hh,eh⟩ := hb
  refine ⟨_,hg.mul hh,?_⟩
  filter_upwards [eg,eh] with p hp hq
  exact congrArg₂ (· * ·) hp hq

private lemma Represents.add (ha : Represents s c o W A) (hb : Represents s c o W B) :
    Represents s c o W (fun j z => A j z + B j z) := by
  obtain ⟨G,hg,eg⟩ := ha
  obtain ⟨H,hh,eh⟩ := hb
  refine ⟨_,hg.add hh,?_⟩
  filter_upwards [eg,eh] with p hp hq
  exact congrArg₂ (· + ·) hp hq

private lemma repSum {ι : Type} [Fintype ι] {f : ι → ℕ → Flat M.dim → ℝ}
    (h : ∀ i, Represents s c o W (f i)) :
    Represents s c o W (fun j z => ∑ i, f i j z) := by
  unfold Represents at h
  choose G hg eg using h
  refine ⟨fun q => ∑ i, G i q,ContDiffAt.sum (fun i _ => hg i),?_⟩
  filter_upwards [eventually_all.mpr eg] with p hp
  exact Finset.sum_congr rfl fun i _ => hp i

private lemma repCongr (ha : Represents s c o W A)
    (h : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim), B p.1 p.2 = A p.1 p.2) :
    Represents s c o W B := by
  obtain ⟨G,hg,eg⟩ := ha
  exact ⟨G,hg,(h.and eg).mono fun _ e => e.1.trans e.2⟩

private def vec (e : ModelChart M.dim .euclidean M) (y : M) : Flat M.dim :=
  WithLp.toLp 2 (e y).val

private lemma vecSmooth (s : Slices P g₀) (c : TangentIndex s.normal.S) :
    ContMDiffOn M.model 𝓘(ℝ, Flat M.dim) ∞ (vec c.val) c.val.source := by
  let d := c.val
  have hs : ContMDiffOn M.model 𝓘(ℝ, Euclidean M.dim) ∞ (fun z => (d z).val) d.source := by
    apply contMDiffOn_pi_module_iff.mpr
    intro i
    apply (Support.AtlasComparison.scalars M _ d.open_source _).mpr
    intro x hx
    apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
    constructor
    · exact (continuous_apply i).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (d.continuousAt hx))
    intro e he hx'
    obtain ⟨V,hV,hxV,F,hF,heq⟩ := (s.normal.forward x).2 e he d c.property hx' hx
    refine ⟨V,hV,hxV,fun z => F z i,(contDiff_apply ℝ (fun _ : Fin M.dim => ℝ) i).comp_contDiffOn hF,?_⟩
    filter_upwards [heq] with y hy
    exact congrFun hy i
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm.contDiff.contMDiff.comp_contMDiffOn hs

private lemma localRep (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) {f : M → ℝ} (hf : ScalarOn M c.val.source f) :
    Represents s c o W (fun j z => f (expPoint s j z)) := by
  obtain ⟨H,hH,hzero,heq,_⟩ := exp_family s c o W ho hx hw
  have ht : Tendsto (fun p : ℕ × Flat M.dim => expPoint s p.1 p.2)
      (atTop ×ˢ 𝓝 0) (𝓝 o) := by
    apply chart_tendsto c.val ho (heq.mono fun _ h => h.1)
    rw [← hzero]
    exact (hH.continuousAt.tendsto.comp (params_tendsto s c o W ho hx hw)).congr'
      (heq.mono fun _ h => h.2.symm)
  have hsf : SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) s.normal.S.smoothStructure.val f o := by
    have h := (Support.AtlasComparison.scalars M _ c.val.open_source f).mp hf o ho
    refine ⟨h.1,fun e he hx' => ?_⟩
    obtain ⟨d,hd,hod⟩ := M.presentation.smoothStructure.property.1.1 o
    exact SmoothManifolds.LocalCoordinateExtension.comp (h.2 d hd hod)
      ((s.normal.backward o).2 e he d hd hx' hod)
  obtain ⟨U,hU,hu,G,hG,hg⟩ := ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hsf).2
    c.val c.property ho
  change (c.val o).val ∈ U at hu
  rw [← hzero] at hu
  refine ⟨G ∘ H, ((hG.contDiffAt (hU.mem_nhds hu)).comp _ hH).of_le (by simp), ?_⟩
  filter_upwards [heq,ht.eventually hg] with p hp h
  change f (expPoint s p.1 p.2) = G (H _)
  rw [← hp.2]
  exact h.symm

-- A product neighborhood gives a whole spatial neighborhood for each late index.
-- Pull it back by the moving chart to obtain equality of germs on M.
private lemma germs {δ : ℝ} (hδ : 0 < δ) (e : ℕ → ModelChart M.dim .euclidean M)
    (hd : ∀ j, IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ (e j))
    (V : Params M.dim → Flat M.dim → Flat M.dim)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim),
      V (params s c p.1) (vec c.val (expPoint s p.1 p.2)) = p.2) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim),
      vec (e p.1) =ᶠ[𝓝 (expPoint s p.1 p.2)] V (params s c p.1) ∘ vec c.val := by
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp he
  refine eventually_prod_iff.mpr ⟨a,ha,fun z => (∀ᶠ y in 𝓝 z, b y) ∧ ‖z‖ < δ,
    hb.eventually_nhds.and (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))),?_⟩
  intro j hj z hz
  let u : ModelSpace M.dim .euclidean := ⟨z.ofLp,mem_univ _⟩
  have hu : P202.MetricData.tangentNorm s.normal.m (s.x j) ((s.frame j).symm u.val) < δ := by
    rw [P202.Geometry.ExponentialNormalCoordinates.orthonormal_norm_formula
      s.normal.m (s.x j) (s.frame j) (s.orthonormal j)]
    convert hz.2 using 1
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg z),EuclideanSpace.real_norm_sq_eq]
  have ht : u ∈ (e j).target := by rw [(hd j).2.2.2.2.1]; exact hu
  have heq : expPoint s j z = (e j).symm u := ((hd j).2.2.2.2.2 u hu).2
  have hm : expPoint s j z ∈ (e j).source := heq.symm ▸ (e j).map_target ht
  have hc : ContinuousAt (vec (e j)) (expPoint s j z) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp ((e j).continuousAt hm))
  have hv : vec (e j) (expPoint s j z) = z := by
    unfold vec
    rw [heq,(e j).right_inv ht]
  have hb' := hz.1
  rw [← hv] at hb'
  change vec (e j) =ᶠ[𝓝 (expPoint s j z)] V (params s c j) ∘ vec c.val
  filter_upwards [(e j).open_source.mem_nhds hm,hc.eventually hb'] with y hy by'
  have ht' := (e j).map_source hy
  rw [(hd j).2.2.2.2.1] at ht'
  have hi : expPoint s j (vec (e j) y) = y :=
    ((hd j).2.2.2.2.2 _ ht').2.trans ((e j).left_inv hy)
  have hh : V (params s c j) (vec c.val (expPoint s j (vec (e j) y))) = vec (e j) y :=
    h hj by'
  rw [hi] at hh
  exact hh.symm

-- Spatial partials of the inverse vary smoothly with the full parameter.
-- Finite C² regularity suffices for the eventual pointwise chain rules.
private lemma inverse_data (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) {δ : ℝ} (hδ : 0 < δ)
    (e : ℕ → ModelChart M.dim .euclidean M)
    (hd : ∀ j, IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ (e j)) :
    let L := vec c.val
    let X := fun j z => L (expPoint s j z)
    ∃ v : Fin M.dim → ℕ → Flat M.dim → ℝ,
      (∀ k, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim),
        expPoint s p.1 p.2 ∈ c.val.source ∧ ContDiffAt ℝ 2 (v k p.1) (X p.1 p.2) ∧
        (fun y => (e p.1 y).val k) =ᶠ[𝓝 (expPoint s p.1 p.2)] v k p.1 ∘ L) ∧
      (∀ k i, Represents s c o W (fun j z => firstPartial (v k j) i (X j z))) ∧
      (∀ k i l, Represents s c o W (fun j z => secondPartial (v k j) i l (X j z))) := by
  intro L X
  obtain ⟨H,hH,_,he,hb⟩ := exp_family s c o W ho hx hw
  obtain ⟨K,hK,hleft⟩ := joint_inverse hH hb
  let t := limitParams c o W
  let R := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)
  let J := fun p : Params M.dim × Flat M.dim => (p.1,R.symm (H p))
  have hJ : ContDiffAt ℝ ∞ J (t,0) :=
    contDiffAt_fst.prodMk (R.symm.contDiff.contDiffAt.comp _ hH)
  let V := fun a (z : Flat M.dim) => K (a,R z)
  have hV : ContDiffAt ℝ ∞ (Function.uncurry V) (J (t,0)) := by
    have eq : R (J (t,0)).2 = H (t,0) := R.apply_symm_apply _
    change ContDiffAt ℝ ∞ K (t,H (t,0)) at hK
    rw [← eq] at hK
    exact hK.comp (J (t,0)) (f := fun p : Params M.dim × Flat M.dim => (p.1,R p.2))
      (contDiffAt_fst.prodMk (R.contDiff.contDiffAt.comp _ contDiffAt_snd))
  let U := fun (k : Fin M.dim) a z => V a z k
  have hU (k) : ContDiffAt ℝ ∞ (Function.uncurry (U k)) (J (t,0)) :=
    (EuclideanSpace.proj k : Flat M.dim →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hV
  have ht := params_tendsto s c o W ho hx hw
  have hje : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim),
      (params s c p.1,X p.1 p.2) = J (params s c p.1,p.2) := by
    filter_upwards [he] with p hp
    unfold J
    rw [← hp.2]
    rfl
  have hr (f : Params M.dim × Flat M.dim → ℝ) (hf : ContDiffAt ℝ ∞ f (J (t,0))) :
      Represents s c o W (fun j z => f (params s c j,X j z)) := by
    refine ⟨f ∘ J,(hf.comp _ hJ).of_le (by simp),?_⟩
    exact hje.mono fun _ h => congrArg f h
  refine ⟨fun k j => U k (params s c j),?_,fun k i => hr _ (partial_smooth (hU k) i),
    fun k i l => hr _ (partial_smooth (V := fun a => firstPartial (U k a) l)
      (partial_smooth (hU k) l) i)⟩
  have hg := germs (c := c) hδ e hd V (by
    filter_upwards [he,ht.eventually hleft] with p hp hl
    change K (params s c p.1,(c.val (expPoint s p.1 p.2)).val) = p.2
    rw [hp.2]
    exact hl)
  intro k
  have h2 : ContDiffAt ℝ 2 (Function.uncurry (U k)) (J (t,0)) := (hU k).of_le (by simp)
  have ht' : Tendsto (fun p : ℕ × Flat M.dim => (params s c p.1,X p.1 p.2))
      (atTop ×ˢ 𝓝 0) (𝓝 (J (t,0))) :=
    (hJ.continuousAt.tendsto.comp ht).congr' (hje.mono fun _ h => h.symm)
  filter_upwards [he,hg,ht'.eventually (h2.eventually (by simp))] with p hp hgp hcp
  exact ⟨hp.1,hcp.comp (X p.1 p.2) (f := fun z => (params s c p.1,z))
    (contDiffAt_const.prodMk contDiffAt_id),hgp.mono fun _ h => congrArg (fun z => z k) h⟩

theorem coefficient_families : coefficientFamiliesType := by
  intro M P g₀ s c o W ho hx hw δ hδ e hd
  let L := vec c.val
  have hl := vecSmooth s c
  have hu := c.val.open_source
  have hs (i : Fin M.dim) : ScalarOn M c.val.source (fun y => L y i) :=
    (EuclideanSpace.proj i : Flat M.dim →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hl
  have hgrad (i : Fin M.dim) :
      VectorFieldOn M c.val.source (gradient g₀ (fun y => L y i)) := by
    apply smooth_of_metric g₀ hu
    intro B hB hBU Z hz
    simp only [Conformal.grad_pair]
    exact directional_smooth hB ((hs i).mono hBU) hz
  have ha (i k : Fin M.dim) : Represents s c o W
      (fun j z => principalMatrix g₀ L (expPoint s j z) i k) :=
    localRep ho hx hw (directional_smooth hu (hs i) (hgrad k))
  have hb (k : Fin M.dim) : Represents s c o W
      (fun j z => coordinateDrift g₀ L (expPoint s j z) k) :=
    localRep ho hx hw (local_div g₀ hu (hgrad k))
  obtain ⟨v,hv,h1,h2⟩ := inverse_data ho hx hw hδ e hd
  constructor
  · intro i k
    have h := repSum fun a => (h1 i a).mul (repSum fun b => (h1 k b).mul (ha b a))
    apply repCongr h
    filter_upwards [hv i,hv k] with p hi hk
    exact principal_chain g₀ ((hl.mdifferentiableOn (by simp)).mdifferentiableAt
      (hu.mem_nhds hi.1)) (hi.2.1.differentiableAt (by norm_num))
      (hk.2.1.differentiableAt (by norm_num)) hi.2.2 hk.2.2
  · intro k
    have h := (repSum fun a => repSum fun b => (ha a b).mul (h2 k a b)).add
      (repSum fun b => (hb b).mul (h1 k b))
    apply repCongr h
    filter_upwards [hv k] with p hk
    exact laplacian_chain g₀ hu hk.1 hl hk.2.1 hk.2.2

end IndexGeometry.GEO12.Yamabe.NormalFamily
