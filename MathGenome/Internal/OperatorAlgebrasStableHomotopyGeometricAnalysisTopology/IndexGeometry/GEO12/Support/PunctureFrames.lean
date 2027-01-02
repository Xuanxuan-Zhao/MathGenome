import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureMagnitude
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.Calculus.VectorField

noncomputable section
open Metric Filter Set
open scoped Topology Matrix Manifold ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry C601 CurvatureRegularityD0202 CurvatureEstimate
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

private lemma localLine {z : V} (w : V) {s : Set V} (hs : s ∈ 𝓝 z) :
    ∃ q : ℝ → V, ContDiff ℝ ∞ q ∧ (∀ t, q t ∈ s) ∧ q 0 = z ∧ HasDerivAt q w 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump z := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  let l := fun t : ℝ => z + t • w
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hz : l 0 = z := by simp [l]
  let q := fun t : ℝ => z + b (l t) • (t • w)
  have eq : q =ᶠ[𝓝 0] l := by
    have ht : Tendsto l (𝓝 0) (𝓝 z) := hz ▸ hl.continuous.continuousAt (x := 0)
    filter_upwards [ht.eventually b.eventuallyEq_one] with t ht'
    change b (l t) = 1 at ht'
    simp only [q, ht', one_smul]; rfl
  refine ⟨q,contDiff_const.add ((b.contDiff.comp hl).smul
    (contDiff_id.smul contDiff_const)),?_,eq.self_of_nhds.trans hz,?_⟩
  · intro t
    apply he
    rw [mem_ball, dist_eq_norm, show q t - z = _ from add_sub_cancel_left z _,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases h : dist (l t) z < ε
    · rw [dist_eq_norm, show l t - z = _ from add_sub_cancel_left z _] at h
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h
    rw [b.zero_of_le_dist (le_of_not_gt h),zero_mul]
    exact hε
  · apply HasDerivAt.congr_of_eventuallyEq _ eq
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z)

lemma gaugeDerivative_mem {U : Set p.M} (o : IsOpen U) {u : p.M → Mat n}
    (su : SmoothMatrix U u) (hu : ∀ y ∈ U, u y ∈ G.carrier)
    {z : V} (hz : z ∈ p.e.source) (hx : p.e z ∈ U) (v : Tangent p.M (p.e z)) :
    (u (p.e z))ᴴ * diff u (p.e z) v ∈ G.lie := by
  have he : p.e.MDifferentiable 𝓘(ℝ,V) p.M.model :=
    ⟨p.smooth.mdifferentiableOn (by simp), p.invSmooth.mdifferentiableOn (by simp)⟩
  obtain ⟨w,hw⟩ := he.mfderiv_surjective hz v
  obtain ⟨q,sq,mq,hq,dq⟩ := localLine (z := z) w
    (inter_mem (p.e.open_source.mem_nhds hz)
      ((p.e.continuousAt hz).preimage_mem_nhds (o.mem_nhds hx)))
  have jet : CurveJet (fun t => u (p.e (q t))) (diff u (p.e z) v) := by
    intro i j
    let f := fun y => u y i j
    have sf (y : V) (hy : y ∈ p.e.source) (hy' : p.e y ∈ U) :
        ContDiffAt ℝ ∞ (f ∘ p.e) y :=
      ((su i j |>.contMDiffAt (o.mem_nhds hy')).comp y
        (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hy))).contDiffAt
    refine ⟨contDiff_iff_contDiffAt.mpr fun t =>
      (sf _ (mq t).1 (mq t).2).comp t sq.contDiffAt, ?_⟩
    have h := mfderiv_comp_apply z
      (((su i j).contMDiffAt (o.mem_nhds hx)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt hz) w
    rw [mfderiv_eq_fderiv, hw] at h
    have df := (sf z hz hx).differentiableAt (by simp)
    have hq' : HasFDerivAt (f ∘ p.e) (fderiv ℝ (f ∘ p.e) z) (q 0) := hq.symm ▸ df.hasFDerivAt
    rw [← show fderiv ℝ (f ∘ p.e) z w = diff u (p.e z) v i j from h]
    exact hq'.comp_hasDerivAt 0 dq
  apply (G.velocity _).mpr
  refine ⟨fun t => (u (p.e z))ᴴ * u (p.e (q t)), ?_,
    fun t => G.mul _ (G.inv _ (hu _ hx)) _ (hu _ (mq t).2), ?_⟩
  · simp only [hq, (G.unitary _ (hu _ hx)).1]
  · simpa only [CurveJet, zero_mul, zero_add] using
      (CurveJet.const (u (p.e z))ᴴ).mul jet

variable (d : Data p G) {W : Set p.M}

structure Frame (W : Set p.M) where
  u : d.I → p.M → Mat n
  smooth : ∀ i, SmoothMatrix (d.U i ∩ W) (u i)
  group : ∀ i y, y ∈ d.U i ∩ W → u i y ∈ G.carrier
  compat : ∀ i j y, y ∈ d.U i ∩ d.U j ∩ W → d.t i j y * u j y = u i y

namespace Frame
variable {d} (f : d.Frame W)

lemma agree (o : IsOpen W) (i j : d.I) (x : p.M)
    (h : x ∈ d.U i ∩ d.U j ∩ W) (v : Tangent p.M x) :
    transform (d.A i) (f.u i) x v = transform (d.A j) (f.u j) x v := by
  have he : (d.t i j * f.u j) =ᶠ[𝓝 x] f.u i :=
    eventually_of_mem (((d.opened i).inter (d.opened j) |>.inter o).mem_nhds h) (f.compat i j)
  have st : S x (d.t i j) := fun a b => (d.smooth i j a b).contMDiffAt
    (((d.opened i).inter (d.opened j)).mem_nhds h.1)
  have sj : S x (f.u j) := fun a b => (f.smooth j a b).contMDiffAt
    (((d.opened j).inter o).mem_nhds ⟨h.1.2,h.2⟩)
  have hd := (dir_congr (X := extend x v) he).symm.trans (dir_mul st sj)
  simp only [dir,ext_self] at hd
  rw [transform, transform, d.change i j x h.1, transform, hd, ← f.compat i j x h,
    Matrix.conjTranspose_mul]
  noncomm_ring
  rw [← mul_assoc (d.t i j x)ᴴ (d.t i j x), (G.unitary _ (d.group i j x h.1)).1, one_mul]

open Classical in
def form : Form p.M n 1 := fun x =>
  if h : ∃ i, x ∈ d.U i then transformed (d.A h.choose) (f.u h.choose) x else 0

lemma eval (o : IsOpen W) (i : d.I) (x : p.M) (h : x ∈ d.U i ∩ W)
    (v : Tangent p.M x) : part f.form x v = transform (d.A i) (f.u i) x v := by
  have hx : ∃ j, x ∈ d.U j := ⟨i,h.1⟩
  rw [part, form, dite_eq_left hx]
  exact f.agree o _ i x ⟨⟨hx.choose_spec,h.1⟩,h.2⟩ v

lemma smooth_form (o : IsOpen W) (sub : W ⊆ ⋃ i, d.U i) :
    SmoothOnForm W f.form := by
  intro T ot ht X hX a b x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (ht hx))
  have su : S x (f.u i) := fun j k => (f.smooth i j k).contMDiffAt
    (((d.opened i).inter o).mem_nhds ⟨hi,ht hx⟩)
  have hv : ∀ᶠ y in 𝓝 x, VF y (X 0) := by
    filter_upwards [ot.mem_nhds hx] with y hy
    exact (hX 0).contMDiffAt (ot.mem_nhds hy)
  have se := evS (d.opened i) (d.potential i) hi hv
  have sm : S x (ev (transformed (d.A i) (f.u i)) (X 0)) :=
    ((su.star.times se).times su).plus (su.star.times (su.along hv.self_of_nhds))
  apply ContMDiffAt.contMDiffWithinAt
  apply (sm a b).congr_of_eventuallyEq
  filter_upwards [((d.opened i).inter o).mem_nhds ⟨hi,ht hx⟩] with y hy
  rw [alt1]
  exact congrArg (fun m : Mat n => m a b) (f.eval o i y hy (X 0 y))

lemma exterior_form {R : ℝ} (o : IsOpen W)
    (eq : W = p.e '' {z : V | 0 < ‖z‖ ∧ ‖z‖ < R}) :
    d.exterior f.form R 0 := by
  unfold exterior
  dsimp only
  rw [← eq]
  exact ⟨f.u, f.smooth, fun i x h => ⟨f.group i x h, f.eval o i x h⟩, f.compat⟩

end Frame

def deleted (p : Patch) (R : ℝ) := p.e '' (ball 0 R \ {0})

lemma deleted_eq (p : Patch) (R : ℝ) :
    deleted p R = p.e '' {z : V | 0 < ‖z‖ ∧ ‖z‖ < R} := by
  unfold deleted
  congr 1
  ext
  simp [norm_pos_iff, and_comm]

lemma deleted_open {R : ℝ} (hR : R ≤ p.R) : IsOpen (deleted p R) := by
  apply p.e.isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_singleton)
  rw [p.src]
  exact sdiff_subset.trans (ball_subset_ball hR)

lemma deleted_cover {R : ℝ} (hR : R ≤ p.R) : deleted p R ⊆ ⋃ i, d.U i := by
  rw [d.cover]
  exact image_mono (sdiff_subset_sdiff_left (ball_subset_ball hR))

lemma Frame.lie_form {d : Data p G} {R : ℝ} (f : d.Frame (deleted p R))
    (hR : R ≤ p.R) (x : p.M) (hx : x ∈ deleted p R) (v : Tangent p.M x) :
    part f.form x v ∈ G.lie := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (d.deleted_cover hR hx)
  obtain ⟨z,hz,rfl⟩ := hx
  have hs : z ∈ p.e.source := by rw [p.src]; exact ball_subset_ball hR hz.1
  have hm : p.e z ∈ d.U i ∩ deleted p R := ⟨hi, z,hz,rfl⟩
  rw [f.eval (deleted_open hR) i _ hm, transform]
  exact G.lie.add_mem (conjugate_mem G (d.lie i _ hi _) (f.group i _ hm))
    (gaugeDerivative_mem ((d.opened i).inter (deleted_open hR)) (f.smooth i)
      (f.group i) hs hm v)

/-- The quantitative geometric construction needed on a fixed deleted ball. -/
def shellFrames (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ 2*r → ∀ i, p.e z ∈ d.U i →
      r^2 * size p.g (d.F i) G (p.e z) < η) →
    ∃ f : d.Frame (deleted p R),
      ∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ i, p.e z ∈ d.U i →
      ∀ k : Fin 4, ∀ a b : Fin n,
        r * ‖transform (d.A i) (f.u i) (p.e z) (p.push z (unitVec k)) a b‖ ≤ δ

lemma smallFrames_of_shellFrames (hd : d.decay)
    (hf : ∃ a : ℝ, 0 < a ∧ a ≤ p.R ∧ ∀ R : ℝ, 0 < R → R < a → d.shellFrames R) :
    d.smallFrames := by
  obtain ⟨a,ha,hp,h⟩ := hf
  refine ⟨a,ha,hp,?_⟩
  intro R hR hr δ hδ
  have hle := hr.le.trans hp
  have o := deleted_open hle
  obtain ⟨η,hη,hf⟩ := h R hR hr δ hδ
  filter_upwards [hd η hη, hf, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hb hc h0 hrR
  obtain ⟨f,hf⟩ := hc fun z hz hz' i hi => by
    rw [← d.magnitude_eq i _ hi]
    exact hb z hz hz'
  refine ⟨f.form, f.smooth_form o (d.deleted_cover hle), f.lie_form hle,
    f.exterior_form o (deleted_eq p R), ?_⟩
  intro z hz hz' k i j
  have hm : p.e z ∈ deleted p R := by
    rw [deleted_eq]
    exact ⟨z,⟨(half_pos (show 0 < r from h0)).trans_le hz, hz'.trans_lt hrR⟩,rfl⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp (d.deleted_cover hle hm)
  rw [f.eval o l _ ⟨hl,hm⟩]
  exact hf z hz hz' l hl k i j

end IndexGeometry.GEO12.YM.Puncture.Data

/- Instead of using the matrix logarithm, split a neighborhood of the
identity into a group factor and a transverse factor. On the connected
overlap a smooth group-valued transition normalized at one point has
constant transverse factor, by the velocity characterization of the Lie algebra. -/
namespace IndexGeometry.GEO12.YM.Puncture.Data
open scoped Matrix.Norms.Operator
open Gauge
variable {n : ℕ} (G : StructureGroup n)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
private lemma velocityCurve {a : Mat n} (ha : a ∈ G.lie) :
    ∃ c : ℝ → Mat n, c 0 = 1 ∧ (∀ t, c t ∈ G.carrier) ∧
      ContDiff ℝ ∞ c ∧ HasDerivAt c a 0 := by
  obtain ⟨c,h0,hc,h⟩ := (G.velocity a).mp ha
  refine ⟨c,h0,hc,?_,?_⟩
  · let L : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    exact L.contDiff.comp (show ContDiff ℝ ∞ (fun t i j => c t i j) from
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (h i j).1)
  · apply hasDerivAt_iff_tendsto_slope.mpr
    change Tendsto (fun t i j => slope c 0 t i j) _ (𝓝 (fun i j => a i j))
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).2.tendsto_slope

lemma realizeProjection :
    ∃ (P : Mat n →L[ℝ] Mat n) (B : Mat n → Mat n),
      (∀ x ∈ G.lie, P x = x) ∧ (∀ x, P x ∈ G.lie) ∧ B 0 = 1 ∧
      (∀ x, B x ∈ G.carrier) ∧ ContDiff ℝ ∞ B ∧ HasFDerivAt B P 0 := by
  let b := Module.finBasis ℝ G.lie
  let L := G.lie.subtype.leftInverse
  let T := fun i => ((b.coord i).comp L).toContinuousLinearMap
  have step (s : Finset (Fin (Module.finrank ℝ G.lie))) :
      ∃ (P : Mat n →L[ℝ] Mat n) (B : Mat n → Mat n),
        (∀ x, P x = ∑ i ∈ s, T i x • (b i).val) ∧ B 0 = 1 ∧
        (∀ x, B x ∈ G.carrier) ∧ ContDiff ℝ ∞ B ∧ HasFDerivAt B P 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,fun _ => 1,by simp,rfl,fun _ => G.one,contDiff_const,
        hasFDerivAt_const _ _⟩
    | @insert i s hi ih =>
      obtain ⟨P,B,hP,hB,hg,hs,hd⟩ := ih
      obtain ⟨c,h0,hc,sc,dc⟩ := velocityCurve G (b i).property
      have dc' : HasDerivAt c (b i).val (T i 0) := by rwa [map_zero]
      have h := hd.mul' (dc'.hasFDerivAt.comp 0 (T i).hasFDerivAt)
      refine ⟨_,_,?_,?_,fun x => G.mul _ (hg x) _ (hc _),hs.mul (sc.comp (T i).contDiff),h⟩
      · intro x
        simp [Finset.sum_insert hi, hB, h0, hP]
      · simp [hB,h0]
  obtain ⟨P,B,hP,hB,hg,hs,hd⟩ := step Finset.univ
  have val (x) : P x = (L x).val := by
    rw [hP, ← b.sum_repr (L x)]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rfl
  refine ⟨P,B,?_,fun x => val x ▸ (L x).property,hB,hg,hs,hd⟩
  intro x hx
  rw [val]
  exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj G.lie.ker_subtype ⟨x,hx⟩)

private lemma smoothInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (sf : ContDiff ℝ ∞ f)
    (df : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ l : E → E, l (f 0) = 0 ∧ ∀ᶠ y in 𝓝 (f 0), ContDiffAt ℝ ∞ l y ∧ f (l y) = y := by
  let e := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt f (e : E →L[ℝ] E) 0 := df
  let u := sf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  have h0 : f 0 ∈ u.target := sf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hu : u.symm (f 0) = 0 := sf.contDiffAt.localInverse_apply_image hd (by simp)
  refine ⟨u.symm,hu,?_⟩
  have ht : Tendsto u.symm (𝓝 (f 0)) (𝓝 0) := by
    simpa only [hu] using (u.symm.continuousAt h0).tendsto
  have h := ((sf.continuous_fderiv (by simp)).continuousAt.tendsto.comp ht)
  rw [hd.fderiv] at h
  filter_upwards [u.open_target.mem_nhds h0,
    h.eventually (ContinuousLinearEquiv.isOpen.eventually_mem (Set.mem_range_self e))]
    with y hy he
  obtain ⟨g,hg⟩ := he
  refine ⟨?_,u.right_inv hy⟩
  apply u.contDiffAt_symm hy (f₀' := g)
  · rw [hg]
    exact (sf.differentiable (by simp) _).hasFDerivAt
  exact sf.contDiffAt

/-- Coordinates for the ambient space split off a smooth group factor. -/
structure Slice where
  P : Mat n →L[ℝ] Mat n
  B : Mat n → Mat n
  L : Mat n → Mat n
  fixes : ∀ x ∈ G.lie, P x = x
  base : B 0 = 1
  group : ∀ x, B x ∈ G.carrier
  smooth : ContDiff ℝ ∞ B
  origin : L 1 = 0
  near : ∀ᶠ y in 𝓝 (1 : Mat n), ContDiffAt ℝ ∞ L y ∧
    P ((B (L y))ᴴ * y - 1) = 0 ∧ ‖P‖ * ‖(B (L y))ᴴ * y - 1‖ < 1

theorem sliceExists : Nonempty (Slice G) := by
  obtain ⟨P,B,hP,hm,hB,hg,sB,dB⟩ := realizeProjection G
  let f := fun x => B x * (1 + (x - P x))
  have sf : ContDiff ℝ ∞ f :=
    sB.mul (contDiff_const.add (contDiff_id.sub P.contDiff))
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ (Mat n)) 0 := by
    have h := dB.mul' (((hasFDerivAt_id (𝕜 := ℝ) (0 : Mat n)).sub
      P.hasFDerivAt).const_add (1 : Mat n))
    simp only [hB,Pi.sub_apply,id_eq,map_zero,sub_zero,add_zero, MulOpposite.op_one,one_smul,sub_add_cancel] at h
    exact h
  obtain ⟨l,hl,he⟩ := smoothInverse sf df
  have h0 : f 0 = 1 := by simp [f,hB]
  rw [h0] at hl he
  refine ⟨⟨P,B,l,hP,hB,hg,sB,hl,?_⟩⟩
  have ht : ContinuousAt (fun y => ‖P‖ * ‖l y - P (l y)‖) 1 :=
    continuousAt_const.mul (he.self_of_nhds.1.continuousAt.sub
      (P.continuous.continuousAt.comp he.self_of_nhds.1.continuousAt)).norm
  filter_upwards [he, ht.eventually (gt_mem_nhds (a := (1 : ℝ)) (by simp [hl]))] with y hy h
  have eq : (B (l y))ᴴ * y - 1 = l y - P (l y) := by
    have a := congrArg (fun u => (B (l y))ᴴ * u - 1) hy.2
    simp only [f, ← mul_assoc, (G.unitary _ (hg _)).1, one_mul, add_sub_cancel_left] at a
    exact a.symm
  rw [eq,map_sub,hP _ (hm _),sub_self]
  exact ⟨hy.1,rfl,h⟩

namespace Slice
variable {G} (s : Slice G)

lemma transversal {c : ℝ → Mat n} {a : Mat n}
    (hc : ∀ t, c t ∈ G.carrier) (sc : ContDiff ℝ ∞ c)
    (dc : HasDerivAt c a 0) (hp : ∀ t, s.P (c t - 1) = 0)
    (h : ‖s.P‖ * ‖c 0 - 1‖ < 1) : a = 0 := by
  let X := a * (c 0)ᴴ
  have mem : X ∈ G.lie := by
    apply (G.velocity _).mpr
    refine ⟨fun t => c t * (c 0)ᴴ, (G.unitary _ (hc 0)).2,
      fun t => G.mul _ (hc t) _ (G.inv _ (hc 0)), ?_⟩
    intro i j
    let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact ⟨E.contDiff.comp (sc.mul contDiff_const),
      E.hasFDerivAt.comp_hasDerivAt 0 (dc.mul_const _)⟩
  have ha : s.P a = 0 := by
    have k := s.P.hasFDerivAt.comp_hasDerivAt 0 (dc.sub_const 1)
    exact k.unique (by simpa only [Function.comp_def,hp] using
      (hasDerivAt_const (0 : ℝ) (0 : Mat n)))
  have eq : X * c 0 = a := by simp [X,mul_assoc,(G.unitary _ (hc 0)).1]
  have e : s.P (X * (c 0 - 1)) = -X := by
    rw [mul_sub,eq,mul_one,map_sub,ha,s.fixes _ mem,zero_sub]
  by_contra hn
  have hx : X ≠ 0 := fun hX => hn (by rw [← eq,hX,zero_mul])
  have hh := s.P.le_opNorm (X * (c 0 - 1))
  rw [e,norm_neg] at hh
  exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))))
    (by rw [mul_left_comm]; exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hx) h)
open Metric Set CurvatureRegularityD0202
def interpolate (t : ℝ) (y : Mat n) := s.B (t • s.L y)

lemma interpolate_mem (t : ℝ) (y : Mat n) : s.interpolate t y ∈ G.carrier := s.group _

@[simp] lemma interpolate_zero (y : Mat n) : s.interpolate 0 y = 1 := by
  simp [interpolate,s.base]

lemma interpolation :
    ∃ ε : ℝ, 0 < ε ∧ (∀ y ∈ ball (1 : Mat n) ε, ContDiffAt ℝ ∞ s.L y) ∧
      ∀ (U : Set V), IsOpen U → IsPreconnected U → ∀ (u : V → Mat n),
      ContDiffOn ℝ ∞ u U → (∀ z ∈ U, u z ∈ G.carrier) →
      (∀ z ∈ U, u z ∈ ball (1 : Mat n) ε) →
      (∃ z ∈ U, u z = 1) → ∀ z ∈ U, s.interpolate 1 (u z) = u z := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp s.near
  refine ⟨ε,hε,fun _ hy => (he hy).1,?_⟩
  intro U o hU u su hu hsmall hbase
  let R := fun z => (s.B (s.L (u z)))ᴴ * u z
  let J : Mat n →L[ℝ] Mat n := (show Mat n →ₗ[ℝ] Mat n from {
    toFun := fun x => xᴴ
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro a b; simp }).toContinuousLinearMap
  have sr (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ R z := by
    have k := su.contDiffAt (o.mem_nhds hz)
    exact (J.contDiff.contDiffAt.comp z (s.smooth.contDiffAt.comp z
      ((he (hsmall z hz)).1.comp z k))).mul k
  have dr (z) (hz : z ∈ U) := (sr z hz).differentiableAt (by simp)
  have zero : U.EqOn (fderiv ℝ R) 0 := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨q,sq,mq,hq,dq⟩ := localLine v (o.mem_nhds hz)
    have df : HasFDerivAt R (fderiv ℝ R z) (q 0) := by rw [hq]; exact (dr z hz).hasFDerivAt
    apply s.transversal (c := R ∘ q) _ _ (df.comp_hasDerivAt 0 dq)
    · intro t
      exact (he (hsmall _ (mq t))).2.1
    · exact (he (hsmall _ (mq 0))).2.2
    · exact fun t => G.mul _ (G.inv _ (s.group _)) _ (hu _ (mq t))
    · exact contDiff_iff_contDiffAt.mpr fun t => (sr _ (mq t)).comp t sq.contDiffAt
  obtain ⟨w,hw,hw'⟩ := hbase
  intro z hz
  have eq := o.is_const_of_fderiv_eq_zero hU
    (fun y hy => (dr y hy).differentiableWithinAt) zero hz hw
  simp only [R,hw',s.origin,s.base,Matrix.conjTranspose_one,one_mul] at eq
  have h := congrArg (fun a => s.B (s.L (u z)) * a) eq
  simpa only [interpolate,one_smul,← mul_assoc,(G.unitary _ (s.group _)).2,one_mul,mul_one]
    using h.symm

/-- Uniform first-order control of the interpolation for a variable cutoff. -/
lemma estimate :
    ∃ ε K C : ℝ, 0 < ε ∧ 0 ≤ K ∧ 0 ≤ C ∧
    ∀ (u : V → Mat n) (t : V → ℝ) (z : V), u z ∈ ball (1 : Mat n) ε →
      |t z| ≤ 1 → ContDiffAt ℝ ∞ u z → ContDiffAt ℝ ∞ t z →
      let f := fun x => s.interpolate (t x) (u x)
      ContDiffAt ℝ ∞ f z ∧ ∀ v : V,
        ‖fderiv ℝ f z v‖ ≤ C * (‖fderiv ℝ u z v‖ + |fderiv ℝ t z v| * ‖u z - 1‖) ∧
        ‖s.L (u z)‖ ≤ K * ‖u z - 1‖ := by
  have sl := s.near.self_of_nhds.1
  obtain ⟨K,T,hT,hK⟩ := (sl.of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨D,S,hS,hD⟩ := (s.smooth.contDiffAt (x := 0) |>.of_le
    (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  have small : ∀ᶠ y in 𝓝 (1 : Mat n), ‖s.L y‖ < r :=
    sl.continuousAt.norm.eventually (gt_mem_nhds (by simpa [s.origin] using hr))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (inter_mem s.near (inter_mem small (eventually_eventually_nhds.mpr hT)))
  refine ⟨ε,K,D*K,hε,K.coe_nonneg,mul_nonneg D.coe_nonneg K.coe_nonneg,?_⟩
  intro u t z hz ht su st
  obtain ⟨h1,h2,h3⟩ := he hz
  have hl : ContDiffAt ℝ ∞ (s.L ∘ u) z := h1.1.comp z su
  have hw := st.smul hl
  refine ⟨s.smooth.contDiffAt.comp z hw,?_⟩
  intro v
  have hval : ‖s.L (u z)‖ ≤ (K : ℝ) * ‖u z - 1‖ := by
    have k := hK.dist_le_mul _ (mem_of_mem_nhds h3) _ (mem_of_mem_nhds hT)
    simpa only [dist_eq_norm,s.origin,sub_zero] using k
  refine ⟨?_,hval⟩
  have hb : t z • s.L (u z) ∈ ball (0 : Mat n) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht) h2
  have db := norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (isOpen_ball.mem_nhds hb) hs) hD
  have dl := norm_fderiv_le_of_lipschitzOn ℝ h3 hK
  have ht' := st.differentiableAt (by simp)
  have hu := su.differentiableAt (by simp)
  have hl' := h1.1.differentiableAt (by simp)
  have hb' := s.smooth.differentiable (by simp)
  change ‖fderiv ℝ (s.B ∘ (t • (s.L ∘ u))) z v‖ ≤ _
  rw [fderiv_comp _ (hb' _) (hw.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  refine le_trans (ContinuousLinearMap.le_of_opNorm_le _ db _) ?_
  rw [fderiv_smul ht' (hl.differentiableAt (by simp)), fderiv_comp _ hl' hu,
    add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ D.coe_nonneg
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
  apply add_le_add
  · exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
      (ContinuousLinearMap.le_of_opNorm_le _ dl _)
  · rw [mul_left_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left hval (abs_nonneg _)

end Slice

/-- A solution of the matrix transport equation remains in the structure
group. Compare with a curve in the group through a nearest point at each
time, then apply Grönwall to distance from the group. -/
lemma transport_mem {a b : ℝ} {A u : ℝ → Mat n}
    (hA : ContinuousOn A (Icc a b)) (hm : ∀ t ∈ Ico a b, A t ∈ G.lie)
    (hu : ContinuousOn u (Icc a b)) (ha : u a ∈ G.carrier)
    (du : ∀ t ∈ Ico a b, HasDerivAt u (A t * u t) t) :
    ∀ t ∈ Icc a b, u t ∈ G.carrier := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let d := fun t => infDist (u t) G.carrier
  have hd : ContinuousOn d (Icc a b) :=
    (continuous_infDist_pt G.carrier).comp_continuousOn hu
  have ne : G.carrier.Nonempty := ⟨1,G.one⟩
  have lim (x) (hx : x ∈ Ico a b) (r : ℝ) (hr : K * d x < r) :
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (d z - d x) < r := by
    obtain ⟨g,hg,eg⟩ := G.compact.exists_infDist_eq_dist ne (u x)
    obtain ⟨c,hc,mc,_,dc⟩ := velocityCurve G (hm x hx)
    have dc' : HasDerivAt c (A x) (x - x) := by rwa [sub_self]
    have dt : HasDerivAt (fun t => c (t - x) * g) (A x * g) x := by
      simpa using (dc'.scomp (h := fun t => t - x) x ((hasDerivAt_id' x).sub_const x)).mul_const g
    have hb : ‖A x * u x - A x * g‖ < r := by
      rw [← mul_sub]
      apply lt_of_le_of_lt (norm_mul_le _ _)
      refine lt_of_le_of_lt ?_ hr
      unfold d
      rw [eg,dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _)
    have df := ((du x hx).sub dt).hasDerivWithinAt (s := Ici x)
    refine ((df.liminf_right_slope_norm_le hb).and_eventually self_mem_nhdsWithin).mono ?_
    rintro z ⟨hz,hz'⟩
    simp only [Pi.sub_apply,sub_self,hc,one_mul] at hz
    have eq : d x = ‖u x - g‖ := eg.trans (dist_eq_norm _ _)
    rw [eq]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) ?_) hz
    · exact (infDist_le_dist_of_mem (G.mul _ (mc _) _ hg)).trans_eq (dist_eq_norm _ _)
    · exact inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hz'))
  have h := le_gronwallBound_of_liminf_deriv_right_le (f' := fun x => K * d x)
    (K := K) (ε := 0) hd lim (show d a ≤ 0 from (infDist_zero_of_mem ha).le)
    (fun _ _ => le_of_eq (add_zero _).symm)
  intro t ht
  apply (G.compact.isClosed.mem_iff_infDist_zero ne).mpr
  exact le_antisymm ((h t ht).trans_eq (gronwallBound_ε0_δ0 _ _)) infDist_nonneg

end IndexGeometry.GEO12.YM.Puncture.Data
open Filter Set
open scoped Matrix Topology ContDiff Matrix.Norms.Operator
namespace IndexGeometry.GEO12.YM.Puncture.Data.Frame
open Gauge Geometry C601 CurvatureRegularityD0202
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {G : StructureGroup n} {p : Patch} {d : Data p G}
  {U W : Set p.M} (f : d.Frame U) (g : d.Frame W)

open Classical in
def transition (x : p.M) : Mat n :=
  if h : ∃ i, x ∈ d.U i then (f.u h.choose x)ᴴ * g.u h.choose x else 1

lemma transition_eq (i : d.I) (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) :
    f.transition g x = (f.u i x)ᴴ * g.u i x := by
  have hx : ∃ j, x ∈ d.U j := ⟨i,hi⟩
  rw [transition,dite_eq_left hx,← f.compat hx.choose i x ⟨⟨hx.choose_spec,hi⟩,h.1⟩,
    ← g.compat hx.choose i x ⟨⟨hx.choose_spec,hi⟩,h.2⟩,Matrix.conjTranspose_mul,mul_assoc,
    ← mul_assoc (d.t hx.choose i x)ᴴ,(G.unitary _ (d.group _ _ x ⟨hx.choose_spec,hi⟩)).1,one_mul]

lemma transition_mem (i : d.I) (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) :
    f.transition g x ∈ G.carrier := by
  rw [f.transition_eq g i x hi h]
  exact G.mul _ (G.inv _ (f.group i x ⟨hi,h.1⟩)) _ (g.group i x ⟨hi,h.2⟩)

lemma times_transition (i : d.I) (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) :
    f.u i x * f.transition g x = g.u i x := by
  rw [f.transition_eq g i x hi h,← mul_assoc,(G.unitary _ (f.group i x ⟨hi,h.1⟩)).2,one_mul]

lemma transition_smoothAt (o : IsOpen U) (w : IsOpen W) (i : d.I)
    (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) : S x (f.transition g) := by
  have sf : S x (f.u i) := fun a b => (f.smooth i a b).contMDiffAt
    (((d.opened i).inter o).mem_nhds ⟨hi,h.1⟩)
  have sg : S x (g.u i) := fun a b => (g.smooth i a b).contMDiffAt
    (((d.opened i).inter w).mem_nhds ⟨hi,h.2⟩)
  intro a b
  apply (sf.star.times sg a b).congr_of_eventuallyEq
  filter_upwards [((d.opened i).inter (o.inter w)).mem_nhds ⟨hi,h⟩] with y hy
  exact congrArg (fun m : Mat n => m a b) (f.transition_eq g i y hy.1 hy.2)

lemma diff_transition (o : IsOpen U) (w : IsOpen W) (i : d.I)
    (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) (v : Tangent p.M x) :
    diff (f.transition g) x v =
      f.transition g x * part g.form x v - part f.form x v * f.transition g x := by
  have sf : S x (f.u i) := fun a b => (f.smooth i a b).contMDiffAt
    (((d.opened i).inter o).mem_nhds ⟨hi,h.1⟩)
  have he : f.u i * f.transition g =ᶠ[𝓝 x] g.u i := by
    filter_upwards [((d.opened i).inter (o.inter w)).mem_nhds ⟨hi,h⟩] with y hy
    exact f.times_transition g i y hy.1 hy.2
  have hd := (dir_congr (X := extend x v) he).symm.trans
    (dir_mul sf (f.transition_smoothAt g o w i x hi h))
  simp only [dir,ext_self] at hd
  rw [f.eval o i x ⟨hi,h.1⟩, g.eval w i x ⟨hi,h.2⟩, transform,transform,hd]
  have e : f.transition g x * (g.u i x)ᴴ = (f.u i x)ᴴ := by
    rw [f.transition_eq g i x hi h,mul_assoc,(G.unitary _ (g.group i x ⟨hi,h.2⟩)).2,mul_one]
  rw [mul_add,← mul_assoc,← mul_assoc,e,← mul_assoc, e, ← f.times_transition g i x hi h,
    mul_add (f.u i x)ᴴ, ← mul_assoc (f.u i x)ᴴ (f.u i x),
    (G.unitary _ (f.group i x ⟨hi,h.1⟩)).1,one_mul]
  noncomm_ring

lemma transition_bound (o : IsOpen U) (w : IsOpen W) (i : d.I)
    (x : p.M) (hi : x ∈ d.U i) (h : x ∈ U ∩ W) (v : Tangent p.M x) :
    ‖diff (f.transition g) x v‖ ≤ ‖f.transition g x‖ *
      (‖part g.form x v‖ + ‖part f.form x v‖) := by
  rw [f.diff_transition g o w i x hi h,mul_add,mul_comm _ ‖part f.form x v‖]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

end IndexGeometry.GEO12.YM.Puncture.Data.Frame

end

noncomputable section
open Filter Set Metric D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch04.MaximalSolutionMap
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.YM.Puncture.Data
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "MatODE" => Matrix (Fin n) (Fin n) ℂ

private lemma localEvolution {U : Set (ℝ × V)} (o : IsOpen U)
    {A : ℝ × V → MatODE} (hA : ContDiffOn ℝ ∞ A U)
    {c : ℝ} {z : V} (h : (c,z) ∈ U) :
    ∃ (a : ℝ) (J : Set ℝ) (W : Set V) (u : ℝ × V → MatODE),
      IsOpen J ∧ Convex ℝ J ∧ c ∈ J ∧ IsOpen W ∧ z ∈ W ∧
      a ∈ J ∧ J ×ˢ W ⊆ U ∧ (∀ y ∈ W, u (a,y) = 1) ∧
      ∀ t ∈ J, ∀ y ∈ W, ContDiffAt ℝ ∞ u (t,y) ∧
        HasDerivAt (fun b => u (b,y)) (A (t,y) * u (t,y)) t := by
  let π : ((ℝ × MatODE) × V) → ℝ × V := fun q => (q.1.1,q.2)
  have sp : ContDiff ℝ ∞ π := contDiff_fst.fst.prodMk contDiff_snd
  let F : ParameterODE MatODE V := {
    domain := π ⁻¹' U
    isOpen_domain := o.preimage sp.continuous
    field := fun q => A (π q.val) * q.val.1.2
    continuous_field := by
      exact (hA.continuousOn.comp_continuous (sp.continuous.comp continuous_subtype_val)
        (fun q => q.property)).mul continuous_subtype_val.fst.snd }
  have sf : ContDiffOn ℝ ∞ (field F) F.domain := by
    have ha : ContDiffOn ℝ ∞ (A ∘ π) F.domain :=
      hA.comp sp.contDiffOn (fun _ hq => hq)
    apply (ha.mul contDiffOn_fst.snd).congr
    intro q hq
    rw [field,parameterEvalValue,dite_eq_left hq]
    rfl
  have lip := F.locallyLipschitzInState_of_contDiffOn (sf.of_le (by simp))
  obtain ⟨op,sm⟩ := D13Unified.Ch06.CkDependence.joint_smooth F sf
  have init := ParameterODE.solutionValue_ivp F lip c 1 z h
  let ι := fun q : ℝ × V => (q.1,((c,(1 : MatODE)),q.2))
  have si : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hn : U ∩ ι ⁻¹' parameterSolutionDomainValue F ∈ 𝓝 (c,z) :=
    (o.inter (op.preimage si.continuous)).mem_nhds ⟨h,h,init.2.1⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  have rect : ball c r ×ˢ ball z r ⊆ U ∩ ι ⁻¹' parameterSolutionDomainValue F :=
    fun q hq => hs (show max (dist q.1 c) (dist q.2 z) < r from max_lt hq.1 hq.2)
  refine ⟨c,ball c r,ball z r,solution F ∘ ι,isOpen_ball,convex_ball _ _,mem_ball_self hr,
    isOpen_ball,mem_ball_self hr,mem_ball_self hr,rect.trans inter_subset_left,?_,?_⟩
  · intro y hy
    exact (ParameterODE.solutionValue_ivp F lip c 1 y
      (rect (a := (c,y)) ⟨mem_ball_self hr,hy⟩).1).2.2
  intro t ht y hy
  have hm : ι (t,y) ∈ parameterSolutionDomainValue F := (rect ⟨ht,hy⟩).2
  refine ⟨(sm.contDiffAt (op.mem_nhds hm)).comp _ si.contDiffAt,?_⟩
  have iv := ParameterODE.solutionValue_ivp F lip c 1 y hm.1
  have k := iv.1.2.2 t hm.2
  rw [parameterEvalValue,dite_eq_left (iv.1.2.1 t hm.2)] at k
  exact k

end IndexGeometry.GEO12.YM.Puncture.Data

namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge CurvatureRegularityD0202
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

private lemma evolution_group {J : Set ℝ} (hJ : Convex ℝ J) {a : ℝ} (ha : a ∈ J)
    {A u : ℝ → Mat n} (hA : ContinuousOn A J) (hm : ∀ t ∈ J, A t ∈ G.lie)
    (hu : u a = 1) (hd : ∀ t ∈ J, HasDerivAt u (A t * u t) t)
    (b : ℝ) (hb : b ∈ J) : u b ∈ G.carrier := by
  have cu : ContinuousOn u J := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ini : u a ∈ G.carrier := hu.symm ▸ G.one
  rcases le_total a b with h|h
  · have sub := hJ.ordConnected.out ha hb
    exact transport_mem G (hA.mono sub) (fun t ht => hm t (sub (Ico_subset_Icc_self ht)))
      (cu.mono sub) ini (fun t ht => hd t (sub (Ico_subset_Icc_self ht))) b ⟨h,le_rfl⟩
  have sub : MapsTo Neg.neg (Icc (-a) (-b)) J :=
    fun t ht => hJ.ordConnected.out hb ha ⟨neg_le_neg_iff.mp (by simpa using ht.2),
      neg_le_neg_iff.mp (by simpa using ht.1)⟩
  have aux := transport_mem G (A := fun t => -A (-t)) (u := fun t => u (-t))
    ((hA.comp continuous_neg.continuousOn sub).neg)
    (fun t ht => G.lie.neg_mem (hm _ (sub (Ico_subset_Icc_self ht))))
    (cu.comp continuous_neg.continuousOn sub) (by simpa using ini)
    (fun t ht => by
      simpa [Function.comp_def,neg_mul] using
        (hd _ (sub (Ico_subset_Icc_self ht))).scomp t (hasDerivAt_neg t))
    (-b) ⟨neg_le_neg h,le_rfl⟩
  simpa using aux

/-- A connection along a smooth family of paths, written as u' = A u. -/
structure Along (d : Data p G) where
  H : ℝ × V → p.M
  Ω : Set (ℝ × V)
  A : d.I → ℝ × V → Mat n
  cover : ∀ q ∈ Ω, ∃ i, H q ∈ d.U i
  opened : ∀ i, IsOpen (Ω ∩ H ⁻¹' d.U i)
  smooth : ∀ i, ContDiffOn ℝ ∞ (A i) (Ω ∩ H ⁻¹' d.U i)
  lie : ∀ i q, q ∈ Ω → H q ∈ d.U i → A i q ∈ G.lie
  skew : ∀ i q, q ∈ Ω → H q ∈ d.U i → (A i q)ᴴ = -A i q
  change : ∀ i j q, q ∈ Ω → H q ∈ d.U i → H q ∈ d.U j →
    ContDiffAt ℝ ∞ (d.t i j ∘ H) q ∧
    HasDerivAt (fun t => d.t i j (H (t,q.2)))
      (A i q * d.t i j (H q) - d.t i j (H q) * A j q) q.1

namespace Along
variable {d : Data p G} (e : Along d)

def ParallelAt (u : d.I → ℝ × V → Mat n) (q : ℝ × V) : Prop :=
  q ∈ e.Ω ∧ (∀ i, e.H q ∈ d.U i →
    u i q ∈ G.carrier ∧ ContDiffAt ℝ ∞ (u i) q ∧
    HasDerivAt (fun t => u i (t,q.2)) (e.A i q * u i q) q.1) ∧
    ∀ i j, e.H q ∈ d.U i → e.H q ∈ d.U j → d.t i j (e.H q) * u j q = u i q

lemma local_parallel {c : ℝ} {z : V} (h : (c,z) ∈ e.Ω) :
    ∃ (J : Set ℝ) (W : Set V) (u : d.I → ℝ × V → Mat n),
      IsOpen J ∧ Convex ℝ J ∧ c ∈ J ∧ IsOpen W ∧ z ∈ W ∧
      ∀ t ∈ J, ∀ y ∈ W, e.ParallelAt u (t,y) := by
  obtain ⟨i,hi⟩ := e.cover _ h
  obtain ⟨a,J,W,u,o,k,hc,w,hz,ha,sub,h0,hd⟩ :=
    localEvolution (e.opened i) (e.smooth i) (c := c) (z := z) ⟨h,hi⟩
  refine ⟨J,W,fun j q => d.t j i (e.H q) * u q,o,k,hc,w,hz,?_⟩
  intro t ht y hy
  have m (s) (hs : s ∈ J) := sub (show (s,y) ∈ J ×ˢ W from ⟨hs,hy⟩)
  have hu : u (t,y) ∈ G.carrier := evolution_group k ha
    (A := fun s => e.A i (s,y)) (u := fun s => u (s,y))
    ((e.smooth i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn m)
    (fun s hs => e.lie _ _ (m s hs).1 (m s hs).2) (h0 y hy)
    (fun s hs => (hd s hs y hy).2) t ht
  refine ⟨(m t ht).1,?_,?_⟩
  · intro j hj
    obtain ⟨st,dt⟩ := e.change j i (t,y) (m t ht).1 hj (m t ht).2
    refine ⟨G.mul _ (d.group _ _ _ ⟨hj,(m t ht).2⟩) _ hu,st.mul (hd t ht y hy).1,?_⟩
    have der := dt.mul ((hd t ht y hy).2)
    simp only [sub_mul,mul_assoc,sub_add_cancel] at der
    exact der
  · intro j l hj hl
    rw [← mul_assoc,d.cocycle j l i _ ⟨⟨hj,hl⟩,(m t ht).2⟩]

abbrev Family (d : Data p G) := d.I → ℝ × V → Mat n
variable {e} {u v : Family d} {J K : Set ℝ} {W : Set V} {a b : ℝ} {z : V}

lemma ParallelAt.congr {q : ℝ × V} (hu : e.ParallelAt u q)
    (h : ∀ i, e.H q ∈ d.U i → v i =ᶠ[𝓝 q] u i) : e.ParallelAt v q := by
  refine ⟨hu.1,?_,?_⟩
  · intro i hi
    obtain ⟨hg,hs,hd⟩ := hu.2.1 i hi
    rw [(h i hi).self_of_nhds]
    refine ⟨hg,hs.congr_of_eventuallyEq (h i hi),hd.congr_of_eventuallyEq ?_⟩
    have ht : Tendsto (fun t => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    exact ht.eventually (h i hi)
  · intro i j hi hj
    rw [(h i hi).self_of_nhds,(h j hj).self_of_nhds]
    exact hu.2.2 i j hi hj

lemma ParallelAt.right {q : ℝ × V} (hu : e.ParallelAt u q) {g : V → Mat n}
    (hg : g q.2 ∈ G.carrier) (sg : ContDiffAt ℝ ∞ g q.2) :
    e.ParallelAt (fun i x => u i x * g x.2) q := by
  refine ⟨hu.1,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hs,hd⟩ := hu.2.1 i hi
    refine ⟨G.mul _ hm _ hg,hs.mul (sg.comp q contDiffAt_snd),?_⟩
    rw [← mul_assoc]
    exact hd.mul_const (g q.2)
  · intro i j hi hj
    rw [← mul_assoc,hu.2.2 i j hi hj]

private def adj : Mat n →L[ℝ] Mat n :=
  (show Mat n →ₗ[ℝ] Mat n from {
    toFun := fun x => xᴴ
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro a b; simp }).toContinuousLinearMap

open Classical in
def ratio (e : Along d) (u v : Family d) (q : ℝ × V) : Mat n :=
  if h : ∃ i, e.H q ∈ d.U i then (u h.choose q)ᴴ * v h.choose q else 1

lemma ratio_eq {q : ℝ × V} (hu : e.ParallelAt u q) (hv : e.ParallelAt v q)
    {i : d.I} (hi : e.H q ∈ d.U i) : e.ratio u v q = (u i q)ᴴ * v i q := by
  have h : ∃ j, e.H q ∈ d.U j := ⟨i,hi⟩
  rw [ratio,dite_eq_left h,← hu.2.2 _ i h.choose_spec hi,← hv.2.2 _ i h.choose_spec hi,
    Matrix.conjTranspose_mul,mul_assoc,← mul_assoc (d.t h.choose i _)ᴴ,
    (G.unitary _ (d.group _ _ _ ⟨h.choose_spec,hi⟩)).1,one_mul]

lemma ratio_const (o : IsOpen J) (k : Convex ℝ J)
    (hu : ∀ t ∈ J, e.ParallelAt u (t,z)) (hv : ∀ t ∈ J, e.ParallelAt v (t,z))
    (ha : a ∈ J) (hb : b ∈ J) : e.ratio u v (a,z) = e.ratio u v (b,z) := by
  let r := fun t => e.ratio u v (t,z)
  have dr (t) (ht : t ∈ J) : HasDerivAt r 0 t := by
    obtain ⟨i,hi⟩ := e.cover _ (hu t ht).1
    have h1 := ((hu t ht).2.1 i hi).2.2
    have h2 := ((hv t ht).2.1 i hi).2.2
    have h3 : HasDerivAt (fun s => (u i (s,z))ᴴ) (e.A i (t,z) * u i (t,z))ᴴ t :=
      adj.hasFDerivAt.comp_hasDerivAt t h1
    have h4 := h3.mul h2
    rw [Matrix.conjTranspose_mul,e.skew _ _ (hu t ht).1 hi, mul_neg, neg_mul,
      mul_assoc,neg_add_cancel] at h4
    apply h4.congr_of_eventuallyEq
    have hn : ContinuousAt (fun s => (s,z)) t := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [o.mem_nhds ht, hn.preimage_mem_nhds ((e.opened i).mem_nhds
      ⟨(hu t ht).1,hi⟩)] with s hs h
    exact ratio_eq (hu s hs) (hv s hs) (i := i) h.2
  exact o.is_const_of_deriv_eq_zero k.isPreconnected
    (fun t ht => (dr t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dr t ht).deriv) ha hb

lemma parallel_match (o : IsOpen J) (k : Convex ℝ J)
    (hu : ∀ t ∈ J, e.ParallelAt u (t,z)) (hv : ∀ t ∈ J, e.ParallelAt v (t,z))
    (ha : a ∈ J) (hb : b ∈ J) {i j : d.I} (hi : e.H (a,z) ∈ d.U i)
    (hj : e.H (b,z) ∈ d.U j) :
    u j (b,z) * ((u i (a,z))ᴴ * v i (a,z)) = v j (b,z) := by
  rw [← ratio_eq (hu _ ha) (hv _ ha) hi,ratio_const o k hu hv ha hb,
    ratio_eq (hu _ hb) (hv _ hb) hj,← mul_assoc,(G.unitary _ ((hu _ hb).2.1 j hj).1).2,one_mul]

def Spans (e : Along d) (z : V) (a b : ℝ) : Prop :=
  ∃ (J : Set ℝ) (W : Set V) (u : Family d),
    IsOpen J ∧ Convex ℝ J ∧ a ∈ J ∧ b ∈ J ∧ IsOpen W ∧ z ∈ W ∧
    ∀ t ∈ J, ∀ y ∈ W, e.ParallelAt u (t,y)

lemma Spans.trans {c : ℝ} (hu : e.Spans z a b) (hv : e.Spans z b c) :
    e.Spans z a c := by
  classical
  obtain ⟨J,U,u,o,k,ha,hb,oU,hz,hu⟩ := hu
  obtain ⟨K,T,v,p,l,hb',hc,oT,hz',hv⟩ := hv
  obtain ⟨i,hi⟩ := e.cover _ (hu b hb z hz).1
  let W := U ∩ T ∩ (fun y => (b,y)) ⁻¹' (e.Ω ∩ e.H ⁻¹' d.U i)
  have w : IsOpen W := (oU.inter oT).inter
    ((e.opened i).preimage (continuous_const.prodMk continuous_id))
  let g := fun y => (v i (b,y))ᴴ * u i (b,y)
  let v' : Family d := fun j q => v j q * g q.2
  have hv' (t) (ht : t ∈ K) (y) (hy : y ∈ W) : e.ParallelAt v' (t,y) := by
    obtain ⟨mg,sg,_⟩ := (hv b hb' y hy.1.2).2.1 i hy.2.2
    obtain ⟨mu,su,_⟩ := (hu b hb y hy.1.1).2.1 i hy.2.2
    have sc : ContDiffAt ℝ ∞ (fun y : V => (b,y)) y :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hv t ht y hy.1.2).right (g := g) (G.mul _ (G.inv _ mg) _ mu)
      ((adj.contDiff.contDiffAt.comp y (sg.comp y sc)).mul (su.comp y sc))
  let f : Family d := fun j q => if q.1 ∈ J then u j q else v' j q
  refine ⟨J ∪ K,W,f,o.union p,convex_iff_ordConnected.mpr
    ((k.isPreconnected.union b hb hb' l.isPreconnected).ordConnected),
    Or.inl ha,Or.inr hc,w,⟨⟨hz,hz'⟩,(hu b hb z hz).1,hi⟩,?_⟩
  intro t ht y hy
  rcases ht with ht|ht
  · apply (hu t ht y hy.1.1).congr
    intro j _
    filter_upwards [continuousAt_fst.preimage_mem_nhds (o.mem_nhds ht)] with q hq
    exact ite_eq_left (show q.1 ∈ J from hq)
  apply (hv' t ht y hy).congr
  intro j hj
  filter_upwards [(p.prod w).mem_nhds (show (t,y) ∈ K ×ˢ W from ⟨ht,hy⟩),
    (e.opened j).mem_nhds ⟨(hv' t ht y hy).1,hj⟩] with q hq hm
  dsimp only [f]
  split
  next hj' =>
    exact (parallel_match (p.inter o) (l.inter k) (u := v) (v := u) (z := q.2)
      (fun s hs => hv _ hs.1 _ hq.2.1.2) (fun s hs => hu _ hs.2 _ hq.2.1.1)
      (a := b) (b := q.1) ⟨hb',hb⟩ ⟨hq.1,hj'⟩ (i := i) (j := j) hq.2.2.2 hm.2).symm
  next => rfl

lemma spans_of_segment (h : ∀ t ∈ Icc a b, (t,z) ∈ e.Ω) (hab : a ≤ b) :
    e.Spans z a b := by
  refine isPreconnected_Icc.induction₂ (e.Spans z) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) ?_ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  · intro t ht
    obtain ⟨J,W,u,o,k,ht',w,hz,hu⟩ := e.local_parallel (h t ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ht')] with s hs
    exact ⟨J,W,u,o,k,ht',hs,w,hz,hu⟩
  · rintro s t _ _ ⟨J,W,u,o,k,hs,ht,w,hz,hu⟩
    exact ⟨J,W,u,o,k,ht,hs,w,hz,hu⟩

/-- A smoothly varying initial frame given in the original atlas. -/
def InitialAt (e : Along d) (f : d.I → V → Mat n) (z : V) : Prop :=
  (∀ i, e.H (0,z) ∈ d.U i → f i z ∈ G.carrier ∧ ContDiffAt ℝ ∞ (f i) z) ∧
  ∀ i j, e.H (0,z) ∈ d.U i → e.H (0,z) ∈ d.U j →
    d.t i j (e.H (0,z)) * f j z = f i z

variable {f : d.I → V → Mat n}

structure Chart (e : Along d) (f : d.I → V → Mat n) where
  J : Set ℝ
  W : Set V
  u : Family d
  oj : IsOpen J
  cj : Convex ℝ J
  zero : 0 ∈ J
  ow : IsOpen W
  sol : ∀ t ∈ J, ∀ y ∈ W, e.ParallelAt u (t,y)
  init : ∀ y ∈ W, ∀ i, e.H (0,y) ∈ d.U i → u i (0,y) = f i y

lemma chart_exists (hf : ∀ᶠ y in 𝓝 z, e.InitialAt f y) (he : e.Spans z 0 b) :
    ∃ C : Chart e f, (b,z) ∈ C.J ×ˢ C.W := by
  obtain ⟨J,U,u,o,k,ha,hb,w,hz,hu⟩ := he
  obtain ⟨i,hi⟩ := e.cover _ (hu _ ha _ hz).1
  have hz0 : ContinuousAt (fun y => ((0 : ℝ),y)) z := continuousAt_const.prodMk_nhds continuousAt_id
  obtain ⟨W,hw,ow,hm⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem (w.mem_nhds hz) hf)
    (hz0.preimage_mem_nhds ((e.opened i).mem_nhds ⟨(hu _ ha _ hz).1,hi⟩)))
  let g := fun y => (u i (0,y))ᴴ * f i y
  let v : Family d := fun j q => u j q * g q.2
  have hv (t) (ht : t ∈ J) (y) (hy : y ∈ W) : e.ParallelAt v (t,y) := by
    obtain ⟨⟨hy',hf'⟩,hΩ,hi'⟩ := hw hy
    obtain ⟨mg,sg,_⟩ := (hu _ ha y hy').2.1 i hi'
    obtain ⟨mu,su⟩ := hf'.1 i hi'
    have sc : ContDiffAt ℝ ∞ (fun y : V => ((0 : ℝ),y)) y :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hu t ht y hy').right (g := g) (G.mul _ (G.inv _ mg) _ mu)
      ((adj.contDiff.contDiffAt.comp y (sg.comp y sc)).mul su)
  have init (y) (hy : y ∈ W) (j) (hj : e.H (0,y) ∈ d.U j) : v j (0,y) = f j y := by
    obtain ⟨⟨hy',hf'⟩,hΩ,hi'⟩ := hw hy
    have vi : v i (0,y) = f i y := by
      change u i (0,y) * ((u i (0,y))ᴴ * f i y) = _
      rw [← mul_assoc,(G.unitary _ ((hu _ ha _ hy').2.1 i hi').1).2,one_mul]
    rw [← (hv 0 ha y hy).2.2 j i hj hi',vi,hf'.2 j i hj hi']
  exact ⟨⟨J,W,v,o,k,ha,ow,hv,init⟩,hb,hm⟩

lemma Chart.agree (C D : Chart e f) {q : ℝ × V}
    (hc : q ∈ C.J ×ˢ C.W) (hd : q ∈ D.J ×ˢ D.W)
    {i : d.I} (hi : e.H q ∈ d.U i) : C.u i q = D.u i q := by
  obtain ⟨j,hj⟩ := e.cover _ (C.sol 0 C.zero q.2 hc.2).1
  have eq := parallel_match (C.oj.inter D.oj) (C.cj.inter D.cj) (u := C.u) (v := D.u)
    (z := q.2) (fun t ht => C.sol t ht.1 _ hc.2) (fun t ht => D.sol t ht.2 _ hd.2)
    (a := 0) (b := q.1) ⟨C.zero,D.zero⟩ ⟨hc.1,hd.1⟩ (i := j) (j := i) hj hi
  rw [D.init _ hd.2 j hj,← C.init _ hc.2 j hj,
    (G.unitary _ ((C.sol 0 C.zero _ hc.2).2.1 j hj).1).1,mul_one] at eq
  exact eq

open Classical in
def lift (e : Along d) (f : d.I → V → Mat n) : Family d := fun i q =>
  if h : ∃ C : Chart e f, q ∈ C.J ×ˢ C.W then h.choose.u i q else 0

lemma Chart.lift_eq (C : Chart e f) {q : ℝ × V} (hc : q ∈ C.J ×ˢ C.W)
    {i : d.I} (hi : e.H q ∈ d.U i) : e.lift f i q = C.u i q := by
  have h : ∃ D : Chart e f, q ∈ D.J ×ˢ D.W := ⟨C,hc⟩
  rw [lift,dite_eq_left h]
  exact Chart.agree h.choose C h.choose_spec hc hi

/-- On each compact time segment, the lift is parallel and smooth on
an open neighborhood, including at both endpoints. -/
lemma lift_parallel (hf : ∀ᶠ y in 𝓝 z, e.InitialAt f y)
    (h : ∀ t ∈ Icc 0 b, (t,z) ∈ e.Ω) (hb : 0 ≤ b) :
    (∀ i, e.H (0,z) ∈ d.U i → e.lift f i (0,z) = f i z) ∧
    ∀ t ∈ Icc 0 b, ∀ᶠ q in 𝓝 (t,z), e.ParallelAt (e.lift f) q := by
  obtain ⟨C,hC⟩ := chart_exists hf (spans_of_segment h hb)
  refine ⟨fun i hi => (C.lift_eq (q := (0,z)) ⟨C.zero,hC.2⟩ hi).trans
    (C.init z hC.2 i hi),?_⟩
  intro t ht
  have op := C.oj.prod C.ow
  filter_upwards [op.mem_nhds (show (t,z) ∈ C.J ×ˢ C.W from
    ⟨C.cj.ordConnected.out C.zero hC.1 ht,hC.2⟩)] with q hq
  have hs := C.sol q.1 hq.1 q.2 hq.2
  apply hs.congr
  intro i hi
  filter_upwards [op.mem_nhds hq, (e.opened i).mem_nhds ⟨hs.1,hi⟩] with x hx hxi
  exact C.lift_eq hx hxi.2

end Along
end IndexGeometry.GEO12.YM.Puncture.Data

namespace IndexGeometry.GEO12.YM.Puncture.Data.Along
open Gauge CurvatureRegularityD0202
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : StructureGroup n} {p : Patch} {d : Data p G}
  {e : Along d} {u : Family d} {q : ℝ × V}

lemma time_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × V → E} (h : DifferentiableAt ℝ f q) :
    HasDerivAt (fun t => f (t,q.2)) (fderiv ℝ f q (1,0)) q.1 :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,q.2)) q.1
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const _ q.2))

lemma mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × V → E} (h : ContDiffAt ℝ ∞ f q) (x y : ℝ × V) :
    fderiv ℝ (fun z => fderiv ℝ f z y) q x =
      fderiv ℝ (fun z => fderiv ℝ f z x) q y := by
  have k := VectorField.fderiv_apply_lieBracket (V := fun _ => x) (W := fun _ => y)
    h (by simp) (differentiableAt_const _) (differentiableAt_const _)
  apply sub_eq_zero.mp
  rw [← k]
  simp [VectorField.lieBracket]

lemma matrix_prod {f g : ℝ × V → Mat n} (hf : ContDiffAt ℝ ∞ f q)
    (hg : ContDiffAt ℝ ∞ g q) (v : ℝ × V) :
    fderiv ℝ (fun y => f y * g y) q v =
      fderiv ℝ f q v * g q + f q * fderiv ℝ g q v := by
  rw [fderiv_fun_mul' (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),add_comm]
  rfl

/-- Variation of a parallel frame in a fixed chart. A is minus the time
component and B is the connection evaluated on the variation. -/
lemma variation_deriv {A B g : ℝ × V → Mat n} (sA : ContDiffAt ℝ ∞ A q)
    (sB : ContDiffAt ℝ ∞ B q) (sk : (A q)ᴴ = - A q)
    (hg : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ g x ∧
      HasDerivAt (fun t => g (t,x.2)) (A x * g x) x.1) (v : ℝ × V) :
    HasDerivAt (fun t => (g (t,q.2))ᴴ *
      (fderiv ℝ g (t,q.2) v + B (t,q.2) * g (t,q.2)))
      ((g q)ᴴ * (fderiv ℝ A q v + fderiv ℝ B q (1,0) + B q * A q - A q * B q) * g q) q.1 := by
  obtain ⟨sg,dg⟩ := hg.self_of_nhds
  have he : (fun x => fderiv ℝ g x (1,0)) =ᶠ[𝓝 q] (fun x => A x * g x) :=
    hg.mono fun x hx => (time_deriv (hx.1.differentiableAt (by simp))).unique hx.2
  have sv : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x v) q :=
    (sg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have dv := time_deriv (sv.differentiableAt (by simp))
  rw [mixed sg,he.fderiv_eq,matrix_prod sA sg] at dv
  have db := time_deriv (sB.differentiableAt (by simp))
  have dt : HasDerivAt (fun t => (g (t,q.2))ᴴ) (A q * g q)ᴴ q.1 :=
    adj.hasFDerivAt.comp_hasDerivAt q.1 dg
  rw [Matrix.conjTranspose_mul,sk] at dt
  have h := dt.mul (dv.add (db.mul dg))
  have eq : (g q)ᴴ * -A q * (fderiv ℝ g q v + B q * g q) +
      (g q)ᴴ * (fderiv ℝ A q v * g q + A q * fderiv ℝ g q v +
        (fderiv ℝ B q (1,0) * g q + B q * (A q * g q))) =
      (g q)ᴴ * (fderiv ℝ A q v + fderiv ℝ B q (1,0) + B q * A q - A q * B q) * g q := by
    noncomm_ring
  rw [← eq]
  exact h

/-- The coefficient B in one fixed parameter direction. -/
structure Variation (e : Along d) (v : ℝ × V) where
  B : d.I → ℝ × V → Mat n
  smooth : ∀ i q, q ∈ e.Ω → e.H q ∈ d.U i → ContDiffAt ℝ ∞ (B i) q
  change : ∀ i j q, q ∈ e.Ω → e.H q ∈ d.U i → e.H q ∈ d.U j →
    fderiv ℝ (d.t i j ∘ e.H) q v + B i q * d.t i j (e.H q) =
      d.t i j (e.H q) * B j q

namespace Variation
variable {v : ℝ × V} (b : Variation e v)

def curvature (i : d.I) (q : ℝ × V) :=
  fderiv ℝ (e.A i) q v + fderiv ℝ (b.B i) q (1,0) +
    b.B i q * e.A i q - e.A i q * b.B i q

def coeff (u : Family d) (i : d.I) (q : ℝ × V) :=
  (u i q)ᴴ * (fderiv ℝ (u i) q v + b.B i q * u i q)

lemma agree (hu : ∀ᶠ x in 𝓝 q, e.ParallelAt u x) {i j : d.I}
    (hi : e.H q ∈ d.U i) (hj : e.H q ∈ d.U j) :
    b.coeff u i q = b.coeff u j q := by
  have h := hu.self_of_nhds
  have hc : u i =ᶠ[𝓝 q] fun y => (d.t i j ∘ e.H) y * u j y := by
    filter_upwards [hu,(e.opened i).mem_nhds ⟨h.1,hi⟩,
      (e.opened j).mem_nhds ⟨h.1,hj⟩] with x hx hxi hxj
    exact (hx.2.2 i j hxi.2 hxj.2).symm
  have eq : fderiv ℝ (u i) q v + b.B i q * u i q =
      d.t i j (e.H q) * (fderiv ℝ (u j) q v + b.B j q * u j q) := by
    rw [hc.fderiv_eq,matrix_prod (e.change i j q h.1 hi hj).1 (h.2.1 j hj).2.1,
      ← h.2.2 i j hi hj,Function.comp_apply,mul_add,
      ← mul_assoc _ (b.B j q),← b.change i j q h.1 hi hj]
    noncomm_ring
  rw [coeff,eq,← h.2.2 i j hi hj,Matrix.conjTranspose_mul,mul_assoc,
    ← mul_assoc (d.t i j _)ᴴ,(G.unitary _ (d.group _ _ _ ⟨hi,hj⟩)).1,one_mul]
  rfl

open Classical in
def value (u : Family d) (q : ℝ × V) :=
  if h : ∃ i, e.H q ∈ d.U i then b.coeff u h.choose q else 0

lemma value_eq (hu : ∀ᶠ x in 𝓝 q, e.ParallelAt u x) {i : d.I}
    (hi : e.H q ∈ d.U i) : b.value u q = b.coeff u i q := by
  have h := e.cover q hu.self_of_nhds.1
  rw [value,dite_eq_left h]
  exact b.agree hu h.choose_spec hi

lemma value_deriv (hu : ∀ᶠ x in 𝓝 q, e.ParallelAt u x) {i : d.I}
    (hi : e.H q ∈ d.U i) : HasDerivAt (fun t => b.value u (t,q.2))
      ((u i q)ᴴ * b.curvature i q * u i q) q.1 := by
  have h := hu.self_of_nhds
  have hn := (e.opened i).mem_nhds (show q ∈ e.Ω ∩ e.H ⁻¹' d.U i from ⟨h.1,hi⟩)
  have hd := variation_deriv (g := u i) ((e.smooth i).contDiffAt hn)
    (b.smooth i q h.1 hi) (e.skew i q h.1 hi)
    (by filter_upwards [hu,hn] with y hy hm; exact (hy.2.1 i hm.2).2) v
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (fun t => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hu),ht.eventually hn] with t h' hm
  exact b.value_eq h' (i := i) hm.2

lemma bound {z : V} (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (t,z), e.ParallelAt u q)
    {C : ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, e.H (t,z) ∈ d.U i →
      ‖(u i (t,z))ᴴ * b.curvature i (t,z) * u i (t,z)‖ ≤ C) :
    ‖b.value u (1,z) - b.value u (0,z)‖ ≤ C := by
  let f := fun t => b.value u (t,z)
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ C := by
    obtain ⟨i,hi⟩ := e.cover _ (hu _ ht).self_of_nhds.1
    have der : HasDerivAt f _ t := b.value_deriv (hu t ht) hi
    rw [der.deriv]
    exact ⟨der,hc t ht i hi⟩
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f) (f' := deriv f)
    (fun t ht => (hd t ht).1.hasDerivWithinAt) (fun t ht => (hd t (Ico_subset_Icc_self ht)).2)

end Variation
end IndexGeometry.GEO12.YM.Puncture.Data.Along

end

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 C601
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : StructureGroup n} {p : Patch} {d : Data p G}

structure Paths (d : Data p G) where
  H : ℝ × V → p.M
  Ω : Set (ℝ × V)
  opened : IsOpen Ω
  smooth : ContMDiffOn 𝓘(ℝ,ℝ × V) p.M.model ∞ H Ω
  cover : ∀ q ∈ Ω, ∃ i, H q ∈ d.U i

namespace Paths
variable (h : Paths d) {q : ℝ × V}

def vel (q : ℝ × V) (v : ℝ × V) : Tangent p.M (h.H q) :=
  mfderiv 𝓘(ℝ,ℝ × V) p.M.model h.H q v

def pull (i : d.I) (v : ℝ × V) (q : ℝ × V) :=
  part (d.A i) (h.H q) (h.vel q v)

lemma smooth_comp (hq : q ∈ h.Ω) {f : p.M → Mat n} (hf : S (h.H q) f) :
    ContDiffAt ℝ ∞ (f ∘ h.H) q := by
  let L : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have k : ContDiffAt ℝ ∞ (fun y i j => f (h.H y) i j) q :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((hf i j).comp q (h.smooth.contMDiffAt (h.opened.mem_nhds hq))).contDiffAt
  exact L.contDiff.contDiffAt.comp q k

lemma diff_comp (hq : q ∈ h.Ω) {f : p.M → Mat n} (hf : S (h.H q) f) (v : ℝ × V) :
    fderiv ℝ (f ∘ h.H) q v = diff f (h.H q) (h.vel q v) := by
  ext i j
  let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have hd := (h.smooth_comp hq hf).differentiableAt (by simp)
  have e := mfderiv_comp_apply q (hf.md i j)
    ((h.smooth.contMDiffAt (h.opened.mem_nhds hq)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at e
  have k : fderiv ℝ (E ∘ f ∘ h.H) q v = E (fderiv ℝ (f ∘ h.H) q v) := by
    rw [fderiv_comp q E.differentiableAt hd,E.fderiv]
    rfl
  exact k.symm.trans e

private def localForm (i : d.I) (x : p.M) (y : ℝ × V) : Model p.M →L[ℝ] Mat n :=
  (L (d.A i) (h.H y)).toContinuousLinearMap.comp
    (mfderiv p.M.model 𝓘(ℝ,Model p.M) (extChartAt p.M.model x) (h.H y)).inverse

private lemma localForm_eq (i : d.I) (x : p.M) (w : Tangent p.M x) (y : ℝ × V) :
    h.localForm i x y (components x x w) = ev (d.A i) (extend x w) (h.H y) := rfl

private lemma smooth_localForm (hq : q ∈ h.Ω) (i : d.I) (hi : h.H q ∈ d.U i) :
    ContDiffAt ℝ ∞ (h.localForm i (h.H q)) q := by
  let b := Pi.basisFun ℝ (Fin p.M.dim)
  let B := h.localForm i (h.H q)
  have k (j : Fin p.M.dim) : ContDiffAt ℝ ∞ (fun y => B y (b j)) q := by
    have eq : b j = components (h.H q) (h.H q) (basis (h.H q) j) := by
      unfold components
      erw [mfderiv_extChartAt_self]
      rfl
    rw [eq]
    exact h.smooth_comp hq (evS (d.opened i) (d.potential i) hi (extVF _))
  let D := fun j => ContinuousLinearMap.smulRightL ℝ (Model p.M) (Mat n)
    (ContinuousLinearMap.proj j)
  have eq : B = fun y => ∑ j, D j (B y (b j)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    rw [sum_apply]
    change B y w = ∑ j, w j • B y (b j)
    simp only [← map_smul,← map_sum]
    exact congrArg (B y) (b.sum_repr w).symm
  change ContDiffAt ℝ ∞ B q
  rw [eq]
  exact ContDiffAt.sum (f := fun j y => D j (B y (b j))) fun j _ =>
    (D j).contDiff.contDiffAt.comp q (k j)

private def localMap (x : p.M) := extChartAt p.M.model x ∘ h.H

private lemma smooth_localMap (hq : q ∈ h.Ω) :
    ContDiffAt ℝ ∞ (h.localMap (h.H q)) q :=
  ((contMDiffAt_extChartAt (I := p.M.model) (x := h.H q)).comp q
    (h.smooth.contMDiffAt (h.opened.mem_nhds hq))).contDiffAt

private lemma localMap_deriv (hq : q ∈ h.Ω) {x : p.M}
    (hx : h.H q ∈ (extChartAt p.M.model x).source) (v : ℝ × V) :
    fderiv ℝ (h.localMap x) q v = components x (h.H q) (h.vel q v) := by
  have k : MDifferentiableAt p.M.model 𝓘(ℝ,Model p.M)
      (extChartAt p.M.model x) (h.H q) := mdifferentiableAt_extChartAt (by simpa using hx)
  have hd := mfderiv_comp_apply q k
    ((h.smooth.contMDiffAt (h.opened.mem_nhds hq)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at hd
  exact hd

private lemma pull_eq (hq : q ∈ h.Ω) (i : d.I) (v : ℝ × V) :
    h.pull i v =ᶠ[𝓝 q] fun y =>
      h.localForm i (h.H q) y (fderiv ℝ (h.localMap (h.H q)) y v) := by
  have hc := (h.smooth.contMDiffAt (h.opened.mem_nhds hq)).continuousAt
  filter_upwards [h.opened.mem_nhds hq,hc.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := p.M.model) (h.H q)).mem_nhds
      (mem_extChartAt_source (h.H q)))] with y hy hx
  rw [h.localMap_deriv hy hx]
  have inv := isInvertible_mfderiv_extChartAt (show h.H y ∈ (extChartAt p.M.model (h.H q)).source from hx)
  unfold localForm components
  erw [ContinuousLinearMap.comp_apply,inv.inverse_apply_eq.mpr rfl]
  rfl

lemma smooth_pull (hq : q ∈ h.Ω) (i : d.I) (hi : h.H q ∈ d.U i) (v : ℝ × V) :
    ContDiffAt ℝ ∞ (h.pull i v) q :=
  ((h.smooth_localForm hq i hi).clm_apply
    (((h.smooth_localMap hq).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)).congr_of_eventuallyEq (h.pull_eq hq i v)

private lemma deriv_pull (hq : q ∈ h.Ω) (i : d.I) (hi : h.H q ∈ d.U i)
    (v w : ℝ × V) :
    fderiv ℝ (h.pull i w) q v =
      h.localForm i (h.H q) q
        (fderiv ℝ (fun y => fderiv ℝ (h.localMap (h.H q)) y w) q v) +
      diff (ev (d.A i) (extend (h.H q) (h.vel q w))) (h.H q) (h.vel q v) := by
  have sd := (h.smooth_localForm hq i hi).differentiableAt (by simp)
  have se := evS (d.opened i) (d.potential i) hi (extVF (h.vel q w))
  have su : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (h.localMap (h.H q)) y w) q :=
    ((h.smooth_localMap hq).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [(h.pull_eq hq i w).fderiv_eq,fderiv_clm_apply sd (su.differentiableAt (by simp)),
    add_apply,ContinuousLinearMap.comp_apply,← h.diff_comp hq se v]
  congr 1
  have eq : ev (d.A i) (extend (h.H q) (h.vel q w)) ∘ h.H =
      fun y => h.localForm i (h.H q) y (components (h.H q) (h.H q) (h.vel q w)) := rfl
  rw [eq,fderiv_clm_apply sd (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add,h.localMap_deriv hq (mem_extChartAt_source _)]

lemma pull_curvature (hq : q ∈ h.Ω) (i : d.I) (hi : h.H q ∈ d.U i)
    (v w : ℝ × V) :
    fderiv ℝ (h.pull i w) q v - fderiv ℝ (h.pull i v) q w +
      h.pull i v q * h.pull i w q - h.pull i w q * h.pull i v q =
    d.F i (h.H q) ![h.vel q v, h.vel q w] := by
  rw [h.deriv_pull hq i hi v w,h.deriv_pull hq i hi w v,
    Along.mixed (h.smooth_localMap hq) v w,add_sub_add_left_eq_sub,
    (d.curv i).2 _ hi,C601.curv,Rext]
  simp only [dir,ev,ext_self,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

lemma open_chart (i : d.I) : IsOpen (h.Ω ∩ h.H ⁻¹' d.U i) :=
  h.smooth.continuousOn.isOpen_inter_preimage h.opened (d.opened i)

lemma change (hq : q ∈ h.Ω) (i j : d.I) (hi : h.H q ∈ d.U i) (hj : h.H q ∈ d.U j)
    (v : ℝ × V) :
    ContDiffAt ℝ ∞ (d.t i j ∘ h.H) q ∧
    fderiv ℝ (d.t i j ∘ h.H) q v + h.pull i v q * d.t i j (h.H q) =
      d.t i j (h.H q) * h.pull j v q := by
  have st : S (h.H q) (d.t i j) := fun a b => (d.smooth i j a b).contMDiffAt
    (((d.opened i).inter (d.opened j)).mem_nhds ⟨hi,hj⟩)
  refine ⟨h.smooth_comp hq st,?_⟩
  rw [h.diff_comp hq st,pull,pull,d.change i j _ ⟨hi,hj⟩,transform]
  simp only [mul_add,← mul_assoc,(G.unitary _ (d.group i j _ ⟨hi,hj⟩)).2,one_mul,add_comm]

def equation : Along d where
  H := h.H
  Ω := h.Ω
  A := fun i q => -h.pull i (1,0) q
  cover := h.cover
  opened := h.open_chart
  smooth := fun i _ hq => (h.smooth_pull hq.1 i hq.2 _).neg.contDiffWithinAt
  lie := fun i q _ hi => G.lie.neg_mem (d.lie i (h.H q) hi _)
  skew := fun i q _ hi => CurvatureEstimate.skew_of_velocity G
    (G.lie.neg_mem (d.lie i (h.H q) hi _))
  change := by
    intro i j q hq hi hj
    obtain ⟨s,k⟩ := h.change hq i j hi hj (1,0)
    refine ⟨s,?_⟩
    rw [neg_mul,mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg,← k,
      add_sub_cancel_right]
    exact Along.time_deriv (s.differentiableAt (by simp))

def variation (v : ℝ × V) : h.equation.Variation v where
  B := fun i => h.pull i v
  smooth := fun i _ hq hi => h.smooth_pull hq i hi v
  change := fun i j _ hq hi hj => (h.change hq i j hi hj v).2

lemma variation_curvature (hq : q ∈ h.Ω) (i : d.I) (hi : h.H q ∈ d.U i) (v : ℝ × V) :
    (h.variation v).curvature i q =
      d.F i (h.H q) ![h.vel q (1,0),h.vel q v] := by
  rw [← h.pull_curvature hq i hi]
  change fderiv ℝ (fun x => -h.pull i (1,0) x) q v + fderiv ℝ (h.pull i v) q (1,0) +
    h.pull i v q * -h.pull i (1,0) q - -h.pull i (1,0) q * h.pull i v q = _
  rw [fderiv_fun_neg, neg_apply,mul_neg,neg_mul]
  abel

lemma transport_bound {u : Along.Family d} {z : V}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (t,z), h.equation.ParallelAt u q)
    (v : ℝ × V) {C : ℝ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, h.H (t,z) ∈ d.U i →
      ∀ g ∈ G.carrier, ‖gᴴ * d.F i (h.H (t,z))
        ![h.vel (t,z) (1,0),h.vel (t,z) v] * g‖ ≤ C) :
    ‖(h.variation v).value u (1,z) - (h.variation v).value u (0,z)‖ ≤ C := by
  apply (h.variation v).bound hu
  intro t ht i hi
  have hs := (hu t ht).self_of_nhds
  rw [h.variation_curvature hs.1 i hi]
  exact hc t ht i hi _ (hs.2.1 i hi).1

end Paths
end IndexGeometry.GEO12.YM.Puncture.Data

end

noncomputable section
open Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : StructureGroup n} {p : Patch} {d : Data p G}
  {W : Set V} {x y : V → p.M} {z : V}

/-- A frame along a map from a parameter domain. -/
structure ParamFrame (d : Data p G) (W : Set V) (x : V → p.M) where
  u : d.I → V → Mat n
  smooth : ∀ z ∈ W, ∀ i, x z ∈ d.U i → ContDiffAt ℝ ∞ (u i) z
  group : ∀ z ∈ W, ∀ i, x z ∈ d.U i → u i z ∈ G.carrier
  compat : ∀ z ∈ W, ∀ i j, x z ∈ d.U i → x z ∈ d.U j →
    d.t i j (x z) * u j z = u i z

def ParamFrame.coeff (f : d.ParamFrame W x) (i : d.I) (z v : V) :=
  (f.u i z)ᴴ * (fderiv ℝ (f.u i) z v +
    part (d.A i) (x z) (mfderiv 𝓘(ℝ,V) p.M.model x z v) * f.u i z)

def ParamFrame.constant {m : p.M} (j : d.I) (hj : m ∈ d.U j) (W : Set V) :
    d.ParamFrame W (fun _ => m) where
  u := fun i _ => d.t i j m
  smooth := fun _ _ _ _ => contDiffAt_const
  group := fun _ _ i hi => d.group i j m ⟨hi,hj⟩
  compat := fun _ _ i k hi hk => d.cocycle i k j m ⟨⟨hi,hk⟩,hj⟩

@[simp] lemma ParamFrame.constant_coeff {m : p.M} (j : d.I) (hj : m ∈ d.U j)
    (i : d.I) (z v : V) : (ParamFrame.constant j hj W).coeff i z v = 0 := by
  simp only [coeff,constant,fderiv_const_apply,mfderiv_const,zero_apply]
  change _ * (0 + C601.L (d.A i) m 0 * _) = 0
  rw [map_zero,zero_mul,add_zero,mul_zero]

namespace Paths
variable (h : Paths d)

private lemma vel_slice (t : ℝ) (ht : (t,z) ∈ h.Ω) (v : V) :
    mfderiv 𝓘(ℝ,V) p.M.model (fun y => h.H (t,y)) z v = h.vel (t,z) (0,v) := by
  have e := mfderiv_comp_apply z
    ((h.smooth.contMDiffAt (h.opened.mem_nhds ht)).mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,ℝ × V) (fun y => (t,y)) z from
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)) v
  rw [mfderiv_eq_fderiv,(hasFDerivAt_prodMk_right t z).fderiv] at e
  exact e

lemma slice_coeff (t : ℝ) (v : V) (f : d.ParamFrame W x)
    (he : (fun y => h.H (t,y)) =ᶠ[𝓝 z] x) {u : Along.Family d}
    (hu : ∀ᶠ q in 𝓝 (t,z), h.equation.ParallelAt u q)
    (i : d.I) (hi : x z ∈ d.U i)
    (hf : (fun y => u i (t,y)) =ᶠ[𝓝 z] f.u i) :
    (h.variation (0,v)).value u (t,z) = f.coeff i z v := by
  have eq : h.H (t,z) = x z := he.self_of_nhds
  have hm : h.H (t,z) ∈ d.U i := eq.symm ▸ hi
  have hp := hu.self_of_nhds
  have su := (hp.2.1 i hm).2.1
  have kd := ((su.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right t z)).fderiv
  have dv : fderiv ℝ (u i) (t,z) (0,v) = fderiv ℝ (f.u i) z v := by
    rw [← hf.fderiv_eq]
    exact (DFunLike.congr_fun kd v).symm
  have dp : h.pull i (0,v) (t,z) =
      part (d.A i) (x z) (mfderiv 𝓘(ℝ,V) p.M.model x z v) := by
    unfold pull
    rw [← h.vel_slice t hp.1, he.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := p.M.model)]
    generalize h.H (t,z) = m at *
    subst m
    rfl
  rw [(h.variation (0,v)).value_eq hu (i := i) hm]
  change (u i (t,z))ᴴ * (fderiv ℝ (u i) (t,z) (0,v) +
    h.pull i (0,v) (t,z) * u i (t,z)) = _
  rw [dv,dp,show u i (t,z) = f.u i z from hf.self_of_nhds]
  rfl

def BoundedArea (z v : V) (C : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, h.H (t,z) ∈ d.U i → ∀ g ∈ G.carrier,
    ‖gᴴ * d.F i (h.H (t,z)) ![h.vel (t,z) (1,0), h.vel (t,z) (0,v)] * g‖ ≤ C

theorem propagate (o : IsOpen W) (seg : ∀ z ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ h.Ω)
    (start : ∀ z ∈ W, h.H (0,z) = x z) (finish : ∀ z ∈ W, h.H (1,z) = y z)
    (f : d.ParamFrame W x) :
    ∃ g : d.ParamFrame W y, ∀ z ∈ W, ∀ v C, h.BoundedArea z v C →
      ∀ i, x z ∈ d.U i → ∀ j, y z ∈ d.U j →
        ‖g.coeff j z v - f.coeff i z v‖ ≤ C := by
  let u := h.equation.lift f.u
  have init (z) (hz : z ∈ W) : h.equation.InitialAt f.u z := by
    change (∀ i, h.H (0,z) ∈ d.U i → _) ∧
      ∀ i j, h.H (0,z) ∈ d.U i → h.H (0,z) ∈ d.U j →
        d.t i j (h.H (0,z)) * f.u j z = f.u i z
    rw [start z hz]
    exact ⟨fun i hi => ⟨f.group z hz i hi,f.smooth z hz i hi⟩,f.compat z hz⟩
  have lifts (z) (hz : z ∈ W) := Along.lift_parallel (e := h.equation) (f := f.u)
    (eventually_of_mem (o.mem_nhds hz) init) (seg z hz) zero_le_one
  have last (z) (hz : z ∈ W) : h.equation.ParallelAt u (1,z) :=
    ((lifts z hz).2 1 (right_mem_Icc.mpr zero_le_one)).self_of_nhds
  have mem (z) (hz : z ∈ W) (i) (hi : y z ∈ d.U i) : h.equation.H (1,z) ∈ d.U i :=
    show h.H (1,z) ∈ d.U i by rwa [finish z hz]
  let g : d.ParamFrame W y := {
    u := fun i z => u i (1,z)
    group := fun z hz i hi => ((last z hz).2.1 i (mem z hz i hi)).1
    smooth := fun z hz i hi => ((last z hz).2.1 i (mem z hz i hi)).2.1.comp z
      (show ContDiffAt ℝ ∞ (fun w : V => ((1 : ℝ),w)) z from
        contDiffAt_const.prodMk contDiffAt_id)
    compat := by
      intro z hz i j hi hj
      have l := (last z hz).2.2 i j (mem z hz i hi) (mem z hz j hj)
      rw [← finish z hz]
      exact l }
  refine ⟨g,?_⟩
  intro z hz v C hc i hi j hj
  have h0 := (lifts z hz).2 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := (lifts z hz).2 1 (right_mem_Icc.mpr zero_le_one)
  have m0 : h.H (0,z) ∈ d.U i := by rwa [start z hz]
  have hu : (fun w => u i (0,w)) =ᶠ[𝓝 z] f.u i := by
    have hc : ContinuousAt (fun y => ((0 : ℝ),y)) z :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [o.mem_nhds hz,hc.preimage_mem_nhds ((h.open_chart i).mem_nhds
      ⟨h0.self_of_nhds.1,m0⟩)] with w hw hm
    exact (lifts w hw).1 i hm.2
  have k := h.transport_bound (lifts z hz).2 (0,v) (C := C) hc
  rw [h.slice_coeff 0 v f (eventually_of_mem (o.mem_nhds hz) start) h0 i hi hu,
      h.slice_coeff 1 v g (eventually_of_mem (o.mem_nhds hz) finish) h1 j hj
        (EventuallyEq.refl _ _)] at k
  exact k

end Paths

namespace ParamFrame

theorem realize (o : IsOpen W) (sub : W ⊆ p.e.source) (f : d.ParamFrame W p.e) :
    ∃ g : d.Frame (p.e '' W), ∀ z ∈ W, ∀ i, p.e z ∈ d.U i → ∀ v : V,
      part g.form (p.e z) (p.push z v) = f.coeff i z v := by
  let u := fun i => f.u i ∘ p.e.symm
  have eq (z) (hz : z ∈ W) (i) : u i (p.e z) = f.u i z := by
    simp only [u,Function.comp_apply,p.e.left_inv (sub hz)]
  have su (i) (z) (hz : z ∈ W) (hi : p.e z ∈ d.U i) : C601.S (p.e z) (u i) := by
    intro a b
    let E := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    have sf : ContDiffAt ℝ ∞ (f.u i) (p.e.symm (p.e z)) := by
      rw [p.e.left_inv (sub hz)]
      exact f.smooth z hz i hi
    exact (E.contDiff.contDiffAt.comp _ sf).contMDiffAt.comp _
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds (p.e.map_source (sub hz))))
  let g : d.Frame (p.e '' W) := {
    u := u
    smooth := by
      rintro i a b _ ⟨hi,z,hz,rfl⟩
      exact (su i z hz hi a b).contMDiffWithinAt
    group := by
      rintro i _ ⟨hi,z,hz,rfl⟩
      rw [eq _ hz]
      exact f.group _ hz i hi
    compat := by
      rintro i j _ ⟨⟨hi,hj⟩,z,hz,rfl⟩
      rw [eq _ hz,eq _ hz]
      exact f.compat _ hz i j hi hj }
  refine ⟨g,?_⟩
  intro z hz i hi v
  have hd : diff (u i) (p.e z) (p.push z v) = fderiv ℝ (f.u i) z v := by
    ext a b
    let E := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    have he : E ∘ u i ∘ p.e =ᶠ[𝓝 z] E ∘ f.u i := by
      filter_upwards [o.mem_nhds hz] with y hy
      exact congrArg E (eq y hy i)
    have k := mfderiv_comp_apply z ((su i z hz hi).md a b)
      ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds (sub hz))).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at k
    refine k.symm.trans ?_
    change fderiv ℝ (E ∘ u i ∘ p.e) z v = E (fderiv ℝ (f.u i) z v)
    rw [he.fderiv_eq,fderiv_comp z E.differentiableAt ((f.smooth z hz i hi).differentiableAt
      (by simp)), E.fderiv]
    rfl
  rw [g.eval (p.e.isOpen_image_of_subset_source o sub) i _ ⟨hi,z,hz,rfl⟩,transform]
  change (u i (p.e z))ᴴ * part (d.A i) (p.e z) (p.push z v) * u i (p.e z) +
    (u i (p.e z))ᴴ * diff (u i) (p.e z) (p.push z v) = _
  rw [eq z hz i,hd,coeff,mul_add,add_comm,← mul_assoc]
  rfl

end ParamFrame

/-- Two successive path families, first from one base point to a varying
intermediate point, then to the point of the normal chart. -/
theorem twoLegFrame (o : IsOpen W) (sub : W ⊆ p.e.source)
    (h k : Paths d) {m : p.M} {i : d.I} (hi : m ∈ d.U i)
    (hs : ∀ z ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ h.Ω)
    (ks : ∀ z ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ k.Ω)
    (start : ∀ z ∈ W, h.H (0,z) = m)
    (join : ∀ z ∈ W, h.H (1,z) = k.H (0,z))
    (finish : ∀ z ∈ W, k.H (1,z) = p.e z) :
    ∃ g : d.Frame (p.e '' W), ∀ z ∈ W, ∀ v C D,
      h.BoundedArea z v C → k.BoundedArea z v D →
      ‖part g.form (p.e z) (p.push z v)‖ ≤ D + C := by
  obtain ⟨a,ha⟩ := h.propagate (y := fun z => k.H (0,z)) o hs start join
    (ParamFrame.constant i hi W)
  obtain ⟨b,hb⟩ := k.propagate (y := p.e) o ks (fun _ _ => rfl) finish a
  obtain ⟨g,hg⟩ := b.realize o sub
  refine ⟨g,?_⟩
  intro z hz v C D hc hd
  obtain ⟨j,hj⟩ := k.cover _ (ks z hz 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨l,hl⟩ := k.cover _ (ks z hz 1 (right_mem_Icc.mpr zero_le_one))
  rw [finish z hz] at hl
  have h₁ := ha z hz v C hc i hi j hj
  rw [ParamFrame.constant_coeff,sub_zero] at h₁
  rw [hg z hz l hl v]
  exact (norm_le_norm_sub_add _ (a.coeff j z v)).trans
    (add_le_add (hb z hz v D hd j hj l hl) h₁)

end IndexGeometry.GEO12.YM.Puncture.Data

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

lemma metric_diag_continuous {z : V} (hz : z ∈ p.e.source) (v : V) :
    ContinuousAt (fun q : V × V => p.metric q.1 q.2 q.2) (z,v) := by
  let x := p.e z
  let c := extChartAt p.M.model x
  let a := fun (i : Fin p.M.dim) (q : V × V) =>
    fderiv ℝ (c ∘ p.e) q.1 q.2 i
  let b := fun i j (q : V × V) => p.g.g (p.e q.1)
    (coordField x i (p.e q.1)) (coordField x j (p.e q.1))
  have se := p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)
  have sc : ContDiffAt ℝ ∞ (c ∘ p.e) z :=
    ((contMDiffAt_extChartAt (I := p.M.model) (x := x)).comp z se).contDiffAt
  have ca (i) : ContinuousAt (a i) (z,v) := by
    have l : ContinuousAt (fun q : V × V => fderiv ℝ (c ∘ p.e) q.1 q.2) (z,v) :=
      ((sc.continuousAt_fderiv (by simp)).comp (continuousAt_fst (p := (z,v)))).clm_apply continuousAt_snd
    exact (continuous_apply i).continuousAt.comp l
  have he : ContinuousAt (fun q : V × V => p.e q.1) (z,v) := se.continuousAt.comp continuousAt_fst
  have cb (i j) : ContinuousAt (b i j) (z,v) :=
    ((p.g.smooth _ (isOpen_extChartAt_source x) _ _
      (extend_smooth x (basis x i)) (extend_smooth x (basis x j))).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))).continuousAt.comp
        (f := fun q : V × V => p.e q.1) (x := (z,v)) he
  have hc : ContinuousAt (fun q => ∑ i, ∑ j, a i q * (a j q * b i j q)) (z,v) :=
    tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (ca i).mul ((ca j).mul (cb i j))
  apply hc.congr_of_eventuallyEq
  filter_upwards [he.preimage_mem_nhds ((isOpen_extChartAt_source (I := p.M.model) x).mem_nhds (mem_extChartAt_source x)),
    continuousAt_fst.preimage_mem_nhds (p.e.open_source.mem_nhds hz)] with q hq hq'
  have sm := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds
    (show q.1 ∈ p.e.source from hq'))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt p.M.model 𝓘(ℝ,Model p.M) c (p.e q.1) :=
    mdifferentiableAt_extChartAt (by simpa using
      (show p.e q.1 ∈ (extChartAt p.M.model x).source from hq))
  have k := mfderiv_comp_apply q.1 hd sm q.2
  rw [mfderiv_eq_fderiv] at k
  have span : ∑ i, a i q • coordField x i (p.e q.1) = p.push q.1 q.2 := by
    change fderiv ℝ (c ∘ p.e) q.1 q.2 = components x (p.e q.1) (p.push q.1 q.2) at k
    simp only [a,k]
    exact coframe_span (x := x) hq (p.push q.1 q.2)
  change p.metric q.1 q.2 q.2 = _
  rw [Patch.metric,← span]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [p.g.symm]

lemma metric_frame_bound (p : Patch) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : V, ‖z‖ ≤ p.R/2 → ∀ v : V,
    ∀ e : IndexGeometry.GEO12.Frame p.M (p.e z), orthonormal p.g (p.e z) e → ∀ i,
      |p.g.g (p.e z) (p.push z v) (e i)| ≤ K * ‖v‖ := by
  let S := closedBall (0 : V) (p.R/2) ×ˢ closedBall (0 : V) 1
  have compact : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun q : V × V => p.metric q.1 q.2 q.2) S := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply metric_diag_continuous
    rw [p.src]
    exact closedBall_subset_ball (half_lt_self p.pos) hq.1
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn hc
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _,?_⟩
  intro z hz v e he i
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have m : (z,w) ∈ S := ⟨by simpa using hz,by simp [hw]⟩
  let u := p.push z w
  have eq : p.metric z w w = ∑ j, p.g.g _ u (e j) ^ 2 := by
    change p.g.g _ u u = _
    conv_lhs => rhs; rw [expand_frame p.g he u]
    simp [sq]
  have l := (le_abs_self _).trans (show |p.metric z w w| ≤ C from hC (z,w) m)
  rw [eq] at l
  have b := Real.sqrt_le_sqrt ((component_le_sum
    (fun j => sq_nonneg (p.g.g _ u (e j))) i).trans l)
  rw [Real.sqrt_sq_eq_abs] at b
  have eqv : p.push z v = ‖v‖ • u := by
    simp only [u,w,map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]
  rw [eqv,map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

private lemma linear_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Mat n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖L a‖ ≤ K * ‖a‖ :=
  ⟨‖L.toContinuousLinearMap‖,norm_nonneg L.toContinuousLinearMap,L.toContinuousLinearMap.le_opNorm⟩

lemma lie_matrix_bound (G : StructureGroup n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ G.lie, ‖a‖ ≤ K * len G a := by
  let := lieCore G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := G.lie)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ G.lie)
  obtain ⟨K,hK,h⟩ := linear_bound G.lie.subtype
  exact ⟨K,hK,fun a ha => h ⟨a,ha⟩⟩

lemma controlled_curvature (d : Data p G) (i : d.I) {z : V} (hi : p.e z ∈ d.U i)
    (u v : V) {K : ℝ}
    (hk : ∀ w : V, ∀ e : IndexGeometry.GEO12.Frame p.M (p.e z),
      orthonormal p.g (p.e z) e → ∀ j,
      |p.g.g (p.e z) (p.push z w) (e j)| ≤ K * ‖w‖) :
    Controlled G (d.F i (p.e z) ![p.push z u,p.push z v])
      (32 * K^2 * ‖u‖ * ‖v‖ * d.magnitude (p.e z)) := by
  obtain ⟨e,he⟩ := frame_exists p.g (p.e z)
  let X := p.push z u
  let Y := p.push z v
  let B := arr (d.F i) (p.e z)
  have h := arr_bi G (d.opened i) (d.potential i) (d.lie i) (d.curv i) hi
  have hc (a b) : Controlled G (B (e a) (e b)) (2 * d.magnitude (p.e z)) := by
    rw [d.magnitude_eq _ _ hi]
    have hf : 0 ≤ size p.g (d.F i) G (p.e z) := Real.sqrt_nonneg _
    refine ⟨h.mem _ _,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    apply (curvature_component p.g G he (d.opened i) (d.potential i) (d.lie i)
      (d.curv i) hi a b).trans
    nlinarith
  let L : Tangent p.M (p.e z) →ₗ[ℝ] Mat n :=
    { toFun := fun w => B w Y
      map_add' := fun a b => h.la a b Y
      map_smul' := fun c a => h.ls c a Y }
  have eq : B X Y = ∑ a, p.g.g _ X (e a) •
      ∑ b, p.g.g _ Y (e b) • B (e a) (e b) := by
    change L X = _
    conv_lhs => rw [expand_frame p.g he X, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    congr 1
    change d.F i (p.e z) ![e a,Y] = _
    rw [← rightMap_apply]
    conv_lhs => rw [expand_frame p.g he Y, map_sum]
    simp only [map_smul,rightMap_apply,arr,B]
  have bnd := control_sum fun a =>
    (control_sum fun b => (hc a b).smul (hk v e he b)).smul (hk u e he a)
  change Controlled G (B X Y) _
  rw [eq]
  convert bnd using 1
  rw [Fintype.card_fin,p.dim]
  norm_num
  ring

/-- Uniform for all atlas charts and all choices of frame. -/
lemma coordinate_curvature_bound (d : Data p G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : V, ‖z‖ ≤ p.R/2 →
    ∀ i, p.e z ∈ d.U i → ∀ a ∈ G.carrier, ∀ u v : V,
    ‖aᴴ * d.F i (p.e z) ![p.push z u,p.push z v] * a‖ ≤
      K * ‖u‖ * ‖v‖ * d.magnitude (p.e z) := by
  obtain ⟨K,hK,h⟩ := metric_frame_bound p
  obtain ⟨L,hL,l⟩ := lie_matrix_bound G
  refine ⟨L * (32 * K^2),by positivity,?_⟩
  intro z hz i hi a ha u v
  have hc := d.controlled_curvature i hi u v (h z hz)
  have hw := l _ (conjugate_mem G hc.mem ha)
  unfold len at hw
  rw [G.invariant _ ha _ hc.mem _ hc.mem] at hw
  apply hw.trans
  exact (mul_le_mul_of_nonneg_left hc.le hL).trans_eq (by ring)

def coordPaths (d : Data p G) (Ω : Set (ℝ × V)) (o : IsOpen Ω)
    (γ : ℝ × V → V) (s : ContDiffOn ℝ ∞ γ Ω)
    (m : MapsTo γ Ω (ball 0 p.R \ {0})) : Paths d where
  H := p.e ∘ γ
  Ω := Ω
  opened := o
  smooth := p.smooth.comp (contMDiffOn_iff_contDiffOn.mpr s)
    (fun q hq => by rw [p.src]; exact (m hq).1)
  cover := by
    intro q hq
    apply mem_iUnion.mp
    rw [d.cover]
    exact ⟨γ q,m hq,rfl⟩

lemma coordPaths_vel (d : Data p G) {Ω : Set (ℝ × V)} (o : IsOpen Ω)
    {γ : ℝ × V → V} (s : ContDiffOn ℝ ∞ γ Ω)
    (m : MapsTo γ Ω (ball 0 p.R \ {0})) {q : ℝ × V} (hq : q ∈ Ω) (v : ℝ × V) :
    (d.coordPaths Ω o γ s m).vel q v = p.push (γ q) (fderiv ℝ γ q v) := by
  have hs : γ q ∈ p.e.source := by rw [p.src]; exact (m hq).1
  have eq := mfderiv_comp_apply q
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
    ((s.contDiffAt (o.mem_nhds hq)).contMDiffAt.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at eq
  exact eq

end IndexGeometry.GEO12.YM.Puncture.Data

end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

def zoomParameter (r : ℝ) : (ℝ × V) →L[ℝ] ℝ × V :=
  (ContinuousLinearMap.fst ℝ ℝ V).prod (r⁻¹ • ContinuousLinearMap.snd ℝ ℝ V)

def scaledPath (γ : ℝ × V → V) (r : ℝ) (q : ℝ × V) :=
  r • γ (zoomParameter r q)

lemma scaledPath_deriv {γ : ℝ × V → V} {r : ℝ} {q : ℝ × V}
    (s : ContDiffAt ℝ ∞ γ (zoomParameter r q)) (w : ℝ × V) :
    fderiv ℝ (scaledPath γ r) q w =
      r • fderiv ℝ γ (zoomParameter r q) (zoomParameter r w) := by
  have k := (((s.differentiableAt (by simp)).hasFDerivAt.comp q
    (zoomParameter r).hasFDerivAt).const_smul r).fderiv
  exact DFunLike.congr_fun k w

def SmallOnShell (d : Data p G) (r η : ℝ) :=
  ∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ 2*r → ∀ i, p.e z ∈ d.U i →
    r^2 * size p.g (d.F i) G (p.e z) < η

/-- A fixed smooth path family on a compact part of the unit shell has a
uniform estimate after rescaling. The open set Ω may extend off the shell. -/
lemma scaled_area (d : Data p G) {S : Set (ℝ × V)} (hc : IsCompact S)
    {γ : ℝ × V → V} (hs : ∀ q ∈ S, ContDiffAt ℝ ∞ γ q)
    (hn : ∀ q ∈ S, 1/2 ≤ ‖γ q‖ ∧ ‖γ q‖ ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ p.R/4 → ∀ η, d.SmallOnShell r η →
      ∀ {Ω : Set (ℝ × V)} (o : IsOpen Ω)
        (sm : ContDiffOn ℝ ∞ (scaledPath γ r) Ω)
        (m : MapsTo (scaledPath γ r) Ω (ball 0 p.R \ {0})),
      ∀ z, (∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ Ω ∧ zoomParameter r (t,z) ∈ S) →
      ∀ v : V, (d.coordPaths Ω o _ sm m).BoundedArea z v (K * η * ‖v‖ / r) := by
  obtain ⟨B,hB,h⟩ := d.coordinate_curvature_bound
  have ct : ContinuousOn (fderiv ℝ γ) S := fun q hq =>
    ((hs q hq).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨L,hl⟩ := hc.exists_bound_of_continuousOn ct
  refine ⟨B * L^2,by positivity,?_⟩
  intro r hr hr' η he Ω o sm m z hz v t ht i hi g hg
  obtain ⟨ho,hq⟩ := hz t ht
  let x := scaledPath γ r (t,z)
  change p.e x ∈ d.U i at hi
  have hx : ‖x‖ = r * ‖γ (zoomParameter r (t,z))‖ := by
    rw [show x = r • _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  obtain ⟨h1,h2⟩ := hn _ hq
  have h3 : r/2 ≤ ‖x‖ := by rw [hx]; nlinarith
  have h4 : ‖x‖ ≤ 2*r := by rw [hx]; nlinarith
  have h5 : ‖x‖ ≤ p.R/2 := by linarith
  have h6 : r^2 * d.magnitude (p.e x) < η := by
    rw [d.magnitude_eq i _ hi]
    exact he _ h3 h4 i hi
  have hf : 0 ≤ d.magnitude (p.e x) := by
    rw [d.magnitude_eq i _ hi]
    exact Real.sqrt_nonneg _
  have hL := (norm_nonneg _).trans (hl _ hq)
  have db (w : ℝ × V) : ‖fderiv ℝ (scaledPath γ r) (t,z) w‖ ≤
      r * (L * ‖zoomParameter r w‖) := by
    rw [scaledPath_deriv (hs _ hq),norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (hl _ hq) _) hr.le
  have dt : ‖fderiv ℝ (scaledPath γ r) (t,z) (1,0)‖ ≤ r * L := by
    simpa [zoomParameter,Prod.norm_def] using db (1,0)
  have dv : ‖fderiv ℝ (scaledPath γ r) (t,z) (0,v)‖ ≤ L * ‖v‖ := by
    apply (db _).trans
    change r * (L * ‖((0 : ℝ), r⁻¹ • v)‖) ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact le_of_eq (by field_simp)
  rw [d.coordPaths_vel o sm m ho,d.coordPaths_vel o sm m ho]
  apply (h x h5 i hi g hg _ _).trans
  apply (le_div_iff₀ hr).mpr
  calc
    _ ≤ B * (r*L) * (L*‖v‖) * d.magnitude (p.e x) * r := by gcongr
    _ = B * L^2 * (r^2 * d.magnitude (p.e x)) * ‖v‖ := by ring
    _ ≤ _ := by gcongr
end IndexGeometry.GEO12.YM.Puncture.Data

end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
namespace Cap

def direction (x : V) := ‖x‖⁻¹ • x
def segment (a : V) (q : ℝ × V) := (1-q.1) • a + q.1 • direction q.2
def arc (a : V) (q : ℝ × V) := direction (segment a q)
def ray (q : ℝ × V) := (1-q.1) • direction q.2 + q.1 • q.2

lemma norm_direction {x : V} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma direction_scale {c : ℝ} (hc : 0 < c) (x : V) :
    direction (c • x) = direction x := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hc.ne',mul_one,direction]

lemma smooth_direction {x : V} (hx : x ≠ 0) : ContDiffAt ℝ ∞ direction x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

def cone (a : V) (R : ℝ) := {z : V | z ≠ 0 ∧ ‖z‖ < R ∧ 1 < ‖a + direction z‖}
def shell (a : V) := {q : ℝ × V | q.1 ∈ Icc (0 : ℝ) 1 ∧ 1/2 ≤ ‖q.2‖ ∧
  ‖q.2‖ ≤ 1 ∧ ‖q.2‖ ≤ ‖‖q.2‖ • a + q.2‖}

lemma open_cone (a : V) (R : ℝ) : IsOpen (cone a R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (isOpen_ne.mem_nhds hz.1) (inter_mem
    (continuousAt_id.norm.eventually (gt_mem_nhds hz.2.1))
    ((continuousAt_const.add (smooth_direction hz.1).continuousAt).norm.eventually
      (lt_mem_nhds hz.2.2)))

lemma compact_shell (a : V) : IsCompact (shell a) := by
  have c : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  refine c.of_isClosed_subset ?_ (fun q hq => ⟨hq.1,by simpa using hq.2.2.1⟩)
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.norm).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter
    (isClosed_le continuous_snd.norm ((continuous_snd.norm.smul
      (continuous_const (y := a))).add continuous_snd).norm)))

lemma shell_direction {a : V} {q : ℝ × V} (h : q ∈ shell a) :
    q.2 ≠ 0 ∧ 1 ≤ ‖a + direction q.2‖ := by
  have h0 : 0 < ‖q.2‖ := lt_of_lt_of_le (by norm_num) h.2.1
  refine ⟨norm_pos_iff.mp h0,?_⟩
  apply le_of_mul_le_mul_left _ h0
  rw [mul_one,← Real.norm_of_nonneg h0.le,← norm_smul,smul_add,direction,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (norm_pos_iff.mp h0))]
  simpa using h.2.2.2

lemma segment_ne {a : V} (ha : ‖a‖ = 1) {q : ℝ × V} (ht : q.1 ∈ Icc (0 : ℝ) 1)
    (hx : q.2 ≠ 0) (hn : 1 ≤ ‖a + direction q.2‖) : segment a q ≠ 0 := by
  intro h
  have k := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_smul,norm_smul,ha,norm_direction hx,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1] at k
  have eq : 1-q.1 = q.1 := by linarith
  unfold segment at h
  rw [eq,← smul_add] at h
  have e := (smul_eq_zero.mp h).resolve_left (by linarith)
  rw [e,norm_zero] at hn
  norm_num at hn

lemma smooth_arc {a : V} {q : ℝ × V} (hx : q.2 ≠ 0) (h : segment a q ≠ 0) :
    ContDiffAt ℝ ∞ (arc a) q :=
  (smooth_direction h).comp q (((contDiffAt_const.sub contDiffAt_fst).smul
    contDiffAt_const).add (contDiffAt_fst.smul ((smooth_direction hx).comp q contDiffAt_snd)))

lemma smooth_ray {q : ℝ × V} (hx : q.2 ≠ 0) : ContDiffAt ℝ ∞ ray q :=
  ((contDiffAt_const.sub contDiffAt_fst).smul ((smooth_direction hx).comp q contDiffAt_snd)).add
    (contDiffAt_fst.smul contDiffAt_snd)

lemma norm_ray {q : ℝ × V} (ht : q.1 ∈ Icc (0 : ℝ) 1) (hx : q.2 ≠ 0) :
    ‖ray q‖ = 1-q.1 + q.1 * ‖q.2‖ := by
  have h0 := norm_pos_iff.mpr hx
  rw [ray,direction,smul_smul,← add_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by positivity)) ht.1),
    add_mul,mul_assoc,inv_mul_cancel₀ h0.ne',mul_one]

lemma in_shell {a z : V} {R r t : ℝ} (hr : 0 < r) (hz : z ∈ cone a R)
    (lo : r/2 ≤ ‖z‖) (hi : ‖z‖ ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    zoomParameter r (t,z) ∈ shell a := by
  let w := r⁻¹ • z
  have hw : ‖w‖ = ‖z‖ / r := by
    simp [w,norm_smul,abs_of_pos hr,div_eq_inv_mul]
  have hb : 1/2 ≤ ‖w‖ := by rw [hw,le_div_iff₀ hr]; linarith
  refine ⟨ht,hb,show ‖w‖ ≤ 1 by rw [hw,div_le_iff₀ hr]; linarith,?_⟩
  change ‖w‖ ≤ ‖‖w‖ • a + w‖
  have hn : 1 ≤ ‖a + direction w‖ := by
    rw [direction_scale (inv_pos.mpr hr)]
    exact hz.2.2.le
  have he : ‖w‖ • (a + direction w) = ‖w‖ • a + w := by
    rw [smul_add,direction,smul_inv_smul₀ (by linarith)]
  rw [← he,norm_smul ‖w‖ (a + direction w),Real.norm_eq_abs,abs_norm]
  exact le_mul_of_one_le_right (norm_nonneg _) hn

private lemma path_domain (p : Patch) (r : ℝ) (γ : ℝ × V → V) (U : Set (ℝ × V))
    (o : IsOpen U) (s : ∀ q ∈ U, ContDiffAt ℝ ∞ γ q) :
    ∃ Ω : Set (ℝ × V), IsOpen Ω ∧ ContDiffOn ℝ ∞ (scaledPath γ r) Ω ∧
      MapsTo (scaledPath γ r) Ω (ball 0 p.R \ {0}) ∧
      ∀ q, zoomParameter r q ∈ U → scaledPath γ r q ∈ ball 0 p.R \ {0} → q ∈ Ω := by
  let T := (zoomParameter r) ⁻¹' U
  have k : ContDiffOn ℝ ∞ (scaledPath γ r) T := fun q hq =>
    ((contDiffAt_const (c := r)).smul ((s _ hq).comp q (zoomParameter r).contDiff.contDiffAt)).contDiffWithinAt
  exact ⟨T ∩ scaledPath γ r ⁻¹' (ball 0 p.R \ {0}),
    k.continuousOn.isOpen_inter_preimage (o.preimage (zoomParameter r).continuous)
      (isOpen_ball.sdiff isClosed_singleton),k.mono inter_subset_left,fun _ h => h.2,
      fun _ h1 h2 => ⟨h1,h2⟩⟩

lemma arc_shell {a : V} (ha : ‖a‖ = 1) {q : ℝ × V} (hq : q ∈ shell a) :
    ContDiffAt ℝ ∞ (arc a) q ∧ 1/2 ≤ ‖arc a q‖ ∧ ‖arc a q‖ ≤ 2 := by
  obtain ⟨hx,hn⟩ := shell_direction hq
  have k := segment_ne ha hq.1 hx hn
  refine ⟨smooth_arc hx k,?_⟩
  rw [arc,norm_direction k]
  norm_num

lemma ray_shell {a : V} {q : ℝ × V} (hq : q ∈ shell a) :
    ContDiffAt ℝ ∞ ray q ∧ 1/2 ≤ ‖ray q‖ ∧ ‖ray q‖ ≤ 2 := by
  have hx := (shell_direction hq).1
  refine ⟨smooth_ray hx,?_⟩
  rw [norm_ray hq.1 hx]
  constructor <;> nlinarith [hq.1.1,hq.1.2,hq.2.1,hq.2.2.1]

lemma scaled_norm (γ : ℝ × V → V) {r : ℝ} (hr : 0 < r) (q : ℝ × V) :
    ‖scaledPath γ r q‖ = r * ‖γ (zoomParameter r q)‖ := by
  rw [scaledPath,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

private lemma norm_in {x : V} {r : ℝ} (h : 0 < ‖x‖) (k : ‖x‖ < r) :
    x ∈ ball 0 r \ {0} := ⟨by simpa using k,norm_pos_iff.mp h⟩

lemma arc_domain (p : Patch) {a : V} (ha : ‖a‖ = 1) {R r : ℝ} (hr : 0 < r)
    (hp : r < p.R) :
    ∃ Ω : Set (ℝ × V), IsOpen Ω ∧ ContDiffOn ℝ ∞ (scaledPath (arc a) r) Ω ∧
      MapsTo (scaledPath (arc a) r) Ω (ball 0 p.R \ {0}) ∧
      ∀ z ∈ cone a R, ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ Ω := by
  let U := {q : ℝ × V | q.2 ≠ 0 ∧ segment a q ≠ 0}
  have o : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hc : ContinuousAt (segment a) q :=
      ((continuousAt_const.sub continuousAt_fst).smul continuousAt_const).add
        (continuousAt_fst.smul ((smooth_direction hq.1).continuousAt.comp continuousAt_snd))
    exact inter_mem (continuousAt_snd.preimage_mem_nhds (isOpen_ne.mem_nhds hq.1))
      (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))
  obtain ⟨Ω,w,s,m,h⟩ := path_domain p r (arc a) U o fun _ h => smooth_arc h.1 h.2
  refine ⟨Ω,w,s,m,?_⟩
  intro z hz t ht
  have hx : r⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hz.1
  have hn : 1 ≤ ‖a + direction (r⁻¹ • z)‖ := by
    rw [direction_scale (inv_pos.mpr hr)]
    exact hz.2.2.le
  have k : segment a (zoomParameter r (t,z)) ≠ 0 := segment_ne ha ht hx hn
  apply h (t,z) ⟨hx,k⟩
  have eq : ‖scaledPath (arc a) r (t,z)‖ = r := by
    rw [scaled_norm _ hr,arc,norm_direction k,mul_one]
  exact norm_in (eq.symm ▸ hr) (eq.symm ▸ hp)

lemma ray_domain (p : Patch) {a : V} {R r : ℝ} (hr : 0 < r)
    (hp : r < p.R) (hR : R ≤ p.R) :
    ∃ Ω : Set (ℝ × V), IsOpen Ω ∧ ContDiffOn ℝ ∞ (scaledPath ray r) Ω ∧
      MapsTo (scaledPath ray r) Ω (ball 0 p.R \ {0}) ∧
      ∀ z ∈ cone a R, ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ Ω := by
  obtain ⟨Ω,w,s,m,h⟩ := path_domain p r ray {q | q.2 ≠ 0}
    (isOpen_ne.preimage continuous_snd) fun _ h => smooth_ray h
  refine ⟨Ω,w,s,m,?_⟩
  intro z hz t ht
  have hx : r⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hz.1
  apply h _ hx
  have eq : ‖scaledPath ray r (t,z)‖ = (1-t)*r + t*‖z‖ := by
    rw [scaled_norm _ hr,norm_ray (q := zoomParameter r (t,z)) ht hx]
    change r * (1-t + t * ‖r⁻¹ • z‖) = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    field_simp
  have hc := convex_Ioo (𝕜 := ℝ) (0 : ℝ) p.R
    (show r ∈ Ioo 0 p.R from ⟨hr,hp⟩)
    (show ‖z‖ ∈ Ioo 0 p.R from ⟨norm_pos_iff.mpr hz.1,hz.2.1.trans_le hR⟩)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul,← eq] at hc
  exact norm_in hc.1 hc.2

lemma ray_scaled {r : ℝ} (hr : 0 < r) (t : ℝ) (z : V) :
    scaledPath ray r (t,z) = (1-t) • (r • direction z) + t • z := by
  change r • ((1-t) • direction (r⁻¹ • z) + t • r⁻¹ • z) = _
  rw [direction_scale (inv_pos.mpr hr),smul_add,smul_comm r (1-t),smul_comm r t,
    smul_inv_smul₀ hr.ne']

lemma arc_scaled {a : V} {r : ℝ} (hr : 0 < r) (t : ℝ) (z : V) :
    scaledPath (arc a) r (t,z) = r • direction ((1-t) • a + t • direction z) := by
  change r • direction ((1-t) • a + t • direction (r⁻¹ • z)) = _
  rw [direction_scale (inv_pos.mpr hr)]

private lemma radial_deriv {f : ℝ × V → V} {z : V} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t,z)) :
    HasDerivAt (fun s : ℝ => f (t,s • z)) (fderiv ℝ f (t,z) (0,z)) 1 := by
  have hd : HasDerivAt (fun s : ℝ => (t,s • z)) ((0 : ℝ),z) 1 := by
    simpa only [one_smul] using
      (hasDerivAt_const (1 : ℝ) t).prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const z)
  have k : HasFDerivAt f (fderiv ℝ f (t,z)) (t,(1 : ℝ) • z) := by
    rw [one_smul]
    exact hf.hasFDerivAt
  exact k.comp_hasDerivAt (f := fun s : ℝ => (t,s • z)) 1 hd

private lemma arc_zero {a : V} {r : ℝ} (hr : 0 < r) {Ω : Set (ℝ × V)} (o : IsOpen Ω)
    (sm : ContDiffOn ℝ ∞ (scaledPath (arc a) r) Ω)
    (m : MapsTo (scaledPath (arc a) r) Ω (ball 0 p.R \ {0}))
    (d : Data p G) (z : V) (h : ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ Ω) :
    (d.coordPaths Ω o _ sm m).BoundedArea z z 0 := by
  intro t ht i hi g hg
  have k := radial_deriv ((sm.contDiffAt (o.mem_nhds (h t ht))).differentiableAt (by simp))
  have he : (fun s : ℝ => scaledPath (arc a) r (t,s • z)) =ᶠ[𝓝 1]
      fun _ => scaledPath (arc a) r (t,z) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with s hs
    rw [arc_scaled hr,arc_scaled hr,direction_scale hs]
  have eq := k.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  rw [d.coordPaths_vel o sm m (h _ ht),d.coordPaths_vel o sm m (h _ ht),eq,
    map_zero,← rightMap_apply,map_zero,mul_zero,zero_mul,norm_zero]

private lemma ray_zero {r : ℝ} (hr : 0 < r) {Ω : Set (ℝ × V)} (o : IsOpen Ω)
    (sm : ContDiffOn ℝ ∞ (scaledPath ray r) Ω)
    (m : MapsTo (scaledPath ray r) Ω (ball 0 p.R \ {0}))
    (d : Data p G) (z : V) (h : ∀ t ∈ Icc (0 : ℝ) 1, (t,z) ∈ Ω) :
    (d.coordPaths Ω o _ sm m).BoundedArea z z 0 := by
  intro t ht i hi g hg
  have df := (sm.contDiffAt (o.mem_nhds (h t ht))).differentiableAt (by simp)
  have eq : fderiv ℝ (scaledPath ray r) (t,z) (0,z) = t • z := by
    apply (radial_deriv df).unique
    have hd : HasDerivAt (fun s : ℝ => (1-t) • (r • direction z) + t • (s • z)) (t • z) 1 := by
      simpa only [one_smul,Pi.smul_apply] using! (((hasDerivAt_id' (1 : ℝ)).smul_const z).const_smul t).const_add
        ((1-t) • (r • direction z))
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds zero_lt_one] with s hs
    rw [ray_scaled hr,direction_scale hs]
  have dt : fderiv ℝ (scaledPath ray r) (t,z) (1,0) = (1-r*‖z‖⁻¹) • z := by
    apply (Along.time_deriv df).unique
    have hd := (((hasDerivAt_id' t).const_sub 1).smul_const (r • direction z)).add
      ((hasDerivAt_id' t).smul_const z)
    rw [show (1-r*‖z‖⁻¹) • z = (-1 : ℝ) • (r • direction z) + (1 : ℝ) • z by
      rw [direction,smul_smul r,neg_smul,one_smul,sub_smul,one_smul,sub_eq_neg_add]]
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ray_scaled hr s z)
  rw [d.coordPaths_vel o sm m (h _ ht),d.coordPaths_vel o sm m (h _ ht),eq,dt,
    map_smul,map_smul,firstMap_smul,← rightMap_apply,map_smul,rightMap_apply]
  let x := p.e (scaledPath ray r (t,z))
  let w := p.push (scaledPath ray r (t,z)) z
  have hz : d.F i x ![w,w] = 0 := (d.F i x).map_eq_zero_of_eq _ (by rfl)
    (show (0 : Fin 2) ≠ 1 by decide)
  change ‖gᴴ * (_ • (t • d.F i x ![w,w])) * g‖ ≤ 0
  rw [hz,smul_zero,smul_zero,mul_zero,zero_mul,norm_zero]

lemma cone_sub {R : ℝ} (hp : R ≤ p.R) (a : V) : cone a R ⊆ p.e.source := by
  rw [p.src]
  exact fun z hz => mem_ball_zero_iff.mpr (hz.2.1.trans_le hp)

/-- Radial gauges on a cap of angular radius strictly larger than π/2.
The estimate holds for arbitrary coordinate directions. -/
theorem frame (d : Data p G) (a : V) (ha : ‖a‖ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, R ≤ p.R → ∀ r : ℝ, 0 < r → r ≤ p.R/4 →
      ∀ η, d.SmallOnShell r η →
      ∃ f : d.Frame (p.e '' cone a R),
        (∀ z ∈ cone a R, part f.form (p.e z) (p.push z z) = 0) ∧
        ∀ z ∈ cone a R, r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v : V,
          ‖part f.form (p.e z) (p.push z v)‖ ≤ K * η * ‖v‖ / r := by
  obtain ⟨C,hC,hc⟩ := d.scaled_area (compact_shell a) (γ := arc a)
    (fun _ h => (arc_shell ha h).1) (fun _ h => (arc_shell ha h).2)
  obtain ⟨D,hD,hd⟩ := d.scaled_area (compact_shell a) (γ := ray)
    (fun _ h => (ray_shell h).1) (fun _ h => (ray_shell h).2)
  refine ⟨D+C,add_nonneg hD hC,?_⟩
  intro R hR r hr hsmall η hη
  have hp : r < p.R := by linarith [p.pos]
  obtain ⟨U,o,s,m,h⟩ := arc_domain p ha (R := R) hr hp
  obtain ⟨W,w,l,n,k⟩ := ray_domain p (a := a) hr hp hR
  let H := d.coordPaths U o _ s m
  let T := d.coordPaths W w _ l n
  have norm : ‖r • a‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,ha,mul_one]
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show p.e (r • a) ∈ ⋃ i, d.U i from by
    rw [d.cover]
    exact ⟨_,norm_in (by rw [norm]; exact hr) (by rw [norm]; exact hp),rfl⟩)
  have start (z : V) (_ : z ∈ cone a R) : H.H (0,z) = p.e (r • a) := by
    change p.e (scaledPath (arc a) r (0,z)) = _
    rw [arc_scaled hr,sub_zero,one_smul,zero_smul,add_zero,direction,ha,inv_one,one_smul]
  have join (z : V) (hz : z ∈ cone a R) : H.H (1,z) = T.H (0,z) := by
    change p.e (scaledPath (arc a) r (1,z)) = p.e (scaledPath ray r (0,z))
    rw [arc_scaled hr,ray_scaled hr,sub_self,zero_smul,zero_add,one_smul,sub_zero,
      one_smul,zero_smul,add_zero]
    have eq : direction (direction z) = direction z := by
      change ‖direction z‖⁻¹ • direction z = direction z
      rw [norm_direction hz.1,inv_one,one_smul]
    rw [eq]
  have finish (z : V) (_ : z ∈ cone a R) : T.H (1,z) = p.e z := by
    change p.e (scaledPath ray r (1,z)) = _
    rw [ray_scaled hr,sub_self,zero_smul,zero_add,one_smul]
  obtain ⟨f,hf⟩ := twoLegFrame (open_cone a R) (cone_sub hR a) H T hi h k start join finish
  refine ⟨f,?_,?_⟩
  · intro z hz
    exact norm_le_zero_iff.mp ((hf z hz z 0 0 (arc_zero hr o s m d z (h _ hz))
      (ray_zero hr w l n d z (k _ hz))).trans_eq (add_zero _))
  intro z hz lo up v
  have hs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := in_shell hr hz lo up ht
  have b₁ := hc r hr hsmall η hη o s m z (fun t ht => ⟨h z hz t ht,hs ht⟩) v
  have b₂ := hd r hr hsmall η hη w l n z (fun t ht => ⟨k z hz t ht,hs ht⟩) v
  exact (hf z hz v _ _ b₁ b₂).trans_eq (by ring)

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data

end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}

def band (a : V) (R : ℝ) := cone a R ∩ cone (-a) R

lemma cone_iff (ha : ‖a‖ = 1) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    x ∈ cone a R ↔ -‖x‖ < 2 * ⟪a,x⟫_ℝ := by
  have h0 := norm_pos_iff.mpr hx
  have k := norm_add_sq_real a (direction x)
  rw [ha,norm_direction hx,show ⟪a,direction x⟫_ℝ = ‖x‖⁻¹ * ⟪a,x⟫_ℝ from
    real_inner_smul_right _ _ _] at k
  have l : 1 < ‖a + direction x‖ ↔ -1 < 2 * (‖x‖⁻¹ * ⟪a,x⟫_ℝ) := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (a + direction x)]
  simp only [cone,mem_ofPred_eq,hx,ne_eq,not_false_eq_true,hR,true_and,l]
  rw [← mul_lt_mul_iff_right₀ h0,mul_left_comm ‖x‖ 2,← mul_assoc ‖x‖,mul_inv_cancel₀ h0.ne',
    one_mul,mul_neg_one]

lemma band_iff (ha : ‖a‖ = 1) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    x ∈ band a R ↔ |2 * ⟪a,x⟫_ℝ| < ‖x‖ := by
  rw [band,mem_inter_iff,cone_iff ha hx hR,cone_iff ((norm_neg _).trans ha) hx hR,
    inner_neg_left,mul_neg,neg_lt_neg_iff,abs_lt]

lemma perpendicular (a x y : V) (hr : 0 < r) :
    ∃ w : V, ‖w‖ = r ∧ ⟪a,w⟫_ℝ = 0 ∧ ⟪x,w⟫_ℝ = 0 ∧ ⟪y,w⟫_ℝ = 0 := by
  classical
  let E := Submodule.span ℝ ({a,x,y} : Set V)
  have he : Eᗮ ≠ ⊥ := by
    rw [Ne,Submodule.orthogonal_eq_bot_iff]
    intro h
    have k : Module.finrank ℝ E ≤ 3 := by
      apply (finrank_span_le_card (R := ℝ) ({a,x,y} : Set V)).trans
      simp only [Set.toFinset_insert,Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) _)
    rw [h] at k
    simp [V] at k
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have h (v : V) (hv : v ∈ ({a,x,y} : Set V)) : ⟪v,r • direction b⟫_ℝ = 0 := by
    rw [direction,real_inner_smul_right,real_inner_smul_right,
      (E.mem_orthogonal _).mp hb _ (Submodule.subset_span hv),mul_zero,mul_zero]
  exact ⟨r • direction b,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_direction hb0,mul_one],
    h _ (by simp), h _ (by simp),h _ (by simp)⟩

lemma chord (ha : ‖a‖ = 1) (hx : x ∈ band a R)
    (hy : ‖y‖ = ‖x‖) (hay : ⟪a,y⟫_ℝ = 0) (hxy : ⟪x,y⟫_ℝ = 0) :
    ∀ w ∈ _root_.segment ℝ x y, w ∈ band a R ∧ ‖x‖/2 ≤ ‖w‖ ∧ ‖w‖ ≤ ‖x‖ := by
  rintro _ ⟨s,t,hs,ht,he,rfl⟩
  have hp := norm_pos_iff.mpr hx.1.1
  have k := norm_add_sq_real (s • x) (t • y)
  rw [norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,hxy,hy,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht] at k
  have b : ‖s • x + t • y‖ ≤ ‖x‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,hy,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,
      abs_of_nonneg ht,← add_mul,he,one_mul]
  have ht' : s*‖x‖ + t*‖x‖ = ‖x‖ := by rw [← add_mul,he,one_mul]
  have low : ‖x‖/2 ≤ ‖s • x + t • y‖ := by
    have hh := congrArg (fun b : ℝ => b^2) ht'
    nlinarith [sq_nonneg (s*‖x‖-t*‖x‖),norm_nonneg (s • x + t • y)]
  have pos := (half_pos hp).trans_le low
  refine ⟨(band_iff ha (norm_pos_iff.mp pos) (b.trans_lt hx.1.2.1)).mpr ?_,low,b⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hay,mul_zero,add_zero,
    mul_left_comm,abs_mul,abs_of_nonneg hs]
  rcases hs.eq_or_lt with h|h
  · simpa only [← h,zero_mul] using pos
  apply (mul_lt_mul_of_pos_left ((band_iff ha hx.1.1 hx.1.2.1).mp hx) h).trans_le
  nlinarith [sq_nonneg (t*‖x‖)]

lemma scale (hx : x ∈ band a R) {t : ℝ} (ht : t ∈ Ioo 0 (R/‖x‖)) :
    t • x ∈ band a R := by
  have hn := smul_ne_zero ht.1.ne' hx.1.1
  have hl : ‖t • x‖ < R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hx.1.1)).mp ht.2
  exact ⟨⟨hn,hl,by rw [direction_scale ht.1]; exact hx.1.2.2⟩,
    hn,hl,by rw [direction_scale ht.1]; exact hx.2.2.2⟩

lemma one_mem (hx : x ∈ band a R) : (1 : ℝ) ∈ Ioo 0 (R/‖x‖) :=
  ⟨one_pos,(lt_div_iff₀ (norm_pos_iff.mpr hx.1.1)).mpr (by rw [one_mul]; exact hx.1.2.1)⟩

lemma connected (ha : ‖a‖ = 1) : IsPreconnected (band a R) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let t := ‖x‖/‖y‖
  have py := norm_pos_iff.mpr hy.1.1
  have px := norm_pos_iff.mpr hx.1.1
  have ht : t ∈ Ioo 0 (R/‖y‖) :=
    ⟨div_pos px py,div_lt_div_of_pos_right hx.1.2.1 py⟩
  have hn : ‖t • y‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,div_mul_cancel₀ _ py.ne']
  obtain ⟨w,hw,ha',hx',hy'⟩ := perpendicular a x (t • y) px
  let S := _root_.segment ℝ x w
  let T := _root_.segment ℝ (t • y) w
  let U := (fun s : ℝ => s • y) '' Ioo 0 (R/‖y‖)
  have hu : IsPreconnected U := isPreconnected_Ioo.image _ (by fun_prop)
  refine ⟨(S ∪ T) ∪ U,union_subset (union_subset (fun z hz =>
    (chord ha hx hw ha' hx' z hz).1) (fun z hz =>
    (chord ha (scale hy ht) (hw.trans hn.symm) ha' hy' z hz).1)) ?_,
    Or.inl (Or.inl (left_mem_segment ..)),Or.inr ⟨1,one_mem hy,one_smul _ _⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact scale hy hs
  exact IsPreconnected.union (t • y) (Or.inr (left_mem_segment ..)) ⟨t,ht,rfl⟩
    (IsPreconnected.union w (right_mem_segment ..) (right_mem_segment ..)
      (convex_segment ..).isPreconnected (convex_segment ..).isPreconnected) hu

lemma oscillation (ha : ‖a‖ = 1) (hr : 0 < r) (hrR : r < R)
    {T : V → Mat n} (sm : ∀ z ∈ band a R, DifferentiableAt ℝ T z)
    (rad : ∀ z ∈ band a R, fderiv ℝ T z z = 0)
    {C : ℝ} (hc : 0 ≤ C)
    (bd : ∀ z ∈ band a R, r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ‖fderiv ℝ T z‖ ≤ C/r)
    (hx : x ∈ band a R) (hy : y ∈ band a R) (ny : ‖y‖ = r) :
    ‖T x - T y‖ ≤ 4*C := by
  let t := r/‖x‖
  have px := norm_pos_iff.mpr hx.1.1
  have ht : t ∈ Ioo 0 (R/‖x‖) := ⟨div_pos hr px,div_lt_div_of_pos_right hrR px⟩
  have hn : ‖t • x‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,div_mul_cancel₀ _ px.ne']
  have hd (s) (hs : s ∈ Ioo 0 (R/‖x‖)) :
      HasDerivAt (fun u : ℝ => T (u • x)) 0 s := by
    have k := rad _ (scale hx hs)
    rw [map_smul,smul_eq_zero] at k
    have h := (sm _ (scale hx hs)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).smul_const x)
    rw [one_smul,k.resolve_left hs.1.ne'] at h
    exact h
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (one_mem hx) ht
  simp only [one_smul] at eq
  rw [eq]
  obtain ⟨w,hw,ha',hx',hy'⟩ := perpendicular a (t • x) y hr
  have side (z) (hz : z ∈ band a R) (nz : ‖z‖ = r) (hzw : ⟪z,w⟫_ℝ = 0) :
      ‖T z - T w‖ ≤ 2*C := by
    have h := chord ha hz (hw.trans nz.symm) ha' hzw
    rw [nz] at h
    apply (Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => sm u (h u hu).1) (fun u hu => bd u (h u hu).1 (h u hu).2.1
      (h u hu).2.2) (convex_segment ..) (right_mem_segment ..) (left_mem_segment ..)).trans
    apply (mul_le_mul_of_nonneg_left (norm_sub_le z w) (div_nonneg hc hr.le)).trans
    rw [nz,hw]
    exact le_of_eq (by field_simp; ring)
  have k := side y hy ny hy'
  rw [norm_sub_rev] at k
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T w) _).trans
    ((add_le_add (side _ (scale hx ht) hn hx') k).trans_eq (by ring))

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}
open C601
lemma chart_smooth {q : V} (hq : q ∈ p.e.source) {f : p.M → Mat n} (hf : S (p.e q) f) :
    ContDiffAt ℝ ∞ (f ∘ p.e) q := by
  let L : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have k : ContDiffAt ℝ ∞ (fun y i j => f (p.e y) i j) q :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((hf i j).comp q (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hq))).contDiffAt
  exact L.contDiff.contDiffAt.comp q k

lemma chart_diff {q : V} (hq : q ∈ p.e.source) {f : p.M → Mat n} (hf : S (p.e q) f) (v : V) :
    fderiv ℝ (f ∘ p.e) q v = diff f (p.e q) (p.push q v) := by
  ext i j
  let E := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have hd := (chart_smooth (p := p) hq hf).differentiableAt (by simp)
  have e := mfderiv_comp_apply q (hf.md i j)
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at e
  have k : fderiv ℝ (E ∘ f ∘ p.e) q v = E (fderiv ℝ (f ∘ p.e) q v) := by
    rw [fderiv_comp q E.differentiableAt hd,E.fderiv]
    rfl
  exact k.symm.trans e

variable {d : Data p G} {M K L η : ℝ}
lemma prod_rule {f g : V → Mat n} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (v : V) :
    fderiv ℝ (fun y => f y * g y) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [fderiv_fun_mul' (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),add_comm]
  rfl

def Bound {U : Set V} (f : d.Frame (p.e '' U)) (r B : ℝ) : Prop :=
  ∀ z ∈ U, r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v : V,
    ‖part f.form (p.e z) (p.push z v)‖ ≤ B * ‖v‖ / r

lemma normalize (ha : ‖a‖ = 1) (hp : R ≤ p.R) (hr : 0 < r) (hrR : r < R)
    (hm : 0 ≤ M) (mg : ∀ b ∈ G.carrier, ‖b‖ ≤ M) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (f : d.Frame (p.e '' cone a R)) (g : d.Frame (p.e '' cone (-a) R))
    (rf : ∀ z ∈ cone a R, part f.form (p.e z) (p.push z z) = 0)
    (rg : ∀ z ∈ cone (-a) R, part g.form (p.e z) (p.push z z) = 0)
    (bf : Bound f r K) (bg : Bound g r L) :
    ∃ c ∈ G.carrier, ∃ u : V → Mat n, (∃ z ∈ band a R, u z = 1) ∧
      ∀ z ∈ band a R, u z = f.transition g (p.e z) * c ∧ u z ∈ G.carrier ∧
      ContDiffAt ℝ ∞ u z ∧ ‖u z - 1‖ ≤ 4*(M*(K+L)*M) ∧
      (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v, ‖fderiv ℝ u z v‖ ≤ M*(K+L)*M * ‖v‖ / r) := by
  have of' := p.e.isOpen_image_of_subset_source (open_cone a R) (cone_sub hp a)
  have og := p.e.isOpen_image_of_subset_source (open_cone (-a) R) (cone_sub hp (-a))
  let T := f.transition g ∘ p.e
  have facts (z) (hz : z ∈ band a R) : T z ∈ G.carrier ∧ ContDiffAt ℝ ∞ T z ∧
      fderiv ℝ T z z = 0 ∧ (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v,
        ‖fderiv ℝ T z v‖ ≤ M*(K+L)*‖v‖/r) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (d.deleted_cover hp
      (show p.e z ∈ deleted p R from ⟨z,⟨mem_ball_zero_iff.mpr hz.1.2.1,hz.1.1⟩,rfl⟩))
    have h : p.e z ∈ (p.e '' cone a R) ∩ (p.e '' cone (-a) R) :=
      ⟨⟨z,hz.1,rfl⟩,z,hz.2,rfl⟩
    have m := f.transition_mem g i _ hi h
    have s := f.transition_smoothAt g of' og i _ hi h
    have dz := chart_diff (cone_sub hp a hz.1) s
    refine ⟨m,chart_smooth (cone_sub hp a hz.1) s,?_,?_⟩
    · unfold T
      rw [dz,f.diff_transition g of' og i _ hi h,rf z hz.1,rg z hz.2,mul_zero,zero_mul,sub_zero]
    intro lo up v
    unfold T
    rw [dz]
    apply (f.transition_bound g of' og i _ hi h _).trans
    exact (mul_le_mul (mg _ m) (add_le_add (bg _ hz.2 lo up v) (bf _ hz.1 lo up v))
      (by positivity) hm).trans_eq (by ring)
  obtain ⟨w,hw,haw,_⟩ := perpendicular a a a hr
  have bw : w ∈ band a R := (band_iff ha (norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖))
    (hw.trans_lt hrR)).mpr (by rw [haw,mul_zero,abs_zero,hw]; exact hr)
  let c := (T w)ᴴ
  have mc := G.inv _ (facts w bw).1
  let u := fun z => T z * c
  have uw : u w = 1 := (G.unitary _ (facts w bw).1).2
  have su (z) (hz : z ∈ band a R) : ContDiffAt ℝ ∞ u z :=
    (facts z hz).2.1.mul contDiffAt_const
  have du (z) (hz : z ∈ band a R) (v) : fderiv ℝ u z v = fderiv ℝ T z v * c := by
    unfold u
    rw [prod_rule (facts z hz).2.1 contDiffAt_const,fderiv_const_apply,zero_apply,mul_zero,add_zero]
  have bu (z) (hz : z ∈ band a R) (lo : r/2 ≤ ‖z‖) (up : ‖z‖ ≤ r) (v) :
      ‖fderiv ℝ u z v‖ ≤ M*(K+L)*M * ‖v‖ / r := by
    rw [du z hz]
    exact (norm_mul_le _ _).trans ((mul_le_mul ((facts z hz).2.2.2 lo up v) (mg _ mc)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  refine ⟨c,mc,u,⟨w,bw,uw⟩,fun z hz => ⟨rfl,G.mul _ (facts z hz).1 _ mc,su z hz,?_,bu z hz⟩⟩
  rw [← uw]
  apply oscillation ha hr hrR (fun y hy => (su y hy).differentiableAt (by simp))
    (fun y hy => by rw [du y hy,(facts y hy).2.2.1,zero_mul]) (by positivity) _ hz bw hw
  intro y hy lo up
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    (bu y hy lo up v).trans_eq (by ring)

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}
def height (a x : V) := 1/2 - 2 * ⟪a,direction x⟫_ℝ
def cutoff (a : V) := Real.smoothTransition ∘ height a

lemma height_smooth (a : V) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (height a) x :=
  contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.inner ℝ (smooth_direction hx)))

lemma cutoff_smooth (a : V) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (cutoff a) x :=
  Real.smoothTransition.contDiffAt.comp x (height_smooth a hx)

lemma height_cone (ha : ‖a‖ = 1) (hx : x ≠ 0) (hR : ‖x‖ < R) :
    (x ∈ cone a R ↔ height a x < 3/2) ∧ (x ∈ cone (-a) R ↔ -1/2 < height a x) := by
  have hp := norm_pos_iff.mpr hx
  rw [cone_iff ha hx hR,cone_iff ((norm_neg _).trans ha) hx hR,inner_neg_left,height,
    direction,real_inner_smul_right]
  constructor <;> constructor <;> intro h <;> field_simp at * <;> linarith

lemma cutoff_bound (a : V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → ∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ r →
    ∀ v : V, |fderiv ℝ (cutoff a) z v| ≤ D * ‖v‖ / r := by
  let t := cutoff a
  let S : Set V := {x | 1/2 ≤ ‖x‖} ∩ closedBall 0 1
  have c : IsCompact S := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have nz (z) (hz : z ∈ S) := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hz.1)
  have ct : ContinuousOn (fderiv ℝ t) S := fun z hz =>
    ((cutoff_smooth a (nz z hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := c.exists_bound_of_continuousOn ct
  refine ⟨max D 0,le_max_right ..,?_⟩
  intro r hr z lo up v
  let L := r⁻¹ • ContinuousLinearMap.id ℝ V
  have e : t = t ∘ L := by
    funext y
    change Real.smoothTransition (height a y) = Real.smoothTransition (height a (r⁻¹ • y))
    rw [height,height,direction_scale (inv_pos.mpr hr)]
  have h : L z ∈ S := by
    have hn : ‖L z‖ = ‖z‖ / r := by
      change ‖r⁻¹ • z‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
    simp only [S,mem_inter_iff,mem_ofPred_eq,mem_closedBall_zero_iff,hn]
    constructor
    · rw [le_div_iff₀ hr]; linarith
    · rwa [div_le_one hr]
  change |fderiv ℝ t z v| ≤ _
  rw [e,fderiv_comp z ((cutoff_smooth a (nz _ h)).differentiableAt (by simp))
    L.differentiableAt,L.fderiv,ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
  apply ((fderiv ℝ t (L z)).le_of_opNorm_le ((hD _ h).trans (le_max_left D 0)) (L v)).trans
  change max D 0 * ‖r⁻¹ • v‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact le_of_eq (by ring)

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}
open C601
variable {d : Data p G} {M K L : ℝ}

def Good (d : Data p G) (u : d.I → V → Mat n) (z : V) (r B : ℝ) : Prop :=
  (∀ i j, p.e z ∈ d.U i → p.e z ∈ d.U j → d.t i j (p.e z) * u j z = u i z) ∧
  ∀ i, p.e z ∈ d.U i → ContDiffAt ℝ ∞ (u i) z ∧ u i z ∈ G.carrier ∧
    (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v : V, ‖(u i z)ᴴ * (fderiv ℝ (u i) z v +
      part (d.A i) (p.e z) (p.push z v) * u i z)‖ ≤ B * ‖v‖ / r)

lemma local_bound {U : Set V} (o : IsOpen U) (sub : U ⊆ p.e.source)
    (f : d.Frame (p.e '' U)) (bf : Bound f r K)
    (hm : 0 ≤ M) (mg : ∀ b ∈ G.carrier, ‖b‖ ≤ M) (hk : 0 ≤ K) (hr : 0 < r)
    {u : d.I → V → Mat n} {z : V} (hz : z ∈ U) {q : V → Mat n}
    (sq : ContDiffAt ℝ ∞ q z) (mq : q z ∈ G.carrier)
    (eq : ∀ i, p.e z ∈ d.U i → u i =ᶠ[𝓝 z] fun y => (f.u i ∘ p.e) y * q y)
    (bq : r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖ / r)
    {B : ℝ} (hb : M * (K*M + L) ≤ B) : Good d u z r B := by
  have w := p.e.isOpen_image_of_subset_source o sub
  have h : p.e z ∈ p.e '' U := ⟨z,hz,rfl⟩
  constructor
  · intro i j hi hj
    rw [(eq i hi).self_of_nhds,(eq j hj).self_of_nhds]
    simp only [Function.comp_apply,← mul_assoc,f.compat i j _ ⟨⟨hi,hj⟩,h⟩]
  intro i hi
  have sf : S (p.e z) (f.u i) := fun a b =>
    (f.smooth i a b).contMDiffAt (((d.opened i).inter w).mem_nhds ⟨hi,h⟩)
  have s := chart_smooth (sub hz) sf
  have m := f.group i _ ⟨hi,h⟩
  refine ⟨(s.mul sq).congr_of_eventuallyEq (eq i hi),?_,?_⟩
  · rw [(eq i hi).self_of_nhds]
    exact G.mul _ m _ mq
  intro lo up v
  have e : (u i z)ᴴ * (fderiv ℝ (u i) z v + part (d.A i) (p.e z) (p.push z v) * u i z) =
      (q z)ᴴ * (part f.form (p.e z) (p.push z v) * q z + fderiv ℝ q z v) := by
    rw [(eq i hi).self_of_nhds,(eq i hi).fderiv_eq,prod_rule s sq,chart_diff (sub hz) sf,
      Matrix.conjTranspose_mul,f.eval w i _ ⟨hi,h⟩,transform]
    simp only [Function.comp_apply]
    have e := (G.unitary _ m).1
    simp only [mul_add,add_mul,← mul_assoc]
    rw [mul_assoc (q z)ᴴ (f.u i (p.e z))ᴴ (f.u i (p.e z)),e,mul_one]
    noncomm_ring
  rw [e]
  have l := (norm_mul_le _ _).trans (mul_le_mul (bf z hz lo up v) (mg _ mq)
    (norm_nonneg _) (by positivity))
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (mg _ (G.inv _ mq)) ((norm_add_le _ _).trans
    (add_le_add l (bq lo up v))) (norm_nonneg _) hm).trans
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg v)) hr.le)

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}
lemma correction (G : StructureGroup n) (ha : ‖a‖ = 1) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 ≤ D ∧ ∀ R r L : ℝ, 0 < r → 0 ≤ L → 4*L < ε →
    ∀ u : V → Mat n, (∃ z ∈ band a R, u z = 1) →
    (∀ z ∈ band a R, u z ∈ G.carrier ∧ ContDiffAt ℝ ∞ u z ∧ ‖u z - 1‖ ≤ 4*L ∧
      (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v, ‖fderiv ℝ u z v‖ ≤ L * ‖v‖ / r)) →
    ∃ q : V → Mat n, (∀ z ∈ band a R, 1 ≤ height a z → q z = u z) ∧
      ∀ z ∈ cone a R, q z ∈ G.carrier ∧ ContDiffAt ℝ ∞ q z ∧
        (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v, ‖fderiv ℝ q z v‖ ≤ D*L * ‖v‖ / r) := by
  obtain ⟨s⟩ := sliceExists G
  obtain ⟨b,hb,_,interp⟩ := s.interpolation
  obtain ⟨c,_,C,hc,_,hC,est⟩ := s.estimate
  obtain ⟨D,hD,cut⟩ := cutoff_bound a
  refine ⟨min b c,C*(1+4*D),lt_min hb hc,by positivity,?_⟩
  intro R r L hr hL small u base facts
  have hu (z) (hz : z ∈ band a R) : u z ∈ ball (1 : Mat n) (min b c) := by
    rw [mem_ball,dist_eq_norm]
    exact (facts z hz).2.2.1.trans_lt small
  have e := interp _ ((open_cone a R).inter (open_cone (-a) R)) (connected ha) u
    (fun z hz => (facts z hz).2.1.contDiffWithinAt) (fun z hz => (facts z hz).1)
    (fun z hz => ball_subset_ball (min_le_left ..) (hu z hz)) base
  let q := fun z => s.interpolate (cutoff a z) (u z)
  refine ⟨q,?_,?_⟩
  · intro z hz h
    unfold q cutoff
    rw [Function.comp_apply,Real.smoothTransition.one_of_one_le h,e z hz]
  intro z hz
  refine ⟨s.interpolate_mem ..,?_⟩
  by_cases hy : z ∈ cone (-a) R
  · have h : z ∈ band a R := ⟨hz,hy⟩
    have ht : |cutoff a z| ≤ 1 := by
      unfold cutoff
      rw [Function.comp_apply,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have k := est u (cutoff a) z (ball_subset_ball (min_le_right ..) (hu z h)) ht
      (facts z h).2.1 (cutoff_smooth a hz.1)
    refine ⟨k.1,?_⟩
    intro lo up v
    apply (k.2 v).1.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add ((facts z h).2.2.2 lo up v)
      (mul_le_mul (cut r hr z lo up v) (facts z h).2.2.1 (norm_nonneg _) (by positivity))) hC).trans
    exact le_of_eq (by ring)
  have h : height a z < 0 := by
    have l := le_of_not_gt (mt (height_cone ha hz.1 hz.2.1).2.mpr hy)
    linarith
  have eq : q =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [(height_smooth a hz.1).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact (congrArg (fun t => s.interpolate t (u y))
      (Real.smoothTransition.zero_of_nonpos (le_of_lt hy))).trans (s.interpolate_zero _)
  refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
  intro _ _ v
  rw [eq.fderiv_eq,fderiv_const_apply,zero_apply,norm_zero]
  positivity

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
namespace Cap
variable {a x y : V} {R r : ℝ}
variable {d : Data p G} {M K L J : ℝ}
lemma glue (ha : ‖a‖ = 1) (hp : R ≤ p.R) (hr : 0 < r)
    (hm : 0 ≤ M) (mg : ∀ b ∈ G.carrier, ‖b‖ ≤ M) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hj : 0 ≤ J)
    (f : d.Frame (p.e '' cone a R)) (g : d.Frame (p.e '' cone (-a) R))
    (bf : Bound f r K) (bg : Bound g r L)
    {c : Mat n} (mc : c ∈ G.carrier) {q : V → Mat n}
    (e : ∀ z ∈ band a R, 1 ≤ height a z → q z = f.transition g (p.e z) * c)
    (h : ∀ z ∈ cone a R, q z ∈ G.carrier ∧ ContDiffAt ℝ ∞ q z ∧
        (r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ v, ‖fderiv ℝ q z v‖ ≤ J * ‖v‖ / r)) :
    ∃ w : d.Frame (deleted p R), Bound (U := ball 0 R \ {0}) w r (M*((K+L)*M+J)) := by
  classical
  let u := fun i z => if z ∈ cone a R then f.u i (p.e z) * q z else g.u i (p.e z) * c
  let U : Set V := ball 0 R \ {0}
  have sub : U ⊆ p.e.source := by rw [p.src]; exact sdiff_subset.trans (ball_subset_ball hp)
  have good (z) (hz : z ∈ U) : Good d u z r (M*((K+L)*M+J)) := by
    by_cases hn : z ∈ cone a R
    · refine local_bound (open_cone a R) (cone_sub hp a) f bf hm mg hk hr hn
        (h z hn).2.1 (h z hn).1 ?_ (h z hn).2.2 ?_
      · intro i _
        filter_upwards [(open_cone a R).mem_nhds hn] with y hy
        exact ite_eq_left hy
      · gcongr; linarith
    have t := height_cone ha (show z ≠ 0 from hz.2) (mem_ball_zero_iff.mp hz.1)
    have ht : 1 < height a z := by linarith [le_of_not_gt (mt t.1.mpr hn)]
    have hs := t.2.mpr (by linarith)
    refine local_bound (L := 0) (q := fun _ => c) (open_cone (-a) R)
      (cone_sub hp (-a)) g bg hm mg hl hr hs contDiffAt_const mc ?_ ?_ ?_
    · intro i hi
      have se := p.smooth.contMDiffAt (p.e.open_source.mem_nhds (sub hz))
      filter_upwards [(open_cone (-a) R).mem_nhds hs,
        (height_smooth a (show z ≠ 0 from hz.2)).continuousAt.eventually (lt_mem_nhds ht),
        se.continuousAt.preimage_mem_nhds ((d.opened i).mem_nhds hi)] with y hy ht' hi'
      unfold u
      split_ifs with hc
      · rw [e y ⟨hc,hy⟩ (le_of_lt ht'),← mul_assoc,
          f.times_transition g i _ hi' ⟨⟨y,hc,rfl⟩,y,hy,rfl⟩]
        rfl
      · rfl
    · intro _ _ v
      simp
    · gcongr; linarith
  let w : d.ParamFrame U p.e := {
    u := u
    smooth := fun z hz i hi => ((good z hz).2 i hi).1
    group := fun z hz i hi => ((good z hz).2 i hi).2.1
    compat := fun z hz => (good z hz).1 }
  obtain ⟨b,hb⟩ := ParamFrame.realize (isOpen_ball.sdiff isClosed_singleton) sub w
  refine ⟨b,?_⟩
  intro z hz lo up v
  obtain ⟨i,hi⟩ := mem_iUnion.mp (d.deleted_cover hp (show p.e z ∈ deleted p R from ⟨z,hz,rfl⟩))
  rw [hb z hz i hi]
  exact ((good z hz).2 i hi).2.2 lo up v

end Cap
end IndexGeometry.GEO12.YM.Puncture.Data
end

noncomputable section
open Metric Set Filter Manifold
open scoped Manifold Matrix Matrix.Norms.Operator Topology ContDiff
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry CurvatureRegularityD0202 CurvatureEstimate Transport.Native TensorCalculus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}
open scoped InnerProductSpace
open Cap

private lemma entry_bound (n : ℕ) : ∃ E : ℝ, 0 ≤ E ∧
    ∀ A : Mat n, ∀ i j, ‖A i j‖ ≤ E * ‖A‖ := by
  let L := fun i j : Fin n => (Matrix.entryLinearMap ℝ ℂ i j :
    Mat n →ₗ[ℝ] ℂ).toContinuousLinearMap
  refine ⟨∑ i, ∑ j, ‖L i j‖,by positivity,?_⟩
  intro A i j
  apply ((L i j).le_opNorm A).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Finset.single_le_sum (f := fun k => ‖L i k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, ‖L l k‖)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem shellFrames_of_chart (d : Data p G) {R : ℝ} (hR : 0 < R) (hp : R ≤ p.R) :
    d.shellFrames R := by
  let a := unitVec 0
  have norm_unit (k : Fin 4) : ‖unitVec k‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 k
  have ha : ‖a‖ = 1 := norm_unit 0
  obtain ⟨K,hk,north⟩ := Cap.frame d a ha
  obtain ⟨L,hl,south⟩ := Cap.frame d (-a) ((norm_neg _).trans ha)
  obtain ⟨M,mg⟩ := G.compact.exists_bound_of_continuousOn continuousOn_id
  have hm : 0 ≤ M := (norm_nonneg _).trans (mg _ G.one)
  obtain ⟨ε,D,he,hD,corr⟩ := correction G ha
  obtain ⟨E,hE,entry⟩ := entry_bound n
  intro δ hδ
  let P := fun η : ℝ => M*(K*η+L*η)*M
  let B := fun η : ℝ => M*((K*η+L*η)*M+D*P η)
  have s : ∀ᶠ η in 𝓝[>] (0 : ℝ), 4*P η < ε := by
    have hc : ContinuousAt (fun η => 4*P η) 0 := by unfold P; fun_prop
    exact (hc.eventually (gt_mem_nhds (by simpa [P] using he))).filter_mono nhdsWithin_le_nhds
  have b : ∀ᶠ η in 𝓝[>] (0 : ℝ), E*B η < δ := by
    have hc : ContinuousAt (fun η => E*B η) 0 := by unfold B P; fun_prop
    exact (hc.eventually (gt_mem_nhds (by simpa [B,P] using hδ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,hs,hb,hη⟩ := (s.and (b.and self_mem_nhdsWithin)).exists
  change 0 < η at hη
  refine ⟨η,hη,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos p.pos (by norm_num : (0:ℝ)<4)))]
    with r hr hrR hrp
  change 0 < r at hr
  change r < p.R / 4 at hrp
  intro small
  obtain ⟨f,rf,bf⟩ := north R hp r hr hrp.le η small
  obtain ⟨g,rg,bg⟩ := south R hp r hr hrp.le η small
  obtain ⟨c,mc,u,base,hu⟩ := Cap.normalize ha hp hr hrR hm mg (mul_nonneg hk hη.le)
    (mul_nonneg hl hη.le) f g rf rg bf bg
  have hP : 0 ≤ P η := by unfold P; positivity
  obtain ⟨q,e,hq⟩ := corr R r (P η) hr hP hs u base (fun z hz => (hu z hz).2)
  obtain ⟨w,hw⟩ := glue ha hp hr hm mg (mul_nonneg hk hη.le) (mul_nonneg hl hη.le)
    (mul_nonneg hD hP) f g bf bg mc (fun z hz h => (e z hz h).trans (hu z hz).1) hq
  refine ⟨w,?_⟩
  intro z lo up i hi k l j
  have hz : z ∈ ball (0 : V) R \ {0} :=
    ⟨mem_ball_zero_iff.mpr (up.trans_lt hrR),norm_pos_iff.mp ((half_pos hr).trans_le lo)⟩
  rw [← w.eval (deleted_open hp) i _ ⟨hi,z,hz,rfl⟩]
  have h := hw z hz lo up (unitVec k)
  rw [norm_unit,mul_one] at h
  apply (mul_le_mul_of_nonneg_left ((entry _ l j).trans
    (mul_le_mul_of_nonneg_left h hE)) hr.le).trans
  change r * (E * (B η / r)) ≤ δ
  exact le_trans (le_of_eq (by field_simp)) hb.le

theorem smallFrames_of_decay (d : Data p G) (hd : d.decay) : d.smallFrames :=
  d.smallFrames_of_shellFrames hd ⟨p.R,p.pos,le_rfl,fun _ hR hp => d.shellFrames_of_chart hR hp.le⟩

end IndexGeometry.GEO12.YM.Puncture.Data
end
