import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.VariableSchauder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Metric
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.GraphPeak
open Geometry
variable {N : Manifold} (h : RiemannianMetric N)

theorem triangle (x y z : N) :
    distance h x z ≤ distance h x y + distance h y z := by
  letI en : ∀ p : N, ENorm (Tangent N p) :=
    fun p => ⟨fun v => ENNReal.ofReal (Real.sqrt (h.g p v v))⟩
  letI sm : ∀ p : N, ENormSMulClass ℝ (Tangent N p) := by
    intro p
    constructor
    intro r v
    change ENNReal.ofReal (Real.sqrt (h.g p (r • v) (r • v))) =
      ‖r‖ₑ * ENNReal.ofReal (Real.sqrt (h.g p v v))
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg r), Real.enorm_eq_ofReal_abs]
  have eq (a b : N) : distance h a b = Manifold.riemannianEDist N.model a b := by
    have len (c : ℝ → N) : length h c Geometry.unitInterval =
        Manifold.pathELength N.model c 0 1 := by
      rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      rfl
    apply le_antisymm
    · apply le_of_forall_gt
      intro r hr
      obtain ⟨c, ha, hb, hc, hl⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
      rw [← len] at hl
      exact lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le hc
        (iInf_le_of_le ha (iInf_le _ hb)))) hl
    · refine le_iInf fun c => le_iInf fun hc => le_iInf fun ha => le_iInf fun hb => ?_
      rw [len]
      exact Manifold.riemannianEDist_le_pathELength hc ha hb zero_le_one
  rw [eq, eq, eq]
  exact Manifold.riemannianEDist_triangle

variable {h} (s : Sheet h)
attribute [local instance] meas

theorem graph_cost {p : s.S} {L R δ b : ℝ} {C : ℕ → ℝ} (P : ChartPartition s.S)
    (x : N) (r : ℝ) (hL : 0 < L) (hp : A s p = L)
    (inside : portion s (s.f p) (R/L) ⊆ portion s x r)
    (hg : Graph s p L R δ b C) :
    ENNReal.ofReal (b/4) ≤ energy s P x r := by
  obtain ⟨_, _, _, q, _, _, _, _, _, _, _, _, _, _, _, _, hop, H, B⟩ := hg
  let D := q '' ball 0 δ
  have sub : D ⊆ portion s x r := by
    rintro _ ⟨z, hz, rfl⟩
    exact inside (H z hz).2.2.1
  calc
    _ = ENNReal.ofReal ((L/2)^2) * ENNReal.ofReal (b/L^2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
      <;> ring
    _ ≤ ENNReal.ofReal ((L/2)^2) * area s P D := mul_le_mul_right (B P) _
    _ = ∫⁻ _ in D, ENNReal.ofReal ((L/2)^2) ∂area s P := by rw [setLIntegral_const]
    _ ≤ ∫⁻ z in D, ENNReal.ofReal (A s z ^ 2) ∂area s P := by
      haveI : BorelSpace s.S := ⟨rfl⟩
      apply setLIntegral_mono' hop.measurableSet
      rintro _ ⟨z, hz, rfl⟩
      have ha := (H z hz).2.2.2.2.2
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ ≤ _ := lintegral_mono_set sub

theorem select_peak (x : N) (r : ℝ) (hr : r ≤ 1)
    (hbound : ∃ B, ∀ p, A s p ≤ B)
    (large : ∃ p ∈ portion s x r, 2 ≤ (r - (distance h x (s.f p)).toReal) * A s p) :
    ∃ p : s.S, 1 ≤ A s p ∧
      portion s (s.f p) (1 / A s p) ⊆ portion s x r ∧
      ∀ q ∈ portion s (s.f p) (1 / A s p), A s q ≤ 4 * A s p := by
  let d (p : s.S) := (distance h x (s.f p)).toReal
  let w (p : s.S) := (r - d p) * A s p
  have le (p : s.S) : w p ≤ A s p :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self r ENNReal.toReal_nonneg |>.trans hr)
  obtain ⟨B, hB⟩ := hbound
  have good : ∃ p ∈ portion s x r, 2 ≤ w p ∧ ∀ q ∈ portion s x r, w q ≤ 2*w p := by
    by_contra! bad
    have iter (n : ℕ) : ∃ p ∈ portion s x r, 2 + (n : ℝ) ≤ w p := by
      induction n with
      | zero => simpa using large
      | succ n ih =>
        obtain ⟨p,hp,hw⟩ := ih
        obtain ⟨q,hq,hgt⟩ := bad p hp (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨q,hq,by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    obtain ⟨n,hn⟩ := exists_nat_gt B
    obtain ⟨p,_,hp⟩ := iter n
    linarith [le p, hB p]
  obtain ⟨p,hp,hw,hmax⟩ := good
  have hL : 1 ≤ A s p := by linarith [le p]
  have pos : 0 < A s p := by linarith
  have half : 1 / A s p ≤ (r - d p)/2 := (div_le_iff₀ pos).2 (by unfold w at hw; linarith)
  have margin : 0 < r - d p := by linarith [one_div_pos.mpr pos]
  have aux (q) (hq : q ∈ portion s (s.f p) (1 / A s p)) :
      q ∈ portion s x r ∧ (r - d p)/2 ≤ r - d q := by
    change distance h x (s.f p) < ENNReal.ofReal r at hp
    change distance h (s.f p) (s.f q) < ENNReal.ofReal (1 / A s p) at hq
    have fin := ne_top_of_lt (hp.trans_le le_top)
    have eq : distance h x (s.f p) = ENNReal.ofReal (d p) := (ENNReal.ofReal_toReal fin).symm
    have t := triangle h x (s.f p) (s.f q)
    rw [eq] at t
    have u := t.trans (add_le_add le_rfl hq.le)
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at u
    have v : d q ≤ d p + 1 / A s p := by
      apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top u).trans
      rw [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity))]
    exact ⟨u.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < r by linarith [show 0 ≤ d p from ENNReal.toReal_nonneg])).2 (show d p + 1 / A s p < r by linarith)), by linarith⟩
  refine ⟨p,hL,fun q hq => (aux q hq).1,fun q hq => ?_⟩
  obtain ⟨hin,hm⟩ := aux q hq
  have hu := hmax q hin
  unfold w at hu
  apply le_of_mul_le_mul_left _ margin
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ A s q from Real.sqrt_nonneg _)]

theorem peak_of_graphs (G : graphs) (bounded : ∀ {M : Manifold} {g : RiemannianMetric M}
    (t : Sheet g), ∃ B, ∀ p, A t p ≤ B) : peak := by
  intro M dim closed g
  obtain ⟨δ,b,C,_,hb,H⟩ := G M dim closed g 1 4 one_pos (by norm_num)
  refine ⟨b/4, by positivity, ?_⟩
  intro t P x r _ hr large
  obtain ⟨p,hp,inside,ha⟩ := select_peak t x r hr (bounded t) large
  exact graph_cost t P x r (by linarith : 0 < A t p) rfl inside (H t p _ hp ha)

open TensorCalculus Transport.Native
set_option maxHeartbeats 1000000

theorem II_symm (p : s.S) (v w : Tangent s.S p) : II s p v w = II s p w v :=
  second_symm h s.g s.embedded.1.1 (isOpen_extChartAt_source p)
    (mem_extChartAt_source p) (extend_smooth p v) (extend_smooth p w)

theorem II_eval {U : Set s.S} {X Y : TangentField s.S} (ho : IsOpen U)
    (hX : VectorFieldOn s.S U X) (hY : VectorFieldOn s.S U Y) (p : s.S) (hp : p ∈ U) :
    II s p (X p) (Y p) = secondForm h s.g s.f X Y p := by
  have first (W Z : TangentField s.S) :
      secondForm h s.g s.f (extend p (W p)) Z p = secondForm h s.g s.f W Z p := by
    simp only [secondForm, Pi.sub_apply, alongD, push, Transport.pushed, nabla, extend_self]
  rw [II, first, second_symm h s.g s.embedded.1.1 (ho.inter (isOpen_extChartAt_source p))
    ⟨hp,mem_extChartAt_source p⟩ (hX.mono Set.inter_subset_left)
    ((extend_smooth p (Y p)).mono Set.inter_subset_right), first,
    second_symm h s.g s.embedded.1.1 ho hp hY hX]

def IIlinear (p : s.S) (w : Tangent s.S p) :
    Tangent s.S p →ₗ[ℝ] Tangent N (s.f p) :=
  let a := s.f p
  let df := (mfderiv s.S.model N.model s.f p).toLinearMap
  let S := push s.f (extend p w)
  let D (i : Fin N.dim) : Tangent s.S p →ₗ[ℝ] ℝ := (mfderiv s.S.model 𝓘(ℝ, ℝ) (coeff s.f S a i) p).toLinearMap
  let B (i : Fin N.dim) := leviLinear h (diff_of_smooth (isOpen_extChartAt_source a)
    (mem_extChartAt_source a) (raised_smooth h (isOpen_extChartAt_source a) (coframe_smooth i)))
  (∑ i, (D i - ((h.g a).flip (S p)).comp ((B i).comp df)).smulRight (basis a i)) -
    df.comp (leviLinear s.g (diff_extend w))

theorem IIlinear_apply (p : s.S) (w v : Tangent s.S p) :
    IIlinear s p w v = II s p v w := by
  simp only [IIlinear, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, II, secondForm, Pi.sub_apply, alongD,
    covectorD, nabla, push, Transport.pushed, extend_self]
  rfl


def innerSlice (X Y : TangentField s.S) : BilinearField s.S := fun p =>
  ((h.g (s.f p)).comp (IIlinear s p (X p))).compl₂ (IIlinear s p (Y p))

theorem slice_regular {U : Set s.S} {X Y : TangentField s.S}
    (hx : VectorFieldOn s.S U X) (hy : VectorFieldOn s.S U Y) :
    bilinearOn U (innerSlice s X Y) := by
  intro V hv hs Z W hz hw
  have h1 := second_smooth h s.g s.embedded.1.1 hv hz (hx.mono hs)
  have h2 := second_smooth h s.g s.embedded.1.1 hv hw (hy.mono hs)
  have ha : ScalarOn s.S V (alongPair h (secondForm h s.g s.f Z X)
      (secondForm h s.g s.f W Y)) :=
    fun p hp => (along_metric h s.embedded.1.1 hv hp h1 h2 X).1.contMDiffWithinAt
  apply ha.congr
  intro p hp
  simp only [innerSlice, LinearMap.compl₂_apply, LinearMap.comp_apply, IIlinear_apply,
    II_eval s hv hz (hx.mono hs) p hp, II_eval s hv hw (hy.mono hs) p hp, alongPair]

def outerSlice : BilinearField s.S := fun p =>
  ∑ i, ∑ j, (gram s.g p (basis p))⁻¹ i j •
    ((h.g (s.f p)).comp (IIlinear s p (basis p i))).compl₂ (IIlinear s p (basis p j))

theorem outer_apply (p : s.S) (v w : Tangent s.S p) :
    outerSlice s p v w = traceMetric s.g p fun u z =>
      h.g (s.f p) (II s p v u) (II s p w z) := by
  simp only [outerSlice, traceMetric, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₂_apply, LinearMap.comp_apply, IIlinear_apply]

theorem outer_regular : bilinearOn Set.univ (outerSlice s) := by
  intro V hv _ X Y hx hy
  apply (contraction_smooth s.g _ hv (slice_regular s hx hy)).congr
  intro p _
  simp only [outer_apply, contraction, innerSlice, LinearMap.compl₂_apply, LinearMap.comp_apply,
    IIlinear_apply]
  apply congrArg (traceMetric s.g p)
  funext u z
  rw [II_symm s p (X p) u, II_symm s p (Y p) z]

theorem A_continuous : Continuous (A s) := by
  have hc := contraction_smooth s.g _ isOpen_univ (outer_regular s)
  have hc' : Continuous (contraction s.g (outerSlice s)) :=
    continuousOn_univ.mp (ContMDiffOn.continuousOn hc)
  convert hc'.sqrt using 1
  funext p
  simp only [A, contraction, outer_apply]

theorem A_bounded : ∃ B, ∀ p, A s p ≤ B := by
  letI := s.closed.1
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image (A_continuous s).continuousOn
  exact ⟨B, fun p => hB (Set.mem_image_of_mem _ (Set.mem_univ p))⟩

theorem peak_from_graphs (G : graphs) : peak :=
  peak_of_graphs G fun t => A_bounded t

open scoped Topology

open Filter Set

section Projection
variable {S : Manifold}

/-- Local data on the part of a sheet where horizontal projection is nonsingular.
The set K will be a compact subset of this region. -/
structure Projection (S : Manifold) where
  base : S → Plane
  height : S → ℝ
  slope : S → Plane →L[ℝ] ℝ
  region : Set S
  H : ℝ

variable (D : Projection S)

structure Branch (e : OpenPartialHomeomorph S Plane) : Prop where
  eq : EqOn D.base e e.source
  good : e.source ⊆ D.region
  smooth : ContMDiffOn 𝓘(ℝ, Plane) S.model ∞ e.symm e.target
  regular : ContDiffOn ℝ ∞ (D.height ∘ e.symm) e.target
  deriv : ∀ y ∈ e.target, HasFDerivAt (D.height ∘ e.symm) (D.slope (e.symm y)) y
  small : ∀ y ∈ e.target, ‖D.slope (e.symm y)‖ ≤ 1/10
  bound : ∀ y ∈ e.target, ‖fderiv ℝ (D.slope ∘ e.symm) y‖ ≤ D.H
  diff : ∀ y ∈ e.target, DifferentiableAt ℝ (D.slope ∘ e.symm) y

variable {D} {e f : OpenPartialHomeomorph S Plane}

theorem Branch.target (he : Branch D e) {x} (hx : x ∈ e.source) :
    D.base x ∈ e.target := (he.eq hx).symm ▸ e.map_source hx

theorem Branch.left (he : Branch D e) {x} (hx : x ∈ e.source) :
    e.symm (D.base x) = x := by rw [he.eq hx, e.left_inv hx]

theorem Branch.right (he : Branch D e) {y} (hy : y ∈ e.target) :
    D.base (e.symm y) = y := (he.eq (e.map_target hy)).trans (e.right_inv hy)

/-- Two inverse branches through the same point agree on every shared disk
containing its projection. -/
theorem Branch.agree (he : Branch D e) (hf : Branch D f) {x : S}
    (hx : x ∈ e.source) (hx' : x ∈ f.source) {B : Set Plane} (hc : Convex ℝ B)
    (hb : D.base x ∈ B) (be : B ⊆ e.target) (bf : B ⊆ f.target) :
    EqOn e.symm f.symm B := by
  let U := e.target ∩ e.symm ⁻¹' f.source
  have eq {z} (hz : z ∈ U) : e.symm z = f.symm z := by
    rw [← hf.left (show e.symm z ∈ f.source from hz.2), he.right hz.1]
  have sub : B ⊆ U := by
    apply hc.isPreconnected.subset_of_closure_inter_subset
      (e.isOpen_inter_preimage_symm f.open_source)
    · refine ⟨D.base x, hb, he.target hx, ?_⟩
      change e.symm (D.base x) ∈ f.source
      rwa [he.left hx]
    rintro z ⟨hz,hz'⟩
    have ha : e.symm z = f.symm z := by
      by_contra ne
      have ev := ((e.continuousAt_symm (be hz')).ne_iff_eventually_ne
        (f.continuousAt_symm (bf hz'))).mp ne
      obtain ⟨y,hy,hn⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually ev).exists
      exact hn (eq hy)
    exact ⟨be hz',show e.symm z ∈ f.source by rw [ha]; exact f.map_target (bf hz')⟩
  exact fun _ hz => eq (sub hz)

variable (D)
abbrev CanStep (x : S) (r : ℝ) :=
  ∃ e : OpenPartialHomeomorph S Plane, Branch D e ∧ x ∈ e.source ∧
    ball (D.base x) r ⊆ e.target

theorem uniform_step {K : Set S} (hc : IsCompact K)
    (hl : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph S Plane, Branch D e ∧ x ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, CanStep D x r := by
  have mono {x r t} (hr : r ≤ t) (ht : CanStep D x t) : CanStep D x r := by
    obtain ⟨e,he,hx,hs⟩ := ht
    exact ⟨e,he,hx,(ball_subset_ball hr).trans hs⟩
  refine hc.induction_on (p := fun A => ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, CanStep D x r)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨r,hr,H⟩
    exact ⟨r,hr,fun x hx => H x (hs hx)⟩
  · rintro _ _ ⟨r,hr,H⟩ ⟨t,ht,G⟩
    refine ⟨min r t,lt_min hr ht,?_⟩
    rintro x (hx | hx)
    · exact mono (min_le_left _ _) (H x hx)
    · exact mono (min_le_right _ _) (G x hx)
  · intro x hx
    obtain ⟨e,he,hx⟩ := hl x hx
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
    refine ⟨e.source ∩ e ⁻¹' ball (e x) (r/2), mem_nhdsWithin_of_mem_nhds
      ((e.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hx,mem_ball_self (half_pos hr)⟩), r/2,half_pos hr,?_⟩
    rintro y ⟨hy,hd⟩
    refine ⟨e,he,hy,?_⟩
    rw [he.eq hy]
    exact (ball_subset_ball' (by have := mem_ball.mp hd; linarith)).trans hb

def advance (r : ℝ) (x : S) (y : Plane) : S := by
  classical
  exact if h : CanStep D x r then h.choose.symm y else x

variable {D}

theorem advance_eq {r : ℝ} {x : S} (h : CanStep D x r) (y : Plane) :
    advance D r x y = h.choose.symm y := by
  unfold advance
  rw [dite_eq_left h]

theorem advance_continuous {r : ℝ} (hr : 0 < r) {q : Plane → S} {y : Plane → Plane}
    {z : Plane} (hq : ContinuousAt q z) (hy : ContinuousAt y z)
    (h : ∀ᶠ a in 𝓝 z, CanStep D (q a) r ∧ y a ∈ ball (D.base (q a)) (r/2)) :
    ContinuousAt (fun a => advance D r (q a) (y a)) z := by
  obtain ⟨hc,hz⟩ := h.self_of_nhds
  let e := hc.choose
  obtain ⟨he,hx,hb⟩ := hc.choose_spec
  have hhalf : r/2 ≤ r := by linarith
  have eq : e (q z) = D.base (q z) := (he.eq hx).symm
  have hyz : y z ∈ e.target := hb (ball_subset_ball hhalf hz)
  apply ((e.continuousAt_symm hyz).comp hy).congr_of_eventuallyEq
  filter_upwards [h, hq.eventually (e.open_source.eventually_mem hx),
    ((e.continuousAt hx).comp hq).eventually (ball_mem_nhds (e (q z)) (half_pos hr))]
    with a ha ha' hnear
  obtain ⟨hc',hy'⟩ := ha
  obtain ⟨hf,hf',hf''⟩ := hc'.choose_spec
  have be : ball (D.base (q a)) (r/2) ⊆ e.target := by
    apply Subset.trans _ hb
    apply ball_subset_ball'
    have hn : dist (e (q a)) (e (q z)) < r/2 := hnear
    have hn2 : dist (D.base (q a)) (D.base (q z)) < r/2 := by
      rw [← eq,show D.base (q a) = e (q a) from he.eq ha']
      exact hn
    linarith
  rw [advance_eq hc']
  exact hf.agree he hf' ha' (convex_ball _ _) (mem_ball_self (half_pos hr))
    ((ball_subset_ball hhalf).trans hf'') be hy'

theorem advance_bounds {x : S} {r : ℝ} (hr : 0 < r) (hc : CanStep D x r)
    {y : Plane} (hy : y ∈ ball (D.base x) r) :
    let a := advance D r x y
    a ∈ D.region ∧ D.base a = y ∧
    ‖D.height a - D.height x‖ ≤ (1/10 : ℝ) * ‖y - D.base x‖ ∧
    ‖D.slope a - D.slope x‖ ≤ D.H * ‖y - D.base x‖ := by
  obtain ⟨he,hx,hb⟩ := hc.choose_spec
  rw [advance_eq hc]
  refine ⟨he.good (hc.choose.map_target (hb hy)),he.right (hb hy),?_,?_⟩
  · have hm := (convex_ball (D.base x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (he.deriv t (hb ht)).differentiableAt)
      (fun t ht => (he.deriv t (hb ht)).fderiv ▸ he.small t (hb ht))
      (mem_ball_self hr) hy
    simpa only [Function.comp_apply, he.left hx] using hm
  · have hm := (convex_ball (D.base x) r).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => he.diff t (hb ht)) (fun t ht => he.bound t (hb ht))
      (mem_ball_self hr) hy
    simpa only [Function.comp_apply, he.left hx] using hm


/-- The bounds defining K have slack compared with the region in which
inverse branches and their differential estimates are available. -/
structure Core (D : Projection S) (K : Set S) (p : S) (δ : ℝ) : Prop where
  compact : IsCompact K
  branch : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph S Plane, Branch D e ∧ x ∈ e.source
  origin : p ∈ K
  center : D.base p = 0
  zero_height : D.height p = 0
  horizontal : D.slope p = 0
  hessian : 0 ≤ D.H
  radius : 0 < δ
  trapped : ∀ x ∈ D.region, (∃ e, Branch D e ∧ x ∈ e.source) → ‖D.base x‖ ≤ δ → ‖D.height x‖ ≤ 1/10 * δ →
    ‖D.slope x‖ ≤ D.H * δ → x ∈ K

variable {K : Set S} {p : S} {δ : ℝ}

def Radial (D : Projection S) (K : Set S) (p : S) (δ t : ℝ) (q : Plane → S) : Prop :=
  q 0 = p ∧ ∀ z ∈ ball (0 : Plane) δ, ContinuousAt q z ∧ q z ∈ K ∧ D.base (q z) = t • z ∧
    ‖D.height (q z)‖ ≤ 1/10 * (t * ‖z‖) ∧ ‖D.slope (q z)‖ ≤ D.H * (t * ‖z‖)

theorem Core.step (c : Core D K p δ) {r a t : ℝ} (hr : 0 < r)
    (hc : ∀ x ∈ K, CanStep D x r) (ha : 0 ≤ a) (hs : a * δ < r/2)
    (ht0 : 0 ≤ t) (ht : t + a ≤ 1) {q : Plane → S} (hq : Radial D K p δ t q) :
    ∃ q', Radial D K p δ (t+a) q' := by
  let y (z : Plane) := (t+a) • z
  have dis (z : Plane) (hz : z ∈ ball (0 : Plane) δ) :
      ‖y z - D.base (q z)‖ = a * ‖z‖ := by
    rw [(hq.2 z hz).2.2.1]
    simp [y, add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have near (z : Plane) (hz : z ∈ ball (0 : Plane) δ) :
      y z ∈ ball (D.base (q z)) (r/2) := by
    rw [mem_ball, dist_eq_norm, dis z hz]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le ha).trans_lt hs
  refine ⟨fun z => advance D r (q z) (y z), ?_, ?_⟩
  · have h := hc p c.origin
    change advance D r (q 0) (y 0) = p
    rw [hq.1,advance_eq h,show y 0 = D.base p by simp [y,c.center]]
    exact h.choose_spec.1.left h.choose_spec.2.1
  intro z hz
  obtain ⟨hcont,hk,hbase,hh,hd⟩ := hq.2 z hz
  refine ⟨advance_continuous hr hcont (show ContinuousAt y z by unfold y; fun_prop) ?_, ?_⟩
  · filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact ⟨hc _ (hq.2 w hw).2.1,near w hw⟩
  obtain ⟨hreg,hb,hv,hw⟩ := advance_bounds hr (hc _ hk)
    (ball_subset_ball (show r/2 ≤ r by linarith) (near z hz))
  rw [dis z hz] at hv hw
  let x := advance D r (q z) (y z)
  have vh : ‖D.height x‖ ≤ 1/10 * ((t+a)*‖z‖) := by
    calc
      _ ≤ ‖D.height x - D.height (q z)‖ + ‖D.height (q z)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := (add_le_add hv hh).trans (by apply le_of_eq; ring)
  have vd : ‖D.slope x‖ ≤ D.H * ((t+a)*‖z‖) := by
    calc
      _ ≤ ‖D.slope x - D.slope (q z)‖ + ‖D.slope (q z)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := (add_le_add hw hd).trans (by apply le_of_eq; ring)
  have small : (t+a)*‖z‖ ≤ δ :=
    (mul_le_of_le_one_left (norm_nonneg z) ht).trans (mem_ball_zero_iff.mp hz).le
  have hbr : ∃ e, Branch D e ∧ x ∈ e.source := by
    have h := hc _ hk
    refine ⟨h.choose,h.choose_spec.1,?_⟩
    unfold x
    rw [advance_eq h]
    exact h.choose.map_target (h.choose_spec.2.2
      (ball_subset_ball (show r/2 ≤ r by linarith) (near z hz)))
  refine ⟨c.trapped x hreg hbr ?_ (vh.trans (mul_le_mul_of_nonneg_left small (by norm_num)))
    (vd.trans (mul_le_mul_of_nonneg_left small c.hessian)),hb,vh,vd⟩
  change ‖D.base (advance D r (q z) (y z))‖ ≤ δ
  rw [hb, show y z = (t+a) • z from rfl, norm_smul, Real.norm_eq_abs]
  rwa [abs_of_nonneg (add_nonneg ht0 ha)]

theorem Core.lift (c : Core D K p δ) : ∃ q, Radial D K p δ 1 q := by
  obtain ⟨r,hr,hc⟩ := uniform_step D c.compact c.branch
  obtain ⟨n,hn⟩ := exists_nat_gt (δ / (r/2))
  have hpos : (0 : ℝ) < n := lt_trans (div_pos c.radius (half_pos hr)) hn
  have hs : (n : ℝ)⁻¹ * δ < r/2 := by
    rw [inv_mul_lt_iff₀ hpos]
    exact (div_lt_iff₀ (half_pos hr)).mp hn
  have iter (m : ℕ) (hm : m ≤ n) : ∃ q, Radial D K p δ (m * (n : ℝ)⁻¹) q := by
    induction m with
    | zero =>
      refine ⟨fun _ => p,rfl,?_⟩
      intro z hz
      exact ⟨continuousAt_const,c.origin,by simp [c.center],by simp [c.zero_height],
        by simp [c.horizontal]⟩
    | succ m ih =>
      obtain ⟨q,hq⟩ := ih (Nat.le_of_succ_le hm)
      rw [Nat.cast_succ,add_mul,one_mul]
      apply c.step hr hc (inv_nonneg.mpr hpos.le) hs (by positivity) _ hq
      rw [← one_mul ((n : ℝ)⁻¹)] -- combine consecutive fractions
      have he : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hpos.le),mul_inv_cancel₀ hpos.ne']
  simpa only [mul_inv_cancel₀ hpos.ne'] using iter n le_rfl

theorem Core.local_inverse (c : Core D K p δ) {q : Plane → S}
    (hq : Radial D K p δ 1 q) {z : Plane} (hz : z ∈ ball (0 : Plane) δ) :
    ∃ e : OpenPartialHomeomorph S Plane, Branch D e ∧ z ∈ e.target ∧ q =ᶠ[𝓝 z] e.symm := by
  obtain ⟨hc,hk,heq,_⟩ := hq.2 z hz
  obtain ⟨e,he,hx⟩ := c.branch _ hk
  have eq (w) (hw : w ∈ ball (0 : Plane) δ) : D.base (q w) = w :=
    (hq.2 w hw).2.2.1.trans (one_smul ℝ w)
  refine ⟨e,he,eq z hz ▸ he.target hx,?_⟩
  filter_upwards [isOpen_ball.eventually_mem hz,hc.eventually (e.open_source.eventually_mem hx)]
    with w hw hw'
  exact ((congrArg e.symm (eq w hw).symm).trans (he.left hw')).symm

theorem Core.open_image (c : Core D K p δ) {q : Plane → S} (hq : Radial D K p δ 1 q) :
    IsOpen (q '' ball 0 δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨e,he,hz',eq⟩ := c.local_inverse hq hz
  rw [eq.self_of_nhds]
  apply mem_of_superset (e.symm.image_mem_nhds hz'
    (inter_mem (isOpen_ball.mem_nhds hz) eq))
  rintro _ ⟨w,⟨hw,hw'⟩,rfl⟩
  exact ⟨w,hw,hw'⟩

theorem Core.smooth (c : Core D K p δ) {q : Plane → S} (hq : Radial D K p δ 1 q) :
    ContMDiffOn 𝓘(ℝ, Plane) S.model ∞ q (ball 0 δ) ∧
    ContDiffOn ℝ ∞ (D.height ∘ q) (ball 0 δ) ∧
    ∀ z ∈ ball (0 : Plane) δ, fderiv ℝ (D.height ∘ q) z = D.slope (q z) ∧
      ‖D.slope (q z)‖ ≤ 1/10 ∧ ‖fderiv ℝ (fderiv ℝ (D.height ∘ q)) z‖ ≤ D.H := by
  have deriv (z) (hz : z ∈ ball (0 : Plane) δ) :
      fderiv ℝ (D.height ∘ q) z = D.slope (q z) := by
    obtain ⟨e,he,hz',eq⟩ := c.local_inverse hq hz
    rw [eq.self_of_nhds]
    exact ((he.deriv z hz').congr_of_eventuallyEq (eq.fun_comp D.height)).fderiv
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨e,he,hz',eq⟩ := c.local_inverse hq hz
    exact ((he.smooth.contMDiffAt (e.open_target.mem_nhds hz')).congr_of_eventuallyEq eq).contMDiffWithinAt
  · intro z hz
    obtain ⟨e,he,hz',eq⟩ := c.local_inverse hq hz
    exact ((he.regular.contDiffAt (e.open_target.mem_nhds hz')).congr_of_eventuallyEq
      (eq.fun_comp D.height)).contDiffWithinAt
  · intro z hz
    obtain ⟨e,he,hz',eq⟩ := c.local_inverse hq hz
    have hd : fderiv ℝ (D.height ∘ q) =ᶠ[𝓝 z] D.slope ∘ e.symm := by
      filter_upwards [isOpen_ball.eventually_mem hz, eq] with w hw hew
      exact (deriv w hw).trans (congrArg D.slope hew)
    exact ⟨deriv z hz,by rw [eq.self_of_nhds]; exact he.small z hz',
      by rw [hd.fderiv_eq]; exact he.bound z hz'⟩

theorem Core.disk (c : Core D K p δ) :
    ∃ (u : Plane → ℝ) (q : Plane → S),
    ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
    ContMDiffOn 𝓘(ℝ, Plane) S.model ∞ q (ball 0 δ) ∧ q 0 = p ∧
    InjOn q (ball 0 δ) ∧ IsOpen (q '' ball 0 δ) ∧
    ∀ z ∈ ball 0 δ, q z ∈ K ∧ D.base (q z) = z ∧ D.height (q z) = u z ∧
      (z,u z) ∈ ball (0 : Space) δ ∧ ‖fderiv ℝ u z‖ ≤ 1/10 ∧
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ D.H := by
  obtain ⟨q,hq⟩ := c.lift
  obtain ⟨hs,hu,hd⟩ := c.smooth hq
  have left : LeftInvOn D.base q (ball 0 δ) :=
    fun z hz => (hq.2 z hz).2.2.1.trans (one_smul ℝ z)
  refine ⟨D.height ∘ q,q,hu,by rw [Function.comp_apply,hq.1,c.zero_height],
    by rw [(hd 0 (mem_ball_self c.radius)).1,hq.1,c.horizontal],
    hs,hq.1,left.injOn,c.open_image hq,?_⟩
  intro z hz
  obtain ⟨_,hk,_,hh,_⟩ := hq.2 z hz
  obtain ⟨hdz,hm,hb⟩ := hd z hz
  refine ⟨hk,left hz,rfl,?_,hdz.symm ▸ hm,hb⟩
  rw [mem_ball_zero_iff,Prod.norm_def]
  have ht := mem_ball_zero_iff.mp hz
  exact max_lt ht (show ‖D.height (q z)‖ < δ by linarith [c.radius])

end Projection

/-- Radial segments in a metric chart with an upper bound for the scaled metric. -/
theorem radial_distance {e : Space → N} {L ρ : ℝ} (hL : 0 < L)
    (he : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 ρ))
    (upper : ∀ y ∈ ball (0 : Space) ρ, ∀ v, scaledMetric h L e v v y ≤ 4 * ‖v‖^2)
    {z : Space} (hz : z ∈ ball (0 : Space) ρ) :
    distance h (e 0) (e z) ≤ ENNReal.ofReal (2 * ‖z‖ / L) := by
  let line := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have incl : MapsTo line Geometry.unitInterval (ball 0 ρ) := by
    intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    change t • z ∈ ball (0 : Space) ρ
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hpath : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 (e ∘ line) Geometry.unitInterval :=
    (he.of_le (by simp)).comp (line.contDiff.contDiffOn.contMDiffOn) incl
  have start : (e ∘ line) 0 = e 0 := by simp
  have stop : (e ∘ line) 1 = e z := by change e ((1 : ℝ) • z) = _; rw [one_smul]
  refine le_trans (b := length h (e ∘ line) Geometry.unitInterval) ?_ ?_
  · exact iInf_le_of_le (e ∘ line) (iInf_le_of_le hpath
      (iInf_le_of_le start (iInf_le _ stop)))
  let c := ENNReal.ofReal (2 * ‖z‖ / L)
  have const : (∫⁻ _ in Geometry.unitInterval, c) = c := by
    rw [setLIntegral_const, Geometry.unitInterval, Real.volume_Icc]
    simp
  apply le_trans _ const.le
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hd := (he.contMDiffAt (isOpen_ball.mem_nhds (incl ht))).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) line t :=
    line.differentiableAt.mdifferentiableAt
  have vel : velocity (e ∘ line) Geometry.unitInterval t =
      mfderiv 𝓘(ℝ, Space) N.model e (line t) z := by
    unfold velocity Geometry.unitInterval
    rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
      (hd.comp t hl)]
    have eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) line t 1 = z := by
      rw [mfderiv_eq_fderiv,line.fderiv]
      exact one_smul ℝ z
    exact (mfderiv_comp_apply t hd hl 1).trans
      (congrArg (mfderiv 𝓘(ℝ, Space) N.model e (line t)) eq)
  apply ENNReal.ofReal_le_ofReal
  rw [vel]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  rw [mul_comm, mul_pow]
  norm_num
  exact upper (line t) (incl ht) z

section Cone
variable {S : Manifold} (D : Projection S)

def horizontalD (x : S) : Tangent S x →L[ℝ] Plane :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (D.base x)).toContinuousLinearMap.comp
    (mfderiv S.model 𝓘(ℝ, Plane) D.base x)

/-- Slope bound without using an inverse differential. This remains closed
as long as the coordinates are defined, even across a priori vertical points. -/
def Cone (b : ℝ) (x : S) : Prop :=
  ∀ v : Tangent S x, ‖d D.height x v‖ ≤
    b * ‖horizontalD D x v‖

theorem cone_compact {W U : Set S} (hw : IsCompact W) (hu : IsOpen U) (sub : W ⊆ U)
    (hb : ContMDiffOn S.model 𝓘(ℝ, Plane) ∞ D.base U)
    (hh : ScalarOn S U D.height) (b : ℝ) :
    IsCompact {x ∈ W | Cone D b x} := by
  let A := {x ∈ W | Cone D b x}
  suffices closure A ⊆ A from hw.of_isClosed_subset (isClosed_of_closure_subset this)
    (fun _ h => h.1)
  intro x hx
  have hxw := closure_minimal (show A ⊆ W from fun _ h => h.1) hw.isClosed hx
  have hxu := sub hxw
  refine ⟨hxw,?_⟩
  intro v
  let X := extend x v
  have hxv := (extend_smooth x v).contMDiffAt
    ((isOpen_extChartAt_source (I := S.model) x).mem_nhds (mem_extChartAt_source x))
  have ht := (hb.contMDiffAt (hu.mem_nhds hxu)).contMDiffAt_tangentMap
    (X := (⟨x, X x⟩ : TangentBundle S.model S)) (m := ∞) (by simp)
  have hvx := ht.comp x hxv
  have hc0 := (contMDiff_snd_tangentBundle_modelSpace Plane 𝓘(ℝ, Plane) (n := ∞)).contMDiffAt.comp x hvx
  have hc : ContinuousAt (fun y => horizontalD D y (X y)) x := hc0.continuousAt
  have hv := hu.inter (isOpen_extChartAt_source (I := S.model) x)
  have hh' : ContinuousAt (fun y => d D.height y (X y)) x :=
    ((directional_smooth hv (hh.mono inter_subset_left)
      ((extend_smooth x v).mono inter_subset_right)).contMDiffAt
        (hv.mem_nhds ⟨hxu,mem_extChartAt_source x⟩)).continuousAt
  have hle := le_of_tendsto_of_tendsto_of_frequently hh'.norm
    (continuousAt_const.mul hc.norm : ContinuousAt (fun y =>
      b * ‖horizontalD D y (X y)‖) x)
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => hy.2 (X y))
  simpa only [Pi.mul_apply,X,extend_self] using hle

def ImmersiveAt (x : S) : Prop :=
  ∀ v : Tangent S x, horizontalD D x v = 0 → d D.height x v = 0 → v = 0

theorem invertible_of_cone (dim : S.dim = 2) {x : S} (hi : ImmersiveAt D x)
    {b : ℝ} (hc : Cone D b x) : (horizontalD D x).IsInvertible := by
  let F := (horizontalD D x).toLinearMap
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    apply hi v hv
    have hle := hc v
    change horizontalD D x v = 0 at hv
    rw [hv,norm_zero,mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  letI : FiniteDimensional ℝ (Tangent S x) := Module.Finite.of_basis (basis x)
  have hr : Module.finrank ℝ (Tangent S x) = Module.finrank ℝ Plane := by
    rw [Module.finrank_eq_card_basis (basis x)]
    simp [Plane, dim]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp inj
  exact ⟨(LinearEquiv.ofBijective F ⟨inj,surj⟩).toContinuousLinearEquiv,rfl⟩

def graphSlope (x : S) : Plane →L[ℝ] ℝ :=
  let V : Tangent S x →L[ℝ] ℝ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (D.height x)).toContinuousLinearMap.comp
      (mfderiv S.model 𝓘(ℝ, ℝ) D.height x)
  V.comp (horizontalD D x).inverse

theorem slope_eval {x : S} (hx : (horizontalD D x).IsInvertible) (v : Tangent S x) :
    graphSlope D x (horizontalD D x v) = d D.height x v := by
  unfold graphSlope
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [hx.inverse_apply_eq.mpr rfl]
  rfl

theorem cone_iff {x : S} (hx : (horizontalD D x).IsInvertible)
    {b : ℝ} (hb : 0 ≤ b) : Cone D b x ↔ ‖graphSlope D x‖ ≤ b := by
  constructor
  · intro hc
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro v
    have surj : Function.Surjective (horizontalD D x) := by
      obtain ⟨e,he⟩ := hx
      rw [← he]
      exact e.surjective
    obtain ⟨w,rfl⟩ := surj v
    rw [slope_eval D hx]
    exact hc w
  · intro h v
    rw [← slope_eval D hx v]
    exact ((graphSlope D x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))


theorem chart_target_open (hs : Closed S) (x : S) :
    IsOpen (extChartAt S.model x).target := by
  letI : BoundarylessManifold S.model S :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hs.2
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply mem_interior_iff_mem_nhds.mp
  let e := extChartAt S.model x
  have h : e (e.symm y) ∈ interior e.target :=
    (S.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (by simpa only [e,extChartAt_source] using e.map_target hy)).mp BoundarylessManifold.isInteriorPoint
  rwa [e.right_inv hy] at h

def openChart (hs : Closed S) (x : S) : OpenPartialHomeomorph S (Model S) where
  toPartialEquiv := extChartAt S.model x
  open_source := isOpen_extChartAt_source x
  open_target := chart_target_open hs x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

theorem in_chart_invertible (hs : Closed S) {x : S}
    (hd : MDifferentiableAt S.model 𝓘(ℝ, Plane) D.base x)
    (hi : (horizontalD D x).IsInvertible) :
    let e := openChart hs x
    (fderiv ℝ (D.base ∘ e.symm) (e x)).IsInvertible := by
  let e := openChart hs x
  have hx : x ∈ e.source := mem_extChartAt_source _
  have hy := e.map_source hx
  have hd' : MDifferentiableAt S.model 𝓘(ℝ, Plane) D.base (e.symm (e x)) := by
    rwa [e.left_inv hx]
  have hi' : (mfderiv S.model 𝓘(ℝ, Plane) D.base (e.symm (e x))).IsInvertible := by
    rw [e.left_inv hx]
    exact ContinuousLinearMap.isInvertible_equiv_comp.mp hi
  have hc : (mfderiv 𝓘(ℝ, Model S) S.model e.symm (e x)).IsInvertible := by
    have hr : range S.model ∈ 𝓝 (e x) :=
      mem_of_superset (e.open_target.mem_nhds hy) (extChartAt_target_subset_range _)
    have hm := isInvertible_mfderivWithin_extChartAt_symm
      (I := S.model) (x := x) (y := e x) hy
    rwa [mfderivWithin_of_mem_nhds hr] at hm
  have hm : (mfderiv 𝓘(ℝ, Model S) 𝓘(ℝ, Plane) (D.base ∘ e.symm) (e x)).IsInvertible := by
    rw [mfderiv_comp _ hd' (mdifferentiableAt_of_isInvertible_mfderiv hc)]
    exact hi'.comp hc
  rw [mfderiv_eq_fderiv] at hm
  simpa only [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] using hm

theorem local_projection (hs : Closed S) {U : Set S} (ho : IsOpen U)
    (hb : ContMDiffOn S.model 𝓘(ℝ, Plane) ∞ D.base U) {x : S} (hx : x ∈ U)
    (hi : (horizontalD D x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph S Plane, x ∈ e.source ∧ e.source ⊆ U ∧
      EqOn D.base e e.source ∧ ContMDiffOn 𝓘(ℝ, Plane) S.model ∞ e.symm e.target := by
  let c := openChart hs x
  let F := D.base ∘ c.symm
  let V := c.target ∩ c.symm ⁻¹' U
  have hv : IsOpen V := c.isOpen_inter_preimage_symm ho
  have hx' : x ∈ c.source := mem_extChartAt_source _
  have hcx : c x ∈ V := ⟨c.map_source hx',show c.symm (c x) ∈ U by rwa [c.left_inv hx']⟩
  have hc : ContMDiffOn 𝓘(ℝ, Model S) S.model ∞ c.symm c.target := contMDiffOn_extChartAt_symm x
  have hf : ContDiffOn ℝ ∞ F V :=
    (hb.comp (hc.mono inter_subset_left) (fun _ hy => hy.2)).contDiffOn
  have hfa := hf.contDiffAt (hv.mem_nhds hcx)
  have hi' : (fderiv ℝ F (c x)).IsInvertible :=
    in_chart_invertible D hs ((hb.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)) hi
  obtain ⟨A,hA⟩ := hi'
  have ha : HasFDerivAt F (A : Model S →L[ℝ] Plane) (c x) :=
    hA.symm ▸ (hfa.differentiableAt (by simp)).hasFDerivAt
  let g := hfa.toOpenPartialHomeomorph F ha (by simp)
  have hgi : ∀ᶠ z in 𝓝 (c x), (fderiv ℝ F z).IsInvertible :=
    (hfa.continuousAt_fderiv (by simp)).eventually
      (show (fderiv ℝ F (c x)).IsInvertible from ⟨A,hA⟩).eventually_nhds
  obtain ⟨W,hw,hwopen,hxw⟩ := _root_.mem_nhds_iff.mp (inter_mem (hv.mem_nhds hcx) hgi)
  let e := c.trans (g.restrOpen W hwopen)
  have aux {y} (hy : y ∈ e.source) : c y ∈ W := hy.2.2
  refine ⟨e,⟨hx',hfa.mem_toOpenPartialHomeomorph_source ha (by simp),hxw⟩,?_,?_,?_⟩
  · intro y hy
    have hu : c.symm (c y) ∈ U := (hw (aux hy)).1.2
    rwa [c.left_inv hy.1] at hu
  · intro y hy
    change D.base y = D.base (c.symm (c y))
    rw [c.left_inv hy.1]
  · intro y hy
    have hgy : y ∈ g.target := hy.1.1
    have hW : g.symm y ∈ W := hy.1.2
    have hvy : g.symm y ∈ V := (hw hW).1
    have hinv : (fderiv ℝ F (g.symm y)).IsInvertible := (hw hW).2
    obtain ⟨B,hB⟩ := hinv
    have hd := hf.contDiffAt (hv.mem_nhds hvy)
    have hfd : HasFDerivAt F (B : Model S →L[ℝ] Plane) (g.symm y) := by
      rw [hB]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    have hg := g.contDiffAt_symm hgy hfd hd
    exact ((hc.contMDiffAt (c.open_target.mem_nhds hvy.1)).comp y
      hg.contMDiffAt).contMDiffWithinAt

structure InverseChart (U : Set S) (e : OpenPartialHomeomorph S Plane) : Prop where
  sub : e.source ⊆ U
  eq : EqOn D.base e e.source
  base : ContMDiffOn S.model 𝓘(ℝ, Plane) ∞ D.base U
  height : ScalarOn S U D.height
  inv : ContMDiffOn 𝓘(ℝ, Plane) S.model ∞ e.symm e.target

variable {D} {U : Set S} {e : OpenPartialHomeomorph S Plane}

theorem InverseChart.invertible (a : InverseChart D U e) {x} (hx : x ∈ e.source) :
    (horizontalD D x).IsInvertible := by
  let Φ : PartialDiffeomorph S.model 𝓘(ℝ, Plane) S Plane ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (a.base.mono a.sub).congr a.eq.symm
      contMDiffOn_invFun := a.inv }
  have hi : IsLocalDiffeomorphAt S.model 𝓘(ℝ, Plane) ∞ D.base x := ⟨Φ,hx,a.eq⟩
  exact ContinuousLinearMap.isInvertible_equiv_comp.mpr (hi.isInvertible_mfderiv (by simp))

theorem InverseChart.regular (a : InverseChart D U e) :
    ContDiffOn ℝ ∞ (D.height ∘ e.symm) e.target :=
  (a.height.comp a.inv (fun _ h => a.sub (e.map_target h))).contDiffOn

theorem InverseChart.deriv (a : InverseChart D U e) {y} (hy : y ∈ e.target) :
    fderiv ℝ (D.height ∘ e.symm) y = graphSlope D (e.symm y) := by
  let x := e.symm y
  let u := D.height ∘ e.symm
  have hx := e.map_target hy
  have hbx : D.base x = y := (a.eq hx).trans (e.right_inv hy)
  have hu : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) u (D.base x) := by
    rw [hbx]
    exact ((a.regular.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)).mdifferentiableAt
  have hb := ((a.base.mono a.sub).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have eq : u ∘ D.base =ᶠ[𝓝 x] D.height := by
    filter_upwards [e.open_source.eventually_mem hx] with z hz
    change D.height (e.symm (D.base z)) = D.height z
    rw [a.eq hz,e.left_inv hz]
  have hi := a.invertible hx
  have surj : Function.Surjective (horizontalD D x) := by
    obtain ⟨A,hA⟩ := hi
    rw [← hA]
    exact A.surjective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := surj w
  rw [slope_eval D hi]
  have he := mfderiv_comp_apply x hu hb v
  rw [mfderiv_eq_fderiv] at he
  have he' : d (u ∘ D.base) x v = fderiv ℝ u (D.base x) (horizontalD D x v) := he
  rw [d_congr eq, hbx] at he'
  exact he'.symm


def HessianBound (D : Projection S) : Prop :=
  ∀ (e : OpenPartialHomeomorph S Plane), InverseChart D D.region e →
    ∀ y ∈ e.target, ‖fderiv ℝ (D.height ∘ e.symm) y‖ ≤ 1/10 →
      ‖fderiv ℝ (fderiv ℝ (D.height ∘ e.symm)) y‖ ≤ D.H

theorem InverseChart.branch (a : InverseChart D D.region e) (hsl : D.slope = graphSlope D)
    (hH : HessianBound D) {x : S} (hx : x ∈ e.source) (hs : ‖D.slope x‖ < 1/10) :
    ∃ f : OpenPartialHomeomorph S Plane, Branch D f ∧ x ∈ f.source := by
  let u := D.height ∘ e.symm
  have der (y) (hy : y ∈ e.target) : fderiv ℝ u y = D.slope (e.symm y) := by
    rw [hsl]
    exact a.deriv hy
  have reg (y) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ u y :=
    a.regular.contDiffAt (e.open_target.mem_nhds hy)
  have near : ∀ᶠ y in 𝓝 (e x), ‖fderiv ℝ u y‖ < 1/10 := by
    apply ((reg _ (e.map_source hx)).continuousAt_fderiv (by simp)).norm.eventually (p := fun t : ℝ => t < 1/10)
    apply gt_mem_nhds
    change ‖fderiv ℝ u (e x)‖ < 1/10
    rw [der _ (e.map_source hx),e.left_inv hx]
    exact hs
  obtain ⟨W,hw,ho,hxw⟩ := _root_.mem_nhds_iff.mp near
  let f := (e.symm.restrOpen W ho).symm
  have eq (y) (hy : y ∈ e.target) :
      D.slope ∘ e.symm =ᶠ[𝓝 y] fderiv ℝ u := by
    filter_upwards [e.open_target.eventually_mem hy] with z hz
    exact (der z hz).symm
  refine ⟨f,⟨fun _ h => a.eq h.1,fun _ h => a.sub h.1,
    a.inv.mono (fun _ h => h.1),a.regular.mono (fun _ h => h.1),?_,?_,?_,?_⟩,⟨hx,hxw⟩⟩
  · intro y hy
    change HasFDerivAt u (D.slope (e.symm y)) y
    rw [← der y hy.1]
    exact ((reg _ hy.1).differentiableAt (by simp)).hasFDerivAt
  · intro y hy
    change ‖D.slope (e.symm y)‖ ≤ 1/10
    rw [← der y hy.1]
    exact le_of_lt (hw hy.2)
  · intro y hy
    change ‖fderiv ℝ (D.slope ∘ e.symm) y‖ ≤ D.H
    rw [(eq y hy.1).fderiv_eq]
    exact hH e a y hy.1 (le_of_lt (hw hy.2))
  · intro y hy
    exact (((reg y hy.1).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).congr_of_eventuallyEq (eq y hy.1)

theorem core_of_cone (hs : Closed S) (dim : S.dim = 2)
    (ho : IsOpen D.region) (hb : ContMDiffOn S.model 𝓘(ℝ, Plane) ∞ D.base D.region)
    (hh : ScalarOn S D.region D.height) (hi : ∀ x ∈ D.region, ImmersiveAt D x)
    (hsl : D.slope = graphSlope D) (hH : HessianBound D)
    {δ : ℝ} (hδ : 0 < δ) (hpos : 0 ≤ D.H) (small : D.H * δ < 1/10)
    {p : S} (hp : p ∈ D.region) (h0 : D.base p = 0) (hz : D.height p = 0)
    (flat : ∀ v, d D.height p v = 0)
    {W : Set S} (hw : IsCompact W) (hu : W ⊆ D.region)
    (cover : ∀ x ∈ D.region, ‖D.base x‖ ≤ δ → ‖D.height x‖ ≤ 1/10 * δ → x ∈ W) :
    ∃ K, Core D K p δ := by
  let K := {x ∈ W | Cone D (D.H * δ) x}
  have hor : D.slope p = 0 := by
    rw [hsl]
    apply ContinuousLinearMap.ext
    intro v
    exact flat _
  have hb0 := mul_nonneg hpos hδ.le
  have org : p ∈ K := by
    refine ⟨cover _ hp (by simpa [h0] using hδ.le) (by rw [hz,norm_zero]; positivity),?_⟩
    intro v
    rw [flat v,norm_zero]
    exact mul_nonneg hb0 (norm_nonneg _)
  refine ⟨K,cone_compact D hw ho hu hb hh _,?_,org,h0,hz,hor,hpos,hδ,?_⟩
  · rintro x ⟨hx,hcone⟩
    have hinv := invertible_of_cone D dim (hi x (hu hx)) hcone
    obtain ⟨e,he,hsub,heq,hsm⟩ := local_projection D hs ho hb (hu hx) hinv
    have a : InverseChart D D.region e := ⟨hsub,heq,hb,hh,hsm⟩
    apply a.branch hsl hH he
    rw [hsl]
    exact ((cone_iff D hinv hb0).mp hcone).trans_lt small
  · rintro x hx ⟨e,he,hex⟩ h1 h2 h3
    refine ⟨cover x hx h1 h2,?_⟩
    have a : InverseChart D D.region e := ⟨he.good,he.eq,hb,hh,he.smooth⟩
    have hinv := a.invertible hex
    apply (cone_iff D hinv hb0).mpr
    rwa [← hsl]

end Cone

section AmbientChart
variable (s : Sheet h) (e : OpenPartialHomeomorph Space N) (ρ H : ℝ)

def coords : s.S → Space := e.symm ∘ s.f
def domain : Set s.S := s.f ⁻¹' (e '' ball 0 ρ)

def projection : Projection s.S :=
  let D : Projection s.S :=
    ⟨fun x => (coords s e x).1, fun x => (coords s e x).2,
      fun _ => 0, domain s e ρ, H⟩
  { D with slope := graphSlope D }

variable {s e ρ H}
structure ChartData (s : Sheet h) (e : OpenPartialHomeomorph Space N) (ρ : ℝ) : Prop where
  sub : ball 0 ρ ⊆ e.source
  forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 ρ)
  backward : ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 ρ)

namespace ChartData
variable (a : ChartData s e ρ)
include a

theorem opened : IsOpen (domain s e ρ) :=
  (e.isOpen_image_of_subset_source isOpen_ball a.sub).preimage s.embedded.2.continuous

theorem reg : ContMDiffOn s.S.model 𝓘(ℝ, Space) ∞ (coords s e) (domain s e ρ) :=
  a.backward.comp s.embedded.1.1.contMDiffOn (fun _ hx => hx)

theorem base (H : ℝ) :
    ContMDiffOn s.S.model 𝓘(ℝ, Plane) ∞ (projection s e ρ H).base (domain s e ρ) :=
  (ContinuousLinearMap.fst ℝ Plane ℝ).contMDiff.comp_contMDiffOn a.reg

theorem height (H : ℝ) : ScalarOn s.S (domain s e ρ) (projection s e ρ H).height :=
  (ContinuousLinearMap.snd ℝ Plane ℝ).contMDiff.comp_contMDiffOn a.reg

theorem in_ball {x} (hx : x ∈ domain s e ρ) : coords s e x ∈ ball 0 ρ := by
  obtain ⟨y,hy,he⟩ := hx
  unfold coords
  rw [Function.comp_apply, ← he,e.left_inv (a.sub hy)]
  exact hy

theorem recover {x} (hx : x ∈ domain s e ρ) : e (coords s e x) = s.f x := by
  obtain ⟨y,hy,he⟩ := hx
  unfold coords
  rw [Function.comp_apply, ← he,e.left_inv (a.sub hy)]

theorem immersive (H : ℝ) {x} (hx : x ∈ domain s e ρ) :
    ImmersiveAt (projection s e ρ H) x := by
  intro v hb hh
  let F := coords s e
  have hd := (a.reg.contMDiffAt (a.opened.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := (a.forward.contMDiffAt
    (isOpen_ball.mem_nhds (a.in_ball hx))).mdifferentiableAt (by simp)
  have tangent (L : Space →L[ℝ] ℝ) :
      d (L ∘ F) x v = L (mfderiv s.S.model 𝓘(ℝ, Space) F x v) := by
    have m := mfderiv_comp_apply x (L.differentiableAt.mdifferentiableAt
      (x := F x)) hd v
    rw [mfderiv_eq_fderiv,L.fderiv] at m
    exact m
  have hfst : (mfderiv s.S.model 𝓘(ℝ, Space) F x v : Space).1 = 0 := by
    let L := ContinuousLinearMap.fst ℝ Plane ℝ
    have m := mfderiv_comp_apply x
      (show MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, Plane) L (F x) from
        L.differentiableAt.mdifferentiableAt) hd v
    rw [mfderiv_eq_fderiv,L.fderiv] at m
    exact m.symm.trans hb
  have hv : mfderiv s.S.model 𝓘(ℝ, Space) F x v = 0 :=
    Prod.ext hfst ((tangent (ContinuousLinearMap.snd ℝ Plane ℝ)).symm.trans hh)
  have eq : s.f =ᶠ[𝓝 x] e ∘ F := by
    filter_upwards [a.opened.eventually_mem hx] with y hy
    exact (a.recover hy).symm
  apply s.embedded.1.2 x
  rw [map_zero,eq.mfderiv_eq,ContinuousLinearMap.comp_apply,mfderiv_comp_apply x he hd,hv]
  simp


theorem core {p : s.S} {δ : ℝ} (hδ : 0 < δ) (hr : δ < ρ) (hpos : 0 ≤ H)
    (small : H * δ < 1/10) (center : e 0 = s.f p)
    (flat : ∀ v, d (projection s e ρ H).height p v = 0)
    (bound : HessianBound (projection s e ρ H)) :
    ∃ K, Core (projection s e ρ H) K p δ := by
  let D := projection s e ρ H
  let W := s.f ⁻¹' (e '' closedBall 0 δ)
  have sub : closedBall (0 : Space) δ ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hw : IsCompact W := by
    haveI : CompactSpace s.S := s.closed.1
    exact (((isCompact_closedBall (0 : Space) δ).image_of_continuousOn
      (a.forward.continuousOn.mono sub)).isClosed.preimage s.embedded.2.continuous).isCompact
  have h0 : (0 : Space) ∈ ball 0 ρ := mem_ball_self (hδ.trans hr)
  have hp : p ∈ domain s e ρ := ⟨0,h0,center⟩
  have zero : coords s e p = 0 := by
    unfold coords
    rw [Function.comp_apply,← center,e.left_inv (a.sub h0)]
  refine core_of_cone s.closed s.dim a.opened (a.base H) (a.height H)
    (fun _ hx => a.immersive H hx) rfl bound hδ hpos small hp
    (congrArg Prod.fst zero) (congrArg Prod.snd zero) flat hw
    (preimage_mono (image_mono sub)) ?_
  intro x hx hb hh
  refine ⟨coords s e x,?_,a.recover hx⟩
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le hb (hh.trans (by linarith))

/-- Existence on a sheet-independent radius given a uniform local Hessian
estimate for small-slope graphs in the chart. No uniform inverse radius
or lower bound on the separation of distinct sheets is used. -/
theorem disk {p : s.S} {δ L R : ℝ} (hδ : 0 < δ) (hr : δ < ρ) (hpos : 0 ≤ H)
    (small : H * δ < 1/10) (center : e 0 = s.f p)
    (flat : ∀ v, d (projection s e ρ H).height p v = 0)
    (bound : HessianBound (projection s e ρ H))
    (hL : 0 < L) (size : 2 * δ ≤ R)
    (upper : ∀ y ∈ ball (0 : Space) ρ, ∀ v, scaledMetric h L e v v y ≤ 4 * ‖v‖^2) :
    ∃ (u : Plane → ℝ) (q : Plane → s.S),
    ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
    ContMDiffOn 𝓘(ℝ, Plane) s.S.model ∞ q (ball 0 δ) ∧ q 0 = p ∧
    InjOn q (ball 0 δ) ∧ IsOpen (q '' ball 0 δ) ∧
    ∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) δ ∧ s.f (q z) = e (z,u z) ∧
      q z ∈ portion s (s.f p) (R/L) ∧ ‖fderiv ℝ u z‖ ≤ 1/10 ∧
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ H := by
  obtain ⟨K,c⟩ := a.core hδ hr hpos small center flat bound
  obtain ⟨u,q,hu,h0,hd,hq,hp,hinj,hop,est⟩ := c.disk
  refine ⟨u,q,hu,h0,hd,hq,hp,hinj,hop,?_⟩
  intro z hz
  obtain ⟨hk,hb,hh,hm,hs,hH⟩ := est z hz
  obtain ⟨g,hg,hx⟩ := c.branch _ hk
  have eq : coords s e (q z) = (z,u z) := Prod.ext hb hh
  have recov : s.f (q z) = e (z,u z) :=
    (a.recover (hg.good hx)).symm.trans (congrArg e eq)
  refine ⟨hm,recov,?_,hs,hH⟩
  change distance h (s.f p) (s.f (q z)) < ENNReal.ofReal (R/L)
  rw [recov,← center]
  apply lt_of_le_of_lt (radial_distance hL a.forward upper (ball_subset_ball hr.le hm))
  have hR : 0 < R := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hR hL)).mpr
    (div_lt_div_of_pos_right (by linarith [mem_ball_zero_iff.mp hm]) hL)

end ChartData
end AmbientChart
section Hessian

abbrev ambientHessian (g : RiemannianMetric N) := GraphIdentities.Hess g

theorem gradient_regular {V : Set N} (ho : IsOpen V) {φ : N → ℝ} (hf : ScalarOn N V φ) :
    VectorFieldOn N V (gradient h φ) := by
  apply smooth_of_metric h ho
  intro B hb hs Z hz
  apply (directional_smooth hb (hf.mono hs) hz).congr
  intro x _
  exact metricDual N h x _ _

variable (s : Sheet h)

/-- Restrict a scalar function to a sheet at a critical point of the restriction.
The intrinsic connection term vanishes there. -/
theorem restriction_hessian {V : Set N} (ho : IsOpen V) {φ : N → ℝ}
    (hf : ScalarOn N V φ) {x : s.S} (hx : s.f x ∈ V)
    (crit : ∀ v, d (φ ∘ s.f) x v = 0) (v w : Tangent s.S x) :
    d (act (extend x w) (φ ∘ s.f)) x v =
      ambientHessian h φ (s.f x) (mfderiv s.S.model N.model s.f x v)
        (mfderiv s.S.model N.model s.f x w) + d φ (s.f x) (II s x v w) := by
  let X := extend x v
  let Y := extend x w
  let U := (extChartAt s.S.model x).source ∩ s.f ⁻¹' V
  have smooth := s.embedded.1.1
  have hu : IsOpen U := (isOpen_extChartAt_source x).inter (ho.preimage smooth.continuous)
  have hx' : x ∈ U := ⟨mem_extChartAt_source x,hx⟩
  have hy : VectorFieldOn s.S U Y := (extend_smooth x w).mono inter_subset_left
  have hg := gradient_regular (h := h) ho hf
  have rule := (along_metric h smooth hu hx' (along_push smooth hu hy)
    (along_pull smooth ho (fun _ hy => hy.2) hg) X).2
  have pull_d (z : s.S) (hz : s.f z ∈ V) (u : Tangent s.S z) :
      d (φ ∘ s.f) z u = d φ (s.f z) (mfderiv s.S.model N.model s.f z u) :=
    mfderiv_comp_apply z ((hf.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
      (smooth.mdifferentiable (by simp) z) u
  have eq : act Y (φ ∘ s.f) =ᶠ[𝓝 x]
      alongPair h (push s.f Y) (pull s.f (gradient h φ)) := by
    filter_upwards [hu.eventually_mem hx'] with z hz
    rw [act,pull_d z hz.2]
    exact (metricDual N h (s.f z) _ _).symm
  rw [alongPair,alongPair,alongD_pull h smooth ho hx hg] at rule
  have ha : alongD s.f h X (push s.f Y) x =
      II s x v w + push s.f (nabla s.g X Y) x := (sub_add_cancel _ _).symm
  rw [ha] at rule
  have zero := crit (nabla s.g X Y x)
  rw [pull_d x hx] at zero
  have grad (u : Tangent N (s.f x)) :
      h.g (s.f x) u (pull s.f (gradient h φ) x) = d φ (s.f x) u :=
    metricDual N h (s.f x) _ _
  rw [grad] at rule
  have add (u t : Tangent N (s.f x)) : d φ (s.f x) (u+t) =
      d φ (s.f x) u + d φ (s.f x) t := map_add _ _ _
  rw [add] at rule
  change d φ (s.f x) (push s.f (nabla s.g X Y) x) = 0 at zero
  rw [zero,add_zero,add_comm] at rule
  rw [d_congr eq]
  simpa only [act,ambientHessian,GraphIdentities.Hess,push,Transport.pushed,X,Y,extend_self] using rule


variable {S : Manifold} {D : Projection S} {U : Set S} {e : OpenPartialHomeomorph S Plane}

theorem horizontal_chain {x : S} (hb : MDifferentiableAt S.model 𝓘(ℝ, Plane) D.base x)
    {u : Plane → ℝ} (hu : DifferentiableAt ℝ u (D.base x)) (v : Tangent S x) :
    d (u ∘ D.base) x v = fderiv ℝ u (D.base x) (horizontalD D x v) := by
  have m := mfderiv_comp_apply x
    (show MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) u (D.base x) from
      hu.mdifferentiableAt) hb v
  rw [mfderiv_eq_fderiv] at m
  exact m

theorem InverseChart.base_diff (a : InverseChart D U e) {x : S} (hx : x ∈ e.source) :
    MDifferentiableAt S.model 𝓘(ℝ, Plane) D.base x :=
  ((a.base.mono a.sub).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

theorem InverseChart.tangent_smooth (a : InverseChart D U e) {x : S} (hx : x ∈ e.source)
    (w : Tangent S x) :
    ContMDiffAt S.model 𝓘(ℝ, Plane) ∞ (fun z => horizontalD D z (extend x w z)) x := by
  have hxv := (extend_smooth x w).contMDiffAt
    ((isOpen_extChartAt_source (I := S.model) x).mem_nhds (mem_extChartAt_source x))
  have ht := ((a.base.mono a.sub).contMDiffAt (e.open_source.mem_nhds hx)).contMDiffAt_tangentMap
    (X := (⟨x, extend x w x⟩ : TangentBundle S.model S)) (m := ∞) (by simp)
  have hvx := ht.comp x hxv
  exact (contMDiff_snd_tangentBundle_modelSpace Plane 𝓘(ℝ, Plane) (n := ∞)).contMDiffAt.comp x hvx

def residual (D : Projection S) (L : Plane →L[ℝ] ℝ) (x : S) :=
  D.height x - L (D.base x)

theorem InverseChart.residual_d (a : InverseChart D U e) {x : S} (hx : x ∈ e.source)
    (L : Plane →L[ℝ] ℝ) (v : Tangent S x) :
    d (residual D L) x v =
      (fderiv ℝ (D.height ∘ e.symm) (D.base x) - L) (horizontalD D x v) := by
  have h1 := ((a.height.mono a.sub).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : DiffScalar x (L ∘ D.base) :=
    (show MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) L (D.base x) from
      L.differentiableAt.mdifferentiableAt).comp x (a.base_diff hx)
  have hy : D.base x ∈ e.target := by rw [a.eq hx]; exact e.map_source hx
  have he : e.symm (D.base x) = x := by rw [a.eq hx,e.left_inv hx]
  exact (d_sub h1 h2 v).trans (by
    rw [horizontal_chain (a.base_diff hx) L.differentiableAt,L.fderiv,
      a.deriv hy,he,ContinuousLinearMap.sub_apply,slope_eval D (a.invertible hx)])

theorem InverseChart.residual_dd (a : InverseChart D U e) {x : S} (hx : x ∈ e.source)
    (v w : Tangent S x) :
    let u := D.height ∘ e.symm
    let y := D.base x
    d (act (extend x w) (residual D (fderiv ℝ u y))) x v =
      fderiv ℝ (fderiv ℝ u) y (horizontalD D x v) (horizontalD D x w) := by
  let u := D.height ∘ e.symm
  let y := D.base x
  have hy : y ∈ e.target := by unfold y; rw [a.eq hx]; exact e.map_source hx
  have he : e.symm y = x := by unfold y; rw [a.eq hx,e.left_inv hx]
  let W (z : S) := horizontalD D z (extend x w z)
  let Y := W ∘ e.symm
  have hw : ContMDiffAt S.model 𝓘(ℝ, Plane) ∞ W (e.symm y) := by
    rw [he]; exact a.tangent_smooth hx w
  have hY : DifferentiableAt ℝ Y y :=
    (hw.comp y (a.inv.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt.differentiableAt
      (by simp)
  have hu : DifferentiableAt ℝ (fderiv ℝ u) y :=
    ((a.regular.contDiffAt (e.open_target.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  let L := fderiv ℝ u y
  let P (t : Plane) := (fderiv ℝ u t - L) (Y t)
  have hp : HasFDerivAt P ((fderiv ℝ u y - L).comp (fderiv ℝ Y y) +
      (fderiv ℝ (fderiv ℝ u) y).flip (Y y)) y :=
    (hu.hasFDerivAt.sub_const L).clm_apply hY.hasFDerivAt
  have eq : act (extend x w) (residual D L) =ᶠ[𝓝 x] P ∘ D.base := by
    filter_upwards [e.open_source.eventually_mem hx] with z hz
    rw [act,a.residual_d hz]
    change _ = (fderiv ℝ u (D.base z) - L) (W (e.symm (D.base z)))
    rw [a.eq hz,e.left_inv hz]
  have hY0 : Y y = horizontalD D x w := by
    unfold Y W
    rw [Function.comp_apply,he,extend_self]
  change d (act (extend x w) (residual D L)) x v = _
  rw [d_congr eq,horizontal_chain (a.base_diff hx) hp.differentiableAt]
  change fderiv ℝ P y _ = _
  rw [hp.fderiv,hY0]
  simp [L,u,y]


/-- A fixed chart covector that kills both graph tangent directions at the point. -/
def conormal (c : OpenPartialHomeomorph Space N) (L : Plane →L[ℝ] ℝ) (x : N) :=
  (c.symm x).2 - L (c.symm x).1

variable {s} {c : OpenPartialHomeomorph Space N} {ρ H : ℝ}

theorem ChartData.hessian_formula (hc : ChartData s c ρ)
    {g : OpenPartialHomeomorph s.S Plane}
    (a : InverseChart (projection s c ρ H) (domain s c ρ) g)
    {x : s.S} (hx : x ∈ g.source) (v w : Tangent s.S x) :
    let P := projection s c ρ H
    let u := P.height ∘ g.symm
    let y := P.base x
    let φ := conormal c (fderiv ℝ u y)
    fderiv ℝ (fderiv ℝ u) y (horizontalD P x v) (horizontalD P x w) =
      ambientHessian h φ (s.f x) (mfderiv s.S.model N.model s.f x v)
        (mfderiv s.S.model N.model s.f x w) + d φ (s.f x) (II s x v w) := by
  let P := projection s c ρ H
  let u := P.height ∘ g.symm
  let L := fderiv ℝ u (P.base x)
  let φ := conormal c L
  have ho := c.isOpen_image_of_subset_source isOpen_ball hc.sub
  have hf : ScalarOn N (c '' ball 0 ρ) φ :=
    ((ContinuousLinearMap.snd ℝ Plane ℝ).contMDiff.comp_contMDiffOn hc.backward).sub
    (L.contMDiff.comp_contMDiffOn
      ((ContinuousLinearMap.fst ℝ Plane ℝ).contMDiff.comp_contMDiffOn hc.backward))
  have crit (z : Tangent s.S x) : d (φ ∘ s.f) x z = 0 := by
    change d (residual P L) x z = 0
    rw [a.residual_d hx]
    simp [L,u,P]
  exact (a.residual_dd hx v w).symm.trans (restriction_hessian s ho hf (a.sub hx) crit v w)

end Hessian

section TraceBound
variable {M : Manifold} (g : RiemannianMetric M) (x : M)

theorem metric_nonneg (v : Tangent M x) : 0 ≤ g.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.positive x v hv).le

/-- A resolution of the identity, with no choice of orientation. -/
theorem frame_resolution :
    ∃ (n : ℕ) (b : Fin n → Tangent M x), ∀ v : Tangent M x, ∑ i, g.g x (b i) v • b i = v := by
  letI : FiniteDimensional ℝ (Tangent M x) := Module.Finite.of_basis (basis x)
  letI cd : InnerProductSpace.Core ℝ (Tangent M x) :=
    { inner := fun v w => g.g x v w
      conj_inner_symm := fun v w => g.symm x w v
      re_inner_nonneg := metric_nonneg g x
      add_left := by intros; rw [map_add,LinearMap.add_apply]
      smul_left := by intros; simp [map_smul]
      definite := fun v h => by
        by_contra hn
        exact (g.positive x v hn).ne' h }
  letI := cd.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cd.toCore
  let b := stdOrthonormalBasis ℝ (Tangent M x)
  exact ⟨_,b,b.sum_repr'⟩

theorem trace_resolution {n : ℕ} {b : Fin n → Tangent M x}
    (hb : ∀ v : Tangent M x, ∑ i, g.g x (b i) v • b i = v)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) :
    traceMetric g x (fun v w => B v w) = ∑ i, B (b i) (b i) := by
  let F : Tangent M x →ₗ[ℝ] Tangent M x :=
    { toFun := fun v => sharp g x (B v)
      map_add' := by
        intro v w
        apply metric_ext g
        intro i
        rw [map_add (g.g x _),metricDual M,metricDual M,metricDual M,map_add]
        rfl
      map_smul' := by
        intro r v
        apply metric_ext g
        intro i
        rw [map_smul (g.g x _),metricDual M,metricDual M,map_smul]
        rfl }
  have pair (v w : Tangent M x) : g.g x (F v) w = B v w :=
    (g.symm x _ _).trans (metricDual M g x _ w)
  have coord (i : Fin M.dim) :
      (basis x).coord i (F (basis x i)) =
        ∑ j, (basis x).coord i (b j) * B (basis x i) (b j) := by
    conv_lhs => rw [← hb (F (basis x i))]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [g.symm, pair, mul_comm]
  have ev (j : Fin n) :
      B (b j) (b j) = ∑ i, (basis x).coord i (b j) * B (basis x i) (b j) := by
    conv_lhs => arg 1; rw [← (basis x).sum_repr (b j)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Module.Basis.coord_apply]
  simp_rw [ev]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coord,coord_inverse]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun r => (gram g x (basis x))⁻¹ i j * r)
    (pair (basis x i) (basis x j)).symm

theorem diagonal_le_trace (B : Tangent M x →ₗ[ℝ] Cotangent M x)
    (pos : ∀ v, 0 ≤ B v v) (v : Tangent M x) :
    B v v ≤ g.g x v v * traceMetric g x (fun u w => B u w) := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨n,b,hb⟩ := frame_resolution g x
  rw [trace_resolution g x hb]
  let a := g.g x v v
  let c (i : Fin n) := g.g x (b i) v
  have ha : 0 < a := g.positive x v hv
  have res (L : Cotangent M x) : ∑ i, c i * L (b i) = L v := by
    simpa only [map_sum,map_smul,smul_eq_mul,c] using congrArg L (hb v)
  have h₁ : ∑ i, c i * B (b i) v = B v v := res (B.flip v)
  have h₂ : ∑ i, c i * B v (b i) = B v v := res (B v)
  have h₃ : ∑ i, c i ^ 2 = a := by
    simpa only [c,a,sq,LinearMap.flip_apply] using res ((g.g x).flip v)
  have h (i : Fin n) : 0 ≤
      a^2 * B (b i) (b i) - a * (c i * B (b i) v) -
        a * (c i * B v (b i)) + c i ^ 2 * B v v := by
    have t := pos (a • b i - c i • v)
    simp only [map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul] at t
    linarith
  have q := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,h₁,h₂,h₃] at q
  change B v v ≤ a * ∑ i, B (b i) (b i)
  apply le_of_mul_le_mul_left _ ha
  linarith

def speed (v : Tangent M x) := Real.sqrt (g.g x v v)
end TraceBound

theorem II_bound (s : Sheet h) (p : s.S) (v w : Tangent s.S p) :
    speed h (s.f p) (II s p v w) ≤ A s p * speed s.g p v * speed s.g p w := by
  let B (u : Tangent s.S p) :=
    ((h.g (s.f p)).comp (IIlinear s p u)).compl₂ (IIlinear s p u)
  have eq (u y z : Tangent s.S p) :
      B u y z = h.g (s.f p) (II s p u y) (II s p u z) := by
    simp only [B,LinearMap.compl₂_apply,LinearMap.comp_apply,IIlinear_apply]
    rw [II_symm s p y u, II_symm s p z u]
  have pos (u y) : 0 ≤ B u y y := by rw [eq]; exact metric_nonneg _ _ _
  have out (u) : outerSlice s p u u =
      traceMetric s.g p (fun y z => B u y z) := by
    rw [outer_apply]
    simp_rw [eq]
  have hp (u) : 0 ≤ outerSlice s p u u := by
    obtain ⟨n,b,hb⟩ := frame_resolution s.g p
    rw [out,trace_resolution s.g p hb]
    exact Finset.sum_nonneg fun _ _ => pos _ _
  have h₁ := diagonal_le_trace s.g p (B v) (pos v) w
  rw [eq, ← out] at h₁
  have h₂ := diagonal_le_trace s.g p (outerSlice s p) hp v
  have hle := h₁.trans (mul_le_mul_of_nonneg_left h₂ (metric_nonneg s.g p w))
  apply (Real.sqrt_le_sqrt hle).trans
  rw [Real.sqrt_mul (metric_nonneg s.g p w), Real.sqrt_mul (metric_nonneg s.g p v)]
  have ht : Real.sqrt (traceMetric s.g p (fun u z => outerSlice s p u z)) = A s p := by
    simp only [A,outer_apply]
  rw [ht]
  unfold speed
  exact le_of_eq (by ring)

section Quantitative
variable {s : Sheet h} {c : OpenPartialHomeomorph Space N} {ρ H L : ℝ}

theorem speed_cast {x y : N} (he : x = y) (v : Tangent N x) :
    speed h y (tangentSpaceCast N.model x y v) = speed h x v := by
  subst y
  rfl

def coordD (s : Sheet h) (c : OpenPartialHomeomorph Space N) (x : s.S)
    (v : Tangent s.S x) : Space :=
  mfderiv s.S.model 𝓘(ℝ, Space) (coords s c) x v

theorem ChartData.coordD_eq (a : ChartData s c ρ) {x} (hx : x ∈ domain s c ρ)
    (H : ℝ) (v : Tangent s.S x) :
    coordD s c x v =
      (horizontalD (projection s c ρ H) x v, d (projection s c ρ H).height x v) := by
  have hd := (a.reg.contMDiffAt (a.opened.mem_nhds hx)).mdifferentiableAt (by simp)
  have eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space →L[ℝ] E) :
      mfderiv s.S.model 𝓘(ℝ, E) (f ∘ coords s c) x v = f (coordD s c x v) := by
    have m := mfderiv_comp_apply x
      (show MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, E) f (coords s c x) from
        f.differentiableAt.mdifferentiableAt) hd v
    rw [mfderiv_eq_fderiv,f.fderiv] at m
    exact m
  exact Prod.ext (eq (ContinuousLinearMap.fst ℝ Plane ℝ)).symm
    (eq (ContinuousLinearMap.snd ℝ Plane ℝ)).symm

def Upper (h : RiemannianMetric N) (c : OpenPartialHomeomorph Space N) (L ρ : ℝ) :=
  ∀ y ∈ ball (0 : Space) ρ, ∀ v, scaledMetric h L c v v y ≤ 4 * ‖v‖^2

theorem ChartData.speed_bound (a : ChartData s c ρ) (hL : 0 < L)
    (hu : Upper h c L ρ) {x} (hx : x ∈ domain s c ρ) (v : Tangent s.S x) :
    L * speed s.g x v ≤ 2 * ‖coordD s c x v‖ := by
  have hd := (a.reg.contMDiffAt (a.opened.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := (a.forward.contMDiffAt
    (isOpen_ball.mem_nhds (a.in_ball hx))).mdifferentiableAt (by simp)
  have eq : s.f =ᶠ[𝓝 x] c ∘ coords s c := by
    filter_upwards [a.opened.eventually_mem hx] with y hy
    exact (a.recover hy).symm
  have hv : speed s.g x v = speed h (s.f x) (mfderiv s.S.model N.model s.f x v) := by
    unfold speed
    rw [s.induced.2]
  erw [hv,eq.mfderiv_eq,ContinuousLinearMap.comp_apply,speed_cast (a.recover hx),
    mfderiv_comp_apply x he hd]
  have hh := Real.sqrt_le_sqrt (hu _ (a.in_ball hx) (coordD s c x v))
  simp only [scaledMetric] at hh
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_sq (norm_nonneg _),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hh
  exact hh

theorem ChartData.horizontal_speed (a : ChartData s c ρ) (hL : 0 < L)
    (hu : Upper h c L ρ) {x} (hx : x ∈ domain s c ρ)
    (hs : Cone (projection s c ρ H) (1/10) x) (v : Tangent s.S x) :
    L * speed s.g x v ≤ 2 * ‖horizontalD (projection s c ρ H) x v‖ := by
  have hm := a.speed_bound hL hu hx v
  rw [a.coordD_eq hx H,Prod.norm_mk,max_eq_left
    ((hs v).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))] at hm
  exact hm

/-- Local estimates on the ambient normal coordinates. Both constants refer
to the scaled metric, while the speed on the right is measured in h. -/
structure CoordinateBounds (h : RiemannianMetric N) (c : OpenPartialHomeomorph Space N)
    (L ρ B : ℝ) : Prop where
  upper : Upper h c L ρ
  first : ∀ y ∈ c '' ball 0 ρ, ∀ m : Plane →L[ℝ] ℝ, ‖m‖ ≤ 1/10 → ∀ v,
    ‖d (conormal c m) y v‖ ≤ B * (L * speed h y v)
  second : ∀ y ∈ c '' ball 0 ρ, ∀ m : Plane →L[ℝ] ℝ, ‖m‖ ≤ 1/10 → ∀ v w,
    ‖ambientHessian h (conormal c m) y v w‖ ≤
      B * (L * speed h y v) * (L * speed h y w)

theorem ChartData.hessian_bound (a : ChartData s c ρ) (hL : 0 < L)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (b : CoordinateBounds h c L ρ B)
    (ha : ∀ x ∈ domain s c ρ, A s x ≤ K*L) :
    HessianBound (projection s c ρ (4 * B * (1 + K))) := by
  let P := projection s c ρ (4 * B * (1 + K))
  intro g hg y hy small
  let x := g.symm y
  have hx : x ∈ g.source := g.map_target hy
  have hdom : x ∈ domain s c ρ := hg.sub hx
  let u := P.height ∘ g.symm
  let m := fderiv ℝ u y
  have hyx : P.base x = y := (hg.eq hx).trans (g.right_inv hy)
  have cone : Cone P (1/10) x := by
    apply (cone_iff P (hg.invertible hx) (by norm_num)).mpr
    rw [← hg.deriv hy]
    exact small
  have surj : Function.Surjective (horizontalD P x) := by
    obtain ⟨T,hT⟩ := hg.invertible hx
    exact (show (T : Tangent s.S x →L[ℝ] Plane) = horizontalD P x from hT) ▸
      (show Function.Surjective (T : Tangent s.S x →L[ℝ] Plane) from T.surjective)
  have pushSpeed (v : Tangent s.S x) :
      speed h (s.f x) (mfderiv s.S.model N.model s.f x v) = speed s.g x v := by
    unfold speed
    rw [s.induced.2]
  change ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 4*B*(1+K)
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v' w'
  obtain ⟨v,rfl⟩ := surj v'
  obtain ⟨w,rfl⟩ := surj w'
  have form := a.hessian_formula hg hx v w
  dsimp only at form
  change fderiv ℝ (fderiv ℝ u) (P.base x) (horizontalD P x v) (horizontalD P x w) =
    ambientHessian h (conormal c (fderiv ℝ u (P.base x))) (s.f x)
      (mfderiv s.S.model N.model s.f x v) (mfderiv s.S.model N.model s.f x w) +
      d (conormal c (fderiv ℝ u (P.base x))) (s.f x) (II s x v w) at form
  rw [hyx] at form
  rw [form]
  have h1 := b.first (s.f x) hdom m small (II s x v w)
  have h2 := b.second (s.f x) hdom m small (mfderiv s.S.model N.model s.f x v)
    (mfderiv s.S.model N.model s.f x w)
  rw [pushSpeed,pushSpeed] at h2
  have nv : 0 ≤ speed s.g x v := Real.sqrt_nonneg _
  have nw : 0 ≤ speed s.g x w := Real.sqrt_nonneg _
  have hv := a.horizontal_speed hL b.upper hdom cone v
  have hw := a.horizontal_speed hL b.upper hdom cone w
  apply (norm_add_le _ _).trans
  apply (add_le_add h2 h1).trans
  calc
    _ ≤ B * (L * speed s.g x v) * (L * speed s.g x w) +
        B * (L * (K * L * speed s.g x v * speed s.g x w)) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((II_bound s x v w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha x hdom) nv) nw)) hL.le) hB
    _ = B * (1+K) * (L * speed s.g x v) * (L * speed s.g x w) := by ring
    _ ≤ B * (1+K) * (2 * ‖horizontalD P x v‖) * (2 * ‖horizontalD P x w‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hw
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform C² graph theorem in scaled adapted coordinates. The chart can be
different for each point and scale. The chosen radius is independent of both. -/
theorem uniform_disk {R K ρ B : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ρ ∧
    ∀ {M : Manifold} {g : RiemannianMetric M} (t : Sheet g) (p : t.S)
      (c : OpenPartialHomeomorph Space M) (L : ℝ),
    0 < L → ChartData t c ρ → CoordinateBounds g c L ρ B → c 0 = t.f p →
    (∀ v, (coordD t c p v).2 = 0) →
    (∀ x ∈ portion t (t.f p) (R/L), A t x ≤ K*L) →
    ∃ (u : Plane → ℝ) (q : Plane → t.S),
    ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
    ContMDiffOn 𝓘(ℝ, Plane) t.S.model ∞ q (ball 0 δ) ∧ q 0 = p ∧
    InjOn q (ball 0 δ) ∧ IsOpen (q '' ball 0 δ) ∧
    ∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) δ ∧ t.f (q z) = c (z,u z) ∧
      q z ∈ portion t (t.f p) (R/L) ∧ ‖fderiv ℝ u z‖ ≤ 1/10 ∧
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 4 * B * (1 + K) := by
  let r := min ρ (R/2)
  have hr : 0 < r := lt_min hρ (half_pos hR)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrR : r ≤ R/2 := min_le_right _ _
  let H := 4*B*(1+K)
  have hpos : 0 ≤ H := by unfold H; positivity
  let δ := min (r/2) ((1/10)/(H+1))
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδr : δ ≤ r/2 := min_le_left _ _
  have small : H*δ < 1/10 := by
    have hδ' : δ ≤ (1/10)/(H+1) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < H+1)).mp hδ']
  refine ⟨δ,hδ,by linarith,?_⟩
  intro M g t p c L hL a b center tangent bound
  have sub : ball (0 : Space) r ⊆ ball 0 ρ := ball_subset_ball hrρ
  have ar : ChartData t c r := ⟨sub.trans a.sub,a.forward.mono sub,a.backward.mono (image_mono sub)⟩
  have br : CoordinateBounds g c L r B :=
    ⟨fun y hy => b.upper _ (sub hy),fun y hy => b.first _ (image_mono sub hy),
      fun y hy => b.second _ (image_mono sub hy)⟩
  have hp : p ∈ domain t c r := ⟨0,mem_ball_self hr,center⟩
  have ha (x) (hx : x ∈ domain t c r) : A t x ≤ K*L := by
    apply bound
    change distance g (t.f p) (t.f x) < ENNReal.ofReal (R/L)
    rw [← center,← ar.recover hx]
    apply lt_of_le_of_lt (radial_distance hL ar.forward br.upper (ar.in_ball hx))
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hR hL)).mpr
      (div_lt_div_of_pos_right (by linarith [mem_ball_zero_iff.mp (ar.in_ball hx)]) hL)
  apply ar.disk hδ (by linarith) hpos small center _ (ar.hessian_bound hL hB hK br ha)
    hL (by linarith) br.upper
  intro v
  have ht := tangent v
  rw [ar.coordD_eq hp H] at ht
  exact ht

end Quantitative

section Equation

variable {s : Sheet h} {c : OpenPartialHomeomorph Space N} {ρ δ : ℝ}
  {u : Plane → ℝ} {q : Plane → s.S}

/-- An open sheet written as a graph in the chart c. -/
structure Patch (s : Sheet h) (c : OpenPartialHomeomorph Space N) (ρ δ : ℝ)
    (u : Plane → ℝ) (q : Plane → s.S) : Prop where
  chart : ChartData s c ρ
  smooth : ContMDiffOn 𝓘(ℝ, Plane) s.S.model ∞ q (ball 0 δ)
  opened : IsOpen (q '' ball 0 δ)
  inside : ∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) ρ
  graph : ∀ z ∈ ball 0 δ, s.f (q z) = c (z,u z)

namespace Patch
variable (a : Patch s c ρ δ u q)
include a

theorem coord {z : Plane} (hz : z ∈ ball 0 δ) : coords s c (q z) = (z,u z) := by
  rw [coords,Function.comp_apply,a.graph z hz,c.left_inv (a.chart.sub (a.inside z hz))]

theorem subset : q '' ball 0 δ ⊆ domain s c ρ := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(z,u z),a.inside z hz,(a.graph z hz).symm⟩

theorem left : LeftInvOn (projection s c ρ 0).base q (ball 0 δ) :=
  fun _ hz => congrArg Prod.fst (a.coord hz)

def homeomorph (a : Patch s c ρ δ u q) : OpenPartialHomeomorph s.S Plane where
  toFun := (projection s c ρ 0).base
  invFun := q
  source := q '' ball 0 δ
  target := ball 0 δ
  map_source' := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [a.left hz]
  map_target' := fun z hz => ⟨z,hz,rfl⟩
  left_inv' := by
    rintro _ ⟨z,hz,rfl⟩
    rw [a.left hz]
  right_inv' := fun z hz => a.left hz
  continuousOn_toFun := (a.chart.base 0).continuousOn.mono a.subset
  continuousOn_invFun := a.smooth.continuousOn
  open_source := a.opened
  open_target := isOpen_ball

theorem inverse_chart :
    InverseChart (projection s c ρ 0) (domain s c ρ) a.homeomorph :=
  ⟨a.subset,fun _ _ => rfl,a.chart.base 0,a.chart.height 0,a.smooth⟩

theorem hessian {z : Plane} (hz : z ∈ ball 0 δ) (v w : Tangent s.S (q z)) :
    let P := projection s c ρ 0
    let φ := conormal c (fderiv ℝ u z)
    fderiv ℝ (fderiv ℝ u) z (horizontalD P (q z) v) (horizontalD P (q z) w) =
      ambientHessian h φ (s.f (q z)) (mfderiv s.S.model N.model s.f (q z) v)
        (mfderiv s.S.model N.model s.f (q z) w) + d φ (s.f (q z)) (II s (q z) v w) := by
  let P := projection s c ρ 0
  have eq : P.height ∘ a.homeomorph.symm =ᶠ[𝓝 z] u := by
    filter_upwards [isOpen_ball.eventually_mem hz] with y hy
    exact congrArg Prod.snd (a.coord hy)
  have form := a.chart.hessian_formula a.inverse_chart
    (x := q z) (show q z ∈ a.homeomorph.source from ⟨z,hz,rfl⟩) v w
  dsimp only at form
  rw [a.left hz,eq.fderiv_eq,eq.fderiv.fderiv_eq] at form
  exact form

/-- The minimal graph equation, contracted with the inverse intrinsic Gram
matrix in the actual sheet frame. -/
theorem equation {z : Plane} (hz : z ∈ ball 0 δ) :
    let P := projection s c ρ 0
    let φ := conormal c (fderiv ℝ u z)
    let x := q z
    let D := mfderiv s.S.model N.model s.f x
    traceMetric s.g x (fun v w => fderiv ℝ (fderiv ℝ u) z
      (horizontalD P x v) (horizontalD P x w)) =
    traceMetric s.g x (fun v w => ambientHessian h φ (s.f x) (D v) (D w)) := by
  let φ := conormal c (fderiv ℝ u z)
  let x := q z
  let L : Tangent N (s.f x) →ₗ[ℝ] ℝ :=
    (mfderiv N.model 𝓘(ℝ, ℝ) φ (s.f x)).toLinearMap
  have zero := congrArg L (s.minimal x)
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at zero
  dsimp only
  simp only [traceMetric,a.hessian hz,mul_add,Finset.sum_add_distrib]
  apply add_eq_left.mpr
  exact zero

end Patch
end Equation
section Principal
open P201Specs.Elliptic

variable {S : Manifold} (g : RiemannianMetric S) (x : S) (L : ℝ) (F : Tangent S x →L[ℝ] Plane)

def coefficients : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (L^2)⁻¹ * traceMetric g x (fun v w => F v i * F w j)

theorem coefficients_symm (i j : Fin 2) :
    coefficients g x L F i j = coefficients g x L F j i := by
  simp only [coefficients, Matrix.of_apply]
  rw [← trace_swap g (x := x) (fun v w => F v i * F w j)]
  simp only [mul_comm]

theorem coefficients_contract (b : Fin 2 → Fin 2 → ℝ) :
    ∑ i, ∑ j, coefficients g x L F i j * b i j =
    (L^2)⁻¹ * traceMetric g x (fun v w => ∑ i, ∑ j, F v i * F w j * b i j) := by
  simp only [coefficients,Matrix.of_apply,traceMetric,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => enter [2, i, 2, j]; rw [← Fintype.sum_prod_type']
  conv_rhs => enter [2, i, 2, j]; rw [← Fintype.sum_prod_type']
  conv_lhs => rw [← Fintype.sum_prod_type',Finset.sum_comm]
  conv_rhs => rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [mul_assoc]

theorem second_partial_formula (u : Plane → ℝ) (z : Plane) (hu : ContDiffAt ℝ ∞ u z)
    (i j : Fin 2) :
    secondPartial u i j z =
      fderiv ℝ (fderiv ℝ u) z (P201Specs.coordinate 2 i) (P201Specs.coordinate 2 j) := by
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (P201Specs.coordinate 2 j) z)
  unfold secondPartial firstPartial
  rw [he.fderiv]
  simp

theorem expand_bilinear (T : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v w : Plane) :
    ∑ i, ∑ j, v i * w j * T (P201Specs.coordinate 2 i) (P201Specs.coordinate 2 j) =
      T v w := by
  have h (a : Plane) : ∑ i, a i • P201Specs.coordinate 2 i = a :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a
  conv_rhs => rw [← h v, ← h w]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem operator_eq_trace (u : Plane → ℝ) (z : Plane) (hu : ContDiffAt ℝ ∞ u z)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ha : A z = coefficients g x L F) :
    nondivergenceOperator A 0 0 u z = (L^2)⁻¹ *
      traceMetric g x (fun v w => fderiv ℝ (fderiv ℝ u) z (F v) (F w)) := by
  simp only [nondivergenceOperator,Pi.zero_apply,PiLp.zero_apply,zero_mul,
    Finset.sum_const_zero,add_zero,ha]
  rw [coefficients_contract g x L F (fun i j => secondPartial u i j z)]
  simp only [second_partial_formula u z hu,expand_bilinear]

def symbolForm (ξ : Plane) : Tangent S x →ₗ[ℝ] Cotangent S x :=
  let f := (innerSL ℝ ξ).toLinearMap.comp F.toLinearMap
  f.smulRight f

theorem symbolForm_apply (ξ : Plane) (v w : Tangent S x) :
    symbolForm x F ξ v w = (∑ i, F v i * ξ i) * (∑ i, F w i * ξ i) := by
  change @inner ℝ Plane _ ξ (F v) * @inner ℝ Plane _ ξ (F w) = _
  simp [PiLp.inner_apply, RCLike.inner_apply]

theorem symbol_eq_trace (ξ : Plane) :
    ∑ i, ∑ j, coefficients g x L F i j * ξ i * ξ j =
      (L^2)⁻¹ * traceMetric g x (fun v w => symbolForm x F ξ v w) := by
  simp only [mul_assoc]
  rw [coefficients_contract g x L F (fun i j => ξ i * ξ j)]
  congr 1
  apply congrArg (traceMetric g x)
  funext v w
  rw [symbolForm_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem principal_lower (hL : 0 < L) (hs : Function.Surjective F)
    (hb : ∀ v, L * speed g x v ≤ 2 * ‖F v‖) (ξ : Plane) :
    (1/4 : ℝ) * ‖ξ‖^2 ≤ ∑ i, ∑ j, coefficients g x L F i j * ξ i * ξ j := by
  rw [symbol_eq_trace]
  let B := symbolForm x F ξ
  have pos (v) : 0 ≤ B v v := by
    unfold B
    rw [symbolForm_apply]
    exact mul_self_nonneg _
  let T := traceMetric g x (fun v w => B v w)
  have ht : 0 ≤ T := by
    obtain ⟨n,b,hb'⟩ := frame_resolution g x
    unfold T
    rw [trace_resolution g x hb']
    exact Finset.sum_nonneg fun _ _ => pos _
  change _ ≤ (L^2)⁻¹ * T
  by_cases hξ : ξ = 0
  · simp only [hξ,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact mul_nonneg (by positivity) ht
  obtain ⟨v,hv⟩ := hs ξ
  have hd : B v v ≤ g.g x v v * T := diagonal_le_trace g x B pos v
  have he : B v v = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 2 := by
    unfold B
    rw [symbolForm_apply,hv,EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
  rw [he] at hd
  have hspeed : L^2 * g.g x v v ≤ 4 * ‖ξ‖ ^ 2 := by
    have t := pow_le_pow_left₀
      (mul_nonneg hL.le (show 0 ≤ speed g x v from Real.sqrt_nonneg _)) (hb v) 2
    rw [hv,mul_pow,mul_pow,speed,Real.sq_sqrt (metric_nonneg g x v)] at t
    norm_num at t
    exact t
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hL)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  linarith [mul_le_mul_of_nonneg_right hspeed ht, mul_le_mul_of_nonneg_left hd (sq_nonneg L)]

end Principal

section GraphEquation
open P201Specs.Elliptic
variable {s : Sheet h} {c : OpenPartialHomeomorph Space N} {ρ δ : ℝ}
  {u : Plane → ℝ} {q : Plane → s.S}

def principal (s : Sheet h) (c : OpenPartialHomeomorph Space N) (ρ L : ℝ) (q : Plane → s.S)
    (z : Plane) := coefficients s.g (q z) L (horizontalD (projection s c ρ 0) (q z))

def forcing (s : Sheet h) (c : OpenPartialHomeomorph Space N) (L : ℝ) (u : Plane → ℝ)
    (q : Plane → s.S) (z : Plane) :=
  let x := q z
  let df := mfderiv s.S.model N.model s.f x
  (L^2)⁻¹ * traceMetric s.g x (fun v w =>
    ambientHessian h (conormal c (fderiv ℝ u z)) (s.f x) (df v) (df w))

theorem Patch.pde (a : Patch s c ρ δ u q) (L : ℝ) (hu : ContDiffOn ℝ ∞ u (ball 0 δ)) :
    ∀ z ∈ ball 0 δ, nondivergenceOperator (principal s c ρ L q) 0 0 u z = forcing s c L u q z := by
  intro z hz
  rw [operator_eq_trace s.g (q z) L (horizontalD (projection s c ρ 0) (q z)) u z
    (hu.contDiffAt (isOpen_ball.mem_nhds hz)) _ rfl]
  exact congrArg ((L^2)⁻¹ * ·) (a.equation hz)

theorem Patch.elliptic (a : Patch s c ρ δ u q) {L : ℝ} (hL : 0 < L) (hu : Upper h c L ρ)
    (hs : ∀ z ∈ ball 0 δ, ‖fderiv ℝ u z‖ ≤ 1/10) :
    VariableSchauder.UniformlyEllipticOn (1/4) (principal s c ρ L q) (ball 0 δ) := by
  refine ⟨fun _ _ i j => coefficients_symm _ _ _ _ i j,?_⟩
  intro z hz ξ
  let P := projection s c ρ 0
  have hx : q z ∈ a.homeomorph.source := ⟨z,hz,rfl⟩
  have hi := a.inverse_chart.invertible hx
  have hc : Cone P (1/10) (q z) := by
    have eq : P.height ∘ a.homeomorph.symm =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.eventually_mem hz] with y hy
      exact congrArg Prod.snd (a.coord hy)
    apply (cone_iff P hi (by norm_num)).mpr
    have der := a.inverse_chart.deriv (y := z) hz
    rw [eq.fderiv_eq] at der
    exact der ▸ hs z hz
  apply principal_lower s.g (q z) L (horizontalD P (q z)) hL _
    (a.chart.horizontal_speed hL hu (a.subset hx) hc) ξ
  obtain ⟨T,hT⟩ := hi
  rw [← show (T : Tangent s.S (q z) →L[ℝ] Plane) = horizontalD P (q z) from hT]
  exact T.surjective

end GraphEquation
section Area
open scoped ENNReal

private theorem measurable_preimage_on {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {U : Set X} {V : Set Y} {f : X → Y}
    (hf : ContinuousOn f U) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    MeasurableSet (U ∩ f ⁻¹' V) := by
  have hm := (continuousOn_iff_continuous_domRestrict.mp hf).measurable hv
  have hi := MeasurableSet.subtype_image hu hm
  convert hi using 1
  ext x
  constructor
  · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩

variable {S : Manifold}

def density (g : RiemannianMetric S) (x : S) (V : Fin S.dim → Tangent S x) :=
  Real.sqrt (Matrix.of (fun i j => g.g x (V i) (V j))).det

def chartDensity (g : RiemannianMetric S) (a : S) (y : Model S) : ℝ :=
  let x := (extChartAt S.model a).symm y
  density g x (chartFrame a x)

variable (s : Sheet h)

/-- Compare area with coordinate volume on an injective parametrized patch.
The parameter space is the preferred model, so that both sides of each
Euclidean change of variables have exactly the same Lebesgue measure. -/
theorem area_lower (P : ChartPartition s.S) {U : Set (Model s.S)} (ho : IsOpen U)
    (q : Model s.S → s.S) (hq : ContMDiffOn 𝓘(ℝ, Model s.S) s.S.model ∞ q U)
    (hi : InjOn q U) (V : Set s.S) (hv : IsOpen V) (hsub : q '' U ⊆ V) (b : ℝ)
    (bound : ∀ x ∈ U, ∀ a : s.S, q x ∈ (extChartAt s.S.model a).source →
      let F := (extChartAt s.S.model a) ∘ q
      b ≤ |(fderiv ℝ F x).det| * chartDensity s.g a (F x)) :
    ENNReal.ofReal b * volume U ≤ area s P V := by
  haveI : BorelSpace s.S := ⟨rfl⟩
  let cell (i : P.indices) := U ∩ q ⁻¹' P.piece i
  have cov : U ⊆ ⋃ i, cell i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show q x ∈ ⋃ i, P.piece i by rw [P.covers]; trivial)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  unfold area
  rw [Measure.sum_apply _ hv.measurableSet]
  apply le_trans (mul_le_mul_right ((measure_mono cov).trans (measure_iUnion_le _)) _)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let a := P.center i
  let e := openChart s.closed a
  let F := e ∘ q
  let f (y : Model s.S) := ENNReal.ofReal (chartDensity s.g a y)
  let W := e '' P.piece i
  have hw : MeasurableSet W := by
    unfold W
    rw [e.image_eq_target_inter_inv_preimage (P.subordinate i)]
    exact measurable_preimage_on e.continuousOn_symm e.open_target.measurableSet (P.borel i)
  have hm : MeasurableSet (cell i) :=
    measurable_preimage_on hq.continuousOn ho.measurableSet (P.borel i)
  have ha : AEMeasurable e.symm (volume.restrict W) :=
    (e.continuousOn_symm.mono (image_subset_iff.mpr
      (fun _ hx => e.map_source (P.subordinate i hx)))).aemeasurable hw
  have hd (x) (hx : x ∈ cell i) : HasFDerivWithinAt F (fderiv ℝ F x) (cell i) x := by
    have hchart : ContMDiffAt s.S.model 𝓘(ℝ, Model s.S) ∞ e (q x) :=
      contMDiffAt_extChartAt' (x := a) (by simpa using P.subordinate i hx.2)
    exact ((hchart.comp x (hq.contMDiffAt (ho.mem_nhds hx.1))).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn F (cell i) :=
    e.injOn.comp (hi.mono inter_subset_left) (fun _ hx => P.subordinate i hx.2)
  have sub : F '' cell i ⊆ e.symm ⁻¹' V ∩ W := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,⟨q x,hx.2,rfl⟩⟩
    change e.symm (e (q x)) ∈ V
    rw [e.left_inv (P.subordinate i hx.2)]
    exact hsub ⟨x,hx.1,rfl⟩
  change ENNReal.ofReal b * volume (cell i) ≤
    Measure.map e.symm ((volume.restrict W).withDensity f) V
  rw [Measure.map_apply_of_aemeasurable (ha.mono_ac (withDensity_absolutelyContinuous _ _))
    hv.measurableSet, withDensity_apply', Measure.restrict_restrict' hw]
  apply le_trans _ (lintegral_mono_set sub)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hinj f,← setLIntegral_const]
  apply setLIntegral_mono' hm
  intro x hx
  unfold f
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (bound x hx.1 a (P.subordinate i hx.2))


theorem density_transform {g : RiemannianMetric S} {x : S} (V : Fin S.dim → Tangent S x)
    (A : Matrix (Fin S.dim) (Fin S.dim) ℝ) :
    density g x (fun i => ∑ j, A j i • V j) = |A.det| * density g x V := by
  let G := Matrix.of (fun i j => g.g x (V i) (V j))
  have he : Matrix.of (fun i j => g.g x (∑ k, A k i • V k) (∑ l, A l j • V l)) =
      A.transpose * (G * A) := by
    ext i j
    simp only [G,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,map_sum,
      LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold density
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show A.det * (G.det * A.det) = A.det ^ 2 * G.det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

def paramD (q : Model S → S) (x : Model S) : Model S →ₗ[ℝ] Tangent S (q x) :=
  (mfderiv 𝓘(ℝ, Model S) S.model q x).toLinearMap.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv.toLinearMap

def paramDensity (g : RiemannianMetric S) (q : Model S → S) (x : Model S) :=
  density g (q x) (fun i => paramD q x (Pi.single i 1))

theorem density_in_chart (g : RiemannianMetric S) {q : Model S → S} {x : Model S}
    (hq : MDifferentiableAt 𝓘(ℝ, Model S) S.model q x) {a : S}
    (ha : q x ∈ (extChartAt S.model a).source) :
    let F := (extChartAt S.model a) ∘ q
    paramDensity g q x = |(fderiv ℝ F x).det| * chartDensity g a (F x) := by
  let e := extChartAt S.model a
  let F := e ∘ q
  let A := LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap
  have hA (i j : Fin S.dim) :
      A j i = coframe a j (q x) (paramD q x (Pi.single i 1)) := by
    have he : MDifferentiableAt S.model 𝓘(ℝ, Model S) e (q x) :=
      mdifferentiableAt_extChartAt (by simpa using ha)
    have hcomp := mfderiv_comp_apply x he hq
      (show TangentSpace 𝓘(ℝ, Model S) x from Pi.single i (1 : ℝ))
    rw [mfderiv_eq_fderiv] at hcomp
    exact congrArg (fun v : Model S => v j) hcomp
  have rep (i : Fin S.dim) : (∑ j, A j i • chartFrame a (q x) j) =
      paramD q x (Pi.single i 1) := by
    simp_rw [hA]
    exact coframe_span ha _
  have eq := density_transform (g := g) (chartFrame a (q x)) A
  simp_rw [rep] at eq
  have det : A.det = (fderiv ℝ F x).det := LinearMap.det_toMatrix' _
  rw [det] at eq
  change _ = _ * chartDensity g a (e (q x))
  unfold chartDensity
  dsimp only
  rw [show (extChartAt S.model a).symm (e (q x)) = q x from e.left_inv ha]
  exact eq

theorem paramDensity_lower (g : RiemannianMetric S) (dim : S.dim = 2)
    {q : Model S → S} {x : Model S} {t : ℝ} (ht : 0 < t)
    (hl : ∀ v, t * ‖v‖^2 ≤ g.g (q x) (paramD q x v) (paramD q x v)) :
    t ≤ paramDensity g q x := by
  suffices aux : ∀ n : ℕ, n = 2 → ∀ A : (Fin n → ℝ) →ₗ[ℝ] Tangent S (q x),
      (∀ v, t * ‖v‖^2 ≤ g.g (q x) (A v) (A v)) →
      t ≤ Real.sqrt (Matrix.of (fun i j => g.g (q x)
        (A (Pi.single i 1)) (A (Pi.single j 1)))).det from
    aux _ dim (paramD q x) hl
  rintro n rfl A ha
  let v : Fin 2 → ℝ := Pi.single 0 1
  let w : Fin 2 → ℝ := Pi.single 1 1
  let a := g.g (q x) (A v) (A v)
  let b := g.g (q x) (A v) (A w)
  let d' := g.g (q x) (A w) (A w)
  have high (u : Fin 2 → ℝ) (i : Fin 2) (hi : u i = 1) :
      t ≤ g.g (q x) (A u) (A u) := by
    have hn := norm_le_pi_norm u i
    rw [hi,norm_one] at hn
    exact (le_mul_of_one_le_right ht.le (one_le_pow₀ hn)).trans (ha u)
  have ha' : t ≤ a := high v 0 (by simp [v])
  have pos := ht.trans_le ha'
  have hw := high (w - (b/a) • v) 1 (by simp [w,v])
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hw
  rw [g.symm (q x) (A w) (A v)] at hw
  change t ≤ d' - b/a*b - b/a*(b - b/a*a) at hw
  rw [div_mul_cancel₀ _ pos.ne',sub_self,mul_zero,sub_zero,div_mul_eq_mul_div] at hw
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  change t ≤ Real.sqrt (a * d' - b * g.g (q x) (A w) (A v))
  rw [g.symm (q x) (A w) (A v)]
  apply Real.le_sqrt_of_sq_le
  have h := (div_le_iff₀ pos).mp (show b*b/a ≤ d'-t by linarith)
  nlinarith [mul_le_mul_of_nonneg_left ha' ht.le]

theorem plane_model (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, n = 2 →
      ∃ J : (Fin n → ℝ) ≃L[ℝ] Plane, (∀ v, ‖v‖ ≤ ‖J v‖) ∧
        ENNReal.ofReal b ≤ volume (J ⁻¹' ball 0 δ) := by
  let J := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have ho : IsOpen (J ⁻¹' ball 0 δ) := isOpen_ball.preimage J.continuous
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0
    (show J 0 ∈ ball 0 δ by rw [map_zero]; exact mem_ball_self hδ)
  have hvol : 0 < volume (ball (0 : Fin 2 → ℝ) r) := measure_ball_pos _ _ hr
  refine ⟨(volume (ball (0 : Fin 2 → ℝ) r)).toReal,
    ENNReal.toReal_pos hvol.ne' measure_ball_ne_top,?_⟩
  rintro n rfl
  refine ⟨J,?_,?_⟩
  · intro v
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => PiLp.norm_apply_le (J v) i)
  · rw [ENNReal.ofReal_toReal measure_ball_ne_top]
    exact measure_mono hs

end Area

section Lower
variable {s : Sheet h} {c : OpenPartialHomeomorph Space N} {ρ δ L : ℝ}
  {u : Plane → ℝ} {q : Plane → s.S}

def Lower (h : RiemannianMetric N) (c : OpenPartialHomeomorph Space N) (L ρ : ℝ) :=
  ∀ y ∈ ball (0 : Space) ρ, ∀ v, ‖v‖^2 ≤ 4 * scaledMetric h L c v v y

theorem metric_cast {x y : N} (he : x = y) (v : Tangent N x) :
    h.g y (tangentSpaceCast N.model x y v) (tangentSpaceCast N.model x y v) = h.g x v v := by
  subst y
  rfl

theorem ChartData.lower_bound (a : ChartData s c ρ) (hl : Lower h c L ρ)
    {x} (hx : x ∈ domain s c ρ) (v : Tangent s.S x) :
    ‖horizontalD (projection s c ρ 0) x v‖^2 ≤ 4 * (L^2 * s.g.g x v v) := by
  have hd := (a.reg.contMDiffAt (a.opened.mem_nhds hx)).mdifferentiableAt (by simp)
  have he := (a.forward.contMDiffAt
    (isOpen_ball.mem_nhds (a.in_ball hx))).mdifferentiableAt (by simp)
  have eq : s.f =ᶠ[𝓝 x] c ∘ coords s c := by
    filter_upwards [a.opened.eventually_mem hx] with y hy
    exact (a.recover hy).symm
  have hnorm : ‖horizontalD (projection s c ρ 0) x v‖ ≤ ‖coordD s c x v‖ := by
    rw [a.coordD_eq hx 0, Prod.norm_mk]
    exact le_max_left _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
  erw [← s.induced.2,eq.mfderiv_eq,ContinuousLinearMap.comp_apply,metric_cast (a.recover hx),
    mfderiv_comp_apply x he hd]
  exact hl _ (a.in_ball hx) _

theorem Patch.horizontal_param (a : Patch s c ρ δ u q) (J : Model s.S ≃L[ℝ] Plane)
    {x : Model s.S} (hx : J x ∈ ball 0 δ) (v : Model s.S) :
    horizontalD (projection s c ρ 0) (q (J x)) (paramD (q ∘ J) x v) = J v := by
  let P := projection s c ρ 0
  have eq : P.base ∘ (q ∘ J) =ᶠ[𝓝 x] J := by
    filter_upwards [J.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hx)] with y hy
    exact a.left hy
  have hx' : q (J x) ∈ domain s c ρ := a.subset (mem_image_of_mem _ hx)
  have hd := ((a.chart.base 0).contMDiffAt
    (a.chart.opened.mem_nhds hx')).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ, Model s.S) s.S.model (q ∘ J) x :=
    ((a.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)).comp x
      J.differentiableAt.mdifferentiableAt
  have m := mfderiv_comp_apply x hd hq (show TangentSpace 𝓘(ℝ, Model s.S) x from v)
  have ee := eq.mfderiv_eq (I := 𝓘(ℝ, Model s.S)) (I' := 𝓘(ℝ, Plane))
  rw [mfderiv_eq_fderiv (f := ⇑J),J.fderiv] at ee
  exact m.symm.trans (congrArg (fun T => T (show TangentSpace 𝓘(ℝ, Model s.S) x from v)) ee)

theorem uniform_area {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧
    ∀ {M : Manifold} {g : RiemannianMetric M} {t : Sheet g}
      {e : OpenPartialHomeomorph Space M} {ρ L : ℝ} {u : Plane → ℝ} {q : Plane → t.S},
      Patch t e ρ δ u q → 0 < L → Lower g e L ρ → ∀ P,
      ENNReal.ofReal (b / L^2) ≤ area t P (q '' ball 0 δ) := by
  obtain ⟨b,hb,H⟩ := plane_model δ hδ
  refine ⟨b/4, by positivity, ?_⟩
  intro M g t e ρ L u q a hL hl P
  obtain ⟨J,hJ,hvol⟩ := H t.S.dim t.dim
  let U := J ⁻¹' ball (0 : Plane) δ
  have ho : IsOpen U := isOpen_ball.preimage J.continuous
  have hq : ContMDiffOn 𝓘(ℝ, Model t.S) t.S.model ∞ (q ∘ J) U :=
    a.smooth.comp J.contDiff.contDiffOn.contMDiffOn (fun _ hx => hx)
  have hi : InjOn (q ∘ J) U := a.left.injOn.comp J.injective.injOn (fun _ hx => hx)
  have hs : (q ∘ J) '' U ⊆ q '' ball 0 δ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨J x,hx,rfl⟩
  have hp : 0 < 1 / (4*L^2) := by positivity
  calc
    _ = ENNReal.ofReal (1 / (4*L^2)) * ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_mul hp.le]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (1 / (4*L^2)) * volume U := mul_le_mul_right hvol _
    _ ≤ _ := by
      apply area_lower t P ho _ hq hi _ a.opened hs
      intro x hx y hy
      have hd := (hq.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
      apply le_trans _ (density_in_chart t.g hd hy).le
      apply paramDensity_lower _ t.dim hp
      intro v
      have hx' : q (J x) ∈ domain t e ρ := a.subset (mem_image_of_mem _ hx)
      have h := a.chart.lower_bound hl hx' (paramD (q ∘ J) x v)
      rw [a.horizontal_param J hx] at h
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      apply (pow_le_pow_left₀ (norm_nonneg _) (hJ v) 2).trans
      rw [mul_assoc]
      exact h

end Lower

section UniformPatch
open P201Specs.Elliptic

theorem Patch.restrict {s : Sheet h} {c : OpenPartialHomeomorph Space N} {ρ δ : ℝ}
    {u : Plane → ℝ} {q : Plane → s.S} (a : Patch s c ρ δ u q) {r : ℝ} (hr : r ≤ δ) :
    Patch s c ρ r u q := by
  have sub : ball (0 : Plane) r ⊆ ball 0 δ := ball_subset_ball hr
  exact ⟨a.chart,a.smooth.mono sub,
    a.homeomorph.isOpen_image_symm_of_subset_target isOpen_ball sub,
    fun z hz => a.inside z (sub hz),fun z hz => a.graph z (sub hz)⟩

/-- Uniform graph estimates through order two, the elliptic equation in the
P201 conventions, and area of every smaller disk in the same coordinates. -/
theorem uniform_patch {R K ρ B : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ρ ∧ ∃ b : ℝ → ℝ, (∀ r > 0, 0 < b r) ∧
    ∀ {M : Manifold} {g : RiemannianMetric M} (t : Sheet g) (p : t.S)
      (c : OpenPartialHomeomorph Space M) (L : ℝ),
    0 < L → ChartData t c ρ → CoordinateBounds g c L ρ B → Lower g c L ρ →
    c 0 = t.f p → (∀ v, (coordD t c p v).2 = 0) →
    (∀ x ∈ portion t (t.f p) (R/L), A t x ≤ K*L) →
    ∃ (u : Plane → ℝ) (q : Plane → t.S),
    Patch t c ρ δ u q ∧ ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧
    fderiv ℝ u 0 = 0 ∧ q 0 = p ∧ InjOn q (ball 0 δ) ∧
    (∀ z ∈ ball 0 δ, (z,u z) ∈ ball (0 : Space) δ ∧ q z ∈ portion t (t.f p) (R/L) ∧
      ‖fderiv ℝ u z‖ ≤ 1/10 ∧ ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 4 * B * (1 + K)) ∧
    VariableSchauder.UniformlyEllipticOn (1/4) (principal t c ρ L q) (ball 0 δ) ∧
    (∀ z ∈ ball 0 δ, nondivergenceOperator (principal t c ρ L q) 0 0 u z =
      forcing t c L u q z) ∧
    ∀ r > 0, r ≤ δ → ∀ P, ENNReal.ofReal (b r / L^2) ≤ area t P (q '' ball 0 r) := by
  obtain ⟨δ,hδ,hs,H⟩ := uniform_disk hR hK hρ hB
  let b (r : ℝ) := if hr : 0 < r then (uniform_area hr).choose else 0
  have beq (r : ℝ) (hr : 0 < r) : b r = (uniform_area hr).choose := by
    unfold b; rw [dite_eq_left hr]
  refine ⟨δ,hδ,hs,b,fun r hr => ?_,?_⟩
  · rw [beq r hr]
    exact (uniform_area hr).choose_spec.1
  intro M g t p c L hL hc hb hl h0 htan hcurv
  obtain ⟨u,q,hu,hu0,hdu,hq,hp,hi,ho,est⟩ := H t p c L hL hc hb h0 htan hcurv
  have a : Patch t c ρ δ u q :=
    ⟨hc,hq,ho,fun z hz => ball_subset_ball (show δ ≤ ρ by linarith) (est z hz).1,
      fun z hz => (est z hz).2.1⟩
  refine ⟨u,q,a,hu,hu0,hdu,hp,hi,?_,a.elliptic hL hb.upper
    (fun z hz => (est z hz).2.2.2.1),a.pde L hu,?_⟩
  · exact fun z hz => ⟨(est z hz).1,(est z hz).2.2⟩
  intro r hr hr' P
  rw [beq r hr]
  exact (uniform_area hr).choose_spec.2 (a.restrict hr') hL hl P

end UniformPatch

section Assembly
open P201Specs.Elliptic

/-- A quarter unit of oscillation in squared rescaled curvature suffices,
including where the second form vanishes. -/
private theorem curvature_lower {x y L : ℝ} (hL : 0 < L) (hy : 0 ≤ y)
    (ho : |(y/L)^2 - (x/L)^2| ≤ 1/4) : x - L/2 ≤ y := by
  have hn := div_nonneg hy hL.le
  have hm : x/L ≤ y/L + 1/2 := by
    by_contra! ht
    have hs := pow_lt_pow_left₀ ht (by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith [(abs_le.mp ho).1]
  rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne'] at hm
  linarith

private theorem graph_in_ball {r : ℝ} {u : Plane → ℝ} (hr : 0 < r)
    (hu : ContDiffOn ℝ ∞ u (ball 0 r)) (h0 : u 0 = 0)
    (hs : ∀ z ∈ ball 0 r, ‖fderiv ℝ u z‖ ≤ 1/10) {z : Plane} (hz : z ∈ ball 0 r) :
    (z,u z) ∈ ball (0 : Space) (2*r) := by
  have hm := (convex_ball (0 : Plane) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    hs (mem_ball_self hr) hz
  rw [h0,sub_zero,sub_zero] at hm
  rw [mem_ball_zero_iff,Prod.norm_mk]
  have ht := mem_ball_zero_iff.mp hz
  exact max_lt (by linarith) (by linarith)

variable {s : Sheet h} {e : OpenPartialHomeomorph Space N} {ρ δ L : ℝ}
  {u : Plane → ℝ} {q : Plane → s.S}

/-- Identify the horizontal coordinate used in the trace formulas with the
derivative of the projection used to lift the disk. -/
theorem Patch.horizontal {z : Plane} (a : Patch s e ρ δ u q) (hz : z ∈ ball 0 δ)
    (v : Tangent s.S (q z)) :
    (mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) (q z) v).1 =
      horizontalD (projection s e ρ 0) (q z) v :=
  congrArg Prod.fst (a.chart.coordD_eq (a.subset (mem_image_of_mem _ hz)) 0 v)

/-- The two representations of the equation need agree only at the
evaluation point, since the operator is in nondivergence form. -/
private theorem change_principal {a b : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : VariableSchauder.UniformlyEllipticOn (1/4) a (ball 0 δ))
    {f g : Plane → ℝ} (he : ∀ z ∈ ball 0 δ, nondivergenceOperator a 0 0 u z = f z)
    (hb : ∀ z ∈ ball 0 δ, b z = a z) (hg : ∀ z ∈ ball 0 δ, g z = f z) :
    VariableSchauder.UniformlyEllipticOn (1/4) b (ball 0 δ) ∧
    ∀ z ∈ ball 0 δ, nondivergenceOperator b 0 0 u z = g z := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    rw [hb z hz]
    exact ha.1 z hz
  · intro z hz
    rw [hb z hz]
    exact ha.2 z hz
  · intro z hz
    rw [hg z hz,← he z hz]
    unfold nondivergenceOperator
    rw [hb z hz]

end Assembly
end IndexGeometry.GEO12.GraphPeak

namespace IndexGeometry.GEO12.Support
open Geometry GraphPeak P201Specs.Elliptic

set_option maxHeartbeats 2500000 in
/-- The chart radius, projection radius, compact range of coefficients and
interior radius are all fixed before selecting the sheet and the scale. -/
theorem graphs : GraphPeak.graphs := by
  intro M dim closed g R K hR hK
  obtain ⟨ρ,B,C,hρ,hB,charts⟩ := GraphCoordinates.coordinates M dim closed g
  obtain ⟨δ,hδ,hδρ,b,hb,patches⟩ := uniform_patch hR hK.le hρ hB
  obtain ⟨U,a,F,Q,ho,ha,hF,hQ,compactRange,ident⟩ := GraphIdentities.identities
  obtain ⟨V,hV,hVU,inV⟩ := compactRange |C 0| (abs_nonneg _)
  obtain ⟨r,C',hr,hrδ,interior⟩ := GraphInterior.interior ρ δ (4*B*(1+K))
    hρ hδ (by linarith) (by positivity) C V U hV ho hVU a F Q ha hF hQ
  refine ⟨r,b r,fun k => max (C k) (C' k),hr,hb r hr,?_⟩
  intro t p L hL curvature
  have hpos : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨T,e,W,iso,tan,sub,center,ex,reg,back,horiz,metricBounds,hw,hwBounds,
    tensors,covectors⟩ := charts t p L hL
  have chart : ChartData t e ρ := ⟨sub,reg,back⟩
  have bounds : CoordinateBounds g e L ρ B := by
    refine ⟨?_,fun y hy m hm => (covectors y hy m hm).1,
      fun y hy m hm => (covectors y hy m hm).2⟩
    intro x hx v
    rw [← (tensors x hx).1]
    exact (tensors x hx).2.2.2 v
  have lower : Lower g e L ρ := by
    intro x hx v
    rw [← (tensors x hx).1]
    exact (tensors x hx).2.2.1 v
  obtain ⟨u,q,patch,hu,hu0,hdu,hq0,hi,est,ell,eqn,vol⟩ :=
    patches t p e L hpos chart bounds lower center horiz curvature
  have data : IndexGeometry.GEO12.GraphIdentities.Data t L ρ δ e W u q :=
    ⟨dim,hL,sub,reg,back,fun x hx => (tensors x hx).1,fun x hx => (tensors x hx).2.1,
      hu,patch.smooth,patch.inside,patch.graph⟩
  let J := fun z => (W (z,u z), fderiv ℝ u z)
  let mat := fun z => Matrix.of fun i j => a i j (J z)
  have jets (z : Plane) (hz : z ∈ ball 0 δ) : J z ∈ V := by
    have ht := patch.inside z hz
    have hn := hwBounds 0 _ ht
    rw [norm_iteratedFDeriv_zero] at hn
    refine inV _ ⟨?_,(tensors _ ht).2.2.1,hn.trans (le_abs_self _),(est z hz).2.2.1⟩
    intro v w
    change (W (z,u z)).1 v w = (W (z,u z)).1 w v
    rw [(tensors _ ht).1,(tensors _ ht).1]
    exact congrArg (L^2 * ·) (g.symm _ _ _)
  have formulas (z : Plane) (hz : z ∈ ball 0 δ) :
      mat z = principal t e ρ L q z ∧ F (J z) = forcing t e L u q z ∧
      Q (J z, fderiv ℝ (fderiv ℝ u) z) = (A t (q z) / L)^2 := by
    have hid := ident t L ρ δ e W u q data z hz (hVU (jets z hz))
    simp only [patch.horizontal hz] at hid
    refine ⟨?_,hid.2.1,hid.2.2 (patch.hessian hz)⟩
    exact Matrix.ext fun i j => hid.1 i j
  obtain ⟨ell',eqn'⟩ := change_principal (b := mat) (g := fun z => F (J z)) ell eqn
    (fun z hz => (formulas z hz).1) (fun z hz => (formulas z hz).2.1)
  have slope := fun z hz => (est z hz).2.2.1
  have all := interior W u hw hwBounds hu hu0 slope
    (fun z hz => (est z hz).2.2.2) (fun z hz => (est z hz).1) jets ell' eqn'
  have smaller : ball (0 : Plane) r ⊆ ball 0 δ := ball_subset_ball hrδ
  have twice : ball (0 : Space) (2*r) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have small := patch.restrict hrδ
  refine ⟨T,e,u,q,iso,tan,twice.trans sub,fun z hz => ex z (twice hz),
    reg.mono twice,?_,hu.mono smaller,hu0,hdu,small.smooth,hq0,hi.mono smaller,
    small.opened,?_,vol r hr hrδ⟩
  · intro v w k z hz
    apply (metricBounds v w k z (twice hz)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)) (norm_nonneg w)
  intro z hz
  have hd := smaller hz
  obtain ⟨derivs,osc⟩ := all z hz
  refine ⟨graph_in_ball hr (hu.mono smaller) hu0 (fun y hy => slope y (smaller hy)) hz,
    small.graph z hz,(est z hd).2.1,slope z hd,
    fun k => (derivs k).trans (le_max_right _ _),?_⟩
  change |Q (J z, fderiv ℝ (fderiv ℝ u) z) - Q (J 0, fderiv ℝ (fderiv ℝ u) 0)| ≤ 1/4 at osc
  rw [(formulas z hd).2.2,(formulas 0 (mem_ball_self hδ)).2.2,hq0] at osc
  exact curvature_lower hpos (Real.sqrt_nonneg _) osc

theorem peak : GraphPeak.peak := peak_from_graphs graphs

end IndexGeometry.GEO12.Support
