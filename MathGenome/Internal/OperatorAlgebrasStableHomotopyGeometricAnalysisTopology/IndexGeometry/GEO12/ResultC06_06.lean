import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Pullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeHeatSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeHeatExistence

/-!
# C06.06. Time-dependent pullback and change of gauge

`tensor` and `gauge` give the two variation formulas. `gauge_of_smooth` derives
the first-jet velocity used by `gauge` from joint smoothness in space and time.

`strictParabolic` computes the gauge-fixed operator in a local frame.
`GaugeHeat.fixed_exists` applies C06.05 to the resulting system on the real
bundle of perturbations. `undo_fixed` solves the gauge ODE on the given
solution interval. The theorem `heat` combines the two constructions.
-/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.C606
open Gauge Geometry C601
open GaugeHeat (spatial_mul spatial_congr conjugate_derivative adjoint_covariance
  canonical_curvature chi_skew chi_transition real_dir entry projected diff_ev_smooth
  covB covB_eval derivativeB derivativeB_apply chi_entry leftSlot leftSlot_apply twoLin
  chartGram chartGram_positive inverse_metric_smooth)

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem tensor : tensorLaw := Pullback.identity

variable {M : Manifold} {r : ℕ} {U : Set M} {x : M}

lemma logarithmic {g b : M → Mat r} (o : IsOpen U) (hx : x ∈ U)
    (hg : FrameChange U g) (hb : SmoothMatrix U b) (v : Tangent M x) :
    let η := fun y => (g y)ᴴ * b y
    diff b x v = diff g x v * η x + g x * diff η x v := by
  intro η
  have hs : S x g := fun i j => (hg.1 i j).contMDiffAt (o.mem_nhds hx)
  have ht : S x b := fun i j => (hb i j).contMDiffAt (o.mem_nhds hx)
  have e : b =ᶠ[𝓝 x] g * η := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp only [Pi.mul_apply, η, ← mul_assoc, (hg.2 y hy).2, one_mul]
  exact (spatial_congr e v).trans (spatial_mul hs (show S x η from hs.star.times ht) v)

lemma inverse_velocity {I : Set ℝ} {t : ℝ} {g : ℝ → Mat r} {b : Mat r}
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) (hg : ∀ u ∈ I, Unitary (g u))
    (h : HasDerivWithinAt g b I t) :
    HasDerivWithinAt (fun u => (g u)ᴴ) (-((g t)ᴴ * b) * (g t)ᴴ) I t := by
  have d : HasDerivWithinAt (fun u => (g u)ᴴ) bᴴ I t := h.star
  have c : HasDerivWithinAt (fun _ => (1 : Mat r)) (bᴴ * g t + (g t)ᴴ * b) I t :=
    (d.mul h).congr (fun u h' => (hg u h').1.symm) (hg t ht).1.symm
  have e := (c.derivWithin hu).symm.trans ((hasDerivWithinAt_const t I (1 : Mat r)).derivWithin hu)
  rw [← eq_neg_of_add_eq_zero_left e, mul_assoc, (hg t ht).2, mul_one]
  exact d

lemma variation_algebra (G H A a D b η d : Mat r)
    (h : H * G = 1) (hb : G * η = b) :
    ((-η * H * A + H * a) * G + H * A * b) +
      (-η * H * D + H * (D * η + G * d)) =
    H * a * G + (d + (H * A * G + H * D) * η - η * (H * A * G + H * D)) := by
  rw [← hb, mul_add H (D * η), ← mul_assoc H G d, h, one_mul]
  noncomm_ring

theorem gauge : gaugeLaw := by
  intro M r U o I t ht hu g b hg hb A x hx v a ha η B
  obtain ⟨d, dd⟩ := hb.2 x hx
  have di := inverse_velocity ht hu (fun u h => (hg u h).2 x hx) d
  have res := ((di.mul ha).mul d).add (di.mul (dd v))
  have un := (hg t ht).2 x hx
  have e := variation_algebra (g t x) (g t x)ᴴ (part (A t) x v) a (diff (g t) x v)
    (b x) (η x) (diff η x v) un.1 (by simp [η, ← mul_assoc, un.2])
  rw [logarithmic o hx (hg t ht) hb.1 v] at res
  unfold B transform
  rw [← e]
  exact res

lemma cancel {I : Set ℝ} {t : ℝ} {g : ℝ → M → Mat r} {χ : M → Mat r}
    (o : IsOpen U) (hx : x ∈ U) (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t)
    (hg : ∀ u ∈ I, FrameChange U (g u)) (hs : SmoothMatrix U χ)
    (hv : GaugeVelocity U I g t (χ * g t)) (A : ℝ → Form M r 1)
    (v : Tangent M x) (Y : Mat r)
    (ha : HasDerivWithinAt (fun u => part (A u) x v)
      (-Y - (diff χ x v + part (A t) x v * χ x - χ x * part (A t) x v)) I t) :
    HasDerivWithinAt (fun u => transform (A u) (g u) x v)
      (-((g t x)ᴴ * Y * g t x)) I t := by
  let η := fun y => (g t y)ᴴ * (χ * g t) y
  have sg : S x (g t) := fun i j => ((hg t ht).1 i j).contMDiffAt (o.mem_nhds hx)
  have sb : S x (χ * g t) := fun i j => (hv.1 i j).contMDiffAt (o.mem_nhds hx)
  have sc : S x χ := fun i j => (hs i j).contMDiffAt (o.mem_nhds hx)
  have d := conjugate_derivative o hx (hg t ht) sc (show S x η from sg.star.times sb)
    (fun y _ => (mul_assoc _ _ _).symm) (A t) v
  have h := gauge o I t ht hu g _ hg hv A x hx v _ ha
  dsimp only at d h
  rw [d, mul_sub, sub_mul, mul_neg, neg_mul, sub_add_cancel] at h
  exact h

lemma curvature_unique {A : Form M r 1} {F H : Form M r 2}
    (hf : Curvature U A F) (hh : Curvature U A H) (hx : x ∈ U) :
    F x = H x := by
  ext v : 1
  rw [hf.2 x hx, hh.2 x hx]

def change (A : ℝ → LocalForms M r) (g : ℝ → M → M → Mat r) :
    ℝ → LocalForms M r := fun t a => transformed (A t a) (g t a)

lemma undo {P : Frames M r} {m : RiemannianMetric M} {A₀ : LocalForms M r}
    {I : Set ℝ} {A : ℝ → LocalForms M r} {g : ℝ → M → M → Mat r}
    (hi : UniqueDiffOn ℝ I) (ha : Flow P m A₀ true I A)
    (hg : ∀ t ∈ I, ∀ a, FrameChange (P.patch a) (g t a))
    (hs : ∀ t ∈ I, ∀ a, SmoothMatrix (P.patch a) (chi m (A₀ a) (A t a)))
    (hv : ∀ t ∈ I, ∀ a, GaugeVelocity (P.patch a) I (fun u => g u a) t
      (chi m (A₀ a) (A t a) * g t a))
    (hp : PathOn P I (change A g))
    (h0 : ∀ a x, x ∈ P.patch a → change A g 0 a x = A₀ a x) :
    Flow P m A₀ false I (change A g) := by
  refine ⟨hp, h0, ?_⟩
  intro t ht a
  have o := P.opened a
  have hA := ((ha.1.1 t ht).1 a).1
  have hB := ((hp.1 t ht).1 a).1
  obtain ⟨F, hF, d⟩ := ha.2.2 t ht a
  have hH := canonical_curvature o hB
  refine ⟨_, hH, ?_⟩
  intro x hx v
  have hc (y) (hy : y ∈ P.patch a) (u w : Tangent M y) :
      C601.F o hB y ![u,w] = (g t a y)ᴴ * F y ![u,w] * g t a y := by
    rw [hH.2 y hy, curvature_unique hF (canonical_curvature o hA) hy]
    exact cov o hA hy (hg t ht a) u w
  have adj := adjoint_covariance (A := A t a) (B := change A g t a)
    o hx (hg t ht a) (fun _ => rfl) hF.1 hH.1 hc m v
  simp only [Bool.false_eq_true, ↓reduceIte, adj]
  exact cancel (g := fun u => g u a) o hx ht (hi t ht) (fun u h => hg u h a)
    (hs t ht a) (hv t ht a) (fun u => A u a) v (adjointTwo m (A t a) F x v) (d x hx v)

lemma conserved_pairing {T : ℝ} (hT : 0 < T) {χ g h : ℝ → Mat r}
    (skew : ∀ t ∈ Icc 0 T, (χ t)ᴴ = -χ t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t)
    (dh : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (χ t * h t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, (g t)ᴴ * h t = (g 0)ᴴ * h 0 := by
  have hd (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => (g s)ᴴ * h s) 0 (Icc 0 T) t := by
    have e : HasDerivWithinAt (fun s => (g s)ᴴ) (χ t * g t)ᴴ (Icc 0 T) t := (dg t ht).star
    have d := e.mul (dh t ht)
    rw [Matrix.conjTranspose_mul, skew t ht, mul_neg, neg_mul, mul_assoc, neg_add_cancel] at d
    exact d
  exact constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableWithinAt)
    (fun t ht => (hd t (mem_Icc_of_Ico ht)).derivWithin
      (uniqueDiffOn_Icc hT _ (mem_Icc_of_Ico ht)))

lemma unitary_solution {T : ℝ} (hT : 0 < T) {χ g : ℝ → Mat r}
    (skew : ∀ t ∈ Icc 0 T, (χ t)ᴴ = -χ t) (h0 : g 0 = 1)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, Unitary (g t) := by
  intro t ht
  have d := conserved_pairing hT skew dg dg t ht
  rw [h0, Matrix.conjTranspose_one, one_mul] at d
  exact ⟨d, mul_eq_one_comm.mp d⟩

def Evolves (T : ℝ) (χ g : ℝ → Mat r) :=
  g 0 = 1 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t

open D13Unified.Ch06.LinearVolterra in
lemma solve_fiber {T : ℝ} (hT : 0 < T) {χ : ℝ → Mat r}
    (hc : ContinuousOn χ (Icc 0 T)) (skew : ∀ t ∈ Icc 0 T, (χ t)ᴴ = -χ t) :
    ∃ g, Evolves T χ g ∧ (∀ t ∈ Icc 0 T, Unitary (g t)) ∧
      ∀ h, Evolves T χ h → EqOn h g (Icc 0 T) := by
  let L := fun t => ContinuousLinearMap.mul ℝ (Mat r) (χ t)
  have hL : ContinuousOn L (Icc 0 T) :=
    (ContinuousLinearMap.mul ℝ (Mat r)).continuous.comp_continuousOn hc
  have hz : ContinuousOn (fun _ : ℝ => (0 : Mat r)) (Icc 0 T) := continuousOn_const
  have ht : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨g,hg,huniq⟩ := existence 0 T 0 L _ 1 ht hL hz
  obtain ⟨_,h0,hd⟩ := (differential_equivalence 0 T 0 L _ 1 g ht hL hz).mp hg
  simp only [add_zero] at hd
  refine ⟨g, ⟨h0,hd⟩, unitary_solution hT skew h0 hd, ?_⟩
  intro h hh
  apply huniq
  apply (differential_equivalence 0 T 0 L _ 1 h ht hL hz).mpr
  refine ⟨fun t h' => (hh.2 t h').continuousWithinAt, hh.1, ?_⟩
  intro t h'
  rw [add_zero]
  exact hh.2 t h'

lemma evolve_conjugate {T : ℝ} {χ ψ g : ℝ → Mat r} {u : Mat r}
    (hu : Unitary u) (he : ∀ t ∈ Icc 0 T, ψ t = uᴴ * χ t * u)
    (hg : Evolves T χ g) : Evolves T ψ (fun t => uᴴ * g t * u) := by
  constructor
  · simp only [hg.1, mul_one, hu.1]
  intro t ht
  have h := ((hg.2 t ht).const_mul uᴴ).mul_const u
  rw [he t ht, ← mul_assoc, ← mul_assoc, mul_assoc (uᴴ * χ t) u uᴴ, hu.2, mul_one,
    mul_assoc uᴴ (χ t) (g t)]
  exact h

lemma solve_patches {T : ℝ} (hT : 0 < T) (P : Frames M r) (χ : ℝ → M → M → Mat r)
    (hc : ∀ a x, x ∈ P.patch a → ContinuousOn (fun t => χ t a x) (Icc 0 T))
    (skew : ∀ a x, x ∈ P.patch a → ∀ t ∈ Icc 0 T, (χ t a x)ᴴ = -χ t a x)
    (he : ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
      χ t b x = (P.τ a b x)ᴴ * χ t a x * P.τ a b x) :
    ∃ g : ℝ → M → M → Mat r,
      (∀ a x, x ∈ P.patch a → Evolves T (fun t => χ t a x) (fun t => g t a x) ∧
        ∀ t ∈ Icc 0 T, Unitary (g t a x)) ∧
      ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
        g t b x = (P.τ a b x)ᴴ * g t a x * P.τ a b x := by
  classical
  have ex (a x) (hx : x ∈ P.patch a) := solve_fiber hT (hc a x hx) (skew a x hx)
  choose f hf using ex
  let g := fun t a x => if hx : x ∈ P.patch a then f a x hx t else 1
  refine ⟨g, ?_, ?_⟩
  · intro a x hx
    simp only [g, dite_eq_left hx]
    exact ⟨(hf a x hx).1,(hf a x hx).2.1⟩
  intro a b x hx t ht
  simp only [g, dite_eq_left hx.1, dite_eq_left hx.2]
  exact ((hf b x hx.2).2.2 _ (evolve_conjugate ((P.unitary a b).2 x hx)
    (he a b x hx) (hf a x hx.1).1) ht).symm

lemma gauge_ode {T : ℝ} (hT : 0 < T) {P : Frames M r} {m : RiemannianMetric M}
    {A₀ : LocalForms M r} {A : ℝ → LocalForms M r}
    (h₀ : Connection P A₀) (ha : Flow P m A₀ true (Icc 0 T) A)
    (hc : ∀ a x, x ∈ P.patch a →
      ContinuousOn (fun t => chi m (A₀ a) (A t a) x) (Icc 0 T)) :
    ∃ g : ℝ → M → M → Mat r,
      (∀ a x, x ∈ P.patch a →
        Evolves T (fun t => chi m (A₀ a) (A t a) x) (fun t => g t a x) ∧
        ∀ t ∈ Icc 0 T, Unitary (g t a x)) ∧
      ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
        g t b x = (P.τ a b x)ᴴ * g t a x * P.τ a b x :=
  solve_patches hT P (fun t a => chi m (A₀ a) (A t a)) hc
    (fun a _ hx t ht => chi_skew (P.opened a) hx (h₀.1 a) ((ha.1.1 t ht).1 a) m)
    (fun a b _ hx t ht => chi_transition h₀ (ha.1.1 t ht) m a b hx)

open Manifold in
lemma diff_adjoint {f : M → Mat r} (hf : S x f) (v : Tangent M x) :
    diff (fun y => (f y)ᴴ) x v = (diff f x v)ᴴ := by
  ext i j
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have d := mvfderiv_comp_apply x ((c.differentiable _).mdifferentiableAt)
    (hf.md j i) v
  rw [mvfderiv_eq_fderiv, c.hasFDerivAt.fderiv] at d
  exact d

lemma diff_one (v : Tangent M x) :
    diff (fun _ => (1 : Mat r)) x v = 0 := by
  ext i j
  exact DFunLike.congr_fun (mvfderiv_const (I := M.model) (x := x) ((1 : Mat r) i j)) v

lemma transform_skew {A : Form M r 1} {g : M → Mat r} (o : IsOpen U)
    (ha : Potential U A) (hg : FrameChange U g) (hx : x ∈ U) (v : Tangent M x) :
    (transform A g x v)ᴴ = -transform A g x v := by
  have sg : S x g := fun i j => (hg.1 i j).contMDiffAt (o.mem_nhds hx)
  have eq : (fun y => (g y)ᴴ) * g =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [o.mem_nhds hx] with y hy using (hg.2 y hy).1
  have d := spatial_congr eq v
  rw [spatial_mul sg.star sg, diff_adjoint sg, diff_one] at d
  have sk : (part A x v)ᴴ = -part A x v := ha.2 x hx _
  unfold transform
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, sk,
    eq_neg_of_add_eq_zero_left d]
  noncomm_ring

lemma transform_product {g h : M → Mat r} (sg : S x g) (sh : S x h)
    (ug : Unitary (g x)) (A : Form M r 1) (v : Tangent M x) :
    transform (transformed A g) h x v = transform A (g*h) x v := by
  change (h x)ᴴ * transform A g x v * h x + _ = _
  unfold transform
  rw [spatial_mul sg sh, Pi.mul_apply, Matrix.conjTranspose_mul]
  have e : (h x)ᴴ * (g x)ᴴ * (g x * diff h x v) = (h x)ᴴ * diff h x v := by
    rw [mul_assoc, ← mul_assoc (g x)ᴴ, ug.1, one_mul]
  rw [mul_add ((h x)ᴴ * (g x)ᴴ), e]
  noncomm_ring

lemma change_initial {A A₀ : Form M r 1} {g : M → Mat r} (o : IsOpen U)
    (hx : x ∈ U) (ha : A x = A₀ x) (hg : ∀ y ∈ U, g y = 1) :
    transformed A g x = A₀ x := by
  have d : g =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [o.mem_nhds hx] with y hy using hg y hy
  ext v : 1
  rw [alt1, alt1]
  change transform A g x (v 0) = _
  simp only [transform, spatial_congr d, diff_one, hg x hx, Matrix.conjTranspose_one,
    one_mul, mul_one, add_zero, part, ha]

lemma frame_smooth {g : M → Mat r} (o : IsOpen U) (hg : FrameChange U g)
    (hx : x ∈ U) : S x g := fun i j => (hg.1 i j).contMDiffAt (o.mem_nhds hx)

lemma change_potential {A : Form M r 1} {g : M → Mat r} (o : IsOpen U)
    (ha : Potential U A) (hg : FrameChange U g) : Potential U (transformed A g) := by
  constructor
  · intro V op sub X hX i j y hy
    have sg := frame_smooth o hg (sub hy)
    have sx : VF y (X 0) := (hX 0).contMDiffAt (op.mem_nhds hy)
    have sa : S y (ev A (X 0)) := fun k l =>
      (ha.1 V op sub (fun _ => X 0) (fun _ => hX 0) k l).contMDiffAt (op.mem_nhds hy)
    have sm := ((sg.star.times sa).times sg).plus (sg.star.times (sg.along sx))
    simp_rw [alt1]
    exact (sm i j).contMDiffWithinAt
  · intro y hy v
    rw [alt1]
    exact transform_skew o ha hg hy _

lemma change_connection {P : Frames M r} {A : LocalForms M r} {g : M → M → Mat r}
    (hA : Connection P A) (hg : ∀ a, FrameChange (P.patch a) (g a))
    (he : ∀ a b y, y ∈ P.patch a ∩ P.patch b →
      g b y = (P.τ a b y)ᴴ * g a y * P.τ a b y) :
    Connection P (fun a => transformed (A a) (g a)) := by
  refine ⟨fun a => change_potential (P.opened a) (hA.1 a) (hg a), ?_⟩
  intro a b y hy v
  have op := (P.opened a).inter (P.opened b)
  have st := frame_smooth op (P.unitary a b) hy
  have sa := frame_smooth (P.opened a) (hg a) hy.1
  have sb := frame_smooth (P.opened b) (hg b) hy.2
  have eq : P.τ a b * g b =ᶠ[𝓝 y] g a * P.τ a b := by
    filter_upwards [op.mem_nhds hy] with z hz
    simp only [Pi.mul_apply, he a b z hz, ← mul_assoc, ((P.unitary a b).2 z hz).2, one_mul]
  have e : transform (A b) (g b) y v =
      transform (transformed (A a) (P.τ a b)) (g b) y v := by
    unfold transform
    rw [hA.2 a b y hy]
    rfl
  change transform (A b) (g b) y v = _
  rw [e, transform_product st sb ((P.unitary a b).2 y hy),
    transform_product sa st ((hg a).2 y hy.1)]
  unfold transform
  rw [spatial_congr eq, eq.eq_of_nhds]

variable {I : Set ℝ} {f g : ℝ → M → Mat r}

lemma SmoothTime.slice (h : SmoothTime I U f) {t} (ht : t ∈ I) : SmoothMatrix U (f t) :=
  fun i j => (h i j).comp (f := fun y : M => (t,y))
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨ht,hy⟩)

lemma SmoothTime.times (h : SmoothTime I U f) (k : SmoothTime I U g) :
    SmoothTime I U (fun t => f t * g t) := by
  intro i j
  simp only [Pi.mul_apply, Matrix.mul_apply]
  apply contMDiffOn_finsetSum (f := fun l (z : ℝ × M) => f z.1 z.2 i l * g z.1 z.2 l j)
  intro l _
  intro p hp
  have a := h i l p hp
  have b := k l j p hp
  exact contMDiffWithinAt_iff.mpr ⟨a.continuousWithinAt.mul b.continuousWithinAt,
    (contMDiffWithinAt_iff.mp a).2.mul (contMDiffWithinAt_iff.mp b).2⟩

lemma SmoothTime.adj (h : SmoothTime I U f) :
    SmoothTime I U (fun t y => (f t y)ᴴ) :=
  fun i j => Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn (h j i)

lemma SmoothTime.along (h : SmoothTime I U f) (hi : UniqueDiffOn ℝ I)
    (o : IsOpen U) {X : TangentField M} (hx : VectorFieldOn M U X) :
    SmoothTime I U (fun t => dir X (f t)) := by
  intro i j
  let J := (𝓘(ℝ, ℝ).prod M.model)
  let Y : ℝ × M → TangentBundle J (ℝ × M) := fun p => ⟨p,(0,X p.2)⟩
  have hY : ContMDiffOn J J.tangent ∞ Y (I ×ˢ U) := by
    have z : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun t : ℝ => (⟨t,0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := M.model)
      (M := ℝ) (M' := M)).comp_contMDiffOn
        ((z.comp_contMDiffOn contMDiffOn_fst).prodMk
          (hx.comp contMDiffOn_snd (fun _ hp => hp.2)))
  have u : UniqueMDiffOn J (I ×ˢ U) := hi.uniqueMDiffOn.prod o.uniqueMDiffOn
  have hm := (h i j).contMDiffOn_tangentMapWithin (m := ∞) (by simp) u
  apply ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp_contMDiffOn
    (hm.comp hY (fun _ hp => hp))).congr
  rintro ⟨t,y⟩ hp
  have inc : MDifferentiableWithinAt M.model J (fun w : M => (t,w)) U y :=
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt
  have d := mfderivWithin_comp y (f := fun w : M => (t,w))
    ((h i j).mdifferentiableOn (by simp) (t,y) hp) inc (fun _ hw => ⟨hp.1,hw⟩)
    (o.uniqueMDiffOn y hp.2)
  rw [mfderivWithin_of_mem_nhds (o.mem_nhds hp.2),
    mfderivWithin_of_mem_nhds (o.mem_nhds hp.2), mfderiv_prod_right] at d
  exact DFunLike.congr_fun d (X y)

lemma change_path {P : Frames M r} {A : ℝ → LocalForms M r} {G : ℝ → M → M → Mat r}
    (hi : UniqueDiffOn ℝ I) (ha : PathOn P I A)
    (hs : ∀ a, SmoothTime I (P.patch a) (fun t => G t a))
    (hu : ∀ t ∈ I, ∀ a x, x ∈ P.patch a → Unitary (G t a x))
    (he : ∀ t ∈ I, ∀ a b y, y ∈ P.patch a ∩ P.patch b →
      G t b y = (P.τ a b y)ᴴ * G t a y * P.τ a b y) :
    PathOn P I (change A G) := by
  refine ⟨fun t ht => change_connection (ha.1 t ht)
    (fun a => ⟨(hs a).slice ht, hu t ht a⟩) (he t ht), ?_⟩
  intro a V op sub X hx
  have s : SmoothTime I V (fun t => G t a) :=
    fun i j => (hs a i j).mono (prod_mono Subset.rfl sub)
  have p := (s.adj.times (ha.2 a V op sub X hx)).times s
  have q := s.adj.times (s.along hi op hx)
  exact fun i j => (p i j).add (q i j)

lemma SmoothTime.time_continuous (h : SmoothTime I U f) (hx : x ∈ U) :
    ContinuousOn (fun t => f t x) I := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_matrix
  intro i j
  have q : ContinuousOn (fun t => f t x i j) I :=
    (h i j).continuousOn.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht,hx⟩)
  exact continuousOn_iff_continuous_restrict.mp q

open Transport.Native

lemma chart_vf {a : M} (hx : x ∈ (extChartAt M.model a).source) (i : Fin M.dim) :
    VF x (coordField a i) :=
  (extend_smooth a (basis a i)).contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hx)

lemma chart_curvature {A : Form M r 1} {F : Form M r 2} {a : M}
    (o : IsOpen U) (hx : x ∈ U) (hy : x ∈ (extChartAt M.model a).source)
    (ha : Potential U A) (hf : Curvature U A F) (i j : Fin M.dim) :
    F x ![chartFrame a x i,chartFrame a x j] =
      partialAt a i (coeff a A j) x - partialAt a j (coeff a A i) x +
        coeff a A i x * coeff a A j x - coeff a A j x * coeff a A i x := by
  rw [curvature_unique hf (canonical_curvature o ha.1) hx,
    Feq o ha.1 hx ((chart_vf hy i).mdifferentiableAt (by simp))
      ((chart_vf hy j).mdifferentiableAt (by simp)) _ rfl rfl]
  unfold R
  rw [lev A (Geometry.bracket _ _), show Geometry.bracket (coordField a i) (coordField a j) x = 0
    from TensorCalculus.bracket_extend a _ _ x hy, map_zero, sub_zero]
  rfl

lemma real_twice {f : M → Mat r} (h : ∀ᶠ y in 𝓝 x, S y f)
    (X Y : TangentField M) (hy : VF x Y) (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    c (dir X (dir Y f) x i j) = act X (act Y (fun y => c (f y i j))) x := by
  have eq : (fun y => c (dir Y f y i j)) =ᶠ[𝓝 x] act Y (fun y => c (f y i j)) :=
    h.mono fun _ hs => real_dir hs Y c i j
  rw [real_dir (h.self_of_nhds.along hy)]
  exact DFunLike.congr_fun eq.mfderiv_eq (X x)

lemma chart_commute {a : M} {f : M → Mat r} (hx : x ∈ (extChartAt M.model a).source)
    (h : ∀ᶠ y in 𝓝 x, S y f) (i j : Fin M.dim) :
    partialAt a i (partialAt a j f) x = partialAt a j (partialAt a i f) x := by
  obtain ⟨V,hV,op,hxV⟩ := mem_nhds_iff.mp
    (inter_mem ((isOpen_extChartAt_source a).mem_nhds hx) h)
  have hv (k) : VectorFieldOn M V (coordField a k) :=
    (extend_smooth a (basis a k)).mono (fun _ hy => (hV hy).1)
  ext l n : 1
  have he (c : ℂ →L[ℝ] ℝ) :
      c (dir (coordField a i) (dir (coordField a j) f) x l n) =
      c (dir (coordField a j) (dir (coordField a i) f) x l n) := by
    have sc : ScalarOn M V (fun y => c (f y l n)) :=
      fun y hy => (c.contDiff.contDiffAt.comp_contMDiffAt ((hV hy).2 l n)).contMDiffWithinAt
    rw [real_twice h _ _ (chart_vf hx j), real_twice h _ _ (chart_vf hx i)]
    apply sub_eq_zero.mp
    rw [act_commute op hxV sc (hv i) (hv j)]
    unfold act d
    rw [show Geometry.bracket (coordField a i) (coordField a j) x = 0
      from TensorCalculus.bracket_extend a _ _ x hx, map_zero]
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

lemma coeff_smooth {a : M} {A : Form M r 1} (o : IsOpen U) (hx : x ∈ U)
    (hy : x ∈ (extChartAt M.model a).source) (ha : Potential U A) (i : Fin M.dim) :
    ∀ᶠ y in 𝓝 x, S y (coeff a A i) := by
  filter_upwards [o.mem_nhds hx, (isOpen_extChartAt_source a).mem_nhds hy] with y hu hv
  apply evS (X := coordField a i) o ha.1 hu
  filter_upwards [(isOpen_extChartAt_source a).mem_nhds hv] with z hz using chart_vf hz i

def curvatureCoeff (a : M) (F : Form M r 2) (j k : Fin M.dim) (x : M) :=
  F x ![chartFrame a x j, chartFrame a x k]

/-- The mixed second derivatives cancel before tracing. The remaining
commutator terms only involve the first jet of A. -/
lemma principal_cancellation {a : M} {A : Form M r 1} {F : Form M r 2}
    (o : IsOpen U) (hx : x ∈ U) (hy : x ∈ (extChartAt M.model a).source)
    (ha : Potential U A) (hf : Curvature U A F) (i j k : Fin M.dim) :
    let b := coeff a A
    let D := partialAt (r := r) a
    D i (curvatureCoeff a F j k) x + D k (D i (b j)) x =
      D i (D j (b k)) x +
        (D i (b j) x * b k x + b j x * D i (b k) x -
          (D i (b k) x * b j x + b k x * D i (b j) x)) := by
  intro b D
  have s (l) : ∀ᶠ y in 𝓝 x, S y (b l) := coeff_smooth o hx hy ha l
  have p (l) := (s l).self_of_nhds
  have q (l n) : S x (D l (b n)) := (p n).along (chart_vf hy l)
  have eq : curvatureCoeff a F j k =ᶠ[𝓝 x]
      (D j (b k) - D k (b j)) + b j * b k - b k * b j := by
    filter_upwards [o.mem_nhds hx, (isOpen_extChartAt_source a).mem_nhds hy]
      with y hu hv using chart_curvature o hu hv ha hf j k
  have ds := (q j k).minus (q k j)
  have sj := (p j).times (p k)
  have sk := (p k).times (p j)
  have e : D i (curvatureCoeff a F j k) x =
      (D i (D j (b k)) x - D i (D k (b j)) x +
        (D i (b j) x * b k x + b j x * D i (b k) x)) -
          (D i (b k) x * b j x + b k x * D i (b j) x) := by
    have de := dir_congr (X := coordField a i) eq
    rw [dir_sub (ds.plus sj).md sk.md, dir_add ds.md sj.md,
      dir_sub (q j k).md (q k j).md, dir_mul (p j) (p k), dir_mul (p k) (p j)] at de
    exact de
  have mixed : D i (D k (b j)) x = D k (D i (b j)) x := chart_commute hy (s j) i k
  rw [e, mixed]
  abel

section Divergence
open TensorCalculus

variable {A A₀ : Form M r 1}

lemma chart_positive (m : RiemannianMetric M) {a : M}
    (hx : x ∈ (extChartAt M.model a).source) (ξ : Model M) (hξ : ξ ≠ 0) :
    let G := (Matrix.of fun i j => m.g x (chartFrame a x i) (chartFrame a x j))⁻¹
    0 < ∑ i, ∑ j, G i j * ξ i * ξ j := by
  have p := (chartGram_positive m hx).inv.dotProduct_mulVec_pos hξ
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm,
    mul_left_comm, mul_assoc, chartGram] using p

lemma coframe_inverse (m : RiemannianMetric M) {a : M}
    (hx : x ∈ (extChartAt M.model a).source) (v : Tangent M x) (i : Fin M.dim) :
    coframe a i x v =
      ∑ j, (chartGram m a x)⁻¹ i j * m.g x v (chartFrame a x j) := by
  let G := chartGram m a x
  let z := fun k => coframe a k x v
  have eq (j) : m.g x v (chartFrame a x j) = (G.mulVec z) j := by
    rw [m.symm]
    conv_lhs => rhs; rw [← coframe_span hx v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, G,
      chartGram, Matrix.of_apply, z, mul_comm]
    rfl
  simp_rw [eq]
  change z i = (G⁻¹.mulVec (G.mulVec z)) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G
    (isUnit_iff_ne_zero.mpr (chartGram_positive m hx).det_pos.ne'), Matrix.one_mulVec]

lemma contract_chart (m : RiemannianMetric M) {a : M}
    (hx : x ∈ (extChartAt M.model a).source) (B : BilinearField M) :
    contraction m B x = ∑ i, ∑ j,
      (chartGram m a x)⁻¹ i j * B x (chartFrame a x i) (chartFrame a x j) := by
  rw [contraction_chart m B hx]
  simp_rw [coframe_inverse m hx, raise_pair]
  rfl

def divergenceTerm (m : RiemannianMetric M) (B b : Form M r 1) (a : M)
    (i j : Fin M.dim) (x : M) : Mat r :=
  partialAt a i (C606.coeff a b j) x +
    C606.coeff a B i x * C606.coeff a b j x -
    C606.coeff a b j x * C606.coeff a B i x -
    part b x (nabla m (coordField a i) (coordField a j) x)

lemma chi_chart (m : RiemannianMetric M) {a : M} (o : IsOpen U) (hx : x ∈ U)
    (hy : x ∈ (extChartAt M.model a).source) (h₀ : Potential U A₀) (ha : Potential U A) :
    chi m A₀ A x = -(∑ i, ∑ j,
      (chartGram m a x)⁻¹ i j • divergenceTerm m A₀ (A - A₀) a i j x) := by
  let V := U ∩ (extChartAt M.model a).source
  have op : IsOpen V := o.inter (isOpen_extChartAt_source a)
  have hv : x ∈ V := ⟨hx,hy⟩
  have s (i) : VectorFieldOn M V (coordField a i) :=
    (extend_smooth a (basis a i)).mono inter_subset_right
  ext k l : 1
  have e (c : ℂ →L[ℝ] ℝ) : entry c k l (chi m A₀ A x) =
      entry c k l (-(∑ i, ∑ j,
        (chartGram m a x)⁻¹ i j • divergenceTerm m A₀ (A - A₀) a i j x)) := by
    rw [chi_entry m o hx h₀ ha, contract_chart m hy]
    simp only [map_neg, map_sum, map_smul, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((chartGram m a x)⁻¹ i j * ·)
      (derivativeB_apply m o h₀ ha c k l op inter_subset_left hv (s i) (s j))
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

end Divergence

lemma SmoothTime.minus (h : SmoothTime I U f) (k : SmoothTime I U g) :
    SmoothTime I U (fun t => f t - g t) := fun i j => (h i j).sub (k i j)

lemma SmoothTime.plus (h : SmoothTime I U f) (k : SmoothTime I U g) :
    SmoothTime I U (fun t => f t + g t) := fun i j => (h i j).add (k i j)

lemma SmoothTime.scale {b : M → ℝ} (h : SmoothTime I U f) (k : ScalarOn M U b) :
    SmoothTime I U (fun t x => b x • f t x) := by
  intro i j
  have a : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => b z.2) (I ×ˢ U) :=
    k.comp contMDiffOn_snd (fun _ hz => hz.2)
  exact a.smul (h i j)

lemma SmoothTime.total {ι : Type} [Fintype ι] {b : ι → ℝ → M → Mat r}
    (h : ∀ l, SmoothTime I U (b l)) :
    SmoothTime I U (fun t x => ∑ l, b l t x) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact contMDiffOn_finsetSum (f := fun l (z : ℝ × M) => b l z.1 z.2 i j)
    fun l _ => h l i j

variable {P : Frames M r} {A : ℝ → LocalForms M r} {A₀ : LocalForms M r}

lemma divergenceTerm_smooth (hi : UniqueDiffOn ℝ I) (ha : PathOn P I A)
    (h₀ : Connection P A₀) (m : RiemannianMetric M) (a b : M) (i j : Fin M.dim) :
    SmoothTime I (P.patch b ∩ (extChartAt M.model a).source)
      (fun t => divergenceTerm m (A₀ b) (A t b - A₀ b) a i j) := by
  let V := P.patch b ∩ (extChartAt M.model a).source
  have op : IsOpen V := (P.opened b).inter (isOpen_extChartAt_source a)
  have hv (k) : VectorFieldOn M V (coordField a k) :=
    (extend_smooth a (basis a k)).mono inter_subset_right
  have base (X) (hx : VectorFieldOn M V X) : SmoothTime I V (fun _ => ev (A₀ b) X) :=
    fun k l => ((h₀.1 b).1 V op inter_subset_left (fun _ => X) (fun _ => hx) k l).comp
      contMDiffOn_snd (fun _ hz => hz.2)
  have s (X) (hx : VectorFieldOn M V X) :
      SmoothTime I V (fun t => ev (A t b - A₀ b) X) :=
    (ha.2 b V op inter_subset_left X hx).minus (base X hx)
  have p := s _ (hv j)
  have q := base _ (hv i)
  exact (((p.along hi op (hv i)).plus (q.times p)).minus (p.times q)).minus
    (s _ (TensorCalculus.nabla_smooth m op (hv i) (hv j)))

lemma chi_joint (hi : UniqueDiffOn ℝ I) (ha : PathOn P I A)
    (h₀ : Connection P A₀) (m : RiemannianMetric M) (b : M) :
    SmoothTime I (P.patch b) (fun t => chi m (A₀ b) (A t b)) := by
  intro k l z hz
  let a := z.2
  let V := P.patch b ∩ (extChartAt M.model a).source
  let term := fun i j t y => (chartGram m a y)⁻¹ i j •
    divergenceTerm m (A₀ b) (A t b - A₀ b) a i j y
  have h (i j) : SmoothTime I V (term i j) :=
    (divergenceTerm_smooth hi ha h₀ m a b i j).scale
      ((inverse_metric_smooth m a i j).mono inter_subset_right)
  have s := SmoothTime.total (fun i => SmoothTime.total (h i))
  have d : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × M => chi m (A₀ b) (A p.1 b) p.2 k l) (I ×ˢ V) := by
    apply (s k l).neg.congr
    intro p hp
    rw [chi_chart m (P.opened b) hp.2.1 hp.2.2 (h₀.1 b) ((ha.1 p.1 hp.1).1 b)]
    rfl
  apply (d z ⟨hz.1,hz.2,mem_extChartAt_source a⟩).mono_of_mem_nhdsWithin
  have n : Prod.snd ⁻¹' (extChartAt M.model a).source ∈ 𝓝 z :=
    continuous_snd.continuousAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds n] with p hp hq
    using ⟨hp.1,hp.2,hq⟩

lemma gauge_exists {T : ℝ} (hT : 0 < T) {P : Frames M r} {m : RiemannianMetric M}
    {A₀ : LocalForms M r} {A : ℝ → LocalForms M r}
    (h₀ : Connection P A₀) (ha : Flow P m A₀ true (Icc 0 T) A) :
    ∃ g : ℝ → M → M → Mat r,
      (∀ a x, x ∈ P.patch a →
        Evolves T (fun t => chi m (A₀ a) (A t a) x) (fun t => g t a x) ∧
        ∀ t ∈ Icc 0 T, Unitary (g t a x)) ∧
      ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
        g t b x = (P.τ a b x)ᴴ * g t a x * P.τ a b x :=
  gauge_ode hT h₀ ha (fun a _ hx =>
    (chi_joint (uniqueDiffOn_Icc hT) ha.1 h₀ m a).time_continuous hx)

lemma undo_smooth {T : ℝ} (hT : 0 < T) {P : Frames M r} {m : RiemannianMetric M}
    {A₀ : LocalForms M r} {A : ℝ → LocalForms M r} {G : ℝ → M → M → Mat r}
    (ha : Flow P m A₀ true (Icc 0 T) A)
    (hg : ∀ a x, x ∈ P.patch a →
        Evolves T (fun t => chi m (A₀ a) (A t a) x) (fun t => G t a x) ∧
        ∀ t ∈ Icc 0 T, Unitary (G t a x))
    (he : ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
        G t b x = (P.τ a b x)ᴴ * G t a x * P.τ a b x)
    (hs : ∀ a, SmoothTime (Icc 0 T) (P.patch a) (fun t => G t a))
    (h₀ : Connection P A₀)
    (hv : ∀ t ∈ Icc 0 T, ∀ a, GaugeVelocity (P.patch a) (Icc 0 T) (fun u => G u a) t
       (chi m (A₀ a) (A t a) * G t a)) :
    Related P (Icc 0 T) A (change A G) ∧ Flow P m A₀ false (Icc 0 T) (change A G) := by
  have hc (t) (ht : t ∈ Icc 0 T) a := (chi_joint (uniqueDiffOn_Icc hT) ha.1 h₀ m a).slice ht
  have hu (t) (ht : t ∈ Icc 0 T) a x hx := (hg a x hx).2 t ht
  have hf (t) (ht : t ∈ Icc 0 T) a : FrameChange (P.patch a) (G t a) :=
    ⟨(hs a).slice ht, hu t ht a⟩
  have h0 (a x) (hx : x ∈ P.patch a) : G 0 a x = 1 := (hg a x hx).1.1
  have eq (t) (ht : t ∈ Icc 0 T) a b x hx := he a b x hx t ht
  exact ⟨⟨G, hs, h0, fun t ht => ⟨hf t ht, eq t ht, fun _ _ _ _ => rfl⟩⟩,
    undo (uniqueDiffOn_Icc hT) ha hf hc hv
      (change_path (uniqueDiffOn_Icc hT) ha.1 hs hu eq)
      (fun a x hx => change_initial (P.opened a) hx (ha.2.1 a x hx) (h0 a))⟩

section Two
open TensorCalculus
variable {F : Form M r 2} {X Y Z W : TangentField M}

def inserted (F : Form M r 2) (Z : TangentField M) : Form M r 1 :=
  fun y => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (leftSlot F y (Z y))

lemma inserted_part (F : Form M r 2) (Z : TangentField M) (x : M) (v : Tangent M x) :
    part (inserted F Z) x v = F x ![v,Z x] := leftSlot_apply _ _ _ _

lemma pair_smooth (o : IsOpen U) (hf : SmoothOnForm U F)
    (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) : SmoothMatrix U (pair F Y Z) := by
  have h : ∀ i : Fin 2, VectorFieldOn M U (![Y,Z] i) := by
    intro i
    fin_cases i
    · exact hy
    · exact hz
  have s := hf U o Subset.rfl _ h
  have e (y : M) : (fun i => ![Y,Z] i y) = ![Y y,Z y] := by funext i; fin_cases i <;> rfl
  simp_rw [e] at s
  exact s

lemma smooth_insert (o : IsOpen U) (hf : SmoothOnForm U F) (hz : VectorFieldOn M U Z)
    (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    CovectorFieldOn M U (projected (entry c i j) (inserted F Z)) := by
  intro V op sub Y hy
  have q := pair_smooth op (show SmoothOnForm V F from fun D od sd => hf D od (sd.trans sub))
    hy (hz.mono sub)
  change ScalarOn M V (fun y => c (part (inserted F Z) y (Y y) i j))
  simp_rw [inserted_part]
  exact c.contDiff.contMDiff.comp_contMDiffOn (q i j)

lemma cov_insert (m : RiemannianMetric M) (o : IsOpen U) (hx : x ∈ U)
    (hf : SmoothOnForm U F) (hv : VectorFieldOn M U X)
    (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z)
    (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    let p := entry c i j
    covB m (projected p (inserted F Z)) x (X x) (Y x) =
      p (dir X (pair F Y Z) x - F x ![nabla m X Y x,Z x]) := by
  intro p
  have hs := smooth_insert o hf hz c i j
  have s : S x (pair F Y Z) := fun k l =>
    (pair_smooth o hf hy hz k l).contMDiffAt (o.mem_nhds hx)
  rw [covB_eval m o hs hx, covectorD_eval m o hx hs hv hy]
  unfold dualD
  change d (fun y => p (part (inserted F Z) y (Y y))) x (X x) -
    p (part (inserted F Z) x (nabla m X Y x)) = _
  simp_rw [inserted_part, map_sub]
  exact congrArg (· - p (F x ![nabla m X Y x,Z x])) (real_dir s X c i j).symm

lemma dir_pair_flip (F : Form M r 2) (X Y Z : TangentField M) (x : M) :
    dir X (pair F Z Y) x = -dir X (pair F Y Z) x := by
  have e : pair F Z Y = -pair F Y Z := funext fun y => flip2 F _ _
  rw [e]
  ext i j
  exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (x := x)
      (g := fun y => pair F Y Z y i j)) (X x)

def twoTerm (m : RiemannianMetric M) (B : Form M r 1) (F : Form M r 2)
    (X Y Z : TangentField M) (x : M) :=
  dir X (pair F Y Z) x + ev B X x * pair F Y Z x - pair F Y Z x * ev B X x -
    F x ![nabla m X Y x,Z x] - F x ![Y x,nabla m X Z x]

lemma twoTerm_congr (m : RiemannianMetric M) (B : Form M r 1)
    (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (hv : VectorFieldOn M U X) (hy : VectorFieldOn M U Y)
    (hz : VectorFieldOn M U Z) (hw : VectorFieldOn M U W) (e : Z x = W x) :
    twoTerm m B F X Y Z x = twoTerm m B F X Y W x := by
  have q (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
      entry c i j (dir X (pair F Y Z) x - F x ![Y x,nabla m X Z x]) =
      entry c i j (dir X (pair F Y W) x - F x ![Y x,nabla m X W x]) := by
    have d := cov_insert m o hx hf hv hz hy c i j
    dsimp only at d
    rw [e, cov_insert m o hx hf hv hw hy c i j,
      dir_pair_flip F X Y Z, dir_pair_flip F X Y W,
      flip2 F (Y x) (nabla m X Z x), flip2 F (Y x) (nabla m X W x),
      neg_sub_neg, neg_sub_neg] at d
    simpa only [← map_neg, neg_sub] using congrArg Neg.neg d.symm
  have r : dir X (pair F Y Z) x - F x ![Y x,nabla m X Z x] =
      dir X (pair F Y W) x - F x ![Y x,nabla m X W x] := by
    ext i j : 1
    exact Complex.ext (q Complex.reCLM i j) (q Complex.imCLM i j)
  have t : pair F Y Z x = pair F Y W x := by unfold pair; rw [e]
  unfold twoTerm
  rw [t,e, (sub_eq_iff_eq_add.mp r)]
  abel

open Classical in
def twoB (m : RiemannianMetric M) (p : Mat r →ₗ[ℝ] ℝ) (B : Form M r 1)
    (F : Form M r 2) (Z : TangentField M) : BilinearField M := fun y =>
  derivativeB m p B (inserted F Z) y -
    if h : DiffField y Z then ((twoLin F y).comp (leviLinear m h)).compr₂ p else 0

lemma twoB_apply (m : RiemannianMetric M) (B : Form M r 1)
    (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (hv : VectorFieldOn M U X) (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z)
    (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    twoB m (entry c i j) B F Z x (X x) (Y x) =
      entry c i j (twoTerm m B F X Y Z x) := by
  let p := entry c i j
  unfold twoB
  rw [dite_eq_left (diff_of_smooth o hx hz)]
  change covB m (projected p (inserted F Z)) x (X x) (Y x) +
    p (ev B X x * part (inserted F Z) x (Y x) - part (inserted F Z) x (Y x) * ev B X x) -
    p (leftSlot F x (nabla m X Z x) (Y x)) = _
  rw [cov_insert m o hx hf hv hy hz c i j, inserted_part, leftSlot_apply]
  simp only [twoTerm,p,pair,map_add,map_sub]
  abel

lemma adjoint_entry (m : RiemannianMetric M) (B : Form M r 1)
    (o : IsOpen U) (hx : x ∈ U) (hf : SmoothOnForm U F)
    (hz : VectorFieldOn M U Z) (c : ℂ →L[ℝ] ℝ) (i j : Fin r) :
    entry c i j (adjointTwo m B F x (Z x)) =
      -contraction m (twoB m (entry c i j) B F Z) x := by
  let V := U ∩ (extChartAt M.model x).source
  have op : IsOpen V := o.inter (isOpen_extChartAt_source x)
  have hv : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have s (u : Tangent M x) : VectorFieldOn M V (extend x u) :=
    (extend_smooth x u).mono inter_subset_right
  have hF : SmoothOnForm V F := fun D od sd => hf D od (sd.trans inter_subset_left)
  unfold adjointTwo contraction traceMetric
  simp only [map_neg, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have h := twoB_apply m B op hv hF (s (basis x k)) (s (basis x l))
    (hz.mono inter_subset_left) c i j
  rw [twoTerm_congr m B op hv hF (s (basis x k)) (s (basis x l))
    (hz.mono inter_subset_left) (s (Z x)) (ext_self _).symm] at h
  simp only [twoTerm, pair, ev, ext_self, dir, nabla] at h
  rw [h]
  rfl

lemma adjoint_chart (m : RiemannianMetric M) (B : Form M r 1) {a : M}
    (o : IsOpen U) (hx : x ∈ U) (hy : x ∈ (extChartAt M.model a).source)
    (hf : SmoothOnForm U F) (k : Fin M.dim) :
    adjointTwo m B F x (chartFrame a x k) = -(∑ i, ∑ j,
      (chartGram m a x)⁻¹ i j • twoTerm m B F (coordField a i) (coordField a j)
        (coordField a k) x) := by
  let V := U ∩ (extChartAt M.model a).source
  have op : IsOpen V := o.inter (isOpen_extChartAt_source a)
  have hv : x ∈ V := ⟨hx,hy⟩
  have s (i) : VectorFieldOn M V (coordField a i) :=
    (extend_smooth a (basis a i)).mono inter_subset_right
  have hF : SmoothOnForm V F := fun D od sd => hf D od (sd.trans inter_subset_left)
  ext n l : 1
  have e (c : ℂ →L[ℝ] ℝ) : entry c n l (adjointTwo m B F x (coordField a k x)) =
      entry c n l (-(∑ i, ∑ j, (chartGram m a x)⁻¹ i j •
        twoTerm m B F (coordField a i) (coordField a j) (coordField a k) x)) := by
    rw [adjoint_entry m B op hv hF (s k), contract_chart m hy]
    simp only [map_neg, map_sum, map_smul, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((chartGram m a x)⁻¹ i j * ·)
      (twoB_apply m B op hv hF (s i) (s j) (s k) c n l)
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

end Two

section Jets

abbrev JetSpace (M : Manifold) (r : ℕ) :=
  Model M × Components M r × (Fin M.dim → Components M r)
abbrev Expression (M : Manifold) (r : ℕ) :=
  Form M r 1 → Form M r 2 → M → Mat r

structure Patch (M : Manifold) (r : ℕ) where
  a : M
  V : Set M
  op : IsOpen V
  sub : V ⊆ (extChartAt M.model a).source
  base : Form M r 1
  pot : Potential V base

namespace Patch
variable (p : Patch M r)

def jet (B : Form M r 1) (y : M) : JetSpace M r :=
  let f := coeff p.a (B - p.base)
  (extChartAt M.model p.a y, fun l => f l y, fun i l => partialAt p.a i (f l) y)

def region : Set (JetSpace M r) := (extChartAt M.model p.a '' p.V) ×ˢ univ

/-- One smooth function of the first jet of the perturbation represents
the expression for every connection and its curvature on this patch. -/
def First (f : Expression M r) : Prop :=
  ∃ L : JetSpace M r → Mat r, ContDiffOn ℝ ∞ L p.region ∧
    ∀ (B : Form M r 1), Potential p.V B → ∀ F, Curvature p.V B F →
      ∀ y ∈ p.V, f B F y = L (p.jet B y)

/-- The expression and its first coordinate derivatives all admit such a
representation. This lets us differentiate the lower terms of the divergence. -/
def Low (f : Expression M r) : Prop :=
  p.First f ∧ (∀ B, Potential p.V B → ∀ F, Curvature p.V B F →
    ∀ y ∈ p.V, S y (f B F)) ∧
  ∀ i, p.First (fun B F => partialAt p.a i (f B F))

lemma scalar {b : M → ℝ} (hb : ScalarOn M p.V b) :
    ∃ g : JetSpace M r → ℝ, ContDiffOn ℝ ∞ g p.region ∧
      ∀ B y, y ∈ p.V → b y = g (p.jet B y) := by
  let e := extChartAt M.model p.a
  have he : ContMDiffOn 𝓘(ℝ, Model M) M.model ∞ e.symm (e '' p.V) :=
    (contMDiffOn_extChartAt_symm p.a).mono (image_subset_iff.mpr fun _ hy => e.map_source (p.sub hy))
  have hm : MapsTo e.symm (e '' p.V) p.V := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [e.left_inv (p.sub hy)]
  refine ⟨fun z => b (e.symm z.1), (hb.comp he hm).contDiffOn.comp
    contDiffOn_fst (fun _ hz => hz.1), ?_⟩
  intro B y hy
  change b y = b (e.symm (e y))
  rw [e.left_inv (p.sub hy)]

variable {p} {b d : Expression M r}

lemma First.add (h : p.First b) (k : p.First d) :
    p.First (fun B F y => b B F y + d B F y) := by
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨n,hn,en⟩ := k
  refine ⟨fun z => l z + n z, hl.add hn, ?_⟩
  intro B hb F hf y hy
  simp only [el B hb F hf y hy, en B hb F hf y hy]

lemma First.sub (h : p.First b) (k : p.First d) :
    p.First (fun B F y => b B F y - d B F y) := by
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨n,hn,en⟩ := k
  refine ⟨fun z => l z - n z, hl.sub hn, ?_⟩
  intro B hb F hf y hy
  simp only [el B hb F hf y hy, en B hb F hf y hy]

lemma First.mul (h : p.First b) (k : p.First d) :
    p.First (fun B F y => b B F y * d B F y) := by
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨n,hn,en⟩ := k
  refine ⟨fun z => l z * n z, hl.mul hn, ?_⟩
  intro B hb F hf y hy
  simp only [el B hb F hf y hy, en B hb F hf y hy]
lemma First.scale {v : M → ℝ} (h : p.First b) (k : ScalarOn M p.V v) :
    p.First (fun B F y => v y • b B F y) := by
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨n,hn,en⟩ := p.scalar k
  refine ⟨fun z => n z • l z, hn.smul hl, ?_⟩
  intro B hb F hf y hy
  simp only [el B hb F hf y hy, en B y hy]

lemma First.sum {ι : Type} [Fintype ι] {f : ι → Expression M r} (h : ∀ i, p.First (f i)) :
    p.First (fun B F y => ∑ i, f i B F y) := by
  unfold First at h
  choose L hl el using h
  exact ⟨fun z => ∑ i, L i z, ContDiffOn.sum fun i _ => hl i,
    fun B hb F hf y hy => Finset.sum_congr rfl fun i _ => el i B hb F hf y hy⟩

lemma First.congr (h : p.First b) (e : ∀ B, Potential p.V B → ∀ F, Curvature p.V B F →
    ∀ y ∈ p.V, d B F y = b B F y) : p.First d := by
  obtain ⟨l,hl,el⟩ := h
  exact ⟨l,hl,fun B hb F hf y hy => (e B hb F hf y hy).trans (el B hb F hf y hy)⟩

lemma First.fixed (p : Patch M r) {v : M → Mat r} (h : ∀ y ∈ p.V, S y v) :
    p.First (fun _ _ => v) := by
  let e := extChartAt M.model p.a
  have he : ContMDiffOn 𝓘(ℝ, Model M) M.model ∞ e.symm (e '' p.V) :=
    (contMDiffOn_extChartAt_symm p.a).mono (image_subset_iff.mpr fun _ hy => e.map_source (p.sub hy))
  have hm : MapsTo e.symm (e '' p.V) p.V := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [e.left_inv (p.sub hy)]
  have sm : SmoothMatrix p.V v := fun i j y hy => (h y hy i j).contMDiffWithinAt
  have se : ContDiffOn ℝ ∞ (fun z : JetSpace M r => fun i j => v (e.symm z.1) i j) p.region :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      ((sm i j).comp he hm).contDiffOn.comp contDiffOn_fst (fun _ hz => hz.1)
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine ⟨_, L.contDiff.comp_contDiffOn se, ?_⟩
  intro B hb F hf y hy
  change v y = L (fun i j => v (e.symm (e y)) i j)
  rw [e.left_inv (p.sub hy)]
  rfl

lemma Low.fixed (p : Patch M r) {v : M → Mat r} (h : ∀ y ∈ p.V, S y v) :
    p.Low (fun _ _ => v) :=
  ⟨First.fixed p h, fun _ _ _ _ => h, fun i =>
    First.fixed p fun y hy => (h y hy).along (chart_vf (p.sub hy) i)⟩

lemma Low.sub (h : p.Low b) (k : p.Low d) :
    p.Low (fun B F y => b B F y - d B F y) := by
  refine ⟨h.1.sub k.1, fun B hb F hf y hy =>
    (h.2.1 B hb F hf y hy).minus (k.2.1 B hb F hf y hy), ?_⟩
  intro i
  apply ((h.2.2 i).sub (k.2.2 i)).congr
  intro B hb F hf y hy
  exact dir_sub (X := coordField p.a i) (h.2.1 B hb F hf y hy).md (k.2.1 B hb F hf y hy).md

lemma Low.add (h : p.Low b) (k : p.Low d) :
    p.Low (fun B F y => b B F y + d B F y) := by
  refine ⟨h.1.add k.1, fun B hb F hf y hy =>
    (h.2.1 B hb F hf y hy).plus (k.2.1 B hb F hf y hy), ?_⟩
  intro i
  apply ((h.2.2 i).add (k.2.2 i)).congr
  intro B hb F hf y hy
  exact dir_add (X := coordField p.a i) (h.2.1 B hb F hf y hy).md (k.2.1 B hb F hf y hy).md

lemma Low.mul (h : p.Low b) (k : p.Low d) :
    p.Low (fun B F y => b B F y * d B F y) := by
  refine ⟨h.1.mul k.1, fun B hb F hf y hy =>
    (h.2.1 B hb F hf y hy).times (k.2.1 B hb F hf y hy), ?_⟩
  intro i
  apply (((h.2.2 i).mul k.1).add (h.1.mul (k.2.2 i))).congr
  intro B hb F hf y hy
  exact dir_mul (X := coordField p.a i) (h.2.1 B hb F hf y hy) (k.2.1 B hb F hf y hy)

lemma frame (p : Patch M r) (i) : VectorFieldOn M p.V (coordField p.a i) :=
  (extend_smooth p.a (basis p.a i)).mono p.sub

lemma Low.scale {v : M → ℝ} (h : p.Low b) (k : ScalarOn M p.V v) :
    p.Low (fun B F y => v y • b B F y) := by
  refine ⟨h.1.scale k, ?_, ?_⟩
  · intro B hb F hf y hy i j
    exact (k.contMDiffAt (p.op.mem_nhds hy)).smul (h.2.1 B hb F hf y hy i j)
  intro i
  apply (((h.2.2 i).scale k).add (h.1.scale (directional_smooth p.op k (p.frame i)))).congr
  intro B hb F hf y hy
  exact dir_smul (X := coordField p.a i) ((k.contMDiffAt (p.op.mem_nhds hy)).mdifferentiableAt
    (by simp)) (h.2.1 B hb F hf y hy).md

lemma delta (p : Patch M r) (i : Fin M.dim) :
    p.Low (fun B _ => coeff p.a (B - p.base) i) := by
  refine ⟨⟨fun z => z.2.1 i, by fun_prop, fun _ _ _ _ _ _ => rfl⟩, ?_,
    fun j => ⟨fun z => z.2.2 j i, by fun_prop, fun _ _ _ _ _ _ => rfl⟩⟩
  intro B hb F hf y hy
  exact diff_ev_smooth p.pot hb p.op Subset.rfl (p.frame i) hy

lemma Low.congr (h : p.Low b) (e : ∀ B, Potential p.V B → ∀ F, Curvature p.V B F →
    ∀ y ∈ p.V, d B F y = b B F y) : p.Low d := by
  have eq (B) (hb : Potential p.V B) (F) (hf : Curvature p.V B F) y (hy : y ∈ p.V) :
      d B F =ᶠ[𝓝 y] b B F := by
    filter_upwards [p.op.mem_nhds hy] with z hz using e B hb F hf z hz
  refine ⟨h.1.congr e, ?_, fun i => (h.2.2 i).congr ?_⟩
  · intro B hb F hf y hy i j
    exact (h.2.1 B hb F hf y hy i j).congr_of_eventuallyEq
      ((eq B hb F hf y hy).mono fun _ t => congrArg (fun a : Mat r => a i j) t)
  intro B hb F hf y hy
  exact spatial_congr (eq B hb F hf y hy) _

lemma Low.sum {ι : Type} [Fintype ι] {f : ι → Expression M r} (h : ∀ i, p.Low (f i)) :
    p.Low (fun B F y => ∑ i, f i B F y) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Low.fixed p fun _ _ _ _ => contMDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable (p)
lemma background (i) : p.Low (fun _ _ => coeff p.a p.base i) :=
  Low.fixed p fun y hy => (coeff_smooth p.op hy (p.sub hy) p.pot i).self_of_nhds

lemma full (i) : p.Low (fun B _ => coeff p.a B i) := by
  apply ((p.delta i).add (p.background i)).congr
  intro B hb F hf y hy
  exact (sub_add_cancel (coeff p.a B i y) (coeff p.a p.base i y)).symm

lemma co (i) {X : TangentField M} (hx : VectorFieldOn M p.V X) :
    ScalarOn M p.V (fun y => TensorCalculus.coframe p.a i y (X y)) :=
  TensorCalculus.coframe_smooth i p.V p.op p.sub X hx

lemma delta_field {X : TangentField M} (hx : VectorFieldOn M p.V X) :
    p.Low (fun B _ => ev (B - p.base) X) := by
  apply (Low.sum (fun i => (p.delta i).scale (p.co i hx))).congr
  intro B hb F hf y hy
  rw [lev]
  conv_lhs => rhs; rw [← TensorCalculus.coframe_span (p.sub hy) (X y)]
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma curvature_first (i j) : p.First (fun _ F => curvatureCoeff p.a F i j) := by
  apply (((((p.full j).2.2 i).sub ((p.full i).2.2 j)).add
    ((p.full i).1.mul (p.full j).1)).sub ((p.full j).1.mul (p.full i).1)).congr
  intro B hb F hf y hy
  exact chart_curvature p.op hy (p.sub hy) hb hf i j

lemma curvature_fields {X Y : TangentField M} (hx : VectorFieldOn M p.V X)
    (hy : VectorFieldOn M p.V Y) : p.First (fun _ F => pair F X Y) := by
  apply (First.sum fun i => (First.sum fun j => (p.curvature_first i j).scale
    (p.co j hy)).scale (p.co i hx)).congr
  intro B hb F hf y hz
  have eq (u v : Tangent M y) : twoLin F y v u = F y ![u,v] := leftSlot_apply _ _ _ _
  change F y ![X y,Y y] = _
  rw [← eq]
  conv_lhs => lhs; rhs; rw [← TensorCalculus.coframe_span (p.sub hz) (Y y)]
  conv_lhs => rhs; rw [← TensorCalculus.coframe_span (p.sub hz) (X y)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, eq]
  rfl

variable (m : RiemannianMetric M)

def weight (i j : Fin M.dim) (y : M) := (chartGram m p.a y)⁻¹ i j
lemma weight_smooth (i j) : ScalarOn M p.V (p.weight m i j) :=
  (inverse_metric_smooth m p.a i j).mono p.sub

def lower (i j : Fin M.dim) (B : Form M r 1) (y : M) :=
  coeff p.a p.base i y * coeff p.a (B - p.base) j y -
    coeff p.a (B - p.base) j y * coeff p.a p.base i y -
    ev (B - p.base) (nabla m (coordField p.a i) (coordField p.a j)) y

lemma lower_low (i j) : p.Low (fun B _ => p.lower m i j B) :=
  (((p.background i).mul (p.delta j)).sub ((p.delta j).mul (p.background i))).sub
    (p.delta_field (TensorCalculus.nabla_smooth m p.op (p.frame i) (p.frame j)))

def divPiece (i j : Fin M.dim) (B : Form M r 1) (y : M) :=
  partialAt p.a i (coeff p.a (B - p.base) j) y + p.lower m i j B y

lemma div_first (i j) : p.First (fun B _ => p.divPiece m i j B) :=
  ((p.delta j).2.2 i).add (p.lower_low m i j).1

lemma chi_eq {B : Form M r 1} (hb : Potential p.V B) {y} (hy : y ∈ p.V) :
    chi m p.base B y = -(∑ i, ∑ j, p.weight m i j y • p.divPiece m i j B y) := by
  rw [chi_chart m p.op hy (p.sub hy) p.pot hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold divergenceTerm divPiece lower
  rw [← add_sub_assoc, ← add_sub_assoc]
  rfl

lemma smooth_coeff {B : Form M r 1} (hb : Potential p.V B) {y : M} (hy : y ∈ p.V) (j) :
    S y (coeff p.a B j) :=
  (coeff_smooth p.op hy (p.sub hy) hb j).self_of_nhds

lemma smooth_deriv {B : Form M r 1} (hb : Potential p.V B) {y : M} (hy : y ∈ p.V) (i j) :
    S y (partialAt p.a i (coeff p.a B j)) :=
  (p.smooth_coeff hb hy j).along (chart_vf (p.sub hy) i)

lemma second_sub {B : Form M r 1} (hb : Potential p.V B) {y} (hy : y ∈ p.V) (i j k) :
    partialAt p.a i (partialAt p.a j (coeff p.a (B - p.base) k)) y =
      partialAt p.a i (partialAt p.a j (coeff p.a B k)) y -
      partialAt p.a i (partialAt p.a j (coeff p.a p.base k)) y := by
  have e : partialAt p.a j (coeff p.a (B - p.base) k) =ᶠ[𝓝 y]
      partialAt p.a j (coeff p.a B k) - partialAt p.a j (coeff p.a p.base k) := by
    filter_upwards [p.op.mem_nhds hy] with z hz using
      dir_sub (X := coordField p.a j) (p.smooth_coeff hb hz k).md (p.smooth_coeff p.pot hz k).md
  exact (dir_congr (X := coordField p.a i) e).trans
    (dir_sub (p.smooth_deriv hb hy j k).md (p.smooth_deriv p.pot hy j k).md)

def hessian (B : Form M r 1) (i j k : Fin M.dim) :=
  partialAt p.a i (partialAt p.a j (coeff p.a (B - p.base) k))

lemma principal_first (i j k) :
    p.First (fun B F y => partialAt p.a i (curvatureCoeff p.a F j k) y +
      p.hessian B k i j y - p.hessian B i j k y) := by
  have back (u v w) : p.First (fun _ _ => partialAt p.a u
      (partialAt p.a v (coeff p.a p.base w))) :=
    First.fixed p fun y hy => (p.smooth_deriv p.pot hy v w).along (chart_vf (p.sub hy) u)
  have prod (u v) := (((p.full u).2.2 i).mul (p.full v).1).add
    ((p.full u).1.mul ((p.full v).2.2 i))
  apply ((((prod j k).sub (prod k j)).sub (back k i j)).add (back i j k)).congr
  intro B hb F hf y hy
  dsimp only [hessian]
  rw [p.second_sub hb hy, p.second_sub hb hy]
  have e := principal_cancellation p.op hy (p.sub hy) hb hf i j k
  dsimp only at e
  rw [← add_sub_assoc, e]
  abel

def term (i j k : Fin M.dim) (B : Form M r 1) (F : Form M r 2) :=
  twoTerm m B F (coordField p.a i) (coordField p.a j) (coordField p.a k)

lemma term_first (i j k) :
    p.First (fun B F y => p.term m i j k B F y +
      p.hessian B k i j y - p.hessian B i j k y) := by
  have n (u v) := TensorCalculus.nabla_smooth m p.op (p.frame u) (p.frame v)
  have c := p.curvature_first j k
  have b := (p.full i).1
  apply (((((p.principal_first i j k).add (b.mul c)).sub (c.mul b)).sub
    (p.curvature_fields (n i j) (p.frame k))).sub (p.curvature_fields (p.frame j) (n i k))).congr
  intro B hb F hf y hy
  have eq : curvatureCoeff p.a F j k = pair F (coordField p.a j) (coordField p.a k) := rfl
  rw [eq]
  dsimp only [term, twoTerm, partialAt, dir, pair, curvatureCoeff, coeff, chartFrame,
    ev, coordField]
  abel

lemma smooth_delta_deriv {B : Form M r 1} (hb : Potential p.V B)
    {F} (hf : Curvature p.V B F) {y} (hy : y ∈ p.V) (i j) :
    S y (partialAt p.a i (coeff p.a (B - p.base) j)) :=
  ((p.delta j).2.1 B hb F hf y hy).along (chart_vf (p.sub hy) i)

lemma smooth_piece {B : Form M r 1} (hb : Potential p.V B)
    {F} (hf : Curvature p.V B F) {y} (hy : y ∈ p.V) (i j) :
    S y (p.divPiece m i j B) :=
  (p.smooth_delta_deriv hb hf hy i j).plus ((p.lower_low m i j).2.1 B hb F hf y hy)

def piece (i j : Fin M.dim) (B : Form M r 1) : M → Mat r :=
  p.weight m i j • p.divPiece m i j B

lemma piece_first (i j) : p.First (fun B _ => p.piece m i j B) :=
  (p.div_first m i j).scale (p.weight_smooth m i j)

lemma differentiated_piece {B : Form M r 1} (hb : Potential p.V B)
    {F} (hf : Curvature p.V B F) {y} (hy : y ∈ p.V) (i j k) :
    partialAt p.a k (p.piece m i j B) y =
      p.weight m i j y • (p.hessian B k i j y + partialAt p.a k (p.lower m i j B) y) +
      act (coordField p.a k) (p.weight m i j) y • p.divPiece m i j B y := by
  have e := dir_smul (X := coordField p.a k)
    (((p.weight_smooth m i j).contMDiffAt (p.op.mem_nhds hy)).mdifferentiableAt (by simp))
    (p.smooth_piece m hb hf hy i j).md
  have d : dir (coordField p.a k) (p.divPiece m i j B) y =
      p.hessian B k i j y + partialAt p.a k (p.lower m i j B) y :=
    dir_add (X := coordField p.a k) (p.smooth_delta_deriv hb hf hy i j).md
      ((p.lower_low m i j).2.1 B hb F hf y hy).md
  rw [d] at e
  exact e

lemma summand_first (i j k) :
    p.First (fun B F y => p.weight m i j y • p.term m i j k B F y +
      partialAt p.a k (p.piece m i j B) y - p.weight m i j y • p.hessian B i j k y) := by
  have h := (p.term_first m i j k).add ((p.lower_low m i j).2.2 k)
  have w := p.weight_smooth m i j
  apply ((h.scale w).add ((p.div_first m i j).scale
    (directional_smooth p.op w (p.frame k)))).congr
  intro B hb F hf y hy
  dsimp only
  rw [p.differentiated_piece m hb hf hy]
  simp only [smul_add, smul_sub, act]
  abel

lemma smooth_sum {ι : Type} [Fintype ι] {f : ι → M → Mat r}
    (h : ∀ i, S x (f i)) : S x (fun y => ∑ i, f i y) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact ContMDiffAt.sum (f := fun a y => f a y i j) fun a _ => h a i j

lemma dir_sum {ι : Type} [Fintype ι] {f : ι → M → Mat r} (X : TangentField M)
    (h : ∀ i, S x (f i)) :
    dir X (fun y => ∑ i, f i y) x = ∑ i, dir X (f i) x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext i j
    exact DFunLike.congr_fun (mvfderiv_const (I := M.model) (x := x) ((0 : Mat r) i j)) (X x)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : S x (fun y => ∑ l ∈ s, f l y) := by
      intro i j
      simp only [Matrix.sum_apply]
      exact ContMDiffAt.sum (f := fun l y => f l y i j) fun l _ => h l i j
    rw [← ih]
    exact dir_add (X := X) (h a).md hs.md

lemma dir_negative (X : TangentField M) (f : M → Mat r) (y : M) :
    dir X (-f) y = -dir X f y := by
  ext i j
  exact DFunLike.congr_fun (mvfderiv_neg (I := M.model) (x := y)
    (g := fun z => f z i j)) (X y)

lemma chi_dir {B : Form M r 1} (hb : Potential p.V B)
    {F} (hf : Curvature p.V B F) {y} (hy : y ∈ p.V) (k) :
    diff (chi m p.base B) y (chartFrame p.a y k) =
      -(∑ i, ∑ j, partialAt p.a k (p.piece m i j B) y) := by
  have eq : chi m p.base B =ᶠ[𝓝 y] -(fun t => ∑ i, ∑ j, p.piece m i j B t) := by
    filter_upwards [p.op.mem_nhds hy] with t ht using p.chi_eq m hb ht
  have s (i j) : S y (p.piece m i j B) := fun u v =>
    ((p.weight_smooth m i j).contMDiffAt (p.op.mem_nhds hy)).smul
      (p.smooth_piece m hb hf hy i j u v)
  refine (dir_congr (X := coordField p.a k) eq).trans ?_
  rw [dir_negative, dir_sum _ (fun i => smooth_sum (s i))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => dir_sum _ (s i)

lemma chi_first : p.First (fun B _ => chi m p.base B) := by
  have z := First.fixed p (v := fun _ => 0) fun _ _ _ _ => contMDiffAt_const
  apply (z.sub (First.sum fun i => First.sum fun j => p.piece_first m i j)).congr
  intro B hb F hf y hy
  rw [zero_sub]
  exact p.chi_eq m hb hy

def remainder (k : Fin M.dim) (B : Form M r 1) (F : Form M r 2) (y : M) :=
  rhs m p.base B F y (chartFrame p.a y k) -
    ∑ i, ∑ j, p.weight m i j y • p.hessian B i j k y

lemma remainder_first (k) : p.First (p.remainder m k) := by
  have h := First.sum fun i => First.sum fun j => p.summand_first m i j k
  have c := p.chi_first m
  have b := (p.full k).1
  apply (h.sub ((b.mul c).sub (c.mul b))).congr
  intro B hb F hf y hy
  dsimp only [remainder, rhs, correction]
  rw [adjoint_chart m B p.op hy (p.sub hy) hf.1 k, p.chi_dir m hb hf hy k]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_neg, term, weight, coeff]
  abel

lemma realize (m : RiemannianMetric M) :
    ∃ L : JetSpace M r → Components M r, ContDiffOn ℝ ∞ L p.region ∧
      ∀ y ∈ p.V, ∀ B, Potential p.V B → ∀ F, Curvature p.V B F → ∀ k,
        rhs m p.base B F y (chartFrame p.a y k) =
          (∑ i, ∑ j, p.weight m i j y • p.hessian B i j k y) + L (p.jet B y) k := by
  have h := p.remainder_first m
  unfold First at h
  choose l hl el using h
  refine ⟨fun z k => l k z, contDiffOn_pi.mpr hl, ?_⟩
  intro y hy B hb F hf k
  exact (sub_eq_iff_eq_add'.mp (el k B hb F hf y hy))

end Patch

theorem strictParabolic : parabolic := by
  intro M _ r m U o B h a ha
  let V := U ∩ (extChartAt M.model a).source
  have op : IsOpen V := o.inter (isOpen_extChartAt_source a)
  have hb : Potential V B := ⟨fun D od sd => h.1 D od (sd.trans inter_subset_left),
    fun y hy => h.2 y hy.1⟩
  let p : Patch M r := ⟨a,V,op,inter_subset_right,B,hb⟩
  obtain ⟨l,hl,el⟩ := p.realize m
  refine ⟨V,op,⟨ha,mem_extChartAt_source a⟩,Subset.rfl,l,hl,?_⟩
  intro y hy
  exact ⟨chart_positive m hy.2, el y hy⟩

end Jets

section Mixed
open VectorField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {D : Set E} {z : E}

lemma time_slice {u : ℝ × E → ℂ} (hz : z ∈ D)
    (h : DifferentiableWithinAt ℝ u (I ×ˢ D) (t,z)) :
    HasDerivWithinAt (fun s => u (s,z))
      (fderivWithin ℝ u (I ×ˢ D) (t,z) (1,0)) I t := by
  have a : HasDerivWithinAt (fun s => s) 1 I t := hasDerivWithinAt_id _ _
  have b : HasDerivWithinAt (fun _ => z) 0 I t := hasDerivWithinAt_const _ _ _
  exact h.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s,z)) t (a.prodMk b)
    (fun _ hs => ⟨hs,hz⟩)

lemma space_slice {u : ℝ × E → ℂ} (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ D z)
    (h : DifferentiableWithinAt ℝ u (I ×ˢ D) (t,z)) (v : E) :
    fderivWithin ℝ (fun w => u (t,w)) D z v =
      fderivWithin ℝ u (I ×ˢ D) (t,z) (0,v) := by
  have b : HasFDerivAt (fun w : E => (t,w)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    hasFDerivAt_prodMk_right _ _
  have e := h.hasFDerivWithinAt.comp z (b.hasFDerivWithinAt (s := D))
    (fun _ hw => ⟨ht,hw⟩)
  exact DFunLike.congr_fun (e.fderivWithin hu) v

/-- Mixed derivatives commute even on the edges of the strip. Keeping the
spatial derivative within the chart domain also treats boundary points. -/
lemma commute_strip (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (ct : t ∈ closure (interior I))
    (hu : UniqueDiffOn ℝ D) (hz : z ∈ D) (cz : z ∈ closure (interior D))
    {u : ℝ × E → ℂ} {b : E → ℂ} (h : ContDiffOn ℝ ∞ u (I ×ˢ D))
    (hd : ∀ w ∈ D, HasDerivWithinAt (fun s => u (s,w)) (b w) I t) :
    ContDiffOn ℝ ∞ b D ∧
    ∀ v : E, HasDerivWithinAt (fun s => fderivWithin ℝ (fun w => u (s,w)) D z v)
      (fderivWithin ℝ b D z v) I t := by
  let S := I ×ˢ D
  have us : UniqueDiffOn ℝ S := hi.prod hu
  have hm : (t,z) ∈ S := ⟨ht,hz⟩
  have hc : (t,z) ∈ closure (interior S) := by
    rw [interior_prod_eq, closure_prod_eq]
    exact ⟨ct,cz⟩
  let P := fun d : ℝ × E => fun y => fderivWithin ℝ u S y d
  have sp (d) : ContDiffOn ℝ ∞ (P d) S :=
    (h.fderivWithin us (by simp)).clm_apply contDiffOn_const
  have eb : EqOn b (fun w => P (1,0) (t,w)) D := by
    intro w hw
    have q := time_slice hw (h.differentiableOn (by simp) (t,w) ⟨ht,hw⟩)
    exact ((hd w hw).derivWithin (hi t ht)).symm.trans (q.derivWithin (hi t ht))
  constructor
  · exact ((sp (1,0)).comp (f := fun w => (t,w)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hw => ⟨ht,hw⟩)).congr eb
  intro v
  have dp (d) := (sp d).differentiableOn (by simp) _ hm
  have e := fderivWithin_apply_lieBracket (V := fun _ => ((1:ℝ),(0:E)))
    (W := fun _ => ((0:ℝ),v)) (h _ hm) (by simp) us hc hm
    (differentiableWithinAt_const _) (differentiableWithinAt_const _)
  simp only [lieBracketWithin, fderivWithin_const_apply, zero_apply,
    sub_zero, map_zero] at e
  rw [fderivWithin_congr' eb hz, space_slice ht (hu z hz) (dp (1,0))]
  have r := time_slice hz (dp (0,v))
  have comm : fderivWithin ℝ (P (0,v)) S (t,z) (1,0) =
      fderivWithin ℝ (P (1,0)) S (t,z) (0,v) := sub_eq_zero.mp e.symm
  rw [← comm]
  exact r.congr (fun s hs => space_slice hs (hu z hz)
    (h.differentiableOn (by simp) (s,z) ⟨hs,hz⟩) v)
    (space_slice ht (hu z hz) (h.differentiableOn (by simp) _ hm) v)

lemma matrix_deriv {g : ℝ → Mat r} {b : Mat r} :
    HasDerivWithinAt g b I t ↔
      ∀ i j, HasDerivWithinAt (fun s => g s i j) (b i j) I t := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  constructor
  · intro h i j
    have d := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h
    exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp d i) j
  intro h
  have d : HasDerivWithinAt (fun s => fun i j => g s i j) (fun i j => b i j) I t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (h i)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t d

lemma smooth_chart_strip (hM : Closed M) (o : IsOpen U) (hx : x ∈ U) :
    let e := extChartAt M.model x
    ∃ D : Set (Model M), IsOpen D ∧ e x ∈ D ∧ e.target ∈ 𝓝 (e x) ∧
      MapsTo e.symm D U ∧ ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ e.symm D := by
  intro e
  have : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  have ht : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have h := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
    (mem_of_mem_nhds ht)).contMDiffAt ht
  have he : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    h.continuousAt (o.mem_nhds (by change e.symm (e x) ∈ U; rwa [e.left_inv (mem_extChartAt_source _)]))
  obtain ⟨V,sub,op,hv⟩ := mem_nhds_iff.mp (inter_mem ht he)
  exact ⟨V,op,hv,ht,fun _ hy => (sub hy).2,fun y hy =>
    (contMDiffWithinAt_extChartAt_symm_target x (sub hy).1).mono (fun _ hz => (sub hz).1)⟩

lemma mixed_gauge (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (ct : t ∈ closure (interior I))
    (o : IsOpen U) (hx : x ∈ U) {G : ℝ → M → Mat r} {b : M → Mat r}
    (hs : SmoothTime I U G)
    (hd : ∀ y ∈ U, HasDerivWithinAt (fun s => G s y) (b y) I t) (i j : Fin r) :
    ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => b y i j) x ∧
      ∀ v : Tangent M x, HasDerivWithinAt (fun s => diff (G s) x v i j)
        (diff b x v i j) I t := by
  let e := extChartAt M.model x
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝[range M.model] (e x) :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (o.mem_nhds hx)))
  obtain ⟨W,op,hw,sub⟩ := mem_nhdsWithin.mp hn
  let V := range M.model ∩ W
  have hv : e x ∈ V := ⟨⟨_,rfl⟩,hw⟩
  have cv : e x ∈ closure (interior V) := by
    rw [interior_inter,op.interior_eq]
    exact op.closure_inter ⟨M.model.range_subset_closure_interior hv.1,hw⟩
  have hm : MapsTo e.symm V U := fun _ hy => (sub ⟨hy.2,hy.1⟩).2
  have he : ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ e.symm V :=
    (contMDiffOn_extChartAt_symm x).mono (fun _ hy => (sub ⟨hy.2,hy.1⟩).1)
  let u := fun z : ℝ × Model M => G z.1 (e.symm z.2) i j
  have hu : ContDiffOn ℝ ∞ u (I ×ˢ V) := by
    have k : ContMDiffOn 𝓘(ℝ,ℝ × Model M) (𝓘(ℝ,ℝ).prod M.model) ∞
        (fun z => (z.1,e.symm z.2)) (I ×ˢ V) :=
      contDiffOn_fst.contMDiffOn.prodMk (he.comp contDiffOn_snd.contMDiffOn (fun _ hz => hz.2))
    exact ((hs i j).comp k (fun _ hz => ⟨hz.1, hm hz.2⟩)).contDiffOn
  obtain ⟨hb,hcomm⟩ := commute_strip hi ht ct (M.model.uniqueDiffOn.inter op) hv cv hu
    (b := fun z => b (e.symm z) i j) (fun z hz => matrix_deriv.mp (hd _ (hm hz)) i j)
  have sb : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => b y i j) x := by
    have d := (hb.contMDiffOn (e x) hv).comp' x
      (contMDiffAt_extChartAt (I := M.model) (n := ∞) (x := x))
    have nv : e ⁻¹' V ∈ 𝓝 x := extChartAt_preimage_mem_nhds_of_mem_nhdsWithin
      (mem_extChartAt_source x) (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hw)))
    apply (d.contMDiffAt (inter_mem univ_mem nv)).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    exact congrArg (fun w => b w i j) (e.left_inv hy).symm
  refine ⟨sb,?_⟩
  intro v
  let w := tangentSpaceCastModel M.model x v
  have eq (f : M → Mat r) (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => f y i j) x) :
      diff f x v i j = fderivWithin ℝ (fun z => f (e.symm z) i j) V (e x) w := by
    rw [fderivWithin_inter (op.mem_nhds hw)]
    exact chartD (hf.mdifferentiableAt (by simp)) v
  have eg (s) (h : s ∈ I) := eq (G s) ((hs.slice h i j).contMDiffAt (o.mem_nhds hx))
  rw [eq b sb]
  exact (hcomm w).congr eg (eg t ht)

/-- For a jointly smooth family the time derivative commutes with the
spatial differential. -/
lemma SmoothTime.velocity (hs : SmoothTime I U g) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (ct : t ∈ closure (interior I)) (o : IsOpen U) {b : M → Mat r}
    (hd : ∀ y ∈ U, HasDerivWithinAt (fun s => g s y) (b y) I t) :
    GaugeVelocity U I g t b := by
  refine ⟨fun i j y hy => (mixed_gauge hi ht ct o hy hs hd i j).1.contMDiffWithinAt,
    fun y hy => ⟨hd y hy, fun v => matrix_deriv.mpr ?_⟩⟩
  exact fun i j => (mixed_gauge hi ht ct o hy hs hd i j).2 v

lemma undo_joint (hT : 0 < T) {m : RiemannianMetric M}
    {G : ℝ → M → M → Mat r} (h₀ : Connection P A₀)
    (ha : Flow P m A₀ true (Icc 0 T) A)
    (hg : ∀ a x, x ∈ P.patch a →
        Evolves T (fun t => chi m (A₀ a) (A t a) x) (fun t => G t a x) ∧
        ∀ t ∈ Icc 0 T, Unitary (G t a x))
    (he : ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ t ∈ Icc 0 T,
        G t b x = (P.τ a b x)ᴴ * G t a x * P.τ a b x)
    (hs : ∀ a, SmoothTime (Icc 0 T) (P.patch a) (fun t => G t a)) :
    Related P (Icc 0 T) A (change A G) ∧ Flow P m A₀ false (Icc 0 T) (change A G) := by
  refine undo_smooth hT ha hg he hs h₀ ?_
  intro t ht a
  have ct : t ∈ closure (interior (Icc 0 T)) := by
    rwa [interior_Icc, closure_Ioo hT.ne]
  exact (hs a).velocity (uniqueDiffOn_Icc hT) ht ct (P.opened a)
    (fun y hy => (hg a y hy).1.2 t ht)

lemma SmoothTime.continuous (h : SmoothTime I U f) :
    ContinuousOn (fun z : ℝ × M => f z.1 z.2) (I ×ˢ U) := by
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_matrix fun i j => continuousOn_iff_continuous_restrict.mp (h i j).continuousOn

lemma SmoothTime.fiber (h : SmoothTime I U f) (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (fun t => f t x) I := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h' : ContDiffOn ℝ ∞ (fun t => fun i j => f t x i j) I := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    exact ((h i j).comp (f := fun s => (s,x)) (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hs => ⟨hs,hx⟩)).contDiffOn
  exact L.contDiff.comp_contDiffOn h'

/-- For a smooth unitary family, the gauge law uses the ordinary pointwise
time derivative. This includes one-sided derivatives at interval endpoints. -/
theorem gauge_of_smooth (o : IsOpen U) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (ct : t ∈ closure (interior I)) (hs : SmoothTime I U g)
    (hg : ∀ u ∈ I, ∀ y ∈ U, Unitary (g u y)) (A : ℝ → Form M r 1) (hx : x ∈ U)
    (v : Tangent M x) (a : Mat r) (ha : HasDerivWithinAt (fun u => part (A u) x v) a I t) :
    let η := fun y => (g t y)ᴴ * derivWithin (fun s => g s y) I t
    let B := transform (A t) (g t) x v
    HasDerivWithinAt (fun u => transform (A u) (g u) x v)
      ((g t x)ᴴ * a * g t x + (diff η x v + B * η x - η x * B)) I t := by
  have hd (y) (hy : y ∈ U) :=
    ((hs.fiber hy).differentiableOn (by simp) t ht).hasDerivWithinAt
  exact gauge o I t ht (hi t ht) g (fun y => derivWithin (fun s => g s y) I t)
    (fun u hu => ⟨hs.slice hu,hg u hu⟩) (hs.velocity hi ht ct o hd) A x hx v a ha

lemma Evolves.smooth {χ g : ℝ → Mat r} (hT : 0 < T) (h : Evolves T χ g)
    (hc : ContDiffOn ℝ ∞ χ (Icc 0 T)) : ContDiffOn ℝ ∞ g (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  have hd : DifferentiableOn ℝ g (Icc 0 T) :=
    fun s hs => (h.2 s hs).differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hd, by simp, ?_⟩
    exact ((hc.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).mul ih).congr
      fun s hs => (h.2 s hs).derivWithin (hu s hs)

open D13Unified.Ch06.LinearVolterra in
lemma evolves_continuous (hT : 0 < T) {χ G : ℝ → M → Mat r}
    (hc : SmoothTime (Icc 0 T) U χ)
    (hg : ∀ y ∈ U, Evolves T (fun s => χ s y) (fun s => G s y)) :
    ContinuousOn (fun z : ℝ × M => G z.1 z.2) (Icc 0 T ×ˢ U) := by
  let L (p : U) (s : ℝ) := ContinuousLinearMap.mul ℝ (Mat r) (χ s p)
  have hL : Continuous (fun q : U × Icc 0 T => L q.1 q.2) :=
    (ContinuousLinearMap.mul ℝ (Mat r)).continuous.comp
      (hc.continuous.comp_continuous (f := fun q : U × Icc 0 T => (q.2.val,q.1.val))
        (continuous_snd.subtype_val.prodMk continuous_fst.subtype_val)
        (fun q => ⟨q.2.property,q.1.property⟩))
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨Y,hY,hy⟩ := joint_dependence 0 T 0 L (fun _ _ => 0) (fun _ => 1)
    ht hL continuous_const continuous_const
  have eq (p : U) : EqOn (fun s => G s p) (Y p) (Icc 0 T) := by
    have ha : ContinuousOn (L p) (Icc 0 T) :=
      (ContinuousLinearMap.mul ℝ (Mat r)).continuous.comp_continuousOn
        (hc.time_continuous p.property)
    have hb : ContinuousOn (fun _ : ℝ => (0 : Mat r)) (Icc 0 T) := continuousOn_const
    obtain ⟨W,_,hw⟩ := existence 0 T 0 (L p) _ 1 ht ha hb
    refine EqOn.trans (hw _ ?_) (hw _ (hY p)).symm
    apply (differential_equivalence 0 T 0 (L p) _ 1 _ ht ha hb).mpr
    have h := hg p p.property
    refine ⟨fun s hs => (h.2 s hs).continuousWithinAt,h.1,fun s hs => ?_⟩
    rw [add_zero]
    exact h.2 s hs
  rw [continuousOn_iff_continuous_restrict]
  let swap : ↥(Icc 0 T ×ˢ U) → U × Icc 0 T :=
    fun q => (⟨q.val.2,q.property.2⟩,⟨q.val.1,q.property.1⟩)
  have sw : Continuous swap := by unfold swap; fun_prop
  apply (hy.comp sw).congr
  intro q
  exact (eq (swap q).1 q.property.1).symm

end Mixed
namespace LinearFlow
open MeasureTheory
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {D : Set E}

def seg (a b : E) (s : ℝ) := a + s • (b - a)

lemma seg_mem (h : Convex ℝ D) {a b} (ha : a ∈ D) (hb : b ∈ D)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : seg a b s ∈ D := by
  have e : seg a b s = (1-s) • a + s • b := by
    simp only [seg, sub_smul, one_smul, smul_sub]
    abel
  rw [e]
  exact h ha hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

def avg (f : E → Y) (a b : E) := ∫ s in (0:ℝ)..1, f (seg a b s)

lemma avg_self (f : E → Y) (a : E) : avg f a a = f a := by
  simp [avg,seg]

lemma avg_cont (hc : Convex ℝ D) {f : E → Y} (h : ContinuousOn f D) :
    ContinuousOn (fun q : E × E => avg f q.1 q.2) (D ×ˢ D) := by
  let r := fun s => (projIcc (0:ℝ) 1 zero_le_one s).val
  have hr : Continuous r := continuous_projIcc.subtype_val
  let g := fun p : ↥(D ×ˢ D) => fun s => f (seg p.val.1 p.val.2 (r s))
  have hg : Continuous (Function.uncurry g) := by
    have hs : Continuous (fun z : ↥(D ×ˢ D) × ℝ => seg z.1.val.1 z.1.val.2 (r z.2)) := by
      unfold seg
      fun_prop
    exact h.comp_continuous hs fun z => seg_mem hc z.1.property.1 z.1.property.2
      (projIcc (0:ℝ) 1 zero_le_one z.2).property
  rw [continuousOn_iff_continuous_restrict]
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 1).congr
  intro p
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp only [g,r,projIcc_of_mem _ hs]

lemma secant (hc : Convex ℝ D) (hu : UniqueDiffOn ℝ D) {f : E → Y}
    (h : ContDiffOn ℝ 1 f D) {a b} (ha : a ∈ D) (hb : b ∈ D) :
    avg (fderivWithin ℝ f D) a b (b-a) = f b - f a := by
  have hm : MapsTo (seg a b) (Icc 0 1) D := fun _ hs => seg_mem hc ha hb hs
  have hs : Continuous (seg a b) := by unfold seg; fun_prop
  have hg := (h.continuousOn_fderivWithin hu le_rfl).comp hs.continuousOn hm
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (f ∘ seg a b)
        (fderivWithin ℝ f D (seg a b s) (b-a)) (Icc 0 1) s := by
    have ds : HasDerivAt (seg a b) (b-a) s := by
      simpa only [seg, one_smul] using! (((hasDerivAt_id' s).smul_const (b-a)).const_add a)
    exact (h.differentiableOn one_ne_zero _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
      s ds.hasDerivWithinAt hm
  have e := D13Unified.integral_eq_sub_on_interval ordConnected_Icc
    (h.continuousOn.comp hs.continuousOn hm) (hg.clm_apply continuousOn_const) hd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  unfold avg
  change (∫ s in (0:ℝ)..1, (fderivWithin ℝ f D ∘ seg a b) s) (b-a) = _
  rw [ContinuousLinearMap.intervalIntegral_apply
    (hg.intervalIntegrable_of_Icc zero_le_one)]
  simpa [Function.comp_def,seg] using e

lemma factor_derivative {a : E} {f : E → Y} {L : E → E →L[ℝ] Y}
    (h : ContinuousWithinAt L D a) (he : ∀ b ∈ D, f b - f a = L b (b-a)) :
    HasFDerivWithinAt f (L a) D a := by
  rw [hasFDerivWithinAt_iff_tendsto]
  have t : Tendsto (fun b => ‖L b - L a‖) (𝓝[D] a) (𝓝 0) := by
    simpa using (h.tendsto.sub (tendsto_const_nhds (x := L a))).norm
  apply squeeze_zero' (Eventually.of_forall fun b => by positivity) _ t
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [he b hb, ← ContinuousLinearMap.sub_apply]
  by_cases hba : b = a
  · simp [hba]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hba)
  rw [inv_mul_le_iff₀ hp, mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

open D13Unified.Ch06.LinearVolterra

variable {T : ℝ}
abbrev strip (T : ℝ) (V : Set E) := Icc 0 T ×ˢ V

structure Sol (T : ℝ) (V : Set E) (A : ℝ × E → Y →L[ℝ] Y) (B : ℝ × E → Y)
    (ξ : Y) (G : ℝ × E → Y) : Prop where
  cont : ContinuousOn G (strip T V)
  init : ∀ x ∈ V, G (0,x) = ξ
  deriv : ∀ x ∈ V, ∀ s ∈ Icc 0 T,
    HasDerivWithinAt (fun t => G (t,x)) (A (s,x) (G (s,x)) + B (s,x)) (Icc 0 T) s

variable {V : Set E} {A : ℝ × E → Y →L[ℝ] Y} {B G : ℝ × E → Y} {ξ : Y}

lemma slice_cont {Z : Type} [TopologicalSpace Z] {f : ℝ × E → Z}
    (h : ContinuousOn f (strip T V)) {x} (hx : x ∈ V) :
    ContinuousOn (fun t => f (t,x)) (Icc 0 T) :=
  h.comp (f := fun t => (t,x)) (continuousOn_id.prodMk continuousOn_const)
    fun _ ht => ⟨ht,hx⟩

lemma solve (hT : 0 < T) (ha : ContinuousOn A (strip T V))
    (hb : ContinuousOn B (strip T V)) (ξ : Y) : ∃ G, Sol T V A B ξ G := by
  classical
  let L := fun p : V => fun t : ℝ => A (t,p.val)
  let b := fun p : V => fun t : ℝ => B (t,p.val)
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have c : Continuous (fun q : V × Icc 0 T => (q.2.val,q.1.val)) := by fun_prop
  have d : ∀ q : V × Icc 0 T, (q.2.val,q.1.val) ∈ strip T V :=
    fun q => ⟨q.2.property,q.1.property⟩
  obtain ⟨f,hf,hh⟩ := joint_dependence 0 T 0 L b (fun _ => ξ)
    ht (ha.comp_continuous c d) (hb.comp_continuous c d) continuous_const
  let G := fun q : ℝ × E => if h : q.2 ∈ V then f ⟨q.2,h⟩ q.1 else ξ
  have e (x) (hx : x ∈ V) (t : ℝ) : G (t,x) = f ⟨x,hx⟩ t := by simp [G,hx]
  refine ⟨G,?_,fun x hx => (e x hx _).trans ((hf ⟨x,hx⟩).initial ht),?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    let swap : ↥(strip T V) → V × Icc 0 T :=
      fun q => (⟨q.val.2,q.property.2⟩,⟨q.val.1,q.property.1⟩)
    have sw : Continuous swap := by unfold swap; fun_prop
    exact (hh.comp sw).congr (fun q => (e _ q.property.2 _).symm)
  intro x hx t ht'
  have k := ((differential_equivalence 0 T 0 (L ⟨x,hx⟩) (b ⟨x,hx⟩) ξ _
    ht (slice_cont ha hx) (slice_cont hb hx)).mp (hf ⟨x,hx⟩)).2.2 t ht'
  rw [e x hx t]
  exact k.congr (fun s _ => e x hx s) (e x hx t)

lemma agree (hT : 0 < T) {a : ℝ → Y →L[ℝ] Y} {b u v : ℝ → Y}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (h0 : u 0 = v 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (a t (u t) + b t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (a t (v t) + b t) (Icc 0 T) t) :
    EqOn u v (Icc 0 T) := by
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨w,_,hw⟩ := existence 0 T 0 a b (v 0) ht ha hb
  have e := fun y => (differential_equivalence 0 T 0 a b (v 0) y ht ha hb).mpr
  exact (hw _ (e u ⟨fun t h => (hu t h).continuousWithinAt,h0,hu⟩)).trans
    (hw _ (e v ⟨fun t h => (hv t h).continuousWithinAt,rfl,hv⟩)).symm

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

def leftPoint (q : ℝ × E × E) := (q.1,q.2.1)
def rightPoint (q : ℝ × E × E) := (q.1,q.2.2)

def slope (T : ℝ) (V : Set E) (f : ℝ × E → Z) (q : ℝ × E × E) : E →L[ℝ] Z :=
  (avg (fderivWithin ℝ f (strip T V)) (leftPoint q) (rightPoint q)).comp
    (ContinuousLinearMap.inr ℝ ℝ E)

lemma slope_cont (hc : Convex ℝ V) (hu : UniqueDiffOn ℝ (strip T V))
    {f : ℝ × E → Z} (hf : ContDiffOn ℝ 1 f (strip T V)) :
    ContinuousOn (slope T V f) (strip T (V ×ˢ V)) := by
  have h := avg_cont ((convex_Icc (0:ℝ) T).prod hc)
    (hf.continuousOn_fderivWithin hu le_rfl)
  have cp : Continuous (fun q : ℝ × E × E => (leftPoint q,rightPoint q)) := by
    unfold leftPoint rightPoint
    fun_prop
  exact (h.comp cp.continuousOn
    (fun _ hq => ⟨⟨hq.1,hq.2.1⟩,hq.1,hq.2.2⟩)).clm_comp continuousOn_const

lemma slope_apply (hc : Convex ℝ V) (hu : UniqueDiffOn ℝ (strip T V))
    {f : ℝ × E → Z} (hf : ContDiffOn ℝ 1 f (strip T V))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x y : E} (hx : x ∈ V) (hy : y ∈ V) :
    slope T V f (t,x,y) (y-x) = f (t,y) - f (t,x) := by
  have e := secant ((convex_Icc (0:ℝ) T).prod hc) hu hf
    (show (t,x) ∈ strip T V from ⟨ht,hx⟩) (show (t,y) ∈ strip T V from ⟨ht,hy⟩)
  rw [show (t,y) - (t,x) = ((0:ℝ),y-x) by simp] at e
  exact e

def liftOp (A : ℝ × E → Y →L[ℝ] Y) (q : ℝ × E) :=
  ContinuousLinearMap.compL ℝ E Y Y (A q)

def forcing (T : ℝ) (V : Set E) (A : ℝ × E → Y →L[ℝ] Y) (B G : ℝ × E → Y)
    (q : ℝ × E × E) : E →L[ℝ] Y :=
  (ContinuousLinearMap.apply ℝ Y (G (leftPoint q))).comp (slope T V A q) + slope T V B q

lemma solve_slope (hT : 0 < T) (hc : Convex ℝ V) (hu : UniqueDiffOn ℝ (strip T V))
    (ha : ContDiffOn ℝ 1 A (strip T V)) (hb : ContDiffOn ℝ 1 B (strip T V))
    (h : Sol T V A B ξ G) :
    ∃ H, Sol T (V ×ˢ V) (liftOp A ∘ rightPoint) (forcing T V A B G) 0 H := by
  apply solve hT
  · have c : Continuous (rightPoint (E := E)) := by unfold rightPoint; fun_prop
    exact (ContinuousLinearMap.compL ℝ E Y Y).continuous.comp_continuousOn
      (ha.continuousOn.comp c.continuousOn (fun _ hz => ⟨hz.1,hz.2.2⟩))
  · have c : Continuous (leftPoint (E := E)) := by unfold leftPoint; fun_prop
    have g := h.cont.comp (s := strip T (V ×ˢ V)) c.continuousOn
      (fun _ hz => ⟨hz.1,hz.2.1⟩)
    exact (((ContinuousLinearMap.apply ℝ Y).continuous.comp_continuousOn g).clm_comp
      (slope_cont hc hu ha)).add (slope_cont hc hu hb)

variable {H : ℝ × E × E → E →L[ℝ] Y}

/-- By uniqueness for the linear ODE, the solution of the equation for
the averaged derivatives factors the spatial increment of the original solution. -/
lemma slope_identity (hT : 0 < T) (hc : Convex ℝ V) (hu : UniqueDiffOn ℝ (strip T V))
    (ha : ContDiffOn ℝ 1 A (strip T V)) (hb : ContDiffOn ℝ 1 B (strip T V))
    (h : Sol T V A B ξ G)
    (hs : Sol T (V ×ˢ V) (liftOp A ∘ rightPoint) (forcing T V A B G) 0 H)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) {t} (ht : t ∈ Icc 0 T) :
    G (t,y) - G (t,x) = H (t,x,y) (y-x) := by
  let b := fun s => (A (s,y) - A (s,x)) (G (s,x)) + (B (s,y) - B (s,x))
  have cb : ContinuousOn b (Icc 0 T) :=
    (((slice_cont ha.continuousOn hy).sub (slice_cont ha.continuousOn hx)).clm_apply
      (slice_cont h.cont hx)).add ((slice_cont hb.continuousOn hy).sub (slice_cont hb.continuousOn hx))
  have m : (x,y) ∈ V ×ˢ V := ⟨hx,hy⟩
  refine agree hT (u := fun s => G (s,y) - G (s,x)) (v := fun s => H (s,x,y) (y-x))
    (slice_cont ha.continuousOn hy) cb ?_ ?_ ?_ ht
  · simp [h.init _ hx,h.init _ hy,hs.init _ m]
  · intro s h'
    have e := (h.deriv y hy s h').sub (h.deriv x hx s h')
    convert e using 1
    simp only [b, map_sub, sub_apply]
    abel
  intro s h'
  have d := (hs.deriv (x,y) m s h').clm_apply (hasDerivWithinAt_const s (Icc 0 T) (y-x))
  simp only [map_zero, add_zero, add_apply, forcing, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, slope_apply hc hu ha h' hx hy,
    slope_apply hc hu hb h' hx hy] at d
  exact d

def vel (A : ℝ × E → Y →L[ℝ] Y) (B G : ℝ × E → Y) (q : ℝ × E) :=
  A q (G q) + B q

lemma time_identity (ha : ContinuousOn A (strip T V)) (hb : ContinuousOn B (strip T V))
    (h : Sol T V A B ξ G) {x} (hx : x ∈ V) {s t} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    G (t,x) - G (s,x) = (t-s) • avg (vel A B G) (s,x) (t,x) := by
  have hm : MapsTo (seg s t) (Icc 0 1) (Icc 0 T) :=
    fun _ hu => seg_mem (convex_Icc _ _) hs ht hu
  have c : Continuous (seg s t) := by unfold seg; fun_prop
  have cv : ContinuousOn (vel A B G) (strip T V) := (ha.clm_apply h.cont).add hb
  have hd (u) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun v => G (seg s t v,x))
        ((t-s) • vel A B G (seg s t u,x)) (Icc 0 1) u := by
    have du : HasDerivAt (seg s t) (t-s) u := by
      simpa only [seg, one_smul] using! (((hasDerivAt_id' u).smul_const (t-s)).const_add s)
    exact (h.deriv x hx _ (hm hu)).scomp u du.hasDerivWithinAt hm
  have e := D13Unified.integral_eq_sub_on_interval ordConnected_Icc
    ((slice_cont h.cont hx).comp c.continuousOn hm)
    (continuousOn_const.smul ((slice_cont cv hx).comp c.continuousOn hm)) hd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  unfold avg
  rw [← intervalIntegral.integral_smul]
  simpa [Function.comp_def,seg] using e.symm

def combine (u : Y) (D : E →L[ℝ] Y) : ℝ × E →L[ℝ] Y :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × E) Y (ContinuousLinearMap.fst ℝ ℝ E) u +
    D.comp (ContinuousLinearMap.snd ℝ ℝ E)

lemma joint_deriv (hT : 0 < T) (hc : Convex ℝ V) (hu : UniqueDiffOn ℝ (strip T V))
    (ha : ContDiffOn ℝ 1 A (strip T V)) (hb : ContDiffOn ℝ 1 B (strip T V))
    (h : Sol T V A B ξ G)
    (hs : Sol T (V ×ˢ V) (liftOp A ∘ rightPoint) (forcing T V A B G) 0 H)
    (p) (hp : p ∈ strip T V) :
    HasFDerivWithinAt G (combine (vel A B G p) (H (p.1,p.2,p.2))) (strip T V) p := by
  let u := fun q : ℝ × E => avg (vel A B G) p (q.1,p.2)
  let D := fun q : ℝ × E => H (q.1,p.2,q.2)
  have cv : ContinuousOn (vel A B G) (strip T V) :=
    (ha.continuousOn.clm_apply h.cont).add hb.continuousOn
  have cu : ContinuousOn u (strip T V) :=
    (avg_cont ((convex_Icc (0:ℝ) T).prod hc) cv).comp
      (f := fun q : ℝ × E => (p,q.1,p.2)) (by fun_prop) (fun _ hq => ⟨hp,hq.1,hp.2⟩)
  have cd : ContinuousOn D (strip T V) :=
    hs.cont.comp (f := fun q : ℝ × E => (q.1,p.2,q.2)) (by fun_prop)
      (fun _ hq => ⟨hq.1,hp.2,hq.2⟩)
  have cl : ContinuousOn (fun q => combine (u q) (D q)) (strip T V) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) Y
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn cu).add
        (cd.clm_comp continuousOn_const)
  have ep : u p = vel A B G p := avg_self _ _
  rw [← ep]
  apply factor_derivative (cl p hp)
  intro q hq
  change G q - G p = (q.1-p.1) • u q + H (q.1,p.2,q.2) (q.2-p.2)
  unfold u
  rw [← slope_identity hT hc hu ha hb h hs hp.2 hq.2 hq.1,
    ← time_identity ha.continuousOn hb.continuousOn h hp.2 hp.1 hq.1]
  simp only [Prod.mk.eta]
  abel

def diag (p : ℝ × E) := (p.1,p.2,p.2)

lemma diagonal (hs : Sol T (V ×ˢ V) (liftOp A ∘ rightPoint) (forcing T V A B G) 0 H) :
    Sol T V (liftOp A) (forcing T V A B G ∘ diag) 0 (H ∘ diag) where
  cont := hs.cont.comp (by unfold diag; fun_prop) (fun _ hp => ⟨hp.1,hp.2,hp.2⟩)
  init x hx := hs.init (x,x) ⟨hx,hx⟩
  deriv x hx := hs.deriv (x,x) ⟨hx,hx⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2200000 in
/-- Joint regularity up to both time endpoints. The induction ranges over
Banach targets so it also applies to the operator-valued equation obtained
by restricting the spatial increment formula to the diagonal. -/
lemma regular (hT : 0 < T) (ho : IsOpen V) (hc : Convex ℝ V) (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a : ℝ × E → W →L[ℝ] W} {b g : ℝ × E → W} {c : W},
    ContDiffOn ℝ n a (strip T V) → ContDiffOn ℝ n b (strip T V) →
    Sol T V a b c g → ContDiffOn ℝ n g (strip T V) := by
  have hu := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  induction n with
  | zero => intro W _ _ _ a b g c _ _ h; exact contDiffOn_zero.mpr h.cont
  | succ n ih =>
    intro W _ _ _ a b g c ha hb h
    rw [Nat.cast_succ] at ha hb ⊢
    have ha' := ha.of_le (by simp : (1:ℕ∞ω) ≤ n + 1)
    have hb' := hb.of_le (by simp : (1:ℕ∞ω) ≤ n + 1)
    obtain ⟨H,hs⟩ := solve_slope hT hc hu ha' hb' h
    have hd := joint_deriv hT hc hu ha' hb' h hs
    rw [contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun p hp => (hd p hp).differentiableWithinAt,by simp,?_⟩
    have le : (n:ℕ∞ω) ≤ n + 1 := by simp
    have hg := ih (ha.of_le le) (hb.of_le le) h
    have hv : ContDiffOn ℝ n (vel a b g) (strip T V) :=
      ((ha.of_le le).clm_apply hg).add (hb.of_le le)
    have hl : ContDiffOn ℝ n (liftOp a) (strip T V) := by
      let L : (W →L[ℝ] W) →L[ℝ] ((E →L[ℝ] W) →L[ℝ] E →L[ℝ] W) := ContinuousLinearMap.compL ℝ E W W
      have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω)) (E := W →L[ℝ] W)
        (F := (E →L[ℝ] W) →L[ℝ] E →L[ℝ] W) L
      exact hL.comp_contDiffOn (ha.of_le le)
    have hf : ContDiffOn ℝ n (forcing T V a b g ∘ diag) (strip T V) := by
      have da := ((contDiffOn_succ_iff_fderivWithin hu).mp ha).2.2
      have db := ((contDiffOn_succ_iff_fderivWithin hu).mp hb).2.2
      simp only [Function.comp_def,forcing,diag,leftPoint,rightPoint,slope,avg_self]
      let ev : W →L[ℝ] ((W →L[ℝ] W) →L[ℝ] W) := ContinuousLinearMap.apply ℝ W
      have ci : ContDiffOn ℝ n (fun _ : ℝ × E => ContinuousLinearMap.inr ℝ ℝ E) (strip T V) := contDiffOn_const
      have ea := da.clm_comp ci
      have eb := db.clm_comp ci
      have sv := (ev.contDiff.comp_contDiffOn hg).clm_comp ea
      exact sv.add eb
    have hh := ih hl hf (diagonal hs)
    have k : ContDiffOn ℝ n (fun p => combine (vel a b g p) ((H ∘ diag) p)) (strip T V) :=
      ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) W
        (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn hv).add
          (hh.clm_comp contDiffOn_const)
    exact k.congr fun p hp => (hd p hp).fderivWithin (hu p hp)

end LinearFlow

open LinearFlow

lemma evolves_chart (hT : 0 < T) {χ G : ℝ → M → Mat r}
    (hc : SmoothTime (Icc 0 T) U χ)
    (hg : ∀ y ∈ U, Evolves T (fun s => χ s y) (fun s => G s y))
    {V : Set (Model M)} (ho : IsOpen V) (hv : Convex ℝ V)
    {e : Model M → M} (hm : MapsTo e V U) (he : ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ e V)
    (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Model M => G p.1 (e p.2) i j) (strip T V) := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  let a := fun p : ℝ × Model M => ContinuousLinearMap.mul ℝ (Mat r) (χ p.1 (e p.2))
  let g := fun p : ℝ × Model M => G p.1 (e p.2)
  have k : ContMDiffOn 𝓘(ℝ,ℝ × Model M) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun z => (z.1,e z.2)) (strip T V) :=
    contDiffOn_fst.contMDiffOn.prodMk (he.comp contDiffOn_snd.contMDiffOn (fun _ hz => hz.2))
  have ha : ContDiffOn ℝ ∞ a (strip T V) := by
    have c : ContDiffOn ℝ ∞ (fun p : ℝ × Model M => fun k l => χ p.1 (e p.2) k l) (strip T V) :=
      contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr fun v =>
        ((hc u v).comp k (fun _ hz => ⟨hz.1, hm hz.2⟩)).contDiffOn
    exact (ContinuousLinearMap.mul ℝ (Mat r)).contDiff.comp_contDiffOn
      (L.contDiff.comp_contDiffOn c)
  have sol : Sol T V a (fun _ => 0) 1 g := by
    refine ⟨(evolves_continuous hT hc hg).comp k.continuousOn
      (fun _ hz => ⟨hz.1,hm hz.2⟩),fun _ hy => (hg _ (hm hy)).1,?_⟩
    intro y hy s hs
    rw [add_zero]
    exact (hg _ (hm hy)).2 s hs
  have h : ContDiffOn ℝ ∞ g (strip T V) := contDiffOn_infty.mpr fun n =>
    regular hT ho hv n (ha.of_le (by simp)) contDiffOn_const sol
  exact contDiffOn_pi.mp (contDiffOn_pi.mp (L.symm.contDiff.comp_contDiffOn h) i) j

lemma evolves_joint (hM : Closed M) (hT : 0 < T) (o : IsOpen U) {χ G : ℝ → M → Mat r}
    (hc : SmoothTime (Icc 0 T) U χ)
    (hg : ∀ y ∈ U, Evolves T (fun s => χ s y) (fun s => G s y)) :
    SmoothTime (Icc 0 T) U G := by
  intro i j z hz
  let x := z.2
  let e := extChartAt M.model x
  obtain ⟨D,op,hd,_,hm,he⟩ := smooth_chart_strip hM o hz.2
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp op _ hd
  let V := Metric.ball (e x) ε
  have hv : e x ∈ V := Metric.mem_ball_self hε
  have c := evolves_chart hT hc hg Metric.isOpen_ball (convex_ball _ _)
    (hm.mono_left hs) (he.mono hs) i j
  let W := e.source ∩ e ⁻¹' V
  have k : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (Icc 0 T ×ˢ W) :=
    contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (I := M.model) (x := x)).comp
      contMDiffOn_snd (fun p hp => by
        change p.2 ∈ (chartAt _ x).source
        rw [← extChartAt_source (I := M.model)]
        exact hp.2.1))
  have g : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ,ℂ) ∞
      (fun p : ℝ × M => G p.1 p.2 i j) (Icc 0 T ×ˢ W) := by
    apply (c.contMDiffOn.comp k (fun _ hp => ⟨hp.1,hp.2.2⟩)).congr
    intro p hp
    change G p.1 p.2 i j = G p.1 (e.symm (e p.2)) i j
    rw [e.left_inv hp.2.1]
  have wn : W ∈ 𝓝 x := inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    ((contMDiffAt_extChartAt (I := M.model) (n := ∞) (x := x)).continuousAt
      (Metric.isOpen_ball.mem_nhds hv))
  apply (g z ⟨hz.1,mem_of_mem_nhds wn⟩).mono_of_mem_nhdsWithin
  have sn : Prod.snd ⁻¹' W ∈ 𝓝 z := continuous_snd.continuousAt wn
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds sn] with p hp hq using ⟨hp.1,hq⟩

theorem undo_fixed (hM : Closed M) (hT : 0 < T) {m : RiemannianMetric M}
    (h₀ : Connection P A₀) (ha : Flow P m A₀ true (Icc 0 T) A) :
    ∃ B, Related P (Icc 0 T) A B ∧ Flow P m A₀ false (Icc 0 T) B := by
  obtain ⟨G,hg,he⟩ := gauge_exists hT h₀ ha
  exact ⟨_,undo_joint hT h₀ ha hg he fun a => evolves_joint hM hT (P.opened a)
    (chi_joint (uniqueDiffOn_Icc hT) ha.1 h₀ m a) (fun y hy => (hg a y hy).1)⟩

/-- The scalar principal part gives short-time existence via C06.05 on the
bundle of skew-Hermitian one-forms. The gauge ODE removes the correction
on the entire interval of any smooth gauge-fixed solution. -/
theorem heat : heatFlow := by
  intro M hM r P m A₀ h₀
  exact ⟨GaugeHeat.fixed_exists strictParabolic hM P m A₀ h₀,
    fun _ hT _ ha => undo_fixed hM hT h₀ ha⟩

end IndexGeometry.GEO12.C606
