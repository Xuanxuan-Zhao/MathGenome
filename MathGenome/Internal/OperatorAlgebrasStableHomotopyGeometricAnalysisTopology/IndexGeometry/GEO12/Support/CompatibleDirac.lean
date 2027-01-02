import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompatibleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Support.CompatibleDirac
open Geometry Spin TensorCalculus Transport.Native Set
set_option maxHeartbeats 1000000

theorem odd : Specs.IndexGeometry.GEO12.CompatibleDirac.odd := by
  intro M g E C G s x
  have he (v : Tangent M x) (w : E.fiber x) :
      G.gamma x (C.c x v w) = -C.c x v (G.gamma x w) :=
    LinearMap.congr_fun (G.odd x v) w
  simp only [dirac, Spin.contraction, G.parallel univ isOpen_univ _ s.property x (mem_univ x),
    map_sum, map_smul, he, smul_neg, Finset.sum_neg_distrib, neg_neg]

variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  (C : CliffordModule g E) (L : ℂ →L[ℝ] ℝ)

def left (x : M) (t : E.fiber x) : E.fiber x →ₗ[ℂ] ℂ where
  toFun u := C.h.h x u t
  map_add' u v := C.h.add x u v t
  map_smul' a u := C.h.linear x a u t

def current (s t : Sec E) : OneForm M := fun x =>
  L.toLinearMap.comp (((left C x (t x)).comp
    (LinearMap.applyₗ (R := ℂ) (M := E.fiber x) (M₂ := E.fiber x) (s x))).restrictScalars ℝ
    |>.comp (C.c x))

theorem restrictSec {U V : Set M} {s : Sec E} (h : E.SectionOn U s) (hs : V ⊆ U) :
    E.SectionOn V s := fun a i => (h a i).mono fun _ hz => ⟨hs hz.1, hz.2⟩

theorem pairDiff {U : Set M} (ho : IsOpen U) {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) {x : M} (hx : x ∈ U)
    (p : Tangent M x) :
    d (fun y => L (C.h.h y (s y) (t y))) x p =
      L (C.h.h x (covD C.D s x p) (t x)) + L (C.h.h x (s x) (covD C.D t x p)) := by
  have hd := ((C.h.smooth U ho _ _ hs ht).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt
    (by simp)
  change mfderiv M.model 𝓘(ℝ, ℝ) (L ∘ fun y => C.h.h y (s y) (t y)) x p = _
  rw [mfderiv_comp_apply x ((L.contMDiff (n := ∞)).mdifferentiable (by simp) _) hd, mfderiv_eq_fderiv,
    L.fderiv, ← map_add, ← C.unitary U ho _ _ hs ht x hx]
  rfl

theorem pairDirac (s : Sec E) (x : M) (v : E.fiber x) :
    L (C.h.h x (dirac C s x) v) =
      traceMetric g x (fun u w => L (C.h.h x (C.c x u (covD C.D s x w)) v)) := by
  change L (left C x v _ ) = _
  simp only [dirac, Spin.contraction, map_sum, map_smul]
  have h (r : ℝ) (z : ℂ) : L ((r : ℂ) • z) = r * L z := by
    rw [Complex.coe_smul, map_smul, smul_eq_mul]
  simp only [h, traceMetric]
  rfl

theorem currentDiv (s t : E.Section) :
    VectorFieldOn M univ (raised g (current C L s.val t.val)) ∧
    divergence g (raised g (current C L s.val t.val)) =
      fun x => L (C.h.h x (dirac C s.val x) (t.val x) -
        C.h.h x (s.val x) (dirac C t.val x)) := by
  let X := raised g (current C L s.val t.val)
  have hs (U : Set M) := restrictSec s.property (subset_univ U)
  have ht (U : Set M) := restrictSec t.property (subset_univ U)
  have hX : VectorFieldOn M univ X := by
    apply raised_smooth g isOpen_univ
    intro V hv _ Y hy
    exact L.contMDiff.comp_contMDiffOn (C.h.smooth V hv _ _
      (C.smooth V hv _ _ hy (hs V)) (ht V))
  refine ⟨hX, ?_⟩
  have hp (y : M) (v : Tangent M y) :
      g.g y v (X y) = L (C.h.h y (C.c y v (s.val y)) (t.val y)) :=
    metricDual M g y (current C L s.val t.val y) v
  funext x
  let K := L.comp Complex.conjCLE.toContinuousLinearMap
  have hk (a b : E.fiber x) : L (C.h.h x a b) = K (C.h.h x b a) := by
    rw [C.h.hermitian x b a]; rfl
  rw [map_sub, hk (s.val x), pairDirac, pairDirac, ← trace_sub, ← trace_swap]
  apply congrArg (traceMetric g x)
  funext p v
  let U := (extChartAt M.model x).source
  have ho : IsOpen U := isOpen_extChartAt_source x
  have hx : x ∈ U := mem_extChartAt_source x
  have h := compatible M g U ho _ _ _ (extend_smooth x p) (extend_smooth x v)
    (hX.mono (subset_univ U)) x hx
  simp only [nabla, extend_self, hp] at h
  rw [pairDiff C L ho (C.smooth U ho _ _ (extend_smooth x v) (hs U)) (ht U) hx,
    C.compatible U ho _ _ (extend_smooth x v) (hs U) x hx, extend_self,
    C.h.add, map_add, C.skew x v (s.val x), map_neg, hk (s.val x)] at h
  change g.g x (Geometry.leviCivita g X x p) v = _
  rw [g.symm]
  linarith! only [h]

theorem symmetry : Specs.IndexGeometry.GEO12.CompatibleDirac.symmetry := by
  intro M g E C s t L
  obtain ⟨hX,h⟩ := currentDiv C L s t
  refine ⟨⟨_, hX, fun x v => metricDual M g x (current C L s.val t.val x) v, h⟩, ?_⟩
  obtain ⟨G,hG,A,hA⟩ := Transport.existence g
  let X := raised g (current C L s.val t.val)
  let Y : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field X, fun x => (Transport.smooth_genome isOpen_univ X).mp hX x (mem_univ x)⟩
  let _ := C.closed.1
  obtain ⟨F,hF,he⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless G A hA
    ((Integration.boundary_eq M).trans C.closed.2) Y isClosed_closure.isCompact
  refine ⟨G,hG,F,fun x => (hF x).trans ?_,he⟩
  exact (Integration.divergenceComparison M g G hG A Y X
    (fun y => Transport.nabla_eq g G A hG hA isOpen_univ hX (mem_univ y)) x).trans (congrFun h x)

theorem splitSum {n : ℕ} {A : Type} [AddCommGroup A] (f : Fin n → Fin n → A) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) +
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (f i j + f j i) := by
  let a (i j : Fin n) := if i < j then f i j else 0
  let b (i j : Fin n) := if i < j then f j i else 0
  have h (i j : Fin n) :
      f i j = (if i = j then f i j else 0) + (a i j + b j i) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [a,b,h,h.ne,h.not_gt]
    · subst j; simp [a,b]
    · simp [a,b,h,h.ne',h.not_gt]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + (a i j + b j i)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (f := fun i j => b j i)]
      simp only [Finset.sum_filter, a, b]

theorem cliffordSplit {x : M} (b : Frame M x) (hb : orthonormal g x b)
    (H : Fin M.dim → Fin M.dim → E.fiber x) :
    ∑ i, ∑ j, C.c x (b i) (C.c x (b j) (H i j)) =
      -(∑ i, H i i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
        C.c x (b i) (C.c x (b j) (H i j - H j i)) := by
  have hg (i j) : g.g x (b i) (b j) = if i = j then 1 else 0 :=
    congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) hb
  have hc (i j) (u : E.fiber x) :
      C.c x (b i) (C.c x (b j) u) + C.c x (b j) (C.c x (b i) u) =
        ((-2 : ℂ) * (g.g x (b i) (b j) : ℂ)) • u :=
    LinearMap.congr_fun (C.clifford x (b i) (b j)) u
  rw [splitSum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have he := hc i i (H i i)
    rw [hg, ite_eq_left rfl, Complex.ofReal_one, mul_one, neg_smul, ← two_smul ℂ] at he
    apply (smul_right_injective (E.fiber x) (two_ne_zero : (2 : ℂ) ≠ 0))
    simpa only [smul_neg] using he
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have he := hc i j (H j i)
    rw [hg, ite_eq_right (Finset.mem_filter.mp hj).2.ne, Complex.ofReal_zero, mul_zero, zero_smul] at he
    rw [map_sub, map_sub, sub_eq_add_neg, eq_neg_of_add_eq_zero_right he]

/-- Real component of the Hermitian pairing used to differentiate the metric contraction. -/
def tested (s t : Sec E) : BilinearField M := fun x => {
  toFun := fun u => {
    toFun := fun v => L (C.h.h x (C.c x u (covD C.D s x v)) (t x))
    map_add' := by
      intro v w
      have e : covD C.D s x (v+w) = covD C.D s x v + covD C.D s x w :=
        map_add (C.D.D s x) v w
      rw [e, map_add, C.h.add, map_add]
    map_smul' := by
      intro r v
      have e : covD C.D s x (r • v) = (r : ℂ) • covD C.D s x v := by
        rw [Complex.coe_smul]
        exact map_smul (C.D.D s x) r v
      rw [e, map_smul, C.h.linear, ← Complex.real_smul, map_smul]
      rfl }
  map_add' := by
    intro u w
    apply LinearMap.ext
    intro v
    change L (C.h.h x (C.c x (u+w) (covD C.D s x v)) (t x)) = _
    rw [map_add, LinearMap.add_apply, C.h.add, map_add]
    rfl
  map_smul' := by
    intro r u
    apply LinearMap.ext
    intro v
    change L (C.h.h x (C.c x (r • u) (covD C.D s x v)) (t x)) =
      r • L (C.h.h x (C.c x u (covD C.D s x v)) (t x))
    rw [map_smul, ← Complex.coe_smul, LinearMap.smul_apply, C.h.linear,
      ← Complex.real_smul, map_smul] }

theorem testedSmooth {U : Set M} {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) : bilinearOn U (tested C L s t) := by
  intro V hv hsub X Y hX hY
  exact L.contMDiff.comp_contMDiffOn (C.h.smooth V hv _ _
    (C.smooth V hv _ _ hX (C.D.smooth V hv _ _ (restrictSec hs hsub) hY)) (restrictSec ht hsub))

theorem pairingSmooth {U : Set M} (ho : IsOpen U) {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    ScalarOn M U (fun x => L (C.h.h x (dirac C s x) (t x))) := by
  apply (contraction_smooth g _ ho (testedSmooth C L hs ht)).congr
  intro x _
  exact pairDirac C L s x (t x)

theorem traceOrtho (B : BilinearField M) {x : M} (b : Frame M x) (hb : orthonormal g x b) :
    TensorCalculus.contraction g B x = ∑ i, B x (b i) (b i) := by
  let A := raiseEnd g B x
  have ht : TensorCalculus.contraction g B x = LinearMap.trace ℝ _ A := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (basis x)]
    unfold TensorCalculus.contraction traceMetric
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact (show _ = (basis x).coord i (A (basis x i)) by
      rw [coord_inverse g]
      simp only [A, raise_pair])
  have h (v : Tangent M x) (i) : b.repr v i = g.g x v (b i) := by
    have hh (j) : g.g x (b j) (b i) = if j = i then 1 else 0 :=
      congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A j i) hb
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hh]
    simp
  rw [ht, LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h]
  exact raise_pair g B x _ _

theorem metricTest {x : M} {a b : E.fiber x}
    (he : ∀ v, Complex.reCLM (C.h.h x a v) = Complex.reCLM (C.h.h x b v)) : a = b := by
  by_contra h
  have hp := C.h.positive x (a-b) (sub_ne_zero.mpr h)
  have hz : Complex.reCLM (left C x (a-b) (a-b)) = 0 := by
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr (he _)
  exact hp.ne' hz

theorem diracOrtho (s : Sec E) {x : M} (b : Frame M x) (hb : orthonormal g x b) :
    dirac C s x = ∑ i, C.c x (b i) (covD C.D s x (b i)) := by
  apply metricTest C
  intro v
  let t : Sec E := fun y => (E.coord x y).symm (E.coord x x v)
  have ht : t x = v := LinearEquiv.symm_apply_apply _ _
  rw [pairDirac, ← ht]
  change TensorCalculus.contraction g (tested C Complex.reCLM s t) x =
    Complex.reCLM (left C x (t x) _)
  rw [traceOrtho _ b hb, map_sum, map_sum]
  rfl

theorem diracChart (s : Sec E) {a x : M} (hx : x ∈ (extChartAt M.model a).source) :
    dirac C s x = ∑ i, C.c x (coordField a i x)
      (covD C.D s x (raised g (coframe a i) x)) := by
  apply metricTest C
  intro v
  let t : Sec E := fun y => (E.coord x y).symm (E.coord x x v)
  have ht : t x = v := LinearEquiv.symm_apply_apply _ _
  rw [pairDirac, ← ht]
  let B := tested C Complex.reCLM s t
  change TensorCalculus.contraction g B x = Complex.reCLM (left C x (t x) _)
  rw [contraction_chart g B hx, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← metricDual M g x (coframe a i x), raise_pair]
  rfl

theorem diracSmooth {U : Set M} (ho : IsOpen U) {s : Sec E} (hs : E.SectionOn U s) :
    E.SectionOn U (dirac C s) := by
  intro a j x hx
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V ∩ E.patch a := ⟨⟨hx.1,mem_extChartAt_source x⟩,hx.2⟩
  let F (i : Fin M.dim) : Sec E := fun y => C.c y (coordField x i y)
    (covD C.D s y (raised g (coframe x i) y))
  have hF (i) : E.SectionOn V (F i) :=
    C.smooth V hv _ _ ((extend_smooth x (basis x i)).mono inter_subset_right)
      (C.D.smooth V hv _ _ (restrictSec hs inter_subset_left)
        ((raised_smooth g (isOpen_extChartAt_source x) (coframe_smooth i)).mono inter_subset_right))
  apply ContMDiffAt.contMDiffWithinAt
  have nh := (hv.inter (E.opened a)).mem_nhds hm
  apply (ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    (hF i a j).contMDiffAt nh).congr_of_eventuallyEq
  filter_upwards [nh] with y hy
  rw [diracChart C s hy.1.2, map_sum, Finset.sum_apply]

def hessian (s : Sec E) (x : M) (p v : Tangent M x) :=
  covD C.D (bundleNabla C.D (extend x v) s) x p -
    covD C.D s x (Geometry.leviCivita g (extend x v) x p)

theorem hessianSkew (s : Sec E) (x : M) (p v : Tangent M x) :
    hessian C s x p v - hessian C s x v p =
      Geometry.bundleCurvature C.D (extend x p) (extend x v) s x := by
  have he (a b : Tangent M x) :
      covD C.D s x (a-b) = covD C.D s x a - covD C.D s x b :=
    map_sub (C.D.D s x) a b
  unfold hessian Geometry.bundleCurvature
  simp only [bundleNabla, extend_self, ← torsion_extend g x p v, he]
  abel

theorem testedDerivative {U : Set M} (ho : IsOpen U) {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) {x : M} (hx : x ∈ U)
    (p u v : Tangent M x) :
    bilinearD g (tested C L s t) x p u v =
      L (C.h.h x (C.c x u (hessian C s x p v)) (t x)) +
      L (C.h.h x (C.c x u (covD C.D s x v)) (covD C.D t x p)) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have e (w) : VectorFieldOn M V (extend x w) := (extend_smooth x w).mono inter_subset_right
  have hn : E.SectionOn V (bundleNabla C.D (extend x v) s) :=
    C.D.smooth V hv s _ (restrictSec hs inter_subset_left) (e v)
  have h := pairDiff C L hv (C.smooth V hv _ _ (e u) hn)
    (restrictSec ht inter_subset_left) hm p
  rw [C.compatible V hv _ _ (e u) hn x hm, C.h.add, map_add] at h
  have hn' : bundleNabla C.D (extend x v) s x = covD C.D s x v := by
    simp only [bundleNabla, extend_self]
  rw [hn', extend_self] at h
  change d (fun y => C.h.h y (C.c y (extend x u y)
    (covD C.D s y (extend x v y))) (t y) |> L) x p -
    L (C.h.h x (C.c x (Geometry.leviCivita g (extend x u) x p) (covD C.D s x v)) (t x)) -
    L (C.h.h x (C.c x u (covD C.D s x (Geometry.leviCivita g (extend x v) x p))) (t x)) = _
  have sub (a b : E.fiber x) :
      C.h.h x (a-b) (t x) = C.h.h x a (t x) - C.h.h x b (t x) :=
    map_sub (left C x (t x)) a b
  rw [hessian, map_sub, sub, map_sub]
  linarith! only [h]

theorem diracDerivative {U : Set M} (ho : IsOpen U) {s : Sec E}
    (hs : E.SectionOn U s) {x : M} (hx : x ∈ U) (p : Tangent M x) (z : E.fiber x) :
    L (C.h.h x (covD C.D (dirac C s) x p) z) =
    traceMetric g x (fun u v => L (C.h.h x (C.c x u (hessian C s x p v)) z)) := by
  let t : Sec E := fun y => (E.coord x y).symm (E.coord x x z)
  let V := U ∩ E.patch x
  have hv : IsOpen V := ho.inter (E.opened x)
  have hm : x ∈ V := ⟨hx,E.covers x⟩
  have ht : E.SectionOn V t := by
    intro a i
    exact (E.transition a x (E.coord x x z) i).mono fun _ h => ⟨h.2,h.1.2⟩
  have hz : t x = z := LinearEquiv.symm_apply_apply _ _
  have hs' : E.SectionOn V s := restrictSec hs inter_subset_left
  have h := contraction_derivative g _ hv hm (testedSmooth C L hs' ht) p
  have he : TensorCalculus.contraction g (tested C L s t) =
      fun y => L (C.h.h y (dirac C s y) (t y)) :=
    funext fun y => (pairDirac C L s y (t y)).symm
  rw [he, pairDiff C L hv (diracSmooth C hv hs') ht hm, pairDirac] at h
  have eq : bilinearD g (tested C L s t) x p = fun u v =>
      L (C.h.h x (C.c x u (hessian C s x p v)) (t x)) +
      L (C.h.h x (C.c x u (covD C.D s x v)) (covD C.D t x p)) :=
    funext fun u => funext fun v => testedDerivative C L hv hs' ht hm p u v
  rw [eq,hz] at h
  simp only [traceMetric, mul_add, Finset.sum_add_distrib] at h
  exact add_right_cancel h

theorem hessianLinear {U : Set M} (ho : IsOpen U) {s : Sec E}
    (hs : E.SectionOn U s) {x : M} (hx : x ∈ U) :
    ∃ H : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x),
      ∀ p v, H p v = hessian C s x p v := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  let N (v : Tangent M x) := bundleNabla C.D (extend x v) s
  have hn (v) : E.SectionOn V (N v) :=
    C.D.smooth V hv s _ (restrictSec hs inter_subset_left)
      ((extend_smooth x v).mono inter_subset_right)
  let B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (E.fiber x) := {
    toFun := fun v => C.D.D (N v) x
    map_add' := by
      intro v w
      have e : N (v+w) = fun y => N v y + N w y := by
        funext y
        have h : extend x (v+w) y = extend x v y + extend x w y := by
          unfold extend components; erw [map_add, map_add]
        unfold N bundleNabla covD
        rw [h, map_add]
        rfl
      rw [e]
      exact C.D.add V hv _ _ (hn v) (hn w) x hm
    map_smul' := by
      intro r v
      have e : N (r • v) = fun y => (r : ℂ) • N v y := by
        funext y
        have h : extend x (r • v) y = r • extend x v y := by
          unfold extend components; erw [map_smul, map_smul]
        unfold N bundleNabla covD
        rw [h, map_smul]
        rfl
      rw [e]
      apply LinearMap.ext
      intro p
      have h := C.D.leibniz V hv (fun _ => (r : ℂ)) _ contMDiffOn_const (hn v) x hm p
      simp only [mfderiv_const, zero_apply] at h
      change _ = (0 : ℂ) • N v x + _ at h
      rw [zero_smul, zero_add] at h
      exact h }
  let A : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] Tangent M x := {
    toFun := fun p => leviLinear g (diff_extend p)
    map_add' := by
      intro p q
      apply LinearMap.ext
      intro v
      change Geometry.leviCivita g (extend x (p+q)) x v =
        Geometry.leviCivita g (extend x p) x v + Geometry.leviCivita g (extend x q) x v
      rw [coordinate_symmetry g x v, coordinate_symmetry g x v, coordinate_symmetry g x v]
      exact map_add (leviLinear g (diff_extend v)) p q
    map_smul' := by
      intro r p
      apply LinearMap.ext
      intro v
      change Geometry.leviCivita g (extend x (r • p)) x v = r • Geometry.leviCivita g (extend x p) x v
      rw [coordinate_symmetry g x v, coordinate_symmetry g x v]
      exact map_smul (leviLinear g (diff_extend v)) r p }
  refine ⟨(B + (-1 : ℝ) • (LinearMap.compRight ℝ (C.D.D s x) ∘ₗ A)).flip, ?_⟩
  intro p v
  change B v p + (-1 : ℝ) • C.D.D s x (Geometry.leviCivita g (extend x v) x p) = _
  erw [neg_one_smul]
  rw [hessian, sub_eq_add_neg]
  rfl

theorem tracePoint {x : M} (b : Frame M x) (hb : orthonormal g x b)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) :
    traceMetric g x (fun u v => B u v) = ∑ i, B (b i) (b i) := by
  classical
  let T : BilinearField M := Function.update (fun _ => 0) x B
  have h := traceOrtho T b hb
  unfold TensorCalculus.contraction at h
  simpa only [T, Function.update_self] using h

def testFiber (x : M) (z : E.fiber x) : RestrictScalars ℝ ℂ (E.fiber x) →ₗ[ℝ] ℝ where
  toFun w := L (C.h.h x w z)
  map_add' u v := by erw [C.h.add, map_add]
  map_smul' r u := by
    change L (C.h.h x ((r : ℂ) • (@id (E.fiber x) u)) z) = r • L (C.h.h x u z)
    rw [C.h.linear, ← Complex.real_smul, map_smul]
    rfl

theorem squareFrame {U : Set M} (ho : IsOpen U) {s : Sec E}
    (hs : E.SectionOn U s) {x : M} (hx : x ∈ U) (b : Frame M x) (hb : orthonormal g x b) :
    dirac C (dirac C s) x = Geometry.roughLaplacian g C.D s x +
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
        C.c x (b i) (C.c x (b j)
          (Geometry.bundleCurvature C.D (extend x (b i)) (extend x (b j)) s x)) := by
  obtain ⟨H,hH⟩ := hessianLinear C ho hs hx
  have lap : Geometry.roughLaplacian g C.D s x = -∑ i, hessian C s x (b i) (b i) := by
    apply metricTest C
    intro z
    have e := tracePoint b hb (LinearMap.compRight ℝ (testFiber C Complex.reCLM x z) ∘ₗ H)
    change traceMetric g x (fun u v => Complex.reCLM (C.h.h x (H u v) z)) =
      ∑ i, Complex.reCLM (C.h.h x (H (b i) (b i)) z) at e
    simp only [hH, traceMetric] at e
    change Complex.reCLM (left C x z _) = Complex.reCLM (left C x z _)
    simp only [Geometry.roughLaplacian, map_neg, map_sum, map_smul]
    have h (r : ℝ) (w : ℂ) : Complex.reCLM ((r : ℂ) • w) = r * Complex.reCLM w := by
      rw [Complex.coe_smul, map_smul, smul_eq_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal, h]
    exact congrArg Neg.neg e
  have der (p : Tangent M x) :
      covD C.D (dirac C s) x p = ∑ j, C.c x (b j) (hessian C s x p (b j)) := by
    apply metricTest C
    intro z
    rw [diracDerivative C Complex.reCLM ho hs hx]
    let B : Tangent M x →ₗ[ℝ] Cotangent M x := {
      toFun := fun u => (testFiber C Complex.reCLM x z).comp
        ((C.c x u).restrictScalars ℝ ∘ₗ H p)
      map_add' := by
        intro u v
        ext w
        change Complex.reCLM (C.h.h x (C.c x (u+v) (H p w)) z) = _
        erw [map_add, LinearMap.add_apply, C.h.add, map_add]
      map_smul' := by
        intro r u
        ext w
        change Complex.reCLM (C.h.h x (C.c x (r • u) (H p w)) z) = _
        erw [map_smul, ← Complex.coe_smul, LinearMap.smul_apply, C.h.linear, ← Complex.real_smul, map_smul]
        rfl }
    have e := tracePoint b hb B
    change traceMetric g x (fun u v => Complex.reCLM (C.h.h x (C.c x u (H p v)) z)) =
      ∑ i, Complex.reCLM (C.h.h x (C.c x (b i) (H p (b i))) z) at e
    simp only [hH] at e
    change _ = Complex.reCLM (left C x z _)
    rw [map_sum, map_sum]
    exact e
  rw [diracOrtho C _ b hb,lap]
  simp only [der, map_sum]
  simpa only [hessianSkew] using cliffordSplit C b hb (fun i j => hessian C s x (b i) (b j))

open Filter
open scoped Topology
variable {U : Set M} {s t : Sec E} {x : M} {X Y Z : TangentField M}

def pair (s t : Sec E) (x : M) := L (C.h.h x (s x) (t x))

theorem pairSmooth (ho : IsOpen U) (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    ScalarOn M U (pair C L s t) :=
  L.contMDiff.comp_contMDiffOn (C.h.smooth U ho _ _ hs ht)

local notation "N" => bundleNabla C.D

theorem twicePair (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (_hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    act X (act Y (pair C L s t)) x =
      pair C L (N X (N Y s)) t x + pair C L (N Y s) (N X t) x +
      (pair C L (N X s) (N Y t) x + pair C L s (N X (N Y t)) x) := by
  have h : act Y (pair C L s t) =ᶠ[𝓝 x] fun y =>
      pair C L (N Y s) t y + pair C L s (N Y t) y :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => pairDiff C L ho hs ht hy (Y y)
  have a : E.SectionOn U (N Y s) := C.D.smooth U ho _ _ hs hY
  have b : E.SectionOn U (N Y t) := C.D.smooth U ho _ _ ht hY
  rw [act, d_congr h, d_add (diff_scalar_on ho hx (pairSmooth C L ho a ht))
    (diff_scalar_on ho hx (pairSmooth C L ho hs b))]
  exact congrArg₂ (· + ·) (pairDiff C L ho a ht hx (X x)) (pairDiff C L ho hs b hx (X x))

theorem curvaturePair (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    L (C.h.h x (Geometry.bundleCurvature C.D X Y s x) (t x)) =
    -L (C.h.h x (s x) (Geometry.bundleCurvature C.D X Y t x)) := by
  have h := act_commute ho hx (pairSmooth C L ho hs ht) hX hY
  rw [twicePair C L ho hx hs ht hX hY, twicePair C L ho hx hs ht hY hX] at h
  have he : act (bracket X Y) (pair C L s t) x =
      pair C L (N (bracket X Y) s) t x + pair C L s (N (bracket X Y) t) x :=
    pairDiff C L ho hs ht hx _
  rw [he] at h
  have h1 (a b c : E.fiber x) : C.h.h x (a-b) c = C.h.h x a c - C.h.h x b c :=
    map_sub (left C x c) a b
  have h2 (a b c : E.fiber x) : C.h.h x c (a-b) = C.h.h x c a - C.h.h x c b := by
    rw [C.h.hermitian x (a-b), h1, star_sub, ← C.h.hermitian, ← C.h.hermitian]
  simp only [Geometry.bundleCurvature, h1, h2, map_sub]
  unfold pair at h
  linarith only [h]

def mult (X : TangentField M) (s : Sec E) : Sec E := fun y => C.c y (X y) (s y)

theorem twiceMult (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (_hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    N X (N Y (mult C Z s)) x =
      C.c x (nabla g X (nabla g Y Z) x) (s x) +
      C.c x (nabla g Y Z x) (N X s x) +
      (C.c x (nabla g X Z x) (N Y s x) + C.c x (Z x) (N X (N Y s) x)) := by
  have a := nabla_smooth g ho hY hZ
  have b : E.SectionOn U (N Y s) := C.D.smooth U ho _ _ hs hY
  have ha : E.SectionOn U (mult C (nabla g Y Z) s) := C.smooth U ho _ _ a hs
  have hb : E.SectionOn U (mult C Z (N Y s)) := C.smooth U ho _ _ hZ b
  have hab : E.SectionOn U (fun y => mult C (nabla g Y Z) s y + mult C Z (N Y s) y) := by
    intro i j
    apply ((ha i j).add (hb i j)).congr
    intro y _
    rw [map_add, Pi.add_apply]
    rfl
  have e := C.D.locality U ho _ _ (C.D.smooth U ho _ _ (C.smooth U ho _ _ hZ hs) hY)
    hab (fun y hy => C.compatible U ho _ _ hZ hs y hy _) x hx
  rw [C.D.add U ho _ _ ha hb x hx] at e
  refine (LinearMap.congr_fun e (X x)).trans ?_
  exact congrArg₂ (· + ·) (C.compatible U ho _ _ a hs x hx (X x))
    (C.compatible U ho _ _ hZ b x hx (X x))

theorem curvatureMult (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    Geometry.bundleCurvature C.D X Y (mult C Z s) x =
      C.c x (Geometry.curvature g X Y Z x) (s x) +
      C.c x (Z x) (Geometry.bundleCurvature C.D X Y s x) := by
  have e : N (bracket X Y) (mult C Z s) x = C.c x (nabla g (bracket X Y) Z x) (s x) +
      C.c x (Z x) (N (bracket X Y) s x) := C.compatible U ho _ _ hZ hs x hx _
  rw [Geometry.bundleCurvature, twiceMult C ho hx hs hX hY hZ, twiceMult C ho hx hs hY hX hZ, e]
  simp only [Geometry.bundleCurvature, Geometry.curvature, map_sub, LinearMap.sub_apply]
  abel

theorem frameExists (g : RiemannianMetric M) (x : M) :
    ∃ b : Frame M x, orthonormal g x b := by
  classical
  let _ : InnerProductSpace.Core ℝ (Tangent M x) := {
    inner := fun u v => g.g x u v
    conj_inner_symm := by intro v w; exact g.symm x w v
    re_inner_nonneg := by
      intro v
      by_cases h : v = 0
      · subst v; simp
      · exact (g.positive x v h).le
    add_left := by intro v w z; exact (g.g x).map_add₂ v w z
    smul_left := by intro v w r; simp
    definite := by intro v hv; by_contra h; exact (g.positive x v h).ne' hv }
  let _ : NormedAddCommGroup (Tangent M x) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (Tangent M x) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Tangent M x))
  have hd : Module.finrank ℝ (Tangent M x) = M.dim := by
    rw [Module.finrank_eq_card_basis (basis x), Fintype.card_fin]
  let b := (stdOrthonormalBasis ℝ (Tangent M x)).reindex (finCongr hd)
  refine ⟨b.toBasis, ?_⟩
  ext i j
  exact b.inner_eq_ite i j

def R (g : RiemannianMetric M) (b : Frame M x) (i j k : Fin M.dim) :=
  Geometry.curvature g (extend x (b i)) (extend x (b j)) (extend x (b k)) x

/-- Pair symmetry of R cancels the two curvature terms produced by moving the
connection curvature past the Clifford factors in the full ordered sum. -/
theorem commuteSum (b : Frame M x) (hb : orthonormal g x b) :
    (∑ i, ∑ j, (C.c x (R g b i j i) * C.c x (b j) +
      C.c x (b i) * C.c x (R g b i j j))) = 0 := by
  have h (v : Tangent M x) (i) : b.repr v i = g.g x v (b i) := by
    have hh (j) : g.g x (b j) (b i) = if j = i then 1 else 0 :=
      congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A j i) hb
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hh]
    simp
  have e (i j k) : C.c x (R g b i j k) =
      ∑ l, Geometry.rm g x (b i) (b j) (b k) (b l) • C.c x (b l) := by
    conv_lhs => rw [← b.sum_repr (R g b i j k)]
    simp only [map_sum, map_smul, h]
    rfl
  have neg (i j k) : Geometry.rm g x (b i) (b j) (b i) (b k) =
      -Geometry.rm g x (b k) (b i) (b i) (b j) := by
    rw [(curvatureIdentities M g x _ _ _ _).2.1, firstSkew M g x (b i) (b k)]
  simp only [e, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, neg_mul, neg, neg_smul, Finset.sum_neg_distrib]
  rw [neg_add_eq_zero]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

def F (b : Frame M x) (i j : Fin M.dim) (s : Sec E) :=
  Geometry.bundleCurvature C.D (extend x (b i)) (extend x (b j)) s x

def Q (b : Frame M x) (s : Sec E) :=
  ∑ i, ∑ j, C.c x (b i) (C.c x (b j) (F C b i j s))

def potential (s : Sec E) : Sec E := fun x =>
  dirac C (dirac C s) x - Geometry.roughLaplacian g C.D s x

theorem qTwice (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (b : Frame M x) (hb : orthonormal g x b) :
    Q C b s = potential C s x + potential C s x := by
  have he : potential C s x = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      C.c x (b i) (C.c x (b j) (F C b i j s)) := by
    unfold potential
    rw [squareFrame C ho hs hx b hb, add_sub_cancel_left]
    rfl
  have hg (i j) : g.g x (b i) (b j) = if i = j then 1 else 0 :=
    congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) hb
  have hd (i) : F C b i i s = 0 := by
    unfold F
    rw [← hessianSkew, sub_self]
  rw [Q,splitSum,he]
  simp only [hd, map_zero, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => congrArg₂ (· + ·) rfl ?_
  have e : F C b j i s = -F C b i j s := bundle_swap x _ _ _ _
  have h : C.c x (b j) (C.c x (b i) (F C b i j s)) +
      C.c x (b i) (C.c x (b j) (F C b i j s)) =
      ((-2 : ℂ) * (g.g x (b j) (b i) : ℂ)) • F C b i j s :=
    LinearMap.congr_fun (C.clifford x (b j) (b i)) _
  rw [hg, ite_eq_right (Finset.mem_filter.mp hj).2.ne', Complex.ofReal_zero,
    mul_zero,zero_smul] at h
  rw [e,map_neg,map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]

theorem qSymm (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (ht : E.SectionOn U t) (b : Frame M x) (hb : orthonormal g x b) :
    L (C.h.h x (Q C b s) (t x)) = L (C.h.h x (s x) (Q C b t)) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  let X (i) := extend x (b i)
  have hX (i) : VectorFieldOn M V (X i) := (extend_smooth x _).mono inter_subset_right
  have hs' := restrictSec hs (show V ⊆ U from inter_subset_left)
  have ht' := restrictSec ht (show V ⊆ U from inter_subset_left)
  let T i j := mult C (X i) (mult C (X j) t)
  have a (j) : E.SectionOn V (mult C (X j) t) := C.smooth V hv _ _ (hX j) ht'
  have dT (i j) : F C b i j (T i j) =
      (C.c x (R g b i j i) * C.c x (b j) + C.c x (b i) * C.c x (R g b i j j)) (t x) +
      C.c x (b i) (C.c x (b j) (F C b i j t)) := by
    have h := curvatureMult C hv hm (a j) (hX i) (hX j) (hX i)
    rw [curvatureMult C hv hm ht' (hX i) (hX j) (hX j)] at h
    simp only [mult, X, extend_self, map_add, ← add_assoc] at h
    exact h
  have total : (∑ i, ∑ j, F C b i j (T i j)) = Q C b t := by
    have hc := commuteSum C b hb
    simp only [Finset.sum_add_distrib] at hc
    simp only [dT, Finset.sum_add_distrib, ← LinearMap.sum_apply, hc,
      LinearMap.zero_apply, zero_add]
    rfl
  have h (i j) :
      L (C.h.h x (C.c x (b j) (C.c x (b i) (F C b j i s))) (t x)) =
      L (C.h.h x (s x) (F C b i j (T i j))) := by
    have hp := curvaturePair C L hv hm hs' (show E.SectionOn V (T i j) from
      C.smooth V hv _ _ (hX i) (a j)) (hX i) (hX j)
    change L (C.h.h x (F C b i j s) (T i j x)) = -L (C.h.h x (s x) (F C b i j (T i j))) at hp
    have e : F C b j i s = -F C b i j s := bundle_swap x _ _ _ _
    have et : T i j x = C.c x (b i) (C.c x (b j) (t x)) := by
      simp only [T, mult, X, extend_self]
    rw [C.skew, C.skew, neg_neg, ← et, e]
    change L (left C x (T i j x) (-F C b i j s)) = _
    rw [map_neg, map_neg]
    exact (congrArg Neg.neg hp).trans (neg_neg _)
  rw [← total, C.h.hermitian x _ (s x)]
  change L (left C x (t x) _) = L (star (left C x (s x) _))
  unfold Q
  simp only [map_sum, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (h i j).trans (congrArg L (C.h.hermitian x _ _))

theorem potentialSymm {V : Set M} (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hv : IsOpen V) (hy : x ∈ V) (ht : E.SectionOn V t) :
    C.h.h x (potential C s x) (t x) = C.h.h x (s x) (potential C t x) := by
  obtain ⟨b,hb⟩ := frameExists g x
  have h (K : ℂ →L[ℝ] ℝ) := qSymm C K (ho.inter hv) (show x ∈ U ∩ V from ⟨hx,hy⟩)
    (restrictSec hs inter_subset_left) (restrictSec ht inter_subset_right) b hb
  have he : C.h.h x (Q C b s) (t x) = C.h.h x (s x) (Q C b t) :=
    Complex.ext (h Complex.reCLM) (h Complex.imCLM)
  rw [qTwice C ho hx hs b hb, qTwice C hv hy ht b hb, C.h.add,
    C.h.hermitian x _ (s x), C.h.add, star_add, ← C.h.hermitian] at he
  apply smul_right_injective ℂ (two_ne_zero : (2 : ℂ) ≠ 0)
  simpa only [two_smul] using he

def frozen (x : M) (v : E.fiber x) : Sec E := fun y => (E.coord x y).symm (E.coord x x v)

theorem frozenSmooth (x : M) (v : E.fiber x) : E.SectionOn (E.patch x) (frozen x v) :=
  fun a i => (E.transition a x (E.coord x x v) i).mono fun _ h => ⟨h.2,h.1⟩

theorem frozenAt (x : M) (v : E.fiber x) : frozen x v x = v := LinearEquiv.symm_apply_apply _ _

theorem testPotential (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (v : E.fiber x) :
    C.h.h x (potential C s x) v = C.h.h x (s x) (potential C (frozen x v) x) := by
  have h := potentialSymm C ho hx hs (E.opened x) (E.covers x) (frozenSmooth x v)
  rwa [frozenAt] at h

/-- Test against frozen sections. Symmetry makes the output depend only on the fiber value. -/
def endomorphism : Spin.EndField E := fun x => {
  toFun := fun u => potential C (frozen x u) x
  map_add' := by
    intro u w
    apply metricTest C
    intro v
    simp only [C.h.add, testPotential C (E.opened x) (E.covers x) (frozenSmooth x _), frozenAt]
  map_smul' := by
    intro r u
    apply metricTest C
    intro v
    simp only [RingHom.id_apply, C.h.linear, testPotential C (E.opened x) (E.covers x)
      (frozenSmooth x _), frozenAt] }

theorem endomorphism_apply (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) :
    endomorphism C x (s x) = potential C s x := by
  apply metricTest C
  intro v
  change Complex.reCLM (C.h.h x (potential C (frozen x (s x)) x) v) = _
  rw [testPotential C (E.opened x) (E.covers x) (frozenSmooth x _), frozenAt,
    testPotential C ho hx hs]

def firstForm (s t : Sec E) : OneForm M :=
  fun y => testFiber C L y (t y) ∘ₗ C.D.D s y

theorem firstSmooth (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    CovectorFieldOn M U (firstForm C L s t) := by
  intro V hv hsub X hX
  exact pairSmooth C L hv (C.D.smooth V hv _ _ (restrictSec hs hsub) hX) (restrictSec ht hsub)

def second (X Y : TangentField M) (s : Sec E) : Sec E :=
  N X (N Y s) - N (nabla g X Y) s

theorem secondPair (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    L (C.h.h x (second C X Y s x) (t x)) =
      g.g x (Y x) (Geometry.leviCivita g (raised g (firstForm C L s t)) x (X x)) -
      L (C.h.h x (covD C.D s x (Y x)) (covD C.D t x (X x))) := by
  have e (y : M) (v : Tangent M y) : g.g y v (raised g (firstForm C L s t) y) =
      L (C.h.h y (covD C.D s y v) (t y)) := metricDual M g y (firstForm C L s t y) v
  have h := compatible M g U ho _ _ _ hX hY
    (raised_smooth g ho (firstSmooth C L hs ht)) x hx
  simp only [e] at h
  have hn : E.SectionOn U (N Y s) := C.D.smooth U ho _ _ hs hY
  have hp := pairDiff C L ho hn ht hx (X x)
  change L (left C x (t x) (N X (N Y s) x - N (nabla g X Y) s x)) = _
  rw [map_sub, map_sub]
  linarith! only [hp,h]

theorem secondAt (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    second C X Y s x = hessian C s x (X x) (Y x) := by
  apply metricTest C
  intro v
  let V := (U ∩ E.patch x) ∩ (extChartAt M.model x).source
  have hv : IsOpen V := (ho.inter (E.opened x)).inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨⟨hx,E.covers x⟩,mem_extChartAt_source x⟩
  have sub : V ⊆ U := fun _ h => h.1.1
  have ht : E.SectionOn V (frozen x v) := restrictSec (frozenSmooth x v) fun _ h => h.1.2
  have h := secondPair C Complex.reCLM hv hm (restrictSec hs sub) ht (hX.mono sub) (hY.mono sub)
  have k := secondPair C Complex.reCLM hv hm (restrictSec hs sub) ht
    ((extend_smooth x (X x)).mono inter_subset_right)
    ((extend_smooth x (Y x)).mono inter_subset_right)
  simp only [second, Pi.sub_apply, bundleNabla, nabla, extend_self, frozenAt] at h k
  exact h.trans k.symm

theorem roughChart (ho : IsOpen U) (hx : x ∈ U) (hs : E.SectionOn U s)
    {a : M} (ha : x ∈ (extChartAt M.model a).source) :
    Geometry.roughLaplacian g C.D s x = -∑ i, hessian C s x
      (coordField a i x) (raised g (coframe a i) x) := by
  classical
  apply metricTest C
  intro z
  obtain ⟨H,hH⟩ := hessianLinear C ho hs hx
  let B : Tangent M x →ₗ[ℝ] Cotangent M x :=
    LinearMap.compRight ℝ (testFiber C Complex.reCLM x z) ∘ₗ H
  let T : BilinearField M := Function.update (fun _ => 0) x B
  have e := contraction_chart g T ha
  have e' (i) : coframe a i x (raiseEnd g T x (coordField a i x)) =
      T x (coordField a i x) (raised g (coframe a i) x) := by
    rw [← metricDual M g x (coframe a i x), raise_pair]
    rfl
  simp only [e', TensorCalculus.contraction, T, Function.update_self] at e
  change traceMetric g x (fun u v => Complex.reCLM (C.h.h x (H u v) z)) =
    ∑ i, Complex.reCLM (C.h.h x (H (coordField a i x) (raised g (coframe a i) x)) z) at e
  simp only [hH, traceMetric] at e
  change Complex.reCLM (left C x z _) = Complex.reCLM (left C x z _)
  simp only [Geometry.roughLaplacian, map_neg, map_sum, map_smul]
  have h (r : ℝ) (w : ℂ) : Complex.reCLM ((r : ℂ) • w) = r * Complex.reCLM w := by
    rw [Complex.coe_smul, map_smul, smul_eq_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal, h]
  exact congrArg Neg.neg e

theorem subSmooth (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    E.SectionOn U (s-t) := by
  intro a i
  apply ((hs a i).sub (ht a i)).congr
  intro y _
  rw [Pi.sub_apply, map_sub, Pi.sub_apply]

theorem roughSmooth (ho : IsOpen U) (hs : E.SectionOn U s) :
    E.SectionOn U (Geometry.roughLaplacian g C.D s) := by
  intro a j x hx
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V ∩ E.patch a := ⟨⟨hx.1,mem_extChartAt_source x⟩,hx.2⟩
  let X := coordField x
  let Y (i : Fin M.dim) := raised g (coframe x i)
  have hX (i) : VectorFieldOn M V (X i) :=
    (extend_smooth x (basis x i)).mono inter_subset_right
  have hY (i) : VectorFieldOn M V (Y i) :=
    (raised_smooth g (isOpen_extChartAt_source x) (coframe_smooth i)).mono inter_subset_right
  have hs' : E.SectionOn V s := restrictSec hs inter_subset_left
  have hF (i) : E.SectionOn V (second C (X i) (Y i) s) :=
    subSmooth (C.D.smooth V hv _ _ (C.D.smooth V hv _ _ hs' (hY i)) (hX i))
      (C.D.smooth V hv _ _ hs' (nabla_smooth g hv (hX i) (hY i)))
  apply ContMDiffAt.contMDiffWithinAt
  have nh := (hv.inter (E.opened a)).mem_nhds hm
  apply (ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    (hF i a j).contMDiffAt nh).neg.congr_of_eventuallyEq
  filter_upwards [nh] with y hy
  rw [roughChart C ho hy.1.1 hs hy.1.2, map_neg, Pi.neg_apply, map_sum, Finset.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    congrArg (fun v => E.coord a y v j) (secondAt C hv hy.1 hs' (hX i) (hY i)).symm)

theorem square : Specs.IndexGeometry.GEO12.CompatibleDirac.square := by
  intro M g E C
  refine ⟨endomorphism C, ?_, ?_⟩
  · intro x u v
    have h := testPotential C (E.opened x) (E.covers x) (frozenSmooth x u) v
    rw [frozenAt] at h
    exact h
  intro U ho s hs
  have hd := diracSmooth C ho hs
  refine ⟨hd, ?_, ?_⟩
  · have h : E.SectionOn U (potential C s) :=
      subSmooth (diracSmooth C ho hd) (roughSmooth C ho hs)
    intro a i
    apply (h a i).congr
    intro y hy
    exact congrArg (fun v => E.coord a y v i) (endomorphism_apply C ho hy.1 hs)
  intro x hx
  rw [endomorphism_apply C ho hx hs]
  constructor
  · unfold potential; abel
  · intro b hb
    refine ⟨diracOrtho C s b hb, ?_⟩
    unfold potential
    rw [squareFrame C ho hs hx b hb, add_sub_cancel_left]

end IndexGeometry.GEO12.Support.CompatibleDirac
