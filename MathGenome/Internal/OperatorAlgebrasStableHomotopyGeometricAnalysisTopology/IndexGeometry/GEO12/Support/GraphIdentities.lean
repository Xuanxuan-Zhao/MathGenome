import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphIdentities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

noncomputable section
open Metric Set Filter
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Support.GraphIdentities
open Geometry GraphPeak TensorCalculus IndexGeometry.GEO12.GraphIdentities

def lift (p : X) : Plane →L[ℝ] Space := (ContinuousLinearMap.id ℝ Plane).prod p.2
def con (p : X) : Space →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ Plane ℝ - p.2.comp (ContinuousLinearMap.fst ℝ Plane ℝ)
def unitVec (i : Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ i
def g (p : X) (v w : Plane) := p.1.1 (lift p v) (lift p w)
/-- Orthogonal graph directions in the base plane. The second is the unnormalized
Gram–Schmidt step, so both depend polynomially on the data. -/
def b (p : X) (i : Fin 2) : Plane :=
  if i = 0 then unitVec 0 else
    g p (unitVec 0) (unitVec 0) • unitVec 1 - g p (unitVec 0) (unitVec 1) • unitVec 0
def len (i : Fin 2) (p : X) := g p (b p i) (b p i)
def U := {p : X | ∀ i, 0 < len i p}
def wt (i : Fin 2) (p : X) := (len i p)⁻¹
def tang (i : Fin 2) (p : X) := lift p (b p i)
def vert : Space := (0,1)
/-- The normal projection of the vertical vector. Its conormal value is one,
so its squared length is the reciprocal squared dual norm. -/
def nrm (p : X) := vert - ∑ i, (wt i p * p.1.1 vert (tang i p)) • tang i p
def H (p : X) (v w : Plane) := con p (p.1.2 (lift p v) (lift p w))
def a (i j : Fin 2) (p : X) :=
  ∑ k, wt k p * (b p k i * b p k j)
def F (p : X) := ∑ k, wt k p * H p (b p k) (b p k)
def res (p : X) (T : Y) (v w : Plane) := T v w - H p v w
def Q (r : X × Y) :=
  ∑ i, wt i r.1 * ∑ j, wt j r.1 *
    (r.1.1.1 (nrm r.1) (nrm r.1) * (res r.1 r.2 (b r.1 i) (b r.1 j))^2)

theorem smooth_b (i : Fin 2) : ContDiff ℝ ∞ (fun p => b p i) := by
  unfold b
  by_cases h : i = 0
  · simp [h]; exact contDiff_const
  simp only [ite_eq_right h, g, lift, ContinuousLinearMap.prod_apply]
  fun_prop

theorem smooth_tang (i : Fin 2) : ContDiff ℝ ∞ (tang i) := by
  have := smooth_b i
  unfold tang lift
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  fun_prop

theorem smooth_len (i : Fin 2) : ContDiff ℝ ∞ (len i) := by
  change ContDiff ℝ ∞ (fun p : X => p.1.1 (tang i p) (tang i p))
  have := smooth_tang i
  fun_prop

theorem opened : IsOpen U := by
  simp only [U, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (smooth_len i).continuous

theorem smooth_wt (i : Fin 2) : ContDiffOn ℝ ∞ (wt i) U :=
  (smooth_len i).contDiffOn.inv fun _ hp => (hp i).ne'

theorem smooth_a (i j : Fin 2) : ContDiffOn ℝ ∞ (a i j) U := by
  apply ContDiffOn.sum
  intro k _
  have hb (l : Fin 2) : ContDiff ℝ ∞ (fun p => b p k l) :=
    (EuclideanSpace.proj l : Plane →L[ℝ] ℝ).contDiff.comp (smooth_b k)
  exact (smooth_wt k).mul ((hb i).mul (hb j)).contDiffOn

theorem smooth_H (i j : Fin 2) : ContDiff ℝ ∞ (fun p => H p (b p i) (b p j)) := by
  change ContDiff ℝ ∞ (fun p : X => (p.1.2 (tang i p) (tang j p)).2 -
    p.2 (p.1.2 (tang i p) (tang j p)).1)
  have hi := smooth_tang i
  have hj := smooth_tang j
  fun_prop

theorem smooth_F : ContDiffOn ℝ ∞ F U := by
  apply ContDiffOn.sum
  exact fun i _ => (smooth_wt i).mul (smooth_H i i).contDiffOn

theorem cont_nrm : ContinuousOn nrm U := by
  apply continuousOn_const.sub
  apply continuousOn_finsetSum
  intro i _
  have ht := (smooth_tang i).continuous
  exact ((smooth_wt i).continuousOn.mul (show Continuous (fun p : X =>
    p.1.1 vert (tang i p)) by fun_prop).continuousOn).smul ht.continuousOn

theorem cont_Q : ContinuousOn Q (U ×ˢ Set.univ) := by
  have hw (i) := (smooth_wt i).continuousOn.comp continuous_fst.continuousOn
    (show MapsTo (@Prod.fst X Y) (U ×ˢ univ) U from fun _ h => h.1)
  have hn := cont_nrm.comp continuous_fst.continuousOn
    (show MapsTo (@Prod.fst X Y) (U ×ˢ univ) U from fun _ h => h.1)
  apply continuousOn_finsetSum
  intro i _
  apply (hw i).mul
  apply continuousOn_finsetSum
  intro j _
  apply (hw j).mul
  have hi := (smooth_b i).continuous
  have hj := (smooth_b j).continuous
  have hh := (smooth_H i j).continuous
  unfold res
  simp only [Function.comp_def] at hn
  exact (((continuous_fst.fst.fst.continuousOn.clm_apply hn).clm_apply hn)).mul
    ((((continuous_snd.clm_apply (hi.comp continuous_fst)).clm_apply
      (hj.comp continuous_fst)).sub (hh.comp continuous_fst)).continuousOn.pow 2)

theorem unit_apply (i j : Fin 2) : unitVec i j = if i = j then 1 else 0 := by
  simp [unitVec, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

theorem admissible {M : ℝ} {p : X} (hp : RangeBound M p) : p ∈ U := by
  have pos (v : Plane) (hv : v ≠ 0) : 0 < g p v v := by
    have hl : lift p v ≠ 0 := fun h => hv (congrArg Prod.fst h)
    unfold g
    nlinarith [hp.2.1 (lift p v), sq_pos_of_pos (norm_pos_iff.mpr hl)]
  have h0 : 0 < g p (unitVec 0) (unitVec 0) := by
    apply pos
    intro he
    have := congrArg (fun v : Plane => v 0) he
    simp [unit_apply] at this
  intro i
  apply pos
  by_cases hi : i = 0
  · exact fun he => h0.ne' (by rw [show unitVec 0 = 0 by simpa [b, hi] using he]; simp [g])
  intro he
  have := congrArg (fun v : Plane => v 1) he
  simp [b, hi, unit_apply] at this
  exact h0.ne' this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem compact_range (M : ℝ) (_ : 0 ≤ M) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ p, RangeBound M p → p ∈ K := by
  let C := {p : X | (∀ v w, p.1.1 v w = p.1.1 w v) ∧ (∀ v, ‖v‖^2 ≤ 4 * p.1.1 v v)}
  have hc : IsClosed C := by
    simp only [C, ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun v => isClosed_iInter fun w => ?_)
      (isClosed_iInter fun v => ?_)
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_le <;> fun_prop
  have cb {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      (r : ℝ) : IsCompact {z : Z | ‖z‖ ≤ r} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : Z) r
  have hk := ((cb (Z := E) M).prod (cb (Z := D) (1/10))).inter_right hc
  exact ⟨_, hk, fun p hp => admissible (M := M) ⟨hp.2.1, hp.2.2, hp.1.1, hp.1.2⟩,
    fun p hp => ⟨⟨hp.2.2.1,hp.2.2.2⟩,hp.1,hp.2.1⟩⟩

variable {p : X}

theorem test (hp : p ∈ U) (f : Plane →ₗ[ℝ] ℝ) (hf : ∀ i, f (b p i) = 0)
    (v : Plane) : f v = 0 := by
  have h0 : f (unitVec 0) = 0 := hf 0
  have h1 := hf 1
  simp [b, map_smul, h0] at h1
  have hpos : 0 < g p (unitVec 0) (unitVec 0) := hp 0
  have e1 := h1.resolve_left hpos.ne'
  have he : ∑ i, v i • unitVec i = v := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  rw [← he, Fin.sum_univ_two, map_add, map_smul, map_smul, h0, e1]
  simp

theorem orthog (hs : ∀ v w, p.1.1 v w = p.1.1 w v) (i j : Fin 2) :
    p.1.1 (tang i p) (tang j p) = if i = j then len i p else 0 := by
  have hz : p.1.1 (tang 0 p) (tang 1 p) = 0 := by
    simp [tang, b, g, map_smul, mul_comm]
  fin_cases i <;> fin_cases j
  · rfl
  · exact hz
  · exact (hs _ _).trans hz
  · rfl

theorem normal_orthog (hp : p ∈ U) (hs : ∀ v w, p.1.1 v w = p.1.1 w v) (v : Plane) :
    p.1.1 (nrm p) (lift p v) = 0 := by
  apply test hp ((p.1.1 (nrm p)).toLinearMap.comp (lift p).toLinearMap) _ v
  intro i
  change p.1.1 (nrm p) (tang i p) = 0
  simp only [nrm, map_sub, map_sum, map_smul, sub_apply,
    sum_apply, smul_apply, smul_eq_mul, orthog hs]
  simp [wt, (hp i).ne', mul_comm]

theorem con_nrm (p : X) : con p (nrm p) = 1 := by
  have hz (v : Plane) : con p (lift p v) = 0 := sub_self _
  rw [nrm, map_sub, map_sum]
  simp only [map_smul, tang, hz, smul_zero, Finset.sum_const_zero, sub_zero]
  simp [con, vert]

section Contract
variable {S : Manifold} (γ : RiemannianMetric S) (x : S) (L : ℝ)
  (P : Tangent S x ≃ₗ[ℝ] Plane)
  (hp : p ∈ U) (hs : ∀ v w, p.1.1 v w = p.1.1 w v)
  (hm : ∀ v w, g p (P v) (P w) = L^2 * γ.g x v w)

include hp hs hm

theorem resolution (v : Tangent S x) :
    ∑ i, (wt i p * (L^2 * γ.g x (P.symm (b p i)) v)) • b p i = P v := by
  let u := ∑ i, (wt i p * (L^2 * γ.g x (P.symm (b p i)) v)) • b p i
  have ho (i : Fin 2) : g p (b p i) (u - P v) = 0 := by
    have he : L^2 * γ.g x (P.symm (b p i)) v = g p (b p i) (P v) := by
      rw [← hm, P.apply_symm_apply]
    have hor (j) : p.1.1 (lift p (b p i)) (lift p (b p j)) =
        if i = j then len i p else 0 := orthog hs i j
    simp only [g, u, map_sub, map_sum, map_smul, smul_eq_mul, hor]
    simp [mul_ite, wt, he, g, (hp i).ne', mul_comm, mul_left_comm]
  let r := P.symm (u - P v)
  have hz := test hp ((p.1.1 (lift p (u - P v))).toLinearMap.comp (lift p).toLinearMap)
    (fun i => (hs _ _).trans (ho i)) (u - P v)
  have hr : L^2 * γ.g x r r = 0 := by
    rw [← hm]
    unfold r
    rw [P.apply_symm_apply]
    exact hz
  have hl : L ≠ 0 := by
    intro h
    have hh := hm (P.symm (b p 0)) (P.symm (b p 0))
    rw [P.apply_symm_apply, h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hh
    exact (hp 0).ne' hh
  have hr0 : r = 0 := by
    by_contra hn
    exact (mul_pos (sq_pos_of_ne_zero hl) (γ.positive x r hn)).ne' hr
  exact sub_eq_zero.mp (P.symm.injective (hr0.trans (map_zero P.symm).symm))

/-- In the orthogonal frame, the inverse scaled Gram matrix has diagonal entries wt. -/
theorem contract (hL : L ≠ 0) (B : Plane → Plane → ℝ) (hb : IsBilinearMap ℝ B) :
    (L^2)⁻¹ * traceMetric γ x (fun v w => B (P v) (P w)) =
      ∑ k, wt k p * B (b p k) (b p k) := by
  have e (i j : Fin S.dim) :
      B (P (basis x i)) (P (basis x j)) =
        ∑ k, wt k p * (L^2 * γ.g x (P.symm (b p k)) (basis x j)) *
          B (P (basis x i)) (b p k) := by
    change hb.toLinearMap (P (basis x i)) _ = _
    rw [← resolution γ x L P hp hs hm (basis x j), map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have ev (k : Fin 2) :
      ∑ i, (basis x).coord i (P.symm (b p k)) * B (P (basis x i)) (b p k) =
        B (b p k) (b p k) := by
    let f := (hb.toLinearMap.flip (b p k)).comp P.toLinearMap
    have he := congrArg f ((basis x).sum_repr (P.symm (b p k)))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    refine he.trans ?_
    change B (P (P.symm (b p k))) _ = _
    rw [P.apply_symm_apply]
  unfold traceMetric
  simp only [e, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← ev, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_inverse γ, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp
end Contract

section Chart
variable {N : Manifold} {h : RiemannianMetric N} {s : Sheet h} {L ρ δ : ℝ}
  {e : OpenPartialHomeomorph Space N} {W : Space → E} {u : Plane → ℝ} {q : Plane → s.S}
  (c : Data s L ρ δ e W u q)
include c

theorem chart_rules {t : Space} (ht : t ∈ ball 0 ρ) (y : N) (hy : y = e t)
    (l : Space →L[ℝ] ℝ) :
    let D := mfderiv N.model 𝓘(ℝ, Space) e.symm y
    (∀ v w, (W t).1 (D v) (D w) = L^2 * h.g y v w) ∧
    (∀ v w, l ((W t).2 (D v) (D w)) = Hess h (l ∘ e.symm) y v w) ∧
    ∀ v, d (l ∘ e.symm) y v = l (D v) := by
  subst y
  have he := (c.forward.contMDiffAt (isOpen_ball.mem_nhds ht)).mdifferentiableAt (by simp)
  have hd := (c.backward.contMDiffAt ((e.isOpen_image_of_subset_source isOpen_ball c.sub).mem_nhds
    (mem_image_of_mem e ht))).mdifferentiableAt (by simp)
  let J := mfderiv 𝓘(ℝ, Space) N.model e t
  let R := mfderiv N.model 𝓘(ℝ, Space) e.symm (e t)
  have inv (v : Tangent N (e t)) : J (R v) = v := by
    have eq : e ∘ e.symm =ᶠ[𝓝 (e t)] id := by
      filter_upwards [e.open_target.eventually_mem (e.map_source (c.sub ht))] with a ha
      exact e.right_inv ha
    have ev := mfderiv_comp_apply_of_eq (e t) he hd (e.left_inv (c.sub ht)) v
    rw [eq.mfderiv_eq, mfderiv_id] at ev
    exact ev.symm
  refine ⟨fun v w => ?_, fun v w => ?_, fun v => ?_⟩
  · exact (c.metric t ht _ _).trans (by
      change L^2 * h.g (e t) (J (R v)) (J (R w)) = _
      rw [inv, inv])
  · exact (c.hess t ht l _ _).trans (by
      change Hess h _ _ (J (R v)) (J (R w)) = _
      rw [inv, inv])
  · have m := mfderiv_comp_apply (e t) (l.differentiableAt.mdifferentiableAt
      (x := e.symm (e t))) hd v
    rw [mfderiv_eq_fderiv, l.fderiv] at m
    exact m

theorem projection {z : Plane} (hz : z ∈ ball 0 δ) :
    let p := (W (z,u z), fderiv ℝ u z)
    let x := q z
    let D := mfderiv N.model 𝓘(ℝ, Space) e.symm (s.f x)
    let R := mfderiv s.S.model N.model s.f x
    ∃ P : Tangent s.S x ≃ₗ[ℝ] Plane,
      (∀ v, (mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) x v).1 = P v) ∧
      ∀ v, D (R v) = lift p (P v) := by
  let x := q z
  let p : X := (W (z,u z), fderiv ℝ u z)
  let V := mfderiv s.S.model 𝓘(ℝ, Space) (e.symm ∘ s.f) x
  let T : Plane →ₗ[ℝ] Tangent s.S x := (mfderiv 𝓘(ℝ, Plane) s.S.model q z).toLinearMap
  let P : Tangent s.S x →ₗ[ℝ] Plane := (ContinuousLinearMap.fst ℝ Plane ℝ).toLinearMap.comp V.toLinearMap
  have hd := (c.backward.contMDiffAt ((e.isOpen_image_of_subset_source isOpen_ball c.sub).mem_nhds
    (show s.f x ∈ e '' ball 0 ρ from ⟨_, c.inside z hz, (c.graph z hz).symm⟩))).mdifferentiableAt (by simp)
  have hf := s.embedded.1.1.mdifferentiable (by simp) x
  have hq := (c.param.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hu := (c.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have eq : (e.symm ∘ s.f) ∘ q =ᶠ[𝓝 z] fun w => (w,u w) := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    simp only [Function.comp_apply, c.graph w hw, e.left_inv (c.sub (c.inside w hw))]
  have ht (v : Plane) : V (T v) = lift p v := by
    have m := mfderiv_comp_apply z (hd.comp x hf) hq v
    have du : fderiv ℝ (fun w => (w,u w)) z = lift p :=
      ((hasFDerivAt_id z).prodMk hu.hasFDerivAt).fderiv
    rw [mfderiv_eq_fderiv, eq.fderiv_eq, du] at m
    exact m.symm
  have hpt (v : Plane) : P (T v) = v := congrArg Prod.fst (ht v)
  let : FiniteDimensional ℝ (Tangent s.S x) := Module.Finite.of_basis (basis x)
  have hr : Module.finrank ℝ (Tangent s.S x) = Module.finrank ℝ Plane := by
    rw [Module.finrank_eq_card_basis (basis x)]
    simp [Plane, s.dim]
  have surj : Function.Surjective P := fun v => ⟨T v,hpt v⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr surj
  refine ⟨LinearEquiv.ofBijective P ⟨inj,surj⟩, fun v => rfl, fun v => ?_⟩
  have hv : T (P v) = v := inj (hpt _)
  exact (mfderiv_comp_apply x hd hf v).symm.trans (by
    change V v = lift p (P v)
    exact (congrArg V hv.symm).trans (ht _))
end Chart

theorem normal_pair (hp : p ∈ U) (hs : ∀ v w, p.1.1 v w = p.1.1 w v)
    (v w : Space) (hv : ∀ z, p.1.1 v (lift p z) = 0)
    :
    p.1.1 v w = p.1.1 (nrm p) (nrm p) * con p v * con p w := by
  have aux (a r : Space) (ha : ∀ z, p.1.1 a (lift p z) = 0) :
      p.1.1 a r = con p r * p.1.1 a (nrm p) := by
    let t := r - con p r • nrm p
    have ht : con p t = 0 := by simp [t, con_nrm]
    have he : t = lift p t.1 := Prod.ext rfl (sub_eq_zero.mp ht)
    have hh : p.1.1 a t = 0 := (congrArg (p.1.1 a) he).trans (ha _)
    rw [show t = r - con p r • nrm p from rfl, map_sub, map_smul, smul_eq_mul] at hh
    exact sub_eq_zero.mp hh
  rw [aux v w hv, hs v, aux _ v (normal_orthog hp hs)]
  ring

theorem bil_H (p : X) : IsBilinearMap ℝ (H p) := by
  constructor <;> intros <;> simp [H, map_smul]

theorem bil_res (p : X) (T : Y) : IsBilinearMap ℝ (res p T) := by
  constructor <;> intros <;> simp [res, H, map_smul] <;> ring

section Curvature
variable {S : Manifold} (γ : RiemannianMetric S) (x : S) (L : ℝ)
  (P : Tangent S x ≃ₗ[ℝ] Plane)
  (hp : p ∈ U) (hs : ∀ v w, p.1.1 v w = p.1.1 w v)
  (hm : ∀ v w, g p (P v) (P w) = L^2 * γ.g x v w)

include hp hs hm

/-- Contract both index pairs. One factor of the inverse scale cancels the
scale in the ambient metric pairing. -/
theorem twice (hL : L ≠ 0) (T : Y)
    (B : Tangent S x → Tangent S x → Tangent S x → Tangent S x → ℝ)
    (he : ∀ u v w z, L^2 * B u v w z =
      p.1.1 (nrm p) (nrm p) * res p T (P u) (P w) * res p T (P v) (P z)) :
    (L^2)⁻¹ * traceMetric γ x (fun u v => traceMetric γ x (B u v)) = Q (p,T) := by
  let C := p.1.1 (nrm p) (nrm p)
  let D := res p T
  have hd := bil_res p T
  let R (u v : Plane) := ∑ i, wt i p * (C * D u (b p i) * D v (b p i))
  have hi (u v : Tangent S x) : traceMetric γ x (B u v) = R (P u) (P v) := by
    let K (w z : Plane) := C * D (P u) w * D (P v) z
    have hk : IsBilinearMap ℝ K := by
      constructor <;> intros <;>
        simp only [K, D, hd.add_right, hd.smul_right, smul_eq_mul] <;> ring
    refine Eq.trans ?_ (contract γ x L P hp hs hm hL K hk)
    have ee : (fun w z => K (P w) (P z)) = fun w z => L^2 * B u v w z :=
      funext fun w => funext fun z => (he u v w z).symm
    rw [ee]
    have sc : traceMetric γ x (fun w z => L^2 * B u v w z) =
        L^2 * traceMetric γ x (B u v) := by
      simp only [traceMetric, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [sc, inv_mul_cancel_left₀ (pow_ne_zero 2 hL)]
  have hr : IsBilinearMap ℝ R := by
    constructor <;> intros <;>
      simp only [R, D, hd.add_left, hd.smul_left, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intros <;> ring
  simp only [hi]
  rw [contract γ x L P hp hs hm hL R hr]
  simp only [Q, R, C, D, sq, mul_assoc]
end Curvature

theorem q_nonneg (hp : p ∈ U) (hn : 0 ≤ p.1.1 (nrm p) (nrm p)) (T : Y) :
    0 ≤ Q (p,T) := by
  have hw (i) : 0 ≤ wt i p := (inv_pos.mpr (hp i)).le
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (mul_nonneg hn (sq_nonneg _)))

theorem perp {N : Manifold} {h : RiemannianMetric N} (s : Sheet h) (x : s.S)
    (v w : Tangent s.S x) : normal h s.f x (II s x v w) :=
  second_normal h s.g s.induced (isOpen_extChartAt_source x) (mem_extChartAt_source x)
    (Transport.Native.extend_smooth x v) (Transport.Native.extend_smooth x w)

set_option maxHeartbeats 1200000 in
theorem identities : IndexGeometry.GEO12.GraphIdentities.identities := by
  refine ⟨U, a, F, Q, opened, smooth_a, smooth_F, cont_Q, compact_range, ?_⟩
  intro N h s L ρ δ e W u q c z hz p x R P₀ φ B hp
  have hL : L ≠ 0 := (lt_of_lt_of_le zero_lt_one c.scale).ne'
  let t : Space := (z,u z)
  let T := fderiv ℝ (fderiv ℝ u) z
  let D := mfderiv N.model 𝓘(ℝ, Space) e.symm (s.f x)
  have ht : t ∈ ball 0 ρ := c.inside z hz
  obtain ⟨P, hP, hR⟩ := projection c hz
  obtain ⟨hg, hh, hd⟩ := chart_rules c ht (s.f x) (c.graph z hz) (con p)
  have hs (v w) : p.1.1 v w = p.1.1 w v := by
    change (W t).1 v w = (W t).1 w v
    rw [c.metric t ht, c.metric t ht, scaledMetric, scaledMetric, h.symm]
  have hm (v w : Tangent s.S x) : g p (P v) (P w) = L^2 * s.g.g x v w := by
    unfold g
    rw [← hR, ← hR]
    exact (hg _ _).trans (congrArg (L^2 * ·) (s.induced.2 x v w))
  have hb (v w : Tangent s.S x) : B v w = H p (P v) (P w) := by
    unfold H
    rw [← hR, ← hR]
    exact (hh (R v) (R w)).symm
  have hP₀ : P₀ = P := funext hP
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [hP₀]
    exact (contract s.g x L P hp hs hm hL (fun v w => v i * w j) (by
      constructor <;> intros <;> simp [add_mul, mul_add, mul_assoc, mul_left_comm])).symm
  · rw [show B = fun v w => H p (P v) (P w) from funext fun v => funext (hb v)]
    exact (contract s.g x L P hp hs hm hL (H p) (bil_H p)).symm
  intro hess
  have hr (v w : Tangent s.S x) :
      con p (D (II s x v w)) = res p T (P v) (P w) := by
    have hv := hess v w
    rw [hP₀, hb] at hv
    exact (hd _).symm.trans (eq_sub_of_add_eq' hv.symm)
  have hn (v w : Tangent s.S x) (r : Plane) :
      p.1.1 (D (II s x v w)) (lift p r) = 0 := by
    have hv : D (R (P.symm r)) = lift p r := (hR _).trans (congrArg (lift p) (P.apply_symm_apply r))
    rw [← hv]
    exact (hg _ _).trans (by rw [show h.g (s.f x) (II s x v w) (R (P.symm r)) = 0 from
      perp s x v w _, mul_zero])
  let C := fun v w r l => h.g (s.f x) (II s x v r) (II s x w l)
  have hc (v w r l) : L^2 * C v w r l =
      p.1.1 (nrm p) (nrm p) * res p T (P v) (P r) * res p T (P w) (P l) := by
    rw [← hr, ← hr]
    exact (hg _ _).symm.trans (normal_pair hp hs _ _ (hn v r))
  have eq := twice s.g x L P hp hs hm hL T C hc
  have hpos : 0 ≤ p.1.1 (nrm p) (nrm p) := by
    change 0 ≤ (W t).1 _ _
    rw [c.metric t ht, scaledMetric]
    apply mul_nonneg (sq_nonneg _)
    exact le_of_not_gt fun he => by
      generalize mfderiv 𝓘(ℝ, Space) N.model e t (nrm p) = v at he
      by_cases hv : v = 0
      · simp [hv] at he
      · exact (h.positive _ _ hv).not_gt he
  let Z := traceMetric s.g x (fun v w => traceMetric s.g x (C v w))
  have he : Z = L^2 * Q (p,T) := by
    rw [← eq, mul_inv_cancel_left₀ (pow_ne_zero 2 hL)]
  have hz' : 0 ≤ Z := he.symm ▸ mul_nonneg (sq_nonneg L) (q_nonneg hp hpos T)
  change Q (p,T) = (Real.sqrt Z / L)^2
  rw [div_pow, Real.sq_sqrt hz', div_eq_inv_mul]
  exact eq.symm

end IndexGeometry.GEO12.Support.GraphIdentities
