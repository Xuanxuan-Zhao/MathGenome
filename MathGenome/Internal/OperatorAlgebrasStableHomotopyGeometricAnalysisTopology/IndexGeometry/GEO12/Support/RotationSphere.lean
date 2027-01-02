import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSobolev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
namespace IndexGeometry.GEO12.RotationSphere
open Equivariant Complex Set
open scoped _root_.Manifold ContDiff ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

lemma phase_mul (a b : ℂ) : phase (a*b) = phase a * phase b := by
  simp [phase, div_mul_div_comm]

lemma phase_conj (a : ℂ) : phase (conj a) = conj (phase a) := by
  simp [phase]

lemma phase_unit {a : ℂ} (ha : a ≠ 0) : conj (phase a) * phase a = 1 := by
  rw [Complex.conj_mul', show ‖phase a‖ = 1 by simp [phase, ha]]
  simp

lemma tau_unit {a : ℂ} (ha : a ≠ 0) : conj (tau a) * tau a = 1 := by
  simp only [tau, map_neg, map_pow, starRingEnd_self_apply, neg_mul_neg, ← mul_pow]
  rw [mul_comm, phase_unit ha, one_pow]

lemma coeff_mul (f : ℂ →ₗ[ℝ] ℝ) (a : ℂ) :
    (f a : ℂ) + I * (f (a * I) : ℂ) =
      conj a * ((f 1 : ℂ) + I * (f I : ℂ)) := by
  have he (v : ℂ) : f v = v.re * f 1 + v.im * f I := by
    have h : v.re • (1 : ℂ) + v.im • I = v := by simp [real_smul]
    simpa only [map_add, map_smul, smul_eq_mul] using (congrArg f h).symm
  rw [he a, he (a * I)]
  apply Complex.ext <;> simp
  ring

lemma coeff_change (B : Base) (x : B.M) (hz : x ∈ (B.c false).source)
    (hw : x ∈ (B.c true).source) (ξ : Cotangent B.M x) :
    (B.c true).coeff x ξ = conj (-((B.c false).toFun x)^2) * (B.c false).coeff x ξ := by
  unfold Chart.coeff
  rw [B.inverseDerivative x hz hw, B.inverseDerivative x hz hw, mul_one]
  exact coeff_mul (ξ.comp ((B.c false).d x).inverse.toLinearMap) _

lemma direction_change (B : Base) (x : B.M) (hz : x ∈ (B.c false).source)
    (hw : x ∈ (B.c true).source) (ξ : Cotangent B.M x) :
    phase ((B.c true).coeff x ξ) =
      tau ((B.c false).toFun x) * phase ((B.c false).coeff x ξ) := by
  rw [coeff_change B x hz hw, phase_mul, phase_conj, sq]
  simp [tau, phase, sq, div_mul_div_comm, neg_div]

lemma local_eq (P : Model) (x : P.M) (hz : x ∈ (P.c false).source)
    (hw : x ∈ (P.c true).source) (ξ : Cotangent P.M x) :
    P.localSymbol false x ξ = P.localSymbol true x ξ := by
  apply LinearMap.ext
  intro v
  apply ((P.F true).e x).injective
  rw [P.changeT x hz hw]
  simp only [Model.localSymbol, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, P.changeD x hz hw, direction_change P.toBase x hz hw]
  have h := tau_unit ((P.overlap false x hz).mp hw)
  apply Prod.ext
  · simp [diag]; ring
  · simp only [diag, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
    linear_combination -I * conj (phase ((P.c false).coeff x ξ)) *
      phase ((P.c false).toFun x) * ((P.E false).e x v).2 * h

theorem compatible : Spec.compatible := by
  intro P i x hi ξ
  unfold Model.symbol
  cases i
  · rw [ite_eq_left hi]
  · split
    · exact local_eq P x ‹_› hi ξ
    · rfl

namespace Base
variable (B : Base)

open Classical in
def pick (x : B.M) : Bool := if x ∈ (B.c false).source then false else true

lemma mem_pick (x : B.M) : x ∈ (B.c (B.pick x)).source := by
  unfold pick
  split <;> grind [Base.cover]

lemma mem_rotate (i : Bool) (g : Circle) (x : B.M) :
    g • x ∈ (B.c i).source ↔ x ∈ (B.c i).source := by
  refine ⟨fun h => ?_, fun h => (B.rotate i g x h).1⟩
  simpa using (B.rotate i g⁻¹ _ h).1

@[simp] lemma pick_rotate (g : Circle) (x : B.M) : B.pick (g • x) = B.pick x := by
  simp [pick, mem_rotate]

end Base

abbrev V := Fin 2 → ℂ
/-- Unitary diagonal gluing data. The weights describe the two circle actions
 in local coordinates. The last identity makes the lifts agree on the overlap. -/
structure Clutch where
  u : ℂ → V
  unit : ∀ z, z ≠ 0 → ∀ j, conj (u z j) * u z j = 1
  smooth : ∀ z, z ≠ 0 → ∀ j, ContDiffAt ℝ ∞ (fun y => u y j) z
  w : Bool → Circle → V
  one : ∀ i j, w i 1 j = 1
  mul : ∀ i g h j, w i (g*h) j = w i g j * w i h j
  regular : ∀ i j, ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun g => w i g j)
  equiv : ∀ (g : Circle) z, z ≠ 0 → ∀ j,
    u ((g : ℂ)*z) j * w false g j = w true g j * u z j

namespace Clutch
variable (C : Clutch) (B : Base)

open Classical in
/-- Use the z-frame as the reference frame wherever it exists. At infinity
 the reference frame is the w-frame. Only coordinate changes need to be smooth. -/
def factor (i : Bool) (x : B.M) (j : Fin 2) : ℂ :=
  if i = true ∧ x ∈ (B.c false).source ∧ x ∈ (B.c true).source
    then C.u ((B.c false).toFun x) j else 1

lemma unit_factor (i : Bool) (x : B.M) (j : Fin 2) :
    conj (C.factor B i x j) * C.factor B i x j = 1 := by
  unfold factor
  split
  · next h => exact C.unit _ ((B.overlap false x h.2.1).mp h.2.2) _
  · simp

def coord (i : Bool) (x : B.M) : V ≃ₗ[ℂ] V where
  toFun v j := C.factor B i x j * v j
  invFun v j := conj (C.factor B i x j) * v j
  map_add' := by intros; ext j : 1; simp [mul_add]
  map_smul' := by intros; ext j : 1; simp [mul_left_comm]
  left_inv := by intro v; ext j : 1; simp [← mul_assoc, unit_factor]
  right_inv := by
    intro v
    ext j : 1
    dsimp only
    rw [← mul_assoc, mul_comm (C.factor B i x j), unit_factor, one_mul]

local instance : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩

lemma transition (i k : Bool) (x : B.M) (hi : x ∈ (B.c i).source)
    (hk : x ∈ (B.c k).source) (v : V) (j : Fin 2) :
    ContMDiffAt B.M.model 𝓘(ℝ,ℂ) ∞
      (fun y => C.coord B i y ((C.coord B k y).symm v) j) x := by
  by_cases e : i = k
  · subst k
    simp only [LinearEquiv.apply_symm_apply]
    exact contMDiffAt_const
  have hz : x ∈ (B.c false).source := by cases i <;> cases k <;> simp_all
  have hw : x ∈ (B.c true).source := by cases i <;> cases k <;> simp_all
  have hu := (C.smooth _ ((B.overlap false x hz).mp hw) j).contMDiffAt.comp x
    ((B.c false).forward.contMDiffAt ((B.c false).open_source.mem_nhds hz))
  have hf (l : Bool) : ContMDiffAt B.M.model 𝓘(ℝ,ℂ) ∞ (fun y => C.factor B l y j) x := by
    cases l
    · simp only [factor, Bool.false_eq_true, false_and, ↓reduceIte]
      exact contMDiffAt_const
    · apply hu.congr_of_eventuallyEq
      filter_upwards [(B.c false).open_source.mem_nhds hz, (B.c true).open_source.mem_nhds hw]
        with y hy hy'
      simp [factor, hy, hy']
  exact (hf i).mul (((conjCLE.contDiff.contMDiff.contMDiffAt).comp x (hf k)).mul
    (contMDiffAt_const (c := v j)))

def bundle : SmoothBundle B.M ℂ where
  rank := 2
  fiber _ := V
  patch a := (B.c (B.pick a)).source
  opened a := (B.c (B.pick a)).open_source
  covers := B.mem_pick
  coord a := C.coord B (B.pick a)
  transition _ _ v j x hx := (C.transition B _ _ x hx.1 hx.2 v j).contMDiffWithinAt

def lift (g : Circle) (x : B.M) : V →ₗ[ℂ] V where
  toFun v j := C.w (B.pick x) g j * v j
  map_add' := by intros; ext j : 1; simp [mul_add]
  map_smul' := by intros; ext j : 1; simp [mul_left_comm]

lemma lift_coord (i : Bool) (g : Circle) (x : B.M) (hx : x ∈ (B.c i).source)
    (v : V) (j : Fin 2) :
    C.coord B i x (C.lift B g x v) j =
      C.w i g j * C.coord B i (g⁻¹ • x) v j := by
  change C.factor B i x j * (C.w (B.pick x) g j * v j) =
    C.w i g j * (C.factor B i (g⁻¹ • x) j * v j)
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  cases i
  · simp [factor, Base.pick, hx]
  · by_cases hz : x ∈ (B.c false).source
    · simp only [factor, B.mem_rotate, hz, hx, Base.pick, and_self, ↓reduceIte]
      have hy := (B.mem_rotate false g⁻¹ x).mpr hz
      have e := C.equiv g ((B.c false).toFun (g⁻¹ • x))
        ((B.overlap false _ hy).mp ((B.mem_rotate true g⁻¹ x).mpr hx)) j
      have r := (B.rotate false g _ hy).2
      simp only [smul_inv_smul, Bool.false_eq_true, ↓reduceIte] at r
      rw [← r] at e
      exact e
    · simp [factor, B.mem_rotate, hz, Base.pick]

def action : BundleAction (G := Circle) (𝓡 1) (C.bundle B) where
  act := C.lift B
  unit s x := by
    change B.M → V at s
    change C.lift B 1 x (s (1⁻¹ • x)) = s x
    simp only [inv_one, one_smul]
    ext j : 1
    simp [lift, C.one]
  mul s g h x := by
    change C.lift B g x (C.lift B h _ (s (h⁻¹ • g⁻¹ • x))) =
      C.lift B (g*h) x (s ((g*h)⁻¹ • x))
    ext j : 1
    simp [lift, C.mul, mul_assoc, mul_smul]
  regular a b v g x ha hb := by
    have hi : x ∈ (B.c (B.pick a)).source := ha
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have h := ((C.regular (B.pick a) j).comp
      (contMDiff_fst (J := B.M.model))).contMDiffAt (x := (g,x))
    have hs : ContMDiff (ModelWithCorners.prod (𝓡 1) B.M.model) B.M.model ∞
        (fun p : Circle × B.M => p.1⁻¹ • p.2) :=
      contMDiff_fst.inv.smul contMDiff_snd
    have ht := (C.transition B (B.pick a) (B.pick b) (g⁻¹ • x)
      ((B.mem_rotate _ _ _).mpr hi) hb v j).comp (g,x) hs.contMDiffAt
    apply (h.mul ht).congr_of_eventuallyEq
    filter_upwards [((B.c (B.pick a)).open_source.preimage
      (continuous_snd (X := Circle))).mem_nhds (x := (g,x)) hi] with p hp
    exact C.lift_coord B _ _ _ hp _ _

def herm (u v : V) := u 0 * conj (v 0) + u 1 * conj (v 1)

lemma herm_coord (i : Bool) (x : B.M) (u v : V) :
    herm u v = herm (C.coord B i x u) (C.coord B i x v) := by
  have he (j : Fin 2) : u j * conj (v j) =
      C.coord B i x u j * conj (C.coord B i x v j) := by
    change _ = C.factor B i x j * u j * conj (C.factor B i x j * v j)
    rw [map_mul]
    linear_combination -u j * conj (v j) * C.unit_factor B i x j
  exact congrArg₂ (· + ·) (he 0) (he 1)

def metric : (C.bundle B).Metric where
  h _ := herm
  add := by
    have h (u v w : V) : herm (u + v) w = herm u w + herm v w := by simp [herm]; ring
    exact fun _ => h
  linear := by
    have h (a : ℂ) (v w : V) : herm (a • v) w = a * herm v w := by simp [herm]; ring
    exact fun _ => h
  hermitian := by intro x u v; simp [herm]; ring
  positive := by
    intro x v hv
    change V at v
    change v ≠ 0 at hv
    change 0 < (herm v v).re
    rw [herm, Complex.mul_conj, Complex.mul_conj, add_re, ofReal_re, ofReal_re,
      normSq_eq_norm_sq, normSq_eq_norm_sq]
    by_cases h : v 0 = 0
    · have h' : v 1 ≠ 0 := by
        intro he
        exact hv (funext fun j => by fin_cases j <;> assumption)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
  smooth := by
    intro U hU s t hs ht x hx
    have hn := (hU.inter ((C.bundle B).opened x)).mem_nhds ⟨hx, (C.bundle B).covers x⟩
    have h (j : Fin 2) : ContMDiffAt B.M.model 𝓘(ℝ,ℂ) ∞
        (fun y => (C.bundle B).coord x y (s y) j * conj ((C.bundle B).coord x y (t y) j)) x :=
      (ContMDiffOn.contMDiffAt (hs x j) hn).mul
        (conjCLE.contDiff.contMDiff.contMDiffAt.comp x (ContMDiffOn.contMDiffAt (ht x j) hn))
    apply ((h 0).add (h 1)).contMDiffWithinAt.congr
    · exact fun y _ => C.herm_coord B (B.pick x) y _ _
    · exact C.herm_coord B (B.pick x) x _ _

lemma smooth_phase {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ phase z := by
  have hn : ContDiffAt ℝ ∞ (fun t : ℂ => (‖t‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_id.norm ℝ hz)
  have h : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  unfold phase
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (hn.inv h)

lemma smooth_tau {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ tau z :=
  ((conjCLE.contDiff.contDiffAt.comp z (smooth_phase hz)).pow 2).neg

lemma smooth_g : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun g : Circle => (g : ℂ)) :=
  by
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact contMDiff_coe_sphere

lemma phase_g (g : Circle) : phase g = g := by simp [phase]

lemma tau_g (g : Circle) (z : ℂ) :
    tau (g*z) = (↑(g⁻¹) : ℂ)^2 * tau z := by
  simp only [tau, phase_mul, phase_g, map_mul, Circle.coe_inv_eq_conj, mul_pow, mul_neg]

def src : Clutch where
  u z := ![1, tau z * phase z]
  unit z hz j := by
    fin_cases j
    · simp
    · change conj (tau z * phase z) * (tau z * phase z) = 1
      rw [map_mul, mul_mul_mul_comm, tau_unit hz, phase_unit hz, one_mul]
  smooth z hz j := by
    fin_cases j
    · exact contDiffAt_const
    · exact (smooth_tau hz).mul (smooth_phase hz)
  w i g := ![1, if i then ↑(g⁻¹) else 1]
  one i j := by cases i <;> fin_cases j <;> simp
  mul i g h j := by cases i <;> fin_cases j <;> simp [mul_comm]
  regular i j := by
    cases i <;> fin_cases j <;> first | exact contMDiff_const | exact smooth_g.comp (contMDiff_inv _ _)
  equiv g z _ j := by
    fin_cases j
    · simp
    · change tau (g*z) * phase (g*z) * 1 = (↑(g⁻¹) : ℂ) * (tau z * phase z)
      rw [tau_g, phase_mul, phase_g]
      have h : (↑(g⁻¹) : ℂ) * ↑g = 1 := by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      linear_combination (↑(g⁻¹) : ℂ) * tau z * phase z * h

def dst : Clutch where
  u z := ![tau z, phase z]
  unit z hz j := by fin_cases j; exact tau_unit hz; exact phase_unit hz
  smooth z hz j := by fin_cases j; exact smooth_tau hz; exact smooth_phase hz
  w i g := ![if i then ↑(g⁻¹) else ↑g, if i then 1 else ↑(g⁻¹)]
  one i j := by cases i <;> fin_cases j <;> simp
  mul i g h j := by cases i <;> fin_cases j <;> simp [mul_comm]
  regular i j := by
    cases i <;> fin_cases j <;> first | exact contMDiff_const | exact smooth_g | exact smooth_g.comp (contMDiff_inv _ _)
  equiv g z _ j := by
    have h : (↑(g⁻¹) : ℂ) * ↑g = 1 := by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    fin_cases j
    · change tau (g*z) * ↑g = (↑(g⁻¹) : ℂ) * tau z
      rw [tau_g]
      linear_combination (↑(g⁻¹) : ℂ) * tau z * h
    · change phase (g*z) * ↑(g⁻¹) = 1 * phase z
      rw [phase_mul, phase_g]
      linear_combination phase z * h

structure Realization where
  D : Psi.Summand B.M
  rank : D.B.rank = 2
  full : ∀ x, D.p x = LinearMap.id
  h : D.B.Metric
  a : SummandAction (G := Circle) (𝓡 1) D
  E : ∀ i, UnitFrame D h (B.c i)
  change : ∀ x, x ∈ (B.c false).source → x ∈ (B.c true).source → ∀ v,
    let z := (B.c false).toFun x
    (E true).e x v = diag (C.u z 0) (C.u z 1) ((E false).e x v)
  weight : ∀ i g x, x ∈ (B.c i).source → ∀ v,
    (E i).e x (a.act g x v) = diag (C.w i g 0) (C.w i g 1) ((E i).e _ v)

lemma realize (H : Equivariant.Spec.fullAction) : Nonempty (C.Realization B) := by
  obtain ⟨e,hp,hi,_,he,a,ha⟩ := H (C.action B)
  let D : Psi.Summand B.M := ⟨C.bundle B,e,hp,hi⟩
  have hv (x : B.M) (v : V) : (D.project x v).val = v := by
    change e.symbol x 0 v = v
    rw [he]; rfl
  let L (x : B.M) : D.fiber x ≃ₗ[ℂ] V :=
    { toFun := fun v => v.val
      invFun := D.project x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Subtype.ext (hv x _)
      right_inv := hv x }
  let P := LinearEquiv.finTwoArrow ℂ ℂ
  let E (i : Bool) : UnitFrame D (C.metric B) (B.c i) :=
    { e := fun x => ((L x).trans (C.coord B i x)).trans P
      read := by
        intro b v x hx
        have h (j : Fin 2) := C.transition B i (B.pick b) x hx.1 hx.2 v j
        apply ContMDiffAt.contMDiffWithinAt
        have heq (y : B.M) : L y (D.project y (D.B.coord b y |>.symm <| v)) =
            (C.coord B (B.pick b) y).symm v := hv _ _
        simp only [LinearEquiv.trans_apply, heq]
        exact (contMDiffAt_prod_module_iff _).mpr ⟨h 0,h 1⟩
      write := by
        intro b v x hx
        apply contMDiffWithinAt_pi_module_iff.mpr
        intro j
        have h := C.transition B (B.pick b) i x hx.2 hx.1 (P.symm v) j
        apply h.contMDiffWithinAt.congr
        · intro y _
          exact congrArg (fun t => C.coord B (B.pick b) y t j)
            (hv y ((C.coord B i y).symm (P.symm v)))
        · exact congrArg (fun t => C.coord B (B.pick b) x t j)
            (hv x ((C.coord B i x).symm (P.symm v)))
      unitary := fun x _ u v => C.herm_coord B i x u.val v.val }
  refine ⟨D,rfl,he,C.metric B,a,E,?_,?_⟩
  · intro x hz hw v
    have h (j : Fin 2) : C.coord B true x v.val j =
        C.u ((B.c false).toFun x) j * C.coord B false x v.val j := by
      simp [coord, factor, hz, hw]
    exact Prod.ext (h 0) (h 1)
  · intro i g x hx v
    have h (j : Fin 2) : C.coord B i x (a.act g x v).val j =
        C.w i g j * C.coord B i (g⁻¹ • x) v.val j := by
      rw [ha]
      exact C.lift_coord B i g x hx v.val j
    exact Prod.ext (h 0) (h 1)

end Clutch

lemma modelOfBase (B : Base) : Nonempty Model := by
  obtain ⟨S⟩ := Clutch.src.realize B Equivariant.fullAction
  obtain ⟨R⟩ := Clutch.dst.realize B Equivariant.fullAction
  exact ⟨{ toBase := B
           D := S.D
           T := R.D
           rankD := S.rank
           rankT := R.rank
           fullD := S.full
           fullT := R.full
           hD := S.h
           hT := R.h
           a := S.a
           b := R.a
           E := S.E
           F := R.E
           changeD := S.change
           changeT := R.change
           weightD := S.weight
           weightT := R.weight }⟩

end IndexGeometry.GEO12.RotationSphere
end

noncomputable section
namespace IndexGeometry.GEO12.RotationSphere.Affine
open Filter Set Topology
section
open scoped OnePoint
abbrev X := OnePoint ℂ

/-- Reciprocal extended by exchanging the two poles of the compactification. -/
def flip : X → X := OnePoint.rec (↑(0 : ℂ)) (fun z => if z = 0 then ∞ else ↑z⁻¹)

@[simp] lemma flip_infty : flip ∞ = ↑(0 : ℂ) := rfl
@[simp] lemma flip_zero : flip ↑(0 : ℂ) = ∞ := by simp [flip, OnePoint.rec]
lemma flip_coe {z : ℂ} (h : z ≠ 0) : flip ↑z = ↑z⁻¹ := by simp [flip, OnePoint.rec, h]

lemma flip_flip (x : X) : flip (flip x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases h : z = 0
    · simp [h]
    · rw [flip_coe h, flip_coe (inv_ne_zero h), inv_inv]

lemma flip_cont : Continuous flip := by
  rw [OnePoint.continuous_iff]
  have eq : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [Metric.cobounded_eq_cocompact, coclosedCompact_eq_cocompact]
  constructor
  · rw [eq, flip_infty]
    apply ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp tendsto_inv₀_cobounded).congr'
    filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin]
      with z hz using (flip_coe (show z ≠ 0 from fun h => hz (by simp [h]))).symm
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds, flip_zero]
      have ht := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [eq] at ht
      apply (ht.comp tendsto_inv₀_nhdsNE_zero).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz using (flip_coe hz).symm
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)).congr
      filter_upwards [isOpen_ne.mem_nhds h] with y hy using (flip_coe hy).symm

def swap : X ≃ₜ X where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := flip_cont
  continuous_invFun := flip_cont

def zChart : OpenPartialHomeomorph X ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _).symm

def c (i : Bool) : OpenPartialHomeomorph X ℂ :=
  if i then swap.toOpenPartialHomeomorph.trans zChart else zChart

lemma target (i : Bool) : (c i).target = univ := by
  cases i
  · rfl
  · ext z
    change z ∈ (univ : Set ℂ) ∩ _ ⁻¹' (univ : Set X) ↔ _
    simp

lemma symm_false (z : ℂ) : (c false).symm z = ↑z := rfl
lemma symm_true (z : ℂ) : (c true).symm z = flip ↑z := rfl

lemma other_symm (i : Bool) {z : ℂ} (hz : z ≠ 0) :
    (c (!i)).symm z⁻¹ = (c i).symm z := by
  cases i
  · change flip ↑z⁻¹ = ↑z
    rw [flip_coe (inv_ne_zero hz), inv_inv]
  · exact (flip_coe hz).symm

lemma mem (i : Bool) (z : ℂ) : (c i).symm z ∈ (c i).source :=
  (c i).map_target (by rw [target]; trivial)

lemma right (i : Bool) (z : ℂ) : c i ((c i).symm z) = z :=
  (c i).right_inv (by rw [target]; trivial)

lemma cover (x : X) : x ∈ (c false).source ∨ x ∈ (c true).source := by
  induction x using OnePoint.rec with
  | infty => exact Or.inr (by simpa only [symm_true, flip_zero] using mem true 0)
  | coe z => exact Or.inl (mem false z)

lemma poles (i : Bool) : (c i).symm 0 ∉ (c (!i)).source := by
  intro h
  have e := (c (!i)).left_inv h
  generalize c (!i) ((c i).symm 0) = z at e
  cases i
  · change flip ↑z = ↑(0 : ℂ) at e
    have h' := congrArg flip e
    rw [flip_flip, flip_zero] at h'
    exact OnePoint.coe_ne_infty _ h'
  · change (↑z : X) = flip ↑(0 : ℂ) at e
    rw [flip_zero] at e
    exact OnePoint.coe_ne_infty _ e

lemma overlap (i : Bool) (x : X) (hx : x ∈ (c i).source) :
    x ∈ (c (!i)).source ↔ c i x ≠ 0 := by
  constructor
  · intro h e
    apply poles i
    rwa [← e, (c i).left_inv hx]
  · intro h
    have a := mem (!i) (c i x)⁻¹
    rwa [other_symm i h, (c i).left_inv hx] at a

lemma reciprocal (i : Bool) (x : X) (hx : x ∈ (c i).source)
    (hy : x ∈ (c (!i)).source) : c (!i) x = (c i x)⁻¹ := by
  have a := right (!i) (c i x)⁻¹
  rwa [other_symm i ((overlap i x hx).mp hy), (c i).left_inv hx] at a

end
open SmoothManifolds
open scoped ContDiff
abbrev A := Euclidean 2
abbrev H := ModelSpace 2 .euclidean

def incl : H ≃ₜ A := Homeomorph.Set.univ _
abbrev mdl := ModelWithCorners.ofTargetUniv ℝ incl.toEquiv.toPartialEquiv rfl rfl
  incl.continuous incl.symm.continuous

def L : ℂ ≃L[ℝ] A :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [A, Euclidean])

def ch (i : Bool) : OpenPartialHomeomorph X H :=
  (c i).trans (L.toHomeomorph.trans incl.symm).toOpenPartialHomeomorph

lemma source (i : Bool) : (ch i).source = (c i).source := by
  rw [ch, OpenPartialHomeomorph.trans_source]
  simp


lemma covers (x : X) : ∃ a ∈ range ch, x ∈ a.source := by
  rcases cover x with h|h
  · exact ⟨_,⟨false,rfl⟩,by rwa [source]⟩
  · exact ⟨_,⟨true,rfl⟩,by rwa [source]⟩

instance charts : ChartedSpace H X where
  atlas := range ch
  chartAt x := (covers x).choose
  mem_chart_source x := (covers x).choose_spec.2
  chart_mem_atlas x := (covers x).choose_spec.1

def dom (i j : Bool) := incl.symm ⁻¹' ((ch i).symm.trans (ch j)).source
def trn (i j : Bool) (v : A) := L (c j ((c i).symm (L.symm v)))

lemma trn_smooth (i j : Bool) : ContDiffOn ℝ ∞ (trn i j) (dom i j) := by
  intro v hv
  have h : (c i).symm (L.symm v) ∈ (ch j).source := hv.2
  rw [source] at h
  by_cases e : j = i
  · subst j
    rw [show trn i i = id by ext t : 1; simp [trn, right]]
    exact contDiffWithinAt_id
  have hj : j = !i := by cases j <;> cases i <;> simp_all
  subst j
  have hn := (overlap i _ (mem i _)).mp h
  rw [right] at hn
  have hf := (contDiffAt_inv ℝ hn (n := ∞)).comp v L.symm.contDiff.contDiffAt
  apply (L.contDiff.contDiffAt.comp v hf).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hv
  filter_upwards [self_mem_nhdsWithin] with w hw
  have ht : (c i).symm (L.symm w) ∈ (ch (!i)).source := hw.2
  rw [source] at ht
  unfold trn
  rw [reciprocal i _ (mem i _) ht, right]
  rfl

instance regular : IsManifold mdl ∞ X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact (trn_smooth i j).mono inter_subset_left

lemma ext_smooth (i j : Bool) :
    ContDiffOnModel (⊤ : ℕ∞) ((ch i).symm.trans (ch j)) ((ch i).symm.trans (ch j)).source := by
  intro x hx
  exact ⟨dom i j, ((ch i).symm.trans (ch j)).open_source.preimage incl.symm.continuous,
    by change incl.symm (incl x) ∈ ((ch i).symm.trans (ch j)).source; rwa [incl.symm_apply_apply], trn i j,
    trn_smooth i j, fun y _ _ => rfl⟩

lemma atlasSmooth : IsContDiffAtlas (⊤ : ℕ∞) (range ch) := by
  refine ⟨covers, ?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact ⟨ext_smooth i j, ext_smooth j i⟩

abbrev sphere : IndexGeometry.GEO12.Manifold where
  dim := 2
  kind := .euclidean
  carrier := X
  presentation :=
    ⟨⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact H X, range ch, covers⟩,
      ⟨_, maximalExtension_isMaximal atlasSmooth⟩⟩
  model := mdl
  inclusion _ := rfl
  charts := charts
  compatible := subset_maximalExtension atlasSmooth
  regular := regular

open scoped _root_.Manifold

lemma inAtlas (i : Bool) : ch i ∈ IsManifold.maximalAtlas mdl ∞ X :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

lemma forward (i : Bool) : ContMDiffOn mdl 𝓘(ℝ,ℂ) ∞ (c i) (c i).source := by
  intro x hx
  have h := contMDiffAt_of_mem_maximalAtlas (inAtlas i) (x := x) (by rwa [source])
  have hh := L.symm.contDiff.contMDiff.contMDiffAt.comp x (mdl.contMDiff.contMDiffAt.comp x h)
  change ContMDiffAt mdl 𝓘(ℝ,ℂ) ∞ (fun y => L.symm (L (c i y))) x at hh
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh.contMDiffWithinAt

lemma backward (i : Bool) : ContMDiff 𝓘(ℝ,ℂ) mdl ∞ (c i).symm := by
  intro z
  have hm : ContMDiff 𝓘(ℝ,A) mdl ∞ mdl.symm := by
    have hr : range mdl = univ := incl.surjective.range_eq
    exact contMDiffOn_univ.mp (hr ▸ mdl.contMDiffOn_symm)
  have h := contMDiffAt_symm_of_mem_maximalAtlas (inAtlas i) (x := mdl.symm (L z))
    (by simp [ch, target])
  have hh := h.comp z (hm.comp L.contDiff.contMDiff).contMDiffAt
  change ContMDiffAt 𝓘(ℝ,ℂ) mdl ∞ (fun y => (c i).symm (L.symm (L y))) z at hh
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh

def chart (i : Bool) : Chart sphere := ⟨c i, target i, forward i, backward i⟩

lemma closed : Closed sphere := by
  have : mdl.Boundaryless := ⟨incl.surjective.range_eq⟩
  exact ⟨inferInstanceAs (CompactSpace X),
    ModelWithCorners.Boundaryless.boundary_eq_empty (I := mdl) (M := X)⟩

instance act : MulAction Circle X where
  smul g := OnePoint.map (fun z => (g : ℂ)*z)
  one_smul x := by
    change OnePoint.map _ x = x
    induction x using OnePoint.rec <;> simp
  mul_smul g h x := by
    change OnePoint.map _ x = OnePoint.map _ (OnePoint.map _ x)
    induction x using OnePoint.rec <;> simp [mul_assoc]

def wt (i : Bool) (g : Circle) : ℂ := if i then ↑(g⁻¹) else ↑g

lemma rotate_inv (i : Bool) (g : Circle) (z : ℂ) :
    g • (c i).symm z = (c i).symm (wt i g * z) := by
  cases i
  · rfl
  · rw [symm_true, symm_true]
    by_cases h : z = 0
    · rw [h, mul_zero, flip_zero]; rfl
    · rw [flip_coe h, flip_coe (mul_ne_zero (show wt true g ≠ 0 by simp [wt]) h)]
      change (↑((g : ℂ)*z⁻¹) : X) = ↑((wt true g*z)⁻¹)
      simp [wt, mul_comm]

lemma rotate (i : Bool) (g : Circle) (x : X) (hx : x ∈ (c i).source) :
    g • x ∈ (c i).source ∧ c i (g • x) = wt i g * c i x := by
  have e := rotate_inv i g (c i x)
  rw [(c i).left_inv hx] at e
  rw [e]
  exact ⟨mem _ _, right _ _⟩

local instance : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩

instance smooth : ContMDiffSMul (𝓡 1) mdl ∞ Circle X where
  contMDiff_smul := by
    intro p
    obtain ⟨i,hi⟩ : ∃ i, p.2 ∈ (c i).source := by
      rcases cover p.2 with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (wt i) := by
      let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun g : Circle => (g : ℂ)) := contMDiff_coe_sphere
      cases i
      · exact hc
      · exact hc.comp (contMDiff_inv _ _)
    have hf := ((forward i).contMDiffAt ((c i).open_source.mem_nhds hi)).comp p
      (contMDiffAt_snd (I := 𝓡 1))
    have hw := (hg.comp (contMDiff_fst (J := mdl))).contMDiffAt (x := p)
    apply ((backward i).contMDiffAt.comp p (hw.mul hf)).congr_of_eventuallyEq
    filter_upwards [((c i).open_source.preimage continuous_snd).mem_nhds (x := p) hi] with q hq
    have he := rotate_inv i q.1 (c i q.2)
    rw [(c i).left_inv hq] at he
    exact he

def d (i : Bool) (x : X) : TangentSpace mdl x →L[ℝ] ℂ :=
  mfderiv mdl 𝓘(ℝ,ℂ) (c i) x

lemma invertible (i : Bool) (x : X) (hx : x ∈ (c i).source) :
    (d i x).IsInvertible := by
  have hc := ((forward i).contMDiffAt ((c i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb := (backward i).mdifferentiableAt (x := c i x) (by simp)
  have e : (c i).symm ∘ c i =ᶠ[𝓝 x] id := by
    filter_upwards [(c i).open_source.mem_nhds hx] with y hy using (c i).left_inv hy
  have h := e.mfderiv_eq (I := mdl) (I' := mdl)
  rw [mfderiv_comp x hb hc, mfderiv_id] at h
  have inj : Function.Injective (d i x) := by
    intro u v huv
    have hu := DFunLike.congr_fun h u
    have hv := DFunLike.congr_fun h v
    change (mfderiv mdl 𝓘(ℝ,ℂ) (c i) x) u = (mfderiv mdl 𝓘(ℝ,ℂ) (c i) x) v at huv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, huv] at hu hv
    exact hu.symm.trans hv
  have hd : Module.finrank ℝ (TangentSpace mdl x) = Module.finrank ℝ ℂ :=
    (tangentSpaceCastModel mdl x).finrank_eq.trans L.symm.finrank_eq
  have bij : Function.Bijective (d i x).toLinearMap :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv, rfl⟩

lemma d_change (x : X) (hz : x ∈ (c false).source) (hw : x ∈ (c true).source)
    (v : TangentSpace mdl x) :
    d true x v = d false x v * (-(c false x ^ 2)⁻¹) := by
  have hn := (overlap false x hz).mp hw
  have hc := ((forward false).contMDiffAt ((c false).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (hasFDerivAt_inv hn).restrictScalars ℝ
  have e : (c true : X → ℂ) =ᶠ[𝓝 x] (fun z : ℂ => z⁻¹) ∘ c false := by
    filter_upwards [(c false).open_source.mem_nhds hz, (c true).open_source.mem_nhds hw]
      with y hy hy' using reciprocal false y hy hy'
  have h := e.mfderiv_eq (I := mdl) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp x hi.differentiableAt.mdifferentiableAt hc,
    mfderiv_eq_fderiv, hi.fderiv] at h
  exact DFunLike.congr_fun h v

lemma inv_change (x : X) (hz : x ∈ (c false).source) (hw : x ∈ (c true).source)
    (v : ℂ) : (d true x).inverse v = (d false x).inverse (-(c false x)^2 * v) := by
  rw [(invertible true x hw).inverse_apply_eq, d_change x hz hw]
  have h (z : ℂ) : d false x ((d false x).inverse z) = z :=
    ((invertible false x hz).inverse_apply_eq.mp rfl).symm
  rw [h]
  have hn := (overlap false x hz).mp hw
  field_simp

open scoped InnerProductSpace

def form (i : Bool) (x : X) :
    TangentSpace mdl x →ₗ[ℝ] TangentSpace mdl x →ₗ[ℝ] ℝ :=
  scale (c i x) ^ 2 • (innerₗ ℂ).compl₁₂ (d i x).toLinearMap (d i x).toLinearMap

lemma form_eq (i : Bool) (x : X) (u v : TangentSpace mdl x) :
    form i x u v = scale (c i x) ^ 2 * ⟪d i x u, d i x v⟫_ℝ := rfl

lemma conformal (z : ℂ) (hz : z ≠ 0) (u v : ℂ) :
    scale z⁻¹ ^ 2 * ⟪u * (-(z ^ 2)⁻¹), v * (-(z ^ 2)⁻¹)⟫_ℝ =
      scale z ^ 2 * ⟪u,v⟫_ℝ := by
  have hs : scale z⁻¹ * ‖-(z^2)⁻¹‖ = scale z := by
    have hn := norm_ne_zero_iff.mpr hz
    simp only [scale, norm_inv, norm_neg, norm_pow, inv_pow]
    field_simp
    ring
  conv_rhs => rw [← hs]
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, norm_mul]
  ring

lemma form_change (x : X) (hz : x ∈ (c false).source) (hw : x ∈ (c true).source) :
    form true x = form false x := by
  ext u v
  rw [form_eq, form_eq, d_change x hz hw, d_change x hz hw]
  have h : c true x = (c false x)⁻¹ := reciprocal false x hz hw
  rw [h]
  exact conformal _ ((overlap false x hz).mp hw) _ _

open Classical in
def g (x : X) := if x ∈ (c false).source then form false x else form true x

lemma g_eq (i : Bool) (x : X) (h : x ∈ (c i).source) : g x = form i x := by
  unfold g
  cases i
  · rw [ite_eq_left h]
  · split
    · exact (form_change x ‹_› h).symm
    · rfl

lemma smooth_scale : ContDiff ℝ ∞ scale := by
  unfold scale
  apply ContDiff.div
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_norm_sq ℝ)
  · intro x; positivity

lemma smooth_d (i : Bool) (x : X) (hx : x ∈ (c i).source)
    (U : Set sphere) (ho : IsOpen U) (hu : x ∈ U)
    (Y : ∀ y, Tangent sphere y) (hy : VectorFieldOn sphere U Y) :
    ContMDiffAt mdl 𝓘(ℝ,ℂ) ∞ (fun y => d i y (Y y)) x := by
  have he := (forward i).contMDiffAt ((c i).open_source.mem_nhds hx)
  have ht := he.contMDiffAt_tangentMap (X := (⟨x, Y x⟩ : TangentBundle mdl X))
    (m := ∞) (by simp)
  have hv : ContMDiffAt mdl mdl.tangent ∞ (fun y : X => (⟨y, Y y⟩ : TangentBundle mdl X)) x :=
    hy.contMDiffAt (ho.mem_nhds hu)
  exact (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ) (n := ∞)).contMDiffAt.comp x
    (ht.comp x hv)

lemma exists_chart (x : X) : ∃ i, x ∈ (c i).source := by
  rcases cover x with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

/-- The local metric has length factor 2 / (1 + ‖z‖²). The overlap identity
 lets us check smoothness on either affine patch, including the poles. -/
def roundMetric : RiemannianMetric sphere where
  g := g
  symm x u v := by
    obtain ⟨i,hi⟩ := exists_chart x
    rw [g_eq i x hi, form_eq, form_eq, real_inner_comm]
  positive x v hv := by
    obtain ⟨i,hi⟩ := exists_chart x
    rw [g_eq i x hi, form_eq, real_inner_self_eq_norm_sq]
    have hn : d i x v ≠ 0 := fun h => hv ((invertible i x hi).injective
      (h.trans (map_zero _).symm))
    unfold scale
    positivity
  smooth U ho Y Z hy hz x hx := by
    obtain ⟨i,hi⟩ := exists_chart x
    have hY := smooth_d i x hi U ho hx Y hy
    have hZ := smooth_d i x hi U ho hx Z hz
    have hin : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ⟪p.1,p.2⟫_ℝ) :=
      contDiff_fst.inner ℝ contDiff_snd
    have hs := smooth_scale.contMDiff.contMDiffAt.comp x
      ((forward i).contMDiffAt ((c i).open_source.mem_nhds hi))
    have hm := (hs.pow 2).mul
      (hin.contMDiff.contMDiffAt.comp x (hY.prodMk_space hZ))
    apply ContMDiffAt.contMDiffWithinAt
    apply hm.congr_of_eventuallyEq
    filter_upwards [(c i).open_source.mem_nhds hi] with y hy'
    exact DFunLike.congr_fun (DFunLike.congr_fun (g_eq i y hy') (Y y)) (Z y)

def baseWithVolume (density : PositiveDensity sphere)
    (vol : density.value = Geometry.volumeDensity roundMetric) : Base where
  M := sphere
  dim := rfl
  closed := closed
  action := act
  smooth := smooth
  c := chart
  cover := cover
  overlap := overlap
  reciprocal := reciprocal
  inverseDerivative := inv_change
  rotate := rotate
  metric := roundMetric
  round i x hx u v := DFunLike.congr_fun (DFunLike.congr_fun (g_eq i x hx) u) v
  density := density
  volume := vol

end IndexGeometry.GEO12.RotationSphere.Affine

namespace IndexGeometry.GEO12.RotationSphere

def roundBase : Base :=
  Affine.baseWithVolume (D01_02.Density.ofMetric Affine.roundMetric) rfl

theorem existsModel : Spec.existsModel := modelOfBase roundBase

end IndexGeometry.GEO12.RotationSphere
namespace IndexGeometry.GEO12.RotationSphere.Base
open Filter Set Topology
open scoped _root_.Manifold ContDiff InnerProductSpace

variable (B : Base)
def rotD (g : Circle) (x : B.M) : Tangent B.M x →L[ℝ] Tangent B.M (g • x) :=
  mfderiv B.M.model B.M.model (fun y : B.M => g • y) x

lemma d_rotate (i : Bool) (g : Circle) (x : B.M) (hx : x ∈ (B.c i).source)
    (v : Tangent B.M x) :
    (B.c i).d (g • x) (B.rotD g x v) =
      (if i then (↑(g⁻¹) : ℂ) else ↑g) * (B.c i).d x v := by
  let a : ℂ := if i then ↑(g⁻¹) else ↑g
  let l : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
  let r (y : B.M) := g • y
  have hr : ContMDiff B.M.model B.M.model ∞ r :=
    ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g
  have hc (y : B.M) (hy : y ∈ (B.c i).source) :
      MDifferentiableAt B.M.model 𝓘(ℝ,ℂ) (B.c i).toFun y :=
    ((B.c i).forward.contMDiffAt ((B.c i).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have e : (B.c i).toFun ∘ r =ᶠ[𝓝 x] l ∘ (B.c i).toFun := by
    filter_upwards [(B.c i).open_source.mem_nhds hx] with y hy using (B.rotate i g y hy).2
  have h := e.mfderiv_eq (I := B.M.model) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp x (hc _ (B.rotate i g x hx).1) (hr.mdifferentiableAt (by simp)),
    mfderiv_comp x l.differentiableAt.mdifferentiableAt (hc x hx),
    mfderiv_eq_fderiv, l.hasFDerivAt.fderiv] at h
  exact DFunLike.congr_fun h v

lemma metric_invariant (g : Circle) (x : B.M) (u v : Tangent B.M x) :
    B.metric.g (g • x) (B.rotD g x u) (B.rotD g x v) = B.metric.g x u v := by
  obtain ⟨i,hi⟩ : ∃ i, x ∈ (B.c i).source := by
    rcases B.cover x with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨hg,he⟩ := B.rotate i g x hi
  rw [B.round i _ hg, B.round i _ hi, he, B.d_rotate i g x hi, B.d_rotate i g x hi]
  have h : ‖if i then (↑(g⁻¹) : ℂ) else ↑g‖ = 1 := by cases i <;> simp
  simp only [scale, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← mul_add, norm_mul, h, one_mul]

lemma density_invariant (g : Circle) (x : B.M) (u : Frame B.M x) (v : Frame B.M (g • x))
    (h : ∀ j, v j = B.rotD g x (u j)) : B.density.value (g • x) v = B.density.value x u := by
  have e : Geometry.gram B.metric (g • x) v = Geometry.gram B.metric x u := by
    ext i j
    simp only [Geometry.gram, Matrix.of_apply, h, B.metric_invariant]
  rw [B.volume]
  unfold Geometry.volumeDensity
  rw [e]

end IndexGeometry.GEO12.RotationSphere.Base
