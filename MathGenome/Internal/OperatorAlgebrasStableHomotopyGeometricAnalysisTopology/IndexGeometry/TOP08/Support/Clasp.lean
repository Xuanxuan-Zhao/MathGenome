import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Clasp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ClaspThickening
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ClaspOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ClaspTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

noncomputable section
open IndexGeometry.TOP08.ClaspTubeSpec (projection)
open scoped ContDiff Topology
namespace IndexGeometry.TOP08.Clasp
open ClaspSpec Real
set_option maxHeartbeats 800000

theorem iterate (L : Level)
    (one : ∀ (A : Config L) (r : Request L), ∃ B, Nonempty (Step A B r))
    (A : Config L) (rs : List (Request L)) : ∃ B, Nonempty (Sequence A B rs) := by
  induction rs generalizing A with
  | nil => exact ⟨A, ⟨.nil A⟩⟩
  | cons r rs ih =>
    obtain ⟨B, ⟨h⟩⟩ := one A r
    obtain ⟨C, ⟨k⟩⟩ := ih B
    exact ⟨C, ⟨.cons h k⟩⟩

namespace Graph
variable {n : ℕ}
abbrev Block (n : ℕ) := Fin n → ℝ
abbrev Chart (n : ℕ) := Block n × Block n × ℝ

def ramp (t : ℝ) := t * (1 - smoothTransition (2*t-1)) + smoothTransition (2*t-1)
def clock (t : ℝ) := ramp t - ramp (-t) - t

theorem ramp_small {t : ℝ} (h : t ≤ 1/2) : ramp t = t := by
  simp [ramp, smoothTransition.zero_of_nonpos (show 2*t-1 ≤ 0 by linarith)]

theorem clock_end {t : ℝ} (h : 1 ≤ t) : clock t = 1 := by
  unfold clock
  rw [ramp_small (show -t ≤ 1/2 by linarith)]
  simp [ramp, smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith)]

theorem clock_neg (t : ℝ) : clock (-t) = -clock t := by
  unfold clock
  rw [neg_neg]
  ring

theorem clock_pos {t : ℝ} (h : 0 < t) : 0 < clock t := by
  unfold clock
  rw [ramp_small (show -t ≤ 1/2 by linarith)]
  have a := smoothTransition.nonneg (2*t-1)
  have b := smoothTransition.le_one (2*t-1)
  have c := mul_nonneg h.le (sub_nonneg.mpr b)
  unfold ramp
  by_cases e : smoothTransition (2*t-1) = 0
  · rw [e]; linarith
  · linarith [lt_of_le_of_ne a (Ne.symm e)]

theorem clock_eq (t : ℝ) : clock t = 0 ↔ t = 0 := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · have e := clock_pos (neg_pos.mpr h)
    rw [clock_neg] at e
    exact iff_of_false (by linarith) h.ne
  · simp [clock]
  · exact iff_of_false (clock_pos h).ne' h.ne'

def square (v : Block n) := ∑ i, v i ^ 2
def bump (v : Block n) := smoothTransition (2 - 2*square v)
def height (a t : ℝ) (v : Block n) := a * (1 - bump v * (1 + clock t))
def move (a t : ℝ) (v : Block n) : Chart n := (0,v,height a t v)
def fixed (u : Block n) : Chart n := (u,0,0)

theorem smooth (a : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Block n => move a z.1 z.2) := by
  unfold move height bump square clock ramp
  fun_prop

theorem outside (a t : ℝ) (v : Block n) (hv : 1 ≤ square v) :
    move a t v = (0,v,a) := by
  simp [move,height,bump,smoothTransition.zero_of_nonpos (show 2-2*square v ≤ 0 by linarith)]

theorem start (a t : ℝ) (v : Block n) (ht : t ≤ -1) :
    move a t v = (0,v,a) := by
  have e := clock_end (show 1 ≤ -t by linarith)
  rw [clock_neg] at e
  simp [move,height,show clock t = -1 by linarith]

theorem finish (a t : ℝ) (v : Block n) (ht : 1 ≤ t) :
    move a t v = move a 1 v := by
  simp [move,height,clock_end ht,clock_end (le_refl (1 : ℝ))]

theorem coincidence {a : ℝ} (ha : a ≠ 0) (t : ℝ) (u v : Block n) :
    fixed u = move a t v ↔ u = 0 ∧ v = 0 ∧ t = 0 := by
  simp only [fixed,move,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,h,e⟩
    subst v
    refine ⟨rfl,rfl,(clock_eq t).mp ?_⟩
    simpa [height,bump,square,show (2:ℝ) ≥ 1 by norm_num,
      smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num),ha,eq_comm] using e
  · rintro ⟨rfl,rfl,rfl⟩
    simp [height,bump,square,clock,smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]

theorem embedding (a t : ℝ) : Topology.IsEmbedding (move (n := n) a t) := by
  apply Function.LeftInverse.isEmbedding (f := fun z : Chart n => z.2.1)
  · intro v; rfl
  · fun_prop
  · exact (smooth a).continuous.comp (continuous_const.prodMk continuous_id)

theorem tangent (a t : ℝ) (v w : Block n) :
    fderiv ℝ (move a t) v w = (0,w,fderiv ℝ (height a t) v w) := by
  have dh : DifferentiableAt ℝ (height a t) v := by
    have h : ContDiff ℝ ∞ (height (n := n) a t) := by
      unfold height bump square clock ramp
      fun_prop
    exact h.differentiable (by simp) v
  unfold move
  rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by exact differentiableAt_id.prodMk dh),
    DifferentiableAt.fderiv_prodMk (by fun_prop) dh]
  simp

/-- The constant first block and vertical vector give an actual normal
frame modulo the graph tangent, even on the sloping part of the graph. -/
theorem full (a t : ℝ) (v : Block n) :
    Function.Bijective (fun p : Block n × Block n × ℝ =>
      fderiv ℝ (move a t) v p.1 + (p.2.1,0,p.2.2)) := by
  simp only [tangent,Prod.mk_add_mk,zero_add,add_zero]
  constructor
  · rintro ⟨x,u,s⟩ ⟨y,v,t⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    rw [add_left_cancel h]
  · rintro ⟨x,u,s⟩
    exact ⟨(u,x,s - fderiv ℝ (height a t) v u), by simp⟩

abbrev Domain (n : ℕ) := Block n × ℝ
abbrev Target (n : ℕ) := Chart n × ℝ
def movingTrack (a : ℝ) (p : Domain n) : Target n := (move a p.2 p.1,p.2)
def staticTrack (p : Domain n) : Target n := (fixed p.1,p.2)

open ContinuousLinearMap in
def movingLinear (a : ℝ) : Domain n →L[ℝ] Target n :=
  let x := fst ℝ (Block n) ℝ
  let t := snd ℝ (Block n) ℝ
  ((0 : Domain n →L[ℝ] Block n).prod (x.prod ((-a) • t))).prod t

open ContinuousLinearMap in
def staticLinear : Domain n →L[ℝ] Target n :=
  let x := fst ℝ (Block n) ℝ
  let t := snd ℝ (Block n) ℝ
  (x.prod 0).prod t

theorem moving_derivative (a : ℝ) :
    HasFDerivAt (movingTrack (n := n) a) (movingLinear a) 0 := by
  apply (movingLinear a).hasFDerivAt.congr_of_eventuallyEq
  have hs : Continuous (fun p : Domain n => square p.1) := by unfold square; fun_prop
  have h₁ : ∀ᶠ p : Domain n in 𝓝 0, square p.1 < 1/2 :=
    hs.continuousAt.eventually (gt_mem_nhds (by simp [square]))
  have h₂ : ∀ᶠ p : Domain n in 𝓝 0, p.2 ∈ Set.Ioo (-1/2 : ℝ) (1/2) :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp; norm_num))
  filter_upwards [h₁,h₂] with p hp ht
  change ((0,p.1,height a p.2 p.1),p.2) = ((0,p.1,-a * p.2),p.2)
  have hb : bump p.1 = 1 := smoothTransition.one_of_one_le (by linarith)
  unfold height clock
  rw [hb,ramp_small ht.2.le,ramp_small (show -p.2 ≤ 1/2 by linarith [ht.1])]
  ring_nf

theorem static_derivative :
    HasFDerivAt (staticTrack (n := n)) staticLinear 0 :=
  staticLinear.hasFDerivAt

theorem transverse {a : ℝ} (ha : a ≠ 0) :
    Function.Bijective (fun p : Domain n × Domain n =>
      fderiv ℝ staticTrack 0 p.1 + fderiv ℝ (movingTrack a) 0 p.2) := by
  rw [static_derivative.fderiv,(moving_derivative a).fderiv]
  change Function.Bijective (fun p : Domain n × Domain n =>
    ((p.1.1, (0 : Block n), (0 : ℝ)),p.1.2) + ((0,p.2.1,-a*p.2.2),p.2.2))
  simp only [Prod.mk_add_mk,zero_add,add_zero]
  constructor
  · rintro ⟨⟨u,s⟩,v,t⟩ ⟨⟨x,r⟩,y,q⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl,e⟩,f⟩ := h
    obtain rfl := mul_left_cancel₀ (neg_ne_zero.mpr ha) e
    rw [add_right_cancel f]
  · rintro ⟨⟨u,v,z⟩,t⟩
    exact ⟨((u,t-z/(-a)),v,z/(-a)), by simp; field_simp⟩

end Graph
end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec JointTopology.Homotopy HCover.Spec P202Specs.Topology
variable {L : Level}

theorem canonical (L : Level) : CoveringSpec.canonical L.base := by
  let := L.connected
  exact (Covering.manifold L.M.model L.M).2.2.2 L.base

theorem cover (L : Level) : IsCoveringMap (projection L) :=
  ((P202.Topology.coveringBridge _ _ _).mp (canonical L).2.1.1).1

/-- Start the moving centre at the second lift. To produce coefficient g
in the right-module pairing, it must arrive at g⁻¹ times the first. -/
theorem route (A : Config L) (r : Request L) :
    Nonempty (Path (A.lift r.second) (prepend r.label⁻¹ (A.lift r.first))) := by
  let : SimplyConnectedSpace (Total L.base) := (canonical L).1
  exact ⟨PathConnectedSpace.somePath _ _⟩

theorem liftMovie (A : Config L) (f : C(ℝ × Point L,L.M))
    (initial : ∀ p, f (0,p) = A.f p) :
    ∃ F : C(ℝ × Point L, Total L.base),
      (∀ z, projection L (F z) = f z) ∧ (∀ p, F (0,p) = A.lift p) ∧
      ∀ p, (∀ t, f (t,p) = A.f p) → ∀ t, F (t,p) = A.lift p := by
  let H : C((ℝ × Point L) × unitInterval,L.M) :=
    ⟨fun z => f (z.2.val * z.1.1,z.1.2), by fun_prop⟩
  let h : C(ℝ × Point L,Total L.base) :=
    ⟨fun z => A.lift z.2,A.continuous.comp continuous_snd⟩
  obtain ⟨G,⟨hg,hi⟩,_⟩ := HCover.homotopyLifting _ _ _ (projection L)
    (canonical L).2.1.1 H h (by
      intro z
      change (A.lift z.2).1 = f ((0 : ℝ)*z.1,z.2)
      rw [zero_mul,initial,A.covers])
  let F : C(ℝ × Point L, Total L.base) := ⟨fun z => G (z,1),by fun_prop⟩
  have hf (z) : projection L (F z) = f z := by
    change projection L (G (z,1)) = _
    rw [hg]
    change f ((1 : ℝ)*z.1,z.2) = _
    rw [one_mul]
  have hzero (p) : F (0,p) = A.lift p := by
    refine Eq.trans ((cover L).const_of_comp (g := fun t : unitInterval => G ((0,p),t))
      (by fun_prop) ?_ 1 0) (hi (0,p))
    intro t s
    rw [hg,hg]
    change f (t.val*0,p) = f (s.val*0,p)
    simp
  refine ⟨F,hf,hzero,?_⟩
  intro p hp t
  refine Eq.trans ((cover L).const_of_comp (g := fun s : ℝ => F (s,p))
    (by fun_prop) ?_ t 0) (hzero p)
  intro x y
  rw [hf,hf,hp,hp]

theorem label_of_route (A : Config L) (r : Request L)
    (γ : Path (A.lift r.second) (prepend r.label⁻¹ (A.lift r.first)))
    (F : C(ℝ × Point L,Total L.base)) (t : ℝ)
    (init : F (0,r.second) = A.lift r.second)
    (fixed : F (t,r.first) = A.lift r.first)
    (follows : ∀ u : unitInterval, projection L (F (u.val*t,r.second)) = projection L (γ u)) :
    F (t,r.first) = prepend r.label (F (t,r.second)) := by
  have e := (cover L).eq_of_comp_eq (g₁ := fun u : unitInterval => F (u.val*t,r.second))
    (by fun_prop) γ.continuous (funext follows) 0 (by simp [init])
  have h := congrFun e 1
  simp only [Set.Icc.coe_one,one_mul,γ.target] at h
  rw [fixed,h,← HCover.action.2.1,mul_inv_cancel,HCover.action.1]

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp.Graph
variable {n : ℕ}

def verticalReflection (n : ℕ) : Module.End ℝ (Target n) :=
  LinearMap.prodMap (LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap LinearMap.id (LinearMap.mulLeft ℝ (-1 : ℝ)))) LinearMap.id

theorem reflection_det (n : ℕ) : (verticalReflection n).det = -1 := by
  simp [verticalReflection,LinearMap.det_prodMap]

def ordered (a : ℝ) : (Domain n × Domain n) →ₗ[ℝ] Target n :=
  (fderiv ℝ staticTrack 0).toLinearMap.coprod (fderiv ℝ (movingTrack a) 0).toLinearMap

theorem reverse (a : ℝ) :
    ordered (-a) = (verticalReflection n).comp (ordered a) := by
  unfold ordered
  rw [static_derivative.fderiv,(moving_derivative a).fderiv,
    (moving_derivative (-a)).fderiv]
  apply LinearMap.ext
  rintro ⟨⟨u,s⟩,v,t⟩
  change ((u,0,0),s) + ((0,v,- -a*t),t) =
    ((u+0,0+v,(-1 : ℝ)*(0+ -a*t)),s+t)
  simp

theorem reverse_det (a : ℝ) (e : Target n ≃ₗ[ℝ] (Domain n × Domain n)) :
    ((ordered (-a)).comp e.toLinearMap).det =
      -((ordered a).comp e.toLinearMap).det := by
  rw [reverse,LinearMap.comp_assoc,LinearMap.det_comp,reflection_det,neg_one_mul]

end IndexGeometry.TOP08.Clasp.Graph

namespace IndexGeometry.TOP08.Clasp.Graph
variable {n : ℕ}

theorem prescribe (e : Target n ≃ₗ[ℝ] (Domain n × Domain n)) (positive : Bool)
    {a : ℝ} (ha : 0 < a) :
    ∃ b ∈ ({a,-a} : Set ℝ), let d := ((ordered b).comp e.toLinearMap).det
                            if positive then 0 < d else d < 0 := by
  have hb : Function.Bijective (ordered (n := n) a) := transverse ha.ne'
  have hn : ((ordered a).comp e.toLinearMap).det ≠ 0 :=
    (e.trans (LinearEquiv.ofBijective _ hb)).isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hn with h|h
  · cases positive
    · exact ⟨a,by simp,h⟩
    · exact ⟨-a,by simp,by simpa only [ite_true,reverse_det] using neg_pos.mpr h⟩
  · cases positive
    · exact ⟨-a,by simp,by simpa [reverse_det] using h⟩
    · exact ⟨a,by simp,h⟩

theorem clock_bound (t : ℝ) : clock t ≤ 1 := by
  rcases le_or_gt 1 t with h|h
  · exact (clock_end h).le
  by_cases ht : t < 0
  · have e := clock_pos (neg_pos.mpr ht)
    rw [clock_neg] at e
    linarith
  unfold clock
  rw [ramp_small (show -t ≤ 1/2 by linarith)]
  unfold ramp
  nlinarith [Real.smoothTransition.le_one (2*t-1)]

theorem height_bound (a t : ℝ) (v : Block n) : |height a t v| ≤ |a| := by
  have h := clock_bound (-t)
  rw [clock_neg] at h
  have lo : 0 ≤ bump v := Real.smoothTransition.nonneg _
  have hi : bump v ≤ 1 := Real.smoothTransition.le_one _
  unfold height
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith [clock_bound t]
  · nlinarith

/-- Carry an arbitrary incoming complement by an invertible shear which
takes the original graph tangent onto the new tangent. -/
def shear (a t : ℝ) (v : Block n) : Chart n ≃ₗ[ℝ] Chart n where
  toFun p := (p.1,p.2.1,p.2.2 + fderiv ℝ (height a t) v p.2.1)
  invFun p := (p.1,p.2.1,p.2.2 - fderiv ℝ (height a t) v p.2.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intros; simp; abel
  map_smul' := by intros; simp [mul_add]

theorem shear_tangent (a t : ℝ) (v w : Block n) :
    shear a t v (0,w,0) = fderiv ℝ (move a t) v w := by
  rw [tangent]
  simp [shear]

theorem carry (a t : ℝ) (v : Block n) (b : Domain n →ₗ[ℝ] Chart n)
    (hb : Function.Bijective (fun p : Block n × Domain n => (0,p.1,0) + b p.2)) :
    Function.Bijective (fun p : Block n × Domain n =>
      fderiv ℝ (move a t) v p.1 + shear a t v (b p.2)) := by
  simpa only [Function.comp_def,map_add,shear_tangent] using (shear a t v).bijective.comp hb

theorem shear_smooth (a : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Block n × Chart n => shear a z.1 z.2.1 z.2.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry
      (fun z : ℝ × Block n × Chart n => height (n := n) a z.1)) := by
    unfold Function.uncurry height bump square clock ramp
    fun_prop
  have hd := ContDiff.fderiv_apply (m := ∞) (n := ∞)
    (f := fun z : ℝ × Block n × Chart n => height (n := n) a z.1)
    (g := fun z => z.2.1) (k := fun z => z.2.2.2.1) hh (by fun_prop) (by fun_prop) (by simp)
  exact ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop)
    (ContDiff.add (by fun_prop) hd))

theorem shear_fixed (a t : ℝ) (v : Block n) (h : t ≤ -1 ∨ 1 < square v)
    (p : Chart n) : shear a t v p = p := by
  have e : height a t =ᶠ[𝓝 v] fun _ => a := by
    rcases h with h|h
    · exact Filter.Eventually.of_forall fun w =>
        congrArg (fun z : Chart n => z.2.2) (start a t w h)
    · have hs : Continuous (square (n := n)) := by unfold square; fun_prop
      filter_upwards [hs.continuousAt.eventually (lt_mem_nhds h)] with w hw
      exact congrArg (fun z : Chart n => z.2.2) (outside a t w (le_of_lt hw))
  simp [shear,e.fderiv_eq]

end IndexGeometry.TOP08.Clasp.Graph

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec JetSpec IndexGeometry.GEO12
open private static_velocity zero_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
open scoped Manifold
variable {L : Level}

def sheet (A : Config L) (i : Fin L.count) : PositionSpec.Stratum L.M :=
  ⟨L.S,L.closed.2,fun x => A.f (i,x),A.embedded i⟩

/-- Relative perturbation of one or more smooth arcs with fixed endpoint
segments. The family is retained for transporting the relative path class. -/
theorem avoid (A : Config L) {m : ℕ} (P : Fin m → Manifold)
    [∀ i, CompactSpace (P i)] (dim : ∀ i, (P i).dim = 1)
    (f : MapsAt P L.M false) (C : Fixed P false)
    (hf : Admissible f) (hc : Relative C)
    (reg : ∀ i x, (0,x) ∈ C i → Function.Injective (spatial f 0 i x))
    (inj : Set.InjOn (fun p : Σ i, P i => f p.1 (0,p.2)) {p | (0,p.2) ∈ C p.1}) :
    ∃ (H : ℝ → MapsAt P L.M false) (a : ℝ), H 0 = f ∧
      (∀ i, Continuous (fun p : ℝ × (P i).carrier => H p.1 i (0,p.2))) ∧
      (∀ b, Admissible (H b) ∧ Stationary C f (H b)) ∧
      (∀ i, Embedding (P i) L.M (fun x => H a i (0,x))) ∧
      Function.Injective (fun p : Σ i, P i => H a p.1 (0,p.2)) ∧
      ∀ i x, (0,x) ∉ C i → ∀ p, H a i (0,x) ≠ A.f p := by
  obtain ⟨H,h0,hs,hr,hg⟩ := MultiJet.perturbation m P L.M false f C hf hc 2 L.count (sheet A)
  obtain ⟨a,gen,sh⟩ := hg.exists
  have d := L.dim
  have l := L.large
  obtain ⟨emb,mono⟩ := MultiJet.embedding m P L.M (H a) C (hr a).1 gen
    (fun i => by rw [dim]; omega) (by
      intro i x hx
      rw [((hr a).2 i).2 0 zero_mem x hx |>.1]
      exact reg i x hx) (by
      intro p hp q hq e
      change H a p.1 (0,p.2) = H a q.1 (0,q.2) at e
      rw [((hr a).2 p.1).1 hp,((hr a).2 q.1).1 hq] at e
      exact inj hp hq e)
  refine ⟨H,a,h0,?_,hr,emb,mono,?_⟩
  · intro i
    exact (hs i).continuousOn.comp_continuous
      (f := fun p : ℝ × (P i).carrier => (p.1,(0 : Time false),p.2))
      (by fun_prop) (fun _ => ⟨Set.mem_univ _,zero_mem,Set.mem_univ _⟩)
  · rintro i x hx ⟨j,y⟩ hit
    let B : E L.S →ₗ[ℝ] E L.M := (mfderiv L.S.model L.M.model (fun z : L.S => A.f (j,z)) y).toLinearMap
    apply MultiJet.pair_obstruction (X := P i) (Y := L.S) (M := L.M)
      (spatial (H a) 0 i x)
      B (by rw [dim]; omega)
    intro w
    obtain ⟨u,v,z,h⟩ := sh i 0 zero_mem x hx j y hit w
    rw [static_velocity] at h
    let z₀ : E L.S := z
    refine ⟨v,-z₀,?_⟩
    rw [map_neg B z₀,sub_neg_eq_add]
    exact h

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.GEO12
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
variable {L : Level}

abbrev SourceT (L : Level) := TangentBundle L.S.model L.S
abbrev AmbientT (L : Level) := TangentBundle L.M.model L.M

/-- The spatial derivative varies continuously even when both the source
and the target tangent coordinates vary with the parameter. -/
theorem spatial_continuous (L : Level) (f : ℝ × L.S.carrier → L.M)
    (h : ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) L.M.model ∞ f) :
    Continuous (fun z : ℝ × SourceT L =>
      (⟨f (z.1,z.2.proj), mfderiv L.S.model L.M.model
        (fun x => f (z.1,x)) z.2.proj z.2.2⟩ : AmbientT L)) := by
  let k : ℝ × SourceT L → TangentBundle (𝓘(ℝ,ℝ).prod L.S.model) (ℝ × L.S.carrier) :=
    fun z => ⟨(z.1,z.2.proj),((0 : ℝ),z.2.2)⟩
  have hz : Continuous (fun t : ℝ => (⟨t,(0 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hk : Continuous k := by
    have hc : Continuous (equivTangentBundleProd 𝓘(ℝ,ℝ) ℝ L.S.model L.S).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous
    exact hc.comp ((hz.comp continuous_fst).prodMk continuous_snd)
  apply ((h.continuous_tangentMap (by simp)).comp hk).congr
  rintro ⟨t,⟨x,v⟩⟩
  have he := mfderiv_comp_apply x
    (h.mdifferentiable (by simp) (t,x))
    (show MDifferentiableAt L.S.model (𝓘(ℝ,ℝ).prod L.S.model)
      (fun y => (t,y)) x from mdifferentiableAt_const.prodMk mdifferentiableAt_id) v
  rw [mfderiv_prod_right] at he
  exact congrArg (fun w : Tangent L.M (f (t,x)) => (⟨f (t,x),w⟩ : AmbientT L)) he.symm

private theorem sumAt {X : Type} [TopologicalSpace X] {ι : Type} {x : X} {n : ℕ}
    {f : ι → X → Fin n → ℝ} (s : Finset ι) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s h

theorem continuous_split {X : Type} [TopologicalSpace X] (L : Level)
    (f : X → L.M) (d : ∀ x, Tangent L.M (f x)) (b : X → N L →ₗ[ℝ] V L)
    (hd : Continuous (fun x => (⟨f x,d x⟩ : AmbientT L)))
    (hb : ∀ v, Continuous (fun x => (⟨f x,b x v⟩ : AmbientT L)))
    (u : X → N L) (hu : Continuous u) :
    Continuous (fun x => (⟨f x,d x + @id (Tangent L.M (f x)) (b x (u x))⟩ : AmbientT L)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd' := (FiberBundle.continuousAt_totalSpace (V L) _).mp (hd.continuousAt (x := x))
  have hb' := fun v => ((FiberBundle.continuousAt_totalSpace (V L) _).mp
    ((hb v).continuousAt (x := x))).2
  apply (FiberBundle.continuousAt_totalSpace (V L) _).mpr
  refine ⟨hd'.1,?_⟩
  let e := Pi.basisFun ℝ (Fin (L.S.dim+1))
  have hh := hd'.2.add (sumAt Finset.univ (fun i _ =>
    ((continuous_apply i).comp hu).continuousAt.smul (hb' (e i))))
  apply hh.congr_of_eventuallyEq
  filter_upwards with y
  have he : ∑ i, u y i • e i = u y := by
    simpa [e] using e.sum_repr (u y)
  have he' := congrArg (b y) he
  simp only [map_sum,map_smul] at he'
  simp only [TangentBundle.trivializationAt_apply]
  let D : V L →L[ℝ] V L := fderivWithin ℝ
    (extChartAt L.M.model (f x) ∘ (extChartAt L.M.model (f y)).symm)
    (Set.range L.M.model) (extChartAt L.M.model (f y) (f y))
  change D (@id (V L) (d y) + b y (u y)) = D (@id (V L) (d y)) + ∑ i, u y i • D (b y (e i))
  rw [← he',map_add,map_sum]
  simp only [map_smul]

theorem collar_of_smooth (F : Movie L)
    (hs : ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) L.M.model ∞
      (fun z : ℝ × L.S.carrier => (F z.1).f (i,z.2)))
    (hb : ∀ i v, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) (L.M.model.prod 𝓘(ℝ,V L)) ∞
      (fun z : ℝ × L.S.carrier => (⟨(F z.1).f (i,z.2),(F z.1).frame (i,z.2) v⟩ :
        AmbientT L))) : Collar F := by
  intro i
  let p := fun z : ℝ × SourceT L × N L => (i,z.2.1.proj)
  exact continuous_split L (fun z => (F z.1).f (p z))
    (fun z => mfderiv L.S.model L.M.model (fun x => (F z.1).f (i,x)) z.2.1.proj z.2.1.2)
    (fun z => (F z.1).frame (p z))
    ((spatial_continuous L _ (hs i)).comp (continuous_fst.prodMk continuous_snd.fst))
    (fun v => (hb i v).continuous.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj _ _).comp continuous_snd.fst))) _ continuous_snd.snd

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.GEO12
open scoped Manifold ContDiff
variable {L : Level} {A B : Config L} {r : Request L} {rs : List (Request L)}
set_option maxHeartbeats 1000000

/-- The full tangent-first comparison at one slice, on actual vectors. -/
def comparison (S : Slice L) (i : Fin L.count) : C(SourceT L × N L, AmbientT L) where
  toFun z := ⟨S.f (i,z.1.proj),split L S.f S.frame (i,z.1.proj) (z.1.2,z.2)⟩
  continuous_toFun := by
    exact continuous_split L (fun z : SourceT L × N L => S.f (i,z.1.proj))
      (fun z => mfderiv L.S.model L.M.model (fun x => S.f (i,x)) z.1.proj z.1.2)
      (fun z => S.frame (i,z.1.proj))
      (((S.smooth i).1.continuous_tangentMap (by simp)).comp continuous_fst)
      (fun v => (S.framed i v).continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_fst))
      _ continuous_snd

/-- The collar joins the very two prescribed splittings. Throughout the
homotopy it is the comparison of a framed immersion. -/
def stepComparison (s : Step A B r) (i : Fin L.count) :
    ContinuousMap.HomotopyWith (comparison A.toSlice i) (comparison B.toSlice i)
      (fun g => ∃ S : Slice L, g = comparison S i) where
  toFun z := comparison (s.F z.1.val) i z.2
  continuous_toFun := (s.transport i).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left := by
    obtain ⟨δ,h,h0,_⟩ := s.ends
    intro x
    exact congrArg (fun S => comparison S i x) (h0 0 h.le)
  map_one_left := by
    obtain ⟨δ,h,_,h1⟩ := s.ends
    intro x
    exact congrArg (fun S => comparison S i x) (h1 1 (by linarith))
  prop' t := ⟨s.F t.val,rfl⟩

/-- The comparison on all added collars, in order. Its reverse attaches
the final framed boundary to the old core without changing the old data. -/
def comparisonHomotopy (s : Sequence A B rs) (i : Fin L.count) :
    ContinuousMap.HomotopyWith (comparison A.toSlice i) (comparison B.toSlice i)
      (fun g => ∃ S : Slice L, g = comparison S i) := by
  induction s with
  | nil A => exact .refl _ ⟨A.toSlice,rfl⟩
  | cons first _ ih => exact (stepComparison first i).trans ih

/-- The normal columns in each slice also complement the differential
of the entire track, whose final coordinate is time. -/
theorem track_full (s : Step A B r) (t : ℝ) (p : Point L) :
    let track := fun z : L.S.carrier × ℝ => ((s.F z.2).f (p.1,z.1),z.2)
    let D := mfderiv (L.S.model.prod 𝓘(ℝ,ℝ)) (L.M.model.prod 𝓘(ℝ,ℝ)) track (p.2,t)
    Function.Bijective (fun w : (Tangent L.S p.2 × ℝ) × N L =>
      @id (V L × ℝ) (D w.1) + ((s.F t).frame p w.2,0)) := by
  intro track D
  let f := fun z : L.S.carrier × ℝ => (s.F z.2).f (p.1,z.1)
  have smooth : ContMDiff (L.S.model.prod 𝓘(ℝ,ℝ)) L.M.model ∞ f :=
    (s.smooth p.1).comp (contMDiff_snd.prodMk contMDiff_fst)
  let vel : ℝ → V L := mfderiv 𝓘(ℝ,ℝ) L.M.model (fun u => (s.F u).f p) t
  let E : Tangent L.S p.2 × N L → V L := split L (s.F t).f (s.F t).frame p
  have full : Function.Bijective E := (s.F t).full p
  have formula (x : Tangent L.S p.2) (a : ℝ) (v : N L) :
      @id (V L × ℝ) (D (x,a)) + ((s.F t).frame p v,0) = (E (x,v) + vel a,a) := by
    have h := smooth.mdifferentiable (by simp) (p.2,t)
    unfold D track
    rw [mfderiv_prodMk h mdifferentiableAt_snd,mfderiv_snd]
    let w : TangentSpace (L.S.model.prod 𝓘(ℝ,ℝ)) (p.2,t) := (x,a)
    have e := mfderiv_prod_eq_add_apply (v := w) h
    refine Prod.ext ?_ (add_zero a)
    change @id (V L) (mfderiv (L.S.model.prod 𝓘(ℝ,ℝ)) L.M.model f (p.2,t) (x,a)) +
      (s.F t).frame p v = E (x,v) + vel a
    exact (congrArg (fun y : V L => y + (s.F t).frame p v) e).trans
      (add_right_comm (G := V L) _ (vel a) _)
  constructor
  · rintro ⟨⟨x,a⟩,v⟩ ⟨⟨y,b⟩,u⟩ h
    have eq := (formula x a v).symm.trans (h.trans (formula y b u))
    obtain ⟨k,rfl⟩ := Prod.mk.inj eq
    have e : (x,v) = (y,u) := full.1 (add_right_cancel k)
    cases e
    rfl
  · rintro ⟨w,a⟩
    obtain ⟨⟨x,v⟩,e⟩ := full.2 (w - vel a)
    refine ⟨((x,a),v),?_⟩
    refine (formula x a v).trans ?_
    rw [e,sub_add_cancel]

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
variable {L : Level}

theorem slice_ext {A B : Slice L} (hf : A.f = B.f)
    (hl : A.lift = B.lift) (hb : A.frame = B.frame) : A = B := by
  cases A
  cases B
  cases hf
  cases hl
  cases hb
  rfl

/-- Data on the level itself, before lifting to the cover. -/
structure Family (L : Level) where
  f : ℝ → Point L → L.M
  b : ℝ → Field L
  inside : ∀ t p, f t p ∈ L.M.model.interior L.M
  smooth : ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) L.M.model ∞
    (fun z : ℝ × L.S.carrier => f z.1 (i,z.2))
  framed : ∀ i v, ContMDiff (𝓘(ℝ,ℝ).prod L.S.model) (L.M.model.prod 𝓘(ℝ,V L)) ∞
    (fun z : ℝ × L.S.carrier => (⟨f z.1 (i,z.2),b z.1 (i,z.2) v⟩ : AmbientT L))
  full : ∀ t p, Function.Bijective (split L (f t) (b t) p)

namespace Family
variable (G : Family L)

theorem immersion (t : ℝ) (i : Fin L.count) :
    Immersion L.S L.M (fun x => G.f t (i,x)) := by
  refine ⟨(G.smooth i).comp (f := fun x => (t,x)) (contMDiff_const.prodMk contMDiff_id),?_⟩
  intro x u v he
  have eq : (u,(0 : N L)) = (v,(0 : N L)) := by
    apply (G.full t (i,x)).1
    exact congrArg (fun w : Tangent L.M (G.f t (i,x)) =>
      w + @id (Tangent L.M (G.f t (i,x))) (G.b t (i,x) 0)) he
  exact congrArg Prod.fst eq

def map : C(ℝ × Point L,L.M) where
  toFun z := G.f z.1 z.2
  continuous_toFun := by
    have h : Continuous (fun z : Fin L.count × (ℝ × L.S.carrier) =>
        G.f z.2.1 (z.1,z.2.2)) :=
      continuous_prod_of_discrete_left.mpr fun i => (G.smooth i).continuous
    exact h.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

/-- Away from a double time, compactness upgrades joint injectivity to
the endpoint embedding condition of the Spec. -/
theorem embedded (t : ℝ) (h : Function.Injective (G.f t)) (i : Fin L.count) :
    Embedding L.S L.M (fun x => G.f t (i,x)) := by
  let : CompactSpace L.S := L.closed.1
  have hi := G.immersion t i
  exact ⟨hi,(hi.1.continuous.isClosedEmbedding
    (fun x y e => congrArg Prod.snd (h e))).isEmbedding⟩

def movie (l : C(ℝ × Point L,Total L.base))
    (hl : ∀ z, projection L (l z) = G.map z) : Movie L := fun t =>
  { f := G.f t
    inside := G.inside t
    lift := fun p => l (t,p)
    covers := fun p => hl (t,p)
    continuous := l.continuous.comp (continuous_const.prodMk continuous_id)
    frame := G.b t
    full := G.full t
    smooth := G.immersion t
    framed := fun i v => (G.framed i v).comp (f := fun x => (t,x))
      (contMDiff_const.prodMk contMDiff_id) }

/-- Constancy on any connected time interval passes to the exact lifted
slice, with no change of deck marking. -/
theorem constant (l : C(ℝ × Point L,Total L.base))
    (hl : ∀ z, projection L (l z) = G.map z) {s : Set ℝ}
    (hs : IsPreconnected s) {u : ℝ} (hu : u ∈ s)
    (h : ∀ t ∈ s, G.f t = G.f u ∧ G.b t = G.b u) (t : ℝ) (ht : t ∈ s) :
    G.movie l hl t = G.movie l hl u := by
  apply slice_ext (h t ht).1 _ (h t ht).2
  funext p
  apply (cover L).constOn_of_comp (g := fun a => l (a,p)) hs
    (by fun_prop) _ ht hu
  intro a ha b hb
  rw [hl,hl]
  exact congrFun ((h a ha).1.trans (h b hb).1.symm) p

theorem assemble (A : Config L) (r : Request L)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (start : ∀ t ≤ δ, G.f t = A.f ∧ G.b t = A.frame)
    (finish : ∀ t ≥ 1-δ, G.f t = G.f 1 ∧ G.b t = G.b 1)
    (outside : ∀ t p, p ∉ r.patch → G.f t p = A.f p ∧ G.b t p = A.frame p)
    (double : ∀ t p q, p ≠ q → (G.f t p = G.f t q ↔ t = τ ∧
      ((p = r.first ∧ q = r.second) ∨ (p = r.second ∧ q = r.first))))
    (γ : Path (A.lift r.second) (prepend r.label⁻¹ (A.lift r.first)))
    (follows : ∀ u : unitInterval, G.f (u.val*τ) r.second = projection L (γ u))
    (sign : ∀ F : Movie L, (∀ t, (F t).f = G.f t) → Signed F r τ) :
    ∃ B, Nonempty (Step A B r) := by
  obtain ⟨l,hl,initial,fixed⟩ := liftMovie A G.map (congrFun (start 0 hδ.le).1)
  let F := G.movie l hl
  have inj : Function.Injective (G.f 1) := by
    intro p q h
    by_contra ne
    exact hτ.2.ne' (((double 1 p q ne).mp h).1)
  let B : Config L := ⟨F 1,inj,G.embedded 1 inj⟩
  have fix (p) (hp : p ∉ r.patch) := fixed p (fun t => (outside t p hp).1)
  refine ⟨B,⟨⟨F,G.smooth,G.framed,l.continuous,
    collar_of_smooth F G.smooth G.framed,?_,?_,τ,hτ,double,?_,sign F (fun _ => rfl)⟩⟩⟩
  · intro t p hp
    exact ⟨(outside t p hp).1,(outside t p hp).2,fix p hp t⟩
  · refine ⟨δ,hδ,?_,?_⟩
    · intro t ht
      have hzero : F 0 = A.toSlice :=
        slice_ext (start 0 hδ.le).1 (funext initial) (start 0 hδ.le).2
      refine Eq.trans (G.constant l hl (isPreconnected_Iic (a := δ))
        (u := 0) hδ.le ?_ t ht) hzero
      intro a ha
      exact ⟨(start a ha).1.trans (start 0 hδ.le).1.symm,
        (start a ha).2.trans (start 0 hδ.le).2.symm⟩
    · exact fun t ht => G.constant l hl (isPreconnected_Ici (a := 1-δ))
        (u := 1) (show 1-δ ≤ 1 by linarith) finish t ht
  · apply label_of_route A r γ l τ (initial _)
      (fix _ (fun h => r.stationary (subset_closure h)) τ)
    intro u
    exact (hl _).trans (follows u)

end Family
end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.TOP08.Clasp.Graph IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec
open scoped Manifold ContDiff Topology Classical
set_option maxHeartbeats 1600000
variable {L : Level} {A : Config L} {r : Request L}
open ClaspThickeningSpec (Box)
open ClaspTubeSpec (tubeD)
open ClaspOrientationSpec (orientationTest plane)

abbrev Coord := ClaspThickeningSpec.Block
abbrev Tube (A : Config L) (r : Request L) := ClaspTubeSpec.Data A r

namespace Tube
variable (T : Tube A r)

def scale (t : ℝ) := 4*t-2

def localMap (t : ℝ) (p : Point L) := T.e (move 1 (scale t) (T.v p))
def localFrame (t : ℝ) (p : Point L) : N L →ₗ[ℝ] V L :=
  (tubeD L T.e (move 1 (scale t) (T.v p))).comp
    ((shear 1 (scale t) (T.v p)).toLinearMap.comp (T.c p))

def f (t : ℝ) (p : Point L) := if p ∈ T.U then T.localMap t p else A.f p
def b (t : ℝ) (p : Point L) := if p ∈ T.U then T.localFrame t p else A.frame p

theorem bound (t : ℝ) (p : Point L) : |height 1 (scale t) (T.v p)| ≤ 1 := by
  simpa using height_bound 1 (scale t) (T.v p)

theorem unchanged (t : ℝ) (p : Point L) (h : scale t ≤ -1 ∨ 1 < square (T.v p)) :
    T.f t p = A.f p ∧ T.b t p = A.frame p := by
  have he : move 1 (scale t) (T.v p) = (0,T.v p,1) :=
    h.elim (start _ _ _) (fun e => outside _ _ _ e.le)
  by_cases hp : p ∈ T.U
  · simp only [f,b,ite_eq_left hp,localMap,localFrame,he,T.initial p hp,true_and]
    apply LinearMap.ext
    intro w
    exact (congrArg (tubeD L T.e (0,T.v p,1)) (shear_fixed 1 (scale t) (T.v p) h (T.c p w))).trans
      (LinearMap.congr_fun (T.normal p hp) w)
  · simp [f,b,hp]

theorem exterior (p : Point L) (hp : p ∉ T.U) :
    ∀ᶠ q in 𝓝 p, ∀ t, T.f t q = A.f q ∧ T.b t q = A.frame q := by
  filter_upwards [T.edge p hp] with q hq t
  by_cases h : q ∈ T.U
  · exact T.unchanged t q (.inr (hq h))
  · simp [f,b,h]

theorem inside (t : ℝ) (p : Point L) : T.f t p ∈ L.M.model.interior L.M := by
  unfold f
  split
  · exact T.interior p ‹_› _ (T.bound t p)
  · exact A.inside p

theorem terminal (t : ℝ) (ht : 3/4 ≤ t) : T.f t = T.f 1 ∧ T.b t = T.b 1 := by
  have h : 1 ≤ scale t := by unfold scale; linarith
  have h' : 1 ≤ scale 1 := by norm_num [scale]
  have eq : height (n := L.S.dim) 1 (scale t) = height 1 (scale 1) := by
    funext v
    simp [height,clock_end h,clock_end h']
  have es (v : Coord L) : shear 1 (scale t) v = shear 1 (scale 1) v := by
    ext x : 1
    simp [shear,eq]
  constructor
  · funext p
    simp [f,localMap,move,eq]
  · funext p
    simp [b,localFrame,es,move,eq]

theorem mixed {p q : Point L} (hp : p ∈ T.U) (hq : q ∉ T.U) (t : ℝ) :
    T.f t p = T.f t q ↔ p = r.second ∧ q = r.first ∧ t = 1/2 := by
  simp only [f,ite_eq_left hp,ite_eq_right hq,localMap,move,T.clear p hp q hq _ (T.bound t p)]
  refine and_congr_right fun he => and_congr_right fun _ => ?_
  rw [he,T.origin]
  have hb : bump (0 : Coord L) = 1 := by
    simp [bump,square,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]
  simp only [height,hb,one_mul,sub_eq_zero, left_eq_add,clock_eq,scale]
  constructor <;> intro h <;> linarith

theorem only_double (t : ℝ) (p q : Point L) (ne : p ≠ q) :
    T.f t p = T.f t q ↔ t = 1/2 ∧
      ((p = r.first ∧ q = r.second) ∨ (p = r.second ∧ q = r.first)) := by
  have out : r.first ∉ T.U := fun h => r.stationary (subset_closure (T.small h))
  constructor
  · intro h
    by_cases hp : p ∈ T.U
    · by_cases hq : q ∈ T.U
      · simp only [f,ite_eq_left hp,ite_eq_left hq] at h
        exact (ne (T.inj hp hq (T.separate p hp q hq _ _ (T.bound t p) (T.bound t q) h))).elim
      · obtain ⟨e,d,s⟩ := (T.mixed hp hq t).mp h
        exact ⟨s,.inr ⟨e,d⟩⟩
    · by_cases hq : q ∈ T.U
      · obtain ⟨e,d,s⟩ := (T.mixed hq hp t).mp h.symm
        exact ⟨s,.inl ⟨d,e⟩⟩
      · simp only [f,ite_eq_right hp,ite_eq_right hq] at h
        exact (ne (A.disjoint h)).elim
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ((T.mixed T.center out _).mpr ⟨rfl,rfl,rfl⟩).symm
    · exact (T.mixed T.center out _).mpr ⟨rfl,rfl,rfl⟩

theorem scale_smooth : ContDiff ℝ ∞ scale := by unfold scale; fun_prop

abbrev Param (L : Level) := ℝ × L.S.carrier
abbrev model (L : Level) := 𝓘(ℝ,ℝ).prod L.S.model

theorem graph_smooth (i : Fin L.count) :
    ContMDiff (model L) 𝓘(ℝ,Box L) ∞
      (fun z : Param L => move 1 (scale z.1) (T.v (i,z.2))) :=
  (Graph.smooth 1).contMDiff.comp
    ((scale_smooth.contMDiff.comp contMDiff_fst).prodMk_space ((T.coord i).comp contMDiff_snd))

theorem smooth_push {m h : Param L → Box L}
    (hm : ContMDiff (model L) 𝓘(ℝ,Box L) ∞ m) (hh : ContMDiff (model L) 𝓘(ℝ,Box L) ∞ h) :
    ContMDiff (model L) (L.M.model.prod 𝓘(ℝ,V L)) ∞
      (fun z : Param L => (⟨T.e (m z),tubeD L T.e (m z) (h z)⟩ : AmbientT L)) := by
  have k : ContMDiff (model L) (𝓘(ℝ,Box L).prod 𝓘(ℝ,Box L)) ∞
      (fun z => (⟨m z,h z⟩ : TangentBundle 𝓘(ℝ,Box L) (Box L))) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hm z,?_⟩
    simp only [trivializationAt_model_space_apply]
    exact hh z
  exact (T.smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp k

theorem local_framed (i : Fin L.count) (w : N L) :
    ContMDiff (model L) (L.M.model.prod 𝓘(ℝ,V L)) ∞
      (fun z : Param L => (⟨T.localMap z.1 (i,z.2),T.localFrame z.1 (i,z.2) w⟩ : AmbientT L)) := by
  have hs : ContMDiff (model L) 𝓘(ℝ,ℝ × Coord L × Box L) ∞
      (fun z : Param L => (scale z.1,T.v (i,z.2),T.c (i,z.2) w)) :=
    (scale_smooth.contMDiff.comp contMDiff_fst).prodMk_space
      (((T.coord i).comp contMDiff_snd).prodMk_space ((T.coeff i w).comp contMDiff_snd))
  have h := (shear_smooth (n := L.S.dim) 1).contMDiff.comp hs
  exact T.smooth_push (T.graph_smooth i) h

theorem germs (i : Fin L.count) (x : L.S) :
    (∀ᶠ y in 𝓝 x, ∀ t, T.f t (i,y) = T.localMap t (i,y) ∧
      T.b t (i,y) = T.localFrame t (i,y)) ∨
    (∀ᶠ y in 𝓝 x, ∀ t, T.f t (i,y) = A.f (i,y) ∧ T.b t (i,y) = A.frame (i,y)) := by
  have h : ContinuousAt (fun y : L.S => (i,y)) x := by fun_prop
  by_cases hp : (i,x) ∈ T.U
  · left
    filter_upwards [h.eventually (T.opened.eventually_mem hp)] with y hy t
    simp [f,b,hy]
  · exact .inr (h.eventually (T.exterior _ hp))

theorem joint (i : Fin L.count) :
    ContMDiff (model L) L.M.model ∞ (fun z : Param L => T.f z.1 (i,z.2)) := by
  intro z
  rcases T.germs i z.2 with h|h
  · apply ((T.smooth.comp (T.graph_smooth i)) z).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
    exact (hy y.1).1
  · have ha : ContMDiff (model L) L.M.model ∞ (fun z : Param L => A.f (i,z.2)) :=
      (A.smooth i).1.comp contMDiff_snd
    apply (ha z).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
    exact (hy y.1).1

theorem joint_frame (i : Fin L.count) (w : N L) :
    ContMDiff (model L) (L.M.model.prod 𝓘(ℝ,V L)) ∞
      (fun z : Param L => (⟨T.f z.1 (i,z.2),T.b z.1 (i,z.2) w⟩ : AmbientT L)) := by
  intro z
  rcases T.germs i z.2 with h|h
  · apply (T.local_framed i w z).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
    exact congrArg₂ (fun x (v : V L) => (⟨x,v⟩ : AmbientT L))
      (hy y.1).1 (LinearMap.congr_fun (hy y.1).2 w)
  · have ha : ContMDiff (model L) (L.M.model.prod 𝓘(ℝ,V L)) ∞
        (fun z : Param L => (⟨A.f (i,z.2),A.frame (i,z.2) w⟩ : AmbientT L)) :=
      (A.framed i w).comp contMDiff_snd
    apply (ha z).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually h] with y hy
    exact congrArg₂ (fun x (v : V L) => (⟨x,v⟩ : AmbientT L))
      (hy y.1).1 (LinearMap.congr_fun (hy y.1).2 w)

def spatialD (L : Level) (g : Point L → L.M) (p : Point L) :
    Tangent L.S p.2 →ₗ[ℝ] V L :=
  (mfderiv L.S.model L.M.model (fun x => g (p.1,x)) p.2).toLinearMap

theorem spatialD_congr (g h : Point L → L.M) (p : Point L)
    (he : ∀ᶠ x in 𝓝 p.2, g (p.1,x) = h (p.1,x)) :
    spatialD L g p = spatialD L h p := by
  have hd := Filter.EventuallyEq.mfderiv_eq (I := L.S.model) (I' := L.M.model)
    (f₁ := fun x => g (p.1,x)) (f := fun x => h (p.1,x)) he
  exact congrArg (fun d : Tangent L.S p.2 →L[ℝ] Tangent L.M (g p) =>
    @id (Tangent L.S p.2 →ₗ[ℝ] V L) d.toLinearMap) hd

def coordD (p : Point L) : Tangent L.S p.2 →ₗ[ℝ] Coord L :=
  (mfderiv L.S.model 𝓘(ℝ,Coord L) (fun x => T.v (p.1,x)) p.2).toLinearMap

theorem localD (t : ℝ) (p : Point L) (u : Tangent L.S p.2) :
    spatialD L (T.localMap t) p u =
      tubeD L T.e (move 1 (scale t) (T.v p)) (shear 1 (scale t) (T.v p) (0,T.coordD p u,0)) := by
  rw [shear_tangent]
  let v := fun x => T.v (p.1,x)
  let m := move (n := L.S.dim) 1 (scale t)
  have hm : ContDiff ℝ ∞ m :=
    (Graph.smooth 1).comp (f := fun x => (scale t,x)) (contDiff_const.prodMk contDiff_id)
  have hd := hm.contMDiff.mdifferentiable (by simp)
  have hv : MDifferentiable L.S.model 𝓘(ℝ,Coord L) v :=
    (T.coord p.1).mdifferentiable (by simp)
  have he := mfderiv_comp_apply p.2
    (T.smooth.mdifferentiable (by simp) ((m ∘ v) p.2))
    ((hd.comp hv) p.2) u
  rw [mfderiv_comp_apply _ (hd _) (hv _),mfderiv_eq_fderiv] at he
  exact he

def block (p : Point L) (w : Tangent L.S p.2 × N L) : Box L :=
  (0,T.coordD p w.1,0) + T.c p w.2

def changeFrame (t : ℝ) (p : Point L) : Box L → V L :=
  tubeD L T.e (move 1 (scale t) (T.v p)) ∘ shear 1 (scale t) (T.v p)

theorem changing (t : ℝ) (p : Point L) (hp : p ∈ T.U) : Function.Bijective (T.changeFrame t p) :=
  (T.regular p hp _ (T.bound t p)).comp (LinearEquiv.bijective _)

theorem factor (t : ℝ) (p : Point L) (hp : p ∈ T.U) :
    (@id ((Tangent L.S p.2 × N L) → V L) (split L (T.f t) (T.b t) p)) =
      T.changeFrame t p ∘ T.block p := by
  have h : ContinuousAt (fun x : L.S => (p.1,x)) p.2 := by fun_prop
  have hd := spatialD_congr (T.f t) (T.localMap t) p (by
    filter_upwards [h.eventually (T.opened.eventually_mem hp)] with x hx
    exact ite_eq_left hx)
  funext w
  change spatialD L (T.f t) p w.1 + T.b t p w.2 = _
  rw [hd,localD]
  simp only [b,ite_eq_left hp,localFrame,changeFrame,Function.comp_apply,block,
    map_add,LinearMap.comp_apply,LinearEquiv.coe_coe]

theorem full (t : ℝ) (p : Point L) :
    Function.Bijective (split L (T.f t) (T.b t) p) := by
  change Function.Bijective (@id ((Tangent L.S p.2 × N L) → V L) (split L (T.f t) (T.b t) p))
  by_cases hp : p ∈ T.U
  · rw [T.factor t p hp]
    apply (T.changing t p hp).comp
    apply ((T.changing 0 p hp).of_comp_iff' (T.block p)).mp
    rw [← T.factor 0 p hp]
    have hz (q) := T.unchanged 0 q (.inl (by norm_num [scale]))
    rw [show T.f 0 = A.f from funext fun q => (hz q).1,
        show T.b 0 = A.frame from funext fun q => (hz q).2]
    exact A.full p
  · have h : ContinuousAt (fun x : L.S => (p.1,x)) p.2 := by fun_prop
    have hd := spatialD_congr (T.f t) A.f p (by
      filter_upwards [h.eventually (T.exterior p hp)] with x hx
      exact (hx t).1)
    change Function.Bijective (fun w : Tangent L.S p.2 × N L =>
      spatialD L (T.f t) p w.1 + T.b t p w.2)
    rw [hd,((T.exterior p hp).self_of_nhds t).2]
    exact A.full p

def family : Family L :=
  ⟨T.f,T.b,T.inside,T.joint,T.joint_frame,T.full⟩


theorem height_zero (t : ℝ) : height 1 t (0 : Coord L) = - clock t := by
  have hb : bump (0 : Coord L) = 1 := by
    simp [bump,square,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]
  simp [height,hb]

def centerPath : Path (A.lift r.second) (prepend r.label⁻¹ (A.lift r.first)) where
  toFun u := T.axis (-clock (scale (u.val*(1/2))))
  continuous_toFun := by unfold scale clock ramp; fun_prop
  source' := by
    have h := clock_neg 2
    rw [clock_end (by norm_num : (1:ℝ) ≤ 2)] at h
    simp [scale,h,T.depart]
  target' := by
    norm_num [scale,clock,T.arrive]

theorem step (sgn : ∀ F : Movie L, (∀ t, (F t).f = T.f t) → Signed F r (1/2)) :
    ∃ B, Nonempty (Step A B r) := by
  apply T.family.assemble A r (δ := 1/4) (τ := 1/2) (by norm_num)
    (by constructor <;> norm_num) _ _ _ T.only_double T.centerPath _ sgn
  · intro t ht
    have h (p) := T.unchanged t p (.inl (by unfold scale; linarith))
    exact ⟨funext fun p => (h p).1,funext fun p => (h p).2⟩
  · intro t ht
    exact T.terminal t (by linarith)
  · intro t p hp
    exact (T.exterior p (fun h => hp (T.small h))).self_of_nhds t
  · intro u
    change T.f _ r.second = projection L (T.axis _)
    rw [T.axis_proj]
    simp [f,T.center,localMap,T.origin,move,height_zero]

theorem scale_mid : scale (1/2) = 0 := by norm_num [scale]

theorem stationary : r.first ∉ T.U :=
  fun h => r.stationary (subset_closure (T.small h))

theorem firstD :
    spatialD L (T.f (1/2)) r.first = spatialD L A.f r.first := by
  apply spatialD_congr
  have h : ContinuousAt (fun x : L.S => (r.first.1,x)) r.first.2 := by fun_prop
  filter_upwards [h.eventually (T.exterior r.first T.stationary)] with x hx
  exact (hx _).1

theorem flat : fderiv ℝ (height (n := L.S.dim) 1 0) 0 = 0 := by
  have he : height (n := L.S.dim) 1 0 =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have hs : Continuous (square (n := L.S.dim)) := by unfold square; fun_prop
    have ht : ∀ᶠ v : Coord L in 𝓝 0, square v < 1/2 :=
      hs.continuousAt.eventually (gt_mem_nhds (by simp [square]))
    filter_upwards [ht] with v hv
    have hb : bump v = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [height,hb,clock]
  rw [he.fderiv_eq]
  simp

theorem secondD (w : Tangent L.S r.second.2) :
    spatialD L (T.f (1/2)) r.second w =
      tubeD L T.e 0 (0,T.coordD r.second w,0) := by
  have h : ContinuousAt (fun x : L.S => (r.second.1,x)) r.second.2 := by fun_prop
  have hd := spatialD_congr (T.f (1/2)) (T.localMap (1/2)) r.second (by
    filter_upwards [h.eventually (T.opened.eventually_mem T.center)] with x hx
    exact ite_eq_left hx)
  rw [hd,T.localD,scale_mid,T.origin,shear_tangent,tangent,flat]
  have e : move 1 0 (0 : Coord L) = 0 := by simp [move,height_zero,clock]
  rw [e]
  rfl

def velocity (L : Level) (g : ℝ → Point L → L.M) (p : Point L) : V L :=
  mfderiv 𝓘(ℝ,ℝ) L.M.model (fun t => g t p) (1/2) (1 : ℝ)

theorem firstV : velocity L T.f r.first = 0 := by
  have h : (fun t => T.f t r.first) = fun _ : ℝ => A.f r.first :=
    funext fun t => (T.exterior r.first T.stationary).self_of_nhds t |>.1
  unfold velocity
  rw [h,mfderiv_const]
  rfl

def axisCurve (L : Level) (t : ℝ) : Box L := (0,0,-clock (scale t))

theorem axis_speed (L : Level) :
    HasDerivAt (axisCurve L) ((0,0,-4) : Box L) (1/2) := by
  have h : HasDerivAt (fun t => -scale t) (-4) (1/2) := by
    have hs := (((hasDerivAt_id' (1/2 : ℝ)).const_mul (4:ℝ)).sub_const 2).neg
    rw [mul_one] at hs
    exact hs
  apply ((hasDerivAt_const _ (0 : Coord L)).prodMk
    ((hasDerivAt_const _ (0 : Coord L)).prodMk h)).congr_of_eventuallyEq
  have hc : ∀ᶠ t in 𝓝 (1/2 : ℝ), scale t ∈ Set.Ioo (-1/2 : ℝ) (1/2) :=
    scale_smooth.continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by rw [scale_mid]; constructor <;> norm_num))
  filter_upwards [hc] with t ht
  unfold axisCurve clock
  rw [ramp_small ht.2.le,ramp_small (show -scale t ≤ 1/2 by linarith [ht.1])]
  ring_nf

theorem secondV : velocity L T.f r.second = tubeD L T.e 0 (0,0,-4) := by
  have eq : (fun t => T.f t r.second) = T.e ∘ axisCurve L := by
    funext t
    simp [f,T.center,localMap,T.origin,move,height_zero,axisCurve]
  have h0 : axisCurve L (1/2) = 0 := by unfold axisCurve; rw [scale_mid]; simp [clock]
  have hd := (axis_speed L).differentiableAt.mdifferentiableAt
  unfold velocity
  rw [eq]
  let u : TangentSpace 𝓘(ℝ,ℝ) (1/2 : ℝ) := (1 : ℝ)
  have he := mfderiv_comp_apply (1/2 : ℝ) (T.smooth.mdifferentiable (by simp) _) hd u
  rw [mfderiv_eq_fderiv] at he
  refine Eq.trans (b := tubeD L T.e (axisCurve L (1/2)) (deriv (axisCurve L) (1/2))) he ?_
  rw [h0,(axis_speed L).deriv]

include T in
/-- At the meeting time the two spatial derivatives and velocities are
exactly the ones used to choose the orientation of the tube. -/
theorem realize : ∃ B, Nonempty (Step A B r) := by
  apply T.step
  intro F hf
  let g := fun t => (F t).f
  change orientationTest r (g (1/2) r.first)
    (spatialD L (g (1/2)) r.first) (velocity L g r.first)
    (spatialD L (g (1/2)) r.second) (velocity L g r.second)
  have hm : spatialD L (T.f (1/2)) r.second =
      plane L T.e (fun x => T.v (r.second.1,x)) r.second.2 :=
    LinearMap.ext T.secondD
  rw [show g = T.f from funext hf,T.firstD,T.firstV,hm,T.secondV,
    ((T.exterior r.first T.stationary).self_of_nhds (1/2)).1]
  exact T.sign

end Tube

theorem realization_of_tubes
    (tube : ∀ (L : Level) (A : Config L) (r : Request L), Nonempty (Tube A r)) :
    ClaspSpec.realization := by
  intro L
  apply iterate L
  intro A r
  obtain ⟨T⟩ := tube L A r
  exact T.realize

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Filter Set
open scoped Topology Manifold ContDiff
variable {L : Level}
set_option maxHeartbeats 500000

abbrev upstairs (L : Level) : Set (Total L.base) := projection L ⁻¹' L.M.model.interior L.M

/-- Given a prescribed neighborhood (for instance, a single sheet of the
cover), take a convex interior region in the extended chart. -/
theorem sector (M : Manifold) (x : M) {U : Set M} (hu : U ∈ 𝓝 x) :
    let e := extChartAt M.model x
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (e x) r ∩ Set.range M.model,
      z ∈ e.target ∧ e.symm z ∈ U := by
  let e := extChartAt M.model x
  have hp : e.symm ⁻¹' U ∈ 𝓝[Set.range M.model] (e x) := by
    change U ∈ Filter.map e.symm (𝓝[Set.range M.model] (e x))
    rw [map_extChartAt_symm_nhdsWithin_range]
    exact hu
  exact Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin x) hp)

theorem interior_iff (M : Manifold) (x y : M)
    (hy : y ∈ (extChartAt M.model x).source) :
    y ∈ M.model.interior M ↔ extChartAt M.model x y ∈ interior (Set.range M.model) := by
  rw [extChartAt_source] at hy
  have h := M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) (show y ∈ (chartAt _ x).source from hy)
  refine h.trans ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
    fun h => (chartAt _ x).mem_interior_extend_target ((chartAt _ x).map_source hy) h⟩

theorem dense_interior (M : Manifold) : Dense (M.model.interior M) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨r,hr,h⟩ := sector M x hu
  let e := extChartAt M.model x
  have ha : e x ∈ closure (interior (Set.range M.model)) :=
    M.model.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x))
  obtain ⟨z,hz,hzi⟩ := mem_closure_iff_nhds.mp ha _ (Metric.ball_mem_nhds _ hr)
  obtain ⟨ht,hs⟩ := h z ⟨hz,interior_subset hzi⟩
  refine ⟨e.symm z,hs,(interior_iff M x _ (e.map_target ht)).mpr ?_⟩
  exact (e.right_inv ht).symm ▸ hzi

/-- A smooth projected path, with room at both ends for concatenation. -/
def Reach (L : Level) (a b : Total L.base) : Prop :=
  ∃ f : C(ℝ,Total L.base), ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ f) ∧
    (∀ t, f t ∈ upstairs L) ∧ (∀ t ≤ 0, f t = a) ∧ ∀ t ≥ 1, f t = b

theorem Reach.refl {a : Total L.base} (ha : a ∈ upstairs L) : Reach L a a :=
  ⟨ContinuousMap.const ℝ a,by change ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (fun _ : ℝ => projection L a); exact contMDiff_const,fun _ => ha,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Reach.trans {a b c : Total L.base} (h : Reach L a b) (k : Reach L b c) :
    Reach L a c := by
  obtain ⟨f,hf,fi,fa,fb⟩ := h
  obtain ⟨g,hg,gi,gb,gc⟩ := k
  let H := fun t : ℝ => if t ≤ 1/2 then f (3*t) else g (3*t-2)
  have left {x : ℝ} (hx : x < 2/3) : H =ᶠ[𝓝 x] fun t => f (3*t) := by
    filter_upwards [gt_mem_nhds hx] with t ht
    unfold H
    split
    · rfl
    · rw [gb _ (by linarith),fb _ (by linarith)]
  have right {x : ℝ} (hx : 1/2 < x) : H =ᶠ[𝓝 x] fun t => g (3*t-2) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact ite_eq_right (not_le.mpr ht)
  have hc : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t < 2/3
    · exact (show Continuous (fun t : ℝ => f (3*t)) by fun_prop).continuousAt.congr_of_eventuallyEq (left ht)
    · exact (show Continuous (fun t : ℝ => g (3*t-2)) by fun_prop).continuousAt.congr_of_eventuallyEq
        (right (by linarith))
  refine ⟨⟨H,hc⟩,?_,?_,?_,?_⟩
  · intro t
    by_cases ht : t < 2/3
    · have s : ContDiff ℝ ∞ (fun t : ℝ => 3*t) := by fun_prop
      exact ((hf.comp s.contMDiff) t).congr_of_eventuallyEq ((left ht).fun_comp (projection L))
    · have s : ContDiff ℝ ∞ (fun t : ℝ => 3*t-2) := by fun_prop
      exact ((hg.comp s.contMDiff) t).congr_of_eventuallyEq
        ((right (x := t) (by linarith)).fun_comp (projection L))
  · intro t
    change H t ∈ _
    unfold H
    split
    · exact fi _
    · exact gi _
  · intro t ht
    exact (left (x := t) (by linarith)).eq_of_nhds.trans (fa _ (by linarith))
  · intro t ht
    exact (right (x := t) (by linarith)).eq_of_nhds.trans (gc _ (by linarith))

theorem local_join (M : Manifold) (x : M) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∀ a ∈ W ∩ M.model.interior M, ∀ b ∈ W ∩ M.model.interior M,
      ∃ g : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) M.model ∞ g ∧ (∀ t, g t ∈ U ∩ M.model.interior M) ∧
        (∀ t ≤ 0, g t = a) ∧ ∀ t ≥ 1, g t = b := by
  obtain ⟨r,hr,h⟩ := sector M x hu
  let e := extChartAt M.model x
  let B := Metric.ball (e x) r
  have hn : e ⁻¹' B ∈ 𝓝 x := (continuousAt_extChartAt x).preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr)
  refine ⟨e.source ∩ e ⁻¹' B,inter_mem (extChartAt_source_mem_nhds x) hn,?_⟩
  rintro a ⟨⟨ha,ha'⟩,hai⟩ b ⟨⟨hb,hb'⟩,hbi⟩
  let D := B ∩ interior (Set.range M.model)
  have hd : Convex ℝ D := (convex_ball _ _).inter M.model.convex_range.interior
  have hda : e a ∈ D := ⟨ha',(interior_iff _ x a ha).mp hai⟩
  have hdb : e b ∈ D := ⟨hb',(interior_iff _ x b hb).mp hbi⟩
  let g := fun t : ℝ => (1-Real.smoothTransition t) • e a + Real.smoothTransition t • e b
  have hg (t) : g t ∈ D :=
    hd hda hdb (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (sub_add_cancel _ _)
  have ht (t) := h (g t) ⟨(hg t).1,interior_subset (hg t).2⟩
  have smooth : ContDiff ℝ ∞ g := by unfold g; fun_prop
  refine ⟨e.symm ∘ g,(contMDiffOn_extChartAt_symm x).comp_contMDiff smooth.contMDiff
    (fun t => (ht t).1),?_,?_,?_⟩
  · intro t
    refine ⟨(ht t).2,(interior_iff M x _ (e.map_target (ht t).1)).mpr ?_⟩
    change e (e.symm (g t)) ∈ _
    rw [e.right_inv (ht t).1]
    exact (hg t).2
  · intro t ht
    simp [g,Real.smoothTransition.zero_of_nonpos ht,e.left_inv ha]
  · intro t ht
    simp [g,Real.smoothTransition.one_of_one_le ht,e.left_inv hb]

theorem local_reach (L : Level) (p : Total L.base) :
    ∃ W ∈ 𝓝 p, ∀ a ∈ W ∩ upstairs L, ∀ b ∈ W ∩ upstairs L, Reach L a b := by
  obtain ⟨d,hp,hd⟩ := (cover L).isLocalHomeomorph p
  obtain ⟨U,hu,H⟩ := local_join L.M (d p) (d.open_target.mem_nhds (d.map_source hp))
  refine ⟨d.source ∩ d ⁻¹' U,inter_mem (d.open_source.mem_nhds hp)
    ((d.continuousAt hp).preimage_mem_nhds hu),?_⟩
  rintro a ⟨⟨ha,ha'⟩,hai⟩ b ⟨⟨hb,hb'⟩,hbi⟩
  change projection L a ∈ L.M.model.interior L.M at hai
  change projection L b ∈ L.M.model.interior L.M at hbi
  rw [hd] at hai hbi
  obtain ⟨g,hg,hU,h0,h1⟩ := H _ ⟨ha',hai⟩ _ ⟨hb',hbi⟩
  let f : C(ℝ,Total L.base) :=
    ⟨d.symm ∘ g,d.continuousOn_symm.comp_continuous hg.continuous fun t => (hU t).1⟩
  have he : projection L ∘ f = g := by
    rw [hd]
    exact funext fun t => d.right_inv (hU t).1
  refine ⟨f,he.symm ▸ hg,?_,?_,?_⟩
  · intro t
    change (projection L ∘ f) t ∈ L.M.model.interior L.M
    rw [he]
    exact (hU t).2
  · intro t ht
    exact (congrArg d.symm (h0 t ht)).trans (d.left_inv ha)
  · intro t ht
    exact (congrArg d.symm (h1 t ht)).trans (d.left_inv hb)

/-- The closure of the set reachable through the lifted interior is
open, even at boundary points. Intersecting with the interior recovers
exactly the reachable set. -/
theorem reach {a b : Total L.base} (ha : a ∈ upstairs L) (hb : b ∈ upstairs L) :
    Reach L a b := by
  let : SimplyConnectedSpace (Total L.base) := (canonical L).1
  have dense : Dense (upstairs L) := (dense_interior L.M).preimage (cover L).isOpenMap
  let R : Set (Total L.base) := {q | Reach L a q}
  have near (p : Total L.base) (hp : p ∈ closure R) :
      ∃ W ∈ 𝓝 p, W ∩ upstairs L ⊆ R := by
    obtain ⟨W,hw,h⟩ := local_reach L p
    obtain ⟨x,hx,hax⟩ := mem_closure_iff_nhds.mp hp W hw
    have hi : x ∈ upstairs L := by
      obtain ⟨f,_,hf,_,h1⟩ := (show Reach L a x from hax)
      exact h1 1 le_rfl ▸ hf 1
    exact ⟨W,hw,fun y hy => Reach.trans hax (h x ⟨hx,hi⟩ y hy)⟩
  have ho : IsOpen (closure R) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨W,hw,h⟩ := near x hx
    refine mem_of_superset (interior_mem_nhds.mpr hw) ?_
    intro y hy
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨z,⟨hz,hz'⟩,hd⟩ := mem_closure_iff_nhds.mp (dense y) _
      (inter_mem hu (mem_interior_iff_mem_nhds.mp hy))
    exact ⟨z,hz,h ⟨hz',hd⟩⟩
  have H : IsClopen (closure R) := ⟨isClosed_closure,ho⟩
  have he := H.eq_univ ⟨a,subset_closure (show a ∈ R from Reach.refl ha)⟩
  obtain ⟨W,hw,h⟩ := near b (by rw [he]; trivial)
  exact h ⟨mem_of_mem_nhds hw,hb⟩

theorem smooth_route (A : Config L) (r : Request L) :
    Reach L (A.lift r.second) (prepend r.label⁻¹ (A.lift r.first)) := by
  apply reach
  · change (A.lift r.second).1 ∈ L.M.model.interior L.M
    rw [A.covers]
    exact A.inside _
  · change (A.lift r.first).1 ∈ L.M.model.interior L.M
    rw [A.covers]
    exact A.inside _

/-- A smooth time function equal to t near zero and zero past 1/6. -/
def trim (t : ℝ) := t * (1-Real.smoothTransition (12*t-1))

theorem trim_initial {t : ℝ} (ht : t ≤ 1/12) : trim t = t := by
  simp [trim, Real.smoothTransition.zero_of_nonpos (show 12*t-1 ≤ 0 by linarith)]

theorem trim_stop {t : ℝ} (ht : 1/6 ≤ t) : trim t = 0 := by
  simp [trim, Real.smoothTransition.one_of_one_le (show 1 ≤ 12*t-1 by linarith)]

/-- Leave both normal germs undisturbed. Only their projections need to
be smooth, since the cover carries no chosen smooth atlas here. -/
theorem prescribed_ends (a b : Total L.base)
    (ha : a ∈ upstairs L) (hb : b ∈ upstairs L)
    (u v : ℝ → L.M)
    (hu : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ u) (hv : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ v)
    (ui : ∀ t, u t ∈ L.M.model.interior L.M) (vi : ∀ t, v t ∈ L.M.model.interior L.M)
    (u0 : projection L a = u 0) (v0 : projection L b = v 0) :
    ∃ F : C(ℝ,Total L.base), F 0 = a ∧ F 1 = b ∧
      ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ F) ∧ (∀ t, F t ∈ upstairs L) ∧
      (∀ t ≤ (1:ℝ)/12, projection L (F t) = u t) ∧
      (∀ t ≥ (11:ℝ)/12, projection L (F t) = v (1-t)) := by
  obtain ⟨p,p0,pp⟩ := ((cover L).existsUnique_continuousMap_lifts
    (⟨u,hu.continuous⟩ : C(ℝ,L.M)) 0 a u0).exists
  obtain ⟨q,q0,pq⟩ := ((cover L).existsUnique_continuousMap_lifts
    (⟨v,hv.continuous⟩ : C(ℝ,L.M)) 0 b v0).exists
  have hp (t) : projection L (p t) = u t := congrFun pp t
  have hq (t) : projection L (q t) = v t := congrFun pq t
  obtain ⟨g,hg,gi,hga,hgb⟩ := reach ha hb
  let f := fun t : ℝ => if t ≤ 1/4 then p (trim t)
    else if 3/4 ≤ t then q (trim (1-t)) else g (3*t-1)
  have left {x : ℝ} (hx : x < 1/3) : f =ᶠ[𝓝 x] fun t => p (trim t) := by
    filter_upwards [gt_mem_nhds hx] with t ht
    unfold f
    split
    · rfl
    · rw [ite_eq_right (by linarith : ¬ (3:ℝ)/4 ≤ t),hga _ (by linarith),
        trim_stop (by linarith),p0]
  have right {x : ℝ} (hx : 2/3 < x) : f =ᶠ[𝓝 x] fun t => q (trim (1-t)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    unfold f
    rw [ite_eq_right (by linarith : ¬ t ≤ 1/4)]
    split
    · rfl
    · rw [hgb _ (by linarith),trim_stop (by linarith),q0]
  have mid {x : ℝ} (h : 1/4 < x) (k : x < 3/4) : f =ᶠ[𝓝 x] fun t => g (3*t-1) := by
    filter_upwards [lt_mem_nhds h,gt_mem_nhds k] with t ht kt
    simp only [f,ite_eq_right (not_le.mpr ht),ite_eq_right (not_le.mpr kt)]
  have ht : ContDiff ℝ ∞ trim := by unfold trim; fun_prop
  have ht' : ContDiff ℝ ∞ (fun t : ℝ => trim (1-t)) := ht.comp (by fun_prop)
  have hm : ContDiff ℝ ∞ (fun t : ℝ => 3*t-1) := by fun_prop
  have loc (t) : ContinuousAt f t ∧ ContMDiffAt 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ f) t := by
    by_cases h : t < 1/3
    · have e := left h
      refine ⟨(p.continuous.comp ht.continuous).continuousAt.congr_of_eventuallyEq e,
        ((hu.comp ht.contMDiff) t).congr_of_eventuallyEq ?_⟩
      filter_upwards [e] with s hs
      exact (congrArg (projection L) hs).trans (hp _)
    by_cases k : 2/3 < t
    · have e := right k
      refine ⟨(q.continuous.comp ht'.continuous).continuousAt.congr_of_eventuallyEq e,
        ((hv.comp ht'.contMDiff) t).congr_of_eventuallyEq ?_⟩
      filter_upwards [e] with s hs
      exact (congrArg (projection L) hs).trans (hq _)
    have e := mid (x := t) (by linarith) (by linarith)
    exact ⟨(g.continuous.comp hm.continuous).continuousAt.congr_of_eventuallyEq e,
      ((hg.comp hm.contMDiff) t).congr_of_eventuallyEq (e.fun_comp (projection L))⟩
  refine ⟨⟨f,continuous_iff_continuousAt.mpr fun t => (loc t).1⟩,?_,?_,
    fun t => (loc t).2,?_,?_,?_⟩
  · change f 0 = a
    rw [(left (x := 0) (by norm_num)).eq_of_nhds,trim_initial (by norm_num),p0]
  · change f 1 = b
    rw [(right (x := 1) (by norm_num)).eq_of_nhds,sub_self,trim_initial (by norm_num),q0]
  · intro t
    change projection L (f t) ∈ L.M.model.interior L.M
    unfold f
    split
    · rw [hp]; apply ui
    split
    · rw [hq]; apply vi
    · exact gi _
  · intro t h
    change projection L (f t) = u t
    rw [(left (x := t) (by linarith)).eq_of_nhds,trim_initial h,hp]
  · intro t h
    change projection L (f t) = v (1-t)
    rw [(right (x := t) (by linarith)).eq_of_nhds,trim_initial (by linarith),hq]

open JetSpec

/-- Embed an interior curve relative to its already embedded end segments.
In addition to avoiding the sheets, keep the very same lift on both
segments, even when they belong to different local sheets of the cover. -/
theorem embedded_curve (A : Config L) (P : Manifold) [CompactSpace P] (dim : P.dim = 1)
    (F : C(P,Total L.base)) (C : Set P)
    (smooth : Smooth P L.M (projection L ∘ F))
    (inside : ∀ x, F x ∈ upstairs L)
    (closed : IsClosed C) (ends : P.model.boundary P ⊆ C)
    (regular : ∀ x ∈ C, Function.Injective (mfderiv P.model L.M.model (projection L ∘ F) x))
    (inj : Set.InjOn (projection L ∘ F) C) :
    ∃ G : C(P,Total L.base), Embedding P L.M (projection L ∘ G) ∧
      EqOn G F C ∧ (∀ x, G x ∈ upstairs L) ∧
      ∀ x ∉ C, ∀ p, projection L (G x) ≠ A.f p := by
  let Q : Fin 1 → Manifold := fun _ => P
  let f : MapsAt Q L.M false := fun _ z => projection L (F z.2)
  let D : Fixed Q false := fun _ => Prod.snd ⁻¹' C
  have hf : Admissible f := fun _ =>
    ⟨(smooth.comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨smooth,inside⟩⟩
  have cube0 : cube false = univ := by
    ext t
    simp only [cube,mem_Icc,mem_univ,iff_true]
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hd : Relative D := by
    intro i
    refine ⟨closed.preimage continuous_snd,?_⟩
    intro t ht x hx
    rw [cube0,frontier_univ] at hx
    exact ends (hx.resolve_right (by simp))
  have hi : Set.InjOn (fun p : Σ i, Q i => f p.1 (0,p.2)) {p | (0,p.2) ∈ D p.1} := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    obtain rfl := Subsingleton.elim i j
    exact congrArg (fun z : P => (⟨i,z⟩ : Σ i, Q i)) (inj hx hy he)
  let : ∀ i, CompactSpace (Q i) := fun _ => inferInstanceAs (CompactSpace P)
  obtain ⟨H,a,h0,hc,hr,he,_,ha⟩ := avoid A Q (fun _ => dim) f D hf hd
    (fun _ x hx => regular x hx) hi
  let K : C(P.carrier × unitInterval,L.M) := ⟨fun z => H (z.2.val*a) 0 (0,z.1),
    (hc 0).comp (f := fun z : P.carrier × unitInterval => (z.2.val*a,z.1)) (by fun_prop)⟩
  have rel (x) (hx : x ∈ C) (t : unitInterval) : K (x,t) = projection L (F x) :=
    ((hr (t.val*a)).2 0).1 (show (0,x) ∈ D 0 from hx)
  obtain ⟨Y,⟨proj,init⟩,_⟩ := JointTopology.Homotopy.HCover.homotopyLifting
    _ _ _ (projection L) (canonical L).2.1.1 K F (by
      intro x
      change projection L (F x) = H ((0 : ℝ)*a) 0 (0,x)
      rw [zero_mul,h0])
  let G : C(P,Total L.base) := ⟨fun x => Y (x,1),by fun_prop⟩
  have hG : projection L ∘ G = fun x => H a 0 (0,x) := by
    funext x
    change projection L (Y (x,1)) = _
    rw [proj]
    change H ((1 : ℝ)*a) 0 (0,x) = _
    rw [one_mul]
  refine ⟨G,hG.symm ▸ he 0,?_,?_,?_⟩
  · intro x hx
    refine Eq.trans ((cover L).const_of_comp (g := fun t : unitInterval => Y (x,t))
      (by fun_prop) ?_ 1 0) (init x)
    intro t s
    rw [proj,proj,rel x hx,rel x hx]
  · intro x
    change (projection L ∘ G) x ∈ L.M.model.interior L.M
    rw [hG]
    exact ((hr a).1 0).2 0 (by simp [cube0]) |>.2 x
  · intro x hx p
    rw [show projection L (G x) = H a 0 (0,x) from congrFun hG x]
    exact ha 0 x hx p

end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open IndexGeometry.GEO12 Filter Set
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1000000

namespace Segment
open SmoothManifolds.TransverseHomotopyData SmoothManifolds.TransverseHomotopy
open IndexGeometry.TOP05.Collars

/-- The compact interval with the two affine half-line charts. -/
abbrev I : Manifold := fromAtlas (lastModel 0) (lastModel_val 0)
  intervalAtlas intervalAtlas_isContDiffAtlas

instance : CompactSpace I := inferInstanceAs (CompactSpace unitInterval)

def time (x : I) : ℝ := (show unitInterval from x).val

theorem charts (x : I) :
    (∀ y, extChartAt I.model x y = (fun _ => time y)) ∨
    (∀ y, extChartAt I.model x y = (fun _ => 1 - time y)) := by
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace I.dim I.kind) x
  have hc : c ∈ intervalAtlas := chart_mem_atlas (SmoothManifolds.ModelData.ModelSpace I.dim I.kind) x
  have h : c = intervalLeftChart ∨ c = intervalRightChart := hc
  change (∀ y : I, (c y).val = _) ∨ (∀ y : I, (c y).val = _)
  rcases h with h | h
  · left; rw [h]; intro; rfl
  · right; rw [h]; intro; rfl

theorem smooth : ContMDiff I.model 𝓘(ℝ,ℝ) ∞ time := by
  intro x
  have h : ContMDiffAt I.model 𝓘(ℝ,SmoothManifolds.ModelData.Euclidean I.dim) ∞ (extChartAt I.model x) x :=
    contMDiffAt_extChartAt
  rcases charts x with h' | h'
  · have e : time = (fun v : SmoothManifolds.ModelData.Euclidean I.dim => v (0 : Fin 1)) ∘ extChartAt I.model x := by
      funext y; rw [Function.comp_apply,h']
    rw [e]
    exact (show ContDiff ℝ ∞ (fun v : SmoothManifolds.ModelData.Euclidean I.dim => v (0 : Fin 1)) by fun_prop).contMDiff.contMDiffAt.comp x h
  · have e : time = (fun v : SmoothManifolds.ModelData.Euclidean I.dim => 1 - v (0 : Fin 1)) ∘ extChartAt I.model x := by
      funext y; rw [Function.comp_apply,h']; exact (sub_sub_cancel _ _).symm
    rw [e]
    exact (show ContDiff ℝ ∞ (fun v : SmoothManifolds.ModelData.Euclidean I.dim => 1 - v (0 : Fin 1)) by fun_prop).contMDiff.contMDiffAt.comp x h

theorem regular (x : I) : Function.Injective (mfderiv I.model 𝓘(ℝ,ℝ) time x) := by
  obtain ⟨g,hg,e⟩ : ∃ g : ℝ → SmoothManifolds.ModelData.Euclidean I.dim, ContDiff ℝ ∞ g ∧
      g ∘ time = extChartAt I.model x := by
    rcases charts x with h | h
    · exact ⟨fun t _ => t,by fun_prop,funext fun y => (h y).symm⟩
    · exact ⟨fun t _ => 1-t,by fun_prop,funext fun y => (h y).symm⟩
  intro a b hab
  have eq (v : Tangent I x) := mfderiv_comp_apply x
    (hg.contMDiff.mdifferentiable (by simp) (time x))
    (smooth.mdifferentiable (by simp) x) v
  have h := (eq a).trans ((congrArg _ hab).trans (eq b).symm)
  rw [e,mfderiv_extChartAt_self] at h
  exact h

theorem ends (x : I) (hx : x ∈ I.model.boundary I) : time x = 0 ∨ time x = 1 := by
  by_contra! bad
  have h : 0 < time x ∧ time x < 1 :=
    ⟨lt_of_le_of_ne (show unitInterval from x).property.1 (Ne.symm bad.1),
      lt_of_le_of_ne (show unitInterval from x).property.2 bad.2⟩
  apply ((I.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp ?_) hx
  change extChartAt I.model x x ∈ interior (range I.model)
  have pos : 0 < extChartAt I.model x x (0 : Fin 1) := by
    rcases charts x with e | e
    · rw [e]; exact h.1
    · rw [e]; exact sub_pos.mpr h.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [((continuous_apply (A := fun _ : Fin I.dim => ℝ) (0 : Fin 1)).continuousAt
    (x := extChartAt I.model x x)).eventually (Ioi_mem_nhds pos)] with y hy
  exact ⟨⟨y,le_of_lt hy⟩,rfl⟩

end Segment
end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Filter Set
open scoped Topology Manifold ContDiff
variable {L : Level}
set_option maxHeartbeats 1000000
namespace Segment

/-- A left coordinate along a short normal line detects its time and
is constant on the nearby part of the configuration. -/
def NormalEnd (A : Config L) (f : ℝ → L.M) (a : ℝ) :=
  ∃ h : L.M → ℝ, (∀ᶠ y in 𝓝 (f a), MDifferentiableAt L.M.model 𝓘(ℝ,ℝ) h y) ∧
    (∀ᶠ t in 𝓝 a, h (f t) = t) ∧
    (∀ᶠ y in 𝓝 (f a), y ∈ range A.f → h y = a)

def Good (A : Config L) (f : ℝ → L.M) (t : ℝ) :=
  Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model f t) ∧
  (f t ∈ range A.f → t ∈ ({0,1} : Set ℝ))

theorem near_end {A : Config L} {f : ℝ → L.M} {a : ℝ}
    (hf : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ f)
    (ha : a ∈ ({0,1} : Set ℝ)) (hn : NormalEnd A f a) :
    (∃ U ∈ 𝓝 a, InjOn f U) ∧ ∀ᶠ t in 𝓝 a, Good A f t := by
  obtain ⟨h,hs,he,hc⟩ := hn
  refine ⟨⟨{t | h (f t) = t},he,?_⟩,?_⟩
  · intro x hx y hy e
    exact Eq.trans (Eq.symm hx) ((congrArg h e).trans hy)
  · have hd := hs
    filter_upwards [hf.continuous.continuousAt.eventually hc,
      hf.continuous.continuousAt.eventually hd,eventually_eventually_nhds.mpr he] with t ht hs' he'
    refine ⟨?_,fun hit => (he'.self_of_nhds.symm.trans (ht hit)).symm ▸ ha⟩
    intro u v huv
    have E : h ∘ f =ᶠ[𝓝 t] id := he'
    have eq (w : TangentSpace 𝓘(ℝ,ℝ) t) := mfderiv_comp_apply t
      hs' (hf.mdifferentiable (by simp) t) w
    have H := (eq u).trans ((congrArg _ huv).trans (eq v).symm)
    rw [E.mfderiv_eq,mfderiv_id] at H
    exact H

theorem embed (A : Config L) (F : C(ℝ,Total L.base))
    (hf : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ F))
    (hi : ∀ t, F t ∈ upstairs L)
    (ne : projection L (F 0) ≠ projection L (F 1))
    (hn : ∀ a ∈ ({0,1} : Set ℝ), NormalEnd A (projection L ∘ F) a) :
    ∃ G : C(I,Total L.base), Embedding I L.M (projection L ∘ G) ∧
      (∀ x : I, time x ∈ ({0,1} : Set ℝ) → ∀ᶠ y in 𝓝 x, G y = F (time y)) ∧
      (∀ x, G x ∈ upstairs L) ∧
      ∀ x, projection L (G x) ∈ range A.f → time x ∈ ({0,1} : Set ℝ) := by
  let f := projection L ∘ F
  let D : Set ℝ := {0,1}
  have inj : InjOn f D := by
    rintro x (rfl|hx) y (rfl|hy) e
    · rfl
    · change y = 1 at hy
      subst y; exact (ne e).elim
    · change x = 1 at hx
      subst x; exact (ne e.symm).elim
    · exact Eq.trans hx (Eq.symm hy)
  have fin : D.Finite := (finite_singleton _).insert _
  obtain ⟨U,ho,hu,hj⟩ := inj.exists_isOpen_superset fin.isCompact
    (fun _ _ => hf.continuous.continuousAt) (fun a ha => (near_end hf ha (hn a ha)).1)
  have sub : D ⊆ U ∩ interior {t | Good A f t} := fun a ha =>
    ⟨hu ha,mem_interior_iff_mem_nhds.mpr (near_end hf ha (hn a ha)).2⟩
  obtain ⟨W,hw,hD,hW⟩ := normal_exists_closure_subset fin.isClosed (ho.inter isOpen_interior) sub
  let C := time ⁻¹' closure W
  have good (x : I) (hx : x ∈ C) : Good A f (time x) := interior_subset (s := {t | Good A f t}) (hW hx).2
  let H : C(I,Total L.base) := F.comp ⟨time,smooth.continuous⟩
  have reg (x : I) (hx : x ∈ C) :
      Function.Injective (mfderiv I.model L.M.model (projection L ∘ H) x) := by
    change Function.Injective (mfderiv I.model L.M.model (f ∘ time) x)
    rw [mfderiv_comp x (hf.mdifferentiable (by simp) (time x)) (smooth.mdifferentiable (by simp) x)]
    exact (good x hx).1.comp (regular x)
  have ei : InjOn (projection L ∘ H) C := by
    intro x hx y hy e
    exact Subtype.ext (hj (hW hx).1 (hW hy).1 e)
  obtain ⟨G,hG,eq,inside,avoids⟩ := embedded_curve A I rfl H C (hf.comp smooth)
    (fun x => hi _) (isClosed_closure.preimage smooth.continuous)
    (fun x hx => subset_closure (hD (ends x hx))) reg ei
  refine ⟨G,hG,?_,inside,?_⟩
  · intro x hx
    filter_upwards [smooth.continuous.continuousAt.preimage_mem_nhds (hw.mem_nhds (hD hx))]
      with y hy using eq (show y ∈ C from subset_closure hy)
  · intro x hit
    by_cases hx : x ∈ C
    · rw [eq hx] at hit
      exact (good x hx).2 hit
    · obtain ⟨p,hp⟩ := hit
      exact (avoids x hx p hp.symm).elim

def clamp : ℝ → I := projIcc 0 1 zero_le_one

theorem clamp_cont : Continuous clamp := continuous_projIcc

theorem clamp_time {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : time (clamp t) = t := by
  unfold clamp
  rw [projIcc_of_mem _ ht]
  rfl

theorem clamp_regular {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContMDiffAt 𝓘(ℝ,ℝ) I.model ∞ clamp t ∧
    Function.Injective (mfderiv 𝓘(ℝ,ℝ) I.model clamp t) := by
  have eq : time ∘ clamp =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using clamp_time (Ioo_subset_Icc_self hs)
  have h : ContMDiffAt 𝓘(ℝ,ℝ) I.model ∞ clamp t := by
    refine contMDiffAt_iff_target.mpr ⟨clamp_cont.continuousAt,?_⟩
    rcases charts (clamp t) with he | he
    · apply (show ContDiff ℝ ∞ (fun s : ℝ => (fun _ => s :
          SmoothManifolds.ModelData.Euclidean I.dim)) by fun_prop).contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [eq] with s hs
      exact (he _).trans (congrArg (fun z _ => z) hs)
    · apply (show ContDiff ℝ ∞ (fun s : ℝ => (fun _ => 1-s :
          SmoothManifolds.ModelData.Euclidean I.dim)) by fun_prop).contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [eq] with s hs
      exact (he _).trans (congrArg (fun z _ => 1-z) hs)
  refine ⟨h,?_⟩
  intro u v huv
  have e (w : TangentSpace 𝓘(ℝ,ℝ) t) := mfderiv_comp_apply t
    (smooth.mdifferentiable (by simp) (clamp t)) (h.mdifferentiableAt (by simp)) w
  have H := (e u).trans ((congrArg _ huv).trans (e v).symm)
  rw [eq.mfderiv_eq,mfderiv_id] at H
  exact H

/-- Relative general position on a closed real interval, retaining the
original lift as a germ on both sides of each endpoint. -/
theorem extend_arc (A : Config L) (F : C(ℝ,Total L.base))
    (hf : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ F))
    (hi : ∀ t, F t ∈ upstairs L)
    (ne : projection L (F 0) ≠ projection L (F 1))
    (hn : ∀ a ∈ ({0,1} : Set ℝ), NormalEnd A (projection L ∘ F) a) :
    ∃ H : C(ℝ,Total L.base), ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ H) ∧
      (∀ a ∈ ({0,1} : Set ℝ), H =ᶠ[𝓝 a] F) ∧ (∀ t, H t ∈ upstairs L) ∧
      InjOn (projection L ∘ H) (Icc (0:ℝ) 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Good A (projection L ∘ H) t := by
  obtain ⟨G,hG,hends,hint,hits⟩ := embed A F hf hi ne hn
  let g := fun t : ℝ => if t ∈ Icc (0:ℝ) 1 then G (clamp t) else F t
  have agree {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : g t = G (clamp t) := ite_eq_left ht
  have outside {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : g =ᶠ[𝓝 t] F := by
    by_cases hc : t ∈ Icc (0:ℝ) 1
    · have he : time (clamp t) ∈ ({0,1} : Set ℝ) := by
        rw [clamp_time hc]
        exact or_iff_not_imp_left.mpr fun h => hc.2.eq_or_lt.resolve_right
          fun h' => ht ⟨hc.1.lt_of_ne (Ne.symm h),h'⟩
      filter_upwards [clamp_cont.continuousAt.eventually (hends (clamp t) he)] with s hs
      by_cases h : s ∈ Icc (0:ℝ) 1
      · rw [agree h,hs,clamp_time h]
      · exact ite_eq_right h
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with s hs using ite_eq_right hs
  have inside {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : g =ᶠ[𝓝 t] G ∘ clamp := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using agree (Ioo_subset_Icc_self hs)
  have cg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · exact (G.continuous.comp clamp_cont).continuousAt.congr (inside ht).symm
    · exact F.continuous.continuousAt.congr (outside ht).symm
  refine ⟨⟨g,cg⟩,?_,?_,?_,?_,?_⟩
  · intro t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · exact ((hG.1.1 _).comp t (clamp_regular ht).1).congr_of_eventuallyEq
        ((inside ht).fun_comp (projection L))
    · exact (hf t).congr_of_eventuallyEq ((outside ht).fun_comp (projection L))
  · intro a ha
    apply outside
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> simp
  · intro t
    change g t ∈ upstairs L
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [agree ht]; exact hint _
    · rw [show g t = F t from ite_eq_right ht]; exact hi _
  · intro x hx y hy e
    change projection L (g x) = projection L (g y) at e
    rw [agree hx,agree hy] at e
    exact (clamp_time hx).symm.trans ((congrArg time (hG.2.injective e)).trans (clamp_time hy))
  · intro t ht
    change Good A (projection L ∘ g) t
    refine ⟨?_,?_⟩
    · by_cases h : t ∈ Ioo (0:ℝ) 1
      · have E : projection L ∘ g =ᶠ[𝓝 t] (projection L ∘ G) ∘ clamp :=
          (inside h).fun_comp (projection L)
        rw [E.mfderiv_eq,mfderiv_comp t (hG.1.1.mdifferentiable (by simp) (clamp t))
          ((clamp_regular h).1.mdifferentiableAt (by simp))]
        exact (hG.1.2 _).comp (clamp_regular h).2
      · have he : t ∈ ({0,1} : Set ℝ) := or_iff_not_imp_left.mpr fun n =>
          ht.2.eq_or_lt.resolve_right fun h' => h ⟨ht.1.lt_of_ne (Ne.symm n),h'⟩
        have E := (outside h).fun_comp (projection L)
        rw [E.mfderiv_eq]
        exact (near_end hf he (hn t he)).2.self_of_nhds.1
    · intro hit
      rw [Function.comp_apply,agree ht] at hit
      exact clamp_time ht ▸ hits (clamp t) hit

end Segment
end IndexGeometry.TOP08.Clasp

namespace IndexGeometry.TOP08.Clasp.Segment
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Filter Set
open scoped Topology Manifold ContDiff
variable {L : Level}
set_option maxHeartbeats 1200000

def baseCoord (p : Point L) : Coord L := extChartAt L.S.model p.2 p.2
def ambientCoord (A : Config L) (p : Point L) : V L := extChartAt L.M.model (A.f p) (A.f p)
def boxMap (A : Config L) (p : Point L) (w : Coord L × N L) : V L :=
  writtenInExtChartAt L.S.model L.M.model p.2 (fun x => A.f (p.1,x)) w.1 + A.frame p w.2

theorem box_on_sheet (A : Config L) (p : Point L) (x : L.S)
    (hx : x ∈ (extChartAt L.S.model p.2).source) :
    boxMap A p (extChartAt L.S.model p.2 x,0) =
      extChartAt L.M.model (A.f p) (A.f (p.1,x)) := by
  simp only [boxMap,writtenInExtChartAt,Function.comp_apply,map_zero,add_zero,
    (extChartAt L.S.model p.2).left_inv hx]

theorem box_on_line (A : Config L) (p : Point L) (n : N L) :
    boxMap A p (baseCoord p,n) = ambientCoord A p + A.frame p n := by
  simp only [boxMap,baseCoord,ambientCoord,writtenInExtChartAt,Function.comp_apply,
    (extChartAt L.S.model p.2).left_inv (mem_extChartAt_source p.2)]

theorem box_regular (A : Config L) (p : Point L) :
    ContDiffAt ℝ ∞ (boxMap A p) (baseCoord p,0) ∧
    Function.Bijective (fderiv ℝ (boxMap A p) (baseCoord p,0)) := by
  let f := fun x => A.f (p.1,x)
  let w := writtenInExtChartAt L.S.model L.M.model p.2 f
  have h : ContMDiffAt L.S.model L.M.model ∞ f p.2 := (A.smooth p.1).1 _
  have nh : range L.S.model ∈ 𝓝 (baseCoord p) := ClaspOrientation.source_nhds L p.2
  have hw : ContDiffAt ℝ ∞ w (baseCoord p) := (ClaspOrientation.sheet_smooth A p).self_of_nhds
  let B := (A.frame p).toContinuousLinearMap
  let a : Coord L × N L := (baseCoord p,0)
  have d := (((hw.differentiableAt (by simp)).hasFDerivAt.comp a hasFDerivAt_fst).add
    (B.hasFDerivAt.comp a hasFDerivAt_snd))
  refine ⟨(hw.comp a contDiffAt_fst).add (B.contDiff.contDiffAt.comp a contDiffAt_snd),?_⟩
  have eq : ⇑(fderiv ℝ (boxMap A p) a) = split L A.f A.frame p := by
    rw [show fderiv ℝ (boxMap A p) a = _ from d.fderiv]
    have md := h.mdifferentiableAt (by simp)
    funext z
    change fderiv ℝ w (baseCoord p) z.1 + A.frame p z.2 =
      @id (V L) (mfderiv L.S.model L.M.model f p.2 z.1) + A.frame p z.2
    simp only [mfderiv,ite_eq_left md]
    rw [fderivWithin_of_mem_nhds (show range L.S.model ∈ 𝓝 (extChartAt L.S.model p.2 p.2) from nh)]
    rfl
  exact eq.symm ▸ A.full p


theorem box_inverse (A : Config L) (p : Point L) :
    ∃ g : V L → Coord L × N L, ContDiffAt ℝ ∞ g (ambientCoord A p) ∧
      (∀ᶠ z in 𝓝 (baseCoord p,(0 : N L)), g (boxMap A p z) = z) ∧
      ∀ᶠ z in 𝓝 (ambientCoord A p), boxMap A p (g z) = z := by
  obtain ⟨h,d⟩ := box_regular A p
  let D := fderiv ℝ (boxMap A p) (baseCoord p,0)
  let e := (LinearEquiv.ofBijective D.toLinearMap d).toContinuousLinearEquiv
  have hd : HasFDerivAt (boxMap A p) (e : Coord L × N L →L[ℝ] V L) (baseCoord p,0) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  let b := h.toOpenPartialHomeomorph _ hd (by simp)
  have src : (baseCoord p,0) ∈ b.source := h.mem_toOpenPartialHomeomorph_source hd (by simp)
  have eq : boxMap A p (baseCoord p,0) = ambientCoord A p := by simp [box_on_line]
  refine ⟨b.symm,?_,?_,?_⟩
  · rw [← eq]; exact h.to_localInverse hd (by simp)
  · filter_upwards [b.open_source.mem_nhds src] with x hx using b.left_inv hx
  · rw [← eq]
    filter_upwards [b.open_target.mem_nhds (b.map_source src)] with x hx using b.right_inv hx

theorem inverse_sheet (A : Config L) (p : Point L) (g : V L → Coord L × N L)
    (hg : ∀ᶠ z in 𝓝 (baseCoord p,(0 : N L)), g (boxMap A p z) = z) :
    ∀ᶠ y in 𝓝 (A.f p), y ∈ range A.f → (g (extChartAt L.M.model (A.f p) y)).2 = 0 := by
  let : CompactSpace L.S := L.closed.1
  have ca : Continuous A.f := continuous_prod_of_discrete_left.mpr fun i => (A.smooth i).1.continuous
  have emb := (ca.isClosedEmbedding A.disjoint).isEmbedding
  rw [← eventually_nhdsWithin_iff,← emb.map_nhds_eq,eventually_map]
  apply ClaspTube.on_component (p := p)
  have ct : ContinuousAt (fun x : L.S => (extChartAt L.S.model p.2 x,(0 : N L))) p.2 :=
    (continuousAt_extChartAt p.2).prodMk continuousAt_const
  filter_upwards [ct.eventually hg,extChartAt_source_mem_nhds (I := L.S.model) p.2] with x he hs
  change g (boxMap A p (extChartAt L.S.model p.2 x,0)) = _ at he
  rw [box_on_sheet A p x hs] at he
  exact congrArg Prod.snd he

def line (A : Config L) (p : Point L) (s : ℝ) : V L :=
  ambientCoord A p + A.frame p (fun _ => s)

theorem line_zero (A : Config L) (p : Point L) : line A p 0 = ambientCoord A p := by
  change ambientCoord A p + A.frame p 0 = _
  rw [map_zero,add_zero]

theorem line_smooth (A : Config L) (p : Point L) : ContDiff ℝ ∞ (line A p) :=
  contDiff_const.add ((A.frame p).toContinuousLinearMap.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => (fun _ => s : N L)) by fun_prop))

theorem target (A : Config L) (p : Point L) :
    (extChartAt L.M.model (A.f p)).target ∈ 𝓝 (ambientCoord A p) :=
  (ClaspThickening.chart_nhds (L := L) (A.inside p)).2

def normalLine (A : Config L) (p : Point L) (s : ℝ) :=
  (extChartAt L.M.model (A.f p)).symm (line A p s)

theorem normalLine_zero (A : Config L) (p : Point L) : normalLine A p 0 = A.f p := by
  rw [normalLine,line_zero]
  exact (extChartAt L.M.model (A.f p)).left_inv (mem_extChartAt_source _)

theorem normal_of_line (A : Config L) (p : Point L) (a : ℝ) (f : ℝ → L.M)
    (he : ∀ᶠ t in 𝓝 a, f t = normalLine A p (t-a)) : NormalEnd A f a := by
  obtain ⟨g,hg,gl,_⟩ := box_inverse A p
  let e := extChartAt L.M.model (A.f p)
  have ha : f a = A.f p := by rw [he.self_of_nhds,sub_self,normalLine_zero]
  let k : Coord L × N L → ℝ := fun z => a + z.2 0
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  refine ⟨k ∘ g ∘ e,?_,?_,?_⟩
  · rw [ha]
    have h1 := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have h2 : ∀ᶠ y in 𝓝 (A.f p), ContDiffAt ℝ 1 g (e y) :=
      (continuousAt_extChartAt (I := L.M.model) (A.f p)).eventually h1
    filter_upwards [h2,extChartAt_source_mem_nhds (I := L.M.model) (A.f p)] with y hy hs
    rw [extChartAt_source] at hs
    have hd : ContMDiffAt L.M.model 𝓘(ℝ,V L) ∞ e y :=
      contMDiffOn_extChartAt.contMDiffAt ((chartAt _ (A.f p)).open_source.mem_nhds hs)
    exact (hk.contMDiff.mdifferentiable (by simp) _).comp y
      ((hy.contMDiffAt.mdifferentiableAt (by simp)).comp y (hd.mdifferentiableAt (by simp)))
  · have h1 : Tendsto (fun t : ℝ => (baseCoord p,(fun _ => t-a : N L))) (𝓝 a)
        (𝓝 (baseCoord p,0)) := by
      simpa [Pi.zero_def] using (show Continuous (fun t : ℝ => (baseCoord p,(fun _ => t-a : N L))) by
        fun_prop).continuousAt (x := a) |>.tendsto
    have h2 : Tendsto (fun t => line A p (t-a)) (𝓝 a) (𝓝 (ambientCoord A p)) := by
      simpa [line_zero,Function.comp_def,Pi.sub_def] using ((line_smooth A p).continuous.comp
        (continuous_id.sub (continuous_const (y := a)))).continuousAt (x := a) |>.tendsto
    filter_upwards [he,h1.eventually gl,h2 (target A p)] with t ht hz hy
    change k (g (e (f t))) = t
    rw [ht,normalLine,e.right_inv hy]
    change g (boxMap A p (baseCoord p,fun _ => t-a)) = _ at hz
    rw [box_on_line] at hz
    change k (g (ambientCoord A p + A.frame p (fun _ => t-a))) = t
    rw [hz]
    exact add_sub_cancel _ _
  · rw [ha]
    filter_upwards [inverse_sheet A p g gl] with y hy
    intro h
    change a + (g (extChartAt L.M.model (A.f p) y)).2 0 = a
    rw [hy h]; simp


open IndexGeometry.TOP08.Clasp.Graph

theorem saturate {U : Set ℝ} (hu : U ∈ 𝓝 (0 : ℝ)) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ s =ᶠ[𝓝 0] id ∧ ∀ t, s t ∈ U := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hu
  let d := ε/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun t => d * clock (t/d),by unfold clock ramp; fun_prop,?_,?_⟩
  · filter_upwards [Ioo_mem_nhds (show -d/2 < (0:ℝ) by linarith)
      (show 0 < d/2 by positivity)] with t ht
    rw [clock,ramp_small ((div_le_iff₀ hd).mpr (by linarith [ht.2])),
      ramp_small (show -(t/d) ≤ 1/2 by rw [← neg_div,div_le_iff₀ hd]; linarith [ht.1])]
    simp only [id_eq]
    field_simp
    ring
  · intro t
    apply hb
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd]
    have h : |clock (t/d)| ≤ 1 := by
      have h' := clock_bound (-(t/d))
      rw [clock_neg] at h'
      exact abs_le.mpr ⟨by linarith,clock_bound _⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le h) (by unfold d; linarith)

theorem smooth_normal (A : Config L) (p : Point L) :
    ∃ u : ℝ → L.M, ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ u ∧
      (∀ t, u t ∈ L.M.model.interior L.M) ∧ u =ᶠ[𝓝 0] normalLine A p := by
  let e := extChartAt L.M.model (A.f p)
  have ht : Tendsto (line A p) (𝓝 0) (𝓝 (ambientCoord A p)) := by
    rw [← line_zero A p]
    exact (line_smooth A p).continuous.continuousAt
  have h : e.target ∈ 𝓝 (ambientCoord A p) := target A p
  have c : ContinuousAt (normalLine A p) 0 :=
    ((contMDiffOn_extChartAt_symm (I := L.M.model) (n := ∞) (A.f p)).contMDiffAt
      (show e.target ∈ 𝓝 (line A p 0) by rwa [line_zero])).continuousAt.comp
        (line_smooth A p).continuous.continuousAt
  have k : L.M.model.interior L.M ∈ 𝓝 (normalLine A p 0) := by
    rw [normalLine_zero]
    exact (L.M.model.isOpen_interior (n := ∞) (by simp)).mem_nhds (A.inside p)
  obtain ⟨s,ds,es,hs⟩ := saturate (inter_mem (ht h) (c.preimage_mem_nhds k))
  exact ⟨normalLine A p ∘ s,(contMDiffOn_extChartAt_symm (A.f p)).comp_contMDiff
    ((line_smooth A p).comp ds).contMDiff (fun t => (hs t).1),fun t => (hs t).2,
    es.fun_comp (normalLine A p)⟩


/-- A joining arc, before thickening. Its parameter increases from
the moving patch to the stationary one. Both normals use the vector
whose coefficients in the supplied framing are all one. -/
theorem joining_arc (A : Config L) (r : Request L) :
    ∃ H : C(ℝ,Total L.base), ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ H) ∧
      H 0 = A.lift r.second ∧ H 1 = prepend r.label⁻¹ (A.lift r.first) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), projection L (H t) = normalLine A r.second t) ∧
      (∀ᶠ t in 𝓝 (1:ℝ), projection L (H t) = normalLine A r.first (t-1)) ∧
      (∀ t, H t ∈ upstairs L) ∧ InjOn (projection L ∘ H) (Icc (0:ℝ) 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Good A (projection L ∘ H) t := by
  obtain ⟨u,du,iu,eu⟩ := smooth_normal A r.second
  obtain ⟨v,dv,iv,ev⟩ := smooth_normal A r.first
  let a := A.lift r.second
  let b := prepend r.label⁻¹ (A.lift r.first)
  have pa : projection L a = A.f r.second := A.covers _
  have pb : projection L b = A.f r.first := A.covers _
  have ia : a ∈ upstairs L := show projection L a ∈ L.M.model.interior L.M from
    pa.symm ▸ A.inside _
  have ib : b ∈ upstairs L := show projection L b ∈ L.M.model.interior L.M from
    pb.symm ▸ A.inside _
  obtain ⟨F,f0,f1,df,fi,fu,fv⟩ := prescribed_ends a b ia ib u (fun s => v (-s))
    du (dv.comp (show ContDiff ℝ ∞ (fun t : ℝ => -t) by fun_prop).contMDiff)
    iu (fun _ => iv _) (by rw [pa,eu.self_of_nhds,normalLine_zero])
    (by rw [neg_zero,pb,ev.self_of_nhds,normalLine_zero])
  have start : ∀ᶠ t in 𝓝 (0:ℝ), projection L (F t) = normalLine A r.second t := by
    filter_upwards [eu,Iio_mem_nhds (show (0:ℝ) < 1/12 by norm_num)] with t et ht
    exact (fu t (le_of_lt ht)).trans et
  have finish : ∀ᶠ t in 𝓝 (1:ℝ), projection L (F t) = normalLine A r.first (t-1) := by
    have ht : Tendsto (fun t : ℝ => t-1) (𝓝 1) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t-1) by fun_prop).continuousAt (x := 1) |>.tendsto
    filter_upwards [ht.eventually ev,Ioi_mem_nhds (show (11:ℝ)/12 < 1 by norm_num)] with t et h
    rw [fv t (le_of_lt h),neg_sub]
    exact et
  have hn : ∀ t ∈ ({0,1} : Set ℝ), NormalEnd A (projection L ∘ F) t := by
    intro t h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact normal_of_line A r.second 0 _ (by simpa using start)
    · exact normal_of_line A r.first 1 _ finish
  have ne : projection L (F 0) ≠ projection L (F 1) := by
    rw [f0,f1,pa,pb]
    exact fun h => r.distinct (A.disjoint h).symm
  obtain ⟨H,dh,eq,ih,inj,good⟩ := extend_arc A F df fi ne hn
  have e0 := eq 0 (by simp)
  have e1 := eq 1 (by simp)
  refine ⟨H,dh,e0.self_of_nhds.trans f0,e1.self_of_nhds.trans f1,?_,?_,ih,inj,good⟩
  · filter_upwards [start,e0] with t h e using (congrArg (projection L) e).trans h
  · filter_upwards [finish,e1] with t h e using (congrArg (projection L) e).trans h

end IndexGeometry.TOP08.Clasp.Segment

namespace IndexGeometry.TOP08.Clasp.Segment
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Filter Set
open scoped Topology Manifold ContDiff
variable {L : Level}
set_option maxHeartbeats 1000000

/-- The open interval of regularity gives room beyond both end disks.
The two endpoint equalities are in the total space of the covering. -/
structure Arc (A : Config L) (r : Request L) where
  path : C(ℝ,Total L.base)
  smooth : ContMDiff 𝓘(ℝ,ℝ) L.M.model ∞ (projection L ∘ path)
  start : path 0 = A.lift r.second
  finish : path 1 = prepend r.label⁻¹ (A.lift r.first)
  initial : ∀ᶠ t in 𝓝 (0:ℝ), projection L (path t) = normalLine A r.second t
  terminal : ∀ᶠ t in 𝓝 (1:ℝ), projection L (path t) = normalLine A r.first (t-1)
  inside : ∀ t, path t ∈ upstairs L
  domain : Set ℝ
  opened : IsOpen domain
  contains : Icc (0:ℝ) 1 ⊆ domain
  inj : InjOn (projection L ∘ path) domain
  regular : ∀ t ∈ domain, Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model (projection L ∘ path) t)
  hits : ∀ t ∈ domain, ∀ p, projection L (path t) = A.f p →
    (t = 0 ∧ p = r.second) ∨ (t = 1 ∧ p = r.first)

theorem arc_exists (A : Config L) (r : Request L) : Nonempty (Arc A r) := by
  obtain ⟨H,dh,h0,h1,e0,e1,inside,inj,good⟩ := joining_arc A r
  let f := projection L ∘ H
  have hn : ∀ t ∈ ({0,1} : Set ℝ), NormalEnd A f t := by
    intro t h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact normal_of_line A r.second 0 f (by simpa [f] using e0)
    · exact normal_of_line A r.first 1 f e1
  have loc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (∃ U ∈ 𝓝 x, InjOn f U) ∧ ∀ᶠ y in 𝓝 x, Good A f y := by
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · have hi := mem_of_superset (isOpen_Ioo.mem_nhds h) Ioo_subset_Icc_self
      exact ⟨⟨_,hi,inj⟩,Eventually.mono hi good⟩
    · have he : x ∈ ({0,1} : Set ℝ) := or_iff_not_imp_left.mpr fun n =>
        hx.2.eq_or_lt.resolve_right fun h' => h ⟨hx.1.lt_of_ne (Ne.symm n),h'⟩
      exact near_end dh he (hn x he)
  obtain ⟨U,ho,hu,hj⟩ := inj.exists_isOpen_superset isCompact_Icc
    (fun _ _ => dh.continuous.continuousAt) (fun x hx => (loc x hx).1)
  let D := U ∩ interior {t | Good A f t}
  have gd (t) (ht : t ∈ D) : Good A f t := interior_subset (s := {s | Good A f s}) ht.2
  refine ⟨⟨H,dh,h0,h1,e0,e1,inside,D,ho.inter isOpen_interior,
    fun x hx => ⟨hu hx,mem_interior_iff_mem_nhds.mpr (loc x hx).2⟩,
    hj.mono inter_subset_left,fun t ht => (gd t ht).1,?_⟩⟩
  intro t ht p hp
  have he := (gd t ht).2 ⟨p,hp.symm⟩
  simp only [mem_insert_iff,mem_singleton_iff] at he
  rcases he with rfl | rfl
  · rw [h0] at hp
    exact .inl ⟨rfl,A.disjoint (hp.symm.trans (A.covers _))⟩
  · rw [h1] at hp
    exact .inr ⟨rfl,A.disjoint (hp.symm.trans (A.covers _))⟩

end IndexGeometry.TOP08.Clasp.Segment

namespace IndexGeometry.TOP08.Clasp.Segment
open ClaspSpec IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec Filter Set Real
open scoped Topology Manifold ContDiff
variable {L : Level} {A : Config L} {r : Request L}
set_option maxHeartbeats 1000000

/-- Reverse the arc parameter, compressing the part after the crossing
without ever stopping at the crossing or at an end. -/
def bend (d z : ℝ) := 1 - d*z - (1-d)*smoothTransition z

theorem bend_smooth (d : ℝ) : ContDiff ℝ ∞ (bend d) := by unfold bend; fun_prop

theorem bend_strict {d : ℝ} (hd : 0 < d) (h : d ≤ 1) : StrictAnti (bend d) := by
  intro x y hxy
  unfold bend
  linarith [mul_lt_mul_of_pos_left hxy hd,
    mul_le_mul_of_nonneg_left (smoothTransition.monotone hxy.le) (sub_nonneg.mpr h)]

theorem bend_speed {d : ℝ} (hd : 0 < d) (h : d ≤ 1) (z : ℝ) : deriv (bend d) z < 0 := by
  have hs := (@smoothTransition.contDiff 1).differentiable (by simp) z
  have e := (((hasDerivAt_id' z).const_mul d).const_sub 1).sub
    (hs.hasDerivAt.const_mul (1-d))
  have en : deriv (bend d) z = -(d*1) - (1-d) * deriv smoothTransition z := e.deriv
  rw [en]
  have hn : 0 ≤ (1-d)*deriv smoothTransition z :=
    (mul_nonneg (sub_nonneg.mpr h) smoothTransition.monotone.deriv_nonneg)
  linarith

@[simp] theorem bend_zero (d : ℝ) : bend d 0 = 1 := by simp [bend]
@[simp] theorem bend_one (d : ℝ) : bend d 1 = 0 := by simp [bend]

open ClaspTube (slab)
open ClaspOrientationSpec (Marked EndGerm proj)

theorem Arc.compress (B : Arc A r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ MapsTo (bend d) slab B.domain := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp (B.opened.mem_nhds
    (B.contains (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)))
  let d := min (ε/2) 1
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  have hde : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have m := (bend_strict hd hd1).antitone
  refine ⟨d,hd,hd1,?_⟩
  intro z hz
  by_cases h : bend d z ≤ 1
  · exact B.contains ⟨by simpa using m hz.2,h⟩
  · have hu := m hz.1
    rw [show bend d (-1) = 1+d by
      simp [bend,smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]] at hu
    apply hs
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < bend d z - 1)]
    linarith

/-- Keep the reparametrization in both end germs. The reversed parameter
places the incoming sheet at height one and the stationary sheet at zero. -/
theorem Arc.axis (B : Arc A r) :
    ∃ (g : C(ℝ,Total L.base)) (φ : ℝ → ℝ), Marked A r g ∧
      ContDiff ℝ ∞ φ ∧ φ 1 = 0 ∧ φ 0 = 1 ∧
      (∀ z ∈ slab, deriv φ z < 0) ∧
      EndGerm A (proj L g) φ r.second 1 ∧ EndGerm A (proj L g) φ r.first 0 := by
  obtain ⟨d,hd,h,m⟩ := B.compress
  have inj := (bend_strict hd h).injective
  let g : C(ℝ,Total L.base) := B.path.comp ⟨bend d,(bend_smooth d).continuous⟩
  refine ⟨g,bend d,⟨?_,?_,B.smooth.comp (bend_smooth d).contMDiff,
    fun _ => B.inside _,?_,B.inj.comp inj.injOn m,?_⟩,
    bend_smooth d,bend_one d,bend_zero d,fun z _ => bend_speed hd h z,?_,?_⟩
  · exact (congrArg B.path (bend_one d)).trans B.start
  · exact (congrArg B.path (bend_zero d)).trans B.finish
  · intro z hz
    change Function.Injective (mfderiv 𝓘(ℝ,ℝ) L.M.model ((projection L ∘ B.path) ∘ bend d) z)
    rw [mfderiv_comp z (B.smooth.mdifferentiable (by simp) (bend d z))
      ((bend_smooth d).contMDiff.mdifferentiable (by simp) z),mfderiv_eq_fderiv]
    apply (B.regular _ (m hz)).comp
    change Function.Injective (fderiv ℝ (bend d) z)
    intro x y e
    change fderiv ℝ (bend d) z x = fderiv ℝ (bend d) z y at e
    rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv] at e
    exact mul_right_cancel₀ (bend_speed hd h z).ne e
  · intro z hz p hp
    rcases B.hits _ (m hz) p hp with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨inj (u.trans (bend_one d).symm),v⟩
    · exact .inr ⟨inj (u.trans (bend_zero d).symm),v⟩
  · have ht : Tendsto (bend d) (𝓝 1) (𝓝 0) := by
      rw [← bend_one d]
      exact (bend_smooth d).continuous.continuousAt
    filter_upwards [ht.eventually B.initial] with z hz
    change projection L (B.path (bend d z)) = normalLine A r.second (bend d z - bend d 1)
    rw [bend_one,sub_zero]
    exact hz
  · have ht : Tendsto (bend d) (𝓝 0) (𝓝 1) := by
      rw [← bend_zero d]
      exact (bend_smooth d).continuous.continuousAt
    filter_upwards [ht.eventually B.terminal] with z hz
    change projection L (B.path (bend d z)) = normalLine A r.first (bend d z - bend d 0)
    rw [bend_zero]
    exact hz

end IndexGeometry.TOP08.Clasp.Segment

namespace IndexGeometry.TOP08.Clasp
open ClaspSpec

/-- Thicken the marked arc with the requested sign, then shrink to a
strip on which the graph and its transported frame can be used. -/
theorem tube_exists (L : Level) (A : Config L) (r : Request L) : Nonempty (Tube A r) := by
  obtain ⟨B⟩ := Segment.arc_exists A r
  obtain ⟨g,φ,mark,sm,one,zero,neg,start,finish⟩ := B.axis
  obtain ⟨T,_⟩ := ClaspOrientation.orient L A r g φ mark sm one zero neg start finish
  exact ClaspTube.normalize L A r (cover L) T

/-- Realize a finite list of signed, labelled crossings, allowing the two
patches of each request to lie on the same component. -/
theorem realization : ClaspSpec.realization := realization_of_tubes tube_exists

end IndexGeometry.TOP08.Clasp
