import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinCFormula
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KahlerLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KahlerConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompatibleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_04
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.C0504
open Geometry Spin Forms Kahler Set
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W T : SmoothBundle M ℂ} {D : W.Connection} {x : M}

lemma root_ne : root ≠ 0 := by unfold root; exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem project : projection := by
  intro n j
  have e : 2*j.val/2 = j.val := by omega
  have f : (2*j.val+1)/2 = j.val := by omega
  have r := root_ne
  constructor <;> ext a b <;>
    simp [paired,e,f, smul_eq_mul] <;>
    field_simp <;> ring_nf
  rw [Complex.I_sq]
  ring

def a : ℂ := (2 * root)⁻¹
def b : ℂ := a * -Complex.I

variable (C R : CliffordModule g T)

def split (z : ℂ) (s : Sec T) : Sec T :=
  fun x => a • dirac C s x + z • dirac R s x

lemma reconstruct (s : Sec T) (x : M) :
    dirac C s x = root • (split C R b s x + split C R (star b) s x) := by
  have h : star a = a := by simp [a,root]
  have k : star b = -b := by simp [b,h]
  have he : root * (a + a) = 1 := by
    have := root_ne
    unfold a
    field_simp
    ring
  rw [split,split,k,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,← add_smul,
    smul_smul,he,one_smul]

lemma smoothSplit (z : ℂ) (s : Sec T) (hs : T.SectionOn univ (dirac C s))
    (ht : T.SectionOn univ (dirac R s)) : T.SectionOn univ (split C R z s) := by
  intro p i
  simp only [split,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (((ContinuousLinearMap.mul ℝ ℂ) a).contMDiff.comp_contMDiffOn (hs p i)).add
    (((ContinuousLinearMap.mul ℝ ℂ) z).contMDiff.comp_contMDiffOn (ht p i))

lemma pairSplit (k : T.Metric) (t u v w p q : T.fiber x) :
    k.h x (a • u + b • v) t - k.h x w (a • p + star b • q) =
      a * (k.h x u t - k.h x w p) + b * (k.h x v t - k.h x w q) := by
  have ha : star a = a := by simp [a,root]
  rw [k.hermitian x _ w,k.add,k.add,k.linear,k.linear,k.linear,k.linear,
    star_add,star_mul,star_mul,star_star,ha,← k.hermitian,← k.hermitian]
  ring

lemma expand (d : Frame M x) (hd : orthonormal g x d) (v : Tangent M x) :
    ∑ i, g.g x (d i) v • d i = v := by
  have h (i j) : g.g x (d i) (d j) = if i = j then 1 else 0 :=
    congrArg (fun B : Rotation M.dim => B i j) hd
  have he (i) : g.g x (d i) v = d.repr v i := by
    conv_lhs => rhs; rw [← d.sum_repr v]
    rw [map_sum]
    simp [h]
  simp only [he,d.sum_repr]

lemma contract (d : Frame M x) (hd : orthonormal g x d) (s : Sec T)
    (f : T.fiber x →ₗ[ℂ] W.fiber x) (v : Tangent M x) :
    (∑ i, (g.g x (d i) v : ℂ) • f (covD C.D s x (d i))) = f (covD C.D s x v) := by
  have h := congrArg (fun w => f (covD C.D s x w)) (expand d hd v)
  dsimp only [covD] at h
  rw [map_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul]
  exact (map_smul f (↑(g.g x (d i) v) : ℂ) _).symm

variable (F : ExteriorCoordinates A D C)
open Support.DolbeaultSquare
open private chartInv chartField coeffDiff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare

lemma alternate (d : Frame M x) (hd : orthonormal g x d) (s : Sec T)
    (q : ℕ) (v : Fin (q+1) → Tangent M x) :
    F.ev x (q+1) v (∑ j, wedge A C x (d j) (covD C.D s x (d j))) =
    ∑ i : Fin (q+1), (-1 : ℂ)^i.val • ((2 : ℂ)⁻¹ •
      (F.ev x q (i.removeNth v) (covD C.D s x (v i)) +
        Complex.I • F.ev x q (i.removeNth v)
          (covD C.D s x (complexStructure A x (v i))))) := by
  rw [map_sum]
  simp only [F.exterior]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_inv_mul, mul_smul, add_smul, smul_add, Finset.sum_add_distrib,
    ← Finset.smul_sum, contract C d hd]

variable (H : HolomorphicBundle A W) (h : W.Metric)
  (s : T.Section) {p l : M} {q : ℕ}

def slot (p : M) (v : Fin q → Space A.n) : Sec W :=
  fun y => F.ev y q (chartVector A p y ∘ v) (s.val y)

lemma slotSmooth (p : M) (v : Fin q → Space A.n) :
    W.SectionOn (A.chart p).source (slot C F s p v) := by
  have e := (F.smooth q s).1 _ (A.chart p).open_source
    (fun j y => chartVector A p y (v j)) Fin.elim0
    (fun j => chartField p (v j)) (fun j => Fin.elim0 j)
  simp only [F.evaluate] at e
  exact e

lemma coordDeriv (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    diff (fun y => H.coord l y (slot C F s p v y) r) x (chartVector A p x w) =
      fderiv ℝ (coefficient H (F.part q s.val) p l r v u) (A.chart p x) w := by
  let f := coefficient H (F.part q s.val) p l r v u
  have hf := (coeffDiff H _ (F.smooth q s) p l x hp hl r v u).differentiableAt (by simp)
  have e : (fun y => H.coord l y (slot C F s p v y) r) =ᶠ[nhds x] f ∘ A.chart p := by
    filter_upwards [(A.chart p).open_source.mem_nhds hp] with y hy
    simp only [f,Function.comp_apply,coefficient,F.evaluate,slot]
    rw [(A.chart p).left_inv hy]
  unfold diff
  rw [e.mfderiv_eq]
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (f ∘ A.chart p) x (chartVector A p x w)) = _
  rw [mfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr hf)
    (((A.smooth p).contMDiffAt ((A.chart p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ f (A.chart p x)) (pushInverse A hp w)

def corrections (p x : M) (B : Space A.n → Space A.n → Tangent M x)
    (w : Space A.n) (v : Fin q → Space A.n) :=
  ∑ j, F.ev x q (Function.update (chartVector A p x ∘ v) j (B w (v j))) (s.val x)

lemma cancelCorrections (hp : x ∈ (A.chart p).source)
    (B : Space A.n → Space A.n → Tangent M x) (hs : ∀ u w, B u w = B w u)
    (v : Fin (q+1) → Space A.n) (r : Fin W.rank) (l : M) :
    (∑ i : Fin (q+1), (-1:ℂ)^i.val *
      H.coord l x (corrections C F s p x B (v i) (i.removeNth v)) r) = 0 := by
  let f := leftAlt (localForm H (F.part q s.val) p l (A.chart p x)) r Fin.elim0
  have he (w : Fin q → Space A.n) :
      f w = H.coord l x (F.ev x q (chartVector A p x ∘ w) (s.val x)) r := by
    change coefficient H (F.part q s.val) p l r w Fin.elim0 (A.chart p x) = _
    unfold coefficient
    rw [(A.chart p).left_inv hp]
    exact congrArg (fun t => H.coord l x t r) (F.evaluate _ _ _ _ _)
  have hc := cancelSlots f id (fun u w => push A p x (B u w))
    (fun u w => by rw [hs]) v
  simp only [Function.id_comp,he,Function.comp_update] at hc
  have inv (u : Tangent M x) : chartVector A p x (push A p x u) = u := by
    exact (chartInv p x hp).inverse_apply_eq.mpr rfl
  simp only [inv] at hc
  simpa only [corrections,map_sum,Finset.sum_apply] using hc

lemma antiSlot (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    H.coord l x (covD D (slot C F s p v) x (chartVector A p x w)) r +
    Complex.I * H.coord l x (covD D (slot C F s p v) x
      (complexStructure A x (chartVector A p x w))) r =
      2 * antiDerivative (coefficient H (F.part q s.val) p l r v u) (A.chart p x) w := by
  have e := hd l _ (A.chart p).open_source _ (slotSmooth C F s p v) x ⟨hp,hl⟩
  have z := coordDeriv C F H s hp hl v u r (Complex.I • w)
  rw [vectorJ A hp] at z
  rw [e,e]
  dsimp only
  rw [(hc _).2,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,antiDerivative,
    ← coordDeriv C F H s hp hl v u r w,← z]
  unfold diff
  simp only [id, mul_add,← mul_assoc, Complex.I_mul_I]
  ring

def christ (A : ComplexAtlas M) (g : RiemannianMetric M) (p x : M)
    (u w : Space A.n) :=
  leviCivita g (fun y => chartVector A p y w) x (chartVector A p x u)

lemma oneSlot (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    H.coord l x ((2:ℂ)⁻¹ •
      (F.ev x q (chartVector A p x ∘ v) (covD C.D s.val x (chartVector A p x w)) +
      Complex.I • F.ev x q (chartVector A p x ∘ v)
        (covD C.D s.val x (complexStructure A x (chartVector A p x w))))) r =
    antiDerivative (coefficient H (F.part q s.val) p l r v u) (A.chart p x) w -
      (2:ℂ)⁻¹ * H.coord l x (corrections C F s p x (christ A g p x) w v) r -
      (Complex.I / 2) * H.coord l x
        (corrections C F s p x (fun i => christ A g p x (Complex.I • i)) w v) r := by
  have e (z : Space A.n) :
      F.ev x q (chartVector A p x ∘ v) (covD C.D s.val x (chartVector A p x z)) =
        covD D (slot C F s p v) x (chartVector A p x z) -
          corrections C F s p x (christ A g p x) z v :=
    F.tensor s q _ (A.chart p).open_source
      (fun i y => chartVector A p y (v i)) (fun i => chartField p (v i)) x hp _
  have ez := e (Complex.I • w)
  rw [vectorJ A hp] at ez
  rw [e w,ez]
  simp only [map_smul,map_add,map_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  change _ = _ - _ - (Complex.I / 2) * H.coord l x
    (corrections C F s p x (christ A g p x) (Complex.I • w) v) r
  linear_combination (1/2 : ℂ) * antiSlot C F H h s hd hp hl hc v u r w

lemma chartSum (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (hs : ∀ i j, christ A g p x i j = christ A g p x j i)
    (hj : ∀ i j, christ A g p x (Complex.I • i) j = christ A g p x (Complex.I • j) i)
    (d : Frame M x) (ho : orthonormal g x d)
    (v : Fin (q+1) → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) :
    H.coord l x (F.ev x (q+1) (chartVector A p x ∘ v)
      (∑ j, wedge A C x (d j) (covD C.D s.val x (d j)))) r =
      rhs H (F.part q s.val) p l x v u r := by
  rw [alternate C F d ho,map_sum,Finset.sum_apply]
  have he (i : Fin (q+1)) :
      i.removeNth (chartVector A p x ∘ v) = chartVector A p x ∘ i.removeNth v := rfl
  simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have t := cancelCorrections C F H s hp _ hs v r l
  have z := cancelCorrections C F H s hp (fun i => christ A g p x (Complex.I • i)) hj v r l
  unfold rhs
  rw [← sub_zero (∑ i : Fin (q+1), (-1:ℂ)^i.val * antiDerivative _ _ _),
    ← sub_zero (_ - 0)]
  conv_rhs =>
    lhs; rhs; rw [← mul_zero ((2:ℂ)⁻¹),← t,Finset.mul_sum]
  conv_rhs =>
    rhs; rw [← mul_zero (Complex.I / 2),← z,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z1 := oneSlot C F H h s hd hp hl hc (i.removeNth v) u r (v i)
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at z1
  rw [z1]
  ring

open Transport.Native TensorCalculus Support.CompatibleDirac

variable (hk : IsKahler A g)

/-- Since J is parallel, c ∘ J is another compatible action with the same
metric and covariant derivative. -/
def rotate (hk : IsKahler A g) : CliffordModule g T where
  closed := C.closed
  h := C.h
  D := C.D
  unitary := C.unitary
  c x := (C.c x).comp (complexStructure A x)
  smooth U ho X t hX ht := C.smooth U ho _ _ (smoothJ A ho hX) ht
  clifford x v w := by
    simpa only [LinearMap.comp_apply,hk.1] using
      C.clifford x (complexStructure A x v) (complexStructure A x w)
  skew x v := C.skew x (complexStructure A x v)
  compatible U ho X t hX ht x hx v := by
    have e := C.compatible U ho (J A X) t (smoothJ A ho hX) ht x hx v
    rw [parallelJ A g hk ho hX hx] at e
    exact e

include hk in
lemma rotatedSwap (hp : x ∈ (A.chart p).source) (i j : Space A.n) :
    christ A g p x (Complex.I • i) j = christ A g p x (Complex.I • j) i := by
  have he (u w : Space A.n) : christ A g p x (Complex.I • u) w =
      complexStructure A x (christ A g p x w u) := by
    have eq : Kahler.field A p (Complex.I • u) =ᶠ[nhds x] J A (Kahler.field A p u) := by
      filter_upwards [(A.chart p).open_source.mem_nhds hp] with y hy
      exact vectorJ A hy u
    refine (fieldSwap A g hp (Complex.I • u) w).trans ?_
    rw [nabla_congr g _ eq]
    exact parallelJ A g hk (Y := Kahler.field A p u) (A.chart p).open_source
      (chartField p u) hp _
  rw [he i j,he j i]
  exact congrArg (complexStructure A x) (fieldSwap A g hp j i)

lemma divergenceAdd {X Y : TangentField M}
    (hX : VectorFieldOn M univ X) (hY : VectorFieldOn M univ Y) (x : M) :
    divergence g (X + Y) x = divergence g X x + divergence g Y x := by
  have e (v : Tangent M x) :
      leviCivita g (X+Y) x v = leviCivita g X x v + leviCivita g Y x v := by
    have t := nabla_add_right g (diff_extend v) (diff_of_smooth isOpen_univ (mem_univ x) hX)
      (diff_of_smooth isOpen_univ (mem_univ x) hY)
    simpa only [nabla,extend_self] using t
  simp only [divergence,traceMetric,e,map_add,LinearMap.add_apply,mul_add,Finset.sum_add_distrib]

lemma integrateDiv (hc : Closed M) (X : TangentField M) (hX : VectorFieldOn M univ X) :
    ∃ G : P202.MetricData.RiemannianMetric M.presentation,
      Transport.Matches g G ∧ P202.GreenData.IntegralZero G (divergence g X) := by
  obtain ⟨G,hG,B,hB⟩ := Transport.existence g
  let Y : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field X, fun x => (Transport.smooth_genome isOpen_univ X).mp hX x (mem_univ x)⟩
  let _ := hc.1
  obtain ⟨f,hf,he⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless G B hB
    ((Support.Integration.boundary_eq M).trans hc.2) Y isClosed_closure.isCompact
  refine ⟨G,hG,f,fun x => (hf x).trans ?_,he⟩
  exact Support.Integration.divergenceComparison M g G hG B Y X
    (fun y => Transport.nabla_eq g G B hG hB isOpen_univ hX (mem_univ y)) x

lemma formal (hk : IsKahler A g) :
    adjoint C (split C (rotate C hk) b) (split C (rotate C hk) (star b)) := by
  intro s t L
  let proj (z : ℂ) := L.comp ((ContinuousLinearMap.mul ℝ ℂ) z)
  obtain ⟨X,hX,_,ex⟩ := (symmetry C s t (proj a)).1
  obtain ⟨Y,hY,_,ey⟩ := (symmetry (rotate C hk) s t (proj b)).1
  have eq : divergence g (X + Y) = fun x =>
      L (C.h.h x (split C (rotate C hk) b s.val x) (t.val x) -
        C.h.h x (s.val x) (split C (rotate C hk) (star b) t.val x)) := by
    funext x
    rw [divergenceAdd hX hY,ex,ey,split,split,pairSplit,map_add]
    rfl
  rw [← eq]
  exact integrateDiv C.closed _ (hX.add_section hY)

lemma exteriorSum (hk : IsKahler A g) (d : Frame M x) (ho : orthonormal g x d) :
    split C (rotate C hk) b s.val x =
      ∑ j, wedge A C x (d j) (covD C.D s.val x (d j)) := by
  rw [split,diracOrtho C _ d ho,diracOrtho (rotate C hk) _ d ho,
    Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wedge,LinearMap.smul_apply,LinearMap.sub_apply,b,← smul_smul,neg_smul,
    smul_neg,smul_sub]
  rw [sub_eq_add_neg]
  rfl

theorem dolDirac : identity := by
  intro M A g hk W T H h D hd C F
  let R := rotate C hk
  refine ⟨split C R b,split C R (star b),formal C hk,?_⟩
  intro s
  have sm := smoothSplit C R b s.val (diracSmooth C isOpen_univ s.property)
    (diracSmooth R isOpen_univ s.property)
  refine ⟨sm,smoothSplit C R _ _ (diracSmooth C isOpen_univ s.property)
    (diracSmooth R isOpen_univ s.property),?_,?_,reconstruct C R s.val⟩
  · intro x
    obtain ⟨d,ho⟩ := frameExists g x
    rw [exteriorSum C s hk d ho,map_sum]
    exact Finset.sum_eq_zero fun j _ => F.zero _ _ _
  · intro q
    refine ⟨F.smooth q s,F.smooth (q+1) ⟨_,sm⟩,?_⟩
    intro p l x hx r v u
    obtain ⟨d,ho⟩ := frameExists g x
    have hc := (chernInFrame H h l x hx.2 _).mpr rfl
    unfold coefficient
    rw [(A.chart p).left_inv hx.1]
    dsimp only [R]
    rw [F.evaluate,exteriorSum C s hk d ho]
    exact chartSum C F H h s hd hx.1 hx.2 hc (fieldSwap A g hx.1)
      (rotatedSwap hk hx.1) d ho v u r

end IndexGeometry.GEO12.C0504

open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.C0504.Direct
open Geometry Spin Forms Kahler Set
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {D : W.Connection} {x : M} {U : Set M} {q : ℕ}
  {u : BundleForm W q} {w : BundleForm W (q+1)} (h : W.Metric)

def lpair (x : M) (v : W.fiber x) : W.fiber x →ₗ[ℂ] ℂ where
  toFun z := h.h x z v
  map_add' z t := h.add x z t v
  map_smul' c z := h.linear x c z v

def rpair (x : M) (v : W.fiber x) : W.fiber x →ₛₗ[starRingEnd ℂ] ℂ where
  toFun z := h.h x v z
  map_add' z t := by rw [h.hermitian x _ v,h.add,star_add,← h.hermitian,← h.hermitian]
  map_smul' c z := by rw [h.hermitian x _ v,h.linear,star_mul,← h.hermitian,mul_comm]; rfl

lemma swapSlot {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {B : Type} [AddCommGroup B] (j : ι) (F : (ι → κ) → κ → B) :
    ∑ t, ∑ k, F t k = ∑ t, ∑ k, F (Function.update t j k) (t j) := by
  let f : (ι → κ) × κ → (ι → κ) × κ := fun p => (Function.update p.1 j p.2,p.1 j)
  have hf : Function.Involutive f := by intro p; simp [f]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Equiv.ofBijective f hf.bijective) (Function.uncurry F)).symm

lemma skewSum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (j : ι) (B : κ → κ → ℝ) (hs : ∀ i k, B i k = -B k i)
    (F : (ι → κ) → (ι → κ) → ℝ) :
    (∑ t, ∑ k, B (t j) k * F (Function.update t j k) t) =
      -∑ t, ∑ k, B (t j) k * F t (Function.update t j k) := by
  rw [swapSlot j (fun t k => B (t j) k * F (Function.update t j k) t)]
  simp only [Function.update_self,Function.update_idem,Function.update_eq_self]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by rw [hs,neg_mul]

lemma signMove (i : Fin (q+1)) (r : Fin (q+1) → Tangent M x) (z : W.fiber x) :
    h.h x (((-1 : ℂ)^i.val) • z) (w x r) =
      h.h x z (w x (Matrix.vecCons (r i) (i.removeNth r))) := by
  have e := (w x).neg_one_pow_smul_map_insertNth i (r i) (i.removeNth r)
  rw [Fin.insertNth_removeNth,Function.update_eq_self,← Int.cast_smul_eq_zsmul ℂ] at e
  change _ = rpair h x z _
  rw [← e,map_smulₛₗ,h.linear]
  simp [rpair]

lemma altPair (b : Frame M x) (T : Tangent M x → (Fin q → Tangent M x) → W.fiber x)
    (v : BundleForm W (q+1))
    (hv : ∀ r, v x r = ∑ i : Fin (q+1), (-1:ℂ)^i.val • T (r i) (i.removeNth r)) :
    metric h v w x b = (q.factorial:ℂ)⁻¹ *
      ∑ j, ∑ t : Fin q → Fin M.dim,
        h.h x (T (b j) (b ∘ t)) (w x (Matrix.vecCons (b j) (b ∘ t))) := by
  let G (z : Fin M.dim) (t : Fin q → Fin M.dim) :=
    h.h x (T (b z) (b ∘ t)) (w x (Matrix.vecCons (b z) (b ∘ t)))
  have he (i : Fin (q+1)) :
      (∑ t : Fin (q+1) → Fin M.dim, G (t i) (i.removeNth t)) = ∑ j, ∑ t, G j t := by
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin M.dim) i).symm
      (Function.uncurry G)
  unfold metric
  have e (r : Fin (q+1) → Fin M.dim) :
      h.h x (v x (b ∘ r)) (w x (b ∘ r)) = ∑ i, G (r i) (i.removeNth r) := by
    change lpair h x _ _ = _
    rw [hv,map_sum]
    exact Finset.sum_congr rfl fun i _ => signMove h i (b ∘ r) _
  simp only [e]
  rw [Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.factorial_succ,Nat.cast_mul]
  change _ = (q.factorial:ℂ)⁻¹ * ∑ j, ∑ t, G j t
  have hn : ((q+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hn]

lemma antiHead (hw : anti A w) (p : Tangent M x) (r : Fin q → Tangent M x) :
    w x (Matrix.vecCons (complexStructure A x p) r) =
      (-Complex.I) • (@id (W.fiber x) (w x (Matrix.vecCons p r))) := by
  have e := hw x (Matrix.vecCons p r) 0
  convert e using 2
  funext i
  cases i using Fin.cases <;> simp

lemma sumProj (b : Frame M x) (hw : anti A w)
    (he : ∀ v, ∑ i, g.g x (b i) v • b i = v)
    (hs : ∀ v z, g.g x v (complexStructure A x z) = -g.g x z (complexStructure A x v))
    (p : Tangent M x) (r : Fin q → Tangent M x) (a : W.fiber x) :
    (∑ k, h.h x ((((g.g x p (b k):ℂ) + Complex.I *
      g.g x p (complexStructure A x (b k))) / 2) • a)
      (w x (Matrix.vecCons (b k) r))) = h.h x a (w x (Matrix.vecCons p r)) := by
  let := Module.restrictScalars ℝ ℂ (W.fiber x)
  let F : Tangent M x →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun (t : ℝ) (v : Tangent M x) =>
      t • h.h x a (w x (Matrix.vecCons v r)))
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => mul_smul _ _ _)
      (by
        intro t v z
        change t • rpair h x a (((w x).curryLeft (v+z)) r) = _
        rw [map_add,add_apply,map_add,smul_add]
        rfl)
      (by
        intro c t v
        change t • rpair h x a (((w x).curryLeft (c • v)) r) = _
        rw [map_smul,smul_apply]
        change t • rpair h x a ((c:ℂ) • _) = _
        rw [map_smulₛₗ,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,
          Complex.coe_smul,smul_comm t c]
        rfl) 1
  have ef (v) : F v = h.h x a (w x (Matrix.vecCons v r)) := one_smul ℝ _
  have e (v) : ∑ i, (g.g x (b i) v : ℂ) * F (b i) = F v := by
    simpa only [map_sum,map_smul,Complex.real_smul] using congrArg F (he v)
  have ej : F (complexStructure A x p) = Complex.I * F p := by
    rw [ef,ef,antiHead hw]
    change rpair h x a _ = _
    rw [map_smulₛₗ]
    simp [rpair]
  simp only [h.linear,hs p,g.symm x p,← ef,Complex.ofReal_neg]
  simp only [div_eq_mul_inv,add_mul,mul_assoc,neg_mul,mul_neg,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum]
  simp only [← mul_assoc]
  ring_nf
  rw [← Finset.sum_mul,← Finset.sum_mul,e,e,ej]
  linear_combination -F p / 2 * Complex.I_sq

lemma upPair (b : Frame M x) (hw : anti A w)
    (he : ∀ v, ∑ i, g.g x (b i) v • b i = v)
    (hs : ∀ v z, g.g x v (complexStructure A x z) = -g.g x z (complexStructure A x v))
    (v : BundleForm W (q+1)) (hv : ∀ r, v x r = up A g D u x b r) :
    metric h v w x b = (q.factorial:ℂ)⁻¹ *
      ∑ j, ∑ t : Fin q → Fin M.dim,
        h.h x (deriv g D u x (b j) (b ∘ t)) (w x (Matrix.vecCons (b j) (b ∘ t))) := by
  let T (z : Tangent M x) (r : Fin q → Tangent M x) := ∑ j,
    (((g.g x (b j) z:ℂ) + Complex.I * g.g x (b j) (complexStructure A x z)) / 2) •
      deriv g D u x (b j) r
  rw [altPair h b T v (by
    intro r
    rw [hv,up,Finset.sum_comm]
    simp only [T,Finset.smul_sum,mul_smul])]
  congr 1
  rw [Finset.sum_comm,Finset.sum_comm (f := fun j t =>
    h.h x (deriv g D u x (b j) (b ∘ t)) (w x (Matrix.vecCons (b j) (b ∘ t))))]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∑ k, lpair h x _ (T (b k) _)) = _
  simp only [T,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sumProj h b hw he hs _ _ _

def unpack (v : BiForm W 0 q) : BundleForm W q := fun x =>
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := ℝ) (M'' := Tangent M x)
    (ι := Fin 0)).symm.toLinearMap.compAlternatingMap (v x)

lemma bi_unpack (v : BiForm W 0 q) : bi (unpack v) = v := by
  funext y
  ext z r
  exact congrArg (v y z) (Subsingleton.elim _ _)

lemma biSm (hu : SmoothForm u) (ha : anti A u) : SmoothBiForm A (bi u) :=
  ⟨fun V ho X _ hX _ => hu V ho X hX,fun x r _ => ⟨ha x r,fun j => Fin.elim0 j⟩⟩

open TensorCalculus Transport.Native ParallelFrames DeRhamSquare
open scoped Topology

lemma sep {a b : W.fiber x}
    (he : ∀ v, Complex.reCLM (h.h x a v) = Complex.reCLM (h.h x b v)) : a = b := by
  by_contra hn
  have hp := h.positive x (a-b) (sub_ne_zero.mpr hn)
  have hz : Complex.reCLM (lpair h x (a-b) (a-b)) = 0 := by
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr (he _)
  exact hp.ne' hz

lemma deltaEq (g : RiemannianMetric M) (ho : IsOpen U) (hx : x ∈ U)
    {Y : TangentField M} (hy : VectorFieldOn M U Y) (p : Tangent M x) :
    delta x p Y = leviCivita g Y x p - leviCivita g (extend x (Y x)) x p := by
  have e := torsionFree M g _ (ho.inter (isOpen_extChartAt_source x))
    _ _ ((extend_smooth x p).mono inter_subset_right) (hy.mono inter_subset_left) x
      ⟨hx,mem_extChartAt_source x⟩
  have k := (coordinate_nabla_swap g (x := x) p (Y x)).eq_of_nhds
  simp only [nabla,extend_self] at k e
  rw [delta,← e, k]

/-- Test the connection rule against a smooth germ with arbitrary fiber value.
The scalar chain rule supplies the changes of all argument fields. -/
lemma tensor (g : RiemannianMetric M) (hc : Integration.Compatible D h)
    (hu : SmoothForm u) (ho : IsOpen U) (hx : x ∈ U)
    (X : Fin q → TangentField M) (hX : ∀ i, VectorFieldOn M U (X i)) (p : Tangent M x) :
    deriv g D u x p (fun i => X i x) =
      covD D (fun y => u y (fun i => X i y)) x p -
        ∑ i, u x (Function.update (fun j => X j x) i (leviCivita g (X i) x p)) := by
  apply sep h
  intro z
  obtain ⟨t,ht⟩ := globalGerm (W.opened x) (W.covers x)
    (show W.SectionOn (W.patch x) (fun y => (W.coord x y).symm (W.coord x x z))
      from fun a i => (W.transition a x _ i).mono (fun _ e => ⟨e.2,e.1⟩))
  have hz : t.val x = z := ht.self_of_nhds.trans (LinearEquiv.symm_apply_apply _ _)
  let L := Complex.reCLM
  let F (y : M) := L.toLinearMap.comp ((lpair h y (t.val y)).restrictScalars ℝ)
  let a : ScalarForm M ℝ q := fun y => (F y).compAlternatingMap (u y)
  have hr : (scalarCalc M ℝ).Regular a := by
    intro V hv Y hy
    exact L.contMDiff.comp_contMDiffOn (h.smooth V hv _ _ (hu V hv Y hy)
      (fun a i => (t.property a i).mono fun _ hz => ⟨mem_univ _,hz.2⟩))
  have E := (scalarCalc M ℝ).chain scalar_product ho hx hr X hX p
  let r := fun i => X i x
  let Y := fun i => extend x (r i)
  have hp {V : Set M} (hv : IsOpen V) (hy : x ∈ V) (Z : Fin q → TangentField M)
      (hs : ∀ i, VectorFieldOn M V (Z i)) :=
    localCompatible hc hv hy (hu V hv Z hs)
      (show W.SectionOn V t.val from fun a i => (t.property a i).mono
        fun _ hz => ⟨mem_univ _,hz.2⟩) L p
  change d (fun y => L (h.h y (u y (fun i => X i y)) (t.val y))) x p =
    d (fun y => L (h.h y (u y (fun i => Y i y)) (t.val y))) x p +
      ∑ i, F x (u x (Function.update r i (delta x p (X i)))) at E
  rw [hp ho hx X hX, hp (isOpen_extChartAt_source x) (mem_extChartAt_source x) Y
    (fun i => extend_smooth x _)] at E
  have ed (i) : u x (Function.update r i (delta x p (X i))) =
      u x (Function.update r i (leviCivita g (X i) x p)) -
      u x (Function.update r i (leviCivita g (Y i) x p)) := by
    rw [deltaEq g ho hx (hX i)]
    exact (u x).toMultilinearMap.map_update_sub _ _ _ _
  simp only [Y,extend_self,ed,map_sub,Finset.sum_sub_distrib] at E
  rw [← hz]
  change F x (deriv g D u x p r) = F x (_ - _)
  rw [deriv,map_sub,map_sub,map_sum,map_sum]
  change F x (covD D (fun y => u y (fun i => X i y)) x p) + _ =
    F x (covD D (fun y => u y (fun i => extend x (r i) y)) x p) + _ + _ at E
  unfold r at *
  linarith only [E]

def dLinear (g : RiemannianMetric M) (D : W.Connection) (u : BundleForm W q)
    (x : M) (v : Fin q → Tangent M x) :
    letI := Module.restrictScalars ℝ ℂ (W.fiber x)
    Tangent M x →ₗ[ℝ] W.fiber x :=
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  (show Tangent M x →ₗ[ℝ] W.fiber x from
  D.D (fun y => u y (fun i => extend x (v i) y)) x) -
    ∑ i, ((u x).toMultilinearMap.toLinearMap v i).comp (leviLinear g (diff_extend (v i)))

lemma dLinear_apply (p : Tangent M x) (v : Fin q → Tangent M x) :
    dLinear g D u x v p = deriv g D u x p v := by
  rw [dLinear,LinearMap.sub_apply,LinearMap.sum_apply]
  rfl

open Support.DolbeaultSquare
open private chartInv chartField coeffDiff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare

lemma alternate (d : Frame M x) (hd : orthonormal g x d)
    (v : Fin (q+1) → Tangent M x) :
    up A g D u x d v =
    ∑ i : Fin (q+1), (-1 : ℂ)^i.val • ((2 : ℂ)⁻¹ •
      (deriv g D u x (v i) (i.removeNth v) +
        Complex.I • deriv g D u x (complexStructure A x (v i)) (i.removeNth v))) := by
  have e (r : Fin q → Tangent M x) (p : Tangent M x) :
      (∑ j, (g.g x (d j) p:ℂ) • deriv g D u x (d j) r) = deriv g D u x p r := by
    have z := congrArg (dLinear g D u x r) (expand d hd p)
    rw [map_sum] at z
    simp only [map_smul,dLinear_apply] at z
    exact z
  rw [up,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_inv_mul,mul_smul,add_smul,smul_add,Finset.sum_add_distrib,
    ← Finset.smul_sum,e]

section
variable (H : HolomorphicBundle A W) (s : BundleForm W q)
  (hs₀ : SmoothForm s) (ha₀ : anti A s) (hc₀ : Integration.Compatible D h) {p l : M}

def slot (A : ComplexAtlas M) (p : M) (v : Fin q → Space A.n) : Sec W :=
  fun y => s y (chartVector A p y ∘ v)

include hs₀ in
lemma slotSmooth (p : M) (v : Fin q → Space A.n) :
    W.SectionOn (A.chart p).source (slot s A p v) :=
  hs₀ _ (A.chart p).open_source (fun i y => chartVector A p y (v i))
    (fun i => chartField p (v i))

include hs₀ ha₀ in
lemma coordDeriv (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    diff (fun y => H.coord l y (slot s A p v y) r) x (chartVector A p x w) =
      fderiv ℝ (coefficient H (bi s) p l r v u) (A.chart p x) w := by
  let f := coefficient H (bi s) p l r v u
  have hf := (coeffDiff H _ (biSm hs₀ ha₀) p l x hp hl r v u).differentiableAt (by simp)
  have e : (fun y => H.coord l y (slot s A p v y) r) =ᶠ[nhds x] f ∘ A.chart p := by
    filter_upwards [(A.chart p).open_source.mem_nhds hp] with y hy
    simp only [f,Function.comp_apply,coefficient,slot]
    rw [(A.chart p).left_inv hy]
    rfl
  unfold diff
  rw [e.mfderiv_eq]
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (f ∘ A.chart p) x (chartVector A p x w)) = _
  rw [mfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr hf)
    (((A.smooth p).contMDiffAt ((A.chart p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ f (A.chart p x)) (pushInverse A hp w)

def corrections (A : ComplexAtlas M) (p x : M) (B : Space A.n → Space A.n → Tangent M x)
    (w : Space A.n) (v : Fin q → Space A.n) :=
  ∑ j, s x (Function.update (chartVector A p x ∘ v) j (B w (v j)))

lemma cancelCorrections (hp : x ∈ (A.chart p).source)
    (B : Space A.n → Space A.n → Tangent M x) (hs : ∀ u w, B u w = B w u)
    (v : Fin (q+1) → Space A.n) (r : Fin W.rank) (l : M) :
    (∑ i : Fin (q+1), (-1:ℂ)^i.val *
      H.coord l x (corrections s A p x B (v i) (i.removeNth v)) r) = 0 := by
  let f := leftAlt (localForm H (bi s) p l (A.chart p x)) r Fin.elim0
  have he (w : Fin q → Space A.n) :
      f w = H.coord l x (s x (chartVector A p x ∘ w)) r := by
    change coefficient H (bi s) p l r w Fin.elim0 (A.chart p x) = _
    unfold coefficient
    rw [(A.chart p).left_inv hp]
    rfl
  have hc := cancelSlots f id (fun u w => push A p x (B u w))
    (fun u w => by rw [hs]) v
  simp only [Function.id_comp,he,Function.comp_update] at hc
  have inv (u : Tangent M x) : chartVector A p x (push A p x u) = u := by
    exact (chartInv p x hp).inverse_apply_eq.mpr rfl
  simp only [inv] at hc
  simpa only [corrections,map_sum,Finset.sum_apply] using hc

include hs₀ ha₀ in
lemma antiSlot (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    H.coord l x (covD D (slot s A p v) x (chartVector A p x w)) r +
    Complex.I * H.coord l x (covD D (slot s A p v) x
      (complexStructure A x (chartVector A p x w))) r =
      2 * antiDerivative (coefficient H (bi s) p l r v u) (A.chart p x) w := by
  have e := hd l _ (A.chart p).open_source _ (slotSmooth s hs₀ p v) x ⟨hp,hl⟩
  have z := coordDeriv H s hs₀ ha₀ hp hl v u r (Complex.I • w)
  rw [vectorJ A hp] at z
  rw [e,e]
  dsimp only
  rw [(hc _).2,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,antiDerivative,
    ← coordDeriv H s hs₀ ha₀ hp hl v u r w,← z]
  unfold diff
  simp only [id, mul_add,← mul_assoc, Complex.I_mul_I]
  ring

include hs₀ ha₀ hc₀
lemma oneSlot (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (v : Fin q → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) (w : Space A.n) :
    H.coord l x ((2:ℂ)⁻¹ •
      (deriv g D s x (chartVector A p x w) (chartVector A p x ∘ v) +
      Complex.I • deriv g D s x (complexStructure A x (chartVector A p x w)) (chartVector A p x ∘ v))) r =
    antiDerivative (coefficient H (bi s) p l r v u) (A.chart p x) w -
      (2:ℂ)⁻¹ * H.coord l x (corrections s A p x (christ A g p x) w v) r -
      (Complex.I / 2) * H.coord l x
        (corrections s A p x (fun i => christ A g p x (Complex.I • i)) w v) r := by
  have e (z : Space A.n) :
      deriv g D s x (chartVector A p x z) (chartVector A p x ∘ v) =
        covD D (slot s A p v) x (chartVector A p x z) -
          corrections s A p x (christ A g p x) z v :=
    tensor h g hc₀ hs₀ (A.chart p).open_source hp
      (fun i y => chartVector A p y (v i)) (fun i => chartField p (v i)) _
  have ez := e (Complex.I • w)
  rw [vectorJ A hp] at ez
  rw [e w,ez]
  simp only [map_smul,map_add,map_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  change _ = _ - _ - (Complex.I / 2) * H.coord l x
    (corrections s A p x (christ A g p x) (Complex.I • w) v) r
  linear_combination (1/2 : ℂ) * antiSlot h H s hs₀ ha₀ hd hp hl hc v u r w

lemma chartSum (hd : Represents H D (fun l => form A (gramH H h l)))
    (hp : x ∈ (A.chart p).source) (hl : x ∈ H.patch l)
    (hc : ChernAt A (gramH H h l) x (form A (gramH H h l) x))
    (hs : ∀ i j, christ A g p x i j = christ A g p x j i)
    (hj : ∀ i j, christ A g p x (Complex.I • i) j = christ A g p x (Complex.I • j) i)
    (d : Frame M x) (ho : orthonormal g x d)
    (v : Fin (q+1) → Space A.n) (u : Fin 0 → Space A.n) (r : Fin W.rank) :
    H.coord l x (up A g D s x d (chartVector A p x ∘ v)) r =
      rhs H (bi s) p l x v u r := by
  rw [alternate d ho,map_sum,Finset.sum_apply]
  have he (i : Fin (q+1)) :
      i.removeNth (chartVector A p x ∘ v) = chartVector A p x ∘ i.removeNth v := rfl
  simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  have t := cancelCorrections H s hp _ hs v r l
  have z := cancelCorrections H s hp (fun i => christ A g p x (Complex.I • i)) hj v r l
  unfold rhs
  rw [← sub_zero (∑ i : Fin (q+1), (-1:ℂ)^i.val * antiDerivative _ _ _),
    ← sub_zero (_ - 0)]
  conv_rhs =>
    lhs; rhs; rw [← mul_zero ((2:ℂ)⁻¹),← t,Finset.mul_sum]
  conv_rhs =>
    rhs; rw [← mul_zero (Complex.I / 2),← z,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z1 := oneSlot (g := g) h H s hs₀ ha₀ hc₀ hd hp hl hc (i.removeNth v) u r (v i)
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at z1
  rw [z1]
  ring

end
open Support.CompatibleDirac Support.HodgeAdjoint

/-- A field with prescribed value and zero covariant derivative in one direction. -/
lemma normal (g : RiemannianMetric M) (hm : Closed M) (p v : Tangent M x) :
    ∃ X : TangentField M, VectorFieldOn M (extChartAt M.model x).source X ∧
      X x = v ∧ leviCivita g X x p = 0 := by
  by_cases hp : p = 0
  · subst p
    exact ⟨_,extend_smooth x v,extend_self x v,map_zero (leviLinear g (diff_extend v))⟩
  let ξ : Cotangent M x := (g.g x p p)⁻¹ • g.g x p
  obtain ⟨f,hf,hz,he⟩ := Support.phases hm x ξ
  let r := Complex.imCLM ∘ f
  have hr : ScalarOn M univ r := Complex.imCLM.contMDiff.comp_contMDiffOn hf
  have er : r x = 0 := by simp [r,hz]
  have dr : d r x p = 1 := by
    have e := dir_post Complex.imCLM (hf.contMDiffAt (by simp : univ ∈ 𝓝 x)) p
    change Complex.imCLM (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x p)) = d r x p at e
    rw [← e,he]
    simp [ξ, (g.positive x p hp).ne']
  let z := leviCivita g (extend x v) x p
  have hs := (hr.mono (subset_univ (extChartAt M.model x).source)).smul_section (extend_smooth x z)
  refine ⟨extend x v - r • extend x z, (extend_smooth x v).sub_section hs,?_,?_⟩
  · simp [extend_self,er]
  · have e := nabla_sub_right g (diff_extend p) (diff_extend v)
      (diff_of_smooth (isOpen_extChartAt_source x) (mem_extChartAt_source x) hs)
    rw [nabla_leibniz g (diff_scalar_on isOpen_univ (mem_univ x) hr) (diff_extend p)
      (diff_extend z)] at e
    simpa only [nabla,act,extend_self,dr,er,zero_smul,one_smul,add_zero,z,sub_self] using e

lemma dConst (ho : IsOpen U) (hx : x ∈ U) {s : Sec W} (hs : W.SectionOn U s)
    (p : Tangent M x) (c : ℂ) :
    covD D (fun y => c • s y) x p = c • covD D s x p := by
  have e := D.leibniz U ho (fun _ => c) s contMDiffOn_const hs x hx p
  rw [mfderiv_const] at e
  change _ = (0:ℂ) • s x + c • covD D s x p at e
  rw [zero_smul,zero_add] at e
  exact e

section
variable (g : RiemannianMetric M) (hc : Integration.Compatible D h)
    (hm : Closed M) (hu : SmoothForm u)

include hc hu in
lemma evalNormal (p : Tangent M x) (X : Fin q → TangentField M)
    (hs : ∀ j, VectorFieldOn M (extChartAt M.model x).source (X j))
    (hz : ∀ j, leviCivita g (X j) x p = 0) :
    deriv g D u x p (fun i => X i x) =
      covD D (fun y => u y (fun j => X j y)) x p := by
  rw [tensor h g hc hu (isOpen_extChartAt_source x) (mem_extChartAt_source x) X hs]
  simp only [hz,AlternatingMap.map_update_zero,Finset.sum_const_zero,sub_zero]

include hc hu hm in
lemma normalSlot (p : Tangent M x) (r : Fin q → Tangent M x) (i : Fin q) :
    ∃ s : TangentField M → Sec W,
      (∀ Y, VectorFieldOn M (extChartAt M.model x).source Y →
        leviCivita g Y x p = 0 → deriv g D u x p (Function.update r i (Y x)) =
          covD D (s Y) x p) ∧
      (∀ Y, VectorFieldOn M (extChartAt M.model x).source Y →
        W.SectionOn (extChartAt M.model x).source (s Y)) ∧
      (∀ Y Z y, s (Y+Z) y = s Y y + s Z y) ∧
      (∀ (c : ℝ) Y y, s (c • Y) y = (c:ℂ) • s Y y) ∧
      ∀ A, anti A u → ∀ Y y, s (J A Y) y = (-Complex.I) • s Y y := by
  choose X hs he hz using fun j => normal g hm p (r j)
  let s (Y : TangentField M) : Sec W := fun y =>
    u y (Function.update (fun j => X j y) i (Y y))
  have e (Y : TangentField M) (y : M) :
      (fun j => Function.update X i Y j y) =
        Function.update (fun j => X j y) i (Y y) := by
    funext j
    by_cases h : j=i <;> simp [h]
  have hy (Y : TangentField M) (hY : VectorFieldOn M (extChartAt M.model x).source Y)
      (j) : VectorFieldOn M (extChartAt M.model x).source (Function.update X i Y j) := by
    by_cases h : j=i
    · simpa [h] using hY
    · simpa [h] using hs j
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro Y hY hZ
    have eq := evalNormal h g hc hu p _ (hy Y hY) (fun j => by
      by_cases hj : j=i
      · simpa [hj] using hZ
      · simpa [hj] using hz j)
    simp only [e,he] at eq
    exact eq
  · intro Y hY
    have H := hu _ (isOpen_extChartAt_source x) _ (hy Y hY)
    simp only [e] at H
    exact H
  · intro Y Z y
    exact (u y).map_update_add _ _ _ _
  · intro c Y y
    exact (u y).map_update_smul _ _ c _
  · intro A ha Y y
    have H := ha y (Function.update (fun j => X j y) i (Y y)) i
    rw [Function.update_self,Function.update_idem] at H
    exact H

def dAlt (hc : Integration.Compatible D h) (hm : Closed M) (hu : SmoothForm u)
    (p : Tangent M x) : Alt ℂ (W.fiber x) x q := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  let d₀ : DecidableEq (Fin q) := inferInstance
  refine { toFun := deriv g D u x p
           map_update_add' := ?_
           map_update_smul' := ?_
           map_eq_zero_of_eq' := ?_ }
  · intro dec r i a b
    have eqd := Subsingleton.elim dec d₀
    subst dec
    obtain ⟨s,e,H,add,_⟩ := normalSlot h g hc hm hu p r i
    obtain ⟨X,hX,rfl,hx'⟩ := normal g hm p a
    obtain ⟨Y,hY,rfl,hy'⟩ := normal g hm p b
    have eq := nabla_add_right g (diff_extend p) (diff_of_smooth ho hx hX)
      (diff_of_smooth ho hx hY)
    simp only [nabla,extend_self,hx',hy',add_zero] at eq
    erw [e (X+Y) (hX.add_section hY) eq,e X hX hx',e Y hY hy',funext (add X Y)]
    exact LinearMap.congr_fun (D.add _ ho _ _ (H X hX) (H Y hY) x hx) _
  · intro dec r i c a
    have eqd := Subsingleton.elim dec d₀
    subst dec
    obtain ⟨s,e,H,_,scale,_⟩ := normalSlot h g hc hm hu p r i
    obtain ⟨X,hX,rfl,hx'⟩ := normal g hm p a
    have eq := nabla_leibniz g (f := fun _ => c) mdifferentiableAt_const (diff_extend p)
      (diff_of_smooth ho hx hX)
    simp only [nabla,extend_self,hx',act,d,mfderiv_const,zero_apply,
      zero_smul,smul_zero,add_zero] at eq
    erw [e (c • X) ((contMDiffOn_const (c := c)).smul_section hX) eq,e X hX hx',
      funext (scale c X),dConst ho hx (H X hX)]
    rfl
  · intro r i j he hn
    choose X hs hv hz using normal g hm p
    have e := evalNormal h g hc hu p (X ∘ r) (fun i => hs _) (fun i => hz _)
    simp only [Function.comp_apply,hv] at e
    have z : (fun y => u y (fun j => X (r j) y)) = (0 : Sec W) :=
      funext fun y => (u y).map_eq_zero_of_eq _ (by rw [he]) hn
    have h0 : W.SectionOn (extChartAt M.model x).source 0 := by
      intro a k
      simp only [Pi.zero_apply,map_zero]
      exact contMDiffOn_const
    have ez := dConst (D := D) ho hx h0 p 0
    simp only [Pi.zero_apply,smul_zero,zero_smul] at ez
    rw [e,z]
    exact ez

include hc hm hu in
lemma derivAnti (hk : IsKahler A g) (ha : anti A u) (p : Tangent M x)
    (r : Fin q → Tangent M x) (i : Fin q) :
    deriv g D u x p (Function.update r i (complexStructure A x (r i))) =
      (-Complex.I) • deriv g D u x p r := by
  obtain ⟨s,e,H,_,_,aj⟩ := normalSlot h g hc hm hu p r i
  obtain ⟨X,hX,ex,hx'⟩ := normal g hm p (r i)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have eq := parallelJ A g hk ho hX hx p
  rw [hx',map_zero] at eq
  have z := e X hX hx'
  rw [ex,Function.update_eq_self] at z
  have j := e (J A X) (smoothJ A ho hX) eq
  rw [funext (aj A ha X),dConst ho hx (H X hX),← z] at j
  simpa only [J,ex] using j
end

lemma traceDown (hc : Integration.Compatible D h) (hm : Closed M) (hw : SmoothForm w)
    (b c : Frame M x) (hb : orthonormal g x b) (hc' : orthonormal g x c)
    (r : Fin q → Tangent M x) : down g D w x b r = down g D w x c r := by
  let := Module.restrictScalars ℝ ℂ (W.fiber x)
  apply sep h
  intro z
  let L := Complex.reCLM.toLinearMap.comp ((lpair h x z).restrictScalars ℝ)
  let B : Tangent M x →ₗ[ℝ] Cotangent M x := LinearMap.mk₂ ℝ
    (fun p v => L (deriv g D w x p (Matrix.vecCons v r)))
    (by intro p t v; simp only [← dLinear_apply,map_add])
    (by intro a p v; simp only [← dLinear_apply,map_smul])
    (by
      intro p v t
      change L (((dAlt h g hc hm hw p).curryLeft (v+t)) r) = _
      rw [map_add,add_apply,map_add]
      rfl)
    (by
      intro a p v
      change L (((dAlt h g hc hm hw p).curryLeft (a • v)) r) = _
      rw [map_smul,smul_apply,map_smul]
      rfl)
  change L (down g D w x b r) = L (down g D w x c r)
  simp only [down,map_neg,map_sum]
  exact congrArg Neg.neg ((tracePoint b hb B).symm.trans (tracePoint c hc' B))

lemma scalarSum {ι : Type} [Fintype ι] {f : ι → M → ℂ} (ho : IsOpen U)
    (hf : ∀ i, ScalarOn M U (f i)) : ScalarOn M U (fun y => ∑ i, f i y) := by
  intro x hx
  exact (ContMDiffAt.sum fun i _ => (hf i).contMDiffAt (ho.mem_nhds hx)).contMDiffWithinAt

lemma smoothD (hc : Integration.Compatible D h) (hu : SmoothForm u)
    (g : RiemannianMetric M) (ho : IsOpen U)
    {P : TangentField M} (hP : VectorFieldOn M U P)
    (X : Fin q → TangentField M) (hX : ∀ j, VectorFieldOn M U (X j)) :
    W.SectionOn U (fun y => deriv g D u y (P y) (fun j => X j y)) := by
  intro a i
  have h1 := D.smooth U ho _ _ (hu U ho X hX) hP a i
  have h2 (j : Fin q) := hu U ho (Function.update X j (nabla g P (X j)))
    (fun k => by
      by_cases he : k=j
      · subst k
        rw [Function.update_self]
        exact nabla_smooth g ho hP (hX j)
      · rw [Function.update_of_ne he]
        exact hX k) a i
  apply (h1.sub (scalarSum (ho.inter (W.opened a)) h2)).congr
  intro y hy
  simp only [tensor h g hc hu ho hy.1 X hX,map_sub,map_sum,Pi.sub_apply,Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun k => Function.update X j (nabla g P (X j)) k y) =
      Function.update (fun k => X k y) j (leviCivita g (X j) y (P y)) := by
    funext k
    by_cases he : k = j <;> simp [he,nabla]
  rw [e]

lemma consSm {P : TangentField M} (hp : VectorFieldOn M U P)
    {X : Fin q → TangentField M} (hX : ∀ j, VectorFieldOn M U (X j))
    (i : Fin (q+1)) :
    VectorFieldOn M U (fun y => Matrix.vecCons (P y) (fun j => X j y) i) := by
  cases i using Fin.cases
  · exact hp
  · exact hX _

lemma smoothDown (hc : Integration.Compatible D h) (hw : SmoothForm w)
    (t : BundleForm W q)
    (ht : ∀ x b, orthonormal g x b → ∀ r, t x r = down g D w x b r) :
    SmoothForm t := by
  intro U ho X hX a i x hx
  obtain ⟨V,hv,hxv,b,hb,ho'⟩ := localFrameON g x
  let S := U ∩ V
  have hs : IsOpen S := ho.inter hv
  have hB (j) := (hb j).mono (inter_subset_right (s := U))
  have H (j) := smoothD h hc hw g hs (hB j) _
    (consSm (hB j) (fun k => (hX k).mono inter_subset_left)) a i
  have hn := ((scalarSum (hs.inter (W.opened a)) H).neg).contMDiffAt
    ((hs.inter (W.opened a)).mem_nhds (show x ∈ S ∩ W.patch a from ⟨⟨hx.1,hxv⟩,hx.2⟩))
  apply ContMDiffAt.contMDiffWithinAt
  apply hn.congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hxv] with y hy
  simp only [ht y _ (ho' y hy),down,map_neg,map_sum,Pi.neg_apply,Finset.sum_apply]

lemma lower (hk : IsKahler A g) (hc : Integration.Compatible D h) (hm : Closed M)
    (hw : SmoothForm w) (ha : anti A w) :
    ∃ t : BundleForm W q, SmoothForm t ∧ anti A t ∧
      ∀ x b, orthonormal g x b → ∀ r, t x r = down g D w x b r := by
  choose b hb using frameExists g
  let t : BundleForm W q := fun x =>
    -∑ i, (dAlt h g hc hm hw (b x i)).curryLeft (b x i)
  have ht (x : M) (c : Frame M x) (ho : orthonormal g x c) (r : Fin q → Tangent M x) :
      t x r = down g D w x c r := by
    rw [← traceDown h hc hm hw _ _ (hb x) ho]
    simp only [t,neg_apply,sum_apply]
    rfl
  refine ⟨t,smoothDown h hc hw t ht,?_,ht⟩
  intro x r j
  simp only [ht x _ (hb x),down,id,smul_neg,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := derivAnti h g hc hm hw hk ha (b x i) (Matrix.vecCons (b x i) r) j.succ
  simp only [Matrix.vecCons,Fin.cons_succ,← Fin.cons_update] at e
  exact e
variable (L : ℂ →L[ℝ] ℝ)

def realH (x : M) :
    letI := Module.restrictScalars ℝ ℂ (W.fiber x)
    W.fiber x →ₗ[ℝ] W.fiber x →ₗ[ℝ] ℝ :=
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  LinearMap.compRight ℝ L.toLinearMap ∘ₗ Support.HodgeAdjoint.herm h x

def vary (u : BundleForm W q) (b : Frame M x) (P : Fin M.dim → Tangent M x)
    (t : Fin q → Fin M.dim) :=
  ∑ j, u x (Function.update (b ∘ t) j (P (t j)))

/-- The two variations of a contracted slot cancel because the connection
matrix in a moving orthonormal frame is skew. -/
lemma varySkew (a : BundleForm W q) (b : Frame M x) (hb : orthonormal g x b)
    (P : Fin M.dim → Tangent M x)
    (hs : ∀ i j, g.g x (b j) (P i) = -g.g x (b i) (P j)) :
    (∑ t, realH h L x (vary u b P t) (a x (b ∘ t))) =
      -∑ t, realH h L x (u x (b ∘ t)) (vary a b P t) := by
  let := Module.restrictScalars ℝ ℂ (W.fiber x)
  let B (i j) := g.g x (b j) (P i)
  let F (s t : Fin q → Fin M.dim) := realH h L x (u x (b ∘ s)) (a x (b ∘ t))
  have e (v : BundleForm W q) (t : Fin q → Fin M.dim) :
      vary v b P t = ∑ j, ∑ k, B (t j) k • v x (b ∘ Function.update t j k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have z := congrArg ((v x).toMultilinearMap.toLinearMap (b ∘ t) j) (expand b hb (P (t j)))
    simp only [map_sum,map_smul] at z
    simp only [Function.comp_update]
    exact z.symm
  simp only [e,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun t j =>
    ∑ k, B (t j) k * F t (Function.update t j k)),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => skewSum j B hs F

def slice (w : BundleForm W (q+1)) (Y : TangentField M) : BundleForm W q :=
  fun y => (w y).curryLeft (Y y)

def flux (h : W.Metric) (L : ℂ →L[ℝ] ℝ) (u : BundleForm W q) (w : BundleForm W (q+1))
    (x : M) (b : Frame M x) : Cotangent M x where
  toFun p := ∑ t : Fin q → Fin M.dim, realH h L x (u x (b ∘ t))
    (((w x).curryLeft p) (b ∘ t))
  map_add' p z := by simp only [map_add,add_apply,Finset.sum_add_distrib]
  map_smul' c p := by simp only [map_smul,smul_apply,Finset.smul_sum,RingHom.id_apply]

lemma fluxInv (b c : Frame M x) (hb : orthonormal g x b) (hc : orthonormal g x c)
    (p : Tangent M x) : flux h L u w x b p = flux h L u w x c p := by
  have e := congrArg L (frameInvariant h u (slice w (extend x p)) hb hc)
  simp only [Support.HodgeAdjoint.contraction,slice,extend_self,map_sum] at e
  exact e

lemma pairSm (hu : SmoothForm u) (hw : SmoothForm w)
    (ho : IsOpen U) {b : ∀ y : M, Frame M y} (hb : FrameOn M U b)
    {Y : TangentField M} (hy : VectorFieldOn M U Y) (t : Fin q → Fin M.dim) :
    ScalarOn M U (fun y => realH h L y (u y (b y ∘ t)) (slice w Y y (b y ∘ t))) :=
  L.contMDiff.comp_contMDiffOn (h.smooth U ho _ _
    (hu U ho _ (fun i => hb (t i))) (hw U ho _ (consSm hy (fun i => hb (t i)))))

lemma fluxSm (hu : SmoothForm u) (hw : SmoothForm w) (c : ∀ y : M, Frame M y)
    (hc : ∀ y, orthonormal g y (c y)) :
    VectorFieldOn M univ (raised g (fun y => flux h L u w y (c y))) := by
  apply raised_smooth g isOpen_univ
  intro U ho _ Y hy x hx
  obtain ⟨V,hv,hxv,b,hb,ho'⟩ := localFrameON g x
  have hn := (ho.inter hv).mem_nhds (show x ∈ U ∩ V from ⟨hx,hxv⟩)
  have e := ContMDiffAt.sum (t := Finset.univ) fun t _ =>
    (pairSm h L hu hw (ho.inter hv) (b := b) (fun i => (hb i).mono inter_subset_right)
      (hy.mono inter_subset_left) t).contMDiffAt hn
  apply ContMDiffAt.contMDiffWithinAt
  apply e.congr_of_eventuallyEq
  filter_upwards [hn] with y hy'
  exact fluxInv h L _ _ (hc y) (ho' y hy'.2) _

lemma moving (hc : Integration.Compatible D h) (hw : SmoothForm w)
    {b : ∀ y : M, Frame M y} (ho : IsOpen U) (hx : x ∈ U) (hb : FrameOn M U b)
    {Y : TangentField M} (hy : VectorFieldOn M U Y) (t : Fin q → Fin M.dim)
    (p : Tangent M x) :
    covD D (fun y => slice w Y y (b y ∘ t)) x p =
      deriv g D w x p (Matrix.vecCons (Y x) (b x ∘ t)) +
      w x (Matrix.vecCons (leviCivita g Y x p) (b x ∘ t)) +
      vary (slice w Y) (b x) (fun i => leviCivita g (fun y => b y i) x p) t := by
  have e := tensor h g hc hw ho hx _ (consSm hy (fun j => hb (t j))) p
  rw [Fin.sum_univ_succ] at e
  simp only [Matrix.vecCons,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,
    ← Fin.cons_update] at e
  rw [add_assoc]
  exact sub_eq_iff_eq_add.mp e.symm

lemma movingPair (hc : Integration.Compatible D h) (hu : SmoothForm u) (hw : SmoothForm w)
    {b : ∀ y : M, Frame M y} (ho : IsOpen U) (hx : x ∈ U) (hb : FrameOn M U b)
    {Y : TangentField M} (hy : VectorFieldOn M U Y) (t : Fin q → Fin M.dim)
    (p : Tangent M x) :
    let P := fun i => leviCivita g (fun y => b y i) x p
    let r := b x ∘ t
    d (fun y => realH h L y (u y (b y ∘ t)) (slice w Y y (b y ∘ t))) x p =
      realH h L x (deriv g D u x p r) (slice w Y x r) +
      realH h L x (u x r) (deriv g D w x p (Matrix.vecCons (Y x) r)) +
      realH h L x (u x r) (w x (Matrix.vecCons (leviCivita g Y x p) r)) +
      realH h L x (vary u (b x) P t) (slice w Y x r) +
      realH h L x (u x r) (vary (slice w Y) (b x) P t) := by
  have e := tensor h g hc hu ho hx _ (fun i => hb (t i)) p
  have e' : covD D (fun y => u y (b y ∘ t)) x p =
      deriv g D u x p (b x ∘ t) +
      vary u (b x) (fun i => leviCivita g (fun y => b y i) x p) t :=
    sub_eq_iff_eq_add.mp e.symm
  have z := localCompatible hc ho hx
    (show W.SectionOn U (fun y => u y (b y ∘ t)) from hu U ho _ (fun i => hb (t i)))
    (show W.SectionOn U (fun y => slice w Y y (b y ∘ t)) from
      hw U ho _ (consSm hy (fun i => hb (t i)))) L p
  dsimp only
  refine z.trans ?_
  change realH h L x _ _ + realH h L x _ _ = _
  rw [e',moving h hc hw ho hx hb hy t p]
  simp only [map_add,LinearMap.add_apply]
  ring

lemma fluxDerivative (hc : Integration.Compatible D h) (hu : SmoothForm u) (hw : SmoothForm w)
    {b : ∀ y : M, Frame M y} (ho : IsOpen U) (hx : x ∈ U) (hb : FrameOn M U b)
    (he : ∀ y ∈ U, orthonormal g y (b y))
    {Y Z : TangentField M} (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) :
    d (fun y => flux h L u w y (b y) (Y y)) x (Z x) =
      (∑ t : Fin q → Fin M.dim,
        realH h L x (deriv g D u x (Z x) (b x ∘ t)) (slice w Y x (b x ∘ t))) +
      (∑ t : Fin q → Fin M.dim, realH h L x (u x (b x ∘ t))
        (deriv g D w x (Z x) (Matrix.vecCons (Y x) (b x ∘ t)))) +
      flux h L u w x (b x) (nabla g Z Y x) := by
  let P := fun i => leviCivita g (fun y => b y i) x (Z x)
  have hs (i j) : g.g x (b x j) (P i) = -g.g x (b x i) (P j) := by
    have e := TensorCalculus.compatible M g U ho _ _ _ hz (hb i) (hb j) x hx
    have eq : (fun y => g.g y (b y i) (b y j)) =ᶠ[𝓝 x]
        (fun _ => if i = j then 1 else 0) := by
      filter_upwards [ho.mem_nhds hx] with y hy'
      exact congrArg (fun B : Rotation M.dim => B i j) (he y hy')
    rw [d_congr eq,d,mfderiv_const,zero_apply] at e
    rw [g.symm]
    exact eq_neg_of_add_eq_zero_left e.symm
  have e := d_sum Finset.univ _ (fun t => diff_scalar_on ho hx (pairSm h L hu hw ho hb hy t))
    (Z x)
  refine e.trans ?_
  simp only [movingPair (g := g) h L hc hu hw ho hx hb hy,Finset.sum_add_distrib]
  rw [varySkew (u := u) h L (slice w Y) (b x) (he x hx) P hs,neg_add_cancel_right]
  rfl

lemma fluxDiv (hc : Integration.Compatible D h) (hu : SmoothForm u) (hw : SmoothForm w)
    (c : ∀ y : M, Frame M y) (hc' : ∀ y, orthonormal g y (c y))
    {b : ∀ y : M, Frame M y} (ho : IsOpen U) (hx : x ∈ U) (hb : FrameOn M U b)
    (he : ∀ y ∈ U, orthonormal g y (b y)) :
    divergence g (raised g (fun y => flux h L u w y (c y))) x =
      (∑ j, ∑ t : Fin q → Fin M.dim,
        realH h L x (deriv g D u x (b x j) (b x ∘ t))
          (w x (Matrix.vecCons (b x j) (b x ∘ t)))) +
      (∑ j, ∑ t : Fin q → Fin M.dim, realH h L x (u x (b x ∘ t))
        (deriv g D w x (b x j) (Matrix.vecCons (b x j) (b x ∘ t)))) := by
  let X := raised g (fun y => flux h L u w y (c y))
  have hX : VectorFieldOn M U X := (fluxSm h L hu hw c hc').mono (subset_univ U)
  have hp (y : M) (hy : y ∈ U) (v : Tangent M y) :
      g.g y v (X y) = flux h L u w y (b y) v :=
    (metricDual M g y (flux h L u w y (c y)) v).trans (fluxInv h L _ _ (hc' y) (he y hy) v)
  refine (tracePoint (b x) (he x hx) ((g.g x).comp (leviLinear g (diff_of_smooth ho hx hX)))).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let Y : TangentField M := fun y => b y j
  have e := TensorCalculus.compatible M g U ho Y Y X (hb j) (hb j) hX x hx
  have eq : (fun y => g.g y (Y y) (X y)) =ᶠ[𝓝 x] (fun y => flux h L u w y (b y) (Y y)) := by
    filter_upwards [ho.mem_nhds hx] with y hy using hp y hy _
  rw [d_congr eq,fluxDerivative h L hc hu hw ho hx hb he (hb j) (hb j),
    hp x hx,g.symm x (Y x)] at e
  rw [add_comm _ (g.g x (nabla g Y X x) (Y x))] at e
  exact (add_right_cancel e).symm

lemma metricInv {v : BundleForm W q} {b c : Frame M x}
    (hb : orthonormal g x b) (hc : orthonormal g x c) :
    metric h u v x b = metric h u v x c :=
  congrArg ((q.factorial:ℂ)⁻¹ * ·) (frameInvariant h u v hb hc)

lemma downPair (b : Frame M x) (t : BundleForm W q)
    (ht : ∀ r, t x r = down g D w x b r) :
    metric h u t x b = (q.factorial:ℂ)⁻¹ *
      -(∑ j, ∑ r : Fin q → Fin M.dim,
        h.h x (u x (b ∘ r)) (deriv g D w x (b j) (Matrix.vecCons (b j) (b ∘ r)))) := by
  unfold metric
  congr 1
  rw [Finset.sum_comm (f := fun j r =>
    h.h x (u x (b ∘ r)) (deriv g D w x (b j) (Matrix.vecCons (b j) (b ∘ r)))),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  change rpair h x _ _ = _
  rw [ht,down,map_neg,map_sum]
  rfl

lemma green (hk : IsKahler A g) (hc : Integration.Compatible D h)
    (hu : SmoothForm u) (hw : SmoothForm w) (ha : anti A w)
    {v : BundleForm W (q+1)} {t : BundleForm W q}
    (hv : ∀ x b, orthonormal g x b → ∀ r, v x r = up A g D u x b r)
    (ht : ∀ x b, orthonormal g x b → ∀ r, t x r = down g D w x b r)
    (c : ∀ y : M, Frame M y) (hc' : ∀ y, orthonormal g y (c y)) :
    let K := L.comp ((ContinuousLinearMap.mul ℝ ℂ) (q.factorial:ℂ)⁻¹)
    divergence g (raised g (fun y => flux h K u w y (c y))) =
      fun x => L (metric h v w x (c x) - metric h u t x (c x)) := by
  intro K
  funext x
  obtain ⟨U,ho,hx,b,hb,he⟩ := localFrameON g x
  have hs (p z : Tangent M x) :
      g.g x p (complexStructure A x z) = -g.g x z (complexStructure A x p) := by
    rw [g.symm x p,g.symm x z]
    exact skewJ A g hk x z p
  rw [fluxDiv h K hc hu hw c hc' ho hx hb he,metricInv h (hc' x) (he x hx),
    metricInv (u := u) h (hc' x) (he x hx),
    upPair h (b x) ha (expand _ (he x hx)) hs v (hv x _ (he x hx)),
    downPair h _ t (ht x _ (he x hx)),← mul_sub,sub_neg_eq_add]
  change _ = K (_ + _)
  rw [map_add]
  simp only [map_sum]
  rfl

lemma chernCompatible (H : HolomorphicBundle A W)
    (hd : Kahler.Represents H D (fun a => form A (gramH H h a))) :
    Integration.Compatible D h := by
  have e (s : W.Section) (x : M) (p : Tangent M x) :
      covD D s.val x p = covD (Kahler.connection H h) s.val x p := by
    apply (H.coord x x).injective
    funext i
    have hx : x ∈ univ ∩ H.patch x := ⟨mem_univ _,H.cover x⟩
    rw [hd x univ isOpen_univ _ s.property x hx,
      representsConnection H h x univ isOpen_univ _ s.property x hx]
  intro s t L x p
  rw [e s,e t]
  exact connectionMetric H h s t L x p

lemma upper (hk : IsKahler A g) (hc : Integration.Compatible D h)
    (H : HolomorphicBundle A W)
    (hd : Kahler.Represents H D (fun a => form A (gramH H h a)))
    (hu : SmoothForm u) (ha : anti A u)
    {v : BundleForm W (q+1)} (hv : Dolbeault H (bi u) (bi v))
    (x : M) (b : Frame M x) (hb : orthonormal g x b) (r : Fin (q+1) → Tangent M x) :
    v x r = up A g D u x b r := by
  let z := Support.DolbeaultSquare.push A x x ∘ r
  have ez : chartVector A x x ∘ z = r := funext fun i => fieldValue A x (r i)
  apply (H.coord x x).injective
  funext i
  have e := hv.2.2 x x x ⟨A.cover x,H.cover x⟩ i z Fin.elim0
  unfold coefficient at e
  rw [(A.chart x).left_inv (A.cover x)] at e
  have k := chartSum h H u hu ha hc hd (A.cover x) (H.cover x)
    ((chernInFrame H h x x (H.cover x) _).mpr rfl)
    (fieldSwap A g (A.cover x)) (rotatedSwap hk (A.cover x)) b hb z Fin.elim0 i
  dsimp only at e
  rw [ez] at e k
  exact e.trans k.symm

/-- Equation (2) in its raising and lowering components on the full form space. -/
theorem onForms : formula := by
  intro M hm A g hk W H h D hd q u hu ha
  have hc := chernCompatible h H hd
  obtain ⟨β,⟨hβ,_⟩,_⟩ := Support.DolbeaultSquare.square hm H (bi u) (biSm hu ha)
  let v := unpack β
  have hv : Dolbeault H (bi u) (bi v) := by rw [show bi v = β from bi_unpack β]; exact hβ
  have he := upper h hk hc H hd hu ha hv
  refine ⟨v,hv,fun x b hb z => congrArg (root • ·) (he x b hb z).symm,?_⟩
  intro w hw haw
  obtain ⟨t,hs,hat,ht⟩ := lower h hk hc hm hw haw
  refine ⟨t,hs,hat,fun x b hb z => congrArg (root • ·) (ht x b hb z).symm,?_⟩
  intro b hb L
  rw [← green h L hk hc hu hw haw he ht b hb]
  exact integrateDiv hm _ (fluxSm h _ hu hw b hb)

end IndexGeometry.GEO12.C0504.Direct
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.C0504.Direct.Local
open Geometry Spin Forms Kahler Set Module Filter
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {x : M} {U : Set M}
open Transport.Native
open TensorCalculus
lemma dimEven (A : ComplexAtlas M) : Even M.dim := ⟨A.n,by rw [A.dimension,two_mul]⟩

lemma newAxis {ι : Type} [Fintype ι] [DecidableEq ι] (g : RiemannianMetric M)
    (ho : IsOpen U) (hx : x ∈ U) (X : ι → TangentField M)
    (hs : ∀ i, VectorFieldOn M U (X i))
    (h : ∀ y ∈ U, ∀ i j, g.g y (X i y) (X j y) = if i = j then 1 else 0)
    (hd : Fintype.card ι < M.dim) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ Y : TangentField M,
      VectorFieldOn M V Y ∧ ∀ y ∈ V, g.g y (Y y) (Y y) = 1 ∧ ∀ i, g.g y (X i y) (Y y) = 0 := by
  classical
  let L : Tangent M x →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => g.g x (X i x))
  have hr : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_pi,finrank_eq_card_basis (basis x),Fintype.card_fin]
    exact hd
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hxw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  have aux (s : Finset ι) : ∃ Z : TangentField M, VectorFieldOn M W Z ∧ Z x = v ∧
      ∀ y ∈ W, ∀ i ∈ s, g.g y (X i y) (Z y) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,(extend_smooth x v).mono inter_subset_right,extend_self x v,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨Z,hz,ez,oz⟩ := ih
      let c := fun y => g.g y (X k y) (Z y)
      have hs' : VectorFieldOn M W (X k) := (hs k).mono inter_subset_left
      have hc : ScalarOn M W c := g.smooth W hw _ _ hs' hz
      have ck : c x = 0 := by
        unfold c
        rw [ez]
        exact congrFun (LinearMap.mem_ker.mp hv) k
      refine ⟨Z - c • X k,hz.sub_section (hc.smul_section hs'),by simp [ck,ez],?_⟩
      intro y hy i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [h y hy.1,c]
      · have ne : i ≠ k := fun e => hk (e ▸ hi)
        simp [h y hy.1,ne,oz y hy i hi]
  obtain ⟨Z,hz,ez,oz⟩ := aux Finset.univ
  let a := fun y => g.g y (Z y) (Z y)
  have ha : ScalarOn M W a := g.smooth W hw _ _ hz hz
  have pos : 0 < a x := g.positive x _ (ez.symm ▸ hn)
  obtain ⟨V,hV,op,hxv⟩ := mem_nhds_iff.mp (inter_mem (hw.mem_nhds hxw)
    ((ha.contMDiffAt (hw.mem_nhds hxw)).continuousAt.eventually (lt_mem_nhds pos)))
  have sub : V ⊆ W := fun y hy => (hV hy).1
  have hp (y) (hy : y ∈ V) : 0 < a y := (hV hy).2
  have hr : ScalarOn M V (fun y => Real.sqrt (a y)) := by
    intro y hy
    exact ((contDiffAt_id (𝕜 := ℝ) (x := a y) (n := ∞)).sqrt (hp y hy).ne').comp_contMDiffWithinAt
      (ha.mono sub y hy)
  refine ⟨V,op,hxv,sub.trans inter_subset_left,fun y => (Real.sqrt (a y))⁻¹ • Z y,
    (hr.inv₀ (fun y hy => (Real.sqrt_pos.mpr (hp y hy)).ne')).smul_section (hz.mono sub),?_⟩
  intro y hy
  constructor
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    change (Real.sqrt (a y))⁻¹ * ((Real.sqrt (a y))⁻¹ * a y) = 1
    have hpos := hp y hy
    field_simp
    rw [Real.sq_sqrt hpos.le]
  · intro i
    simp [oz y (sub hy) i (Finset.mem_univ i)]

def both (A : ComplexAtlas M) (Y : TangentField M) (b : Bool) : TangentField M :=
  if b then fun y => complexStructure A y (Y y) else Y

lemma partialAxes (hk : IsKahler A g) (x : M) (s : Finset (Idx M)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ X : Idx M → TangentField M,
      (∀ i ∈ s, ∀ b, VectorFieldOn M U (both A (X i) b)) ∧
      ∀ y ∈ U, ∀ i ∈ s, ∀ j ∈ s, ∀ b c,
        g.g y (both A (X i) b y) (both A (X j) c y) =
          if i = j ∧ b = c then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,isOpen_univ,mem_univ x,0,by simp,by simp⟩
  | @insert k s hk' ih =>
    obtain ⟨U,ho,hx,X,hs,h⟩ := ih
    let Z := fun p : ↥s × Bool => both A (X p.1) p.2
    have hd : Fintype.card (↥s × Bool) < M.dim := by
      have hl := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (show s ≠ Finset.univ by intro e; exact hk' (e.symm ▸ Finset.mem_univ _)))
      simp [Idx] at hl ⊢
      omega
    obtain ⟨V,op,hxv,sub,Y,hy,H⟩ := newAxis g ho hx Z (fun p => hs _ p.1.property _)
      (by
        rintro y hy ⟨i,b⟩ ⟨j,c⟩
        dsimp only [Z]
        rw [h y hy _ i.property _ j.property]
        simp only [Prod.mk.injEq,Subtype.val_inj]) hd
    refine ⟨V,op,hxv,Function.update X k Y,?_,?_⟩
    · intro i hi b
      rcases Finset.mem_insert.mp hi with rfl|hi
      · cases b <;> simp only [Function.update_self,both,ite_true,Bool.false_eq_true,ite_false]
        · exact hy
        · exact smoothJ A op hy
      · rw [Function.update_of_ne (show i ≠ k by rintro rfl; contradiction)]
        exact (hs i hi b).mono sub
    intro y hy' i hi j hj b c
    obtain ⟨h1,h2⟩ := H y hy'
    have cross (l) (hl : l ∈ s) (a d : Bool) :
        g.g y (both A (X l) a y) (both A Y d y) = 0 := by
      have p := h2 (⟨l,hl⟩,false)
      have q := h2 (⟨l,hl⟩,true)
      simp [Z,both] at p q
      cases a <;> cases d <;> simp [both,hk.1,p,q]
      rw [g.symm,skewJ A g hk,q,neg_zero]
    have ne (l) (hl : l ∈ s) : l ≠ k := fun e => hk' (e ▸ hl)
    rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
    · subst i j
      have e := skewJ A g hk y (Y y) (Y y)
      have z : g.g y (complexStructure A y (Y y)) (Y y) = 0 := by linarith
      cases b <;> cases c <;> simp [both,hk.1,h1,z,g.symm y (Y y) (complexStructure A y (Y y))]
    · subst i
      rw [g.symm]
      simp [ne j hj,Ne.symm (ne j hj),cross j hj]
    · subst j
      simp [ne i hi,cross i hi]
    · simp [ne i hi,ne j hj,h y (sub hy') i hi j hj]

lemma adaptedExists (hk : IsKahler A g) (x : M) : ∃ E : Adapted A g, x ∈ E.U := by
  classical
  obtain ⟨U,ho,hx,X,hs,H⟩ := partialAxes hk x Finset.univ
  have hd := A.dimension
  let idx (i : Fin M.dim) : Idx M := ⟨i.val / 2,by omega⟩
  let bit (i : Fin M.dim) := decide (i.val % 2 = 1)
  let Y (y : M) (i : Fin M.dim) := both A (X (idx i)) (bit i) y
  have hon (y) (hy : y ∈ U) (i j : Fin M.dim) :
      g.g y (Y y i) (Y y j) = if i=j then 1 else 0 := by
    unfold Y
    rw [H y hy _ (Finset.mem_univ _) _ (Finset.mem_univ _)]
    by_cases e : i = j
    · simp [e]
    · have ne : ¬(idx i = idx j ∧ bit i = bit j) := by
        simp only [idx,bit,Fin.ext_iff,decide_eq_decide]
        omega
      rw [ite_eq_right ne,ite_eq_right e]
  have lin (y) (hy : y ∈ U) : LinearIndependent ℝ (Y y) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have k := congrArg (g.g y (Y y i)) ha
    simpa [map_sum,hon y hy] using k
  let B (y : M) : Frame M y := if hy : y ∈ U then
    Basis.mk (lin y hy) ((lin y hy).span_eq_top_of_card_eq_finrank'
      (finrank_eq_card_basis (basis y)).symm).ge else basis y
  have eb (y) (hy : y ∈ U) (i) : B y i = Y y i := by simp [B,hy]
  refine ⟨⟨U,ho,B,?_,?_,?_⟩,hx⟩
  · intro i
    apply ContMDiffOn.congr (hs (idx i) (Finset.mem_univ _) (bit i))
    intro y hy
    simp only [eb y hy,Y]
  · intro y hy
    ext i j
    exact (congrArg₂ (fun u v => g.g y u v) (eb y hy i) (eb y hy j)).trans (hon y hy i j)
  · intro y hy j
    rw [eb y hy,eb y hy]
    simp [Y,bit,first,second,both,idx,show (2*j.val+1)/2 = j.val by omega]

variable {E F : Adapted A g}
lemma sumPairs {D : Type} [AddCommMonoid D] (A : ComplexAtlas M) (z : Fin M.dim → D) :
    ∑ i, z i = ∑ j : Idx M, (z (first j) + z (second j)) :=
  KahlerLift.pairs (dimEven A) z

lemma entry (he : x ∈ E.U) (i j : Fin M.dim) :
    g.g x (E.b x i) (E.b x j) = if i = j then 1 else 0 :=
  congrArg (fun R : Rotation M.dim => R i j) (E.onb x he)

lemma swapJ (hk : IsKahler A g) (u v : Tangent M x) :
    g.g x u (complexStructure A x v) = -g.g x (complexStructure A x u) v := by
  rw [g.symm,skewJ A g hk]

lemma completeness (hk : IsKahler A g) (he : x ∈ E.U) (u v : Tangent M x) :
    ∑ i, star (coord E x i u) * coord E x i v =
      ↑(g.g x u v) + Complex.I * ↑(g.g x (complexStructure A x u) v) := by
  have en (w : Tangent M x) :
      g.g x w v = ∑ i : Idx M,
        (g.g x (E.b x (first i)) w * g.g x (E.b x (first i)) v +
         g.g x (E.b x (second i)) w * g.g x (E.b x (second i)) v) := by
    have e := congrArg (g.g x v) (expand _ (E.onb x he) w)
    rw [g.symm x w,← e,map_sum,sumPairs A]
    simp [g.symm x v]
  rw [en u,en (complexStructure A x u),Complex.ofReal_sum,Complex.ofReal_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coord,E.pair x he,hk.1,swapJ hk (E.b x (first i)),star_add,star_mul,
    Complex.star_def,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]

lemma changeUnit (hk : IsKahler A g) (he : x ∈ E.U) (hf : x ∈ F.U) :
    (change E F x)ᴴ * change E F x = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,change,Matrix.of_apply,
    axisE,completeness hk he,← F.pair x hf,entry hf,Matrix.one_apply]
  have e : second i ≠ first j := by simp [first,second,Fin.ext_iff]; omega
  have f : first i = first j ↔ i = j := by simp [first,Fin.ext_iff]
  simp [e,f,apply_ite]

lemma thetaChange (hk : IsKahler A g) (he : x ∈ E.U) (hf : x ∈ F.U)
    (j : Idx M) (z : Tangent M x) :
    theta F x j z = ∑ i, change E F x i j * theta E x i z := by
  have k := congrArg star (completeness hk he (axisE F j x) z)
  simp only [star_sum,star_mul,star_star,axisE,← F.pair x hf] at k
  simp only [theta,change,Matrix.of_apply,axisE,← mul_div_assoc,← Finset.sum_div]
  rw [coord,← k]
  simp [mul_comm]

lemma byPairs (A : ComplexAtlas M) (i : Fin M.dim) :
    ∃ j : Idx M, i = first j ∨ i = second j := by
  have := A.dimension
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [first,second,Fin.ext_iff]
  omega

lemma realMatrix (hk : IsKahler A g) (he : x ∈ E.U) (even : Even M.dim)
    (Y : Fin M.dim → Tangent M x)
    (hy : ∀ j : Idx M, Y (second j) = complexStructure A x (Y (first j))) (i j : Fin M.dim) :
    KahlerLift.realify even (Matrix.of fun k l => coord E x k (Y (first l))) i j =
      g.g x (E.b x i) (Y j) := by
  obtain ⟨k,rfl|rfl⟩ := byPairs A i <;> obtain ⟨l,rfl|rfl⟩ := byPairs A j <;>
    simp only [KahlerLift.realify,Matrix.of_apply,coord,hy,E.pair x he,hk.1,
      swapJ hk (E.b x (first k))] <;>
    simp [first,second,show (2*k.val+1)/2=k.val by omega,show (2*l.val+1)/2=l.val by omega]

lemma pairD (hk : IsKahler A g) (he : x ∈ E.U) (v : Tangent M x) (j : Idx M) :
    leviCivita g (fun y => E.b y (second j)) x v =
      complexStructure A x (leviCivita g (axisE E j) x v) := by
  have eq : (fun y => E.b y (second j)) =ᶠ[𝓝 x]
      fun y => complexStructure A y (axisE E j y) :=
    eventuallyEq_of_mem (E.opened.mem_nhds he) (fun y hy => E.pair y hy j)
  have e := nabla_congr g (extend x v) eq
  simp only [nabla,extend_self] at e
  exact e.trans (parallelJ A g hk E.opened (Y := axisE E j) (E.smooth _) he v)

lemma realSkew (he : x ∈ E.U) (v : Tangent M x) (i j : Fin M.dim) :
    g.g x (E.b x i) (leviCivita g (fun y => E.b y j) x v) =
      -g.g x (E.b x j) (leviCivita g (fun y => E.b y i) x v) := by
  have eq : (fun y => g.g y (E.b y i) (E.b y j)) =ᶠ[𝓝 x] fun _ => if i=j then 1 else 0 :=
    eventuallyEq_of_mem (E.opened.mem_nhds he) (fun _ hy => entry hy i j)
  have e := compatible M g _ (E.opened.inter (isOpen_extChartAt_source x))
    _ _ _ ((extend_smooth x v).mono inter_subset_right) ((E.smooth i).mono inter_subset_left)
    ((E.smooth j).mono inter_subset_left) x ⟨he,mem_extChartAt_source x⟩
  simp only [nabla,extend_self] at e
  rw [d_congr eq,d,mfderiv_const] at e
  change (0 : ℝ) = _ at e
  rw [g.symm x (E.b x j)]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e.symm)

lemma connSkew (hk : IsKahler A g) (he : x ∈ E.U) (v : Tangent M x) :
    (conn E x v)ᴴ = -conn E x v := by
  ext i j
  have t := realSkew he v (second j) (first i)
  rw [pairD hk he,swapJ hk,← E.pair x he,neg_neg] at t
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,conn,Matrix.of_apply,coord,
    Complex.star_def, map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  unfold axisE at t ⊢
  rw [t,realSkew he v (first j) (first i),Complex.ofReal_neg]
  ring

lemma evalSlot (he : x ∈ E.U) {W : SmoothBundle M ℂ} {q : ℕ}
    {u : BundleForm W q} (ha : anti A u) (z : Fin q → Tangent M x) (k : Fin q)
    (v : Tangent M x) :
    u x (Function.update z k v) =
      ∑ i, star (coord E x i v) • (@id (W.fiber x) (u x (Function.update z k (axisE E i x)))) := by
  let L := (u x).toMultilinearMap.toLinearMap z k
  change L v = ∑ i, star (coord E x i v) • (@id (W.fiber x) (L (axisE E i x)))
  conv_lhs => rw [← expand _ (E.onb x he) v,map_sum,sumPairs A]
  apply Finset.sum_congr rfl
  intro i _
  have hj : L (E.b x (second i)) = (-Complex.I) • (@id (W.fiber x) (L (E.b x (first i)))) := by
    rw [E.pair x he]
    have t := ha x (Function.update z k (E.b x (first i))) k
    rw [Function.update_self,Function.update_idem] at t
    exact t
  rw [map_smul,map_smul,hj]
  simp only [coord,axisE,star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,
    add_smul,mul_smul,Complex.coe_smul]
  rfl

lemma componentRule (hk : IsKahler A g) (he : x ∈ E.U) : components E x := by
  intro W h D hc q u hu ha p r
  let X := fun k => axisE E (r k)
  dsimp only
  rw [tensor h g hc hu E.opened he X (fun i => E.smooth _) p,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [evalSlot he ha,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (fun R : KahlerLift.CM M.dim => R (r k) i) (connSkew hk he p)
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at e
  change -(star (conn E x p i (r k)) • _) = _
  rw [e,neg_smul,neg_neg]

lemma rootSquare : root ^ 2 = 2 := by
  unfold root
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma projected (hk : IsKahler A g) (he : x ∈ E.U) (j : Idx M) (z : Tangent M x) :
    let c := fun i => ((g.g x (E.b x i) z : ℂ) +
      Complex.I * g.g x (E.b x i) (complexStructure A x z)) / 2
    root * c (first j) = theta E x j z ∧
    root * c (second j) = theta E x j z * Complex.I := by
  dsimp only
  simp only [theta,coord,E.pair x he,hk.1,swapJ hk (E.b x (first j)),Complex.ofReal_neg,
    star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  have h := root_ne
  constructor <;> field_simp <;> ring_nf <;> simp [rootSquare,Complex.I_sq] <;> ring

lemma cliffordAction (hk : IsKahler A g) (he : x ∈ E.U) : action E x := by
  intro W h D hc hm q u w hw ha
  constructor
  · intro z
    rw [up,sumPairs A,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨e,f⟩ := projected hk he j (z k)
    rw [smul_add,smul_smul,smul_smul,mul_left_comm root,e,mul_left_comm root,f,
      smul_add,smul_smul,← mul_assoc]
    rfl
  · intro z
    rw [down,sumPairs A,← Finset.sum_neg_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have t := derivAnti h g hc hm hw hk ha (E.b x (second j))
      (Matrix.vecCons (axisE E j x) z) 0
    have e : Function.update (Matrix.vecCons (axisE E j x) z) 0
        (complexStructure A x (Matrix.vecCons (axisE E j x) z 0)) =
        Matrix.vecCons (E.b x (second j)) z := by
      funext i
      cases i using Fin.cases <;> simp [axisE,E.pair x he]
    rw [e] at t
    rw [t,neg_add,neg_smul,neg_neg]
    rfl


lemma coordinateRule (he : x ∈ E.U) (F : Adapted A g) : coordinates E F x := by
  intro W q u ha
  refine ⟨?_,fun z k j => evalSlot he ha z k (axisE F j x)⟩
  intro hz z
  have aux (s : Finset (Fin q)) (t : Fin q → Tangent M x)
      (ht : ∀ k, k ∉ s → ∃ i, t k = axisE E i x) : u x t = 0 := by
    induction s using Finset.induction_on generalizing t with
    | empty =>
      choose r hr using fun k => ht k (Finset.notMem_empty k)
      rw [funext hr]
      exact hz r
    | @insert k s hk ih =>
      have e := evalSlot he ha t k (t k)
      rw [Function.update_eq_self] at e
      rw [e]
      apply Finset.sum_eq_zero
      intro i _
      have eq : u x (Function.update t k (axisE E i x)) = 0 := by
        apply ih
        intro l hl
        by_cases h : l = k
        · exact ⟨i,by simp [h]⟩
        rw [Function.update_of_ne h]
        exact ht l (by simp [h,hl])
      rw [eq,id,smul_zero]
  exact aux Finset.univ z (by simp)

open Support.DolbeaultSquare
open private chartField from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
open scoped Matrix.Norms.Elementwise
variable {a : M}

lemma coordHerm (hk : IsKahler A g) (he : x ∈ E.U) (i : Idx M) (z : Tangent M x) :
    coord E x i z = 2 * herm A g x z (axisE E i x) := by
  unfold coord herm axisE
  rw [E.pair x he,g.symm x z,skewJ A g hk x z,Complex.ofReal_neg]
  ring

lemma holExpand (hk : IsKahler A g) (he : x ∈ E.U) (ha : x ∈ (A.chart a).source)
    (i : Idx M) (z : Space A.n) :
    coord E x i (chartVector A a x z) =
      ∑ j, coord E x i (axis A a j x) * z j := by
  rw [coordHerm hk he,hermExpand A g ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordHerm hk he]
  ring

lemma mixedUnit (hk : IsKahler A g) (he : x ∈ E.U) (ha : x ∈ (A.chart a).source) :
    IsUnit (mixed E a x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  have e (i : Idx M) : coord E x i (chartVector A a x v) = coord E x i (chartVector A a x w) := by
    obtain ⟨j,rfl⟩ := (label A).surjective i
    rw [holExpand hk he ha,holExpand hk he ha]
    exact congrFun h j
  have eq : chartVector A a x v = chartVector A a x w := by
    rw [← expand _ (E.onb x he) (chartVector A a x v),
      ← expand _ (E.onb x he) (chartVector A a x w)]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨j,rfl|rfl⟩ := byPairs A i
    · have p := congrArg Complex.re (e j)
      simp [coord] at p
      rw [p]
    · have p := congrArg Complex.im (e j)
      simp [coord] at p
      rw [p]
  rw [← pushInverse A ha v,eq,pushInverse A ha]

def makeComplex : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma coordDerivative (he : x ∈ E.U) (ha : x ∈ (A.chart a).source)
    (i : Idx M) (j : Fin A.n) (v : Tangent M x) :
    let Y := axis A a j
    let f := fun y => coord E y i (Y y)
    Diff x f ∧ Spin.diff f x v =
      coord E x i (leviCivita g Y x v) +
      ((g.g x (leviCivita g (axisE E i) x v) (Y x) : ℂ) +
        Complex.I * g.g x (leviCivita g (fun y => E.b y (second i)) x v) (Y x)) := by
  let Y := axis A a j
  let V := E.U ∩ (A.chart a).source
  have ho : IsOpen V := E.opened.inter (A.chart a).open_source
  have hx : x ∈ V := ⟨he,ha⟩
  have hy : VectorFieldOn M V Y := (chartField a _).mono inter_subset_right
  let f := fun k y => g.g y (E.b y k) (Y y)
  have hd (k) : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (f k) x :=
    ((g.smooth _ ho _ _ ((E.smooth k).mono inter_subset_left) hy).contMDiffAt
      (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have df (k) : d (f k) x v =
      g.g x (leviCivita g (fun y => E.b y k) x v) (Y x) +
        g.g x (E.b x k) (leviCivita g Y x v) := by
    have e := compatible M g _ (ho.inter (isOpen_extChartAt_source x)) _ _ _
      ((extend_smooth x v).mono inter_subset_right)
      (((E.smooth k).mono inter_subset_left).mono inter_subset_left)
      (hy.mono inter_subset_left) x ⟨hx,mem_extChartAt_source x⟩
    simp only [nabla,extend_self] at e
    exact e
  let p := f (first i)
  let q := f (second i)
  let P := fun y => (p y,q y)
  have hp := hd (first i)
  have hq := hd (second i)
  have hP := hp.prodMk_space hq
  have ep : HasMFDerivAt M.model 𝓘(ℝ, ℝ × ℝ) P x
      ((mfderiv M.model 𝓘(ℝ, ℝ) p x).prod (mfderiv M.model 𝓘(ℝ, ℝ) q x)) :=
    ⟨hP.continuousAt,hp.hasMFDerivAt.2.prodMk hq.hasMFDerivAt.2⟩
  refine ⟨makeComplex.mdifferentiableAt.comp x hP,?_⟩
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (makeComplex ∘ P) x v) = _
  rw [mfderiv_comp x makeComplex.mdifferentiableAt hP,makeComplex.mfderiv_eq,ep.mfderiv]
  change (d p x v : ℂ) + Complex.I * d q x v = _
  unfold p q
  rw [df,df]
  unfold axisE
  simp only [coord,Complex.ofReal_add,Y]
  ring

def relabel (E : Adapted A g) (x : M) (v : Tangent M x) : Kahler.Mat A.n :=
  Matrix.of fun i j => conn E x v (label A i) (label A j)

lemma mixedRule (hk : IsKahler A g) (he : x ∈ E.U) (ha : x ∈ (A.chart a).source)
    (v : Tangent M x) :
    differential (mixed E a) x v =
      mixed E a x * restriction A g a x v - relabel E x v * mixed E a x := by
  ext i j
  have p := (coordDerivative he ha (label A i) j v).2
  have h₁ : (mixed E a x * restriction A g a x v) i j =
      coord E x (label A i) (leviCivita g (axis A a j) x v) := by
    have e := holExpand hk he ha (label A i) (push A a x (leviCivita g (axis A a j) x v))
    rw [pushBack A ha] at e
    exact e.symm
  have h₂ : (relabel E x v * mixed E a x) i j =
      -(↑(g.g x (leviCivita g (axisE E (label A i)) x v) (axis A a j x)) +
        Complex.I * ↑(g.g x (leviCivita g (fun y => E.b y (second (label A i))) x v)
          (axis A a j x))) := by
    rw [pairD hk he,← completeness hk he,← Finset.sum_neg_distrib,Matrix.mul_apply,
      ← (label A).sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    have e := congrArg (fun R : KahlerLift.CM M.dim => R (label A i) (label A k))
      (connSkew hk he v)
    simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at e
    change conn E x v (label A i) (label A k) * _ =
      -(star (conn E x v (label A k) (label A i)) * _)
    rw [e,neg_mul,neg_neg]
    rfl
  rw [Matrix.sub_apply,h₁,h₂,sub_neg_eq_add]
  exact p

lemma detRule (hk : IsKahler A g) (he : x ∈ E.U) : determinantGauge E x := by
  intro a ha
  have hu := mixedUnit hk he ha
  refine ⟨hu,?_⟩
  intro v
  have hd : MDifferentiableAt M.model 𝓘(ℝ, Kahler.Mat A.n) (mixed E a) x := by
    let L : (Fin A.n → Space A.n) →L[ℝ] Kahler.Mat A.n :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    exact L.mdifferentiableAt.comp x (f := fun y i j => mixed E a y i j)
      (mdifferentiableAt_pi_space.mpr fun i => mdifferentiableAt_pi_space.mpr fun j =>
        (coordDerivative he ha (label A i) j v).1)
  have tr : (relabel E x v).trace = (conn E x v).trace :=
    (label A).sum_comp (fun i => conn E x v i i)
  have hr := ((Kahler.parallel A g hk).2 a x ha).1
  have d := detDiff hd hu v
  rw [mixedRule hk he ha,sub_mul,Matrix.trace_sub,
    Matrix.mul_nonsing_inv_cancel_right _ _ hu,Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ hu,one_mul,tr,hr] at d
  change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => (mixed E a y).det) x v) + _ = _
  rw [d]
  ring
theorem localFrames : frames := by
  intro M A g hk
  refine ⟨adaptedExists hk,?_⟩
  intro E F x hx
  obtain ⟨he,hf⟩ := hx
  refine ⟨componentRule hk he,cliffordAction hk he,coordinateRule he F,detRule hk he,?_⟩
  intro even v
  have hu := changeUnit hk he hf
  have hb := connSkew hk he v
  obtain ⟨co,dual,det,tr⟩ := KahlerLift.unitaryCoframe _ _ hu hb
  obtain ⟨S,_,_,hs⟩ := KahlerLift.canonical M.dim even
  obtain ⟨lift,_,vac,gen,_⟩ := hs _ hu
  exact ⟨hu,hb,realMatrix hk he even (F.b x) (F.pair x hf),
    realMatrix hk he even (fun j => leviCivita g (fun y => E.b y j) x v) (pairD hk he v),
    thetaChange hk he hf,co,dual,det,tr,⟨_,lift,vac,gen⟩,
    KahlerLift.connection M.dim even _ hb⟩

end IndexGeometry.GEO12.C0504.Direct.Local
namespace IndexGeometry.GEO12

theorem resultC05_04 : Specs.IndexGeometry.GEO12.resultC05_04 :=
  ⟨SpinC.descent, SpinC.formula, KahlerLift.canonical, KahlerLift.parity,
    KahlerLift.connection, Kahler.parallel, Kahler.chern, C0504.project, C0504.dolDirac,
    C0504.Direct.onForms, C0504.Direct.Local.localFrames⟩

end IndexGeometry.GEO12
