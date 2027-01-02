import Mathlib.Tactic.Abel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeScalarSmooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeMetricCalculus
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open Filter Set VectorField
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.YamabeScalarSmooth
open Geometry YamabeMetricCalculus
set_option maxHeartbeats 800000
variable {M : Manifold} {x : M} {X Y Z W : TangentField M} {f h : M → ℝ}

/-- Smoothness on a neighborhood allows the derivative identities to be iterated. -/
def V (x : M) (X : TangentField M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt M.model M.model.tangent ∞
    (fun z => (⟨z, X z⟩ : TangentBundle M.model M)) y
def S (x : M) (f : M → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ f y
theorem V.diff (a : V x X) : MDifferentiableAt M.model M.model.tangent
    (fun z => (⟨z, X z⟩ : TangentBundle M.model M)) x :=
  a.self_of_nhds.mdifferentiableAt (by simp)
theorem S.diff (a : S x f) : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x :=
  a.self_of_nhds.mdifferentiableAt (by simp)
theorem V.near (a : V x X) : ∀ᶠ y in 𝓝 x, V y X := eventually_eventually_nhds.mpr a
theorem S.near (a : S x f) : ∀ᶠ y in 𝓝 x, S y f := eventually_eventually_nhds.mpr a
theorem V.add (a : V x X) (b : V x Y) : V x (X + Y) :=
  (a.and b).mono fun _ ⟨u,v⟩ => u.add_section v
theorem V.sub (a : V x X) (b : V x Y) : V x (X - Y) :=
  (a.and b).mono fun _ ⟨u,v⟩ => u.sub_section v
theorem S.mul (a : S x f) (b : S x h) : S x (fun y => f y * h y) :=
  (a.and b).mono fun _ ⟨u,v⟩ => u.mul v
theorem S.smul (a : S x f) (b : V x Y) : V x (f • Y) :=
  (a.and b).mono fun _ ⟨u,v⟩ => u.smul_section v
local instance im (M : Manifold) : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
local instance im3 (M : Manifold) : IsManifold M.model (minSmoothness ℝ 3) M := M.regular.of_le (by simp)

theorem V.br (a : V x X) (b : V x Y) : V x (bracket X Y) := by
  let : IsManifold M.model ((⊤ : ℕ∞) + 1) M := M.regular.of_le (by simp)
  filter_upwards [a,b] with y u v
  exact u.mlieBracket_vectorField (n := ⊤) (m := ⊤) v (by simp)

def D (X : TangentField M) (f : M → ℝ) (x : M) := mvfderiv M.model f x (X x)
theorem V.der (a : V x X) (b : S x f) : S x (D X f) := by
  filter_upwards [a,b] with y u v
  have t := v.contMDiffAt_tangentMap (X := (⟨y,X y⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp y (t.comp y u)

variable (g : RiemannianMetric M)
def P (X Y : TangentField M) (z : M) := g.g z (X z) (Y z)
theorem V.pair (a : V x X) (b : V x Y) : S x (P g X Y) := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (a.and b)
  have p := g.smooth U ho X Y (fun y hy => (hU hy).1.contMDiffWithinAt)
    (fun y hy => (hU hy).2.contMDiffWithinAt)
  exact (ho.eventually_mem hx).mono fun y hy => p.contMDiffAt (ho.mem_nhds hy)

theorem vf (a : M) (hx : x ∈ (Sobolev.chart a).source) (i : Fin M.dim) :
    V x (fun y => frame a y i) := by
  have ho : IsOpen (Sobolev.chart a).source := isOpen_extChartAt_source _
  exact (ho.eventually_mem hx).mono fun y hy =>
    (WeakEmbedding.coordinateFrame_smooth a i).contMDiffAt (ho.mem_nhds hy)

theorem S.sum {ι : Type} [Fintype ι] {u : ι → M → ℝ} (a : ∀ i, S x (u i)) :
    S x (fun y => ∑ i, u i y) := by
  filter_upwards [eventually_all.mpr a] with y hy
  exact ContMDiffAt.sum fun i _ => hy i

theorem V.sum {ι : Type} (s : Finset ι) {u : ι → TangentField M} (a : ∀ i, V x (u i)) :
    V x (∑ i ∈ s, u i) := by
  simp_rw [show (∑ i ∈ s, u i) = (fun y => ∑ i ∈ s, u i y) by funext y; rw [Finset.sum_apply]]
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => a i)] with y hy
  exact ContMDiffAt.sum_section hy

theorem V.congr (a : V x X) (e : Y =ᶠ[𝓝 x] X) : V x Y := by
  filter_upwards [a,e.eventuallyEq_nhds] with y u v
  apply u.congr_of_eventuallyEq
  filter_upwards [v] with z hz
  rw [hz]

theorem ext_self (v : Tangent M x) : extend x v x = v :=
  ((isInvertible_mfderiv_extChartAt (I := M.model) (mem_extChartAt_source x)).inverse_apply_eq).mpr rfl

theorem ext_v (v : Tangent M x) : V x (extend x v) := by
  let c := components x x v
  let B := Pi.basisFun ℝ (Fin M.dim)
  have hv : V x (∑ i, B.repr c i • (fun y => frame x y i : TangentField M)) := by
    apply V.sum
    intro i
    exact S.smul (f := fun _ => B.repr c i) (Eventually.of_forall fun _ => contMDiffAt_const)
      (vf x (mem_extChartAt_source x) i)
  apply hv.congr
  filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
  unfold extend
  apply (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mpr
  erw [Finset.sum_apply, map_sum]
  refine Eq.trans (B.sum_repr c).symm ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, map_smul]
  apply congrArg ((B.repr c i) • ·)
  change B i = components x y (frame x y i)
  simp [B, Pi.basisFun_apply, frame_deriv x y hy]

variable {b : ∀ z : M, Frame M z}
def Fm (x : M) (b : ∀ z : M, Frame M z) := ∀ i, V x (fun y => b y i)

theorem invS (hb : Fm x b) (i j : Fin M.dim) :
    S x (fun y => (gram g y (b y))⁻¹ i j) := by
  have ha : ∀ i j, S x (fun y => gram g y (b y) i j) :=
    fun i j => V.pair g (hb i) (hb j)
  have det (A : M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
      (h : ∀ i j, S x (fun y => A y i j)) : S x (fun y => (A y).det) := by
    simp_rw [Matrix.det_apply']
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with z hz
    exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun k _ => hz _ _)
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply S.mul
  · filter_upwards [det _ ha] with y hy
    exact hy.inv₀ (gram_pos g _ _).det_pos.ne'
  · apply det
    intro k m
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact Eventually.of_forall fun _ => contMDiffAt_const
    · simp only [Matrix.updateRow_ne hk]
      exact ha k m

theorem repr_eq (B : Frame M x) (v : Tangent M x) (i : Fin M.dim) :
    B.repr v i = ∑ j, (gram g x B)⁻¹ i j * g.g x (B j) v := by
  let A := gram g x B
  have e : (fun j => g.g x (B j) v) = A.mulVec (B.equivFun v) := by
    funext j
    conv_lhs => rhs; rw [← B.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A, gram,
      Matrix.of_apply, Module.Basis.equivFun_apply, mul_comm]
  change B.equivFun v i = A⁻¹.mulVec (fun j => g.g x (B j) v) i
  rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
    (isUnit_iff_ne_zero.mpr (gram_pos g x B).det_pos.ne'), Matrix.one_mulVec]

/-- Linearity over functions smooth near the evaluation point. -/
structure Tensor (x : M) (L : TangentField M → ℝ) : Prop where
  add : ∀ {X Y}, V x X → V x Y → L (X + Y) = L X + L Y
  smul : ∀ {f X}, S x f → V x X → L (f • X) = f x * L X

variable {L : TangentField M → ℝ}
include g in
/-- A frame here is a basis everywhere, with smoothness required only near x. -/
theorem Tensor.expand (t : Tensor x L) (hb : Fm x b) (a : V x X) :
    L X = ∑ i, (b x).repr (X x) i * L (fun y => b y i) := by
  let c := fun i y => (b y).repr (X y) i
  let u : Fin M.dim → TangentField M := fun i => c i • (fun y => b y i : TangentField M)
  have hc (i) : S x (c i) := by
    simp_rw [c, repr_eq g]
    exact S.sum fun j => (invS g hb i j).mul (V.pair g (hb j) a)
  have hu (i) : V x (u i) := (hc i).smul (hb i)
  have hs (s : Finset (Fin M.dim)) : L (∑ i ∈ s, u i) = ∑ i ∈ s, L (u i) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := t.smul (f := fun _ => 0) (Eventually.of_forall fun _ => contMDiffAt_const) a
      change L ((0 : M → ℝ) • X) = 0 * L X at h
      simpa using h
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, t.add (hu i) (V.sum s hu), ih]
  have e : (∑ i, u i) = X := by
    funext y
    rw [Finset.sum_apply]
    exact (b y).sum_repr (X y)
  exact (congrArg L e.symm).trans ((hs _).trans (Finset.sum_congr rfl fun i _ => t.smul (hc i) (hb i)))

include g in
theorem Tensor.point (t : Tensor x L) (a : V x X) (b : V x Y) (e : X x = Y x) :
    L X = L Y := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  rw [t.expand g hb a, t.expand g hb b, e]

/-- Koszul pairing with all three fields free to vary. -/
def K (X Y Z : TangentField M) (x : M) :=
  (D X (P g Y Z) x + D Y (P g Z X) x - D Z (P g X Y) x -
    P g X (bracket Y Z) x + P g Y (bracket Z X) x + P g Z (bracket X Y) x) / 2

theorem Ks (a : V x X) (b : V x Y) (c : V x Z) : S x (K g X Y Z) := by
  filter_upwards [a.der (V.pair g b c), b.der (V.pair g c a), c.der (V.pair g a b),
    V.pair g a (b.br c), V.pair g b (c.br a), V.pair g c (a.br b)] with y p q r s t u
  unfold K
  simp_rw [div_eq_mul_inv]
  exact (((((p.add q).sub r).sub s).add t).add u).mul contMDiffAt_const

theorem pd (a : V x X) (b : V x Y) :
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => g.g y (X y) (Y y)) x := (V.pair g a b).diff

set_option linter.unusedSimpArgs false
theorem K1 (b : V x Y) (c : V x Z) : Tensor x (fun X => K g X Y Z x) where
  add := by
    intro U W u w
    unfold K D P
    simp only [bracket,Pi.add_apply,map_add,LinearMap.add_apply,
      mlieBracket_add_left u.diff w.diff, mlieBracket_add_right u.diff w.diff,
      mvfderiv_fun_add (pd g c u) (pd g c w), mvfderiv_fun_add (pd g u b) (pd g w b),
      add_apply]
    ring
  smul := by
    intro f U hf u
    unfold K D P
    simp only [bracket,Pi.smul_apply', Pi.smul_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
      mlieBracket_smul_left hf.diff u.diff, mlieBracket_smul_right hf.diff u.diff,
      map_add, mvfderiv_fun_mul hf.diff (pd g c u), mvfderiv_fun_mul hf.diff (pd g u b),
      add_apply, smul_apply, g.symm x]
    ring

theorem K3 (a : V x X) (b : V x Y) : Tensor x (fun Z => K g X Y Z x) where
  add := by
    intro U W u w
    unfold K D P
    simp only [bracket,Pi.add_apply,map_add,LinearMap.add_apply,
      mlieBracket_add_left u.diff w.diff, mlieBracket_add_right u.diff w.diff,
      mvfderiv_fun_add (pd g b u) (pd g b w), mvfderiv_fun_add (pd g u a) (pd g w a),
      add_apply]
    ring
  smul := by
    intro f U hf u
    unfold K D P
    simp only [bracket,Pi.smul_apply', Pi.smul_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
      mlieBracket_smul_left hf.diff u.diff, mlieBracket_smul_right hf.diff u.diff,
      map_add, mvfderiv_fun_mul hf.diff (pd g b u), mvfderiv_fun_mul hf.diff (pd g u a),
      add_apply, smul_apply, g.symm x]
    ring

theorem K2a (a : V x X) (c : V x Z) (u : V x Y) (w : V x W) :
    K g X (Y+W) Z x = K g X Y Z x + K g X W Z x := by
    unfold K D P
    simp only [bracket,Pi.add_apply,map_add,LinearMap.add_apply,
      mlieBracket_add_left u.diff w.diff, mlieBracket_add_right u.diff w.diff,
      mvfderiv_fun_add (pd g a u) (pd g a w), mvfderiv_fun_add (pd g u c) (pd g w c),
      add_apply]
    ring

theorem K2m (a : V x X) (c : V x Z) (hf : S x f) (u : V x Y) :
    K g X (f • Y) Z x = D X f x * g.g x (Y x) (Z x) + f x * K g X Y Z x := by
    unfold K D P
    simp only [bracket,Pi.smul_apply', Pi.smul_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
      mlieBracket_smul_left hf.diff u.diff, mlieBracket_smul_right hf.diff u.diff,
      map_add, mvfderiv_fun_mul hf.diff (pd g a u), mvfderiv_fun_mul hf.diff (pd g u c),
      add_apply, smul_apply, g.symm x]
    ring

theorem frame_base (i : Fin M.dim) : frame x x i = basis x i := by
  have h := frame_deriv x x (mem_extChartAt_source x) i
  unfold components at h
  rw [mfderiv_extChartAt_self] at h
  change frame x x i = Pi.single i 1 at h
  rw [h]
  simp [basis, Pi.basisFun_apply]
  rfl

theorem sharp_basis (l : Tangent M x → ℝ) (k : Fin M.dim) :
    g.g x (basis x k) (sharp g x l) = l (basis x k) := by
  let A := gram g x (basis x)
  have h := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (gram_pos g x (basis x)).det_pos.ne')
  have hh := congrFun (congrArg (fun T => Matrix.mulVec T (fun j => l (basis x j))) h) k
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hh
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at hh
  unfold sharp
  simp only [map_sum, map_smul, smul_eq_mul]
  simpa only [A, gram, Matrix.of_apply, mul_comm] using hh

/-- Identify the pairing for the chart-centered definition of the connection. -/
theorem dual (a : V x X) (b : V x Y) (c : V x Z) :
    g.g x (Z x) (nabla g X Y x) = K g X Y Z x := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  rw [(K3 g a b).expand g hb c]
  conv_lhs => arg 1; rw [← (frame x x).sum_repr (Z x)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [frame_base, nabla, leviCivita, sharp_basis]
  let U := extend x (X x)
  let W := extend x (basis x i)
  have hu : V x U := ext_v _
  have hw : V x W := ext_v _
  have e : koszul g Y x (X x) (basis x i) = K g U Y W x := by
    unfold K D P
    rw [show U x = X x from ext_self _, show W x = basis x i from ext_self _]
    rfl
  exact e.trans (((K1 g b hw).point g hu a (ext_self _)).trans
    ((K3 g a b).point g hw (hb i) ((ext_self _).trans (frame_base i).symm)))

theorem V.cov (a : V x X) (b : V x Y) : V x (nabla g X Y) := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  let u := fun i j => (fun y => (gram g y (frame x y))⁻¹ i j * K g X Y (fun z => frame x z j) y)
  have hv : V x (∑ i, ((fun y => ∑ j, u i j y) •
      (fun y => frame x y i : TangentField M))) :=
    V.sum _ fun i => (S.sum fun j => (invS g hb i j).mul (Ks g a b (hb j))).smul (hb i)
  apply hv.congr
  filter_upwards [a.near,b.near,eventually_all.mpr fun i => (hb i).near] with y p q r
  rw [Finset.sum_apply]
  refine ((frame x y).sum_repr (nabla g X Y y)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [repr_eq g, Pi.smul_apply']
  exact congrArg (· • frame x y i) (Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (dual g p q (r j)))

theorem extP (u v : Tangent M x)
    (h : ∀ Z, V x Z → g.g x (Z x) u = g.g x (Z x) v) : u = v := by
  apply metric_ext g
  intro w
  rw [g.symm x u, g.symm x v]
  simpa only [ext_self] using h _ (ext_v w)

theorem N1a (a : V x X) (b : V x Y) (c : V x Z) :
    nabla g (X+Y) Z x = nabla g X Z x + nabla g Y Z x := by
  apply extP g
  intro W w
  rw [map_add, dual g (a.add b) c w, dual g a c w, dual g b c w]
  exact (K1 g c w).add a b
theorem N1m (hf : S x f) (a : V x X) (b : V x Y) :
    nabla g (f • X) Y x = f x • nabla g X Y x := by
  apply extP g
  intro W w
  rw [map_smul, dual g (hf.smul a) b w, dual g a b w]
  exact (K1 g b w).smul hf a
theorem N2a (a : V x X) (b : V x Y) (c : V x Z) :
    nabla g X (Y+Z) x = nabla g X Y x + nabla g X Z x := by
  apply extP g
  intro W w
  rw [map_add, dual g a (b.add c) w, dual g a b w, dual g a c w, K2a g a w b c]
theorem N2m (hf : S x f) (a : V x X) (b : V x Y) :
    nabla g X (f • Y) x = D X f x • Y x + f x • nabla g X Y x := by
  apply extP g
  intro W w
  rw [map_add, map_smul, map_smul, dual g a (hf.smul b) w, dual g a b w,
    K2m g a w hf b, g.symm x (Y x)]
  rfl

theorem Ncongr (a : V x X) (b : V x Y) (c : V x Z) (e : Y =ᶠ[𝓝 x] Z) :
    nabla g X Y x = nabla g X Z x := by
  classical
  let p : M → ℝ := fun y => if Y y = Z y then 1 else 0
  have ep : p =ᶠ[𝓝 x] fun _ => 1 := e.mono fun y h => ite_eq_left h
  have hp : S x p := ep.eventuallyEq_nhds.mono fun _ h =>
    contMDiffAt_const.congr_of_eventuallyEq h
  have eq : p • Y = p • Z := by
    funext y
    simp only [Pi.smul_apply', p]
    split <;> simp_all only [zero_smul, one_smul]
  have h := congrArg (fun U => nabla g X U x) eq
  rw [N2m g hp a b, N2m g hp a c, ep.eq_of_nhds, e.eq_of_nhds, one_smul, one_smul] at h
  exact add_left_cancel h

theorem Bm (hf : S x f) (b : V x Y) :
    bracket X (f • Y) x = D X f x • Y x + f x • bracket X Y x :=
  mlieBracket_smul_right hf.diff b.diff
theorem Ba (b : V x Y) (c : V x Z) :
    bracket X (Y+Z) x = bracket X Y x + bracket X Z x :=
  mlieBracket_add_right b.diff c.diff


theorem Nadd (a : V x X) (b : V x Y) (c : V x Z) :
    nabla g X (Y + Z) =ᶠ[𝓝 x] nabla g X Y + nabla g X Z := by
  filter_upwards [a.near,b.near,c.near] with y p q r
  exact N2a g p q r

theorem Nmul (hf : S x f) (a : V x X) (b : V x Y) :
    nabla g X (f • Y) =ᶠ[𝓝 x] D X f • Y + f • nabla g X Y := by
  filter_upwards [hf.near,a.near,b.near] with y p q r
  exact N2m g p q r

theorem Nfirst (e : Y x = Z x) : nabla g Y X x = nabla g Z X x := by
  unfold nabla; rw [e]

theorem Bmul (hf : S x f) (b : V x Y) (X : TangentField M) :
    bracket X (f • Y) =ᶠ[𝓝 x] D X f • Y + f • bracket X Y := by
  filter_upwards [hf.near,b.near] with y p q
  exact Bm p q

theorem BB (hf : S x f) (_a : V x X) (b : V x Y) (c : V x Z) :
    bracket X (bracket Y (f • Z)) x =
      (D X (D Y f) x • Z x + D Y f x • bracket X Z x) +
      (D X f x • bracket Y Z x + f x • bracket X (bracket Y Z) x) := by
  have h : bracket X (bracket Y (f • Z)) x =
      bracket X (D Y f • Z + f • bracket Y Z) x :=
    Filter.EventuallyEq.mlieBracket_vectorField_eq (I := M.model)
      (EventuallyEq.refl _ _) (Bmul hf c Y)
  rw [h, Ba ((b.der hf).smul c) (hf.smul (b.br c)), Bm (b.der hf) c, Bm hf (b.br c)]

theorem jac (a : V x X) (b : V x Y) (c : V x Z) :
    bracket X (bracket Y Z) x = bracket (bracket X Y) Z x + bracket Y (bracket X Z) x :=
  leibniz_identity_mlieBracket_apply
    (a.self_of_nhds.of_le (by simp)) (b.self_of_nhds.of_le (by simp))
    (c.self_of_nhds.of_le (by simp))

/-- Apply Jacobi to a scalar multiple to cancel second derivatives in curvature. -/
theorem comm (hf : S x f) (a : V x X) (b : V x Y) (c : V x Z) :
    D X (D Y f) x • Z x = D (bracket X Y) f x • Z x + D Y (D X f) x • Z x := by
  have e := jac a b (hf.smul c)
  rw [BB hf a b c, BB hf b a c, Bm hf c, jac a b c, smul_add] at e
  apply add_right_cancel (b := D Y f x • bracket X Z x + (D X f x • bracket Y Z x + (f x • bracket (bracket X Y) Z x + f x • bracket Y (bracket X Z) x)))
  exact (show _ = _ by abel).trans (e.trans (by abel))

theorem NN (hf : S x f) (a : V x X) (b : V x Y) (c : V x Z) :
    nabla g X (nabla g Y (f • Z)) x =
      (D X (D Y f) x • Z x + D Y f x • nabla g X Z x) +
      (D X f x • nabla g Y Z x + f x • nabla g X (nabla g Y Z) x) := by
  rw [Ncongr g a (V.cov g b (hf.smul c))
    (((b.der hf).smul c).add (hf.smul (V.cov g b c))) (Nmul g hf b c),
    N2a g a ((b.der hf).smul c) (hf.smul (V.cov g b c)), N2m g (b.der hf) a c,
    N2m g hf a (V.cov g b c)]

theorem NNa (a : V x X) (b : V x Y) (c : V x Z) (d : V x W) :
    nabla g X (nabla g Y (Z+W)) x =
      nabla g X (nabla g Y Z) x + nabla g X (nabla g Y W) x := by
  rw [Ncongr g a (V.cov g b (c.add d))
    ((V.cov g b c).add (V.cov g b d)) (Nadd g b c d),
    N2a g a (V.cov g b c) (V.cov g b d)]

theorem R3a (a : V x X) (b : V x Y) (c : V x Z) (d : V x W) :
    curvature g X Y (Z+W) x = curvature g X Y Z x + curvature g X Y W x := by
  unfold curvature
  rw [NNa g a b c d, NNa g b a c d, N2a g (a.br b) c d]
  abel

theorem R3m (hf : S x f) (a : V x X) (b : V x Y) (c : V x Z) :
    curvature g X Y (f • Z) x = f x • curvature g X Y Z x := by
  unfold curvature
  rw [NN g hf a b c, NN g hf b a c, N2m g hf (a.br b) c, comm hf a b c,
    smul_sub, smul_sub]
  abel

theorem R2a (a : V x X) (b : V x Y) (c : V x Z) (d : V x W) :
    curvature g X (Y+Z) W x = curvature g X Y W x + curvature g X Z W x := by
  have e : nabla g (Y+Z) W =ᶠ[𝓝 x] nabla g Y W + nabla g Z W := by
    filter_upwards [b.near,c.near,d.near] with y p q r
    exact N1a g p q r
  unfold curvature
  rw [Ncongr g a (V.cov g (b.add c) d) ((V.cov g b d).add (V.cov g c d)) e,
    N2a g a (V.cov g b d) (V.cov g c d), N1a g b c (V.cov g a d),
    Nfirst g (X := W) (Y := bracket X (Y+Z)) (Z := bracket X Y + bracket X Z) (Ba b c),
    N1a g (a.br b) (a.br c) d]
  abel

theorem R2m (hf : S x f) (a : V x X) (b : V x Y) (c : V x Z) :
    curvature g X (f • Y) Z x = f x • curvature g X Y Z x := by
  have e : nabla g (f • Y) Z =ᶠ[𝓝 x] f • nabla g Y Z := by
    filter_upwards [hf.near,b.near,c.near] with y p q r
    exact N1m g p q r
  unfold curvature
  rw [Ncongr g a (V.cov g (hf.smul b) c) (hf.smul (V.cov g b c)) e,
    N2m g hf a (V.cov g b c), N1m g hf b (V.cov g a c),
    Nfirst g (X := Z) (Y := bracket X (f • Y)) (Z := D X f • Y + f • bracket X Y) (Bm hf b),
    N1a g ((a.der hf).smul b) (hf.smul (a.br b)) c,
    N1m g (a.der hf) b c, N1m g hf (a.br b) c, smul_sub, smul_sub]
  abel

theorem Rswap (a : V x X) (b : V x Y) (c : V x Z) :
    curvature g X Y Z x = -curvature g Y X Z x := by
  have hm : S x (fun _ => -1) := Eventually.of_forall fun _ => contMDiffAt_const
  have e : bracket X Y x = (((fun _ : M => (-1 : ℝ)) • bracket Y X : TangentField M) x) := by
    rw [Pi.smul_apply', neg_one_smul]
    exact mlieBracket_swap_apply
  unfold curvature
  rw [Nfirst g (X := Z) e, N1m g hm (b.br a) c, neg_one_smul]
  abel

def R (X Y Z W : TangentField M) (x : M) := g.g x (curvature g X Y Z x) (W x)

theorem R1 (b : V x Y) (c : V x Z) (W : TangentField M) :
    Tensor x (fun X => R g X Y Z W x) where
  add := by
    intro U T u t
    unfold R
    rw [Rswap g (u.add t) b c, R2a g b u t c, Rswap g u b c, Rswap g t b c,
      neg_add, map_add, LinearMap.add_apply]
  smul := by
    intro f U hf u
    unfold R
    rw [Rswap g (hf.smul u) b c, R2m g hf b u c, Rswap g u b c, ← smul_neg,
      map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem R4 (X Y Z : TangentField M) : Tensor x (fun W => R g X Y Z W x) where
  add := by intros; simp only [R, Pi.add_apply, map_add]
  smul := by intros; simp only [R, Pi.smul_apply', map_smul, smul_eq_mul]

theorem Rs (a : V x X) (b : V x Y) (c : V x Z) (d : V x W) :
    S x (R g X Y Z W) :=
  V.pair g (((V.cov g a (V.cov g b c)).sub (V.cov g b (V.cov g a c))).sub
    (V.cov g (a.br b) c)) d

def tr (b : ∀ z : M, Frame M z) (L : TangentField M → TangentField M → ℝ) (x : M) :=
  ∑ i, ∑ j, (gram g x (b x))⁻¹ i j * L (fun y => b y i) (fun y => b y j)

theorem coeff (A B : Frame M x) (i k : Fin M.dim) :
    (∑ j, (gram g x A)⁻¹ i j * B.repr (A j) k) =
    ∑ l, (gram g x B)⁻¹ k l * A.repr (B l) i := by
  simp_rw [repr_eq g B (A _), repr_eq g A (B _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [g.symm x (B l), mul_left_comm]

/-- Invariance of contraction by the inverse metric under a change of smooth frame. -/
theorem tr_change {a b : ∀ z : M, Frame M z} (ha : Fm x a) (hb : Fm x b)
    (L : TangentField M → TangentField M → ℝ)
    (h₁ : ∀ Y, V x Y → Tensor x (fun X => L X Y))
    (h₂ : ∀ X, V x X → Tensor x (L X)) :
    tr g a L x = tr g b L x := by
  let A := fun i => (fun y => a y i : TangentField M)
  let B := fun i => (fun y => b y i : TangentField M)
  have row (i) : (∑ j, (gram g x (a x))⁻¹ i j * L (A i) (A j)) =
      ∑ k, ∑ l, (gram g x (b x))⁻¹ k l * ((a x).repr (B l x) i * L (A i) (B k)) := by
    have exp (j) : L (A i) (A j) = ∑ k, (b x).repr (a x j) k * L (A i) (B k) :=
      (h₂ _ (ha i)).expand g hb (ha j)
    simp_rw [exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [coeff g]
  change (∑ i, ∑ j, (gram g x (a x))⁻¹ i j * L (A i) (A j)) = _
  simp_rw [row]
  rw [Finset.sum_comm]
  have sym : (gram g x (b x))⁻¹.IsSymm :=
    Matrix.IsSymm.inv (show (gram g x (b x)).IsSymm from Matrix.ext fun i j => g.symm x _ _)
  unfold tr
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum, (h₁ _ (hb k)).expand g ha (hb l)]
  rw [show (gram g x (b x))⁻¹ l k = (gram g x (b x))⁻¹ k l from congrFun (congrFun sym k) l]

def Ric (Y Z : TangentField M) (x : M) := ricci g x (Y x) (Z x)

theorem ric_frame (hb : Fm x b) (p : V x Y) (q : V x Z) :
    Ric g Y Z x = tr g b (fun U W => R g U Y Z W x) x := by
  have hx : Fm x (frame x) := vf x (mem_extChartAt_source x)
  refine Eq.trans ?_ (tr_change g hx hb _ (fun W _ => R1 g p q W)
    (fun U _ => R4 g U Y Z))
  unfold Ric ricci traceMetric tr
  rw [show frame x x = basis x from Module.Basis.eq_of_apply_eq fun i => frame_base i]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (_ * ·)
  let U := extend x (basis x i)
  let W := extend x (basis x j)
  have hu : V x U := ext_v _
  have hw : V x W := ext_v _
  have t₂ : Tensor x (fun T => R g U T (extend x (Z x)) W x) := by
    constructor
    · intro A B a b
      rw [R, R, R, R2a g hu a b (ext_v _), map_add, LinearMap.add_apply]
    · intro f A hf a
      rw [R, R, R2m g hf hu a (ext_v _), map_smul, LinearMap.smul_apply, smul_eq_mul]
  have t₃ : Tensor x (fun T => R g U Y T W x) := by
    constructor
    · intro A B a b
      rw [R, R, R, R3a g hu p a b, map_add, LinearMap.add_apply]
    · intro f A hf a
      rw [R, R, R3m g hf hu p a, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have e : rm g x (basis x i) (Y x) (Z x) (basis x j) =
      R g U (extend x (Y x)) (extend x (Z x)) W x := by
    unfold R
    rw [show W x = basis x j from ext_self _]
    rfl
  refine e.trans ((t₂.point g (ext_v _) p (ext_self _)).trans
    ((t₃.point g (ext_v _) q (ext_self _)).trans ?_))
  exact ((R1 g p q W).point g hu (hx i) ((ext_self _).trans (frame_base i).symm)).trans
    ((R4 g _ Y Z).point g hw (hx j) ((ext_self _).trans (frame_base j).symm))

theorem Ric1 (q : V x Z) : Tensor x (fun Y => Ric g Y Z x) := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  constructor
  · intro U W u w
    rw [ric_frame g hb (u.add w) q, ric_frame g hb u q, ric_frame g hb w q]
    unfold tr R
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [R2a g (hb i) u w q, map_add, LinearMap.add_apply, mul_add]
  · intro f U hf u
    rw [ric_frame g hb (hf.smul u) q, ric_frame g hb u q]
    unfold tr R
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [R2m g hf (hb i) u q, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]

theorem Ric2 (p : V x Y) : Tensor x (fun Z => Ric g Y Z x) := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  constructor
  · intro U W u w
    rw [ric_frame g hb p (u.add w), ric_frame g hb p u, ric_frame g hb p w]
    unfold tr R
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [R3a g (hb i) p u w, map_add, LinearMap.add_apply, mul_add]
  · intro f U hf u
    rw [ric_frame g hb p (hf.smul u), ric_frame g hb p u]
    unfold tr R
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [R3m g hf (hb i) p u, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]

theorem S.congr (a : S x f) (e : h =ᶠ[𝓝 x] f) : S x h :=
  (a.and e.eventuallyEq_nhds).mono fun _ ⟨u,v⟩ => u.congr_of_eventuallyEq v

theorem Fm.near (hb : Fm x b) : ∀ᶠ y in 𝓝 x, Fm y b :=
  eventually_all.mpr fun i => (hb i).near

theorem RicS (p : V x Y) (q : V x Z) : S x (Ric g Y Z) := by
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  apply S.congr (S.sum fun i => S.sum fun j =>
    (invS g hb i j).mul (Rs g (hb i) p q (hb j)))
  filter_upwards [hb.near,p.near,q.near] with y r u v
  exact ric_frame g r u v

theorem scalar_frame (hb : Fm x b) :
    scalar g x = tr g b (fun Y Z => Ric g Y Z x) x := by
  have hx : Fm x (frame x) := vf x (mem_extChartAt_source x)
  refine Eq.trans ?_ (tr_change g hx hb _ (fun _ q => Ric1 g q) (fun _ p => Ric2 g p))
  unfold scalar traceMetric tr Ric
  dsimp only
  rw [show frame x x = basis x from Module.Basis.eq_of_apply_eq fun i => frame_base i]

theorem smooth (g : RiemannianMetric M) : ScalarOn M univ (scalar g) := by
  intro x _
  have hb : Fm x (frame x) := vf x (mem_extChartAt_source x)
  have hs : S x (scalar g) :=
    S.congr (S.sum fun i => S.sum fun j =>
      (invS g hb i j).mul (RicS g (hb i) (hb j))) (hb.near.mono fun _ r => scalar_frame g r)
  exact hs.self_of_nhds.contMDiffWithinAt

theorem scalarSmooth : scalarSmoothType := by
  intro M _ _ _ g _ _ _
  exact smooth g

end IndexGeometry.GEO12.YamabeScalarSmooth
