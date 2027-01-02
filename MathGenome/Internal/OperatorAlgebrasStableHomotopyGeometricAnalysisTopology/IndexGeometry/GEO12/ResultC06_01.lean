import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Filter Set VectorField Manifold
namespace IndexGeometry.GEO12
open Gauge Geometry
namespace C601
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {x : M} {U : Set M}

abbrev VF (x : M) (X : TangentField M) :=
  ContMDiffAt M.model M.model.tangent ∞ (fun y => (⟨y,X y⟩ : TangentBundle M.model M)) x
abbrev DF (x : M) (X : TangentField M) :=
  MDifferentiableAt M.model M.model.tangent (fun y => (⟨y,X y⟩ : TangentBundle M.model M)) x
abbrev S (x : M) (f : M → Mat r) :=
  ∀ i j, ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => f y i j) x
abbrev D (x : M) (f : M → Mat r) :=
  ∀ i j, MDifferentiableAt M.model 𝓘(ℝ, ℂ) (fun y => f y i j) x
def ev (A : Form M r 1) (X : TangentField M) := fun y => part A y (X y)
def dir (X : TangentField M) (f : M → Mat r) := fun y => diff f y (X y)

variable {X Y Z : TangentField M} {A : Form M r 1} {f g : M → Mat r}

lemma S.md (h : S x f) : D x f := fun i j => (h i j).mdifferentiableAt (by simp)
lemma S.plus (h : S x f) (k : S x g) : S x (f+g) := fun i j => (h i j).add (k i j)
lemma S.minus (h : S x f) (k : S x g) : S x (f-g) := fun i j => (h i j).sub (k i j)
lemma S.times (h : S x f) (k : S x g) : S x (f*g) := by
  intro i j
  simp only [Pi.mul_apply, Matrix.mul_apply]
  exact ContMDiffAt.sum (f := fun a y => f y i a * g y a j) fun a _ =>
    contMDiffAt_iff.mpr ⟨(h i a).continuousAt.mul (k a j).continuousAt,
      (contMDiffAt_iff.mp (h i a)).2.mul (contMDiffAt_iff.mp (k a j)).2⟩

lemma S.along (h : S x f) (k : VF x X) : S x (dir X f) := by
  intro i j
  exact (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).contMDiffAt.comp x
    (((h i j).contMDiffAt_tangentMap (X := (⟨x,X x⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)).comp x k)

lemma evS (o : IsOpen U) (a : SmoothOnForm U A) (hx : x ∈ U)
    (k : ∀ᶠ y in 𝓝 x, VF y X) : S x (ev A X) := by
  obtain ⟨V,hV,op,m⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) k)
  exact fun i j => (a V op (fun _ h => (hV h).1) (fun _ => X)
    (fun _ _ h => ((hV h).2).contMDiffWithinAt) i j).contMDiffAt (op.mem_nhds m)

@[simp] lemma ext_self (v : Tangent M x) : extend x v x = v := by
  unfold extend components
  rw [mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  rfl

abbrev CV (M : Manifold) (v : Model M) : ∀ z : Model M, TangentSpace 𝓘(ℝ, Model M) z :=
  fun _ => v
lemma cvSmooth (v z : Model M) :
    ContMDiffAt 𝓘(ℝ, Model M) 𝓘(ℝ, Model M).tangent ∞ (T% (CV M v)) z :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

lemma extVF (v : Tangent M x) : ∀ᶠ y in 𝓝 x, VF y (extend x v) := by
  filter_upwards [(chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
  exact (cvSmooth (M := M) (components x x v) _).mpullback_vectorField_preimage
    (contMDiffOn_extChartAt (n := ∞) |>.contMDiffAt
      ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).open_source.mem_nhds hy)) (isInvertible_mfderiv_extChartAt (by simpa using hy : y ∈ (extChartAt M.model x).source)) (by simp)

lemma extBracket (u v : Tangent M x) :
    ∀ᶠ y in 𝓝 x, Geometry.bracket (extend x u) (extend x v) y = 0 := by
  filter_upwards [(chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
  have h : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model x) y :=
    contMDiffOn_extChartAt.contMDiffAt ((chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).open_source.mem_nhds hy)
  have : IsManifold M.model (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have e := mpullback_mlieBracket
    ((cvSmooth (M := M) (components x x u) _).mdifferentiableAt (by simp))
    ((cvSmooth (M := M) (components x x v) _).mdifferentiableAt (by simp)) h (by simp)
  refine e.symm.trans ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  simp [mpullback, lieBracketWithin, CV]
  exact ContinuousLinearMap.map_zero _

def L (A : Form M r 1) (x : M) : Tangent M x →ₗ[ℝ] Mat r :=
  (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (A x)
lemma lev (A : Form M r 1) (X : TangentField M) (x : M) : ev A X x = L A x (X x) := rfl

open Bundle FiberBundle

/-- Expand a differentiable field in a smooth local frame. The smoothness test for A only takes smooth fields. -/
lemma evD (o : IsOpen U) (a : SmoothOnForm U A) (hx : x ∈ U)
    (k : DF x X) : D x (ev A X) := by
  let t := trivializationAt (Model M) (Tangent M) x
  have m : x ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  let b := Pi.basisFun ℝ (Fin M.dim)
  let s := t.localFrame b
  let c := t.localFrameCoeff M.model b
  have hs (i) : S x (ev A (s i)) := by
    apply evS o a hx
    filter_upwards [t.open_baseSet.mem_nhds m] with y hy
    exact contMDiffAt_localFrame_of_mem ∞ _ b i hy
  have hc (i) : MDifferentiableAt M.model 𝓘(ℝ,ℝ) (LinearMap.piApply (c i) X) x :=
    mdifferentiableAt_localFrameCoeff b m k i
  intro j l
  apply (MDifferentiableAt.sum (t := Finset.univ)
    (f := fun i y => c i y (X y) • ev A (s i) y j l)
    (fun i _ => (hc i).smul ((hs i).md j l))).congr_of_eventuallyEq
  filter_upwards [t.eventually_eq_localFrame_sum_coeff_smul (I := M.model) b m (s := X)] with y hy
  simp only [lev, Finset.sum_apply]
  conv => lhs; rw [hy, map_sum]
  simp [map_smul, Matrix.sum_apply]
  rfl

lemma dir_add (h : D x f) (k : D x g) :
    dir X (f+g) x = dir X f x + dir X g x := by
  ext i j
  exact DFunLike.congr_fun (mvfderiv_add (h i j) (k i j)) (X x)
lemma dir_sub (h : D x f) (k : D x g) :
    dir X (f-g) x = dir X f x - dir X g x := by
  ext i j
  exact DFunLike.congr_fun (mvfderiv_sub (h i j) (k i j)) (X x)
lemma dir_smul {b : M → ℝ} (h : MDifferentiableAt M.model 𝓘(ℝ,ℝ) b x) (k : D x g) :
    dir X (b • g) x = b x • dir X g x + mvfderiv M.model b x (X x) • g x := by
  ext i j
  exact DFunLike.congr_fun (mvfderiv_smul h (k i j)) (X x)
lemma dir_congr (h : f =ᶠ[𝓝 x] g) : dir X f x = dir X g x := by
  ext i j
  have e : (fun y => f y i j) =ᶠ[𝓝 x] fun y => g y i j :=
    h.mono fun _ he => congrArg (fun m : Mat r => m i j) he
  exact DFunLike.congr_fun e.mfderiv_eq (X x)

lemma chartD {b : M → ℂ} (h : MDifferentiableAt M.model 𝓘(ℝ,ℂ) b x) (v : Tangent M x) :
    mvfderiv M.model b x v =
      fderivWithin ℝ (b ∘ (extChartAt M.model x).symm) (range M.model)
        (extChartAt M.model x x) (tangentSpaceCastModel M.model x v) := by
  unfold mvfderiv mfderiv
  rw [ite_eq_left h]
  rfl

lemma dir_mul (h : S x f) (k : S x g) :
    dir X (f*g) x = dir X f x * g x + f x * dir X g x := by
  ext i j
  change mvfderiv M.model (fun y => (f*g) y i j) x (X x) = _
  rw [chartD ((h.times k).md i j)]
  let φ := extChartAt M.model x
  have u := M.model.uniqueDiffOn (φ x) (show φ x ∈ range M.model from ⟨_,rfl⟩)
  let a := fun l z => f (φ.symm z) i l
  let b := fun l z => g (φ.symm z) l j
  have ha (l) : DifferentiableWithinAt ℝ (a l) (range M.model) (φ x) :=
    ((mdifferentiableAt_iff _ _).mp (h.md i l)).2
  have hb (l) : DifferentiableWithinAt ℝ (b l) (range M.model) (φ x) :=
    ((mdifferentiableAt_iff _ _).mp (k.md l j)).2
  change fderivWithin ℝ (fun z => ∑ l, a l z * b l z) (range M.model) (φ x) _ = _
  rw [fderivWithin_fun_sum (A := fun l z => a l z * b l z) u
    (fun l _ => (ha l).mul (hb l)), sum_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [fderivWithin_fun_mul u (ha l) (hb l)]
  have ea : dir X f x i l = _ := chartD (h.md i l) (X x)
  have eb : dir X g x l j = _ := chartD (k.md l j) (X x)
  rw [ea, eb]
  simp [a,b,φ, Function.comp_def, mul_comm, add_comm]


/-- In the chart at x, differentiation along the extension is differentiation in a fixed direction. Work within the model range to include boundary points. -/
lemma dir_chart (h : ∀ᶠ y in 𝓝 x, S y f) (v : Tangent M x) (i j : Fin r) :
    let φ := extChartAt M.model x
    (fun z => dir (extend x v) f (φ.symm z) i j) =ᶠ[𝓝[range M.model] (φ x)]
      fun z => fderivWithin ℝ ((fun y => f y i j) ∘ φ.symm) (range M.model) z
        (tangentSpaceCastModel M.model x v) := by
  intro φ
  have t : Tendsto φ.symm (𝓝[range M.model] (φ x)) (𝓝 x) := by
    have hh := (mdifferentiableWithinAt_extChartAt_symm (I := M.model)
      (mem_extChartAt_target x)).continuousWithinAt
    rw [ContinuousWithinAt, extChartAt_to_inv] at hh
    exact hh
  filter_upwards [t.eventually h, extChartAt_target_mem_nhdsWithin (I := M.model) x,
    self_mem_nhdsWithin] with z hz hm hr
  have e := mvfderiv_comp_mfderivWithin z (hz.md i j)
    (mdifferentiableWithinAt_extChartAt_symm hm)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (M.model.uniqueDiffOn z hr))
  rw [mvfderivWithin_eq_fderivWithin] at e
  refine Eq.trans ?_ (DFunLike.congr_fun e (show TangentSpace 𝓘(ℝ, Model M) z from tangentSpaceCastModel M.model x v)).symm
  rw [ContinuousLinearMap.comp_apply]
  change mvfderiv M.model (fun y => f y i j) _ (extend x v _) = _
  congr 1
  unfold Geometry.extend components
  rw [mfderiv_extChartAt_self]
  apply (isInvertible_mfderiv_extChartAt (φ.map_target hm)).inverse_apply_eq.mpr
  exact (DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hm)
    (tangentSpaceCastModel M.model x v)).symm

lemma commute (h : ∀ᶠ y in 𝓝 x, S y f) (u v : Tangent M x) :
    dir (extend x u) (dir (extend x v) f) x =
    dir (extend x v) (dir (extend x u) f) x := by
  ext i j
  have k := h.self_of_nhds
  have eq (p q : Tangent M x) :
      dir (extend x p) (dir (extend x q) f) x i j = _ :=
    chartD ((k.along (extVF q).self_of_nhds).md i j) (extend x p x)
  rw [eq u v, eq v u, ext_self, ext_self]
  let φ := extChartAt M.model x
  have hc : ContDiffWithinAt ℝ ∞ ((fun y => f y i j) ∘ φ.symm) (range M.model) (φ x) :=
    (contMDiffAt_iff.mp (k i j)).2
  have hm : φ x ∈ range M.model := ⟨_,rfl⟩
  have e := fderivWithin_apply_lieBracket (V := fun _ => tangentSpaceCastModel M.model x u)
    (W := fun _ => tangentSpaceCastModel M.model x v) hc (by simp) M.model.uniqueDiffOn
    (M.model.range_subset_closure_interior hm) hm (differentiableWithinAt_const _) (differentiableWithinAt_const _)
  have aux (q : Tangent M x) := (dir_chart h q i j).fderivWithin_eq (𝕜 := ℝ)
    ((dir_chart h q i j).eq_of_nhdsWithin hm)
  simp only [Function.comp_def]
  rw [aux v, aux u]
  apply sub_eq_zero.mp
  refine e.symm.trans ?_
  simp [lieBracketWithin]


/-- Curvature on arbitrary vector fields, before descending to tangent vectors. -/
def R (A : Form M r 1) (x : M) (X Y : TangentField M) :=
  dir X (ev A Y) x - dir Y (ev A X) x - ev A (Geometry.bracket X Y) x +
    ev A X x * ev A Y x - ev A Y x * ev A X x

lemma R_swap : R A x X Y = -R A x Y X := by
  simp only [R, lev, Geometry.bracket, mlieBracket_swap_apply (V := X) (W := Y), map_neg]
  abel

lemma R_self : R A x X X = 0 := by
  simp [R, lev, Geometry.bracket]

lemma dir_vadd : dir (X+Y) f x = dir X f x + dir Y f x := by
  ext i j
  exact map_add (mvfderiv M.model (fun y => f y i j) x) (X x) (Y x)
lemma dir_vsmul (b : M → ℝ) : dir (b • X) f x = b x • dir X f x := by
  ext i j
  exact map_smul (mvfderiv M.model (fun y => f y i j) x) (b x) (X x)

variable (o : IsOpen U) (a : SmoothOnForm U A) (hx : x ∈ U)
include o a hx in
lemma tensorR (X : TangentField M) :
    TensorialAt M.model (Model M) (R A x X) x where
  smul := by
    intro b Y hb hy
    have h : ev A (b • Y) = b • ev A Y := by funext y; simp [lev]
    unfold R
    rw [h, dir_smul hb (evD o a hx hy), dir_vsmul]
    simp only [Geometry.bracket, mlieBracket_smul_right hb hy, lev, Pi.smul_apply', map_add,
      map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
    abel
  add := by
    intro Y Z hy hz
    have h : ev A (Y + Z) = ev A Y + ev A Z := by funext y; simp [lev]
    unfold R
    rw [h, dir_add (evD o a hx hy) (evD o a hx hz), dir_vadd]
    simp only [Geometry.bracket, mlieBracket_add_right hy hz, lev, Pi.add_apply, map_add,
      add_mul, mul_add]
    abel

include o a hx in
lemma tensorL (Y : TangentField M) :
    TensorialAt M.model (Model M) (fun X => R A x X Y) x where
  smul := by
    intro b X hb hX
    rw [R_swap, (tensorR o a hx Y).smul hb hX, R_swap (X := X), smul_neg]
  add := by
    intro X Z hX hZ
    rw [R_swap, (tensorR o a hx Y).add hX hZ, R_swap (X := X), R_swap (X := Z)]
    abel

def bil (o : IsOpen U) (a : SmoothOnForm U A) (hx : x ∈ U) :=
  TensorialAt.mkHom₂ (R A x) x (fun Y _ => tensorL o a hx Y) (fun X _ => tensorR o a hx X)

lemma bil_eq (h : DF x X) (k : DF x Y) :
    bil o a hx (X x) (Y x) = R A x X Y :=
  TensorialAt.mkHom₂_apply _ _ h k

lemma extDF (u : Tangent M x) : DF x (Geometry.extend x u) :=
  (extVF u).self_of_nhds.mdifferentiableAt (by simp)

def two (o : IsOpen U) (a : SmoothOnForm U A) (hx : x ∈ U) : FormAt x (Mat r) 2 where
  toFun v := bil o a hx (v 0) (v 1)
  map_update_add' := by
    intro _ v i u w
    fin_cases i <;> simp [map_add, Function.update]
  map_update_smul' := by
    intro _ v i c w
    fin_cases i <;> simp [map_smul, Function.update]
  map_eq_zero_of_eq' := by
    intro v i j h ne
    have e : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    have z := bil_eq o a hx (extDF (v 1)) (extDF (v 1))
    rw [ext_self, R_self] at z
    rw [e]; exact z

-- The smooth two-form on U, extended by zero off U.
open Classical in
def F (o : IsOpen U) (a : SmoothOnForm U A) : Form M r 2 :=
  fun x => if h : x ∈ U then two o a h else 0

include hx in
lemma Feq (h : DF x X) (k : DF x Y) (v : Fin 2 → Tangent M x)
    (e : v 0 = X x) (d : v 1 = Y x) : F o a x v = R A x X Y := by
  unfold F
  rw [dite_eq_left hx]
  change bil o a hx (v 0) (v 1) = _
  rw [e, d, bil_eq o a hx h k]

lemma brVF (h : VF x X) (k : VF x Y) : VF x (Geometry.bracket X Y) := by
  have : IsManifold M.model (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold M.model (∞ + 1) M := by simpa using M.regular
  exact h.mlieBracket_vectorField (m := ⊤) (n := ⊤) k (by simp)

lemma Fs : SmoothOnForm U (F o a) := by
  intro V op sub W hw i j y hy
  have wh (l) : ∀ᶠ z in 𝓝 y, VF z (W l) := by
    filter_upwards [op.mem_nhds hy] with z hz
    exact (hw l).contMDiffAt (op.mem_nhds hz)
  have b := evS o a (sub hy) (wh 0)
  have c := evS o a (sub hy) (wh 1)
  have d := evS o a (sub hy) (X := Geometry.bracket (W 0) (W 1))
    ((wh 0).and (wh 1) |>.mono fun _ hh => brVF hh.1 hh.2)
  have sm := ((((c.along (wh 0).self_of_nhds).minus
    (b.along (wh 1).self_of_nhds)).minus d).plus (b.times c)).minus (c.times b)
  apply ContMDiffAt.contMDiffWithinAt
  apply (sm i j).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hy] with z hz
  rw [Feq o a (sub hz) (X := W 0) (Y := W 1)
    (((hw 0).contMDiffAt (op.mem_nhds hz)).mdifferentiableAt (by simp))
    (((hw 1).contMDiffAt (op.mem_nhds hz)).mdifferentiableAt (by simp)) _ rfl rfl]
  rfl
lemma der_one (A : Form M r 1) (X : TangentField M) :
    derivative A X (fun _ => 1) = ev A X := by
  funext y
  unfold derivative ev
  have e : diff (fun _ : M => (1 : Mat r)) y (X y) = 0 := by
    ext i j
    exact DFunLike.congr_fun (mvfderiv_const (I := M.model) (x := y) ((1 : Mat r) i j)) (X y)
  rw [e, zero_add, mul_one]

lemma curv (A : Form M r 1) (u v : Tangent M x) :
    curvatureAt A x u v = R A x (extend x u) (extend x v) := by
  simp only [curvatureAt, der_one]
  simp only [R, dir, derivative, ev]
  abel

include hx in
lemma Fe (v : Fin 2 → Tangent M x) :
    F o a x v = R A x (extend x (v 0)) (extend x (v 1)) :=
  Feq o a hx (extDF _) (extDF _) _ (ext_self _).symm (ext_self _).symm

lemma Rext (A : Form M r 1) (u v : Tangent M x) :
    R A x (extend x u) (extend x v) =
    dir (extend x u) (ev A (extend x v)) x - dir (extend x v) (ev A (extend x u)) x +
    ev A (extend x u) x * ev A (extend x v) x - ev A (extend x v) x * ev A (extend x u) x := by
  unfold R
  rw [lev A (Geometry.bracket _ _), (extBracket u v).self_of_nhds, map_zero, sub_zero]

lemma alt1 (A : Form M r 1) (v : Fin 1 → Tangent M x) :
    A x v = part A x (v 0) := by
  unfold part
  congr 1
  funext i
  fin_cases i
  rfl

open Equiv

/-- Expand the unnormalized alternating sum in degree two. -/
lemma perms2 (b : Perm (Fin 2) → Mat r) :
    (∑ σ, (Perm.sign σ : ℤ) • b σ) = b 1 - b (swap 0 1) := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, Perm.sign_swap (by decide)]
  simp [sub_eq_add_neg]

lemma perms3 (b : Perm (Fin 3) → Mat r) :
    (∑ σ, (Perm.sign σ : ℤ) • b σ) =
    b 1 - b (swap 0 1) - b (swap 0 2) - b (swap 1 2) +
      b (swap 0 1 * swap 1 2) + b (swap 1 2 * swap 0 1) := by
  have h : (Finset.univ : Finset (Perm (Fin 3))) =
      {1,swap 0 1,swap 0 2,swap 1 2,swap 0 1 * swap 1 2,swap 1 2 * swap 0 1} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Perm.sign_mul]
  abel

include hx in
lemma formula (v : Fin 2 → Tangent M x) :
    F o a x v = exteriorD A x v + wedge A A x v := by
  rw [Fe o a hx, Rext, exteriorD, Fin.sum_univ_two, wedge, perms2]
  simp only [alt1, dir, ext_self]
  simp
  unfold ev
  simp only [ext_self]
  abel


/-- The change of frame formula as an alternating one-form. -/
def transformed (A : Form M r 1) (g : M → Mat r) : Form M r 1 := fun y =>
  AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) {
    toFun := transform A g y
    map_add' := by
      intro v w
      have e : diff g y (v+w) = diff g y v + diff g y w := by
        ext i j
        exact map_add (mvfderiv M.model (fun z => g z i j) y) v w
      change (g y)ᴴ * L A y (v+w) * g y + (g y)ᴴ * diff g y (v+w) =
        (g y)ᴴ * L A y v * g y + (g y)ᴴ * diff g y v +
        ((g y)ᴴ * L A y w * g y + (g y)ᴴ * diff g y w)
      rw [map_add, e]
      noncomm_ring
    map_smul' := by
      intro c v
      have e : diff g y (c • v) = c • diff g y v := by
        ext i j
        exact map_smul (mvfderiv M.model (fun z => g z i j) y) c v
      change (g y)ᴴ * L A y (c • v) * g y + (g y)ᴴ * diff g y (c • v) =
        c • ((g y)ᴴ * L A y v * g y + (g y)ᴴ * diff g y v)
      rw [map_smul, e, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_add]
  }

lemma transform_eq (A : Form M r 1) (g : M → Mat r) (X : TangentField M) :
    ev (transformed A g) X =
    (fun y => (g y)ᴴ) * ev A X * g + (fun y => (g y)ᴴ) * dir X g := rfl

lemma S.star (k : S x g) : S x (fun y => (g y)ᴴ) :=
  fun i j => Complex.conjCLE.contDiff.contDiffAt.comp_contMDiffAt (k j i)

variable (hg : FrameChange U g)
include hx hg in
lemma intertwine (A : Form M r 1) (X : TangentField M) :
    g x * ev (transformed A g) X x = ev A X x * g x + dir X g x := by
  rw [transform_eq]
  simp only [Pi.mul_apply, Pi.add_apply, mul_add, ← mul_assoc, (hg.2 x hx).2, one_mul]

include o hg hx in
lemma gs : ∀ᶠ y in 𝓝 x, S y g := by
  filter_upwards [o.mem_nhds hx] with y hy
  exact fun i j => (hg.1 i j).contMDiffAt (o.mem_nhds hy)

include o a hx hg in
lemma covD_eq (X : TangentField M) (v : Tangent M x) :
    g x * dir X (ev (transformed A g) (extend x v)) x =
    dir X (ev A (extend x v)) x * g x + ev A (extend x v) x * dir X g x +
    dir X (dir (extend x v) g) x - dir X g x * ev (transformed A g) (extend x v) x := by
  have sg := (gs o hx hg).self_of_nhds
  have sa := evS o a hx (extVF v)
  have sd := sg.along (extVF v).self_of_nhds
  have sb : S x (ev (transformed A g) (extend x v)) := by
    rw [transform_eq]
    exact ((sg.star.times sa).times sg).plus (sg.star.times sd)
  have e : g * ev (transformed A g) (extend x v) =ᶠ[𝓝 x]
      ev A (extend x v) * g + dir (extend x v) g := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact intertwine hy hg A _
  have t := dir_congr (X := X) e
  rw [dir_mul sg sb, dir_add (sa.times sg).md sd.md, dir_mul sa sg] at t
  exact eq_sub_of_add_eq' t

include o a hx hg in
lemma cov (u v : Tangent M x) :
    curvatureAt (transformed A g) x u v = (g x)ᴴ * F o a x ![u,v] * g x := by
  rw [curv, Rext, Fe o a hx, Matrix.cons_val_zero, Matrix.cons_val_one, Rext]
  apply_fun (g x * ·) using (show Function.Injective (g x * ·) from by
    intro b c h
    simpa only [← mul_assoc, (hg.2 x hx).1, one_mul] using congrArg ((g x)ᴴ * ·) h)
  simp only [mul_sub, mul_add, ← mul_assoc, (hg.2 x hx).2, one_mul,
    covD_eq o a hx hg, intertwine hx hg, commute (gs o hx hg) u v]
  noncomm_ring
  rw [intertwine hx hg, intertwine hx hg]
  noncomm_ring

variable {B : Form M r 2}
lemma alt2 (B : Form M r 2) (v : Fin 2 → Tangent M x) :
    B x v = B x ![v 0, v 1] := by
  congr 1
  funext i
  fin_cases i <;> rfl

lemma flip2 (B : Form M r 2) (u v : Tangent M x) :
    B x ![v,u] = - B x ![u,v] := by
  rw [← (B x).map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma bracket3 (A : Form M r 1) (B : Form M r 2) (v : Fin 3 → Tangent M x) :
    gradedBracket A B x v =
      part A x (v 0) * B x ![v 1,v 2] - part A x (v 1) * B x ![v 0,v 2] +
      part A x (v 2) * B x ![v 0,v 1] -
      (B x ![v 1,v 2] * part A x (v 0) - B x ![v 0,v 2] * part A x (v 1) +
      B x ![v 0,v 1] * part A x (v 2)) := by
  rw [gradedBracket, wedge, wedge, perms3, perms3]
  simp only [alt1, alt2 B (fun i => v _), Function.comp_apply]
  simp [Equiv.swap_apply_def, Nat.factorial]
  rw [flip2 B (v 0) (v 1), flip2 B (v 1) (v 2), flip2 B (v 0) (v 2)]
  simp only [mul_neg, neg_mul]
  module

def pair (B : Form M r 2) (X Y : TangentField M) := fun y => B y ![X y,Y y]

lemma d3 (B : Form M r 2) (v : Fin 3 → Tangent M x) :
    exteriorD B x v =
      dir (extend x (v 0)) (pair B (extend x (v 1)) (extend x (v 2))) x -
      dir (extend x (v 1)) (pair B (extend x (v 0)) (extend x (v 2))) x +
      dir (extend x (v 2)) (pair B (extend x (v 0)) (extend x (v 1))) x := by
  rw [exteriorD, Fin.sum_univ_three]
  simp only [dir, ext_self]
  simp
  simp only [alt2 B (fun j => extend x _ _), ← sub_eq_add_neg]
  rfl

include o a hx in
lemma nearS (v : Tangent M x) : ∀ᶠ y in 𝓝 x, S y (ev A (extend x v)) := by
  filter_upwards [o.mem_nhds hx, eventually_eventually_nhds.mpr (extVF v)] with y hy hv
  exact evS o a hy hv

-- Use the same two commuting fields throughout a neighborhood before differentiating the curvature.
include hx in
lemma dpair (X : TangentField M) (u v : Tangent M x) :
    let Y := extend x u
    let Z := extend x v
    dir X (pair (F o a) Y Z) x =
      dir X (dir Y (ev A Z)) x - dir X (dir Z (ev A Y)) x +
      (dir X (ev A Y) x * ev A Z x + ev A Y x * dir X (ev A Z) x) -
      (dir X (ev A Z) x * ev A Y x + ev A Z x * dir X (ev A Y) x) := by
  intro Y Z
  have e : pair (F o a) Y Z =ᶠ[𝓝 x]
      dir Y (ev A Z) - dir Z (ev A Y) + ev A Y * ev A Z - ev A Z * ev A Y := by
    filter_upwards [o.mem_nhds hx, extVF u, extVF v, extBracket u v] with y hy hu hv hb
    change F o a y ![Y y,Z y] = _
    rw [Feq o a hy (X := Y) (Y := Z) (hu.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp)) _ rfl rfl]
    unfold R
    rw [lev A (Geometry.bracket _ _), hb, map_zero, sub_zero]
    rfl
  have b := (nearS o a hx u).self_of_nhds
  have c := (nearS o a hx v).self_of_nhds
  have d := c.along (extVF u).self_of_nhds
  have e' := b.along (extVF v).self_of_nhds
  rw [dir_congr e, dir_sub (((d.minus e').plus (b.times c)).md) (c.times b).md,
    dir_add (d.minus e').md (b.times c).md, dir_sub d.md e'.md, dir_mul b c, dir_mul c b]

include hx in
lemma bianchi (v : Fin 3 → Tangent M x) :
    dA A (F o a) x v = 0 := by
  change exteriorD (F o a) x v + gradedBracket A (F o a) x v = 0
  rw [d3, bracket3, dpair o a hx, dpair o a hx, dpair o a hx,
    Fe o a hx, Fe o a hx, Fe o a hx]
  have p (w : Tangent M x) : part A x w = ev A (extend x w) x := by
    unfold ev
    rw [ext_self]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rext,
    commute (nearS o a hx (v 2)) (v 0) (v 1),
    commute (nearS o a hx (v 1)) (v 0) (v 2),
    commute (nearS o a hx (v 0)) (v 1) (v 2), p]
  noncomm_ring

end C601
open C601

theorem curvatureCovarianceBianchi : Specs.IndexGeometry.GEO12.curvatureCovarianceBianchi := by
  intro M r U o A h
  refine ⟨F o h.1, ⟨Fs o h.1, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx v
    rw [Fe o h.1 hx, curv]
  · intro x hx
    exact formula o h.1 hx
  · intro g hg
    exact ⟨transformed A g, fun _ _ _ => rfl, fun _ hx => cov o h.1 hx hg⟩
  · intro x hx
    exact bianchi o h.1 hx

end IndexGeometry.GEO12
