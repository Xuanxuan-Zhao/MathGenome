import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
open scoped Manifold ContDiff
open Filter Topology
namespace IndexGeometry.GEO12.DeRhamSquare
open Geometry Forms Transport.Native TensorCalculus Fin

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K} {q : ℕ}

theorem scalar_unique {α : ScalarForm M K q} {β γ : ScalarForm M K (q+1)}
    (h : DeRham α β) (k : DeRham α γ) : β = γ := by
  funext x
  apply AlternatingMap.ext
  intro v
  exact (h.2.2 x v).trans (k.2.2 x v).symm

theorem flat_unique {D : E.Connection} {α : BundleForm E q} {β γ : BundleForm E (q+1)}
    (h : CovariantExterior D α β) (k : CovariantExterior D α γ) : β = γ := by
  funext x
  letI := Module.restrictScalars ℝ K (E.fiber x)
  apply AlternatingMap.ext
  intro v
  exact (h.2.2 x v).trans (k.2.2 x v).symm

theorem cancel {A B : Type} [AddCommGroup B]
    (f : A → A → (Fin q → A) → B) (h : ∀ a b v, f a b v = f b a v)
    (v : Fin (q+2) → A) :
    ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
      ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
        f (v i) (i.removeNth v j) (j.removeNth (i.removeNth v)) = 0 := by
  simp only [Finset.smul_sum, sum_sum_eq_sum_triangle_add, val_castSucc, val_succ]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  have H₁ : i.castSucc.removeNth v j = v j.succ := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, hj]
  have H₂ : j.succ.removeNth v i = v i.castSucc := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, hj]
  have H₃ : j.removeNth (i.castSucc.removeNth v) = i.removeNth (j.succ.removeNth v) := by
    rw [removeNth_removeNth_eq_swap]
    simp [Fin.predAbove, not_lt.mpr hj, Fin.succAbove]
  rw [H₁,H₂,H₃,h (v i.castSucc),pow_succ,mul_smul,neg_one_smul,smul_neg,
    smul_comm ((-1 : ℤ)^j.val),add_neg_cancel]

section
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]

/-- Common real-linear section calculus for scalar functions and flat bundles. -/
structure Calculus (V : M → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] where
  reg : Set M → (∀ x, V x) → Prop
  D : (∀ x, V x) → ∀ x, Tangent M x →ₗ[ℝ] V x
  zero : ∀ U, reg U 0
  sub : ∀ U, IsOpen U → ∀ s t, reg U s → reg U t → reg U (s-t) ∧
    ∀ x ∈ U, ∀ v, D (s-t) x v = D s x v - D t x v
  localEq : ∀ U, IsOpen U → ∀ s t, reg U s → reg U t → (∀ y ∈ U, s y = t y) →
    ∀ x ∈ U, D s x = D t x
  smooth : ∀ U, IsOpen U → ∀ s X, reg U s → VectorFieldOn M U X →
    reg U (fun y => D s y (X y))
  commute : ∀ x (u v : Tangent M x) s, reg (extChartAt M.model x).source s →
    D (fun y => D s y (extend x u y)) x v = D (fun y => D s y (extend x v y)) x u

variable (C : Calculus V) {U : Set M} {x : M}

theorem Calculus.zeroD (ho : IsOpen U) (hx : x ∈ U) (v : Tangent M x) :
    C.D 0 x v = 0 := by
  simpa using (C.sub U ho 0 0 (C.zero U) (C.zero U)).2 x hx v

theorem Calculus.addD (ho : IsOpen U) (hx : x ∈ U) {s t : ∀ x, V x}
    (hs : C.reg U s) (ht : C.reg U t) (v : Tangent M x) :
    C.reg U (s+t) ∧ C.D (s+t) x v = C.D s x v + C.D t x v := by
  obtain ⟨hn,he⟩ := C.sub U ho 0 t (C.zero U) ht
  obtain ⟨hp,hf⟩ := C.sub U ho s _ hs hn
  specialize hf x hx v
  rw [he x hx v,C.zeroD ho hx] at hf
  simpa using And.intro hp hf

theorem Calculus.signed (ho : IsOpen U) (hx : x ∈ U) {s : ∀ x, V x}
    (hs : C.reg U s) (v : Tangent M x) (n : ℕ) :
    C.reg U ((-1:ℤ)^n • s) ∧ C.D ((-1:ℤ)^n • s) x v = (-1:ℤ)^n • C.D s x v := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := C.sub U ho 0 _ (C.zero U) ih.1
    specialize hb x hx v
    rw [C.zeroD ho hx,ih.2] at hb
    simpa only [pow_succ',mul_smul,neg_one_smul,zero_sub] using And.intro ha hb

theorem Calculus.sumD {ι : Type} (ho : IsOpen U) (hx : x ∈ U) {s : ι → ∀ x, V x}
    (hs : ∀ i, C.reg U (s i)) (v : Tangent M x) (I : Finset ι) :
    C.reg U (∑ i ∈ I, s i) ∧ C.D (∑ i ∈ I, s i) x v = ∑ i ∈ I, C.D (s i) x v := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [C.zero U,C.zeroD ho hx]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    exact C.addD ho hx (hs i) ih.1 v
abbrev Field (V : M → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] (q : ℕ) :=
  ∀ x, FormAt x (V x) q

def eval (α : Field V q) (a : M) (v : Fin q → Tangent M a) : ∀ y, V y :=
  fun y => α y (fun i => extend a (v i) y)

def Calculus.Regular (α : Field V q) :=
  ∀ U, IsOpen U → ∀ X : Fin q → TangentField M, (∀ i, VectorFieldOn M U (X i)) →
    C.reg U (fun y => α y (fun i => X i y))

def Calculus.ChartFormula (α : Field V q) (β : Field V (q+1)) :=
  ∀ a (v : Fin (q+1) → Tangent M a) y, y ∈ (extChartAt M.model a).source →
    eval β a v y = ∑ i : Fin (q+1), (-1:ℤ)^i.val •
      C.D (eval α a (i.removeNth v)) y (extend a (v i) y)

/-- Keep the same coordinate fields for both differentiations. The two orders
then commute on every coefficient section and cancel in the signed sum. -/
theorem Calculus.square {α : Field V q} {β : Field V (q+1)}
    (ha : C.Regular α) (hb : C.Regular β) (hf : C.ChartFormula α β)
    (a : M) (v : Fin (q+2) → Tangent M a) :
    ∑ i : Fin (q+2), (-1:ℤ)^i.val • C.D (eval β a (i.removeNth v)) a (v i) = 0 := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hx : a ∈ U := mem_extChartAt_source a
  have regA (w : Fin q → Tangent M a) : C.reg U (eval α a w) :=
    ha U ho _ (fun i => extend_smooth a (w i))
  let f := fun (u z : Tangent M a) (w : Fin q → Tangent M a) =>
    C.D (fun y => C.D (eval α a w) y (extend a z y)) a u
  refine Eq.trans ?_ (cancel f (fun u z w => C.commute a z u _ (regA w)) v)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1:ℤ)^i.val • ·)
  let w := i.removeNth v
  let s := fun j : Fin (q+1) => fun y => C.D (eval α a (j.removeNth w)) y (extend a (w j) y)
  have hs (j) : C.reg U (s j) :=
    C.smooth U ho _ _ (regA _) (extend_smooth a (w j))
  have ht (j) := C.signed ho hx (hs j) (v i) j.val
  obtain ⟨hr,hd⟩ := C.sumD ho hx (fun j => (ht j).1) (v i) Finset.univ
  have hw : C.reg U (eval β a w) := hb U ho _ (fun j => extend_smooth a (w j))
  have e := C.localEq U ho _ _ hw hr (by
    intro y hy
    rw [hf a w y hy, Finset.sum_apply]
    rfl) a hx
  rw [e,hd]
  exact Finset.sum_congr rfl fun j _ => (ht j).2

end

section Bundle
local instance fiberReal (x : M) : Module ℝ (E.fiber x) :=
  Module.restrictScalars ℝ K (E.fiber x)

def bundleCalc (D : E.Connection) (h : Flat D) : Calculus E.fiber where
  reg := E.SectionOn
  D := D.D
  zero := by
    intro U a i
    simp only [Pi.zero_apply, map_zero]
    exact contMDiffOn_const
  sub := by
    intro U ho s t hs ht
    constructor
    · intro a i
      apply ((hs a i).sub (ht a i)).congr
      intro y _
      rw [Pi.sub_apply,map_sub,Pi.sub_apply]
    · intro x hx v
      have he := (bundle_sub D ho hx (extend x v) hs ht).2
      unfold bundleNabla covD at he
      rw [extend_self] at he
      exact he
  localEq := D.locality
  smooth := D.smooth
  commute := by
    intro x u v s hs
    have hx := mem_extChartAt_source (I := M.model) x
    have hc := h _ (isOpen_extChartAt_source x) _ _ (extend_smooth x v)
      (extend_smooth x u) s hs x hx
    unfold bundleCurvature bundleNabla covD at hc
    rw [bracket_extend x v u x hx,map_zero,extend_self,extend_self] at hc
    exact sub_eq_zero.mp (sub_eq_zero.mp hc)
end Bundle

def dir (X : TangentField M) (f : M → K) : M → K :=
  fun y => mvfderiv M.model f y (X y)

theorem dir_smooth {U : Set M} (ho : IsOpen U) {f : M → K} (hf : ScalarOn M U f)
    {X : TangentField M} (hX : VectorFieldOn M U X) : ScalarOn M U (dir X f) := by
  intro y hy
  have he := hf.contMDiffAt (ho.mem_nhds hy)
  have hu := hX.contMDiffAt (ho.mem_nhds hy)
  have ht := he.contMDiffAt_tangentMap (X := (⟨y, X y⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace K 𝓘(ℝ, K) (n := ∞)).contMDiffAt.comp y
    (ht.comp y hu)).contMDiffWithinAt

theorem dir_post (L : K →L[ℝ] ℝ) {x : M} {f : M → K}
    (hf : ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x) (v : Tangent M x) :
    L (mvfderiv M.model f x v) = mvfderiv M.model (L ∘ f) x v := by
  have hl : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ L (f x) := L.contMDiff _
  unfold mvfderiv
  rw [mfderiv_comp x (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem scalar_commute (x : M) (u v : Tangent M x) (s : M → K)
    (hs : ScalarOn M (extChartAt M.model x).source s) (L : K →L[ℝ] ℝ) :
    L (mvfderiv M.model (dir (extend x u) s) x v) =
      L (mvfderiv M.model (dir (extend x v) s) x u) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e (a b : Tangent M x) :
      L (mvfderiv M.model (dir (extend x a) s) x b) =
      act (extend x b) (act (extend x a) (L ∘ s)) x := by
    rw [dir_post L ((dir_smooth ho hs (extend_smooth x a)).contMDiffAt (ho.mem_nhds hx))]
    have eq : L ∘ dir (extend x a) s =ᶠ[nhds x] act (extend x a) (L ∘ s) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact dir_post L (hs.contMDiffAt (ho.mem_nhds hy)) _
    unfold act
    rw [extend_self]
    exact DFunLike.congr_fun (eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℝ))) b
  rw [e,e]
  exact coordinate_act_commute (L.contMDiff.comp_contMDiffOn hs) v u

def scalarCalc (M : Manifold) (K : Type) [RCLike K] : Calculus (M := M) (fun _ => K) where
  reg := ScalarOn M
  D := fun s y => (mvfderiv M.model s y).toLinearMap
  zero := fun _ => contMDiffOn_const
  sub := by
    intro U ho s t hs ht
    refine ⟨hs.sub ht,?_⟩
    intro x hx v
    exact DFunLike.congr_fun (mvfderiv_sub
      ((hs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
      ((ht.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))) v
  localEq := by
    intro U ho s t _ _ he x hx
    have eq : s =ᶠ[𝓝 x] t := by filter_upwards [ho.mem_nhds hx] with y hy using he y hy
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun (eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,K))) v
  smooth := fun _ ho _ _ hs hX => dir_smooth ho hs hX
  commute := fun x u v s hs => RCLike.ext (scalar_commute x u v s hs RCLike.reCLM)
    (scalar_commute x u v s hs RCLike.imCLM)

section
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  (C : Calculus V)

def Calculus.Homogeneous : Prop :=
  ∀ U, IsOpen U → ∀ s, C.reg U s → ∀ x ∈ U, ∀ (v : Tangent M x) (r : ℝ),
    C.D (r • s) x v = r • C.D s x v

def Calculus.first (hc : C.Homogeneous) {α : Field V q} (ha : C.Regular α)
    (a : M) (u : Tangent M a) : FormAt a (V a) q := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hx := mem_extChartAt_source (I := M.model) a
  have hs (w : Fin q → Tangent M a) : C.reg _ (eval α a w) :=
    ha _ ho _ (fun i => extend_smooth a (w i))
  let L (y : M) : Tangent M a →ₗ[ℝ] Tangent M y :=
    (ContinuousLinearMap.comp (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) y).inverse
      (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) a)).toLinearMap
  refine { toFun := fun w => C.D (eval α a w) a u
           map_update_add' := ?_
           map_update_smul' := ?_
           map_eq_zero_of_eq' := ?_ }
  · intro _ w i b c
    have he (z : Tangent M a) (y : M) :
        eval α a (Function.update w i z) y =
          α y (Function.update (fun j => extend a (w j) y) i (extend a z y)) := by
      unfold eval
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    have e : eval α a (Function.update w i (b+c)) =
        eval α a (Function.update w i b) + eval α a (Function.update w i c) := by
      funext y
      have hh : extend a (b+c) y = extend a b y + extend a c y := map_add (L y) b c
      rw [Pi.add_apply,he,he,he,hh,AlternatingMap.map_update_add]
    rw [e]
    exact (C.addD ho hx (hs _) (hs _) u).2
  · intro _ w i r b
    have e : eval α a (Function.update w i (r • b)) =
        r • eval α a (Function.update w i b) := by
      funext y
      have he (z : Tangent M a) : (fun j => extend a (Function.update w i z j) y) =
          Function.update (fun j => extend a (w j) y) i (extend a z y) := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      have hh : extend a (r • b) y = r • extend a b y := map_smul (L y) r b
      unfold eval
      rw [Pi.smul_apply,he,he,hh,AlternatingMap.map_update_smul]
    rw [e]
    exact hc _ ho _ (hs _) a hx u r
  · intro w i j hij hn
    have he : eval α a w = 0 := funext fun y =>
      (α y).map_eq_zero_of_eq _ (by rw [hij]) hn
    rw [he,C.zeroD ho hx]

def Calculus.exterior (hc : C.Homogeneous) {α : Field V q} (ha : C.Regular α) :
    Field V (q+1) := fun a =>
  AlternatingMap.alternatizeUncurryFin (R := ℝ) (M := Tangent M a) {
    toFun := C.first hc ha a
    map_add' := by
      intro u v
      apply AlternatingMap.ext
      intro w
      exact map_add (C.D (eval α a w) a) u v
    map_smul' := by
      intro r v
      apply AlternatingMap.ext
      intro w
      exact map_smul (C.D (eval α a w) a) r v }

end

theorem scalar_homogeneous : (scalarCalc M K).Homogeneous := by
  intro U ho s hs x hx v r
  change ScalarOn M U s at hs
  have hd := mvfderiv_smul (mdifferentiableAt_const (I := M.model) (c := r))
    ((hs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [mvfderiv_const] at hd
  change mvfderiv M.model ((fun _ : M => r) • s) x v = r • mvfderiv M.model s x v
  rw [hd]
  simp

section Bundle
attribute [local instance] fiberReal

theorem bundle_homogeneous (D : E.Connection) (h : Flat D) : (bundleCalc D h).Homogeneous := by
  intro U ho s hs x hx v r
  have e := D.leibniz U ho (fun _ => RCLike.ofReal r) s contMDiffOn_const hs x hx v
  rw [mfderiv_const] at e
  change D.D (fun y => (RCLike.ofReal r : K) • s y) x v =
    (0:K) • s x + (RCLike.ofReal r : K) • (@id (E.fiber x) (D.D s x v)) at e
  rw [zero_smul,zero_add] at e
  exact e
end Bundle

section
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  (C : Calculus V)

theorem Calculus.exterior_eval (hc : C.Homogeneous) {α : Field V q} (ha : C.Regular α)
    (x : M) (v : Fin (q+1) → Tangent M x) :
    C.exterior hc ha x v = ∑ i : Fin (q+1), (-1 : ℤ)^i.val •
      C.D (eval α x (i.removeNth v)) x (v i) := by
  unfold exterior
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  rfl

def Calculus.ChartCompatibility (hc : C.Homogeneous) :=
  ∀ {q : ℕ} {α : Field V q} (ha : C.Regular α),
    C.Regular (C.exterior hc ha) ∧ C.ChartFormula α (C.exterior hc ha)
end

theorem scalar_of_charts (h : (scalarCalc M K).ChartCompatibility scalar_homogeneous)
    (α : ScalarForm M K q) (ha : SmoothScalar α) :
    ∃! β, DeRham α β ∧ DeRham β 0 := by
  let C := scalarCalc M K
  have hr : C.Regular α := ha
  let β := C.exterior scalar_homogeneous hr
  obtain ⟨hb,hf⟩ := h hr
  have he : DeRham α β := by
    refine ⟨ha,hb,?_⟩
    intro x v
    rw [show β = _ from (rfl : β = C.exterior scalar_homogeneous hr), C.exterior_eval]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul K,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  refine ⟨β, ⟨he,hb,?_,?_⟩,fun γ hg => scalar_unique hg.1 he⟩
  · intro U _ X _
    exact contMDiffOn_const
  · intro x v
    refine (C.square hr hb hf x v).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul K,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl

section Bundle
attribute [local instance] fiberReal
theorem flat_of_charts (D : E.Connection) (hD : Flat D)
    (h : (bundleCalc D hD).ChartCompatibility (bundle_homogeneous D hD))
    (α : BundleForm E q) (ha : SmoothForm α) :
    ∃! β, CovariantExterior D α β ∧ CovariantExterior D β 0 := by
  let C := bundleCalc D hD
  have hr : C.Regular α := ha
  let β := C.exterior (bundle_homogeneous D hD) hr
  obtain ⟨hb,hf⟩ := h hr
  have he : CovariantExterior D α β := by
    refine ⟨ha,hb,?_⟩
    intro x v
    unfold id β
    rw [C.exterior_eval]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul K,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  refine ⟨β, ⟨he,hb,?_,?_⟩,fun γ hg => flat_unique hg.1 he⟩
  · intro U _ X _
    exact C.zero U
  · intro x v
    refine (C.square hr hb hf x v).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul K,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
end Bundle

section
open VectorField Function
variable {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  (C : Calculus V) {U : Set M} {x : M}

def Calculus.ProductRule :=
  ∀ U, IsOpen U → ∀ (f : M → ℝ) s, ScalarOn M U f → C.reg U s →
    ∀ x ∈ U, ∀ v, C.D (f • s) x v = d f x v • s x + f x • C.D s x v

def delta (x : M) (u : Tangent M x) (Y : TangentField M) :=
  bracket (extend x u) Y x

theorem delta_skew (X Y : TangentField M) (hX : DiffField x X) (hY : DiffField x Y) :
    delta x (X x) Y - delta x (Y x) X = bracket X Y x := by
  let A := extend x (X x)
  let B := extend x (Y x)
  have e : bracket (X-A) (Y-B) x = 0 :=
    mlieBracket_eq_zero_of_eq_zero (by simp [A,extend_self]) (by simp [B,extend_self])
  have subL (Z : TangentField M) : bracket (X-A) Z x = bracket X Z x - bracket A Z x := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (mlieBracket_add_left hX (show DiffField x (-A) by unfold A; rw [← TensorCalculus.extend_neg]; exact diff_extend _)).trans
      (congrArg (_ + ·) (bracket_neg_left x A Z))
  have subR : bracket (X-A) (Y-B) x = bracket (X-A) Y x - bracket (X-A) B x := by
    rw [sub_eq_add_neg Y,sub_eq_add_neg (bracket _ _ _)]
    exact (mlieBracket_add_right hY (show DiffField x (-B) by unfold B; rw [← TensorCalculus.extend_neg]; exact diff_extend _)).trans
      (congrArg (_ + ·) (bracket_neg_right x _ B))
  rw [subR,subL,subL,bracket_swap x X B,show bracket A B x = 0 from
    bracket_extend x _ _ x (mem_extChartAt_source x)] at e
  change bracket A Y x - bracket B X x = _
  rw [sub_zero,sub_eq_iff_eq_add] at e
  rw [show bracket X Y x = _ from sub_eq_iff_eq_add.mp e]
  abel

/-- When Y vanishes at x, only derivatives of its frame coefficients survive. -/
theorem Calculus.vanishing (hp : C.ProductRule) (ho : IsOpen U) (hx : x ∈ U)
    (hu : U ⊆ (extChartAt M.model x).source)
    (T : ∀ y, Tangent M y →ₗ[ℝ] V y)
    (ht : ∀ Z, VectorFieldOn M U Z → C.reg U (fun y => T y (Z y)))
    (Y : TangentField M) (hy : VectorFieldOn M U Y) (hz : Y x = 0)
    (u : Tangent M x) :
    C.D (fun y => T y (Y y)) x u = T x (delta x u Y) := by
  let f := fun i y => coframe x i y (Y y)
  let B := coordField x
  have hf (i) : ScalarOn M U (f i) := coframe_smooth i U ho hu Y hy
  have hb (i) : VectorFieldOn M U (B i) := (extend_smooth x _).mono hu
  let Z := fun i => f i • B i
  have hZ i : VectorFieldOn M U (Z i) := (hf i).smul_section (hb i)
  have he (y) (h : y ∈ U) : Y y = (∑ i, Z i) y := by
    rw [Finset.sum_apply]
    exact (coframe_span (hu h) (Y y)).symm
  have hs (I : Finset (Fin M.dim)) : VectorFieldOn M U (∑ i ∈ I, Z i) := by
    simp only [VectorFieldOn,Finset.sum_apply]
    exact ContMDiffOn.sum_section fun i _ => hZ i
  have e := C.localEq U ho _ _ (ht _ hy) (ht _ (hs Finset.univ))
    (fun y h => congrArg (T y) (he y h)) x hx
  have hbr : delta x u Y = delta x u (∑ i, Z i) :=
    EventuallyEq.rfl.mlieBracket_vectorField_eq (I := M.model) (V := extend x u)
      (show Y =ᶠ[𝓝 x] ∑ i, Z i by filter_upwards [ho.mem_nhds hx] with y h using he y h)
  rw [e,hbr]
  suffices ∀ I : Finset (Fin M.dim), C.D (fun y => T y ((∑ i ∈ I, Z i) y)) x u =
      T x (delta x u (∑ i ∈ I, Z i)) from this _
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Pi.zero_apply,map_zero,delta,bracket,mlieBracket_zero_right]
    exact C.zeroD ho hx u
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have hd : delta x u (Z i + ∑ j ∈ I, Z j) =
        delta x u (Z i) + delta x u (∑ j ∈ I, Z j) :=
      mlieBracket_add_right (diff_of_smooth ho hx (hZ i)) (diff_of_smooth ho hx (hs I))
    have hz' : f i x = 0 := by simp [f,hz]
    have hz'' : delta x u (Z i) = d (f i) x u • B i x := by
      unfold delta Z
      rw [bracket_product ho hx (hf i) (hb i),act,extend_self,hz',zero_smul,add_zero]
    rw [hd,map_add,hz'',map_smul,← ih]
    have ha := (C.addD ho hx (ht _ (hZ i)) (ht _ (hs I)) u).2
    simp only [Pi.add_apply,map_add]
    refine ha.trans (congrArg (· + _) ?_)
    have h := hp U ho _ _ (hf i) (ht _ (hb i)) x hx u
    rw [hz',zero_smul,add_zero] at h
    change C.D (fun y => T y (f i y • B i y)) x u = _
    simp_rw [map_smul]
    exact h
def onFields (α : Field V q) (Y : Fin q → TangentField M) : ∀ y, V y :=
  fun y => α y (fun j => Y j y)

/-- Replace arguments by frozen extensions one slot at a time. -/
theorem Calculus.chain (hp : C.ProductRule) (ho : IsOpen U) (hx : x ∈ U)
    {α : Field V q} (ha : C.Regular α)
    (Y : Fin q → TangentField M) (hy : ∀ i, VectorFieldOn M U (Y i)) (u : Tangent M x) :
    C.D (onFields α Y) x u = C.D (eval α x (fun j => Y j x)) x u +
      ∑ i, α x (update (fun j => Y j x) i (delta x u (Y i))) := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hxw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  let B := fun i => extend x (Y i x)
  have hb (i) : VectorFieldOn M W (B i) := (extend_smooth x _).mono Set.inter_subset_right
  have hy' (i) : VectorFieldOn M W (Y i) := (hy i).mono Set.inter_subset_left
  let Z := fun (I : Finset (Fin q)) i => if i ∈ I then Y i else B i
  have hz (I i) : VectorFieldOn M W (Z I i) := by
    unfold Z
    split <;> first | exact hy' i | exact hb i
  have hv (I i) : Z I i x = Y i x := by simp [Z,B,ite_apply,extend_self]
  suffices ∀ I : Finset (Fin q), C.D (onFields α (Z I)) x u =
      C.D (eval α x (fun j => Y j x)) x u +
      ∑ i ∈ I, α x (update (fun j => Y j x) i (delta x u (Y i))) by
    simpa only [Z, Finset.mem_univ,if_true] using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Z,Finset.notMem_empty,if_false,Finset.sum_empty,add_zero]
    rfl
  | insert i I hi ih =>
    let T := fun y => (α y).toMultilinearMap.toLinearMap (fun j => Z I j y) i
    have ht (P) (hP : VectorFieldOn M W P) : C.reg W (fun y => T y (P y)) := by
      have hr := ha W hw (update (Z I) i P) (by
        intro j
        by_cases e : j = i
        · simpa [e] using hP
        · simpa [e] using hz I j)
      have eq (y) : (fun j => update (Z I) i P j y) =
          update (fun j => Z I j y) i (P y) := by
        funext j
        by_cases e : j = i <;> simp [e]
      simp_rw [eq] at hr
      exact hr
    have hd := C.vanishing hp hw hxw Set.inter_subset_right T ht (Y i - B i)
      ((hy' i).sub_section (hb i)) (by simp [B,extend_self]) u
    have he : delta x u (Y i - B i) = delta x u (Y i) := by
      have e := mlieBracket_add_right (V := extend x u) (diff_of_smooth hw hxw (hy' i))
        (show DiffField x (-(B i)) by unfold B; rw [← TensorCalculus.extend_neg]; exact diff_extend _)
      unfold delta bracket
      rw [sub_eq_add_neg,e]
      change bracket _ _ _ + bracket _ _ _ = _
      rw [bracket_neg_right,show bracket (extend x u) (B i) x = 0 from
        bracket_extend x _ _ x (mem_extChartAt_source x),neg_zero,add_zero]
      rfl
    have heq : (fun y => T y ((Y i - B i) y)) =
        onFields α (Z (insert i I)) - onFields α (Z I) := by
      funext y
      rw [Pi.sub_apply,map_sub,Pi.sub_apply]
      have e₁ : update (fun j => Z I j y) i (Y i y) = fun j => Z (insert i I) j y := by
        funext j
        by_cases e : j = i <;> simp [Z,e]
      have e₂ : update (fun j => Z I j y) i (B i y) = fun j => Z I j y := by
        funext j
        by_cases e : j = i <;> simp [Z,e,hi]
      change α y (update _ i _) - α y (update _ i _) = _
      rw [e₁,e₂]
      rfl
    rw [he,heq,(C.sub W hw (onFields α (Z (insert i I))) (onFields α (Z I)) (ha W hw _ (hz (insert i I))) (ha W hw _ (hz I))).2 x hxw u,
      ih] at hd
    have e : T x (delta x u (Y i)) = α x (update (fun j => Y j x) i (delta x u (Y i))) := by
      unfold T
      simp only [hv]
      rfl
    rw [e] at hd
    rw [Finset.sum_insert hi,sub_eq_iff_eq_add.mp hd]
    abel

def correction (α : Field V q) (Y : Fin (q+1) → TangentField M) : ∀ x, V x :=
  fun x => ∑ i : Fin (q+1), (-1:ℤ)^i.val •
    ∑ j : Fin q, α x (update (i.removeNth (fun k => Y k x)) j
      (delta x (Y i x) (i.removeNth Y j)))

def pairTerm (α : Field V (q+1)) (Y : Fin (q+2) → TangentField M)
    (i j : Fin (q+1)) : ∀ x, V x :=
  onFields α (Matrix.vecCons (bracket (Y i.castSucc) (Y j.succ))
    (j.removeNth (i.castSucc.removeNth Y)))

/-- Pair the two orders of each omitted pair to recover a Lie bracket. -/
theorem correction_eq (α : Field V (q+1)) (Y : Fin (q+2) → TangentField M)
    (hy : ∀ i, DiffField x (Y i)) :
    correction α Y x = ∑ i : Fin (q+1), ∑ j ≥ i,
      (-1:ℤ)^(i.val+j.val) • pairTerm α Y i j x := by
  unfold correction
  simp only [Finset.smul_sum, sum_sum_eq_sum_triangle_add, val_castSucc,val_succ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have H₁ : i.castSucc.removeNth Y j = Y j.succ := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, hj]
  have H₂ : j.succ.removeNth Y i = Y i.castSucc := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, hj]
  let v := fun k => Y k x
  have H₃ : i.removeNth (j.succ.removeNth v) = j.removeNth (i.castSucc.removeNth v) := by
    symm
    rw [removeNth_removeNth_eq_swap]
    simp [Fin.predAbove, not_lt.mpr hj, Fin.succAbove]
  have he : pairTerm α Y i j x = α x (Matrix.vecCons
      (bracket (Y i.castSucc) (Y j.succ) x) (j.removeNth (i.castSucc.removeNth v))) := by
    unfold pairTerm onFields
    congr 1
    funext k
    cases k using Fin.cases <;> simp [v,Fin.removeNth_apply]
  rw [H₁,H₂,← Fin.insertNth_removeNth,← Fin.insertNth_removeNth (p := i),
    AlternatingMap.map_insertNth,AlternatingMap.map_insertNth,H₃,he,
    ← delta_skew _ _ (hy _) (hy _)]
  rw [show ∀ (a b : Tangent M x) (w : Fin q → Tangent M x),
        α x (Matrix.vecCons (a-b) w) =
        α x (Matrix.vecCons a w) -
        α x (Matrix.vecCons b w) from
      fun a b w => DFunLike.congr_fun (map_sub (α x).curryLeft a b) w]
  simp only [pow_add,mul_smul,pow_one,neg_one_smul,smul_neg,smul_add,sub_eq_add_neg,
    smul_comm ((-1:ℤ)^j.val)]

  <;> rfl

def Calculus.Congruent :=
  ∀ U, IsOpen U → ∀ s t, C.reg U s → (∀ x ∈ U, s x = t x) → C.reg U t

theorem Calculus.formula (hp : C.ProductRule) (hc : C.Homogeneous)
    {α : Field V q} (ha : C.Regular α) (ho : IsOpen U) (hx : x ∈ U)
    (Y : Fin (q+1) → TangentField M) (hy : ∀ i, VectorFieldOn M U (Y i)) :
    C.exterior hc ha x (fun i => Y i x) =
      (∑ i : Fin (q+1), (-1:ℤ)^i.val •
        C.D (onFields α (i.removeNth Y)) x (Y i x)) - correction α Y x := by
  rw [C.exterior_eval,eq_sub_iff_add_eq]
  unfold correction
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_add]
  exact congrArg ((-1:ℤ)^i.val • ·)
    (C.chain hp ho hx ha (i.removeNth Y) (fun j => hy (i.succAbove j)) (Y i x)).symm

theorem Calculus.compatible (hp : C.ProductRule) (hc : C.Homogeneous) (hg : C.Congruent) :
    C.ChartCompatibility hc := by
  intro q α ha
  constructor
  · intro U ho Y hy
    by_cases hn : U.Nonempty
    case neg => exact hg U ho _ _ (C.zero U) fun x hx => (hn ⟨x,hx⟩).elim
    obtain ⟨z,hz⟩ := hn
    have hr : C.reg U (correction α Y) := by
      cases q with
      | zero =>
        apply hg U ho _ _ (C.zero U)
        intro x _
        simp [correction]
      | succ n =>
        have ht (i j : Fin (n+1)) : C.reg U (pairTerm α Y i j) := by
          unfold pairTerm onFields
          apply ha U ho
          intro k
          cases k using Fin.cases with
          | zero => exact bracket_smooth ho (hy _) (hy _)
          | succ k => exact hy (i.castSucc.succAbove (j.succAbove k))
        have hs (i j : Fin (n+1)) := (C.signed ho hz (ht i j) 0 (i.val+j.val)).1
        apply hg U ho _ _ (C.sumD ho hz (fun i =>
          (C.sumD ho hz (hs i) 0 (Finset.Ici i)).1) 0 Finset.univ).1
        intro x hx
        rw [correction_eq α Y (fun i => diff_of_smooth ho hx (hy i))]
        simp only [Finset.sum_apply,Pi.smul_apply]
    let s := fun (i : Fin (q+1)) y => C.D (onFields α (i.removeNth Y)) y (Y i y)
    have hs (i) : C.reg U (s i) :=
      C.smooth U ho (onFields α (i.removeNth Y)) (Y i)
        (ha U ho _ (fun j => hy (i.succAbove j))) (hy i)
    have ht := (C.sumD ho hz (fun i => (C.signed ho hz (hs i) 0 i.val).1) 0 Finset.univ).1
    apply hg U ho _ _ (C.sub U ho _ _ ht hr).1
    intro x hx
    rw [C.formula hp hc ha ho hx Y hy]
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,s]
  · intro a v y hy
    let Y := fun i => extend a (v i)
    have hY (i) := extend_smooth a (v i)
    have he : correction α Y y = 0 := by
      cases q with
      | zero => simp [correction]
      | succ n =>
        rw [correction_eq α Y (fun i => diff_of_smooth (isOpen_extChartAt_source a) hy (hY i))]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have h0 : pairTerm α Y i j y = 0 := by
          apply (α y).map_coord_zero (0 : Fin (n+1))
          exact bracket_extend a _ _ y hy
        rw [h0,smul_zero]
    exact (C.formula hp hc ha (isOpen_extChartAt_source a) hy Y hY).trans
      (by rw [he,sub_zero]; rfl)
end


theorem scalar_product : (scalarCalc M K).ProductRule := by
  intro U ho f s hf hs x hx v
  change ScalarOn M U s at hs
  have e := mvfderiv_smul ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
  change mvfderiv M.model (f • s) x v = _ + _
  rw [e,add_comm]
  rfl

theorem scalarSquare : Specs.IndexGeometry.GEO12.DeRhamSquare.scalarSquare := by
  intro M _ K _ q α ha
  apply scalar_of_charts _ α ha
  apply Calculus.compatible _ scalar_product
  intro U ho s t hs e
  change ScalarOn M U s at hs
  exact hs.congr (fun y hy => (e y hy).symm)

section Bundle
attribute [local instance] fiberReal
theorem bundle_product (D : E.Connection) (h : Flat D) : (bundleCalc D h).ProductRule := by
  intro U ho f s hf hs x hx v
  let L : ℝ →L[ℝ] K := RCLike.ofRealCLM
  have hl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,K) ∞ L (f x) := L.contMDiff _
  have e := D.leibniz U ho (L ∘ f) s (L.contMDiff.comp_contMDiffOn hf) hs x hx v
  rw [mfderiv_comp x (hl.mdifferentiableAt (by simp))
    ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at e
  exact e

theorem flatSquare : Specs.IndexGeometry.GEO12.DeRhamSquare.flatSquare := by
  intro M _ K _ E D h q α ha
  apply flat_of_charts D h _ α ha
  apply Calculus.compatible _ (bundle_product D h)
  intro U ho s t hs e a i
  apply (hs a i).congr
  intro y hy
  rw [e y hy.1]
end Bundle

end IndexGeometry.GEO12.DeRhamSquare
