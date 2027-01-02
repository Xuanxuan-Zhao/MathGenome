import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealThomActions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open JointTopology.Bundles.Frames JointTopology.Bundles.Grass
open scoped RealInnerProductSpace OnePoint
namespace IndexGeometry.TOP05.RealThomActions
open OrthogonalSpec ConvolutionSpec ThomLevels ThomRingSpec
variable {a b c d m n N M : ℕ}

/-- The adjoint recovers the source coordinates. The residual projection
`rest` takes values in the orthogonal complement. -/
def pull (p : Total a b) : V b →ₗ[ℝ] V a :=
  LinearMap.adjoint p.emb.toLinearMap

theorem pull_inner (p : Total a b) (y : V b) (x : V a) :
    ⟪pull p y,x⟫ = ⟪y,p.emb x⟫ :=
  LinearMap.adjoint_inner_left _ _ _

@[simp] theorem pull_emb (p : Total a b) (x : V a) : pull p (p.emb x) = x :=
  ext_inner_right ℝ fun y => (pull_inner p _ y).trans (p.emb.inner_map_map x y)

@[simp] theorem pull_vec (p : Total a b) : pull p p.vec = 0 :=
  ext_inner_right ℝ fun x => (pull_inner p _ x).trans ((p.perp x).trans (by simp))

def rest (p : Total a b) : V b →ₗ[ℝ] V b :=
  LinearMap.id - p.emb.toLinearMap.comp (pull p)

theorem rest_eq (p : Total a b) (v : V b) : rest p v = v - p.emb (pull p v) := rfl

@[simp] theorem rest_inner (p : Total a b) (v : V b) (x : V a) :
    ⟪rest p v,p.emb x⟫ = 0 := by
  rw [rest_eq,inner_sub_left,p.emb.inner_map_map,pull_inner,sub_self]

theorem split_inner (p : Total a b) (v w : V b) :
    ⟪pull p v,pull p w⟫ + ⟪rest p v,rest p w⟫ = ⟪v,w⟫ := by
  rw [rest_eq p w, inner_sub_right, rest_inner, sub_zero, rest_eq, inner_sub_left,
    real_inner_comm w (p.emb _), ← pull_inner, real_inner_comm (pull p v) (pull p w), add_sub_cancel]

def liftV (p : Total a b) (x : V a) := p.emb x + p.vec

@[simp] theorem lift_inner (p : Total a b) (x y : V a) :
    ⟪liftV p x,liftV p y⟫ = ⟪x,y⟫ + ⟪p.vec,p.vec⟫ := by
  simp [liftV,inner_add_left,inner_add_right,real_inner_comm p.vec (p.emb x),p.perp]

/-- Weinstein–Aronszajn applied to i and (g − 1)j shows that the extension
of a frame change has the same determinant, including for rank zero. -/
theorem determinant_extend {i : Std ℝ a →ₗ[ℝ] Std ℝ b}
    {j : Std ℝ b →ₗ[ℝ] Std ℝ a} (h : j.comp i = LinearMap.id)
    (g : Std ℝ a →ₗ[ℝ] Std ℝ a) :
    LinearMap.det (LinearMap.id + i.comp ((g - LinearMap.id).comp j)) = LinearMap.det g := by
  have e : ((g - LinearMap.id).comp j).comp i = g - LinearMap.id := by
    rw [LinearMap.comp_assoc,h,LinearMap.comp_id]
  rw [← LinearMap.det_toMatrix', map_add, LinearMap.toMatrix'_id,
    LinearMap.toMatrix'_comp, Matrix.det_one_add_mul_comm, ← LinearMap.toMatrix'_comp,
    e,map_sub,LinearMap.toMatrix'_id,add_sub_cancel,LinearMap.det_toMatrix']

abbrev coord (n : ℕ) : V n ≃ₗ[ℝ] Std ℝ n := WithLp.linearEquiv 2 ℝ _
abbrev vec (v : Std ℝ n) : V n := (coord n).symm v

theorem inner_pair (v w : V n) : ⟪v,w⟫ = pairing v.ofLp w.ofLp := by
  simp [PiLp.inner_apply,pairing,mul_comm]

def forward (p : Total a b) : Std ℝ a →ₗ[ℝ] Std ℝ b :=
  (coord b).toLinearMap.comp (p.emb.toLinearMap.comp (coord a).symm.toLinearMap)

def back (p : Total a b) : Std ℝ b →ₗ[ℝ] Std ℝ a :=
  (coord a).toLinearMap.comp ((pull p).comp (coord b).symm.toLinearMap)

def extendMap (p : Total a b) (g : isometryGroup ℝ a) : Std ℝ b →ₗ[ℝ] Std ℝ b :=
  LinearMap.id + (forward p).comp ((g.val.toLinearMap - LinearMap.id).comp (back p))

theorem extend_formula (p : Total a b) (g : isometryGroup ℝ a) (v : V b) :
    vec (extendMap p g v.ofLp) =
    p.emb (vec (g.val (pull p v).ofLp)) + rest p v := by
  change v + p.emb (vec (g.val (pull p v).ofLp) - pull p v) = _
  rw [map_sub, rest_eq]
  abel

theorem sum_inner (p : Total a b) (v w : V b) (x y : V a) :
    ⟪p.emb x + rest p v,p.emb y + rest p w⟫ = ⟪x,y⟫ + ⟪rest p v,rest p w⟫ := by
  simp [inner_add_left,inner_add_right,real_inner_comm (rest p w) (p.emb x)]

theorem extend_pair (p : Total a b) (g : isometryGroup ℝ a) (v w : Std ℝ b) :
    pairing (extendMap p g v) (extendMap p g w) = pairing v w := by
  change pairing (vec (extendMap p g (vec v).ofLp)).ofLp
    (vec (extendMap p g (vec w).ofLp)).ofLp = pairing (vec v).ofLp (vec w).ofLp
  rw [← inner_pair,← inner_pair,extend_formula,extend_formula,sum_inner,inner_pair]
  erw [
    show pairing (g.val (pull p (vec v)).ofLp) (g.val (pull p (vec w)).ofLp) = _ from
      g.property _ _, ← inner_pair,split_inner]

def extendIso (p : Total a b) (g : isometryGroup ℝ a) : isometryGroup ℝ b :=
  ⟨LinearEquiv.ofInjectiveEndo (extendMap p g) (by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h := extend_pair p g v v
    rw [hv] at h
    apply (coord b).symm.injective
    change vec v = (0 : V b)
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((inner_pair _ _).trans
      (h.symm.trans (by simp [pairing])))),extend_pair p g⟩

theorem extend_det (p : Total a b) (g : isometryGroup ℝ a) :
    LinearEquiv.det (extendIso p g).val = LinearEquiv.det g.val := by
  apply Units.ext
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  exact determinant_extend (i := forward p) (j := back p)
    (LinearMap.ext fun v => congrArg WithLp.ofLp (pull_emb p (vec v))) _

theorem swap_eq (a b : ℕ) : swapBlocks a b = Convolution.sw a b := rfl
theorem assoc_eq (a b c : ℕ) : associateBlocks a b c = Convolution.re a b c := rfl

open ThomRing
def rows (A : Frame ℝ a N) (d : ℕ) (x : V a) : V a :=
  vec (row A d x.ofLp)

/-- The row model of Schwede, Spectra and Stable Homotopy Theory, Example 9.8.
On the embedded source use the old frame in every row. On its complement
use the identity in row zero. This parametrizes the resulting frame by the
target coordinate space, with no choice of complementary basis. -/
def Transport (p : Total a b) (A : Frame ℝ a N) (B : Frame ℝ b M) : Prop :=
  ∀ d v, rows B d v = p.emb (rows A d (pull p v)) + if d = 0 then rest p v else 0

theorem rows_unique {B : Frame ℝ b M} {C : Frame ℝ b N}
    (h : ∀ d v, rows B d v = rows C d v) :
    ∀ v i, B.eval v i = C.eval v i :=
  rows_ext fun v d i => congrArg (fun z : V b => z i) (h d (vec v))

theorem Transport.unique {p : Total a b} {A : Frame ℝ a N} {B : Frame ℝ b M}
    {C : Frame ℝ b n} (h : Transport p A B) (k : Transport p A C) :
    ∀ v i, B.eval v i = C.eval v i :=
  rows_unique fun d v => (h d v).trans (k d v).symm

theorem Transport.changeFrame {p : Total a b} {A : Frame ℝ a N} {B : Frame ℝ b M}
    (h : Transport p A B) (g : isometryGroup ℝ a) :
    Transport p (right A g) (right B (extendIso p g)) := by
  intro d v
  change rows B d (vec (extendMap p g v.ofLp)) =
    p.emb (rows A d (vec (g.val (pull p v).ofLp))) + _
  have hz : pull p (rest p v) = 0 := by simp [rest_eq]
  rw [h,extend_formula,map_add,pull_emb,hz,add_zero]
  have hr (x : V a) : rest p (p.emb x + rest p v) = rest p v := by
    rw [rest_eq,map_add,pull_emb,hz,add_zero,add_sub_cancel_left]
  rw [hr]

theorem Transport.vector {p : Total a b} {A : Frame ℝ a N} {B : Frame ℝ b M}
    (h : Transport p A B) (d : ℕ) (x : V a) :
    rows B d (liftV p x) = p.emb (rows A d x) + if d = 0 then p.vec else 0 := by
  rw [h,liftV,rest_eq,map_add,pull_emb,pull_vec,add_zero,add_sub_cancel_left]

theorem Transport.eqVector {p : Total a b} {A A' : Frame ℝ a N} {B B' : Frame ℝ b M}
    (h : Transport p A B) (k : Transport p A' B') {v w : Std ℝ a}
    (e : A.eval v = A'.eval w) :
    B.eval (liftV p (vec v)).ofLp = B'.eval (liftV p (vec w)).ofLp := by
  by_cases hb : b = 0
  · subst b
    rw [Subsingleton.elim (liftV p (vec v)).ofLp 0,Subsingleton.elim (liftV p (vec w)).ofLp 0,
      map_zero,map_zero]
  funext j
  have he (d : ℕ) : rows A d (vec v) = rows A' d (vec w) :=
    congrArg (fun f : ℕ → ℝ => vec (fun i : Fin a => f (i.val+a*d))) e
  have ht := h.vector (j/b) (vec v)
  rw [he,← k.vector] at ht
  have E := congrArg (fun x : V b => x ⟨j%b,Nat.mod_lt j (by omega)⟩) ht
  change B.eval _ (j%b+b*(j/b)) = B'.eval _ (j%b+b*(j/b)) at E
  rwa [Nat.mod_add_div] at E

def Descends (T : ℕ → ℕ → Type) (ev : ∀ a N, Frame ℝ a N × Std ℝ a → T a N) : Prop :=
  ∀ {a b N M} {p : Total a b} {A A' : Frame ℝ a N} {B B' : Frame ℝ b M},
    Transport p A B → Transport p A' B' → ∀ {v w : Std ℝ a},
    ev a N (A,v) = ev a N (A',w) →
    ev b M (B,(liftV p (vec v)).ofLp) = ev b M (B',(liftV p (vec w)).ofLp)

theorem Transport.right_eq {p : Total a b} {A : Frame ℝ a N} {B C : Frame ℝ b M}
    (h : Transport p A B) (g : isometryGroup ℝ a) (k : Transport p (right A g) C) :
    right B (extendIso p g) = C :=
  Charts.columns_injective (funext fun _ => funext ((h.changeFrame g).unique k _))

theorem descendsO : Descends Ototal (fun _ _ => evaluate) := by
  intro a b N M p A A' B B' h k v w e
  apply (Models.standard ℝ b M).ext
  · obtain ⟨g,rfl⟩ := Charts.same_span A A'
      (congrArg JointTopology.Bundles.Grass.Tautological.base e)
    rw [← h.right_eq g k]
    exact (Charts.span_right _ _).symm
  · exact h.eqVector k (v := v) (w := w) (congrArg (fun z => z.vector.val) e)

/-- The extended change of frame is a rotation whenever the original one is.
Thus the target coordinate orientation descends to oriented planes. -/
theorem descendsSO : Descends SOtotal (fun _ _ => evaluateOriented) := by
  intro a b N M p A A' B B' h k v w e
  apply (Models.oriented b M).ext
  · have eq : orientedSpan A = orientedSpan A' := congrArg OrientedTautological.base e
    obtain ⟨g,rfl⟩ := Quotient.exact eq
    have hg : extendIso p g.val ∈ rotationGroup b :=
      (extend_det p g.val).trans g.property
    exact Quotient.sound ⟨⟨_,hg⟩,h.right_eq _ k⟩
  · exact h.eqVector k (v := v) (w := w) (congrArg (fun z => z.vector.val) e)

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame ℝ r N × Std ℝ r → T r N}

theorem wellDefined (U : Tower ℝ T ev) (hd : Descends T ev)
    {p : Total a b} {A : Frame ℝ a N} {A' : Frame ℝ a n}
    {B : Frame ℝ b M} {B' : Frame ℝ b m}
    (h : Transport p A B) (k : Transport p A' B') {v w : Std ℝ a}
    (e : U.rep A v = U.rep A' w) :
    U.rep B (liftV p (vec v)).ofLp = U.rep B' (liftV p (vec w)).ofLp := by
  rw [← extend_rep U (Nat.le_add_right M m) B,← extend_rep U (Nat.le_add_left m M) B']
  apply congrArg ((U.U b).inc (M+m))
  apply congrArg OnePoint.some
  exact hd (p := p) (N := N+n) (M := M+m)
    (A := extend (WithTop.coe_le_coe.mpr (Nat.le_add_right N n)) A)
    (A' := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left n N)) A')
    (B := extend (WithTop.coe_le_coe.mpr (Nat.le_add_right M m)) B)
    (B' := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left m M)) B')
    h k (common U e)

theorem group_rows (D r : ℕ) (f g : ℕ → ℝ) :
    pairing (fun i : Fin (D*r) => f i.val) (fun i => g i.val) =
      ∑ d : Fin D, pairing (fun i : Fin r => f (i.val+r*d.val))
        (fun i => g (i.val+r*d.val)) := by
  unfold pairing
  rw [← Equiv.sum_comp (finProdFinEquiv (m := D) (n := r)), Fintype.sum_prod_type]
  rfl

theorem rows_inner (A : Frame ℝ a N) (v w : V a) :
    ∑ d : Fin (N+1), ⟪rows A d.val v,rows A d.val w⟫ = ⟪v,w⟫ := by
  by_cases ha : a = 0
  · subst a
    simp [inner_pair,pairing]
  have le : N ≤ (N+1)*a := by have : 1 ≤ a := by omega
                              nlinarith
  simp only [inner_pair]
  exact (group_rows (N+1) a (A.eval v.ofLp) (A.eval w.ofLp)).symm.trans
    (finitePair (extend (WithTop.coe_le_coe.mpr le) A) _ _)

def rowMap (A : Frame ℝ a N) (d : ℕ) : V a →ₗ[ℝ] V a where
  toFun := rows A d
  map_add' x y := by
    change vec (row A d (x.ofLp + y.ofLp)) = _
    unfold row
    rw [map_add]
    rfl
  map_smul' r x := by
    change vec (row A d (r • x.ofLp)) = _
    unfold row
    rw [map_smul]
    rfl

def newRow (p : Total a b) (A : Frame ℝ a N) (d : ℕ) : V b →ₗ[ℝ] V b :=
  p.emb.toLinearMap.comp ((rowMap A d).comp (pull p)) + if d = 0 then rest p else 0

theorem newRow_eq (p : Total a b) (A : Frame ℝ a N) (d : ℕ) (v : V b) :
    newRow p A d v = p.emb (rows A d (pull p v)) + if d = 0 then rest p v else 0 := by
  unfold newRow
  split <;> rfl

theorem newRow_inner (p : Total a b) (A : Frame ℝ a N) (v w : V b) :
    ∑ d : Fin (N+1), ⟪newRow p A d.val v,newRow p A d.val w⟫ = ⟪v,w⟫ := by
  have e (d : Fin (N+1)) :
      ⟪newRow p A d.val v,newRow p A d.val w⟫ =
      ⟪rows A d.val (pull p v),rows A d.val (pull p w)⟫ +
        if d = 0 then ⟪rest p v,rest p w⟫ else 0 := by
    by_cases h : d = 0
    · subst d
      simp [newRow_eq,sum_inner]
    · have hd : d.val ≠ 0 := fun H => h (Fin.ext H)
      simp [newRow_eq,h,hd]
  simp_rw [e]
  rw [Finset.sum_add_distrib,rows_inner]
  simpa using split_inner p v w

def newEval (p : Total a b) (A : Frame ℝ a N) : Std ℝ b →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun k =>
    if h : 0 < b then
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin b => ℝ) ⟨k%b,Nat.mod_lt _ h⟩).comp
        ((coord b).toLinearMap.comp ((newRow p A (k/b)).comp (coord b).symm.toLinearMap))
    else 0

theorem eval_at (p : Total a b) (A : Frame ℝ a N) (v : Std ℝ b) (d : ℕ) (i : Fin b) :
    newEval p A v (i.val+b*d) = newRow p A d (vec v) i := by
  have h : 0 < b := Nat.zero_lt_of_lt i.isLt
  simp only [newEval, LinearMap.pi_apply, dite_eq_left h]
  have e : (⟨(i.val+b*d)%b,Nat.mod_lt _ h⟩ : Fin b) = i := by
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [e, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt i.isLt, zero_add]
  rfl

theorem eval_pair (p : Total a b) (A : Frame ℝ a N) (v w : Std ℝ b) :
    pairing (fun i : Fin ((N+1)*b) => newEval p A v i.val)
      (fun i => newEval p A w i.val) = pairing v w := by
  rw [group_rows]
  simp only [eval_at]
  simpa only [inner_pair] using! newRow_inner p A (vec v) (vec w)

theorem newEval_out (p : Total a b) (A : Frame ℝ a N) (v : Std ℝ b) (k : ℕ)
    (hk : (N+1)*b ≤ k) : newEval p A v k = 0 := by
  by_cases h : 0 < b
  · let d := k/b
    have hd : N+1 ≤ d := (Nat.le_div_iff_mul_le h).mpr hk
    have he (x : V a) : rows A d x = 0 := by
      ext i
      exact outside A _ (i := i.val+a*d) (by have := i.isLt; nlinarith)
    have ht := eval_at p A v d ⟨k%b,Nat.mod_lt _ h⟩
    have eq : k%b+b*d = k := Nat.mod_add_div _ _
    rw [eq] at ht
    rw [ht,newRow_eq,he,map_zero,ite_eq_right (show d ≠ 0 by omega),add_zero]
    rfl
  · simp [newEval,h]

/-- N+1 rows suffice for all inputs at stage N, including the extra
complement in row zero when N is zero. -/
def newFrame (p : Total a b) (A : Frame ℝ a N) : Frame ℝ b ((N+1)*b) where
  eval := newEval p A
  inj := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h := eval_pair p A v v
    rw [hv] at h
    apply (coord b).symm.injective
    change vec v = (0 : V b)
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((inner_pair _ _).trans
      (h.symm.trans (by simp [pairing])))
  orth := ⟨_,le_rfl,newEval_out p A,eval_pair p A⟩

theorem newFrame_spec (p : Total a b) (A : Frame ℝ a N) :
    Transport p A (newFrame p A) := by
  intro d v
  rw [← newRow_eq]
  ext i
  exact eval_at p A v.ofLp d i

open private ev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
theorem contEmb : Continuous (fun z : Total a b × V a => z.1.emb z.2) := ev
theorem contPull (v : V b) : Continuous (fun p : Total a b => pull p v) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp (f := fun p : Total a b => (pull p v).ofLp)
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Total a b => ⟪v,p.emb (EuclideanSpace.single i 1)⟫) :=
    continuous_const.inner ((continuous_apply _).comp closed_coords.continuous.fst)
  simpa [← pull_inner,EuclideanSpace.inner_single_right] using h

theorem contRows (d : ℕ) :
    Continuous (fun z : Frame ℝ a N × V a => rows z.1 d z.2) := by
  have c : Continuous (fun z : Frame ℝ a N × V a => z.1.eval z.2.ofLp) :=
    Models.vector_cont.comp (continuous_fst.prodMk
      ((coord a).continuous_of_finiteDimensional.comp continuous_snd))
  exact (coord a).symm.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => (continuous_apply (i.val+a*d)).comp c)

theorem contNewRow (d : ℕ) (v : V b) :
    Continuous (fun z : Total a b × Frame ℝ a N => newRow z.1 z.2 d v) := by
  simp only [newRow_eq]
  apply Continuous.add
  · exact contEmb.comp (continuous_fst.prodMk ((contRows d).comp
      (continuous_snd.prodMk ((contPull v).comp continuous_fst))))
  split
  · exact continuous_const.sub (contEmb.comp
      (continuous_fst.prodMk ((contPull v).comp continuous_fst)))
  · exact continuous_const

theorem contNewFrame :
    Continuous (fun z : Total a b × Frame ℝ a N => newFrame z.1 z.2) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun k => ?_
  by_cases h : 0 < b
  · have c := (PiLp.continuous_apply 2 (fun _ : Fin b => ℝ) ⟨k%b,Nat.mod_lt _ h⟩).comp
      (contNewRow (a := a) (N := N) (k/b) (vec (Pi.single i 1)))
    apply c.congr
    intro z
    have e := eval_at z.1 z.2 (Pi.single i 1) (k/b) ⟨k%b,Nat.mod_lt _ h⟩
    dsimp only at e
    rw [Nat.mod_add_div] at e
    exact e.symm
  · exact (h (Nat.zero_lt_of_lt i.isLt)).elim

def raw (z : Total a b × Raw ℝ a N) : Raw ℝ b ((N+1)*b) :=
  (newFrame z.1 z.2.1,(liftV z.1 (vec z.2.2)).ofLp)

/-- A bound on the output vector bounds the input vector and the
complementary displacement separately. The remaining frame factor is compact. -/
theorem properRaw : IsProperMap (@raw a b N) := by
  let : CompactSpace (Frame ℝ a N) := frameCompact
  let : T2Space (Frame ℝ b ((N+1)*b)) := frameHausdorff
  let f : Total a b × Raw ℝ a N → V b := fun z => liftV z.1 (vec z.2.2)
  have cf : Continuous f :=
    (contEmb.comp (continuous_fst.prodMk
      ((coord a).symm.continuous_of_finiteDimensional.comp continuous_snd.snd))).add
      (closed_coords.continuous.snd.comp continuous_fst)
  have pf : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨cf,fun K hK => ?_⟩
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
    have hc := (isCompact_closedBall (0 : V a) R).image
      (coord a).continuous_of_finiteDimensional
    apply ((compact_disk R).prod (isCompact_univ.prod hc)).of_isClosed_subset
      (hK.isClosed.preimage cf)
    intro z hz
    have le : ‖f z‖ ≤ R := hR (f z) hz
    have eq : ‖f z‖ ^ 2 = ‖vec z.2.2‖ ^ 2 + ‖z.1.vec‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using lift_inner z.1 (vec z.2.2) (vec z.2.2)
    refine ⟨show ‖z.1.vec‖ ≤ R from ?_,Set.mem_univ _,vec z.2.2,?_,rfl⟩
    · nlinarith [norm_nonneg (f z),sq_nonneg ‖vec z.2.2‖]
    · rw [Metric.mem_closedBall,dist_zero_right]
      nlinarith [norm_nonneg (f z),sq_nonneg ‖z.1.vec‖]
  exact isProperMap_of_comp_of_t2
    ((contNewFrame.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((coord b).continuous_of_finiteDimensional.comp cf))
    ((coord b).symm.continuous_of_finiteDimensional.comp continuous_snd) pf

theorem properStage (hd : Descends T ev) (hp : ∀ r l, IsProperMap (ev r l))
    (hs : ∀ r l, Function.Surjective (ev r l)) (a b N : ℕ) :
    ∃ f : Total a b × T a N → T b ((N+1)*b), IsProperMap f ∧
      ∀ p A v, f (p,ev a N (A,v)) = ev b _ (raw (p,A,v)) := by
  obtain ⟨f,pf,hf⟩ := descendProper _ ((isProperMap_id (X := Total a b)).prodMap (hp a N))
    (Function.surjective_id.prodMap (hs a N)) _ ((hp b _).comp properRaw) (by
      rintro ⟨p,A,v⟩ ⟨q,B,w⟩ e
      have eq : p = q := congrArg Prod.fst e
      subst q
      exact hd (newFrame_spec p A) (newFrame_spec p B) (v := v) (w := w) (congrArg Prod.snd e))
  exact ⟨f,pf,fun p A v => hf (p,A,v)⟩

open JointGeometry.Spectra.Specs TopologicalSpace Topology
open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

structure Operation (U : Tower ℝ T ev) where
  op : ∀ {a b}, J a b → U.level a → U.level b
  inf : ∀ {a b} (x : U.level a), op (∞ : J a b) x = U.pt b
  base : ∀ {a b} (j : J a b), op j (U.pt a) = U.pt b
  rep : ∀ {a b N M} {p : Total a b} {A : Frame ℝ a N} {B : Frame ℝ b M},
    Transport p A B → ∀ v, op (OnePoint.some p) (U.rep A v) =
      U.rep B (liftV p (vec v)).ofLp

theorem operation (U : Tower ℝ T ev) (hd : Descends T ev)
    (hs : ∀ r l, Function.Surjective (ev r l)) : Nonempty (Operation U) := by
  have ex (a b : ℕ) (p : Total a b) (x : U.level a) : ∃ y : U.level b,
      (x = U.pt a → y = U.pt b) ∧ ∀ N M (A : Frame ℝ a N) (B : Frame ℝ b M),
        Transport p A B → ∀ v, x = U.rep A v → y = U.rep B (liftV p (vec v)).ofLp := by
    rcases level_cases U hs x with h|⟨N,A,v,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ _ A _ _ v e => (rep_ne U A v (e.symm.trans h)).elim⟩
    exact ⟨_,fun h => (rep_ne U A v h).elim,fun _ _ _ _ k _ e =>
      wellDefined U hd (newFrame_spec p A) k e⟩
  choose f hf he using ex
  refine ⟨⟨fun {a b} j x => Option.elim j (U.pt b) (fun p => f a b p x),
    fun _ => rfl,?_,fun h v => he _ _ _ _ _ _ _ _ h v rfl⟩⟩
  intro a b j
  cases j using OnePoint.rec with
  | infty => rfl
  | coe p => exact hf a b p _ rfl

variable {U : Tower ℝ T ev}

/-- Test on compact spaces and factor the level component through one stage.
The finite-stage proper map extends across both infinity faces via the
one-point compactification of the product. -/
theorem Operation.cont (F : Operation U) (hd : Descends T ev)
    (hp : ∀ r l, IsProperMap (ev r l)) (hs : ∀ r l, Function.Surjective (ev r l))
    (a b : ℕ) : Continuous (fun z : J a b × U.level a => F.op z.1 z.2) := by
  let : UCompactlyGeneratedSpace.{0} (U.level a) := (U.cg a).1
  let := Convolution.prodCG (m := a) (n := b) (U.level a)
  rw [eq_compactlyGenerated (X := J a b × U.level a)]
  apply continuous_from_compactlyGenerated
  intro D g
  obtain ⟨N,k,hk⟩ := U.reduction a D ⟨_,g.continuous.snd⟩
  let : ∀ x y, T2Space (OnePoint (T x y)) := U.haus
  let : ∀ x y, T2Space (T x y) := fun _ _ => OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (T b ((N+1)*b)) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨u,pu,hu⟩ := properStage hd hp hs a b N
  have cu := OnePoint.continuous_map pu.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp pu).2)
  obtain ⟨E,eb,ep⟩ := exteriorOfHausdorff (Total a b) (T a N)
  let X := compactify (Total a b)
  let Y := compactify (T a N)
  have hc : Continuous (fun d => pairClass (X := X) (Y := Y) (g d).1 (k d)) := by
    have pq : Continuous (Y := Spaces.product X Y) (fun d => ((g d).1,k d)) :=
      continuous_to_kification (K := D) ⟨_,g.continuous.fst.prodMk k.continuous⟩
    exact @Continuous.comp D (Spaces.product X Y) (smash X Y) _ _ _ _
      (fun q => pairClass (X := X) (Y := Y) q.1 q.2)
      (@continuous_quot_mk (X × Y) (compactlyGenerated.{0} _) _) pq
  apply (((U.U b).emb ((N+1)*b)).continuous.comp (cu.comp (E.continuous.comp hc))).congr
  intro d
  change (U.U b).inc _ (OnePoint.map u (E (pairClass (X := X) (Y := Y) (g d).1 (k d)))) =
    F.op (g d).1 (g d).2
  have e : (U.U a).inc N (k d) = (g d).2 := hk d
  rw [← e]
  generalize (g d).1 = j
  generalize k d = y
  by_cases h : j = ∞ ∨ y = ∞
  · have ez : pairClass (X := X) (Y := Y) j y = (smash X Y).point :=
      Quot.sound ⟨h,Or.inl rfl⟩
    rw [ez,eb,OnePoint.map_infty,U.basedInc]
    rcases h with rfl|rfl
    · exact (F.inf _).symm
    · rw [U.basedInc,F.base]
  obtain ⟨p,rfl⟩ := not_not.mp (mt OnePoint.notMem_range_coe_iff.mp (not_or.mp h).1)
  obtain ⟨A,v,rfl⟩ := splitFinite (evl := ev) (hs a N) y (not_or.mp h).2
  rw [ep,OnePoint.map_some,hu]
  exact (F.rep (newFrame_spec p A) v).symm

def composite (q : Total b c) (p : Total a b) : Total a c :=
  ⟨q.emb.comp p.emb,q.vec + q.emb p.vec,fun x => by
    change ⟪q.vec + q.emb p.vec,q.emb (p.emb x)⟫ = 0
    rw [inner_add_left,q.perp,q.emb.inner_map_map,p.perp,add_zero]⟩

theorem Transport.comp {p : Total a b} {q : Total b c} {A : Frame ℝ a N}
    {B : Frame ℝ b M} {C : Frame ℝ c n} (h : Transport p A B) (k : Transport q B C) :
    Transport (composite q p) A C := by
  intro d v
  have e : pull (composite q p) v = pull p (pull q v) := by
    apply ext_inner_right ℝ
    intro y
    rw [pull_inner,pull_inner,pull_inner]
    rfl
  rw [k,h,rest_eq,e]
  by_cases hd : d = 0
  · have ce (x : V a) : (composite q p).emb x = q.emb (p.emb x) := rfl
    simp only [hd,ite_true,rest_eq,map_add,map_sub,ce,e]
    abel
  · simp [hd,composite]

def ident (a : ℕ) : Total a a := ⟨LinearIsometry.id,0,by simp⟩

theorem idTransport (A : Frame ℝ a N) : Transport (ident a) A A := by
  intro d v
  have e : pull (ident a) v = v := pull_emb (ident a) v
  rw [rest_eq,e]
  simp [ident]

theorem Operation.valid (F : Operation U) (hd : Descends T ev)
    (hp : ∀ r l, IsProperMap (ev r l)) (hs : ∀ r l, Function.Surjective (ev r l)) :
    IsSpectrum ⟨U.level,F.op⟩ := by
  refine ⟨U.cg,F.cont hd hp hs,fun _ _ x => F.inf x,fun i => F.base i,?_,?_⟩
  · intro a x
    change F.op (OnePoint.some (ident a)) x = x
    rcases level_cases U hs x with h|⟨N,A,v,rfl⟩
    · rw [h,F.base]
    rw [F.rep (idTransport A)]
    simp only [liftV,ident,LinearIsometry.id_apply,add_zero]
    rfl
  intro a b c j i x
  change F.op (compose j i) x = F.op j (F.op i x)
  cases j using OnePoint.rec with
  | infty => rw [infty_compose,F.inf,F.inf]
  | coe q =>
    cases i using OnePoint.rec with
    | infty => rw [compose_infty,F.inf,F.inf,F.base]
    | coe p =>
      rcases level_cases U hs x with h|⟨N,A,v,rfl⟩
      · rw [h,F.base,F.base,F.base]
      let h := newFrame_spec p A
      let k := newFrame_spec q (newFrame p A)
      change F.op (OnePoint.some (composite q p)) _ = _
      rw [F.rep (h.comp k),F.rep h,F.rep k]
      have e : liftV (composite q p) (vec v) = liftV q (liftV p (vec v)) := by
        change q.emb (p.emb (vec v)) + (q.vec + q.emb p.vec) = q.emb (p.emb (vec v) + p.vec) + q.vec
        rw [map_add]
        abel
      rw [e]
      rfl

open IndexGeometry.TOP05.Convolution (decomp innerJoin fstJoin sndJoin)
theorem join_coord (x : V a) (y : V b) :
    (joinV x y).ofLp = Fin.append x.ofLp y.ofLp := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact congrArg (fun v : V a => v i) (fstJoin x y)
  | right i => rw [Fin.append_right]; exact congrArg (fun v : V b => v i) (sndJoin x y)

theorem join_add (x x' : V a) (y y' : V b) :
    joinV (x+x') (y+y') = joinV x y + joinV x' y' :=
  map_add (split a b).symm (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (x',y'))

theorem join_sub (x x' : V a) (y y' : V b) :
    joinV (x-x') (y-y') = joinV x y - joinV x' y' :=
  map_sub (split a b).symm (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (x',y'))

theorem rows_join {A : Frame ℝ a N} {B : Frame ℝ b M} {C : Frame ℝ (a+b) n}
    (h : RowSum A B C) (d : ℕ) (x : V a) (y : V b) :
    rows C d (joinV x y) = joinV (rows A d x) (rows B d y) := by
  apply (coord _).injective
  change row C d (joinV x y).ofLp = (joinV _ _).ofLp
  rw [join_coord,join_coord,row_sum h]
  rfl

def together (p : Total a c) (q : Total b d) : Total (a+b) (c+d) :=
  ⟨(split c d).symm.toLinearIsometry.comp
    ((block p.emb q.emb).comp (split a b).toLinearIsometry),
    joinV p.vec q.vec,by
      intro x
      obtain ⟨u,v,rfl⟩ := decomp x
      change ⟪joinV _ _, (split c d).symm (block p.emb q.emb (split a b (joinV u v)))⟫ = _
      rw [show split a b (joinV u v) = _ from (split a b).apply_symm_apply _]
      exact (innerJoin p.vec (p.emb u) q.vec (q.emb v)).trans (by rw [p.perp,q.perp,add_zero])⟩

theorem emb_join (p : Total a c) (q : Total b d) (x : V a) (y : V b) :
    (together p q).emb (joinV x y) = joinV (p.emb x) (q.emb y) := by
  change (split c d).symm (block p.emb q.emb (split a b (joinV x y))) = _
  unfold joinV
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem pull_join (p : Total a c) (q : Total b d) (x : V c) (y : V d) :
    pull (together p q) (joinV x y) = joinV (pull p x) (pull q y) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨u,v,rfl⟩ := decomp z
  rw [pull_inner,emb_join,innerJoin,innerJoin,pull_inner,pull_inner]

theorem transport_sum {p : Total a c} {q : Total b d}
    {A : Frame ℝ a N} {B : Frame ℝ b M} {C : Frame ℝ (a+b) n}
    {A' : Frame ℝ c m} {B' : Frame ℝ d l} {C' : Frame ℝ (c+d) k}
    (h : RowSum A B C) (u : Transport p A A') (v : Transport q B B')
    (h' : RowSum A' B' C') : Transport (together p q) C C' := by
  intro i z
  obtain ⟨x,y,rfl⟩ := decomp z
  rw [rows_join h',u,v,rest_eq (together p q),pull_join,rows_join h,emb_join,emb_join]
  by_cases e : i = 0
  · simp only [e,ite_true,rest_eq,join_add,join_sub]
  · simp [e]

theorem lift_join (p : Total a c) (q : Total b d) (v : Std ℝ a) (w : Std ℝ b) :
    (liftV (together p q) (vec (Fin.append v w))).ofLp =
    Fin.append (liftV p (vec v)).ofLp (liftV q (vec w)).ofLp := by
  have e : vec (Fin.append v w) = joinV (vec v) (vec w) :=
    congrArg (vec (n := a+b)) (join_coord (vec v) (vec w)).symm
  rw [e,liftV,emb_join]
  change (joinV _ _ + joinV p.vec q.vec).ofLp = _
  rw [← join_add,join_coord]
  rfl

theorem Operation.natural (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (P : ∀ r s, Product U r s) (i : J a c) (j : J b d) (x : U.level a) (y : U.level b) :
    (P c d).mul (F.op i x) (F.op j y) = F.op (directSum i j) ((P a b).mul x y) := by
  rcases level_cases U hs x with hx|⟨N,A,v,rfl⟩
  · rw [hx,F.base,Product.left,Product.left,F.base]
  rcases level_cases U hs y with hy|⟨M,B,w,rfl⟩
  · rw [hy,F.base,Product.right,Product.right,F.base]
  cases i using OnePoint.rec with
  | infty =>
    rw [F.inf,Product.left,show directSum (∞ : J a c) j = ∞ by cases j <;> rfl,F.inf]
  | coe p =>
    cases j using OnePoint.rec with
    | infty =>
      rw [F.inf,Product.right,show directSum (OnePoint.some p) (∞ : J b d) = ∞ by rfl,F.inf]
    | coe q =>
      obtain ⟨_,C,h,e⟩ := (P a b).pair A B
      obtain ⟨_,C',h',e'⟩ := (P c d).pair (newFrame p A) (newFrame q B)
      rw [F.rep (newFrame_spec p A),F.rep (newFrame_spec q B),e,e']
      change _ = F.op (OnePoint.some (together p q)) _
      rw [F.rep (transport_sum h (newFrame_spec p A) (newFrame_spec q B) h'),lift_join]

theorem Operation.rename (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (e : Fin a ≃ Fin b) (D : ThomRing.Action U e)
    (p : Total a b) (hp : p.vec = 0) (he : ∀ x, (p.emb x).ofLp ∘ e = x.ofLp)
    (x : U.level a) : F.op (OnePoint.some p) x = D.act x := by
  rcases level_cases U hs x with hx|⟨N,A,v,rfl⟩
  · rw [hx,F.base,ThomRing.Action.base]
  have sur (y : V b) : p.emb (vec (y.ofLp ∘ e)) = y := by
    apply (coord b).injective
    exact e.surjective.injective_comp_right (he _)
  have h : Rename e A (newFrame p A) := by
    intro y d
    have ey : pull p (vec y) = vec (y ∘ e) :=
      (congrArg (pull p) (sur (vec y)).symm).trans (pull_emb p _)
    have r := newFrame_spec p A d (vec y)
    rw [rest_eq,ey,show p.emb (vec (y ∘ e)) = vec y from sur (vec y),
      sub_self,ite_self,add_zero] at r
    exact fun i => (congrArg (fun z : V b => z (e i)) r).trans (congrFun (he _) i)
  rw [F.rep (newFrame_spec p A),liftV,hp,add_zero]
  exact (D.on e h (he (vec v))).symm

theorem Operation.flip (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (D : ThomRing.Action U (finAddFlip (m := a) (n := b))) (x : U.level (a+b)) :
    F.op (swapBlocks a b) x = D.act x := by
  rw [swap_eq]
  refine F.rename hs _ D _ rfl ?_ x
  intro v
  obtain ⟨u,w,rfl⟩ := decomp v
  change (joinV (Convolution.sndV a b (joinV u w)) (Convolution.fstV a b (joinV u w))).ofLp ∘ _ = _
  rw [sndJoin,fstJoin,join_coord,join_coord,app_flip]

theorem Operation.reassoc (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (D : ThomRing.Action U (finCongr (Nat.add_assoc a b c).symm)) (x : U.level (a+(b+c))) :
    F.op (associateBlocks a b c) x = D.act x := by
  rw [assoc_eq]
  refine F.rename hs _ D _ rfl ?_ x
  intro v
  obtain ⟨u,t,rfl⟩ := decomp v
  obtain ⟨w,z,rfl⟩ := decomp t
  let y := joinV u (joinV w z)
  change (joinV (joinV (Convolution.fstV a (b+c) y)
    (Convolution.fstV b c (Convolution.sndV a (b+c) y)))
    (Convolution.sndV b c (Convolution.sndV a (b+c) y))).ofLp ∘ _ = _
  simp only [y,fstJoin,sndJoin,join_coord]
  rw [← app_assoc]
  exact funext fun _ => rfl

theorem lift_standard (x : Std ℝ a) (z : ℝ) :
    (liftV (standard a z) (vec x)).ofLp = Fin.cons z x := by
  funext i
  cases i using Fin.cases <;> simp [liftV,standard,inclusion,LinearMap.isometryOfInner,
    EuclideanSpace.single,vec,coord]

theorem rows_standard (A : Frame ℝ a N) (r z : ℝ) (x : Std ℝ a) (d : ℕ) :
    row (newFrame (standard a r) A) d (Fin.cons z x) =
      Fin.cons (if d = 0 then z else 0) (row A d x) := by
  have h : Transport (standard a z) A (newFrame (standard a r) A) :=
    newFrame_spec (standard a r) A
  have e := h.vector d (vec x)
  rw [← lift_standard]
  change (rows _ d _).ofLp = _
  rw [e]
  split
  · exact lift_standard (row A d x) z
  · rw [add_zero]
    rfl

theorem standardRename {A : Frame ℝ a N} {B : Frame ℝ (1+a) M}
    (r : ℝ) (h : RowSum (first ℝ 1) A B) :
    Rename (finCongr (Nat.add_comm 1 a)) B (newFrame (standard a r) A) := by
  let e := finCongr (Nat.add_comm 1 a)
  intro v d
  change ∀ i, (row _ d v ∘ e) i = row B d (v ∘ e) i
  obtain ⟨⟨x,y⟩,hx⟩ := (appendEquiv (K := ℝ) (r := 1) (s := a)).surjective (v ∘ e)
  change Fin.append x y = v ∘ e at hx
  have hx0 : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim _ _)
  have hv : v = Fin.cons (x 0) y := by
    rw [← cons_append,← hx0,hx,Function.comp_assoc]
    exact funext fun i => congrArg v (e.apply_symm_apply i).symm
  rw [← hx,row_sum h,hv,rows_standard,row_first]
  have eq (z : ℝ) (w : Std ℝ a) : (Fin.cons z w : Std ℝ (a+1)) ∘ e =
      Fin.append (fun _ : Fin 1 => z) w := by
    rw [← cons_append]
    exact funext fun i => congrArg _ (e.symm_apply_apply i)
  rw [eq]
  split
  · exact fun i => congrArg (fun u : Std ℝ 1 => Fin.append u (row A d y) i) hx0.symm
  · exact fun _ => rfl

theorem Operation.insert (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (D : ThomRing.Action U (finCongr (Nat.add_comm 1 a))) (P : Product U 1 a)
    (r : ℝ) (x : U.level a) :
    F.op (OnePoint.some (standard a r)) x =
      D.act (P.mul (U.rep (first ℝ 1) (fun _ => r)) x) := by
  rcases level_cases U hs x with hx|⟨N,A,v,rfl⟩
  · rw [hx,F.base,P.right,ThomRing.Action.base]
  obtain ⟨_,B,h,e⟩ := P.pair (first ℝ 1) A
  rw [F.rep (newFrame_spec (standard a r) A),e,D.rep (standardRename r h),cons_append,lift_standard]

def permTotal (e : Fin a ≃ Fin b) : Total a b :=
  ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearIsometry,0,by simp⟩

def permJ (e : Fin a ≃ Fin b) : J a b := OnePoint.some (permTotal e)

theorem perm_coord (e : Fin a ≃ Fin b) (v : V a) :
    ((permTotal e).emb v).ofLp = v.ofLp ∘ e.symm := rfl

theorem perm_comp (e : Fin a ≃ Fin b) (f : Fin b ≃ Fin c) :
    permJ (e.trans f) = compose (permJ f) (permJ e) := by
  change OnePoint.some _ = OnePoint.some (composite _ _)
  apply congrArg OnePoint.some
  apply closed_coords.injective
  refine Prod.ext rfl ?_
  change (0 : V c) = 0 + (permTotal f).emb 0
  simp

theorem perm_sum (e : Fin a ≃ Fin c) (f : Fin b ≃ Fin d) :
    permJ (ThomRingSpec.sum e f) = directSum (permJ e) (permJ f) := by
  change OnePoint.some (permTotal _) = OnePoint.some (together (permTotal e) (permTotal f))
  apply congrArg OnePoint.some
  apply closed_coords.injective
  apply Prod.ext
  · change (⇑(permTotal _).emb) = ⇑(together (permTotal e) (permTotal f)).emb
    funext v
    obtain ⟨x,y,rfl⟩ := decomp v
    rw [emb_join]
    apply (coord _).injective
    change ((permTotal (ThomRingSpec.sum e f)).emb (joinV x y)).ofLp = (joinV ((permTotal e).emb x) ((permTotal f).emb y)).ofLp
    rw [perm_coord,join_coord,join_coord,perm_coord,perm_coord]
    exact app_sum e.symm f.symm _ _
  · change (0 : V (c+d)) = joinV (0 : V c) (0 : V d)
    exact (map_zero (split c d).symm).symm

theorem Operation.perm (F : Operation U) (hs : ∀ r l, Function.Surjective (ev r l))
    (e : Fin a ≃ Fin b) (D : ThomRing.Action U e) (x : U.level a) :
    F.op (permJ e) x = D.act x :=
  F.rename hs e D (permTotal e) rfl (fun v => funext fun i =>
    congrArg v.ofLp (e.symm_apply_apply i)) x

variable (P : ∀ a b, Product U a b)
  (D : ∀ {a b} (e : Fin a ≃ Fin b), ThomRing.Action U e)

theorem product_assoc (hs : ∀ r l, Function.Surjective (ev r l))
    (x : U.level a) (y : U.level b) (z : U.level c) :
    (D (finCongr (Nat.add_assoc a b c))).act ((P _ c).mul ((P a b).mul x y) z) =
      (P a _).mul x ((P b c).mul y z) := by
  rcases level_cases U hs x with rfl'|⟨_,A,v,rfl⟩
  · simp only [rfl',Product.left,ThomRing.Action.base]; rfl
  rcases level_cases U hs y with rfl'|⟨_,B,w,rfl⟩
  · simp only [rfl',Product.right,Product.left,ThomRing.Action.base]; rfl
  rcases level_cases U hs z with rfl'|⟨_,C,u,rfl⟩
  · simp only [rfl',Product.right,ThomRing.Action.base]; rfl
  obtain ⟨_,L,hl,el⟩ := (P a b).pair A B
  obtain ⟨_,R,hr,er⟩ := (P b c).pair B C
  obtain ⟨_,_,hL,eL⟩ := (P _ c).pair L C
  obtain ⟨_,_,hR,eR⟩ := (P a _).pair A R
  rw [el,er,eL,eR]
  exact ThomRing.Action.on _ _ (row_assoc hl hr hL hR) (app_assoc v w u)

theorem product_swap (hs : ∀ r l, Function.Surjective (ev r l))
    (x : U.level a) (y : U.level b) :
    (D finAddFlip).act ((P a b).mul x y) = (P b a).mul y x := by
  rcases level_cases U hs x with hx|⟨_,A,v,rfl⟩
  · rw [hx,Product.left,Product.right,ThomRing.Action.base]
  rcases level_cases U hs y with hy|⟨_,B,w,rfl⟩
  · rw [hy,Product.right,Product.left,ThomRing.Action.base]
  obtain ⟨_,_,h,e⟩ := (P a b).pair A B
  obtain ⟨_,_,k,f⟩ := (P b a).pair B A
  rw [e,f]
  exact ThomRing.Action.on _ _ (row_flip h k) (app_flip v w)

set_option maxHeartbeats 1000000 in
/-- Keep the row witnesses when assembling the ring. The orthogonal action
supplies composition and naturality for its restriction to permutations. -/
theorem assembleAction (U : Tower ℝ T ev) (hd : Descends T ev)
    (hp : ∀ r l, IsProperMap (ev r l)) (hs : ∀ r l, Function.Surjective (ev r l))
    (hb : U.blocks) (hr : Respects T ev) :
    ∃ R : ThomRingSpec.Ring U, comparison R ∧ Nonempty (Action R) := by
  obtain ⟨F⟩ := operation U hd hs
  have H := F.valid hd hp hs
  let P (r s : ℕ) := (products U hs hb (placements ℝ r s)).some
  let D {r s : ℕ} (e : Fin r ≃ Fin s) := (actions U hs hp hr e).some
  choose η hη using unitMaps U hp
  have permEq {r s} (e : Fin r ≃ Fin s) (v : U.level r) :
      F.op (permJ e) v = (D e).act v := F.perm hs e (D e) v
  have law {r s t} (j : J s t) (i : J r s) (x : U.level r) :
      F.op (compose j i) x = F.op j (F.op i x) := H.composition j i x
  let R : ThomRingSpec.Ring U := {
    act := fun e => (D e).act
    mul := fun a b => (P a b).mul
    η := η
    cont := fun a b => (P a b).cont
    left := fun a b => (P a b).left
    right := fun a b => (P a b).right
    id := by
      intro a x
      rw [← permEq]
      exact H.identity a x
    comp := by
      intro a b c e f x
      rw [← permEq,← permEq,← permEq,perm_comp,law]
    natural := by
      intro a b c d e f x y
      rw [← permEq,← permEq,← permEq,perm_sum]
      exact (F.natural hs P _ _ x y).symm
    assoc := fun _ _ _ => product_assoc P D hs
    symm := fun _ _ => product_swap P D hs
    equivariant := by
      intro a b e v
      rw [hη,hη]
      exact (D e).rep (first_rename ℝ e) v
    add := by
      intro a b x y
      rw [hη,hη,hη]
      exact (P a b).rep (first_pair ℝ a b) x y
    one := by
      intro a x
      rw [hη]
      rcases level_cases U hs x with hx|⟨_,A,v,rfl⟩
      · rw [hx,Product.right,ThomRing.Action.base]
      obtain ⟨_,_,h,e⟩ := (P 0 a).pair (first ℝ 0) A
      rw [e]
      exact ThomRing.Action.on _ _ (row_zero h) (app_zero v)
    standard := fun a => ⟨first ℝ a,first_eval,hη a⟩
    product := by
      intro a b N M
      obtain ⟨L,i,h⟩ := placements ℝ a b N M
      refine ⟨L,i,fun A B => ?_⟩
      have joinedAB := blockFrame_spec i A B
      exact ⟨_,joinedAB,(P a b).rep (h _ _ _ joinedAB)⟩ }
  refine ⟨R,compareShift R hb (hp 1 1),⟨⟨F.op,H,F.natural hs P,
    fun a b => F.flip hs (D finAddFlip),
    fun a b c => F.reassoc hs (D _),?_⟩⟩⟩
  intro a r x
  change _ = (D (finCongr (Nat.add_comm 1 a))).act
    ((P 1 a).mul (η 1 (OnePoint.some (fun _ => r))) x)
  rw [hη]
  exact F.insert hs _ _ _ _

theorem result : Result := by
  obtain ⟨A,_,_,_,ha,_,_⟩ := ThomRing.result.2.1
  obtain ⟨B,_,_,_,hb,_,_⟩ := ThomRing.result.2.2.1
  have hO := assembleAction A descendsO
    (fun r n => properEvaluation (Models.standard ℝ r n) (A.haus r n))
    (fun r n => evaluationSurj (Models.standard ℝ r n) Charts.span_surjective)
    ha (standardRespects ℝ)
  have hSO := assembleAction B descendsSO
    (fun r n => properEvaluation (Models.oriented r n) (B.haus r n))
    (fun r n => evaluationSurj (Models.oriented r n) Charts.oriented_surjective)
    hb soRespects
  obtain ⟨R,hR⟩ := hO
  obtain ⟨S,hS⟩ := hSO
  exact ⟨⟨A,R,A.reduction,ha,hR⟩,⟨B,S,B.reduction,hb,hS⟩⟩

end IndexGeometry.TOP05.RealThomActions
