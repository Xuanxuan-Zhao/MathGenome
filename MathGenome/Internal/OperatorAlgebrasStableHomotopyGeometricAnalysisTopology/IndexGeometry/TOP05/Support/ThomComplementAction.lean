import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComplementAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.IntegralBordism.SpherePath
lemma complexCont {B : Type} [TopologicalSpace B] {f g : B → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun b => (⟨f b,g b⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

end IndexGeometry.TOP05.IntegralBordism.SpherePath
namespace IndexGeometry.TOP05.IntegralBordism.Rows
open OrthogonalSpec ThomLevels
open LoopThom
open JointTopology.Bundles.Frames hiding Frame
open JointTopology.Bundles.Grass
open scoped OnePoint RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

abbrev Vec (a : ℕ) := Std ℂ a
variable {a b c d N M : ℕ}
open private ev from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
lemma closedPerp : IsClosed (perpendicular a b) := by
  unfold perpendicular
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (continuous_snd.inner
    (ev.comp (continuous_fst.prodMk (continuous_const (y := x))))) continuous_const

def project (p : Total a b) (w : V b) : V a :=
  ContinuousLinearMap.adjoint p.emb.toContinuousLinearMap w

lemma project_inner (p : Total a b) (w : V b) (v : V a) :
    ⟪project p w,v⟫ = ⟪w,p.emb v⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

lemma projectCont : Continuous (fun p : Total a b × V b => project p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp (f := fun p : Total a b × V b => (project p.1 p.2).ofLp)
  apply continuous_pi
  intro i
  have h : Continuous (fun p : Total a b × V b => ⟪p.2,p.1.emb (EuclideanSpace.single i (1 : ℝ))⟫) := (continuous_snd (X := Total a b) (Y := V b)).inner
    (ev.comp (continuous_fst.prodMk (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))))
  simp only [← project_inner, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial] at h
  exact h


def realPart (x : Vec a) : V a := WithLp.toLp 2 fun i => (x i).re
def imagPart (x : Vec a) : V a := WithLp.toLp 2 fun i => (x i).im
def complexOf (v w : V a) : Vec a := fun i => ⟨v i,w i⟩

lemma complex_ext {x y : Vec a} (hr : realPart x = realPart y)
    (hi : imagPart x = imagPart y) : x = y := by
  funext i
  exact Complex.ext (congrArg (fun v : V a => v i) hr) (congrArg (fun v : V a => v i) hi)

lemma re_smul (z : ℂ) (x : Vec a) :
    realPart (z • x) = z.re • realPart x - z.im • imagPart x := by
  ext i
  simp [realPart,imagPart,Complex.mul_re]

lemma im_smul (z : ℂ) (x : Vec a) :
    imagPart (z • x) = z.re • imagPart x + z.im • realPart x := by
  ext i
  simp [realPart,imagPart,Complex.mul_im]

def complexify (f : V a →ₗ[ℝ] V b) : Vec a →ₗ[ℂ] Vec b where
  toFun x := complexOf (f (realPart x)) (f (imagPart x))
  map_add' x y := by
    change complexOf (f (realPart x + realPart y)) (f (imagPart x + imagPart y)) = _
    rw [map_add,map_add]
    rfl
  map_smul' z x := by
    change complexOf (f (realPart (z • x))) (f (imagPart (z • x))) =
      z • complexOf (f (realPart x)) (f (imagPart x))
    rw [re_smul,im_smul,map_add,map_sub,map_smul,map_smul,map_smul,map_smul]
    apply complex_ext
    · rw [re_smul]; rfl
    · rw [im_smul]; rfl

lemma pairing_parts (x y : Vec a) :
    pairing x y =
      ⟨⟪realPart x,realPart y⟫ + ⟪imagPart x,imagPart y⟫,
       ⟪realPart x,imagPart y⟫ - ⟪imagPart x,realPart y⟫⟩ := by
  apply Complex.ext <;>
    simp [pairing,Complex.re_sum,Complex.im_sum,PiLp.inner_apply,realPart,imagPart,
      Finset.sum_add_distrib,mul_comm,sub_eq_add_neg]
  exact add_comm _ _

def push (p : Total a b) : Vec a →ₗ[ℂ] Vec b := complexify p.emb.toLinearMap
def pull (p : Total a b) : Vec b →ₗ[ℂ] Vec a :=
  complexify (ContinuousLinearMap.adjoint p.emb.toContinuousLinearMap).toLinearMap
def residual (p : Total a b) : Vec b →ₗ[ℂ] Vec b :=
  LinearMap.id - (push p).comp (pull p)

lemma pull_push (p : Total a b) (x : Vec a) : pull p (push p x) = x := by
  have h (u : V a) : project p (p.emb u) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [project_inner,p.emb.inner_map_map]
  exact complex_ext (h _) (h _)

lemma pair_push (p : Total a b) (x : Vec b) (y : Vec a) :
    pairing x (push p y) = pairing (pull p x) y := by
  rw [pairing_parts,pairing_parts]
  change (⟨⟪realPart x,p.emb (realPart y)⟫ + ⟪imagPart x,p.emb (imagPart y)⟫,
    ⟪realPart x,p.emb (imagPart y)⟫ - ⟪imagPart x,p.emb (realPart y)⟫⟩ : ℂ) =
    ⟨⟪project p (realPart x),realPart y⟫ + ⟪project p (imagPart x),imagPart y⟫,
    ⟪project p (realPart x),imagPart y⟫ - ⟪project p (imagPart x),realPart y⟫⟩
  simp only [project_inner]

lemma residual_apply (p : Total a b) (x : Vec b) :
    residual p x = x - push p (pull p x) := rfl

lemma pull_residual (p : Total a b) (x : Vec b) : pull p (residual p x) = 0 := by
  rw [residual_apply,map_sub,pull_push,sub_self]

lemma pair_sum (p : Total a b) (x y : Vec a) (v w : Vec b)
    (hv : pull p v = 0) (hw : pull p w = 0) :
    pairing (push p x + v) (push p y + w) = pairing x y + pairing v w := by
  have h (u : Vec b) (z : Vec a) (hu : pull p u = 0) : pairing u (push p z) = 0 := by
    rw [pair_push,hu]
    simp [pairing]
  have hr : pairing (push p x) w = 0 := by
    rw [← Charts.eu_pair,← inner_conj_symm,Charts.eu_pair,h w x hw,map_zero]
  have ha (x y z : Vec b) : pairing (x+y) z = pairing x z + pairing y z := by
    simp [pairing,add_mul,Finset.sum_add_distrib]
  have hb (x y z : Vec b) : pairing x (y+z) = pairing x y + pairing x z := by
    simp [pairing,mul_add,Finset.sum_add_distrib]
  rw [ha,hb,hb,hr,h v y hv,add_zero,zero_add,pair_push,pull_push]

lemma pair_split (p : Total a b) (x y : Vec b) :
    pairing (pull p x) (pull p y) + pairing (residual p x) (residual p y) = pairing x y := by
  rw [← pair_sum p _ _ _ _ (pull_residual p x) (pull_residual p y),
    residual_apply,residual_apply,add_sub_cancel,add_sub_cancel]

def shift (D : Doubled a b) : Vec b := complexOf D.val.1.vec D.val.2

lemma pull_shift (D : Doubled a b) : pull D.val.1 (shift D) = 0 := by
  have h (v : V b) (hv : ∀ x, ⟪v,D.val.1.emb x⟫ = 0) : project D.val.1 v = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [project_inner,hv,inner_zero_left]
  exact complex_ext (h _ D.val.1.perp) (h _ D.property)

lemma pair_blocks (x y : Vec (N*a)) :
    pairing x y = ∑ d : Fin N, pairing (fun i : Fin a => x (finProdFinEquiv (d,i)))
      (fun i => y (finProdFinEquiv (d,i))) := by
  unfold pairing
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin N × Fin a ≃ _), Fintype.sum_prod_type]

lemma sumRows (F : Frame ℂ a N) (x y : Vec a) :
    (∑ d : Fin (N+1), pairing (ThomRing.row F d.val x) (ThomRing.row F d.val y)) =
      pairing x y := by
  by_cases ha : a = 0
  · subst a
    simp [pairing]
  have hn : N ≤ (N+1)*a := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ (by omega))
  let G : Frame ℂ a ((N+1)*a) := extend (WithTop.coe_le_coe.mpr hn) F
  have h := finitePair G x y
  rw [pair_blocks] at h
  exact h

def rowMap (F : Frame ℂ a N) (d : ℕ) : Vec a →ₗ[ℂ] Vec a where
  toFun := ThomRing.row F d
  map_add' x y := by unfold ThomRing.row; rw [map_add]; rfl
  map_smul' z x := by unfold ThomRing.row; rw [map_smul]; rfl

def newRow (p : Total a b) (F : Frame ℂ a N) (d : ℕ) : Vec b →ₗ[ℂ] Vec b :=
  (push p).comp ((rowMap F d).comp (pull p)) + if d = 0 then residual p else 0

lemma newRow_apply (p : Total a b) (F : Frame ℂ a N) (d : ℕ) (x : Vec b) :
    newRow p F d x = push p (ThomRing.row F d (pull p x)) +
      if d = 0 then residual p x else 0 := by
  by_cases h : d = 0 <;> simp only [newRow,h,ite_true,ite_false] <;> rfl

def tall (p : Total a b) (F : Frame ℂ a N) : Vec b →ₗ[ℂ] Vec ((N+1)*b) where
  toFun x k := newRow p F (finProdFinEquiv.symm k).1.val x (finProdFinEquiv.symm k).2
  map_add' x y := by funext k; rw [map_add]; rfl
  map_smul' z x := by funext k; rw [map_smul]; rfl

lemma tall_apply (p : Total a b) (F : Frame ℂ a N) (x : Vec b) (d : Fin (N+1)) (i : Fin b) :
    tall p F x (finProdFinEquiv (d,i)) = newRow p F d.val x i := by
  simp only [tall,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

lemma tall_pair (p : Total a b) (F : Frame ℂ a N) (x y : Vec b) :
    pairing (tall p F x) (tall p F y) = pairing x y := by
  have h (d : ℕ) : pairing (newRow p F d x) (newRow p F d y) =
      pairing (ThomRing.row F d (pull p x)) (ThomRing.row F d (pull p y)) +
      if d = 0 then pairing (residual p x) (residual p y) else 0 := by
    rw [newRow_apply,newRow_apply]
    split
    · exact pair_sum _ _ _ _ _ (pull_residual _ _) (pull_residual _ _)
    · rw [add_zero,add_zero,add_zero,pair_push,pull_push]
  rw [pair_blocks]
  simp only [tall_apply,h,Finset.sum_add_distrib,sumRows]
  rw [Fin.sum_univ_succ]
  simpa using pair_split p x y

def frame (p : Total a b) (F : Frame ℂ a N) : Frame ℂ b ((N+1)*b) :=
  frameOfLinear (tall p F) (tall_pair p F)

open Charts Models
lemma row_frame (p : Total a b) (F : Frame ℂ a N) (d : ℕ) (x : Vec b) :
    ThomRing.row (frame p F) d x = newRow p F d x := by
  by_cases h : d < N+1
  · funext i
    let j := finProdFinEquiv (⟨d,h⟩,i)
    change zeroPad (tall p F x) j.val = _
    rw [zeroPad_fin]
    exact tall_apply p F x ⟨d,h⟩ i
  have hz : ThomRing.row F d (pull p x) = 0 := by
    funext i
    apply ThomRing.outside
    have ha := Nat.le_mul_of_pos_left d (show 0 < a from Nat.zero_lt_of_lt i.isLt)
    omega
  rw [newRow_apply,hz,map_zero,ite_eq_right (show d ≠ 0 by omega),zero_add]
  funext i
  apply ThomRing.outside
  rw [Nat.mul_comm (N+1)]
  exact (Nat.mul_le_mul_left b (le_of_not_gt h)).trans (Nat.le_add_left _ _)


variable {X : Type} [TopologicalSpace X]

lemma realCont : Continuous (realPart (a := a)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp
    (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))

lemma imagCont : Continuous (imagPart (a := a)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin a => ℝ)).comp
    (continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i))

lemma combineCont {f g : X → V a} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => complexOf (f x) (g x)) :=
  continuous_pi fun i => SpherePath.complexCont ((PiLp.continuous_apply 2 _ i).comp hf)
    ((PiLp.continuous_apply 2 _ i).comp hg)

lemma pushCont {f : X → Total a b} {x : X → Vec a} (hf : Continuous f) (hx : Continuous x) :
    Continuous (fun t => push (f t) (x t)) :=
  combineCont (ev.comp (hf.prodMk (realCont.comp hx))) (ev.comp (hf.prodMk (imagCont.comp hx)))

lemma pull_apply (p : Total a b) (x : Vec b) : pull p x =
    complexOf (project p (realPart x)) (project p (imagPart x)) := rfl

lemma pullCont {f : X → Total a b} {x : X → Vec b} (hf : Continuous f) (hx : Continuous x) :
    Continuous (fun t => pull (f t) (x t)) := by
  have hR := (projectCont (a := a) (b := b)).comp
    (f := fun t : X => (f t,realPart (x t))) (hf.prodMk (realCont.comp hx))
  have hI := (projectCont (a := a) (b := b)).comp
    (f := fun t : X => (f t,imagPart (x t))) (hf.prodMk (imagCont.comp hx))
  exact combineCont (f := fun t => project (f t) (realPart (x t)))
    (g := fun t => project (f t) (imagPart (x t))) hR hI

lemma rowCont {f : X → Total a b} {F : X → Frame ℂ a N} {x : X → Vec b}
    (hf : Continuous f) (hF : Continuous F) (hx : Continuous x) (d : ℕ) :
    Continuous (fun t => newRow (f t) (F t) d (x t)) := by
  simp only [newRow_apply]
  apply Continuous.add
  · apply pushCont hf
    exact continuous_pi fun i => (continuous_apply (i.val+a*d)).comp
      (Models.vector_cont.comp (hF.prodMk (pullCont hf hx)))
  · by_cases hd : d = 0
    · simp only [hd,ite_true,residual_apply]
      exact hx.sub (pushCont hf (pullCont hf hx))
    · simp only [ite_eq_right hd]
      exact continuous_const

lemma frameCont : Continuous (fun t : Total a b × Frame ℂ a N => frame t.1 t.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  let x : Vec b := Pi.single i 1
  by_cases hb : b = 0
  · exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hb)
  let j : Fin b := ⟨k % b,Nat.mod_lt _ (by omega)⟩
  have h := (continuous_apply j).comp
    (rowCont (continuous_fst (X := Total a b) (Y := Frame ℂ a N)) continuous_snd
      (continuous_const (y := x)) (k/b))
  change Continuous (fun t : Total a b × Frame ℂ a N => (frame t.1 t.2).eval x k)
  change Continuous (fun t : Total a b × Frame ℂ a N => newRow t.1 t.2 (k/b) x j) at h
  simp only [← row_frame,ThomRing.row,j,Nat.mod_add_div] at h
  exact h

def conjugate (p : Total a b) (g : isometryGroup ℂ a) : isometryGroup ℂ b := by
  let f := (push p).comp (g.val.toLinearMap.comp (pull p)) + residual p
  have hp (x y : Vec b) : pairing (f x) (f y) = pairing x y :=
    (pair_sum p (g.val (pull p x)) (g.val (pull p y)) _ _
      (pull_residual p x) (pull_residual p y)).trans (by
        rw [g.property,pair_split])
  have hi : Function.Injective f := by
    intro x y h
    funext i
    rw [← Charts.pairing_single x i,← Charts.pairing_single y i,← hp _ x,← hp _ y,h]
  exact ⟨LinearEquiv.ofInjectiveEndo f hi,hp⟩

lemma conjugate_apply (p : Total a b) (g : isometryGroup ℂ a) (x : Vec b) :
    (conjugate p g).val x = push p (g.val (pull p x)) + residual p x := rfl

lemma frame_right (p : Total a b) (F : Frame ℂ a N) (g : isometryGroup ℂ a) :
    right (frame p F) (conjugate p g) = frame p (right F g) := by
  have h (x : Vec b) (d : ℕ) :
      ThomRing.row (frame p F) d ((conjugate p g).val x) =
      ThomRing.row (frame p (right F g)) d x := by
    have hp : pull p ((conjugate p g).val x) = g.val (pull p x) := by
      rw [conjugate_apply,map_add,pull_push,pull_residual,add_zero]
    have hr : residual p ((conjugate p g).val x) = residual p x := by
      rw [residual_apply,hp,conjugate_apply,add_sub_cancel_left]
    rw [row_frame,row_frame,newRow_apply,newRow_apply,hp,hr]
    rfl
  apply Charts.columns_injective
  exact funext fun j => funext (ThomRing.rows_ext (a := right (frame p F) (conjugate p g))
    (b := frame p (right F g)) (fun x d i => congrFun (h x d) i) _)

def send (D : Doubled a b) (x : Vec a) : Vec b := push D.val.1 x + shift D

lemma send_conjugate (D : Doubled a b) (g : isometryGroup ℂ a) (x : Vec a) :
    (conjugate D.val.1 g).val (send D x) = send D (g.val x) := by
  unfold send
  rw [conjugate_apply,residual_apply,map_add,pull_push,pull_shift,add_zero,add_sub_cancel_left]

lemma evaluate_right (F : Frame ℂ a N) (g : isometryGroup ℂ a) (v : Vec a) :
    evaluate (F,g.val v) = evaluate (right F g,v) := by
  apply (Models.standard ℂ a N).ext
  · exact (Charts.span_right _ _).symm
  · rfl

lemma send_respects (D : Doubled a b) (F G : Frame ℂ a N) (x y : Vec a)
    (h : evaluate (F,x) = evaluate (G,y)) :
    evaluate (frame D.val.1 F,send D x) = evaluate (frame D.val.1 G,send D y) := by
  obtain ⟨g,rfl⟩ := Charts.same_span F G
    (congrArg JointTopology.Bundles.Grass.Tautological.base h)
  have hx : x = g.val y := F.inj (congrArg (fun z => z.vector.val) h)
  rw [← frame_right,hx,← send_conjugate]
  exact evaluate_right _ _ _

lemma extend_frame (B : Utower) (p : Total a b) (F : Frame ℂ a N) (h : N ≤ M) (x : Vec b) :
    B.rep (frame p F) x = B.rep (frame p (extend (WithTop.coe_le_coe.mpr h) F : Frame ℂ a M)) x := by
  apply ThomRing.same_rep
  apply ThomRing.rows_ext
  intro v d i
  exact congrFun (show ThomRing.row (frame p F) d v =
    ThomRing.row (frame p (extend (WithTop.coe_le_coe.mpr h) F : Frame ℂ a M)) d v by
      rw [row_frame,row_frame,newRow_apply,newRow_apply]
      rfl) i

lemma send_well_defined (B : Utower) (D : Doubled a b) {F : Frame ℂ a N} {G : Frame ℂ a M}
    {x y : Vec a} (h : B.rep F x = B.rep G y) :
    B.rep (frame D.val.1 F) (send D x) = B.rep (frame D.val.1 G) (send D y) := by
  rw [extend_frame B _ F (Nat.le_add_right N M),extend_frame B _ G (Nat.le_add_left M N)]
  exact congrArg (fun z => (B.U b).inc ((N+M+1)*b) (OnePoint.some z))
    (send_respects D _ _ x y (ThomRing.common B h))
lemma lift_exists (B : Utower) (D : Doubled a b) (x : B.level a) :
    ∃ y : B.level b, (x = B.pt a → y = B.pt b) ∧
      ∀ (N : ℕ) (F : Frame ℂ a N) (v : Vec a), x = B.rep F v →
        y = B.rep (frame D.val.1 F) (send D v) := by
  rcases ThomRing.level_cases B
    (fun r n => evaluationSurj (Models.standard ℂ r n) Charts.span_surjective) x with h|⟨N,F,v,rfl⟩
  · exact ⟨_,fun _ => rfl,fun _ G w e => (ThomRing.rep_ne B G w (e.symm.trans h)).elim⟩
  · exact ⟨_,fun e => (ThomRing.rep_ne B F v e).elim,fun _ _ _ e => send_well_defined B D e⟩

def lift (B : Utower) (D : OnePoint (Doubled a b)) (x : B.level a) : B.level b :=
  D.elim (B.pt b) fun E => (lift_exists B E x).choose

lemma lift_rep (B : Utower) (D : Doubled a b) (F : Frame ℂ a N) (v : Vec a) :
    lift B (OnePoint.some D) (B.rep F v) = B.rep (frame D.val.1 F) (send D v) :=
  (lift_exists B D (B.rep F v)).choose_spec.2 N F v rfl

lemma lift_based (B : Utower) (D : OnePoint (Doubled a b)) :
    lift B D (B.pt a) = B.pt b := by
  induction D using OnePoint.rec with
  | infty => rfl
  | coe D => exact (lift_exists B D (B.pt a)).choose_spec.1 rfl

open Topology Set
local instance : LocallyCompactSpace (Doubled a b) := closedPerp.locallyCompactSpace

lemma sendCont : Continuous (fun z : Doubled a b × Vec a => send z.1 z.2) := by
  have h := continuous_subtype_val.comp (continuous_fst (X := Doubled a b) (Y := Vec a))
  exact (pushCont h.fst continuous_snd).add
    (combineCont (closed_coords.continuous.snd.comp h.fst) h.snd)

lemma perpBound (p : Total a b) (x : V a) (w : V b)
    (h : ∀ u, ⟪w,p.emb u⟫ = 0) : ‖w‖ ≤ ‖p.emb x + w‖ := by
  rw [add_comm]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (p.emb x) (h x)
  nlinarith [norm_nonneg (w + p.emb x),sq_nonneg ‖p.emb x‖]

theorem properSend : IsProperMap (fun z : Doubled a b × Vec a => send z.1 z.2) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨sendCont,?_⟩
  intro S hS
  obtain ⟨R,hR⟩ := (hS.image realCont).isBounded.exists_norm_le
  obtain ⟨I,hI⟩ := (hS.image imagCont).isBounded.exists_norm_le
  have hp := compact_disk (a := a) (b := b) R
  have hd := (closedPerp (a := a) (b := b)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hp.prod (isCompact_closedBall (0 : V b) I))
  have hx := (hp.prod hS).image (pullCont continuous_fst continuous_snd)
  apply (hd.prod hx).of_isClosed_subset (hS.isClosed.preimage sendCont)
  rintro ⟨D,x⟩ h
  change send D x ∈ S at h
  have hr : ‖D.val.1.vec‖ ≤ R :=
    (perpBound _ (realPart x) _ D.val.1.perp).trans
      (hR _ (mem_image_of_mem realPart h))
  have hi : ‖D.val.2‖ ≤ I :=
    (perpBound _ (imagPart x) _ D.property).trans
      (hI _ (mem_image_of_mem imagPart h))
  refine ⟨⟨hr,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hi)⟩,
    (D.val.1,send D x),⟨hr,h⟩,?_⟩
  change pull D.val.1 (send D x) = x
  rw [send,map_add,pull_push,pull_shift,add_zero]

def rawMap (z : Doubled a b × Raw ℂ a N) : Raw ℂ b ((N+1)*b) :=
  (frame z.1.val.1 z.2.1, send z.1 z.2.2)

lemma rawProper : IsProperMap (@rawMap a b N) := by
  let : T2Space (Frame ℂ b ((N+1)*b)) := frameHausdorff
  let : CompactSpace (Frame ℂ a N) := frameCompact
  have hp : IsProperMap (fun z : Doubled a b × Raw ℂ a N => (z.1,z.2.2)) :=
    (isProperMap_id.prodMap isProperMap_snd_of_compactSpace)
  apply isProperMap_of_comp_of_t2 _ continuous_snd (properSend.comp hp)
  exact (frameCont.comp ((continuous_subtype_val.comp continuous_fst).fst.prodMk
    continuous_snd.fst)).prodMk (properSend.comp hp).continuous

lemma surj (r n : ℕ) : Function.Surjective (evaluate : Raw ℂ r n → Utotal r n) :=
  evaluationSurj (Models.standard ℂ r n) Charts.span_surjective

lemma finiteLift (B : Utower) (a b n : ℕ) :
    ∃ g : Doubled a b × Utotal a n → Utotal b ((n+1)*b), IsProperMap g ∧
      ∀ D (F : Frame ℂ a n) v, g (D,evaluate (F,v)) =
        evaluate (frame D.val.1 F,send D v) := by
  have hp (r m : ℕ) : IsProperMap (evaluate : Raw ℂ r m → Utotal r m) :=
    properEvaluation (Models.standard ℂ r m) (B.haus r m)
  obtain ⟨g,hg,eg⟩ := descendProper _
    ((isProperMap_id (X := Doubled a b)).prodMap (hp a n))
    ((Function.surjective_id (α := Doubled a b)).prodMap (surj a n))
    _ ((hp b ((n+1)*b)).comp rawProper) (by
      rintro ⟨D,F,v⟩ ⟨E,G,w⟩ h
      have e : D = E := congrArg Prod.fst h
      subst E
      exact send_respects D F G v w (congrArg Prod.snd h))
  exact ⟨g,hg,fun D F v => eg (D,F,v)⟩

open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma stageCont (B : Utower) (a b n : ℕ) :
    Continuous (fun p : OnePoint (Doubled a b) × OnePoint (Utotal a n) =>
      lift B p.1 ((B.U a).inc n p.2)) := by
  let : ∀ r m, T2Space (OnePoint (Utotal r m)) := B.haus
  let : ∀ r m, T2Space (Utotal r m) := fun _ _ =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : ∀ r m, LocallyCompactSpace (Utotal r m) := fun _ _ =>
    OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨g,hg,eg⟩ := finiteLift B a b n
  obtain ⟨e,hb,he⟩ := exteriorOfHausdorff (Doubled a b) (Utotal a n)
  have hc := OnePoint.continuous_map hg.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hg).2)
  let X := compactify (Doubled a b)
  let Y := compactify (Utotal a n)
  let : CompactSpace X := inferInstanceAs (CompactSpace (OnePoint (Doubled a b)))
  let : CompactSpace Y := inferInstanceAs (CompactSpace (OnePoint (Utotal a n)))
  let : T2Space X := inferInstanceAs (T2Space (OnePoint (Doubled a b)))
  let : T2Space Y := B.haus a n
  apply (((B.U b).emb ((n+1)*b)).continuous.comp
    (hc.comp (e.continuous.comp (smashFacts X Y).1))).congr
  rintro ⟨i,z⟩
  change (B.U b).inc _ (OnePoint.map g (e (pairClass (X := X) (Y := Y) i z))) =
    lift B i ((B.U a).inc n z)
  cases i using OnePoint.rec with
  | infty =>
    rw [show pairClass (X := X) (Y := Y) ∞ z = (smash X Y).point from
      Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩,hb,OnePoint.map_infty,B.basedInc]
    rfl
  | coe D =>
    cases z using OnePoint.rec with
    | infty =>
      rw [show pairClass (X := X) (Y := Y) (OnePoint.some D) ∞ = (smash X Y).point from
        Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩,hb,OnePoint.map_infty,B.basedInc,B.basedInc,lift_based]
    | coe z =>
      obtain ⟨⟨F,v⟩,rfl⟩ := surj a n z
      rw [he,OnePoint.map_some,eg]
      exact (lift_rep B D F v).symm

lemma liftCont (B : Utower) (a b : ℕ) :
    Continuous (fun p : OnePoint (Doubled a b) × B.level a => lift B p.1 p.2) := by
  let Y := OnePoint (Doubled a b)
  let X := fun n => OnePoint (Utotal a n)
  have h : Continuous (fun p : B.level a × Y => lift B p.2 p.1) := by
    apply (B.presentation a).quotient.continuous_lift_prod_left
    let e : ((Σ n, X n) × Y) ≃ₜ (Σ n, X n × Y) := Homeomorph.sigmaProdDistrib
    apply e.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sigma_iff.mpr fun n => (stageCont B a b n).comp continuous_swap
  exact h.comp continuous_swap

lemma push_comp (q : Total b c) (p : Total a b) (x : Vec a) :
    push (composeTotal q p) x = push q (push p x) := rfl

lemma pull_comp (q : Total b c) (p : Total a b) (x : Vec c) :
    pull (composeTotal q p) x = pull p (pull q x) := by
  have h (u : V c) : project (composeTotal q p) u = project p (project q u) := by
    apply ext_inner_right ℝ
    intro v
    rw [project_inner,project_inner,project_inner]
    rfl
  exact complex_ext (h _) (h _)

lemma send_comp (E : Doubled b c) (D : Doubled a b) (x : Vec a) :
    send (compD E D) x = send E (send D x) := by
  change push (composeTotal E.val.1 D.val.1) x + (shift E + push E.val.1 (shift D)) =
    push E.val.1 (push D.val.1 x + shift D) + shift E
  rw [push_comp,map_add]
  abel

lemma lift_comp (B : Utower) (E : Doubled b c) (D : Doubled a b) (x : B.level a) :
    lift B (OnePoint.some (compD E D)) x =
    lift B (OnePoint.some E) (lift B (OnePoint.some D) x) := by
  rcases ThomRing.level_cases B surj x with h|⟨n,F,v,rfl⟩
  · rw [h,lift_based,lift_based,lift_based]
  rw [lift_rep,lift_rep,lift_rep,send_comp]
  apply ThomRing.same_rep
  apply ThomRing.rows_ext
  intro y k i
  suffices ThomRing.row (frame (composeTotal E.val.1 D.val.1) F) k y =
      ThomRing.row (frame E.val.1 (frame D.val.1 F)) k y from congrFun this i
  simp only [row_frame,newRow_apply,pull_comp,push_comp,residual_apply]
  split <;> simp only [map_add,map_sub,map_zero] <;> abel

open ConvolutionSpec IndexGeometry.TOP05.Convolution
lemma complex_join (v : V a) (w : V a) (x : V b) (y : V b) :
    complexOf (joinV v x) (joinV w y) = Fin.append (complexOf v w) (complexOf x y) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact Complex.ext (congrArg (fun z : V a => z i) (fstJoin v x))
      (congrArg (fun z : V a => z i) (fstJoin w y))
  | right i =>
    rw [Fin.append_right]
    exact Complex.ext (congrArg (fun z : V b => z i) (sndJoin v x))
      (congrArg (fun z : V b => z i) (sndJoin w y))

lemma push_sum (p : Total a b) (q : Total c d) (x : Vec a) (y : Vec c) :
    push (sumTotal p q) (Fin.append x y) = Fin.append (push p x) (push q y) := by
  rw [← show complexOf (joinV (realPart x) (realPart y)) (joinV (imagPart x) (imagPart y)) =
    Fin.append x y from complex_join _ _ _ _]
  change complexOf ((sumTotal p q).emb (joinV _ _)) ((sumTotal p q).emb (joinV _ _)) = _
  rw [sum_emb,sum_emb,complex_join]
  rfl

lemma pull_sum (p : Total a b) (q : Total c d) (x : Vec b) (y : Vec d) :
    pull (sumTotal p q) (Fin.append x y) = Fin.append (pull p x) (pull q y) := by
  have h (u : V b) (v : V d) :
      project (sumTotal p q) (joinV u v) = joinV (project p u) (project q v) := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨s,t,rfl⟩ := decomp z
    rw [project_inner,sum_emb,innerJoin,innerJoin,project_inner,project_inner]
  rw [← show complexOf (joinV (realPart x) (realPart y)) (joinV (imagPart x) (imagPart y)) =
    Fin.append x y from complex_join _ _ _ _]
  change complexOf (project (sumTotal p q) (joinV _ _)) (project (sumTotal p q) (joinV _ _)) = _
  rw [h,h,complex_join]
  rfl

lemma app_add (u v : Vec a) (x y : Vec b) :
    Fin.append u x + Fin.append v y = Fin.append (u+v) (x+y) :=
  (map_add (appendEquiv (K := ℂ)) (u,x) (v,y)).symm

lemma app_sub (u v : Vec a) (x y : Vec b) :
    Fin.append u x - Fin.append v y = Fin.append (u-v) (x-y) :=
  (map_sub (appendEquiv (K := ℂ)) (u,x) (v,y)).symm

lemma send_sum (D : Doubled a b) (E : Doubled c d) (x : Vec a) (y : Vec c) :
    send (sumD D E) (Fin.append x y) = Fin.append (send D x) (send E y) := by
  have h : shift (sumD D E) = Fin.append (shift D) (shift E) :=
    complex_join D.val.1.vec D.val.2 E.val.1.vec E.val.2
  unfold send
  rw [h,← app_add]
  exact congrArg (· + Fin.append (shift D) (shift E)) (push_sum D.val.1 E.val.1 x y)

lemma frame_sum (p : Total a b) (q : Total c d) {L : ℕ} {F : Frame ℂ a N}
    {G : Frame ℂ c M} {H : Frame ℂ (a+c) L} (h : ThomRing.RowSum F G H) :
    ThomRing.RowSum (frame p F) (frame q G) (frame (sumTotal p q) H) := by
  intro x y k
  change ThomRing.row _ k (Fin.append x y) =
    Fin.append (ThomRing.row _ k x) (ThomRing.row _ k y)
  simp only [row_frame,newRow_apply,pull_sum,ThomRing.row_sum h,push_sum,residual_apply]
  split
  · rw [app_sub,app_add]
  · simp only [add_zero]

lemma lift_sum (B : Utower) (P : ∀ r s, ThomRing.Product B r s)
    (D : Doubled a b) (E : Doubled c d) (x : B.level a) (y : B.level c) :
    lift B (OnePoint.some (sumD D E)) ((P a c).mul x y) =
      (P b d).mul (lift B (OnePoint.some D) x) (lift B (OnePoint.some E) y) := by
  rcases ThomRing.level_cases B surj x with h|⟨n,F,v,rfl⟩
  · rw [h,ThomRing.Product.left,lift_based,lift_based,ThomRing.Product.left]
  rcases ThomRing.level_cases B surj y with h|⟨m,G,w,rfl⟩
  · rw [h,ThomRing.Product.right,lift_based,lift_based,ThomRing.Product.right]
  obtain ⟨_,_,h,e⟩ := (P a c).pair F G
  rw [e,lift_rep,lift_rep,lift_rep,send_sum,(P b d).rep (frame_sum _ _ h)]
  rfl

lemma lift_perm (B : Utower) (p : Total a b) (e : Fin a ≃ Fin b)
    (A : ThomRing.Action B e)
    (h : ∀ v : V a, sends (OnePoint.some p) v (WithLp.toLp 2 (v.ofLp ∘ e.symm)))
    (x : B.level a) : lift B (OnePoint.some (noImag p)) x = A.act x := by
  rcases ThomRing.level_cases B surj x with hx|⟨n,F,v,rfl⟩
  · rw [hx,lift_based,A.base]
  have he (u : V a) : p.vec + p.emb u = WithLp.toLp 2 (u.ofLp ∘ e.symm) := by
    obtain ⟨q,hq,hv⟩ := h u
    cases OnePoint.coe_injective hq
    exact hv
  have hz : p.vec = 0 := by
    simpa using he 0
  have hp (u : V a) : p.emb u = WithLp.toLp 2 (u.ofLp ∘ e.symm) := by
    rw [← he,hz,zero_add]
  have hu (w : Vec a) : push p w = w ∘ e.symm := by
    change complexOf (p.emb _) (p.emb _) = _
    rw [hp,hp]
    rfl
  have hv (w : Vec b) : push p (w ∘ e) = w := by
    rw [hu,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  have hr : ThomRing.Rename e F (frame p F) := by
    intro w k i
    have hw : pull p w = w ∘ e :=
      (congrArg (pull p) (hv w).symm).trans (pull_push _ _)
    change ThomRing.row (frame p F) k w (e i) = ThomRing.row F k (w ∘ e) i
    rw [row_frame,newRow_apply,residual_apply,hw,hv,sub_self,ite_self,add_zero,hu,
      Function.comp_apply,e.symm_apply_apply]
  have hs : shift (noImag p) = 0 := complex_ext hz rfl
  rw [lift_rep,A.rep hr,send,hs,add_zero]
  exact congrArg (B.rep (frame p F)) (hu v)

lemma lift_origin (B : Utower) (v w : V a) :
    lift B (OnePoint.some (complexOrigin v w)) (B.rep (ThomRing.first ℂ 0) 0) =
      B.rep (ThomRing.first ℂ a) (complexOf v w) := by
  have hs : send (complexOrigin v w) 0 = complexOf v w := by
    rw [send,map_zero,zero_add]; rfl
  rw [lift_rep,hs]
  apply ThomRing.same_rep
  apply ThomRing.rows_ext
  intro x k i
  suffices ThomRing.row (frame (Paired.origin a v) (ThomRing.first ℂ 0)) k x =
      ThomRing.row (ThomRing.first ℂ a) k x from congrFun this i
  rw [row_frame,newRow_apply,ThomRing.row_first,ThomRing.row_first,residual_apply]
  split
  · exact add_sub_cancel _ _
  · rw [map_zero,add_zero]

open ThomRing
open StructuredBordismSpec hiding first

/-- Retain the operations as parameters so their representative formulas remain
available after the symmetric ring axioms have been discharged. -/
theorem package (B : Utower) (P : ∀ r s, Product B r s)
    (A : ∀ {r s} (e : Fin r ≃ Fin s), Action B e)
    (u : ∀ r, BasedMap (compactify (Vec r)) (B.level r))
    (hu : ∀ r (v : Vec r), u r (OnePoint.some v) = B.rep (first ℂ r) v) :
    ∃ R : ThomRingSpec.Ring B, R.η = u ∧
      (∀ r s, R.mul r s = (P r s).mul) ∧
      (∀ {r s} (e : Fin r ≃ Fin s), R.act e = (A e).act) := by
  have casesB {r : ℕ} (x : B.level r) := ThomRing.level_cases B surj x
  refine ⟨{
    act := fun e => (A e).act
    mul := fun r s => (P r s).mul
    η := u
    cont := fun r s => (P r s).cont
    left := fun r s => (P r s).left
    right := fun r s => (P r s).right
    standard := fun r => ⟨_,first_eval,hu r⟩
    id := ?_
    comp := ?_
    natural := ?_
    assoc := ?_
    symm := ?_
    equivariant := ?_
    add := ?_
    one := ?_
    product := ?_ },rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro r x
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · rw [h,Action.base]
    exact (A _).rep (a := F) (b := F) (fun _ _ _ => rfl) v
  · intro r s t e f x
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · simp only [h,Action.base]
    obtain ⟨m,g,_,hg⟩ := finiteRename ℂ e n
    obtain ⟨l,k,_,hk⟩ := finiteRename ℂ f m
    rw [(A e).rep (hg F),(A f).rep (hk (g F))]
    apply (A (e.trans f)).rep
    intro w j i
    exact (hk (g F) w j (e i)).trans (hg F (w ∘ f) j i)
  · intro r s t l e f x y
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · simp only [h,Action.base,Product.left]
    rcases casesB y with h|⟨m,G,w,rfl⟩
    · simp only [h,Action.base,Product.right]
    obtain ⟨_,i,_,hi⟩ := finiteRename ℂ e n
    obtain ⟨_,j,_,hj⟩ := finiteRename ℂ f m
    obtain ⟨_,_,h₀,hx⟩ := (P r s).pair F G
    obtain ⟨_,_,h₁,hy⟩ := (P t l).pair (i F) (j G)
    rw [hx,(A e).rep (hi F),(A f).rep (hj G),hy]
    apply Action.on _ _ (row_natural h₀ h₁ (hi F) (hj G))
    simp [app_sum,Function.comp_assoc]
  · intro r s t x y z
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · simp only [h,Product.left,Action.base]
    rcases casesB y with h|⟨m,G,w,rfl⟩
    · simp only [h,Product.left,Product.right,Action.base]
    rcases casesB z with h|⟨l,H,u,rfl⟩
    · simp only [h,Product.right,Action.base]
    obtain ⟨_,K,hk,ek⟩ := (P r s).pair F G
    obtain ⟨_,L,hl,el⟩ := (P s t).pair G H
    obtain ⟨_,_,hi,ei⟩ := (P _ t).pair K H
    obtain ⟨_,_,hj,ej⟩ := (P r _).pair F L
    rw [ek,el,ei,ej]
    exact Action.on _ _ (row_assoc hk hl hi hj) (app_assoc v w u)
  · intro r s x y
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · simp only [h,Product.left,Product.right,Action.base]
    rcases casesB y with h|⟨m,G,w,rfl⟩
    · simp only [h,Product.left,Product.right,Action.base]
    obtain ⟨_,_,hi,ei⟩ := (P r s).pair F G
    obtain ⟨_,_,hj,ej⟩ := (P s r).pair G F
    rw [ei,ej]
    exact Action.on _ _ (row_flip hi hj) (app_flip v w)
  · intro r s e v
    simp only [hu,(A e).rep (first_rename ℂ e)]
  · intro r s v w
    simp only [hu,(P r s).rep (first_pair ℂ r s)]
  · intro r x
    rcases casesB x with h|⟨n,F,v,rfl⟩
    · simp only [h,Product.right,Action.base]
    obtain ⟨_,_,h,e⟩ := (P 0 r).pair (first ℂ 0) F
    rw [hu,e]
    exact Action.on _ _ (row_zero h) (app_zero v)
  · intro r s n m
    obtain ⟨L,i,h⟩ := placements ℂ r s n m
    refine ⟨L,i,?_⟩
    intro F G
    have j := blockFrame_spec i F G
    exact ⟨_,j,(P r s).rep (h F G _ j)⟩

theorem existsExtension : ∃ T : Thom, Nonempty (Extension T) := by
  obtain ⟨B,_⟩ := complexModelTheorem
  have hp (r m : ℕ) : IsProperMap (evaluate : Raw ℂ r m → Utotal r m) :=
    properEvaluation (Models.standard ℂ r m) (B.haus r m)
  let P (r s : ℕ) := (products B surj (uBlocks B) (placements ℂ r s)).some
  let A {r s : ℕ} (e : Fin r ≃ Fin s) := (actions B surj hp (standardRespects ℂ) e).some
  choose u hu using unitMaps B hp
  obtain ⟨R,hη,hm,ha⟩ := package B P A u hu
  choose δ hδ using complexStructure R
  obtain ⟨E,hE⟩ := interpolationTheorem B.level B.cg δ
  let T : Thom := ⟨B,R,δ,E,B.reduction,uBlocks B,compareShift R (uBlocks B)
    (hp 1 1),swapProof R,hE,hδ⟩
  refine ⟨T,⟨{
    lift := fun i => lift B i
    cont := liftCont B
    infinity := fun _ _ _ => rfl
    based := lift_based B
    comp := lift_comp B
    sum := ?_
    perm := ?_
    origin := ?_ }⟩⟩
  · intro a b c d D F x y
    dsimp only [T]
    rw [hm,hm]
    exact lift_sum B P D F x y
  · intro a b p e h x
    dsimp only [T]
    rw [ha]
    exact lift_perm B p e (A e) h x
  · intro a v w
    dsimp only [T]
    rw [hη,hu,hu]
    exact lift_origin B v w

end IndexGeometry.TOP05.IntegralBordism.Rows
