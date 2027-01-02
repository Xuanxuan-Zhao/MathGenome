import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernComplexification
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Chern

noncomputable section
namespace IndexGeometry.GEO12.ChernComplexification
open IndexGeometry.GEO12.Geometry TOP05 ChernForms Forget.Proof
open scoped TensorProduct _root_.Manifold ContDiff Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} (E : SmoothBundle M ℝ)

def split (x : M) : (ℂ ⊗[ℝ] E.fiber x) ≃ₗ[ℝ] E.fiber x × E.fiber x :=

  ((complexFrame E x x).restrictScalars ℝ).trans
    ((JointTopology.Characteristic.complexPartsEquiv E.rank).trans
      ((E.coord x x).symm.prodCongr (E.coord x x).symm))

lemma ofPair (x : M) (u v : E.fiber x) :
    (split E x).symm (u,v) = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := by
  apply (complexFrame E x x).injective
  change (complexFrame E x x) ((complexFrame E x x).symm
    (fun i => ⟨E.coord x x u i,E.coord x x v i⟩)) = _
  rw [LinearEquiv.apply_symm_apply,map_add]
  funext i
  simp [complexFrame_apply,Complex.real_smul,Complex.ext_iff]

lemma read (a x : M) (v : (complexBundle E).fiber x) (i : Fin E.rank) :
    (complexBundle E).coord a x v i = (E.coord a x (split E x v).1 i : ℂ) +
      Complex.I * (E.coord a x (split E x v).2 i : ℂ) := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (split E x).symm.surjective v
  rw [LinearEquiv.apply_symm_apply,ofPair]
  change complexFrame E a x _ i = _
  simp [complexFrame_apply,Complex.real_smul,mul_comm]

lemma rotate (x : M) (c : ℂ) (v : (complexBundle E).fiber x) :
    split E x (c • v) =
      (c.re • (split E x v).1 - c.im • (split E x v).2,
       c.im • (split E x v).1 + c.re • (split E x v).2) := by
  apply Prod.ext <;> apply (E.coord x x).injective <;> funext i
  · simpa using congrArg Complex.re ((read E x x (c • v) i).symm.trans
      (by rw [map_smul, Pi.smul_apply, smul_eq_mul, read E x x v i] : _ =
        c * ((E.coord x x (split E x v).1 i : ℂ) + Complex.I * (E.coord x x (split E x v).2 i : ℂ))))
  · simpa [add_comm] using congrArg Complex.im ((read E x x (c • v) i).symm.trans
      (by rw [map_smul, Pi.smul_apply, smul_eq_mul, read E x x v i] : _ =
        c * ((E.coord x x (split E x v).1 i : ℂ) + Complex.I * (E.coord x x (split E x v).2 i : ℂ))))

variable {E}
def reS (s : Sec (complexBundle E)) : Sec E := fun x => (split E x (s x)).1
def imS (s : Sec (complexBundle E)) : Sec E := fun x => (split E x (s x)).2

lemma smoothC {U : Set M} {f g : M → ℝ} (hf : ScalarOn M U f) (hg : ScalarOn M U g) :
    ScalarOn M U (fun y => (f y : ℂ) + Complex.I * (g y : ℂ)) :=
  (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hf).add
    (by simpa [Function.comp_def,Complex.real_smul,mul_comm] using! ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).contMDiff.comp_contMDiffOn hg))

lemma sections {U : Set M} {s : Sec (complexBundle E)} :
    (complexBundle E).SectionOn U s ↔ E.SectionOn U (reS s) ∧ E.SectionOn U (imS s) := by
  constructor
  · intro h
    constructor <;> intro a i
    · have t := Complex.reCLM.contMDiff.comp_contMDiffOn (h a i)
      simpa [Function.comp_def,read,reS,Complex.reCLM_apply] using! t
    · have t := Complex.imCLM.contMDiff.comp_contMDiffOn (h a i)
      simpa [Function.comp_def,read,imS,Complex.imCLM_apply] using! t
  · rintro ⟨h,k⟩ a i
    simp_rw [read]
    exact smoothC (h a i) (k a i)

lemma derivative {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    {f : M → ℂ} (hf : ScalarOn M U f) (L : ℂ →L[ℝ] ℝ) (v : Tangent M x) :
    d (L ∘ f) x v = L (mfderiv M.model 𝓘(ℝ,ℂ) f x v) := by
  unfold d
  rw [mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiable (by simp) _)
    ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,L.fderiv]
  rfl

lemma realRule (D : E.Connection) {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    {s t : Sec E} (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    {f g : M → ℝ} (hf : ScalarOn M U f) (hg : ScalarOn M U g) (v : Tangent M x) :
    covD D (fun y => f y • s y + g y • t y) x v =
      d f x v • s x + f x • covD D s x v + (d g x v • t x + g x • covD D t x v) := by
  have sm {r : M → ℝ} {u : Sec E} (hr : ScalarOn M U r) (hu : E.SectionOn U u) :
      E.SectionOn U (fun y => r y • u y) := by
    intro a i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact (hr.mono Set.inter_subset_left).mul (hu a i)
  unfold covD
  rw [D.add U ho _ _ (sm hf hs) (sm hg ht) x hx,LinearMap.add_apply,
    D.leibniz U ho f s hf hs x hx, D.leibniz U ho g t hg ht x hx]
  rfl

def liftD (D : E.Connection) (s : Sec (complexBundle E)) (x : M) :
    Tangent M x →ₗ[ℝ] (ℂ ⊗[ℝ] E.fiber x) :=
  (split E x).symm.toLinearMap.comp ((D.D (reS s) x).prod (D.D (imS s) x))

lemma partsD (D : E.Connection) (s : Sec (complexBundle E)) (x : M) (v : Tangent M x) :
    split E x (liftD D s x v) = (covD D (reS s) x v,covD D (imS s) x v) :=
  (split E x).apply_symm_apply _

def conn (D : E.Connection) : (complexBundle E).Connection where
  D := liftD D
  smooth U ho s X hs hX := by
    obtain ⟨hr,hi⟩ := sections.mp hs
    apply sections.mpr
    change E.SectionOn U (fun x => (split E x (liftD D s x (X x))).1) ∧
      E.SectionOn U (fun x => (split E x (liftD D s x (X x))).2)
    simp only [partsD]
    exact ⟨D.smooth U ho _ X hr hX,D.smooth U ho _ X hi hX⟩
  locality U ho s t hs ht h x hx := by
    unfold liftD
    rw [D.locality U ho _ _ (sections.mp hs).1 (sections.mp ht).1
          (fun y hy => by simp only [reS,h y hy]) x hx,
        D.locality U ho _ _ (sections.mp hs).2 (sections.mp ht).2
          (fun y hy => by simp only [imS,h y hy]) x hx]
  add U ho s t hs ht x hx := by
    apply LinearMap.ext
    intro v
    change liftD D _ x v = liftD D s x v + liftD D t x v
    apply (split E x).injective
    rw [map_add,partsD,partsD,partsD]
    have r : reS (E := E) (fun y => s y + t y) = fun y => reS s y + reS t y := by
      funext y; unfold reS; rw [map_add]; rfl
    have i : imS (E := E) (fun y => s y + t y) = fun y => imS s y + imS t y := by
      funext y; unfold imS; rw [map_add]; rfl
    unfold covD
    rw [r,i,D.add U ho _ _ (sections.mp hs).1 (sections.mp ht).1 x hx,
      D.add U ho _ _ (sections.mp hs).2 (sections.mp ht).2 x hx]
    rfl
  leibniz U ho f s hf hs x hx v := by
    let a := Complex.reCLM ∘ f
    let b := Complex.imCLM ∘ f
    have ha : ScalarOn M U a := Complex.reCLM.contMDiff.comp_contMDiffOn hf
    have hb : ScalarOn M U b := Complex.imCLM.contMDiff.comp_contMDiffOn hf
    have r : reS (E := E) (fun y => f y • s y) =
        fun y => a y • reS s y + (-b) y • imS s y := by
      funext y
      simp [a,b,reS,imS,rotate,sub_eq_add_neg]
    have i : imS (E := E) (fun y => f y • s y) =
        fun y => b y • reS s y + a y • imS s y := by
      funext y
      simp [a,b,reS,imS,rotate]
    have dn : d (-b) x v = -d b x v := by unfold d; rw [mfderiv_neg]; rfl
    change liftD D _ x v = (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x v)) • s x +
      f x • (show (complexBundle E).fiber x from liftD D s x v)
    apply (split E x).injective
    rw [map_add,rotate,rotate,partsD,partsD,r,i,
      realRule D ho hx (g := -b) (sections.mp hs).1 (sections.mp hs).2 ha (ContMDiffOn.neg hb),
      realRule D ho hx (sections.mp hs).1 (sections.mp hs).2 hb ha,dn]
    dsimp only [a,b]
    rw [derivative ho hx hf,derivative ho hx hf]
    apply Prod.ext <;> simp [reS,imS,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

def form (h : E.Metric) (x : M) (u v : (complexBundle E).fiber x) : ℂ :=
  let a := split E x u
  let b := split E x v
  ((h.h x a.1 b.1 + h.h x a.2 b.2 : ℝ) : ℂ) +
    Complex.I * ((h.h x a.2 b.1 - h.h x a.1 b.2 : ℝ) : ℂ)

lemma symH (h : E.Metric) (x : M) (u v : E.fiber x) :
    h.h x u v = h.h x v u := h.hermitian x v u

lemma zeroH (h : E.Metric) (x : M) (u : E.fiber x) : h.h x 0 u = 0 := by
  simpa using h.linear x 0 u u

lemma nonnegH (h : E.Metric) (x : M) (u : E.fiber x) : 0 ≤ h.h x u u := by
  by_cases e : u = 0
  · rw [e,zeroH]
  · exact le_of_lt (show 0 < h.h x u u from h.positive x u e)

def metric (h : E.Metric) : (complexBundle E).Metric where
  h := form h
  add x u v w := by
    apply Complex.ext <;> simp [form,map_add,h.add] <;> ring
  linear x c u v := by
    have sub (a b w : E.fiber x) : h.h x (a-b) w = h.h x a w - h.h x b w := by
      rw [← sub_add_cancel a b, h.add, add_sub_cancel_right, add_sub_cancel_right]
    apply Complex.ext <;> simp [form,rotate,sub,h.add,h.linear] <;> ring
  hermitian x u v := by
    apply Complex.ext <;> simp [form,symH h]
  positive x v hv := by
    change 0 < (form h x v v).re
    simp only [form,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,
      neg_zero,add_zero]
    by_cases e : (split E x v).1 = 0
    · have ne : (split E x v).2 ≠ 0 := by
        intro he
        apply hv
        apply (split E x).injective
        rw [map_zero]
        exact Prod.ext e he
      exact add_pos_of_nonneg_of_pos (nonnegH h x _) (h.positive x _ ne)
    · exact add_pos_of_pos_of_nonneg (h.positive x _ e) (nonnegH h x _)
  smooth U ho s t hs ht := by
    obtain ⟨sr,si⟩ := sections.mp hs
    obtain ⟨tr,ti⟩ := sections.mp ht
    exact smoothC (ContMDiffOn.add (h.smooth U ho _ _ sr tr) (h.smooth U ho _ _ si ti))
      (ContMDiffOn.sub (h.smooth U ho _ _ si tr) (h.smooth U ho _ _ sr ti))

def pairFun (h : E.Metric) (s t : E.Section) (x : M) := h.h x (s.val x) (t.val x)

lemma compatible {D : E.Connection} {h : E.Metric} (hc : Integration.Compatible D h) :
    Integration.Compatible (conn D) (metric h) := by
  intro s t L x v
  let a : E.Section := ⟨_,(sections.mp s.property).1⟩
  let b : E.Section := ⟨_,(sections.mp s.property).2⟩
  let c : E.Section := ⟨_,(sections.mp t.property).1⟩
  let e : E.Section := ⟨_,(sections.mp t.property).2⟩
  let F := fun y => (metric h).h y (s.val y) (t.val y)
  have hf : ScalarOn M Set.univ F := (metric h).smooth _ isOpen_univ _ _ s.property t.property
  have md (p q : E.Section) : MDifferentiableAt M.model 𝓘(ℝ,ℝ) (pairFun h p q) x :=
    ((h.smooth _ isOpen_univ _ _ p.property q.property).contMDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ x))).mdifferentiableAt (by simp)
  have dp (p q : E.Section) : d (pairFun h p q) x v =
      h.h x (covD D p.val x v) (q.val x) + h.h x (p.val x) (covD D q.val x v) :=
    hc p q (ContinuousLinearMap.id ℝ ℝ) x v
  have der := derivative isOpen_univ (Set.mem_univ x) hf
  change d (L ∘ F) x v = L (form h x (liftD D s.val x v) (t.val x)) +
    L (form h x (s.val x) (liftD D t.val x v))
  rw [der,← map_add]
  apply congrArg L
  have fr : Complex.reCLM ∘ F = pairFun h a c + pairFun h b e := by
    funext y
    simp [F,metric,form,pairFun,a,b,c,e,reS,imS]
  have fi : Complex.imCLM ∘ F = pairFun h b c - pairFun h a e := by
    funext y
    simp [F,metric,form,pairFun,a,b,c,e,reS,imS]
  apply Complex.ext
  · change Complex.reCLM _ = _
    have da : d (pairFun h a c + pairFun h b e) x v =
        d (pairFun h a c) x v + d (pairFun h b e) x v := by
      unfold d; rw [mfderiv_add (md a c) (md b e)]; rfl
    rw [← der,fr,da,dp,dp]
    simp [form,partsD,a,b,c,e,reS,imS]
    ring
  · change Complex.imCLM _ = _
    have da : d (pairFun h b c - pairFun h a e) x v =
        d (pairFun h b c) x v - d (pairFun h a e) x v := by
      unfold d; rw [mfderiv_sub (md b c) (md a e)]; rfl
    rw [← der,fi,da,dp,dp]
    simp [form,partsD,a,b,c,e,reS,imS]
    ring

def realSec (s : Sec E) : Sec (complexBundle E) :=
  fun x => (split E x).symm (s x,0)

lemma nablaReal (D : E.Connection) (X : TangentField M) (s : Sec E) :
    bundleNabla (conn D) X (realSec s) = realSec (bundleNabla D X s) := by
  have hz : E.SectionOn Set.univ (fun _ => 0) := by
    intro a i
    simp only [map_zero,Pi.zero_apply]
    exact contMDiffOn_const
  funext x
  have z := D.add _ isOpen_univ _ _ hz hz x (Set.mem_univ _)
  simp only [zero_add] at z
  have e : D.D (fun _ => 0) x = 0 := by simpa using z.symm
  apply (split E x).injective
  change split E x (liftD D (realSec s) x (X x)) =
    split E x ((split E x).symm (_,0))
  rw [partsD,LinearEquiv.apply_symm_apply]
  have r : reS (realSec s) = s := by funext y; simp [realSec,reS]
  have i : imS (realSec s) = fun _ => 0 := by funext y; simp [realSec,imS]
  rw [r,i]
  unfold covD
  rw [e]
  rfl

lemma curveReal (D : E.Connection) (X Y : TangentField M) (s : Sec E) :
    bundleCurvature (conn D) X Y (realSec s) = realSec (bundleCurvature D X Y s) := by
  unfold bundleCurvature
  simp only [nablaReal]
  funext x
  unfold realSec
  apply (split E x).injective
  rw [map_sub,map_sub]
  simp

lemma matrices (D : E.Connection) :
    Characteristic.bundleMatrix (conn D) = Characteristic.bundleMatrix D := by
  funext x u v
  apply Matrix.ext
  intro i j
  let s : Sec E := fun y => (E.coord x y).symm (Pi.single j 1)
  have e : (fun y => ((complexBundle E).coord x y).symm (Pi.single j 1)) = realSec s := by
    funext y
    apply ((complexBundle E).coord x y).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    rw [read]
    by_cases hj : k = j <;> simp [realSec,s,hj]
  unfold Characteristic.bundleMatrix
  simp only [Matrix.of_apply,e,curveReal,read,realSec,LinearEquiv.apply_symm_apply,map_zero,
    Pi.zero_apply]
  simp [s]

open JointTopology TOP05.PlaneBundle
variable {K : Type} [RCLike K] {B : SmoothBundle M K} {V : PlaneBundle K M}

def idF (u : Forget.Underlying B V) (x : M) :
    B.fiber x ≃ₗ[K] (fixed u).E x := frame u.charts x

lemma readF (u : Forget.Underlying B V) (a x : M) (hx : x ∈ B.patch a) (v : B.fiber x) :
    (chart (fixed u) a ⟨x,idF u x v⟩).2 = u.charts.model (B.coord a x v) :=
  readFrame u.charts a x hx v

lemma rankF (u : Forget.Underlying B V) : (fixed u).rank = B.rank := by
  have e := u.charts.model.finrank_eq.symm
  simpa [Forget.Vec,Module.finrank_pi] using! e

lemma chartContinuous {K' : Type} [RCLike K'] (A : VBundle K M) (B' : VBundle K' M)
    (f : ∀ x, A.E x → B'.E x) (l : A.F → B'.F) (hl : Continuous l)
    (h : ∀ a, ∀ᶠ x in 𝓝 a, ∀ v, (chart B' a ⟨x,f x v⟩).2 = l (chart A a ⟨x,v⟩).2) :
    Continuous (fun z : A.Total => (⟨z.1,f z.1 z.2⟩ : B'.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : ContinuousAt (fun w : A.Total => w.1) z :=
    (FiberBundle.continuous_proj _ _).continuousAt
  have ht := ((FiberBundle.continuousAt_totalSpace A.F (id : A.Total → A.Total)).mp
    (continuousAt_id (x := z))).2
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hp,(hl.continuousAt.comp ht).congr_of_eventuallyEq ?_⟩
  filter_upwards [hp (h z.1)] with w hw
  exact hw w.2

variable {R : PlaneBundle ℝ M} {C : PlaneBundle ℂ M}
  (u : Forget.Underlying E R) (w : Forget.Underlying (complexBundle E) C)

def fiberParts (x : M) : (fixed w).E x ≃+ ((fixed u).sum (fixed u)).E x :=
  ((idF w x).symm.toAddEquiv.trans (split E x).toAddEquiv).trans
    ((idF u x).prodCongr (idF u x)).toAddEquiv

def modelParts : (fixed w).F ≃ₜ ((fixed u).sum (fixed u)).F :=
  w.charts.model.toContinuousLinearEquiv.symm.toHomeomorph.trans
    ((JointTopology.Characteristic.complexPartsEquiv E.rank).toContinuousLinearEquiv.toHomeomorph.trans
      (u.charts.model.prodCongr u.charts.model).toContinuousLinearEquiv.toHomeomorph)

lemma inChart (a x : M) (hx : x ∈ E.patch a) (v : (fixed w).E x) :
    (chart ((fixed u).sum (fixed u)) a ⟨x,fiberParts u w x v⟩).2 =
      modelParts u w (chart (fixed w) a ⟨x,v⟩).2 := by
  obtain ⟨v,rfl⟩ := (idF w x).surjective v
  rw [readF w a x hx]
  change ((chart (fixed u) a ⟨x,idF u x (split E x ((idF w x).symm (idF w x v))).1⟩).2,
          (chart (fixed u) a ⟨x,idF u x (split E x ((idF w x).symm (idF w x v))).2⟩).2) =
    (u.charts.model (fun i => (w.charts.model.symm (w.charts.model
      ((complexBundle E).coord a x v)) i).re),u.charts.model (fun i =>
        (w.charts.model.symm (w.charts.model ((complexBundle E).coord a x v)) i).im))
  rw [LinearEquiv.symm_apply_apply,readF u a x hx,readF u a x hx,LinearEquiv.symm_apply_apply]
  simp [read]

lemma action (x : M) (c : ℂ) (v : (fixed w).E x) :
    let z := fiberParts u w x v
    fiberParts u w x (c • v) = (c.re • z.1 - c.im • z.2,c.im • z.1 + c.re • z.2) := by
  change (idF u x (split E x ((idF w x).symm (c • v))).1,
    idF u x (split E x ((idF w x).symm (c • v))).2) = _
  rw [map_smul,rotate]
  simp only [map_sub,map_smul,map_add]
  rfl

lemma forward :
    Continuous (fun z : (fixed w).Total =>
      (⟨z.1,fiberParts u w z.1 z.2⟩ : ((fixed u).sum (fixed u)).Total)) := by
  apply chartContinuous (fixed w) ((fixed u).sum (fixed u)) (fun x => fiberParts u w x)
    _ (modelParts u w).continuous
  intro a
  filter_upwards [(E.opened a).mem_nhds (E.covers a)] with x hx
  exact inChart u w a x hx

lemma backward :
    Continuous (fun z : ((fixed u).sum (fixed u)).Total =>
      (⟨z.1,(fiberParts u w z.1).symm z.2⟩ : (fixed w).Total)) := by
  apply chartContinuous ((fixed u).sum (fixed u)) (fixed w) (fun x => (fiberParts u w x).symm)
    _ (modelParts u w).symm.continuous
  intro a
  filter_upwards [(E.opened a).mem_nhds (E.covers a)] with x hx
  intro v
  apply (modelParts u w).injective
  rw [Homeomorph.apply_symm_apply,← inChart u w a x hx,AddEquiv.apply_symm_apply]

def compareIso (T : JointTopology.Characteristic.Complexification (fixed u)) :
    (fixed w).Iso T.W where
  equiv x := {
    toAddEquiv := (fiberParts u w x).trans (T.parts.equiv x).symm.toAddEquiv
    map_smul' := by
      intro c v
      apply (T.parts.equiv x).injective
      change T.parts.equiv x ((T.parts.equiv x).symm (fiberParts u w x (c • v))) =
        T.parts.equiv x (c • (show T.W.E x from (T.parts.equiv x).symm (fiberParts u w x v)))
      rw [LinearEquiv.apply_symm_apply,action,T.action,LinearEquiv.apply_symm_apply] }
  continuous := T.parts.continuous_inv.comp (forward u w)
  continuous_inv := (backward u w).comp T.parts.continuous

theorem extension : extensionType := by
  intro M E
  refine ⟨complexBundle E,⟨fun x => (split E x).toAddEquiv,fun _ => rfl,
    Equiv.refl _,read E⟩,?_,?_⟩
  · intro D h hc
    refine ⟨conn D,metric h,compatible hc,partsD D,fun _ _ _ => rfl,?_⟩
    intro k
    unfold Characteristic.chern
    rw [matrices]
  · intro V u T
    obtain ⟨C,⟨w⟩⟩ := existsUnderlying (complexBundle E)
    refine ⟨C,w,⟨compareIso u w T⟩,?_⟩
    intro μ k
    have hr : (fixed w).rank = T.W.rank := by
      rw [rankF,T.rank,rankF]
      rfl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,iso⟩ := TOP05.Chern.integral
    exact iso μ _ _ hr (compareIso u w T) k

end IndexGeometry.GEO12.ChernComplexification
