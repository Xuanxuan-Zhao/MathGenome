import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentExternal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismTransgression
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismConvergence
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
namespace Transgression
open Prisms CategoryTheory
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n m p q : ℕ}
/- To compare the two axes, use the prism complex of the standard simplex
as an acyclic model. The loop out to a point and back visits the point at
midtime. Thus substitution through midtime respects composition of faces
even though the selected vertex need not be preserved by a face. -/
def mid : I := ⟨1/2,by constructor <;> norm_num⟩
def tent : C(I,I) where
  toFun t := ⟨min (2*t.val) (2*(1-t.val)),by
    have := t.property.1
    have := t.property.2
    constructor
    · exact le_min (by linarith [t.property.1]) (by linarith)
    · exact min_le_iff.mpr (or_iff_not_imp_left.mpr (by intro h; linarith))⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

abbrev base (n : ℕ) : Δ n := .single 0
abbrev Model (n : ℕ) := Co (base n)

def loopAt (n : ℕ) : C(Δ n × I, Δ n) :=
  ⟨fun z => stretch n (tent z.2,z.1),by fun_prop⟩
lemma lzero (x : Δ n) : loopAt n (x,0) = base n := by
  have h : tent 0 = 0 := by ext; norm_num [tent]
  change stretch n (tent 0,x) = _
  simp [h,stretch,base]
lemma lone (x : Δ n) : loopAt n (x,1) = base n := by
  have h : tent 1 = 0 := by ext; norm_num [tent]
  change stretch n (tent 1,x) = _
  simp [h,stretch,base]
lemma lmid (x : Δ n) : loopAt n (x,mid) = x := by
  have h : tent mid = 1 := by ext; norm_num [tent,mid]
  change stretch n (tent mid,x) = _
  simp [h,stretch]

variable {B : Type} [TopologicalSpace B] {b : B}
structure FamilyAt (b : B) (n : ℕ) where
  run : C(Δ n × I,B)
  z : ∀ x, run (x,0) = b
  o : ∀ x, run (x,1) = b

def FamilyAt.pre (g : FamilyAt b n) (f : C(Δ m, Δ n)) : FamilyAt b m :=
  ⟨⟨fun z => g.run (f z.1,z.2),by fun_prop⟩,fun _ => g.z _,fun _ => g.o _⟩

def liftCell (g : FamilyAt b n) (u : Cell (base n) p q) : Cell b p q where
  eval := ⟨fun z => g.run (u.eval (z.1,z.2.1,mid),z.2.2), by fun_prop⟩
  start _ _ := g.z _
  finish _ _ _ := (g.o _).trans (g.o _).symm

def restrictCo (g : FamilyAt b n) : Co b →ₗ[k] Model n where
  toFun a p q u := a p q (liftCell g u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictD (g : FamilyAt b n) (a : Co b) :
    D _ (restrictCo g a) = restrictCo g (D _ a) := by
  funext p q u
  change dh _ _ _ _ + dv _ _ _ _ = dh a p q (liftCell g u) + dv a p q (liftCell g u)
  cases p <;> cases q <;> rfl

def model (n : ℕ) : FamilyAt (base n) n := ⟨loopAt n,lzero,lone⟩
def res (i : Fin (n+2)) := restrictCo ((model (n+1)).pre (face i))

lemma restrict_pre (g : FamilyAt b (n+1)) (i : Fin (n+2)) (a : Co b) :
    res i (restrictCo g a) = restrictCo (g.pre (face i)) a := by
  funext p q u
  apply congrArg (a p q)
  apply Cell.ext
  intro x y t
  exact congrArg (fun z => g.run (z,t)) (lmid (face i (u.eval (x,y,mid))))

def hor (g : FamilyAt b n) : Cell b n 0 where
  eval := ⟨fun z => g.run (z.1,z.2.2), by fun_prop⟩
  start _ _ := g.z _
  finish _ _ _ := rfl
def ver (g : FamilyAt b n) : Cell b 0 n where
  eval := ⟨fun z => g.run z.2, by fun_prop⟩
  start _ _ := g.z _
  finish _ _ _ := (g.o _).trans (g.o _).symm

def axes (n : ℕ) : Model n →ₗ[k] k where
  toFun a := a n 0 (hor (model n)) + a 0 n (ver (model n))
  map_add' _ _ := add_add_add_comm _ _ _ _
  map_smul' c _ := (smul_add c _ _).symm

lemma axes_res (g : FamilyAt b n) (a : Co b) :
    axes n (restrictCo g a) = a n 0 (hor g) + a 0 n (ver g) := by
  refine congrArg₂ (fun x y : k => x + y) ?_ ?_
  · apply congrArg (a n 0)
    exact Cell.ext fun x _ t => congrArg (fun z => g.run (z,t)) (lmid x)
  · apply congrArg (a 0 n)
    exact Cell.ext fun _ y t => congrArg (fun z => g.run (z,t)) (lmid y)

def supported (n : ℕ) : Submodule k (Model n) where
  carrier := pieces (base n) false 0 n
  zero_mem' := AddSubgroup.zero_mem _
  add_mem' := AddSubgroup.add_mem _
  smul_mem' := by
    intro c x hx
    rcases (show ∀ c : k, c = 0 ∨ c = 1 by decide) c with rfl|rfl
    · rw [zero_smul]; exact AddSubgroup.zero_mem _
    · rwa [one_smul]

lemma factor (l : Model n →ₗ[k] k)
    (h : ∀ x ∈ supported n, D _ x = 0 → l x = 0) :
    ∃ H : Model n →ₗ[k] k, ∀ x ∈ supported n, H (D _ x) = l x := by
  let d := ((D (base n)).toZModLinearMap 2).comp (supported n).subtype
  let a := l.comp (supported n).subtype
  have e : LinearMap.ker d ≤ LinearMap.ker a := fun x hx => h _ x.property hx
  let r := ((LinearMap.ker d).liftQ a e).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨H,hH⟩ := r.exists_extend
  refine ⟨H,fun x hx => ?_⟩
  let u : supported n := ⟨x,hx⟩
  have t := LinearMap.congr_fun hH (d.rangeRestrict u)
  change H (D _ x) = ((LinearMap.ker d).liftQ a e)
    (d.quotKerEquivRange.symm ⟨d u, _⟩) at t
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at t
  exact t

def faces (l : Model n →ₗ[k] k) : Model (n+1) →ₗ[k] k :=
  ∑ i : Fin (n+2), l.comp (res i)

lemma faces_val (l : Model n →ₗ[k] k) (x : Model (n+1)) :
    faces l x = ∑ i, l (res i x) := by simp [faces,LinearMap.sum_apply]

lemma faces_faces (l : Model n →ₗ[k] k) (x : Model (n+2)) : faces (faces l) x = 0 := by
  simp only [faces_val]
  apply faces_sum
  intro i j h
  apply congrArg l
  change res i (restrictCo ((model (n+2)).pre (face j.succ)) x) = res j (restrictCo ((model (n+2)).pre (face i.castSucc)) x)
  rw [restrict_pre,restrict_pre]
  refine congrArg (fun g => restrictCo g x) ?_
  have extF : ∀ g f : FamilyAt (base (n+2)) n, g.run = f.run → g = f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e; cases e; rfl
  apply extF
  apply ContinuousMap.ext
  rintro ⟨a,t⟩
  exact congrArg (fun z => loopAt _ (z,t)) (face_face h a)

lemma axes_D (x : Model (n+1)) :
    axes (n+1) (D _ x) = faces (axes n) x := by
  rw [faces_val]
  simp only [res,axes_res,Finset.sum_add_distrib]
  change (dh x _ _ _ + dv x _ _ _) + (dh x _ _ _ + dv x _ _ _) = _
  simp only [dv,dh,add_zero,zero_add]
  rfl

/-- Dual acyclic models induction. The preceding functional l agrees with
the axis sum on cycles and its alternating face sum vanishes. Thus axes + l
factors through D. The face sum of this factor gives the next l, since
every positive-degree cycle on the simplex is a boundary. -/
lemma comparison (n : ℕ) :
    ∃ H : Model n →ₗ[k] k, ∀ x ∈ supported (n+1), D _ x = 0 →
      faces H x = axes (n+1) x := by
  have step : ∃ l : Model n →ₗ[k] k, (∀ x ∈ supported n, D _ x = 0 → l x = axes n x) ∧
      ∀ y : Model (n+1), faces l y = 0 := by
    cases n with
    | zero =>
      refine ⟨0,fun x _ _ => ?_,fun y => by simp [faces_val]⟩
      have e : hor (model 0) = ver (model 0) :=
        Cell.ext fun x y t => congrArg (fun z => loopAt 0 (z,t)) (Subsingleton.elim x y)
      change 0 = x 0 0 (hor _) + x 0 0 (ver _)
      rw [e,cancel]
    | succ n =>
      obtain ⟨l,h⟩ := comparison n
      exact ⟨faces l,h,faces_faces l⟩
  obtain ⟨l,hl,hf⟩ := step
  obtain ⟨H,hH⟩ := factor (axes n + l) (fun x hx e => by
    rw [LinearMap.add_apply,hl x hx e,cancel])
  refine ⟨H,?_⟩
  intro x hx he
  obtain ⟨u,hu,eu⟩ := acyclic (base (n+1)) (↑(n+1 : ℕ)) (by omega) x hx he
  change u ∈ pieces _ false 0 _ at hu
  rw [Nat.cast_succ,add_sub_cancel_right] at hu
  change D _ u = x at eu
  subst x
  rw [axes_D,← add_zero (faces (axes n) u),← hf u,faces_val,faces_val,faces_val,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold res
  rw [← restrictD,hH]
  · rfl
  · exact fun p q c e => hu p q (liftCell _ c) e

open P202Specs.SingularChains (Simplex simplexEquiv)
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
variable {T U : BasedSpace.{0}}

def family (f : BasedMap (suspension T) U) (s : Simplex T.space n) : FamilyAt U.point n :=
  ⟨⟨fun z => f (suspMk T z.2 (simplexEquiv _ _ s z.1)),
     f.hom.continuous.comp ((continuous_suspMk T).comp
       (continuous_snd.prodMk ((simplexEquiv _ _ s).continuous.comp continuous_fst)))⟩,
    fun x => (asPath (adjoint f (simplexEquiv _ _ s x))).source,
    fun x => (asPath (adjoint f (simplexEquiv _ _ s x))).target⟩

lemma family_face (f : BasedMap (suspension T) U) (s : Simplex T.space (n+1))
    (i : Fin (n+2)) :
    family f (P202Specs.SingularChains.face i s) = (family f s).pre (Prisms.face i) := by
  unfold family
  simp only [P202.SingularChains.simplexEquiv_face]
  rfl

lemma axes_compare (f : BasedMap (suspension T) U) (Y : Co U.point)
    (hy : Y ∈ pieces U.point false 0 (↑(n+1 : ℕ)))
    (hz : ∀ p q (u : Cell U.point p q), (∀ x y, u.eval (x,y,1) = U.point) →
      D _ Y p q u = 0) :
    ∃ w : Simplex T.space n → k, ∀ s : Simplex T.space (n+1),
      (∑ i, w (P202Specs.SingularChains.face i s)) =
        Y (n+1) 0 (hor (family f s)) + Y 0 (n+1) (vertical f s) := by
  obtain ⟨H,hH⟩ := comparison n
  refine ⟨fun s => H (restrictCo (family f s) Y),fun s => ?_⟩
  have hc : D _ (restrictCo (family f s) Y) = 0 := by
    rw [restrictD]
    funext p q u
    exact hz p q (liftCell (family f s) u) (fun x y => (family f s).o _)
  have h := hH (restrictCo (family f s) Y) (fun p q u e => hy p q (liftCell (family f s) u) e) hc
  rw [axes_res,faces_val] at h
  simp only [family_face]
  simp only [restrict_pre] at h
  exact h

open P202Specs.SingularChains (Chains)
open P202Specs.AlexanderWhitney (postSimplex)
open ProductSpec hiding Co
open SmashSpec
variable {X Z : TopCat.{0}}
abbrev val (a : ProductSpec.Co X n k) (s : Simplex X n) := a (Finsupp.single s 1)
lemma dval (a : ProductSpec.Co X n k) (s : Simplex X (n+1)) :
    val (d a) s = ∑ i, val a (P202Specs.SingularChains.face i s) := by
  change a (P202Specs.SingularChains.boundary ℤ ℤ X n (Finsupp.single s 1)) = _
  rw [P202.SingularChains.boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,RowHomotopy.sign]

def top (a : ProductSpec.Co X n k) (b : X) : Co b :=
  atCell n 0 (fun u => val a (endpoint u))

lemma top_mem (a : ProductSpec.Co X n k) (b : X) :
    top a b ∈ pieces b false n n := by
  intro p q u h
  by_cases e : p ≠ n ∨ q ≠ 0
  · exact (h (congrFun (at_else _ e) u)).elim
  push Not at e
  simp [e.1,e.2]

lemma endpoint_face (u : Cell b (n+1) 0) (i : Fin (n+2)) :
    endpoint (hface i u) = P202Specs.SingularChains.face i (endpoint u) := by
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_face,endpoint,endpoint,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma top_closed (a : ProductSpec.Co X n k) (b : X) (ha : d a = 0) :
    D _ (top a b) = 0 := by
  have hh (p q : ℕ) (u : Cell b p q) : dh (top a b) p q u = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      rw [dh]
      by_cases e : p ≠ n ∨ q ≠ 0
      · simp only [top,at_else _ e,Pi.zero_apply,Finset.sum_const_zero]
      push Not at e
      obtain ⟨rfl,rfl⟩ := e
      simp only [top,at_same,endpoint_face,← dval,ha]
      rfl
  have hv (p q : ℕ) (u : Cell b p q) : dv (top a b) p q u = 0 := by
    cases q with
    | zero => rfl
    | succ q =>
      rw [dv]
      by_cases e : p ≠ n ∨ q ≠ 0
      · simp only [top,at_else _ e,Pi.zero_apply,Finset.sum_const_zero]
      push Not at e
      obtain ⟨rfl,rfl⟩ := e
      have he : endpoint (vface 0 u) = endpoint (vface 1 u) := by
        unfold endpoint
        apply congrArg
        exact ContinuousMap.ext fun x => u.finish x _ _
      rw [Fin.sum_univ_two]; simp only [top,at_same,he,cancel]
  funext p q u
  exact (congrArg₂ (fun x y : k => x+y) (hh p q u) (hv p q u)).trans (zero_add _)

open P202Specs.SingularChains (chainMap boundary)
open P202.SingularChains (chainMap_single simplexEquiv_postcomp)
lemma prism {f g : X ⟶ Z} (h : TopCat.Homotopy f g) (a : Simplex Z (n+1) → k)
    (ha : ∀ s : Simplex Z (n+2), ∑ i, a (P202Specs.SingularChains.face i s) = 0) :
    ∃ w : Simplex X n → k, ∀ s,
      a (postSimplex g (n+1) s) = (∑ i, w (P202Specs.SingularChains.face i s)) +
        a (postSimplex f (n+1) s) := by
  let T := P202.PrismHomotopy.chainPrism k k h
  let L : Chains k X n →ₗ[k] k :=
    (Finsupp.lift k k _ a).comp (T.hom n (n+1)).hom
  refine ⟨fun s => L (Finsupp.single s 1),fun s => ?_⟩
  rw [← RowHomotopy.boundary_value]
  have e := T.comm (n+1)
  rw [prevD_eq _ (j' := n+2) (by rfl), dNext_eq _ (i' := n) (by rfl)] at e
  let z := Finsupp.single s (1:k)
  let l := Finsupp.lift k k _ a
  have he := congrArg (fun r => l (ModuleCat.Hom.hom r z)) e
  change l (((chainMap k k g).f _).hom z) =
    l (((T.hom n (n+1)).hom (boundary k k X n z) +
      boundary k k Z (n+1) ((T.hom _ _).hom z)) +
      ((chainMap k k f).f _).hom z) at he
  unfold l z at he
  rw [map_add,map_add,RowHomotopy.closed_value a ha,add_zero,chainMap_single,chainMap_single] at he
  simp only [Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul] at he
  exact he

abbrev cyl (T : BasedSpace.{0}) := TopCat.of (I × T)
def slice (T : BasedSpace.{0}) (t : I) : T.space ⟶ cyl T :=
  TopCat.ofHom ⟨fun x => (t,x),by fun_prop⟩

def pathCell (f : BasedMap (suspension T) U) (s : Simplex (cyl T) n) : Cell U.point n 0 where
  eval := ⟨fun z => let a := simplexEquiv _ _ s z.1
                   f (suspMk T (a.1*z.2.2) a.2), by
    apply f.hom.continuous.comp
    refine (continuous_suspMk T).comp (f := fun z : Δ n × Δ 0 × I => ((simplexEquiv _ _ s z.1).1 * z.2.2,(simplexEquiv _ _ s z.1).2)) ?_
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous fun z : Δ n × Δ 0 × I =>
        ((simplexEquiv _ _ s z.1).1 : ℝ) * (z.2.2 : ℝ)
      fun_prop
    · exact ((simplexEquiv _ _ s).continuous.comp continuous_fst).snd⟩
  start x _ := by
    change f (suspMk T (_ * 0) _) = _
    rw [mul_zero]
    exact (asPath (adjoint f _)).source
  finish _ _ _ := rfl

lemma pathFace (f : BasedMap (suspension T) U) (s : Simplex (cyl T) (n+1))
    (i : Fin (n+2)) :
    pathCell f (P202Specs.SingularChains.face i s) = hface i (pathCell f s) := by
  apply Cell.ext
  intro x y t
  change f (suspMk T (((simplexEquiv _ _ (P202Specs.SingularChains.face i s)) x).1*t) _) = _
  rw [P202.SingularChains.simplexEquiv_face]
  rfl

def trivialCell (b : B) (n : ℕ) : Cell b n 0 :=
  ⟨ContinuousMap.const _ b,fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma path_zero (f : BasedMap (suspension T) U) (s : Simplex T.space n) :
    pathCell f (postSimplex (slice T 0) n s) = trivialCell U.point n := by
  apply Cell.ext
  intro x y t
  unfold postSimplex
  simp only [pathCell,ContinuousMap.coe_mk]
  change f (suspMk T (0*t) _) = U.point
  rw [zero_mul]
  exact (asPath (adjoint f _)).source

lemma path_one (f : BasedMap (suspension T) U) (s : Simplex T.space n) :
    pathCell f (postSimplex (slice T 1) n s) = hor (family f s) := by
  apply Cell.ext
  intro x y t
  unfold postSimplex
  simp only [pathCell,ContinuousMap.coe_mk]
  change f (suspMk T (1*t) _) = _
  rw [one_mul]
  rfl

/-- Restrict Y along the initial segments of the suspension loops. Adding
the lifted cone cochain produces a cylinder cocycle. At the bottom the
constant path contributes a constant cochain, itself exact in positive degree. -/
lemma horizontal (f : BasedMap (suspension T) U) (Y : Co U.point)
    (t : ProductSpec.Co (cyl T) (n+1) k) (a : ProductSpec.Co T.space (n+1) k)
    (ht : ∀ s, val (d t) s = D _ Y (n+2) 0 (pathCell f s))
    (h0 : ∀ s, val t (postSimplex (slice T 0) _ s) = val a s)
    (h1 : ∀ s, val t (postSimplex (slice T 1) _ s) = 0)
    (hz : D _ Y (n+2) 0 (trivialCell U.point _) = 0) :
    ∃ w : Simplex T.space n → k, ∀ s : Simplex T.space (n+1),
      Y (n+1) 0 (hor (family f s)) = val a s + ∑ i, w (P202Specs.SingularChains.face i s) := by
  let v := fun s => Y (n+1) 0 (pathCell f s) + val t s
  have hv : ∀ s : Simplex (cyl T) (n+2), ∑ i, v (P202Specs.SingularChains.face i s) = 0 := by
    intro s
    simp only [v,Finset.sum_add_distrib,pathFace,← dval,ht]
    change _ + (dh Y _ _ _ + dv Y _ _ _) = _
    rw [dv,add_zero,dh,cancel]
  have h : TopCat.Homotopy (slice T 0) (slice T 1) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := prism h v hv
  let c := Y (n+1) 0 (trivialCell U.point _)
  have hc : (∑ _ : Fin (n+2), c) = c := by
    change dh Y _ _ _ + dv Y _ _ _ = 0 at hz
    rw [dv,add_zero,dh] at hz
    change (∑ _ : Fin (n+3), c) = 0 at hz
    rw [Fin.sum_univ_succ] at hz
    exact add_left_cancel (hz.trans (cancel c).symm)
  refine ⟨fun s => w s + c,fun s => ?_⟩
  have e := hw s
  simp only [v,path_one,h1,add_zero,path_zero,h0] at e
  rw [Finset.sum_add_distrib,hc,e]
  unfold c
  abel

lemma const_top (c : ProductSpec.Co U.space n k)
    (hc : val c ((simplexEquiv _ _).symm (ContinuousMap.const _ U.point)) = 0)
    (u : Cell U.point p q) (hu : ∀ x y, u.eval (x,y,1) = U.point) :
    top c U.point p q u = 0 := by
  by_cases e : p ≠ n ∨ q ≠ 0
  · exact congrFun (at_else _ e) u
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  have he : endpoint u = (simplexEquiv _ _).symm (ContinuousMap.const _ U.point) := by
    unfold endpoint
    apply congrArg
    exact ContinuousMap.ext fun x => hu x _
  rw [top,at_same,he,hc]

lemma combine (f : BasedMap (suspension T) U)
    (a : ProductSpec.Co T.space (n+1) k) (c : ProductSpec.Co U.space (n+2) k)
    (hc : val c ((simplexEquiv _ _).symm (ContinuousMap.const _ U.point)) = 0)
    (hd : d c = 0)
    (t : ProductSpec.Co (cyl T) (n+1) k)
    (ht : ∀ s, val (d t) s = val c (endpoint (pathCell f s)))
    (h0 : ∀ s, val t (postSimplex (slice T 0) _ s) = val a s)
    (h1 : ∀ s, val t (postSimplex (slice T 1) _ s) = 0) :
    ∃ Y ∈ pieces U.point false 0 (↑(n+1 : ℕ)), D _ Y = top c U.point ∧
      ∃ w : ProductSpec.Co T.space n k, ∀ s : Simplex T.space (n+1),
        Y 0 (n+1) (vertical f s) = val (a + d w) s := by
  obtain ⟨Y,hY,e⟩ := acyclic U.point (↑(n+2 : ℕ)) (by omega) (top c U.point)
    ((total U.point false).anti (by omega : (0:ℤ) ≤ ↑(n+2 : ℕ)) (top_mem _ _)) (top_closed _ _ hd)
  change Y ∈ pieces _ false 0 _ at hY
  rw [show (↑(n+2 : ℕ) : ℤ)-1 = ↑(n+1 : ℕ) by omega] at hY
  change D _ Y = top c U.point at e
  have hz := fun p q (u : Cell U.point p q) hu =>
    (congrFun (congrFun (congrFun e p) q) u).trans (const_top c hc u hu)
  obtain ⟨r,hr⟩ := axes_compare f Y hY hz
  obtain ⟨w,hw⟩ := horizontal f Y t a (by intro s; rw [e,top,at_same]; exact ht s)
    h0 h1 (hz _ _ _ (fun _ _ => rfl))
  refine ⟨Y,hY,e,Finsupp.lift k ℤ _ (fun s => w s + r s),fun s => ?_⟩
  change _ = val a s + val (d _) s
  rw [dval]
  simp only [val,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul,
    Finset.sum_add_distrib,hr]
  rw [← add_assoc]
  rw [← hw,← add_assoc,cancel,zero_add]

abbrev cone (T : BasedSpace.{0}) := mappingCone (BasedMap.id T)
def incl (T : BasedSpace.{0}) : cyl T ⟶ (cone T).space :=
  TopCat.ofHom (coneCylinder (BasedMap.id T))

lemma cylinder (f : BasedMap (suspension T) U)
    (a : ProductSpec.Co T.space n k) (c : ProductSpec.Co U.space (n+1) k)
    (g : BasedMap (cone T) (suspension T)) (hg : CofiberSpec.Boundary (BasedMap.id T) g)
    (t : ProductSpec.Co (cone T).space n k)
    (hr : pull (pt (cone T)).inclusion t = 0)
    (ht : d t = pull (pointed g).map (pull (pointed f).map c))
    (ha : pull (pointed (coneInclusion (BasedMap.id T))).map t = a) :
    (∀ s, val (d (pull (incl T) t)) s = val c (endpoint (pathCell f s))) ∧
    (∀ s, val (pull (incl T) t) (postSimplex (slice T 0) _ s) = val a s) ∧
    ∀ s, val (pull (incl T) t) (postSimplex (slice T 1) _ s) = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro s
    unfold val
    rw [RelativeLaws.d_pull,ht,RelativeLaws.pull_comp,RelativeLaws.pull_comp,
      RelativeLaws.pull_single]
    apply congrArg (fun u => c (Finsupp.single u 1))
    apply (simplexEquiv _ _).injective
    unfold postSimplex endpoint
    rw [simplexEquiv_postcomp,Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro x
    let z := simplexEquiv _ _ s x
    change f (g (coneCylinder (BasedMap.id T) (z.1,z.2))) = f (suspMk T (z.1*1) z.2)
    rw [hg.2,mul_one]
  · intro s
    unfold val
    rw [← RelativeLaws.pull_single,RelativeLaws.pull_comp,← ha]
    have e : slice T 0 ≫ incl T = (pointed (coneInclusion (BasedMap.id T))).map := by
      ext x
      exact coneCylinder_zero _ x
    rw [e]
  · intro s
    let P := pt (cone T)
    let r : T.space ⟶ P.sub := TopCat.ofHom
      (ContinuousMap.const _ (⟨(cone T).point,rfl⟩ : P.sub))
    have e : slice T 1 ≫ incl T = r ≫ P.inclusion := by
      ext x
      exact coneCylinder_one _ x
    unfold val
    rw [← RelativeLaws.pull_single,RelativeLaws.pull_comp,e,← RelativeLaws.pull_comp,hr]
    rfl

open EMRepresentSpec UniversalHomologySpec
abbrev Rep (T : BasedSpace.{0}) (n : ℕ) := (RC (pt T) k).cycles (n : ℤ)

def ConeLift (f : BasedMap (suspension T) U) (a : Rep T n) (c : Rep U (n+1)) : Prop :=
  ∃ (g : BasedMap (cone T) (suspension T)) (t : ProductSpec.Co (cone T).space n k),
    CofiberSpec.Boundary (BasedMap.id T) g ∧ pull (pt (cone T)).inclusion t = 0 ∧
    d t = pull (pointed g).map (pull (pointed f).map (rVal _ k (n+1) c)) ∧
    pull (pointed (coneInclusion (BasedMap.id T))).map t = rVal _ k n a

lemma from_lift (f : BasedMap (suspension T) U) (a : Rep T (n+1)) (c : Rep U (n+2))
    (hc : val (rVal _ k (n+2) c) ((simplexEquiv _ _).symm (ContinuousMap.const _ U.point)) = 0)
    (h : ConeLift f a c) :
    ∃ Y ∈ pieces U.point false 0 (↑(n+1 : ℕ)), D _ Y = top (rVal _ k (n+2) c) U.point ∧
      ∃ w : ProductSpec.Co T.space n k, ∀ s : Simplex T.space (n+1),
        Y 0 (n+1) (vertical f s) = val (rVal _ k (n+1) a + d w) s := by
  obtain ⟨g,t,hg,hr,ht,ha⟩ := h
  obtain ⟨e,e₀,e₁⟩ := cylinder f _ _ g hg t hr ht ha
  exact combine f _ _ hc (RelativeLaws.closed _ _) _ e e₀ e₁

lemma lift (f : BasedMap (suspension T) U) (a : Rep T n) (c : Rep U (n+1))
    (hs : Suspended (rClass _ k n a) (pullH f k (n+1) (rClass _ k (n+1) c))) :
    ConeLift f a c := by
  unfold pullH at hs
  rw [RelativeLaws.rClass_pull] at hs
  obtain ⟨g,t,hg,ht,hd⟩ := EMExternal.cone_lift a _ hs
  refine ⟨g,relVal _ k n t,hg,OrdinaryProducts.rel_restrict _ _,?_,?_⟩
  · rw [← OrdinaryProducts.rel_d]
    erw [hd,EMExternal.relVal_map]
    change pull _ (rVal _ k (n+1)
      (HomologicalComplex.cyclesMap (relPull (pointed f) k) ((n+1 : ℕ) : ℤ) c)) = _
    rw [RelativeLaws.rVal_pull]
  · rw [← EMExternal.relVal_map]
    exact congrArg (relVal _ k n) ht

end Transgression

open Transgression EMRepresentSpec UniversalHomologySpec ProductSpec
open JointGeometry.Spectra.Specs

theorem transgression : Transgression.Expected := by
  intro h m j _ hj x z hs
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((RC (space 2 m) k).homologyπ
      (↑(i+1 : ℕ)))).mp inferInstance x
    obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((RC (space 2 (m+1)) k).homologyπ
      (↑(i+2 : ℕ)))).mp inferInstance z
    have he : rClass _ k (i+1) a = x := ha
    have hz : rClass _ k (i+2) c = z := hc
    subst x z
    let f : BasedMap (suspension (K k m)) (K k (m+1)) := sigma k h m
    obtain ⟨Y,hY,e,w,hw⟩ := from_lift f a c (EMExternal.constant_val c)
      (Transgression.lift f a c hs)
    refine ⟨c,a,Y,_,w,rfl,rfl,hY,e,?_,?_,hw⟩
    · exact Transgression.top_mem (rVal _ k (i+2) c) (K k (m+1)).point
    · intro u
      rw [Transgression.top,Prisms.at_same]

end IndexGeometry.TOP05.UniversalSquareStep
