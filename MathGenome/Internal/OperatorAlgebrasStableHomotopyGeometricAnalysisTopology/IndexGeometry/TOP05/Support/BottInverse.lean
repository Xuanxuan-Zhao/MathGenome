import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottInverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Pencil
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FamilyLoops
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_4

noncomputable section
namespace IndexGeometry.TOP05.BottInverse
open BottInverseSpec BottSpec BundleGroup Transport FamilyLoopsSpec BundleKSpec Products
universe u
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
variable {X : Type u} [TopologicalSpace X] {E V : PlaneBundle ℂ X} {n : ℕ}

/-! The coordinate test describes actual finite Whitney powers, including the
zero power used in the degree-zero companion homotopy. -/
structure Copies (E V : PlaneBundle ℂ X) (k : ℕ) where
  c : ∀ x, (Fin k → E.Fiber x) ≃ₗ[ℂ] V.Fiber x
  test : ∀ {T : Type u} [TopologicalSpace T] (x : T → X) (v : ∀ y, Fin k → E.Fiber (x y)),
    Continuous x → (Good V x (fun y => c (x y) (v y)) ↔ ∀ i, Good E x (fun y => v y i))

def separate (W : Type) [AddCommGroup W] [Module ℂ W] (k : ℕ) :
    (Fin (k+1) → W) ≃ₗ[ℂ] W × (Fin k → W) where
  toFun v := (v 0, fun i => v i.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv v := by ext i; cases i using Fin.cases <;> simp
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma copies (E : PlaneBundle ℂ X) (k : ℕ) : ∃ V, Nonempty (Copies E V (k+1)) := by
  induction k with
  | zero =>
    refine ⟨E,⟨⟨fun x => LinearEquiv.funUnique (Fin 1) ℂ (E.Fiber x),?_⟩⟩⟩
    intro T _ x v hx
    exact ⟨fun h i => by rw [show i = 0 by omega]; exact h, fun h => h default⟩
  | succ k ih =>
    obtain ⟨F,⟨d⟩⟩ := ih
    refine ⟨E.sum F,⟨⟨fun x => (separate _ _).trans
      (((LinearEquiv.refl ℂ _).prodCongr (d.c x)).trans (BundleGroup.join E F x)),?_⟩⟩⟩
    intro T _ x v hx
    refine (joinCont E F x hx (fun y => v y 0)
      (fun y => d.c (x y) (fun i => v y i.succ))).trans ?_
    refine (and_congr_right fun _ => d.test x (fun y i => v y i.succ) hx).trans ?_
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

def Copies.hom (d : Copies E V n) (A : ∀ x, Module.End ℂ (Fin n → E.Fiber x))
    (h : ∀ {T : Type u} [TopologicalSpace T] (x : T → X) (v : ∀ y, Fin n → E.Fiber (x y)),
      Continuous x → (∀ i, Good E x (fun y => v y i)) →
      ∀ i, Good E x (fun y => A (x y) (v y) i)) : V.Hom V where
  linear x := (d.c x).conj (A x)
  continuous := by
    let v := fun y => (d.c (V.proj y)).symm (V.vector y)
    have hv := (d.test V.proj v (proj_cont V)).mp (by
      simp only [v, LinearEquiv.apply_symm_apply]
      exact taut V)
    exact (d.test V.proj (fun y => A (V.proj y) (v y)) (proj_cont V)).mpr
      (h V.proj v (proj_cont V) hv)

def shift (E : PlaneBundle ℂ X) (n : ℕ) (x : X) :
    Module.End ℂ (Fin (n+1) → E.Fiber x) :=
  LinearMap.pi fun j => Fin.lastCases 0 (fun i => -LinearMap.proj i.succ) j

def rows (a : Coefficients E n) (x : X) :
    Module.End ℂ (Fin (n+1) → E.Fiber x) :=
  LinearMap.pi fun j => Fin.lastCases
    (∑ i : Fin (n+1), ((a i.rev).linear x).comp (LinearMap.proj i))
    (fun i => LinearMap.proj i.castSucc) j

lemma rows_last (a : Coefficients E n) (x : X) (v : Fin (n+1) → E.Fiber x) :
    rows a x v (Fin.last n) = ∑ i, (a i.rev).linear x (v i) := by
  rw [← Bott.pencil_last a x 1 v]
  simp [rows, pencil]

lemma pencil_linear (a : Coefficients E n) (x : X) (w : Circle) (v : Fin (n+1) → E.Fiber x) :
    z w • shift E n x v + rows a x v = pencil a x w v := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Pi.add_apply,Pi.smul_apply,rows_last,Bott.pencil_last]
    simp [shift]
  · rw [Bott.pencil_castSucc]
    simp [shift,rows,sub_eq_add_neg,add_comm]

variable [CompactSpace X] [T2Space X]

lemma data_exists (d : Copies E V (n+1)) (a : Coefficients E n)
    (ha : ∀ x w, Function.Bijective (polynomial a x w)) :
    ∃ L : PencilSpec.Data V, ∀ x w v,
      z w • L.a.linear x (d.c x v) + L.b.linear x (d.c x v) = d.c x (pencil a x w v) := by
  obtain ⟨N,⟨r⟩⟩ := BundleGroup.realization E
  let A := d.hom (shift E n) (by
    intro T _ x v hx hv j
    apply FamilyLoops.viaEmbedding r hx
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [shift]; exact continuous_const
    · simp only [shift,LinearMap.pi_apply,Fin.lastCases_castSucc,LinearMap.neg_apply,
        LinearMap.proj_apply,map_neg]
      exact (r.ci x hx _ (hv i.succ)).neg)
  let B := d.hom (rows a) (by
    intro T _ x v hx hv j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · apply FamilyLoops.viaEmbedding r hx
      simp only [rows_last,map_sum]
      exact continuous_finsetSum _ fun i _ =>
        r.ci x hx _ (hom_cont (a i.rev) x _ (hv i))
    · simp only [rows,LinearMap.pi_apply,Fin.lastCases_castSucc,LinearMap.proj_apply]
      exact hv i.castSucc)
  have eq (x : X) (w : Circle) (v : Fin (n+1) → E.Fiber x) :
      z w • A.linear x (d.c x v) + B.linear x (d.c x v) = d.c x (pencil a x w v) := by
    change z w • d.c x (shift E n x ((d.c x).symm (d.c x v))) +
      d.c x (rows a x ((d.c x).symm (d.c x v))) = _
    rw [LinearEquiv.symm_apply_apply, ← pencil_linear,map_add,map_smul]
  let L : PencilSpec.Data V := ⟨A,B,by
    intro x w
    have h := FamilyLoops.nonsingular a 1 x w (ha x w)
    rw [FamilyLoops.full] at h
    have he : ⇑(z w • (A.linear x : Module.End ℂ (V.Fiber x)) + B.linear x) =
        d.c x ∘ pencil a x w ∘ (d.c x).symm := by
      funext v
      obtain ⟨u,rfl⟩ := (d.c x).surjective v
      rw [Function.comp_apply,Function.comp_apply,LinearEquiv.symm_apply_apply]
      exact eq x w u
    rw [he]
    exact (d.c x).bijective.comp (h.comp (d.c x).symm.bijective)⟩
  exact ⟨L,eq⟩

theorem realization : realizationType.{u} := by
  intro X _ _ _ E n a ha
  obtain ⟨V,⟨d⟩⟩ := copies E n
  obtain ⟨L,eq⟩ := data_exists d a ha
  obtain ⟨t,ht⟩ := Pencil.existence L
  obtain ⟨P,Q,e,f,g,h,_⟩ := Pencil.splitting L t ht
  exact ⟨P,V,d.c,L,d.test,eq,t,Q,e,f,g,h⟩

/-! On each disk the two coordinates of the tautological vector give a
nowhere-zero pair (a,b). The matrix with rows (conj a, conj b) and (-b,a)
identifies two dual lines with the sum of the unit and the tensor square. -/
section Square
open FamilyLoops FamilyLoops.DualLine ProductOperator
open scoped TensorProduct ComplexConjugate
abbrev HL := H.dual
abbrev U₁ := PlaneBundle.trivial ℂ S2 1

def coordDisk (i : Bool) (p : disk i) : ℂ := ((diskHomeo i).symm p).val

lemma seam0 (w : Circle) : coordDisk false (boundary false w) = z w := by
  let b : Ball := ⟨z w,by simp [Metric.mem_closedBall,z]⟩
  exact congrArg Subtype.val ((diskHomeo false).symm_apply_apply b)

lemma seam1 (w : Circle) : coordDisk true (boundary true w) = conj (z w) := by
  let b : Ball := ⟨(z w)⁻¹,by simp [Metric.mem_closedBall,z]⟩
  have h : diskHomeo true b = boundary true w := by
    apply Subtype.ext
    change reciprocal ((z w)⁻¹) = (↑(z w) : S2)
    rw [reciprocal,ite_eq_right (inv_ne_zero (show z w ≠ 0 from w.coe_ne_zero)),inv_inv]
  unfold coordDisk
  rw [← h,Homeomorph.symm_apply_apply]
  exact Circle.coe_inv_eq_conj w

def colA (i : Bool) (p : disk i) : ℂ := if i then coordDisk i p else 1
def colB (i : Bool) (p : disk i) : ℂ := if i then 1 else coordDisk i p

def mat (a b : ℂ) : Module.End ℂ (ℂ × ℂ) where
  toFun v := (conj a * v.1 + conj b * v.2, a * v.2 - b * v.1)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

lemma mat_bij (a b : ℂ) (h : a = 1 ∨ b = 1) : Function.Bijective (mat a b) := by
  have hn : a * conj a + b * conj b ≠ 0 := by
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.ofReal_ne_zero]
    rcases h with rfl|rfl
    · rw [Complex.normSq_one]; linarith [Complex.normSq_nonneg b]
    · rw [Complex.normSq_one]; linarith [Complex.normSq_nonneg a]
  suffices hi : Function.Injective (mat a b) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ hxy
  have hx : conj a * x + conj b * y = 0 := congrArg Prod.fst hxy
  have hy : a * y - b * x = 0 := congrArg Prod.snd hxy
  apply Prod.ext
  · change x = 0
    apply (mul_eq_zero.mp (show (a * conj a + b * conj b) * x = 0 by
      linear_combination a * hx - conj b * hy)).resolve_left hn
  · change y = 0
    exact (mul_eq_zero.mp (show (a * conj a + b * conj b) * y = 0 by
      linear_combination b * hx + conj a * hy)).resolve_left hn

def vec : ℂ ≃ₗ[ℂ] Vec 1 := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
def fr (i : Bool) (p : disk i) : ℂ ≃ₗ[ℂ] HL.Fiber p.val := vec.trans (frameAt i p)
def sqfr (i : Bool) (p : disk i) : ℂ ≃ₗ[ℂ] (HL.tensor HL).Fiber p.val :=
  (TensorProduct.lid ℂ ℂ).symm.trans ((TensorProduct.congr (fr i p) (fr i p)).trans
    (HL.tensorEquiv HL p.val))

abbrev Source := HL.sum HL
abbrev Target := U₁.sum (HL.tensor HL)

def input (i : Bool) (p : disk i) : (ℂ × ℂ) ≃ₗ[ℂ] Source.Fiber p.val :=
  ((fr i p).prodCongr (fr i p)).trans (BundleGroup.join HL HL p.val)
def output (i : Bool) (p : disk i) : (ℂ × ℂ) ≃ₗ[ℂ] Target.Fiber p.val :=
  (vec.prodCongr (sqfr i p)).trans (BundleGroup.join U₁ (HL.tensor HL) p.val)
def localEquiv (i : Bool) (p : disk i) : Source.Fiber p.val ≃ₗ[ℂ] Target.Fiber p.val :=
  (input i p).symm.trans ((LinearEquiv.ofBijective (mat (colA i p) (colB i p))
    (mat_bij _ _ (by cases i <;> simp [colA,colB]))).trans (output i p))

lemma fr_seam (w : Circle) (a : ℂ) :
    fr true (boundary true w) a = fr false (boundary false w) (z w * a) := by
  change frameAt true _ (vec a) = frameAt false _ (vec (z w • a))
  rw [frameRelation,map_smul vec]

lemma sqfr_eval (i : Bool) (p : disk i) (a : ℂ) :
    sqfr i p a = HL.tensorEquiv HL p.val (fr i p 1 ⊗ₜ[ℂ] fr i p a) := rfl

lemma sqfr_seam (w : Circle) (a : ℂ) :
    sqfr true (boundary true w) a = sqfr false (boundary false w) (z w * (z w * a)) := by
  rw [sqfr_eval,sqfr_eval,fr_seam,fr_seam]
  simp only [← smul_eq_mul, map_smul]
  erw [TensorProduct.smul_tmul_smul, map_smul,mul_smul]
  erw [TensorProduct.tmul_smul,TensorProduct.tmul_smul,map_smul,map_smul]
  rfl

lemma local_apply (i : Bool) (p : disk i) (v : ℂ × ℂ) :
    localEquiv i p (input i p v) = output i p (mat (colA i p) (colB i p) v) := by
  simp [localEquiv]

lemma mat_seam (w : Circle) (a b : ℂ) :
    let v := mat (colA true (boundary true w)) (colB true (boundary true w)) (a,b)
    (v.1,z w * (z w * v.2)) = mat (colA false (boundary false w))
      (colB false (boundary false w)) (z w*a,z w*b) := by
  have hz : conj (z w) * z w = 1 := by
    rw [← show (z w)⁻¹ = conj (z w) from Circle.coe_inv_eq_conj w,
      inv_mul_cancel₀ (show z w ≠ 0 from w.coe_ne_zero)]
  have e₁ : z w*a + 1*b = 1*(z w*a) + conj (z w)*(z w*b) := by
    rw [← mul_assoc (conj _),hz,one_mul,one_mul]
  have e₂ : z w * (z w * (conj (z w)*b - 1*a)) = 1*(z w*b) - z w*(z w*a) := by
    linear_combination (z w*b) * hz
  simp only [mat, LinearMap.coe_mk,AddHom.coe_mk,colA,colB,ite_true,Bool.false_eq_true,
    ite_false,seam0,seam1,starRingEnd_self_apply,map_one]
  exact Prod.ext e₁ e₂

lemma out_seam (w : Circle) (v : ℂ × ℂ) :
    output true (boundary true w) v =
    output false (boundary false w) (v.1,z w * (z w * v.2)) :=
  congrArg (fun y => BundleGroup.join U₁ (HL.tensor HL) (↑(z w)) (vec v.1,y)) (sqfr_seam w v.2)

lemma local_seam (w : Circle) :
    localEquiv true (boundary true w) = localEquiv false (boundary false w) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨⟨a,b⟩,rfl⟩ := (input true (boundary true w)).surjective v
  have h : input true (boundary true w) (a,b) =
      input false (boundary false w) (z w*a,z w*b) := by
    simp only [input,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,fr_seam]
    rfl
  exact (local_apply true (boundary true w) (a,b)).trans
    ((out_seam w _).trans ((congrArg (output false (boundary false w)) (mat_seam w a b)).trans
      ((local_apply false (boundary false w) (z w*a,z w*b)).symm.trans
        (congrArg (localEquiv false (boundary false w)) h.symm))))

open Classical in
def globalEquiv (p : S2) : Source.Fiber p ≃ₗ[ℂ] Target.Fiber p :=
  if h : p ∈ disk false then localEquiv false ⟨p,h⟩
  else localEquiv true ⟨p,(diskCover p).resolve_left h⟩

lemma global_eq (i : Bool) (p : disk i) : globalEquiv p.val = localEquiv i p := by
  obtain ⟨p,h⟩ := p
  unfold globalEquiv
  cases i
  · exact dite_eq_left h
  · split
    · rename_i k
      obtain ⟨w,rfl⟩ := onSeam p k h
      exact (local_seam w).symm
    · rfl

variable {T : Type} [TopologicalSpace T]

lemma fr_good (i : Bool) (p : T → disk i) (hp : Continuous p) (a : T → ℂ) :
    Good HL (fun t => (p t).val) (fun t => fr i (p t) (a t)) ↔ Continuous a := by
  refine (frameGood i p hp (fun t => vec (a t))).symm.trans ?_
  exact vec.toContinuousLinearEquiv.toHomeomorph.isInducing.continuous_iff.symm

lemma local_cont (i : Bool) (p : T → disk i) (hp : Continuous p) (v : ∀ t, Source.Fiber (p t).val)
    (hv : Good Source (fun t => (p t).val) v) :
    Good Target (fun t => (p t).val) (fun t => localEquiv i (p t) (v t)) := by
  obtain ⟨u,rfl⟩ : ∃ u : T → ℂ × ℂ, (fun t => input i (p t) (u t)) = v :=
    ⟨fun t => (input i (p t)).symm (v t),funext fun t => LinearEquiv.apply_symm_apply _ _⟩
  have hx := continuous_subtype_val.comp hp
  have hu := (joinCont HL HL _ hx (fun t => fr i (p t) (u t).1)
    (fun t => fr i (p t) (u t).2)).mp hv
  have h1 := (fr_good i p hp _).mp hu.1
  have h2 := (fr_good i p hp _).mp hu.2
  have hd : Continuous (fun t => coordDisk i (p t)) :=
    continuous_subtype_val.comp ((diskHomeo i).symm.continuous.comp hp)
  have ha : Continuous (fun t => colA i (p t)) := by
    unfold colA; split <;> first | exact hd | exact continuous_const
  have hb : Continuous (fun t => colB i (p t)) := by
    unfold colB; split <;> first | exact hd | exact continuous_const
  let y := fun t => mat (colA i (p t)) (colB i (p t)) (u t)
  have hy : Continuous y := ((ha.star.mul h1).add (hb.star.mul h2)).prodMk
    ((ha.mul h2).sub (hb.mul h1))
  simp_rw [local_apply]
  apply (joinCont U₁ (HL.tensor HL) _ hx (fun t => vec (y t).1)
    (fun t => sqfr i (p t) (y t).2)).mpr
  refine ⟨(trivialGood 1 _ hx _).mpr (vec.toContinuousLinearEquiv.continuous.comp hy.fst),?_⟩
  exact tensor_cont HL HL _ hx _ _ ((fr_good i p hp _).mpr (continuous_const (y := (1 : ℂ))))
    ((fr_good i p hp _).mpr hy.snd)

lemma square_bundle : ofBundle Source = ofBundle Target := by
  apply value_of_continuous (E := Source) (V := Target) globalEquiv
  intro T _ x hx v hv
  apply (byDisks x hx _).mpr
  intro i
  let p : {t // x t ∈ disk i} → disk i := fun t => ⟨x t.val,t.property⟩
  have hp : Continuous p := (hx.comp continuous_subtype_val).subtype_mk _
  have h := local_cont i p hp (fun t => v t.val)
    ((show Continuous _ from hv).comp continuous_subtype_val)
  simp_rw [← global_eq] at h
  exact h

end Square

theorem square : squareType := by
  intro t ht
  have hu (x : K0 S2) : t S2 x (Products.line S2) = x :=
    (ht.comm _ _).trans (ht.unit _)
  have h := (BundleK.ofBundle_sum HL HL).symm.trans
    (square_bundle.trans (BundleK.ofBundle_sum U₁ (HL.tensor HL)))
  have hb : t S2 (ofBundle H.dual) beta = beta := by
    change t S2 (ofBundle H.dual) (ofBundle H.dual - Products.line S2) =
      ofBundle H.dual - Products.line S2
    rw [map_sub,ht.tensor,hu]
    change ofBundle H.dual + ofBundle H.dual = Products.line S2 +
      ofBundle (H.dual.tensor H.dual) at h
    rw [sub_eq_sub_iff_add_eq_add,add_comm,← h]
  constructor
  · change t S2 (ofBundle H.dual - Products.line S2) beta = 0
    rw [map_sub,AddMonoidHom.sub_apply,hb,ht.unit,sub_self]
  · refine ⟨fun i => Products.line S2 + i • beta,by simp,?_,fun _ => rfl⟩
    intro i
    dsimp only
    rw [map_add,hu,map_zsmul,hb,add_smul,one_smul]
    change ofBundle H.dual + i • beta = Products.line S2 +
      (i • beta + (ofBundle H.dual - Products.line S2))
    abel

omit [CompactSpace X] [T2Space X] in
lemma regular_of_path {m : ℕ} {a : Coefficients E n} {f : LoopIso E}
    (h : PathOf (action f) (laurent m a) false) (x : X) (w : Circle) :
    Function.Bijective (polynomial a x w) := by
  obtain ⟨g,_,h1,_⟩ := h
  have he : Function.Bijective (laurent m a x w) := by
    rw [← h1 x w]
    exact (fiberIso g ((x,1),w)).bijective
  have hi : Function.Injective (polynomial a x w) := by
    intro v u e
    apply he.1
    change ((z w)^m)⁻¹ • polynomial a x w v = ((z w)^m)⁻¹ • polynomial a x w u
    rw [e]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- The relation of a bundle to all candidate pairs of coefficients. -/
def Represents (D : PlaneBundle ℂ (X × S2)) (c : K0 X × K0 X) : Prop :=
  ∃ (E : PlaneBundle ℂ X) (f : LoopIso E), clutched E f D ∧
    ∃ m n, ∃ (a : Coefficients E n), PathOf (action f) (laurent m a) false ∧
      ∃ P, Minus a P ∧ c = (ofBundle E,ofBundle P - m • ofBundle E)

lemma represents_exists (D : PlaneBundle ℂ (X × S2)) : ∃ c, Represents D c := by
  obtain ⟨E,f,_,hf⟩ := FamilyLoops.classification.2.1 D
  obtain ⟨m,n,a,h⟩ := FamilyLoops.approximation E f
  obtain ⟨P,hP⟩ := realization a (regular_of_path h)
  exact ⟨(ofBundle E,ofBundle P - m • ofBundle E),E,f,hf,m,n,a,h,P,hP,rfl⟩

variable (t : Binary.{u}) (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2))

def expansion : K0 X × K0 X →+ K0 (X × S2) where
  toFun c := p c.1 + t _ (p c.2) (r beta)
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,map_add,AddMonoidHom.add_apply]
    abel

lemma pull_line (hr : Pulls ContinuousMap.snd r) :
    r (Products.line S2) = Products.line (X × S2) := by
  let f : C(X × S2,S2) := ContinuousMap.snd
  let A := PlaneBundle.trivial ℂ S2 1
  let B := PlaneBundle.trivial ℂ (X × S2) 1
  refine (hr A).trans (BundleK.ofBundle_iso (E := A.pullback f) (F := B)
    (isoOf (fun _ => LinearEquiv.refl _ _) ?_))
  intro T _ x hx v
  exact (pulled A f x hx v).trans ((trivialGood 1 _ (f.continuous.comp hx) v).trans
    (trivialGood 1 x hx v).symm)

lemma expand_pair (ht : TensorRing t) (hr : Pulls ContinuousMap.snd r)
    (x y : K0 X) (m : ℕ) :
    expansion t p r (x,y - m • x) =
      t _ (p x) (r (Products.line S2 + (-(m : ℤ)) • beta)) + t _ (p y) (r beta) := by
  change p x + t _ (p (y - m • x)) (r beta) = _
  rw [map_sub,map_nsmul,map_sub,AddMonoidHom.sub_apply,map_nsmul,
    AddMonoidHom.smul_apply,map_add,pull_line r hr,neg_smul,natCast_zsmul,
    map_neg,map_nsmul,map_add,map_neg,map_nsmul,ht.comm _ (Products.line _),ht.unit]
  abel

lemma expansion_surjective
    (formula : ∀ D c, Represents D c → expansion t p r c = ofBundle D) :
    Function.Surjective (expansion t p r) := by
  intro x
  obtain ⟨D,F,rfl⟩ := BundleK.exists_difference x
  obtain ⟨a,ha⟩ := represents_exists D
  obtain ⟨b,hb⟩ := represents_exists F
  exact ⟨a-b,by rw [map_sub,formula D a ha,formula F b hb]⟩

lemma expansion_injective (g : K0 (X × S2) →+ K0 X × K0 X)
    (one : ∀ E, g (p (ofBundle E)) = (ofBundle E,0))
    (coord : ∀ E, g (p (ofBundle E) + t _ (p (ofBundle E)) (r beta)) =
      (ofBundle E,ofBundle E)) :
    Function.Injective (expansion t p r) := by
  apply Function.LeftInverse.injective (g := g)
  rintro ⟨x,y⟩
  have h1 (v : K0 X) : g (p v) = (v,0) := by
    obtain ⟨E,F,rfl⟩ := BundleK.exists_difference v
    rw [map_sub,map_sub,one,one]
    simp
  have h2 (v : K0 X) : g (t _ (p v) (r beta)) = (0,v) := by
    induction v using byBundles with
    | s a b ha hb =>
      rw [map_sub,map_sub,AddMonoidHom.sub_apply,map_sub,ha,hb]
      simp
    | h E =>
      have j := coord E
      rw [map_add,one] at j
      exact (add_left_cancel (j.trans (show (ofBundle E,ofBundle E) =
        (ofBundle E,0) + ((0,ofBundle E) : K0 X × K0 X) by simp)))
  change g (p x + t _ (p y) (r beta)) = (x,y)
  rw [map_add,h1,h2]
  simp

lemma inverse_of_expansion
    (formula : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (t : Binary.{u}), TensorRing t →
      ∀ (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2)),
      Pulls ContinuousMap.fst p → Pulls ContinuousMap.snd r →
      Function.Injective (expansion t p r) ∧
      ∀ D c, Represents D c → expansion t p r c = ofBundle D) : inverseType.{u} := by
  intro X _ _ _ t ht p r hp hr
  obtain ⟨hi,hf⟩ := formula t ht p r hp hr
  let g := AddEquiv.ofBijective (expansion t p r) ⟨hi,expansion_surjective t p r hf⟩
  refine ⟨g.symm,fun _ _ => rfl,?_⟩
  intro E f D h m n a ha P hP
  have he := hf D (ofBundle E, ofBundle P - m • ofBundle E) ⟨E,f,h,m,n,a,ha,P,hP,rfl⟩
  exact ⟨g.symm_apply_eq.mpr he.symm,he.symm.trans (expand_pair t p r ht hr _ _ _)⟩

section Invariance
open PencilSpec
variable {W P Q : PlaneBundle ℂ X}

omit [CompactSpace X] [T2Space X] in
lemma pencil_coeff {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (a b c d : Y) (h : ∀ w, z w • a + b = z w • c + d) : a = c ∧ b = d := by
  have h1 := h 1
  have h2 := h (-1)
  rw [show z 1 = 1 from rfl,one_smul,one_smul] at h1
  rw [show z (-1) = -1 from rfl,neg_one_smul,neg_one_smul] at h2
  have he : (2 : ℂ) • a = (2 : ℂ) • c := by
    rw [two_smul,two_smul]
    calc
      a + a = (a+b) - (-a+b) := by abel
      _ = _ := by rw [h1,h2]; abel
  have hac := (smul_right_injective Y (by norm_num : (2 : ℂ) ≠ 0)) he
  exact ⟨hac, add_left_cancel (hac ▸ h1 : c+b = c+d)⟩

omit [CompactSpace X] [T2Space X] in
lemma inner_iso (L : Data V) (M : Data W) (e : V.Iso W)
    (he : ∀ x w v, fiberIso e x (z w • L.a.linear x v + L.b.linear x v) =
      z w • M.a.linear x (fiberIso e x v) + M.b.linear x (fiberIso e x v))
    (hL : Inner L P) (hM : Inner M Q) : Nonempty (P.Iso Q) := by
  obtain ⟨i,p,hp⟩ := Pencil.presents L hL
  obtain ⟨j,q,hq⟩ := Pencil.presents M hM
  have hc (x : X) (v : V.Fiber x) :
      fiberIso e x (L.a.linear x v) = M.a.linear x (fiberIso e x v) ∧
      fiberIso e x (L.b.linear x v) = M.b.linear x (fiberIso e x v) := by
    apply pencil_coeff
    intro w
    rw [← map_smul,← map_add,he]
  refine ⟨⟨Pencil.compose q (Pencil.compose e.hom i),
    Pencil.compose p (Pencil.compose e.inv j),?_,?_⟩⟩
  · intro x v
    have h := Pencil.natural hp hq x (fiberIso e x).toLinearMap
      (fun u => (hc x u).1) (fun u => (hc x u).2) v
    exact (congrArg (fun u => p.linear x ((fiberIso e x).symm u)) h).trans (by
      simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hp.left])
  · intro x v
    have h := Pencil.natural hq hp x (fiberIso e x).symm.toLinearMap
      (fun u => by
        apply (fiberIso e x).injective
        simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,(hc x _).1])
      (fun u => by
        apply (fiberIso e x).injective
        simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,(hc x _).2]) v
    exact (congrArg (fun u => q.linear x (fiberIso e x u)) h).trans (by
      simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,hq.left])

omit [CompactSpace X] [T2Space X] in
lemma minus_unique {a : Coefficients E n} (h : Minus a P) (k : Minus a Q) :
    Nonempty (P.Iso Q) := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := h
  obtain ⟨W,d,M,hd,hm,hM⟩ := k
  let e : V.Iso W := isoOf (fun x => (c x).symm.trans (d x)) (by
    intro T _ x hx v
    let u := fun y => (c (x y)).symm (v y)
    have he := (hc x u hx).trans (hd x u hx).symm
    simp only [u,LinearEquiv.apply_symm_apply] at he
    exact he)
  apply inner_iso L M e _ hL hM
  intro x w v
  obtain ⟨u,rfl⟩ := (c x).surjective v
  have he (y) : fiberIso e x (c x y) = d x y := congrArg (d x) ((c x).symm_apply_apply y)
  rw [hl,he,he,hm]

open scoped unitInterval

def Copies.cylinder (d : Copies E V n) : Copies (cyl E) (cyl V) n where
  c x := d.c x.1
  test := by
    intro T _ x v hx
    refine (pulled V ContinuousMap.fst x hx _).trans ((d.test _ v hx.fst).trans ?_)
    exact forall_congr' fun i => (pulled E ContinuousMap.fst x hx _).symm

def sliceEnd (s : I) (f : (cyl V).Hom (cyl V)) : V.Hom V where
  linear x := f.linear (x,s)
  continuous := by
    let x := fun y => (V.proj y,s)
    have hx : Continuous x := (proj_cont V).prodMk continuous_const
    apply (pulled V ContinuousMap.fst x hx _).mp
    exact hom_cont f x V.vector ((pulled V ContinuousMap.fst x hx _).mpr (taut V))

def slicePencil (s : I) (A : Data (cyl V)) : Data V where
  a := sliceEnd s A.a
  b := sliceEnd s A.b
  regular x w := A.regular (x,s) w

lemma inner_exists (L : Data V) : ∃ P, Inner L P := by
  obtain ⟨t,ht⟩ := Pencil.existence L
  obtain ⟨P,Q,e,f,g,h,_⟩ := Pencil.splitting L t ht
  exact ⟨P,t,Q,e,f,g,h⟩

def sliceCoeffs (s : I) (a : Coefficients (cyl E) n) : Coefficients E n :=
  fun i => sliceEnd s (a i)

lemma minus_homotopy (a : Coefficients (cyl E) n)
    (ha : ∀ x w, Function.Bijective (polynomial a x w))
    (hP : Minus (sliceCoeffs 0 a) P) (hQ : Minus (sliceCoeffs 1 a) Q) :
    Nonempty (P.Iso Q) := by
  obtain ⟨V,⟨d⟩⟩ := copies E n
  obtain ⟨L,hL⟩ := data_exists d.cylinder a ha
  have hk (s : I) : ∃ R, Minus (sliceCoeffs s a) R ∧ Inner (slicePencil s L) R := by
    obtain ⟨R,hR⟩ := inner_exists (slicePencil s L)
    exact ⟨R,⟨V,d.c,slicePencil s L,d.test,fun x w v => hL (x,s) w v,hR⟩,hR⟩
  obtain ⟨A,hA,iA⟩ := hk 0
  obtain ⟨B,hB,iB⟩ := hk 1
  obtain ⟨e⟩ := Pencil.invariant _ _ L (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩) iA iB
  exact ⟨isoTrans (minus_unique hP hA).some (isoTrans e (minus_unique hB hQ).some)⟩


variable {F R : PlaneBundle ℂ X}

omit [CompactSpace X] [T2Space X] in
lemma sum_apply (a : E.Hom E) (b : F.Hom F) (x : X) (v : E.Fiber x) (w : F.Fiber x) :
    (Pencil.sumHom a b).linear x (coords E F x (v,w)) =
      coords E F x (a.linear x v,b.linear x w) := by
  change coords E F x (((a.linear x).prodMap (b.linear x))
    ((coords E F x).symm (coords E F x (v,w)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [CompactSpace X] [T2Space X] in
lemma block_eval (L : Data V) (M : Data W) (x : X) (w : Circle)
    (v : V.Fiber x) (u : W.Fiber x) :
    z w • (Pencil.sumHom L.a M.a).linear x (coords V W x (v,u)) +
      (Pencil.sumHom L.b M.b).linear x (coords V W x (v,u)) =
    coords V W x (z w • L.a.linear x v + L.b.linear x v,
      z w • M.a.linear x u + M.b.linear x u) := by
  erw [sum_apply,sum_apply,← map_smul (coords V W x),← map_add (coords V W x)]
  rfl

def block (L : Data V) (M : Data W) : Data (V.sum W) where
  a := Pencil.sumHom L.a M.a
  b := Pencil.sumHom L.b M.b
  regular x w := by
    let f := coords V W x
    let g := (z w • (L.a.linear x : Module.End ℂ _) + L.b.linear x)
    let h := (z w • (M.a.linear x : Module.End ℂ _) + M.b.linear x)
    have e : ⇑(z w • ((Pencil.sumHom L.a M.a).linear x : Module.End ℂ _) +
        (Pencil.sumHom L.b M.b).linear x) = f ∘ Prod.map g h ∘ f.symm := by
      funext v
      obtain ⟨⟨b,c⟩,rfl⟩ := f.surjective v
      rw [Function.comp_apply,Function.comp_apply,LinearEquiv.symm_apply_apply]
      exact block_eval L M x w b c
    rw [e]
    exact f.bijective.comp (((L.regular x w).prodMap (M.regular x w)).comp f.symm.bijective)

def combine (a : Coefficients E n) (b : Coefficients F n) : Coefficients (E.sum F) n :=
  fun i => Pencil.sumHom (a i) (b i)

def combineVec (x : X) (v : Fin n → E.Fiber x) (u : Fin n → F.Fiber x) :=
  fun i => coords E F x (v i,u i)

omit [CompactSpace X] [T2Space X] in
lemma pencil_combined (a : Coefficients E n) (b : Coefficients F n) (x : X)
    (w : Circle) (v : Fin (n+1) → E.Fiber x) (u : Fin (n+1) → F.Fiber x) :
    pencil (combine a b) x w (combineVec (E := E) (F := F) x v u) =
      combineVec (E := E) (F := F) x (pencil a x w v) (pencil b x w u) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [combineVec,Bott.pencil_last,combine,sum_apply]
    erw [← map_sum (coords E F x) (fun i : Fin (n+1) => ((a i.rev).linear x (v i),(b i.rev).linear x (u i))) Finset.univ]
    apply congrArg (coords E F x)
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  · simp only [combineVec,Bott.pencil_castSucc,← map_smul,← map_sub]
    rfl

def splitVec (E F : PlaneBundle ℂ X) (n : ℕ) (x : X) :
    (Fin n → (E.sum F).Fiber x) ≃ₗ[ℂ] (Fin n → E.Fiber x) × (Fin n → F.Fiber x) where
  toFun v := (fun i => ((coords E F x).symm (v i)).1,fun i => ((coords E F x).symm (v i)).2)
  invFun v := combineVec (E := E) (F := F) x v.1 v.2
  left_inv v := by funext i; simp [combineVec]
  right_inv v := by simp [combineVec]
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

def Copies.sum (c : Copies E V n) (d : Copies F W n) : Copies (E.sum F) (V.sum W) n where
  c x := (splitVec E F n x).trans (((c.c x).prodCongr (d.c x)).trans (coords V W x))
  test := by
    intro T _ x v hx
    let l := fun t => (splitVec E F n (x t) (v t)).1
    let r := fun t => (splitVec E F n (x t) (v t)).2
    refine (joinCont V W x hx (fun t => c.c _ (l t)) (fun t => d.c _ (r t))).trans
      (((c.test x l hx).and (d.test x r hx)).trans ?_)
    simp_rw [parts E F x hx]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

lemma minus_add {a : Coefficients E n} {b : Coefficients F n}
    (ha : Minus a P) (hb : Minus b Q) : ∃ R, Minus (combine a b) R ∧ Nonempty (R.Iso (P.sum Q)) := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := ha
  obtain ⟨W,d,M,hd,hm,hM⟩ := hb
  let e := Copies.sum (E := E) (F := F) (V := V) (W := W) (n := n+1) ⟨c,hc⟩ ⟨d,hd⟩
  obtain ⟨R,hR⟩ := inner_exists (block L M)
  refine ⟨R,⟨V.sum W,e.c,block L M,e.test,?_,hR⟩,
    Pencil.additive L M _ (fun x => ⟨rfl,rfl⟩) hL hM hR⟩
  intro x w v
  have eq (l r) : e.c x (combineVec (E := E) (F := F) x l r) =
      coords V W x (c x l,d x r) := by
    change coords V W x (((c x).prodCongr (d x))
      (splitVec E F (n+1) x ((splitVec E F (n+1) x).symm (l,r)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨⟨l,r⟩,rfl⟩ := (splitVec E F (n+1) x).symm.surjective v
  change z w • (block L M).a.linear x (e.c x (combineVec (E := E) (F := F) x l r)) +
    (block L M).b.linear x (e.c x (combineVec (E := E) (F := F) x l r)) =
    e.c x (pencil (combine a b) x w (combineVec (E := E) (F := F) x l r))
  rw [eq,pencil_combined,eq,← hl,← hm]
  exact block_eval L M x w (c x l) (d x r)


def ev (L : Data E) (x : X) (w : Circle) (v : E.Fiber x) :=
  z w • L.a.linear x v + L.b.linear x v

/-- A straight line in the two coefficients gives a pencil homotopy as soon
as its pointwise kernel is zero. -/
lemma straight (L M : Data E) (hL : Inner L P) (hM : Inner M Q)
    (h : ∀ x w (s : I) v, (1 - (s.val : ℂ)) • ev L x w v +
      (s.val : ℂ) • ev M x w v = 0 → v = 0) : Nonempty (P.Iso Q) := by
  obtain ⟨N,i,p,g,ci,cp⟩ := Pencil.ambient (cyl E)
  let J : Pencil.Embedding (cyl E) N := ⟨i,p,g,ci,cp⟩
  let k : C(X × I,ℂ) := ⟨fun y => (y.2.val : ℂ),by fun_prop⟩
  let mix := fun a b : E.Hom E =>
    Pencil.plus J (Pencil.times J (1-k) (Pencil.lifted a)) (Pencil.times J k (Pencil.lifted b))
  have he (a b : E.Hom E) (x : X) (s : I) (v : E.Fiber x) :
      (mix a b).linear (x,s) v = (1 - (s.val : ℂ)) • a.linear x v +
        (s.val : ℂ) • b.linear x v := rfl
  let H : Data (cyl E) := ⟨mix L.a M.a,mix L.b M.b,by
    rintro ⟨x,s⟩ w
    refine (show ∀ f : Module.End ℂ ((cyl E).Fiber (x,s)), Function.Injective f → Function.Bijective f from
      fun f hi => ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩) _ ?_
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply h x w s v
    change z w • (mix L.a M.a).linear (x,s) v + (mix L.b M.b).linear (x,s) v = 0 at hv
    rw [he,he] at hv
    rw [← hv]
    unfold ev
    module⟩
  apply Pencil.invariant L M H _ _ hL hM
  · intro x
    constructor <;> apply LinearMap.ext <;> intro v
    · exact (he L.a M.a x 0 v).trans (by simp; rfl)
    · exact (he L.b M.b x 0 v).trans (by simp; rfl)
  · intro x
    constructor <;> apply LinearMap.ext <;> intro v
    · exact (he L.a M.a x 1 v).trans (by simp; rfl)
    · exact (he L.b M.b x 1 v).trans (by simp; rfl)

def identityData (E : PlaneBundle ℂ X) : Data E where
  a := Pencil.zeroHom _ _
  b := Pencil.oneHom _
  regular x w := by
    have he : (z w • (0 : Module.End ℂ (E.Fiber x)) + 1) = 1 := by rw [smul_zero,zero_add]
    change Function.Bijective ⇑(z w • (0 : Module.End ℂ (E.Fiber x)) + 1)
    rw [he]
    exact Function.bijective_id

def pad (a : Coefficients E n) : Coefficients E (n+1) :=
  Fin.snoc a (Pencil.zeroHom E E)

omit [CompactSpace X] [T2Space X] in
lemma pad_tail (a : Coefficients E n) (x : X) (w : Circle)
    (v : Fin (n+2) → E.Fiber x) (j : Fin (n+1)) :
    pencil (pad a) x w v j.succ = pencil a x w (fun i => v i.succ) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.succ_last,Bott.pencil_last,Bott.pencil_last,Fin.sum_univ_succ]
    simp [pad,Fin.rev_succ,Pencil.zeroHom]; rfl
  · rw [Fin.succ_castSucc,Bott.pencil_castSucc,Bott.pencil_castSucc]; rfl

def Copies.prepend (d : Copies E V n) : Copies E (E.sum V) (n+1) where
  c x := (separate _ _).trans
    (((LinearEquiv.refl ℂ _).prodCongr (d.c x)).trans (coords E V x))
  test := by
    intro T _ x v hx
    refine (joinCont E V x hx (fun y => v y 0)
      (fun y => d.c (x y) (fun i => v y i.succ))).trans ?_
    refine (and_congr_right fun _ => d.test x (fun y i => v y i.succ) hx).trans ?_
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

omit [CompactSpace X] [T2Space X] in
lemma pad_poly (a : Coefficients E n) (x : X) (w : Circle) :
    polynomial (pad a) x w = polynomial a x w := by
  unfold polynomial
  rw [Fin.sum_univ_castSucc]
  simp [pad,Pencil.zeroHom]

omit [CompactSpace X] [T2Space X] in
lemma cancel_block {U B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup B] [Module ℂ B]
    (s : ℂ) (u : U) (v : B) (a : B → U) (h : a 0 = 0) (b : B → B)
    (hb : ∀ x, b x = 0 → x = 0)
    (k : (1-s) • (u - a v,b v) + s • (u,b v) = 0) : (u,v) = 0 := by
  have hv : b v = 0 := by
    have e : (1-s) • b v + s • b v = 0 := congrArg Prod.snd k
    simpa only [← add_smul,sub_add_cancel,one_smul] using e
  obtain rfl := hb v hv
  have hu : (1-s) • (u - a 0) + s • u = 0 := congrArg Prod.fst k
  rw [h,sub_zero,← add_smul,sub_add_cancel,one_smul] at hu
  rw [hu]; rfl

/-- Padding isolates an identity summand by scaling the first off-diagonal. -/
lemma minus_pad {a : Coefficients E n} (ha : ∀ x w, Function.Bijective (polynomial a x w))
    (hP : Minus a P) (hQ : Minus (pad a) Q) : Nonempty (Q.Iso P) := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := hP
  let d : Copies E V (n+1) := ⟨c,hc⟩
  obtain ⟨M,hm⟩ := data_exists d.prepend (pad a) (by intro x w; rw [pad_poly]; exact ha x w)
  obtain ⟨U,hU⟩ := inner_exists M
  have hq := minus_unique hQ (P := Q) (Q := U) ⟨_,_,M,d.prepend.test,hm,hU⟩
  obtain ⟨A,hA⟩ := inner_exists (identityData E)
  obtain ⟨B,hB⟩ := inner_exists (block (identityData E) L)
  obtain ⟨ea⟩ := Pencil.constant _ (fun _ => ⟨rfl,rfl⟩) hA
  obtain ⟨eb⟩ := Pencil.additive _ _ _ (fun x => ⟨rfl,rfl⟩) hA hL hB
  suffices h : Nonempty (U.Iso B) from
    ⟨isoTrans hq.some (isoTrans h.some (isoTrans eb (isoTrans (sumIso ea (isoRefl P)) (unitIso P))))⟩
  apply straight _ _ hU hB
  intro x w s v hv
  obtain ⟨y,rfl⟩ := (d.prepend.c x).surjective v
  let l := fun i : Fin (n+1) => y i.succ
  let f := coords E V x
  have hm' : ev M x w (d.prepend.c x y) =
      f (y 0 - z w • l 0, c x (pencil a x w l)) := by
    unfold ev
    rw [hm]
    change f (pencil (pad a) x w y 0,c x (fun i => pencil (pad a) x w y i.succ)) = _
    simp_rw [pad_tail]
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,Bott.pencil_castSucc]
  have hb' : ev (block (identityData E) L) x w (d.prepend.c x y) =
      f (y 0,c x (pencil a x w l)) := by
    refine (block_eval (identityData E) L x w (y 0) (c x l)).trans ?_
    rw [hl]
    change f (z w • (0 : E.Fiber x) + y 0,_) = _
    rw [smul_zero,zero_add]
  erw [hm',hb',← map_smul f,← map_smul f,← map_add f,← map_zero f] at hv
  have hu := cancel_block (s.val : ℂ) (y 0) (c x l)
    (fun u => z w • (c x).symm u 0) (by simp) (ev L x w)
    (fun u e => (L.regular x w).1 (e.trans (map_zero _).symm))
    (by rw [LinearEquiv.symm_apply_apply]; unfold ev; rw [hl]; exact f.injective hv)
  exact (congrArg f hu).trans (map_zero f)

def raise (a : Coefficients E n) : Coefficients E (n+1) :=
  Fin.cons (Pencil.zeroHom E E) a

omit [CompactSpace X] [T2Space X] in
lemma raise_poly (a : Coefficients E n) (x : X) (w : Circle) :
    polynomial (raise a) x w = z w • polynomial a x w := by
  unfold polynomial
  rw [Fin.sum_univ_succ,Finset.smul_sum]
  simp only [raise,Fin.cons_zero,Pencil.zeroHom,smul_zero,zero_add,Fin.cons_succ,
    Fin.val_succ,pow_succ',mul_smul]

omit [CompactSpace X] [T2Space X] in
lemma raise_last (a : Coefficients E n) (x : X) (w : Circle) (v : Fin (n+2) → E.Fiber x) :
    pencil (raise a) x w v (Fin.last (n+1)) =
      pencil a x w (fun i => v i.castSucc) (Fin.last n) := by
  rw [Bott.pencil_last,Bott.pencil_last,Fin.sum_univ_castSucc]
  simp [raise,Fin.rev_castSucc,Pencil.zeroHom]
  rfl

def splitLast (Y : Type) [AddCommGroup Y] [Module ℂ Y] (k : ℕ) :
    (Fin (k+1) → Y) ≃ₗ[ℂ] (Fin k → Y) × Y where
  toFun v := (fun i => v i.castSucc,v (Fin.last k))
  invFun v := Fin.snoc v.1 v.2
  left_inv v := by ext i; cases i using Fin.lastCases <;> simp
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Copies.append (d : Copies E V n) : Copies E (V.sum E) (n+1) where
  c x := (splitLast _ _).trans
    (((d.c x).prodCongr (LinearEquiv.refl ℂ _)).trans (coords V E x))
  test := by
    intro T _ x v hx
    refine (joinCont V E x hx (fun y => d.c (x y) (fun i => v y i.castSucc))
      (fun y => v y (Fin.last n))).trans ?_
    refine (and_congr_left fun _ => d.test x (fun y i => v y i.castSucc) hx).trans ?_
    exact ⟨fun h i => Fin.lastCases h.2 h.1 i,fun h => ⟨fun i => h i.castSucc,h _⟩⟩

section
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def rotate (Y : Type) [AddCommGroup Y] [Module ℂ Y] (n : ℕ) :
    Module.End ℂ (Fin (n+2) → Y) :=
  LinearMap.pi fun j => Fin.lastCases (LinearMap.proj (Fin.last n).castSucc)
    (fun i => Fin.lastCases (-LinearMap.proj (Fin.last (n+1)))
      (fun k => LinearMap.proj k.castSucc.castSucc) i) j

@[simp] lemma rotate_last (v : Fin (n+2) → Y) :
    rotate Y n v (Fin.last (n+1)) = v (Fin.last n).castSucc := by simp [rotate]
@[simp] lemma rotate_next (v : Fin (n+2) → Y) :
    rotate Y n v (Fin.last n).castSucc = -v (Fin.last (n+1)) := by simp [rotate]
@[simp] lemma rotate_first (v : Fin (n+2) → Y) (i : Fin n) :
    rotate Y n v i.castSucc.castSucc = v i.castSucc.castSucc := by simp [rotate]

lemma rotate_kernel (v : Fin (n+2) → Y) (s : I)
    (h : (1-(s.val : ℂ)) • v + (s.val : ℂ) • rotate Y n v = 0) : v = 0 := by
  let a : ℂ := 1 - s.val
  let b : ℂ := s.val
  have hn : a^2 + b^2 ≠ 0 := by
    have hp : (1-s.val)^2 + s.val^2 ≠ 0 := by nlinarith [sq_nonneg (s.val - 1/2)]
    dsimp [a,b]
    exact_mod_cast hp
  have h1 := congrFun h (Fin.last n).castSucc
  have h2 := congrFun h (Fin.last (n+1))
  simp only [Pi.add_apply,Pi.smul_apply,rotate_next,rotate_last,Pi.zero_apply,smul_neg,
    ← sub_eq_add_neg] at h1 h2
  funext j
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) j
  · apply smul_right_injective Y hn
    change (a^2+b^2) • v (Fin.last (n+1)) = (a^2+b^2) • (0 : Y)
    rw [smul_zero]
    calc
      _ = a • (a • v (Fin.last (n+1)) + b • v (Fin.last n).castSucc) -
        b • (a • v (Fin.last n).castSucc - b • v (Fin.last (n+1))) := by module
      _ = 0 := by unfold a b; rw [h1,h2]; simp
  · apply smul_right_injective Y hn
    change (a^2+b^2) • v (Fin.last n).castSucc = (a^2+b^2) • (0 : Y)
    rw [smul_zero]
    calc
      _ = a • (a • v (Fin.last n).castSucc - b • v (Fin.last (n+1))) +
        b • (a • v (Fin.last (n+1)) + b • v (Fin.last n).castSucc) := by module
      _ = 0 := by unfold a b; rw [h1,h2]; simp
  · have e := congrFun h k.castSucc.castSucc
    simpa only [Pi.add_apply,Pi.smul_apply,rotate_first,← add_smul,sub_add_cancel,one_smul] using e
end

lemma rotate_pencil (d : Copies E V (n+2)) (L : Data V) (hL : Inner L P) :
    ∃ M : Data V, ∃ R, Inner M R ∧ Nonempty (P.Iso R) ∧
      ∀ x w v, ev M x w v = d.c x (rotate _ n ((d.c x).symm (ev L x w v))) := by
  obtain ⟨N,⟨r⟩⟩ := BundleGroup.realization E
  let f := d.hom (fun x => rotate (E.Fiber x) n) (by
    intro T _ x v hx hv j
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) j
    · simp only [rotate_last]
      exact hv _
    · apply FamilyLoops.viaEmbedding r hx
      simp only [rotate_next,map_neg]
      exact (r.ci _ hx _ (hv _)).neg
    · simp only [rotate_first]
      exact hv _)
  have hk (x : X) (s : I) (u : V.Fiber x)
      (h : (1-(s.val : ℂ)) • u + (s.val : ℂ) • Pencil.endAt f x u = 0) : u = 0 := by
    obtain ⟨v,rfl⟩ := (d.c x).surjective u
    have he : f.linear x (d.c x v) = d.c x (rotate _ n v) :=
      congrArg (fun y => d.c x (rotate _ n y)) ((d.c x).symm_apply_apply v)
    unfold Pencil.endAt at h
    erw [he,← map_smul (d.c x),← map_smul (d.c x),← map_add (d.c x),← map_zero (d.c x)] at h
    rw [rotate_kernel v s ((d.c x).injective h),map_zero]
  have hf (x : X) : Function.Bijective (f.linear x) := by
    have hi : Function.Injective (f.linear x) := (injective_iff_map_eq_zero _).mpr
      fun v h => hk x 1 v (by
        change Pencil.endAt f x v = 0 at h
        rw [h]; simp)
    exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he (x : X) (w : Circle) (v : V.Fiber x) :
      z w • (Pencil.compose f L.a).linear x v + (Pencil.compose f L.b).linear x v =
        f.linear x (ev L x w v) := by rw [ev,map_add,map_smul]; rfl
  let M : Data V := ⟨Pencil.compose f L.a,Pencil.compose f L.b,by
    intro x w
    have hfun : ⇑(z w • ((Pencil.compose f L.a).linear x : Module.End ℂ _) +
        (Pencil.compose f L.b).linear x) = f.linear x ∘ (z w • (L.a.linear x : Module.End ℂ _) +
        L.b.linear x) := funext (he x w)
    rw [hfun]
    exact (hf x).comp (L.regular x w)⟩
  obtain ⟨R,hR⟩ := inner_exists M
  have e : Nonempty (P.Iso R) := by
    apply straight L M hL hR
    intro x w s v h
    have h' : ev M x w v = f.linear x (ev L x w v) := he x w v
    rw [h'] at h
    exact (L.regular x w).1 ((hk x s _ h).trans (map_zero _).symm)
  exact ⟨M,R,hR,e,fun x w v => he x w v⟩

def coordinateData (E : PlaneBundle ℂ X) : Data E where
  a := Pencil.oneHom _
  b := Pencil.zeroHom _ _
  regular x w := by
    change Function.Bijective ⇑(z w • (1 : Module.End ℂ (E.Fiber x)) + 0)
    rw [add_zero]
    exact (LinearEquiv.smulOfNeZero ℂ (E.Fiber x) (z w) (show z w ≠ 0 from w.coe_ne_zero)).bijective

omit [CompactSpace X] [T2Space X] in
lemma raise_kernel (a : Coefficients E n) (x : X) (w : Circle) (s : I)
    (ha : Function.Bijective (pencil a x w)) (y : Fin (n+2) → E.Fiber x)
    (h : (1-(s.val : ℂ)) • pencil (raise a) x w y + (s.val : ℂ) • rotate _ n
        (Fin.snoc (pencil a x w (fun i => y i.castSucc)) (z w • y (Fin.last (n+1)))) = 0) :
    y = 0 := by
  let v := fun i : Fin (n+1) => y i.castSucc
  have he : pencil a x w v = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have e := congrFun h (Fin.last (n+1))
      simpa only [Pi.add_apply,Pi.smul_apply,rotate_last,Fin.snoc_castSucc,raise_last,
        ← add_smul,sub_add_cancel,one_smul,Pi.zero_apply] using e
    · have e := congrFun h i.castSucc.castSucc
      simp only [Pi.add_apply,Pi.smul_apply,rotate_first,Fin.snoc_castSucc,
        Bott.pencil_castSucc,Fin.succ_castSucc,← add_smul,sub_add_cancel,one_smul] at e
      rw [Bott.pencil_castSucc]
      exact e
  have hv := ha.1 (he.trans (map_zero _).symm)
  funext j
  refine Fin.lastCases ?_ (fun i => congrFun hv i) j
  have e := congrFun h (Fin.last n).castSucc
  have hv' : y (Fin.last n).castSucc = 0 := congrFun hv _
  simp only [Pi.add_apply,Pi.smul_apply,rotate_next,Fin.snoc_last,Bott.pencil_castSucc,
    Fin.succ_last,hv',zero_sub,← add_smul,sub_add_cancel,one_smul,Pi.zero_apply,neg_eq_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (show z w ≠ 0 from w.coe_ne_zero)

/-- Multiplication by z adds one inner copy of E. Rotate the final two
output coordinates of the block pencil and interpolate the remaining entry. -/
lemma minus_raise {a : Coefficients E n} (ha : ∀ x w, Function.Bijective (polynomial a x w))
    (hP : Minus a P) (hQ : Minus (raise a) Q) : Nonempty (Q.Iso (P.sum E)) := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := hP
  let d : Copies E V (n+1) := ⟨c,hc⟩
  have hr (x : X) (w : Circle) : Function.Bijective (polynomial (raise a) x w) := by
    rw [raise_poly]
    exact (LinearEquiv.smulOfNeZero ℂ (E.Fiber x) (z w)
      (show z w ≠ 0 from w.coe_ne_zero)).bijective.comp (ha x w)
  obtain ⟨M,hm⟩ := data_exists d.append (raise a) hr
  obtain ⟨U,hU⟩ := inner_exists M
  have hq := minus_unique hQ (P := Q) (Q := U) ⟨_,_,M,d.append.test,hm,hU⟩
  obtain ⟨A,hA⟩ := inner_exists (coordinateData E)
  let B := block L (coordinateData E)
  obtain ⟨R,hR⟩ := inner_exists B
  obtain ⟨ea⟩ := Pencil.coordinate _ (fun _ => ⟨rfl,rfl⟩) hA
  obtain ⟨eb⟩ := Pencil.additive L (coordinateData E) B (fun x => ⟨rfl,rfl⟩) hL hA hR
  obtain ⟨N,S,hS,⟨e⟩,hn⟩ := rotate_pencil d.append B hR
  suffices h : Nonempty (U.Iso S) from
    ⟨isoTrans hq.some (isoTrans h.some (isoTrans (isoSymm e) (isoTrans eb (sumIso (isoRefl P) ea))))⟩
  apply straight _ _ hU hS
  intro x w s v hv
  let f := d.append.c x
  obtain ⟨y,rfl⟩ := f.surjective v
  let l := fun i : Fin (n+1) => y i.castSucc
  let u := y (Fin.last (n+1))
  have he : ev B x w (f y) = f (Fin.snoc (pencil a x w l) (z w • u)) := by
    refine (block_eval L (coordinateData E) x w (c x l) u).trans ?_
    rw [hl]
    change coords V E x (c x (pencil a x w l), z w • u + 0) =
      coords V E x (c x (fun i => Fin.snoc (α := fun _ : Fin (n+2) => E.Fiber x) (pencil a x w l) (z w • u) i.castSucc),
        Fin.snoc (α := fun _ : Fin (n+2) => E.Fiber x) (pencil a x w l) (z w • u) (Fin.last (n+1)))
    simp
  have hM : ev M x w (f y) = f (pencil (raise a) x w y) := hm x w y
  have hN : ev N x w (f y) =
      f (rotate _ n (Fin.snoc (pencil a x w l) (z w • u))) := by
    rw [hn,he]
    exact congrArg (fun a => f (rotate _ n a)) (f.symm_apply_apply _)
  erw [hM,hN,← map_smul f,← map_smul f,← map_add f,← map_zero f] at hv
  have h := FamilyLoops.nonsingular a 1 x w (ha x w)
  rw [FamilyLoops.full] at h
  rw [raise_kernel a x w s h y (f.injective hv),map_zero]


omit [CompactSpace X] [T2Space X] in
lemma pencil_blend (a b : Coefficients E n) (x : X) (w : Circle) (s : ℂ)
    (ha : Function.Bijective (polynomial a x w)) (he : polynomial a x w = polynomial b x w)
    (v : Fin (n+1) → E.Fiber x)
    (h : (1-s) • pencil a x w v + s • pencil b x w v = 0) : v = 0 := by
  have step (i : Fin n) : v i.castSucc = z w • v i.succ := by
    have e := congrFun h i.castSucc
    simpa only [Pi.add_apply,Pi.smul_apply,Bott.pencil_castSucc,← add_smul,sub_add_cancel,
      one_smul,Pi.zero_apply,sub_eq_zero] using e
  have recu (i : Fin (n+1)) : v i.rev = (z w)^i.val • v (Fin.last n) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i hi =>
      rw [Fin.rev_succ,step,← Fin.rev_castSucc,hi,Fin.val_succ,pow_succ',mul_smul]
      rfl
  have last (c : Coefficients E n) :
      pencil c x w v (Fin.last n) = polynomial c x w (v (Fin.last n)) := by
    rw [← FamilyLoops.full,FamilyLoops.lastRow]
    simp only [show (1 : I).val = 1 from rfl, Complex.ofReal_one,one_mul,recu,
      sub_self,map_zero,Finset.sum_const_zero,smul_zero,add_zero]
  have e := congrFun h (Fin.last n)
  simp only [Pi.add_apply,Pi.smul_apply,last,← he,← add_smul,sub_add_cancel,
    one_smul,Pi.zero_apply] at e
  have hz := ha.1 (e.trans (map_zero _).symm)
  funext i
  simpa [hz] using recu i.rev

lemma minus_equal_poly {a b : Coefficients E n}
    (ha : ∀ x w, Function.Bijective (polynomial a x w))
    (he : ∀ x w, polynomial a x w = polynomial b x w)
    (hP : Minus a P) (hQ : Minus b Q) : Nonempty (P.Iso Q) := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := hP
  let d : Copies E V (n+1) := ⟨c,hc⟩
  obtain ⟨M,hm⟩ := data_exists d b (by intro x w; rw [← he]; exact ha x w)
  obtain ⟨R,hR⟩ := inner_exists M
  have k := minus_unique (P := R) ⟨_,_,M,d.test,hm,hR⟩ hQ
  suffices h : Nonempty (P.Iso R) from ⟨isoTrans h.some k.some⟩
  apply straight L M hL hR
  intro x w s v h
  obtain ⟨u,rfl⟩ := (c x).surjective v
  have h' : ev M x w (c x u) = c x (pencil b x w u) := hm x w u
  have h'' : ev L x w (c x u) = c x (pencil a x w u) := hl x w u
  erw [h',h'',← map_smul (c x),← map_smul (c x),← map_add (c x),← map_zero (c x)] at h
  rw [pencil_blend a b x w s.val (ha x w) (he x w) u ((c x).injective h),map_zero]

/-- A Laurent presentation of a loop with a specified corrected coefficient. -/
def IndexAt (m n : ℕ) (f : Maps E) (y : K0 X) : Prop :=
  ∃ a : Coefficients E n, (∀ x w, Function.Bijective (polynomial a x w)) ∧
    laurent m a = f ∧ ∃ P, Minus a P ∧ y = ofBundle P - m • ofBundle E

lemma IndexAt.pad_to {m k : ℕ} {f : Maps E} {y : K0 X}
    (h : IndexAt m n f y) (hk : n ≤ k) : IndexAt m k f y := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    obtain ⟨a,ha,rfl,P,hP,rfl⟩ := ih
    have hb (x w) : Function.Bijective (polynomial (pad a) x w) := by
      rw [pad_poly]; exact ha x w
    obtain ⟨Q,hQ⟩ := realization _ hb
    exact ⟨pad a,hb,by funext x w; rw [laurent,laurent,pad_poly],Q,hQ,
      congrArg (fun z => z - m • ofBundle E) (BundleK.ofBundle_iso (minus_pad ha hP hQ).some).symm⟩

lemma IndexAt.raise_to {m k : ℕ} {f : Maps E} {y : K0 X}
    (h : IndexAt m n f y) (hk : m ≤ k) : ∃ l, IndexAt k l f y := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨_,h⟩
  | succ i _ ih =>
    obtain ⟨l,a,ha,rfl,P,hP,rfl⟩ := ih
    have hb (x w) : Function.Bijective (polynomial (raise a) x w) := by
      rw [raise_poly]
      exact (LinearEquiv.smulOfNeZero ℂ (E.Fiber x) (z w)
        (show z w ≠ 0 from w.coe_ne_zero)).bijective.comp (ha x w)
    obtain ⟨Q,hQ⟩ := realization _ hb
    refine ⟨l+1,raise a,hb,?_,Q,hQ,?_⟩
    · funext x w
      rw [laurent,laurent,raise_poly,pow_succ',← mul_smul,mul_inv_rev,mul_assoc,
        inv_mul_cancel₀ (show z w ≠ 0 from w.coe_ne_zero),mul_one]
    · have e : ofBundle Q = ofBundle P + ofBundle E :=
        (BundleK.ofBundle_iso (minus_raise ha hP hQ).some).trans (BundleK.ofBundle_sum P E)
      rw [e,add_smul,one_smul]
      abel

lemma IndexAt.unique {m k l : ℕ} {f : Maps E} {y z' : K0 X}
    (h : IndexAt m n f y) (g : IndexAt k l f z') : y = z' := by
  obtain ⟨i,hi⟩ := h.raise_to (le_max_left m k)
  obtain ⟨j,hj⟩ := g.raise_to (le_max_right m k)
  obtain ⟨a,ha,rfl,P,hP,rfl⟩ := hi.pad_to (le_max_left i j)
  obtain ⟨b,_,hb,Q,hQ,rfl⟩ := hj.pad_to (le_max_right i j)
  have he (x w) : polynomial a x w = polynomial b x w :=
    smul_right_injective _ (inv_ne_zero (pow_ne_zero (max m k)
      (show z w ≠ 0 from w.coe_ne_zero))) (congrFun (congrFun hb.symm x) w)
  exact congrArg (fun u => u - (max m k) • ofBundle E)
    (BundleK.ofBundle_iso (minus_equal_poly ha he hP hQ).some)

lemma IndexAt.path {m k l : ℕ} {f g : Maps E} {y z' : K0 X}
    (h : IndexAt m n f y) (j : IndexAt k l g z') (e : PathOf f g false) : y = z' := by
  obtain ⟨a,ha,rfl,P,hP,rfl⟩ := h
  obtain ⟨b,hb,rfl,Q,hQ,rfl⟩ := j
  obtain ⟨r,d,c,h0,h1,hc⟩ := FamilyLoops.relative E m n k l a b e
  have hr (x : X × I) w : Function.Bijective (polynomial c x w) := by
    have hi : Function.Injective (polynomial c x w) := by
      intro v u he
      apply (hc x.1 x.2 w).1
      change ((z w)^r)⁻¹ • polynomial c x w v = ((z w)^r)⁻¹ • polynomial c x w u
      rw [he]
    exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hs (s : I) (x : X) (w : Circle) :
      Function.Bijective (polynomial (sliceCoeffs s c) x w) := hr (x,s) w
  obtain ⟨A,hA⟩ := realization _ (hs 0)
  obtain ⟨B,hB⟩ := realization _ (hs 1)
  have eq : ofBundle A = ofBundle B := BundleK.ofBundle_iso (minus_homotopy c hr hA hB).some
  calc
    _ = ofBundle A - r • ofBundle E :=
      IndexAt.unique (m := m) (n := n) (k := r) (l := d) (f := laurent m a)
        ⟨a,ha,rfl,P,hP,rfl⟩ ⟨sliceCoeffs 0 c,hs 0,funext fun x => funext (h0 x),A,hA,rfl⟩
    _ = ofBundle B - r • ofBundle E := by rw [eq]
    _ = _ := IndexAt.unique (m := r) (n := d) (k := k) (l := l) (f := laurent k b)
      ⟨sliceCoeffs 1 c,hs 1,funext fun x => funext (h1 x),B,hB,rfl⟩ ⟨b,hb,rfl,Q,hQ,rfl⟩

open FamilyLoops (atParam paramGood)
abbrev Track (E : PlaneBundle ℂ X) := LoopIso (cyl E)
def trackAt (a : Track E) (x : X) (t : I) (w : Circle) : E.Fiber x ≃ₗ[ℂ] E.Fiber x :=
  atParam a w (x,t)

omit [CompactSpace X] [T2Space X] in
lemma trackGood (a : Track E) {T : Type u} [TopologicalSpace T] (x : T → X)
    (t : T → I) (w : T → Circle) (hx : Continuous x) (ht : Continuous t) (hw : Continuous w)
    (v : ∀ y, E.Fiber (x y)) :
    Good E x v ↔ Good E x (fun y => trackAt a (x y) (t y) (w y) (v y)) := by
  have e := paramGood a (fun y => (x y,t y)) w (hx.prodMk ht) hw v
  erw [pulled E ContinuousMap.fst _ (hx.prodMk ht),pulled E ContinuousMap.fst _ (hx.prodMk ht)] at e
  exact e

omit [CompactSpace X] [T2Space X] in
lemma reverse_path {f g : Maps E} (h : PathOf f g false) : PathOf g f false := by
  obtain ⟨a,h0,h1,_⟩ := h
  let b : Track E := isoOf (fun p => trackAt a p.1.1 (unitInterval.symm p.1.2) p.2) (by
    intro T _ p hp v
    erw [pulled _ _ p hp, pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst]
    exact trackGood a _ _ _ hp.fst.fst (unitInterval.continuous_symm.comp hp.fst.snd) hp.snd v)
  refine ⟨b,?_,?_,by simp⟩
  · intro x w
    change (trackAt a x (unitInterval.symm 0) w).toLinearMap = _
    rw [unitInterval.symm_zero]; exact h1 x w
  · intro x w
    change (trackAt a x (unitInterval.symm 1) w).toLinearMap = _
    rw [unitInterval.symm_one]; exact h0 x w

def follow (a b : Track E) (x : X) (s : I) (w : Circle) :=
  if 2*s.val ≤ 1 then trackAt a x (clip (2*s.val)) w else trackAt b x (clip (2*s.val-1)) w

omit [CompactSpace X] [T2Space X] in
lemma follow_good (a b : Track E) (hab : ∀ x w, trackAt a x 1 w = trackAt b x 0 w)
    {T : Type u} [TopologicalSpace T] (x : T → X) (s : T → I) (w : T → Circle)
    (hx : Continuous x) (hs : Continuous s) (hw : Continuous w)
    (v : ∀ t, E.Fiber (x t)) (hv : Good E x v) :
    Good E x (fun t => follow a b (x t) (s t) (w t) (v t)) := by
  have h : Continuous (fun t => 2*(s t).val) := by fun_prop
  have l := (trackGood a x _ w hx (clip_cont.comp h) hw v).mp hv
  have r := (trackGood b x _ w hx (clip_cont.comp (h.sub (continuous_const (y := (1 : ℝ))))) hw v).mp hv
  unfold BundleGroup.Good at l r ⊢
  have e := continuous_if_le h (continuous_const (y := (1 : ℝ))) l.continuousOn r.continuousOn (by
    intro t ht
    simp only [Function.comp_apply,Pi.sub_apply,ht,sub_self,clip_one le_rfl,clip_zero le_rfl,hab])
  apply e.congr
  intro t
  unfold follow
  dsimp only [Function.comp_apply,Pi.sub_apply]
  split <;> rfl

omit [CompactSpace X] [T2Space X] in
lemma trans_path {f g h : Maps E} (a : PathOf f g false) (b : PathOf g h false) :
    PathOf f h false := by
  obtain ⟨a,a0,a1,_⟩ := a
  obtain ⟨b,b0,b1,_⟩ := b
  have hab (x w) : trackAt a x 1 w = trackAt b x 0 w :=
    LinearEquiv.ext fun v => LinearMap.congr_fun ((a1 x w).trans (b0 x w).symm) v
  have hba (x w) : trackAt (isoSymm a) x 1 w = trackAt (isoSymm b) x 0 w :=
    congrArg LinearEquiv.symm (hab x w)
  let c : Track E := isoOf (fun p => follow a b p.1.1 p.1.2 p.2) (by
    intro T _ p hp v
    erw [pulled _ _ p hp, pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst]
    refine ⟨follow_good a b hab _ _ _ hp.fst.fst hp.fst.snd hp.snd v,fun hv => ?_⟩
    have hh := follow_good (isoSymm a) (isoSymm b) hba _ _ _
      hp.fst.fst hp.fst.snd hp.snd _ hv
    have hi (x t w) : follow (isoSymm a) (isoSymm b) x t w = (follow a b x t w).symm := by
      unfold follow; split <;> rfl
    simp only [hi] at hh
    unfold BundleGroup.Good at hh
    exact hh.congr fun t => congrArg (E.point (p t).1.1) ((follow a b _ _ _).symm_apply_apply (v t)))
  refine ⟨c,?_,?_,by simp⟩
  · intro x w
    change (follow a b x 0 w).toLinearMap = _
    rw [follow,ite_eq_left (by norm_num),clip_zero (by norm_num)]
    exact a0 x w
  · intro x w
    change (follow a b x 1 w).toLinearMap = _
    rw [follow,ite_eq_right (by norm_num),clip_one (by norm_num)]
    exact b1 x w

def transfer (e : E.Iso F) (a : Coefficients F n) : Coefficients E n :=
  fun i => Pencil.compose e.inv (Pencil.compose (a i) e.hom)

omit [CompactSpace X] [T2Space X] in
lemma transfer_poly (e : E.Iso F) (a : Coefficients F n) (x : X) (w : Circle) (v : E.Fiber x) :
    polynomial (transfer e a) x w v =
      (fiberIso e x).symm (polynomial a x w (fiberIso e x v)) := by
  rw [FamilyLoops.polyEval,FamilyLoops.polyEval,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

def copiesIso (e : E.Iso F) (n : ℕ) (x : X) :
    (Fin n → E.Fiber x) ≃ₗ[ℂ] (Fin n → F.Fiber x) :=
  LinearEquiv.piCongrRight fun _ => fiberIso e x

omit [CompactSpace X] [T2Space X] in
lemma transfer_pencil (e : E.Iso F) (a : Coefficients F n) (x : X) (w : Circle)
    (v : Fin (n+1) → E.Fiber x) :
    pencil a x w (copiesIso e _ x v) =
      copiesIso e _ x (pencil (transfer e a) x w v) := by
  funext j
  change _ = fiberIso e x (pencil (transfer e a) x w v j)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Bott.pencil_last,Bott.pencil_last,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (e.right x _).symm
  · rw [Bott.pencil_castSucc,Bott.pencil_castSucc,map_sub,map_smul]
    rfl

omit [CompactSpace X] [T2Space X] in
lemma transfer_minus (e : E.Iso F) {a : Coefficients F n} (h : Minus a P) :
    Minus (transfer e a) P := by
  obtain ⟨V,c,L,hc,hl,hL⟩ := h
  refine ⟨V,fun x => (copiesIso e _ x).trans (c x),L,?_,?_,hL⟩
  · intro T _ x v hx
    refine (hc x (fun y => copiesIso e _ _ (v y)) hx).trans ?_
    exact forall_congr' fun i => (isoGood e x (fun y => v y i)).symm
  · intro x w v
    exact (hl x w (copiesIso e _ x v)).trans (congrArg (c x) (transfer_pencil e a x w v))

omit [CompactSpace X] [T2Space X] in
lemma transfer_path (e : E.Iso F) {g : LoopIso F} {m : ℕ} {a : Coefficients F n}
    (h : PathOf (action g) (laurent m a) false) :
    PathOf (conjugate e g) (laurent m (transfer e a)) false := by
  obtain ⟨b,h0,h1,_⟩ := h
  let d : Track E := isoOf (fun p => (fiberIso e p.1.1).trans
    ((trackAt b p.1.1 p.1.2 p.2).trans (fiberIso e p.1.1).symm)) (by
      intro T _ p hp v
      erw [pulled _ _ p hp,pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst]
      exact (isoGood e _ v).trans ((trackGood b _ _ _ hp.fst.fst hp.fst.snd hp.snd _).trans
        (isoGood (isoSymm e) _ _)))
  refine ⟨d,?_,?_,by simp⟩
  · intro x w
    apply LinearMap.ext
    intro v
    exact congrArg (e.inv.linear x) (LinearMap.congr_fun (h0 x w) (e.hom.linear x v))
  · intro x w
    apply LinearMap.ext
    intro v
    refine (congrArg (fiberIso e x).symm (LinearMap.congr_fun (h1 x w)
      (fiberIso e x v))).trans ?_
    change (fiberIso e x).symm (((z w)^m)⁻¹ • polynomial a x w (fiberIso e x v)) =
      ((z w)^m)⁻¹ • polynomial (transfer e a) x w v
    rw [map_smul,transfer_poly]

/-- Normalization permits the use of the based clutching classification
when descending the coefficients to isomorphism classes. -/
def NormalRep (D : PlaneBundle ℂ (X × S2)) (c : K0 X × K0 X) : Prop :=
  ∃ (E : PlaneBundle ℂ X) (f : LoopIso E), normalized E f ∧ clutched E f D ∧
    ∃ m n, ∃ a : Coefficients E n, PathOf (action f) (laurent m a) false ∧
      ∃ P, Minus a P ∧ c = (ofBundle E,ofBundle P - m • ofBundle E)

lemma normal_unique {D G : PlaneBundle ℂ (X × S2)} {u v : K0 X × K0 X}
    (h : NormalRep D u) (k : NormalRep G v) (i : D.Iso G) : u = v := by
  obtain ⟨E,f,nf,df,m,n,a,ha,P,hP,rfl⟩ := h
  obtain ⟨F,g,ng,dg,r,l,b,hb,Q,hQ,rfl⟩ := k
  obtain ⟨e,H,h0,h1,_⟩ := FamilyLoops.normalizedUnique df dg nf ng i
  have he : ofBundle E = ofBundle F := BundleK.ofBundle_iso e
  have hp := trans_path (reverse_path ha) (trans_path
    (show PathOf (action f) (conjugate e g) false from ⟨H,h0,h1,by simp⟩) (transfer_path e hb))
  have hh := trans_path (show PathOf (action f) (conjugate e g) false from ⟨H,h0,h1,by simp⟩)
    (transfer_path e hb)
  rw [← he]
  apply congrArg (fun y => (ofBundle E,y))
  exact IndexAt.path (m := m) (n := n) (k := r) (l := l)
    ⟨a,regular_of_path ha,rfl,P,hP,rfl⟩
    ⟨transfer e b,regular_of_path hh,rfl,Q,transfer_minus e hQ,rfl⟩ hp

section Sum
variable {D G : PlaneBundle ℂ (X × S2)}

def joined {Y : Type u} [TopologicalSpace Y] {A B : PlaneBundle ℂ Y}
    {x : X} {y : Y} (f : E.Fiber x ≃ₗ[ℂ] A.Fiber y) (g : F.Fiber x ≃ₗ[ℂ] B.Fiber y) :
    (E.sum F).Fiber x ≃ₗ[ℂ] (A.sum B).Fiber y :=
  (coords E F x).symm.trans ((f.prodCongr g).trans (coords A B y))

omit [CompactSpace X] [T2Space X] in
lemma joined_apply {Y : Type u} [TopologicalSpace Y] {A B : PlaneBundle ℂ Y}
    {x : X} {y : Y} (f : E.Fiber x ≃ₗ[ℂ] A.Fiber y) (g : F.Fiber x ≃ₗ[ℂ] B.Fiber y)
    (u : E.Fiber x) (v : F.Fiber x) :
    joined (E := E) (F := F) (A := A) (B := B) (x := x) (y := y) f g (coords E F x (u,v)) =
      coords A B y (f u,g v) := by simp [joined]

omit [CompactSpace X] [T2Space X] in
lemma joined_good {Y : Type u} [TopologicalSpace Y] {A B : PlaneBundle ℂ Y}
    {T : Type u} [TopologicalSpace T] (x : T → X) (y : T → Y) (hx : Continuous x) (hy : Continuous y)
    (f : ∀ t, E.Fiber (x t) ≃ₗ[ℂ] A.Fiber (y t))
    (g : ∀ t, F.Fiber (x t) ≃ₗ[ℂ] B.Fiber (y t))
    (hf : ∀ v, BundleGroup.Good E x v ↔ BundleGroup.Good A y (fun t => f t (v t)))
    (hg : ∀ v, BundleGroup.Good F x v ↔ BundleGroup.Good B y (fun t => g t (v t)))
    (v : ∀ t, (E.sum F).Fiber (x t)) :
    BundleGroup.Good (E.sum F) x v ↔ BundleGroup.Good (A.sum B) y
      (fun t => joined (E := E) (F := F) (A := A) (B := B) (x := x t) (y := y t)
        (f t) (g t) (v t)) :=
  (parts E F x hx v).trans (((hf _).and (hg _)).trans (joinCont A B y hy _ _).symm)

def sumLoop (f : LoopIso E) (g : LoopIso F) : LoopIso (E.sum F) :=
  isoOf (fun p => joined (E := E) (F := F) (A := E) (B := F) (x := p.1) (y := p.1)
    (atParam f p.2 p.1) (atParam g p.2 p.1)) (by
      intro T _ p hp v
      erw [pulled _ _ p hp,pulled _ _ p hp]
      exact joined_good _ _ hp.fst hp.fst _ _ (paramGood f _ _ hp.fst hp.snd)
        (paramGood g _ _ hp.fst hp.snd) v)

def sumChart {i : Bool} (a : DiskIso E D i) (b : DiskIso F G i) :
    DiskIso (E.sum F) (D.sum G) i :=
  isoOf (fun p => joined (E := E) (F := F) (A := D) (B := G) (x := p.1) (y := (p.1,p.2.val))
    (fiberIso a p) (fiberIso b p)) (by
      intro T _ p hp v
      erw [pulled _ _ p hp,pulled _ _ p hp]
      refine joined_good _ _ hp.fst (hp.fst.prodMk (continuous_subtype_val.comp hp.snd)) _ _ ?_ ?_ v
      · intro u
        have e := isoGood a p u
        erw [pulled _ _ p hp,pulled _ _ p hp] at e
        exact e
      · intro u
        have e := isoGood b p u
        erw [pulled _ _ p hp,pulled _ _ p hp] at e
        exact e)

omit [CompactSpace X] [T2Space X] in
lemma sumLoop_apply (f : LoopIso E) (g : LoopIso F) (x : X) (w : Circle)
    (u : E.Fiber x) (v : F.Fiber x) :
    action (sumLoop f g) x w (coords E F x (u,v)) =
      coords E F x (action f x w u,action g x w v) :=
  joined_apply (E := E) (F := F) (A := E) (B := F) (x := x) (y := x) (atParam f w x) (atParam g w x) u v

omit [CompactSpace X] [T2Space X] in
lemma sum_clutched {f : LoopIso E} {g : LoopIso F} (h : clutched E f D) (k : clutched F g G) :
    clutched (E.sum F) (sumLoop f g) (D.sum G) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨sumChart a c,sumChart b d,?_⟩
  intro x w v
  obtain ⟨⟨u,v⟩,rfl⟩ := (coords E F x).surjective v
  have eq {i : Bool} (p : DiskIso E D i) (q : DiskIso F G i) (l : E.Fiber x) (r : F.Fiber x) :
      (sumChart p q).hom.linear (x,boundary i w) (coords E F x (l,r)) =
        coords D G (x,↑(z w)) (p.hom.linear (x,boundary i w) l,q.hom.linear (x,boundary i w) r) :=
    joined_apply (E := E) (F := F) (A := D) (B := G) (x := x) (y := (x,↑(z w)))
      (fiberIso p (x,boundary i w)) (fiberIso q (x,boundary i w)) l r
  have he := sumLoop_apply f g x w u v
  unfold action at he
  erw [he,eq,eq,ha,hc]
  rfl

def sumTrack (a : Track E) (b : Track F) : Track (E.sum F) :=
  isoOf (fun p => joined (E := E) (F := F) (A := E) (B := F) (x := p.1.1) (y := p.1.1)
    (trackAt a p.1.1 p.1.2 p.2) (trackAt b p.1.1 p.1.2 p.2)) (by
      intro T _ p hp v
      erw [pulled _ _ p hp,pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst]
      exact joined_good _ _ hp.fst.fst hp.fst.fst _ _
        (trackGood a _ _ _ hp.fst.fst hp.fst.snd hp.snd)
        (trackGood b _ _ _ hp.fst.fst hp.fst.snd hp.snd) v)

omit [CompactSpace X] [T2Space X] in
lemma laurent_sum (m : ℕ) (a : Coefficients E n) (b : Coefficients F n)
    (x : X) (w : Circle) (u : E.Fiber x) (v : F.Fiber x) :
    laurent m (combine a b) x w (coords E F x (u,v)) =
      coords E F x (laurent m a x w u,laurent m b x w v) := by
  have h : polynomial (combine a b) x w (coords E F x (u,v)) =
      coords E F x (polynomial a x w u,polynomial b x w v) := by
    rw [FamilyLoops.polyEval,FamilyLoops.polyEval,FamilyLoops.polyEval]
    let l := fun i : Fin (n+1) =>
      ((z w)^i.val • FamilyLoops.coef a i x u,(z w)^i.val • FamilyLoops.coef b i x v)
    have he : (∑ i, l i) = (∑ i, (l i).1, ∑ i, (l i).2) := by
      ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    refine Eq.trans ?_ (congrArg (coords E F x) he)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (z w)^i.val • (Pencil.sumHom (a i) (b i)).linear x (coords E F x (u,v)) = _
    erw [sum_apply,← map_smul (coords E F x)]
    rfl
  change ((z w)^m)⁻¹ • polynomial (combine a b) x w (coords E F x (u,v)) = _
  rw [h,← map_smul (coords E F x)]
  rfl

omit [CompactSpace X] [T2Space X] in
lemma sum_path {m : ℕ} {f : LoopIso E} {g : LoopIso F}
    {a : Coefficients E n} {b : Coefficients F n}
    (h : PathOf (action f) (laurent m a) false) (k : PathOf (action g) (laurent m b) false) :
    PathOf (action (sumLoop f g)) (laurent m (combine a b)) false := by
  obtain ⟨l,h0,h1,_⟩ := h
  obtain ⟨r,k0,k1,_⟩ := k
  have he (x w s) (u : E.Fiber x) (v : F.Fiber x) :
      (sumTrack l r).hom.linear ((x,s),w) (coords E F x (u,v)) =
        coords E F x (l.hom.linear ((x,s),w) u,r.hom.linear ((x,s),w) v) :=
    joined_apply (E := E) (F := F) (A := E) (B := F) (x := x) (y := x)
      (trackAt l x s w) (trackAt r x s w) u v
  refine ⟨sumTrack l r,?_,?_,by simp⟩
  · intro x w
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u,v⟩,rfl⟩ := (coords E F x).surjective v
    exact (he x w 0 u v).trans ((congrArg (coords E F x) (Prod.ext
      (LinearMap.congr_fun (h0 x w) u) (LinearMap.congr_fun (k0 x w) v))).trans
      (sumLoop_apply f g x w u v).symm)
  · intro x w
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u,v⟩,rfl⟩ := (coords E F x).surjective v
    exact (he x w 1 u v).trans ((congrArg (coords E F x) (Prod.ext
      (LinearMap.congr_fun (h1 x w) u) (LinearMap.congr_fun (k1 x w) v))).trans
      (laurent_sum m a b x w u v).symm)

lemma normal_add {u v : K0 X × K0 X} (h : NormalRep D u) (k : NormalRep G v) :
    NormalRep (D.sum G) (u+v) := by
  obtain ⟨E,f,nf,df,m,n,a,ha,P,hP,rfl⟩ := h
  obtain ⟨F,g,ng,dg,r,l,b,hb,Q,hQ,rfl⟩ := k
  have ia : IndexAt m n (laurent m a) (ofBundle P - m • ofBundle E) :=
    ⟨a,regular_of_path ha,rfl,P,hP,rfl⟩
  have ib : IndexAt r l (laurent r b) (ofBundle Q - r • ofBundle F) :=
    ⟨b,regular_of_path hb,rfl,Q,hQ,rfl⟩
  obtain ⟨i,hi⟩ := ia.raise_to (le_max_left m r)
  obtain ⟨j,hj⟩ := ib.raise_to (le_max_right m r)
  obtain ⟨c,_,hc,A,hA,eA⟩ := hi.pad_to (le_max_left i j)
  obtain ⟨d,_,hd,B,hB,eB⟩ := hj.pad_to (le_max_right i j)
  obtain ⟨R,hR,⟨e⟩⟩ := minus_add hA hB
  refine ⟨E.sum F,sumLoop f g,?_,sum_clutched df dg,max m r,max i j,combine c d,
    sum_path (by rw [hc]; exact ha) (by rw [hd]; exact hb),R,hR,?_⟩
  · intro x v
    obtain ⟨⟨u,v⟩,rfl⟩ := (coords E F x).surjective v
    exact (sumLoop_apply f g x 1 u v).trans (congrArg (coords E F x) (Prod.ext (nf x u) (ng x v)))
  · have he : ofBundle R = ofBundle A + ofBundle B :=
      (BundleK.ofBundle_iso e).trans (BundleK.ofBundle_sum _ _)
    have hs : ofBundle (E.sum F) = ofBundle E + ofBundle F := BundleK.ofBundle_sum _ _
    rw [hs,he,eA,eB,smul_add]
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_add]; abel

end Sum

lemma normal_exists (D : PlaneBundle ℂ (X × S2)) : ∃ c, NormalRep D c := by
  obtain ⟨E,f,nf,hf⟩ := FamilyLoops.classification.2.1 D
  obtain ⟨m,n,a,h⟩ := FamilyLoops.approximation E f
  obtain ⟨P,hP⟩ := realization a (regular_of_path h)
  exact ⟨_,E,f,nf,hf,m,n,a,h,P,hP,rfl⟩

/-- Extend the normalized coefficients by group completion. -/
lemma normal_descent :
    ∃ g : K0 (X × S2) →+ K0 X × K0 X, ∀ D c, NormalRep D c → g (ofBundle D) = c := by
  choose f hf using (normal_exists (X := X))
  have hi {D F} (e : PlaneBundle.Iso D F) : f D = f F := normal_unique (hf D) (hf F) e
  have hs (D F : PlaneBundle ℂ (X × S2)) : f (D.sum F) = f D + f F :=
    normal_unique (hf _) (normal_add (hf D) (hf F)) (isoRefl _)
  obtain ⟨g,hg,_⟩ := (@completion.{u,max 1 u} (X × S2) _ _ _).2.2.2 f hi hs
  exact ⟨g,fun D c h => (hg D).trans (normal_unique (hf D) h (isoRefl D))⟩

end Invariance

section Clutching
open ProductOperator
open scoped unitInterval TensorProduct

def fromContinuous {A B : PlaneBundle ℂ X}
    (f : ∀ x, A.Fiber x ≃ₗ[ℂ] B.Fiber x)
    (h : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
      ∀ v, Good A x v → Good B x (fun t => f (x t) (v t))) : A.Iso B :=
  isoOf f (by
    intro T _ x hx v
    refine ⟨h x hx v,fun hv => ?_⟩
    let k := identify (.atom A) (.atom B) f (by intro U _ p; exact h p p.continuous)
    have hh := k.back (⟨x,hx⟩ : C(T,X)) (fun t => f (x t) (v t)) hv
    have he : Good A x (fun t => (f (x t)).symm (f (x t) (v t))) := hh
    simpa only [LinearEquiv.symm_apply_apply] using he)

abbrev proj2 (X : Type u) [TopologicalSpace X] : C(X × S2,S2) := ContinuousMap.snd
abbrev proj1 (X : Type u) [TopologicalSpace X] : C(X × S2,X) := ContinuousMap.fst
abbrev lineOn (X : Type u) [TopologicalSpace X] := HL.pullback (proj2 X)

lemma pull_tensor (A B : PlaneBundle ℂ S2) (p : C(X,S2)) :
    ofBundle ((A.tensor B).pullback p) = ofBundle ((A.pullback p).tensor (B.pullback p)) := by
  let U := (A.tensor B).pullback p
  let V := (A.pullback p).tensor (B.pullback p)
  let f : ∀ x, U.Fiber x ≃ₗ[ℂ] V.Fiber x :=
    fun x => (A.tensorEquiv B (p x)).symm.trans ((A.pullback p).tensorEquiv (B.pullback p) x)
  apply value_of_continuous (E := U) (V := V) f
  intro T _ x hx v hv
  refine good_test (E := U) (F := V) hx hx (fun t => (f (x t)).toLinearMap) ?_ v hv
  intro t w
  obtain ⟨u,rfl⟩ := (A.tensorEquiv B (p (x t))).surjective w
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨l,hl,el⟩ := good_through (E := A) continuous_id (p (x t)) a
    obtain ⟨r,hr,er⟩ := good_through (E := B) continuous_id (p (x t)) b
    have h := tensor_cont A B id continuous_id l r hl hr
    let y := fun i => p (x i)
    have hy : Continuous y := p.continuous.comp hx
    let z := fun i => A.tensorEquiv B (y i) (l (y i) ⊗ₜ[ℂ] r (y i))
    refine ⟨z,(pulled (A.tensor B) p x hx z).mpr ((show Continuous _ from h).comp hy),?_,?_⟩
    · unfold z y
      rw [el,er]
    · let l' := fun i => l (y i)
      let r' := fun i => r (y i)
      have cl : Good (A.pullback p) x l' :=
        (pulled A p x hx l').mpr ((show Continuous _ from hl).comp hy)
      have cr : Good (B.pullback p) x r' :=
        (pulled B p x hx r').mpr ((show Continuous _ from hr).comp hy)
      have he (i : T) : (f (x i)).toLinearMap (z i) =
          (A.pullback p).tensorEquiv (B.pullback p) (x i) (l' i ⊗ₜ[ℂ] r' i) :=
        congrArg ((A.pullback p).tensorEquiv (B.pullback p) (x i))
          ((A.tensorEquiv B (y i)).symm_apply_apply (l (y i) ⊗ₜ[ℂ] r (y i)))
      exact (show Continuous _ from tensor_cont (A.pullback p) (B.pullback p) x hx l' r' cl cr).congr
        fun i => congrArg (V.point (x i)) (he i).symm
  | add a b i j =>
    obtain ⟨l,hl,el,cl⟩ := i
    obtain ⟨r,hr,er,cr⟩ := j
    refine ⟨_,good_add hx hl hr,?_,?_⟩
    · rw [el,er,map_add]
    · simp only [map_add]
      exact good_add hx cl cr

variable (t : Binary.{u}) (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2))

lemma pulled_square (ht : TensorRing t) (hr : BundleGroup.Pulls ContinuousMap.snd r) :
    t _ (r beta) (r beta) = 0 := by
  have eq (a b : K0 S2) : t _ (r a) (r b) = r (Products.times S2 a b) := by
    induction a using byBundles with
    | s x y i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
    | h A =>
      induction b using byBundles with
      | s x y i j => simp only [map_sub,i,j]
      | h B =>
        rw [hr,hr,ht.tensor,tensor_value,hr]
        exact (pull_tensor A B (proj2 X)).symm
  rw [eq,(square _ tensorRing).1,map_zero]

open FamilyLoops.Clutch
variable {F : PlaneBundle ℂ X} {D : PlaneBundle ℂ (X × S2)}

def value (f : LoopIso E) := ofBundle (glued f)

omit [CompactSpace X] [T2Space X] in
lemma value_of {f : LoopIso E} (h : clutched E f D) : value f = ofBundle D :=
  BundleK.ofBundle_iso (FamilyLoops.sameLoop (clutches f) h).some

omit [CompactSpace X] [T2Space X] in
lemma value_sum (f : LoopIso E) (g : LoopIso F) :
    value (sumLoop f g) = value f + value g :=
  (value_of (sum_clutched (clutches f) (clutches g))).trans (BundleK.ofBundle_sum _ _)

lemma value_path {f g : LoopIso E} (h : PathOf (action f) (action g) false) :
    value f = value g :=
  BundleK.ofBundle_iso (FamilyLoops.pathIso (FamilyLoops.classification.1)
    (clutches f) (clutches g) (isoRefl E) h).some

omit [CompactSpace X] [T2Space X] in
lemma value_change {f : LoopIso E} {g : LoopIso F} (l r : E.Iso F)
    (he : ∀ x w v, action g x w (r.hom.linear x v) = l.hom.linear x (action f x w v)) :
    value f = value g := by
  obtain ⟨a,b,h⟩ := clutches g
  apply value_of
  refine ⟨FamilyLoops.baseChart a l,FamilyLoops.baseChart b r,?_⟩
  intro x w v
  exact (h x w (r.hom.linear x v)).trans (congrArg (a.hom.linear (x,boundary false w)) (he x w v))

def idLoop (E : PlaneBundle ℂ X) : LoopIso E := isoRefl _

def flatChart (E : PlaneBundle ℂ X) (i : Bool) :
    DiskIso E (E.pullback (proj1 X)) i :=
  isoOf (fun _ => LinearEquiv.refl _ _) (by
    intro T _ x hx v
    erw [pulled _ _ x hx,pulled _ _ x hx,pulled _ _ _
      (hx.fst.prodMk (continuous_subtype_val.comp hx.snd))]
    rfl)

omit [CompactSpace X] [T2Space X] in
lemma flat (E : PlaneBundle ℂ X) : clutched E (idLoop E) (E.pullback (proj1 X)) :=
  ⟨flatChart E false,flatChart E true,fun _ _ _ => rfl⟩

lemma flat_value (hp : BundleGroup.Pulls ContinuousMap.fst p) (E : PlaneBundle ℂ X) :
    value (idLoop E) = p (ofBundle E) := (value_of (flat E)).trans (hp E).symm

def scl (w : Circle) (Y : Type) [AddCommGroup Y] [Module ℂ Y] :=
  LinearEquiv.smulOfNeZero ℂ Y (z w) (show z w ≠ 0 from w.coe_ne_zero)

def twist (f : LoopIso E) : LoopIso E :=
  fromContinuous (fun p => (fiberIso f p).trans (scl p.2 _)) (by
    intro T _ x hx v hv
    erw [pulled _ _ x hx] at hv ⊢
    obtain ⟨_,⟨r⟩⟩ := BundleGroup.realization E
    have h := (FamilyLoops.paramGood f _ _ hx.fst hx.snd v).mp hv
    apply FamilyLoops.viaEmbedding r hx.fst
    change Continuous (fun i => r.i (x i).1 (z (x i).2 • FamilyLoops.atParam f (x i).2 (x i).1 (v i)))
    simp only [map_smul]
    exact (z.continuous.comp hx.snd).smul (r.ci _ hx.fst _ h))

lemma twist_apply (f : LoopIso E) (x : X) (w : Circle) (v : E.Fiber x) :
    action (twist f) x w v = z w • action f x w v := by
  change (scl w (E.Fiber x)) (action f x w v) = _
  rfl

def twistChart {i : Bool} (a : DiskIso E D i) :
    DiskIso E (D.tensor (lineOn X)) i := by
  letI : CompactSpace (disk i) := isCompact_iff_compactSpace.mp (FamilyLoops.diskClosed i).isCompact
  let y := fun p : X × disk i => (p.1,p.2.val)
  refine fromContinuous (fun p => (fiberIso a p).trans
    ((TensorProduct.rid ℂ (D.Fiber (y p))).symm.trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ _) (fr i p.2)).trans
        (D.tensorEquiv (lineOn X) (y p))))) ?_
  intro T _ x hx v hv
  have hy : Continuous (fun t => y (x t)) := hx.fst.prodMk (continuous_subtype_val.comp hx.snd)
  have h := (isoGood a x v).mp hv
  erw [pulled _ _ x hx] at h ⊢
  have hc : Good (lineOn X) (fun t => y (x t)) (fun t => fr i (x t).2 1) := by
    apply (pulled HL (proj2 X) _ hy _).mpr
    exact (show Continuous _ from (fr_good i id continuous_id _).mpr
      (continuous_const (y := (1 : ℂ)))).comp hx.snd
  exact tensor_cont D (lineOn X) _ hy _ _ h hc

lemma clutched_twist {f : LoopIso E} (h : clutched E f D) :
    clutched E (twist f) (D.tensor (lineOn X)) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨twistChart a,twistChart b,?_⟩
  intro x w v
  apply congrArg (D.tensorEquiv (lineOn X) (x,↑(z w)))
  change b.hom.linear (x,boundary true w) v ⊗ₜ[ℂ] fr true (boundary true w) 1 =
    a.hom.linear (x,boundary false w) (z w • f.hom.linear (x,w) v) ⊗ₜ[ℂ] fr false (boundary false w) 1
  rw [h,fr_seam,map_smul]
  have he : fr false (boundary false w) (z w * 1) = z w • fr false (boundary false w) 1 :=
    map_smul (fr false (boundary false w)) (z w) (1 : ℂ)
  erw [he]
  let u : D.Fiber (x,↑(z w)) := a.hom.linear (x,boundary false w) (f.hom.linear (x,w) v)
  let y : HL.Fiber (↑(z w)) := fr false (boundary false w) 1
  exact (TensorProduct.smul_tmul (R := ℂ) (z w) u y).symm

lemma value_twist (ht : TensorRing t) (hr : BundleGroup.Pulls ContinuousMap.snd r) (f : LoopIso E) :
    value (twist f) = t _ (value f) (r (ofBundle H.dual)) := by
  rw [hr]
  exact (value_of (clutched_twist (clutches f))).trans (ht.tensor (glued f) (lineOn X)).symm

lemma value_twist_add (ht : TensorRing t) (hr : BundleGroup.Pulls ContinuousMap.snd r)
    (f : LoopIso E) : value (twist f) = value f + t _ (value f) (r beta) := by
  have eq : ofBundle H.dual = Products.line S2 + beta := by
    change ofBundle H.dual = Products.line S2 + (ofBundle H.dual - Products.line S2)
    abel
  rw [value_twist t r ht hr,eq,map_add,pull_line r hr,map_add,ht.comm _ (Products.line _),ht.unit]

omit [CompactSpace X] [T2Space X] in
lemma refl_path (f : LoopIso E) : PathOf (action f) (action f) false := by
  let a : Track E := isoOf (fun p => FamilyLoops.atParam f p.2 p.1.1) (by
    intro T _ p hp v
    erw [pulled _ _ p hp,pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst]
    exact FamilyLoops.paramGood f _ _ hp.fst.fst hp.snd v)
  exact ⟨a,fun _ _ => rfl,fun _ _ => rfl,by simp⟩

def constPoly (E : PlaneBundle ℂ X) : Coefficients E 0 := fun _ => Pencil.oneHom E

omit [CompactSpace X] [T2Space X] in
lemma constPoly_eval (E : PlaneBundle ℂ X) (x : X) (w : Circle) :
    polynomial (constPoly E) x w = 1 := by
  simp [polynomial,constPoly,Pencil.oneHom]
  rfl

lemma const_minus (E : PlaneBundle ℂ X) :
    ∃ P, Minus (constPoly E) P ∧ ofBundle P = 0 := by
  obtain ⟨P,hP⟩ := inner_exists (identityData E)
  obtain ⟨e⟩ := Pencil.constant _ (fun _ => ⟨rfl,rfl⟩) hP
  refine ⟨P,⟨E,fun x => LinearEquiv.funUnique (Fin 1) ℂ (E.Fiber x),identityData E,?_,?_,hP⟩,
    (BundleK.ofBundle_iso e).trans rfl⟩
  · intro T _ x v hx
    exact ⟨fun h i => by rw [show i = 0 by omega]; exact h,fun h => h 0⟩
  · intro x w v
    change z w • (0 : E.Fiber x) + v 0 = pencil (constPoly E) x w v (Fin.last 0)
    rw [smul_zero,zero_add,Bott.pencil_last]
    simp [constPoly,Pencil.oneHom]

lemma normal_generators (E : PlaneBundle ℂ X) :
    NormalRep (glued (idLoop E)) (ofBundle E,0) ∧
    NormalRep (glued (twist (idLoop E))) (ofBundle E,ofBundle E) := by
  obtain ⟨P,hP,hz⟩ := const_minus E
  have ha (x w) : Function.Bijective (polynomial (constPoly E) x w) := by
    rw [constPoly_eval]; exact Function.bijective_id
  have hb (x w) : Function.Bijective (polynomial (raise (constPoly E)) x w) := by
    rw [raise_poly]
    exact (LinearEquiv.smulOfNeZero ℂ (E.Fiber x) (z w)
      (show z w ≠ 0 from w.coe_ne_zero)).bijective.comp (ha x w)
  obtain ⟨Q,hQ⟩ := realization _ hb
  have he : ofBundle Q = ofBundle P + ofBundle E :=
    (BundleK.ofBundle_iso (minus_raise ha hP hQ).some).trans (BundleK.ofBundle_sum P E)
  constructor
  · refine ⟨E,idLoop E,fun _ _ => rfl,clutches _,0,0,constPoly E,?_,P,hP,by simp [hz]⟩
    have h : laurent 0 (constPoly E) = action (idLoop E) := by
      funext x w
      rw [laurent,constPoly_eval,pow_zero,inv_one,one_smul]
      rfl
    rw [h]; exact refl_path _
  · refine ⟨E,twist (idLoop E),?_,clutches _,0,1,raise (constPoly E),?_,Q,hQ,by simp [he,hz]⟩
    · intro x v
      exact (twist_apply (idLoop E) x 1 v).trans (one_smul ℂ v)
    · have h : laurent 0 (raise (constPoly E)) = action (twist (idLoop E)) := by
        funext x w
        rw [laurent,raise_poly,constPoly_eval,pow_zero,inv_one,one_smul]
        rfl
      rw [h]; exact refl_path _

lemma injective (ht : TensorRing t) (hp : BundleGroup.Pulls ContinuousMap.fst p)
    (hr : BundleGroup.Pulls ContinuousMap.snd r) : Function.Injective (expansion t p r) := by
  obtain ⟨g,hg⟩ := normal_descent (X := X)
  apply expansion_injective t p r g
  · intro E
    rw [← flat_value p hp]
    exact hg _ _ (normal_generators E).1
  · intro E
    rw [← flat_value p hp,← value_twist_add t r ht hr]
    exact hg _ _ (normal_generators E).2

open PencilSpec (Data Inner cyl)

def makeLoop (a : Maps E) (ha : ∀ x w, Function.Bijective (a x w))
    (h : ∀ {T : Type u} [TopologicalSpace T] (x : T → X) (w : T → Circle), Continuous x →
      Continuous w → ∀ v, Good E x v → Good E x (fun y => a (x y) (w y) (v y))) :
    LoopIso E :=
  fromContinuous (fun y => LinearEquiv.ofBijective (a y.1 y.2) (ha y.1 y.2)) (by
    intro T _ p hp v hv
    erw [pulled _ _ p hp] at hv ⊢
    exact h _ _ hp.fst hp.snd v hv)

def pencilLoop (L : Data E) : LoopIso E :=
  makeLoop (fun x w => z w • (L.a.linear x : Module.End ℂ _) + L.b.linear x)
    L.regular (by
      intro T _ x w hx hw v hv
      obtain ⟨_,⟨j⟩⟩ := BundleGroup.realization E
      apply FamilyLoops.viaEmbedding j hx
      change Continuous (fun y => j.i (x y) (ev L (x y) (w y) (v y)))
      simp only [ev,map_add,map_smul]
      exact ((z.continuous.comp hw).smul (j.ci x hx _ (hom_cont L.a x v hv))).add
        (j.ci x hx _ (hom_cont L.b x v hv)))

lemma value_deform {L : Data E} {P Q : PlaneBundle ℂ X}
    {e : (P.sum Q).Iso E} {g : Q.Hom Q} (hg : ∀ x, Function.Bijective (g.linear x))
    (h : PencilSpec.Deform L P Q e g) :
    value (pencilLoop L) = value (twist (idLoop P)) + value (idLoop Q) := by
  obtain ⟨H,c,h0,h1⟩ := h
  let f := pencilLoop (slicePencil 0 H)
  let k := pencilLoop (slicePencil 1 H)
  have hf : value (pencilLoop L) = value f := by
    refine value_change (isoRefl E) c ?_
    intro x w v
    exact congrArg₂ (fun u y : E.Fiber x => z w • u + y)
      (LinearMap.congr_fun (h0 x).1 v) (LinearMap.congr_fun (h0 x).2 v)
  have hk : value f = value k :=
    value_path ⟨pencilLoop H,fun _ _ => rfl,fun _ _ => rfl,by simp⟩
  let u : Q.Iso Q := fromContinuous (fun x => LinearEquiv.ofBijective (g.linear x) (hg x))
    (by intro T _ x _ v hv; exact hom_cont g x v hv)
  rw [hf,hk,← value_sum]
  symm
  refine value_change (isoTrans (sumIso (isoRefl P) u) e) e ?_
  intro x w y
  obtain ⟨⟨v,b⟩,rfl⟩ := (PencilSpec.coords P Q x).surjective y
  let j := (PencilSpec.coords P Q x).trans (fiberIso e x)
  have hq : z w • H.a.linear (x,1) (j (v,b)) + H.b.linear (x,1) (j (v,b)) =
      j (z w • v,g.linear x b) := by
    have he : H.a.linear (x,1) (j (v,b)) = j (v,0) := (h1 x v b).1
    have hd : H.b.linear (x,1) (j (v,b)) = j (0,g.linear x b) := (h1 x v b).2
    erw [he,hd,← map_smul j,← map_add j]
    simp
  refine hq.trans ?_
  rw [sumLoop_apply]
  exact (congrArg (fiberIso e x) (joined_apply (E := P) (F := Q) (A := P) (B := Q)
    (x := x) (y := x) (fiberIso (isoRefl P) x) (fiberIso u x) (z w • v) b)).symm

lemma value_pencil (ht : TensorRing t) (hp : BundleGroup.Pulls ContinuousMap.fst p)
    (hr : BundleGroup.Pulls ContinuousMap.snd r) (L : Data E)
    {P : PlaneBundle ℂ X} (h : Inner L P) :
    value (pencilLoop L) = p (ofBundle E) + t _ (p (ofBundle P)) (r beta) := by
  obtain ⟨s,hs⟩ := Pencil.existence L
  obtain ⟨A,B,e,d,g,hh,hd⟩ := Pencil.splitting L s hs
  have hi : ofBundle P = ofBundle A :=
    BundleK.ofBundle_iso (Pencil.unique L h ⟨s,B,e,d,g,hh⟩).some
  have he : ofBundle E = ofBundle A + ofBundle B :=
    (BundleK.ofBundle_iso e).symm.trans (BundleK.ofBundle_sum A B)
  have hg (x : X) : Function.Bijective (g.linear x) := by
    have hx := (hh.2.2.2.2 x 0 (by simp)).1
    have hinj : Function.Injective (g.linear x) := by
      intro v w hv
      apply hx
      simp only [zero_smul,LinearMap.sub_apply,LinearMap.zero_apply]
      exact congrArg (fun u : B.Fiber x => 0 - u) hv
    exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  rw [value_deform hg hd,value_twist_add t r ht hr,flat_value p hp,flat_value p hp,
    hi,he,map_add]
  abel

omit [CompactSpace X] [T2Space X] in
lemma copies_any (E : PlaneBundle ℂ X) (n : ℕ) : ∃ V, Nonempty (Copies E V n) := by
  cases n with
  | succ n => exact copies E n
  | zero =>
    refine ⟨.trivial ℂ X 0,⟨⟨fun x => ?_,?_⟩⟩⟩
    · exact { toFun := fun _ => 0, invFun := fun _ => 0,
              left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun v => (Subsingleton.elim (0 : Fin 0 → ℂ) v),
              map_add' := by simp, map_smul' := by simp }
    · intro T _ x v hx
      exact ⟨fun _ i => Fin.elim0 i,fun _ => (trivialGood 0 x hx (fun _ => 0)).mpr continuous_const⟩

def polyLoop (a : Coefficients E n) (ha : ∀ x w, Function.Bijective (polynomial a x w)) :
    LoopIso E :=
  makeLoop (polynomial a) ha (by
    intro T _ x w hx hw v hv
    obtain ⟨_,⟨j⟩⟩ := BundleGroup.realization E
    apply FamilyLoops.viaEmbedding j hx
    simp only [FamilyLoops.polyEval,map_sum,map_smul]
    exact continuous_finsetSum _ fun i _ => ((z.continuous.comp hw).pow _).smul
      (j.ci x hx _ (hom_cont (a i) x v hv)))

lemma value_companion (a : Coefficients E n)
    (ha : ∀ x w, Function.Bijective (polynomial a x w))
    (d : Copies E V n) (L : Data (V.sum E))
    (hl : ∀ x w v, ev L x w (d.append.c x v) = d.append.c x (pencil a x w v)) :
    value (idLoop V) + value (polyLoop a ha) = value (pencilLoop L) := by
  obtain ⟨h,hb,h1,h0,hlast,hc⟩ := FamilyLoops.companion E n a ha
  let c := d.append.c
  let u : Maps (cyl (V.sum E)) := fun x w => (c x.1).conj (h x.2 x.1 w)
  have hu (x : X) s w v : u (x,s) w (c x v) = c x (h s x w v) := by
    change c x (h s x w ((c x).symm (c x v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hb' (x : X × I) w : Function.Bijective (u x w) :=
    (c x.1).bijective.comp ((hb x.2 x.1 w).comp (c x.1).symm.bijective)
  let H : Track (V.sum E) := makeLoop u hb' (by
    intro T _ x w hx hw v hv
    let b := fun i => (c (x i).1).symm (v i)
    have hgood := (d.append.cylinder.test x b hx).mp (by
      change Good (cyl (V.sum E)) x (fun i => c (x i).1 ((c (x i).1).symm (v i)))
      simp only [LinearEquiv.apply_symm_apply]; exact hv)
    apply (d.append.cylinder.test x (fun i => h (x i).2 (x i).1 (w i) (b i)) hx).mpr
    intro j
    apply (pulled E ContinuousMap.fst x hx _).mpr
    exact hc _ _ _ b hx.snd hx.fst hw (fun i => (pulled E ContinuousMap.fst x hx _).mp (hgood i)) j)
  rw [← value_sum]
  apply value_path
  refine ⟨H,?_,?_,by simp⟩
  · intro x w
    apply LinearMap.ext
    intro v
    obtain ⟨b,rfl⟩ := (c x).surjective v
    let y := fun i : Fin n => b i.castSucc
    have e : d.c x (fun i : Fin n => h 0 x w b i.castSucc) = d.c x y :=
      congrArg (d.c x) (funext (h0 x w b))
    refine (hu x 0 w b).trans ?_
    refine Eq.trans ?_ (sumLoop_apply (idLoop V) (polyLoop a ha) x w (d.c x y) (b (Fin.last n))).symm
    exact congrArg (PencilSpec.coords V E x) (Prod.ext e (hlast x w b))
  · intro x w
    apply LinearMap.ext
    intro v
    obtain ⟨b,rfl⟩ := (c x).surjective v
    exact (hu x 1 w b).trans ((congrArg (c x) (LinearMap.congr_fun (h1 x w) b)).trans
      (hl x w b).symm)

lemma value_polynomial (ht : TensorRing t) (hp : BundleGroup.Pulls ContinuousMap.fst p)
    (hr : BundleGroup.Pulls ContinuousMap.snd r)
    (a : Coefficients E n) (ha : ∀ x w, Function.Bijective (polynomial a x w))
    {P : PlaneBundle ℂ X} (hP : Minus a P) :
    value (polyLoop a ha) = expansion t p r (ofBundle E,ofBundle P) := by
  obtain ⟨V,⟨d⟩⟩ := copies_any E n
  obtain ⟨L,hl⟩ := data_exists d.append a ha
  obtain ⟨Q,hQ⟩ := inner_exists L
  have e : ofBundle Q = ofBundle P :=
    BundleK.ofBundle_iso (minus_unique (P := Q) ⟨_,_,L,d.append.test,hl,hQ⟩ hP).some
  have hs : ofBundle (V.sum E) = ofBundle V + ofBundle E := BundleK.ofBundle_sum _ _
  have eq := value_companion a ha d L hl
  rw [flat_value p hp,value_pencil t p r ht hp hr L hQ,e,hs,map_add,add_assoc] at eq
  exact add_left_cancel eq

lemma twist_path {m : ℕ} {a : Coefficients E n} {f : LoopIso E}
    (h : PathOf (action f) (laurent (m+1) a) false) :
    PathOf (action (twist f)) (laurent m a) false := by
  obtain ⟨H,h0,h1,_⟩ := h
  refine ⟨twist H,?_,?_,by simp⟩
  · intro x w
    apply LinearMap.ext
    intro v
    exact congrArg (fun u : E.Fiber x => z w • u) (LinearMap.congr_fun (h0 x w) v)
  · intro x w
    apply LinearMap.ext
    intro v
    refine (congrArg (fun u : E.Fiber x => z w • u) (LinearMap.congr_fun (h1 x w) v)).trans ?_
    change z w • (((z w)^(m+1))⁻¹ • polynomial a x w v) =
      ((z w)^m)⁻¹ • polynomial a x w v
    rw [pow_succ,mul_inv_rev,← mul_smul,← mul_assoc,mul_inv_cancel₀
      (show z w ≠ 0 from w.coe_ne_zero),one_mul]

lemma twist_cancel (ht : TensorRing t) (hr : BundleGroup.Pulls ContinuousMap.snd r) :
    Function.Injective (fun x : K0 (X × S2) => x + t _ x (r beta)) := by
  intro x y h
  have he := congrArg (fun v => t _ v (r beta)) h
  simp only [map_add,AddMonoidHom.add_apply,ht.assoc,pulled_square t r ht hr,map_zero,add_zero] at he
  change x + t _ x (r beta) = y + t _ y (r beta) at h
  rw [he] at h
  exact add_right_cancel h

lemma twist_expansion (ht : TensorRing t) (hr : BundleGroup.Pulls ContinuousMap.snd r)
    (x y : K0 X) :
    expansion t p r (x,y) + t _ (expansion t p r (x,y)) (r beta) =
      expansion t p r (x,y+x) := by
  change p x + t _ (p y) (r beta) + t _ (p x + t _ (p y) (r beta)) (r beta) =
    p x + t _ (p (y + x)) (r beta)
  simp only [map_add,AddMonoidHom.add_apply,ht.assoc,pulled_square t r ht hr,map_zero,add_zero,
    add_assoc]

/-- Untwist one power at a time. Injectivity of multiplication by the
dual line follows from the square-zero calculation on the sphere. -/
lemma value_laurent (ht : TensorRing t) (hp : BundleGroup.Pulls ContinuousMap.fst p)
    (hr : BundleGroup.Pulls ContinuousMap.snd r)
    {m : ℕ} {a : Coefficients E n} {P : PlaneBundle ℂ X} {f : LoopIso E}
    (h : PathOf (action f) (laurent m a) false) (hP : Minus a P) :
    value f = expansion t p r (ofBundle E,ofBundle P - m • ofBundle E) := by
  induction m generalizing f with
  | zero =>
    have ha := regular_of_path h
    have e : laurent 0 a = action (polyLoop a ha) := by
      funext x w
      rw [laurent,pow_zero,inv_one,one_smul]
      rfl
    rw [e] at h
    rw [zero_smul,sub_zero,value_path h,value_polynomial t p r ht hp hr a ha hP]
  | succ m ih =>
    have e := ih (twist_path h)
    apply twist_cancel t r ht hr
    dsimp only
    rw [← value_twist_add t r ht hr,e,twist_expansion t p r ht hr,add_smul,one_smul,
      ← sub_sub,sub_add_cancel]

end Clutching

theorem inverse : inverseType.{u} := by
  apply inverse_of_expansion
  intro X _ _ _ t ht p r hp hr
  refine ⟨injective t p r ht hp hr,?_⟩
  rintro D _ ⟨E,f,hd,m,n,a,h,P,hP,rfl⟩
  exact (value_laurent t p r ht hp hr h hP).symm.trans (value_of hd)

end IndexGeometry.TOP05.BottInverse
