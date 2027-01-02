import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore

noncomputable section
namespace IndexGeometry.TOP05.RealGluing.Forms
open RealSpec RealGluingSpec Filter Topology Set JointTopology
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] (E : RealBundle (fixed X))

namespace Atlas
def rank : C(X,ℕ) where
  toFun x := Module.finrank ℂ (E.F x)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := Module.finrank ℂ (E.F x))).congr
    filter_upwards [(E.isOpen x).mem_nhds (E.mem x)] with y hy
    exact (frame E x y hy).finrank_eq

abbrev Base (n : ℕ) := Level (rank E) n
abbrev R (n : ℕ) := Fin n → ℝ
abbrev Chart (n : ℕ) := Morph (trivial (fixed X) n) E
variable {E} {n : ℕ}

lemma existsChart [T2Space X] [CompactSpace X] (i : Base E n) :
    ∃ m : Chart E n, Function.Bijective (m.m i.val) := by
  let A : Locus (fixed X) := ⟨{i.val},isClosed_singleton,fun _ h => h⟩
  have : Subsingleton A.set := inferInstanceAs (Subsingleton ({i.val} : Set X))
  have hh (x : A.set) : Module.finrank ℂ (E.F x.val) = n := by
    rw [show x.val = i.val from x.property]
    exact i.property
  choose e he using fun x : A.set => fixedFrame E x.val n (hh x)
  let a : Seam (trivial (fixed X) n) E A := {
    e := e
    real := fun x v => (he x v).symm
    cont := fun _ _ _ => continuous_of_discreteTopology.continuousOn
    back := fun _ _ _ => continuous_of_discreteTopology.continuousOn }
  obtain ⟨m,_,hs,_,_,hb,_⟩ := extensionCore A _ _ a
  exact ⟨m,hb _ (hs rfl)⟩

def inv (m : Chart E n) (x : X) : E.F x →ₗ[ℂ] Vec n := by
  classical
  exact if h : Function.Bijective (m.m x) then
    (LinearEquiv.ofBijective (m.m x) h).symm.toLinearMap else 0

lemma inv_eq (m : Chart E n) (x : X) (h : Function.Bijective (m.m x)) :
    inv m x = (LinearEquiv.ofBijective (m.m x) h).symm.toLinearMap := by
  classical
  exact dite_eq_left h

lemma left (m : Chart E n) (x : X) (h : Function.Bijective (m.m x)) (v : Vec n) :
    inv m x (m.m x v) = v := by
  rw [inv_eq m x h]
  exact (LinearEquiv.ofBijective (m.m x) h).symm_apply_apply v

lemma right (m : Chart E n) (x : X) (h : Function.Bijective (m.m x)) (v : E.F x) :
    m.m x (inv m x v) = v := by
  rw [inv_eq m x h]
  exact (LinearEquiv.ofBijective (m.m x) h).apply_symm_apply v

def inc (n : ℕ) : R n →ₗ[ℝ] Vec n where
  toFun v j := v j
  map_add' _ _ := funext fun _ => Complex.ofReal_add _ _
  map_smul' _ _ := funext fun _ => by simp [Complex.real_smul]

def re (n : ℕ) : Vec n →ₗ[ℝ] R n :=
  LinearMap.pi fun j => Complex.reLm.comp (LinearMap.proj j)

def put (m : Chart E n) (x : X) : R n →ₗ[ℝ] E.F x :=
  ((m.m x).restrictScalars ℝ).comp (inc n)

def get (m : Chart E n) (x : X) : E.F x →ₗ[ℝ] R n :=
  (re n).comp ((inv m x).restrictScalars ℝ)

lemma fixed_put (m : Chart E n) (x : X) (v : R n) :
    tau E x (put m x v) = put m x v := by
  rw [show put m x v = m.m x (inc n v) from rfl, show tau E x _ = _ from
    (m.real x (inc n v)).symm]
  exact congrArg (m.m x) (funext fun j => Complex.conj_ofReal (v j))

lemma get_put (m : Chart E n) (x : X) (h : Function.Bijective (m.m x)) (v : R n) :
    get m x (put m x v) = v := by
  change re n (inv m x (m.m x (inc n v))) = v
  rw [left m x h]
  rfl

lemma put_get (m : Chart E n) (x : X) (h : Function.Bijective (m.m x))
    (v : E.F x) (hv : tau E x v = v) : put m x (get m x v) = v := by
  have eq : (trivial (fixed X) n).lift x (inv m x v) = inv m x v := by
    apply h.1
    exact (m.real x _).trans (by rw [right m x h]; exact hv)
  have he : inc n (get m x v) = inv m x v :=
    funext fun j => Complex.conj_eq_iff_re.mp (congrFun eq j)
  exact (congrArg (m.m x) he).trans (right m x h v)

def backMatrix (m : Chart E n) (i y : X) : E.F i →L[ℂ] Vec n :=
  ((inv m y).comp (E.put i y)).toContinuousLinearMap

lemma backAt (m : Chart E n) (i x : X) (hi : x ∈ E.U i)
    (h : Function.Bijective (m.m x)) : ContinuousAt (backMatrix m i) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  apply inverseAt (D := (trivial (fixed X) n).F i) (H := E.F i)
    (matrix m i i) (matrixAt m i i x (mem_univ _) hi)
    (fun y w => inv m y (E.put i y w)) _ v
  filter_upwards [(E.isOpen i).mem_nhds hi,(open_bijective m).mem_nhds h] with y hy hb
  refine ⟨matEquiv m i i y (mem_univ _) hy hb,rfl,fun w => ?_⟩
  rw [inv_eq m y hb]
  rfl

variable {T : Type u} [TopologicalSpace T] {f : T → X} {a : T}

lemma cont_get (m : Chart E n) (v : ∀ b, E.F (f b)) (i : X)
    (hf : ContinuousAt f a) (hi : f a ∈ E.U i) (h : Function.Bijective (m.m (f a)))
    (hv : ContinuousAt (fun b => E.get i (f b) (v b)) a) :
    ContinuousAt (fun b => get m (f b) (v b)) a := by
  apply ((re n).toContinuousLinearMap.continuous.continuousAt.comp
    (((backAt m i _ hi h).comp hf).clm_apply hv)).congr
  filter_upwards [hf ((E.isOpen i).mem_nhds hi)] with b hb
  change re n (inv m (f b) (E.put i (f b) (E.get i (f b) (v b)))) = _
  rw [E.right i _ hb]
  rfl

lemma cont_put (m : Chart E n) (v : T → R n) (i : X)
    (hf : ContinuousAt f a) (hi : f a ∈ E.U i) (hv : ContinuousAt v a) :
    ContinuousAt (fun b => E.get i (f b) (put m (f b) (v b))) a :=
  ((matrixAt m i i _ (mem_univ _) hi).comp hf).clm_apply
    ((inc n).toContinuousLinearMap.continuous.continuousAt.comp hv)

def transition (m l : Chart E n) (x : Base E n) : R n →L[ℝ] R n :=
  ((get l x.val).comp (put m x.val)).toContinuousLinearMap

variable [T2Space X] [CompactSpace X]

def chosen (i : Base E n) : Chart E n := (existsChart i).choose

lemma good (i : Base E n) : Function.Bijective ((chosen i).m i.val) :=
  (existsChart i).choose_spec

variable (E) (n)
/-- On a rank level, use the real restrictions of all locally invertible equivariant frames. -/
def core : VectorBundleCore ℝ (Base E n) (R n) (Chart E n) where
  baseSet m := {x | Function.Bijective (m.m x.val)}
  isOpen_baseSet m := (open_bijective m).preimage continuous_subtype_val
  indexAt := chosen
  mem_baseSet_at := good
  coordChange := transition
  coordChange_self m x hx := get_put m x.val hx
  continuousOn_coordChange m l := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_clm_apply.mpr
    intro v
    exact cont_get l (fun y : Base E n => put m y.val v) x.val
      continuous_subtype_val.continuousAt (E.mem _) hx.2
      (cont_put m (fun _ => v) _ continuous_subtype_val.continuousAt (E.mem _) continuousAt_const)
  coordChange_comp m l k x hx v :=
    congrArg (get k x.val) (put_get l x.val hx.1.2 _ (fixed_put m x.val v))

def part : VBundle ℝ (Base E n) where
  F := R n
  E := (core E n).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (R n))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℝ (R n))

def plane : PlaneBundle ℝ X where
  rank := rank E
  part k := part E k
  dimension k := by change Module.finrank ℝ (Fin k → ℝ) = k; simp

variable {E n}
lemma levelAt (g : T → Base E n) (v : T → R n) (hg : Continuous g) (a : T) :
    ContinuousAt (fun b => (⟨g b,v b⟩ : (part E n).Total)) a ↔
      ∀ i, (g a).val ∈ E.U i → ContinuousAt
        (fun b => E.get i (g b).val (put (chosen (g b)) (g b).val (v b))) a := by
  let m := chosen (g a)
  let w := fun b => put (chosen (g b)) (g b).val (v b)
  let z := fun b => get m (g b).val (w b)
  have hf : ContinuousAt (fun b => (g b).val) a :=
    (continuous_subtype_val.comp hg).continuousAt
  rw [FiberBundle.continuousAt_totalSpace]
  change ContinuousAt g a ∧ ContinuousAt z a ↔ _
  constructor
  · rintro ⟨_,hz⟩ i hi
    apply (cont_put m z i hf hi hz).congr
    filter_upwards [hf ((open_bijective m).mem_nhds (good (g a)))] with b hb
    exact congrArg (E.get i (g b).val) (put_get m _ hb _ (fixed_put _ _ _))
  · intro h
    exact ⟨hg.continuousAt,cont_get m w (g a).val hf (E.mem _) (good _) (h _ (E.mem _))⟩

def embed (E : RealBundle (fixed X)) (x : X) : (plane E).Fiber x →ₗ[ℝ] E.F x :=
  put (chosen (E := E) (n := rank E x) ⟨x,rfl⟩) x

lemma transport (x : X) (v : (plane E).Fiber x) (h : rank E x = n) :
    ∃ w : R n, (plane E).point x v =
      Sigma.mk n (⟨⟨x,h⟩,w⟩ : (part E n).Total) ∧
      embed E x v = put (chosen (E := E) (n := n) ⟨x,h⟩) x w := by
  subst n
  exact ⟨v,rfl,rfl⟩


lemma restrictAt {Y : Type*} [TopologicalSpace Y] (p : T → Y)
    {s : Set T} (hs : IsOpen s) (ha : a ∈ s) :
    ContinuousAt p a ↔ ContinuousAt (fun b : s => p b.val) ⟨a,ha⟩ :=
  (show ContinuousAt p a ↔ ContinuousWithinAt p s a from
    ⟨fun h => h.continuousWithinAt,fun h => h.continuousAt (hs.mem_nhds ha)⟩).trans
    (continuousWithinAt_iff_continuousAt_domRestrict p ha)

/-- Restrict to the open rank level through the test point before applying the chart criterion. -/
lemma pointAt (f : C(T,X)) (v : ∀ b, (plane E).Fiber (f b)) (a : T) :
    ContinuousAt (fun b => (plane E).point (f b) (v b)) a ↔
      ∀ i, f a ∈ E.U i → ContinuousAt
        (fun b => E.get i (f b) (embed E (f b) (v b))) a := by
  let k := rank E (f a)
  let s := {b | rank E (f b) = k}
  have hs : IsOpen s := (isOpen_discrete ({k} : Set ℕ)).preimage
    ((rank E).continuous.comp f.continuous)
  have ha : a ∈ s := rfl
  let g : s → Base E k := fun b => ⟨f b.val,b.property⟩
  have hg : Continuous g := (f.continuous.comp continuous_subtype_val).subtype_mk _
  choose w hp he using fun b : s => transport (E := E) (n := k) (f b.val) (v b.val) b.property
  rw [restrictAt _ hs ha]
  simp_rw [hp]
  let incl : (part E k).Total → (plane E).Total := @Sigma.mk ℕ (fun j => (part E j).Total) k
  have hi : IsOpenEmbedding incl := IsOpenEmbedding.sigmaMk (σ := fun j => (part E j).Total) (i := k)
  have eq := hi.isEmbedding.isInducing.continuousAt_iff
    (f := fun b : s => (⟨g b,w b⟩ : (part E k).Total)) (x := ⟨a,ha⟩)
  refine eq.symm.trans ((levelAt g w hg ⟨a,ha⟩).trans ?_)
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [restrictAt (fun b => E.get i (f b) (embed E (f b) (v b))) hs ha]
  simp_rw [he]
  rfl

def equiv (E : RealBundle (fixed X)) (x : X) :
    (plane E).Fiber x ≃ₗ[ℝ] invariant E x := by
  let i : Base E (rank E x) := ⟨x,rfl⟩
  let L := (embed E x).codRestrict (invariant E x) (fun v => fixed_put (chosen i) x v)
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro v w h
    have he : put (chosen i) x v = put (chosen i) x w := congrArg Subtype.val h
    exact (get_put (chosen i) x (good i) v).symm.trans
      ((congrArg (get (chosen i) x) he).trans (get_put (chosen i) x (good i) w))
  · intro v
    exact ⟨get (chosen i) x v.val,Subtype.ext (put_get _ x (good i) _ v.property)⟩

def form (E : RealBundle (fixed X)) : Form (plane E) E where
  j := embed E
  fixed_iff x v := by
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (equiv E x).surjective ⟨v,h⟩
      exact ⟨w,congrArg Subtype.val hw⟩
    · rintro ⟨w,rfl⟩
      exact ((equiv E x) w).property
  decomp x := (((equiv E x).prodCongr (equiv E x)).trans (decompose E x)).bijective
  topology := by
    intro T _ f v
    rw [continuous_iff_continuousAt]
    constructor
    · intro h i a ha
      exact ((pointAt f v a).mp (h a) i ha).continuousWithinAt
    · intro h a
      apply (pointAt f v a).mpr
      intro i hi
      exact (h i).continuousAt (((E.isOpen i).preimage f.continuous).mem_nhds hi)

end Atlas

theorem realForms : realFormsType.{u} := by
  intro X _ _ _ E
  exact ⟨Atlas.plane E,⟨Atlas.form E⟩⟩

end IndexGeometry.TOP05.RealGluing.Forms
