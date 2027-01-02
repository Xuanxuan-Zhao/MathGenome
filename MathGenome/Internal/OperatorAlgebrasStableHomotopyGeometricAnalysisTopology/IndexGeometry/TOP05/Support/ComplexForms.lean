import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore

noncomputable section
namespace IndexGeometry.TOP05.RealGluing.Forms
open RealSpec RealGluingSpec PlaneBundle Transport Set
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X]
namespace Complexification
variable (V : PlaneBundle ℝ X)

abbrev atlas (i : X) := chart (V.part (V.rank i)) ⟨i,rfl⟩

def domain (i : X) : Set X := Subtype.val '' (atlas V i).baseSet

lemma domain_open (i : X) : IsOpen (domain V i) :=
  (show IsOpen {x | V.rank x = V.rank i} from
    (isOpen_discrete ({V.rank i} : Set ℕ)).preimage V.rank.continuous).isOpenMap_subtype_val
      _ (atlas V i).open_baseSet

lemma center (i : X) : i ∈ domain V i :=
  ⟨⟨i,rfl⟩, FiberBundle.mem_baseSet_trivializationAt _ _ _, rfl⟩

def base (i x : X) (h : x ∈ domain V i) : Level V.rank (V.rank i) :=
  ⟨x, by obtain ⟨y,_,rfl⟩ := h; exact y.property⟩

lemma inside (i x : X) (h : x ∈ domain V i) : base V i x h ∈ (atlas V i).baseSet := by
  obtain ⟨y,hy,rfl⟩ := h
  exact hy

abbrev R (i : X) := Fin (V.rank i) → ℝ
abbrev Cx (i : X) := Fin (V.rank i) → ℂ

def frame (i x : X) (h : x ∈ domain V i) : V.Fiber x ≃ₗ[ℝ] R V i :=
  (atLevel V _ (base V i x h)).trans
    (((atlas V i).continuousLinearEquivAt ℝ _ (inside V i x h)).toLinearEquiv.trans
      (coordinates _ _ (V.dimension (V.rank i))).toLinearEquiv)

lemma frame_cont {T : Type u} [TopologicalSpace T] (i : X) (f : T → X)
    (hf : Continuous f) (h : ∀ a, f a ∈ domain V i) (v : ∀ a, V.Fiber (f a)) :
    Continuous (fun a => V.point (f a) (v a)) ↔
    Continuous (fun a => frame V i (f a) (h a) (v a)) := by
  let b := fun a => base V i (f a) (h a)
  have hb : Continuous b := hf.subtype_mk _
  let p := fun a => (⟨b a, atLevel V _ (b a) (v a)⟩ : (V.part (V.rank i)).Total)
  let e := atlas V i
  let c := coordinates _ _ (V.dimension (V.rank i))
  refine (level_cont V _ b v).trans ?_
  change Continuous p ↔ Continuous (fun a => c (e (p a)).2)
  constructor
  · intro hp
    exact c.continuous.comp (e.continuousOn.comp_continuous hp
      (fun a => e.mem_source.mpr (inside V i _ (h a)))).snd
  · intro hc
    have hd : Continuous (fun a => (e (p a)).2) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
        c.symm.continuous.comp hc
    have he : Continuous (fun a => e (p a)) := by
      apply (hb.prodMk hd).congr
      intro a
      exact (e.apply_eq_prod_continuousLinearEquivAt ℝ _ (inside V i _ (h a)) _).symm
    have hs (a : T) : p a ∈ e.source := e.mem_source.mpr (inside V i _ (h a))
    apply (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous he
      (fun a => e.map_source (hs a))).congr
    exact fun a => e.left_inv (hs a)

section
variable {m n : ℕ}

def extend (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun z k := ⟨A (fun l => (z l).re) k, A (fun l => (z l).im) k⟩
  map_add' z w := by
    have h (p : ℂ → ℝ) (hp : ∀ a b, p (a+b) = p a + p b) :
        A (fun l => p ((z+w) l)) = A (fun l => p (z l)) + A (fun l => p (w l)) := by
      rw [← map_add]
      exact congrArg A (funext fun l => hp _ _)
    funext k
    exact Complex.ext (congrFun (h Complex.re Complex.add_re) k)
      (congrFun (h Complex.im Complex.add_im) k)
  map_smul' c z := by
    let r := fun l => (z l).re
    let s := fun l => (z l).im
    funext k
    apply Complex.ext
    · change A (c.re • r - c.im • s) k = c.re * A r k - c.im * A s k
      rw [map_sub,map_smul,map_smul]; rfl
    · change A (c.re • s + c.im • r) k = c.re * A s k + c.im * A r k
      rw [map_add,map_smul,map_smul]; rfl

def conjugate (n : ℕ) : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) where
  toFun z k := conj (z k)
  map_add' z w := funext fun k => map_add conj (z k) (w k)
  map_smul' c z := funext fun k => map_mul conj c (z k)

lemma commute_conj (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (z : Fin m → ℂ) :
    conjugate n (extend A z) = extend A (conjugate m z) := by
  funext k
  apply Complex.ext
  · rfl
  · change -(A (fun l => (z l).im) k) = A (-(fun l => (z l).im)) k
    rw [map_neg]; rfl

lemma cancel {p : ℕ} (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (Fin p → ℝ)) (z : Fin m → ℂ) :
    extend B.toLinearMap (extend A.toLinearMap z) = extend (A.trans B).toLinearMap z := rfl

lemma undo (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (z : Fin m → ℂ) :
    extend A.symm.toLinearMap (extend A.toLinearMap z) = z := by
  funext k
  exact Complex.ext (congrFun (A.symm_apply_apply (fun l => (z l).re)) k)
    (congrFun (A.symm_apply_apply (fun l => (z l).im)) k)

end

def own (x : X) := frame V x x (center V x)

def move (i x : X) (h : x ∈ domain V i) : R V i ≃ₗ[ℝ] R V x :=
  (frame V i x h).symm.trans (own V x)

open Classical in
def putC (i x : X) : Cx V i →ₗ[ℂ] Cx V x :=
  if h : x ∈ domain V i then extend (move V i x h).toLinearMap else 0

open Classical in
def getC (i x : X) : Cx V x →ₗ[ℂ] Cx V i :=
  if h : x ∈ domain V i then extend (move V i x h).symm.toLinearMap else 0

lemma change (i j : X) (v : Cx V i) :
    ContinuousOn (fun x => getC V j x (putC V i x v)) (domain V i ∩ domain V j) := by
  let T := ↥(domain V i ∩ domain V j)
  let A := fun x : T => ((frame V i x.val x.property.1).symm.trans
    (frame V j x.val x.property.2))
  have ha (w : R V i) : Continuous (fun x : T => A x w) := by
    let s := fun x : T => (frame V i x.val x.property.1).symm w
    apply (frame_cont V j Subtype.val continuous_subtype_val (fun x : T => x.property.2) s).mp
    apply (frame_cont V i Subtype.val continuous_subtype_val (fun x : T => x.property.1) s).mpr
    exact continuous_const.congr fun x =>
      ((frame V i x.val x.property.1).apply_symm_apply w).symm
  have hc : Continuous (fun x : T => extend (A x).toLinearMap v) := by
    apply continuous_pi
    intro k
    have hr := (continuous_apply k).comp (ha (fun l => (v l).re))
    have hi := (continuous_apply k).comp (ha (fun l => (v l).im))
    apply ((Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul (continuous_const (y := Complex.I)))).congr
    exact fun x => Complex.re_add_im (extend (A x).toLinearMap v k)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hc.congr
  intro x
  change extend (A x).toLinearMap v = getC V j x.val (putC V i x.val v)
  rw [getC,putC,dite_eq_left x.property.2]
  simp only [dite_eq_left x.property.1, cancel]
  have he : A x = (move V i x.val x.property.1).trans (move V j x.val x.property.2).symm := by
    ext w
    simp [A,move]
  rw [he]

def bundle : RealBundle (fixed X) where
  F x := { carrier := Cx V x }
  U := domain V
  isOpen := domain_open V
  mem := center V
  put := putC V
  get := getC V
  left i x h z := by
    rw [putC,getC,dite_eq_left h,dite_eq_left h]
    exact undo _ _
  right i x h z := by
    change putC V i x (getC V i x z) = z
    rw [putC,getC,dite_eq_left h,dite_eq_left h]
    exact undo (move V i x h).symm _
  changeChart := change V
  lift x := conjugate (V.rank x)
  square _ z := heq_of_eq (funext fun k => star_star (z k))
  continuous i j z := by
    apply (change V i j (conjugate _ z)).congr
    intro x hx
    symm
    change getC V j x (putC V i x (conjugate _ z)) =
      getC V j x (conjugate _ (putC V i x z))
    rw [putC,dite_eq_left hx.1,commute_conj]

def incl (x : X) : V.Fiber x →ₗ[ℝ] Cx V x where
  toFun v k := own V x v k
  map_add' v w := by funext k; simp
  map_smul' r v := by funext k; simp [Complex.real_smul]

lemma incl_get (i x : X) (h : x ∈ domain V i) (w : V.Fiber x) :
    getC V i x (incl V x w) = fun k => (frame V i x h w k : ℂ) := by
  rw [getC,dite_eq_left h]
  funext k
  apply Complex.ext
  · change frame V i x h ((own V x).symm (own V x w)) k = frame V i x h w k
    rw [LinearEquiv.symm_apply_apply]
  · change (move V i x h).symm (0 : R V x) k = 0
    rw [map_zero]; rfl

lemma fixed_vectors (x : X) (z : Cx V x) :
    conjugate _ z = z ↔ ∃ w, incl V x w = z := by
  constructor
  · intro h
    refine ⟨(own V x).symm (fun k => (z k).re), ?_⟩
    funext k
    apply Complex.ext
    · exact congrFun ((own V x).apply_symm_apply (fun l => (z l).re)) k
    · have he : -(z k).im = (z k).im := congrArg Complex.im (congrFun h k)
      change 0 = (z k).im
      linarith
  · rintro ⟨w,rfl⟩
    exact funext fun k => Complex.conj_ofReal _

lemma split_eq (x : X) (a b : V.Fiber x) (k : Fin (V.rank x)) :
    (incl V x a + Complex.I • incl V x b) k = ⟨own V x a k, own V x b k⟩ := by
  change (own V x a k : ℂ) + Complex.I * (own V x b k : ℂ) = _
  apply Complex.ext <;> simp

lemma split_bijective (x : X) :
    Function.Bijective (fun p : V.Fiber x × V.Fiber x =>
      incl V x p.1 + Complex.I • incl V x p.2) := by
  constructor
  · intro a b h
    have he (k : Fin (V.rank x)) := congrFun h k
    simp only [split_eq] at he
    exact Prod.ext ((own V x).injective (funext fun k => congrArg Complex.re (he k)))
      ((own V x).injective (funext fun k => congrArg Complex.im (he k)))
  · intro z
    refine ⟨((own V x).symm (fun k => (z k).re), (own V x).symm (fun k => (z k).im)), ?_⟩
    funext k
    simp only [split_eq, LinearEquiv.apply_symm_apply]

lemma local_criterion {T : Type u} [TopologicalSpace T] (f : C(T,X))
    (v : ∀ a, V.Fiber (f a)) (i : X) :
    ContinuousOn (fun a => V.point (f a) (v a)) (f ⁻¹' domain V i) ↔
    ContinuousOn (fun a => getC V i (f a) (incl V (f a) (v a))) (f ⁻¹' domain V i) := by
  let D := ↥(f ⁻¹' domain V i)
  let w := fun a : D => frame V i (f a.val) a.property (v a.val)
  rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  refine (frame_cont V i (fun a : D => f a.val) (f.continuous.comp continuous_subtype_val)
    (fun a => a.property) (fun a => v a.val)).trans ?_
  change Continuous w ↔ Continuous (fun a : D =>
    getC V i (f a.val) (incl V (f a.val) (v a.val)))
  constructor
  · intro h
    apply continuous_pi
    intro k
    apply (Complex.continuous_ofReal.comp ((continuous_apply k).comp h)).congr
    exact fun a => (congrFun (incl_get V i _ a.property (v a.val)) k).symm
  · intro h
    apply continuous_pi
    intro k
    apply (Complex.continuous_re.comp ((continuous_apply k).comp h)).congr
    exact fun a => congrArg Complex.re (congrFun (incl_get V i _ a.property (v a.val)) k)

def form : Form V (bundle V) where
  j := incl V
  fixed_iff := fixed_vectors V
  decomp := split_bijective V
  topology f v := by
    constructor
    · exact fun h i => (local_criterion V f v i).mp h.continuousOn
    · intro h
      apply continuous_iff_continuousAt.mpr
      intro a
      exact ((local_criterion V f v (f a)).mpr (h (f a))).continuousAt
        (((domain_open V (f a)).preimage f.continuous).mem_nhds (center V (f a)))

end Complexification

theorem complexForms [T2Space X] [CompactSpace X] (V : PlaneBundle ℝ X) :
    ∃ E, Nonempty (Form V E) :=
  ⟨Complexification.bundle V, ⟨Complexification.form V⟩⟩

end IndexGeometry.TOP05.RealGluing.Forms
