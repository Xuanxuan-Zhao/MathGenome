import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDBundles
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.Complex.Basic

noncomputable section
open scoped Manifold ContDiff Matrix
open Set
namespace IndexGeometry.GEO12.ASD.BundleConstruction
open Gauge Geometry
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r} {P : Principal M G}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4}

lemma mulLocal {u : Loc M r k} (hu : AdjointForm P u)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    AdjointForm P (fun a y => f y • u a y) := by
  obtain ⟨l,t⟩ := hu
  refine ⟨fun a => ⟨?_,?_⟩,?_⟩
  · intro W hw sub X hx i j
    exact (hf.mono (subset_univ W)).smul ((l a).1 W hw sub X hx i j)
  · intro y hy v
    exact G.lie.smul_mem _ ((l a).2 y hy v)
  · intro a b y hy v
    change f y • u b y v = _ * (f y • u a y v) * _
    rw [t a b y hy v, mul_smul_comm, smul_mul_assoc]

lemma stable {V : Submodule ℝ (Loc M r k)} (s : Sections P V) : Stable V := by
  intro f hf u
  obtain ⟨l,z⟩ := (s _).mp u.property
  exact (s _).mpr ⟨mulLocal l hf,fun a y hy => by rw [z a y hy, smul_zero]⟩

lemma stablePlus {W : Submodule ℝ (Loc M r 2)} (s : PlusSections P g o dim W) :
    Stable W := by
  intro f hf u
  obtain ⟨l,z,d⟩ := (s _).mp u.property
  refine (s _).mpr ⟨mulLocal l hf,fun a y hy => by rw [z a y hy, smul_zero],?_⟩
  intro a y hy b hb
  simp only [smul_apply, d a y hy b hb]
  exact smul_comm _ _ _

variable {n : ℕ}
abbrev R (n : ℕ) := Fin n → ℝ
abbrev C (n : ℕ) := Fin n → ℂ

def pack : (R n × R n) ≃+ C n where
  toFun z i := ⟨z.1 i, z.2 i⟩
  invFun z := (fun i => (z i).re,fun i => (z i).im)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def extend (L : R n ≃ₗ[ℝ] R n) : C n ≃ₗ[ℂ] C n where
  toFun z := pack (L (fun i => (z i).re), L (fun i => (z i).im))
  invFun z := pack (L.symm (fun i => (z i).re), L.symm (fun i => (z i).im))
  left_inv z := by
    change pack (L.symm (L _), L.symm (L _)) = z
    rw [L.symm_apply_apply, L.symm_apply_apply]
    rfl
  right_inv z := by
    change pack (L (L.symm _), L (L.symm _)) = z
    rw [L.apply_symm_apply, L.apply_symm_apply]
    rfl
  map_add' z w := by
    change pack (L ((pack.symm z).1 + (pack.symm w).1), L ((pack.symm z).2 + (pack.symm w).2)) = _
    rw [map_add,map_add]
    rfl
  map_smul' c z := by
    let a := (pack.symm z).1
    let b := (pack.symm z).2
    change pack (L (c.re • a - c.im • b), L (c.re • b + c.im • a)) = _
    rw [map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    rfl

lemma smoothPack {U : Set M} {a b : M → ℝ}
    (ha : ScalarOn M U a) (hb : ScalarOn M U b) :
    ScalarOn M U (fun x => (⟨a x,b x⟩ : ℂ)) := by
  have e : (fun x => (⟨a x,b x⟩ : ℂ)) = (fun x => a x • (1 : ℂ) + b x • Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [e]
  exact (ha.smul contMDiffOn_const).add (hb.smul contMDiffOn_const)

variable (B : SmoothBundle M ℝ)

def complexify : SmoothBundle M ℂ where
  rank := B.rank
  fiber _ := C B.rank
  patch := B.patch
  opened := B.opened
  covers := B.covers
  coord a x := extend ((B.coord x x).symm.trans (B.coord a x))
  transition a b v i := by
    let u := (pack.symm v).1
    let w := (pack.symm v).2
    change ScalarOn M _ (fun x => (⟨B.coord a x ((B.coord x x).symm
      (B.coord x x ((B.coord b x).symm u))) i, B.coord a x ((B.coord x x).symm
      (B.coord x x ((B.coord b x).symm w))) i⟩ : ℂ))
    simp only [LinearEquiv.symm_apply_apply]
    exact smoothPack (B.transition a b u i) (B.transition a b w i)

def fiberDouble (x : M) : Doubling (B.fiber x) ((complexify B).fiber x) where
  equiv := ((B.coord x x).toAddEquiv.prodCongr (B.coord x x).toAddEquiv).trans pack
  scale t z := by
    change pack (B.coord x x (t • z.1), B.coord x x (t • z.2)) = (t : ℂ) • pack (B.coord x x z.1,B.coord x x z.2)
    rw [map_smul,map_smul]
    funext i
    apply Complex.ext <;> simp [pack]
  rotate a b := by
    change pack (B.coord x x (-b), B.coord x x a) = Complex.I • pack (B.coord x x a,B.coord x x b)
    rw [map_neg]
    funext i
    apply Complex.ext <;> simp [pack]

abbrev decode (x : M) := (fiberDouble B x).equiv.symm

lemma coord_decode (a x : M) (z : (complexify B).fiber x) (i : Fin B.rank) :
    (complexify B).coord a x z i =
      ⟨B.coord a x (decode B x z).1 i,B.coord a x (decode B x z).2 i⟩ := rfl

lemma section_iff {U : Set M} (s : ∀ x, (complexify B).fiber x) :
    (complexify B).SectionOn U s ↔
      B.SectionOn U (fun x => (decode B x (s x)).1) ∧
      B.SectionOn U (fun x => (decode B x (s x)).2) := by
  constructor
  · intro h
    constructor
    · intro a i
      exact ContMDiffOn.clm_apply (contMDiffOn_const (c := Complex.reCLM)) (h a i)
    · intro a i
      exact ContMDiffOn.clm_apply (contMDiffOn_const (c := Complex.imCLM)) (h a i)
  · rintro ⟨h,k⟩ a i
    exact smoothPack (h a i) (k a i)

def encodeSections (z : B.sections × B.sections) : (complexify B).sections :=
  ⟨fun x => (fiberDouble B x).equiv (z.1.val x,z.2.val x), by
    apply (section_iff B _).mpr
    simp only [decode,AddEquiv.symm_apply_apply]
    exact ⟨z.1.property,z.2.property⟩⟩

def sectionDouble : Doubling B.sections (complexify B).sections where
  equiv := {
    toFun := encodeSections B
    invFun := fun s =>
      (⟨_,((section_iff B s.val).mp s.property).1⟩,⟨_,((section_iff B s.val).mp s.property).2⟩)
    left_inv := by
      intro z
      apply Prod.ext <;> apply Subtype.ext <;> funext x
      · exact congrArg Prod.fst ((fiberDouble B x).equiv.symm_apply_apply (z.1.val x,z.2.val x))
      · exact congrArg Prod.snd ((fiberDouble B x).equiv.symm_apply_apply (z.1.val x,z.2.val x))
    right_inv := by
      intro s
      apply Subtype.ext
      funext x
      exact (fiberDouble B x).equiv.apply_symm_apply (s.val x)
    map_add' := by
      intro z w
      apply Subtype.ext
      funext x
      exact map_add (fiberDouble B x).equiv (z.1.val x,z.2.val x) (w.1.val x,w.2.val x) }
  scale t z := by
    apply Subtype.ext
    funext x
    exact (fiberDouble B x).scale t (z.1.val x,z.2.val x)
  rotate a b := by
    apply Subtype.ext
    funext x
    exact (fiberDouble B x).rotate (a.val x) (b.val x)


variable {B} (h : B.Metric)

lemma herm_mk {A : Type} (p : A → A → ℝ) (z w : A × A) :
    hermitianExtension p z w =
    ⟨p z.1 w.1 + p z.2 w.2,p z.2 w.1 - p z.1 w.2⟩ := by
  apply Complex.ext <;> simp [hermitianExtension]

lemma decode_smul (x : M) (c : ℂ) (z : (complexify B).fiber x) :
    decode B x (c • z) =
      c.re • decode B x z + c.im • (-(decode B x z).2,(decode B x z).1) := by
  apply (fiberDouble B x).equiv.injective
  rw [map_add, (fiberDouble B x).scale, (fiberDouble B x).scale,
    (fiberDouble B x).rotate]
  simp only [Prod.mk.eta,decode, AddEquiv.apply_symm_apply, ← mul_smul, ← add_smul, Complex.re_add_im]

lemma hzero (x : M) (a : B.fiber x) : h.h x 0 a = 0 := by
  simpa using h.linear x 0 a a

lemma hneg (x : M) (a b : B.fiber x) : h.h x (-a) b = -h.h x a b := by
  simpa using h.linear x (-1) a b

lemma hnonneg (x : M) (a : B.fiber x) : 0 ≤ h.h x a a := by
  by_cases e : a = 0
  · rw [e,hzero]
  · exact le_of_lt (show 0 < h.h x a a from h.positive x a e)

def metric (h : B.Metric) : (complexify B).Metric where
  h x z w := hermitianExtension (h.h x) (decode B x z) (decode B x w)
  add x z w t := by
    simp only [map_add,herm_mk, Prod.fst_add,Prod.snd_add,h.add]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im] <;> ring
  linear x c z w := by
    simp only [decode_smul,herm_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      h.add,h.linear,hneg]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> ring
  hermitian x z w := by
    have sym : ∀ a b, h.h x b a = h.h x a b := fun a b => by simpa using h.hermitian x a b
    rw [herm_mk,herm_mk]
    apply Complex.ext <;> simp [sym]
  positive x z hz := by
    rw [herm_mk]
    let a := decode B x z
    change 0 < h.h x a.1 a.1 + h.h x a.2 a.2
    by_cases ha : a.1 = 0
    · have hb : a.2 ≠ 0 := by
        intro hb
        apply hz
        apply (decode B x).injective
        rw [map_zero]
        exact Prod.ext ha hb
      exact add_pos_of_nonneg_of_pos (hnonneg h x _) (show 0 < h.h x a.2 a.2 from h.positive x _ hb)
    · exact add_pos_of_pos_of_nonneg (show 0 < h.h x a.1 a.1 from h.positive x _ ha) (hnonneg h x _)
  smooth U hu s t hs ht := by
    obtain ⟨sa,sb⟩ := (section_iff B _).mp hs
    obtain ⟨ta,tb⟩ := (section_iff B _).mp ht
    simp only [herm_mk]
    exact smoothPack ((h.smooth U hu _ _ sa ta).add (h.smooth U hu _ _ sb tb))
      (by
        simp only [sub_eq_add_neg]
        apply (h.smooth U hu _ _ sb ta).add
        apply ((contMDiffOn_const (I := M.model) (I' := 𝓘(ℝ,ℝ)) (c := (-1 : ℝ))).smul
          (h.smooth U hu _ _ sa tb)).congr
        intro x _
        simp)

lemma metric_eval (x : M) (z w : B.fiber x × B.fiber x) :
    (metric h).h x ((fiberDouble B x).equiv z) ((fiberDouble B x).equiv w) =
      hermitianExtension (h.h x) z w := by
  simp only [metric,decode,AddEquiv.symm_apply_apply]


variable {A A' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    {D : M → Type} [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    {ev : ∀ x, A → D x} {p : M → A → A → ℝ}

def precompose {H : Type} [AddCommGroup H] [Module ℂ H]
    (d : Doubling A' H) (L : A ≃ₗ[ℝ] A') : Doubling A H where
  equiv := (L.toAddEquiv.prodCongr L.toAddEquiv).trans d.equiv
  scale t z := by
    change d.equiv (L (t • z.1),L (t • z.2)) = (t : ℂ) • d.equiv (L z.1,L z.2)
    rw [map_smul,map_smul]
    exact d.scale t (L z.1,L z.2)
  rotate a b := by
    change d.equiv (L (-b),L a) = Complex.I • d.equiv (L a,L b)
    rw [map_neg,d.rotate]

structure RealModel (D : M → Type) [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    (ev : ∀ x, A → D x) (p : M → A → A → ℝ) where
  base : SmoothBundle M ℝ
  sections : A ≃ₗ[ℝ] base.sections
  fiber : ∀ x, D x ≃ₗ[ℝ] base.fiber x
  eval : ∀ x a, (sections a).val x = fiber x (ev x a)
  inner : base.Metric
  pairing : ∀ x a b, inner.h x ((sections a).val x) ((sections b).val x) = p x a b

namespace RealModel
variable (T : RealModel D ev p)
def globalDouble := precompose (sectionDouble T.base) T.sections
def localDouble (x : M) := precompose (fiberDouble T.base x) (T.fiber x)

lemma evaluation (x : M) (a b : A) :
    (T.globalDouble.equiv (a,b)).val x = (T.localDouble x).equiv (ev x a,ev x b) := by
  change (fiberDouble T.base x).equiv ((T.sections a).val x,(T.sections b).val x) = _
  rw [T.eval,T.eval]
  rfl

lemma multiply (x : M) (a b c d : A) (t : ℝ)
    (ha : ev x c = t • ev x a) (hb : ev x d = t • ev x b) :
    (T.globalDouble.equiv (c,d)).val x = (t : ℂ) • (T.globalDouble.equiv (a,b)).val x := by
  rw [T.evaluation,T.evaluation,ha,hb]
  exact (T.localDouble x).scale t (ev x a,ev x b)

lemma pairingComplex (x : M) (z w : A × A) :
    (metric T.inner).h x ((T.globalDouble.equiv z).val x) ((T.globalDouble.equiv w).val x) =
      hermitianExtension (p x) z w := by
  change (metric T.inner).h x
    ((fiberDouble T.base x).equiv ((T.sections z.1).val x,(T.sections z.2).val x))
    ((fiberDouble T.base x).equiv ((T.sections w.1).val x,(T.sections w.2).val x)) = _
  rw [metric_eval]
  simp only [hermitianExtension,T.pairing]

include T in
lemma continuous (a b : A) : Continuous (fun x => p x a b) := by
  have hs := T.inner.smooth univ isOpen_univ _ _ (T.sections a).property (T.sections b).property
  simp only [T.pairing] at hs
  exact (contMDiffOn_univ.mp hs).continuous
end RealModel


def lieFiber (G : StructureGroup r) (k : ℕ) (x : M) :
    Submodule ℝ (FormAt x (Mat r) k) where
  carrier := {b | ∀ v, b v ∈ G.lie}
  zero_mem' _ := G.lie.zero_mem
  add_mem' ha hb v := G.lie.add_mem (ha v) (hb v)
  smul_mem' c _ ha v := G.lie.smul_mem c (ha v)

def plusFiber (G : StructureGroup r) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (x : M) : Submodule ℝ (FormAt x (Mat r) 2) where
  carrier := {b | (∀ v, b v ∈ G.lie) ∧ SD g o dim b}
  zero_mem' := ⟨fun _ => G.lie.zero_mem,fun b hb => by simp⟩
  add_mem' ha hb := by
    refine ⟨fun v => G.lie.add_mem (ha.1 v) (hb.1 v),fun b h => ?_⟩
    simp only [add_apply,ha.2 b h,hb.2 b h,smul_add]
  smul_mem' c _ ha := by
    refine ⟨fun v => G.lie.smul_mem c (ha.1 v),fun b h => ?_⟩
    simp only [smul_apply,ha.2 b h]
    exact smul_comm _ _ _

variable {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

def evalLie {S : Submodule ℝ (Loc M r k)} (s : Sections P S)
    (x : M) (u : S) : lieFiber G k x :=
  ⟨u.val x x, (((s _).mp u.property).1.1 x).2 x (P.covers x)⟩

def evalPlus (s : PlusSections P g o dim W) (x : M) (u : W) : plusFiber G g o dim x :=
  ⟨u.val x x, (((s _).mp u.property).1.1 x).2 x (P.covers x),
    ((s _).mp u.property).2.2 x x (P.covers x)⟩

abbrev SourceModel (g : RiemannianMetric M) (sv : Sections P V) :=
  RealModel (fun x => ↥(lieFiber G 1 x)) (evalLie sv) (diagPair g G)

abbrev TargetModel (su : Sections P U) (sw : PlusSections P g o dim W) :=
  RealModel (fun x => ↥(lieFiber G 0 x) × ↥(plusFiber G g o dim x))
    (fun x (a : U × W) => (evalLie su x a.1,evalPlus sw x a.2))
    (fun x a b => diagPair g G x a.1 b.1 + diagPair g G x a.2 b.2)

lemma diag_zero {S : Submodule ℝ (Loc M r k)} (x : M) :
    diagPair g G x (0 : S) 0 = 0 := by
  simp [diagPair,formPair,show (0 : S).val x x = 0 from rfl]

def assemble (su : Sections P U) (sv : Sections P V) (sw : PlusSections P g o dim W)
    (L : SourceModel g sv) (T : TargetModel su sw) : BundleModels P g o dim U V W where
  E := complexify L.base
  F := complexify T.base
  e := L.globalDouble
  j := T.globalDouble
  Ux := lieFiber G 0
  Vx := lieFiber G 1
  Wx := plusFiber G g o dim
  fiberU _ _ := Iff.rfl
  fiberV _ _ := Iff.rfl
  fiberW _ _ := Iff.rfl
  ex := L.localDouble
  jx := T.localDouble
  evalU x u := (evalLie su x u).property
  evalV x u := (evalLie sv x u).property
  evalW x u := (evalPlus sw x u).property
  evalE := L.evaluation
  evalF x a b c d := T.evaluation x (a,b) (c,d)
  stableU := stable su
  stableV := stable sv
  stableW := stablePlus sw
  mulE f hf a b x := L.multiply x a b _ _ (f x) rfl rfl
  mulF f hf a b c d x := T.multiply x (a,b) (c,d) _ _ (f x) rfl rfl
  hE := metric L.inner
  hF := metric T.inner
  metricE := L.pairingComplex
  metricF := T.pairingComplex
  continuousU a b := by simpa only [diag_zero,add_zero] using T.continuous (a,0) (b,0)
  continuousV := L.continuous
  continuousW a b := by simpa only [diag_zero,zero_add] using T.continuous (0,a) (0,b)

def AtZero (c : ℝ → Mat r) (a : Mat r) :=
  ∀ i j, ContDiff ℝ ∞ (fun t => c t i j) ∧ HasDerivAt (fun t => c t i j) (a i j) 0

lemma AtZero.const (a : Mat r) : AtZero (fun _ => a) 0 :=
  fun _ _ => ⟨contDiff_const,hasDerivAt_const _ _⟩

lemma AtZero.mul {c d : ℝ → Mat r} {a b : Mat r} (hc : AtZero c a) (hd : AtZero d b) :
    AtZero (fun t => c t * d t) (a * d 0 + c 0 * b) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  constructor
  · exact ContDiff.sum fun k _ => (hc i k).1.mul (hd k j).1
  · exact HasDerivAt.fun_sum (A := fun k t => c t i k * d t k j) fun k _ =>
      (hc i k).2.mul (hd k j).2

lemma conjugate_mem {a U : Mat r} (ha : a ∈ G.lie) (hU : U ∈ G.carrier) :
    Uᴴ * a * U ∈ G.lie := by
  obtain ⟨c,hc,mem,hd⟩ := (G.velocity a).mp ha
  refine (G.velocity _).mpr ⟨fun t => Uᴴ * c t * U,?_,?_,?_⟩
  · simp only [hc,mul_one,(G.unitary U hU).1]
  · exact fun t => G.mul _ (G.mul _ (G.inv _ hU) _ (mem t)) _ hU
  · simpa [AtZero] using (((AtZero.const Uᴴ).mul (show AtZero c a from hd)).mul (AtZero.const U))


def conjMap (u : Mat r) : Module.End ℝ (Mat r) where
  toFun z := uᴴ * z * u
  map_add' a b := by rw [mul_add,add_mul]
  map_smul' c a := by rw [mul_smul_comm,smul_mul_assoc]; rfl

open Classical in
def restore (P : Principal M G) (s : Form M r k) : Loc M r k :=
  fun a x => if x ∈ P.patch a then (conjMap (P.t x a x)).compAlternatingMap (s x) else 0

lemma restore_on (s : Form M r k) {a x : M} (hx : x ∈ P.patch a) :
    restore P s a x = (conjMap (P.t x a x)).compAlternatingMap (s x) := by
  simp [restore,hx]

lemma restore_off (s : Form M r k) (a x : M) (hx : x ∉ P.patch a) :
    restore P s a x = 0 := by simp [restore,hx]

lemma restore_diag (P : Principal M G) (s : Form M r k) (x : M) : restore P s x x = s x := by
  rw [restore_on s (P.covers x),P.diagonal x x (P.covers x)]
  apply AlternatingMap.ext
  intro v
  change (1 : Mat r)ᴴ * s x v * 1 = _
  simp

lemma restore_unique {u : Loc M r k} (h : AdjointForm P u)
    (hz : ∀ a x, x ∉ P.patch a → u a x = 0) :
    restore P (fun x => u x x) = u := by
  funext a x
  by_cases hx : x ∈ P.patch a
  · rw [restore_on _ hx]
    exact AlternatingMap.ext fun v => (h.2 x a x ⟨P.covers x,hx⟩ v).symm
  · rw [restore_off _ _ _ hx,hz a x hx]

def PatchSmooth (P : Principal M G) (s : Form M r k) :=
  ∀ a, SmoothOnForm (P.patch a) (restore P s a)

lemma restore_adjoint {s : Form M r k} (hs : PatchSmooth P s)
    (hl : ∀ x v, s x v ∈ G.lie) : AdjointForm P (restore P s) := by
  refine ⟨fun a => ⟨hs a,?_⟩,?_⟩
  · intro x hx v
    rw [restore_on _ hx]
    exact conjugate_mem (hl x v) (P.group x a x ⟨P.covers x,hx⟩)
  · intro a b x hx v
    rw [restore_on _ hx.2,restore_on _ hx.1]
    change (P.t x b x)ᴴ * s x v * P.t x b x =
      (P.t a b x)ᴴ * ((P.t x a x)ᴴ * s x v * P.t x a x) * P.t a b x
    rw [← P.cocycle x a b x ⟨⟨P.covers x,hx.1⟩,hx.2⟩,Matrix.conjTranspose_mul]
    simp only [mul_assoc]

lemma restore_sd {s : Form M r 2} (hs : ∀ x, SD g o dim (s x)) (a x : M)
    (hx : x ∈ P.patch a) : SD g o dim (restore P s a x) := by
  rw [restore_on _ hx]
  intro b hb
  rw [LinearMap.compAlternatingMap_apply,hs x b hb,map_smul]
  rfl

lemma diag_smooth {u : Loc M r k} (h : AdjointForm P u)
    (hz : ∀ a x, x ∉ P.patch a → u a x = 0) :
    PatchSmooth P (fun x => u x x) := by
  intro a
  rw [restore_unique h hz]
  exact (h.1 a).1

set_option maxHeartbeats 140000
lemma diag_range {S : Submodule ℝ (Loc M r k)} (s : Sections P S)
    (v : ∀ x : M, lieFiber G k x) :
    (∃! u : S, ∀ x, evalLie s x u = v x) ↔ PatchSmooth P (fun x => (v x).val) := by
  constructor
  · rintro ⟨u,hu,_⟩
    obtain ⟨h,hz⟩ := (s _).mp u.property
    simp_rw [← hu]
    exact diag_smooth h hz
  · intro hv
    refine ⟨⟨restore P (fun x => (v x).val), (s _).mpr
      ⟨restore_adjoint hv (fun x => (v x).property),restore_off _⟩⟩,
      fun x => Subtype.ext (restore_diag P (fun y => (v y).val) x),?_⟩
    intro u hu
    obtain ⟨h,hz⟩ := (s _).mp u.property
    apply Subtype.ext
    change u.val = restore P (fun x => (v x).val)
    simp_rw [← hu]
    exact (restore_unique h hz).symm

lemma diag_plus_range (s : PlusSections P g o dim W)
    (v : ∀ x : M, plusFiber G g o dim x) :
    (∃! u : W, ∀ x, evalPlus s x u = v x) ↔ PatchSmooth P (fun x => (v x).val) := by
  constructor
  · rintro ⟨u,hu,_⟩
    obtain ⟨h,hz,_⟩ := (s _).mp u.property
    simp_rw [← hu]
    exact diag_smooth h hz
  · intro hv
    refine ⟨⟨restore P (fun x => (v x).val), (s _).mpr
      ⟨restore_adjoint hv (fun x => (v x).property.1),restore_off _,
        restore_sd (fun x => (v x).property.2)⟩⟩,
      fun x => Subtype.ext (restore_diag P (fun y => (v y).val) x),?_⟩
    intro u hu
    obtain ⟨h,hz,_⟩ := (s _).mp u.property
    apply Subtype.ext
    change u.val = restore P (fun x => (v x).val)
    simp_rw [← hu]
    exact (restore_unique h hz).symm


set_option maxHeartbeats 400000

/-- Build the linear identification from an exact description of the smooth
diagonal fields. This works also when the section module is trivial. -/
def identify (B : SmoothBundle M ℝ) (φ : ∀ x, A →ₗ[ℝ] B.fiber x)
    (hr : ∀ s : ∀ x, B.fiber x, B.SectionOn univ s ↔ ∃! a, ∀ x, φ x a = s x)
    (hi : ∀ a b, (∀ x, φ x a = φ x b) → a = b) :
    A ≃ₗ[ℝ] B.sections :=
  let L : A →ₗ[ℝ] B.sections := {
    toFun := fun a => ⟨fun x => φ x a, (hr _).mpr ⟨a,fun _ => rfl,fun b => hi b a⟩⟩
    map_add' := fun a b => Subtype.ext (funext fun x => map_add (φ x) a b)
    map_smul' := fun c a => Subtype.ext (funext fun x => map_smul (φ x) c a) }
  LinearEquiv.ofBijective L ⟨fun a b h => hi a b (fun x =>
    congrFun (congrArg Subtype.val h) x),fun s => by
      obtain ⟨a,ha,_⟩ := (hr _).mp s.property
      exact ⟨a,Subtype.ext (funext ha)⟩⟩

lemma diag_injective {S : Submodule ℝ (Loc M r k)} (s : Sections P S)
    (a b : S) (e : ∀ x, evalLie s x a = evalLie s x b) : a = b := by
  obtain ⟨ha,za⟩ := (s _).mp a.property
  obtain ⟨hb,zb⟩ := (s _).mp b.property
  apply Subtype.ext
  exact (restore_unique ha za).symm.trans ((congrArg (restore P)
    (funext fun x => congrArg Subtype.val (e x))).trans (restore_unique hb zb))

lemma diag_plus_injective (s : PlusSections P g o dim W)
    (a b : W) (e : ∀ x, evalPlus s x a = evalPlus s x b) : a = b := by
  obtain ⟨ha,za,_⟩ := (s _).mp a.property
  obtain ⟨hb,zb,_⟩ := (s _).mp b.property
  apply Subtype.ext
  exact (restore_unique ha za).symm.trans ((congrArg (restore P)
    (funext fun x => congrArg Subtype.val (e x))).trans (restore_unique hb zb))

def sourceOfCharts (sv : Sections P V) (B : SmoothBundle M ℝ)
    (φ : ∀ x : M, lieFiber G 1 x ≃ₗ[ℝ] B.fiber x)
    (hs : ∀ v : ∀ x, B.fiber x, B.SectionOn univ v ↔
      PatchSmooth P (fun x => ((φ x).symm (v x)).val))
    (h : B.Metric)
    (hp : ∀ x a b, h.h x (φ x (evalLie sv x a)) (φ x (evalLie sv x b)) = diagPair g G x a b) :
    SourceModel g sv := by
  let L : ∀ x, V →ₗ[ℝ] B.fiber x := fun x =>
    (φ x).toLinearMap.comp ({ toFun := evalLie sv x
                              map_add' := fun _ _ => rfl
                              map_smul' := fun _ _ => rfl } : V →ₗ[ℝ] lieFiber G 1 x)
  have hr : ∀ v : ∀ x, B.fiber x, B.SectionOn univ v ↔ ∃! a, ∀ x, L x a = v x := by
    intro v
    rw [hs,← diag_range sv (fun x => (φ x).symm (v x))]
    simp only [LinearEquiv.eq_symm_apply]
    rfl
  have hi : ∀ a b, (∀ x, L x a = L x b) → a = b :=
    fun a b e => diag_injective sv a b (fun x => (φ x).injective (e x))
  exact ⟨B,identify B L hr hi,φ,fun _ _ => rfl,h,hp⟩

def targetOfCharts (su : Sections P U) (sw : PlusSections P g o dim W) (B : SmoothBundle M ℝ)
    (φ : ∀ x : M, (lieFiber G 0 x × plusFiber G g o dim x) ≃ₗ[ℝ] B.fiber x)
    (hs : ∀ v : ∀ x, B.fiber x, B.SectionOn univ v ↔
      PatchSmooth P (fun x => ((φ x).symm (v x)).1.val) ∧
      PatchSmooth P (fun x => ((φ x).symm (v x)).2.val))
    (h : B.Metric)
    (hp : ∀ x a b c d, h.h x (φ x (evalLie su x a,evalPlus sw x b))
      (φ x (evalLie su x c,evalPlus sw x d)) = diagPair g G x a c + diagPair g G x b d) :
    TargetModel su sw := by
  let L : ∀ x, (U × W) →ₗ[ℝ] B.fiber x := fun x =>
    (φ x).toLinearMap.comp ({ toFun := fun z => (evalLie su x z.1,evalPlus sw x z.2)
                              map_add' := fun _ _ => rfl
                              map_smul' := fun _ _ => rfl } : (U × W) →ₗ[ℝ] (lieFiber G 0 x × plusFiber G g o dim x))
  have hi : ∀ a b, (∀ x, L x a = L x b) → a = b := by
    intro a b e
    exact Prod.ext (diag_injective su _ _ (fun x => congrArg Prod.fst ((φ x).injective (e x))))
      (diag_plus_injective sw _ _ (fun x => congrArg Prod.snd ((φ x).injective (e x))))
  have hr : ∀ v : ∀ x, B.fiber x, B.SectionOn univ v ↔ ∃! a, ∀ x, L x a = v x := by
    intro v
    rw [hs,← diag_range su (fun x => ((φ x).symm (v x)).1),
      ← diag_plus_range sw (fun x => ((φ x).symm (v x)).2)]
    constructor
    · rintro ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩
      have e : ∀ x, L x (a,b) = v x := fun x =>
        (φ x).eq_symm_apply.mp (Prod.ext (ha x) (hb x))
      exact ⟨(a,b),e,fun z hz => hi z _ (fun x => (hz x).trans (e x).symm)⟩
    · rintro ⟨⟨a,b⟩,he,_⟩
      have ha := fun x => congrArg Prod.fst ((φ x).eq_symm_apply.mpr (he x))
      have hb := fun x => congrArg Prod.snd ((φ x).eq_symm_apply.mpr (he x))
      exact ⟨⟨a,ha,fun z hz => diag_injective su z a (fun x => (hz x).trans (ha x).symm)⟩,
        ⟨b,hb,fun z hz => diag_plus_injective sw z b (fun x => (hz x).trans (hb x).symm)⟩⟩
  exact ⟨B,identify B L hr hi,φ,fun _ _ => rfl,h,fun x a b => hp x a.1 a.2 b.1 b.2⟩

end IndexGeometry.GEO12.ASD.BundleConstruction



namespace IndexGeometry.GEO12.ASD.BundleConstruction
open Gauge Geometry Support.HodgeSquare Module Filter Topology
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r} {P : Principal M G}
    {g : RiemannianMetric M} {o : Orientation M} {dim : M.dim = 4} {x y : M}

structure PositiveFrame (g : RiemannianMetric M) (o : Orientation M) (x : M) where
  b : Frame M x
  onb : orthonormal g x b
  pos : o.sign x b = 1

lemma positiveLocal (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ b : ∀ y : M, Frame M y,
      FrameOn M V b ∧ ∀ y ∈ V, orthonormal g y (b y) ∧ o.sign y (b y) = 1 := by
  obtain ⟨U,hu,hx,b,hb,ho⟩ := Support.HodgeAdjoint.localFrameON g x
  have hn := ((o.continuous U hu b hb).continuousAt (hu.mem_nhds hx)).eventually_ne
    (show o.sign x (b x) ≠ -o.sign x (b x) by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (o.unit x (b x)) with h|h <;> norm_num [h])
  obtain ⟨V,hV,hv,hxv⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds hx) hn)
  have e (y) (hy : y ∈ V) : o.sign y (b y) = o.sign x (b x) :=
    (abs_eq_abs.mp ((o.unit y (b y)).trans (o.unit x (b x)).symm)).resolve_right (hV hy).2
  refine ⟨V,hv,hxv,?_⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit x (b x)) with h|h
  · exact ⟨b,fun i => (hb i).mono (fun _ hy => (hV hy).1),
      fun y hy => ⟨ho y (hV hy).1,(e y hy).trans h⟩⟩
  let σ := finRotate M.dim
  refine ⟨fun y => (b y).reindex σ.symm,?_,?_⟩
  · intro i
    simp only [Basis.reindex_apply,Equiv.symm_symm]
    exact (hb (σ i)).mono (fun _ hy => (hV hy).1)
  intro y hy
  have H := ho y (hV hy).1
  refine ⟨reindexON H σ,?_⟩
  rw [← vol o H (reindexON H σ),e y hy,h]
  have he : ⇑((b y).reindex σ.symm) = ⇑(b y) ∘ σ := by funext i; simp
  rw [he,(b y).det.map_perm,Basis.det_self,Units.smul_def,zsmul_eq_mul]
  have hs : Equiv.Perm.sign σ = -1 := by rw [show σ = finRotate M.dim from rfl,sign_finRotate,dim]; decide
  rw [hs]
  norm_num

structure Neighborhood (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (a : M) where
  patch : Set M
  opened : IsOpen patch
  covers : a ∈ patch
  sub : patch ⊆ P.patch a
  frame : ∀ x, PositiveFrame g o x
  smooth : FrameOn M patch fun x => (frame x).b

def chart (P : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (a : M) : Neighborhood P g o a := by
  classical
  have ex (x : M) : Nonempty (PositiveFrame g o x) := by
    obtain ⟨_,_,hx,b,_,h⟩ := positiveLocal g o dim x
    exact ⟨⟨b x,(h x hx).1,(h x hx).2⟩⟩
  apply Classical.choice
  obtain ⟨V,hv,ha,b,hb,h⟩ := positiveLocal g o dim a
  refine ⟨⟨V ∩ P.patch a,hv.inter (P.opened a),⟨ha,P.covers a⟩,inter_subset_right,
    fun x => if hx : x ∈ V then ⟨b x,(h x hx).1,(h x hx).2⟩ else Classical.choice (ex x),?_⟩⟩
  intro i
  apply ((hb i).mono (inter_subset_left (t := P.patch a))).congr
  intro x hx
  simp [hx.1]

def move (b : PositiveFrame g o x) (c : PositiveFrame g o y) :=
  b.b.equiv c.b (Equiv.refl _)

lemma move_metric (b : PositiveFrame g o x) (c : PositiveFrame g o y) (u v : Tangent M x) :
    g.g y (move b c u) (move b c v) = g.g x u v := by
  conv_lhs => rw [← b.b.sum_repr u,← b.b.sum_repr v]
  simp only [move,map_sum,map_smul,Basis.equiv_apply,Equiv.refl_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,on_iff.mp c.onb]
  conv_rhs => rw [← b.b.sum_repr u,← b.b.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,on_iff.mp b.onb]

lemma move_sign (b : PositiveFrame g o x) (c : PositiveFrame g o y) (d : Frame M x) :
    o.sign y (d.map (move b c)) = o.sign x d := by
  have e : c.b = b.b.map (move b c) := by ext i; simp [move]
  rw [o.change y c.b,o.change x b.b,c.pos,b.pos,e,Basis.toMatrix_map]
  simp [Function.comp_def]

lemma move_sd (b : PositiveFrame g o x) (c : PositiveFrame g o y)
    {u : FormAt y (Mat r) 2} (hu : SD g o dim u) (L : Module.End ℝ (Mat r)) :
    SD g o dim (L.compAlternatingMap (u.compLinearMap (move b c).toLinearMap)) := by
  intro d hd
  have h : orthonormal g y (d.map (move b c)) := by
    apply on_iff.mpr
    intro i j
    rw [Basis.map_apply,Basis.map_apply,move_metric,on_iff.mp hd]
  have e := hu _ h
  rw [move_sign] at e
  simp only [Basis.map_apply] at e
  simp only [LinearMap.compAlternatingMap_apply,AlternatingMap.compLinearMap_apply,
    LinearEquiv.coe_coe,e,map_smul]


/-- Families stable under both oriented changes of frame and the adjoint action. -/
structure Family (M : Manifold) (G : StructureGroup r) (g : RiemannianMetric M)
    (o : Orientation M) (k : ℕ) where
  space : ∀ x : M, Submodule ℝ (FormAt x (Mat r) k)
  lie : ∀ x (u : space x) v, u.val v ∈ G.lie
  transport : ∀ {x y : M} (b : PositiveFrame g o x) (c : PositiveFrame g o y)
    (u : space y) (t : Mat r), t ∈ G.carrier →
    (conjMap t).compAlternatingMap (u.val.compLinearMap (move b c).toLinearMap) ∈ space x

def allForms (G : StructureGroup r) (g : RiemannianMetric M) (o : Orientation M) (k : ℕ) :
    Family M G g o k where
  space := lieFiber G k
  lie _ u := u.property
  transport _ _ u _ ht v := conjugate_mem (u.property _) ht

def sdForms (G : StructureGroup r) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) : Family M G g o 2 where
  space := plusFiber G g o dim
  lie _ u := u.property.1
  transport b c u t ht := ⟨fun _ => conjugate_mem (u.property.1 _) ht,move_sd b c u.property.2 _⟩

abbrev Table (M : Manifold) (r k : ℕ) := (Fin k → Fin M.dim) → Mat r

namespace Family
variable (F : Family M G g o k)

def readFrame (b : PositiveFrame g o x) (t : Mat r) :
    F.space x →ₗ[ℝ] Table M r k where
  toFun u i := conjMap t (u.val (b.b ∘ i))
  map_add' a b := funext fun _ => map_add (conjMap t) _ _
  map_smul' a b := funext fun _ => map_smul (conjMap t) a _

lemma cancel (t : Mat r) (ht : t ∈ G.carrier) (v : Mat r) :
    conjMap t (conjMap tᴴ v) = v := by
  change tᴴ * (tᴴᴴ * v * tᴴ) * t = v
  rw [Matrix.conjTranspose_conjTranspose,← mul_assoc,← mul_assoc,(G.unitary _ ht).1,
    one_mul,mul_assoc,(G.unitary _ ht).1,mul_one]

lemma read_inj (b : PositiveFrame g o x) (t : Mat r) (ht : t ∈ G.carrier) :
    Function.Injective (F.readFrame b t) := by
  intro u v h
  apply Subtype.ext
  apply AlternatingMap.ext
  intro z
  rw [expand u.val b.b z,expand v.val b.b z]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (conjMap tᴴ) (congrFun h i)
  change conjMap tᴴ (conjMap t _) = conjMap tᴴ (conjMap t _) at e
  have aux (w : Mat r) : conjMap tᴴ (conjMap t w) = w := by
    simpa using cancel _ (G.inv _ ht) w
  rw [aux,aux] at e
  rw [e]

lemma read_le (b : PositiveFrame g o x) (c : PositiveFrame g o y)
    (s t : Mat r) (hs : s ∈ G.carrier) (ht : t ∈ G.carrier) :
    LinearMap.range (F.readFrame c t) ≤ LinearMap.range (F.readFrame b s) := by
  rintro _ ⟨u,rfl⟩
  refine ⟨⟨_,F.transport b c u (t * sᴴ) (G.mul _ ht _ (G.inv _ hs))⟩,?_⟩
  funext i
  change conjMap s (conjMap (t * sᴴ) (u.val (move b c ∘ (b.b ∘ i)))) =
    conjMap t (u.val (c.b ∘ i))
  have e : move b c ∘ (b.b ∘ i) = c.b ∘ i := by funext j; simp [move]
  rw [e]
  have a (v : Mat r) : conjMap (t * sᴴ) v = conjMap sᴴ (conjMap t v) := by
    change (t * sᴴ)ᴴ * v * (t * sᴴ) = sᴴᴴ * (tᴴ * v * t) * sᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  rw [a,cancel s hs]

def standard : Submodule ℝ (Table M r k) :=
  ⨆ (x : M) (b : PositiveFrame g o x), LinearMap.range (F.readFrame b 1)

lemma read_range (b : PositiveFrame g o x) (t : Mat r) (ht : t ∈ G.carrier) :
    LinearMap.range (F.readFrame b t) = F.standard := by
  apply le_antisymm
  · exact (F.read_le b b 1 t G.one ht).trans (le_iSup₂_of_le x b le_rfl)
  · exact iSup₂_le fun y c => F.read_le b c t 1 ht G.one

abbrev rank := Module.finrank ℝ F.standard

def basisCoord : F.standard ≃ₗ[ℝ] R F.rank :=
  (Module.finBasis ℝ F.standard).equivFun

def frameCoord (b : PositiveFrame g o x) (t : Mat r) (ht : t ∈ G.carrier) :
    F.space x ≃ₗ[ℝ] R F.rank :=
  ((LinearEquiv.ofInjective (F.readFrame b t) (F.read_inj b t ht)).trans
    (LinearEquiv.ofEq _ _ (F.read_range b t ht))).trans F.basisCoord

lemma frameCoord_eq (b : PositiveFrame g o x) (t : Mat r) (ht : t ∈ G.carrier)
    (u : F.space x) :
    (F.basisCoord.symm (F.frameCoord b t ht u)).val = F.readFrame b t u := by
  unfold frameCoord
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl


end Family

open C601
variable {U : Set M}

lemma matrixAt {f : M → Mat r} (s : S x f) :
    ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞ f x := by
  let L := (Matrix.ofLinearEquiv (m := Fin r) (n := Fin r) (α := ℂ) ℝ).toLinearMap.toContinuousLinearMap
  have h : ContMDiffAt M.model 𝓘(ℝ, Fin r → Fin r → ℂ) ∞ (fun y i j => f y i j) x :=
    contMDiffAt_pi_module_iff.mpr fun i => contMDiffAt_pi_module_iff.mpr (s i)
  exact L.contDiff.contDiffAt.comp_contMDiffAt h

lemma matrixEntries {f : M → Mat r} (s : ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞ f x) : S x f :=
  fun i j => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt s

lemma transferSmooth (P : Principal M G) (a b : M) (s : Form M r k)
    (h : SmoothOnForm U (restore P s a)) :
    SmoothOnForm (U ∩ P.patch a ∩ P.patch b) (restore P s b) := by
  intro V hv sub X hx i j x hxv
  have ht : V ⊆ P.patch a ∩ P.patch b := fun z hz => ⟨(sub hz).1.2,(sub hz).2⟩
  have st : S x (P.t a b) := fun l m =>
    (P.smooth a b l m).contMDiffAt (mem_of_superset (hv.mem_nhds hxv) ht)
  have sa : S x (fun z => restore P s a z (fun i => X i z)) := fun l m =>
    (h V hv (fun _ hz => (sub hz).1.1) X hx l m).contMDiffAt (hv.mem_nhds hxv)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((st.star.times sa).times st i j).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hxv] with z hz
  have he := ht hz
  simp only [Pi.mul_apply,restore_on _ he.2,restore_on _ he.1,LinearMap.compAlternatingMap_apply]
  generalize s z (fun i => X i z) = v
  change ((P.t z b z)ᴴ * v * P.t z b z) i j =
    ((P.t a b z)ᴴ * ((P.t z a z)ᴴ * v * P.t z a z) * P.t a b z) i j
  rw [← P.cocycle z a b z ⟨⟨P.covers z,he.1⟩,he.2⟩,Matrix.conjTranspose_mul]
  simp only [mul_assoc]

lemma frameSmooth (b : ∀ x, PositiveFrame g o x) (hb : FrameOn M U (fun x => (b x).b))
    (s : Form M r k)
    (hs : ∀ t : Fin k → Fin M.dim, SmoothMatrix U (fun x => s x ((b x).b ∘ t))) :
    SmoothOnForm U s := by
  intro V hv sub X hx i j x hxv
  let w := fun (t : Fin k → Fin M.dim) (y : M) =>
    ∏ l, g.g y ((b y).b (t l)) (X l y)
  have hw (t) : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (w t) x := by
    apply ContMDiffAt.prod
    intro l _
    exact (g.smooth V hv _ _ ((hb (t l)).mono sub) (hx l)).contMDiffAt (hv.mem_nhds hxv)
  have hf (t) : ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞ (fun y => s y ((b y).b ∘ t)) x :=
    matrixAt fun m n => (hs t m n).contMDiffAt (mem_of_superset (hv.mem_nhds hxv) sub)
  have H : ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞
      (fun y => ∑ t, w t y • s y ((b y).b ∘ t)) x :=
    ContMDiffAt.sum fun t _ => (hw t).smul (hf t)
  apply ContMDiffAt.contMDiffWithinAt
  apply (matrixEntries H i j).congr_of_eventuallyEq
  filter_upwards with y
  rw [expand (s y) (b y).b]
  simp only [Support.HodgeSquare.coord (b y).onb,w]

namespace Family
variable (F : Family M G g o k)

open Classical in
def gauge (P : Principal M G) (a x : M) : Mat r :=
  if x ∈ P.patch a then P.t x a x else 1

lemma gauge_mem (P : Principal M G) (a x : M) : gauge P a x ∈ G.carrier := by
  unfold gauge
  split
  · exact P.group x a x ⟨P.covers x,by assumption⟩
  · exact G.one

variable (P) (dim : M.dim = 4)

def coordinates (a x : M) : F.space x ≃ₗ[ℝ] R F.rank :=
  F.frameCoord ((chart P g o dim a).frame x) (gauge P a x) (gauge_mem P a x)

def values (s : ∀ x, F.space x) : Form M r k := fun x => (s x).val

def embed : R F.rank →ₗ[ℝ] Table M r k :=
  F.standard.subtype.comp F.basisCoord.symm.toLinearMap

lemma embed_inj : LinearMap.ker F.embed = ⊥ :=
  LinearMap.ker_eq_bot.mpr fun _ _ h => F.basisCoord.symm.injective (Subtype.ext h)

lemma embedded (a : M) (s : ∀ x, F.space x) (x : M) (hx : x ∈ P.patch a)
    (t : Fin k → Fin M.dim) :
    F.embed (F.coordinates P dim a x (s x)) t =
      restore P (F.values s) a x (((chart P g o dim a).frame x).b ∘ t) := by
  change (F.basisCoord.symm (F.frameCoord _ _ _ (s x))).val t = _
  rw [F.frameCoord_eq,restore_on _ hx]
  simp only [readFrame,LinearMap.coe_mk,AddHom.coe_mk,gauge,hx,if_true,
    LinearMap.compAlternatingMap_apply,values]

lemma coords_iff (a : M) (s : ∀ x, F.space x) (hu : IsOpen U)
    (sub : U ⊆ (chart P g o dim a).patch) :
    (∀ i, ScalarOn M U (fun x => F.coordinates P dim a x (s x) i)) ↔
      SmoothOnForm U (restore P (F.values s) a) := by
  let N := chart P g o dim a
  let z := fun x => F.coordinates P dim a x (s x)
  have hb : FrameOn M U (fun x => (N.frame x).b) := fun i => (N.smooth i).mono sub
  constructor
  · intro h
    apply frameSmooth N.frame hb
    intro t i j x hx
    have hz : ContMDiffAt M.model 𝓘(ℝ,R F.rank) ∞ z x :=
      contMDiffAt_pi_module_iff.mpr fun l => (h l).contMDiffAt (hu.mem_nhds hx)
    have he := F.embed.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt hz
    apply ContMDiffAt.contMDiffWithinAt
    apply (matrixEntries (contMDiffAt_pi_module_iff.mp he t) i j).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hx] with y hy
    exact congrArg (fun m : Mat r => m i j) (F.embedded P dim a s y (N.sub (sub hy)) t).symm
  · intro h i x hx
    have he : ContMDiffAt M.model 𝓘(ℝ,Table M r k) ∞ (fun y => F.embed (z y)) x := by
      apply contMDiffAt_pi_module_iff.mpr
      intro t
      apply matrixAt
      intro l m
      apply ((h U hu Subset.rfl (fun j y => (N.frame y).b (t j)) (fun j => hb (t j)) l m).contMDiffAt
        (hu.mem_nhds hx)).congr_of_eventuallyEq
      filter_upwards [hu.mem_nhds hx] with y hy
      exact congrArg (fun p : Mat r => p l m) (F.embedded P dim a s y (N.sub (sub hy)) t)
    have hz := F.embed.leftInverse.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffAt he
    have e : ContMDiffAt M.model 𝓘(ℝ,R F.rank) ∞ z x := by
      apply hz.congr_of_eventuallyEq
      filter_upwards with y
      exact (LinearMap.leftInverse_apply_of_inj F.embed_inj (z y)).symm
    exact (contMDiffAt_pi_module_iff.mp e i).contMDiffWithinAt


def bundle : SmoothBundle M ℝ where
  rank := F.rank
  fiber x := F.space x
  patch a := (chart P g o dim a).patch
  opened a := (chart P g o dim a).opened
  covers a := (chart P g o dim a).covers
  coord := F.coordinates P dim
  transition a b v := by
    let A := chart P g o dim a
    let B := chart P g o dim b
    let s := fun x => (F.coordinates P dim b x).symm v
    apply (F.coords_iff P dim a s (A.opened.inter B.opened) inter_subset_left).mpr
    have h : SmoothOnForm B.patch (restore P (F.values s) b) := by
      apply (F.coords_iff P dim b s B.opened Subset.rfl).mp
      intro i
      simp only [s,LinearEquiv.apply_symm_apply]
      exact contMDiffOn_const
    intro V hv sub
    exact transferSmooth P b a _ h V hv fun x hx =>
      ⟨⟨(sub hx).2,B.sub (sub hx).2⟩,A.sub (sub hx).1⟩

lemma section_equiv (s : ∀ x, F.space x) :
    (F.bundle P dim).SectionOn univ s ↔ PatchSmooth P (F.values s) := by
  constructor
  · intro h a V hv sub X hx i j x hxv
    let N := chart P g o dim x
    have hn : SmoothOnForm N.patch (restore P (F.values s) x) := by
      apply (F.coords_iff P dim x s N.opened Subset.rfl).mp
      exact fun i => (h x i).mono (fun _ hy => ⟨mem_univ _,hy⟩)
    have e := transferSmooth P x a _ hn (V ∩ N.patch) (hv.inter N.opened)
      (fun _ hy => ⟨⟨hy.2,N.sub hy.2⟩,sub hy.1⟩) X (fun i => (hx i).mono inter_subset_left) i j
    exact (e.contMDiffAt ((hv.inter N.opened).mem_nhds ⟨hxv,N.covers⟩)).contMDiffWithinAt
  · intro h a
    let N := chart P g o dim a
    apply (F.coords_iff P dim a s (isOpen_univ.inter N.opened) inter_subset_right).mpr
    intro V hv sub
    exact h a V hv fun _ hy => N.sub (sub hy).2
end Family

def contractionAt (g : RiemannianMetric M) (G : StructureGroup r)
    (u v : FormAt x (Mat r) k) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ i : Fin k → Fin M.dim, ∑ j : Fin k → Fin M.dim,
      (∏ l, (gram g x (basis x))⁻¹ (i l) (j l)) *
        G.inner (u (basis x ∘ i)) (v (basis x ∘ j))

lemma coeffON {b : Frame M x} (hb : orthonormal g x b) (t i : Fin M.dim) :
    (basis x).repr (b t) i =
      ∑ j, (gram g x (basis x))⁻¹ i j * b.repr (basis x j) t := by
  have e : sharp g x (g.g x (b t)) = b t := by
    apply Transport.Native.metric_ext g
    intro j
    rw [Transport.Native.sharp_basis,g.symm]
  conv_lhs => rw [← e]
  simp [sharp, map_sum, Finsupp.finset_sum_apply, Finsupp.single_apply, coord hb]

lemma contraction_on (G : StructureGroup r) {b : Frame M x} (hb : orthonormal g x b)
    (u v : FormAt x (Mat r) k) :
    contractionAt g G u v = (k.factorial : ℝ)⁻¹ *
      ∑ t : Fin k → Fin M.dim, G.inner (u (b ∘ t)) (v (b ∘ t)) := by
  let A := (gram g x (basis x))⁻¹
  have e (t : Fin k → Fin M.dim) : G.inner (u (b ∘ t)) (v (b ∘ t)) =
      ∑ i : Fin k → Fin M.dim, ∑ j : Fin k → Fin M.dim,
        (∏ l, A (i l) (j l)) * G.inner (u (basis x ∘ i))
          ((∏ l, b.repr (basis x (j l)) (t l)) • v (b ∘ t)) := by
    rw [expand u (basis x) (b ∘ t),map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,coeffON hb,Fintype.prod_sum,Finset.prod_mul_distrib,
      map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc,A]
  simp_rw [e]
  unfold contractionAt
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,← map_sum,expand v b (basis x ∘ j)]
  rfl


namespace Family
variable (F : Family M G g o k)

lemma contraction_pos (u : F.space x) (hu : u ≠ 0) : 0 < contractionAt g G u.val u.val := by
  obtain ⟨b,hb⟩ := existsON g x
  rw [contraction_on G hb]
  apply mul_pos (by positivity)
  have hn (i : Fin k → Fin M.dim) (_ : i ∈ Finset.univ) :
      0 ≤ G.inner (u.val (b ∘ i)) (u.val (b ∘ i)) := by
    by_cases h : u.val (b ∘ i) = 0
    · simp [h]
    exact (G.positive _ (F.lie x u _) h).le
  apply lt_of_le_of_ne (Finset.sum_nonneg hn)
  intro he
  apply hu
  apply Subtype.ext
  apply AlternatingMap.ext
  intro z
  have hz (i : Fin k → Fin M.dim) : u.val (b ∘ i) = 0 := by
    by_contra h
    exact (G.positive _ (F.lie x u _) h).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm i (Finset.mem_univ _))
  rw [expand u.val b z]
  simp [hz]

variable (P) (dim : M.dim = 4)

lemma contraction_smooth (hu : IsOpen U) (s t : ∀ x, F.space x)
    (hs : (F.bundle P dim).SectionOn U s) (ht : (F.bundle P dim).SectionOn U t) :
    ScalarOn M U (fun x => contractionAt g G (s x).val (t x).val) := by
  intro a ha
  let N := chart P g o dim a
  let V := U ∩ N.patch
  have hv : IsOpen V := hu.inter N.opened
  have hn := hv.mem_nhds (show a ∈ V from ⟨ha,N.covers⟩)
  let f := fun (w : ∀ x, F.space x) (i : Fin k → Fin M.dim) (x : M) =>
    restore P (F.values w) a x ((N.frame x).b ∘ i)
  have H (w : ∀ x, F.space x) (hw : (F.bundle P dim).SectionOn U w) (i) :
      ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞ (f w i) a := by
    have sw := (F.coords_iff P dim a w hv inter_subset_right).mp (hw a)
    exact matrixAt fun l m => (sw V hv Subset.rfl (fun j y => (N.frame y).b (i j))
      (fun j => (N.smooth (i j)).mono inter_subset_right) l m).contMDiffAt hn
  let L : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap
  have e : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞
      (fun x => ∑ i, G.inner (f s i x) (f t i x)) a :=
    ContMDiffAt.sum fun i _ =>
      (L.contDiff.contDiffAt.comp_contMDiffAt (H s hs i)).clm_apply (H t ht i)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contMDiffAt_const (c := (k.factorial : ℝ)⁻¹)).mul e).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  rw [contraction_on G (N.frame y).onb]
  apply congrArg ((k.factorial : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro i _
  have h := N.sub hy.2
  unfold f
  rw [restore_on _ h,restore_on _ h]
  exact (G.invariant _ (P.group y a y ⟨P.covers y,h⟩) _ (F.lie y (s y) _)
    _ (F.lie y (t y) _)).symm

def realMetric : (F.bundle P dim).Metric where
  h x u v := contractionAt g G (x := x) (k := k) (id (α := F.space x) u).val
    (id (α := F.space x) v).val
  add x u v w := by
    change contractionAt g G ((u : F.space x).val + (v : F.space x).val) (w : F.space x).val = _
    obtain ⟨b,hb⟩ := existsON g x
    simp only [contraction_on G hb,add_apply,map_add,LinearMap.add_apply,
      Finset.sum_add_distrib,mul_add,id_eq]
  linear x c u v := by
    change contractionAt g G (c • (u : F.space x).val) (v : F.space x).val = _
    obtain ⟨b,hb⟩ := existsON g x
    simp only [contraction_on G hb,smul_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,← Finset.mul_sum,id_eq]
    ring
  hermitian x u v := by
    obtain ⟨b,hb⟩ := existsON g x
    rw [star_trivial,contraction_on G hb,contraction_on G hb]
    congr 1
    exact Finset.sum_congr rfl fun i _ => G.symm _ (F.lie x v _) _ (F.lie x u _)
  positive x u h := F.contraction_pos u h
  smooth _ := F.contraction_smooth P dim
end Family


def concatenate {m n : ℕ} : (R m × R n) ≃ₗ[ℝ] R (m+n) where
  toFun z := Fin.append z.1 z.2
  invFun w := (fun i => w (Fin.castAdd n i),fun j => w (Fin.natAdd m j))
  left_inv z := by simp
  right_inv w := Fin.append_castAdd_natAdd
  map_add' z w := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' t z := by
    funext i
    cases i using Fin.addCases <;> simp

lemma concatSmooth {m n : ℕ} (z : M → R m × R n) :
    (∀ i, ScalarOn M U (fun x => concatenate (z x) i)) ↔
      (∀ i, ScalarOn M U (fun x => (z x).1 i)) ∧ (∀ i, ScalarOn M U (fun x => (z x).2 i)) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [concatenate] using h (Fin.castAdd n i),
      fun j => by simpa [concatenate] using h (Fin.natAdd m j)⟩
  · rintro ⟨h,k⟩ i
    cases i using Fin.addCases with
    | left i => simpa [concatenate] using h i
    | right j => simpa [concatenate] using k j

variable (B D : SmoothBundle M ℝ) (he : B.patch = D.patch)
def productBundle (he : B.patch = D.patch) : SmoothBundle M ℝ where
  rank := B.rank + D.rank
  fiber x := B.fiber x × D.fiber x
  patch := B.patch
  opened := B.opened
  covers := B.covers
  coord a x := ((B.coord a x).prodCongr (D.coord a x)).trans concatenate
  transition a b v := by
    let w := (concatenate (m := B.rank) (n := D.rank)).symm v
    apply (concatSmooth (fun x => (B.coord a x ((B.coord b x).symm w.1),
      D.coord a x ((D.coord b x).symm w.2)))).mpr
    refine ⟨B.transition a b _,?_⟩
    rw [he]
    exact D.transition a b _

lemma product_section (s : ∀ x, B.fiber x × D.fiber x) :
    (productBundle B D he).SectionOn U s ↔
      B.SectionOn U (fun x => (s x).1) ∧ D.SectionOn U (fun x => (s x).2) := by
  change (∀ a i, ScalarOn M (U ∩ B.patch a)
    (fun x => concatenate (B.coord a x (s x).1,D.coord a x (s x).2) i)) ↔ _
  simp only [concatSmooth,forall_and,SmoothBundle.SectionOn,he]

lemma metric_nonneg (h : B.Metric) (x : M) (u : B.fiber x) : 0 ≤ h.h x u u := by
  by_cases e : u = 0
  · rw [e,hzero]
  exact le_of_lt (show 0 < h.h x u u from h.positive x u e)

def productMetric (b : B.Metric) (d : D.Metric) : (productBundle B D he).Metric where
  h x u v := b.h x u.1 v.1 + d.h x u.2 v.2
  add x u v w := by
    change b.h x (u.1 + v.1) w.1 + d.h x (u.2 + v.2) w.2 = _
    rw [b.add,d.add]
    ring
  linear x c u v := by
    change b.h x (c • u.1) v.1 + d.h x (c • u.2) v.2 = _
    rw [b.linear,d.linear,mul_add]
  hermitian x u v := by rw [b.hermitian x u.1,d.hermitian x u.2,star_add]
  positive x u hu := by
    change 0 < b.h x u.1 u.1 + d.h x u.2 u.2
    by_cases e : u.1 = 0
    · have f : u.2 ≠ 0 := fun h => hu (Prod.ext e h)
      exact add_pos_of_nonneg_of_pos (metric_nonneg B b x _) (show 0 < d.h x u.2 u.2 from d.positive x _ f)
    exact add_pos_of_pos_of_nonneg (show 0 < b.h x u.1 u.1 from b.positive x _ e) (metric_nonneg D d x _)
  smooth U hu s t hs ht := by
    obtain ⟨s₁,s₂⟩ := (product_section B D he s).mp hs
    obtain ⟨t₁,t₂⟩ := (product_section B D he t).mp ht
    exact (b.smooth U hu _ _ s₁ t₁).add (d.smooth U hu _ _ s₂ t₂)

end IndexGeometry.GEO12.ASD.BundleConstruction

namespace IndexGeometry.GEO12.ASD
open BundleConstruction

theorem bundleModels : bundleModelsSpec := by
  intro M _ r G P g o dim U V W su sv sw
  let A := allForms G g o 0
  let B := allForms G g o 1
  let C := sdForms G g o dim
  let A₀ := A.bundle P dim
  let C₂ := C.bundle P dim
  have same : A₀.patch = C₂.patch := rfl
  refine ⟨assemble su sv sw ?_ ?_⟩
  · exact sourceOfCharts sv (B.bundle P dim) (fun x => LinearEquiv.refl ℝ _)
      (B.section_equiv P dim) (B.realMetric P dim) (fun _ _ _ => rfl)
  · refine targetOfCharts su sw (productBundle A₀ C₂ same)
      (fun x => LinearEquiv.refl ℝ _) ?_
      (productMetric A₀ C₂ same (A.realMetric P dim) (C.realMetric P dim))
      (fun _ _ _ _ _ => rfl)
    intro v
    exact (product_section A₀ C₂ same v).trans (and_congr
      (A.section_equiv P dim (fun x => (v x).1))
      (C.section_equiv P dim (fun x => (v x).2)))

end IndexGeometry.GEO12.ASD

