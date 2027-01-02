import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceCoordinates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddNullRound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace IndexGeometry.TOP08.OddNullStable
open GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec OddNullTraceSpec OddNullStableSpec FramedSumSpec
open JointTopology TOP05.Transport Set Topology
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Glue
variable {A B D : Type} (a : D → A) (b : D → B)

inductive Seam : A ⊕ B → A ⊕ B → Prop
  | same (x) : Seam x x
  | across (d) : Seam (.inl (a d)) (.inr (b d))
  | back (d) : Seam (.inr (b d)) (.inl (a d))

def glue (ha : Function.Injective a) (hb : Function.Injective b) : Setoid (A ⊕ B) where
  r := Seam a b
  iseqv := by
    refine ⟨Seam.same, ?_, ?_⟩
    · intro x y h
      cases h with
      | same => exact .same _
      | across => exact .back _
      | back => exact .across _
    · intro x y z h k
      cases h with
      | same => exact k
      | across d =>
        generalize he : Sum.inr (α := A) (b d) = w at k
        cases k with
        | same => rw [← he]; exact .across _
        | across => contradiction
        | back e => rw [hb (Sum.inr.inj he)]; exact .same _
      | back d =>
        generalize he : Sum.inl (β := B) (a d) = w at k
        cases k with
        | same => rw [← he]; exact .back _
        | back => contradiction
        | across e => rw [ha (Sum.inl.inj he)]; exact .same _

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [CompactSpace A] [CompactSpace B] [CompactSpace D] [T2Space A] [T2Space B]

theorem glueHausdorff (ha : Function.Injective a) (hb : Function.Injective b)
    (ca : Continuous a) (cb : Continuous b) : T2Space (Quotient (glue a b ha hb)) := by
  let q := Quotient.mk (glue a b ha hb)
  let l : D → A ⊕ B := Sum.inl ∘ a
  let r : D → A ⊕ B := Sum.inr ∘ b
  have cl : Continuous l := continuous_inl.comp ca
  have cr : Continuous r := continuous_inr.comp cb
  have hc : IsClosed {p : (A ⊕ B) × (A ⊕ B) | q p.1 = q p.2} := by
    have eq : {p : (A ⊕ B) × (A ⊕ B) | q p.1 = q p.2} =
        diagonal _ ∪ range (fun d => (l d,r d)) ∪ range (fun d => (r d,l d)) := by
      ext ⟨x,y⟩
      constructor
      · intro h
        have e : Seam a b x y := Quotient.exact h
        cases e with
        | same => exact .inl (.inl rfl)
        | across d => exact .inl (.inr ⟨d,rfl⟩)
        | back d => exact .inr ⟨d,rfl⟩
      · rintro ((h|⟨d,h⟩)|⟨d,h⟩)
        · exact congrArg q (show x = y from h)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact Quotient.sound (Seam.across (a := a) (b := b) d)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact Quotient.sound (Seam.back (a := a) (b := b) d)
    rw [eq]
    exact (isClosed_diagonal.union (isCompact_range (cl.prodMk cr)).isClosed).union
      (isCompact_range (cr.prodMk cl)).isClosed
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
    · intro U hU
      apply hq.isClosed_preimage.mp
      rw [show q ⁻¹' (q '' U) = Prod.snd '' (Prod.fst ⁻¹' U ∩
        {p : (A ⊕ B) × (A ⊕ B) | q p.1 = q p.2}) by
          ext x
          constructor
          · rintro ⟨y,hy,e⟩
            exact ⟨(y,x),⟨hy,e⟩,rfl⟩
          · rintro ⟨⟨y,x⟩,⟨hy,e⟩,rfl⟩
            exact ⟨y,hy,e⟩]
      exact continuous_snd.isClosedMap _ ((hU.preimage continuous_fst).inter hc)
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (hc.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  rw [t2_iff_isClosed_diagonal, ← show (Prod.map q q) '' diagonal _ = diagonal _ by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨u,v⟩,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact congrArg q (show u = v from h)
    · intro h
      obtain ⟨z,hz⟩ := hq.surjective x
      exact ⟨(z,z),rfl,Prod.ext hz (hz.trans h)⟩]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal

end Glue

variable {F : Family} {t : Trace F}

/-- A single compact Hausdorff parameter space for transport. No separation
condition on the target of the normal map is needed. -/
structure Cap (t : Trace F) where
  Y : Type
  [top : TopologicalSpace Y]
  [compact : CompactSpace Y]
  [haus : T2Space Y]
  trace : C(t.T,Y)
  disk : Fin F.n → C(Disk F.S.dim,Y)
  attach : ∀ i x, trace (t.j.incl (F.e i x)) = disk i (F.sphere.rim x)
  p : F.X
  path : C(Y × Time,F.X)
  startT : ∀ x, path (trace x,0) = F.R.f (baseMap t.lift x)
  startD : ∀ i y, path (disk i y,0) = (F.core i).fill y
  finish : ∀ z, path (z,1) = p

attribute [instance] Cap.top Cap.compact Cap.haus

theorem cap (h : Capped t) : Nonempty (Cap t) := by
  obtain ⟨p,H,K,hH,hK,seam⟩ := h
  letI := t.compact
  letI : CompactSpace F.S := F.sphere.closed.1
  let a : Fin F.n × F.S → t.T := fun z => t.j.incl (F.e z.1 z.2)
  let b : Fin F.n × F.S → Fin F.n × Disk F.S.dim := fun z => (z.1,F.sphere.rim z.2)
  have ha : Function.Injective a := t.j.embedding.2.injective.comp F.union.1
  have hb : Function.Injective b := fun _ _ e => Prod.ext (congrArg (fun z : Fin F.n × Disk F.S.dim => z.1) e)
    (FramedCollar.rim_injective F.sphere (congrArg (fun z : Fin F.n × Disk F.S.dim => z.2) e))
  have ca : Continuous a := continuous_prod_of_discrete_left.mpr fun i =>
    t.j.embedding.2.continuous.comp (F.emb i).2.continuous
  have cb : Continuous b := continuous_fst.prodMk (F.sphere.rim.continuous.comp continuous_snd)
  let s := glue a b ha hb
  let q := Quotient.mk s
  have cq : Continuous q := continuous_quotient_mk'
  let f := Sum.elim (H.comp (⟨Prod.swap,continuous_swap⟩ : C(t.T × Time,Time × t.T))).curry
    (fun z : Fin F.n × Disk F.S.dim =>
      ((K z.1).comp (⟨Prod.swap,continuous_swap⟩ : C(Disk F.S.dim × Time,Time × Disk F.S.dim))).curry z.2)
  have cf : Continuous f := continuous_sumElim.mpr
    ⟨ContinuousMap.continuous _,continuous_prod_of_discrete_left.mpr fun i => ((K i).comp (⟨Prod.swap,continuous_swap⟩ : C(Disk F.S.dim × Time,Time × Disk F.S.dim))).curry.continuous⟩
  have eq : ∀ x y, s.r x y → f x = f y := by
    intro x y e
    change Seam a b x y at e
    cases e with
    | same => rfl
    | across d => exact ContinuousMap.ext fun u => seam d.1 u d.2
    | back d => exact ContinuousMap.ext fun u => (seam d.1 u d.2).symm
  let g : C(Quotient s,C(Time,F.X)) := ⟨Quotient.lift f eq,cf.quotient_lift eq⟩
  letI : T2Space (Quotient s) := glueHausdorff a b ha hb ca cb
  refine ⟨{ Y := Quotient s
            trace := ⟨q ∘ Sum.inl,cq.comp continuous_inl⟩
            disk := fun i => ⟨fun y => q (.inr (i,y)),cq.comp
              (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩
            attach := fun i x => Quotient.sound (Seam.across (a := a) (b := b) (i,x))
            p := p
            path := g.uncurry
            startT := fun x => (hH x).1
            startD := fun i y => (hK i y).1
            finish := ?_ }⟩
  intro z
  induction z using Quotient.inductionOn with
  | _ z =>
    cases z with
    | inl x => exact (hH x).2
    | inr y => exact (hK y.1 y.2).2

open TOP05

section Transport
variable {X : Type} [TopologicalSpace X] (V : PlaneBundle ℝ X)

def rebase {p q : X} (e : p = q) : V.Fiber p ≃ₗ[ℝ] V.Fiber q := by
  subst q
  exact LinearEquiv.refl _ _

theorem rebase_point {p q : X} (e : p = q) (v : V.Fiber p) :
    V.point q (rebase V e v) = V.point p v := by
  subst q
  rfl

theorem point_cont (p : X) : Continuous (V.point p) :=
  continuous_sigmaMk.comp (FiberBundle.continuous_totalSpaceMk
    (V.part (V.rank p)).F (V.part (V.rank p)).E ⟨p,rfl⟩)

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

theorem contraction_frame (H : C(Y × Time,X)) (p : X) (endpt : ∀ y, H (y,1) = p) :
    ∃ L : ∀ y, V.Fiber p ≃ₗ[ℝ] V.Fiber (H (y,0)),
      Continuous (fun z : Y × V.Fiber p => V.point (H (z.1,0)) (L z.1 z.2)) := by
  let D := V.pullback H
  let T := fun n => Classical.choice (moves D n)
  let w : ∀ z : Y × V.Fiber p, D.Fiber (z.1,1) :=
    fun z => rebase V (endpt z.1).symm z.2
  refine ⟨fun y => (rebase V (endpt y).symm).trans (travel D T y 1 0),?_⟩
  have hw : Continuous (fun z : Y × V.Fiber p => D.point (z.1,1) (w z)) := by
    apply (pull_cont V H _ (continuous_fst.prodMk continuous_const) w).mpr
    exact ((point_cont V p).comp continuous_snd).congr fun z =>
      (rebase_point V (endpt z.1).symm z.2).symm
  have ht := travel_cont D T Prod.fst (fun _ => 1) (fun _ => 0) w
    continuous_fst continuous_const continuous_const hw
  exact (pull_cont V H (fun z : Y × V.Fiber p => (z.1,0))
    (continuous_fst.prodMk continuous_const)
    (fun z => travel D T z.1 1 0 (w z))).mp ht

end Transport

abbrev normalBundle (F : Family) := NormalSpec.stabilized F.A F.R.b.extra

namespace Cap
variable (c : Cap t)
abbrev Fiber := (normalBundle F).Fiber c.p

def frame (y : c.Y) : c.Fiber ≃ₗ[ℝ] (normalBundle F).Fiber (c.path (y,0)) :=
  (contraction_frame (normalBundle F) c.path c.p c.finish).choose y

def atPoint {x : F.X} (y : c.Y) (h : c.path (y,0) = x) :
    c.Fiber ≃ₗ[ℝ] (normalBundle F).Fiber x :=
  (c.frame y).trans (rebase _ h)

theorem over_cont {Z : Type} [TopologicalSpace Z] (y : Z → c.Y) (hy : Continuous y)
    (x : Z → F.X) (h : ∀ z, c.path (y z,0) = x z) (v : Z → c.Fiber) (hv : Continuous v) :
    Continuous (fun z => (normalBundle F).point (x z) (c.atPoint (y z) (h z) (v z))) := by
  exact ((contraction_frame (normalBundle F) c.path c.p c.finish).choose_spec.comp
    (hy.prodMk hv)).congr fun z => (rebase_point _ (h z) _).symm

def alongT (x : t.T) := c.atPoint (c.trace x) (c.startT x)
def alongD (i : Fin F.n) (y : Disk F.S.dim) := c.atPoint (c.disk i y) (c.startD i y)

theorem agree (i : Fin F.n) (x : F.S) (v : c.Fiber) :
    HEq (c.alongD i (F.sphere.rim x) v) (c.alongT (t.j.incl (F.e i x)) v) := by
  have aux {x y : F.X} {a b : c.Y} (e : a = b)
      (h : c.path (a,0) = x) (k : c.path (b,0) = y) :
      HEq (c.atPoint a h v) (c.atPoint b k v) := by
    subst b x y
    rfl
  exact aux (c.attach i x).symm _ _
end Cap

section Padding
variable {A B Y : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y] {j k : ℕ}

def splitStage (h : j ≤ k) : E k ≃L[ℝ] (E j × E (k-j)) :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod,E]
    omega)).toContinuousLinearEquiv

def pad (h : j ≤ k) (L : (A × E j) ≃ₗ[ℝ] (B × E j)) :
    (A × E k) ≃ₗ[ℝ] (B × E k) :=
  let s := (splitStage h).toLinearEquiv
  ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ A) s).trans
    (LinearEquiv.prodAssoc ℝ A _ _).symm).trans
    ((L.prodCongr (LinearEquiv.refl ℝ _)).trans
    ((LinearEquiv.prodAssoc ℝ B _ _).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ B) s.symm)))

theorem pad_eq (h : j ≤ k) (L : (A × E j) ≃ₗ[ℝ] (B × E j))
    (a : A) (b : B) (e : ∀ z, L (a,z) = (b,z)) (w : E k) :
    pad h L (a,w) = (b,w) := by
  let s := splitStage h
  change ((L (a,(s w).1)).1,s.symm ((L (a,(s w).1)).2,(s w).2)) = _
  rw [e]
  exact Prod.ext rfl (s.symm_apply_apply w)

theorem pad_cont (h : j ≤ k) (L : Y → (A × E j) ≃ₗ[ℝ] (B × E j))
    (c : Continuous (fun z : Y × A × E j => L z.1 z.2)) :
    Continuous (fun z : Y × A × E k => pad h (L z.1) z.2) := by
  let s := splitStage h
  have cs := s.continuous.comp (continuous_snd.comp
    (continuous_snd : Continuous (Prod.snd : Y × A × E k → A × E k)))
  have cp := c.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk cs.fst))
  exact cp.fst.prodMk (s.symm.continuous.comp (cp.snd.prodMk cs.snd))
end Padding

namespace Cap
variable (c : Cap t)

def normalAt (x : t.T) : c.Fiber ≃ₗ[ℝ] NormalSpec.normal (W F) F.R.b.emb (baseMap t.lift x) :=
  (c.alongT x).trans (F.R.b.iso _).symm

def target (x : t.T) : (Tangent (W F) (baseMap t.lift x) × c.Fiber) ≃ₗ[ℝ] E F.R.b.ambient :=
  letI := F.R.compact
  ((LinearEquiv.refl ℝ _).prodCongr (c.normalAt x)).trans
    ((NormalBundles.ambient (W F) |>.2 _ _ F.R.b.regular).2 (baseMap t.lift x)).choose

theorem target_apply (x : t.T) (w : E (W F).dim) (v : c.Fiber) :
    c.target x (w,v) = NormalSpec.derivative (W F) F.R.b.emb (baseMap t.lift x) w +
      (c.normalAt x v).val := by
  letI := F.R.compact
  exact ((NormalBundles.ambient (W F) |>.2 _ _ F.R.b.regular).2
    (baseMap t.lift x)).choose_spec w (c.normalAt x v)

theorem normalAt_cont :
    Continuous (fun z : t.T × c.Fiber => (c.normalAt z.1 z.2).val) := by
  have hc := c.over_cont (fun z : t.T × c.Fiber => c.trace z.1)
    (c.trace.continuous.comp continuous_fst) _ (fun z => c.startT z.1)
    Prod.snd continuous_snd
  have hp := (pull_cont (normalBundle F) F.R.f (fun z : t.T × c.Fiber => baseMap t.lift z.1)
    (t.smooth.continuous.comp continuous_fst) (fun z => c.alongT z.1 z.2)).mpr hc
  have aux (Z : Type) [TopologicalSpace Z] (y : Z → W F)
      (v : ∀ z, (normalBundle F).Fiber (F.R.f (y z)))
      (hv : Continuous fun z => ((normalBundle F).pullback F.R.f).point (y z) (v z)) :
      Continuous fun z => ((F.R.b.iso (y z)).symm (v z)).val := F.R.b.inverse.comp hv
  unfold normalAt
  simp only [LinearEquiv.trans_apply]
  exact aux _ (fun z : t.T × c.Fiber => baseMap t.lift z.1) (fun z => c.alongT z.1 z.2) hp

abbrev Input := E (F.S.dim+1) × E F.P.dim × c.Fiber

structure DiskFrame (i : Fin F.n) (j : ℕ) where
  out : F.S → E (W F).dim
  outward : ∀ x, Outward (W F) (baseMap (F.core i).lift x) (out x)
  L : Disk F.S.dim → (c.Input × E j) ≃ₗ[ℝ] (E F.R.b.ambient × E j)
  cont : Continuous (fun z : Disk F.S.dim × c.Input × E j => L z.1 z.2)
  rim : ∀ x (w : Tangent F.S x) (s : ℝ) (r : E F.P.dim) (v : c.Fiber) (z : E j),
    L (F.sphere.rim x)
      ((NormalSpec.derivative F.S F.sphere.radial x w + s • F.sphere.radial x,r,v),z) =
      (c.target (t.j.incl (F.e i x))
        (derivative (F.core i).lift x w + s • out x + ambientN F (F.e i x) r,v),z)

theorem rim_target (i : Fin F.n) (x : F.S) (v : c.Fiber) (w : E (W F).dim) :
    ∃ n : NormalSpec.normal (W F) F.R.b.emb (baseMap (F.core i).lift x),
      HEq (c.alongD i (F.sphere.rim x) v) (F.R.b.iso _ n) ∧
      NormalSpec.derivative (W F) F.R.b.emb (baseMap (F.core i).lift x) w + n.val =
        c.target (t.j.incl (F.e i x)) (w,v) := by
  rw [c.target_apply]
  have he : baseMap (F.core i).lift x = baseMap t.lift (t.j.incl (F.e i x)) :=
    congrArg down ((F.component i x).symm.trans (t.rim _).symm)
  rw [he]
  refine ⟨c.normalAt _ v,?_,rfl⟩
  unfold normalAt
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact c.agree i x v

theorem diskFrame (i : Fin F.n) (h : Compatible F i) : ∃ j, Nonempty (c.DiskFrame i j) := by
  obtain ⟨out,j,ho,T,ct,ht⟩ := h
  let L := fun y : Disk F.S.dim =>
    ((LinearEquiv.prodAssoc ℝ (E (F.S.dim+1)) (E F.P.dim × c.Fiber) (E j)).trans
      ((LinearEquiv.refl ℝ _).prodCongr ((LinearEquiv.prodAssoc ℝ (E F.P.dim) c.Fiber (E j)).trans
        ((LinearEquiv.refl ℝ _).prodCongr
          ((c.alongD i y).prodCongr (LinearEquiv.refl ℝ _)))))).trans (T y)
  refine ⟨j,⟨out,ho,L,?_,?_⟩⟩
  · let Y := Disk F.S.dim × c.Input × E j
    have cv := c.over_cont (fun z : Y => c.disk i z.1)
      ((c.disk i).continuous.comp continuous_fst) _ (fun z => c.startD i z.1)
      (fun z => z.2.1.2.2) continuous_snd.fst.snd.snd
    exact ct Y ContinuousMap.fst (fun z => c.alongD i z.1 z.2.1.2.2) cv
      ⟨_,continuous_snd.fst.fst⟩ ⟨_,continuous_snd.fst.snd.fst⟩ ⟨_,continuous_snd.snd⟩
  · intro x w s r v z
    obtain ⟨n,hn,eq⟩ := c.rim_target i x v
      (derivative (F.core i).lift x w + s • out x + ambientN F (F.e i x) r)
    exact (ht x w s r n z _ hn).trans (congrArg (fun a => (a,z)) eq)

def DiskFrame.raise {c : Cap t} {i : Fin F.n} {j k : ℕ} (d : c.DiskFrame i j) (h : j ≤ k) :
    c.DiskFrame i k where
  out := d.out
  outward := d.outward
  L y := pad h (d.L y)
  cont := pad_cont h d.L d.cont
  rim x w s r v := pad_eq h _ _ _ (d.rim x w s r v)

theorem commonStage (h : ∀ i, Compatible F i) : ∃ j, Nonempty (∀ i, c.DiskFrame i j) := by
  choose j hj using fun i => c.diskFrame i (h i)
  exact ⟨Finset.univ.sup j,⟨fun i => (Classical.choice (hj i)).raise
    (Finset.le_sup (f := j) (Finset.mem_univ i))⟩⟩

end Cap

section Radial
open OddNullRound
variable {M : Space} {k : ℕ} (u : M → E k)

def radialMap (x : M) : (Tangent M x × ℝ) →ₗ[ℝ] E k :=
  (NormalSpec.derivative M u x).coprod (LinearMap.toSpanSingleton ℝ _ (u x))

theorem radial_bijective (dim : M.dim + 1 = k)
    (sm : ContMDiff M.model 𝓘(ℝ,E k) ∞ u) (unit : ∀ x, q (u x) = 1)
    (reg : ∀ x, Function.Injective (NormalSpec.derivative M u x)) (x : M) :
    Function.Bijective (radialMap u x) := by
  have hi : Function.Injective (radialMap u x) := by
    rintro ⟨v,r⟩ ⟨w,s⟩ h
    change NormalSpec.derivative M u x v + r • u x =
      NormalSpec.derivative M u x w + s • u x at h
    have e := congrArg (cov (u x)) h
    simp only [map_add,radial_normal u sm unit,map_smul,cov_self,unit,
      smul_eq_mul,mul_one,zero_add] at e
    subst s
    exact Prod.ext (reg x (add_right_cancel h)) rfl
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  change Module.finrank ℝ (E M.dim × ℝ) = Module.finrank ℝ (E k)
  simpa [Module.finrank_prod,E] using dim

theorem radial_cont (sm : ContMDiff M.model 𝓘(ℝ,E k) ∞ u) :
    Continuous (fun z : TangentBundle M.model M × ℝ =>
      radialMap u z.1.1 (z.1.2,z.2)) := by
  have hd := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E k)).continuous.snd.comp
    (sm.continuous_tangentMap (by simp))
  exact (hd.comp continuous_fst).add (continuous_snd.smul
    (sm.continuous.comp ((FiberBundle.continuous_proj (E M.dim)
      (TangentSpace M.model : M → Type)).comp continuous_fst)))
end Radial

section Latitude
open OddNullRound

variable {k : ℕ}

/-- Factor the rotation into shears. Unlike an expression using a normalized
radial vector, this is invertible even at zero. -/
def turn (a b : ℝ) (v : E k) : (E k × ℝ) ≃ₗ[ℝ] (E k × ℝ) :=
  let swap := LinearEquiv.prodComm ℝ (E k) ℝ
  let U := (LinearEquiv.refl ℝ (E k)).skewProd (LinearEquiv.refl ℝ ℝ)
    ((-((1+a)/b)) • cov v)
  let V := (LinearEquiv.refl ℝ ℝ).skewProd (LinearEquiv.refl ℝ (E k))
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b • v))
  U.trans (swap.trans (V.trans (swap.symm.trans U)))

theorem turn_apply (a b : ℝ) (v w : E k) (z : ℝ) :
    turn a b v (w,z) =
      let d := (1+a)/b
      let t := z + (-d) * cov v w
      let y := w + t • (b • v)
      (y,t + (-d) * cov v y) := rfl

theorem turn_cont (a b : ℝ) :
    Continuous (fun z : E k × E k × ℝ => turn a b z.1 z.2) := by
  simp_rw [show ∀ z : E k × E k × ℝ, turn a b z.1 z.2 =
    turn a b z.1 (z.2.1,z.2.2) from fun _ => rfl,turn_apply,cov_apply]
  unfold dot
  fun_prop

theorem turn_rim (a b : ℝ) (hu : a^2+b^2=1) (hb : 0 < b)
    (v w : E k) (hv : q v = 1) (hw : cov v w = 0) (s z : ℝ) :
    turn a b v (w + (b*z-a*s) • v,a*z+b*s) = (w+s • v,-z) := by
  have eq (r : ℝ) : cov v (w + r • v) = r := by
    rw [map_add,map_smul,hw,cov_self,hv,smul_eq_mul,mul_one,zero_add]
  let d := (1+a)/b
  have e : a*z+b*s + (-d)*(b*z-a*s) = -z + d*s := by
    unfold d
    field_simp
    linear_combination s * hu
  have e' : b*z-a*s + (-z+d*s)*b = s := by
    unfold d
    field_simp
    ring
  rw [turn_apply]
  dsimp only
  rw [eq,e,smul_smul,add_assoc,← add_smul,e',eq]
  exact Prod.ext rfl (show -z + d*s + -d*s = -z by ring)

theorem extendRadial (F : Family) :
    ∃ v : C(Disk F.S.dim,E (F.S.dim+1)), ∀ x, v (F.sphere.rim x) = F.sphere.radial x := by
  letI : CompactSpace F.S := F.sphere.closed.1
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension'
    (F.sphere.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective F.sphere))
    (⟨F.sphere.radial,F.sphere.smooth.continuous⟩ : C(F.S,E (F.S.dim+1)))
  exact ⟨v,congrFun hv⟩

theorem sphereUnit (F : Family) (x : F.S) : q (F.sphere.radial x) = 1 := by
  have hx := Set.mem_range_self (f := F.sphere.radial) x
  rw [F.sphere.onto] at hx
  exact hx

theorem spherePerp (F : Family) (x : F.S) (w : Tangent F.S x) :
    cov (F.sphere.radial x) (NormalSpec.derivative F.S F.sphere.radial x w) = 0 :=
  radial_normal _ F.sphere.smooth (sphereUnit F) x w

def diskTurn (F : Family) (a b : ℝ) (y : Disk F.S.dim) :=
  turn a b ((extendRadial F).choose y)

theorem eval_comp {A B V Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace V] [TopologicalSpace Y]
    (L : A → V → B) (h : Continuous (fun z : A × V => L z.1 z.2)) (p : C(Y,A)) :
    Continuous (fun z : Y × V => L (p z.1) z.2) :=
  h.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)

theorem diskTurn_cont (F : Family) (a b : ℝ) :
    Continuous (fun z : Disk F.S.dim × E (F.S.dim+1) × ℝ => diskTurn F a b z.1 z.2) := by
  unfold diskTurn
  exact eval_comp (fun v : E (F.S.dim+1) => ⇑(turn a b v)) (turn_cont a b)
    (extendRadial F).choose


theorem diskTurn_rim (F : Family) (a b : ℝ) (hu : a^2+b^2=1) (hb : 0 < b)
    (x : F.S) (w : Tangent F.S x) (s z : ℝ) :
    diskTurn F a b (F.sphere.rim x) (b • NormalSpec.derivative F.S F.sphere.radial x w +
      (b*z-a*s) • F.sphere.radial x,a*z+b*s) =
      (b • NormalSpec.derivative F.S F.sphere.radial x w + s • F.sphere.radial x,-z) := by
  unfold diskTurn
  rw [(extendRadial F).choose_spec x]
  exact turn_rim a b hu hb _ _ (sphereUnit F x)
    (by rw [map_smul,spherePerp,smul_zero]) s z
end Latitude

section Axes
open OddNullRound
variable (m : OddNullRoundSpec.Round F)

def caps : Caps F.P.dim F.n where
  c := m.c
  R := m.R
  r := m.r
  pos := m.pos
  small := m.small
  unit := m.unit
  apart := m.apart
  iso := m.iso
  onto := m.onto
  common := m.common

def axisMap (i : Fin F.n) : (E (F.S.dim+1) × ℝ) →ₗ[ℝ] E (F.P.dim+2) :=
  ((m.R i).comp (coordMap F)).coprod (LinearMap.toSpanSingleton ℝ _ (m.c i))

theorem axis_bijective (i : Fin F.n) : Function.Bijective (axisMap m i) := by
  have h (w : E (F.S.dim+1)) (s : ℝ) :
      cov (m.c i) (axisMap m i (w,s)) = s := by
    change cov (m.c i) (m.R i (coordMap F w) + s • m.c i) = s
    rw [map_add,map_smul,cov_self,show q (m.c i) = 1 from m.unit i,cov_apply,
      show dot (m.c i) (m.R i (coordMap F w)) = 0 from (caps m).orth i _]
    simp
  have hi : Function.Injective (axisMap m i) := by
    rintro ⟨v,r⟩ ⟨w,s⟩ e
    have f := congrArg (cov (m.c i)) e
    rw [h,h] at f
    subst s
    change m.R i (coordMap F v) + r • m.c i = m.R i (coordMap F w) + r • m.c i at e
    exact Prod.ext (tangent_inj F (caps m) i
      (congrArg ((caps m).width • ·) (add_right_cancel e))) rfl
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  simp [Module.finrank_prod,E,F.eqdim]

def axis (i : Fin F.n) := LinearEquiv.ofBijective (axisMap m i) (axis_bijective m i)

theorem axis_rim (i : Fin F.n) (x : F.S) :
    axis m i ((caps m).width • F.sphere.radial x,(caps m).height) =
      m.u (m.j.incl (F.e i x)) := by
  rw [m.rim]
  change m.R i (coordMap F ((caps m).width • F.sphere.radial x)) +
    (caps m).height • m.c i = _
  rw [map_smul,map_smul]
  exact add_comm _ _

theorem axis_deriv (i : Fin F.n) (x : F.S) (w : Tangent F.S x) :
    axis m i ((caps m).width • NormalSpec.derivative F.S F.sphere.radial x w,0) =
      NormalSpec.derivative m.T m.u (m.j.incl (F.e i x))
        (mfderiv F.P.model m.T.model m.j.incl (F.e i x)
          (mfderiv F.S.model F.P.model (F.e i) x w)) := by
  have e : m.u ∘ m.j.incl ∘ F.e i = circleMap F (caps m) i := funext (m.rim i)
  have hj := m.j.embedding.1.1.mdifferentiable (by simp)
  have he := (F.emb i).1.1.mdifferentiable (by simp)
  have h := mfderiv_comp x ((m.smooth _).mdifferentiableAt (by simp)) ((hj.comp he) x)
  rw [e,circle_deriv, mfderiv_comp x (hj _) (he x)] at h
  change m.R i (coordMap F ((caps m).width • NormalSpec.derivative F.S F.sphere.radial x w)) +
    (0:ℝ) • m.c i = _
  rw [zero_smul,add_zero,map_smul,map_smul]
  exact (DFunLike.congr_fun h w)
end Axes

section Exchange
open OddNullRound
variable (m : OddNullRoundSpec.Round F)

/-- The meridian scaled to absorb the radius of the latitude. -/
def meridian (i : Fin F.n) (x : F.S) :=
  axis m i ((-(caps m).height * (caps m).width) • F.sphere.radial x,
    (caps m).width * (caps m).width)

def exchange (i : Fin F.n) (y : Disk F.S.dim) :
    E (F.P.dim+2) ≃ₗ[ℝ] (E (F.S.dim+1) × ℝ) :=
  let C := caps m
  (axis m i).symm.trans ((diskTurn F C.height C.width y).trans
    ((LinearEquiv.smulOfNeZero ℝ _ C.width⁻¹ (inv_ne_zero C.width_pos.ne')).prodCongr
      (LinearEquiv.neg ℝ)))

theorem eval_sandwich {A B V Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace V] [TopologicalSpace Y]
    (L : Y → V → V) (h : Continuous (fun z : Y × V => L z.1 z.2))
    (u : A → V) (v : V → B) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z : Y × A => v (L z.1 (u z.2))) :=
  hv.comp (h.comp (continuous_fst.prodMk (hu.comp continuous_snd)))

theorem exchange_cont (i : Fin F.n) :
    Continuous (fun z : Disk F.S.dim × E (F.P.dim+2) => exchange m i z.1 z.2) := by
  let C := caps m
  let L : (E (F.S.dim+1) × ℝ) ≃ₗ[ℝ] (E (F.S.dim+1) × ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ _ C.width⁻¹ (inv_ne_zero C.width_pos.ne')).prodCongr (LinearEquiv.neg ℝ)
  unfold exchange
  simp only [LinearEquiv.trans_apply]
  exact eval_sandwich (fun y => ⇑(diskTurn F C.height C.width y))
    (diskTurn_cont F C.height C.width) (axis m i).symm L
    (axis m i).symm.continuous_of_finiteDimensional L.continuous_of_finiteDimensional

theorem exchange_rim (i : Fin F.n) (x : F.S) (w : Tangent F.S x) (s z : ℝ) :
    exchange m i (F.sphere.rim x)
      (NormalSpec.derivative m.T m.u (m.j.incl (F.e i x))
        (mfderiv F.P.model m.T.model m.j.incl (F.e i x)
          (mfderiv F.S.model F.P.model (F.e i) x w)) +
        s • meridian m i x + z • m.u (m.j.incl (F.e i x))) =
      (NormalSpec.derivative F.S F.sphere.radial x w + s • F.sphere.radial x,z) := by
  let C := caps m
  let v := F.sphere.radial x
  let d := NormalSpec.derivative F.S F.sphere.radial x w
  have e : (C.width • d,(0:ℝ)) + s • ((-C.height*C.width) • v,C.width*C.width) +
      z • (C.width • v,C.height) =
      (C.width • d + (C.width*z-C.height*(C.width*s)) • v,
        C.height*z+C.width*(C.width*s)) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.smul_fst,smul_smul,add_assoc,← add_smul]
      rw [show s * (-C.height * C.width) + z * C.width = C.width*z-C.height*(C.width*s) by ring]
    · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      ring
  rw [← axis_deriv,← axis_rim,meridian,← map_smul (axis m i) s,← map_smul (axis m i) z,
    ← map_add (axis m i),← map_add (axis m i),e]
  unfold exchange
  dsimp only
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,
    diskTurn_rim F C.height C.width (by rw [C.width_sq]; ring) C.width_pos]
  change (C.width⁻¹ • (C.width • d + (C.width*s) • v),- -z) = (d + s • v,z)
  rw [mul_smul,← smul_add,inv_smul_smul₀ C.width_pos.ne',neg_neg]
end Exchange

section Combine
variable {A B C D : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] {j : ℕ}

/-- Pass the last line through the comparison unchanged. -/
def combine (P : A ≃ₗ[ℝ] (B × ℝ)) (Q : ((B × C) × E j) ≃ₗ[ℝ] D) :
    ((A × C) × E j) ≃ₗ[ℝ] (D × ℝ) where
  toFun x := (Q (((P x.1.1).1,x.1.2),x.2),(P x.1.1).2)
  invFun y := ((P.symm ((Q.symm y.1).1.1,y.2),(Q.symm y.1).1.2),(Q.symm y.1).2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; rw [← map_add]; rfl
  map_smul' r x := by simp; rw [← map_smul]; rfl

theorem combine_apply (P : A ≃ₗ[ℝ] (B × ℝ)) (Q : ((B × C) × E j) ≃ₗ[ℝ] D)
    (a : A) (c : C) (z : E j) :
    combine P Q ((a,c),z) = (Q (((P a).1,c),z),(P a).2) := rfl

theorem combine_cont [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {Y : Type} [TopologicalSpace Y]
    (P : Y → A ≃ₗ[ℝ] (B × ℝ)) (Q : Y → ((B × C) × E j) ≃ₗ[ℝ] D)
    (hp : Continuous (fun z : Y × A => P z.1 z.2))
    (hq : Continuous (fun z : Y × (B × C) × E j => Q z.1 z.2)) :
    Continuous (fun z : Y × (A × C) × E j => combine (P z.1) (Q z.1) z.2) := by
  have h : Continuous (fun z : Y × (A × C) × E j => P z.1 z.2.1.1) :=
    hp.comp (continuous_fst.prodMk continuous_snd.fst.fst)
  exact (hq.comp (continuous_fst.prodMk ((h.fst.prodMk continuous_snd.fst.snd).prodMk
    continuous_snd.snd))).prodMk h.snd
end Combine

namespace Cap.DiskFrame
variable {c : Cap t} {i : Fin F.n} {j : ℕ} (d : c.DiskFrame i j) (m : OddNullRoundSpec.Round F)

def rotated (y : Disk F.S.dim) := combine (exchange m i y) (d.L y)

theorem rotated_cont :
    Continuous (fun z : Disk F.S.dim × (E (F.P.dim+2) × E F.P.dim × c.Fiber) × E j =>
      d.rotated m z.1 z.2) := combine_cont (exchange m i) d.L (exchange_cont m i) d.cont

theorem rotated_rim (x : F.S) (w : Tangent F.S x) (s z : ℝ) (r : E F.P.dim)
    (v : c.Fiber) (u : E j) :
    d.rotated m (F.sphere.rim x)
      ((NormalSpec.derivative m.T m.u (m.j.incl (F.e i x))
        (mfderiv F.P.model m.T.model m.j.incl (F.e i x)
          (mfderiv F.S.model F.P.model (F.e i) x w)) +
        s • meridian m i x + z • m.u (m.j.incl (F.e i x)),r,v),u) =
      ((c.target (t.j.incl (F.e i x))
        (derivative (F.core i).lift x w + s • d.out x + ambientN F (F.e i x) r,v),u),z) := by
  simp only [rotated,combine_apply,exchange_rim,d.rim]
end Cap.DiskFrame

open private half depthZero edgeD from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
open private transverse from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceCoordinates
open Filter OddNullRound
open scoped Topology

/-- A strictly increasing height direction at a boundary maximum points out. -/
theorem outward_of_max {M : Space} {x : M} (bd : x ∈ M.model.boundary M)
    {h : M → ℝ} {L : E M.dim →L[ℝ] ℝ} (dh : HasMFDerivAt M.model 𝓘(ℝ,ℝ) h x L)
    (hm : ∀ y, h y ≤ h x) (v : E M.dim) (pos : 0 < L v) : Outward M x v := by
  obtain ⟨i,hi,hr⟩ := half bd
  refine ⟨bd,i,hi,lt_of_not_ge fun hv => pos.not_ge ?_⟩
  let H := writtenInExtChartAt M.model 𝓘(ℝ,ℝ) x h
  have hd : HasFDerivWithinAt H L (range M.model) (extChartAt M.model x x) := dh.2
  have hx : H (extChartAt M.model x x) = h x := by
    change h ((extChartAt M.model x).symm (extChartAt M.model x x)) = _
    rw [(extChartAt M.model x).left_inv (mem_extChartAt_source x)]
  have mx : IsLocalMaxOn H (range M.model) (extChartAt M.model x x) := by
    apply Eventually.of_forall
    intro y
    change H y ≤ H _
    rw [hx]
    exact hm ((extChartAt M.model x).symm y)
  apply mx.hasFDerivWithinAt_nonpos hd
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hr,Pi.add_apply,depthZero bd hr,zero_add,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (le_of_lt ht) hv

section Meridian
variable (m : OddNullRoundSpec.Round F)

theorem unit_u (y : m.T) : q (m.u y) = 1 := by
  have h := mem_range_self (f := m.u) y
  rw [m.image] at h
  exact h.1

def traceRadial (y : m.T) : (Tangent m.T y × ℝ) ≃ₗ[ℝ] E (F.P.dim+2) :=
  LinearEquiv.ofBijective (radialMap m.u y)
    (radial_bijective m.u (by rw [m.j.dim]) m.smooth (unit_u m) m.regular y)

theorem meridian_eq (i : Fin F.n) (x : F.S) :
    meridian m i x = m.c i - (caps m).height • m.u (m.j.incl (F.e i x)) := by
  have e : axis m i (0,1) = m.c i := by
    change m.R i (coordMap F 0) + (1:ℝ) • m.c i = _
    simp
  rw [← axis_rim,← e,← map_smul (axis m i),← map_sub (axis m i)]
  apply congrArg (axis m i)
  apply Prod.ext
  · simp [mul_smul]
  · simp only [Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
    rw [← sq,(caps m).width_sq,sq]

theorem height_rim (i : Fin F.n) (x : F.S) :
    cov (m.c i) (m.u (m.j.incl (F.e i x))) = (caps m).height := by
  rw [m.rim,cov_apply,dot_pair,show q (m.c i) = 1 from m.unit i,
    show dot (m.c i) (m.R i (OddNullRoundSpec.radial F x)) = 0 from (caps m).orth i _]
  simp [caps,Caps.height]

theorem height_le (i : Fin F.n) (y : m.T) : cov (m.c i) (m.u y) ≤ (caps m).height := by
  have h := mem_range_self (f := m.u) y
  rw [m.image] at h
  have le : (caps m).r^2 ≤ q (m.u y - (caps m).c i) := h.2 i
  change cov ((caps m).c i) (m.u y) ≤ _
  linarith [(caps m).latitude (m.u y) (unit_u m y) i]

theorem meridian_lift (i : Fin F.n) (x : F.S) :
    ∃ v : Tangent m.T (m.j.incl (F.e i x)),
      NormalSpec.derivative m.T m.u (m.j.incl (F.e i x)) v = meridian m i x ∧
      Outward m.T (m.j.incl (F.e i x)) v := by
  let y := m.j.incl (F.e i x)
  obtain ⟨⟨v,s⟩,e⟩ := (traceRadial m y).surjective (meridian m i x)
  change NormalSpec.derivative m.T m.u y v + s • m.u y = _ at e
  have hs := congrArg (cov (m.u y)) e
  have hy : cov (m.c i) (m.u y) = (caps m).height := height_rim m i x
  rw [meridian_eq,map_add,radial_normal _ m.smooth (unit_u m),map_smul,cov_self,
    unit_u,map_sub,cov_symm (m.u y) (m.c i),hy] at hs
  change 0 + s • (1:ℝ) = (caps m).height - cov (m.u y) ((caps m).height • m.u y) at hs
  simp [map_smul,cov_self,unit_u] at hs
  rw [hs,zero_smul,add_zero] at e
  refine ⟨v,e,?_⟩
  let L := (cov (m.c i)).toContinuousLinearMap
  have d := (L.hasFDerivAt (x := m.u y)).hasMFDerivAt.comp y
    ((m.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt
  have bd : y ∈ m.T.model.boundary m.T := by rw [← m.full]; exact mem_range_self _
  apply outward_of_max bd d (fun z => (height_le m i z).trans_eq hy.symm) v
  change 0 < cov (m.c i) (NormalSpec.derivative m.T m.u y v)
  rw [e,meridian_eq,map_sub,cov_self,show q (m.c i) = 1 from m.unit i,map_smul,height_rim,
    smul_eq_mul,← sq]
  exact (caps m).ht
end Meridian

section Inverse
open Bundle
variable {M : Space} {Y V B : Type} [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem tangent_inverse (x : Y → M) (cx : Continuous x)
    (L : ∀ y, (Tangent M (x y) × V) ≃ₗ[ℝ] B)
    (cl : ∀ (Z : Type) [TopologicalSpace Z] (p : Z → Y), Continuous p →
      ∀ (w : ∀ z, Tangent M (x (p z))) (v : Z → V),
        Continuous (fun z => (⟨x (p z),w z⟩ : TangentBundle M.model M)) → Continuous v →
        Continuous (fun z => L (p z) (w z,v z)))
    (b : Y → B) (cb : Continuous b) :
    Continuous (fun y => ((⟨x y,((L y).symm (b y)).1⟩ : TangentBundle M.model M),
      ((L y).symm (b y)).2)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let τ := trivializationAt (E M.dim) (TangentSpace M.model) (x y)
  let U := x ⁻¹' τ.baseSet
  apply ContinuousOn.continuousAt _ ((τ.open_baseSet.preimage cx).mem_nhds
    (show y ∈ U from FiberBundle.mem_baseSet_trivializationAt (E M.dim) (TangentSpace M.model) (x y)))
  rw [continuousOn_iff_continuous_domRestrict]
  let T (u : U) := (τ.continuousLinearEquivAt ℝ (x u.val) u.property).symm
  let A (u : U) := ((T u).prodCongr (ContinuousLinearEquiv.refl ℝ V)).trans
    (L u.val).toContinuousLinearEquiv
  have lift (w : U → E M.dim) (cw : Continuous w) :
      Continuous fun u : U => (⟨x u.val,T u (w u)⟩ : TangentBundle M.model M) := by
    have c := τ.continuousOn_symm.comp_continuous ((cx.comp continuous_subtype_val).prodMk cw)
      (fun u => ⟨u.property,trivial⟩)
    apply c.congr
    intro u
    dsimp [T]
    rw [Trivialization.symm_continuousLinearEquivAt_eq,Trivialization.symmL_apply _ u.property]
  have ca : Continuous fun u => (A u).toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro w
    exact cl U Subtype.val continuous_subtype_val (fun u => T u w.1) (fun _ => w.2)
      (lift _ continuous_const) continuous_const
  have ci : Continuous fun u => (A u).symm.toContinuousLinearMap := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have c := (contDiffAt_map_inverse (n := 1) (A u)).continuousAt.comp
      (f := fun w => (A w).toContinuousLinearMap) ca.continuousAt
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using c
  have cv := ci.clm_apply (cb.comp continuous_subtype_val)
  apply ((lift _ cv.fst).prodMk cv.snd).congr
  intro u
  change ((⟨x u.val,T u ((T u).symm _)⟩ : TangentBundle M.model M),_) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl
end Inverse

theorem eval_pair {A B C Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace Y] (L : A → B → C)
    (h : Continuous (fun p : A × B => L p.1 p.2)) {a : Y → A} {b : Y → B}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun y => L (a y) (b y)) :=
  h.comp (ha.prodMk hb)

namespace Cap
variable (c : Cap t)

abbrev Model := ((normalBundle F).part ((normalBundle F).rank c.p)).F

def identify : c.Fiber ≃L[ℝ] c.Model :=
  VectorBundle.continuousLinearEquivAt ℝ c.Model
    ((normalBundle F).part ((normalBundle F).rank c.p)).E ⟨c.p,rfl⟩

theorem target_cont {Y : Type} [TopologicalSpace Y] (p : Y → t.T) (cp : Continuous p)
    (w : ∀ y, Tangent (W F) (baseMap t.lift (p y))) (v : Y → c.Fiber)
    (cw : Continuous (fun y => (⟨baseMap t.lift (p y),w y⟩ : TangentBundle (W F).model (W F))))
    (cv : Continuous v) : Continuous (fun y => c.target (p y) (w y,v y)) := by
  simp_rw [target_apply]
  exact (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E F.R.b.ambient)).continuous.snd.comp
    (F.R.b.regular.1.continuous_tangentMap (by simp))).comp cw).add
      (eval_pair (fun x v => (c.normalAt x v).val) c.normalAt_cont cp cv)

theorem target_inv {Y : Type} [TopologicalSpace Y] (p : Y → t.T) (cp : Continuous p)
    (b : Y → E F.R.b.ambient) (cb : Continuous b) :
    Continuous (fun y => ((⟨baseMap t.lift (p y),((c.target (p y)).symm (b y)).1⟩ :
      TangentBundle (W F).model (W F)),((c.target (p y)).symm (b y)).2)) := by
  let L := fun y => ((LinearEquiv.refl ℝ _).prodCongr c.identify.symm.toLinearEquiv).trans
    (c.target (p y))
  have h := tangent_inverse (M := W F) (fun y => baseMap t.lift (p y))
    (t.smooth.continuous.comp cp) L (fun Z _ g cg w v cw cv =>
      c.target_cont (p ∘ g) (cp.comp cg) w _ cw (c.identify.symm.continuous.comp cv)) b cb
  exact h.fst.prodMk (c.identify.symm.continuous.comp h.snd |>.congr fun y =>
    c.identify.symm_apply_apply _)
end Cap

structure Coordinates (t : Trace F) where
  u : t.T → E (F.P.dim+2)
  sm : ContMDiff t.T.model 𝓘(ℝ,E (F.P.dim+2)) ∞ u
  unit : ∀ x, q (u x) = 1
  reg : ∀ x, Function.Injective (NormalSpec.derivative t.T u x)

namespace Coordinates
variable (a : Coordinates t)

def rad (x : t.T) : (Tangent t.T x × ℝ) ≃ₗ[ℝ] E (F.P.dim+2) :=
  LinearEquiv.ofBijective (radialMap a.u x)
    (radial_bijective a.u (by rw [t.j.dim]) a.sm a.unit a.reg x)

theorem rad_apply (x : t.T) (v : E t.T.dim) (s : ℝ) :
    a.rad x (v,s) = NormalSpec.derivative t.T a.u x v + s • a.u x := rfl

theorem rad_inv {Y : Type} [TopologicalSpace Y] (p : Y → t.T) (cp : Continuous p)
    (b : Y → E (F.P.dim+2)) (cb : Continuous b) :
    Continuous (fun y => ((⟨p y,((a.rad (p y)).symm (b y)).1⟩ :
      TangentBundle t.T.model t.T),((a.rad (p y)).symm (b y)).2)) := by
  apply tangent_inverse (M := t.T) p cp (fun y => a.rad (p y)) _ b cb
  intro Z _ g cg w v cw cv
  exact (radial_cont _ a.sm).comp (cw.prodMk cv)

end Coordinates

abbrev push {P M : Space} (l : BoundaryMarking P M) (x : P) : E P.dim →L[ℝ] E M.dim :=
  mfderiv P.model M.model l.incl x

theorem core_deriv (t : Trace F) (i : Fin F.n) (x : F.S) (w : E F.S.dim) :
    derivative (F.core i).lift x w =
    derivative t.lift (t.j.incl (F.e i x))
      (push t.j (F.e i x) (mfderiv F.S.model F.P.model (F.e i) x w)) := by
  have e : baseMap (F.core i).lift = baseMap t.lift ∘ (t.j.incl ∘ F.e i) :=
    funext fun y => congrArg down ((F.component i y).symm.trans (t.rim _).symm)
  have h := t.j.embedding.1.1.mdifferentiable (by simp)
  have g := (F.emb i).1.1.mdifferentiable (by simp)
  have d := mfderiv_comp x ((t.smooth _).mdifferentiableAt (by simp)) ((h.comp g) x)
  rw [← e,mfderiv_comp x (h _) (g x)] at d
  exact DFunLike.congr_fun d w

abbrev Domain (c : Cap t) (j : ℕ) := (E (F.P.dim+2) × E F.P.dim × c.Fiber) × E j
abbrev Codomain (F : Family) (j : ℕ) := (E F.R.b.ambient × E j) × ℝ
abbrev Iso (c : Cap t) (j : ℕ) := Domain c j ≃ₗ[ℝ] Codomain F j

def Matches (a : Coordinates t) {c : Cap t} {j : ℕ} (p : F.P) (L : Iso c j)
    (v : E t.T.dim) (o : E (W F).dim) : Prop :=
  ∀ (w : E F.P.dim) (s z : ℝ) (r : E F.P.dim) (n : c.Fiber) (u : E j),
    L ((a.rad (t.j.incl p) (push t.j p w + s • v,z),r,n),u) =
      ((c.target (t.j.incl p)
        (derivative t.lift (t.j.incl p) (push t.j p w) + s • o + ambientN F p r,n),u),z)

structure Filled (a : Coordinates t) (c : Cap t) (j : ℕ) (i : Fin F.n) where
  L : Disk F.S.dim → Iso c j
  cont : Continuous (fun z : Disk F.S.dim × Domain c j => L z.1 z.2)
  rim : ∀ x, ∃ (v : E t.T.dim) (o : E (W F).dim),
    Outward t.T (t.j.incl (F.e i x)) v ∧ Outward (W F) (F.l.incl (F.g (F.e i x))) o ∧
    Matches a (F.e i x) (L (F.sphere.rim x)) v o

theorem filled (m : OddNullRoundSpec.Round F) (t : Trace F) (ht : t.T = m.T)
    (hj : HEq t.j m.j) (c : Cap t) (j : ℕ) (d : ∀ i, c.DiskFrame i j) :
    ∃ a : Coordinates t, Nonempty (∀ i, Filled a c j i) := by
  cases m with
  | mk T l full compact o ind u centers r R pos small unit apart emb sm reg im hole iso onto common rim =>
    dsimp only at ht hj
    subst T
    obtain rfl := eq_of_heq hj
    let m : OddNullRoundSpec.Round F := ⟨t.T,t.j,full,compact,o,ind,u,centers,r,R,pos,small,
      unit,apart,emb,sm,reg,im,hole,iso,onto,common,rim⟩
    let a : Coordinates t := ⟨u,sm,unit_u m,reg⟩
    refine ⟨a,⟨fun i => ⟨(d i).rotated m,(d i).rotated_cont m,?_⟩⟩⟩
    intro x
    obtain ⟨v,hv,ho⟩ := meridian_lift m i x
    refine ⟨v,(d i).out x,ho,?_,?_⟩
    · have h := (d i).outward x
      rwa [show baseMap (F.core i).lift x = F.l.incl (F.g (F.e i x)) from
        (congrArg down (F.component i x).symm).trans (F.covers _)] at h
    · intro w s z r' n u'
      let A := mfderiv F.S.model F.P.model (F.e i) x
      have sur : Function.Surjective A :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
          (by change Module.finrank ℝ (E F.S.dim) = Module.finrank ℝ (E F.P.dim)
              rw [F.eqdim])).mp ((F.emb i).1.2 x)
      obtain ⟨w,rfl⟩ := sur w
      have h := (d i).rotated_rim m x w s z r' n u'
      rw [core_deriv t,← hv,← map_smul,← map_add] at h
      exact h

theorem span_outward {B M : Space} {l : BoundaryMarking B M}
    {om : GEO12.Orientation M} {ob : GEO12.Orientation B} (h : BoundaryOrientation l om ob)
    (p : B) (v : E M.dim) (hv : Outward M (l.incl p) v) (y : E M.dim) :
    ∃ (w : E B.dim) (s : ℝ), push l p w + s • v = y := by
  let L : (E B.dim × ℝ) →ₗ[ℝ] E M.dim :=
    (push l p).toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ v)
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨w,s⟩ e
    change push l p w + s • v = 0 at e
    have hs : s = 0 := by
      by_contra ne
      apply transverse l h p v hv ((-s⁻¹) • w)
      change push l p _ = v
      rw [map_smul,eq_neg_of_add_eq_zero_left e,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ ne]
    subst s
    rw [zero_smul,add_zero] at e
    exact Prod.ext (l.embedding.1.2 p (e.trans (map_zero (push l p)).symm)) rfl
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [E,Module.finrank_prod,l.dim])).mp hi
  obtain ⟨⟨w,s⟩,e⟩ := sur y
  exact ⟨w,s,e⟩

theorem prescribed_span (t : Trace F) (p : F.P) (o : E (W F).dim)
    (ho : Outward (W F) (F.l.incl (F.g p)) o) (b : E (W F).dim) :
    ∃ (w r : E F.P.dim) (s : ℝ),
      derivative t.lift (t.j.incl p) (push t.j p w) + s • o + ambientN F p r = b := by
  obtain ⟨y,s,rfl⟩ := span_outward F.induced (F.g p) o ho b
  obtain ⟨⟨w,r⟩,rfl⟩ := (F.framed p).2 y
  have e : derivative t.lift (t.j.incl p) (push t.j p w) = push F.l (F.g p) (DG F p w) :=
    edgeD t.data p w
  refine ⟨w,r,s,?_⟩
  change _ = push F.l (F.g p) (DG F p w + ∑ i, r i • F.N i p) + _
  rw [e,map_add,add_right_comm]
  rfl

section Adjust
variable {a : Coordinates t} {c : Cap t} {j : ℕ} {p : F.P} {v : E t.T.dim} {o : E (W F).dim}

theorem matches_surjective (L : Domain c j →ₗ[ℝ] Codomain F j)
    (ho : Outward (W F) (F.l.incl (F.g p)) o)
    (h : ∀ (w : E F.P.dim) (s z : ℝ) (r : E F.P.dim) (n : c.Fiber) (u : E j),
      L ((a.rad (t.j.incl p) (push t.j p w + s • v,z),r,n),u) =
        ((c.target (t.j.incl p)
          (derivative t.lift (t.j.incl p) (push t.j p w) + s • o + ambientN F p r,n),u),z)) :
    Function.Surjective L := by
  rintro ⟨⟨b,u⟩,z⟩
  obtain ⟨⟨y,n⟩,rfl⟩ := (c.target (t.j.incl p)).surjective b
  obtain ⟨w,r,s,rfl⟩ := prescribed_span t p o ho y
  exact ⟨_,h w s z r n u⟩

theorem convex_out {M : Space} {x : M} {v w : E M.dim}
    (hv : Outward M x v) (hw : Outward M x w) (s : Time) :
    Outward M x ((1-s.val) • v + s.val • w) := by
  obtain ⟨bd,i,hi,hv⟩ := hv
  obtain ⟨_,k,hk,hw⟩ := hw
  obtain rfl : i = k := Fin.ext (by omega)
  refine ⟨bd,i,hi,?_⟩
  change (1-s.val) * v i + s.val * w i < 0
  rcases s.property.1.eq_or_lt with h|h
  · rw [← h]; simpa using hv
  · exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) hv.le)
      (mul_neg_of_pos_of_neg h hw)

/-- Read the normal columns from the rim comparison itself and replace its
first block by the actual differential in the fixed ambient coordinates. -/
def actual (a : Coordinates t) (p : F.P) (L : Iso c j) :
    Domain c j →ₗ[ℝ] Codomain F j where
  toFun x :=
    let y := (a.rad (t.j.incl p)).symm x.1.1
    ((c.target (t.j.incl p) (derivative t.lift (t.j.incl p) y.1,x.1.2.2),x.2),y.2) +
      L ((0,x.1.2.1,0),0)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rw [show ((0,x.1.2.1 + y.1.2.1,(0:c.Fiber)),(0:E j)) =
      (((0,x.1.2.1,0),0) : Domain c j) + ((0,y.1.2.1,0),0) by simp [Prod.mk_add_mk],map_add]
    rw [add_add_add_comm]
    simp only [Prod.mk_add_mk,← map_add]
    rw [map_add (derivative t.lift _)]
  map_smul' s x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]
    rw [show ((0,s • x.1.2.1,(0:c.Fiber)),(0:E j)) =
      s • (((0,x.1.2.1,0),0) : Domain c j) by simp [Prod.smul_mk],map_smul]
    simp only [Prod.smul_mk,← map_smul]
    rw [map_smul (derivative t.lift _)]

theorem actual_apply {L : Iso c j} (h : Matches a p L v o)
    (y : E t.T.dim) (r : E F.P.dim) (n : c.Fiber) (u : E j) (z : ℝ) :
    actual a p L ((a.rad (t.j.incl p) (y,z),r,n),u) =
      ((c.target (t.j.incl p) (derivative t.lift (t.j.incl p) y + ambientN F p r,n),u),z) := by
  have e := h 0 0 0 r 0 0
  simp only [map_zero,zero_smul,add_zero,zero_add,Prod.mk_zero_zero] at e
  change ((c.target _ (derivative t.lift _
    (((a.rad _).symm (a.rad _ (y,z))).1),n),u),
    ((a.rad _).symm (a.rad _ (y,z))).2) + L ((0,r,0),0) = _
  rw [LinearEquiv.symm_apply_apply,e]
  simp only [Prod.mk_add_mk,add_zero,← map_add]

def interpolate (a : Coordinates t) (p : F.P) (L : Iso c j) (s : Time) :
    Domain c j →ₗ[ℝ] Codomain F j :=
  (1-s.val) • L.toLinearMap + s.val • actual a p L

/-- Only the outward column changes. The outward half-space is convex,
so together with the unchanged columns it still spans the whole target. -/
theorem interpolate_bij {L : Iso c j} (h : Matches a p L v o)
    (hv : Outward t.T (t.j.incl p) v) (ho : Outward (W F) (F.l.incl (F.g p)) o)
    (s : Time) : Function.Bijective (interpolate a p L s) := by
  have hd := t.neat _ _ hv
  rw [show baseMap t.lift (t.j.incl p) = F.l.incl (F.g p) from t.data.edge p] at hd
  suffices hs : Function.Surjective (interpolate a p L s) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank L.finrank_eq).mpr hs,hs⟩
  apply matches_surjective (a := a) (v := v) _ (convex_out ho hd s)
  intro w k z r n u
  change (1-s.val) • L _ + s.val • actual a p L _ = _
  rw [h w k z r n u,actual_apply h,map_add (derivative t.lift _),map_smul (derivative t.lift _)]
  simp only [Prod.smul_mk,Prod.mk_add_mk,← map_smul (c.target _),← map_add (c.target _)]
  refine Prod.ext (Prod.ext (congrArg (c.target _) (Prod.ext ?_ ?_)) ?_) ?_ <;> dsimp only <;> module
end Adjust

section Continuity
variable {a : Coordinates t} {c : Cap t} {j : ℕ}
    {Y : Type} [TopologicalSpace Y]

theorem actual_cont (a : Coordinates t) (p : Y → F.P) (cp : Continuous p)
    (L : Y → Iso c j) (cl : ∀ w : Y → Domain c j, Continuous w → Continuous (fun y => L y (w y)))
    (w : Y → Domain c j) (cw : Continuous w) :
    Continuous (fun y => actual a (p y) (L y) (w y)) := by
  have cx := t.j.embedding.2.continuous.comp cp
  have hr := a.rad_inv _ cx _ cw.fst.fst
  have hd := (t.smooth.continuous_tangentMap (by simp)).comp hr.fst
  have hc := c.target_cont _ cx _ _ hd cw.fst.snd.snd
  have h := cl (fun y => ((0,(w y).1.2.1,0),0))
    ((continuous_const.prodMk (cw.fst.snd.fst.prodMk continuous_const)).prodMk continuous_const)
  exact ((hc.prodMk cw.snd).prodMk hr.snd).add h

theorem interpolate_cont (a : Coordinates t) (p : Y → F.P) (cp : Continuous p)
    (L : Y → Iso c j) (cl : ∀ w : Y → Domain c j, Continuous w → Continuous (fun y => L y (w y)))
    (s : Y → Time) (cs : Continuous s) (w : Y → Domain c j) (cw : Continuous w) :
    Continuous (fun y => interpolate a (p y) (L y) (s y) (w y)) :=
  ((continuous_const.sub cs.subtype_val).smul (cl w cw)).add
    (cs.subtype_val.smul (actual_cont a p cp L cl w cw))
end Continuity

/-- Fixed source and target coordinates with compact-open topology. -/
structure ComparisonMap (c : Cap t) (j : ℕ) where
  iso : Iso c j

namespace ComparisonMap
variable {c : Cap t} {j : ℕ}

def eval (L : ComparisonMap c j) : C(Domain c j,Codomain F j) :=
  ⟨L.iso,L.iso.toLinearMap.continuous_of_finiteDimensional⟩

instance : TopologicalSpace (ComparisonMap c j) := TopologicalSpace.induced eval inferInstance

theorem cont {Y : Type} [TopologicalSpace Y] (L : Y → ComparisonMap c j)
    (h : Continuous (fun z : Y × Domain c j => (L z.1).iso z.2)) : Continuous L :=
  continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

theorem apply_cont {Y : Type} [TopologicalSpace Y] {L : Y → ComparisonMap c j}
    (h : Continuous L) {v : Y → Domain c j} (cv : Continuous v) :
    Continuous (fun y => (L y).iso (v y)) := by
  letI : LocallyCompactSpace (Domain c j) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _
  have he : Continuous (fun y => (L y).eval) := continuous_induced_rng.mp h
  exact he.eval cv
end ComparisonMap

def Prescribed (a : Coordinates t) {c : Cap t} {j : ℕ} (p : F.P) (L : ComparisonMap c j) :=
  ∀ (y : E t.T.dim) (r : E F.P.dim) (n : c.Fiber) (u : E j) (z : ℝ),
    L.iso ((a.rad (t.j.incl p) (y,z),r,n),u) =
      ((c.target (t.j.incl p) (derivative t.lift (t.j.incl p) y + ambientN F p r,n),u),z)

namespace Filled
variable {a : Coordinates t} {c : Cap t} {j : ℕ} {i : Fin F.n} (d : Filled a c j i)

def disk : C(Disk F.S.dim,ComparisonMap c j) :=
  ⟨fun y => ⟨d.L y⟩,ComparisonMap.cont _ d.cont⟩

theorem bij (s : Time) (x : F.S) :
    Function.Bijective (interpolate a (F.e i x) (d.L (F.sphere.rim x)) s) := by
  obtain ⟨v,o,hv,ho,h⟩ := d.rim x
  exact interpolate_bij h hv ho s

def adjust : C(Time × F.S,ComparisonMap c j) where
  toFun p := ⟨LinearEquiv.ofBijective _ (d.bij p.1 p.2)⟩
  continuous_toFun := by
    apply ComparisonMap.cont
    exact interpolate_cont a (fun z : (Time × F.S) × Domain c j => F.e i z.1.2)
      ((F.emb i).2.continuous.comp continuous_fst.snd)
      (fun z => d.L (F.sphere.rim z.1.2))
      (fun w cw => d.cont.comp ((F.sphere.rim.continuous.comp continuous_fst.snd).prodMk cw))
      _ continuous_fst.fst _ continuous_snd

def boundary : C(F.S,ComparisonMap c j) :=
  ⟨fun x => d.adjust (1,x),d.adjust.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem prescribed (x : F.S) : Prescribed a (F.e i x) (d.boundary x) := by
  obtain ⟨v,o,_,_,h⟩ := d.rim x
  intro y r n u z
  change interpolate a (F.e i x) (d.L (F.sphere.rim x)) 1 _ = _
  simp only [interpolate,show (1 : Time).val = (1:ℝ) from rfl,
    sub_self,zero_smul,one_smul,zero_add,actual_apply h]

theorem homotopic : (d.disk.comp F.sphere.rim).Homotopic d.boundary := by
  refine ⟨⟨d.adjust,?_,fun _ => rfl⟩⟩
  intro x
  apply congrArg ComparisonMap.mk
  apply LinearEquiv.ext
  intro w
  change interpolate a (F.e i x) (d.L (F.sphere.rim x)) 0 w = d.L (F.sphere.rim x) w
  simp [interpolate]
end Filled

section Regroup
variable {A B C V : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup V] [Module ℝ V] {j : ℕ}

def packLeft (R : (A × ℝ) ≃ₗ[ℝ] B) :
    (A × C × V × E j × ℝ) ≃ₗ[ℝ] ((B × C × V) × E j) where
  toFun x := ((R (x.1,x.2.2.2.2),x.2.1,x.2.2.1),x.2.2.2.1)
  invFun y := ((R.symm y.1.1).1,y.1.2.1,y.1.2.2,y.2,(R.symm y.1.1).2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,← Prod.mk_add_mk,map_add]
  map_smul' r x := by simp only [Prod.smul_fst,Prod.smul_snd,← Prod.smul_mk,map_smul]; rfl

def packRight (R : (A × V) ≃ₗ[ℝ] B) :
    (A × V × E j × ℝ) ≃ₗ[ℝ] ((B × E j) × ℝ) where
  toFun x := ((R (x.1,x.2.1),x.2.2.1),x.2.2.2)
  invFun y := ((R.symm y.1.1).1,(R.symm y.1.1).2,y.1.2,y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,← Prod.mk_add_mk,map_add]
  map_smul' r x := by simp only [Prod.smul_fst,Prod.smul_snd,← Prod.smul_mk,map_smul]; rfl
end Regroup

section Assembly
variable {c : Cap t} {j : ℕ}

def unpack (a : Coordinates t) (x : t.T) (L : ComparisonMap c j) :
    (Tangent t.T x × E F.P.dim × c.Fiber × E j × ℝ) ≃ₗ[ℝ]
      (Tangent (W F) (baseMap t.lift x) × c.Fiber × E j × ℝ) :=
  ((packLeft (a.rad x)).trans L.iso).trans (packRight (c.target x)).symm

theorem unpack_boundary (a : Coordinates t) (p : F.P) (L : ComparisonMap c j)
    (h : Prescribed a p L) (v : E t.T.dim) (r : E F.P.dim) (b : c.Fiber × E j × ℝ) :
    unpack a (t.j.incl p) L (v,r,b) =
      (derivative t.lift (t.j.incl p) v + ambientN F p r,b) := by
  apply (packRight (j := j) (c.target (t.j.incl p))).injective
  unfold unpack
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact h v r b.1 b.2.1 b.2.2

theorem unpack_cont (a : Coordinates t) (L : C(t.T,ComparisonMap c j))
    {Y : Type} [TopologicalSpace Y] (x : Y → t.T) (cx : Continuous x)
    (v : ∀ y, Tangent t.T (x y)) (r : Y → E F.P.dim) (b : Y → c.Fiber × E j × ℝ)
    (cv : Continuous fun y => (⟨x y,v y⟩ : TangentBundle t.T.model t.T))
    (cr : Continuous r) (cb : Continuous b) :
    Continuous (fun y => let z := unpack a (x y) (L (x y)) (v y,r y,b y)
      ((⟨baseMap t.lift (x y),z.1⟩ : TangentBundle (W F).model (W F)),z.2)) := by
  have hd := (radial_cont _ a.sm).comp (cv.prodMk cb.snd.snd)
  have hc := ComparisonMap.apply_cont (L.continuous.comp cx)
    ((hd.prodMk (cr.prodMk cb.fst)).prodMk cb.snd.fst)
  have ht := c.target_inv x cx _ hc.fst.fst
  exact ht.fst.prodMk (ht.snd.prodMk (hc.fst.snd.prodMk hc.snd))

theorem of_global (a : Coordinates t) (L : C(t.T,ComparisonMap c j))
    (h : ∀ p, Prescribed a p (L (t.j.incl p))) : Stable t := by
  let V := c.Fiber × E j × ℝ
  let s := Module.finrank ℝ V
  let e : E s ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  let A := (LinearEquiv.refl ℝ (E t.T.dim)).prodCongr
    ((LinearEquiv.refl ℝ (E F.P.dim)).prodCongr e)
  let B := (LinearEquiv.refl ℝ (E (W F).dim)).prodCongr e.symm
  refine ⟨s,fun x => (A.trans (unpack a x (L x))).trans B,?_,?_⟩
  · let Y := TangentBundle t.T.model t.T × E F.P.dim × E s
    have cx : Continuous (fun y : Y => y.1.1) :=
      (FiberBundle.continuous_proj (E t.T.dim) (TangentSpace t.T.model : t.T → Type)).comp
        continuous_fst
    have hc := unpack_cont a L _ cx (fun y => y.1.2) (fun y => y.2.1)
      (fun y => e y.2.2) continuous_fst continuous_snd.fst
      (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd.snd)
    exact hc.fst.prodMk (e.symm.toLinearMap.continuous_of_finiteDimensional.comp hc.snd)
  · intro p v r z
    change B (unpack a _ _ (v,r,e z)) = _
    rw [unpack_boundary a p _ (h p)]
    exact Prod.ext rfl (e.symm_apply_apply z)
end Assembly

theorem extend_collar {Y : Type} [TopologicalSpace Y] (a : CollarChart t.j)
    (z : Y) (H : C(Time × F.P,Y)) (hz : ∀ p, H (0,p) = z) :
    ∃ f : C(t.T,Y), ∀ p, f (t.j.incl p) = H (1,p) := by
  let d := a.width/2
  have pos : 0 < d := half_pos a.positive
  have small : d < a.width := half_lt_self a.positive
  let K := a.enter '' (univ ×ˢ Icc 0 d)
  have hK : IsClosed K := by
    letI := compactP F
    exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (a.smooth.continuousOn.mono fun _ h => ⟨h.2.1,h.2.2.trans_lt small⟩)).isClosed
  let G : a.patch → Y := fun y =>
    H (projIcc 0 1 zero_le_one (1-(a.coord y).2/d),(a.coord y).1)
  have cg : Continuous G :=
    H.continuous.comp ((continuous_projIcc.comp
      (continuous_const.sub (a.inverseSmooth.continuous.snd.div_const d))).prodMk
        a.inverseSmooth.continuous.fst)
  let f : t.T → Y := fun y => if h : y ∈ a.patch then G ⟨y,h⟩ else z
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ a.patch
    · apply ContinuousOn.continuousAt _ (a.patch.2.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      apply cg.congr
      intro u
      change G u = f u.val
      unfold f
      rw [dite_eq_left u.property]
    · have hy : y ∉ K := by
        rintro ⟨p,hp,rfl⟩
        exact h (a.into p ⟨hp.2.1,hp.2.2.trans_lt small⟩)
      apply (continuousAt_const (y := z)).congr
      filter_upwards [hK.isOpen_compl.mem_nhds hy] with u hu
      dsimp only [f]
      split
      next e =>
        let q : a.patch := ⟨u,e⟩
        have he : d < (a.coord q).2 := lt_of_not_ge fun hk =>
          hu ⟨a.coord q,⟨trivial,(a.bounds q).1,hk⟩,a.right q⟩
        have hh : 1-(a.coord q).2/d ≤ 0 :=
          sub_nonpos.mpr ((one_le_div pos).mpr he.le)
        unfold G
        rw [projIcc_of_le_left zero_le_one hh]
        exact (hz _).symm
      next => rfl
  refine ⟨⟨f,cf⟩,fun p => ?_⟩
  have e := a.into (p,0) ⟨le_rfl,a.positive⟩
  change f _ = _
  rw [← a.zero p]
  unfold f
  rw [dite_eq_left e]
  unfold G
  rw [a.left _ ⟨le_rfl,a.positive⟩]
  simp

theorem param_cont {Y A B : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {n : ℕ} (g : A → Fin n × B) (cg : Continuous g) (H : Fin n → Time × B → Y)
    (ch : ∀ i, Continuous (H i)) :
    Continuous (fun y : Time × A => H (g y.2).1 (y.1,(g y.2).2)) := by
  have c : Continuous (fun z : Fin n × Time × B => H z.1 z.2) :=
    continuous_prod_of_discrete_left.mpr ch
  have e := cg.comp (continuous_snd : Continuous (Prod.snd : Time × A → A))
  exact c.comp (e.fst.prodMk (continuous_fst.prodMk e.snd))

theorem of_homotopies {a : Coordinates t} {c : Cap t} {j : ℕ}
    (d : ∀ i, Filled a c j i) (collar : CollarChart t.j) (z : ComparisonMap c j)
    (h : ∀ i, (ContinuousMap.const F.S z).Homotopic (d i).boundary) : Stable t := by
  let H := fun i => Classical.choice (h i)
  letI : CompactSpace F.S := F.sphere.closed.1
  let e : (Fin F.n × F.S) ≃ₜ F.P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ F.union)
      (continuous_prod_of_discrete_left.mpr fun i => (F.emb i).2.continuous)
  let G : C(Time × F.P,ComparisonMap c j) :=
    ⟨fun y => H (e.symm y.2).1 (y.1,(e.symm y.2).2),
      param_cont e.symm e.symm.continuous (fun i => ⇑(H i)) (fun i => (H i).continuous)⟩
  obtain ⟨L,hl⟩ := extend_collar collar z G (fun p => (H _).apply_zero _)
  apply of_global a L
  intro p
  rw [hl]
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective p
  change Prescribed a (F.e i x) (H (e.symm (e (i,x))).1 (1,(e.symm (e (i,x))).2))
  rw [e.symm_apply_apply]
  change Prescribed a (F.e i x) (H i (1,x))
  rw [(H i).apply_one]
  exact (d i).prescribed x

theorem Filled.fromPoint {a : Coordinates t} {c : Cap t} {j : ℕ} {i : Fin F.n}
    (d : Filled a c j i) (x : F.S) :
    (ContinuousMap.const F.S (d.boundary x)).Homotopic d.boundary := by
  let k := ContinuousMap.const F.S x
  have h : (F.sphere.rim.comp k).Homotopic F.sphere.rim := by
    refine ⟨⟨⟨fun p => ⟨(1-p.1.val) • (F.sphere.rim x).val +
      p.1.val • (F.sphere.rim p.2).val,?_⟩,?_⟩,?_,?_⟩⟩
    · exact convex_closedBall _ _ (F.sphere.rim x).property
        (F.sphere.rim p.2).property (sub_nonneg.mpr p.1.property.2) p.1.property.1
        (sub_add_cancel _ _)
    · fun_prop
    · intro y; apply Subtype.ext; simp [k]
    · intro y; apply Subtype.ext; simp
  exact (d.homotopic.symm.comp (.refl k)).trans
    (((ContinuousMap.Homotopic.refl d.disk).comp h).trans d.homotopic)

/-- Removing finitely many disjoint cap interiors preserves connectedness
when the attaching loci are nonempty and connected. -/
theorem cut_connected {X I : Type} [TopologicalSpace X] [Finite I] {S T : Set X}
    (hS : IsPreconnected S) (hT : IsClosed T) (sub : T ⊆ S) (D : I → Set X)
    (hd : ∀ i, IsClosed (D i)) (sep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (cover : S ⊆ T ∪ ⋃ i, D i) (rim : ∀ i, IsConnected (T ∩ D i)) :
    IsPreconnected T := by
  rw [isPreconnected_closed_iff]
  intro U V cu cv uv hu hv
  let expand := fun A : Set X => (T ∩ A) ∪ ⋃ i : {i // ((T ∩ D i) ∩ A).Nonempty}, D i.val
  have cl (A : Set X) (ca : IsClosed A) : IsClosed (expand A) :=
    (hT.inter ca).union (isClosed_iUnion_of_finite fun i => hd i.val)
  have h : S ⊆ expand U ∪ expand V := by
    intro x hx
    rcases cover hx with h|h
    · rcases uv h with e|e
      · exact .inl (.inl ⟨h,e⟩)
      · exact .inr (.inl ⟨h,e⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨y,hy⟩ := (rim i).nonempty
    rcases uv hy.1 with e|e
    · exact .inl (.inr (mem_iUnion.mpr ⟨⟨i,y,hy,e⟩,hi⟩))
    · exact .inr (.inr (mem_iUnion.mpr ⟨⟨i,y,hy,e⟩,hi⟩))
  have both (i : I) (h : ((T ∩ D i) ∩ U).Nonempty) (k : ((T ∩ D i) ∩ V).Nonempty) :
      (T ∩ (U ∩ V)).Nonempty := by
    obtain ⟨y,hy,e⟩ := isPreconnected_closed_iff.mp (rim i).isPreconnected U V cu cv
      (fun _ a => uv a.1) h k
    exact ⟨y,hy.1,e⟩
  obtain ⟨y,_,hy,ky⟩ := isPreconnected_closed_iff.mp hS _ _ (cl U cu) (cl V cv) h
    (hu.imp fun _ a => ⟨sub a.1,.inl a⟩) (hv.imp fun _ a => ⟨sub a.1,.inl a⟩)
  rcases hy with u|u <;> rcases ky with v|v
  · exact ⟨y,u.1,u.2,v.2⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp v
    exact both i ⟨y,⟨u.1,hi⟩,u.2⟩ i.property
  · obtain ⟨i,hi⟩ := mem_iUnion.mp u
    exact both i i.property ⟨y,⟨v.1,hi⟩,v.2⟩
  · obtain ⟨⟨i,ei⟩,hi⟩ := mem_iUnion.mp u
    obtain ⟨⟨j,ej⟩,hj⟩ := mem_iUnion.mp v
    have : i = j := Classical.byContradiction fun e => Set.disjoint_left.mp (sep i j e) hi hj
    subst j
    exact both i ei ej

theorem preconnected_round (k : ℕ) : IsPreconnected {v : E (k+2) | q v = 1} := by
  let V := EuclideanSpace ℝ (Fin (k+2))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+2) => ℝ)
  have hd : 1 < Module.rank ℝ V :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [V])
  have he : e '' Metric.sphere (0 : V) 1 = {v | q v = 1} := by
    ext v
    change v ∈ e.toEquiv '' Metric.sphere (0 : V) 1 ↔ _
    rw [e.toEquiv.image_eq_preimage_symm]
    change e.symm v ∈ Metric.sphere (0 : V) 1 ↔ q v = 1
    rw [Metric.mem_sphere,dist_zero_right]
    have eq : ‖e.symm v‖^2 = q v := EuclideanSpace.real_norm_sq_eq (e.symm v)
    rw [← eq]
    constructor
    · intro h; rw [h,one_pow]
    · intro h; nlinarith [norm_nonneg (e.symm v)]
  rw [← he]
  exact (isPathConnected_sphere hd _ zero_le_one).isConnected.isPreconnected.image _ e.continuous.continuousOn

theorem trace_preconnected (m : OddNullRoundSpec.Round F) : PreconnectedSpace m.T := by
  let C := caps m
  let D := fun i => {v : E (F.P.dim+2) | q (v-C.c i) ≤ C.r^2}
  have h : IsPreconnected C.body := by
    apply cut_connected (preconnected_round _) C.compact.isClosed (fun _ h => h.1) D
    · intro i
      exact isClosed_le (by unfold q; fun_prop) continuous_const
    · intro i j e
      exact Set.disjoint_left.mpr fun _ hx hy => (C.separated hx e).not_ge hy
    · intro v hv
      by_cases h : ∀ i, C.r^2 ≤ q (v-C.c i)
      · exact .inl ⟨hv,h⟩
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact .inr (mem_iUnion.mpr ⟨i,hi.le⟩)
    · intro i
      have eq : C.body ∩ D i = range (m.u ∘ m.j.incl ∘ F.e i) := by
        rw [m.hole]
        ext v
        exact ⟨fun h => ⟨h.1.1,le_antisymm h.2 (h.1.2 i)⟩,
          fun h => ⟨C.edge_subset ⟨h.1,i,h.2⟩,le_of_eq h.2⟩⟩
      rw [eq]
      letI := FramedNull.sphere_connected F.sphere
      exact isConnected_range (m.emb.continuous.comp
        (m.j.embedding.2.continuous.comp (F.emb i).2.continuous))
  have ht : range m.u = C.body := m.image
  rw [← ht] at h
  letI := m.compact
  have hh := h.preimage_of_isClosedMap m.emb.injective m.emb.continuous.isClosedMap Subset.rfl
  rw [preimage_range] at hh
  exact ⟨hh⟩

section Ratio
open NormalSpec (polarity)
variable {A B C : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

def ratio (f g : A ≃ₗ[ℝ] B) : ℝ := polarity (f.symm.trans g).toLinearMap.det

theorem ratio_self (f : A ≃ₗ[ℝ] B) : ratio f f = 1 := by
  simp [ratio,polarity]

theorem ratio_mul (f g h : A ≃ₗ[ℝ] B) : ratio f h = ratio f g * ratio g h := by
  have he : (f.symm.trans h).toLinearMap =
      (g.symm.trans h).toLinearMap.comp (f.symm.trans g).toLinearMap := by ext; simp
  unfold ratio
  rw [he,LinearMap.det_comp,mul_comm,NormalBundles.pol_mul
    (TOP05.Transport.det_nonzero _) (TOP05.Transport.det_nonzero _)]

theorem ratio_sq (f g : A ≃ₗ[ℝ] B) : ratio f g * ratio f g = 1 := by
  unfold ratio polarity
  split <;> simp

theorem ratio_swap (f g : A ≃ₗ[ℝ] B) : ratio f g = ratio g f := by
  calc
    _ = ratio f g * (ratio f g * ratio g f) := by rw [← ratio_mul,ratio_self,mul_one]
    _ = _ := by rw [← mul_assoc,ratio_sq,one_mul]

theorem ratio_pre (e : C ≃ₗ[ℝ] A) (f g : A ≃ₗ[ℝ] B) :
    ratio (e.trans f) (e.trans g) = ratio f g := by
  have he : ((e.trans f).symm.trans (e.trans g)) = f.symm.trans g := by ext; simp
  rw [ratio,he]; rfl

theorem ratio_post (f g : A ≃ₗ[ℝ] B) (e : B ≃ₗ[ℝ] C) :
    ratio (f.trans e) (g.trans e) = ratio f g :=
  congrArg polarity (LinearMap.det_conj (f.symm.trans g).toLinearMap e)

theorem ratio_trans (f g : A ≃ₗ[ℝ] B) (k l : B ≃ₗ[ℝ] C) :
    ratio (f.trans k) (g.trans l) = ratio f g * ratio k l := by
  rw [ratio_mul _ (g.trans k),ratio_post,ratio_pre]

theorem ratio_prod [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
    (f g : A ≃ₗ[ℝ] B) (e : C ≃ₗ[ℝ] C) :
    ratio (f.prodCongr e) (g.prodCongr e) = ratio f g := by
  have he : ((f.prodCongr e).symm.trans (g.prodCongr e)).toLinearMap =
      LinearMap.prodMap (f.symm.trans g).toLinearMap LinearMap.id := by
    ext x <;> simp
  rw [ratio,he,LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  rfl

theorem ratio_of_relation (f g : A ≃ₗ[ℝ] B) (k l : B ≃ₗ[ℝ] C)
    (h : A ≃ₗ[ℝ] C) (hf : f.trans k = h) (hg : g.trans l = h) :
    ratio k l = ratio f g := by
  have e := ratio_trans f g k l
  rw [hf,hg,ratio_self] at e
  calc
    _ = ratio f g * (ratio f g * ratio k l) := by rw [← mul_assoc,ratio_sq,one_mul]
    _ = _ := by rw [← e,mul_one]
end Ratio

section Oriented
variable {M : Space} {V B Y : Type} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup B] [Module ℝ B]

theorem basis_ratio (o : GEO12.Orientation M) (x : M) (b d : Frame M x) :
    ratio b.equivFun.symm d.equivFun.symm * o.sign x b = o.sign x d := by
  rw [o.change x b d]
  have h : LinearMap.toMatrix b b (b.equivFun.symm.symm.trans d.equivFun.symm).toLinearMap =
      b.toMatrix d := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
    change b.repr (d.equivFun.symm (b.equivFun (b j))) i = _
    simp [Module.Basis.equivFun_symm_apply,Finsupp.single_apply]
  rw [ratio,← LinearMap.det_toMatrix b,h]
  rfl

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℝ B] [T2Space B]
    [FiniteDimensional ℝ B] [TopologicalSpace Y]

theorem ratio_cont {A : Type} [AddCommGroup A] [Module ℝ A] (f : A ≃ₗ[ℝ] B)
    (g : Y → A ≃ₗ[ℝ] B) (cg : ∀ v, Continuous fun y => g y v) :
    Continuous (fun y => ratio f (g y)) := by
  let b := Module.finBasis ℝ B
  let e := fun y => (f.symm.trans (g y)).toLinearMap
  have h : Continuous (fun y => LinearMap.toMatrix b b (e y)) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp (cg (f.symm (b j)))
  have hc := h.matrix_det
  simp_rw [LinearMap.det_toMatrix] at hc
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (NormalBundles.pol_cont (TOP05.Transport.det_nonzero (f.symm.trans (g y)))).comp
    (f := fun z => (e z).det) hc.continuousAt

theorem sign_constant [PreconnectedSpace Y] (f : Y → ℝ) (cf : Continuous f)
    (hf : ∀ y, |f y| = 1) (x y : Y) : f x = f y := by
  have le (a b : Y) : f a ≤ f b := by
    by_contra! h
    have ha := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf a)
    have hb := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf b)
    obtain ⟨z,hz⟩ := intermediate_value_univ b a cf
      (show (0:ℝ) ∈ Icc (f b) (f a) by rcases ha with ha|ha <;> rcases hb with hb|hb <;>
        constructor <;> linarith)
    have := hf z
    simp [hz] at this
  exact le_antisymm (le x y) (le y x)

variable (p : Y → M) (L : ∀ y, (Tangent M (p y) × V) ≃ₗ[ℝ] B)

def framed (y : Y) (b : Frame M (p y)) : (E M.dim × V) ≃ₗ[ℝ] B :=
  (b.equivFun.symm.prodCongr (LinearEquiv.refl ℝ V)).trans (L y)

/-- Compare a continuous family of stabilized tangent isomorphisms at
two points. Local smooth frames compute the sign, and the orientation
change formula removes the dependence on the local frames. -/
theorem frame_ratio [PreconnectedSpace Y] (o : GEO12.Orientation M) (cp : Continuous p)
    (c0 : ∀ v, Continuous fun y => L y (0,v))
    (cl : ∀ U b, FrameOn M U b → ∀ i,
      ContinuousOn (fun y => L y (b (p y) i,0)) (p ⁻¹' U))
    (x y : Y) (b : Frame M (p x)) (d : Frame M (p y)) :
    ratio (framed p L x b) (framed p L y d) * o.sign (p x) b = o.sign (p y) d := by
  let ref := framed p L x b
  let f (z : Y) (e : Frame M (p z)) := ratio ref (framed p L z e) * o.sign (p z) e
  have eq (z : Y) (e k : Frame M (p z)) : f z e = f z k := by
    unfold f
    rw [ratio_mul ref (framed p L z e) (framed p L z k)]
    have he : ratio (framed p L z e) (framed p L z k) * o.sign (p z) e = o.sign (p z) k := by
      unfold framed
      rw [ratio_post,ratio_prod]
      exact basis_ratio o _ _ _
    rw [← he,← mul_assoc, mul_assoc (ratio ref _),ratio_sq,mul_one]
  let base (z : Y) : Frame M (p z) := Pi.basisFun ℝ _
  have cf : Continuous fun z => f z (base z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨U,k,ho,hz,hk⟩ := NormalBundles.smoothFrame (M := M) (p z)
    let W := p ⁻¹' U
    apply ContinuousOn.continuousAt _ ((ho.preimage cp).mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have cg (v : E M.dim × V) : Continuous (fun w : W => framed p L w.val (k (p w.val)) v) := by
      have ha (i) := continuousOn_iff_continuous_domRestrict.mp (cl U k hk i)
      have hs : Continuous (fun w : W =>
          (∑ i, v.1 i • L w.val (k (p w.val) i,0)) + L w.val (0,v.2)) :=
        (continuous_finsetSum _ (fun i _ => continuous_const.smul (ha i))).add
          ((c0 v.2).comp continuous_subtype_val)
      apply hs.congr
      intro w
      change _ = L w.val ((k (p w.val)).equivFun.symm v.1,v.2)
      rw [Module.Basis.equivFun_symm_apply]
      simp_rw [← map_smul (L w.val)]
      rw [← map_sum,← map_add]
      apply congrArg (L w.val)
      ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    have co := (o.continuous U ho k hk).comp_continuous
      (cp.comp (continuous_subtype_val (p := fun z => z ∈ W))) (fun w => w.property)
    exact ((ratio_cont ref (fun w : W => framed p L w.val (k (p w.val))) cg).mul co).congr
      fun w => eq w.val _ _
  have hu (z : Y) : |f z (base z)| = 1 := by
    simp only [f,abs_mul,o.unit,mul_one,ratio,NormalSpec.polarity]
    split <;> simp
  have he := sign_constant _ cf hu x y
  rw [eq x (base x) b,eq y (base y) d] at he
  change ratio ref ref * _ = ratio ref _ * _ at he
  rw [ratio_self,one_mul] at he
  rw [he,← mul_assoc,ratio_sq,one_mul]
end Oriented

section Adapted
open FramedNull (columns columns_apply)

def leftIndex (F : Family) (i : Fin F.P.dim) := Fin.cast F.dim (Fin.castAdd F.P.dim i)
def rightIndex (F : Family) (i : Fin F.P.dim) := Fin.cast F.dim (Fin.natAdd F.P.dim i)

theorem boundary_basis (F : Family) (p : F.P) :
    ∃ b : Frame F.B (F.g p),
      (∀ i, b (leftIndex F i) = DG F p (Pi.single i 1)) ∧
      (∀ i, b (rightIndex F i) = F.N i p) ∧
      F.sb.sign (F.g p) b = F.sp.sign p (Pi.basisFun ℝ _) := by
  let N := columns (fun i => F.N i p)
  let L : (E F.P.dim × E F.P.dim) →ₗ[ℝ] E F.B.dim :=
    (DG F p).toLinearMap.coprod N.toLinearMap
  have bij : Function.Bijective L := by
    have he : ⇑L = fun x : E F.P.dim × E F.P.dim =>
        DG F p x.1 + ∑ i, x.2 i • F.N i p := by
      funext x
      exact congrArg (DG F p x.1 + ·) (columns_apply _ _)
    rw [he]
    exact F.framed p
  let l := LinearEquiv.ofBijective L bij
  let k := Pi.basisFun ℝ (Fin F.P.dim)
  let e := finSumFinEquiv.trans (finCongr F.dim)
  let b := ((k.prod k).map l).reindex e
  have hb (i) : b (e (.inl i)) = DG F p (Pi.single i 1) := by
    simp [b,l,L,k]
  have hn (i) : b (e (.inr i)) = F.N i p := by
    simp [b,l,L,k,N,columns_apply,Pi.single_apply]
  refine ⟨b,hb,hn,?_⟩
  have eq : (Pi.basisFun ℝ (Fin F.B.dim)).toMatrix b = block F.dim (DG F p) N := by
    ext i j
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Module.Basis.toMatrix_apply,Pi.basisFun_repr]
    cases j with
    | inl j => rw [hb]; simp [block,e,finCongr]
    | inr j =>
      rw [hn]
      change F.N j p i = block F.dim (DG F p) N i (finCongr F.dim (Fin.natAdd F.P.dim j))
      simp only [block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      have he : N (Pi.single j 1) = F.N j p := by simp [N,columns_apply,Pi.single_apply]
      rw [he]
  erw [F.sb.change _ (Pi.basisFun ℝ _) b,eq]
  have h : chartSign F.sp p * chartSign F.sb (F.g p) * sign (block F.dim (DG F p) N).det = 1 :=
    F.oriented p
  have aux (x y z : ℝ) (hx : |x| = 1) (hy : |y| = 1)
      (e : sign x * sign y * sign z = 1) : (if 0 < z then 1 else -1) * y = x := by
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> split <;> rename_i h <;>
      norm_num [sign,h] at *
  exact aux _ _ _ (F.sp.unit _ _) (F.sb.unit _ _) h
end Adapted

section Trivializations
variable (a : Coordinates t) (c : Cap t) (j : ℕ)
abbrev Extra (c : Cap t) (j : ℕ) := c.Fiber × E j × ℝ
abbrev LeftModel (c : Cap t) (j : ℕ) := E t.T.dim × E F.P.dim × Extra c j
abbrev RightModel (c : Cap t) (j : ℕ) := E (W F).dim × Extra c j

def leftTriv (x : t.T) : LeftModel c j ≃ₗ[ℝ] Domain c j := packLeft (a.rad x)
def rightTriv (x : t.T) : RightModel c j ≃ₗ[ℝ] Codomain F j := packRight (c.target x)

def lf (x : t.T) (b : Frame t.T x) := framed (M := t.T) id (leftTriv a c j) x b
def rf (x : t.T) (b : Frame (W F) (baseMap t.lift x)) :=
  framed (M := W F) (baseMap t.lift) (rightTriv c j) x b

set_option synthInstance.maxHeartbeats 160000 in
theorem lf_ratio [PreconnectedSpace t.T] (x y : t.T) (b : Frame t.T x) (d : Frame t.T y) :
    ratio (lf a c j x b) (lf a c j y d) * t.o.sign x b = t.o.sign y d := by
  apply frame_ratio (M := t.T) id (leftTriv a c j) t.o continuous_id _ _ x y b d
  · intro v
    change Continuous (fun y => ((a.rad y (0,v.2.2.2),v.1,v.2.1),v.2.2.1))
    simp only [Coordinates.rad_apply,map_zero,zero_add]
    exact (((continuous_const (y := v.2.2.2)).smul a.sm.continuous).prodMk (continuous_const (y := (v.1,v.2.1)))).prodMk (continuous_const (y := v.2.2.1))
  · intro U k hk i
    change ContinuousOn (fun y => ((a.rad y (k y i,0), (0:E F.P.dim), (0:c.Fiber)), (0:E j))) U
    simp only [Coordinates.rad_apply,zero_smul,add_zero]
    have hc := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (F.P.dim+2))).continuous.snd.comp
      (a.sm.continuous_tangentMap (by simp))).comp_continuousOn (hk i).continuousOn
    exact (hc.prodMk (continuousOn_const.prodMk continuousOn_const)).prodMk continuousOn_const

theorem rf_ratio [PreconnectedSpace t.T] (x y : t.T) (b : Frame (W F) (baseMap t.lift x))
    (d : Frame (W F) (baseMap t.lift y)) :
    ratio (rf c j x b) (rf c j y d) * F.R.o.sign (baseMap t.lift x) b =
      F.R.o.sign (baseMap t.lift y) d := by
  apply frame_ratio (M := W F) (baseMap t.lift) (rightTriv c j) F.R.o
    t.smooth.continuous _ _ x y b d
  · intro v
    change Continuous (fun y => ((c.target y (0,v.1),v.2.1),v.2.2))
    simp only [Cap.target_apply,map_zero,zero_add]
    exact ((eval_pair (fun x n => (c.normalAt x n).val) c.normalAt_cont continuous_id
      (continuous_const (y := v.1))).prodMk continuous_const).prodMk continuous_const
  · intro U k hk i
    change ContinuousOn (fun y => ((c.target y (k (baseMap t.lift y) i,0), (0:E j)),(0:ℝ)))
      (baseMap t.lift ⁻¹' U)
    simp only [Cap.target_apply,map_zero,Submodule.coe_zero,add_zero]
    have hc := NormalBundles.derivCont F.R.b.regular (baseMap t.lift) _
      (fun y => k (baseMap t.lift y) i) ((hk i).continuousOn.comp t.smooth.continuous.continuousOn
        (show MapsTo (baseMap t.lift) (baseMap t.lift ⁻¹' U) U from fun _ h => h))
    exact (hc.prodMk continuousOn_const).prodMk continuousOn_const
end Trivializations

section Alignment
abbrev headCol {B M : Space} (l : BoundaryMarking B M) : Fin M.dim :=
  Fin.cast l.dim.symm 0
abbrev tailCol {B M : Space} (l : BoundaryMarking B M) (i : Fin B.dim) : Fin M.dim :=
  Fin.cast l.dim.symm i.succ

def sourceIndex (t : Trace F) (i : Fin t.T.dim) : Fin (W F).dim :=
  Fin.cases (headCol F.l) (fun k => tailCol F.l (leftIndex F k)) (Fin.cast t.j.dim i)

abbrev normalIndex (F : Family) (i : Fin F.P.dim) := tailCol F.l (rightIndex F i)

structure Aligned (t : Trace F) (p : F.P) where
  b : Frame t.T (t.j.incl p)
  d : Frame (W F) (baseMap t.lift (t.j.incl p))
  sign : t.o.sign (t.j.incl p) b = F.R.o.sign (baseMap t.lift (t.j.incl p)) d
  tang : ∀ i, derivative t.lift (t.j.incl p) (b i) = d (sourceIndex t i)
  norm : ∀ i, ambientN F p (Pi.single i 1) = d (normalIndex F i)

theorem aligned (t : Trace F) (p : F.P) : Nonempty (Aligned t p) := by
  obtain ⟨k,hk,_⟩ := half (show t.j.incl p ∈ t.T.model.boundary t.T by
    rw [← t.full]; exact mem_range_self _)
  let v : E t.T.dim := fun _ => -1
  have hv : Outward t.T (t.j.incl p) v :=
    ⟨by rw [← t.full]; exact mem_range_self _,k,hk,by change (-1:ℝ) < 0; norm_num⟩
  obtain ⟨b,h0,hb,ho⟩ := t.induced p (Pi.basisFun ℝ _) v hv
  let y := baseMap t.lift (t.j.incl p)
  let w := derivative t.lift (t.j.incl p) v
  obtain ⟨a,ha,hn,hs⟩ := boundary_basis F p
  have target (z : W F) (he : z = F.l.incl (F.g p)) (hw : Outward (W F) z w) :
      ∃ d : Frame (W F) z, d (headCol F.l) = w ∧
        (∀ i, d (tailCol F.l i) = push F.l (F.g p) (a i)) ∧
        F.R.o.sign z d = F.sb.sign (F.g p) a := by
    subst z
    exact F.induced _ _ _ hw
  obtain ⟨d,hd,hf,he⟩ := target y (t.data.edge p) (t.neat _ _ hv)
  refine ⟨b,d,ho.trans (he.trans hs).symm,?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := (finCongr t.j.dim.symm).surjective i
    cases i using Fin.cases with
    | zero =>
      have hi : sourceIndex t (Fin.cast t.j.dim.symm 0) = headCol F.l := by
        simp [sourceIndex]
      change derivative t.lift _ (b (Fin.cast t.j.dim.symm 0)) = d (sourceIndex t (Fin.cast t.j.dim.symm 0))
      rw [hi,h0,hd]
    | succ i =>
      have hi : sourceIndex t (Fin.cast t.j.dim.symm i.succ) = tailCol F.l (leftIndex F i) := by
        simp [sourceIndex]
      change derivative t.lift _ (b (Fin.cast t.j.dim.symm i.succ)) =
        d (sourceIndex t (Fin.cast t.j.dim.symm i.succ))
      rw [hi,hb,hf,ha]
      erw [Pi.basisFun_apply]
      exact edgeD t.data p (Pi.single i 1)
  · intro i
    unfold normalIndex
    rw [hf,hn]
    change push F.l (F.g p) (∑ j, (Pi.single i (1:ℝ) : E F.P.dim) j • F.N j p) = _
    apply congrArg (push F.l (F.g p))
    simp [Pi.single_apply]
end Alignment

section Compare
def standard (t : Trace F) (v : E t.T.dim) (r : E F.P.dim) : E (W F).dim :=
  (∑ i, v i • Pi.single (sourceIndex t i) 1) + ∑ i, r i • Pi.single (normalIndex F i) 1

theorem Aligned.standard_apply {p : F.P} (q : Aligned t p) (v : E t.T.dim) (r : E F.P.dim) :
    q.d.equivFun.symm (standard t v r) =
      derivative t.lift (t.j.incl p) (q.b.equivFun.symm v) + ambientN F p r := by
  have he (i : Fin (W F).dim) : q.d.equivFun.symm (Pi.single i 1) = q.d i := by
    simp [Module.Basis.equivFun_symm_apply,Pi.single_apply]
  rw [standard,map_add,map_sum,map_sum,Module.Basis.equivFun_symm_apply q.b,map_sum]
  simp only [map_smul,he,← q.tang,← q.norm]
  congr 1
  unfold ambientN
  simp [map_sum,map_smul,Pi.single_apply]

variable {a : Coordinates t} {c : Cap t} {j : ℕ} {p : F.P} {L : ComparisonMap c j}

def relative (a : Coordinates t) (L : ComparisonMap c j) (q : Aligned t p) :
    LeftModel c j ≃ₗ[ℝ] RightModel c j :=
  ((lf a c j (t.j.incl p) q.b).trans L.iso).trans (rf c j (t.j.incl p) q.d).symm

theorem relative_apply (q : Aligned t p) (h : Prescribed a p L)
    (v : E t.T.dim) (r : E F.P.dim) (b : Extra c j) :
    relative a L q (v,r,b) = (standard t v r,b) := by
  apply (rf c j (t.j.incl p) q.d).injective
  unfold relative
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change L.iso ((a.rad (t.j.incl p) (q.b.equivFun.symm v,b.2.2),r,b.1),b.2.1) =
    ((c.target (t.j.incl p) (q.d.equivFun.symm (standard t v r),b.1),b.2.1),b.2.2)
  rw [q.standard_apply,h]

/-- In adapted frames every prescribed map has the same matrix. The
orientation changes on the two sides cancel, even across different ends. -/
theorem boundary_ratio [PreconnectedSpace t.T] {p' : F.P} {L' : ComparisonMap c j}
    (h : Prescribed a p L) (h' : Prescribed a p' L') : ratio L.iso L'.iso = 1 := by
  obtain ⟨u⟩ := aligned t p
  obtain ⟨v⟩ := aligned t p'
  have eq : relative a L u = relative a L' v := by
    apply LinearEquiv.ext
    rintro ⟨x,r,b⟩
    rw [relative_apply u h,relative_apply v h']
  let f := lf a c j (t.j.incl p) u.b
  let g := lf a c j (t.j.incl p') v.b
  let A := rf c j (t.j.incl p) u.d
  let B := rf c j (t.j.incl p') v.d
  have same : ratio f g = ratio A B := by
    have ne : t.o.sign (t.j.incl p) u.b ≠ 0 := by
      intro e
      have he := t.o.unit (t.j.incl p) u.b
      simp [e] at he
    apply mul_right_cancel₀ ne
    rw [show ratio f g * _ = _ from lf_ratio a c j _ _ u.b v.b,u.sign,v.sign]
    exact (rf_ratio c j _ _ u.d v.d).symm
  have key : ratio (f.trans L.iso) (g.trans L'.iso) = ratio A B := by
    have e : (relative a L u).trans A = f.trans L.iso := by
      apply LinearEquiv.ext
      intro x
      exact A.apply_symm_apply _
    have e' : (relative a L' v).trans B = g.trans L'.iso := by
      apply LinearEquiv.ext
      intro x
      exact B.apply_symm_apply _
    rw [← e,← e',eq,ratio_pre]
  rw [ratio_trans,← same] at key
  exact mul_left_cancel₀ (show ratio f g ≠ 0 by unfold ratio NormalSpec.polarity; split <;> norm_num)
    (key.trans (mul_one _).symm)
end Compare

theorem constants {c : Cap t} {j : ℕ} (L L' : ComparisonMap c j)
    (h : ratio L.iso L'.iso = 1) :
    (ContinuousMap.const F.S L).Homotopic (ContinuousMap.const F.S L') := by
  let A := (L.iso.symm.trans L'.iso).toContinuousLinearEquiv
  have pos : 0 < A.toContinuousLinearMap.toLinearMap.det := by
    change 0 < (L.iso.symm.trans L'.iso).toLinearMap.det
    unfold ratio NormalSpec.polarity at h
    split at h
    · assumption
    · norm_num at h
  have dim : 1 < Module.finrank ℝ (Codomain F j) := by
    rw [← L.iso.finrank_eq]
    simp only [Domain,E,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨G,cg,hi,h0,h1⟩ :=
    FramedBinary.Meridian.FramePath.linear_path dim A.toContinuousLinearMap pos
  let g (s : ℝ) := LinearEquiv.ofBijective (G s).toLinearMap
    ⟨hi s,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (G s).toLinearMap) rfl).mp (hi s)⟩
  let p : Time → ComparisonMap c j := fun s => ⟨L.iso.trans (g s.val)⟩
  have cp : Continuous p := by
    apply ComparisonMap.cont
    exact (cg.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
      (L.iso.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)
  have hp : p 0 = L := by
    apply congrArg ComparisonMap.mk
    apply LinearEquiv.ext
    intro w
    change G 0 (L.iso w) = _
    rw [h0]; rfl
  have hq : p 1 = L' := by
    apply congrArg ComparisonMap.mk
    apply LinearEquiv.ext
    intro w
    change G 1 (L.iso w) = _
    rw [h1]
    exact congrArg L'.iso (L.iso.symm_apply_apply w)
  exact ⟨⟨⟨fun z => p z.1,cp.comp continuous_fst⟩,fun _ => hp,fun _ => hq⟩⟩

theorem assemble [PreconnectedSpace t.T] {a : Coordinates t} {c : Cap t} {j : ℕ}
    (d : ∀ i, Filled a c j i) (collar : CollarChart t.j) : Stable t := by
  cases isEmpty_or_nonempty (Fin F.n) with
  | inr hn =>
    obtain ⟨i⟩ := hn
    letI := FramedNull.sphere_connected F.sphere
    obtain ⟨x⟩ := (inferInstance : Nonempty F.S)
    refine of_homotopies d collar ((d i).boundary x) (fun k => ?_)
    exact (constants _ _ (boundary_ratio ((d i).prescribed x) ((d k).prescribed x))).trans
      ((d k).fromPoint x)
  | inl hn =>
    cases isEmpty_or_nonempty t.T with
    | inl ht =>
      apply of_global (c := c) (j := j) a ⟨isEmptyElim,continuous_iff_continuousAt.mpr (fun x => isEmptyElim x)⟩
      exact fun p => isEmptyElim (t.j.incl p)
    | inr ht =>
      obtain ⟨x⟩ := ht
      have he : Module.finrank ℝ (LeftModel c j) = Module.finrank ℝ (RightModel c j) := by
        have hw : (W F).dim = F.P.dim + F.P.dim + 1 := by rw [F.dim]; exact F.l.dim
        simp only [LeftModel,RightModel,E,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
        have := t.j.dim
        omega
      let e : LeftModel c j ≃ₗ[ℝ] RightModel c j := LinearEquiv.ofFinrankEq _ _ he
      exact of_homotopies d collar
        ⟨((leftTriv a c j x).symm.trans e).trans (rightTriv c j x)⟩ (fun i => isEmptyElim i)

/-- Trivialize over the simultaneous contraction, rotate the disk
comparisons and extend the resulting homotopies over the trace collar. -/
theorem stable : OddNullStableSpec.conclusion := by
  intro F m t ht hj h prod capH
  obtain ⟨c⟩ := cap capH
  obtain ⟨j,⟨d⟩⟩ := c.commonStage h
  obtain ⟨a,⟨D⟩⟩ := filled m t ht hj c j d
  haveI : PreconnectedSpace t.T := ht.symm ▸ trace_preconnected m
  obtain ⟨collar,_⟩ := prod
  exact assemble D collar

end IndexGeometry.TOP08.OddNullStable
