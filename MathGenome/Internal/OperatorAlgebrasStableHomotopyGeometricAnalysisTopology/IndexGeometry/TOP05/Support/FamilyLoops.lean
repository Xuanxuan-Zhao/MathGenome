import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Normed.Ring.Units
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FamilyLoops
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Gluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
namespace IndexGeometry.TOP05.FamilyLoops
open BottSpec FamilyLoopsSpec BundleGroup Transport unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {E : PlaneBundle ℂ X} {n : ℕ}
set_option maxHeartbeats 400000

def coef (a : Coefficients E n) (i : Fin (n+1)) (x : X) : Module.End ℂ (E.Fiber x) := (a i).linear x

/-- Scale the shift by t and correct the last row by terms that vanish on the
kernel of the first n rows. This leaves the Schur complement equal to q. -/
def deformation (a : Coefficients E n) (t : I) (x : X) (w : Circle) :
    Module.End ℂ (Fin (n+1) → E.Fiber x) :=
  let c : ℂ := t.val
  let p : (Fin (n+1) → E.Fiber x) →ₗ[ℂ] E.Fiber x := LinearMap.proj (Fin.last n)
  LinearMap.pi fun j => Fin.lastCases
    ((polynomial a x w).comp p + c •
      ∑ i : Fin (n+1), (coef a i x).comp
        (LinearMap.proj i.rev - (c * z w)^i.val • p))
    (fun i => LinearMap.proj i.castSucc - (c * z w) • LinearMap.proj i.succ) j

variable (a : Coefficients E n) (t : I) (x : X) (w : Circle) (v : Fin (n+1) → E.Fiber x)

lemma firstRow (i : Fin n) : deformation a t x w v i.castSucc =
    v i.castSucc - ((t.val : ℂ) * z w) • v i.succ := by
  simp [deformation]

lemma lastRow : deformation a t x w v (Fin.last n) =
    polynomial a x w (v (Fin.last n)) + (t.val : ℂ) •
      ∑ i : Fin (n+1), coef a i x
        (v i.rev - ((t.val : ℂ) * z w)^i.val • v (Fin.last n)) := by
  simp [deformation, LinearMap.sum_apply]

lemma polyEval (b : E.Fiber x) : polynomial a x w b =
    ∑ i : Fin (n+1), (z w)^i.val • coef a i x b := by
  exact map_sum (LinearMap.applyₗ (R := ℂ) (M₂ := E.Fiber x) b) (fun i : Fin (n+1) => (z w)^i.val • coef a i x) Finset.univ

lemma full : deformation a 1 x w = pencil a x w := by
  apply LinearMap.ext
  intro b
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [lastRow, Bott.pencil_last, polyEval]
    simp only [show (1 : I).val = 1 from rfl, Complex.ofReal_one, one_mul, one_smul,
      map_sub, map_smul, Finset.sum_sub_distrib]
    rw [add_comm, sub_add_cancel]
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    simp [coef]
    rfl
  · rw [firstRow, Bott.pencil_castSucc]
    simp

lemma nonsingular (hq : Function.Bijective (polynomial a x w)) :
    Function.Bijective (deformation a t x w) := by
  suffices h : Function.Injective (deformation a t x w) from
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have step (i : Fin n) := congrFun hb i.castSucc
  simp only [firstRow, Pi.zero_apply, sub_eq_zero] at step
  have recu (i : Fin (n+1)) :
      b i.rev = ((t.val : ℂ) * z w)^i.val • b (Fin.last n) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.rev_succ, step, ← Fin.rev_castSucc, ih, Fin.val_succ, pow_succ', ← mul_smul]
      rfl
  have h := congrFun hb (Fin.last n)
  rw [lastRow] at h
  simp only [recu, sub_self, map_zero, Finset.sum_const_zero, smul_zero, add_zero,
    Pi.zero_apply] at h
  have hz := hq.1 (h.trans (map_zero _).symm)
  funext i
  simpa [hz] using recu i.rev

section
variable {T : Type u} [TopologicalSpace T] {N : ℕ} (r : Realization E N)
  {f : T → X}

lemma viaEmbedding (hf : Continuous f) (b : ∀ y, E.Fiber (f y))
    (hb : Continuous fun y => r.i (f y) (b y)) : Good E f b := by
  simpa only [r.left] using r.cp f hf _ hb

theorem companion : companionType.{u} := by
  intro X _ _ _ E n a hq
  refine ⟨deformation a, fun t x w => nonsingular a t x w (hq x w), full a, ?_, ?_, ?_⟩
  · intro x w b i
    simp [firstRow]
  · intro x w b
    simp [lastRow]
  intro T _ s f g b hs hf hg hb j
  obtain ⟨N, ⟨r⟩⟩ := realization E
  have hc : Continuous (fun y => ((s y).val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp hs)
  have hz := z.continuous.comp hg
  have hi (i : Fin (n+1)) := r.ci f hf (fun y => b y i) (hb i)
  have ha (i : Fin (n+1)) (d : ∀ y, E.Fiber (f y)) (hd : Good E f d) :
      Continuous (fun y => r.i (f y) (coef a i (f y) (d y))) :=
    r.ci f hf _ (hom_cont (a i) f d hd)
  apply viaEmbedding r hf
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [lastRow, polyEval, map_add, map_smul, map_sum]
    refine Continuous.add (continuous_finsetSum _ fun i _ =>
      (hz.pow _).smul (ha i _ (hb _))) (hc.smul (continuous_finsetSum _ fun i _ => ?_))
    apply ha
    apply viaEmbedding r hf
    simp only [map_sub, map_smul]
    exact (hi i.rev).sub (((hc.mul hz).pow _).smul (hi (Fin.last n)))
  · simp only [firstRow, map_sub, map_smul]
    exact (hi i.castSucc).sub ((hc.mul hz).smul (hi i.succ))
end

variable {D : PlaneBundle ℂ (X × S2)}

lemma boundaryContinuous (i : Bool) : Continuous (boundary i) :=
  (OnePoint.continuous_coe.comp z.continuous).subtype_mk _

def equator (X : Type u) [TopologicalSpace X] : C(X × Circle, X × S2) :=
  ⟨fun p => (p.1, ↑(z p.2)), continuous_fst.prodMk
    ((OnePoint.continuous_coe.comp z.continuous).comp continuous_snd)⟩

def restrictChart {i : Bool} (e : DiskIso E D i) :
    (E.pullback (ContinuousMap.fst : C(X × Circle,X))).Iso (D.pullback (equator X)) := by
  apply isoOf (fun p => fiberIso e (p.1,boundary i p.2))
  intro T _ f hf b
  let g : T → X × disk i := fun y => ((f y).1,boundary i (f y).2)
  have hg : Continuous g := hf.fst.prodMk ((boundaryContinuous i).comp hf.snd)
  have h := isoGood e g b
  erw [pulled _ _ g hg, pulled _ _ g hg] at h
  erw [pulled _ _ f hf, pulled _ _ f hf]
  exact h

def transitionLoop (e : DiskIso E D false) (d : DiskIso E D true) : LoopIso E :=
  isoTrans (restrictChart d) (isoSymm (restrictChart e))

lemma transitionClutched (e : DiskIso E D false) (d : DiskIso E D true) :
    clutched E (transitionLoop e d) D := by
  refine ⟨e,d,?_⟩
  intro y u b
  exact (e.right (y,boundary false u) (d.hom.linear (y,boundary true u) b)).symm

lemma normalizedCharts (e : DiskIso E D false) (d : DiskIso E D true)
    (he : ∀ y (b : E.Fiber y), d.hom.linear (y,boundary true 1) b =
      e.hom.linear (y,boundary false 1) b) :
    normalized E (transitionLoop e d) := by
  intro y b
  change e.inv.linear (y,boundary false 1) (d.hom.linear (y,boundary true 1) b) = b
  rw [he]
  exact e.left _ _

def changeChart (f : LoopIso E) (i : Bool) :
    (E.pullback (ContinuousMap.fst : C(X × disk i,X))).Iso
      (E.pullback (ContinuousMap.fst : C(X × disk i,X))) := by
  apply isoOf (fun p => (fiberIso f (p.1,1)).symm)
  intro T _ g hg b
  let k : T → X × Circle := fun y => ((g y).1,1)
  have hk : Continuous k := hg.fst.prodMk continuous_const
  have h := isoGood (isoSymm f) k b
  erw [pulled _ _ k hk, pulled _ _ k hk] at h
  erw [pulled _ _ g hg, pulled _ _ g hg]
  exact h

lemma normalizeCharts (e : DiskIso E D false) (d : DiskIso E D true) :
    ∃ f : LoopIso E, normalized E f ∧ clutched E f D := by
  let f := transitionLoop e d
  let d' : DiskIso E D true := isoTrans (changeChart f true) d
  refine ⟨_, normalizedCharts e d' ?_, transitionClutched e d'⟩
  intro y b
  exact d.right (y,boundary true 1) (e.hom.linear (y,boundary false 1) b)


open OnePoint Filter Topology
def reciprocal (b : ℂ) : S2 := if b = 0 then ∞ else ↑b⁻¹

lemma reciprocalContinuous : Continuous reciprocal := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases h : b = 0
  · subst b
    rw [continuousAt_iff_punctured_nhds]
    have H : Tendsto ((↑) : ℂ → S2) (Bornology.cobounded ℂ) (𝓝 ∞) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact tendsto_coe_infty
    rw [show reciprocal 0 = ∞ by simp [reciprocal]]
    apply (H.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_right (show y ≠ 0 from hy)).symm
  · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ h)).congr
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact (ite_eq_right (show y ≠ 0 from hy)).symm

abbrev Ball := Metric.closedBall (0 : ℂ) 1

def param (i : Bool) (b : Ball) : S2 := if i then reciprocal b else ↑b.val

lemma paramRange (i : Bool) : Set.range (param i) = disk i := by
  ext p
  constructor
  · rintro ⟨b,rfl⟩
    have hb : ‖b.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using b.property
    cases i
    · exact ⟨coe_ne_infty _,hb⟩
    · change reciprocal b.val = ∞ ∨ 1 ≤ ‖affine (reciprocal b.val)‖
      by_cases h : b.val = 0
      · left; simp [reciprocal,h]
      right
      rw [reciprocal, ite_eq_right h]
      change 1 ≤ ‖b.val⁻¹‖
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr h)).mpr hb
  · intro hp
    cases p using OnePoint.rec with
    | infty =>
      cases i
      · exact (hp.1 rfl).elim
      · exact ⟨⟨0,by simp⟩,by simp [param,reciprocal]⟩
    | coe b =>
      cases i
      · have h : ‖b‖ ≤ 1 := hp.2
        exact ⟨⟨b,by simpa using h⟩,rfl⟩
      · have h : 1 ≤ ‖b‖ := hp.resolve_left (coe_ne_infty b)
        have hn : b ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
        refine ⟨⟨b⁻¹,?_⟩,by simp [param,reciprocal,hn]⟩
        simpa [norm_inv] using (inv_le_one_of_one_le₀ h)

lemma paramInj (i : Bool) : Function.Injective (param i) := by
  intro b c h
  apply Subtype.ext
  cases i
  · exact OnePoint.coe_injective h
  · change reciprocal b.val = reciprocal c.val at h
    by_cases hb : b.val = 0 <;> by_cases hc : c.val = 0 <;>
      simp_all [reciprocal]

def diskHomeo (i : Bool) : Ball ≃ₜ disk i := by
  let f : Ball → disk i := fun b => ⟨param i b, paramRange i ▸ Set.mem_range_self b⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => paramInj i (congrArg Subtype.val h),?_⟩
    intro p
    obtain ⟨b,h⟩ := (show p.val ∈ Set.range (param i) by rw [paramRange]; exact p.property)
    exact ⟨b,Subtype.ext h⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) ?_
  change Continuous f
  apply Continuous.subtype_mk
  cases i
  · exact OnePoint.continuous_coe.comp continuous_subtype_val
  · exact reciprocalContinuous.comp continuous_subtype_val


def contractDisk (i : Bool) (p : disk i) (t : I) : disk i :=
  let e := diskHomeo i
  let b := e.symm (boundary i 1)
  let c := e.symm p
  e ⟨AffineMap.lineMap b.val c.val t.val,
    (convex_closedBall (0 : ℂ) 1).lineMap_mem b.property c.property t.property⟩

lemma contractContinuous (i : Bool) :
    Continuous (fun p : disk i × I => contractDisk i p.1 p.2) := by
  unfold contractDisk
  apply (diskHomeo i).continuous.comp
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply]
  fun_prop

lemma diskStart (i : Bool) (p : disk i) : contractDisk i p 0 = boundary i 1 := by
  apply (diskHomeo i).symm.injective
  unfold contractDisk
  simp only [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  simp

lemma diskEnd (i : Bool) (p : disk i) : contractDisk i p 1 = p := by
  apply (diskHomeo i).symm.injective
  unfold contractDisk
  simp only [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  simp

lemma isoEnds {Y : Type u} [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    (B : PlaneBundle ℂ Y) (f g : C(X,Y)) (h : C(X × I,Y))
    (h0 : ∀ y, h (y,0) = f y) (h1 : ∀ y, h (y,1) = g y) :
    Nonempty ((B.pullback f).Iso (B.pullback g)) := by
  have e0 : f = (⟨fun y => h (y,0), h.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
    C(X,Y)) := ContinuousMap.ext fun y => (h0 y).symm
  have e1 : g = (⟨fun y => h (y,1), h.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
    C(X,Y)) := ContinuousMap.ext fun y => (h1 y).symm
  rw [e0,e1]
  let V := B.pullback h
  let U := V.pullback (start X)
  obtain ⟨a,_⟩ := cylinder U V (isoRefl U)
  refine ⟨isoOf (fun y => fiberIso a (y,1)) ?_⟩
  intro T _ y hy b
  have c (s : I) : Continuous (fun z => (y z,s)) := hy.prodMk continuous_const
  have k := isoGood a (fun z => (y z,1)) b
  erw [pulled _ _ _ (c 1), pulled _ _ y hy, pulled _ _ _ (c 0), pulled _ _ _ (c 1)] at k
  erw [pulled _ _ y hy, pulled _ _ y hy]
  exact k

def slice (D : PlaneBundle ℂ (X × S2)) :=
  D.pullback (⟨fun y => (y, ↑(z 1)), continuous_id.prodMk continuous_const⟩ : C(X,X × S2))

lemma diskChartOf [CompactSpace X] [T2Space X] (D : PlaneBundle ℂ (X × S2)) (i : Bool)
    (deform : disk i → I → disk i) (hc : Continuous (fun p : disk i × I => deform p.1 p.2))
    (hs : ∀ p, deform p 0 = boundary i 1) (he : ∀ p, deform p 1 = p) :
    Nonempty (DiskIso (slice D) D i) := by
  let _ : CompactSpace (disk i) := (diskHomeo i).compactSpace
  let f : C(X × disk i,X × S2) := ⟨fun p => (p.1, ↑(z 1)), continuous_fst.prodMk continuous_const⟩
  let g : C(X × disk i,X × S2) := ⟨fun p => (p.1,p.2.val),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have cd : Continuous (fun p : (X × disk i) × I => (p.1.2,p.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have ce : Continuous (fun p : (X × disk i) × I => deform p.1.2 p.2) :=
    hc.comp cd
  let h : C((X × disk i) × I,X × S2) :=
    ⟨fun p => (p.1.1,(deform p.1.2 p.2).val),
      (continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp ce)⟩
  have h0 (y : X × disk i) : h (y,0) = f y :=
    congrArg (fun p : disk i => (y.1,p.val)) (hs y.2)
  have h1 (y : X × disk i) : h (y,1) = g y :=
    congrArg (fun p : disk i => (y.1,p.val)) (he y.2)
  obtain ⟨a⟩ := isoEnds D f g h h0 h1
  refine ⟨isoTrans ?_ a⟩
  refine isoOf (fun _ => LinearEquiv.refl _ _) ?_
  intro T _ y hy b
  unfold slice
  erw [pulled _ _ y hy, pulled _ _ _ hy.fst, pulled _ _ y hy]
  exact Iff.rfl

lemma diskChart [CompactSpace X] [T2Space X] (D : PlaneBundle ℂ (X × S2)) (i : Bool) :
    Nonempty (DiskIso (slice D) D i) :=
  diskChartOf D i (contractDisk i) (contractContinuous i) (diskStart i) (diskEnd i)

lemma normalizedPresentation [CompactSpace X] [T2Space X] (D : PlaneBundle ℂ (X × S2)) :
    ∃ E, ∃ f : LoopIso E, normalized E f ∧ clutched E f D := by
  obtain ⟨e⟩ := diskChart D false
  obtain ⟨d⟩ := diskChart D true
  exact ⟨slice D, normalizeCharts e d⟩


section Comparison
variable {F : PlaneBundle ℂ X} {G : PlaneBundle ℂ (X × S2)}

abbrev FamilyIso (E F : PlaneBundle ℂ X) (Y : Type) [TopologicalSpace Y] :=
  (E.pullback (ContinuousMap.fst : C(X × Y,X))).Iso
    (F.pullback (ContinuousMap.fst : C(X × Y,X)))

variable {Y : Type} [TopologicalSpace Y]

def atParam (a : FamilyIso E F Y) (y : Y) (x : X) : E.Fiber x ≃ₗ[ℂ] F.Fiber x :=
  fiberIso a (x,y)

lemma paramGood (a : FamilyIso E F Y) {T : Type u} [TopologicalSpace T]
    (p : T → X) (q : T → Y) (hp : Continuous p) (hq : Continuous q)
    (b : ∀ j, E.Fiber (p j)) :
    Good E p b ↔ Good F p (fun j => atParam a (q j) (p j) (b j)) := by
  have k := isoGood a (fun j => (p j,q j)) b
  erw [pulled _ _ _ (hp.prodMk hq), pulled _ _ _ (hp.prodMk hq)] at k
  exact k

def evaluateAt (a : FamilyIso E F Y) (y : Y) : E.Iso F :=
  isoOf (atParam a y) (fun p hp b => paramGood a p (fun _ => y) hp continuous_const b)

def compareCharts {i : Bool} (d : DiskIso E D i) (e : DiskIso F G i)
    (k : D.Iso G) : FamilyIso E F (disk i) := by
  refine isoTrans d (isoTrans ?_ (isoSymm e))
  refine isoOf (fun p => fiberIso k (p.1,p.2.val)) ?_
  intro T _ p hp b
  erw [pulled _ _ p hp, pulled _ _ p hp]
  exact isoGood k _ b

lemma fixedDisk (i : Bool) (t : I) : contractDisk i (boundary i 1) t = boundary i 1 := by
  apply (diskHomeo i).symm.injective
  unfold contractDisk
  simp only [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  simp

def sweepBoundary (i : Bool) (t : I) (w : Circle) :=
  contractDisk i (boundary i w) (unitInterval.symm t)

lemma sweepContinuous (i : Bool) : Continuous (fun y : I × Circle => sweepBoundary i y.1 y.2) := by
  have aux (b : disk i × I → disk i) (hb : Continuous b) :
      Continuous (fun y : I × Circle => b (boundary i y.2,unitInterval.symm y.1)) :=
    hb.comp (((boundaryContinuous i).comp continuous_snd).prodMk
      (unitInterval.continuous_symm.comp continuous_fst))
  exact aux _ (contractContinuous i)

/-- Conjugate the second loop by the two chart comparisons. The disk contractions
move the comparisons from the seam to their common value over 1. -/
def comparisonPath (a : FamilyIso E F (disk false)) (b : FamilyIso E F (disk true))
    (g : LoopIso F) (t : I) (w : Circle) (x : X) : E.Fiber x ≃ₗ[ℂ] E.Fiber x :=
  (atParam b (sweepBoundary true t w) x).trans
    ((atParam g w x).trans (atParam (isoSymm a) (sweepBoundary false t w) x))

def comparisonLoop (a : FamilyIso E F (disk false)) (b : FamilyIso E F (disk true))
    (g : LoopIso F) : LoopIso (E.pullback (ContinuousMap.fst : C(X × I,X))) := by
  refine isoOf (fun p => comparisonPath a b g p.1.2 p.2 p.1.1) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp, pulled _ _ _ hp.fst, pulled _ _ p hp, pulled _ _ _ hp.fst]
  have c := hp.fst.snd.prodMk hp.snd
  exact (paramGood b _ _ hp.fst.fst ((sweepContinuous true).comp c) v).trans
    ((paramGood g _ _ hp.fst.fst hp.snd _).trans
      (paramGood (isoSymm a) _ _ hp.fst.fst ((sweepContinuous false).comp c) _))

lemma comparisonApply (a : FamilyIso E F (disk false)) (b : FamilyIso E F (disk true))
    (g : LoopIso F) (t : I) (w : Circle) (x : X) (v : E.Fiber x) :
    comparisonPath a b g t w x v =
      atParam (isoSymm a) (sweepBoundary false t w) x
        (atParam g w x (atParam b (sweepBoundary true t w) x v)) := rfl

lemma comparisonHomotopy (a : FamilyIso E F (disk false)) (b : FamilyIso E F (disk true))
    (f : LoopIso E) (g : LoopIso F) (nf : normalized E f) (ng : normalized F g)
    (seam : ∀ x w v, atParam g w x (atParam b (boundary true w) x v) =
      atParam a (boundary false w) x (atParam f w x v)) :
    ∃ e : E.Iso F, PathOf (action f) (conjugate e g) true := by
  have base (x : X) (v : E.Fiber x) :
      atParam b (boundary true 1) x v = atParam a (boundary false 1) x v := by
    have hf : atParam f 1 x v = v := nf x v
    have hg (y : F.Fiber x) : atParam g 1 x y = y := ng x y
    simpa only [hf,hg] using seam x 1 v
  refine ⟨evaluateAt a (boundary false 1), comparisonLoop a b g, ?_, ?_, ?_⟩
  · intro x w
    apply LinearMap.ext
    intro v
    change E.Fiber x at v
    change comparisonPath a b g 0 w x v = atParam f w x v
    simp only [comparisonApply, sweepBoundary, unitInterval.symm_zero, diskEnd,
      seam]
    exact a.left _ _
  · intro x w
    apply LinearMap.ext
    intro v
    change E.Fiber x at v
    change comparisonPath a b g 1 w x v = _
    simp only [comparisonApply, sweepBoundary, unitInterval.symm_one, diskStart,
      base]
    rfl
  · rintro _ ⟨x,t⟩ v
    change E.Fiber x at v
    change comparisonPath a b g t 1 x v = v
    have hg (y : F.Fiber x) : atParam g 1 x y = y := ng x y
    simp only [comparisonApply, sweepBoundary, fixedDisk, hg, base]
    exact a.left _ _

lemma normalizedUnique {f : LoopIso E} {g : LoopIso F}
    (df : clutched E f D) (dg : clutched F g G) (nf : normalized E f) (ng : normalized F g)
    (k : D.Iso G) : ∃ e : E.Iso F, PathOf (action f) (conjugate e g) true := by
  obtain ⟨d₀,d₁,hd⟩ := df
  obtain ⟨e₀,e₁,he⟩ := dg
  refine comparisonHomotopy (compareCharts d₀ e₀ k) (compareCharts d₁ e₁ k) f g nf ng ?_
  intro x w v
  let y := (x, (↑(z w) : S2))
  let u := (x,boundary false w)
  let p := (x,boundary true w)
  apply (fiberIso e₀ u).injective
  change e₀.hom.linear u (g.hom.linear (x,w) (e₁.inv.linear p
    (k.hom.linear y (d₁.hom.linear p v)))) =
    e₀.hom.linear u (e₀.inv.linear u
      (k.hom.linear y (d₀.hom.linear u (f.hom.linear (x,w) v))))
  erw [e₀.right]
  exact (he x w _).symm.trans ((e₁.right p _).trans (congrArg (k.hom.linear y) (hd x w v)))

end Comparison

lemma diskCover (p : S2) : p ∈ disk false ∨ p ∈ disk true := by
  by_cases h : p = ∞
  · exact Or.inr (Or.inl h)
  exact (le_total ‖affine p‖ 1).imp (fun l => ⟨h,l⟩) Or.inr

lemma onSeam (p : S2) (h : p ∈ disk false) (k : p ∈ disk true) :
    ∃ w, (↑(z w) : S2) = p := by
  cases p using OnePoint.rec with
  | infty => exact (h.1 rfl).elim
  | coe a =>
    have e : ‖a‖ = 1 := le_antisymm h.2 (k.resolve_left h.1)
    exact ⟨⟨a,by change a ∈ Metric.sphere (0 : ℂ) 1; simpa using e⟩,rfl⟩

lemma diskClosed (i : Bool) : IsClosed (disk i) := by
  let _ : CompactSpace (disk i) := (diskHomeo i).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance |>.isClosed

lemma byDisks {T : Type u} [TopologicalSpace T] {Y : Type*} [TopologicalSpace Y]
    (p : T → S2) (hp : Continuous p) (f : T → Y) :
    Continuous f ↔ ∀ i, Continuous (fun t : {t // p t ∈ disk i} => f t.val) := by
  refine ⟨fun hf _ => hf.comp continuous_subtype_val, fun h => ?_⟩
  have c (i) : ContinuousOn f (p ⁻¹' disk i) := continuousOn_iff_continuous_domRestrict.mpr (h i)
  have hc := (c false).union_of_isClosed (c true) ((diskClosed false).preimage hp)
    ((diskClosed true).preimage hp)
  exact continuousOn_univ.mp (hc.mono fun t _ => diskCover (p t))

abbrev DiskRestriction (D : PlaneBundle ℂ (X × S2)) (i : Bool) :=
  D.pullback (⟨fun p : X × disk i => (p.1,p.2.val),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ : C(X × disk i,X × S2))

variable {G : PlaneBundle ℂ (X × S2)}

def localMap {i : Bool} (a : (DiskRestriction D i).Iso (DiskRestriction G i))
    (x : X) (p : S2) (h : p ∈ disk i) : D.Fiber (x,p) ≃ₗ[ℂ] G.Fiber (x,p) :=
  fiberIso a (x,⟨p,h⟩)

lemma pasteDiskIso (a : ∀ i, (DiskRestriction D i).Iso (DiskRestriction G i))
    (ha : ∀ x w v, fiberIso (a false) (x,boundary false w) v =
      fiberIso (a true) (x,boundary true w) v) : Nonempty (D.Iso G) := by
  have agree (x : X) (p : S2) (h : p ∈ disk false) (k : p ∈ disk true) :
      localMap (a false) x p h = localMap (a true) x p k := by
    obtain ⟨w,rfl⟩ := onSeam p h k
    exact LinearEquiv.ext (ha x w)
  have chooseMap (y : X × S2) : ∃ e : D.Fiber y ≃ₗ[ℂ] G.Fiber y,
      ∀ i (h : y.2 ∈ disk i), e = localMap (a i) y.1 y.2 h := by
    rcases diskCover y.2 with h|h
    · refine ⟨localMap (a false) y.1 y.2 h,?_⟩
      rintro (_|_) k
      · rfl
      · exact agree _ _ h k
    · refine ⟨localMap (a true) y.1 y.2 h,?_⟩
      rintro (_|_) k
      · exact (agree _ _ k h).symm
      · rfl
  choose e he using chooseMap
  refine ⟨isoOf e ?_⟩
  intro T _ p hp v
  unfold Good
  rw [byDisks _ hp.snd, byDisks _ hp.snd]
  apply forall_congr'
  intro i
  let S := {t // (p t).2 ∈ disk i}
  let q : S → X × disk i := fun t => ((p t.val).1,⟨(p t.val).2,t.property⟩)
  have hq : Continuous q := (hp.fst.comp continuous_subtype_val).prodMk
    ((hp.snd.comp continuous_subtype_val).subtype_mk _)
  have h := isoGood (a i) q (fun t => v t.val)
  erw [pulled _ _ q hq, pulled _ _ q hq] at h
  refine h.trans ?_
  unfold Good
  apply iff_of_eq
  apply congrArg Continuous
  funext t
  exact congrArg (fun l : D.Fiber (p t.val) ≃ₗ[ℂ] G.Fiber (p t.val) =>
    G.point (p t.val) (l (v t.val))) (he (p t.val) i t.property).symm

lemma sameLoop {f : LoopIso E} (df : clutched E f D) (gf : clutched E f G) :
    Nonempty (D.Iso G) := by
  obtain ⟨a,b,hd⟩ := df
  obtain ⟨c,d,hg⟩ := gf
  let l : ∀ i, (DiskRestriction D i).Iso (DiskRestriction G i)
    | false => isoTrans (isoSymm a) c
    | true => isoTrans (isoSymm b) d
  apply pasteDiskIso l
  intro x w v
  let p := (x,boundary false w)
  let q := (x,boundary true w)
  let u := b.inv.linear q v
  have h : a.hom.linear p (f.hom.linear (x,w) u) = v :=
    (hd x w u).symm.trans (b.right q v)
  have h' : a.inv.linear p v = f.hom.linear (x,w) u :=
    (congrArg (a.inv.linear p) h.symm).trans (a.left p _)
  exact (congrArg (c.hom.linear p) h').trans (hg x w u).symm


abbrev cyl (E : PlaneBundle ℂ X) := E.pullback (ContinuousMap.fst : C(X × I,X))

def atTime (X : Type u) [TopologicalSpace X] (t : I) : C(X × S2,(X × I) × S2) :=
  ⟨fun p => ((p.1,t),p.2),(continuous_fst.prodMk continuous_const).prodMk continuous_snd⟩

def timeChart {B : PlaneBundle ℂ ((X × I) × S2)} {i : Bool} (a : DiskIso (cyl E) B i)
    (t : I) : DiskIso E (B.pullback (atTime X t)) i := by
  refine isoOf (fun p => fiberIso a ((p.1,t),p.2)) ?_
  intro T _ y hy v
  let p : T → (X × I) × disk i := fun j => (((y j).1,t),(y j).2)
  have hp : Continuous p := (hy.fst.prodMk continuous_const).prodMk hy.snd
  have h := isoGood a p v
  erw [pulled _ _ p hp, pulled _ _ _ hp.fst, pulled _ _ p hp] at h
  erw [pulled _ _ y hy, pulled _ _ y hy, pulled _ _ _
    (hy.fst.prodMk (continuous_subtype_val.comp hy.snd))]
  exact h

def baseChart {F : PlaneBundle ℂ X} {i : Bool} (a : DiskIso F G i) (e : E.Iso F) :
    DiskIso E G i := by
  refine isoTrans ?_ a
  refine isoOf (fun y => fiberIso e y.1) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp,pulled _ _ p hp]
  exact isoGood e _ _

abbrev CanGlue (X : Type u) [TopologicalSpace X] :=
  ∀ (E : PlaneBundle ℂ X) (f : LoopIso E), ∃ D, clutched E f D

lemma pathIso [CompactSpace X] [T2Space X] (gl : CanGlue (X × I))
    {F : PlaneBundle ℂ X} {f : LoopIso E} {g : LoopIso F} {based : Bool}
    (df : clutched E f D) (dg : clutched F g G)
    (e : E.Iso F) (p : PathOf (action f) (conjugate e g) based) : Nonempty (D.Iso G) := by
  obtain ⟨h,h0,h1,_⟩ := p
  obtain ⟨B,a,b,hb⟩ := gl _ h
  obtain ⟨s,t,hg⟩ := dg
  let k := transitionLoop (timeChart a 1) (timeChart b 1)
  have d0 : clutched E f (B.pullback (atTime X 0)) := by
    refine ⟨timeChart a 0,timeChart b 0,?_⟩
    intro x w v
    exact (hb (x,0) w v).trans (congrArg (a.hom.linear ((x,0),boundary false w))
      (LinearMap.congr_fun (h0 x w) v))
  have k1 (x : X) (w : Circle) (v : E.Fiber x) :
      k.hom.linear (x,w) v = conjugate e g x w v := by
    let y := ((x,(1 : I)),boundary false w)
    exact (congrArg (a.inv.linear y) (hb (x,1) w v)).trans
      ((a.left y _).trans (LinearMap.congr_fun (h1 x w) v))
  have d1 : clutched E k G := by
    refine ⟨baseChart s e,baseChart t e,?_⟩
    intro x w v
    have he : e.hom.linear x (k.hom.linear (x,w) v) =
        g.hom.linear (x,w) (e.hom.linear x v) :=
      (congrArg (e.hom.linear x) (k1 x w v)).trans (e.right x _)
    exact (hg x w _).trans (congrArg (s.hom.linear (x,boundary false w)) he.symm)
  let H : C((X × S2) × I,(X × I) × S2) :=
    ⟨fun y => ((y.1.1,y.2),y.1.2),(continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd⟩
  obtain ⟨r⟩ := isoEnds B (atTime X 0) (atTime X 1) H (fun _ => rfl) (fun _ => rfl)
  obtain ⟨l⟩ := sameLoop df d0
  obtain ⟨m⟩ := sameLoop (transitionClutched (timeChart a 1) (timeChart b 1)) d1
  exact ⟨isoTrans l (isoTrans r m)⟩

lemma classificationOfGlue (gl : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X], CanGlue X) : classificationType.{u} := by
  intro X _ _ _
  refine ⟨gl, normalizedPresentation,?_⟩
  intro E F f g D G df dg
  refine ⟨fun nf ng => ⟨fun ⟨k⟩ => normalizedUnique df dg nf ng k, ?_⟩,?_⟩
  all_goals
    rintro ⟨e,h⟩
    exact pathIso gl df dg e h


namespace Clutch
open PlaneBundle JointTopology Bundle
open scoped Bundle
open Classical

def phase (p : S2) : Circle :=
  if h : affine p = 0 then 1 else
    ⟨affine p / ‖affine p‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)])⟩

lemma phase_z (w : Circle) : phase (↑(z w)) = w := by
  apply Subtype.ext
  erw [phase, dite_eq_right (show affine (↑(z w)) ≠ 0 from w.coe_ne_zero)]
  change (w : ℂ) / ‖(w : ℂ)‖ = w
  simp

lemma phaseCont (p : S2) (h : p ∈ domain false) (k : p ∈ domain true) :
    ContinuousAt phase p := by
  obtain ⟨c,d⟩ := overlap h k
  apply IsInducing.continuousAt_iff (Topology.IsEmbedding.subtypeVal.isInducing) |>.mpr
  have l := c.div (Complex.continuous_ofReal.continuousAt.comp c.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr d))
  apply l.congr
  filter_upwards [c (isOpen_ne.mem_nhds d)] with y hy
  change affine y / ‖affine y‖ = (phase y : ℂ)
  erw [phase, dite_eq_right (show affine y ≠ 0 from hy)]

variable (f : LoopIso E)

/-- Map chart coordinates into a common fiber. On the overlap, infinity
coordinates are sent to zero coordinates by the radially extended loop. -/
def leg (i : Bool) (p : S2) (x : X) : E.Fiber x ≃ₗ[ℂ] E.Fiber x :=
  if i then atParam f (phase p) x else LinearEquiv.refl _ _

lemma legCont {T : Type u} [TopologicalSpace T] (y : T → X) (p : T → S2)
    (hy : Continuous y) (hp : Continuous p) (i j : Bool)
    (hi : ∀ t, p t ∈ domain i) (hj : ∀ t, p t ∈ domain j) (v : ∀ t, E.Fiber (y t))
    (hv : Good E y v) :
    Good E y (fun t => (leg f j (p t) (y t)).symm (leg f i (p t) (y t) (v t))) := by
  have c (a : ∀ t, p t ∈ domain false) (b : ∀ t, p t ∈ domain true) :
      Continuous (fun t => phase (p t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (phaseCont _ (a t) (b t)).comp hp.continuousAt
  cases i <;> cases j
  · exact hv
  · exact (paramGood (isoSymm f) y _ hy (c hi hj) v).mp hv
  · exact (paramGood f y _ hy (c hj hi) v).mp hv
  · simpa only [LinearEquiv.symm_apply_apply] using hv

variable (E) (n : ℕ)
abbrev B := Level E.rank n
abbrev R := E.rank.comp (ContinuousMap.fst : C(X × S2,X))
abbrev A := Level (R E) n

def down (y : A E n) : B E n := ⟨y.val.1,y.property⟩
lemma cdown : Continuous (down E n) := continuous_subtype_val.fst.subtype_mk _

def frame (a x : B E n) : E.Fiber x.val ≃ₗ[ℂ] (E.part n).F :=
  (atLevel E n x).trans (if h : x ∈ (chart (E.part n) a).baseSet then
    ((chart (E.part n) a).continuousLinearEquivAt ℂ x h).toLinearEquiv
    else (VectorBundle.continuousLinearEquivAt ℂ (E.part n).F (E.part n).E x).toLinearEquiv)

lemma frameEval (a x : B E n) (hx : x ∈ (chart (E.part n) a).baseSet)
    (v : E.Fiber x.val) :
    frame E n a x v = (chart (E.part n) a ⟨x,atLevel E n x v⟩).2 := by
  rw [frame, dite_eq_left hx]
  rfl

lemma frameGood {T : Type u} [TopologicalSpace T] (a : B E n) (x : T → B E n)
    (hx : Continuous x) (hm : ∀ t, x t ∈ (chart (E.part n) a).baseSet)
    (v : ∀ t, E.Fiber (x t).val) :
    Good E (fun t => (x t).val) v ↔ Continuous (fun t => frame E n a (x t) (v t)) := by
  refine (level_cont E n x v).trans ?_
  simp_rw [frameEval E n a _ (hm _)]
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro t
  exact ((chart (E.part n) a).tendsto_nhds_iff
    ((chart (E.part n) a).mem_source.mpr (hm t))).trans (and_iff_right hx.continuousAt)

abbrev Idx := Bool × B E n
def patch (a : Idx E n) : Set (A E n) :=
  {y | y.val.2 ∈ domain a.1 ∧ down E n y ∈ (chart (E.part n) a.2).baseSet}

variable {E n}
/-- Convert a common fiber vector to the chosen disk and local bundle coordinates. -/
def key (a : Idx E n) (y : A E n) : E.Fiber y.val.1 ≃ₗ[ℂ] (E.part n).F :=
  (leg f a.1 y.val.2 y.val.1).symm.trans (frame E n a.2 (down E n y))

def change (a b : Idx E n) (y : A E n) : (E.part n).F →L[ℂ] (E.part n).F :=
  ((key f a y).symm.trans (key f b y)).toLinearMap.toContinuousLinearMap

lemma changeCont (a b : Idx E n) :
    ContinuousOn (change f a b) (patch E n a ∩ patch E n b) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
  intro v
  let T := ↥(patch E n a ∩ patch E n b)
  let x : T → B E n := fun t => down E n t.val
  have hx : Continuous x := (cdown E n).comp continuous_subtype_val
  let p : T → S2 := fun t => t.val.val.2
  have hp : Continuous p := (continuous_subtype_val.comp continuous_subtype_val).snd
  let u := fun t : T => (frame E n a.2 (x t)).symm v
  have hu : Good E (fun t => (x t).val) u := by
    apply (frameGood E n a.2 x hx (fun t => t.property.1.2) u).mpr
    simp only [u, LinearEquiv.apply_symm_apply]
    exact continuous_const
  have l := legCont f _ p (continuous_subtype_val.comp hx) hp a.1 b.1
    (fun t => t.property.1.1) (fun t => t.property.2.1) u hu
  exact (frameGood E n b.2 x hx (fun t => t.property.2.2) _).mp l

def atlas (n : ℕ) : VectorBundleCore ℂ (A E n) (E.part n).F (Idx E n) where
  baseSet := patch E n
  isOpen_baseSet a := ((lineCore.isOpen_baseSet a.1).preimage continuous_subtype_val.snd).inter
    ((chart (E.part n) a.2).open_baseSet.preimage (cdown E n))
  indexAt y := (lineCore.indexAt y.val.2,down E n y)
  mem_baseSet_at _ := ⟨lineCore.mem_baseSet_at _, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  coordChange := change f
  continuousOn_coordChange := changeCont f
  coordChange_self a y _ v := (key f a y).apply_symm_apply v
  coordChange_comp a b c y _ v := congrArg (key f c y)
    ((key f b y).symm_apply_apply ((key f a y).symm v))

def glued : PlaneBundle ℂ (X × S2) where
  rank := R E
  part n := {
    F := (E.part n).F
    E := (atlas f n).Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (E.part n).F)
    smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (E.part n).F) }
  dimension := E.dimension

def inDisk (i : Bool) (y : A E n) : E.Fiber y.val.1 ≃ₗ[ℂ] (E.part n).F :=
  (leg f i y.val.2 y.val.1).trans (key f ((atlas f n).indexAt y) y)

lemma diskDomain (i : Bool) (p : S2) (h : p ∈ disk i) : p ∈ domain i := by
  cases i
  · exact h.1
  · intro e
    change p = ↑(0 : ℂ) at e
    subst p
    have hn : 1 ≤ ‖(0 : ℂ)‖ := h.resolve_left (coe_ne_infty _)
    simp at hn
    exact (not_le_of_gt zero_lt_one) hn

lemma diskCoord (i : Bool) (a : B E n) (y : A E n) (v : E.Fiber y.val.1) :
    (atlas f n).coordChange ((atlas f n).indexAt y) (i,a) y (inDisk f i y v) =
      frame E n a (down E n y) v := by
  let l := key f ((atlas f n).indexAt y) y
  let m := leg f i y.val.2 y.val.1
  change frame E n a (down E n y) (m.symm (l.symm (l (m v)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

lemma inDiskCont {T : Type u} [TopologicalSpace T] (i : Bool) (y : T → A E n)
    (hy : Continuous y) (hm : ∀ t, (y t).val.2 ∈ disk i)
    (v : ∀ t, E.Fiber (y t).val.1) :
    Good E (fun t => (y t).val.1) v ↔
      Continuous (fun t => (⟨y t, inDisk f i (y t) (v t)⟩ : (atlas f n).TotalSpace)) := by
  let x := down E n ∘ y
  have hx := (cdown E n).comp hy
  refine (level_cont E n x v).trans ?_
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
  apply forall_congr'
  intro t
  let a := x t
  let c := (atlas f n).localTriv (i,a)
  let g := fun s => (⟨y s, inDisk f i (y s) (v s)⟩ : (atlas f n).TotalSpace)
  have ha : x t ∈ (chart (E.part n) a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc : g t ∈ c.source := c.mem_source.mpr ⟨diskDomain i _ (hm t),ha⟩
  refine Iff.trans ?_ ((c.tendsto_nhds_iff (f := g) (l := 𝓝 t) hc).trans
    (and_iff_right hy.continuousAt)).symm
  rw [FiberBundle.continuousAt_totalSpace, and_iff_right hx.continuousAt]
  apply continuousAt_congr
  filter_upwards [hx.continuousAt ((chart (E.part n) a).open_baseSet.mem_nhds ha)] with s hs
  exact (frameEval E n a (x s) hs (v s)).symm.trans (diskCoord f i a (y s) (v s)).symm

def includeDisk (i : Bool) (p : X × S2) : E.Fiber p.1 ≃ₗ[ℂ] (glued f).Fiber p :=
  inDisk f i (n := E.rank p.1) ⟨p,rfl⟩

lemma includeLevel (i : Bool) (y : A E n) (v : E.Fiber y.val.1) :
    atLevel (glued f) n y (includeDisk f i y.val v) = inDisk f i y v := by
  obtain ⟨y,h⟩ := y
  subst n
  rfl

def chartIso (i : Bool) : DiskIso E (glued f) i := by
  refine isoOf (fun p => includeDisk f i (p.1,p.2.val)) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp, pulled _ _ p hp]
  let q : T → X × S2 := fun t => ((p t).1,(p t).2.val)
  have hq : Continuous q := hp.fst.prodMk (continuous_subtype_val.comp hp.snd)
  let r := (R E).comp ⟨q,hq⟩
  have aux (n : ℕ) :
      Good E (fun t : Level r n => (q t.val).1) (fun t => v t.val) ↔
      Good (glued f) (fun t : Level r n => q t.val)
        (fun t => includeDisk f i (q t.val) (v t.val)) := by
    let y : Level r n → A E n := fun t => ⟨q t.val,t.property⟩
    have hy : Continuous y := (hq.comp continuous_subtype_val).subtype_mk _
    refine (inDiskCont f i y hy (fun t => (p t.val).2.property) (fun t => v t.val)).trans ?_
    refine Iff.trans ?_ (level_cont (glued f) n y
      (fun t => includeDisk f i (y t).val (v t.val))).symm
    apply iff_of_eq
    apply congrArg Continuous
    funext t
    exact congrArg (fun w => (⟨y t,w⟩ : (atlas f n).TotalSpace))
      (includeLevel f i (y t) (v t.val)).symm
  unfold Good
  exact ⟨fun h => local_rank r _ fun n => (aux n).mp (h.comp continuous_subtype_val),
    fun h => local_rank r _ fun n => (aux n).mpr (h.comp continuous_subtype_val)⟩

lemma clutches : clutched E f (glued f) := by
  refine ⟨chartIso f false, chartIso f true,?_⟩
  intro x w v
  let y : A E (E.rank x) := ⟨(x,↑(z w)),rfl⟩
  exact congrArg (key f ((atlas f _).indexAt y) y)
    (congrArg (fun u => atParam f u x v) (phase_z w))

end Clutch

theorem classification : classificationType.{u} :=
  classificationOfGlue (fun _ f => ⟨Clutch.glued f, Clutch.clutches f⟩)


namespace DualLine
open PlaneBundle JointTopology Bundle
open scoped Bundle
set_option maxHeartbeats 800000

abbrev L := Level H.rank 1
def liftPoint (p : S2) : L := ⟨p,rfl⟩
def center (i : Bool) : L := liftPoint (if i then ∞ else ↑(0 : ℂ))
abbrev V := H.part 1
abbrev W := V.dual

lemma memChart (i : Bool) (p : disk i) : liftPoint p.val ∈ (chart V (center i)).baseSet := by
  cases i
  · exact Clutch.diskDomain false _ p.property
  · exact Clutch.diskDomain true _ p.property

lemma memDual (i : Bool) (p : disk i) : liftPoint p.val ∈ (chart W (center i)).baseSet :=
  ⟨memChart i p, Set.mem_univ _⟩

def coordinatesAt (i : Bool) (p : disk i) :=
  (chart W (center i)).continuousLinearEquivAt ℂ (liftPoint p.val) (memDual i p)

def model : Vec 1 ≃L[ℂ] (ℂ →L[ℂ] ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [← (LinearMap.toContinuousLinearMap :
      (ℂ →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (ℂ →L[ℂ] ℂ)).finrank_eq]
    simp [Vec])

def assembly (p : S2) : W.E (liftPoint p) ≃ₗ[ℂ] H.dual.Fiber p :=
  (Assembly.fiberEquiv H.rank (fun n => (H.part n).dual) p).toLinearEquiv

def frameAt (i : Bool) (p : disk i) : Vec 1 ≃ₗ[ℂ] H.dual.Fiber p.val :=
  (model.toLinearEquiv.trans (coordinatesAt i p).symm.toLinearEquiv).trans (assembly p.val)

lemma assemblyGood {T : Type} [TopologicalSpace T] (p : T → S2) (hp : Continuous p)
    (v : ∀ y, W.E (liftPoint (p y))) :
    Continuous (fun y => (⟨liftPoint (p y),v y⟩ : W.Total)) ↔
    Good H.dual p (fun y => assembly (p y) (v y)) := by
  refine (assemblyCont H.rank (fun n => (H.part n).dual) 1
    (fun y => liftPoint (p y)) (hp.subtype_mk _) v).trans ?_
  exact (level_cont H.dual W.rank (fun y => ⟨p y,rfl⟩) _).symm

lemma frameGood {T : Type} [TopologicalSpace T] (i : Bool) (p : T → disk i) (hp : Continuous p)
    (v : T → Vec 1) :
    Continuous v ↔ Good H.dual (fun y => (p y).val) (fun y => frameAt i (p y) (v y)) := by
  let x := fun y => liftPoint (p y).val
  have hx : Continuous x := (continuous_subtype_val.comp hp).subtype_mk _
  let u : ∀ y, W.E (x y) := fun y => (coordinatesAt i (p y)).symm (model (v y))
  refine Iff.trans ?_ (assemblyGood _ (continuous_subtype_val.comp hp) u)
  let e := chart W (center i)
  let g := fun y => (⟨x y,u y⟩ : W.Total)
  have h (y : T) : (e (g y)).2 = model (v y) :=
    (coordinatesAt i (p y)).apply_symm_apply _
  have hm : Continuous v ↔ Continuous (fun y => model (v y)) :=
    model.toHomeomorph.isInducing.continuous_iff
  refine hm.trans ?_
  change _ ↔ Continuous g
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro y
  have hy : g y ∈ e.source := e.mem_source.mpr (memDual i _)
  refine Iff.trans ?_ ((e.tendsto_nhds_iff (f := g) (l := 𝓝 y) hy).trans
    (and_iff_right hx.continuousAt)).symm
  simp_rw [h]
  exact Iff.rfl

abbrev U := PlaneBundle.trivial ℂ Unit 1
abbrev B := H.dual.pullback (ContinuousMap.snd : C(Unit × S2,S2))

def dualChart (i : Bool) : DiskIso U B i := by
  refine isoOf (fun y => frameAt i y.2) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp, pulled _ _ p hp, pulled _ _ _
    (hp.fst.prodMk (continuous_subtype_val.comp hp.snd))]
  exact (trivialGood 1 _ hp.fst v).trans (frameGood i _ hp.snd v)

abbrev pointAt (w : Circle) := liftPoint (↑(z w))
def primal (i : Bool) (w : Circle) : V.E (pointAt w) ≃L[ℂ] ℂ :=
  (chart V (center i)).continuousLinearEquivAt ℂ _ (memChart i (boundary i w))

lemma primalEval (i : Bool) (w : Circle) (v : V.E (pointAt w)) :
    primal i w v = multiplier false i (↑(z w)) * (show ℂ from v) := by
  cases i <;> rfl

lemma primalRelation (w : Circle) (v : ℂ) :
    (primal false w).symm v = z w • (primal true w).symm v := by
  apply (primal true w).injective
  rw [_root_.map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have he := (primal false w).apply_symm_apply v
  rw [primalEval] at he ⊢
  change (1 : ℂ) * _ = v at he
  rw [one_mul] at he
  change z w * _ = z w * v
  exact congrArg (fun c : ℂ => z w * c) he

lemma dualEval (i : Bool) (w : Circle) (l : W.E (pointAt w)) (v : ℂ) :
    (show ℂ →L[ℂ] ℂ from coordinatesAt i (boundary i w) l) v =
      (show V.E (pointAt w) →L[ℂ] ℂ from l) ((primal i w).symm v) := by
  let a := chart V (center i)
  let b := chart (VBundle.scalar ℂ L) (center i)
  let x := pointAt w
  let m : V.E x →L[ℂ] ℂ := l
  change b.continuousLinearMapAt ℂ x (m (a.symmL ℂ x v)) = m ((primal i w).symm v)
  erw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ b (show x ∈ b.baseSet from Set.mem_univ _)]
  have h : (primal i w).symm v = a.symmL ℂ x v :=
    congrFun (a.symm_continuousLinearEquivAt_eq (R := ℂ) (memChart i (boundary i w))) v
  exact congrArg m h.symm

/-- Dual coordinates at zero are z times dual coordinates at infinity. -/
lemma dualRelation (w : Circle) (l : W.E (pointAt w)) :
    coordinatesAt false (boundary false w) l =
      z w • coordinatesAt true (boundary true w) l := by
  apply ContinuousLinearMap.ext
  intro v
  let m : V.E (pointAt w) →L[ℂ] ℂ := l
  exact (dualEval false w l v).trans ((congrArg m (primalRelation w v)).trans
    ((map_smul m (z w) _).trans (congrArg (fun c : ℂ => z w • c) (dualEval true w l v).symm)))

lemma frameRelation (w : Circle) (v : Vec 1) :
    frameAt true (boundary true w) v =
      frameAt false (boundary false w) (z w • v) := by
  apply congrArg (assembly (↑(z w)))
  apply (coordinatesAt false (boundary false w)).injective
  exact (dualRelation w ((coordinatesAt true (boundary true w)).symm (model v))).trans
    ((congrArg (fun c : W.F => z w • c)
      ((coordinatesAt true (boundary true w)).apply_symm_apply (model v))).trans
      ((map_smul model (z w) v).symm.trans
        ((coordinatesAt false (boundary false w)).apply_symm_apply (model (z w • v))).symm))
end DualLine

open DualLine in
theorem scalar : scalarType := by
  let a := dualChart false
  let b := dualChart true
  refine ⟨transitionLoop a b,?_,transitionClutched a b⟩
  intro x w v
  exact (congrArg (a.inv.linear (x,boundary false w)) (frameRelation w v)).trans
    (a.left _ _)


namespace Laurent
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Finite sums of integer powers of the equator coordinate with continuous
vector-valued coefficients on the parameter space. -/
inductive Expansion : (X × Circle → V) → Prop
  | term (k : ℤ) (c : X → V) (hc : Continuous c) :
      Expansion (fun y => (z y.2)^k • c y.1)
  | add {f g} (hf : Expansion f) (hg : Expansion g) : Expansion (fun y => f y + g y)

variable {f g : X × Circle → V}

lemma Expansion.constant (c : X → V) (hc : Continuous c) :
    Expansion (fun y : X × Circle => c y.1) := by
  simpa using Expansion.term 0 c hc

lemma Expansion.weight (hf : Expansion f) (a : X → ℂ) (ha : Continuous a) :
    Expansion (fun y => a y.1 • f y) := by
  induction hf with
  | term k c hc =>
    simpa only [smul_comm (a _)] using Expansion.term k (fun x => a x • c x) (ha.smul hc)
  | add _ _ h k => simpa only [smul_add] using h.add k

lemma Expansion.sub (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun y => f y - g y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.weight (fun _ => -1) continuous_const)

lemma Expansion.reindex {Y : Type u} [TopologicalSpace Y]
    (hf : Expansion f) (p : Y → X) (hp : Continuous p) :
    Expansion (fun y : Y × Circle => f (p y.1,y.2)) := by
  induction hf with
  | term k c hc => exact Expansion.term k _ (hc.comp hp)
  | add _ _ h k => exact h.add k

lemma Expansion.sum {ι : Type} (s : Finset ι) (F : ι → X × Circle → V)
    (h : ∀ i, Expansion (F i)) : Expansion (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Expansion.constant _ continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma nz (w : Circle) : z w ≠ 0 := w.coe_ne_zero

lemma Expansion.mul {a b : X × Circle → ℂ} (ha : Expansion a) (hb : Expansion b) :
    Expansion (fun y => a y * b y) := by
  induction ha with
  | add _ _ h k => simpa only [add_mul] using h.add k
  | term k c hc =>
    induction hb with
    | add _ _ h l => simpa only [mul_add] using h.add l
    | term l d hd =>
      convert Expansion.term (k+l) (fun x => c x * d x) (hc.mul hd) using 1
      funext y
      simp only [smul_eq_mul, zpow_add₀ (nz _)]
      ac_rfl

lemma Expansion.conj {a : X × Circle → ℂ} (ha : Expansion a) :
    Expansion (fun y => star (a y)) := by
  induction ha with
  | add _ _ h k => simpa only [star_add] using h.add k
  | term k c hc =>
    convert Expansion.term (-k) (fun x => star (c x)) hc.star using 1
    funext y
    have e : star (z y.2) = (z y.2)⁻¹ :=
      (Circle.coe_inv_eq_conj y.2).symm.trans (Circle.coe_inv y.2)
    simp only [smul_eq_mul, star_mul, star_zpow₀, e, inv_zpow, zpow_neg, mul_comm]

def algebra (X : Type u) [TopologicalSpace X] : StarSubalgebra ℂ C(X × Circle,ℂ) where
  carrier := {a | Expansion ⇑a}
  add_mem' := fun ha hb => Expansion.add ha hb
  mul_mem' := fun ha hb => Expansion.mul ha hb
  algebraMap_mem' c := Expansion.constant (fun _ => c) continuous_const
  star_mem' := fun ha => Expansion.conj ha

lemma separates [CompactSpace X] [T2Space X] : (algebra X).SeparatesPoints := by
  intro p q h
  by_cases e : p.1 = q.1
  · refine ⟨_,⟨z.comp ContinuousMap.snd,?_,rfl⟩,?_⟩
    · change Expansion (fun y : X × Circle => z y.2)
      simpa using Expansion.term 1 (fun _ : X => (1 : ℂ)) continuous_const
    · exact fun he => h (Prod.ext e (Subtype.ext he))
  obtain ⟨b,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (X := X)
    (x := p.1)) (isClosed_singleton (x := q.1)) (Set.disjoint_singleton.mpr e)
  let c : C(X,ℂ) := ⟨fun x => b x,Complex.continuous_ofReal.comp b.continuous⟩
  refine ⟨_,⟨c.comp ContinuousMap.fst,Expansion.constant c c.continuous,rfl⟩,?_⟩
  change (b p.1 : ℂ) ≠ b q.1
  rw [show b p.1 = 0 from h0 rfl, show b q.1 = 1 from h1 rfl]
  simp


lemma scalarDense [CompactSpace X] [T2Space X] :
    Dense (algebra X : Set C(X × Circle,ℂ)) := by
  rw [dense_iff_closure_eq]
  change (↑(algebra X).topologicalClosure : Set C(X × Circle,ℂ)) = _
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates]
  rfl

lemma Expansion.scale {a : X × Circle → ℂ} (ha : Expansion a) (v : V) :
    Expansion (fun y => a y • v) := by
  induction ha with
  | term k c hc =>
    simpa only [smul_eq_mul, mul_smul] using Expansion.term k (fun x => c x • v)
      (hc.smul continuous_const)
  | add _ _ h k => simpa only [add_smul] using h.add k

lemma dense [CompactSpace X] [T2Space X] [FiniteDimensional ℂ V] :
    Dense {g : C(X × Circle,V) | Expansion ⇑g} := by
  intro g
  let b := Module.finBasis ℂ V
  let ι := Fin (Module.finrank ℂ V)
  let s : ι → Set C(X × Circle,ℂ) := fun _ => algebra X
  let d : ι → C(X × Circle,ℂ) := fun i =>
    ⟨fun y => b.coord i (g y), (b.coord i).continuous_of_finiteDimensional.comp g.continuous⟩
  let L : (ι → C(X × Circle,ℂ)) → C(X × Circle,V) := fun c =>
    ⟨fun y => ∑ i, c i y • b i,continuous_finsetSum _ fun i _ =>
      (c i).continuous.smul continuous_const⟩
  have hl : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (ι → C(X × Circle,ℂ)) × (X × Circle) =>
      ∑ i, p.1 i p.2 • b i)
    apply continuous_finsetSum
    intro i _
    have c : Continuous (fun p : (ι → C(X × Circle,ℂ)) × (X × Circle) => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (c.eval continuous_snd).smul continuous_const
  have hm : Set.MapsTo L (Set.pi Set.univ s) {g | Expansion ⇑g} := by
    intro c hc
    exact Expansion.sum Finset.univ (fun i y => c i y • b i)
      (fun i => Expansion.scale (hc i (Set.mem_univ i)) _)
  have he : L d = g := ContinuousMap.ext fun y => b.sum_repr (g y)
  rw [← he]
  exact hm.closure hl (dense_pi (s := s) Set.univ (fun _ _ => scalarDense) d)

lemma Expansion.form (hf : Expansion f) : ∀ᶠ m : ℕ in atTop,
    ∃ a : Fin (m+m+1) → C(X,V), ∀ x w, f (x,w) =
      ((z w)^m)⁻¹ • ∑ i, (z w)^i.val • a i x := by
  induction hf with
  | term k c hc =>
    filter_upwards [eventually_ge_atTop k.natAbs] with m hm
    let j : Fin (m+m+1) := ⟨(k+m).toNat,by omega⟩
    let a : Fin (m+m+1) → C(X,V) := Pi.single j ⟨c,hc⟩
    refine ⟨a,?_⟩
    intro x w
    rw [Finset.sum_eq_single j]
    · simp only [a, Pi.single_eq_same, ContinuousMap.coe_mk, ← mul_smul]
      have h : (z w)^m * (z w)^k = (z w)^j.val := by
        rw [← zpow_natCast, ← zpow_add₀ (nz w), ← zpow_natCast]
        congr 1
        dsimp [j]
        omega
      rw [← h, inv_mul_cancel_left₀ (pow_ne_zero m (nz w))]
    · intro i _ hij
      simp [a,Pi.single_eq_of_ne hij]
    · simp
  | add _ _ h k =>
    filter_upwards [h,k] with m hm km
    obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := km
    refine ⟨a+b,?_⟩
    intro x w
    simp only [ha, hb, Pi.add_apply, ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]

abbrev Op (N : ℕ) := Vec N →L[ℂ] Vec N
variable {N : ℕ} (r : Realization E N)

def compress (x : X) (A : Op N) : Module.End ℂ (E.Fiber x) :=
  (r.p x).comp (A.toLinearMap.comp (r.i x))

def embed (x : X) (a : Module.End ℂ (E.Fiber x)) : Op N :=
  ((r.i x).comp (a.comp (r.p x))).toContinuousLinearMap

lemma compress_embed (x : X) (a : Module.End ℂ (E.Fiber x)) :
    compress r x (embed r x a) = a := by
  apply LinearMap.ext
  intro v
  change r.p x (r.i x (a (r.p x (r.i x v)))) = a v
  rw [r.left,r.left]

def proj (x : X) := embed r x LinearMap.id

lemma projCont : Continuous (proj r) := by
  rw [continuous_clm_apply]
  intro v
  exact r.ci id continuous_id _ (r.cp id continuous_id (fun _ => v) continuous_const)

def matrix (f : LoopIso E) : C(X × Circle,Op N) :=
  ⟨fun y => embed r y.1 (action f y.1 y.2), by
    rw [continuous_clm_apply]
    intro v
    exact r.ci _ continuous_fst _ ((paramGood f _ _ continuous_fst continuous_snd _).mp
      (r.cp _ continuous_fst (fun _ => v) continuous_const))⟩

/-- Extend the compression by the identity on the complementary summand. -/
def stabilize (x : X) (A : Op N) : Op N := proj r x * A * proj r x + (1 - proj r x)

lemma stabApply (x : X) (A : Op N) (v : Vec N) :
    stabilize r x A v = r.i x (compress r x A (r.p x v)) + (v - r.i x (r.p x v)) := rfl

lemma stabInc (x : X) (A : Op N) (v : E.Fiber x) :
    stabilize r x A (r.i x v) = r.i x (compress r x A v) := by
  rw [stabApply,r.left, sub_self, add_zero]

lemma stabRet (x : X) (A : Op N) (v : Vec N) :
    r.p x (stabilize r x A v) = compress r x A (r.p x v) := by
  rw [stabApply,map_add,map_sub,r.left,r.left,sub_self,add_zero]

lemma stabProduct (x : X) (A B : Op N)
    (h : ∀ v, compress r x A (compress r x B v) = v) :
    stabilize r x A * stabilize r x B = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change stabilize r x A (stabilize r x B v) = v
  rw [stabApply, stabRet, h, stabApply, add_sub_cancel_left, add_sub_cancel]

lemma stabUnit (f : LoopIso E) (x : X) (w : Circle) :
    IsUnit (stabilize r x (matrix r f (x,w))) := by
  let a := action f x w
  let b := action (isoSymm f) x w
  change IsUnit (stabilize r x (embed r x a))
  refine ⟨⟨_,stabilize r x (embed r x b),stabProduct r _ _ _ ?_,stabProduct r _ _ _ ?_⟩,rfl⟩
  · intro v
    rw [compress_embed,compress_embed]
    exact f.right _ _
  · intro v
    rw [compress_embed,compress_embed]
    exact f.left _ _


def equiv (x : X) (A : Op N) (h : IsUnit (stabilize r x A)) :
    E.Fiber x ≃ₗ[ℂ] E.Fiber x where
  toLinearMap := compress r x A
  invFun := compress r x (Ring.inverse (stabilize r x A))
  left_inv v := by
    change r.p x (Ring.inverse (stabilize r x A) (r.i x (compress r x A v))) = v
    rw [← stabInc]
    exact (congrArg (fun M : Op N => r.p x (M (r.i x v)))
      (Ring.inverse_mul_cancel _ h)).trans (r.left x v)
  right_inv v := by
    change compress r x A (r.p x (Ring.inverse (stabilize r x A) (r.i x v))) = v
    rw [← stabRet]
    exact (congrArg (fun M : Op N => r.p x (M (r.i x v)))
      (Ring.mul_inverse_cancel _ h)).trans (r.left x v)

variable {T : Type u} [TopologicalSpace T]

lemma compressGood (x : T → X) (A : T → Op N) (hx : Continuous x) (ha : Continuous A)
    (v : ∀ t, E.Fiber (x t)) (hv : Good E x v) :
    Good E x (fun t => compress r (x t) (A t) (v t)) :=
  r.cp x hx _ (ha.clm_apply (r.ci x hx v hv))

lemma stabCont {Y : Type*} [TopologicalSpace Y] (x : Y → X) (A : Y → Op N)
    (hx : Continuous x) (ha : Continuous A) :
    Continuous (fun y => stabilize r (x y) (A y)) :=
  let c := (projCont r).comp hx
  ((c.mul ha).mul c).add (continuous_const.sub c)

lemma equivGood (x : T → X) (A : T → Op N) (hx : Continuous x) (ha : Continuous A)
    (h : ∀ t, IsUnit (stabilize r (x t) (A t))) (v : ∀ t, E.Fiber (x t)) :
    Good E x v ↔ Good E x (fun t => equiv r (x t) (A t) (h t) (v t)) := by
  refine ⟨compressGood r x A hx ha v, fun hv => ?_⟩
  let M := fun t => stabilize r (x t) (A t)
  have hi : Continuous (fun t => Ring.inverse (M t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (NormedRing.inverse_continuousAt (h t).unit).comp
      (f := M) (stabCont r x A hx ha).continuousAt
  have hi' := compressGood r x _ hx hi _ hv
  change Good E x (fun t => (equiv r (x t) (A t) (h t)).symm
    (equiv r (x t) (A t) (h t) (v t))) at hi'
  simpa only [LinearEquiv.symm_apply_apply] using hi'

def compressHom (A : C(X,Op N)) : E.Hom E :=
  ⟨fun x => compress r x (A x),
    compressGood r _ _ (proj_cont E) (A.continuous.comp (proj_cont E)) E.vector (taut E)⟩

lemma compressForm (A : X × Circle → Op N) (h : Expansion A) :
    ∃ m n, ∃ a : Coefficients E n, ∀ x w, compress r x (A (x,w)) = laurent m a x w := by
  obtain ⟨m,hm⟩ := h.form.exists
  obtain ⟨a,ha⟩ := hm
  refine ⟨m,m+m,fun i => compressHom r (a i),?_⟩
  intro x w
  rw [ha]
  apply LinearMap.ext
  intro v
  change r.p x (((z w ^ m)⁻¹ • ∑ i, z w ^ i.val • a i x : Op N) (r.i x v)) =
    (z w ^ m)⁻¹ • polynomial _ x w v
  rw [polyEval]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.map_smul, map_sum]
  rfl

abbrev Fields (X : Type u) [TopologicalSpace X] (N : ℕ) := C(X × Circle,Op N)

/-- Project the closed set of bad parameters along the compact factor. Density
then gives one Laurent approximation valid for every parameter. -/
lemma chooseNear [CompactSpace X] [T2Space X] [CompactSpace T]
    (F : Fields X N) (x : T → X) (hx : Continuous x) (L : Fields X N → T → Op N)
    (hc : Continuous (fun y : Fields X N × T => L y.1 y.2))
    (hu : ∀ t, IsUnit (stabilize r (x t) (L F t))) :
    ∃ A : Fields X N, Expansion ⇑A ∧ ∀ t, IsUnit (stabilize r (x t) (L A t)) := by
  let bad := {y : Fields X N × T | ¬ IsUnit (stabilize r (x y.2) (L y.1 y.2))}
  have closed : IsClosed bad := (Units.isOpen.preimage
    (stabCont r _ _ (hx.comp continuous_snd) hc)).isClosed_compl
  have h : F ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨a,t⟩,ht,rfl⟩
    exact ht (hu t)
  obtain ⟨A,hA,ha⟩ := (dense (X := X) (V := Op N)).exists_mem_open
    (isClosedMap_fst_of_compactSpace bad closed).isOpen_compl ⟨F,h⟩
  exact ⟨A,hA,fun t => Classical.byContradiction fun k => ha ⟨(A,t),k,rfl⟩⟩

abbrev Time (X : Type u) := (X × I) × Circle

def makeLoop (A : Time X → Op N) (ha : Continuous A)
    (hu : ∀ y, IsUnit (stabilize r y.1.1 (A y))) : LoopIso (cyl E) := by
  refine isoOf (fun y => equiv r y.1.1 (A y) (hu y)) ?_
  intro T _ p hp v
  erw [pulled _ _ p hp, pulled _ _ _ hp.fst, pulled _ _ p hp, pulled _ _ _ hp.fst]
  exact equivGood r _ _ hp.fst.fst (ha.comp hp) (fun t => hu (p t)) v

lemma approximate [CompactSpace X] [T2Space X] (f : LoopIso E) :
    ∃ m n, ∃ a : Coefficients E n, PathOf (action f) (laurent m a) false := by
  obtain ⟨N,⟨r⟩⟩ := realization E
  let F := matrix r f
  let p : Time X → X × Circle := fun y => (y.1.1,y.2)
  have hp : Continuous p := continuous_fst.fst.prodMk continuous_snd
  let L : Fields X N → Time X → Op N := fun A y =>
    F (p y) + ((y.1.2.val : ℂ) • (A (p y) - F (p y)))
  have hc : Continuous (fun y : Fields X N × Time X => L y.1 y.2) := by
    have cp := hp.comp (continuous_snd (X := Fields X N))
    have cf := F.continuous.comp cp
    exact cf.add ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd.fst.snd)).smul
        ((continuous_fst.eval cp).sub cf))
  have h (y : Time X) : IsUnit (stabilize r y.1.1 (L F y)) := by
    simp only [L,sub_self,smul_zero,add_zero]
    exact stabUnit r f _ _
  obtain ⟨A,hA,hu⟩ := chooseNear r F _ continuous_fst.fst L hc h
  obtain ⟨m,n,a,hform⟩ := compressForm r A hA
  have ca : Continuous (L A) := hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨m,n,a,makeLoop r (L A) ca hu,?_,?_,by simp⟩
  · intro x w
    change compress r x (L A ((x,0),w)) = action f x w
    have e : L A ((x,0),w) = F (x,w) := by simp [L,p]; exact zero_smul ℂ (A (x,w) - F (x,w))
    rw [e]
    exact compress_embed _ _ _
  · intro x w
    change compress r x (L A ((x,1),w)) = laurent m a x w
    have e : L A ((x,1),w) = A (x,w) := by simp [L,p]
    rw [e,hform]

variable (d : Realization (cyl E) N)

def reset (s : I) (p : X × I) := (p.1,s)
lemma resetCont (s : I) : Continuous (reset (X := X) s) := continuous_fst.prodMk continuous_const

lemma coefficientCont (s : I) (a : E.Hom E) :
    Continuous (fun p : X × I => embed d (reset s p) (a.linear p.1)) := by
  rw [continuous_clm_apply]
  intro v
  apply d.ci _ (resetCont s)
  have h := d.cp _ (resetCont s) (fun _ => v) continuous_const
  erw [pulled _ _ _ (resetCont s)] at h ⊢
  exact hom_cont a _ _ h

lemma weightedSum (x : X) (v : E.Fiber x) (w : Circle) (m : ℕ)
    (a : Fin (n+1) → Module.End ℂ (E.Fiber x)) :
    r.i x (((z w)^m)⁻¹ • ∑ i, (z w)^i.val • a i v) =
    ∑ i, (z w)^((i.val : ℤ)-m) • r.i x (a i v) := by
  rw [Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul, _root_.map_smul, ← mul_smul, zpow_sub₀ (nz _),
    zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]

lemma endExpansion (s : I) (a : Coefficients E n) (m : ℕ) :
    Expansion (fun p : Time X => embed d (reset s p.1) (laurent m a p.1.1 p.2)) := by
  let F := fun (i : Fin (n+1)) (p : Time X) =>
    (z p.2)^((i.val : ℤ)-m) • embed d (reset s p.1) (coef a i p.1.1)
  have hf (i : Fin (n+1)) : Expansion (F i) :=
    Expansion.term _ _ (coefficientCont d s (a i))
  convert Expansion.sum Finset.univ F hf using 1
  funext p
  apply ContinuousLinearMap.ext
  intro v
  let y := reset s p.1
  change d.i y (((z p.2)^m)⁻¹ • polynomial a p.1.1 p.2 (d.p y v)) =
    (∑ i, F i p) v
  erw [polyEval,_root_.sum_apply]
  exact weightedSum d y (d.p y v) p.2 m (fun i => coef a i p.1.1)

def endpoint (s : I) (p : Time X) : Time X := (reset s p.1,p.2)

lemma endpointCont (s : I) : Continuous (endpoint (X := X) s) :=
  ((resetCont s).comp continuous_fst).prodMk continuous_snd

lemma startCorrection (a b c : Op N) :
    a + (1 - ((0 : I).val : ℂ)) • (b-a) + ((0 : I).val : ℂ) • c = b := by
  simp only [show (0 : I).val = 0 from rfl,Complex.ofReal_zero,sub_zero,
    one_smul, add_sub_cancel]
  exact (congrArg (fun v : Op N => b + v) (zero_smul ℂ c)).trans (add_zero b)

lemma endCorrection (a b c : Op N) :
    a + (1 - ((1 : I).val : ℂ)) • c + ((1 : I).val : ℂ) • (b-a) = b := by
  simp only [show (1 : I).val = 1 from rfl,Complex.ofReal_one,sub_self,
    one_smul]
  exact (congrArg (fun v : Op N => a + v + (b-a)) (zero_smul ℂ c)).trans
    (by simp)

set_option maxHeartbeats 900000 in
/-- Correct the approximant by subtracting the affine interpolation of its two
endpoint errors. The correction preserves finite Laurent expansions. -/
lemma relativeApprox [CompactSpace X] [T2Space X] (m n r k : ℕ)
    (a : Coefficients E n) (b : Coefficients E k)
    (path : PathOf (laurent m a) (laurent r b) false) :
    ∃ l j, ∃ c : Coefficients (cyl E) j,
      (∀ x w, laurent l c (x,0) w = laurent m a x w) ∧
      (∀ x w, laurent l c (x,1) w = laurent r b x w) ∧
      ∀ x t w, Function.Bijective (laurent l c (x,t) w) := by
  obtain ⟨h,h0,h1,_⟩ := path
  obtain ⟨N,⟨d⟩⟩ := realization (cyl E)
  let F := matrix d h
  let t : X × I → ℂ := fun p => p.2.val
  have ct : Continuous t := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  let L : Fields (X × I) N → Time X → Op N := fun A y =>
    A y + (1 - t y.1) • (F (endpoint 0 y) - A (endpoint 0 y)) +
      t y.1 • (F (endpoint 1 y) - A (endpoint 1 y))
  have hc : Continuous (fun y : Fields (X × I) N × Time X => L y.1 y.2) := by
    have cp (s : I) : Continuous (fun y : Fields (X × I) N × Time X => endpoint s y.2) :=
      (endpointCont s).comp continuous_snd
    have cd (s : I) : Continuous (fun y : Fields (X × I) N × Time X =>
        F (endpoint s y.2) - y.1 (endpoint s y.2)) :=
      (F.continuous.comp (cp s)).sub (continuous_fst.eval (cp s))
    have c : Continuous (fun y : Fields (X × I) N × Time X => t y.2.1) :=
      ct.comp continuous_snd.fst
    exact ((continuous_fst.eval continuous_snd).add
      ((continuous_const.sub c).smul (cd 0))).add (c.smul (cd 1))
  have hu (y : Time X) : IsUnit (stabilize d y.1 (L F y)) := by
    simp only [L,sub_self,smul_zero,add_zero]
    exact stabUnit d h _ _
  obtain ⟨A,hA,hU⟩ := chooseNear d F _ continuous_fst L hc hu
  have hf0 : Expansion (fun y => F (endpoint 0 y)) := by
    convert endExpansion d 0 a m using 1
    funext y
    exact congrArg (embed d (reset 0 y.1)) (h0 y.1.1 y.2)
  have hf1 : Expansion (fun y => F (endpoint 1 y)) := by
    convert endExpansion d 1 b r using 1
    funext y
    exact congrArg (embed d (reset 1 y.1)) (h1 y.1.1 y.2)
  have he : Expansion (L A) :=
    (hA.add ((hf0.sub (hA.reindex _ (resetCont 0))).weight _ (continuous_const.sub ct))).add
      ((hf1.sub (hA.reindex _ (resetCont 1))).weight t ct)
  obtain ⟨l,j,c,form⟩ := compressForm d _ he
  refine ⟨l,j,c,?_,?_,?_⟩
  · intro x w
    have e : L A ((x,0),w) = F ((x,0),w) :=
      startCorrection (A ((x,0),w)) (F ((x,0),w)) (F ((x,1),w) - A ((x,1),w))
    exact (form (x,0) w).symm.trans ((congrArg (compress d (x,0)) e).trans
      ((compress_embed d (x,0) (action h (x,0) w)).trans (h0 x w)))
  · intro x w
    have e : L A ((x,1),w) = F ((x,1),w) :=
      endCorrection (A ((x,1),w)) (F ((x,1),w)) (F ((x,0),w) - A ((x,0),w))
    exact (form (x,1) w).symm.trans ((congrArg (compress d (x,1)) e).trans
      ((compress_embed d (x,1) (action h (x,1) w)).trans (h1 x w)))
  · intro x s w
    rw [← form]
    exact (equiv d _ _ (hU ((x,s),w))).bijective

end Laurent

theorem approximation : approximationType.{u} := by
  intro X _ _ _ E f
  exact Laurent.approximate f

theorem relative : relativeType.{u} := by
  intro X _ _ _ E m n r k a b path
  exact Laurent.relativeApprox m n r k a b path

end IndexGeometry.TOP05.FamilyLoops
