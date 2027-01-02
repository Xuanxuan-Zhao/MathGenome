import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealClutch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottInverse

noncomputable section
namespace IndexGeometry.TOP05.RealClutch
open RealSpec RealGluingSpec RealGluing RealPencilSpec unitInterval FamilyLoops
open BottSpec (disk boundary z)
open scoped ComplexConjugate OnePoint
universe u
set_option maxHeartbeats 180000
variable {X : Type u} [TopologicalSpace X] {t : Action X} {E F : RealBundle t}
  {D G : RealBundle (prod t)} {f : Maps E}

abbrev circ (t : Action X) : Action (X × Circle) := ⟨fun p => (t.act p.1,p.2⁻¹),(t.cont.comp continuous_fst).prodMk continuous_snd.inv,fun p => Prod.ext (t.square _) (inv_inv _)⟩
abbrev loops (E : RealBundle t) :=
  pull E (show Map (circ t) t from ⟨ContinuousMap.fst,fun _ => rfl⟩)

def asIso (hf : Loop f) : Iso (loops E) (loops E) :=
  isoOfBijective ⟨fun p => f p.1 p.2,fun p => hf.2.1 p.1 p.2,
    fun i j => hf.2.2 i.1 j.1⟩ (fun p => hf.1 p.1 p.2)

lemma isLoop (a : Iso (loops E) (loops E)) :
    Loop (E := E) (fun x w => (a.e (x,w)).toLinearMap) :=
  ⟨fun x w => (a.e (x,w)).bijective,fun x w => a.intertwine (x,w),
    fun i j => a.continuous (i,1) (j,1)⟩

abbrev dproj (t : Action X) (i : Bool) : Map (disks t i) t := ⟨ContinuousMap.fst,fun _ => rfl⟩
abbrev inc (t : Action X) (i : Bool) : Map (disks t i) (prod t) :=
  ⟨⟨fun p => (p.1,p.2.val),continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)⟩,fun _ => rfl⟩

lemma bdReal (i : Bool) (w : Circle) :
    boundary i w⁻¹ = (diskAction i).act (boundary i w) := by
  apply Subtype.ext
  exact congrArg (fun a : ℂ => (a : S)) (Circle.coe_inv_eq_conj w)

def rim (t : Action X) (i : Bool) : Map (circ t) (disks t i) :=
  ⟨⟨fun p => (p.1,boundary i p.2),continuous_fst.prodMk
    ((boundaryContinuous i).comp continuous_snd)⟩,fun p => Prod.ext rfl (bdReal i p.2)⟩

def point (t : Action X) : Map t (prod t) :=
  ⟨⟨fun x => (x,↑(z 1)),continuous_id.prodMk continuous_const⟩,
    fun _ => Prod.ext rfl (congrArg (fun a : ℂ => (a : S)) (map_one conj).symm)⟩

def bar (b : Ball) : Ball := ⟨conj b.val, by
  simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_conj] using b.property⟩

lemma barMap (i : Bool) (b : Ball) :
    diskHomeo i (bar b) = (diskAction i).act (diskHomeo i b) := by
  apply Subtype.ext
  change param i (bar b) = balancedSphere.action.act (param i b)
  cases i
  · rfl
  change reciprocal (conj b.val) = balancedSphere.action.act (reciprocal b.val)
  by_cases h : b.val = 0
  · simp [h,reciprocal]; rfl
  simp only [reciprocal, map_eq_zero, ite_eq_right h]
  change _ = ((conj b.val⁻¹ : ℂ) : S)
  rw [map_inv₀]

lemma barInv (i : Bool) (p : disk i) :
    (diskHomeo i).symm ((diskAction i).act p) = bar ((diskHomeo i).symm p) := by
  apply (diskHomeo i).injective
  rw [barMap,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

lemma equivContract (i : Bool) (p : disk i) (a : I) :
    contractDisk i ((diskAction i).act p) a = (diskAction i).act (contractDisk i p a) := by
  unfold contractDisk
  rw [← barMap]
  apply congrArg (diskHomeo i)
  apply Subtype.ext
  have h := barInv i (boundary i 1)
  rw [← bdReal,inv_one] at h
  dsimp only
  rw [barInv]
  simp only [bar,vsub_eq_sub,vadd_eq_add,AffineMap.lineMap_apply, map_add,map_sub,Complex.real_smul,
    map_mul,Complex.conj_ofReal]
  exact congrArg (fun b : Ball => (a.val : ℂ) * (conj ((diskHomeo i).symm p).val - b.val) + b.val) h


open Descent
lemma frameExists [CompactSpace X] [T2Space X] (D : RealBundle (prod t)) (i : Bool) :
    Nonempty (Frame (pull D (point t)) D i) := by
  let : CompactSpace (disk i) := (diskHomeo i).compactSpace
  have hc : Continuous (fun p : (X × disk i) × I => (p.1.2,p.2)) := continuous_fst.snd.prodMk continuous_snd
  have hd := (contractContinuous i).comp hc
  let H : Map (cylinder (disks t i)) (prod t) :=
    ⟨⟨fun p => (p.1.1,(contractDisk i p.1.2 p.2).val),
      continuous_fst.fst.prodMk (continuous_subtype_val.comp hd)⟩,
      fun p => Prod.ext rfl (congrArg Subtype.val (equivContract i p.1.2 p.2))⟩
  obtain ⟨a⟩ := homotopyCore _ (pull D H)
  obtain ⟨l,_⟩ := rebase D H (endMap _ 0) (point t) (dproj t i)
    (fun p => congrArg (fun b : disk i => (p.1,b.val)) (diskStart i p.2))
  have h : compose H (endMap _ 1) = inc t i := by
    have ext {u v : Map (disks t i) (prod t)} (e : u.f = v.f) : u = v := by
      cases u; cases v; congr
    exact ext (ContinuousMap.ext fun p =>
      congrArg (fun b : disk i => (p.1,b.val)) (diskEnd i p.2))
  have b := pullComp D H (endMap _ 1)
  rw [h] at b
  exact ⟨isoTrans (isoSymm l) (isoTrans a b)⟩

abbrev equator (t : Action X) : Map (circ t) (prod t) := compose (inc t false) (rim t false)
def restrictFrame {i : Bool} (l : Frame E D i) :
    Iso (loops E) (pull D (equator t)) :=
  isoTrans (isoSymm (pullComp E (dproj t i) (rim t i)))
    (isoTrans (pullIso l (rim t i)) (pullComp D (inc t i) (rim t i)))

/-- Match the two disk frames at 1 by changing the first frame over the whole disk. -/
lemma presentation [CompactSpace X] [T2Space X] (D : RealBundle (prod t)) :
    ∃ E : RealBundle t, ∃ f : Maps E, Loop f ∧ Normal f ∧ Clutch f D := by
  obtain ⟨l⟩ := frameExists D false
  obtain ⟨r⟩ := frameExists D true
  let E := pull D (point t)
  let a := isoTrans (restrictFrame r) (isoSymm (restrictFrame l))
  let b : Iso E E := isoOfBijective (E := E) (F := E) {
    m := fun x => (a.e (x,1)).toLinearMap
    real := by
      intro x v
      have h := a.intertwine (x,1) v
      change a.e (t.act x,(1 : Circle)⁻¹) (E.lift x v) = E.lift x (a.e (x,1) v) at h
      rw [inv_one] at h
      exact h
    cont := fun i j v => (a.continuous (i,1) (j,1) v).comp
      (show Continuous (fun x : X => (x,(1 : Circle))) from continuous_id.prodMk continuous_const).continuousOn (fun _ h => h) }
    (fun x => (a.e (x,1)).bijective)
  let L : Frame E D false := isoTrans (pullIso (show Iso E E from b) (dproj t false)) l
  let c := isoTrans (restrictFrame r) (isoSymm (restrictFrame L))
  refine ⟨E,_,isLoop c,?_,L,r,?_⟩
  · intro x v
    apply (L.e (x,boundary false 1)).injective
    exact ((L.e (x,boundary false 1)).apply_symm_apply (r.e (x,boundary true 1) v)).trans
      ((l.e (x,boundary false 1)).apply_symm_apply (r.e (x,boundary true 1) v)).symm
  · intro x w v
    exact ((L.e (x,boundary false w)).apply_symm_apply (r.e (x,boundary true w) v)).symm


open FamilyLoops.Clutch (phase phaseCont phase_z diskDomain)
open Classical Filter Topology
local notation "Dom" => BottSpec.domain
local notation "σ" => balancedSphere.action.act

lemma phaseBar (p : S) : phase (σ p) = (phase p)⁻¹ := by
  have h : BottSpec.affine (σ p) = conj (BottSpec.affine p) := by
    cases p using OnePoint.rec with
    | infty => exact (map_zero conj).symm
    | coe => rfl
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj]
  unfold phase
  by_cases e : BottSpec.affine p = 0
  · simp [h,e]
  simp [h,e]

lemma domainBar (i : Bool) {p : S} (hp : p ∈ Dom i) : σ p ∈ Dom i := by
  cases i
  · intro h
    exact hp (balancedSphere.action.square.injective (show σ p = σ ∞ from h))
  · intro h
    apply hp
    apply balancedSphere.action.square.injective
    exact Eq.trans h (congrArg (fun a : ℂ => (a : S)) (map_zero conj).symm)

variable (hf : Loop f)

def leg (hf : Loop f) (i : Bool) (p : X × S) : E.F p.1 ≃ₗ[ℂ] E.F p.1 :=
  if i then (asIso hf).e (p.1,phase p.2) else LinearEquiv.refl _ _

lemma legReal (i : Bool) (p : X × S) (v : E.F p.1) :
    leg hf i ((prod t).act p) (E.lift p.1 v) = E.lift p.1 (leg hf i p v) := by
  cases i
  · rfl
  change f _ (phase (σ p.2)) _ = _
  rw [phaseBar]
  exact hf.2.1 _ _ _

lemma transition (i j : Bool) (a b : X) (v : E.F a) (p : X × S)
    (ha : p.1 ∈ E.U a) (hb : p.1 ∈ E.U b) (hi : p.2 ∈ Dom i) (hj : p.2 ∈ Dom j) :
    ContinuousAt (fun q : X × S => E.get b q.1
      ((leg hf j q).symm (leg hf i q (E.put a q.1 v)))) p := by
  have c := ((E.changeChart a b v).continuousAt
    (((E.isOpen a).inter (E.isOpen b)).mem_nhds ⟨ha,hb⟩)).comp
      (continuous_fst.continuousAt (x := p))
  have aux (l : p.2 ∈ Dom false) (r : p.2 ∈ Dom true) (e : Iso (loops E) (loops E)) :=
    (regIso e (p.1,phase p.2) (a,1) (b,1) ha hb v).comp (f := fun q : X × S => (q.1,phase q.2)) (x := p)
      ((continuous_fst.continuousAt (x := p)).prodMk
        ((phaseCont p.2 l r).comp continuous_snd.continuousAt))
  cases i <;> cases j
  · exact c
  · exact aux hi hj (isoSymm (asIso hf))
  · exact aux hj hi (asIso hf)
  · simp only [LinearEquiv.symm_apply_apply]
    exact c


def side (p : S) := BottSpec.lineCore.indexAt p
lemma sideMem (p : S) : p ∈ Dom (side p) := BottSpec.lineCore.mem_baseSet_at p

/-- Keep the base fibers and twist the infinity chart by the radial extension.
Only transitions between distinct charts require continuity of the phase. -/
def glued (hf : Loop f) : RealBundle (prod t) where
  F p := E.F p.1
  U a := Prod.fst ⁻¹' E.U a.1 ∩ Prod.snd ⁻¹' Dom (side a.2)
  isOpen a := ((E.isOpen _).preimage continuous_fst).inter
    ((BottSpec.lineCore.isOpen_baseSet _).preimage continuous_snd)
  mem a := ⟨E.mem _,sideMem _⟩
  put a p := (leg hf (side a.2) p).toLinearMap.comp (E.put a.1 p.1)
  get a p := (E.get a.1 p.1).comp (leg hf (side a.2) p).symm.toLinearMap
  left a p h v := by simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,E.left _ _ h.1 v]
  right a p h v := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [E.right _ _ h.1,LinearEquiv.apply_symm_apply]
  changeChart a b v p h :=
    (transition hf _ _ _ _ v p h.1.1 h.2.1 h.1.2 h.2.2).continuousWithinAt
  lift p := E.lift p.1
  square p := E.square p.1
  continuous a b v p h := by
    let k := t.act p.1
    have hc := ((E.continuous a.1 k v).continuousAt
      (((E.isOpen _).inter ((E.isOpen k).preimage t.cont)).mem_nhds
        ⟨h.1.1,E.mem k⟩)).comp (continuous_fst.continuousAt (x := p))
    let A := (prod t).act
    apply ContinuousAt.continuousWithinAt
    apply (evalAt (D := E.F k) (H := E.F b.1)
      (fun q => (E.get b.1 (A q).1).comp ((leg hf (side b.2) (A q)).symm.toLinearMap.comp
        ((leg hf (side a.2) (A q)).toLinearMap.comp (E.put k (A q).1))))
      (fun w => (transition hf (side a.2) (side b.2) k b.1 w (A p) (E.mem k)
        h.2.1 (domainBar _ h.1.2) h.2.2).comp (prod t).cont.continuousAt) hc).congr
    filter_upwards [((E.isOpen k).preimage (t.cont.comp continuous_fst)).mem_nhds
      (show t.act p.1 ∈ E.U k from E.mem k)] with q hq
    change E.get _ _ ((leg hf _ (A q)).symm (leg hf _ (A q)
      (E.put k (t.act q.1) (E.get k (t.act q.1) (E.lift q.1 (E.put a.1 q.1 v)))))) = _
    change t.act q.1 ∈ E.U k at hq
    rw [E.right k (t.act q.1) hq]
    unfold A
    rw [legReal]
    rfl


def glueFrame (hf : Loop f) (i : Bool) : Frame E (glued hf) i :=
  isoOfBijective (E := pull E (dproj t i)) (F := pull (glued hf) (inc t i))
    { m := fun p => (leg hf i (p.1,p.2.val)).toLinearMap
      real := fun p => legReal hf i (p.1,p.2.val)
      cont := by
        intro a b v p h
        exact ((transition hf i (side b.2.val) a.1 b.1 v (p.1,p.2.val)
          h.1 h.2.1 (diskDomain i _ p.2.property) h.2.2).comp (f := (inc t i).f) (x := p)
          (inc t i).f.continuous.continuousAt).continuousWithinAt }
    (fun p => (leg hf i (p.1,p.2.val)).bijective)

lemma glue (hf : Loop f) : ∃ D, Clutch f D := by
  refine ⟨glued hf,glueFrame hf false,glueFrame hf true,?_⟩
  intro x w v
  change f x (phase (↑(z w))) v = f x w v
  rw [phase_z]

def locus (t : Action X) (i : Bool) : Locus (prod t) :=
  ⟨Prod.snd ⁻¹' disk i,(diskClosed i).preimage continuous_snd,
   fun p h => ((diskAction i).act ⟨p.2,h⟩).property⟩

/-- Test continuity on both closed disks in arbitrary ambient charts. -/
lemma paste (m : ∀ p, D.F p ≃ₗ[ℂ] G.F p)
    (e : ∀ i, Iso (pull D (inc t i)) (pull G (inc t i)))
    (he : ∀ i (p : X × disk i), m (p.1,p.2.val) = (e i).e p) :
    Nonempty (Iso D G) := by
  have agree (i : Bool) (p : (locus t i).set) :
      m p.val = (e i).e (p.val.1,⟨p.val.2,p.property⟩) :=
    he i (p.val.1,⟨p.val.2,p.property⟩)
  refine ⟨isoOfBijective (E := D) (F := G)
    ⟨fun p => (m p).toLinearMap,?_,?_⟩ (fun p => (m p).bijective)⟩
  · intro p v
    obtain ⟨i,hi⟩ : ∃ i, p.2 ∈ disk i := (diskCover p.2).elim
      (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    change m _ _ = G.lift _ (m _ _)
    rw [agree i ⟨p,hi⟩,agree i ⟨_,(locus t i).inv p hi⟩]
    exact (e i).intertwine (p.1,⟨p.2,hi⟩) v
  · intro a b v
    rw [continuousOn_iff_continuous_domRestrict]
    apply (byDisks (fun p : ↥(D.U a ∩ G.U b) => p.val.2) continuous_subtype_val.snd _).mpr
    intro i
    let k : Map (subAction (locus t i)) (disks t i) :=
      ⟨⟨fun p => (p.val.1,⟨p.val.2,p.property⟩),
        continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)⟩,fun _ => rfl⟩
    let l : Iso (pull D (inclusion (locus t i))) (pull G (inclusion (locus t i))) :=
      pullIso (e i) k
    let j : {p : ↥(D.U a ∩ G.U b) // p.val.2 ∈ disk i} → (locus t i).set :=
      fun p => ⟨p.val.val,p.property⟩
    have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((iso_cont_sub l a b v).comp_continuous cj (fun p => p.val.property)).congr
    intro p
    exact congrArg (fun L : D.F p.val.val ≃ₗ[ℂ] G.F p.val.val =>
      G.get b p.val.val (L (D.put a p.val.val v))) (agree i (j p)).symm

lemma same (d : Clutch f D) (g : Clutch f G) : Nonempty (Iso D G) := by
  obtain ⟨a,b,h⟩ := d
  obtain ⟨c,d,k⟩ := g
  let e : ∀ i, Iso (pull D (inc t i)) (pull G (inc t i)) :=
    fun i => Bool.rec (motive := fun i => Iso (pull D (inc t i)) (pull G (inc t i)))
      (isoTrans (isoSymm a) c) (isoTrans (isoSymm b) d) i
  have eq (x : X) (w : Circle) :
      (e true).e (x,boundary true w) = (e false).e (x,boundary false w) := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨v,rfl⟩ := (b.e (x,boundary true w)).surjective v
    change d.e (x,boundary true w) ((b.e (x,boundary true w)).symm (b.e (x,boundary true w) v)) =
      c.e (x,boundary false w) ((a.e (x,boundary false w)).symm (b.e (x,boundary true w) v))
    rw [LinearEquiv.symm_apply_apply]
    refine (k x w v).trans (congrArg (c.e (x,boundary false w)) ?_)
    exact ((a.e (x,boundary false w)).symm_apply_apply _).symm.trans
      (congrArg (a.e (x,boundary false w)).symm (h x w v).symm)
  let m : ∀ p, D.F p ≃ₗ[ℂ] G.F p := fun p =>
    if hp : p.2 ∈ disk false then (e false).e (p.1,⟨p.2,hp⟩)
    else (e true).e (p.1,⟨p.2,(diskCover _).resolve_left hp⟩)
  apply paste m e
  rintro i ⟨x,p,hp⟩
  cases i
  · exact dite_eq_left hp
  by_cases h0 : p ∈ disk false
  · obtain ⟨w,rfl⟩ := onSeam p h0 hp
    exact (dite_eq_left h0).trans (eq x w).symm
  exact dite_eq_right h0

abbrev sliceMap (t : Action X) (a : I) : Map (prod t) (prod (cylinder t)) :=
  ⟨⟨fun p => ((p.1,a),p.2),(continuous_fst.prodMk continuous_const).prodMk continuous_snd⟩,
    fun _ => rfl⟩

def sliceFrame {B : RealBundle (prod (cylinder t))} {i : Bool}
    (l : Frame (cylE E) B i) (a : I) : Frame E (pull B (sliceMap t a)) i :=
  pullIso l (show Map (disks t i) (disks (cylinder t) i) from
    ⟨⟨fun p => ((p.1,a),p.2),(continuous_fst.prodMk continuous_const).prodMk continuous_snd⟩,
      fun _ => rfl⟩)

/-- Glue the cylinder family, identify its ends by the common transition maps,
and apply Real homotopy invariance. -/
lemma forward [CompactSpace X] [T2Space X] {g : Maps F}
    (d : Clutch f D) (k : Clutch g G) (e : Iso E F)
    (h : PathOf f (fun x w => (e.e x).symm.conj (g x w)) false) : Nonempty (Iso D G) := by
  obtain ⟨u,hu,h0,h1,_⟩ := h
  obtain ⟨B,l,r,s⟩ := glue hu
  have left : Clutch f (pull B (sliceMap t 0)) := by
    refine ⟨sliceFrame l 0,sliceFrame r 0,fun x w v => ?_⟩
    exact (s (x,0) w v).trans (congrArg (l.e ((x,0),boundary false w))
      (LinearMap.congr_fun (h0 x w) v))
  let q : Maps E := fun x w => (e.e x).symm.conj (g x w)
  have right : Clutch q (pull B (sliceMap t 1)) := by
    refine ⟨sliceFrame l 1,sliceFrame r 1,fun x w v => ?_⟩
    exact (s (x,1) w v).trans (congrArg (l.e ((x,1),boundary false w))
      (LinearMap.congr_fun (h1 x w) v))
  have kg : Clutch q G := by
    obtain ⟨c,b,hb⟩ := k
    refine ⟨isoTrans (pullIso e (dproj t false)) c,isoTrans (pullIso e (dproj t true)) b,?_⟩
    intro x w v
    exact (hb x w (e.e x v)).trans (congrArg (c.e (x,boundary false w))
      ((e.e x).apply_symm_apply _).symm)
  let H : Map (cylinder (prod t)) (prod (cylinder t)) :=
    ⟨⟨fun p => ((p.1.1,p.2),p.1.2),(continuous_fst.fst.prodMk continuous_snd).prodMk
      continuous_fst.snd⟩,fun _ => rfl⟩
  obtain ⟨m⟩ := homotopyCore _ (pull B H)
  obtain ⟨a⟩ := same d left
  obtain ⟨b⟩ := same right kg
  exact ⟨isoTrans a (isoTrans m b)⟩


abbrev Compare (E F : RealBundle t) (i : Bool) :=
  Iso (pull E (dproj t i)) (pull F (dproj t i))

def comparison {i : Bool} (a : Frame E D i) (c : Frame F G i) (k : Iso D G) :
    Compare E F i := isoTrans a (isoTrans (pullIso k (inc t i)) (isoSymm c))

def along {Y : Type u} [TopologicalSpace Y] {s : Action Y} {i : Bool}
    (a : Compare E F i) (p : Map s (disks t i)) :
    Iso (pull E (compose (dproj t i) p)) (pull F (compose (dproj t i) p)) :=
  isoTrans (isoSymm (pullComp E (dproj t i) p))
    (isoTrans (pullIso a p) (pullComp F (dproj t i) p))

def atOne {i : Bool} (a : Compare E F i) : Iso E F :=
  let p : Map t (disks t i) :=
    ⟨⟨fun x => (x,boundary i 1),continuous_id.prodMk continuous_const⟩,
      fun _ => Prod.ext rfl (show boundary i 1 = (diskAction i).act (boundary i 1) by
        rw [← bdReal,inv_one])⟩
  let e := along a p
  ⟨e.e,e.intertwine,e.continuous,e.inverse⟩

def sweep (t : Action X) (i : Bool) : Map (circ (cylinder t)) (disks t i) := by
  have hc : Continuous (fun p : (X × I) × Circle => (p.1.2,p.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have hd := (sweepContinuous i).comp hc
  refine ⟨⟨fun p => (p.1.1,sweepBoundary i p.1.2 p.2),
     continuous_fst.fst.prodMk hd⟩,?_⟩
  intro p
  refine Prod.ext rfl ?_
  change contractDisk i (boundary i p.2⁻¹) (unitInterval.symm p.1.2) =
    (diskAction i).act (contractDisk i (boundary i p.2) (unitInterval.symm p.1.2))
  rw [bdReal,equivContract]

def sweepIso {i : Bool} (a : Compare E F i) : Iso (loops (cylE E)) (loops (cylE F)) :=
  let e := along a (sweep t i)
  ⟨e.e,e.intertwine,e.continuous,e.inverse⟩

def constIso {g : Maps F} (hg : Loop g) : Iso (loops (cylE F)) (loops (cylE F)) :=
  pullIso (asIso hg) (show Map (circ (cylinder t)) (circ t) from
    ⟨⟨fun p => (p.1.1,p.2),continuous_fst.fst.prodMk continuous_snd⟩,fun _ => rfl⟩)

/-- Contract both frame comparisons to their common value over 1. -/
lemma backward {g : Maps F} (hg : Loop g) (d : Clutch f D) (z' : Clutch g G)
    (nf : Normal f) (ng : Normal g) (k : Iso D G) :
    ∃ e : Iso E F, PathOf f (fun x w => (e.e x).symm.conj (g x w)) true := by
  obtain ⟨l,r,h⟩ := d
  obtain ⟨c,d,s⟩ := z'
  let a := comparison l c k
  let b := comparison r d k
  have seam (x : X) (w : Circle) (v : E.F x) :
      g x w (b.e (x,boundary true w) v) = a.e (x,boundary false w) (f x w v) := by
    apply (c.e (x,boundary false w)).injective
    refine (s x w (b.e (x,boundary true w) v)).symm.trans ?_
    change d.e (x,boundary true w) ((d.e (x,boundary true w)).symm (k.e (x,↑(z w)) (r.e (x,boundary true w) v))) =
      c.e (x,boundary false w) ((c.e (x,boundary false w)).symm (k.e (x,↑(z w)) (l.e (x,boundary false w) (f x w v))))
    exact ((d.e (x,boundary true w)).apply_symm_apply _).trans
      ((congrArg (k.e (x,↑(z w))) (h x w v)).trans
        ((c.e (x,boundary false w)).apply_symm_apply _).symm)
  have base (x : X) (v : E.F x) :
      b.e (x,boundary true 1) v = a.e (x,boundary false 1) v := by
    have h := seam x 1 v
    erw [ng x _,nf x v] at h
    exact h
  let path := isoTrans (sweepIso b) (isoTrans (constIso hg) (isoSymm (sweepIso a)))
  have formula (x : X) (u : I) (w : Circle) (v : E.F x) :
      path.e ((x,u),w) v =
      (a.e (x,sweepBoundary false u w)).symm (g x w (b.e (x,sweepBoundary true u w) v)) := rfl
  have atParams (x : X) (u : I) (w : Circle) (v : E.F x) (p : disk false) (q : disk true)
      (hp : sweepBoundary false u w = p) (hq : sweepBoundary true u w = q) :
      path.e ((x,u),w) v = (a.e (x,p)).symm (g x w (b.e (x,q) v)) := by
    subst p q
    exact formula x u w v
  refine ⟨atOne a,_,isLoop path,?_,?_,?_⟩
  · intro x w
    apply LinearMap.ext
    intro v
    change path.e ((x,0),w) v = f x w v
    refine (atParams x 0 w v (boundary false w) (boundary true w) ?_ ?_).trans ?_
    · unfold sweepBoundary; rw [unitInterval.symm_zero,diskEnd]
    · unfold sweepBoundary; rw [unitInterval.symm_zero,diskEnd]
    exact (congrArg (a.e (x,boundary false w)).symm (seam x w v)).trans
      ((a.e (x,boundary false w)).symm_apply_apply _)
  · intro x w
    apply LinearMap.ext
    intro v
    change path.e ((x,1),w) v = _
    refine (atParams x 1 w v (boundary false 1) (boundary true 1) ?_ ?_).trans ?_
    · unfold sweepBoundary; rw [unitInterval.symm_one,diskStart]
    · unfold sweepBoundary; rw [unitInterval.symm_one,diskStart]
    exact congrArg (fun y : F.F x => (a.e (x,boundary false 1)).symm (g x w y)) (base x v)
  · rintro _ ⟨x,u⟩ v
    change path.e ((x,u),1) v = v
    refine (atParams x u 1 v (boundary false 1) (boundary true 1)
      (fixedDisk false (unitInterval.symm u)) (fixedDisk true (unitInterval.symm u))).trans ?_
    exact (congrArg (a.e (x,boundary false 1)).symm
      ((ng x _).trans (base x v))).trans ((a.e (x,boundary false 1)).symm_apply_apply _)

theorem classification : RealPencilSpec.classificationType.{u} := by
  intro X _ _ _ t
  refine ⟨fun _ _ h => glue h,presentation,?_⟩
  intro E F f g D G _ hg d k
  exact ⟨fun ⟨e,h⟩ => forward d k e h,fun nf ng ⟨e⟩ => backward hg d k nf ng e⟩

end IndexGeometry.TOP05.RealClutch




