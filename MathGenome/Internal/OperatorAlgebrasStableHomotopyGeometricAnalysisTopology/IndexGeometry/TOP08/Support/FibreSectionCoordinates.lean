import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionProduct

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open JointGeometry.Spectra.Specs
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
open FibreSectionModel.Layer DiskModel
universe u
set_option maxHeartbeats 1800000
namespace DiskCoordinates
variable {X U V Y : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O}

def contractDisk (n : ℕ) :
    (ContinuousMap.id (disk.{u} n)).Homotopy (.const _ (ULift.up (LocalSpec.centre n))) := by
  letI : ContractibleSpace ↥(Disk n) := Metric.contractibleSpace_closedBall zero_le_one
  letI : ContractibleSpace (disk.{u} n) :=
    (Homeomorph.ulift : ULift.{u} ↥(Disk n) ≃ₜ ↥(Disk n)).contractibleSpace
  exact Classical.choice (by
    obtain ⟨x,hx⟩ := id_nullhomotopic (disk.{u} n)
    exact hx.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)))

def standard : Charts.{u} :=
  ⟨contractDisk,DiskModel.split,split_rim,inner,outer,fun _ => rfl,fun _ _ => rfl⟩

lemma sphereWord (D : DiskModel.Pointed.{u}) (n : ℕ) (x : disk.{u} n) (z : D.total) :
    (sphere D n).pair (x,z) = atWord D n (standard.word n x) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun y => (stage D n).latitude ((DiskModel.split n x).2,y))
      (ih (DiskModel.split n x).1)

lemma readWord {D : DiskModel.Pointed.{u}} {S : Sectioned X} [LocallyCompactSpace X]
    (T : Triv S D) (m : ℕ) (w : Word m) (z : S.total) :
    (T.iterate m).read (atWord S m w z) = atWord D m w (T.read z) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun y => (stage D m).latitude (w.1,y)) (ih w.2)

lemma reduceWord {D : DiskModel.Pointed.{u}} {S : Sectioned X}
    (R : Reduced S D) (m : ℕ) (w : Word m) (z : S.total) :
    (R.iterate m).π (atWord S m w z) = atWord D m w (R.π z) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun y => (stage D m).latitude (w.1,y)) (ih w.2)

section Reading
variable (p : C(U,X)) (x : X) (n : ℕ)
open TOP05.Cofiber

def coneReader : Reader p x n := by
  let a : C(disk.{u} n,(F p x).total) := .const _ (tip (atPoint p x) PUnit.unit)
  let b : C(disk.{u} n,(F p x).total) := .const _ (base (F p x))
  let h : C(I × pullTotal p (show C(disk.{u} n,X) from .const _ x), (F p x).total) :=
    ⟨fun z => line (atPoint p x) z.1 ⟨z.2.val.2,z.2.property.symm⟩,
      (coneCylinder _).continuous.comp (continuous_fst.prodMk
        (continuous_inl.comp (continuous_snd.subtype_val.snd.subtype_mk _)))⟩
  refine ⟨⟨Quot.lift (Sum.elim (Sum.elim a b) h) ?_,
    continuous_quot_lift _ ((a.continuous.sumElim b.continuous).sumElim h.continuous)⟩,
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  intro _ _ e
  cases e with
  | bottom y => exact coneCylinder_zero (plusMap (atPoint p x)) (.inl ⟨y.val.2,y.property.symm⟩)
  | top y => exact coneCylinder_one (plusMap (atPoint p x)) (.inl ⟨y.val.2,y.property.symm⟩)

/-- Extend the centre and all radial segments simultaneously over the disk. -/
def coneWriter : C(disk.{u} n × (F p x).total,(fibreCone (fixed p x n)).total) := by
  let r := fixed p x n
  let c : C((I × fibre p x) × disk.{u} n,(fibreCone r).total) :=
    ⟨fun z => radius r (z.1.1,⟨(z.2,z.1.2.val),z.1.2.property.symm⟩),
      (radius r).continuous.comp (continuous_fst.fst.prodMk
        ((continuous_snd.prodMk continuous_fst.snd.subtype_val).subtype_mk _))⟩
  let w := out (atPoint p x) (fibreCone r).sec (.const _ (centre r)) c.curry
    (fun y => ContinuousMap.ext fun d => radiusZero r ⟨(d,y.val),y.property.symm⟩)
    (fun y => ContinuousMap.ext fun d => radiusOne r ⟨(d,y.val),y.property.symm⟩)
  let v : C(space (atPoint p x),C(disk.{u} n,(fibreCone r).total)) := w.hom
  exact ⟨fun z => v z.2 z.1, continuous_eval.comp
    ((v.continuous.comp continuous_snd).prodMk continuous_fst)⟩

def coneTriv : Triv (fibreCone (fixed p x n)) (F p x) where
  read := (coneReader p x n).read
  write := coneWriter p x n
  sec := (coneReader p x n).axis
  proj d := gen (atPoint p x) (P := fun z =>
    (fibreCone (fixed p x n)).proj (coneWriter p x n (d,z)) = d)
    rfl (fun _ => rfl) (fun _ _ => rfl)
  rw' d := gen (atPoint p x) (P := fun z =>
    (coneReader p x n).read (coneWriter p x n (d,z)) = z)
    rfl (fun _ => rfl) (fun _ _ => rfl)
  wr z := by
    induction z using Quot.ind with
    | _ z => rcases z with (y|y)|⟨t,y⟩ <;> rfl
end Reading

def withUnit {D : DiskModel.Pointed.{u}} {S : Sectioned X} (T : Triv S D) :
    Triv (tensor S unitParam) D := by
  let h : C(unitParam.{u} × S.total,D.total) :=
    ⟨fun z => Sum.elim (fun _ => T.read z.2) (fun _ => base D) z.1,
      ((continuous_sumElim.mpr ⟨T.read.continuous.comp continuous_snd,continuous_const⟩).comp
        Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨_|_,_⟩ <;> rfl)⟩
  let r : C((tensor S unitParam).total,D.total) :=
    ⟨Quot.lift (Sum.elim (fun _ => base D) h) (by
      intro _ _ e
      cases e with
      | base => rfl
      | sec w y => cases w with
        | inl => exact T.sec y
        | inr => rfl),
      continuous_quot_lift _ (continuous_const.sumElim h.continuous)⟩
  let i : C(S.total,(tensor S unitParam).total) :=
    ⟨fun z => pair S unitParam (.inl PUnit.unit,z),
      (pair S unitParam).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hi (y) : i (T.write (y,base D)) = (tensor S unitParam).sec y :=
    (congrArg i (T.axis y)).trans (tensorSec unitParam S _ y)
  refine ⟨r,i.comp T.write,fun _ => rfl,T.proj,T.rw',?_⟩
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with y|⟨(_|_),z⟩
    · exact hi y
    · exact congrArg i (T.wr z)
    · exact (hi _).trans (tensorBase unitParam S z).symm

section Reduction
variable {n : ℕ} {S : Sectioned (disk.{u} n)} {D : DiskModel.Pointed.{u}} (T : Triv S D)

def rimPoint : C(part S (rim n),rim.{u} n) :=
  ⟨fun z => ⟨S.proj z.val,z.property⟩,
    (S.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩

def writeRim : C(rim.{u} n × D.total,part S (rim n)) :=
  ⟨fun z => ⟨T.write (z.1.val,z.2),(T.proj _ _).symm ▸ z.1.property⟩,
    (T.write.continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd)).subtype_mk _⟩

lemma outerEnd (x : rim.{u} n) : outer 1 x = x.val := by
  apply vec_inj
  change ((1+(1:ℝ))/2) • vec x.val = vec x.val
  norm_num

def collapseMap : C((obj S (rim n)).total,(stage D n).total) := by
  let M := sphere D n
  let a := M.pair.comp (((DiskModel.glue n).comp
    (⟨Sum.inl,continuous_inl⟩ : C(disk.{u} n,Raw.{u} n))).comp S.proj |>.prodMk T.read)
  let r := rimPoint (S := S)
  let b : C(I × part S (rim n),(stage D n).total) :=
    ⟨fun z => M.pair (outer z.1 (r z.2),T.read z.2.val),
      M.pair.continuous.comp (((DiskModel.glue n).continuous.comp (continuous_inr.comp
        (continuous_fst.prodMk (r.continuous.comp continuous_snd)))).prodMk
          (T.read.continuous.comp continuous_snd.subtype_val))⟩
  refine ⟨Quot.lift (Sum.elim a b) ?_,
    continuous_quot_lift _ (a.continuous.sumElim b.continuous)⟩
  have ax (x) : a (S.sec x) = base (stage D n) := by
    change M.pair (inner (S.proj (S.sec x)),T.read (S.sec x)) = _
    rw [T.sec,M.right]
  intro _ _ e
  cases e with
  | bottom z =>
    apply congrArg (fun y => M.pair (y,T.read z.val))
    apply vec_inj
    change ((1+(0:ℝ))/2) • vec (S.proj z.val) = (1/2:ℝ) • vec (S.proj z.val)
    rw [add_zero]
  | top z =>
    exact (M.left (outer 1 (r z)) (by rw [outerEnd]; exact (r z).property) _).trans
      (ax _).symm
  | axis t x =>
    exact (congrArg (fun y => M.pair (outer t (r (axisPoint S _ x)),y)) (T.sec x.val)).trans
      ((M.right _).trans (ax _).symm)

lemma collapseBase (z) :
    collapseMap T (ii S (rim n) z) = (sphere D n).pair (inner (S.proj z),T.read z) := rfl

lemma collapseEdge (t) (z : part S (rim n)) :
    collapseMap T (cc S (rim n) t z) =
      (sphere D n).pair (outer t (rimPoint (S := S) z),T.read z.val) := rfl

lemma collapseWrite (x : disk.{u} n) y :
    collapseMap T (ii S (rim n) (T.write (x,y))) = (sphere D n).pair (inner x,y) := by
  rw [collapseBase,T.proj,T.rw']

lemma collapseRim (t) (x : rim.{u} n) y :
    collapseMap T (cc S (rim n) t (writeRim T (x,y))) = (sphere D n).pair (outer t x,y) := by
  rw [collapseEdge,show rimPoint (S := S) (writeRim T (x,y)) = x from Subtype.ext (T.proj x.val y)]
  exact congrArg (fun v => (sphere D n).pair (outer t x,v)) (T.rw' x.val y)

lemma relativeGenerators {P : (obj S (rim n)).total → Prop}
    (h : ∀ x y, P (ii S (rim n) (T.write (x,y))))
    (j : ∀ t x y, P (cc S (rim n) t (writeRim T (x,y)))) : ∀ z, P z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|⟨t,z⟩
    · change P (ii S (rim n) z)
      simpa only [T.wr] using h (S.proj z) (T.read z)
    · have e : writeRim T (rimPoint (S := S) z,T.read z.val) = z := Subtype.ext (T.wr z.val)
      exact e ▸ j t (rimPoint (S := S) z) (T.read z.val)

/-- The quotient property holds with the given trivialization on every
generator, including the whole collar of each boundary fibre. -/
def relativeReduction : Reduced (obj S (rim n)) (stage D n) where
  π := collapseMap T
  sec x := by
    change collapseMap T (ii S (rim n) (S.sec x)) = _
    rw [collapseBase,T.sec,Smash.right]
  cover z := by
    rcases (sphere D n).cover z with e|⟨s,y,e⟩
    · exact .inl e
    obtain ⟨w,rfl⟩ := glue_onto n s
    cases w with
    | inl x => exact .inr ⟨_,e.trans (collapseWrite T x y).symm⟩
    | inr w => exact .inr ⟨_,e.trans (collapseRim T w.1 w.2 y).symm⟩
  extend := by
    intro W _ w f hf
    let a := (f.comp (includeBase S (rim n)).map).comp T.write
    let b : C(I × rim.{u} n × D.total,W) :=
      ⟨fun z => f (cc S (rim n) z.1 (writeRim T z.2)),
       f.continuous.comp ((cylinder S (rim n)).continuous.comp
         (continuous_fst.prodMk ((writeRim T).continuous.comp continuous_snd)))⟩
    obtain ⟨g,hi,ho⟩ := DiskModel.join a b
      (fun x y => congrArg f (cc0 S (rim n) (writeRim T (x,y))))
    have left (s) (hs : s ∈ rim n) y : g (s,y) = w := by
      let x : rim.{u} n := ⟨s,hs⟩
      have e := ho 1 x y
      rw [outerEnd] at e
      exact e.trans ((congrArg f (cc1 S _ (writeRim T (x,y)))).trans (hf _))
    have right (s) : g (s,base D) = w := by
      obtain ⟨z,rfl⟩ := glue_onto n s
      rcases z with x|⟨t,x⟩
      · exact (hi x _).trans ((congrArg (fun z => f (ii S (rim n) z)) (T.axis x)).trans (hf x))
      · have e : writeRim T (x,base D) = axisPoint S (rim n) x := Subtype.ext (T.axis x.val)
        exact (ho t x _).trans ((congrArg (fun z => f (cc S (rim n) t z)) e).trans
          ((congrArg f (cca S _ t x)).trans (hf x.val)))
    obtain ⟨v,hv,eq⟩ := (sphere D n).extend w g left right
    refine ⟨v,hv,relativeGenerators T ?_ ?_⟩
    · intro x y
      rw [collapseWrite,eq]
      exact hi x y
    · intro t x y
      rw [collapseRim,eq]
      exact ho t x y
end Reduction

def desuspend (O : Operations.{u}) (L : Cancellation O)
    (p : C(U,X)) (q : C(V,X)) (x : X) (k l n : ℕ) (b : ℤ) :
    Desuspension standard O L p q x k l n b := by
  let S := (withUnit (coneTriv p x n)).iterate l
  let R := relativeReduction S
  let J := (coneTriv q x n).iterate k
  let R' := R.iterate (neg n b)
  let J' := J.iterate (pos n b)
  refine {
    left := coneReader p x n
    right := coneReader q x n
    src := S.read
    src_pair := fun w z => readWord (withUnit (coneTriv p x n)) l w
      (pair _ unitParam (.inl PUnit.unit,z))
    collapse := R.π
    piece := fun z => (collapseBase S z).trans (sphereWord _ _ _ _)
    edge := fun t z => (collapseEdge S t z).trans (sphereWord _ _ _ _)
    adj := Adj.additive R' J' O
    action := ?_
    hD := ?_
    hE := ?_ }
  · intro m f
    let g := Adj.lift (R'.iterate m) (J'.iterate m) f
    refine ⟨g,(J'.iterate m).read,rfl,?_,?_⟩
    · intro u v w z
      rw [readWord,readWord,readWord]
      rfl
    · intro u v z
      unfold g
      rw [Adj.formula,reduceWord,reduceWord]
  · unfold suspended neg pos
    simp only [stages]
    congr 1
    omega
  · unfold pos
    simp only [stages]
    congr 1
    omega

open FibreStableCone

/-- Keep the actual lifted map as the forward half of the cone equivalence. -/
lemma liftedEquivalence (p : C(U,X)) (hp : Fibration p) {f g : C(Y,X)}
    (K : f.Homotopy g) :
    ∃ (a : Maps (fibreCone (cp p f)) (fibreCone (cp p g)))
      (c : Maps (fibreCone (cp p g)) (fibreCone (cp p f))),
      Lifted p K a ∧ Track (FibreStableCone.comp c a) (ident _) ∧ Track (FibreStableCone.comp a c) (ident _) := by
  obtain ⟨s,t,hs,ht,hh,h₁,h₂⟩ := FibreSectionModel.transport p hp K
  have u (z) : cp p g (s.total z) = cp p f z := (s.comm z).trans (by rw [hs]; rfl)
  have v (z) : cp p f (t.total z) = cp p g z := (t.comm z).trans (by rw [ht]; rfl)
  exact ⟨coneMap s.total u,coneMap t.total v,⟨s,hs,hh,fun _ => rfl,fun _ _ => rfl⟩,
    coneInverse s.total u t.total v h₁,coneInverse t.total v s.total u h₂⟩

theorem diskActionExists [CWStructure X] (O : Operations.{u}) (P : Precomposition O)
    (L : Cancellation O) (p : C(U,X)) (q : C(V,X)) (hp : Fibration p) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :
    Nonempty (DiskAction standard O P L p q k l b n i) := by
  let K : (chart n i).Homotopy (.const _ (point n i)) :=
    (ContinuousMap.Homotopy.refl (chart n i)).comp (standard.contraction n)
  obtain ⟨a,c,ha,hac,hca⟩ := liftedEquivalence p hp K.symm
  obtain ⟨d,e,hd,hde,hed⟩ := liftedEquivalence q hq K
  let j := O.liftMap (tensorMap unitParam a) l
  let r := O.liftMap (tensorMap unitParam c) l
  let A := rim.{u} n
  let m := neg n b
  let v := pos n b
  let D := stage (obj (chartDom p l n i) A) m
  let H := stage (bare (cp q (chart n i)) k) v
  let F := stage (domain p (point n i) n l) m
  let path := pathEquiv O (ThomLocalComparison.pullFib hq (chart n i)) k (n-b) D
  let src := preEquiv O P H (O.liftMap (relMap A j) m) (O.liftMap (relMap A r) m)
    (liftInverse O _ _ (relInverse A j r
      (liftInverse O _ _ (tensorInverse unitParam a c hac) l)) m)
    (liftInverse O _ _ (relInverse A r j
      (liftInverse O _ _ (tensorInverse unitParam c a hca) l)) m)
  let tgt := postEquiv O F (O.liftMap (O.liftMap d k) v) (O.liftMap (O.liftMap e k) v)
    (liftInverse O _ _ (liftInverse O _ _ hde k) v)
    (liftInverse O _ _ (liftInverse O _ _ hed k) v)
  refine ⟨{
    K := K
    K_eq := fun _ _ => rfl
    a := a
    d := d
    ha := ha
    hd := hd
    insert := j
    insert_eq := fun w t z => liftWord O (tensorMap unitParam a) l w (pair _ unitParam (t,z))
    rel := relMap A j
    rel_base := fun _ => rfl
    rel_edge := fun _ _ => rfl
    pathsIn := path
    paths_eq := fun _ => rfl
    trivialize := path.symm.trans (src.trans tgt)
    transport_eq := fun z => congrArg (src.trans tgt) (path.symm_apply_apply z)
    reduction := desuspend O L p q (point n i) k l n b }⟩

end DiskCoordinates

open DiskCoordinates

theorem prove_coordinates : coordinatesExist.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M hM
  obtain ⟨G⟩ := prove_product O P L p q k l hp hq op oq ω B hB b T M hM
  let A := fun n i => (diskActionExists O P L p q hp.1 hq.1 k l b n i).some
  let e := fun n (i : CellAt X n) =>
    (A n i).shift.trans ((M.atSite (point n i)).trans (M.frame (point n i)))
  refine ⟨⟨G,standard,A,fun n => (G.product n).trans (AddEquiv.piCongrRight (e n)),
    fun _ _ _ => rfl,?_⟩⟩
  intro n z i
  exact congrFun ((G.product n).apply_symm_apply ((AddEquiv.piCongrRight (e n)).symm z)) i

end IndexGeometry.TOP08.CellPages.SectionIncidence
