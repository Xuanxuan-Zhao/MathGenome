import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_Omega
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionPositiveFace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibrePositiveModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionProduct

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative DiskCoordinates
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X U V : TopCat.{u}} [CWStructure X]

section Orientation
open P202Specs.RelativeSingularChains P202Specs.CellularChains P202Specs.CellularDegrees
open P202Specs.GoodPairQuotient
open P202.Homology.CellularDegrees.AttachingCalculation
open P202.Homology.CellularDegrees.ConnectingBridge (referenceDiskConnectingIso)

private lemma integerUnit (a : ℤ ≃ₗ[ℤ] ℤ) : ∃ e : ℤˣ, ∀ x, a x = e.val * x := by
  have h (x : ℤ) : a x = a 1 * x := by
    simpa only [smul_eq_mul, mul_one, one_mul, mul_comm x] using a.map_smul x (1 : ℤ)
  have h' : a 1 * a.symm 1 = 1 := (h _).symm.trans (a.apply_symm_apply _)
  exact ⟨⟨_,_,h', (mul_comm _ _).trans h'⟩,h⟩

variable (ω : ∀ n, DiskOrientation.{u} n)
  (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
  (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))

include hB in
theorem uniformIncidence (n : ℕ) (hn : 0 < n) (base : (referenceDiskPair.{u} n).sub)
    (S : (referenceDiskPair.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : quotientSpace (referenceDiskPair.{u} n) ≃ₜ liftedSphere.{u} n)
    (s : ℤ ≃ₗ[ℤ] P202Specs.SingularChains.homology ℤ ℤ (liftedSphere.{u} n) (n : ℤ)) :
    ∃ e : ℤˣ, ∀ i : CellAt X n, ∃ q : skeletalPair X n ⟶ quotientPair (referenceDiskPair.{u} n),
      SelectedCellCollapse X n i.val base q ∧
      ∀ j : CellAt X (n+1),
        P202Specs.Degree.degree n (chartAttachingMap X n S T q j.val) =
          (e : ℤ) * (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i := by
  obtain ⟨gs,gt,hs,ht,h⟩ := positiveIncidence ω B hB n hn base S T s
  let a := sourceChartOrientation ℤ ℤ n hn S s
  let d := targetChartOrientation ℤ ℤ n hn base T s
  have ha (j) : gs j = a := by
    apply LinearEquiv.ext
    intro m
    apply (referenceDiskConnectingIso ℤ ℤ n hn).toLinearEquiv.injective
    apply ((P202Specs.SingularChains.homologyFunctor ℤ ℤ (n : ℤ)).mapIso
      (TopCat.isoOfHomeo S)).toLinearEquiv.injective
    exact (hs j m).trans ((sourceChartOrientation_compatible ℤ ℤ n hn S s) m).symm
  have hd (i) : gt i = d := by
    apply LinearEquiv.ext
    intro m
    apply (diskQuotientRelativeIso ℤ ℤ n base).toLinearEquiv.injective
    exact (ht i m).trans ((targetChartOrientation_compatible ℤ ℤ n hn base T s) m).symm
  obtain ⟨u,hu⟩ := integerUnit ((ω (n+1)).trans a.symm)
  obtain ⟨v,hv⟩ := integerUnit (d.trans (ω n).symm)
  refine ⟨(v*u)⁻¹, fun i => ?_⟩
  obtain ⟨q,hq,hj⟩ := h i
  refine ⟨q,hq,fun j => ?_⟩
  have eq := congrArg (ω n).symm (hj j)
  rw [LinearEquiv.symm_apply_apply, ha, hd] at eq
  simp only [LinearEquiv.trans_apply] at hu hv
  rw [eq, hv, hu, mul_one, smul_eq_mul]
  generalize P202Specs.Degree.degree _ _ = m
  calc
    m = ((↑(v*u)⁻¹ : ℤ) * ↑(v*u)) * m := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = _ := by rw [Units.val_mul]; ring

end Orientation

section Collapse
open P202Specs.RelativeSingularChains P202Specs.CellularChains P202Specs.CellularDegrees
open P202Specs.GoodPairQuotient

def rimChart (n : ℕ) : rim.{u} n ≃ₜ (referenceDiskPair.{u} n).sub where
  toFun x := ⟨x.val,(DiskModel.rim_iff n x.val).mp x.property⟩
  invFun x := ⟨x.val,(DiskModel.rim_iff n x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable {n : ℕ} (q : skeletalPair X n ⟶ quotientPair (referenceDiskPair.{u} n))
  (j : CellAt X (n+1))

def attachingCollapse : C(rim.{u} (n+1), quotientSpace (referenceDiskPair.{u} n)) :=
  q.map.hom.comp ((attachingBoundary X n j.val).hom.comp ⟨rimChart (n+1),(rimChart (n+1)).continuous⟩)

lemma attachingCollapse_on (i : CellAt X n) (base : (referenceDiskPair.{u} n).sub)
    (hq : SelectedCellCollapse X n i.val base q)
    (x : rim.{u} (n+1)) (k : CellAt X n) (y : disk.{u} n)
    (hy : chart (n+1) j x.val = chart n k y) :
    attachingCollapse q j x = if k = i then quotientProjection (referenceDiskPair.{u} n) y
      else quotientProjection (referenceDiskPair.{u} n) base.val := by
  have e : attachingBoundary X n j.val (rimChart (n+1) x) =
      (characteristicPairMap n k.val).map y := Subtype.ext hy
  simpa only [Subtype.val_inj] using! (congrArg q.map e).trans (hq.2.1 k.val y)

lemma attachingCollapse_off (i : CellAt X n) (base : (referenceDiskPair.{u} n).sub)
    (hq : SelectedCellCollapse X n i.val base q)
    (x : rim.{u} (n+1)) (hx : chart (n+1) j x.val ∉ openCell X n i.val) :
    attachingCollapse q j x = quotientProjection (referenceDiskPair.{u} n) base.val :=
  hq.2.2 _ hx

lemma chartCollapse_apply
    (S : (referenceDiskPair.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : quotientSpace (referenceDiskPair.{u} n) ≃ₜ liftedSphere.{u} n)
    (x : rim.{u} (n+1)) :
    chartAttachingMap X n S T q j.val (S (rimChart (n+1) x)).down =
      (T (attachingCollapse q j x)).down := by
  change (T (q.map (attachingBoundary X n j.val (S.symm (S (rimChart (n+1) x)))))).down = _
  rw [S.symm_apply_apply]
  rfl


lemma degree_zero_of_miss (i : CellAt X n) (base : (referenceDiskPair.{u} n).sub)
    (hq : SelectedCellCollapse X n i.val base q)
    (S : (referenceDiskPair.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : quotientSpace (referenceDiskPair.{u} n) ≃ₜ liftedSphere.{u} n)
    (h : ∀ x : rim.{u} (n+1), chart (n+1) j x.val ∉ openCell X n i.val) :
    P202Specs.Degree.degree n (chartAttachingMap X n S T q j.val) = 0 := by
  let p := (T (quotientProjection (referenceDiskPair.{u} n) base.val)).down
  suffices chartAttachingMap X n S T q j.val = P202Specs.Degree.constantMap n p by
    rw [this]
    exact P202.Degree.constant n p
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  let x := (rimChart (n+1)).symm (S.symm (ULift.up z))
  have e := chartCollapse_apply q j S T x
  rw [attachingCollapse_off q j i base hq x (h x)] at e
  dsimp only [x] at e
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at e
  exact e

def toCellCentre (C : Charts.{u}) (i : CellAt X n) (x : disk.{u} n) :
    Path (chart n i x) (point n i) where
  toFun t := chart n i (C.contraction n (t,x))
  continuous_toFun := (chart n i).continuous.comp
    ((C.contraction n).continuous.comp (continuous_id.prodMk continuous_const))
  source' := congrArg (chart n i) ((C.contraction n).map_zero_left x)
  target' := congrArg (chart n i) ((C.contraction n).map_one_left x)

lemma degree_support (C : Charts.{u}) (i : CellAt X n) (base : (referenceDiskPair.{u} n).sub)
    (hq : SelectedCellCollapse X n i.val base q)
    (S : (referenceDiskPair.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : quotientSpace (referenceDiskPair.{u} n) ≃ₜ liftedSphere.{u} n)
    (h : P202Specs.Degree.degree n (chartAttachingMap X n S T q j.val) ≠ 0) :
    Joined (point n i) (point (n+1) j) := by
  have hit : ∃ x : rim.{u} (n+1), chart (n+1) j x.val ∈ openCell X n i.val := by
    by_contra! miss
    exact h (degree_zero_of_miss q j i base hq S T miss)
  obtain ⟨x,y,hy⟩ := hit
  have e : chart n i (ULift.up (interiorInclusion n y)) = chart (n+1) j x.val := hy
  have a : Joined (point n i) (chart n i (ULift.up (interiorInclusion n y))) :=
    ⟨(toCellCentre C i _).symm⟩
  rw [e] at a
  exact a.trans ⟨toCellCentre C j x.val⟩

end Collapse

section Local
variable {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

def localValue (n : ℕ) (i : CellAt X n) :
    localRow O p q k l b n →+ mapsAt O p q k l b (point n i) :=
  ((G.diskAction n i).shift.toAddMonoidHom.comp (G.data.rawDisk n i).toAddMonoidHom).comp
    ((Pi.evalAddMonoidHom _ i).comp
      ((G.data.raw n).toAddMonoidHom.comp (G.data.changeTarget n).toAddMonoidHom))

lemma localValue_row (n : ℕ) (i : CellAt X n) (x : coIndex T.C b n) :
    localValue G n i (G.data.row n x) =
      (G.diskAction n i).shift (G.data.product n x i) := by
  rw [G.data.restriction]
  rfl

lemma localValue_single (n : ℕ) (i : CellAt X n) (z : M.constant) (r : CellAt X n) :
    localValue G n r (G.data.row n ((G.a n).symm (Pi.single i z))) =
      if r = i then (M.atSite (point n r)).symm ((M.frame (point n r)).symm z) else 0 := by
  rw [localValue_row, G.inverse, AddEquiv.apply_symm_apply]
  by_cases h : r = i
  · subst r
    simp
  · simp [h]

lemma localValue_face (n : ℕ) (j : CellAt X (n+1)) (x : coIndex T.C b n) :
    G.a (n+1) (coFirst T.C b n x) j =
      M.frame (point (n+1) j) (M.atSite (point (n+1) j)
        (localValue G (n+1) j (rowD G.data.comparisons b n (G.data.row n x)))) := by
  rw [← G.data.face_eq,localValue_row,G.eval]

lemma rawTrivialization (n : ℕ) (i : CellAt X n) (x : localRow O p q k l b n) :
    let A := G.diskAction n i
    let y := G.data.raw n (G.data.changeTarget n x) i
    let u := SectionDegree.pull O P
      (stage (bare (ThomFamily.pull q (chart n i)) k) (pos n b))
      (O.liftMap (G.data.relativeSource n i) (neg n b)) y
    A.trivialize (G.data.rawDisk n i y) =
      FibreStableCone.post O (stage (domain p (point n i) n l) (neg n b))
        (O.liftMap (O.liftMap A.d k) (pos n b))
        (SectionDegree.pull O P (stage (bare (cp q (chart n i)) k) (pos n b))
          (O.liftMap A.rel (neg n b)) u) := by
  intro A y u
  rw [G.data.rawDisk_eq]
  exact (congrArg A.trivialize (A.paths_eq u).symm).trans (A.transport_eq u)

lemma localValue_transport (tr : mapTransport O P p q k l b M)
    (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1))
    (γ : Path (point n i) (point (n+1) j))
    (v : Square (atPoint p (point (n+1) j)) (atPoint p (point n i)))
    (w : Square (atPoint q (point n i)) (atPoint q (point (n+1) j)))
    (hv : Along p γ.symm v) (hw : Along q γ w) (z : M.constant) (m : ℤ) :
    let x := G.data.row n ((G.a n).symm (Pi.single i z))
    M.frame (point (n+1) j) (M.atSite (point (n+1) j)
      (m • (show mapsAt O p q k l b (point (n+1) j) from FibreStableCone.post O _ (O.liftMap (ptMap w.map) (k+(-b).toNat))
        (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) (localValue G n i x))))) = m • z := by
  intro x
  rw [map_zsmul, map_zsmul, frameAlong M tr γ v w hv hw]
  dsimp only [x]
  rw [localValue_single, ite_eq_left rfl, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Local

namespace Latitude
open FibreStableCone
variable {D E : Sectioned X} {A : Set X}

private def foldTime (s t : I) : I :=
  clip ((1-(s:ℝ)) * min (2*(t:ℝ)) (2-2*(t:ℝ)))

private lemma folded (s t : I) (ht : FibreStableCone.edge t) : foldTime s t = 0 := by
  unfold foldTime
  rcases ht with rfl|rfl <;> norm_num [clip_zero]

private lemma fold_left (t : I) (h : (t:ℝ) ≤ 1/2) :
    foldTime 0 t = clip (2*t) := by
  unfold foldTime
  rw [min_eq_left (by linarith)]
  simp

private lemma fold_right (t : I) (h : ¬ (t:ℝ) ≤ 1/2) :
    foldTime 0 t = unitInterval.symm (clip (2*t-1)) := by
  let a : I := ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩
  let b : I := ⟨2-2*(t:ℝ),by constructor <;> linarith [t.property.2]⟩
  unfold foldTime
  rw [min_eq_right (by linarith)]
  simp only [show ((0:I):ℝ) = 0 from rfl,sub_zero,one_mul]
  change clip b = unitInterval.symm (clip a)
  rw [clip_val,clip_val]
  apply Subtype.ext
  change 2-2*(t:ℝ) = 1-(2*(t:ℝ)-1)
  ring

omit [CWStructure X] in
private lemma undoFold (f g : MapRel D.suspend E A)
    (hg : ∀ t z, g.map (D.latitude (t,z)) = f.map (D.latitude (foldTime 0 t,z))) :
    Track g (nil _ _ _) := by
  let w : C(I × I × D.total,E.total) :=
    ⟨fun z => f.map (D.latitude (foldTime z.1 z.2.1,z.2.2)),by
      apply f.map.continuous.comp
      apply D.latitude.continuous.comp
      refine Continuous.prodMk ?_ continuous_snd.snd
      unfold foldTime clip
      exact (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)⟩
  let H := liftLat D E w (by
    intro s t z ht
    change f.map (D.latitude (foldTime s t,z)) = _
    rw [folded s t ht,lat0,f.based]) (fun s t x => curve_axis f x _)
  refine ⟨H,?_,?_,?_,fun _ _ => rfl,?_⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,y⟩
      · exact (g.based x).symm
      · exact (hg t y).symm
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,y⟩
      · rfl
      · change f.map (D.latitude (foldTime 1 t,y)) = E.sec (D.proj y)
        rw [show foldTime 1 t = 0 by simp [foldTime,clip_zero],lat0,f.based]
  · intro s z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,y⟩
      · exact E.law x
      · exact f.over (D.latitude (foldTime s t,y))
  · intro s z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,y⟩
      · exact fun _ => rfl
      · exact f.vanishes (D.latitude (foldTime s t,y))

omit [CWStructure X] in
theorem reverse_outer (O : Operations.{u}) (n : ℕ)
    (f : MapRel (stage D (n+2)) (stage E (n+2)) A) :
    letI := O.group D E A
    cls (D := D) (E := E) (n+2) (reverse (D := stage D (n+1)) f) =
      -cls (D := D) (E := E) (n+2) f := by
  let := O.group D E A
  symm
  apply neg_eq_of_add_eq_zero_right
  obtain ⟨g,hg,h⟩ := (O.law D E A).2 n f (reverse (D := stage D (n+1)) f)
  refine hg.trans (Eq.trans ?_ ((O.law D E A).1 (n+2) (nil _ _ _) (fun _ => rfl)))
  apply Quot.sound
  apply Move.track
  apply undoFold (D := stage D (n+1)) f g
  intro t z
  refine (h t z).trans ?_
  split
  · rename_i ht
    rw [fold_left t ht]
    rfl
  · rename_i ht
    rw [fold_right t ht]
    rfl


open FibreSectionModel.Layer (lat_ind trJoin)
def reflection (D : Sectioned X) : Maps D.suspend D.suspend :=
  reverse (ident D.suspend)

omit [CWStructure X] in
private lemma rotationOver (D : Sectioned X) (s : I) (z : D.suspend.suspend.total) :
    D.suspend.suspend.proj (rotation D (s,z)) = D.suspend.suspend.proj z := by
  revert z
  exact lat_ind D.suspend (fun _ => rfl) (fun _ =>
    lat_ind D (fun _ => rfl) (fun _ _ => rfl))

omit [CWStructure X] in
private lemma rotationZero (D : Sectioned X) (z : D.suspend.suspend.total) :
    rotation D (0,z) = z := by
  revert z
  refine lat_ind D.suspend (fun _ => rfl) (fun s => lat_ind D
    (fun x => (axis D.suspend s x).symm) ?_)
  intro t y
  change square D (fromCenter (rx 0 s t)) (fromCenter (ry 0 s t)) y = _
  rw [(rot0 s t).1,(rot0 s t).2]
  rfl

omit [CWStructure X] in
private lemma rotationOne (D : Sectioned X) (s t : I) (z : D.total) :
    rotation D (1,square D s t z) = square D (unitInterval.symm t) s z := by
  change square D (fromCenter (rx 1 s t)) (fromCenter (ry 1 s t)) z = _
  rw [(rot1 s t).1,(rot1 s t).2]

omit [CWStructure X] in
lemma slide {f : Maps D.suspend.suspend D.suspend.suspend}
    (h : Raises (reflection D) f) : Track f (reflection D.suspend) := by
  let a : C(I × D.suspend.suspend.total,D.suspend.suspend.total) :=
    (rotation D).comp (ContinuousMap.fst.prodMk (f.map.comp ContinuousMap.snd))
  let H := (rotation D).comp (ContinuousMap.fst.prodMk a)
  refine ⟨H,fun z => (rotationZero D _).trans (rotationZero D _),?_,?_,?_,
    fun _ _ e => e.elim⟩
  · refine lat_ind D.suspend ?_ (fun s => lat_ind D ?_ ?_)
    · intro x
      change rotation D (1,rotation D (1,f.map (D.suspend.suspend.sec x))) = _
      rw [f.based,(reflection D.suspend).based]
      rfl
    · intro x
      unfold FibreSectionModel.Layer.lat
      rw [axis]
      change rotation D (1,rotation D (1,f.map (D.suspend.suspend.sec x))) = _
      rw [f.based,(reflection D.suspend).based]
      rfl
    · intro t z
      change rotation D (1,rotation D (1,f.map (D.suspend.latitude (s,D.latitude (t,z))))) = _
      rw [h]
      change rotation D (1,rotation D (1,square D s (unitInterval.symm t) z)) = _
      rw [rotationOne,rotationOne,unitInterval.symm_symm]
      rfl
  · intro s z
    exact (rotationOver D s _).trans ((rotationOver D s _).trans (f.over z))
  · intro s x
    change rotation D (s,rotation D (s,f.map (D.suspend.suspend.sec x))) = _
    rw [f.based]
    rfl

omit [CWStructure X] in
theorem slideStage (O : Operations.{u}) (D : Sectioned X) (m : ℕ) :
    Track (O.liftMap (reflection D) (m+1)) (reflection (stage D.suspend m)) := by
  induction m with
  | zero =>
    have h := O.step (reflection D) 0
    rw [O.start] at h
    exact slide h
  | succ m ih =>
    exact trJoin (track_up ih (O.step _ _) (up_lat (reflection (stage D.suspend m))))
      (slide (up_lat (reflection (stage D.suspend m))))

omit [CWStructure X] in
theorem pull_reflection (O : Operations.{u}) (P : Precomposition O)
    (x : ab O D.suspend E) :
    SectionDegree.pull O P E (reflection D) x = -x := by
  change Stable D.suspend E ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    let f : Maps (stage D.suspend (m+2)) (stage E (m+2)) := up (up a)
    have e : cls (D := D.suspend) (E := E) m a =
        cls (D := D.suspend) (E := E) (m+2) f :=
      (Quot.sound (Move.raise (n := m) (up_lat a))).trans
        (Quot.sound (Move.raise (n := m+1) (up_lat (up a))))
    change SectionDegree.pull O P E (reflection D) (cls (D := D.suspend) (E := E) m a) =
      -(show ab O D.suspend E from cls (D := D.suspend) (E := E) m a)
    erw [e]
    obtain ⟨g,hg,g'⟩ := P.formula E (reflection D) (m+2) f
    refine hg.trans (Eq.trans ?_ (reverse_outer O (D := D.suspend) (E := E) m f))
    obtain ⟨H,h₀,h₁,ho,hs,_⟩ := slideStage O D (m+1)
    apply Quot.sound
    apply Move.track
    refine ⟨f.map.comp H,fun z => (congrArg f.map (h₀ z)).trans (g' z).symm,?_,
      fun s z => (f.over _).trans (ho s z),
      fun s z => (congrArg f.map (hs s z)).trans (f.based z),fun _ _ h => h.elim⟩
    intro z
    refine (congrArg f.map (h₁ z)).trans ?_
    revert z
    refine lat_ind (stage D.suspend (m+1)) ?_ (fun _ _ => rfl)
    intro y
    exact (f.based y).trans ((reverse (D := stage D.suspend (m+1)) f).based y).symm
end Latitude

section Forward
open FibreSectionModel.Layer
variable {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {D E : Sectioned X} {A B C : Set X} {h : A ⊆ B} {g : B ⊆ C} {r : ℤ}
  (s : Comparison O P L D E h r) (t : Comparison O P L D E g (r+1))

omit [CWStructure X] in
theorem forwardFace (x : degree O (localObj D h) E r) (m : ℕ)
    (f : Maps (stage (stage (localObj D h) (-(r+1)).toNat).suspend m)
      (stage (stage E (r+1).toNat) m))
    (hf : align O L (localObj D h) E _ _ _ _ (indices r) x =
      cls (D := (stage (localObj D h) (-(r+1)).toNat).suspend)
          (E := stage E (r+1).toNat) m f) :
    ∃ y : Maps (stage (stage (localObj D g) (-(r+1)).toNat) m)
        (stage (stage E (r+1).toNat) m),
      -(facePull s t x) = cls (D := stage (localObj D g) (-(r+1)).toNat)
          (E := stage E (r+1).toNat) m y ∧
      (∀ v w z, y.map (atWord _ m v (atWord _ (-(r+1)).toNat w (piece D g z))) =
        (stage (stage E (r+1).toNat) m).sec (D.proj z.val)) ∧
      ∀ v w u z, y.map (atWord _ m v (atWord _ (-(r+1)).toNat w (edge D g (u,z)))) =
        f.map (atWord _ m v ((stage (localObj D h) (-(r+1)).toNat).latitude
          (u,atWord _ _ w (piece D h z)))) := by
  let a := stage (localObj D h) (-(r+1)).toNat
  let b := stage E (r+1).toNat
  obtain ⟨k,hk,ek⟩ := P.formula b (Latitude.reflection a) m f
  have e : align O L (localObj D h) E _ _ _ _ (indices r) (-x) =
      cls (D := a.suspend) (E := b) m k := by
    rw [map_neg,← Latitude.pull_reflection O P]
    exact (congrArg (SectionDegree.pull O P b (Latitude.reflection a)) hf).trans hk
  obtain ⟨y,hy,yp,ye⟩ := faceRepresentative s t (-x) m k e
  refine ⟨y,(map_neg _ _).symm.trans hy,yp,?_⟩
  intro v w u z
  refine (ye v w u z).trans ((ek _).trans ?_)
  rw [liftWord]
  change f.map (atWord _ m v (a.latitude (unitInterval.symm (unitInterval.symm u),
    atWord _ _ w (piece D h z)))) = _
  rw [unitInterval.symm_symm]

end Forward

namespace StableAction
open FibreStableCone
variable {D E : Sectioned X} (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

def classOf (f : Maps D E) : ab O D E := cls (D := D) (E := E) 0 f

omit [CWStructure X] in
lemma drop_up (f : Maps D E) :
    L.drop D E ∅ (classOf O (up f)) = classOf O f := by
  unfold classOf
  rw [L.formula]
  exact (Quot.sound (Move.raise (n := 0) (up_lat f))).symm

include L in
omit [CWStructure X] in
lemma scaled_up (f : Maps D D) (d : ℤ)
    (hf : classOf O f = d • classOf O (ident D)) :
    classOf O (up f) = d • classOf O (ident D.suspend) := by
  let e : ab O D.suspend D.suspend ≃+ ab O D D := L.drop D D ∅
  apply e.injective
  rw [map_zsmul,show ident D.suspend = up (ident D) from
    extLat (fun t z => (up_lat (ident D) t z).symm)]
  exact (drop_up O L f).trans (hf.trans (congrArg (fun z : ab O D D => d • z)
    (drop_up O L (ident D)).symm))

omit [CWStructure X] in
private lemma scaleZero (f : Maps D D) (d : ℤ)
    (hf : classOf O f = d • classOf O (ident D)) (a : Maps D E) :
    classOf O (comp a f) = d • classOf O a := by
  let e : ab O D D →+ ab O D E := post O D a
  have h (g : Maps D D) : e (classOf O g) = classOf O (comp a g) := by
    exact (post_cls O a (F := D) 0 g).trans (by rw [O.start]; rfl)
  rw [← h,hf,map_zsmul,h]
  rfl

omit [CWStructure X] in
private lemma undoRename {F G : Sectioned X} (a : D = F) (b : E = G) (f : Maps F G) :
    renameMap a b (renameMap a.symm b.symm f) = f := by cases a; cases b; rfl

include L in
omit [CWStructure X] in
lemma scaleStage (f : Maps D D) (d : ℤ)
    (hf : classOf O f = d • classOf O (ident D)) (m : ℕ)
    (a : Maps (stage D m) (stage E m)) :
    (show ab O D E from cls (D := D) (E := E) m (comp a (O.liftMap f m))) =
      d • (show ab O D E from cls (D := D) (E := E) m a) := by
  induction m generalizing D E with
  | zero =>
    rw [O.start]
    exact scaleZero O f d hf a
  | succ m ih =>
    let a' := renameMap (tail_eq D m).symm (tail_eq E m).symm a
    let e : ab O D.suspend E.suspend ≃+ ab O D E := L.drop D E ∅
    have h := congrArg e (ih (up f) (scaled_up O L f d hf) a')
    rw [map_zsmul] at h
    have he (g : Maps (stage D.suspend m) (stage E.suspend m)) :
        e (cls (D := D.suspend) (E := E.suspend) m g) =
          cls (D := D) (E := E) (m+1) (renameMap (tail_eq D m) (tail_eq E m) g) :=
      L.formula D E ∅ m g
    rw [he,he,rename_comp (tail_eq D m) (tail_eq D m) (tail_eq E m),tail_lift,
        show renameMap (tail_eq D m) (tail_eq E m) a' = a from undoRename _ _ _] at h
    exact h

include L in
omit [CWStructure X] in
theorem pull_scalar (f : Maps D D) (d : ℤ)
    (hf : classOf O f = d • classOf O (ident D)) (x : ab O D E) :
    SectionDegree.pull O P E f x = d • x := by
  change Stable D E ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    obtain ⟨g,hg,he⟩ := P.formula E f m a
    have eg : g = comp a (O.liftMap f m) := extMap he
    subst g
    exact hg.trans (scaleStage O L f d hf m a)

end StableAction

namespace CubeDegree
open JointGeometry.Spectra.Specs JointGeometry.StableHurewicz.Absolute.Specs
open JointGeometry.RelativeExcision.Specs (ConnectedThrough)
open P202.Homology.CellularDegrees.PositiveComparison
open P202.Homology.CellularDegrees.CoefficientAction
open P202Specs.SingularChains P202Specs.SpheresDisks
open HomologicalComplex

theorem reducedAction (n : ℕ) {Y : TopCat.{u}} (h : sphere (n+1) ≃ₜ Y) (f : Y ⟶ Y)
    (x : reducedHomology ℤ ℤ Y ((n+1 : ℕ) : ℤ)) :
    (reducedIntegralHomology ((n+1 : ℕ) : ℤ)).map f x =
      P202Specs.Degree.degree (n+1) (conjugateSelfMap h f) • x := by
  have := reducedToOrdinary_homology_isIso ℤ ℤ Y n
  let T := reducedToOrdinary ℤ ℤ Y
  let i := asIso (homologyMap T ((n+1 : ℕ) : ℤ))
  apply i.toLinearEquiv.injective
  have e := congrArg (fun k => homologyMap k ((n+1 : ℕ) : ℤ))
    (reducedToOrdinary_natural ℤ ℤ f)
  simp only [homologyMap_comp] at e
  have ex := ConcreteCategory.congr_hom e x
  change i.hom ((reducedIntegralHomology ((n+1 : ℕ) : ℤ)).map f x) =
    (P202Specs.SingularChains.homologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map f (i.hom x) at ex
  rw [homeomorphic_sphere_action ℤ ℤ _ (by omega) h] at ex
  rw [map_zsmul]
  exact ex

theorem power (n : ℕ) (Y : BasedCW.{u}) (hc : ConnectedThrough Y.toBasedSpace (n+1))
    (h : sphere (n+2) ≃ₜ Y.space) (f : Y.space ⟶ Y.space)
    (a b : CubicalLoop (n+2) Y.toBasedSpace)
    (hb : TopCat.ofHom (representative (by omega) b).hom =
      TopCat.ofHom (representative (by omega) a).hom ≫ f) :
    (Quotient.mk _ b : HomotopyGroup.Pi (n+2) Y.toBasedSpace Y.point) =
      (show HomotopyGroup.Pi (n+2) Y.toBasedSpace Y.point from Quotient.mk _ a) ^
        P202Specs.Degree.degree (n+2) (conjugateSelfMap h f) := by
  obtain ⟨e,he⟩ := (JointGeometry.StableHurewicz.Absolute.comparison n Y hc).2
  apply e.injective
  rw [map_zpow,he,he,hb,Functor.map_comp,ModuleCat.comp_apply]
  exact congrArg Multiplicative.ofAdd (reducedAction (n+1) h f
    ((reducedIntegralHomology ((n+2 : ℕ) : ℤ)).map (TopCat.ofHom (representative (by omega) a).hom)
      (JointGeometry.StableHurewicz.Absolute.orientation n 1)))

end CubeDegree

namespace Latitude
open FibreStableCone StableAction DiskModel
open FibreSectionModel.Layer (lat_ind trJoin trComp)
variable {D E : DiskModel.Pointed.{u}}

def turn (D : DiskModel.Pointed.{u}) : Maps D.suspend.suspend D.suspend.suspend where
  map := ⟨fun z => rotation D (1,z),(rotation D).continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  «over» := rotationOver D 1
  based _ := rfl
  vanishes _ h := h.elim

lemma turnTrack (D : DiskModel.Pointed.{u}) :
    Track (ident D.suspend.suspend) (turn D) :=
  ⟨rotation D,rotationZero D,fun _ => rfl,rotationOver D,fun _ _ => rfl,fun _ _ h => h.elim⟩

def cycle (D : DiskModel.Pointed.{u}) :
    Maps D.suspend.suspend.suspend D.suspend.suspend.suspend :=
  comp (up (turn D)) (turn D.suspend)

lemma cycleTrack (D : DiskModel.Pointed.{u}) :
    Track (ident D.suspend.suspend.suspend) (cycle D) := by
  have h : Track (ident D.suspend.suspend.suspend) (up (turn D)) :=
    track_up (turnTrack D) (fun _ _ => rfl) (up_lat _)
  exact trJoin (turnTrack D.suspend) (trComp h (ident _) (turn D.suspend))

lemma cycle_apply (s t r : I) (z : D.total) :
    (cycle D).map (D.suspend.suspend.latitude (s,square D t r z)) =
      square D.suspend (unitInterval.symm t) (unitInterval.symm r) (D.latitude (s,z)) := by
  change (up (turn D)).map (rotation D.suspend (1,square D.suspend s t (D.latitude (r,z)))) = _
  rw [rotationOne]
  exact (up_lat (turn D) _ _).trans
    (congrArg (fun w => D.suspend.suspend.latitude (unitInterval.symm t,w))
      (rotationOne D s r z))

def rotated (f : Maps D.suspend E) : Maps D.suspend.suspend.suspend E.suspend.suspend :=
  comp (up (up f)) (cycle D)

lemma rotated_apply (f : Maps D.suspend E) (s t r : I) (z : D.total) :
    (rotated f).map (D.suspend.suspend.latitude (s,square D t r z)) =
      square E (unitInterval.symm t) (unitInterval.symm r) (f.map (D.latitude (s,z))) := by
  change (up (up f)).map ((cycle D).map _) = _
  rw [cycle_apply]
  unfold square
  rw [up_lat,up_lat]

lemma rotated_class (O : Operations.{u}) (f : Maps D.suspend E) :
    classOf O f = cls (D := D.suspend) (E := E) 2 (rotated f) := by
  have h : Track (up (up f)) (rotated f) :=
    trComp (cycleTrack D) (up (up f)) (ident _)
  exact (Quot.sound (Move.raise (n := 0) (up_lat f))).trans
    ((Quot.sound (Move.raise (n := 1) (up_lat (up f)))).trans
      (Quot.sound (Move.track (n := 2) h)))

/-- The ordinary latitude pinch already gives stable addition at stage zero. -/
theorem pinch (O : Operations.{u}) (f g h : Maps D.suspend E)
    (hh : ∀ (s : I) z, h.map (D.latitude (s,z)) =
      if (s:ℝ) ≤ 1/2 then f.map (D.latitude (clip (2*s),z))
      else g.map (D.latitude (clip (2*s-1),z))) :
    classOf O h = classOf O f + classOf O g := by
  obtain ⟨k,hk,ek⟩ := (O.law D.suspend E ∅).2 0 (rotated f) (rotated g)
  have eq : k = rotated h := by
    apply extLat (D := D.suspend.suspend)
    intro s
    refine lat_ind D.suspend ?_ (fun t => lat_ind D ?_ ?_)
    · intro x
      rw [axis]
      exact (k.based x).trans ((rotated h).based x).symm
    · intro x
      unfold FibreSectionModel.Layer.lat
      rw [axis,axis]
      exact (k.based x).trans ((rotated h).based x).symm
    · intro r z
      refine (ek s (square D t r z)).trans ?_
      change (if (s:ℝ) ≤ 1/2 then
        (rotated f).map (D.suspend.suspend.latitude (clip (2*s),square D t r z))
        else (rotated g).map (D.suspend.suspend.latitude (clip (2*s-1),square D t r z))) =
          (rotated h).map (D.suspend.suspend.latitude (s,square D t r z))
      rw [rotated_apply,rotated_apply,rotated_apply,hh]
      split <;> rfl
  subst k
  rw [rotated_class O f,rotated_class O g,rotated_class O h]
  exact hk.symm

end Latitude

namespace CubeDegree
open DiskModel JointGeometry.Spectra.Specs
abbrev Box (n : ℕ) := ULift.{u} (Fin n → I)
def wall (n : ℕ) : Set (Box.{u} n) := {x | x.down ∈ Cube.boundary (Fin n)}

def split (n : ℕ) : Box.{u} (n+1) ≃ₜ Box.{u} n × I where
  toFun x := (ULift.up (fun j => x.down j.succ),x.down 0)
  invFun y := ULift.up (Fin.cons y.2 y.1.down)
  left_inv x := by
    apply ULift.ext
    funext i
    cases i using Fin.cases <;> simp
  right_inv y := by
    apply Prod.ext
    · apply ULift.ext
      funext i
      simp
    · simp
  continuous_toFun := (continuous_uliftUp.comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_uliftDown)).prodMk
      ((continuous_apply 0).comp continuous_uliftDown)
  continuous_invFun := continuous_uliftUp.comp (continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => simpa using (continuous_snd : Continuous (fun y : Box.{u} n × I => y.2))
    | succ j => simpa [Function.comp_def] using ((continuous_apply j).comp
        (continuous_uliftDown.comp (continuous_fst : Continuous (fun y : Box.{u} n × I => y.1)))))

lemma split_wall (n : ℕ) (x : Box.{u} (n+1)) :
    x ∈ wall (n+1) ↔ (split n x).1 ∈ wall n ∨ (split n x).2 = 0 ∨ (split n x).2 = 1 := by
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => exact .inr h
    | succ j => exact .inl ⟨j,h⟩
  · rintro (⟨i,h⟩|h)
    · exact ⟨i.succ,h⟩
    · exact ⟨0,h⟩

lemma update_split {n : ℕ} (y : Box.{u} n) (t r : I) :
    Function.update ((split n).symm (y,t)).down 0 r = ((split n).symm (y,r)).down := by
  funext i
  cases i using Fin.cases <;> simp [split]

def smash (D : DiskModel.Pointed.{u}) : ∀ n, Smash (Box.{u} n) (wall n) D (stage D n)
  | 0 =>
    { pair := ⟨Prod.snd,continuous_snd⟩
      left := by rintro _ ⟨i,_⟩; exact Fin.elim0 i
      right := fun _ => rfl
      cover := fun z => .inr ⟨ULift.up (fun _ => 0),z,rfl⟩
      extend := by
        intro Z _ b f _ r
        let x : Box.{u} 0 := ULift.up (fun _ => 0)
        exact ⟨⟨fun z => f (x,z),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          r x,fun y z => congrArg (fun a => f (a,z)) (Subsingleton.elim x y)⟩ }
  | n+1 => (smash D n).interval.reparam (split n) (split_wall n)

lemma smash_step (D : DiskModel.Pointed.{u}) (n : ℕ) (t : I) (x : Box.{u} n) (z : D.total) :
    (smash D (n+1)).pair ((split n).symm (x,t),z) =
      (stage D n).latitude (t,(smash D n).pair (x,z)) := by
  change (smash D n).interval.pair (split n ((split n).symm (x,t)),z) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

structure Family (Y : BasedSpace.{u}) (D E : DiskModel.Pointed.{u}) where
  act : C(Y × D.total,E.total)
  left : ∀ z, act (Y.point,z) = base E
  right : ∀ y, act (y,base D) = base E

namespace Family
open StableAction
variable {Y : BasedSpace.{u}} {D E : DiskModel.Pointed.{u}} (F : Family Y D E) {n : ℕ}

lemma extend (a : CubicalLoop n Y) :
    ∃ f : Maps (stage D n) E, ∀ x : Box.{u} n, ∀ z,
      f.map ((smash D n).pair (x,z)) = F.act (a x.down,z) := by
  let k : C(Box.{u} n × D.total,E.total) :=
    ⟨fun p => F.act (a p.1.down,p.2),F.act.continuous.comp
      ((a.val.continuous.comp (continuous_uliftDown.comp continuous_fst)).prodMk continuous_snd)⟩
  obtain ⟨f,hf,he⟩ := (smash D n).extend (base E) k (by
    intro x hx z
    change F.act (a x.down,z) = _
    rw [GenLoop.boundary a _ hx,F.left]) (fun x => F.right _)
  exact ⟨⟨f,fun _ => Subsingleton.elim _ _,fun _ => hf,fun _ h => h.elim⟩,he⟩

def run (a : CubicalLoop n Y) := (F.extend a).choose

lemma run_pair (a : CubicalLoop n Y) (x : Box.{u} n) (z : D.total) :
    (F.run a).map ((smash D n).pair (x,z)) = F.act (a x.down,z) :=
  (F.extend a).choose_spec x z

lemma run_track {a b : CubicalLoop n Y} (h : GenLoop.Homotopic a b) :
    Track (F.run a) (F.run b) := by
  obtain ⟨H⟩ := h
  let k : C(I × Box.{u} n × D.total,E.total) :=
    ⟨fun p => F.act (H (p.1,p.2.1.down),p.2.2),F.act.continuous.comp
      ((H.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp
        continuous_snd.fst))).prodMk continuous_snd.snd)⟩
  obtain ⟨w,hw,he⟩ := (smash D n).family (base E) k (by
    intro t x hx z
    change F.act (H (t,x.down),z) = _
    exact (congrArg (fun y => F.act (y,z)) ((H.eq_fst t hx).trans
      (GenLoop.boundary a _ hx))).trans (F.left z)) (fun _ _ => F.right _)
  have ends (t : I) (c : CubicalLoop n Y) (hc : ∀ x, H (t,x) = c x) :
      ∀ z, w (t,z) = (F.run c).map z := by
    intro z
    rcases (smash D n).cover z with rfl|⟨x,y,rfl⟩
    · exact (hw t).trans ((F.run c).based _).symm
    · rw [he,run_pair]
      exact congrArg (fun p => F.act (p,y)) (hc x.down)
  exact ⟨w,ends 0 a (fun _ => H.map_zero_left _),ends 1 b (fun _ => H.map_one_left _),
    fun _ _ => Subsingleton.elim _ _,fun t _ => hw t,fun _ _ h => h.elim⟩

lemma run_trans (O : Operations.{u}) (a b : CubicalLoop (n+1) Y) :
    classOf O (F.run (GenLoop.transAt 0 a b)) =
      classOf O (F.run a) + classOf O (F.run b) := by
  apply Latitude.pinch (D := stage D n)
  intro t z
  rcases (smash D n).cover z with rfl|⟨x,y,rfl⟩
  · have h (c : CubicalLoop (n+1) Y) (s : I) :
        (F.run c).map ((stage D n).latitude (s,base (stage D n))) = base E :=
      (congrArg (F.run c).map (FibreStableCone.axis (stage D n) s PUnit.unit)).trans
        ((F.run c).based _)
    split <;> exact (h _ _).trans (h _ _).symm
  · simp only [← smash_step]
    erw [run_pair,run_pair,run_pair]
    let p := ((split n).symm (x,t)).down
    change F.act ((if (t:ℝ) ≤ 1/2 then a (Function.update p 0 (FibreStableCone.clip (2*t)))
      else b (Function.update p 0 (FibreStableCone.clip (2*t-1)))),y) = _
    unfold p
    rw [update_split,update_split]
    split <;> rfl

def action (O : Operations.{u}) (n : ℕ) :
    HomotopyGroup.Pi (n+1) Y Y.point →* Multiplicative (ab O (stage D (n+1)) E) :=
  MonoidHom.mk' (Quotient.lift
    (fun a : CubicalLoop (n+1) Y => Multiplicative.ofAdd (classOf O (F.run a)))
    (fun _ _ h => congrArg Multiplicative.ofAdd
      (show classOf O _ = classOf O _ from Quot.sound (Move.track (n := 0) (F.run_track h))))) (by
        intro a b
        induction a using Quotient.inductionOn with
        | _ a =>
          induction b using Quotient.inductionOn with
          | _ b =>
            have hm := HomotopyGroup.mul_spec (i := 0) (p := a) (q := b)
            dsimp only at hm
            erw [hm]
            exact congrArg Multiplicative.ofAdd ((F.run_trans O b a).trans (add_comm _ _)))

lemma run_power (O : Operations.{u}) (a b : CubicalLoop (n+1) Y) (d : ℤ)
    (h : (Quotient.mk _ b : HomotopyGroup.Pi (n+1) Y Y.point) =
      (show HomotopyGroup.Pi (n+1) Y Y.point from Quotient.mk _ a) ^ d) :
    classOf O (F.run b) = d • classOf O (F.run a) := by
  have e := congrArg (F.action O n) h
  rw [map_zpow] at e
  exact congrArg Multiplicative.toAdd e

end Family
end CubeDegree

namespace CubeDegree
open JointGeometry.Spectra.Specs JointGeometry.StableHurewicz.Absolute.Specs
open JointGeometry.RelativeExcision.Specs (ConnectedThrough)
open JointGeometry.RelativeExcision.SuspensionPairs
open JointGeometry.StableHurewicz.Omega
open private cubeBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_Omega
open private fromNextCube from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableHurewicz_Omega
open KTheoryFoundations.RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (quotientProjection)

theorem connected (n : ℕ) : ConnectedThrough (cubeSphere.{u} (n+2)) (n+1) := by
  induction n with
  | zero =>
    let A := cubeBasedCW.{u} 1 (by decide)
    have hp : PathConnectedSpace A.toBasedSpace := by
      have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by simp⟩)
      let p : (Fin 1 → I) → A.toBasedSpace := fun x => quotientProjection (cubePair 1) (ULift.up x)
      have hs : Function.Surjective p := by
        intro x
        refine Quotient.inductionOn x ?_
        exact fun z => ⟨z.down,rfl⟩
      exact hs.pathConnectedSpace ((quotientProjection (cubePair 1)).hom.continuous.comp
        continuous_uliftUp)
    have : SimplyConnectedSpace (suspension A.toBasedSpace) := suspension_simplyConnected A hp
    apply connectedThrough_of_homeomorph (Y := suspension A.toBasedSpace)
      (cubeSuspensionHomeomorph 1 (by decide)).symm (fromNextCube 1).point_eq
    refine ⟨inferInstance,fun i hi hj => ?_⟩
    have : i = 1 := by omega
    subst i
    exact (KTheoryFoundations.TopologyModelSpec.piOneIso _).injective.subsingleton
  | succ n ih =>
    let A := cubeBasedCW.{u} (n+2) (by omega)
    exact connectedThrough_of_homeomorph (Y := suspension A.toBasedSpace)
      (cubeSuspensionHomeomorph (n+2) (by omega)).symm (fromNextCube (n+2)).point_eq
      (suspension_connectedThrough A ih (by omega))

open DiskModel StableAction Topology
variable {n : ℕ} {D E : DiskModel.Pointed.{u}}

def proj (n : ℕ) : C(Box.{u} n,cubeSphere.{u} n) :=
  (quotientProjection (cubePair n)).hom

lemma proj_onto (n : ℕ) : Function.Surjective (proj.{u} n) := by
  intro x
  refine Quotient.inductionOn x ?_
  exact fun z => ⟨z,rfl⟩

lemma proj_wall (hn : 0 < n) {x : Box.{u} n} (hx : x ∈ wall n) :
    proj n x = (cubeSphere n).point :=
  Quotient.sound (Or.inr ⟨hx,⟨⟨0,hn⟩,Or.inl rfl⟩⟩)

def generator (n : ℕ) (hn : 0 < n) : CubicalLoop n (cubeSphere.{u} n) :=
  ⟨⟨fun x => proj n (ULift.up x),(proj n).continuous.comp continuous_uliftUp⟩,
    fun _ h => proj_wall hn h⟩

def onCube (f : BasedMap (cubeSphere.{u} n) (cubeSphere.{u} n)) (hn : 0 < n) :
    CubicalLoop n (cubeSphere.{u} n) :=
  ⟨f.hom.comp (generator n hn).val,fun x hx =>
    (congrArg f.hom (GenLoop.boundary (generator n hn) x hx)).trans f.point_eq⟩

lemma smashFamily_exists (D : DiskModel.Pointed.{u}) (hn : 0 < n) :
    ∃ F : Family (cubeSphere.{u} n) D (stage D n), ∀ x z,
      F.act (proj n x,z) = (smash D n).pair (x,z) := by
  let M := smash D n
  let a : cubeSphere.{u} n × D.total → (stage D n).total :=
    fun p => Quotient.lift (fun x => M.pair (x,p.2)) (by
      intro x y e
      change x = y ∨ x.down ∈ Cube.boundary (Fin n) ∧ y.down ∈ Cube.boundary (Fin n) at e
      rcases e with rfl|⟨hx,hy⟩
      · rfl
      · exact (M.left _ hx _).trans (M.left _ hy _).symm) p.1
  have ha : Continuous a := by
    have : T2Space (cubeSphere.{u} n) := (cubeBasedCW n hn).hausdorff
    have hp : IsProperMap (Prod.map (proj.{u} n) (@id D.total)) :=
      (proj n).continuous.isProperMap.prodMap isProperMap_id
    have hq := hp.isClosedMap.isQuotientMap hp.continuous
      ((proj_onto n).prodMap Function.surjective_id)
    exact hq.continuous_iff.mpr M.pair.continuous
  refine ⟨⟨⟨a,ha⟩,?_,?_⟩,fun _ _ => rfl⟩
  · exact M.left (ULift.up fun _ => 0) ⟨⟨0,hn⟩,Or.inl rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := proj_onto n y
    exact M.right x

def smashFamily (D : DiskModel.Pointed.{u}) (hn : 0 < n) :=
  (smashFamily_exists D hn).choose

lemma smashFamily_proj (D : DiskModel.Pointed.{u}) (hn : 0 < n) (x : Box.{u} n) (z : D.total) :
    (smashFamily D hn).act (proj n x,z) = (smash D n).pair (x,z) :=
  (smashFamily_exists D hn).choose_spec x z

lemma run_generator (D : DiskModel.Pointed.{u}) (hn : 0 < n) :
    (smashFamily D hn).run (generator n hn) = ident (stage D n) := by
  apply FibreStableCone.extMap
  intro z
  rcases (smash D n).cover z with rfl|⟨x,y,rfl⟩
  · exact ((smashFamily D hn).run _).based _
  · exact ((smashFamily D hn).run_pair _ x y).trans (smashFamily_proj D hn x y)

abbrev topH (n : ℕ) := reducedIntegralHomology.{u} (n : ℤ)

lemma generator_power (n : ℕ) (f : BasedMap (cubeSphere.{u} (n+2)) (cubeSphere.{u} (n+2)))
    (d : ℤ) (hd : ∀ x, (topH (n+2)).map (TopCat.ofHom f.hom) x = d • x) :
    (Quotient.mk _ (onCube f (by omega)) :
      HomotopyGroup.Pi (n+2) (cubeSphere (n+2)) (cubeSphere (n+2)).point) =
    (show HomotopyGroup.Pi (n+2) (cubeSphere.{u} (n+2)) (cubeSphere (n+2)).point from
      Quotient.mk _ (generator (n+2) (by omega))) ^ d := by
  let Y := cubeBasedCW.{u} (n+2) (by omega)
  obtain ⟨e,he⟩ := (JointGeometry.StableHurewicz.Absolute.comparison n Y (connected n)).2
  apply e.injective
  erw [map_zpow,he,he]
  have a : TopCat.ofHom (representative (by omega) (onCube f (by omega))).hom =
      TopCat.ofHom (representative (by omega) (generator (n+2) (by omega))).hom ≫
        TopCat.ofHom f.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    refine Quotient.inductionOn x ?_
    exact fun _ => rfl
  rw [a,Functor.map_comp,ModuleCat.comp_apply]
  exact congrArg Multiplicative.ofAdd (hd _)

theorem smash_scalar (O : Operations.{u}) (D : DiskModel.Pointed.{u}) (n : ℕ)
    (f : BasedMap (cubeSphere.{u} (n+2)) (cubeSphere.{u} (n+2)))
    (d : ℤ) (hd : ∀ x, (topH (n+2)).map (TopCat.ofHom f.hom) x = d • x) :
    classOf O ((smashFamily D (show 0 < n+2 by omega)).run (onCube f (by omega))) =
      d • classOf O (ident (stage D (n+2))) := by
  have e := (smashFamily D (show 0 < n+2 by omega)).run_power O
    (generator (n+2) (by omega)) (onCube f (by omega)) d (generator_power n f d hd)
  rw [run_generator] at e
  exact e

open P202Specs.GoodPairQuotient (quotientSpace quotientPair quotientPairMap)
open P202Specs.CellularChains (referenceDiskPair)
variable (C : Charts.{u})

def diskBox : ∀ m, disk.{u} m ≃ₜ Box.{u} m
  | 0 => {
    toFun := fun _ => ULift.up (fun _ => 0)
    invFun := fun _ => ULift.up (LocalSpec.centre 0)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }
  | m+1 => (C.split m).trans
      (((diskBox m).prodCongr (Homeomorph.refl I)).trans (split m).symm)

lemma wall_iff (m : ℕ) (x : disk.{u} m) :
    diskBox C m x ∈ wall m ↔ x ∈ rim m := by
  induction m with
  | zero =>
    constructor
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
    · intro h
      have e := (rim_iff 0 _).mp h
      rw [Subsingleton.elim x.down.val 0,norm_zero] at e
      exact (zero_ne_one e).elim
  | succ m ih =>
    rw [split_wall,C.boundary]
    change (split m ((split m).symm (diskBox C m (C.split m x).1,(C.split m x).2))).1 ∈ wall m ∨
      (split m ((split m).symm (diskBox C m (C.split m x).1,(C.split m x).2))).2 = 0 ∨
      (split m ((split m).symm (diskBox C m (C.split m x).1,(C.split m x).2))).2 = 1 ↔ _
    simp only [Homeomorph.apply_symm_apply,ih]

lemma smash_word (m : ℕ) (x : disk.{u} m) (z : D.total) :
    (smash D m).pair (diskBox C m x,z) = atWord D m (C.word m x) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (smash_step D m (C.split m x).2 (diskBox C m (C.split m x).1) z).trans
      (congrArg (fun w => (stage D m).latitude ((C.split m x).2,w)) (ih _))

abbrev DP (n : ℕ) := referenceDiskPair.{u} n
abbrev Q (n : ℕ) := quotientSpace (DP.{u} n)

def boxQuot (m : ℕ) : Q.{u} m ≃ₜ cubeSphere.{u} m where
  toFun := Quotient.lift (fun x => proj m (diskBox C m x)) (by
    intro a b h
    rcases h with rfl|⟨ha,hb⟩
    · rfl
    · exact Quotient.sound (Or.inr ⟨(wall_iff C _ _).mpr ((rim_iff _ _).mpr ha),
        (wall_iff C _ _).mpr ((rim_iff _ _).mpr hb)⟩))
  invFun := Quotient.lift (fun x => quotientProjection (DP m) ((diskBox C m).symm x)) (by
    intro a b h
    rcases h with rfl|⟨ha,hb⟩
    · rfl
    · have aux (x : Box.{u} m) (hx : x ∈ wall m) : (diskBox C m).symm x ∈ rim m :=
        (wall_iff C _ _).mp (by rw [Homeomorph.apply_symm_apply]; exact hx)
      exact Quotient.sound (Or.inr ⟨(rim_iff _ _).mp (aux a ha),(rim_iff _ _).mp (aux b hb)⟩))
  left_inv := by
    intro x
    refine Quotient.inductionOn x fun a => ?_
    exact congrArg (quotientProjection (DP m)) ((diskBox C m).symm_apply_apply a)
  right_inv := by
    intro x
    refine Quotient.inductionOn x fun a => ?_
    exact congrArg (proj m) ((diskBox C m).apply_symm_apply a)
  continuous_toFun := continuous_quot_lift _ ((proj m).continuous.comp (diskBox C m).continuous)
  continuous_invFun := continuous_quot_lift _
    ((quotientProjection (DP m)).hom.continuous.comp (diskBox C m).symm.continuous)

def diskProj (n : ℕ) : C(disk.{u} n,cubeSphere.{u} n) :=
  ⟨fun x => proj n (diskBox C n x),(proj n).continuous.comp (diskBox C n).continuous⟩

lemma diskProj_wall (hn : 0 < n) (x : rim.{u} n) :
    diskProj C n x.val = (cubeSphere n).point :=
  proj_wall hn ((wall_iff C n _).mpr x.property)

def factor {Y : BasedSpace.{u}} (hn : 0 < n) (a : C(disk.{u} n,Y))
    (ha : ∀ x : rim.{u} n, a x.val = Y.point) : BasedMap (cubeSphere.{u} n) Y := by
  let w : C(Q.{u} n,Y) := ⟨Quotient.lift a (by
    intro x y h
    rcases h with rfl|⟨hx,hy⟩
    · rfl
    · exact (ha ⟨x,(rim_iff _ _).mpr hx⟩).trans (ha ⟨y,(rim_iff _ _).mpr hy⟩).symm),
    continuous_quot_lift _ a.continuous⟩
  refine ⟨⟨fun x => w ((boxQuot C n).symm x),w.continuous.comp (boxQuot C n).symm.continuous⟩,?_⟩
  let x : Box.{u} n := ULift.up (fun _ => 0)
  exact ha ⟨(diskBox C n).symm x,(wall_iff C n _).mp (by
    rw [Homeomorph.apply_symm_apply]
    exact ⟨⟨0,hn⟩,Or.inl rfl⟩)⟩

lemma factor_proj {Y : BasedSpace.{u}} (hn : 0 < n) (a : C(disk.{u} n,Y))
    (ha : ∀ x : rim.{u} n, a x.val = Y.point) (x : disk.{u} n) :
    factor C hn a ha (diskProj C n x) = a x :=
  congrArg a ((diskBox C n).symm_apply_apply x)

section Homology
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.Homology.CellularDegrees.AttachingCalculation
open P202.Homology.CellularDegrees.ConnectingBridge (referenceDiskConnectingIso)
open P202.Homology.CellularDegrees.PositiveComparison
open HomologicalComplex
abbrev ordinaryH (m : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (m : ℤ)
abbrev relativeH (m : ℕ) := relativeHomologyFunctor.{0,0,u} ℤ ℤ (m : ℤ)

lemma scalarRelative (hn : 0 < n) (f : DP.{u} (n+1) ⟶ DP (n+1)) (d : ℤ)
    (hf : ∀ x, (ordinaryH n).map f.restrict x = d • x) (x) :
    (relativeH (n+1)).map f x = d • x := by
  let i := referenceDiskConnectingIso.{0,0,u} ℤ ℤ n hn
  apply i.toLinearEquiv.injective
  have e := ConcreteCategory.congr_hom (P202.Homology.pairConnecting_natural ℤ ℤ f n) x
  change (ordinaryH n).map f.restrict (i.hom x) =
    i.hom ((relativeH (n+1)).map f x) at e
  rw [hf] at e
  rw [map_zsmul]
  exact e.symm

lemma scalarQuot (hn : 0 < n) (b : (DP.{u} n).sub) (f : DP.{u} n ⟶ DP n)
    (g : Q.{u} n ⟶ Q n)
    (comm : ∀ x, g (quotientProjection (DP n) x) = quotientProjection (DP n) (f.map x))
    (d : ℤ) (hf : ∀ x, (relativeH n).map f x = d • x) (x) :
    (ordinaryH n).map g x = d • x := by
  let k : quotientPair (DP n) ⟶ quotientPair (DP n) :=
    ⟨g,by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,f.mapsTo hy,(comm y).symm⟩⟩
  have hk : quotientPairMap (DP n) ≫ k = f ≫ quotientPairMap (DP n) :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext comm))
  let A := diskQuotientRelativeIso ℤ ℤ n b
  have aux (z) : (relativeH n).map k z = d • z := by
    obtain ⟨y,rfl⟩ := A.toLinearEquiv.surjective z
    have e := congrArg (relativeH n).map hk
    rw [Functor.map_comp,Functor.map_comp] at e
    have ey := ConcreteCategory.congr_hom e y
    simp only [ModuleCat.comp_apply,hf,map_zsmul] at ey
    exact ey
  let P := referenceQuotientProjectionIso ℤ ℤ n hn b
  have nat : P.hom ≫ (relativeH n).map k = (ordinaryH n).map g ≫ P.hom := by
    have a := congrArg (fun j => homologyMap j (n : ℤ)) (projection_map (ordinaryFunctor ℤ ℤ) k)
    simp only [homologyMap_comp] at a
    exact a
  apply P.toLinearEquiv.injective
  rw [map_zsmul]
  exact (ConcreteCategory.congr_hom nat x).symm.trans (aux _)

lemma scalarDisk (hn : 0 < n) (b : (DP.{u} (n+1)).sub)
    (f : DP.{u} (n+1) ⟶ DP (n+1)) (g : (cubeSphere.{u} (n+1)).space ⟶ (cubeSphere (n+1)).space)
    (comm : ∀ x, g (diskProj C (n+1) x) = diskProj C (n+1) (f.map x))
    (d : ℤ) (hf : ∀ x, (ordinaryH n).map f.restrict x = d • x) (x) :
    (topH (n+1)).map g x = d • x := by
  let A := TopCat.isoOfHomeo (boxQuot C (n+1))
  let w := A.hom ≫ g ≫ A.inv
  have hw : ∀ x, w (quotientProjection (DP (n+1)) x) =
      quotientProjection (DP (n+1)) (f.map x) := by
    intro y
    exact (congrArg A.inv (comm y)).trans ((boxQuot C (n+1)).symm_apply_apply (quotientProjection (DP (n+1)) (f.map y)))
  have act (y) : (ordinaryH (n+1)).map g y = d • y := by
    let e := (ordinaryH (n+1)).mapIso A
    apply e.symm.toLinearEquiv.injective
    have eq := scalarQuot (Nat.succ_pos n) b f w hw d (scalarRelative hn f d hf) (e.inv y)
    unfold w at eq
    rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply] at eq
    change e.inv ((ordinaryH (n+1)).map g (e.hom (e.inv y))) = _ at eq
    rw [Iso.inv_hom_id_apply] at eq
    rw [map_zsmul]
    exact eq
  have := reducedToOrdinary_homology_isIso ℤ ℤ (cubeSphere.{u} (n+1)).space n
  let i := asIso (homologyMap (reducedToOrdinary ℤ ℤ (cubeSphere.{u} (n+1)).space)
    ((n+1 : ℕ) : ℤ))
  apply i.toLinearEquiv.injective
  have e := congrArg (fun k => homologyMap k ((n+1 : ℕ) : ℤ))
    (reducedToOrdinary_natural ℤ ℤ g)
  simp only [homologyMap_comp] at e
  have ex := ConcreteCategory.congr_hom e x
  change i.hom ((topH (n+1)).map g x) = (ordinaryH (n+1)).map g (i.hom x) at ex
  rw [map_zsmul]
  exact ex.trans (act _)
end Homology

def band (n : ℕ) : C(I × cubeSphere.{u} n,cubeSphere.{u} (n+1)) :=
  ⟨fun p => Quotient.lift (fun x => proj (n+1) ((split n).symm (x,p.1))) (by
    intro a b h
    have aux (x : Box.{u} n) (hx : x ∈ wall n) :
        proj (n+1) ((split n).symm (x,p.1)) = (cubeSphere (n+1)).point := by
      apply proj_wall (Nat.succ_pos n)
      rw [split_wall,Homeomorph.apply_symm_apply]
      exact .inl hx
    rcases h with rfl|⟨ha,hb⟩
    · rfl
    · exact (aux a ha).trans (aux b hb).symm) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right
      ((proj (n+1)).continuous.comp ((split n).symm.continuous.comp continuous_swap))⟩

lemma band_end (n : ℕ) (t : I) (ht : t = 0 ∨ t = 1) (x : cubeSphere.{u} n) :
    band n (t,x) = (cubeSphere (n+1)).point := by
  obtain ⟨y,rfl⟩ := proj_onto n x
  apply proj_wall (Nat.succ_pos n) (x := (split n).symm (y,t))
  rw [split_wall,Homeomorph.apply_symm_apply]
  exact .inr ht

lemma band_smash (hn : 0 < n) (D : DiskModel.Pointed.{u}) (t : I) (x : cubeSphere.{u} n)
    (z : D.total) :
    (smashFamily D (Nat.succ_pos n)).act (band n (t,x),z) =
      (stage D n).latitude (t,(smashFamily D hn).act (x,z)) := by
  obtain ⟨a,rfl⟩ := proj_onto n x
  rw [smashFamily_proj]
  exact (smashFamily_proj D (Nat.succ_pos n) ((split n).symm (a,t)) z).trans
    (smash_step D n t a z)

lemma outer_one (x : rim.{u} n) : outer 1 x = x.val := by
  apply vec_inj
  change ((1 + ((1:I):ℝ))/2) • vec x.val = _
  norm_num

lemma paste {Z : Type u} [TopologicalSpace Z] (z : Z)
    (f : C(I × rim.{u} n,Z)) (h : ∀ x, f (0,x) = z) :
    ∃ a : C(disk.{u} n,Z), (∀ x, a (inner x) = z) ∧
      ∀ t x, a (outer t x) = f (t,x) := by
  obtain ⟨g,hg,eg⟩ := DiskModel.join (n := n) (Y := PUnit.{u+1}) (.const _ z)
    ⟨fun p => f (p.1,p.2.1),f.continuous.comp (continuous_fst.prodMk continuous_snd.fst)⟩
    (fun x _ => h x)
  exact ⟨⟨fun x => g (x,PUnit.unit),g.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun x => hg x _,fun t x => eg t x _⟩

def IsCollar (a : C(rim.{u} (n+1),cubeSphere.{u} n))
    (f : BasedMap (cubeSphere.{u} (n+1)) (cubeSphere.{u} (n+1))) : Prop :=
  (∀ x, f (diskProj C (n+1) (inner x)) = (cubeSphere (n+1)).point) ∧
  ∀ t x, f (diskProj C (n+1) (outer t x)) = band n (t,a x)

lemma collar_exists (a : C(rim.{u} (n+1),cubeSphere.{u} n)) :
    ∃ f, IsCollar C a f := by
  obtain ⟨g,hg,eg⟩ := paste (cubeSphere.{u} (n+1)).point
    (⟨fun p => band n (p.1,a p.2),(band n).continuous.comp
        (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩ :
      C(I × rim.{u} (n+1),cubeSphere.{u} (n+1))) (fun x => band_end n 0 (.inl rfl) _)
  have hw (x : rim.{u} (n+1)) : g x.val = (cubeSphere (n+1)).point :=
    (congrArg g (outer_one x).symm).trans ((eg 1 x).trans (band_end n 1 (.inr rfl) _))
  exact ⟨factor C (Nat.succ_pos n) (Y := cubeSphere (n+1)) g hw,
    fun x => (factor_proj C (Nat.succ_pos n) (Y := cubeSphere (n+1)) g hw _).trans (hg x),
    fun t x => (factor_proj C (Nat.succ_pos n) (Y := cubeSphere (n+1)) g hw _).trans (eg t x)⟩

section Sweep
variable (e : cubeSphere.{u} n ≃ₜ rim.{u} (n+1))

def segment : C(I × cubeSphere.{u} n,disk.{u} (n+1)) :=
  ⟨fun p => ULift.up ⟨(1-(p.1:ℝ)) • vec (e (cubeSphere n).point).val +
      (p.1:ℝ) • vec (e p.2).val,by
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
      (e (cubeSphere n).point).val.down.property (e p.2).val.down.property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩,by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact (((continuous_const.sub continuous_fst.subtype_val).smul continuous_const).add
      (continuous_fst.subtype_val.smul
        (continuous_uliftDown.comp (e.continuous.comp continuous_snd).subtype_val).subtype_val))⟩

lemma segment_zero (x : cubeSphere.{u} n) : segment e (0,x) = (e (cubeSphere n).point).val := by
  apply vec_inj
  change (1-((0:I):ℝ)) • vec (e (cubeSphere n).point).val + ((0:I):ℝ) • vec (e x).val = _
  simp

lemma segment_one (x : cubeSphere.{u} n) : segment e (1,x) = (e x).val := by
  apply vec_inj
  change (1-((1:I):ℝ)) • vec (e (cubeSphere n).point).val + ((1:I):ℝ) • vec (e x).val = _
  simp

lemma segment_point (t : I) : segment e (t,(cubeSphere n).point) = (e (cubeSphere n).point).val := by
  apply vec_inj
  change (1-(t:ℝ)) • vec (e (cubeSphere n).point).val + (t:ℝ) • vec (e (cubeSphere n).point).val = _
  rw [← add_smul,sub_add_cancel,one_smul]

/-- A sweep by chords based at one boundary point. -/
lemma sweep_exists (hn : 0 < n) :
    ∃ w : BasedMap (cubeSphere.{u} (n+1)) (cubeSphere.{u} (n+1)),
      ∀ t x, w (band n (t,x)) = diskProj C (n+1) (segment e (t,x)) := by
  let a : C(disk.{u} (n+1),cubeSphere.{u} (n+1)) :=
    ⟨fun x => diskProj C (n+1)
      (segment e ((C.split n x).2,diskProj C n (C.split n x).1)),
      (diskProj C (n+1)).continuous.comp ((segment e).continuous.comp
        ((C.split n).continuous.snd.prodMk ((diskProj C n).continuous.comp
          (C.split n).continuous.fst)))⟩
  have ha (x : rim.{u} (n+1)) : a x.val = (cubeSphere (n+1)).point := by
    change diskProj C (n+1) (segment e ((C.split n x.val).2,diskProj C n (C.split n x.val).1)) = _
    rcases (C.boundary n x.val).mp x.property with h|h|h
    · rw [diskProj_wall C hn ⟨_,h⟩,segment_point]
      exact diskProj_wall C (Nat.succ_pos n) _
    · rw [h,segment_zero]
      exact diskProj_wall C (Nat.succ_pos n) _
    · rw [h,segment_one]
      exact diskProj_wall C (Nat.succ_pos n) _
  refine ⟨factor C (Y := cubeSphere (n+1)) (Nat.succ_pos n) a ha,fun t x => ?_⟩
  obtain ⟨y,rfl⟩ := proj_onto n x
  let z := (diskBox C n).symm y
  let u := (C.split n).symm (z,t)
  have hu : C.split n u = (z,t) := (C.split n).apply_symm_apply _
  have hz : diskBox C n z = y := (diskBox C n).apply_symm_apply _
  have eq : diskProj C (n+1) u = band n (t,proj n y) := by
    change proj (n+1) ((split n).symm (diskBox C n (C.split n u).1,(C.split n u).2)) =
      proj (n+1) ((split n).symm (y,t))
    simp only [hu,hz]
  rw [← eq, factor_proj]
  change diskProj C (n+1) (segment e ((C.split n u).2,proj n (diskBox C n (C.split n u).1))) = _
  simp only [hu,hz]

lemma sweep_disk (a : C(rim.{u} (n+1),cubeSphere.{u} n))
    (w f : BasedMap (cubeSphere.{u} (n+1)) (cubeSphere.{u} (n+1)))
    (hw : ∀ t x, w (band n (t,x)) = diskProj C (n+1) (segment e (t,x)))
    (hf : IsCollar C a f) :
    ∃ g : DP.{u} (n+1) ⟶ DP (n+1),
      (∀ y, w (f (diskProj C (n+1) y)) = diskProj C (n+1) (g.map y)) ∧
      ∀ x : rim.{u} (n+1), g.map x.val = (e (a x)).val := by
  obtain ⟨g,hg,eg⟩ := paste (e (cubeSphere n).point).val
    (⟨fun p => segment e (p.1,a p.2),(segment e).continuous.comp
      (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩ :
      C(I × rim.{u} (n+1),disk.{u} (n+1))) (fun x => segment_zero e _)
  have hr (x : rim.{u} (n+1)) : g x.val = (e (a x)).val :=
    (congrArg g (outer_one x).symm).trans ((eg 1 x).trans (segment_one e _))
  have hmap : Set.MapsTo g (DP.{u} (n+1)).subspace (DP.{u} (n+1)).subspace := by
    intro x hx
    let y : rim.{u} (n+1) := ⟨x,(rim_iff _ _).mpr hx⟩
    change ‖(g y.val).down.val‖ = 1
    rw [hr]
    exact unit _
  refine ⟨⟨TopCat.ofHom g,hmap⟩,?_,hr⟩
  intro y
  change w (f (diskProj C (n+1) y)) = diskProj C (n+1) (g y)
  obtain ⟨x,rfl⟩ := glue_onto (n+1) y
  rcases x with x|⟨t,x⟩
  · exact (congrArg w.hom (hf.1 x)).trans (w.point_eq.trans
      (((congrArg (diskProj C (n+1)) (hg x)).trans
        (diskProj_wall C (Nat.succ_pos n) _)).symm))
  · exact (congrArg w.hom (hf.2 t x)).trans ((hw t (a x)).trans
      (congrArg (diskProj C (n+1)) (eg t x)).symm)
end Sweep

section Sign
abbrev self (n : ℕ) := BasedMap (cubeSphere.{u} n) (cubeSphere.{u} n)
abbrev H (n : ℕ) := (topH n).obj (cubeSphere.{u} n).space
def actionH (f : self.{u} n) := (topH n).map (TopCat.ofHom f.hom)

lemma rankOne (hn : 0 < n) : Nonempty (ℤ ≃ₗ[ℤ] H.{u} (n+1)) := by
  cases n with
  | zero => omega
  | succ m => exact ⟨JointGeometry.StableHurewicz.Absolute.orientation m⟩

lemma scalarH (o : ℤ ≃ₗ[ℤ] H.{u} n) (f : self.{u} n) :
    ∃ d : ℤ, ∀ x, actionH f x = d • x := by
  let d := o.symm (actionH f (o 1))
  refine ⟨d,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := o.surjective x
  have e : o z = z • o 1 := by rw [← map_zsmul,smul_eq_mul,mul_one]
  rw [e,map_zsmul,← show o d = actionH f (o 1) from o.apply_symm_apply _,
    show o d = d • o 1 by rw [← map_zsmul,smul_eq_mul,mul_one],smul_comm]

abbrev rimMap (n : ℕ) := C(rim.{u} (n+1),cubeSphere.{u} n)

def rimArrow (e : cubeSphere.{u} n ≃ₜ rim.{u} (n+1)) (a : rimMap.{u} n) :
    (DP.{u} (n+1)).sub ⟶ (DP.{u} (n+1)).sub :=
  TopCat.ofHom ⟨fun x => rimChart (n+1) (e (a ((rimChart (n+1)).symm x))),
    (rimChart (n+1)).continuous.comp (e.continuous.comp
      (a.continuous.comp (rimChart (n+1)).symm.continuous))⟩

theorem collar_scalar (hn : 0 < n) (e : cubeSphere.{u} n ≃ₜ rim.{u} (n+1)) :
    ∃ ε : ℤˣ, ∀ (a : rimMap.{u} n) (f : self.{u} (n+1)), IsCollar C a f →
      ∀ d : ℤ, (∀ x, (ordinaryH n).map (rimArrow e a) x = d • x) →
        ∀ z, actionH f z = ((ε : ℤ) * d) • z := by
  obtain ⟨w,hw⟩ := sweep_exists C e hn
  have h (a : rimMap.{u} n) (f : self.{u} (n+1)) (hf : IsCollar C a f)
      (d : ℤ) (hd : ∀ x, (ordinaryH n).map (rimArrow e a) x = d • x) (z : H.{u} (n+1)) :
      actionH w (actionH f z) = d • z := by
    obtain ⟨g,hg,eg⟩ := sweep_disk C e a w f hw hf
    have er : g.restrict = rimArrow e a := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (eg ((rimChart (n+1)).symm x))
    have he := scalarDisk C hn (rimChart (n+1) (e (cubeSphere n).point)) g
      (TopCat.ofHom f.hom ≫ TopCat.ofHom w.hom) hg d (by rw [er]; exact hd) z
    rw [Functor.map_comp,ModuleCat.comp_apply] at he
    exact he
  let a₀ : rimMap.{u} n := ⟨e.symm,e.symm.continuous⟩
  have ei : rimArrow e a₀ = 𝟙 _ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change rimChart (n+1) (e (e.symm ((rimChart (n+1)).symm x))) = x
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  obtain ⟨f₀,h₀⟩ := collar_exists C a₀
  have r (z : H.{u} (n+1)) : actionH w (actionH f₀ z) = z := by
    have eq := h a₀ f₀ h₀ 1 (by intro x; rw [ei,(ordinaryH n).map_id,one_smul]; rfl) z
    rwa [one_smul] at eq
  obtain ⟨o⟩ := rankOne.{u} hn
  obtain ⟨u,hu⟩ := scalarH o f₀
  obtain ⟨v,hv⟩ := scalarH o w
  have uv : u * v = 1 := by
    apply o.injective
    have eq := r (o 1)
    rw [hu,map_zsmul,hv,← mul_smul] at eq
    exact (show o (u*v) = (u*v) • o 1 by rw [← map_zsmul,smul_eq_mul,mul_one]).trans eq
  refine ⟨⟨u,v,uv,(mul_comm _ _).trans uv⟩,fun a f hf d hd z => ?_⟩
  change actionH f z = (u*d) • z
  rw [mul_smul,← h a f hf d hd z,hv,← mul_smul,uv,one_smul]

end Sign

def endMap (D : DiskModel.Pointed.{u}) (hn : 0 < n) (f : self.{u} n) :=
  (smashFamily D hn).run (onCube f hn)

lemma endMap_word (D : DiskModel.Pointed.{u}) (hn : 0 < n) (f : self.{u} n)
    (x : disk.{u} n) (z : D.total) :
    (endMap D hn f).map (atWord D n (C.word n x) z) =
      (smashFamily D hn).act (f (diskProj C n x),z) := by
  rw [← smash_word]
  exact (smashFamily D hn).run_pair _ _ _

lemma endMap_scalar (O : Operations.{u}) (D : DiskModel.Pointed.{u}) (hn : 0 < n)
    (f : self.{u} (n+1)) (d : ℤ) (hd : ∀ x, actionH f x = d • x) :
    classOf O (endMap D (Nat.succ_pos n) f) = d • classOf O (ident (stage D (n+1))) := by
  cases n with
  | zero => omega
  | succ m => exact smash_scalar O D m f d hd

theorem endMap_action (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (D : DiskModel.Pointed.{u}) (hn : 0 < n) (f : self.{u} (n+1))
    (d : ℤ) (hd : ∀ x, actionH f x = d • x) (m : ℕ)
    (x : ab O (stage (stage D (n+1)) m) E) :
    SectionDegree.pull O P E (O.liftMap (endMap D (Nat.succ_pos n) f) m) x = d • x := by
  apply pull_scalar O P L _ d _ x
  induction m with
  | zero =>
    rw [O.start]
    exact endMap_scalar O D hn f d hd
  | succ m ih =>
    rw [FibreStableCone.step_eq]
    exact scaled_up O L _ _ (ih (0 : ab O (stage (stage D (n+1)) m) E))

open P202Specs.CellularDegrees P202Specs.CellularChains
open P202.Homology.CellularDegrees.CoefficientAction

def fromQuot (q : skeletalPair X n ⟶ quotientPair (DP n)) (j : CellAt X (n+1)) : rimMap.{u} n :=
  ⟨fun x => boxQuot C n (attachingCollapse q j x),
    (boxQuot C n).continuous.comp (attachingCollapse q j).continuous⟩

def bridge (S : (DP.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : Q.{u} n ≃ₜ liftedSphere.{u} n) : cubeSphere.{u} n ≃ₜ rim.{u} (n+1) :=
  (boxQuot C n).symm.trans (T.trans (S.symm.trans (rimChart (n+1)).symm))

lemma rim_degree (hn : 0 < n) (S : (DP.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : Q.{u} n ≃ₜ liftedSphere.{u} n) (q : skeletalPair X n ⟶ quotientPair (DP n))
    (j : CellAt X (n+1)) (x) :
    (ordinaryH n).map (rimArrow (bridge C S T) (fromQuot C q j)) x =
      P202Specs.Degree.degree n (chartAttachingMap X n S T q j.val) • x := by
  let k := (S.trans Homeomorph.ulift).symm
  let g := rimArrow (bridge C S T) (fromQuot C q j)
  have eg : conjugateSelfMap k g = chartAttachingMap X n S T q j.val := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    let y := S.symm (ULift.up z)
    change (S (rimChart (n+1) ((rimChart (n+1)).symm (S.symm (T ((boxQuot C n).symm
      (boxQuot C n (attachingCollapse q j ((rimChart (n+1)).symm y))))))))).down = _
    rw [Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    change (T (q.map (attachingBoundary X n j.val (rimChart (n+1) ((rimChart (n+1)).symm y))))).down = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [← eg]
  exact homeomorphic_sphere_action ℤ ℤ n hn k g x

/-- One sign works simultaneously for all selected cells and all stable inputs. -/
theorem stableIncidence (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (ω : ∀ n, DiskOrientation.{u} n)
    (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
    (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
    (hn : 0 < n) :
    ∃ (ε : ℤˣ) (base : (DP.{u} n).sub), ∀ i : CellAt X n,
      ∃ q : skeletalPair X n ⟶ quotientPair (DP n),
        SelectedCellCollapse X n i.val base q ∧ ∀ j : CellAt X (n+1),
        ∃ f : self.{u} (n+1), IsCollar C (fromQuot C q j) f ∧
        ∀ (D E : DiskModel.Pointed.{u}) (m : ℕ) (x : ab O (stage (stage D (n+1)) m) E),
          SectionDegree.pull O P E (O.liftMap (endMap D (Nat.succ_pos n) f) m) x =
          ((ε : ℤ) * (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) • x := by
  obtain ⟨⟨b⟩,⟨S⟩,⟨T⟩,⟨s⟩⟩ :=
    P202.Homology.CellularDegrees.chartDataExist.{0,0,u} ℤ ℤ n hn
  obtain ⟨v,hv⟩ := uniformIncidence ω B hB n hn b S T s
  obtain ⟨u,hu⟩ := collar_scalar C hn (bridge C S T)
  refine ⟨u*v,b,fun i => ?_⟩
  obtain ⟨q,hq,hj⟩ := hv i
  refine ⟨q,hq,fun j => ?_⟩
  obtain ⟨f,hf⟩ := collar_exists C (fromQuot C q j)
  refine ⟨f,hf,fun D E m x => endMap_action O P L D hn f _ ?_ m x⟩
  intro z
  simpa only [hj j,Units.val_mul,mul_assoc] using
    hu _ f hf _ (rim_degree C hn S T q j) z

def readQuot (D : DiskModel.Pointed.{u}) (hn : 0 < n) (x : Q.{u} n) (z : D.total) :=
  (smashFamily D hn).act (boxQuot C n x,z)

lemma readQuot_proj (D : DiskModel.Pointed.{u}) (hn : 0 < n) (x : disk.{u} n) (z : D.total) :
    readQuot C D hn (quotientProjection (DP n) x) z = atWord D n (C.word n x) z :=
  (smashFamily_proj D hn (diskBox C n x) z).trans (smash_word C n x z)

lemma readQuot_base (D : DiskModel.Pointed.{u}) (hn : 0 < n) (x : (DP.{u} n).sub) (z : D.total) :
    readQuot C D hn (quotientProjection (DP n) x.val) z = base (stage D n) :=
  (smashFamily_proj D hn (diskBox C n x.val) z).trans
    ((smash D n).left _ ((wall_iff C n _).mpr ((rim_iff _ _).mpr x.property)) z)

theorem endMap_collar (D : DiskModel.Pointed.{u}) (hn : 0 < n)
    (q : skeletalPair X n ⟶ quotientPair (DP n)) (j : CellAt X (n+1))
    {f : self.{u} (n+1)} (hf : IsCollar C (fromQuot C q j) f) :
    let v := endMap D (Nat.succ_pos n) f
    (∀ x z, v.map (atWord D (n+1) (C.word (n+1) (C.inner x)) z) = base (stage D (n+1))) ∧
    ∀ t x z, v.map (atWord D (n+1) (C.word (n+1) (C.outer t x)) z) =
      (stage D n).latitude (t,readQuot C D hn (attachingCollapse q j x) z) := by
  intro v
  constructor
  · intro x z
    have hx : C.inner x = inner x := vec_inj (C.inner_eq x)
    unfold v
    rw [hx,endMap_word,hf.1,Family.left]
  · intro t x z
    have hx : C.outer t x = outer t x := vec_inj (C.outer_eq t x)
    unfold v
    rw [hx,endMap_word,hf.2]
    exact band_smash hn D _ _ _

end CubeDegree

namespace FaceModel
open CubeDegree
variable {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

abbrev src (p : C(U,X)) (l : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :=
  suspended (F p (point n i)) l n b

abbrev dst (q : C(V,X)) (k : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :=
  stage (stage (F q (point n i)) k) (pos n b)

def frame (n : ℕ) (i : CellAt X n) :
    ab O (src p l b n i) (dst q k b n i) ≃+ M.constant :=
  let r := (G.diskAction n i).reduction
  ((reindex O r.hD r.hE).trans (cancel O L _ _ _)).trans
    ((M.atSite (point n i)).trans (M.frame (point n i)))

def unframeDisk (n : ℕ) (i : CellAt X n) :
    ab O (src p l b n i) (dst q k b n i) ≃+ diskCo O p q k l b n i :=
  (G.diskAction n i).reduction.adj.trans (G.diskAction n i).trivialize.symm

lemma eval_disk (n : ℕ) (i : CellAt X n) (x : coIndex T.C b n)
    (y : ab O (src p l b n i) (dst q k b n i))
    (h : G.data.product n x i = unframeDisk G n i y) :
    G.a n x i = frame G n i y := by
  rw [G.eval,h]
  let A := G.diskAction n i
  change M.frame _ (M.atSite _ ((A.shift) (A.trivialize.symm (A.reduction.adj y)))) = _
  simp only [DiskAction.shift,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,
    AddEquiv.symm_apply_apply]
  rfl

/-- The candidate upper disk class obtained by reading a constant coefficient
in the upper fibre, then precomposing with the suspended attaching collapse. -/
def model (n : ℕ) (j : CellAt X (n+1)) (f : CubeDegree.self.{u} (n+1)) (z : M.constant) :=
  unframeDisk G (n+1) j
    (SectionDegree.pull O P (dst q k b (n+1) j)
      (O.liftMap (endMap (stage (F p (point (n+1) j)) l) (Nat.succ_pos n) f)
        (neg (n+1) b)) ((frame G (n+1) j).symm z))

lemma frame_model (n : ℕ) (j : CellAt X (n+1)) (f : CubeDegree.self.{u} (n+1)) (z : M.constant)
    (d : ℤ)
    (h : ∀ (D E : DiskModel.Pointed.{u}) (m : ℕ) (x : ab O (stage (stage D (n+1)) m) E),
      SectionDegree.pull O P E (O.liftMap (endMap D (Nat.succ_pos n) f) m) x = d • x) :
    model G n j f z = G.data.product (n+1) ((G.a (n+1)).symm (Pi.single j (d • z))) j := by
  apply (frame G (n+1) j).injective.comp (unframeDisk G (n+1) j).symm.injective
  change frame G (n+1) j ((unframeDisk G (n+1) j).symm (model G n j f z)) =
    frame G (n+1) j ((unframeDisk G (n+1) j).symm _)
  rw [← eval_disk G _ _ _ _ (AddEquiv.apply_symm_apply _ _).symm,
    AddEquiv.apply_symm_apply,Pi.single_eq_same]
  unfold model
  rw [AddEquiv.symm_apply_apply]
  erw [h]
  rw [map_zsmul,AddEquiv.apply_symm_apply]

open P202Specs.CellularDegrees P202Specs.CellularChains
open P202Specs.GoodPairQuotient (quotientPair)
theorem framedIncidence
    (ω : ∀ n, DiskOrientation.{u} n)
    (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
    (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
    (n : ℕ) (hn : 0 < n) :
    ∃ (ε : ℤˣ) (base : (DP.{u} n).sub), ∀ i : CellAt X n,
      ∃ c : skeletalPair X n ⟶ quotientPair (DP n),
        SelectedCellCollapse X n i.val base c ∧ ∀ j : CellAt X (n+1),
        ∃ f : CubeDegree.self.{u} (n+1), IsCollar G.charts (fromQuot G.charts c j) f ∧
        ∀ z : M.constant, model G n j f z =
          G.data.product (n+1) ((G.a (n+1)).symm (Pi.single j
            (((ε : ℤ) * (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) • z))) j := by
  obtain ⟨ε,r,h⟩ := stableIncidence G.charts O P L ω B hB hn
  refine ⟨ε,r,fun i => ?_⟩
  obtain ⟨c,hc,hj⟩ := h i
  refine ⟨c,hc,fun j => ?_⟩
  obtain ⟨f,hf,he⟩ := hj j
  exact ⟨f,hf,fun z => frame_model G n j f z _ he⟩

open DiskModel (base)
open FibreSectionModel.Layer (word_axis)

theorem modelRepresentative (n : ℕ) (hn : 0 < n) (j : CellAt X (n+1))
    (c : skeletalPair X n ⟶ quotientPair (DP n)) (f : CubeDegree.self.{u} (n+1))
    (hf : IsCollar G.charts (fromQuot G.charts c j) f)
    (z : M.constant) (m : ℕ)
    (a : Maps (stage (src p l b (n+1) j) m) (stage (dst q k b (n+1) j) m))
    (ha : (frame G (n+1) j).symm z =
      cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m a) :
    let x := point (n+1) j
    let A := G.diskAction (n+1) j
    let R := A.reduction
    let U := domain p x (n+1) l
    let V := rangeObj q x (n+1) k
    let D := stage (F p x) l
    let E := stage (F q x) k
    let r := neg (n+1) b
    let s := pos (n+1) b
    ∃ (g : Maps (stage (stage U r) m) (stage (stage V s) m))
      (read : C((stage (stage V s) m).total,(stage (stage E s) m).total)),
      A.trivialize (model G n j f z) = cls (D := stage U r) (E := stage V s) m g ∧
      (∀ u v w y, read (atWord (stage V s) m u (atWord V s v
        (atWord (fibreCone (fixed q x (n+1))) k w y))) =
        atWord (stage E s) m u (atWord E s v (atWord (F q x) k w (R.right.read y)))) ∧
      (∀ u v y, read (g.map (atWord (stage U r) m u (atWord U r v
        ((includeBase (DiskCoordinates.flat p x (n+1) l) (rim (n+1))).map y)))) =
          base (stage (stage E s) m)) ∧
      ∀ u v t y, read (g.map (atWord (stage U r) m u (atWord U r v
        (cylinder (DiskCoordinates.flat p x (n+1) l) (rim (n+1)) (t,y))))) =
          a.map (atWord (stage (stage D (n+1)) r) m u (atWord (stage D (n+1)) r v
            ((stage D n).latitude (t, readQuot G.charts D hn
              (attachingCollapse c j ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩) (R.src y.val))))) := by
  intro x A R U V D E r s
  let v := endMap D (Nat.succ_pos n) f
  obtain ⟨w,hw,ew⟩ := P.formula (stage E s) (O.liftMap v r) m a
  obtain ⟨g,read,hg,hr,eg⟩ := R.action m w
  refine ⟨g,read,?_,hr,?_,?_⟩
  · unfold model unframeDisk
    rw [AddEquiv.trans_apply, AddEquiv.apply_symm_apply,ha]
    exact (congrArg R.adj hw).trans hg
  · intro u v' y
    refine (eg u v' _).trans ((ew _).trans ?_)
    erw [liftWord,liftWord,R.piece,(endMap_collar G.charts D hn c j hf).1]
    unfold base
    erw [word_axis,word_axis]
    exact a.based _
  · intro u v' t y
    refine (eg u v' _).trans ((ew _).trans ?_)
    erw [liftWord,liftWord,R.edge,(endMap_collar G.charts D hn c j hf).2]

end FaceModel

namespace BareFace
open FibreStableCone
open FibreSectionModel.Layer (lat_ind loc_ind word_axis)
variable {X : TopCat.{u}} {D E F G : Sectioned X}
  (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

lemma pull_post (i : Maps D E) (f : Maps F G) (x : ab O E F) :
    SectionDegree.pull O P G i (post O E f x) = post O D f (SectionDegree.pull O P F i x) := by
  change Stable E F ∅ at x
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨m,a⟩ := x
    obtain ⟨b,hb,eb⟩ := P.formula F i m a
    obtain ⟨c,hc,ec⟩ := P.formula G i m (comp (O.liftMap f m) a)
    have e : c = comp (O.liftMap f m) b := by
      apply extMap
      intro z
      exact (ec z).trans (congrArg (O.liftMap f m).map (eb z).symm)
    exact ((congrArg (SectionDegree.pull O P G i) (post_cls O f m a)).trans
      (hc.trans (congrArg (cls (D := D) (E := G) m) e))).trans
      ((congrArg (post O D f) hb).trans (post_cls O f m b)).symm

lemma align_post (D : Sectioned X) (f : Maps E F) (a b c d : ℕ) (h : Step a b c d)
    (x : ab O (stage D a) (stage E b)) :
    align O L D F a b c d h (post O (stage D a) (O.liftMap f b) x) =
      post O (stage D c).suspend (O.liftMap f d) (align O L D E a b c d h x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [align]
    rfl
  · let e : ab O (stage D a).suspend (stage E b).suspend ≃+ ab O (stage D a) (stage E b) :=
      L.drop _ _ ∅
    let g : ab O (stage D a).suspend (stage F b).suspend ≃+ ab O (stage D a) (stage F b) :=
      L.drop _ _ ∅
    have he : a ≠ a+1 := by omega
    simp only [align,dite_eq_right he]
    change g.symm _ = post O _ (O.liftMap f (b+1)) (e.symm x)
    apply g.injective
    rw [AddEquiv.apply_symm_apply,step_eq]
    exact (congrArg (post O (stage D a) (O.liftMap f b)) (e.apply_symm_apply x).symm).trans
      (natural O L (stage D a) (O.liftMap f b) (e.symm x)).symm

lemma word_cases (D : Sectioned X) (m : ℕ) (y : (stage D m).total) :
    ∃ (w : Word m) (z : D.total), y = atWord D m w z := by
  induction m with
  | zero => exact ⟨(),y,rfl⟩
  | succ m ih =>
    revert y
    refine lat_ind (stage D m) ?_ ?_
    · intro x
      obtain ⟨w,z,hz⟩ := ih ((stage D m).sec x)
      exact ⟨(0,w),z,(axis (stage D m) 0 x).symm.trans (congrArg (fun a => (stage D m).latitude (0,a)) hz)⟩
    · intro t y
      obtain ⟨w,z,rfl⟩ := ih y
      exact ⟨(t,w),z,rfl⟩

variable {O P L} {A B C : Set X} {h : A ⊆ B} {g : B ⊆ C} {r : ℤ}
  (s : Comparison O P L D E h r) (t : Comparison O P L D E g (r+1))
  (s' : Comparison O P L D F h r) (t' : Comparison O P L D F g (r+1))

lemma face_eq : face s t = face s' t' := by
  apply extMap
  intro y
  obtain ⟨w,z,rfl⟩ := word_cases (localObj D g) (-(r+1)).toNat y
  revert z
  refine loc_ind D g ?_ ?_ ?_
  · intro x
    rw [word_axis,(face s t).based,(face s' t').based]
  · intro z
    rw [face_piece,face_piece]
  · intro u z
    rw [face_edge,face_edge]

lemma face_post (f : Maps E F) (x : degree O (localObj D h) E r) :
    facePull s' t' (post O (stage (localObj D h) (-r).toNat) (O.liftMap f r.toNat) x) =
      post O (stage (localObj D g) (-(r+1)).toNat) (O.liftMap f (r+1).toNat)
        (facePull s t x) := by
  unfold facePull
  rw [face_eq s' t' s t]
  exact (congrArg (SectionDegree.pull O P (stage F (r+1).toNat) (face s t))
    (align_post O L (localObj D h) f _ _ _ _ (indices r) x)).trans
      (pull_post O P (face s t) (O.liftMap f (r+1).toNat) _)

variable [CWStructure X]

theorem localD_post (s₀ : Comparisons O P L D E) (s₁ : Comparisons O P L D F)
    (f : Maps E F) (a r c v : ℤ) (ha : a+1=c) (hr : r+1=v)
    (x : localGroup O D E a r) :
    localD s₁ a r c v ha hr
      (post O (stage (localObj D (stepIncl a)) (-r).toNat) (O.liftMap f r.toNat) x) =
    post O (stage (localObj D (stepIncl c)) (-v).toNat) (O.liftMap f v.toNat)
      (localD s₀ a r c v ha hr x) := by
  subst c v
  exact face_post (s₀ a r) (s₀ (a+1) (r+1)) (s₁ a r) (s₁ (a+1) (r+1)) f x

variable {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} (W : ProductData T b)

def rawD (s₀ : Comparisons O P L (source p l unitParam) (bare q k)) (b : ℤ) (n : ℕ) :
    rawRow O p q k l b n →+ rawRow O p q k l b (n+1) :=
  localD s₀ _ _ _ _ (by omega) (by omega)

theorem row_natural (s₀ : Comparisons O P L (source p l unitParam) (bare q k))
    (n : ℕ) (x : localRow O p q k l b n) :
    W.changeTarget (n+1) (rowD W.comparisons b n x) = rawD s₀ b n (W.changeTarget n x) := by
  apply (W.changeTarget (n+1)).symm.injective
  rw [AddEquiv.symm_apply_apply,W.changeTarget_inv]
  have e := localD_post s₀ W.comparisons (O.liftMap (unitMap (fibreCone q)) k)
    n (n-b) (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-b) (by omega) (by omega) (W.changeTarget n x)
  refine Eq.trans ?_ e
  apply congrArg (rowD W.comparisons b n)
  exact (W.changeTarget n).symm_apply_apply x |>.symm.trans
    (W.changeTarget_inv n (W.changeTarget n x))

variable {M : Coordinates (mapsAt O p q k l b)} (G : GeometricCoordinates T M)

def rawEquiv (n : ℕ) : coIndex T.C b n ≃+ rawRow O p q k l b n :=
  (W.row n).trans (W.changeTarget n)

def rawDiskAt (n : ℕ) (i : CellAt X n) :
    rawRow O p q k l b n →+ diskCo O p q k l b n i :=
  (W.rawDisk n i).toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom _ i).comp (W.raw n).toAddMonoidHom)

lemma rawEquiv_apply (n : ℕ) (i : CellAt X n) (x : coIndex T.C b n) :
    rawDiskAt W n i (rawEquiv W n x) = W.product n x i :=
  (W.restriction n x i).symm

lemma differential (s₀ : Comparisons O P L (source p l unitParam) (bare q k))
    (n : ℕ) (x : coIndex T.C b n) :
    rawEquiv W (n+1) (coFirst T.C b n x) = rawD s₀ b n (rawEquiv W n x) := by
  simp only [rawEquiv,AddEquiv.trans_apply,W.face_eq,row_natural W s₀]

def rawColumn (n : ℕ) (i : CellAt X n) (z : M.constant) :=
  rawEquiv G.data n ((G.a n).symm (Pi.single i z))

lemma column_iff (n : ℕ) (i : CellAt X n) (z : M.constant)
    (x : rawRow O p q k l b n) :
    x = rawColumn G n i z ↔ ∀ r : CellAt X n,
      rawDiskAt G.data n r x = FaceModel.unframeDisk G n r
        ((FaceModel.frame G n r).symm ((Pi.single i z : CellAt X n → M.constant) r)) := by
  have eval (r : CellAt X n) :
      rawDiskAt G.data n r (rawColumn G n i z) = FaceModel.unframeDisk G n r
        ((FaceModel.frame G n r).symm ((Pi.single i z : CellAt X n → M.constant) r)) := by
    unfold rawColumn
    rw [rawEquiv_apply,G.inverse]
    rfl
  refine ⟨by rintro rfl; exact eval,fun h => ?_⟩
  apply (G.data.raw n).injective
  funext r
  apply (G.data.rawDisk n r).injective
  exact (h r).trans (eval r).symm

lemma entry_iff (s₀ : Comparisons O P L (source p l unitParam) (bare q k))
    (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) (z y : M.constant) :
    G.a (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j = y ↔
      rawDiskAt G.data (n+1) j (rawD s₀ b n (rawColumn G n i z)) =
        G.data.product (n+1) ((G.a (n+1)).symm (Pi.single j y)) j := by
  unfold rawColumn
  rw [← differential,rawEquiv_apply]
  let r := G.diskAction (n+1) j
  let x := point (n+1) j
  let e := r.shift.trans ((M.atSite x).trans (M.frame x))
  rw [← e.injective.eq_iff]
  have h (a : coIndex T.C b (n+1)) : e (G.data.product (n+1) a j) = G.a (n+1) a j :=
    (G.eval _ _ _).symm
  simp only [h,AddEquiv.apply_symm_apply,Pi.single_eq_same]

def reading (n : ℕ) (i : CellAt X n) (x : rawRow O p q k l b n) :=
  (G.diskAction n i).trivialize (rawDiskAt G.data n i x)

lemma reading_cls (n : ℕ) (i : CellAt X n) (m : ℕ)
    (f : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m)) :
    let A := G.diskAction n i
    let y := point n i
    let g := (((localChart n (source p l unitParam) i).iterate (neg n b)).iterate m).read
        ((((coneChange q (chart n i)).iterate k).iterate (pos n b)).iterate m) f
    let d := O.liftMap (O.liftMap (O.liftMap A.d k) (pos n b)) m
    let u := O.liftMap (O.liftMap (G.data.relativeSource n i) (neg n b)) m
    let v := O.liftMap (O.liftMap A.rel (neg n b)) m
    reading G n i (cls (D := rowSource p l b n) (E := stage (bare q k) (pos n b)) m f) =
      cls (D := stage (domain p y n l) (neg n b)) (E := stage (rangeObj q y n k) (pos n b))
        m (comp d (comp (comp g u) v)) := by
  intro A y g d u v
  let e := cls (D := rowSource p l b n) (E := stage (bare q k) (pos n b)) m f
  have h := rawTrivialization G n i ((G.data.changeTarget n).symm e)
  dsimp only at h
  rw [AddEquiv.apply_symm_apply] at h
  refine h.trans ?_
  have raw : G.data.raw n e i =
      cls (D := stage (obj (graphDom p l n i) (rim n)) (neg n b))
        (E := stage (bare (cp q (chart n i)) k) (pos n b)) m g := G.data.raw_cls n i m f
  rw [raw]
  let R := stage (bare (cp q (chart n i)) k) (pos n b)
  obtain ⟨a,ha,ea⟩ := P.formula R (O.liftMap (G.data.relativeSource n i) (neg n b)) m g
  have eq : a = comp g u := extMap ea
  subst a
  obtain ⟨a,ha',ea⟩ := P.formula R (O.liftMap A.rel (neg n b)) m (comp g u)
  have eq : a = comp (comp g u) v := extMap ea
  subst a
  erw [ha,ha']
  exact post_cls O _ _ _

end BareFace
namespace Latitude
open FibreStableCone StableAction DiskModel
open FibreSectionModel.Layer (trComp)
variable {D E : DiskModel.Pointed.{u}}

def exchange (D : DiskModel.Pointed.{u}) :=
  comp (reflection D.suspend) (turn D)

lemma exchange_apply (s t : I) (z : D.total) :
    (exchange D).map (square D s t z) = square D t s z := by
  change (reflection D.suspend).map (rotation D (1,square D s t z)) = _
  rw [rotationOne]
  change square D (unitInterval.symm (unitInterval.symm t)) s z = _
  rw [unitInterval.symm_symm]

def shuffle (D : DiskModel.Pointed.{u}) :
    ∀ m, Maps (stage D.suspend m) (stage D m).suspend
  | 0 => ident D.suspend
  | m+1 => comp (exchange (stage D m)) (up (shuffle D m))

lemma shuffle_apply (m : ℕ) (w : Word m) (s : I) (z : D.total) :
    (shuffle D m).map (atWord D.suspend m w (D.latitude (s,z))) =
      (stage D m).latitude (s,atWord D m w z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (exchange (stage D m)).map ((up (shuffle D m)).map
      ((stage D.suspend m).latitude (w.1,atWord D.suspend m w.2 (D.latitude (s,z))))) = _
    rw [up_lat,ih]
    exact exchange_apply _ _ _

variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

include P in
lemma exchange_neg (D : DiskModel.Pointed.{u}) :
    classOf O (exchange D) = -classOf O (ident D.suspend.suspend) := by
  have h : Track (reflection D.suspend) (exchange D) :=
    trComp (turnTrack D) (reflection D.suspend) (ident _)
  refine (Quot.sound (Move.track (n := 0) h)).symm.trans ?_
  refine Eq.trans ?_ (pull_reflection O P (classOf O (ident D.suspend.suspend)))
  obtain ⟨g,hg,eg⟩ := P.formula D.suspend.suspend (reflection D.suspend) 0
    (ident D.suspend.suspend)
  rw [O.start] at eg
  exact (congrArg (classOf O) (show g = reflection D.suspend from extMap eg)).symm.trans hg.symm

private lemma rename_step {A B : DiskModel.Pointed.{u}} (h : A = B)
    (h' : A.suspend = B.suspend) (f : Maps A B) (g : Maps B.suspend B.suspend) :
    renameMap h' rfl (comp g (up f)) = comp g (up (renameMap h rfl f)) := by
  cases h
  rfl

include P L in
lemma shuffle_scalar (D : DiskModel.Pointed.{u}) (m : ℕ) :
    classOf O (renameMap (tail_eq D m) rfl (shuffle D m)) =
      ((-1 : ℤ)^m) • classOf O (ident (stage D m).suspend) := by
  induction m with
  | zero => rw [pow_zero,one_zsmul]; rfl
  | succ m ih =>
    let A := (stage D m).suspend
    let g := exchange (stage D m)
    let f : Maps A A := renameMap (tail_eq D m) rfl (shuffle D m)
    have e := scaled_up O L f _ ih
    let F : ab O A.suspend A.suspend →+ ab O A.suspend A.suspend := post O A.suspend g
    have u := congrArg F e
    have hp (a : Maps A.suspend A.suspend) :
        F (classOf O a) = classOf O (comp g a) :=
      (post_cls O g (F := A.suspend) 0 a).trans (by rw [O.start]; rfl)
    rw [map_zsmul,hp,hp,show comp g (ident A.suspend) = exchange (stage D m) from rfl,
      exchange_neg O P] at u
    rw [shuffle,rename_step (tail_eq D m) (tail_eq D (m+1)),pow_succ,mul_smul,neg_one_smul]
    exact u

private lemma pull_rename {A B C : DiskModel.Pointed.{u}} (h : A = B) (f : Maps A B)
    (x : ab O B C) :
    reindex O h rfl (SectionDegree.pull O P C f x) =
      SectionDegree.pull O P C (renameMap h rfl f) x := by
  cases h
  rfl

include L in
lemma shuffle_pull (m : ℕ) (x : ab O (stage D m).suspend E) :
    reindex O (tail_eq D m) rfl (SectionDegree.pull O P E (shuffle D m) x) =
      ((-1 : ℤ)^m) • x := by
  erw [pull_rename O P (tail_eq D m) (shuffle D m) x]
  exact pull_scalar O P L _ _ (shuffle_scalar O P L D m) x

private lemma reindex_chain {A B C F G : DiskModel.Pointed.{u}}
    (h : A = B) (k : B = C) (l : F = G) (x : ab O A F) :
    reindex O (h.trans k) l x = reindex O k l (reindex O h rfl x) := by
  cases h
  cases k
  cases l
  rfl

private lemma drop_reindex {A B C F : DiskModel.Pointed.{u}} (h : A = B) (k : C = F)
    (h' : A.suspend = B.suspend) (k' : C.suspend = F.suspend) (x : ab O A C) :
    let e : ab O A.suspend C.suspend ≃+ ab O A C := L.drop A C ∅
    L.drop B F ∅ (reindex O h' k' (e.symm x)) = reindex O h k x := by
  cases h
  cases k
  exact AddEquiv.apply_symm_apply (show ab O A.suspend C.suspend ≃+ ab O A C from L.drop A C ∅) x

lemma align_cancel {A B : DiskModel.Pointed.{u}} {a b c d i j : ℕ} (s : Step a b c d)
    (offset : ℕ) (hb : offset ≤ b) (hi : i = b - offset) (hj : j = d - offset)
    (u : stage D a = stage A i) (v : stage E b = stage B i)
    (u' : stage D.suspend c = stage A j) (v' : stage E d = stage B j)
    (x : ab O (stage D a) (stage E b)) :
    cancel O L A B j (reindex O u' v'
      (SectionDegree.pull O P (stage E d) (shuffle D c) (align O L D E a b c d s x))) =
      ((-1 : ℤ)^c) • cancel O L A B i (reindex O u v x) := by
  let k : (stage D c).suspend = stage A j := (tail_eq D c).symm.trans u'
  rw [show u' = (tail_eq D c).trans k from rfl,reindex_chain O (tail_eq D c) k,shuffle_pull O P L,map_zsmul,map_zsmul]
  congr 1
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he : j = i := by omega
    cases he
    simp only [align]
    rfl
  · have he : j = i+1 := by omega
    cases he
    have hn : a ≠ a+1 := by omega
    simp only [align,dite_eq_right hn,cancel,AddEquiv.trans_apply]
    exact congrArg (cancel O L A B i) (drop_reindex O L u v k v' x)

end Latitude

namespace FaceModel
open DiskModel FibreStableCone
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
  {D E A B : DiskModel.Pointed.{u}}

def transport (v : Maps A D) (w : Maps E B) : ab O D E →+ ab O A B :=
  (show ab O A E →+ ab O A B from post O A w).comp (SectionDegree.pull O P E v)

lemma cancel_transport (v : Maps A D) (w : Maps E B) (i : ℕ)
    (x : ab O (stage D i) (stage E i)) :
    cancel O L A B i (transport O P (O.liftMap v i) (O.liftMap w i) x) =
      transport O P v w (cancel O L D E i x) := by
  induction i with
  | zero =>
    rw [O.start,O.start]
    rfl
  | succ i ih =>
    let e : ab O (stage D i).suspend (stage E i).suspend ≃+ ab O (stage D i) (stage E i) :=
      L.drop _ _ ∅
    refine Eq.trans ?_ (ih (e x))
    apply congrArg (cancel O L A B i)
    rw [FibreSectionModel.Layer.lift_succ O v,step_eq O w]
    unfold transport
    simp only [AddMonoidHom.comp_apply]
    refine (natural O L (stage A i) (O.liftMap w i) _).trans ?_
    exact congrArg (post O (stage A i) (O.liftMap w i))
      (FibreSectionModel.Layer.naturalDrop O P L (O.liftMap v i) x)

abbrev excess (n : ℕ) (b : ℤ) := pos n b - (-b).toNat

lemma src_eq (D : DiskModel.Pointed.{u}) (l n : ℕ) (b : ℤ) :
    suspended D l n b = stage (stage D (l+b.toNat)) (excess n b) := by
  unfold suspended excess pos neg
  rw [stages,stages,stages]
  congr 1
  omega

lemma dst_eq (E : DiskModel.Pointed.{u}) (k n : ℕ) (b : ℤ) :
    stage (stage E k) (pos n b) = stage (stage E (k+(-b).toNat)) (excess n b) := by
  unfold excess pos
  rw [stages,stages]
  congr 1
  omega

def normalize (D E : DiskModel.Pointed.{u}) (k l n : ℕ) (b : ℤ) :=
  (reindex O (src_eq D l n b) (dst_eq E k n b)).trans (cancel O L _ _ _)

lemma normalize_shuffle (k l n : ℕ) (b : ℤ)
    (x : ab O (suspended D l n b) (stage (stage E k) (pos n b))) :
    normalize O L D E k l (n+1) b
      (SectionDegree.pull O P _ (Latitude.shuffle (stage (stage D l) n) (neg (n+1) b))
        (align O L (stage (stage D l) n) (stage E k) (neg n b) (pos n b)
          (neg (n+1) b) (pos (n+1) b) (by unfold Step neg pos; omega) x)) =
      ((-1 : ℤ)^neg (n+1) b) • normalize O L D E k l n b x :=
  Latitude.align_cancel O P L (D := stage (stage D l) n) (E := stage E k)
    (a := neg n b) (b := pos n b) (c := neg (n+1) b) (d := pos (n+1) b)
    (by unfold Step neg pos; omega) (-b).toNat (by unfold pos; omega) rfl rfl
    (src_eq D l n b) (dst_eq E k n b) (src_eq D l (n+1) b) (dst_eq E k (n+1) b) x

def AtDepth (v : Maps A D) (f : Maps E B) (i : ℕ) : Prop :=
  ∃ (a : E = stage A i) (d : B = stage D i), renameMap a d f = O.liftMap v i

lemma depth_start (v : Maps A D) : AtDepth O v v 0 :=
  ⟨rfl,rfl,(O.start v).symm⟩

lemma AtDepth.more {v : Maps A D} {f : Maps E B} {i : ℕ}
    (h : AtDepth O v f i) (j : ℕ) : AtDepth O v (O.liftMap f j) (i+j) := by
  induction j with
  | zero =>
    rw [O.start]
    exact h
  | succ j ih =>
    obtain ⟨a,d,e⟩ := ih
    refine ⟨congrArg Sectioned.suspend a,congrArg Sectioned.suspend d,?_⟩
    erw [step_eq O f,step_eq O v (i+j)]
    exact (rename_up a d _).trans (congrArg up e)

lemma AtDepth.unique {v : Maps A D} {f : Maps E B} {i : ℕ}
    (h : AtDepth O v f i) (g : Maps E B) (h' : AtDepth O v g i) : f = g := by
  obtain ⟨a,d,e⟩ := h
  obtain ⟨_,_,e'⟩ := h'
  have : renameMap a d f = renameMap a d g := e.trans e'.symm
  subst E B
  exact this

lemma depth_rename {C F : DiskModel.Pointed.{u}} {v : Maps A D} {f : Maps E B} {i : ℕ}
    (h : AtDepth O v f i) (a : E = C) (d : B = F) :
    AtDepth O v (renameMap a d f) i := by
  cases a
  cases d
  exact h

lemma transport_reindex {A' B' D' E' : DiskModel.Pointed.{u}} (a : A = A') (d : D = D')
    (e : E = E') (b : B = B') (v : Maps A D) (w : Maps E B) (x : ab O D E) :
    reindex O a b (transport O P v w x) =
      transport O P (renameMap a d v) (renameMap e b w) (reindex O d e x) := by
  cases a
  cases d
  cases e
  cases b
  rfl

lemma normalize_transport (k l n : ℕ) (b : ℤ) (v : Maps A D) (w : Maps E B)
    (x : ab O (suspended D l n b) (stage (stage E k) (pos n b))) :
    normalize O L A B k l n b
      (transport O P (O.liftMap (O.liftMap (O.liftMap v l) n) (neg n b))
        (O.liftMap (O.liftMap w k) (pos n b)) x) =
      transport O P (O.liftMap v (l+b.toNat)) (O.liftMap w (k+(-b).toNat))
        (normalize O L D E k l n b x) := by
  unfold normalize
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,
    transport_reindex O P _ (src_eq D l n b) (dst_eq E k n b),
    ← cancel_transport O P L]
  have hv := depth_rename O ((((depth_start O v).more O l).more O n).more O (neg n b))
    (src_eq A l n b) (src_eq D l n b)
  have hw := depth_rename O (((depth_start O w).more O k).more O (pos n b))
    (dst_eq E k n b) (dst_eq B k n b)
  rw [show 0 + l + n + neg n b = 0 + (l+b.toNat) + excess n b by unfold neg excess pos; omega] at hv
  rw [show 0 + k + pos n b = 0 + (k+(-b).toNat) + excess n b by unfold excess pos; omega] at hw
  rw [hv.unique O _ (((depth_start O v).more O (l+b.toNat)).more O (excess n b)),
      hw.unique O _ (((depth_start O w).more O (k+(-b).toNat)).more O (excess n b))]

section
variable {O P L} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

lemma frame_apply (n : ℕ) (i : CellAt X n) (a : ab O (src p l b n i) (dst q k b n i)) :
    frame G n i a = M.frame (point n i) (M.atSite (point n i)
      (normalize O L (F p (point n i)) (F q (point n i)) k l n b a)) := rfl

abbrev alignedSrc (p : C(U,X)) (l : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :=
  (stage (stage (stage (F p (point n i)) l) n) (neg (n+1) b)).suspend

abbrev alignedDst (q : C(V,X)) (k : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :=
  stage (stage (F q (point n i)) k) (pos (n+1) b)

def aligned (n : ℕ) (i : CellAt X n) (z : M.constant) :
    ab O (alignedSrc p l b n i) (alignedDst q k b n i) :=
  align O L (stage (stage (F p (point n i)) l) n) (stage (F q (point n i)) k)
    (neg n b) (pos n b) (neg (n+1) b) (pos (n+1) b) (by unfold Step neg pos; omega)
    ((frame G n i).symm z)

variable (tr : mapTransport O P p q k l b M)
  (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1))
  (γ : Path (point n i) (point (n+1) j))
  (v : Square (atPoint p (point (n+1) j)) (atPoint p (point n i)))
  (w : Square (atPoint q (point n i)) (atPoint q (point (n+1) j)))
  (hv : Along p γ.symm v) (hw : Along q γ w)

include tr hv hw in
theorem frame_transport (z : M.constant) :
    frame G (n+1) j
      (transport O P
        (O.liftMap (O.liftMap (O.liftMap (ptMap v.map) l) (n+1)) (neg (n+1) b))
        (O.liftMap (O.liftMap (ptMap w.map) k) (pos (n+1) b))
        (SectionDegree.pull O P _ (Latitude.shuffle (stage (stage (F p (point n i)) l) n)
          (neg (n+1) b)) (aligned G n i z))) =
      ((-1 : ℤ)^neg (n+1) b) • z := by
  rw [frame_apply,normalize_transport]
  unfold aligned
  erw [normalize_shuffle,map_zsmul,map_zsmul,map_zsmul]
  congr 1
  exact (frameAlong M tr γ v w hv hw _).trans ((frame G n i).apply_symm_apply z)

include tr hv hw in
theorem transportedRepresentative (z : M.constant) (m : ℕ)
    (a : Maps (stage (alignedSrc p l b n i) m) (stage (alignedDst q k b n i) m))
    (ha : aligned G n i z =
      cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m a) :
    let r := neg (n+1) b
    let s := pos (n+1) b
    let D := stage (F p (point n i)) l
    let A := stage (F p (point (n+1) j)) l
    let W := O.liftMap (O.liftMap (O.liftMap (ptMap w.map) k) s) m
    ∃ g : Maps (stage (src p l b (n+1) j) m) (stage (dst q k b (n+1) j) m),
      (frame G (n+1) j).symm (((-1 : ℤ)^r) • z) =
        cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m g ∧
      ∀ u h t y, g.map (atWord (stage (stage A (n+1)) r) m u
        (atWord (stage A (n+1)) r h ((stage A n).latitude (t,y)))) =
      W.map (a.map (atWord (alignedSrc p l b n i) m u
        ((stage (stage D n) r).latitude
          (t,atWord (stage D n) r h ((O.liftMap (O.liftMap (ptMap v.map) l) n).map y))))) := by
  intro r s D A W
  let f := Latitude.shuffle (stage D n) r
  let V := O.liftMap (O.liftMap (O.liftMap (ptMap v.map) l) (n+1)) r
  let B := alignedDst q k b n i
  obtain ⟨a',he,ea⟩ := P.formula B f m a
  obtain ⟨a'',he',ea'⟩ := P.formula B V m a'
  refine ⟨comp W a'',?_,?_⟩
  · rw [← frame_transport G tr n i j γ v w hv hw z,AddEquiv.symm_apply_apply,ha]
    unfold transport
    simp only [AddMonoidHom.comp_apply]
    erw [he,he']
    exact post_cls O _ m a''
  · intro u h t y
    apply congrArg W.map
    refine (ea' _).trans ((ea _).trans ?_)
    unfold V f
    erw [liftWord,liftWord,liftWord,O.step (O.liftMap (ptMap v.map) l) n,Latitude.shuffle_apply]

end
end FaceModel

namespace FixedReading
open DiskModel JointGeometry.Spectra.Specs
variable {p : C(U,X)} {x : X} {n : ℕ}

def chartTriv (R : Reader p x n) : Triv (fibreCone (fixed p x n)) (F p x) := by
  let Q := fixed p x n
  let Y := fibreCone Q
  let r : C(I × fibre p x,C(disk.{u} n,Y.total)) :=
    ContinuousMap.curry (⟨fun u => radius Q (u.1.1,⟨(u.2,u.1.2.val),u.1.2.property.symm⟩),
      (radius Q).continuous.comp (continuous_fst.fst.prodMk
        ((continuous_snd.prodMk continuous_fst.snd.subtype_val).subtype_mk _))⟩)
  let a := out (atPoint p x) Y.sec (.const _ (centre Q)) r
    (fun z => ContinuousMap.ext fun y => radiusZero Q ⟨(y,z.val),z.property.symm⟩)
    (fun z => ContinuousMap.ext fun y => radiusOne Q ⟨(y,z.val),z.property.symm⟩)
  let W : C(disk.{u} n × (F p x).total,Y.total) :=
    ⟨fun u => (show C(disk.{u} n,Y.total) from a.hom u.2) u.1, (show C(space (atPoint p x),C(disk.{u} n,Y.total)) from
      a.hom).uncurry.continuous.comp continuous_swap⟩
  refine ⟨R.read,W,R.axis,fun y => ?_,fun y => ?_,?_⟩
  · exact gen (atPoint p x) (P := fun z => Y.proj (W (y,z)) = y)
      rfl (fun _ => rfl) (fun _ _ => rfl)
  · exact gen (atPoint p x) (P := fun z => R.read (W (y,z)) = z)
      (R.axis y) (fun _ => R.tip y) (fun t z => R.line t ⟨(y,z.val),z.property.symm⟩)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (y|y)|⟨t,v⟩
      · change W (y,R.read (centre Q y)) = _
        rw [R.tip]; rfl
      · change W (y,R.read (Y.sec y)) = _
        rw [R.axis]; rfl
      · change W (Q v,R.read (radius Q (t,v))) = _
        rw [R.line]; rfl

lemma readWord {Y : TopCat.{u}} [LocallyCompactSpace Y] {A : Sectioned Y}
    {D : DiskModel.Pointed.{u}} (T : Triv A D) (m : ℕ) (w : Word m) (z : A.total) :
    (T.iterate m).read (atWord A m w z) = atWord D m w (T.read z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun y => (stage D m).latitude (w.1,y)) (ih w.2)

def full (R : Reader p x n) (k s m : ℕ) :=
  (((chartTriv R).iterate k).iterate s).iterate m

omit [CWStructure X] in
lemma read_unique (R : Reader p x n) (k s m : ℕ)
    (read : C((stage (stage (rangeObj p x n k) s) m).total,
      (stage (stage (stage (F p x) k) s) m).total))
    (hr : ∀ u v w z, read (atWord (stage (rangeObj p x n k) s) m u
      (atWord (rangeObj p x n k) s v (atWord (fibreCone (fixed p x n)) k w z))) =
        atWord (stage (stage (F p x) k) s) m u (atWord (stage (F p x) k) s v
          (atWord (F p x) k w (R.read z)))) :
    read = (full R k s m).read := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨u,a,rfl⟩ := BareFace.word_cases _ m y
  obtain ⟨v,b,rfl⟩ := BareFace.word_cases _ s a
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ k b
  unfold full
  erw [hr,readWord,readWord,readWord]
  rfl

end FixedReading

namespace FixedReading
open DiskModel
variable {Y : TopCat.{u}} {A B : Sectioned Y} {D : DiskModel.Pointed.{u}}

lemma track (T : Triv B D) (f g : Maps A B) (H : C(I × A.total,D.total))
    (h₀ : ∀ z, H (0,z) = T.read (f.map z))
    (h₁ : ∀ z, H (1,z) = T.read (g.map z))
    (hs : ∀ t y, H (t,A.sec y) = base D) : Track f g := by
  let K := T.write.comp ((A.proj.comp ContinuousMap.snd).prodMk H)
  refine ⟨K,fun z => ?_,fun z => ?_,fun _ _ => T.proj _ _,fun t y => ?_,fun _ _ h => h.elim⟩
  · change T.write (A.proj z,H (0,z)) = _
    rw [h₀,← f.over,T.wr]
  · change T.write (A.proj z,H (1,z)) = _
    rw [h₁,← g.over,T.wr]
  · change T.write (A.proj (A.sec y),H (t,A.sec y)) = _
    rw [A.law,hs,T.axis]

open FaceModel CubeDegree P202Specs.CellularDegrees P202Specs.CellularChains
open P202Specs.GoodPairQuotient (quotientPair)
variable {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

theorem model_of_read (n : ℕ) (hn : 0 < n) (j : CellAt X (n+1))
    (c : skeletalPair X n ⟶ quotientPair (DP n)) (f : CubeDegree.self.{u} (n+1))
    (hf : IsCollar G.charts (fromQuot G.charts c j) f)
    (z : M.constant) (m : ℕ)
    (a : Maps (stage (src p l b (n+1) j) m) (stage (dst q k b (n+1) j) m))
    (ha : (frame G (n+1) j).symm z =
      cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m a) :
    let x := point (n+1) j
    let A := G.diskAction (n+1) j
    let R := A.reduction
    let U := domain p x (n+1) l
    let V := rangeObj q x (n+1) k
    let D := stage (F p x) l
    let E := stage (F q x) k
    let r := neg (n+1) b
    let s := pos (n+1) b
    let read := (full R.right k s m).read
    ∀ g : Maps (stage (stage U r) m) (stage (stage V s) m),
      (∀ u v y, read (g.map (atWord (stage U r) m u (atWord U r v
        ((includeBase (DiskCoordinates.flat p x (n+1) l) (rim (n+1))).map y)))) =
          base (stage (stage E s) m)) →
      (∀ u v t y, read (g.map (atWord (stage U r) m u (atWord U r v
        (cylinder (DiskCoordinates.flat p x (n+1) l) (rim (n+1)) (t,y))))) =
          a.map (atWord (stage (stage D (n+1)) r) m u (atWord (stage D (n+1)) r v
            ((stage D n).latitude (t, readQuot G.charts D hn
              (attachingCollapse c j ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩) (R.src y.val)))))) →
      cls (D := stage U r) (E := stage V s) m g = A.trivialize (model G n j f z) := by
  intro x A R U V D E r s read g hp hc
  obtain ⟨g',read',hg',hr,hp',hc'⟩ := modelRepresentative G n hn j c f hf z m a ha
  have e : read' = read := read_unique R.right k s m read' hr
  rw [e] at hp' hc'
  refine Eq.trans ?_ hg'.symm
  apply congrArg (cls (D := stage U r) (E := stage V s) m)
  apply FibreStableCone.extMap
  intro y
  apply Adj.read_inj (full R.right k s m)
  obtain ⟨u,b',rfl⟩ := BareFace.word_cases _ m y
  obtain ⟨v,d,rfl⟩ := BareFace.word_cases _ r b'
  revert d
  exact FibreSectionModel.Layer.obj_ind _ _ (fun z => (hp u v z).trans (hp' u v z).symm)
    (fun t z => (hc u v t z).trans (hc' u v t z).symm)
end FixedReading
namespace DiskLift
open FibreStableCone
variable {X U Y : TopCat.{u}} {p : C(U,X)} {f g : C(Y,X)} {K : f.Homotopy g}

theorem inverse (hp : Fibration p) {a : Maps (fibreCone (cp p f)) (fibreCone (cp p g))}
    (ha : Lifted p K a) :
    ∃ d : Maps (fibreCone (cp p g)) (fibreCone (cp p f)),
      Lifted p K.symm d ∧ Track (comp d a) (ident _) ∧ Track (comp a d) (ident _) := by
  obtain ⟨s,hs,hL,hc,hr⟩ := ha
  obtain ⟨t,ht,h₁,h₂,_⟩ := ThomFamilies.Change.transportInverse hp K (s := s) ⟨hs,hL⟩
  have es (z) : cp p g (s.total z) = cp p f z := by rw [s.comm,hs]; rfl
  have et (z) : cp p f (t.total z) = cp p g z := by rw [t.comm,ht.1]; rfl
  have e : a = coneMap s.total es := by
    apply extMap
    intro y
    induction y using Quot.ind with
    | _ y =>
      rcases y with (y|y)|⟨u,z⟩
      · exact hc y
      · exact a.based y
      · exact hr u z
  subst a
  exact ⟨coneMap t.total et,⟨t,ht.1,ht.2,fun _ => rfl,fun _ _ => rfl⟩,
    coneInverse s.total es t.total et h₁,coneInverse t.total et s.total es h₂⟩

def path (K : f.Homotopy g) (y : Y) : Path (f y) (g y) where
  toFun t := K (t,y)
  continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
  source' := K.map_zero_left y
  target' := K.map_one_left y

lemma target_fibre {s : Square (cp p f) (cp p g)} (hs : s.base = .id _)
    (u : pullTotal p f) : p (s.total u).val.2 = g u.val.1 := by
  have e : (s.total u).val.1 = u.val.1 := (s.comm u).trans (by rw [hs]; rfl)
  exact (s.total u).property.symm.trans (congrArg g e)

def atFibre {s : Square (cp p f) (cp p g)} (hs : s.base = .id _) (y : Y) :
    Square (atPoint p (f y)) (atPoint p (g y)) where
  base := .id _
  total := ⟨fun z => ⟨(s.total ⟨(y,z.val),z.property.symm⟩).val.2,
      target_fibre hs ⟨(y,z.val),z.property.symm⟩⟩,
    (s.total.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_val.snd.subtype_mk _⟩
  comm _ := rfl

lemma restrict {s : Square (cp p f) (cp p g)} (hs : ThomFamilies.Change.Along K s) (y : Y) :
    Along p (path K y) (atFibre hs.1 y) := by
  obtain ⟨L,h₀,h,h₁⟩ := hs.2
  let u : C(fibre p (f y),pullTotal p f) := ⟨fun z => ⟨(y,z.val),z.property.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  exact ⟨L.comp (ContinuousMap.fst.prodMk (u.comp ContinuousMap.snd)),fun z => h₀ (u z),
    fun t z => h t (u z),fun z => h₁ (u z)⟩

lemma join {x y z : X} {γ : Path x y} {δ : Path y z}
    {a : Square (atPoint p x) (atPoint p y)} {d : Square (atPoint p y) (atPoint p z)}
    (ha : Along p γ a) (hd : Along p δ d) : Along p (γ.trans δ) (d.comp a) := by
  obtain ⟨H,h₀,h,h₁⟩ := ha
  obtain ⟨G,g₀,g,g₁⟩ := hd
  let i := (includePoint p x).total
  let j := (includePoint p y).total.comp a.total
  let k := (includePoint p z).total.comp (d.comp a).total
  let F : i.Homotopy j := ⟨H,h₀,h₁⟩
  let B : j.Homotopy k :=
    ⟨G.comp (ContinuousMap.fst.prodMk (a.total.comp ContinuousMap.snd)),
      fun u => g₀ (a.total u),fun u => g₁ (a.total u)⟩
  refine ⟨(F.trans B).toContinuousMap,(F.trans B).map_zero_left,?_,(F.trans B).map_one_left⟩
  intro t u
  change p ((F.trans B) (t,u)) = _
  rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
  split
  · exact h _ u
  · exact g _ (a.total u)

end DiskLift
namespace DiskLift
open DiskModel FixedReading
variable {X U : TopCat.{u}} {p : C(U,X)} {x y z z' : X}

def matchPoint (e : z = z') : Square (atPoint p z) (atPoint p z') where
  base := .id _
  total := ⟨fun u => ⟨u.val,u.property.trans e⟩,continuous_subtype_val.subtype_mk _⟩
  comm _ := rfl

lemma joinAt (e : z = z') {γ : Path x z} {δ : Path z' y}
    {a : Square (atPoint p x) (atPoint p z)} {d : Square (atPoint p z') (atPoint p y)}
    (ha : Along p γ a) (hd : Along p δ d) :
    Along p ((γ.cast rfl e.symm).trans δ) (d.comp ((matchPoint e).comp a)) := by
  cases e
  exact join ha hd

variable [T2Space X] {n m : ℕ} {f : C(disk.{u} n,X)} {g : C(disk.{u} m,X)}
  (R : Reader p x n) (S : Reader p y m)
  (a : Maps (fibreCone (fixed p x n)) (fibreCone (cp p f)))
  (d : Maps (fibreCone (cp p g)) (fibreCone (fixed p y m)))

abbrev Hits (f : C(disk.{u} n,X)) (g : C(disk.{u} m,X)) :=
  {ij : disk.{u} n × disk.{u} m // f ij.1 = g ij.2}

def send : C(Hits f g × (F p x).total,(fibreCone p).total) :=
  (coneDown p f).comp (a.map.comp ((chartTriv R).write.comp
    ⟨fun v => (v.1.val.1,v.2), continuous_fst.subtype_val.fst.prodMk continuous_snd⟩))

omit [T2Space X] in
lemma send_proj (v : Hits f g × (F p x).total) :
    g v.1.val.2 = (fibreCone p).proj (send (g := g) R a v) := by
  change _ = (fibreCone p).proj (coneDown p f (a.map ((chartTriv R).write (v.1.val.1,v.2))))
  rw [coneDown_proj,a.over,(chartTriv R).proj]
  exact v.1.property.symm

def through : C(Hits f g × (F p x).total,(F p y).total) :=
  S.read.comp (d.map.comp ((coneUp p g).comp
    ⟨fun v => ⟨(v.1.val.2,send R a v),send_proj R a v⟩,
      (continuous_fst.subtype_val.snd.prodMk (send R a (g := g)).continuous).subtype_mk _⟩))

lemma through_eq (u : Hits f g) (v : (F p x).total)
    (w : (fibreCone (cp p g)).total) (hw : (fibreCone (cp p g)).proj w = u.val.2)
    (he : coneDown p g w = send R a (u,v)) :
    through R S a d (u,v) = S.read (d.map w) := by
  refine congrArg (fun t => S.read (d.map t)) ?_
  refine Eq.trans ?_ ((coneChange p g).up_down w)
  exact congrArg (coneUp p g) (Subtype.ext (Prod.ext hw.symm he.symm))

lemma through_base (u : Hits f g) : through R S a d (u,base (F p x)) = base (F p y) := by
  refine (through_eq R S a d u _ ((fibreCone (cp p g)).sec u.val.2) (by rw [Sectioned.law]) ?_).trans
    ((congrArg S.read (d.based _)).trans (S.axis _))
  change (fibreCone p).sec (g u.val.2) =
    coneDown p f (a.map ((chartTriv R).write (u.val.1,base (F p x))))
  rw [(chartTriv R).axis,a.based,← u.property]
  rfl

theorem through_along {H : (ContinuousMap.const (disk.{u} n) x).Homotopy f}
    {K : g.Homotopy (.const _ y)} (ha : Lifted p H a) (hd : Lifted p K d) (u : Hits f g) :
    ∃ v : Square (atPoint p x) (atPoint p y),
      Along p (((path H u.val.1).cast rfl u.property.symm).trans (path K u.val.2)) v ∧
      ∀ z, through R S a d (u,z) = (ptMap v.map).map z := by
  obtain ⟨s,hs,hL,hc,hr⟩ := ha
  obtain ⟨t,ht,hM,hc',hr'⟩ := hd
  have h₁ := restrict (K := H) (s := s) ⟨hs,hL⟩ u.val.1
  have h₂ := restrict (K := K) (s := t) ⟨ht,hM⟩ u.val.2
  refine ⟨_,joinAt u.property h₁ h₂,?_⟩
  refine gen (atPoint p x) ?_ ?_ ?_
  · exact through_base R S a d u
  · intro r
    refine (through_eq R S a d u _ (centre (cp p g) u.val.2) rfl ?_).trans ?_
    · change centre p (g u.val.2) = coneDown p f (a.map (centre (fixed p x n) u.val.1))
      rw [hc,← u.property]
      rfl
    · rw [hc',S.tip]
      rfl
  · intro r z
    let b : pullTotal p (.const (disk.{u} n) x) := ⟨(u.val.1,z.val),z.property.symm⟩
    let c : pullTotal p g := ⟨(u.val.2,(s.total b).val.2),
      u.property.symm.trans (target_fibre hs b).symm⟩
    refine (through_eq R S a d u _ (radius (cp p g) (r,c)) rfl ?_).trans ?_
    · change radius p (r,c.val.2) = coneDown p f (a.map (radius (fixed p x n) (r,b)))
      rw [hr]
      rfl
    · rw [hr',S.line]
      rfl


def throughMap (u : Hits f g) : Maps (F p x) (F p y) where
  map := (through R S a d).comp (ContinuousMap.prodMk (.const _ u) (.id _))
  «over» _ := rfl
  based _ := through_base R S a d u
  vanishes _ h := h.elim

def flip (u : Hits f g) : Hits g f := ⟨(u.val.2,u.val.1),u.property.symm⟩

omit [T2Space X] in
lemma reverse {H : (ContinuousMap.const (disk.{u} n) x).Homotopy f}
    {K : g.Homotopy (.const _ y)} (u : Hits f g) :
    (((path H u.val.1).cast rfl u.property.symm).trans (path K u.val.2)).symm =
      ((path K.symm (flip u).val.1).cast rfl (flip u).property.symm).trans
        (path H.symm (flip u).val.2) := by
  rw [Path.trans_symm]
  ext t
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

end DiskLift

namespace FaceModel
open DiskLift
variable {X U V : TopCat.{u}} [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

theorem hit_frame (tr : mapTransport O P p q k l b M)
    (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1))
    (a : Maps (fibreCone (fixed q (point n i) n)) (fibreCone (cp q (chart n i))))
    (d : Maps (fibreCone (cp p (chart n i))) (fibreCone (fixed p (point n i) n)))
    (ha : Lifted q (G.diskAction n i).K.symm a)
    (hd : Lifted p (G.diskAction n i).K d)
    (u : Hits (chart n i) (chart (n+1) j)) (z : M.constant) :
    let A := G.diskAction n i
    let B := G.diskAction (n+1) j
    let v := throughMap B.reduction.left A.reduction.left B.a d (flip u)
    let w := throughMap A.reduction.right B.reduction.right a B.d u
    frame G (n+1) j
      (transport O P
        (O.liftMap (O.liftMap (O.liftMap v l) (n+1)) (neg (n+1) b))
        (O.liftMap (O.liftMap w k) (pos (n+1) b))
        (SectionDegree.pull O P _ (Latitude.shuffle (stage (stage (F p (point n i)) l) n)
          (neg (n+1) b)) (aligned G n i z))) =
      ((-1 : ℤ)^neg (n+1) b) • z := by
  intro A B v w
  obtain ⟨v',hv,ev⟩ := through_along B.reduction.left A.reduction.left B.a d B.ha hd (flip u)
  obtain ⟨w',hw,ew⟩ := through_along A.reduction.right B.reduction.right a B.d ha B.hd u
  rw [show v = ptMap v'.map from FibreStableCone.extMap ev,
    show w = ptMap w'.map from FibreStableCone.extMap ew]
  refine frame_transport G tr n i j _ v' w' ?_ hw z
  rw [DiskLift.reverse,ContinuousMap.Homotopy.symm_symm]
  exact hv

end FaceModel

open FaceModel CubeDegree FixedReading
open FibreSectionModel.Layer (word_axis)

/-- The upper disk reading is determined on all cylinder points by the
selected attaching collapse. The degree comparison chooses the unit before
any cell, coefficient or disk representative is specified. -/
theorem prove_positiveModel : positiveModel.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M tr G n hn
  obtain ⟨ε,rimPoint,select⟩ := framedIncidence G ω B hB n hn
  refine ⟨ε,fun i j z Y h => ?_⟩
  obtain ⟨c,hc,collars⟩ := select i
  obtain ⟨f,hf,hm⟩ := collars j
  obtain ⟨m,g,read,a,hg,hr,ha,hp',he⟩ := h
  let x := point (n+1) j
  let A := G.diskAction (n+1) j
  let R := A.reduction
  have er := read_unique R.right k (pos (n+1) b) m read hr
  subst read
  have ea : (frame G (n+1) j).symm z =
      cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m a :=
    (frame G (n+1) j).symm_apply_eq.mpr ha.symm
  have ey : Y = model G n j f z := by
    apply A.trivialize.injective
    refine hg.trans (model_of_read G n hn j c f hf z m a ea g hp' ?_)
    intro u v t y
    let e : rim.{u} (n+1) := ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩
    by_cases hit : chart (n+1) j e.val ∈ openCell X n i.val
    · obtain ⟨w,hw⟩ := hit
      let d : disk.{u} n := ULift.up (interiorInclusion n w)
      have hd : chart n i d = chart (n+1) j e.val := hw
      have eq := attachingCollapse_on c j i rimPoint hc e i d hd.symm
      rw [ite_eq_left rfl] at eq
      erw [eq,readQuot_proj]
      exact (he u v t y).2 ⟨(d,e),hd⟩ rfl
    · refine ((he u v t y).1 hit).trans ?_
      erw [attachingCollapse_off c j i rimPoint hc e hit,readQuot_base]
      unfold DiskModel.base
      erw [FibreStableCone.axis,word_axis,word_axis]
      exact (a.based _).symm
  rw [ey,hm z,← G.eval,AddEquiv.apply_symm_apply,Pi.single_eq_same]

end IndexGeometry.TOP08.CellPages.SectionIncidence
