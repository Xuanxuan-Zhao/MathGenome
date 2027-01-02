import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibrePositiveModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibrePositiveColumn

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative DiskCoordinates
universe u
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Assembly
open FibreSectionModel.Layer
variable {X Y : TopCat.{u}} {D E : Sectioned X} {ι : Type u} {F : ι → C(Y,X)}
  {W : ι → Sectioned Y} {Z : ι → Type u}

def Strict {J : Type u} (o : J → D.total) (a : ∀ i, OverMap (F i) (W i) D) (c : ∀ i, Z i → (W i).total) : Prop :=
  ∀ (E : Sectioned X) (v : ∀ i, OverMap (F i) (W i) E),
    (∀ i z, (v i).val (c i z) = E.sec (F i ((W i).proj (c i z)))) →
    ∃ w : Maps D E, (∀ j, w.map (o j) = E.sec (D.proj (o j))) ∧ ∀ i z, w.map ((a i).val z) = (v i).val z

variable {a : ∀ i, OverMap (F i) (W i) D} {c : ∀ i, Z i → (W i).total}
  {O : Operations.{u}}

variable {B : Type u} {o : B → D.total}

lemma Strict.suspend (h : Strict o a c) (J : Adjunction O) :
    Strict (fun z : I × B => D.latitude (z.1,o z.2)) (fun i => (a i).suspend)
      (Z := fun i => I × Z i) (fun i z => (W i).latitude (z.1,c i z.2)) := by
  intro E v hv
  obtain ⟨w,ho,hw⟩ := h (loops E) (fun i => (v i).curry)
    (fun i z => Subtype.ext (ContinuousMap.ext fun t => hv i (t,z)))
  obtain ⟨g,hg⟩ := deloop J w
  refine ⟨g,fun z => (hg z.1 (o z.2)).trans
    (congrArg (fun u : LoopTotal E => u.val z.1) (ho z.2)),fun i => lat_ind (W i) ?_ ?_⟩
  · intro y
    exact (g.based (F i y)).trans ((v i).sec y).symm
  · intro t z
    exact (hg t ((a i).val z)).trans (congrArg (fun u : LoopTotal E => u.val t) (hw i z))

lemma Strict.iterate (h : Strict o a c) (J : Adjunction O) (m : ℕ) :
    Strict (fun z : Word m × B => atWord D m z.1 (o z.2)) (fun i => (a i).iterate m)
      (Z := fun i => Word m × Z i) (fun i z => atWord (W i) m z.1 (c i z.2)) := by
  induction m with
  | zero =>
    intro E v hv
    obtain ⟨g,hg,eg⟩ := h E v (fun i z => hv i ((),z))
    exact ⟨g,fun z => hg z.2,eg⟩
  | succ m ih =>
    intro E v hv
    obtain ⟨g,hg,eg⟩ := ih.suspend J E v (fun i z => hv i ((z.1,z.2.1),z.2.2))
    exact ⟨g,fun z => hg (z.1.1,z.1.2,z.2),eg⟩

variable [CWStructure X] [Finite (Σ m, Cell X m)]
abbrev Wall (D : Sectioned X) (n : ℕ) (i : CellAt X n) :=
  I × Prism.Boundary n (chart n i) D

def wall (D : Sectioned X) (n : ℕ) (i : CellAt X n) (z : Wall D n i) :=
  cylinder (Prism.Dom n (chart n i) D) (rim n) z

theorem strictCharts (D : Sectioned X) (n : ℕ) :
    Strict (fun z : part D (lower X n) => edge D (stepIncl n) (0,z)) (localChart n D) (wall D n) := by
  intro E v hv
  let W (i : CellAt X n) := Prism.Dom n (chart n i) D
  let u (i : CellAt X n) : OverMap (chart n i) (W i) E :=
    ⟨(v i).val.comp (includeBase (W i) (rim n)).map,fun z => (v i).proj _,
      fun y => (v i).sec y⟩
  have hu (i) (z : Prism.Boundary n (chart n i) D) :
      (u i).val z.val = E.sec (chart n i z.val.val.1) :=
    (congrArg (v i).val (cc0 (W i) (rim n) z).symm).trans (hv i (0,z))
  obtain ⟨w,hw⟩ := (diskData D E n).surjective (zeroData n u hu)
  refine ⟨w,fun z => congrArg (fun d : Data D E n => d.H (0,z)) hw,fun i => ?_⟩
  apply obj_ind
  · intro z
    let a : OnDisk D n i :=
      ⟨(z.val.1,⟨z.val.2,z.property ▸ chartUpper n i z.val.1⟩),z.property⟩
    exact congrArg (fun d : Data D E n => d.f i a) hw
  · intro t z
    let b : part D (lower X n) :=
      ⟨z.val.val.2,z.val.property ▸ chartLower n i z.property⟩
    exact (congrArg (fun d : Data D E n => d.H (t,b)) hw).trans
      ((congrArg E.sec z.val.property.symm).trans (hv i (t,z)).symm)

end Assembly
open Topology
namespace Column
open FibreStableCone DiskLift FaceModel
variable {X U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}

lemma continuousLift {H : Type u} [TopologicalSpace H] [LocallyCompactSpace H]
    {D E : Sectioned X} (O : Operations.{u}) (f : H → Maps D E)
    (hf : Continuous fun x : H × D.total => (f x.1).map x.2) (m : ℕ) :
    Continuous fun x : H × (stage D m).total => (O.liftMap (f x.1) m).map x.2 := by
  induction m with
  | zero => simp only [O.start]; exact hf
  | succ m ih =>
    apply (isQuotientMap_quot_mk (r := (stage D m).SuspRel)).continuous_lift_prod_right
    have h₁ : Continuous fun z : H × X => (stage E m).suspend.sec z.2 :=
      (stage E m).suspend.sec.continuous.comp continuous_snd
    have h₂ : Continuous fun z : H × I × (stage D m).total =>
        (stage E m).latitude (z.2.1,(O.liftMap (f z.1) m).map z.2.2) :=
      (stage E m).latitude.continuous.comp (continuous_snd.fst.prodMk
        (ih.comp (continuous_fst.prodMk continuous_snd.snd)))
    apply ((continuous_sumElim.2 ⟨h₁,h₂⟩).comp Homeomorph.prodSumDistrib.continuous).congr
    rintro ⟨h,x|⟨t,z⟩⟩
    · exact ((O.liftMap (f h) (m+1)).based x).symm
    · exact (O.step (f h) m t z).symm

lemma pullClass {A D E : Sectioned X} (O : Operations.{u}) (P : Precomposition O)
    (v : Maps A D) (m : ℕ) (f : Maps (stage D m) (stage E m)) :
    SectionDegree.pull O P E v (cls (D := D) (E := E) m f) =
      cls (D := A) (E := E) m (comp f (O.liftMap v m)) := by
  obtain ⟨g,hg,eg⟩ := P.formula E v m f
  have eq : g = comp f (O.liftMap v m) := extMap eg
  subst g
  exact hg

variable [CWStructure X]
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M) (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1))

def matchHit (h : FaceBoundary.Hit n i j) : Hits (chart n i) (chart (n+1) j) :=
  ⟨(h.val.1,h.val.2.val),h.property⟩

lemma hitContinuous : Continuous (matchHit n i j) :=
  (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.subtype_val).subtype_mk _

lemma hitCompact : CompactSpace (FaceBoundary.Hit n i j) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq ((chart n i).continuous.comp continuous_fst)
    ((chart (n+1) j).continuous.comp continuous_snd.subtype_val)).isCompact

variable (a : Maps (fibreCone (fixed q (point n i) n)) (fibreCone (cp q (chart n i))))
    (d : Maps (fibreCone (cp p (chart n i))) (fibreCone (fixed p (point n i) n)))

def pre (h : FaceBoundary.Hit n i j) :=
  throughMap (G.diskAction (n+1) j).reduction.left (G.diskAction n i).reduction.left
    (G.diskAction (n+1) j).a d (flip (matchHit n i j h))

def after (h : FaceBoundary.Hit n i j) :=
  throughMap (G.diskAction n i).reduction.right (G.diskAction (n+1) j).reduction.right
    a (G.diskAction (n+1) j).d (matchHit n i j h)

def leftMap (h : FaceBoundary.Hit n i j) :=
  O.liftMap (O.liftMap (O.liftMap (pre G n i j d h) l) (n+1)) (neg (n+1) b)

def rightMap (h : FaceBoundary.Hit n i j) :=
  O.liftMap (O.liftMap (after G n i j a h) k) (pos (n+1) b)

variable (m : ℕ) (f : Maps (stage (alignedSrc p l b n i) m) (stage (alignedDst q k b n i) m))

def family (h : FaceBoundary.Hit n i j) :
    Maps (stage (src p l b (n+1) j) m) (stage (dst q k b (n+1) j) m) :=
  comp (O.liftMap (rightMap G n i j a h) m)
    (comp (comp f (O.liftMap (Latitude.shuffle (stage (stage (F p (point n i)) l) n)
      (neg (n+1) b)) m)) (O.liftMap (leftMap G n i j d h) m))

lemma familyContinuous :
    Continuous fun w : FaceBoundary.Hit n i j × (stage (src p l b (n+1) j) m).total =>
      (family G n i j a d m f w.1).map w.2 := by
  let := hitCompact n i j
  let A := G.diskAction n i
  let B := G.diskAction (n+1) j
  have hv : Continuous fun w : FaceBoundary.Hit n i j × (F p (point (n+1) j)).total =>
      (pre G n i j d w.1).map w.2 := by
    have h : Continuous fun h => flip (matchHit n i j h) :=
      (hitContinuous n i j).subtype_val.snd.prodMk (hitContinuous n i j).subtype_val.fst
        |>.subtype_mk _
    exact (through B.reduction.left A.reduction.left B.a d).continuous.comp
      ((h.comp continuous_fst).prodMk continuous_snd)
  have hw : Continuous fun w : FaceBoundary.Hit n i j × (F q (point n i)).total =>
      (after G n i j a w.1).map w.2 :=
    (through A.reduction.right B.reduction.right a B.d).continuous.comp
      (((hitContinuous n i j).comp continuous_fst).prodMk continuous_snd)
  have hv₁ := continuousLift O (pre G n i j d) hv l
  have hv₂ := continuousLift O (fun h => O.liftMap (pre G n i j d h) l) hv₁ (n+1)
  have hv₃ := continuousLift O (fun h => O.liftMap (O.liftMap (pre G n i j d h) l) (n+1)) hv₂ (neg (n+1) b)
  have hl := continuousLift O (leftMap G n i j d) hv₃ m
  have hw₁ := continuousLift O (after G n i j a) hw k
  have hw₂ := continuousLift O (fun h => O.liftMap (after G n i j a h) k) hw₁ (pos (n+1) b)
  have hr := continuousLift O (rightMap G n i j a) hw₂ m
  let mid := comp f (O.liftMap (Latitude.shuffle (stage (stage (F p (point n i)) l) n) (neg (n+1) b)) m)
  have hc := mid.map.continuous.comp hl
  have hc₂ := hr.comp ((continuous_fst (X := FaceBoundary.Hit n i j) (Y := (stage (src p l b (n+1) j) m).total)).prodMk hc)
  exact hc₂

lemma familyFrame (tr : mapTransport O P p q k l b M)
    (ha : Lifted q (G.diskAction n i).K.symm a)
    (hd : Lifted p (G.diskAction n i).K d) (z : M.constant)
    (hf : aligned G n i z = cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m f)
    (h : FaceBoundary.Hit n i j) :
    frame G (n+1) j (cls (D := src p l b (n+1) j) (E := dst q k b (n+1) j) m
      (family G n i j a d m f h)) = ((-1 : ℤ)^neg (n+1) b) • z := by
  have e := hit_frame G tr n i j a d ha hd (matchHit n i j h) z
  dsimp only [FaceModel.transport,AddMonoidHom.comp_apply] at e
  rw [hf,pullClass,pullClass] at e
  refine Eq.trans (congrArg (frame G (n+1) j) ?_) e
  exact (post_cls O (rightMap G n i j a h) m _).symm

lemma familyValue (h : FaceBoundary.Hit n i j) (u : Word m) (v : Word (neg (n+1) b))
    (t : I) (y : (stage (F p (point (n+1) j)) l).total) :
    let D := stage (F p (point n i)) l
    let A := stage (F p (point (n+1) j)) l
    let r := neg (n+1) b
    let w := G.charts.word n h.val.1
    (family G n i j a d m f h).map (atWord (src p l b (n+1) j) m u
      (atWord (stage A (n+1)) r v ((stage A n).latitude (t,atWord A n w y)))) =
    (O.liftMap (rightMap G n i j a h) m).map
      (f.map (atWord (alignedSrc p l b n i) m u ((stage (stage D n) r).latitude
        (t,atWord (stage D n) r v (atWord D n w ((O.liftMap (pre G n i j d h) l).map y)))))) := by
  intro D A r w
  unfold family leftMap
  simp only [comp,ContinuousMap.comp_apply]
  erw [liftWord,liftWord,liftWord,O.step (O.liftMap (pre G n i j d h) l) n,
    liftWord,Latitude.shuffle_apply]

open BareFace

lemma forwardLocal {D E : Sectioned X} (s : Comparisons O P L D E)
    (a r c v : ℤ) (ha : a+1=c) (hr : r+1=v)
    (x : localGroup O D E a r) (m : ℕ)
    (f : Maps (stage (stage (localObj D (stepIncl a)) (-v).toNat).suspend m)
      (stage (stage E v.toNat) m))
    (hf : align O L (localObj D (stepIncl a)) E (-r).toNat r.toNat (-v).toNat v.toNat
      (by subst v; exact indices r) x =
      cls (D := (stage (localObj D (stepIncl a)) (-v).toNat).suspend)
          (E := stage E v.toNat) m f) :
    ∃ y : Maps (stage (stage (localObj D (stepIncl c)) (-v).toNat) m)
        (stage (stage E v.toNat) m),
      -(localD s a r c v ha hr x) = cls (D := stage (localObj D (stepIncl c)) (-v).toNat)
          (E := stage E v.toNat) m y ∧
      (∀ u w z, y.map (atWord _ m u (atWord _ (-v).toNat w (piece D (stepIncl c) z))) =
        (stage (stage E v.toNat) m).sec (D.proj z.val)) ∧
      ∀ u w t z, y.map (atWord _ m u (atWord _ (-v).toNat w (edge D (stepIncl c) (t,z)))) =
        f.map (atWord _ m u ((stage (localObj D (stepIncl a)) (-v).toNat).latitude
          (t,atWord _ _ w (piece D (stepIncl a) ⟨z.val,by subst c; exact z.property⟩)))) := by
  subst c v
  exact forwardFace (s a r) (s (a+1) (r+1)) x m f hf

lemma negativeReading (s : Comparisons O P L (source p l unitParam) (bare q k))
    (z : M.constant) :
    (G.diskAction (n+1) j).trivialize
      (-(G.data.product (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j)) =
    reading G (n+1) j (-(rawD s b n (rawColumn G n i z))) := by
  unfold reading rawColumn
  rw [← differential,map_neg,map_neg (rawDiskAt G.data (n+1) j),rawEquiv_apply,map_neg]

section
variable {Y : TopCat.{u}} {D E : Sectioned X} {ι : Type u} {F : ι → C(Y,X)}
  {W : ι → Sectioned Y} {Z : ι → Type u}
  {a : ∀ i, OverMap (F i) (W i) D} {c : ∀ i, Z i → (W i).total}

omit [CWStructure X] in
lemma single {B : Type u} {o : B → D.total} (hs : Assembly.Strict o a c) (i : ι) (v : OverMap (F i) (W i) E)
    (hv : ∀ z, v.val (c i z) = E.sec (F i ((W i).proj (c i z)))) :
    ∃ w : Maps D E, (∀ j, w.map (o j) = E.sec (D.proj (o j))) ∧
      (∀ z, w.map ((a i).val z) = v.val z) ∧
      ∀ j, j ≠ i → ∀ z, w.map ((a j).val z) = E.sec (F j ((W j).proj z)) := by
  let V : ∀ j, OverMap (F j) (W j) E := fun j =>
    if h : j = i then h.symm ▸ v else Detection.zeroOver (F j) (W j) E
  have he : V i = v := by simp [V]
  have hn (j : ι) (h : j ≠ i) : V j = Detection.zeroOver (F j) (W j) E :=
    dite_eq_right h
  have hz (j) (z : Z j) : (V j).val (c j z) = E.sec (F j ((W j).proj (c j z))) := by
    by_cases h : j = i
    · subst j
      rw [he,hv]
    · rw [hn j h]
      rfl
  obtain ⟨w,ho,hw⟩ := hs E V hz
  refine ⟨w,ho,fun z => ?_,fun j h z => ?_⟩
  · rw [hw,he]
  · rw [hw,hn j h]
    rfl
end

namespace Collar
open DiskModel CubeDegree JointGeometry.Spectra.Specs
variable {N : ℕ} (C : Charts.{u}) (D : DiskModel.Pointed.{u})

def expand : C(I × disk.{u} N,disk.{u} N) :=
  ⟨fun z => ULift.up ⟨((1+(z.1:ℝ))/2) • vec z.2,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by linarith [z.1.2.1])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [z.1.2.2])).trans (small _)⟩, by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact (((continuous_const.add continuous_fst.subtype_val).div_const _).smul
      (continuous_uliftDown.comp continuous_snd).subtype_val)⟩

lemma expand_zero (x : disk.{u} N) : expand (0,x) = C.inner x := by
  apply vec_inj
  rw [show vec (C.inner x) = (1/2:ℝ) • vec x from C.inner_eq x]
  change ((1 + (0:ℝ))/2) • vec x = _
  rw [add_zero]

lemma expand_one (x : disk.{u} N) : expand (1,x) = x := by
  apply vec_inj
  change ((1 + (1:ℝ))/2) • vec x = _
  norm_num

def label (N : ℕ) : C(disk.{u} N × D.total,(stage D N).total) :=
  (CubeDegree.smash D N).pair.comp ⟨fun x => (diskBox C N x.1,x.2),
    ((diskBox C N).continuous.comp continuous_fst).prodMk continuous_snd⟩

lemma label_word (x : disk.{u} N) (y : D.total) :
    label C D N (x,y) = atWord D N (C.word N x) y := smash_word C N x y

lemma label_rim (x : disk.{u} N) (hx : x ∈ rim N) (y : D.total) :
    label C D N (x,y) = base (stage D N) :=
  (CubeDegree.smash D N).left _ ((wall_iff C N x).mpr hx) y

lemma label_axis (x : disk.{u} N) : label C D N (x,base D) = base (stage D N) :=
  (CubeDegree.smash D N).right _

variable {S : Sectioned (disk.{u} N)} (read : C(I × S.total,D.total))
  (axis : ∀ t x, read (t,S.sec x) = base D)

include axis in
theorem moving :
    ∃ H : C(I × (obj S (rim N)).total,(stage D N).total),
      (∀ s z, H (s,(includeBase S (rim N)).map z) =
        atWord D N (C.word N (expand (s,S.proj z))) (read (s,z))) ∧
      (∀ s t z, H (s,cylinder S (rim N) (t,z)) =
        atWord D N (C.word N (expand (max s t,S.proj z.val))) (read (s,z.val))) ∧
      (∀ s x, H (s,(obj S (rim N)).sec x) = base (stage D N)) ∧
      ∀ t z, H (1,cylinder S (rim N) (t,z)) = base (stage D N) := by
  let A : C(I × I × S.total,(stage D N).total) :=
    (label C D N).comp ⟨fun z => (expand (z.2.1,S.proj z.2.2), read (z.1,z.2.2)),
      (expand.continuous.comp (continuous_snd.fst.prodMk
        (S.proj.continuous.comp continuous_snd.snd))).prodMk
        (read.continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩
  let F : C(I × S.total,(stage D N).total) :=
    A.comp ⟨fun z => (z.1,z.1,z.2),continuous_fst.prodMk continuous_id⟩
  let B : C(I × I × part S (rim N),(stage D N).total) :=
    A.comp ⟨fun z => (z.1,max z.1 z.2.1,z.2.2.val),
      continuous_fst.prodMk ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd.subtype_val)⟩
  let W : C(I × (S.total ⊕ (I × part S (rim N))),(stage D N).total) :=
    ⟨fun z => z.2.elim (fun y => F (z.1,y)) (fun y => B (z.1,y)),
      ((continuous_sumElim.2 ⟨F.continuous,B.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨_,_|_⟩ <;> rfl)⟩
  have ax (s t x) : A (s,t,S.sec x) = base (stage D N) := by
    change label C D N (_,read (s,S.sec x)) = _
    rw [axis,label_axis]
  have endpt (s : I) (z : part S (rim N)) : A (s,1,z.val) = base (stage D N) := by
    change label C D N (expand (1,S.proj z.val),_) = _
    rw [expand_one,label_rim C D _ z.property]
  let H := liftInterval (r := Relative.Rel S (rim N)) W (by
    intro s _ _ h
    cases h with
    | bottom z =>
      change A (s,max s 0,z.val) = A (s,s,z.val)
      rw [max_eq_left (show (0:I) ≤ s from s.2.1)]
    | top z =>
      change A (s,max s 1,z.val) = A (s,s,S.sec _)
      rw [max_eq_right (show s ≤ (1:I) from s.2.2),endpt,ax]
    | axis t x => exact (ax s (max s t) x.val).trans (ax s s x.val).symm)
  refine ⟨H,fun _ _ => label_word C D _ _,fun _ _ _ => label_word C D _ _,fun s => ax s s,?_⟩
  intro t z
  change A (1,max 1 t,z.val) = _
  rw [max_eq_left (show t ≤ (1:I) from t.2.2),endpt]

section
variable (read₀ : C(S.total,D.total))
  (axis₀ : ∀ x, read₀ (S.sec x) = base D)

include axis₀ in
theorem radial :
    ∃ H : C(I × (obj S (rim N)).total,(stage D N).total),
      (∀ s z, H (s,(includeBase S (rim N)).map z) =
        atWord D N (C.word N (expand (s,S.proj z))) (read₀ z)) ∧
      (∀ s t z, H (s,cylinder S (rim N) (t,z)) =
        atWord D N (C.word N (expand (max s t,S.proj z.val))) (read₀ z.val)) ∧
      (∀ s x, H (s,(obj S (rim N)).sec x) = base (stage D N)) ∧
      ∀ t z, H (1,cylinder S (rim N) (t,z)) = base (stage D N) := by
  exact moving C D (S := S) (read₀.comp ContinuousMap.snd) (fun _ => axis₀)
end
end Collar

open DiskModel JointGeometry.Spectra.Specs
open FibreSectionModel.Layer (obj_ind word_axis)
lemma raiseRead {Y : TopCat.{u}} {S : Sectioned Y} {D : DiskModel.Pointed.{u}}
    (H : C(I × S.total,D.total)) (hs : ∀ t x, H (t,S.sec x) = base D) (r : ℕ) :
    ∃ W : C(I × (stage S r).total,(stage D r).total),
      (∀ t x, W (t,(stage S r).sec x) = base (stage D r)) ∧
      ∀ t v z, W (t,atWord S r v z) = atWord D r v (H (t,z)) := by
  induction r with
  | zero => exact ⟨H,hs,fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨W,hw,ew⟩ := ih
    let v : C(I × I × (stage S r).total,(stage D r).suspend.total) :=
      ⟨fun z => (stage D r).latitude (z.2.1,W (z.1,z.2.2)),
        (stage D r).latitude.continuous.comp (continuous_snd.fst.prodMk
          (W.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
    let k := base (stage D r).suspend
    let w : C(I × (Y ⊕ (I × (stage S r).total)),(stage D r).suspend.total) :=
      ⟨fun p => p.2.elim (fun _ => k) (fun z => v (p.1,z)),
        ((continuous_sumElim.2 ⟨continuous_const (y := k),v.continuous⟩).comp
          Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨_,_|_⟩ <;> rfl)⟩
    let K := liftInterval (r := (stage S r).SuspRel) w (by
      intro s _ _ h
      cases h with
      | left z => exact FibreStableCone.lat0 (W (s,z))
      | right z => exact FibreStableCone.lat1 (W (s,z))
      | axis t x =>
        exact (congrArg (fun y => (stage D r).latitude (t,y)) (hw s x)).trans (FibreStableCone.axis _ _ _))
    exact ⟨K,fun _ _ => rfl,fun t u z =>
      congrArg (fun y => (stage D r).latitude (u.1,y)) (ew t u.2 z)⟩

omit [CWStructure X] in
lemma projWord (D : Sectioned X) (r : ℕ) (w : Word r) (z : D.total) :
    (stage D r).proj (atWord D r w z) = D.proj z := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih w.2

lemma viaTrack {Y : TopCat.{u}} {D E : Sectioned Y} {B : DiskModel.Pointed.{u}}
    (W : Triv E B) (e : Maps E E) (he : Track e (ident E))
    (f g : Maps D E) (H : C(I × D.total,B.total))
    (h₀ : ∀ z, H (0,z) = W.read (f.map z))
    (h₁ : ∀ z, W.read (e.map (W.write (D.proj z,H (1,z)))) = W.read (g.map z))
    (hs : ∀ t x, H (t,D.sec x) = DiskModel.base _) : Track f g := by
  obtain ⟨K,k₀,k₁,_,ks,_⟩ := he
  let J : C(I × D.total,B.total) := W.read.comp (K.comp
    (((⟨unitInterval.symm,unitInterval.continuous_symm⟩ : C(I,I)).comp ContinuousMap.fst).prodMk
      (W.write.comp ((D.proj.comp ContinuousMap.snd).prodMk H))))
  refine FixedReading.track W f g J ?_ ?_ ?_
  · intro z
    change W.read (K (unitInterval.symm 0,W.write (D.proj z,H (0,z)))) = _
    rw [unitInterval.symm_zero,k₁]
    exact (W.rw' _ _).trans (h₀ z)
  · intro z
    change W.read (K (unitInterval.symm 1,W.write (D.proj z,H (1,z)))) = _
    rw [unitInterval.symm_one,k₀,h₁]
  · intro t x
    change W.read (K (unitInterval.symm t,W.write (D.proj (D.sec x),H (t,D.sec x)))) = _
    rw [hs,W.axis,ks,W.sec]

lemma lowerClass (path : C(I × (DiskCoordinates.flat p (point n i) n l).total,(stage (F p (point n i)) l).total))
    (ps : ∀ t x, path (t,(DiskCoordinates.flat p (point n i) n l).sec x) = DiskModel.base _)
    (p₀ : ∀ z, path (0,z) = (G.diskAction n i).reduction.src z) (m : ℕ)
    (f : Maps (stage (src p l b n i) m) (stage (dst q k b n i) m)) :
    let x := point n i
    let A := G.diskAction n i
    let R := A.reduction
    let U := domain p x n l
    let V := rangeObj q x n k
    let D := stage (F p x) l
    let E := stage (F q x) k
    let r := neg n b
    let s := pos n b
    let read := (FixedReading.full R.right k s m).read
    ∀ (e : Maps (stage (stage V s) m) (stage (stage V s) m)), Track e (ident _) →
    ∀ g : Maps (stage (stage U r) m) (stage (stage V s) m),
      (∀ u v y, g.map (atWord (stage U r) m u (atWord U r v
        ((includeBase (DiskCoordinates.flat p x n l) (rim n)).map y))) =
        e.map ((FixedReading.full R.right k s m).write
          ((DiskCoordinates.flat p x n l).proj y,f.map (atWord (stage (stage D n) r) m u (atWord (stage D n) r v
          (atWord D n (G.charts.word n ((DiskCoordinates.flat p x n l).proj y)) (path (1,y)))))))) →
      (∀ u v t y, read (g.map (atWord (stage U r) m u (atWord U r v
        (cylinder (DiskCoordinates.flat p x n l) (rim n) (t,y))))) =
          base (stage (stage E s) m)) →
      R.adj (cls (D := src p l b n i) (E := dst q k b n i) m f) =
        cls (D := stage U r) (E := stage V s) m g := by
  intro x A R U V D E r s read e₀ tr g hg eg
  obtain ⟨g',read',e,hr,ef⟩ := R.action m f
  have he : read' = read := FixedReading.read_unique R.right k s m read' hr
  rw [he] at ef
  obtain ⟨H,hp,hc,hs,ht⟩ := Collar.moving (S := DiskCoordinates.flat p x n l) G.charts D path ps
  obtain ⟨W,hw,ew⟩ := raiseRead H hs r
  obtain ⟨J,hj,ej⟩ := raiseRead W hw m
  refine e.trans (Quot.sound (Move.track ?_))
  refine viaTrack (FixedReading.full R.right k s m) e₀ tr g' g (f.map.comp J) ?_ ?_ ?_
  · intro y
    obtain ⟨u,z,rfl⟩ := word_cases _ m y
    obtain ⟨v,a,rfl⟩ := word_cases _ r z
    change f.map (J (0,atWord (stage U r) m u (atWord U r v a))) = _
    erw [ej,ew,ef]
    have h : H (0,a) = R.collapse a := by
      revert a
      apply obj_ind
      · intro y
        erw [hp,Collar.expand_zero G.charts,p₀,R.piece]
      · intro t y
        erw [hc,max_eq_right (show (0:I) ≤ t from t.2.1),p₀,R.edge]
        have h : Collar.expand (t,(DiskCoordinates.flat p x n l).proj y.val) =
            G.charts.outer t ⟨_,y.property⟩ := vec_inj (G.charts.outer_eq t ⟨_,y.property⟩).symm
        rw [h]
    rw [h]
  · intro y
    obtain ⟨u,z,rfl⟩ := word_cases _ m y
    obtain ⟨v,a,rfl⟩ := word_cases _ r z
    change read (e₀.map ((FixedReading.full R.right k s m).write
      ((stage (stage U r) m).proj (atWord (stage U r) m u (atWord U r v a)),
      f.map (J (1,atWord (stage U r) m u (atWord U r v a)))))) = _
    erw [ej,ew]
    revert a
    apply obj_ind
    · intro y
      erw [hp,Collar.expand_one,hg,projWord,projWord]
      rfl
    · intro t y
      erw [ht,eg]
      unfold DiskModel.base
      erw [word_axis,word_axis,f.based,Triv.axis,e₀.based,Triv.sec]
  · intro t y
    exact (congrArg f.map (hj t y)).trans (f.based _)

lemma columnReading (z : M.constant) (x : rawRow O p q k l b n) :
    x = rawColumn G n i z ↔
      reading G n i x = (G.diskAction n i).reduction.adj ((frame G n i).symm z) ∧
      ∀ j, j ≠ i → reading G n j x = 0 := by
  rw [column_iff]
  constructor
  · intro h
    constructor
    · unfold reading
      rw [h,Pi.single_eq_same]
      exact (G.diskAction n i).trivialize.apply_symm_apply _
    · intro j hji
      unfold reading
      rw [h,Pi.single_eq_of_ne hji,map_zero,map_zero,map_zero]
  · rintro ⟨h,h'⟩ j
    apply (G.diskAction n j).trivialize.injective
    by_cases e : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact h.trans ((G.diskAction n i).trivialize.apply_symm_apply _).symm
    · rw [Pi.single_eq_of_ne e,map_zero,map_zero,map_zero]
      exact h' j e

lemma familyCriterion (tr : mapTransport O P p q k l b M)
    (ha : Lifted q (G.diskAction n i).K.symm a)
    (hd : Lifted p (G.diskAction n i).K d) (z : M.constant)
    (hf : aligned G n i z = cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m f)
    (Y : diskCo O p q k l b (n+1) j) :
    let x := point (n+1) j
    let A := G.diskAction (n+1) j
    let R := A.reduction
    let U := domain p x (n+1) l
    let V := rangeObj q x (n+1) k
    let D := stage (F p (point n i)) l
    let E := stage (F q x) k
    let r := neg (n+1) b
    let s := pos (n+1) b
    let read := (FixedReading.full R.right k s m).read
    ∀ g : Maps (stage (stage U r) m) (stage (stage V s) m),
      A.trivialize Y = cls (D := stage U r) (E := stage V s) m g →
      (∀ u v y, read (g.map (atWord (stage U r) m u (atWord U r v
        ((includeBase (DiskCoordinates.flat p x (n+1) l) (rim (n+1))).map y)))) =
          DiskModel.base (stage (stage E s) m)) →
      (∀ u v t (y : part (DiskCoordinates.flat p x (n+1) l) (rim (n+1))),
        let e : rim.{u} (n+1) := ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩
        let out := read (g.map (atWord (stage U r) m u (atWord U r v
          (cylinder (DiskCoordinates.flat p x (n+1) l) (rim (n+1)) (t,y)))))
        (chart (n+1) j e.val ∉ openCell X n i.val → out = DiskModel.base (stage (stage E s) m)) ∧
        ∀ h : FaceBoundary.Hit n i j, h.val.2 = e → out =
          (O.liftMap (rightMap G n i j a h) m).map
            (f.map (atWord (alignedSrc p l b n i) m u ((stage (stage D n) r).latitude
              (t,atWord (stage D n) r v (atWord D n (G.charts.word n h.val.1)
                ((O.liftMap (pre G n i j d h) l).map (R.src y.val)))))))) →
      FaceBoundary.Variable G n i j (((-1 : ℤ)^r) • z) Y := by
  intro x A R U V D E r s read g hg hp hc
  refine ⟨m,g,read,family G n i j a d m f,hg,?_,familyContinuous G n i j a d m f,
    familyFrame G n i j a d m f tr ha hd z hf,hp,?_⟩
  · intro u v w y
    unfold read FixedReading.full
    erw [FixedReading.readWord,FixedReading.readWord,FixedReading.readWord]
    rfl
  · intro u v t y
    exact ⟨(hc u v t y).1,fun h he => ((hc u v t y).2 h he).trans
      (familyValue G n i j a d m f h u v t (R.src y.val)).symm⟩

abbrev layerSource (p : C(U,X)) (l n : ℕ) :=
  localObj (source p l unitParam) (stepIncl n)

def diskRepresentative
    (y : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m)) :=
  let A := G.diskAction n i
  let g := (((localChart n (source p l unitParam) i).iterate (neg n b)).iterate m).read
      ((((coneChange q (chart n i)).iterate k).iterate (pos n b)).iterate m) y
  let d := O.liftMap (O.liftMap (O.liftMap A.d k) (pos n b)) m
  let u := O.liftMap (O.liftMap (G.data.relativeSource n i) (neg n b)) m
  let v := O.liftMap (O.liftMap A.rel (neg n b)) m
  comp d (comp (comp g u) v)

def alignedColumn (z : M.constant) :=
  align O L (layerSource p l n) (bare q k) (neg n b) (pos n b)
    (neg (n+1) b) (pos (n+1) b) (by unfold Step neg pos; omega) (rawColumn G n i z)

lemma upperRepresentative (z : M.constant)
    (F : Maps (stage (stage (layerSource p l n) (neg (n+1) b)).suspend m)
      (stage (stage (bare q k) (pos (n+1) b)) m))
    (hF : alignedColumn G n i z =
        cls (D := (stage (layerSource p l n) (neg (n+1) b)).suspend)
          (E := stage (bare q k) (pos (n+1) b)) m F) :
    let D := source p l unitParam
    let r := neg (n+1) b
    let s := pos (n+1) b
    let A := G.diskAction (n+1) j
    let x := point (n+1) j
    ∃ y : Maps (stage (rowSource p l b (n+1)) m) (stage (stage (bare q k) s) m),
      A.trivialize (-(G.data.product (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j)) =
        cls (D := stage (domain p x (n+1) l) r) (E := stage (rangeObj q x (n+1) k) s)
          m (diskRepresentative G (n+1) j m y) ∧
      (∀ u w z, y.map (atWord _ m u (atWord _ r w (piece D (stepIncl (n+1 : ℕ)) z))) =
        (stage (stage (bare q k) s) m).sec (D.proj z.val)) ∧
      ∀ u w t z, y.map (atWord _ m u (atWord _ r w (edge D (stepIncl (n+1 : ℕ)) (t,z)))) =
        F.map (atWord _ m u ((stage (layerSource p l n) r).latitude
          (t,atWord _ _ w (piece D (stepIncl n)
            ⟨z.val,by simpa only [Nat.cast_add,Nat.cast_one] using z.property⟩)))) := by
  intro D r s A x
  let S := comparisons O P L D (bare q k)
  obtain ⟨y,hy,hp,hc⟩ := forwardLocal S n (n-b) (↑(n+1 : ℕ)) (((n+1 : ℕ) : ℤ)-b)
    (by omega) (by omega) (rawColumn G n i z) m F hF
  refine ⟨y,?_,hp,hc⟩
  refine (negativeReading G n i j S z).trans ?_
  exact (congrArg (reading G (n+1) j) hy).trans (reading_cls G (n+1) j m y)

section
variable {Y : TopCat.{u}} {D E : Sectioned X} {S W : Sectioned Y} {e : C(Y,X)}

omit [CWStructure X] in
lemma overWord (a : OverMap e S D) (r : ℕ) (w : Word r) (z : S.total) :
    (a.iterate r).val (atWord S r w z) = atWord D r w (a.val z) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun t => (stage D r).latitude (w.1,t)) (ih w.2)

lemma downWord [LocallyCompactSpace Y] (a : Change e D S) (r : ℕ) (w : Word r) (z : S.total) :
    (a.iterate r).down (atWord S r w z) = atWord D r w (a.down z) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun t => (stage D r).latitude (w.1,t)) (ih w.2)

omit [CWStructure X] in
lemma readValue (a : OverMap e S D) (b : Change e E W) (g : Maps D E)
    (z : S.total) (w : W.total) (hw : W.proj w = S.proj z)
    (hg : g.map (a.val z) = b.down w) :
    (a.read b g).map z = w :=
  b.inject (((a.read b g).over z).trans hw.symm) ((a.read_down b g z).trans hg)

omit [CWStructure X] in
lemma readZero (a : OverMap e S D) (b : Change e E W) (g : Maps D E)
    (z : S.total) (x : X) (hg : g.map (a.val z) = E.sec x) :
    (a.read b g).map z = W.sec (S.proj z) := by
  have h : e (S.proj z) = x :=
    (a.proj z).symm.trans ((g.over _).symm.trans ((congrArg E.proj hg).trans (E.law x)))
  exact readValue a b g z _ (W.law _) (by rw [hg,b.sec,h])
end

def inGraph :=
  comp (G.data.relativeSource n i) (G.diskAction n i).rel

def outChart (q : C(V,X)) (k : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) (m : ℕ) :=
  (((coneChange q (chart n i)).iterate k).iterate (pos n b)).iterate m

def inLayer (z : (domain p (point n i) n l).total) :=
  (localChart n (source p l unitParam) i).val ((inGraph G n i).map z)

def readOut :=
  (FixedReading.full (G.diskAction n i).reduction.right k (pos n b) m).read

lemma diskValue
    (y : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))
    (u : Word m) (v : Word (neg n b)) (z : (domain p (point n i) n l).total) :
    let R := domain p (point n i) n l
    let r := neg n b
    let A := G.diskAction n i
    let a := ((localChart n (source p l unitParam) i).iterate r).iterate m
    let W := obj (graphDom p l n i) (rim n)
    let d := O.liftMap (O.liftMap (O.liftMap A.d k) (pos n b)) m
    let input := atWord (stage W r) m u (atWord W r v ((inGraph G n i).map z))
    (diskRepresentative G n i m y).map (atWord (stage R r) m u (atWord R r v z)) =
      d.map ((a.read (outChart q k b n i m) y).map input) ∧
    a.val input = atWord (rowSource p l b n) m u
      (atWord (layerSource p l n) r v (inLayer G n i z)) := by
  intro R r A a W d input
  constructor
  · unfold diskRepresentative
    simp only [comp,ContinuousMap.comp_apply]
    erw [liftWord,liftWord,liftWord,liftWord]
    rfl
  · exact (overWord _ m u _).trans (congrArg (atWord (rowSource p l b n) m u)
      (overWord (localChart n (source p l unitParam) i) r v _))

lemma diskZero
    (y : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))
    (u : Word m) (v : Word (neg n b)) (z : (domain p (point n i) n l).total)
    (x : X)
    (hy : y.map (atWord (rowSource p l b n) m u
      (atWord (layerSource p l n) (neg n b) v (inLayer G n i z))) =
        (stage (stage (bare q k) (pos n b)) m).sec x) :
    readOut G n i m ((diskRepresentative G n i m y).map
      (atWord (stage (domain p (point n i) n l) (neg n b)) m u
        (atWord (domain p (point n i) n l) (neg n b) v z))) =
      DiskModel.base (stage (dst q k b n i) m) := by
  obtain ⟨e,h⟩ := diskValue G n i m y u v z
  have hz := readZero _ (outChart q k b n i m) y _ x ((congrArg y.map h).trans hy)
  rw [e,hz,MapRel.based]
  exact (FixedReading.full (G.diskAction n i).reduction.right k (pos n b) m).sec _

lemma diskBaseZero
    (y : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))
    (hy : ∀ u w z, y.map (atWord (rowSource p l b n) m u (atWord _ (neg n b) w
      (piece (source p l unitParam) (stepIncl n) z))) =
        (stage (stage (bare q k) (pos n b)) m).sec ((source p l unitParam).proj z.val))
    (u : Word m) (v : Word (neg n b)) (z : (DiskCoordinates.flat p (point n i) n l).total) :
    readOut G n i m ((diskRepresentative G n i m y).map
      (atWord (stage (domain p (point n i) n l) (neg n b)) m u
        (atWord (domain p (point n i) n l) (neg n b) v
          ((includeBase (DiskCoordinates.flat p (point n i) n l) (rim n)).map z)))) =
      DiskModel.base (stage (dst q k b n i) m) := by
  let w := (toGraph p l n i).map ((G.diskAction n i).insert.map z)
  let a := (rebaseChange (chart n i) (source p l unitParam)).forget
  let Z := partMap a (chartUpper n i) w
  refine diskZero G n i m y u v _ ((source p l unitParam).proj Z.val) ?_
  unfold inLayer inGraph
  simp only [comp,ContinuousMap.comp_apply]
  erw [(G.diskAction n i).rel_base,G.data.on_base]
  exact hy u v Z

section
variable [Finite (Σ n, Cell X n)] (D E : Sectioned X)

abbrev graphLayer (n : ℕ) (i : CellAt X n) := obj (Prism.Dom n (chart n i) D) (rim n)

theorem supported (J : Adjunction O) (r m : ℕ)
    (v : OverMap (chart n i) (stage (stage (graphLayer D n i) r) m) E)
    (hv : ∀ u w z, v.val (atWord (stage (graphLayer D n i) r) m u
      (atWord (graphLayer D n i) r w (Assembly.wall D n i z))) =
        E.sec (chart n i z.2.val.val.1)) :
    ∃ g : Maps (stage (stage (localObj D (stepIncl n)) r) m) E,
      (∀ z, g.map ((((localChart n D i).iterate r).iterate m).val z) = v.val z) ∧
      (∀ j, j ≠ i → ∀ z, g.map ((((localChart n D j).iterate r).iterate m).val z) =
        E.sec (chart n j ((stage (stage (graphLayer D n j) r) m).proj z))) ∧
      ∀ u w (z : part D (upper X n)), D.proj z.val ∉ openCell X n i.val →
        g.map (atWord (stage (localObj D (stepIncl n)) r) m u
          (atWord (localObj D (stepIncl n)) r w (piece D (stepIncl n) z))) =
            E.sec (D.proj z.val) := by
  have H := ((Assembly.strictCharts D n).iterate J r).iterate J m
  obtain ⟨g,ho,hi,hj⟩ := single H i v (by
    rintro ⟨u,w,z⟩
    erw [projWord,projWord]
    exact hv u w z)
  refine ⟨g,hi,hj,?_⟩
  intro u w z hm
  by_cases old : D.proj z.val ∈ lower X n
  · let a : part D (lower X n) := ⟨z.val,old⟩
    have h : edge D (stepIncl n) (0,a) = piece D (stepIncl n) z := Quot.sound (.bottom a)
    have e := ho (u,w,a)
    change g.map (atWord _ m u (atWord _ r w (edge D (stepIncl n) (0,a)))) =
      E.sec ((stage (stage (localObj D (stepIncl n)) r) m).proj
        (atWord _ m u (atWord _ r w (edge D (stepIncl n) (0,a))))) at e
    rw [projWord,projWord,h] at e
    exact e
  obtain ⟨c,hc,he⟩ := Set.mem_iUnion₂.mp (inSkeleton D n z)
  have eq : c = n := by
    by_contra h
    exact old (Set.mem_iUnion₂.mpr ⟨c,by omega,he⟩)
  subst c
  obtain ⟨j,y,hy⟩ := Set.mem_iUnion.mp he
  let j' : CellAt X n := ⟨j,fun h => h.elim⟩
  have hji : j' ≠ i := by
    rintro rfl
    exact hm ⟨y,hy⟩
  let a : (Prism.Dom n (chart n j') D).total := ⟨(ULift.up (interiorInclusion n y),z.val),hy⟩
  let b := (includeBase (Prism.Dom n (chart n j') D) (rim n)).map a
  have e := hj j' hji (atWord (stage (graphLayer D n j') r) m u
    (atWord (graphLayer D n j') r w b))
  erw [overWord,overWord,projWord,projWord] at e
  exact e.trans (congrArg E.sec a.property)
end

abbrev flatSource (p : C(U,X)) (l n : ℕ) (i : CellAt X n) :=
  DiskCoordinates.flat p (point n i) n l

def boundaryPoint (z : part (flatSource p l n i) (rim n)) :
    part (source p l unitParam) (lower X n) :=
  edgeMap (rebaseChange (chart n i) (source p l unitParam)).forget (rim n) (chartLower n i)
    ⟨(toGraph p l n i).map ((G.diskAction n i).insert.map z.val),by
      rw [(toGraph p l n i).over,(G.diskAction n i).insert.over]
      exact z.property⟩

lemma boundaryProj (z : part (flatSource p l n i) (rim n)) :
    (source p l unitParam).proj (boundaryPoint G n i z).val =
      chart n i ((flatSource p l n i).proj z.val) := by
  let w := (toGraph p l n i).map ((G.diskAction n i).insert.map z.val)
  exact w.property.symm.trans (congrArg (chart n i)
    (((toGraph p l n i).over _).trans ((G.diskAction n i).insert.over _)))

lemma boundaryEdge (t : I) (z : part (flatSource p l n i) (rim n)) :
    inLayer G n i (cylinder (flatSource p l n i) (rim n) (t,z)) =
      edge (source p l unitParam) (stepIncl n) (t,boundaryPoint G n i z) := by
  unfold inLayer inGraph
  simp only [comp,ContinuousMap.comp_apply]
  erw [(G.diskAction n i).rel_edge,G.data.on_edge]
  rfl

def below (z : part (flatSource p l (n+1) j) (rim (n+1))) :
    part (source p l unitParam) (upper X n) :=
  ⟨(boundaryPoint G (n+1) j z).val,by
    simpa only [lower,upper,Nat.cast_add,Nat.cast_one] using
      (boundaryPoint G (n+1) j z).property⟩

def toFixed :=
  O.liftMap (O.liftMap (O.liftMap (G.diskAction n i).d k) (pos n b)) m

lemma diskHit
    (y : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))
    (u : Word m) (v : Word (neg n b)) (z : (domain p (point n i) n l).total)
    (w : (stage (stage (bare (cp q (chart n i)) k) (pos n b)) m).total)
    (hw : (stage (stage (bare (cp q (chart n i)) k) (pos n b)) m).proj w =
      (domain p (point n i) n l).proj z)
    (hy : y.map (atWord (rowSource p l b n) m u
      (atWord (layerSource p l n) (neg n b) v (inLayer G n i z))) =
        (outChart q k b n i m).down w) :
    (diskRepresentative G n i m y).map
      (atWord (stage (domain p (point n i) n l) (neg n b)) m u
        (atWord (domain p (point n i) n l) (neg n b) v z)) =
          (toFixed G n i m).map w := by
  obtain ⟨e,h⟩ := diskValue G n i m y u v z
  refine e.trans (congrArg (toFixed G n i m).map (readValue _ _ y _ w ?_ ((congrArg y.map h).trans hy)))
  erw [projWord,projWord,(inGraph G n i).over]
  exact hw

abbrev alignedLayer (p : C(U,X)) (l n : ℕ) (b : ℤ) :=
  (stage (layerSource p l n) (neg (n+1) b)).suspend

def faceInput (b : ℤ) (u : Word m) (v : Word (neg (n+1) b)) (t : I)
    (w : part (source p l unitParam) (upper X n)) :=
  atWord (alignedLayer p l n b) m u ((stage (layerSource p l n) (neg (n+1) b)).latitude
    (t,atWord _ _ v (piece (source p l unitParam) (stepIncl n) w)))

theorem fromAligned (tr : mapTransport O P p q k l b M)
    (ha : Lifted q (G.diskAction n i).K.symm a)
    (hd : Lifted p (G.diskAction n i).K d) (z : M.constant)
    (hf : aligned G n i z = cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m f)
    (g : Maps (stage (alignedLayer p l n b) m)
      (stage (stage (bare q k) (pos (n+1) b)) m))
    (hg : alignedColumn G n i z = cls (D := alignedLayer p l n b)
      (E := stage (bare q k) (pos (n+1) b)) m g)
    (hoff : ∀ u v t (w : part (source p l unitParam) (upper X n)),
      (source p l unitParam).proj w.val ∉ openCell X n i.val →
      g.map (faceInput n m b u v t w) =
        (stage (stage (bare q k) (pos (n+1) b)) m).sec ((source p l unitParam).proj w.val))
    (hon : ∀ u v t (y : part (flatSource p l (n+1) j) (rim (n+1)))
        (h : FaceBoundary.Hit n i j), h.val.2.val = (flatSource p l (n+1) j).proj y.val →
      let D := stage (F p (point n i)) l
      let r := neg (n+1) b
      let s := pos (n+1) b
      let R := (G.diskAction (n+1) j).reduction
      ∃ w : (stage (stage (bare (cp q (chart (n+1) j)) k) s) m).total,
        (stage (stage (bare (cp q (chart (n+1) j)) k) s) m).proj w =
            (flatSource p l (n+1) j).proj y.val ∧
        g.map (faceInput n m b u v t (below G n j y)) = (outChart q k b (n+1) j m).down w ∧
        readOut G (n+1) j m ((toFixed G (n+1) j m).map w) =
          (O.liftMap (rightMap G n i j a h) m).map
            (f.map (atWord (alignedSrc p l b n i) m u ((stage (stage D n) r).latitude
              (t,atWord (stage D n) r v (atWord D n (G.charts.word n h.val.1)
                ((O.liftMap (pre G n i j d h) l).map (R.src y.val)))))))) :
    FaceBoundary.Variable G n i j (((-1 : ℤ)^neg (n+1) b) • z)
      (-(G.data.product (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j)) := by
  obtain ⟨Y,hY,hp,hc⟩ := upperRepresentative G n i j m z g hg
  refine familyCriterion G n i j a d m f tr ha hd z hf _ _ hY
    (diskBaseZero G (n+1) j m Y hp) ?_
  intro u v t y
  have e := hc u v t (boundaryPoint G (n+1) j y)
  constructor
  · intro hm
    refine diskZero G (n+1) j m Y u v _ ((source p l unitParam).proj (below G n j y).val) ?_
    rw [boundaryEdge]
    refine e.trans (hoff u v t (below G n j y) ?_)
    change (source p l unitParam).proj (boundaryPoint G (n+1) j y).val ∉ _
    rw [boundaryProj]
    exact hm
  · intro h he
    obtain ⟨w,hw,ew,er⟩ := hon u v t y h (congrArg Subtype.val he)
    refine Eq.trans (congrArg (readOut G (n+1) j m) (diskHit G (n+1) j m Y u v _ w hw ?_)) er
    rw [boundaryEdge]
    exact e.trans ew


namespace Tail
def append : ∀ m, Word m → I → Word (m+1)
  | 0, _, t => (t,())
  | m+1, u, t => (u.1,append m u.2 t)

lemma decompose (m : ℕ) (u : Word (m+1)) : ∃ v t, u = append m v t := by
  induction m with
  | zero => exact ⟨(),u.1,rfl⟩
  | succ m ih =>
    obtain ⟨v,t,ht⟩ := ih u.2
    exact ⟨(u.1,v),t,Prod.ext rfl ht⟩

variable {Y : TopCat.{u}} {A B D E : Sectioned Y}
def castTotal (h : A = B) (z : A.total) : B.total := h ▸ z

lemma lat (h : A = B) (s : I) (z : A.total) :
    castTotal (congrArg Sectioned.suspend h) (A.latitude (s,z)) =
      B.latitude (s,castTotal h z) := by subst B; rfl

lemma rename (h : A = B) (e : D = E) (f : Maps A D) (z : A.total) :
    (renameMap h e f).map (castTotal h z) = castTotal e (f.map z) := by
  subst B E
  rfl

lemma word (D : Sectioned Y) (m : ℕ) (u : Word m) (t : I) (z : D.total) :
    castTotal (tail_eq D m) (atWord D.suspend m u (D.latitude (t,z))) =
      atWord D (m+1) (append m u t) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (lat (tail_eq D m) u.1 _).trans
      (congrArg (fun y => (stage D (m+1)).latitude (u.1,y)) (ih u.2))

lemma renameWord (m : ℕ) (f : Maps (stage D.suspend m) (stage E.suspend m))
    (u : Word m) (t : I) (z : D.total) :
    (renameMap (tail_eq D m) (tail_eq E m) f).map (atWord D (m+1) (append m u t) z) =
      castTotal (tail_eq E m) (f.map (atWord D.suspend m u (D.latitude (t,z)))) := by
  rw [← word,rename]
end Tail

open FixedReading
lemma writeWord {Y : TopCat.{u}} [LocallyCompactSpace Y] {S : Sectioned Y}
    {D : DiskModel.Pointed.{u}} (R : Triv S D) (m : ℕ) (u : Word m) (y : Y) (z : D.total) :
    (R.iterate m).write (y,atWord D m u z) = atWord S m u (R.write (y,z)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun a => (stage S m).latitude (u.1,a)) (ih u.2)

def returnMap (s m : ℕ) (y : disk.{u} n)
    (z : (stage (stage (stage (F q (point n i)) k) s) m).total) :=
  let R := (G.diskAction n i).reduction.right
  let W := full R k s m
  let B := (((coneChange q (chart n i)).iterate k).iterate s).iterate m
  B.down ((O.liftMap (O.liftMap (O.liftMap a k) s) m).map (W.write (y,z)))

lemma hitReturn (h : FaceBoundary.Hit n i j) (z : (stage (alignedDst q k b n i) m).total) :
    let s := pos (n+1) b
    ∃ w : (stage (stage (bare (cp q (chart (n+1) j)) k) s) m).total,
      (stage (stage (bare (cp q (chart (n+1) j)) k) s) m).proj w = h.val.2.val ∧
      returnMap G n i a s m h.val.1 z = (outChart q k b (n+1) j m).down w ∧
      readOut G (n+1) j m ((toFixed G (n+1) j m).map w) =
        (O.liftMap (rightMap G n i j a h) m).map z := by
  intro s
  let A := G.diskAction n i
  let B := G.diskAction (n+1) j
  let R := A.reduction.right
  let S := B.reduction.right
  let H := matchHit n i j h
  obtain ⟨u,z,rfl⟩ := word_cases _ m z
  obtain ⟨v,z,rfl⟩ := word_cases _ s z
  obtain ⟨w,z,rfl⟩ := word_cases _ k z
  let c := coneChange q (chart (n+1) j)
  let t : Graph (chart (n+1) j) (fibreCone q).proj :=
    ⟨(h.val.2.val,send R a (H,z)),send_proj R a (H,z)⟩
  let y := c.up t
  have ey : c.down y = send R a (H,z) := c.down_up t
  have py : (fibreCone (cp q (chart (n+1) j))).proj y = h.val.2.val := c.up_proj t
  let V := fibreCone (cp q (chart (n+1) j))
  refine ⟨atWord (stage (stage V k) s) m u (atWord (stage V k) s v (atWord V k w y)),?_,?_,?_⟩
  · erw [projWord,projWord,projWord]
    exact py
  · unfold returnMap full outChart
    dsimp only
    erw [writeWord,writeWord,writeWord,liftWord,liftWord,liftWord,
      downWord,downWord,downWord,downWord,downWord,downWord]
    exact congrArg (fun p => atWord (stage (stage (fibreCone q) k) s) m u
      (atWord (stage (fibreCone q) k) s v (atWord (fibreCone q) k w p))) ey.symm
  · unfold readOut full toFixed rightMap
    erw [liftWord,liftWord,liftWord,FixedReading.readWord,FixedReading.readWord,
      FixedReading.readWord,liftWord,liftWord,liftWord]
    exact congrArg (fun p => atWord (stage (stage (F q (point (n+1) j)) k) s) m u
      (atWord (stage (F q (point (n+1) j)) k) s v (atWord (F q (point (n+1) j)) k w p)))
      (through_eq R S a B.d H z y py ey).symm

lemma unitCases {Y : TopCat.{u}} (D : Sectioned Y) (z : (tensor D unitParam).total) :
    ∃ y, z = pair D unitParam (.inl PUnit.unit,y) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨(_|_),y⟩
    · exact ⟨D.sec x,(tensorSec unitParam D _ x).symm⟩
    · exact ⟨y,rfl⟩
    · exact ⟨D.sec (D.proj y),(tensorBase unitParam D y).trans (tensorSec unitParam D _ _).symm⟩

def forgetUnit {Y : TopCat.{u}} (D : Sectioned Y) : Maps (tensor D unitParam) D := by
  let f : C(unitParam.{u} × D.total,D.total) :=
    ⟨fun z => Sum.elim (fun _ => z.2) (fun _ => D.sec (D.proj z.2)) z.1,
      ((continuous_sumElim.mpr ⟨continuous_snd,D.sec.continuous.comp
        (D.proj.continuous.comp continuous_snd)⟩).comp
        Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨_|_,_⟩ <;> rfl)⟩
  let g : C((tensor D unitParam).total,D.total) :=
    ⟨Quot.lift (Sum.elim D.sec f) (by
      intro _ _ h
      cases h with
      | base => rfl
      | sec t x =>
        cases t with
        | inl => rfl
        | inr => exact congrArg D.sec (D.law x)),
      continuous_quot_lift _ (D.sec.continuous.sumElim f.continuous)⟩
  refine ⟨g,?_,fun _ => rfl,fun _ h => h.elim⟩
  intro z
  obtain ⟨y,rfl⟩ := unitCases D z
  rfl

def inputMap :=
  let R := (G.diskAction n i).reduction.left
  let f := comp d (forgetUnit (fibreCone (cp p (chart n i))))
  ((chartTriv R).iterate l).read.comp
    ((O.liftMap f l).map.comp (chartSource n i p l).up)

lemma inputAxis (x : disk.{u} n) :
    inputMap G n i d ((graphDom p l n i).sec x) =
      DiskModel.base (stage (F p (point n i)) l) := by
  unfold inputMap
  simp only [ContinuousMap.comp_apply]
  erw [(chartSource n i p l).up_sec,MapRel.based,Triv.sec]

lemma inputValue (w : Word l) (z : (fibreCone (cp p (chart n i))).total) :
    inputMap G n i d ((toGraph p l n i).map
      (atWord (tensor (fibreCone (cp p (chart n i))) unitParam) l w
        (pair _ unitParam (.inl PUnit.unit,z)))) =
    atWord (F p (point n i)) l w ((G.diskAction n i).reduction.left.read (d.map z)) := by
  unfold inputMap
  simp only [ContinuousMap.comp_apply]
  have e (v) : (chartSource n i p l).up ((toGraph p l n i).map v) = v :=
    (chartSource n i p l).up_down v
  erw [e,liftWord,FixedReading.readWord]
  rfl

lemma hitInput (h : FaceBoundary.Hit n i j)
    (y : (flatSource p l (n+1) j).total)
    (hy : (flatSource p l (n+1) j).proj y = h.val.2.val) :
    let B := G.diskAction (n+1) j
    ∃ w : (graphDom p l n i).total, w.val.1 = h.val.1 ∧
      w.val.2 = (chartSource (n+1) j p l).down (B.insert.map y) ∧
      inputMap G n i d w = (O.liftMap (pre G n i j d h) l).map (B.reduction.src y) := by
  intro B
  let A := G.diskAction n i
  let R := B.reduction.left
  let S := A.reduction.left
  let H := flip (matchHit n i j h)
  let c := coneChange p (chart n i)
  obtain ⟨u,z,rfl⟩ := word_cases _ l y
  obtain ⟨z,rfl⟩ := unitCases _ z
  erw [projWord] at hy
  let t : Graph (chart n i) (fibreCone p).proj :=
    ⟨(h.val.1,send R B.a (H,R.read z)),send_proj R B.a (H,R.read z)⟩
  let w := c.up t
  have pw : (fibreCone (cp p (chart n i))).proj w = h.val.1 := c.up_proj t
  have ew : c.down w = send R B.a (H,R.read z) := c.down_up t
  have ez : c.down w = coneDown p (chart (n+1) j) (B.a.map z) := by
    refine ew.trans ?_
    change coneDown p (chart (n+1) j) (B.a.map ((chartTriv R).write (h.val.2.val,R.read z))) = _
    rw [← hy]
    exact congrArg (fun v => coneDown p (chart (n+1) j) (B.a.map v)) ((chartTriv R).wr z)
  let v := atWord (tensor (fibreCone (cp p (chart n i))) unitParam) l u
    (pair _ unitParam (.inl PUnit.unit,w))
  refine ⟨(toGraph p l n i).map v,?_,?_,?_⟩
  · exact (projWord _ l u _).trans pw
  · change (chartSource n i p l).down v = _
    unfold chartSource sourceChange v
    erw [B.insert_eq,downWord,downWord]
    exact congrArg (fun a => atWord (tensor (fibreCone p) unitParam) l u
      (pair _ unitParam (.inl PUnit.unit,a))) ez
  · unfold v
    erw [inputValue,B.reduction.src_pair,liftWord]
    exact congrArg (atWord (F p (point n i)) l u)
      (through_eq R S B.a d H (R.read z) w pw ew).symm

def onGraph (w : (graphDom p l n i).total) : part (source p l unitParam) (upper X n) :=
  ⟨w.val.2,w.property ▸ chartUpper n i w.val.1⟩

def Supported (r s m : ℕ)
    (f : Maps (stage (stage (stage (stage (F p (point n i)) l) n) r) m)
      (stage (stage (stage (F q (point n i)) k) s) m))
    (g : Maps (stage (stage (layerSource p l n) r) m) (stage (stage (bare q k) s) m)) : Prop :=
  (∀ u v (w : part (source p l unitParam) (upper X n)),
    (source p l unitParam).proj w.val ∉ openCell X n i.val →
    g.map (atWord (stage (layerSource p l n) r) m u (atWord _ r v
      (piece (source p l unitParam) (stepIncl n) w))) =
      (stage (stage (bare q k) s) m).sec ((source p l unitParam).proj w.val)) ∧
  ∀ u v (w : (graphDom p l n i).total),
    g.map (atWord (stage (layerSource p l n) r) m u (atWord _ r v
      (piece (source p l unitParam) (stepIncl n) (onGraph n i w)))) =
    returnMap G n i a s m w.val.1
      (f.map (atWord (stage (stage (stage (F p (point n i)) l) n) r) m u
        (atWord _ r v (atWord _ n (G.charts.word n w.val.1) (inputMap G n i d w)))))

lemma fromSupported (tr : mapTransport O P p q k l b M)
    (ha : Lifted q (G.diskAction n i).K.symm a)
    (hd : Lifted p (G.diskAction n i).K d) (z : M.constant)
    (hf : aligned G n i z = cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m f)
    (g : Maps (stage (alignedLayer p l n b) m)
      (stage (stage (bare q k) (pos (n+1) b)) m))
    (hg : alignedColumn G n i z = cls (D := alignedLayer p l n b)
      (E := stage (bare q k) (pos (n+1) b)) m g)
    (hs : Supported G n i a d (neg (n+1) b + 1) (pos (n+1) b) m f g) :
    FaceBoundary.Variable G n i j (((-1 : ℤ)^neg (n+1) b) • z)
      (-(G.data.product (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j)) := by
  refine fromAligned G n i j a d m f tr ha hd z hf g hg
    (fun u v t => hs.1 u (t,v)) ?_
  intro u v t y h he D r s R
  obtain ⟨w,hw,ew,iw⟩ := hitInput G n i j d h y.val he.symm
  have e : onGraph n i w = below G n j y := Subtype.ext ew
  have eq := hs.2 u (t,v) w
  rw [hw,iw,e] at eq
  let Z := f.map (atWord (alignedSrc p l b n i) m u ((stage (stage D n) r).latitude
      (t,atWord (stage D n) r v (atWord D n (G.charts.word n h.val.1)
        ((O.liftMap (pre G n i j d h) l).map (R.src y.val))))))
  obtain ⟨w',pw,ew',rw'⟩ := hitReturn G n i j a m h Z
  exact ⟨w',pw.trans he,eq.trans ew',rw'⟩


section
variable (r s m : ℕ)
abbrev coeffSrc (p : C(U,X)) (l n : ℕ) (i : CellAt X n) :=
  stage (stage (F p (point n i)) l) n

abbrev coeffDst (q : C(V,X)) (k n : ℕ) (i : CellAt X n) :=
  stage (F q (point n i)) k

def outputChart (q : C(V,X)) (k n : ℕ) (i : CellAt X n) :=
  (((coneChange q (chart n i)).iterate k).iterate s).iterate m

def outputLift (O : Operations.{u}) := O.liftMap (O.liftMap (O.liftMap a k) s) m

def outputTriv := full (G.diskAction n i).reduction.right k s m

def localOutput {S : Sectioned (disk.{u} n)}
    (H : C(S.total,(stage (stage (coeffDst q k n i) s) m).total))
    (hs : ∀ x, H (S.sec x) = DiskModel.base _) :
    OverMap (chart n i) S (stage (stage (bare q k) s) m) := by
  let B := outputChart s m q k n i
  let W := outputTriv G n i s m
  let A := outputLift (k := k) n i a s m O
  refine ⟨B.down.comp (A.map.comp (W.write.comp (S.proj.prodMk H))),?_,?_⟩
  · intro z
    exact (B.proj _).trans (congrArg (chart n i) ((A.over _).trans (W.proj _ _)))
  · intro x
    change B.down (A.map (W.write (S.proj (S.sec x),H (S.sec x)))) = _
    rw [S.law,hs]
    erw [W.axis,A.based,B.sec]

variable (f : Maps (stage (stage (coeffSrc p l n i) r) m)
      (stage (stage (coeffDst q k n i) s) m))
    (g : Maps (stage (stage (layerSource p l n) r) m) (stage (stage (bare q k) s) m))

def WallZero : Prop :=
  ∀ u v (w : Assembly.Wall (source p l unitParam) n i),
    g.map (atWord (stage (layerSource p l n) r) m u (atWord _ r v
      ((localChart n (source p l unitParam) i).val (Assembly.wall (source p l unitParam) n i w)))) =
        (stage (stage (bare q k) s) m).sec (chart n i w.2.val.val.1)

def OthersZero : Prop :=
  ∀ j, j ≠ i → ∀ z, g.map ((((localChart n (source p l unitParam) j).iterate r).iterate m).val z) =
    (stage (stage (bare q k) s) m).sec (chart n j
      ((stage (stage (graphLayer (source p l unitParam) n j) r) m).proj z))

theorem assemble [Finite (Σ n, Cell X n)] :
    ∃ g : Maps (stage (stage (layerSource p l n) r) m) (stage (stage (bare q k) s) m),
      Supported G n i a d r s m f g ∧ WallZero n i r s m g ∧ OthersZero n i r s m g := by
  let D := source p l unitParam
  let S := graphLayer D n i
  let E := stage (stage (bare q k) s) m
  let B := stage (F p (point n i)) l
  obtain ⟨H,hp,_,hs,he⟩ := Collar.radial (S := graphDom p l n i) G.charts B (inputMap G n i d) (inputAxis G n i d)
  obtain ⟨W,hw,ew⟩ := raiseRead H hs r
  obtain ⟨J,hj,ej⟩ := raiseRead W hw m
  let K : C((stage (stage S r) m).total,(stage (stage (coeffDst q k n i) s) m).total) :=
    f.map.comp (J.comp ((ContinuousMap.const _ 1).prodMk (.id _)))
  have ks (x) : K ((stage (stage S r) m).sec x) = DiskModel.base _ :=
    (congrArg f.map (hj 1 x)).trans (f.based _)
  let V := localOutput (S := stage (stage S r) m) G n i a s m K ks
  have ev (u : Word m) (v : Word r) (z : S.total) :
      V.val (atWord (stage S r) m u (atWord S r v z)) =
      returnMap G n i a s m (S.proj z) (f.map (atWord (stage (coeffSrc p l n i) r) m u
        (atWord (coeffSrc p l n i) r v (H (1,z))))) := by
    let x := atWord (stage S r) m u (atWord S r v z)
    change returnMap G n i a s m ((stage (stage S r) m).proj x) (f.map (J (1,x))) = _
    unfold x
    erw [projWord,projWord,ej,ew]
  have hv (u : Word m) (v : Word r) (z : Assembly.Wall D n i) :
      V.val (atWord (stage S r) m u (atWord S r v (Assembly.wall D n i z))) =
        E.sec (chart n i z.2.val.val.1) := by
    rw [ev]
    unfold Assembly.wall
    erw [he]
    unfold DiskModel.base
    erw [word_axis,word_axis,f.based]
    unfold returnMap
    dsimp only
    erw [Triv.axis,MapRel.based,Change.sec]
    rfl
  obtain ⟨g,hi,ho,hg⟩ := supported n i D E T.J r m V hv
  refine ⟨g,⟨hg,?_⟩,?_,ho⟩
  · intro u v w
    let y := (includeBase (graphDom p l n i) (rim n)).map w
    have e := (hi (atWord (stage S r) m u (atWord S r v y))).trans (ev u v y)
    unfold y at e
    erw [overWord,overWord,hp,Collar.expand_one] at e
    exact e
  · intro u v z
    have e := (hi (atWord (stage S r) m u (atWord S r v (Assembly.wall D n i z)))).trans (hv u v z)
    erw [overWord,overWord] at e
    exact e
end

namespace Tail

lemma sec {Y : TopCat.{u}} {D E : Sectioned Y} (h : D = E) (x : Y) :
    castTotal h (D.sec x) = E.sec x := by subst E; rfl

lemma returnWord (s m : ℕ) (x : disk.{u} n) (u : Word m) (v : Word s)
    (y : (coeffDst q k n i).total) :
    returnMap G n i a s m x (atWord (stage (coeffDst q k n i) s) m u
      (atWord (coeffDst q k n i) s v y)) =
    atWord (stage (bare q k) s) m u (atWord (bare q k) s v
      (((coneChange q (chart n i)).iterate k).down
        ((O.liftMap a k).map (((chartTriv (G.diskAction n i).reduction.right).iterate k).write (x,y))))) := by
  unfold returnMap full
  dsimp only
  erw [writeWord,writeWord,liftWord,liftWord,downWord,downWord]

lemma returnCast (s m : ℕ) (x : disk.{u} n)
    (z : (stage (stage (coeffDst q k n i) s).suspend m).total) :
    castTotal (tail_eq (stage (bare q k) s) m) (returnMap G n i a (s+1) m x z) =
      returnMap G n i a s (m+1) x (castTotal (tail_eq (stage (coeffDst q k n i) s) m) z) := by
  obtain ⟨u,y,rfl⟩ := word_cases _ m z
  obtain ⟨v,y,rfl⟩ := word_cases _ (s+1) y
  obtain ⟨t,v⟩ := v
  have h := word (stage (coeffDst q k n i) s) m u t (atWord _ s v y)
  refine (congrArg (castTotal (tail_eq (stage (bare q k) s) m))
    (returnWord G n i a (s+1) m x u (t,v) y)).trans ?_
  refine Eq.trans ?_ (congrArg (returnMap G n i a s (m+1) x) h.symm)
  exact (word (stage (bare q k) s) m u t _).trans
    (returnWord G n i a s (m+1) x (append m u t) v y).symm

lemma dropSupported (r s m : ℕ)
    (f : Maps (stage (stage (coeffSrc p l n i) r).suspend m)
      (stage (stage (coeffDst q k n i) s).suspend m))
    (g : Maps (stage (stage (layerSource p l n) r).suspend m)
      (stage (stage (bare q k) s).suspend m))
    (hs : Supported G n i a d (r+1) (s+1) m f g)
    (hw : WallZero n i (r+1) (s+1) m g)
    (ho : OthersZero n i (r+1) (s+1) m g) :
    let f' := renameMap (tail_eq (stage (coeffSrc p l n i) r) m)
      (tail_eq (stage (coeffDst q k n i) s) m) f
    let g' := renameMap (tail_eq (stage (layerSource p l n) r) m)
      (tail_eq (stage (bare q k) s) m) g
    Supported G n i a d r s (m+1) f' g' ∧ WallZero n i r s (m+1) g' ∧
      OthersZero n i r s (m+1) g' := by
  dsimp only
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro u v w h
    obtain ⟨u,t,rfl⟩ := decompose m u
    rw [renameWord]
    exact (congrArg (castTotal _) (hs.1 u (t,v) w h)).trans (sec _ _)
  · intro u v w
    obtain ⟨u,t,rfl⟩ := decompose m u
    rw [renameWord,renameWord]
    exact (congrArg (castTotal _) (hs.2 u (t,v) w)).trans (returnCast G n i a s m _ _)
  · intro u v w
    obtain ⟨u,t,rfl⟩ := decompose m u
    rw [renameWord]
    exact (congrArg (castTotal _) (hw u (t,v) w)).trans (sec _ _)
  · intro j hji z
    obtain ⟨u,z,rfl⟩ := word_cases _ (m+1) z
    obtain ⟨u,t,rfl⟩ := decompose m u
    obtain ⟨v,w,rfl⟩ := word_cases _ r z
    erw [overWord,overWord,projWord,projWord,renameWord]
    have h := ho j hji (atWord (stage (graphLayer (source p l unitParam) n j) (r+1)) m u
      (atWord (graphLayer (source p l unitParam) n j) (r+1) (t,v) w))
    erw [overWord,overWord,projWord,projWord] at h
    exact (congrArg (castTotal _) h).trans (sec _ _)
end Tail

def inserted (y : (flatSource p l n i).total) :=
  (toGraph p l n i).map ((G.diskAction n i).insert.map y)

lemma sourcePath
    (hd : Track (comp d (G.diskAction n i).a) (ident _)) :
    let S := flatSource p l n i
    let R := (G.diskAction n i).reduction
    ∃ H : C(I × S.total,(stage (F p (point n i)) l).total),
      (∀ t x, H (t,S.sec x) = DiskModel.base _) ∧
      (∀ z, H (0,z) = R.src z) ∧
      ∀ z, H (1,z) = inputMap G n i d (inserted G n i z) := by
  intro S R
  let A := G.diskAction n i
  let B := fibreCone (fixed p (point n i) n)
  let T := tensor B unitParam
  obtain ⟨K,h₀,h₁,_,hs,_⟩ := hd
  let J : C(I × T.total,(F p (point n i)).total) :=
    R.left.read.comp (K.comp ⟨fun z => (unitInterval.symm z.1,(forgetUnit B).map z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((forgetUnit B).map.continuous.comp continuous_snd)⟩)
  have js (t x) : J (t,T.sec x) = DiskModel.base _ := by
    change R.left.read (K (unitInterval.symm t,(forgetUnit B).map (T.sec x))) = _
    erw [MapRel.based,hs,R.left.axis]
  obtain ⟨H,eh,hw⟩ := raiseRead J js l
  refine ⟨H,eh,?_,?_⟩
  · intro z
    obtain ⟨u,y,rfl⟩ := word_cases _ l z
    obtain ⟨v,rfl⟩ := unitCases _ y
    erw [hw,R.src_pair]
    exact congrArg (atWord (F p (point n i)) l u)
      (congrArg R.left.read ((congrArg (fun t => K (t,v)) unitInterval.symm_zero).trans (h₁ v)))
  · intro z
    obtain ⟨u,y,rfl⟩ := word_cases _ l z
    obtain ⟨v,rfl⟩ := unitCases _ y
    unfold inserted
    erw [hw,A.insert_eq,inputValue]
    exact congrArg (atWord (F p (point n i)) l u)
      (congrArg R.left.read ((congrArg (fun t => K (t,v)) unitInterval.symm_one).trans (h₀ v)))

lemma raiseInverse {Y : TopCat.{u}} {D E : Sectioned Y}
    (O : Operations.{u}) {a : Maps D E} {d : Maps E D}
    (h : Track (comp d a) (ident D)) (r : ℕ) :
    Track (comp (O.liftMap d r) (O.liftMap a r)) (ident _) := by
  have ec : O.liftMap (comp d a) r = comp (O.liftMap d r) (O.liftMap a r) :=
    extMap (FibreSectionModel.Layer.lift_comp O d a r)
  have ei : O.liftMap (ident D) r = ident _ := by
    apply extMap
    intro z
    obtain ⟨u,y,rfl⟩ := word_cases _ r z
    rw [liftWord]
    rfl
  rw [← ec,← ei]
  exact FibreSectionModel.Layer.upTrack O h r

section
variable (m : ℕ) (f : Maps (stage (src p l b n i) m) (stage (dst q k b n i) m))
  (g : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))

lemma otherReading (ho : OthersZero n i (neg n b) (pos n b) m g)
    (j : CellAt X n) (hj : j ≠ i) :
    reading G n j (cls (D := rowSource p l b n) (E := stage (bare q k) (pos n b)) m g) = 0 := by
  refine (reading_cls G n j m g).trans ?_
  apply (O.law _ _ ∅).1
  intro y
  let c := ((localChart n (source p l unitParam) j).iterate (neg n b)).iterate m
  let B := outChart q k b n j m
  have eq (z) := readZero c B g z _ (ho j hj z)
  let A := G.diskAction n j
  let u := O.liftMap (O.liftMap (G.data.relativeSource n j) (neg n b)) m
  let v := O.liftMap (O.liftMap A.rel (neg n b)) m
  change (toFixed G n j m).map ((c.read B g).map (u.map (v.map y))) = _
  erw [eq,u.over,v.over,MapRel.based]

lemma selectedReading (hd : Track (comp d (G.diskAction n i).a) (ident _))
    (ha : Track (comp (G.diskAction n i).d a) (ident _))
    (hs : Supported G n i a d (neg n b) (pos n b) m f g)
    (hw : WallZero n i (neg n b) (pos n b) m g) :
    reading G n i (cls (D := rowSource p l b n) (E := stage (bare q k) (pos n b)) m g) =
      (G.diskAction n i).reduction.adj (cls (D := src p l b n i) (E := dst q k b n i) m f) := by
  refine (reading_cls G n i m g).trans ?_
  obtain ⟨H,hH,h₀,h₁⟩ := sourcePath G n i d hd
  let A := G.diskAction n i
  let S := flatSource p l n i
  let W := outputTriv G n i (pos n b) m
  let L' := outputLift (k := k) n i a (pos n b) m O
  have he := raiseInverse O (raiseInverse O (raiseInverse O ha k) (pos n b)) m
  symm
  refine lowerClass G n i H hH h₀ m f (comp (toFixed G n i m) L') he
    (diskRepresentative G n i m g) ?_ ?_
  · intro u v y
    rw [h₁]
    let w := inserted G n i y
    let z := atWord (stage (coeffSrc p l n i) (neg n b)) m u
      (atWord (coeffSrc p l n i) (neg n b) v
        (atWord _ n (G.charts.word n (S.proj y)) (inputMap G n i d w)))
    have e : w.val.1 = S.proj y :=
      ((toGraph p l n i).over _).trans (A.insert.over y)
    refine diskHit G n i m g u v _ (L'.map (W.write (S.proj y,f.map z)))
      ((L'.over _).trans (W.proj _ _)) ?_
    have hv := hs.2 u v w
    rw [e] at hv
    unfold inLayer inGraph
    simp only [comp,ContinuousMap.comp_apply]
    erw [A.rel_base,G.data.on_base]
    exact hv
  · intro u v t y
    let w : part (graphDom p l n i) (rim n) :=
      ⟨inserted G n i y.val,by
        unfold inserted
        rw [MapRel.over,MapRel.over]
        exact y.property⟩
    refine diskZero G n i m g u v _ (chart n i w.val.val.1) ?_
    unfold inLayer inGraph
    simp only [comp,ContinuousMap.comp_apply]
    erw [A.rel_edge,G.data.on_edge]
    exact hw u v (t,w)
end

lemma alignRelation (r s t v : ℕ) (step : Step r s t v)
    (x : ab O (stage (coeffSrc p l n i) r) (stage (coeffDst q k n i) s))
    (y : ab O (stage (layerSource p l n) r) (stage (bare q k) s))
    (h : ∀ m (f : Maps (stage (stage (coeffSrc p l n i) r) m)
        (stage (stage (coeffDst q k n i) s) m))
        (g : Maps (stage (stage (layerSource p l n) r) m)
          (stage (stage (bare q k) s) m)),
      Supported G n i a d r s m f g → WallZero n i r s m g → OthersZero n i r s m g →
      x = cls (D := stage (coeffSrc p l n i) r) (E := stage (coeffDst q k n i) s) m f →
      y = cls (D := stage (layerSource p l n) r) (E := stage (bare q k) s) m g)
    (m : ℕ) (f : Maps (stage (stage (coeffSrc p l n i) t).suspend m)
      (stage (stage (coeffDst q k n i) v) m))
    (g : Maps (stage (stage (layerSource p l n) t).suspend m)
      (stage (stage (bare q k) v) m))
    (hs : Supported G n i a d (t+1) v m f g)
    (hw : WallZero n i (t+1) v m g)
    (ho : OthersZero n i (t+1) v m g)
    (hf : align O L (coeffSrc p l n i) (coeffDst q k n i) r s t v step x =
      cls (D := (stage (coeffSrc p l n i) t).suspend) (E := stage (coeffDst q k n i) v) m f) :
    align O L (layerSource p l n) (bare q k) r s t v step y =
      cls (D := (stage (layerSource p l n) t).suspend) (E := stage (bare q k) v) m g := by
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [align] at hf ⊢
    exact h m f g hs hw ho hf
  · have ne : r ≠ r+1 := by omega
    simp only [align,dite_eq_right ne] at hf ⊢
    obtain ⟨hs',hw',ho'⟩ := Tail.dropSupported G n i a d r s m f g hs hw ho
    let a₁ : ab O (stage (layerSource p l n) r).suspend (stage (bare q k) s).suspend ≃+
        ab O (stage (layerSource p l n) r) (stage (bare q k) s) := L.drop _ _ ∅
    let a₂ : ab O (stage (coeffSrc p l n i) r).suspend (stage (coeffDst q k n i) s).suspend ≃+
        ab O (stage (coeffSrc p l n i) r) (stage (coeffDst q k n i) s) := L.drop _ _ ∅
    refine a₁.symm_apply_eq.mpr (Eq.trans ?_ (L.formula _ _ ∅ m g).symm)
    refine h (m+1) _ _ hs' hw' ho' ?_
    exact (a₂.symm_apply_eq.mp hf).trans (L.formula _ _ ∅ m f)

lemma identifyAligned (hd : Track (comp d (G.diskAction n i).a) (ident _))
    (ha : Track (comp (G.diskAction n i).d a) (ident _))
    (z : M.constant) (m : ℕ)
    (f : Maps (stage (alignedSrc p l b n i) m) (stage (alignedDst q k b n i) m))
    (g : Maps (stage (alignedLayer p l n b) m) (stage (stage (bare q k) (pos (n+1) b)) m))
    (hs : Supported G n i a d (neg (n+1) b + 1) (pos (n+1) b) m f g)
    (hw : WallZero n i (neg (n+1) b + 1) (pos (n+1) b) m g)
    (ho : OthersZero n i (neg (n+1) b + 1) (pos (n+1) b) m g)
    (hf : aligned G n i z = cls (D := alignedSrc p l b n i) (E := alignedDst q k b n i) m f) :
    alignedColumn G n i z = cls (D := alignedLayer p l n b)
      (E := stage (bare q k) (pos (n+1) b)) m g := by
  refine alignRelation G n i a d (neg n b) (pos n b) (neg (n+1) b) (pos (n+1) b)
    (by unfold Step neg pos; omega) ((frame G n i).symm z) (rawColumn G n i z) ?_
    m f g hs hw ho hf
  intro m f g hs hw ho hf
  symm
  apply (columnReading G n i z _).mpr
  refine ⟨?_,otherReading G n i m g ho⟩
  rw [hf]
  exact selectedReading G n i a d m f g hd ha hs hw

lemma representative {Y : TopCat.{u}} {D E : Sectioned Y} (x : ab O D E) :
    ∃ (m : ℕ) (f : Maps (stage D m) (stage E m)), x = cls (D := D) (E := E) m f := by
  change Stable D E ∅ at x
  induction x using Quot.ind with
  | _ x => exact ⟨x.1,x.2,rfl⟩

end Column

open Column FaceModel
theorem prove_positiveColumn : positiveColumn.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M tr G n hn i j z
  let A := G.diskAction n i
  obtain ⟨d,hd,td,_⟩ := DiskLift.inverse hp.1 A.ha
  rw [ContinuousMap.Homotopy.symm_symm] at hd
  obtain ⟨a,ha,_,ta⟩ := DiskLift.inverse hq.1 A.hd
  obtain ⟨m,f,hf⟩ := representative (O := O) (aligned G n i z)
  obtain ⟨g,hs,hw,ho⟩ := Column.assemble G n i a d (neg (n+1) b + 1) (pos (n+1) b) m f
  have hg := identifyAligned G n i a d td ta z m f g hs hw ho hf
  exact fromSupported G n i j a d m f tr ha hd z hf g hg hs

end IndexGeometry.TOP08.CellPages.SectionIncidence
