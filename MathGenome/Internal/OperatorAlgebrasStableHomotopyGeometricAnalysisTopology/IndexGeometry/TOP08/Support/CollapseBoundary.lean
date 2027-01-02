import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseFiltered

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Boundary
def UnitSign (a : ℤ) := a = 1 ∨ a = -1

lemma UnitSign.mul {a b : ℤ} (ha : UnitSign a) (hb : UnitSign b) : UnitSign (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [UnitSign]

lemma UnitSign.sq {a : ℤ} (ha : UnitSign a) : a*a = 1 := by
  rcases ha with rfl|rfl <;> decide

def cumulative (s : ℤ → ℤ) : ℤ → ℤ
  | .ofNat 0 => 1
  | .ofNat (m+1) => cumulative s (.ofNat m) * s m
  | .negSucc 0 => s (-1)
  | .negSucc (m+1) => cumulative s (.negSucc m) * s (.negSucc (m+1))
termination_by i => i.natAbs
decreasing_by all_goals exact Nat.lt_succ_self _

lemma cumulative_unit {s : ℤ → ℤ} (hs : ∀ i, UnitSign (s i)) (i : ℤ) :
    UnitSign (cumulative s i) := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact Or.inl (by rw [cumulative])
    | succ n ih => rw [cumulative]; exact ih.mul (hs _)
  | negSucc n =>
    induction n with
    | zero => rw [cumulative]; exact hs _
    | succ n ih => rw [cumulative]; exact ih.mul (hs _)

lemma cumulative_step {s : ℤ → ℤ} (hs : ∀ i, UnitSign (s i)) (i : ℤ) :
    cumulative s (i+1) = cumulative s i * s i := by
  cases i with
  | ofNat n => exact cumulative.eq_2 s n
  | negSucc n =>
    cases n with
    | zero => exact (cumulative.eq_1 s).trans ((hs (-1)).sq.symm.trans
        (congrArg (· * s (-1)) (cumulative.eq_3 s).symm))
    | succ n =>
      rw [cumulative.eq_4, mul_assoc, (hs _).sq, mul_one]
      rfl

variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)}
  {k l n : ℕ} {a : classes (bare p l) (n+k+l)} (D : FilteredData p q k l n a)

def defect (s : ℤ → ℤ) : Prop :=
  ∀ r i x, D.f (r+1) (i+1) (TOP05.Couples.k D.B.S.C r i x) =
    s i • TOP05.Couples.k (translate D.B.T.couple n) r i (D.B.g r i x)

def assemble (s : ℤ → ℤ) (hs : ∀ i, UnitSign (s i)) (e : defect D s) :
    BoundaryData p q k l n a := by
  let ε := cumulative s
  have h : ∀ i, ε i = 1 ∨ ε i = -1 := cumulative_unit hs
  have h0 : ε 0 = 1 := cumulative.eq_1 s
  have ck : ∀ r i x, (ε (i+1) • D.f (r+1) (i+1)) (TOP05.Couples.k D.B.S.C r i x) =
      TOP05.Couples.k (translate D.B.T.couple n) r i ((ε i • D.B.g r i) x) := by
    intro r i x
    rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,map_zsmul,e r i x,smul_smul,
      show ε (i+1) = ε i * s i from cumulative_step hs i,mul_assoc,(hs _).sq,mul_one]
  let M : TOP05.Couples.Comparison D.B.S.C (translate D.B.T.couple n) :=
    ⟨fun r i => ε i • D.f r i,fun r i => ε i • D.B.g r i,D.signed_inc ε,D.signed_quo ε,ck⟩
  refine ⟨D,ε,h,h0,M,fun _ _ => rfl,fun _ _ => rfl,D.signed_square ε h0,?_⟩
  exact ⟨D.B.sec,D.B.th,D.B.localIso,D.B.disks,D.B.row,D.B.insert,D.B.split,D.B.single,
    D.B.lift,D.B.d₁,D.B.d₂,D.B.H,D.B.K,D.B.cellular,D.B.transport,D.B.out,
    fun _ i => ε i,fun _ => h,D.B.represents,D.B.encode,D.B.raise,
    D.B.signedFormula (fun _ i => ε i) (fun _ => h)⟩
end Boundary
namespace Shifts
open FibreStableCone SectionDegree FibreThomTower Interval.Latitude
variable {O : Operations.{u}} (P : Precomposition O) {L : Cancellation O}
  {X : TopCat.{u}} {D E F : Sectioned X}

include P in
lemma scalePost (laws : StableConeLaws O L) {f g : Maps D E} {a : ℤ}
    (h : Scales O f g a) (x : ab O F D) :
    letI := O.group F E ∅
    (post O F f x : ab O F E) = a • (post O F g x : ab O F E) := by
  letI := O.group F E ∅
  suffices e : ∀ n (v : Maps (stage F n) (stage D n)),
      (post O F f (value O n v) : ab O F E) =
        a • (post O F g (value O n v) : ab O F E) by
    change Stable F D ∅ at x
    induction x using Quot.ind with
    | _ z => exact e z.1 z.2
  clear x
  intro n v
  induction n generalizing D E F with
  | zero =>
    unfold value
    rw [post_cls,post_cls,O.start,O.start]
    exact h.precomp P v
  | succ n ih =>
    let w := renameMap (tail_eq F n).symm (tail_eq D n).symm v
    let d : ab O F.suspend E.suspend ≃+ ab O F E := L.drop _ _ ∅
    have hv : value O (n+1) v =
        L.drop F D ∅ (value (D := F.suspend) (E := D.suspend) O n w) := by
      unfold value
      rw [L.formula]
      have undo {A B C G : Sectioned X} (e : A = B) (i : C = G) (v : Maps B G) :
          renameMap e i (renameMap e.symm i.symm v) = v := by subst B G; rfl
      rw [show renameMap (tail_eq F n) (tail_eq D n) w = v from undo _ _ _]
    rw [hv,← laws.natural,← laws.natural,one_eq,one_eq]
    exact (congrArg d (ih (h.raise L) w)).trans (map_zsmul d _ _)

variable {v : Arrow.{u}} {a b c d : ℕ}
include P in
lemma twist_sign (laws : StableConeLaws O L) (t : One O L v a b)
    (x : bd O v a b) :
    t.change.last x = -suspendClass O L (src a) (stage v.U b).suspend x := by
  have eq : t.twist = swap (stage v.U b) := by
    apply extLat
    intro s
    apply FibreSectionModel.Layer.lat_ind
    · intro y
      rw [FibreStableCone.axis,t.twist.based,(swap _).based]
    · intro u z
      exact (t.swap s u z).trans (swap_square s u z).symm
  rw [t.last,eq]
  refine (scalePost P laws (swap_neg O P _) _).trans ?_
  letI := O.group (src (a+1)) (stage v.U b).suspend.suspend ∅
  rw [post_ident,neg_one_zsmul]

include P in
lemma last (laws : StableConeLaws O L) {p : Change O v a b c d} (h : Route O L v a b p) :
    ∃ e : grp O a (b+1) v.U ≃+ grp O c (d+1) v.U, Shifted O L v.U a (b+1) e ∧
      ∀ x, p.last x = (-1 : ℤ)^(c-a) • e x := by
  induction h with
  | start =>
    refine ⟨_,.start,fun x => ?_⟩
    rw [Nat.sub_self,pow_zero,one_zsmul]
    rfl
  | @next c d p _ t ih =>
    obtain ⟨e,he,eq⟩ := ih
    refine ⟨_,.step he,fun x => ?_⟩
    have l := le he
    change t.change.last (p.last x) = _
    rw [twist_sign P laws,eq,map_zsmul,show c+1-a = c-a+1 by omega,pow_succ',mul_smul,
      neg_one_zsmul]
    rfl
variable {A : Sectioned pt.{u}} {a' b' c' d' : ℕ}

lemma unique {e g : grp O a b A ≃+ grp O c d A}
    (h : Shifted O L A a b e) (k : Shifted O L A a b g) : e = g := by
  induction h with
  | start =>
    cases k with
    | start => rfl
    | step y => have := le y; omega
  | @step c d e h ih =>
    cases k with
    | start => have := le h; omega
    | @step _ _ g k => rw [ih k]

lemma trans {e : grp O a b A ≃+ grp O c d A} {g : grp O c d A ≃+ grp O c' d' A}
    (h : Shifted O L A a b e) (k : Shifted O L A c d g) :
    Shifted O L A a b (e.trans g) := by
  induction k with
  | start => exact h
  | step _ ih => exact .step ih

lemma undoAlign (A : Sectioned pt.{u}) (i : Step a b a' b') :
    Shifted O L A a' b' (c := a) (d := b+1)
      (FibreThomTower.align O L A a b a' b' i).symm := by
  rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold FibreThomTower.align
    rw [dif_pos rfl]
    exact .step .start
  · unfold FibreThomTower.align
    rw [dif_neg (by omega)]
    exact .start

lemma alignShift (i : Step a b a' b') (j : Step c d c' d')
    {e : grp O a (b+1) A ≃+ grp O c (d+1) A}
    {g : grp O a' b' A ≃+ grp O c' d' A}
    (h : Shifted O L A a (b+1) e) (k : Shifted O L A a' b' g)
    (x : grp O a (b+1) A) :
    g (FibreThomTower.align O L A a b a' b' i x) =
      FibreThomTower.align O L A c d c' d' j (e x) := by
  let f := FibreThomTower.align O L A a b a' b' i
  apply (FibreThomTower.align O L A c d c' d' j).symm.injective
  rw [AddEquiv.symm_apply_apply]
  have eq := unique (trans k (undoAlign A j)) (trans (undoAlign A i) h)
  exact (DFunLike.congr_fun eq (f x)).trans (congrArg e (f.symm_apply_apply x))

include P in
lemma shiftedConnecting (laws : StableConeLaws O L) {p : Change O v a b c d}
    (h : Route O L v a b p) (i : Step a b a' b') (j : Step c d c' d')
    {g : grp O a' b' v.U ≃+ grp O c' d' v.U} (k : Shifted O L v.U a' b' g)
    (x : rel O v a b) :
    FibreThomTower.connecting O L v.v c d c' d' j (p.middle x) =
      (-1 : ℤ)^(c-a) • g (FibreThomTower.connecting O L v.v a b a' b' i x) := by
  obtain ⟨e,he,eq⟩ := last P laws h
  change FibreThomTower.align O L v.U c d c' d' j (delta O v c d (p.middle x)) = _
  rw [← p.k,eq,map_zsmul,← alignShift i j he k]
  rfl
end Shifts

namespace Boundary
open FibreStableCone Interval.Latitude
section Cone
variable {D U V Z : Sectioned pt.{u}}

/-- The lifted disk starts at zero and ends in the old skeleton.
Closing it by the forward cone cylinder gives a representative
whose projection and boundary are computed by complementary pinches. -/
theorem closeDisk (O : Operations.{u}) (v : Maps U V) (π : Maps (cone v) Z)
    (side : ∀ t z, π.map (cyl v (t,z)) = Z.sec .unit)
    (g : Maps D U) (H : C(I × D.total,V.total))
    (start : ∀ z, H (0,z) = V.sec .unit)
    (finish : ∀ z, H (1,z) = v.map (g.map z))
    (axisH : ∀ t, H (t,D.sec .unit) = V.sec .unit)
    (f : Maps D.suspend Z)
    (proj : ∀ t z, π.map ((incl v).map (H (t,z))) =
      f.map (D.latitude (unitInterval.symm t,z))) :
    ∃ w : Maps D.suspend (cone v),
      value (D := D.suspend) (E := Z) O 0 (comp π w) =
        -value (D := D.suspend) (E := Z) O 0 f ∧
      value (D := D.suspend) (E := U.suspend) O 0 (comp (boundary v) w) =
        value (D := D.suspend) (E := U.suspend) O 0 (up g) := by
  let p (t : I) (z : D.total) :=
    if (t : ℝ) ≤ 1/2 then (incl v).map (H (clip (2*t),z))
    else cyl v (clip (2*t-1),g.map z)
  have hc : Continuous (fun x : I × D.total => p x.1 x.2) := by
    have cc : Continuous clip := continuous_projIcc (h := zero_le_one)
    unfold p
    refine continuous_if_le (by fun_prop) (by fun_prop) ?_ ?_ ?_
    · exact ((incl v).map.continuous.comp (H.continuous.comp
        ((cc.comp (by fun_prop)).prodMk continuous_snd))).continuousOn
    · exact ((cyl v).continuous.comp ((cc.comp (by fun_prop)).prodMk
        (g.map.continuous.comp continuous_snd))).continuousOn
    · intro x hx
      rw [hx,show (2:ℝ)*(1/2) = 1 by norm_num,sub_self,clip_one,clip_zero,cyl0,finish]
  let path (z : D.total) : Path ((cone v).sec (D.proj z)) ((cone v).sec (D.proj z)) :=
    ⟨⟨fun t => p t z,hc.comp (continuous_id.prodMk continuous_const)⟩,by
      unfold p
      norm_num [clip_zero,start]
      <;> rfl,by
      unfold p
      norm_num [clip_one,cyl1]
      <;> rfl⟩
  let w := build D (cone v) ∅ path (hc.comp continuous_swap) (fun _ _ => rfl)
    (by
      intro x t
      change p t (D.sec .unit) = _
      unfold p
      split
      · rw [axisH]; rfl
      · rw [g.based,cyl_axis]) (fun _ h => h.elim)
  refine ⟨w,?_,?_⟩
  · have hp : Pinch (reverse f) (nil _ _ ∅) (comp π w) := by
      intro t z
      change π.map (p t z) = _
      unfold p
      split
      · exact proj _ _
      · exact side _ _
    rw [pinch_value O hp,reverse_value]
    have hz : value (D := D.suspend) (E := Z) O 0 (nil _ _ ∅) = 0 :=
      (O.law D.suspend Z ∅).1 0 _ (fun _ => rfl)
    erw [hz,add_zero]
  · have hp : Pinch (nil _ _ ∅) (up g) (comp (boundary v) w) := by
      intro t z
      change (boundary v).map (p t z) = _
      unfold p
      split
      · rfl
      · exact (up_lat g _ z).symm
    rw [pinch_value O hp]
    have hz : value (D := D.suspend) (E := U.suspend) O 0 (nil _ _ ∅) = 0 :=
      (O.law D.suspend U.suspend ∅).1 0 _ (fun _ => rfl)
    erw [hz,zero_add]
end Cone
section Cylinder
open Relative FibreSectionModel FibreSectionModel.Layer Detection
variable {X : TopCat.{u}} {D E : Sectioned X} {A : Set X}

/-- Push the reversed cylinder to its rim by lifting the reversed path.
At time u the base uses lift u and the cylinder uses lift (max u t). -/
lemma cylinderTrack (m : ℕ) (f g : Maps (stage (obj D A) m) E)
    (v : I → Maps (stage D m) E)
    (hc : Continuous fun w : I × (stage D m).total => (v w.1).map w.2)
    (a : ∀ w z, f.map (atWord _ m w ((includeBase D A).map z)) =
      (v 0).map (atWord D m w z))
    (b : ∀ w z, g.map (atWord _ m w ((includeBase D A).map z)) =
      (v 1).map (atWord D m w z))
    (c : ∀ w t z, f.map (atWord _ m w (Relative.cylinder D A (t,z))) =
      (v t).map (atWord D m w z.val))
    (d : ∀ w t z, g.map (atWord _ m w (Relative.cylinder D A (t,z))) =
      (v 1).map (atWord D m w z.val))
    (e : ∀ z : (stage D m).total, (stage D m).proj z ∈ A →
      (v 1).map z = E.sec ((stage D m).proj z)) :
    Track f g := by
  induction m generalizing E with
  | zero =>
    let raw : C(I × (D.total ⊕ (I × part D A)),E.total) :=
      ⟨fun z => z.2.elim (fun y => (v z.1).map y)
        (fun y => (v (max z.1 y.1)).map y.2.val),
        ((continuous_sumElim.2 ⟨hc,hc.comp
          ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd.subtype_val)⟩).comp
          Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
    let H := liftInterval (r := Relative.Rel D A) raw (by
      intro u _ _ h
      cases h with
      | bottom z =>
        change (v (max u 0)).map z.val = (v u).map z.val
        rw [max_eq_left (show (0 : I) ≤ u from u.property.1)]
      | top z =>
        change (v (max u 1)).map z.val = (v u).map (D.sec (D.proj z.val))
        erw [max_eq_right (show u ≤ (1 : I) from u.property.2),(v u).based]
        exact e z.val z.property
      | axis t x => exact ((v (max u t)).based x.val).trans ((v u).based x.val).symm)
    refine ⟨H,?_,?_,?_,fun t x => (v t).based x,fun _ _ h => h.elim⟩
    · intro z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z|⟨t,z⟩
        · exact (a () z).symm
        · change (v (max 0 t)).map z.val = _
          rw [max_eq_right (show (0 : I) ≤ t from t.property.1)]
          exact (c () t z).symm
    · intro z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z|⟨t,z⟩
        · exact (b () z).symm
        · change (v (max 1 t)).map z.val = _
          rw [max_eq_left (show t ≤ (1 : I) from t.property.2)]
          exact (d () t z).symm
    · intro u z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z|⟨t,z⟩
        · exact (v u).over z
        · exact (v (max u t)).over z.val
  | succ m ih =>
    let W : C((I × (stage D m).total) × I,E.total) :=
      ⟨fun w => (v w.1.1).map ((stage D m).latitude (w.2,w.1.2)),
        hc.comp (continuous_fst.fst.prodMk ((stage D m).latitude.continuous.comp
          (continuous_snd.prodMk continuous_fst.snd)))⟩
    obtain ⟨H,h₀,h₁,hp,hs,_⟩ := ih (curried f) (curried g) (fun t => curried (v t))
      (W.curry.continuous.subtype_mk _)
      (fun w z => Subtype.ext (ContinuousMap.ext fun s => a (s,w) z))
      (fun w z => Subtype.ext (ContinuousMap.ext fun s => b (s,w) z))
      (fun w t z => Subtype.ext (ContinuousMap.ext fun s => c (s,w) t z))
      (fun w t z => Subtype.ext (ContinuousMap.ext fun s => d (s,w) t z))
      (fun z hz => Subtype.ext (ContinuousMap.ext fun s => e ((stage D m).latitude (s,z)) hz))
    let T := overDeloop (show OverTrack (normal f).curry (normal g).curry from
      ⟨H,h₀,h₁,hp,hs⟩)
    exact ⟨T.H,T.start,T.stop,T.proj,T.sec,fun _ _ h => h.elim⟩

open Extension
variable {W : TopCat.{u}} {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}
  [CWStructure X] [Finite (Σ j, Cell X j)]

abbrev param : BasedSpace.{u} := based (ULift.{u} I) (.up 0)
def ends : Set param.{u} := {t | t.down = 0 ∨ t.down = 1}

def slice (r : ℤ) (s : LayerSection D.suspend E r) (t : I) : LayerSection D E r where
  map := s.map.comp ⟨fun z => ⟨D.latitude (unitInterval.symm t,z.val),z.property⟩,
    (D.latitude.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  «over» z := s.over _
  based x := by
    refine Eq.trans (congrArg s.map (Subtype.ext (FibreStableCone.axis D _ x.val))) (s.based x)
  vanishes z hz := s.vanishes _ hz

lemma liftReversed (T : Transport D E H K) (hd : Mobile D) (he : Mobile E)
    (n : ℤ) (r : ℕ) (h : productSkeleton d₁ d₂ n) (s : LayerSection D.suspend E r) :
    Nonempty (T.Connecting (Z := param.{u}) ends (Or.inl rfl) n r
      (fun t => slice r s t.down)) := by
  letI : CompactSpace param.{u} := inferInstanceAs (CompactSpace (ULift.{u} I))
  letI : LocallyCompactSpace param.{u} := inferInstanceAs (LocallyCompactSpace (ULift.{u} I))
  have closed : IsClosed ends.{u} :=
    (isClosed_eq continuous_uliftDown continuous_const).union
      (isClosed_eq continuous_uliftDown continuous_const)
  letI : CompactSpace ends.{u} := isCompact_iff_compactSpace.mp closed.isCompact
  letI : T2Space param.{u} := inferInstanceAs (T2Space (ULift.{u} I))
  letI : LocallyCompactSpace (↥(show Set param.{u} from ends)) := inferInstanceAs (LocallyCompactSpace (↥ends.{u}))
  refine T.connecting (Z := param.{u}) hd he ends (Or.inl rfl) n r h _
    ?_ ?_ ⟨fun z => .up (min z.1 z.2.down),
      continuous_uliftUp.comp (continuous_fst.min (continuous_uliftDown.comp continuous_snd))⟩
    (fun z => congrArg ULift.up (min_eq_left (show (0:I) ≤ z.down from z.down.property.1)))
    (fun z => congrArg ULift.up (min_eq_right (show z.down ≤ (1:I) from z.down.property.2)))
    (fun t => congrArg ULift.up (min_eq_right (show (0:I) ≤ t from t.property.1)))
  · exact s.map.continuous.comp ((D.latitude.continuous.comp
      ((unitInterval.continuous_symm.comp (continuous_uliftDown.comp continuous_fst)).prodMk
        continuous_snd.subtype_val)).subtype_mk _)
  · intro b hb z
    refine Eq.trans (congrArg s.map (Subtype.ext ?_)) (s.based ((restrict D _).proj z))
    change D.latitude (unitInterval.symm b.down,z.val) = D.suspend.sec (D.proj z.val)
    rcases hb with hb|hb
    · rw [hb,unitInterval.symm_zero,lat1]
    · rw [hb,unitInterval.symm_one,lat0]

end Cylinder
end Boundary

namespace Boundary
open FibreThomTower SectionDegree FibreStableCone
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)}
  {k l n : ℕ} {a : classes (bare p l) (n+k+l)}
  {O : Operations.{u}} (P : Precomposition O) {L : Cancellation O}
  {T : ThomTower O L q l}

def routeSign (n k l : ℕ) (i : ℤ) : ℤ :=
  (-1 : ℤ)^((n+k+l+(-i).toNat) - pos l (i-n))

lemma routeUnit (n k l : ℕ) (i : ℤ) : UnitSign (routeSign n k l i) := by
  unfold routeSign
  generalize _ - pos l (i-n) = m
  induction m with
  | zero => exact Or.inl (pow_zero _)
  | succ m ih => rw [pow_succ]; exact ih.mul (Or.inr rfl)

lemma bigStep (n k l : ℕ) (i : ℤ) :
    Step (n+k+l+(-i).toNat) (k+i.toNat)
      (n+k+l+(-(i+1)).toNat) (k+(i+1).toNat) := by unfold Step; omega

include P in
lemma presented (laws : StableConeLaws O L)
    (B : Presentation (diagram O L q l) T.couple T.target)
    (r r' i i' : ℤ) (hr : r' = r+1) (hi : i' = i+1)
    {c d c' d' : ℕ} (j : Step c d c' d')
    {s : Change O (⟨_,_,advance q r⟩) (pos l i) (neg l i) c d}
    (hs : Route O L _ _ _ s)
    {g : grp O (pos l i') (neg l i') (atPt (thomOn q (skeleton X (-r')))) ≃+
      grp O c' d' (atPt (thomOn q (skeleton X (-r'))))}
    (hg : Shifts.Shifted O L _ _ _ g)
    (x : T.couple.E r i) :
    HEq (FibreThomTower.connecting O L (advance q r) c d c' d' j (s.middle (B.e r i x)))
      ((-1 : ℤ)^(c-pos l i) • g (B.d r' i' ((T.couple.k r r' i i' hr hi).hom x))) := by
  subst r' i'
  rw [show (T.couple.k r (r+1) i (i+1) rfl rfl).hom x = TOP05.Couples.k T.couple r i x from rfl,
    B.bd]
  exact heq_of_eq (Shifts.shiftedConnecting P laws hs (shifts l i) j hg _)

variable (D : FilteredData p q k l n a)

def normalizedBoundary (r i : ℤ) (x : D.B.S.C.E r i) :=
  FibreThomTower.connecting D.B.O D.B.L (advance q (r-n)) _ _ _ _ (bigStep n k l i)
    ((D.B.out r i).shift.middle (D.B.th.e (r-n) (i-n) (D.B.g r i x)))

lemma normalized_eq (laws : StableConeLaws D.B.O D.B.L)
    (r i : ℤ) (x : D.B.S.C.E r i) :
    HEq (normalizedBoundary D r i x)
      (routeSign n k l i • (D.B.out (r+1) (i+1)).shift.right
        (D.B.th.d (r+1-n) (i+1-n)
          (TOP05.Couples.k (translate D.B.T.couple n) r i (D.B.g r i x)))) :=
  presented (T := D.B.T) D.B.P laws D.B.th (r-n) (r+1-n) (i-n) (i+1-n)
    (by omega) (by omega) (bigStep n k l i) (D.B.out r i).route
    (Shifts.right (D.B.out (r+1) (i+1)).route) (D.B.g r i x)

def finiteEquation (sig : ℤ → ℤ) : Prop :=
  ∀ r i x, HEq (normalizedBoundary D r i x)
    (sig i • (D.B.out (r+1) (i+1)).shift.right
      (D.B.th.d (r+1-n) (i+1-n) (D.f (r+1) (i+1) (TOP05.Couples.k D.B.S.C r i x))))

def ofFinite (laws : StableConeLaws D.B.O D.B.L) (sig : ℤ → ℤ)
    (hs : ∀ i, UnitSign (sig i)) (e : finiteEquation D sig) :
    BoundaryData p q k l n a := by
  refine assemble D (fun i => sig i * routeSign n k l i)
    (fun i => UnitSign.mul (hs i) (routeUnit n k l i)) ?_
  intro r i x
  have h := eq_of_heq ((e r i x).symm.trans (normalized_eq D laws r i x))
  apply (D.B.th.d (r+1-n) (i+1-n)).injective
  apply (D.B.out (r+1) (i+1)).shift.right.injective
  rw [map_zsmul,map_zsmul,mul_smul,← h,smul_smul,(hs i).sq,one_smul]
end Boundary

namespace Boundary
open Extension
variable {W X : TopCat.{u}} [CWStructure X]
    {D E : Sectioned X} {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}
    [LocallyCompactSpace W] (T : Transport D E H K) (a b : ℕ) (n r : ℤ)
    (s : LayerSection (stage D a).suspend (stage E b) r)

lemma slice_formula (h : productSkeleton d₁ d₂ n) (t : I)
    {g : BasedMap (rebase ι (stage D a).suspend).reduced (layerSpace (stage E b) n r)}
    {f : BasedMap (rebase ι (stage D a)).reduced (layerSpace (stage E b) n r)}
    (hg : (T.bi (a+1) b).LayerFormula n r s g)
    (hf : (T.bi a b).LayerFormula n r (slice r s t) f)
    (z : (rebase ι (stage D a)).total) :
    f ((rebase ι (stage D a)).collapse z) =
      g ((rebase ι (stage D a).suspend).collapse (Transport.latInput (unitInterval.symm t) z)) := by
  have hz : z ∈ rectangle (rebase ι (stage D a)) d₁ d₂ n r ∪
      old (rebase ι (stage D a)) d₁ d₂ n r := by
    rw [rectangleCover _ _ _ _ _ h]; trivial
  rcases hz with hz|hz
  · refine (hf.2 ⟨z,hz⟩).trans (Eq.trans ?_ (hg.2 ⟨Transport.latInput (unitInterval.symm t) z,hz⟩).symm)
    apply congrArg (insertLayer _ n r)
    apply Subtype.ext
    apply congrArg (T.bi a b).outFamily
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply congrArg Subtype.val
    apply congrArg s.map
    apply Subtype.ext
    exact ((T.iterate a).in_lat 1 (unitInterval.symm t) z).symm
  · exact (hf.1 z hz).trans (hg.1 (Transport.latInput (unitInterval.symm t) z) hz).symm
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative
variable {X : TopCat.{u}} {D E F : Sectioned X} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {A B : Set X} {h : A ⊆ B} {i : ℤ}

/-- Move the distinguished suspension of delta out past the finite
stabilization coordinates, preserving the reversed parameter. -/
def outer (v : Maps D E.suspend) : ∀ m, Maps (stage D m) (stage E m).suspend
  | 0 => v
  | m+1 => comp (swap (stage E m)) (up (outer v m))

lemma outer_lat (v : Maps D E.suspend) (m : ℕ) (s : I) (z : (stage D m).total)
    (t : I) (y : (stage E m).total)
    (hv : (outer v m).map z = (stage E m).latitude (t,y)) :
    (outer v (m+1)).map ((stage D m).latitude (s,z)) =
      (stage E m).suspend.latitude (t,(stage E m).latitude (s,y)) := by
  change (swap (stage E m)).map ((up (outer v m)).map _) = _
  rw [up_lat,hv]
  exact swap_square s t y

def moveDelta (C : SectionModel.Comparison O P L D F h i) (m : ℕ) :
    Maps (stage (obj D B) ((-(i+1)).toNat+m))
      (stage (localObj D h) ((-(i+1)).toNat+m)).suspend :=
  renameMap (flatten _ _ _) (congrArg Sectioned.suspend (flatten _ _ _)) (outer C.delta m)

lemma move_step (C : SectionModel.Comparison O P L D F h i) (m : ℕ) :
    moveDelta C (m+1) =
    comp (swap (stage (localObj D h) ((-(i+1)).toNat+m))) (up (moveDelta C m)) := by
  have aux {D E D' E' : Sectioned X} (p : D = D') (q : E = E') (v : Maps D E.suspend) :
      renameMap (congrArg Sectioned.suspend p)
        (congrArg Sectioned.suspend (congrArg Sectioned.suspend q)) (comp (swap E) (up v)) =
      comp (swap E') (up (renameMap p (congrArg Sectioned.suspend q) v)) := by
    subst D' E'; rfl
  exact aux (flatten (obj D B) (-(i+1)).toNat m)
    (flatten (localObj D h) (-(i+1)).toNat m) (outer C.delta m)

lemma move_cyl (C : SectionModel.Comparison O P L D F h i) (m : ℕ)
    (w : Word ((-(i+1)).toNat+m)) (t : I) (z : part D B) :
    (moveDelta C m).map (atWord (obj D B) _ w (Relative.cylinder D B (t,z))) =
      (stage (localObj D h) ((-(i+1)).toNat+m)).latitude
        (unitInterval.symm t,atWord (localObj D h) _ w (piece D h z)) := by
  induction m with
  | zero => exact C.delta_cyl w t z
  | succ m ih =>
    rw [move_step]
    let j := (-(i+1)).toNat+m
    change (swap (stage (localObj D h) j)).map ((up (moveDelta C m)).map
      ((stage (obj D B) j).latitude (w.1,atWord _ j w.2 _))) = _
    rw [up_lat,ih]
    exact swap_square _ _ _

lemma move_base (C : SectionModel.Comparison O P L D F h i) (m : ℕ)
    (w : Word ((-(i+1)).toNat+m)) (z : D.total) :
    (moveDelta C m).map (atWord (obj D B) _ w ((includeBase D B).map z)) =
      (stage (localObj D h) ((-(i+1)).toNat+m)).suspend.sec (D.proj z) := by
  induction m with
  | zero => exact C.delta_base w z
  | succ m ih =>
    rw [move_step]
    let j := (-(i+1)).toNat+m
    change (swap (stage (localObj D h) j)).map ((up (moveDelta C m)).map
      ((stage (obj D B) j).latitude (w.1,atWord _ j w.2 _))) = _
    rw [up_lat,ih,FibreStableCone.axis,(swap _).based]
    rfl
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative
variable {X : TopCat.{u}} {D E F : Sectioned X} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {A B : Set X} {h : A ⊆ B} {i : ℤ}

lemma outer_eq (O : Operations.{u}) (v : Maps D E.suspend) (m : ℕ) :
    outer v m = comp (exchange E m) (O.liftMap v m) := by
  induction m with
  | zero => rw [O.start]; rfl
  | succ m ih =>
    apply extLat
    intro t z
    change (swap (stage E m)).map ((up (outer v m)).map ((stage D m).latitude (t,z))) =
      (swap (stage E m)).map ((up (exchange E m)).map
        ((O.liftMap v (m+1)).map ((stage D m).latitude (t,z))))
    erw [up_lat,ih,O.step v m t z,up_lat] <;> rfl

lemma outer_sign (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (v : Maps D E.suspend) (m : ℕ) :
    Scales O (outer v m) (comp (recast (tail_eq E m)) (O.liftMap v m)) ((-1)^m) := by
  rw [outer_eq O]
  exact (exchange_sign O P L E m).precomp P _

lemma sectionTrack (C : SectionModel.Comparison O P L D F h i) (m : ℕ)
    (g : Maps (stage (localObj D h) ((-(i+1)).toNat+m)).suspend E)
    (v : I → Maps (stage D ((-(i+1)).toNat+m)) E)
    (hc : Continuous fun w : I × (stage D ((-(i+1)).toNat+m)).total => (v w.1).map w.2)
    (h₀ : ∀ z, (v 0).map z = E.sec ((stage D ((-(i+1)).toNat+m)).proj z))
    (h₁ : ∀ z, (stage D ((-(i+1)).toNat+m)).proj z ∈ B →
        (v 1).map z = E.sec ((stage D ((-(i+1)).toNat+m)).proj z))
    (hv : ∀ w t (z : part D B),
      g.map ((stage (localObj D h) ((-(i+1)).toNat+m)).latitude
        (unitInterval.symm t,atWord (localObj D h) _ w (piece D h z))) =
      (v t).map (atWord D ((-(i+1)).toNat+m) w z.val))
    (y : Maps (stage (obj D B) ((-(i+1)).toNat+m)) E)
    (hy : Column.Realizes (D := D) (A := B) ((-(i+1)).toNat+m)
      ⟨(v 1).map,(v 1).over,(v 1).based,h₁⟩ y) :
    Track (comp g (moveDelta C m)) y := by
  refine cylinderTrack _ _ _ v hc ?_ hy.1 ?_ ?_ h₁
  · intro w z
    exact (congrArg g.map (move_base C m w z)).trans ((g.based _).trans
      ((congrArg E.sec (Encoding.word_over D _ w z).symm).trans (h₀ _).symm))
  · intro w t z
    exact (congrArg g.map (move_cyl C m w t z)).trans (hv w t z)
  · intro w t z
    have a := Encoding.word_over D ((-(i+1)).toNat+m) w z.val
    exact (hy.2 w t z).trans ((congrArg E.sec a.symm).trans (h₁ _ (a.symm ▸ z.property)).symm)
end Boundary
namespace Boundary
open Relative Extension FibreStableCone
variable {X W : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {D E F : Sectioned X} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {i : ℤ} {r : ℕ}
  {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}

theorem rimRepresentative (J : Adjunction O)
    (C : SectionModel.Comparison O P L D F (stepIncl r) i) (m : ℕ)
    (T : Transport (stage D ((-(i+1)).toNat+m)) E H K)
    (s : LayerSection (stage D ((-(i+1)).toNat+m)).suspend E r)
    (n : ℤ) (R : T.Connecting (Z := param.{u}) ends (Or.inl rfl) n r
      (fun t => slice r s t.down))
    (g : Maps (stage (localObj D (stepIncl r)) ((-(i+1)).toNat+m)).suspend E)
    (hg : Encoding.Realizes (D := D) ((-(i+1)).toNat+m+1) (Encoding.toFlat r s) g) :
    ∃ (u : MapRel (stage D ((-(i+1)).toNat+m)) E (skeleton X ((r:ℤ)+1-1)))
      (y : Maps (stage (column D ((r:ℤ)+1)) ((-(i+1)).toNat+m)) E),
      u.map = (R.lift (.up 1)).map ∧ Column.Realizes (D := D) ((-(i+1)).toNat+m) u y ∧
      Track (comp g (moveDelta C m)) y := by
  let j := (-(i+1)).toNat+m
  let v (t : I) := R.lift (.up t)
  have e (z : (stage D j).total) (hz : (stage D j).proj z ∈ skeleton X ((r:ℤ)+1-1)) :
      (v 1).map z = E.sec ((stage D j).proj z) :=
    R.boundaryZero ⟨.up 1,Or.inr rfl⟩ z (Transport.nested (by omega) hz)
  let u : MapRel (stage D j) E (skeleton X ((r:ℤ)+1-1)) :=
    ⟨(v 1).map,(v 1).over,(v 1).based,e⟩
  obtain ⟨y,hy⟩ := Column.realize J (D := D) j u
  refine ⟨u,y,rfl,hy,sectionTrack C m g v
    (R.continuous_lift.comp ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd))
    R.marked e ?_ y hy⟩
  intro w t z
  let a := Encoding.partWord D j w z
  let b : (restrict (stage D j) (skeleton X r)).total :=
    ⟨a.val,Transport.nested (by omega) a.property⟩
  refine (hg.1 (unitInterval.symm t,w) z).trans ?_
  exact (congrArg (fun l : LayerSection (stage D j) E r => (l.map b).val)
    (R.agrees (.up t))).symm
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative SectionDegree
variable {X : TopCat.{u}} {D E F : Sectioned X}
  (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

include L in
lemma pullOuter (v : Maps D E.suspend) (m : ℕ)
    (g : Maps (stage E m).suspend (stage F m))
    (y : Maps (stage D m) (stage F m)) (ht : Track (comp g (outer v m)) y) :
    value O m y = (-1 : ℤ)^m • SectionDegree.pull O P F v
      (value (D := E.suspend) (E := F) O m (renameMap (tail_eq E m).symm rfl g)) := by
  have eq : comp g (comp (recast (tail_eq E m)) (O.liftMap v m)) =
      FibreSectionModel.Layer.comp (renameMap (tail_eq E m).symm rfl g) (O.liftMap v m) := by
    have aux {A B C U : Sectioned X} (e : A = B) (f : Maps B C) (w : Maps U A) :
        comp f (comp (recast e) w) =
        FibreSectionModel.Layer.comp (renameMap e.symm rfl f) w := by subst B; rfl
    exact aux (tail_eq E m) g _
  have hs := (outer_sign O P L v m).postcomp g
  rw [eq] at hs
  refine (track_value O m ht).symm.trans ?_
  refine (reduce_value O L m _).symm.trans ((congrArg (reduceStage O L D F m) hs).trans ?_)
  rw [map_zsmul,reduce_value]
  exact congrArg (((-1 : ℤ)^m) • ·) (FibreSectionModel.Layer.preCls O P F v m _).symm

include L in
lemma pullFlat (a b m : ℕ) (v : Maps (stage D a) (stage E a).suspend)
    (g : Maps (stage E (a+m)).suspend (stage F (b+m)))
    (y : Maps (stage D (a+m)) (stage F (b+m)))
    (ht : Track (comp g (renameMap (flatten D a m)
      (congrArg Sectioned.suspend (flatten E a m)) (outer v m))) y) :
    value (D := stage D a) (E := stage F b) O m
      (renameMap (flatten D a m).symm (flatten F b m).symm y) =
    (-1 : ℤ)^m • SectionDegree.pull O P (stage F b) v
      (value (D := (stage E a).suspend) (E := stage F b) O m
        (renameMap (tail_eq (stage E a) m).symm rfl
          (renameMap (congrArg Sectioned.suspend (flatten E a m)).symm
            (flatten F b m).symm g))) := by
  apply pullOuter O P L
  have aux {A B C A' B' C' : Sectioned X} (e : A = A') (f : B = B') (h : C = C')
      (u : Maps A B.suspend) (g : Maps B'.suspend C') (y : Maps A' C')
      (t : Track (comp g (renameMap e (congrArg Sectioned.suspend f) u)) y) :
      Track (comp (renameMap (congrArg Sectioned.suspend f).symm h.symm g) u)
        (renameMap e.symm h.symm y) := by subst A' B' C'; exact t
  exact aux (flatten D a m) (flatten E a m) (flatten F b m) (outer v m) g y ht
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative SectionDegree Extension
variable {X U V W : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ}
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O} {i : ℤ} {r : ℕ}
  {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}

def alignedValue {D E : Sectioned X} (O : Operations.{u}) (a b m : ℕ)
    (g : Maps (stage D (a+m)).suspend (stage E (b+m))) :
    ab O (stage D a).suspend (stage E b) :=
  value O m (renameMap (tail_eq (stage D a) m).symm rfl
    (renameMap (congrArg Sectioned.suspend (flatten D a m)).symm
      (flatten E b m).symm g))

theorem sectionBoundary (J : Adjunction O)
    (C : SectionModel.Comparison O P L (source p l unitParam) (target q k) (stepIncl r) i)
    (m : ℕ)
    (T : Transport (domain p l ((-(i+1)).toNat+m)) (codomain q k ((i+1).toNat+m)) H K)
    (s : LayerSection (domain p l ((-(i+1)).toNat+m)).suspend (codomain q k ((i+1).toNat+m)) r)
    (n : ℤ) (R : T.Connecting (Z := param.{u}) ends (Or.inl rfl) n r
      (fun t => slice r s t.down))
    (g : Maps (stage (localObj (source p l unitParam) (stepIncl r)) ((-(i+1)).toNat+m)).suspend
      (codomain q k ((i+1).toNat+m)))
    (hg : Encoding.Realizes (D := source p l unitParam) ((-(i+1)).toNat+m+1)
      (Encoding.toFlat r s) g)
    (x : localGroup O (source p l unitParam) (target q k) r i)
    (hx : align O L _ _ _ _ _ _ (indices i) x =
      post O _ (pathIn O q k (i+1))
        (alignedValue (D := localObj (source p l unitParam) (stepIncl r)) (E := bare q k)
          O (-(i+1)).toNat (i+1).toNat m g)) :
    ∃ u : globalStrict p q k l ((r:ℤ)+1) (i+1) m,
      u.map = (R.lift (.up 1)).map ∧
      ColumnEncodes p q k l O ((r:ℤ)+1) (i+1) m u
        ((-1 : ℤ)^m • connecting O P (target q k) (change (source p l unitParam) (stepIncl r))
          i (C.iso x)) := by
  obtain ⟨u,y,eu,hy,ht⟩ := rimRepresentative J C m T s n R g hg
  refine ⟨u,eu,y,hy.1,hy.2,?_⟩
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let B := column D ((r:ℤ)+1)
  let a := (-(i+1)).toNat
  let b := (i+1).toNat
  let z := alignedValue (D := A) (E := bare q k) O a b m g
  let w : ab O (stage B a) (stage (bare q k) b) →+
      ab O (stage B a) (stage (target q k) b) := post O _ (pathIn O q k (i+1))
  have h := pullFlat (D := B) (E := A) (F := bare q k) O P L a b m C.delta g y ht
  rw [C.k,hx]
  refine Eq.trans ?_ (congrArg w h.symm)
  refine (congrArg (((-1:ℤ)^m) • ·) (Interval.FlatRow.post_pre O P C.delta
    (pathIn O q k (i+1)) z)).trans ?_
  exact (map_zsmul w _ _).symm
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative SectionDegree Extension
variable {X : TopCat.{u}} {D E : Sectioned X} (O : Operations.{u}) (L : Cancellation O)

lemma rename_twice {A B C A' B' C' : Sectioned X}
    (a : A = B) (b : B = C) (a' : A' = B') (b' : B' = C') (f : Maps A A') :
    renameMap b b' (renameMap a a' f) = renameMap (a.trans b) (a'.trans b') f := by
  subst B C B' C'; rfl

lemma alignAt (a b c d m j : ℕ) (step : Step a b c d)
    (u : c+m+1 = a+j) (v : d+m = b+j)
    (g : Maps (stage D (c+m)).suspend (stage E (d+m))) :
    align O L D E a b c d step
      (value (D := stage D a) (E := stage E b) O j
        (renameMap ((congrArg (stage D) u).trans (flatten D a j).symm)
          ((congrArg (stage E) v).trans (flatten E b j).symm) g)) =
      alignedValue (D := D) (E := E) O c d m g := by
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have : j = m := by omega
    subst j
    unfold align alignedValue
    rw [dif_pos rfl,rename_twice]
    rfl
  · have : j = m+1 := by omega
    subst j
    unfold align alignedValue
    rw [dif_neg (by omega)]
    letI := O.group (stage D a) (stage E b) ∅
    letI := O.group (stage D a).suspend (stage E b).suspend ∅
    apply (L.drop (stage D a) (stage E b) ∅).injective
    refine ((L.drop _ _ ∅).apply_symm_apply _).trans ?_
    unfold value
    erw [L.formula,rename_twice,rename_twice]
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude Relative SectionDegree Extension
variable {X U V : TopCat.{u}} [CWStructure X]
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ}
  {O : Operations.{u}} {L : Cancellation O} {i r : ℤ}

def layerHeight (i : ℤ) (m : ℕ) := m + (if i < 0 then 0 else 1)

lemma heightIn (i : ℤ) (m : ℕ) :
    (-(i+1)).toNat+m+1 = (-i).toNat+layerHeight i m := by
  unfold layerHeight; split <;> omega

lemma heightOut (i : ℤ) (m : ℕ) :
    (i+1).toNat+m = i.toNat+layerHeight i m := by
  unfold layerHeight; split <;> omega

lemma realizeCast {D E : Sectioned X} {a b c d : ℕ} (u : c = a) (v : d = b)
    (s : PartialMap (stage D a) (stage E b) r)
    (g : Maps (stage (localObj D (stepIncl r)) a) (stage E b))
    (hg : Encoding.Realizes (D := D) a (Encoding.toFlat r s) g) :
    ∃ t : PartialMap (stage D c) (stage E d) r,
      HEq t s ∧ Encoding.Realizes (D := D) c (Encoding.toFlat r t)
        (renameMap (congrArg (stage (localObj D (stepIncl r))) u).symm
          (congrArg (stage E) v).symm g) := by
  subst a b; exact ⟨s,HEq.rfl,hg⟩

lemma alignedRepresentative (L : Cancellation O) (m : ℕ)
    (s : strict p q k l r i (layerHeight i m))
    (x : localGroup O (source p l unitParam) (target q k) r i)
    (hx : Encodes p q k l O r i (layerHeight i m) s x) :
    ∃ (t : PartialMap (domain p l ((-(i+1)).toNat+m)).suspend (codomain q k ((i+1).toNat+m)) r)
      (g : Maps (stage (localObj (source p l unitParam) (stepIncl r)) ((-(i+1)).toNat+m)).suspend
        (codomain q k ((i+1).toNat+m))),
      HEq t s ∧ Encoding.Realizes (D := source p l unitParam) ((-(i+1)).toNat+m+1)
        (Encoding.toFlat r t) g ∧
      align O L _ _ _ _ _ _ (indices i) x =
        post O _ (pathIn O q k (i+1))
          (alignedValue (D := localObj (source p l unitParam) (stepIncl r)) (E := bare q k)
            O (-(i+1)).toNat (i+1).toNat m g) := by
  let D := source p l unitParam
  let E := bare q k
  let A := localObj D (stepIncl r)
  obtain ⟨g,a,b,rfl⟩ := hx
  have hg : Encoding.Realizes (D := D) ((-i).toNat+layerHeight i m) (Encoding.toFlat r s) g := by
    refine ⟨?_,b⟩
    intro w z
    obtain ⟨y,hy,eq⟩ := a w z
    exact eq.trans (congrArg (fun y => (s.map y).val) (Subtype.ext hy))
  obtain ⟨t,ht,htg⟩ := realizeCast (D := D) (E := E) (heightIn i m) (heightOut i m) s g hg
  refine ⟨t,_,ht,htg,?_⟩
  unfold pathIn
  erw [Interval.FlatRow.post_align]
  apply congrArg
  erw [← alignAt O L _ _ _ _ m _ (indices i) (heightIn i m) (heightOut i m),rename_twice]
  rfl
end Boundary
namespace Boundary
open FibreStableCone Interval.Latitude
variable {X : TopCat.{u}} {D E F : Sectioned X}
  (O : Operations.{u}) (v : Maps D E)

/-- Retain the cylinder coordinate when moving the cone under all
stabilizing suspensions. -/
lemma coneUnder (m : ℕ) :
    ∃ b : Maps (cone (O.liftMap v m)) (stage (cone v) m),
      (∀ z, b.map ((incl _).map z) = (O.liftMap (incl v) m).map z) ∧
      ∀ t w z, b.map (cyl _ (t,atWord D m w z)) =
        atWord (cone v) m w (cyl v (t,z)) := by
  induction m with
  | zero =>
    rw [O.start,O.start]
    exact ⟨ident _,fun _ => rfl,fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨b,hb,hs⟩ := ih
    obtain ⟨_,c,_,_,hc,hd⟩ := FibreSectionModel.Layer.interchange
      (O.liftMap v m) (O.liftMap v (m+1)) (O.step v m)
    refine ⟨comp (up b) c,?_,?_⟩
    · apply FibreSectionModel.Layer.lat_ind
      · intro x
        exact ((comp (up b) c).based x).trans ((O.liftMap (incl v) (m+1)).based x).symm
      intro t z
      refine (congrArg (up b).map (hc t z)).trans ?_
      erw [up_lat,hb,O.step (incl v) m]
    · intro t w z
      refine (congrArg (up b).map (hd w.1 t (atWord D m w.2 z))).trans ?_
      erw [up_lat,hs]
      rfl

lemma coneCoordinates (m : ℕ) {Z : Sectioned X} (π : Maps (cone v) Z)
    (side : ∀ t z, π.map (cyl v (t,z)) = Z.sec (D.proj z)) :
    ∃ b : Maps (cone (O.liftMap v m)) (stage (cone v) m),
      (∀ z, (O.liftMap π m).map (b.map ((incl _).map z)) =
        (O.liftMap (comp π (incl v)) m).map z) ∧
      (∀ t z, (O.liftMap π m).map (b.map (cyl _ (t,z))) =
        (stage Z m).sec ((stage D m).proj z)) ∧
      comp (exchange D m) (comp (O.liftMap (boundary v) m) b) =
        boundary (O.liftMap v m) := by
  obtain ⟨b,hb,hs⟩ := coneUnder O v m
  refine ⟨b,?_,?_,?_⟩
  · intro z
    obtain ⟨w,z,rfl⟩ := word_surj E m z
    rw [hb,liftWord,liftWord,liftWord]
    rfl
  · intro t z
    obtain ⟨w,z,rfl⟩ := word_surj D m z
    rw [hs,liftWord,side,Encoding.word_over,FibreSectionModel.Layer.word_axis]
  · apply extMap
    apply FibreSectionModel.Layer.cone_ind
    · intro z
      obtain ⟨w,z,rfl⟩ := word_surj E m z
      change (exchange D m).map ((O.liftMap (boundary v) m).map
        (b.map ((incl _).map (atWord E m w z)))) = _
      rw [hb,liftWord,liftWord]
      change (exchange D m).map (atWord _ m w (D.suspend.sec (E.proj z))) =
        (stage D m).suspend.sec ((stage E m).proj (atWord E m w z))
      rw [FibreSectionModel.Layer.word_axis,(exchange D m).based,Encoding.word_over]
    · intro t z
      obtain ⟨w,z,rfl⟩ := word_surj D m z
      change (exchange D m).map ((O.liftMap (boundary v) m).map
        (b.map (cyl _ (t,atWord D m w z)))) = _
      rw [hs,liftWord]
      exact exchange_word m w t z
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude SectionDegree
variable {A D U V Z : Sectioned pt.{u}} (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
include P L in
lemma diskStable (v : Maps U V) (π : Maps (cone v) Z)
    (side : ∀ t z, π.map (cyl v (t,z)) = Z.sec .unit)
    (detect : Function.Injective (post O A π)) (m : ℕ) (e : D.suspend = stage A m)
    (g : Maps D (stage U m)) (H : C(I × D.total,(stage V m).total))
    (start : ∀ z, H (0,z) = (stage V m).sec .unit)
    (finish : ∀ z, H (1,z) = (O.liftMap v m).map (g.map z))
    (axisH : ∀ t, H (t,D.sec .unit) = (stage V m).sec .unit)
    (f : Maps D.suspend (stage Z m))
    (proj : ∀ t z, (O.liftMap (comp π (incl v)) m).map (H (t,z)) =
      f.map (D.latitude (unitInterval.symm t,z)))
    (x : ab O A (cone v))
    (hx : post O A π x = value (D := A) (E := Z) O m (renameMap e rfl f)) :
    (post O A (boundary v) x : ab O A U.suspend) =
      -((-1 : ℤ)^m • value (D := A) (E := U.suspend) O m
        (renameMap e (tail_eq U m).symm (up g))) := by
  obtain ⟨b,hb,hs,he⟩ := coneCoordinates O v m π (fun t z => side t z)
  obtain ⟨w,hw,hu⟩ := closeDisk O (O.liftMap v m) (comp (O.liftMap π m) b)
    (fun t z => hs t z) g H start finish axisH f (fun t z => (hb _).trans (proj t z))
  let y := comp b w
  let z := comp (O.liftMap (boundary v) m) y
  have eq : baseVal O (comp (exchange U m) z) = baseVal O (up g) := by
    change baseVal O (comp (comp (exchange U m) (comp (O.liftMap (boundary v) m) b)) w) = _
    rw [he]
    exact hu
  have sc := (exchange_sign O P L U m).precomp P z
  have se : baseVal O z = (-1 : ℤ)^m • baseVal O (renameMap rfl (tail_eq U m).symm (up g)) := by
    let c := castGroup O (show D.suspend = D.suspend from rfl) (tail_eq U m)
    apply c.injective
    rw [map_zsmul]
    unfold c
    rw [cast_val,cast_val,rename_twice]
    have er {A B C : Sectioned pt.{u}} (e : A = B) (v : Maps C A) :
        renameMap rfl e v = comp (recast e) v := by subst B; rfl
    rw [er (tail_eq U m)]
    change baseVal O (comp (recast (tail_eq U m)) z) = (-1 : ℤ)^m • baseVal O (up g)
    rw [← eq,show baseVal O (comp (exchange U m) z) = _ from sc,smul_smul,
      show (-1:ℤ)^m * (-1)^m = 1 by rw [← mul_pow]; simp,one_smul]
  have re {B C : Sectioned pt.{u}} (l : Maps B C) (v : Maps D.suspend B) :
      comp l (renameMap e rfl v) = renameMap e rfl (comp l v) := by
    clear hx
    generalize stage A m = A' at e
    subst A'; rfl
  have cast0 {B : Sectioned pt.{u}} (v : Maps D.suspend (stage B m)) :
      value (D := A) (E := B) O m (renameMap e rfl v) =
      (reduceStage O L A B m) (castGroup O e rfl (baseVal O v)) := by
    rw [cast_val,reduce_value]
  let R := value (D := A) (E := cone v) O m (renameMap e rfl y)
  have hR : R = -x := by
    let π' : ab O A (cone v) →+ ab O A Z := post O A π
    apply detect
    change π' R = π' (-x)
    rw [map_neg]
    refine (post_cls O π m _).trans ?_
    change value (D := A) (E := Z) O m (comp _ (renameMap e rfl y)) = -π' x
    unfold π'
    erw [hx,re,cast0,cast0]
    change reduceStage O L A Z m (castGroup O e rfl
      (baseVal O (comp (comp (O.liftMap π m) b) w))) = _
    unfold baseVal; erw [hw,map_neg,map_neg]
  let δ : ab O A (cone v) →+ ab O A U.suspend := post O A (boundary v)
  change δ x = _
  rw [← neg_eq_iff_eq_neg,← map_neg,← hR]
  refine (post_cls O (boundary v) m _).trans ?_
  change value (D := A) (E := U.suspend) O m (comp _ (renameMap e rfl y)) = _
  rw [re,cast0]
  change reduceStage O L A U.suspend m (castGroup O e rfl (baseVal O z)) = _
  rw [se,map_zsmul,map_zsmul,cast_val,reduce_value,rename_twice]
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude SectionDegree FibreThomTower
variable {U : Sectioned pt.{u}} (O : Operations.{u}) (L : Cancellation O)
lemma thomAlign (a b c d m j : ℕ) (step : Step a b c d)
    (u : c+m+1 = a+j) (v : d+m = b+j)
    (e : (stage (src.{u} c) m).suspend = stage (src a) j)
    (h : stage (stage U d) m = stage (stage U b) j)
    (g : Maps (stage (src c) m) (stage (stage U d) m)) :
    FibreThomTower.align O L U a b c d step
      (value (D := src a) (E := (stage U b).suspend) O j
        (renameMap e (tail_eq (stage U b) j).symm (up (renameMap rfl h g)))) =
      value (D := src c) (E := stage U d) O m g := by
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have : j = m := by omega
    subst j
    unfold FibreThomTower.align value
    rw [dif_pos rfl]
    refine (L.formula (src c) (stage U b) ∅ m _).trans ?_
    rw [rename_twice]
    exact (raises_value O m g).symm
  · have : j = m+1 := by omega
    subst j
    unfold FibreThomTower.align
    rw [dif_neg (by omega)]
    have aux {A B C E : Sectioned pt.{u}} (u : B = C) (v : C.suspend = E)
        (g : Maps A B) :
        renameMap rfl v (up (renameMap rfl u g)) =
          renameMap rfl ((congrArg Sectioned.suspend u).trans v) (up g) := by
      subst C E; rfl
    change value (D := src a) (E := (stage U b).suspend) O (m+1)
      (renameMap rfl (tail_eq (stage U b) (m+1)).symm (up (renameMap rfl h g))) = _
    rw [aux]
    exact (raises_value O m g).symm
end Boundary

namespace Boundary
open FibreEvaluation.Towers (ops)
open FibreStableCone Column FibreEvaluation.ReductionMaps
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {r i : ℤ}
  {L : Cancellation ops.{u}} {a : classes (bare p l) (n+k+l)}
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁}
  {K : (inclusion X n).Homotopy d₂} [LocallyCompactSpace (sk X n)]
  (Y : FilteredPairing.Outputs ops q)
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
  (u : Lift p k l n ops a) (Q : ∀ r i, Output q k l n ops L r i)

omit [CWStructure X] [Finite (Σ j, Cell X j)] [LocallyCompactSpace (sk X n)] in
lemma contRename {Z : TopCat.{u}} {A B : Sectioned Z} {A' B' : Sectioned Z} {S : Set Z}
    (a : A = A') (b : B = B') (v : I → MapRel A B S)
    (h : Continuous fun x : I × A.total => (v x.1).map x.2) :
    Continuous fun x : I × A'.total => (renameMap a b (v x.1)).map x.2 := by
  subst A' B'; exact h

variable [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]

omit [CWStructure X] [Finite (Σ j, Cell X j)] [LocallyCompactSpace (sk X n)] [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] in
lemma contComposite {A B C D : Sectioned pt.{u}} (f : Maps A B) (g : Maps C D) (w : I → Maps B C)
    (hc : Continuous fun z : I × B.total => (w z.1).map z.2) :
    Continuous fun z : I × A.total => (comp g (comp (w z.1) f)).map z.2 :=
  g.map.continuous.comp (hc.comp (continuous_fst.prodMk (f.map.continuous.comp continuous_snd)))

lemma contComputed (m : ℕ) (v : I → globalStrict p q k l r i m)
    (hc : Continuous fun w : I × (domain p l ((-i).toNat+m)).total => (v w.1).map w.2) :
    Continuous fun w : I × (stage (domR p l n) ((-i).toNat+m)).total =>
      (computed Y T h m (v w.1)).map w.2 := by
  let f := ops.liftMap (shiftedInput p l n (-i).toNat) m
  let g := ops.liftMap (shiftedOutput Y k n r i) m
  have hv := contRename (flatten (source p l unitParam) (-i).toNat m).symm
    (flatten (bare q k) i.toNat m).symm v hc
  have c := (T.bi (-i).toNat i.toNat).level_continuous (p := r) h m (fun t => renameMap (flatten (source p l unitParam) (-i).toNat m).symm (flatten (bare q k) i.toNat m).symm (v t)) hv
  unfold computed
  refine contRename (flatten (domR p l n) (-i).toNat m) rfl (fun t => comp g (comp ((T.bi (-i).toNat i.toNat).level (p := r) h m (renameMap (flatten (source p l unitParam) (-i).toNat m).symm (flatten (bare q k) i.toNat m).symm (v t))) f)) ?_
  exact contComposite f g (fun t => (T.bi (-i).toNat i.toNat).level (p := r) h m (renameMap (flatten (source p l unitParam) (-i).toNat m).symm (flatten (bare q k) i.toNat m).symm (v t))) c

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] [LocallyCompactSpace (sk X n)]
  [Finite (Σ j, Cell X j)] in
def outEq (q : C(V,X)) (k n : ℕ) (r i : ℤ) (m j : ℕ)
    (e : (i+1).toNat+m = i.toNat+j) :
    stage (targetR q k n r (i+1)) m = stage (targetR q k n r i) j :=
  let A := skeleton X (-(r-n))
  (coordEq q k (i+1).toNat m A).trans
    ((congrArg (fun d => FilteredPairing.outputStage q (k+d) A) e).trans
      (coordEq q k i.toNat j A).symm)

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] [LocallyCompactSpace (sk X n)] in
def convertLayer (q : C(V,X)) (k n : ℕ) (r : ℤ) {d d' : ℕ} (e : d = d')
    (z : layerSpace (codomain q k d) n r) : layerSpace (codomain q k d') n r := e ▸ z

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] [LocallyCompactSpace (sk X n)] in
lemma projectOther (m j : ℕ) (e : (i+1).toNat+m = i.toNat+j)
    (z : CollapseComparison.upper (codomain q k ((i+1).toNat+m)) n r)
    (y : (stage (targetR q k n r (i+1)) m).total)
    (hy : convert (coordEq q k (i+1).toNat m (skeleton X (-(r-n)))) y =
      (Y.out (k+((i+1).toNat+m))).val (skeleton X (-(r-n)))
        (convert (flatten (fibreCone q) k ((i+1).toNat+m)) z.val)) :
    HEq ((ops.liftMap (onQuotient (Q r i)) j).map (convert (outEq q k n r i m j e) y))
      ((Q r i).reduction j (convertLayer q k n r e (insertLayer _ n r z))) := by
  let A := skeleton X (-(r-n))
  have aux (d : ℕ) (e : d = i.toNat+j)
      (z : CollapseComparison.upper (codomain q k d) n r)
      (y : (stage (targetR q k n r i) j).total)
      (hy : convert (coordEq q k i.toNat j A) y =
        convert (congrArg (fun d => FilteredPairing.outputStage q (k+d) A) e)
          ((Y.out (k+d)).val A (convert (flatten (fibreCone q) k d) z.val))) :
      (ops.liftMap (onQuotient (Q r i)) j).map y =
        (Q r i).reduction j (convertLayer q k n r e (insertLayer _ n r z)) := by
    subst d
    exact project_level Y Q j z y hy
  apply heq_of_eq
  apply aux _ e z
  unfold outEq
  rw [convert_trans (coordEq q k (i+1).toNat m A) ((congrArg (fun d => FilteredPairing.outputStage q (k+d) A) e).trans (coordEq q k i.toNat j A).symm),convert_trans (congrArg (fun d => FilteredPairing.outputStage q (k+d) A) e) (coordEq q k i.toNat j A).symm,hy]
  exact convert_symm (coordEq q k i.toNat j A).symm _

lemma projectColumn (m j : ℕ) (e : (i+1).toNat+m = i.toNat+j)
    (s : globalStrict p q k l r (i+1) m)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) ((-(i+1)).toNat+m)).total)
    (φ : BasedMap (rebase (inclusion X n) (domain p l ((-(i+1)).toNat+m))).reduced
      (layerSpace (codomain q k ((i+1).toNat+m)) n r))
    (hf : (T.bi ((-(i+1)).toNat+m) ((i+1).toNat+m)).LayerFormula n r
      (Transport.strictRestriction (Extension.absolute s) r s.vanishes) φ) :
    let c := (-(i+1)).toNat+m
    let D := source p l unitParam
    let A := rebase (inclusion X n) D
    let b := u.reduction.e c ((stage A c).collapse z)
    let w := changedInput (inclusion X n) D c z
    (ops.liftMap (onQuotient (Q r i)) j).map
      (convert (outEq q k n r i m j e) ((computed Y T h m s).map b)) =
    (Q r i).reduction j (convertLayer q k n r e (φ ((rebase (inclusion X n) (stage D c)).collapse w))) := by
  let D := source p l unitParam
  let ι := inclusion X n
  let A := rebase ι D
  let c := (-(i+1)).toNat+m
  let d := (i+1).toNat+m
  let E := codomain q k d
  let M := T.bi c d
  let w := changedInput ι D c z
  let b := u.reduction.e c ((stage A c).collapse z)
  obtain ⟨old,new⟩ := pointwise Y T h u.reduction m s z
  dsimp only
  rcases Transport.covers (p := r) h w.val.1 with ho|hn
  · erw [hf.1 w (.inr ho),old ho,convert_sec,MapRel.based]
    have aux (d : ℕ) (e : d = i.toNat+j) :
        convertLayer q k n r e (layerSpace (codomain q k d) n r).point =
        (layerSpace (codomain q k (i.toNat+j)) n r).point := by subst d; rfl
    rw [aux,(Q r i).based]
  · let y : CollapseComparison.upper E n r :=
      ⟨M.endpoint (Extension.absolute s) w,(M.endpointOver _ w).symm ▸ hn⟩
    refine (eq_of_heq (projectOther Y Q m j e y ((computed Y T h m s).map b)
      (new (Transport.nested (by omega) hn)))).trans ?_
    apply congrArg
    apply congrArg
    symm
    let : CompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1)))) := Encoding.compactSkeleton X _
    let : T2Space (TopCat.of (skeleton X ((n:ℤ)-(r+1)))) := inferInstanceAs (T2Space (skeleton X _))
    rcases Transport.covers (p := r+1) h w.val.1 with h2|h1
    · exact hf.2 ⟨w,hn,Transport.nested (by omega) h2⟩
    · have a1 : d₁ w.val.1 ∈ skeleton X (n-r-1) := Transport.nested (by omega) h1
      exact (hf.1 w (.inl a1)).trans
        (LayerSuspension.kill E n r y (.inl ((M.endpointOver _ w).symm ▸ a1))).symm

lemma zeroComputed (m : ℕ) (s : globalStrict p q k l r i m)
    (hs : ∀ z, s.map z = (codomain q k (i.toNat+m)).sec
      ((domain p l ((-i).toNat+m)).proj z))
    (z : (stage (domR p l n) ((-i).toNat+m)).total) :
    (computed Y T h m s).map z = (stage (targetR q k n r i) m).sec .unit := by
  let D := source p l unitParam
  let A := rebase (inclusion X n) D
  let c := (-i).toNat+m
  let d := i.toNat+m
  let M := T.bi c d
  induction z using reduced_ind (reduction A) c with
  | base => exact (computed Y T h m s).based _
  | mk z =>
    let w := changedInput (inclusion X n) D c z
    obtain ⟨old,new⟩ := pointwise Y T h (reduction A) m s z
    rcases Transport.covers (p := r) h w.val.1 with ho|hn
    · exact old ho
    · apply convert_inj (coordEq q k i.toNat m (skeleton X (-(r-n))))
      refine (new (Transport.nested (by omega) hn)).trans ?_
      have hz := M.endpointZero (Extension.absolute s) w ((hs _).trans
        (congrArg (codomain q k d).sec ((M.inputOver 1 w).trans (K.apply_one _))))
      erw [hz,convert_sec,(Y.out (k+d)).axis,convert_sec]

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] in
lemma selectedSlice (c d c' d' : ℕ) (e : c+1 = c') (f : d = d')
    (s : PartialMap (domain p l (c+1)) (codomain q k d) r)
    (s' : PartialMap (domain p l c') (codomain q k d') r) (hs : HEq s s')
    (t : I)
    (φ : BasedMap (rebase (inclusion X n) (domain p l c)).reduced
      (layerSpace (codomain q k d) n r))
    (hf : (T.bi c d).LayerFormula n r (slice r s t) φ)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) c).total) :
    let ι := inclusion X n
    let D := source p l unitParam
    let A := rebase ι D
    let g := ((T.bi c' d').layer n r h s').choose
    let y := convert (congrArg (stage A) e) ((stage A c).latitude (unitInterval.symm t,z))
    convertLayer q k n r f (φ ((rebase ι (stage D c)).collapse (changedInput ι D c z))) =
      g ((rebase ι (stage D c')).collapse (changedInput ι D c' y)) := by
  subst c' d'
  cases eq_of_heq hs
  exact slice_formula T c d n r s h t ((T.bi (c+1) d).layer n r h s).choose_spec hf
    (changedInput (inclusion X n) (source p l unitParam) c z)

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] [LocallyCompactSpace (sk X n)]
  [Finite (Σ j, Cell X j)] in
lemma reductionCast {c d : ℕ} (e : c = d)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) c).total) :
    let A := rebase (inclusion X n) (source p l unitParam)
    convert (congrArg (stage (domR p l n)) e) (u.reduction.e c ((stage A c).collapse z)) =
      u.reduction.e d ((stage A d).collapse (convert (congrArg (stage A) e) z)) := by
  subst d; rfl

lemma projectLat (m j : ℕ) (e : (-(i+1)).toNat+m+1 = (-i).toNat+j)
    (f : (i+1).toNat+m = i.toNat+j)
    (s : PartialMap (domain p l ((-(i+1)).toNat+m+1)) (codomain q k ((i+1).toNat+m)) r)
    (s' : strict p q k l r i j) (hs : HEq s s')
    (t : I) (v : globalStrict p q k l r (i+1) m)
    (hv : Transport.strictRestriction (Extension.absolute v) r v.vanishes = slice r s t)
    (z : (stage (domR p l n) ((-(i+1)).toNat+m)).total) :
    (ops.liftMap (onQuotient (Q r i)) j).map
      (convert (outEq q k n r i m j f) ((computed Y T h m v).map z)) =
    (FiniteLayer.computed u (Q r i) T h j s').map
      (convert (congrArg (stage (domR p l n)) e)
        ((stage (domR p l n) ((-(i+1)).toNat+m)).latitude (unitInterval.symm t,z))) := by
  let D := source p l unitParam
  let ι := inclusion X n
  let A := rebase ι D
  let c := (-(i+1)).toNat+m
  let d := (i+1).toNat+m
  let φ := ((T.bi c d).layer n r h (slice r s t)).choose
  let hf := ((T.bi c d).layer n r h (slice r s t)).choose_spec
  induction z using reduced_ind u.reduction c with
  | base =>
    erw [MapRel.based,convert_sec,MapRel.based,FibreStableCone.axis,convert_sec,MapRel.based]
  | mk z =>
    refine (projectColumn Y T h u Q m j f v z φ (hv.symm ▸ hf)).trans ?_
    erw [← u.reduction.lat c,reductionCast u e]
    refine (congrArg ((Q r i).reduction j)
      (selectedSlice T h c d _ _ e f s s' hs t φ hf z)).trans ?_
    exact (FiniteLayer.level_apply ι u.reduction _ (Z := stage (FiniteLayer.reducedTarget q k n r i) j)
      ((Q r i).reduction j) ((Q r i).based j) (FiniteLayer.selected T h r i j s') _).symm
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude SectionDegree FibreThomTower Column
variable {D U U' V Z : Sectioned pt.{u}} (O : Operations.{u}) (P : Precomposition O)
  (L : Cancellation O)

lemma incCast (v : Maps U V) (b d m j : ℕ) (e : d+m = b+j)
    (p : stage (stage U d) m = stage (stage U b) j)
    (q : stage (stage V d) m = stage (stage V b) j)
    (z : (stage (stage U d) m).total) :
    convert q ((O.liftMap (O.liftMap v d) m).map z) =
      (O.liftMap (O.liftMap v b) j).map (convert p z) := by
  rw [nestedLift,nestedLift]
  have aux {A B C F A' B' C' F' : Sectioned pt.{u}}
      (a : A = B) (c : C = F) (a' : A' = B') (c' : C' = F')
      (p : B = F) (q : B' = F') (v : Maps A A') (w : Maps C C')
      (u : A = C) (u' : A' = C') (eq : HEq v w) (z : B.total) :
      convert q ((renameMap a a' v).map z) = (renameMap c c' w).map (convert p z) := by
    subst B F B' F' C C'
    cases eq_of_heq eq; rfl
  exact aux _ _ _ _ p q _ _ (congrArg (stage U) e) (congrArg (stage V) e)
    (by rw [e]) z

include P in
lemma flatDisk (v : Maps U V) (v' : Maps U' V) (eu : U = U') (ev : HEq v v') (a b c d m j : ℕ) (st : Step a b c d)
    (u : c+m+1 = a+j) (e : d+m = b+j)
    (source : D = stage (src c) m) (source' : D.suspend = stage (src a) j)
    (p : stage (stage U' d) m = stage (stage U b) j)
    (q : stage (stage V d) m = stage (stage V b) j)
    (π : Maps (cone (O.liftMap v b)) Z)
    (side : ∀ t z, π.map (cyl _ (t,z)) = Z.sec .unit)
    (detect : Function.Injective (post O (src a) π))
    (g : Maps D (stage (stage U' d) m))
    (H : C(I × D.total,(stage (stage V d) m).total))
    (start : ∀ z, H (0,z) = (stage (stage V d) m).sec .unit)
    (finish : ∀ z, H (1,z) = (O.liftMap (O.liftMap v' d) m).map (g.map z))
    (axisH : ∀ t, H (t,D.sec .unit) = (stage (stage V d) m).sec .unit)
    (f : Maps D.suspend (stage Z j))
    (proj : ∀ t z, (O.liftMap (comp π (incl _)) j).map (convert q (H (t,z))) =
      f.map (D.latitude (unitInterval.symm t,z)))
    (x : FibreThomTower.layer O v a b)
    (hx : post O (src a) π x = value (D := src a) (E := Z) O j (renameMap source' rfl f)) :
    HEq (FibreThomTower.connecting O L v a b c d st x)
      (-((-1 : ℤ)^j • value (D := src c) (E := stage U' d) O m (renameMap source rfl g))) := by
  subst U'
  cases eq_of_heq ev
  apply heq_of_eq
  subst D
  let K : C(I × (stage (src c) m).total,(stage (stage V b) j).total) :=
    ⟨fun z => convert q (H z),by
      have ct {A B : Sectioned pt.{u}} (e : A = B) : Continuous (convert e) := by
        cases e; exact continuous_id
      exact (ct q).comp H.continuous⟩
  have E := diskStable O P L (O.liftMap v b) π side detect j source'
    (renameMap rfl p g) K
    (fun z => (congrArg (convert q) (start z)).trans (convert_sec q _))
    (fun z => (congrArg (convert q) (finish z)).trans ((incCast O v b d m j e p q _).trans
      (congrArg (O.liftMap (O.liftMap v b) j).map (renamedVal rfl p g z).symm)))
    (fun t => (congrArg (convert q) (axisH t)).trans (convert_sec q _)) f proj x hx
  change FibreThomTower.align O L U a b c d st (post O _ (boundary (O.liftMap v b)) x) = _
  erw [E,map_neg,map_zsmul,thomAlign O L a b c d m j st u e source' p g]
  rfl
end Boundary

namespace Boundary
open FibreStableCone Interval.Latitude SectionDegree FibreThomTower Column
lemma suspEval {B Z : Sectioned pt.{u}} (N a j c : ℕ) (e : c+1 = a+j)
    (v : Maps (stage (sphere N) c) (stage B c))
    (g : Maps (stage B (a+j)) (stage Z j))
    (u : Stable (sphere N) B ∅) (hu : u = cls (D := sphere N) (E := B) c v) :
    FiniteLayer.applyAt (Z := Z) N a j u g =
      cls (D := sphere (N+a)) (E := Z) j
        (renameMap ((congrArg (stage (sphere N)) e).trans (liftSphere N a j)) rfl
          (comp (renameMap (congrArg (stage B) e).symm rfl g) (up v))) := by
  have h (d : ℕ) (e : c+1 = d) :
      u = cls (D := sphere N) (E := B) d
        (renameMap (congrArg (stage (sphere N)) e) (congrArg (stage B) e) (up v)) := by
    subst d
    exact hu.trans (Quot.sound (.raise (f := v) (g := up v) (up_lat v)))
  rw [h _ e,FiniteLayer.applyAt_cls]
  apply congrArg
  have aux {A B C D F G : Sectioned pt.{u}} (a : A = B) (b : C = D) (d : B = F)
      (v : Maps A C) (g : Maps D G) :
      renameMap d rfl (comp g (renameMap a b v)) =
        renameMap (a.trans d) rfl (comp (renameMap b.symm rfl g) v) := by
    subst B D F; rfl
  exact aux _ _ _ _ _

lemma renamedBack {A B C : Sectioned pt.{u}} (e : A = B) (g : Maps B C) (z : A.total) :
    (renameMap e.symm rfl g).map z = g.map (convert e z) := by subst B; rfl

lemma subHEq {X V : TopCat.{u}} (q : C(V,X)) {A B C : Set X}
    (h : A ⊆ C) (k : B ⊆ C) (e : A = B) :
    HEq (FibreThomTower.sub q h) (FibreThomTower.sub q k) := by subst B; rfl
end Boundary
namespace Boundary
open FibreEvaluation.Towers (ops)
open FibreStableCone Column FibreEvaluation.ReductionMaps
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {r i : ℤ}
  {L : Cancellation ops.{u}} {a : classes (bare p l) (n+k+l)}
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁}
  {K : (inclusion X n).Homotopy d₂} [LocallyCompactSpace (sk X n)]
  (Y : FilteredPairing.Outputs ops q)
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
  (u : Lift p k l n ops a) (Q : ∀ r i, Output q k l n ops L r i)
open FibreThomTower Interval.Latitude
variable [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))]
  [LocallyCompactSpace (TopCat.of (skeleton X r))]

omit [LocallyCompactSpace (sk X n)]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))]
  [LocallyCompactSpace (TopCat.of (skeleton X r))] [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma contPre {A B C : Sectioned pt.{u}} (f : Maps A B) (w : I → Maps B C)
    (hc : Continuous fun z : I × B.total => (w z.1).map z.2) :
    Continuous fun z : I × A.total => (w z.1).map (f.map z.2) :=
  hc.comp (continuous_fst.prodMk (f.map.continuous.comp continuous_snd))

set_option maxHeartbeats 4000000 in
theorem evaluatedDisk (P : Precomposition ops.{u}) (m j : ℕ)
    (e : (-(i+1)).toNat+m+1 = (-i).toNat+j)
    (f : (i+1).toNat+m = i.toNat+j)
    (s : PartialMap (domain p l ((-(i+1)).toNat+m+1)) (codomain q k ((i+1).toNat+m)) r)
    (s' : strict p q k l r i j) (hs : HEq s s')
    (v : I → globalStrict p q k l r (i+1) m)
    (hc : Continuous fun w : I × (domain p l ((-(i+1)).toNat+m)).total => (v w.1).map w.2)
    (h₀ : ∀ z, (v 0).map z = (codomain q k ((i+1).toNat+m)).sec
      ((domain p l ((-(i+1)).toNat+m)).proj z))
    (hv : ∀ t, Transport.strictRestriction (Extension.absolute (v t)) r (v t).vanishes = slice r s t)
    (y : globalStrict p q k l (r+1) (i+1) m) (hy : v 1 = weaken m y)
    (w : Maps (stage (sphere (n+k+l)) ((-(i+1)).toNat+m))
      (stage (domR p l n) ((-(i+1)).toNat+m)))
    (hw : u.b = cls (D := sphere (n+k+l)) (E := domR p l n) ((-(i+1)).toNat+m) w) :
    HEq (FibreThomTower.connecting ops L (advance q (r-n)) _ _ _ _ (bigStep n k l i)
      ((Q r i).shift.middle (FiniteLayer.onStrict u (Q r i) T h j s')))
      (-((-1 : ℤ)^j • value (D := sphere (n+k+l+(-(i+1)).toNat))
        (E := targetR q k n (r+1) (i+1)) ops m
        (renameMap (liftSphere (n+k+l) (-(i+1)).toNat m) rfl (comp (computed Y T h m y) w)))) := by
  let N := n+k+l
  let c := (-(i+1)).toNat+m
  let D := stage (sphere N) c
  let R := Q r i
  let B := domR p l n
  let Z := FiniteLayer.reducedTarget q k n r i
  let V := targetR q k n r (i+1)
  let G := FiniteLayer.computed u R T h j s'
  let W : C(I × D.total,(stage V m).total) :=
    ⟨fun z => (computed Y T h m (v z.1)).map (w.map z.2),
      contPre w (fun t => computed Y T h m (v t)) (contComputed Y T h m v hc)⟩
  let lmap := FibreThomTower.sub q (stepSub X n r)
  have lo : skeleton X (-((r-n)+1)) = skeleton X (-(r+1-n)) :=
    congrArg (skeleton X) (by omega)
  have eu := congrArg (fun S => atPt (thomOn q S)) lo
  have eq : HEq (advance q (r-n)) lmap := subHEq q _ _ lo
  have a1 : N+(-(i+1)).toNat+m+1 = N+(-i).toNat+j := by omega
  have b1 : k+(i+1).toNat+m = k+i.toNat+j := by omega
  let a2 := (congrArg (stage (sphere N)) e).trans (liftSphere N (-i).toNat j)
  let b2 := (outEq q k n (r+1) i m j f).trans
    (congrArg (fun A => stage (stage A (k+i.toNat)) j) eu.symm)
  let F := comp (renameMap (congrArg (stage B) e).symm rfl G) (up w)
  refine flatDisk ops P L (advance q (r-n)) lmap eu eq _ _ _ _ m j (bigStep n k l i)
    a1 b1 (liftSphere N (-(i+1)).toNat m) a2 b2 (outEq q k n r i m j f) R.project
    R.side R.detects.1 (comp (computed Y T h m y) w) W ?_ ?_ ?_ F ?_ _ ?_
  · exact fun z => zeroComputed Y T h m (v 0) h₀ (w.map z)
  · intro z
    change (computed Y T h m (v 1)).map (w.map z) = _
    rw [hy,computed_inc]
    rfl
  · intro t
    exact (congrArg (computed Y T h m (v t)).map (w.based _)).trans
      ((computed Y T h m (v t)).based _)
  · intro t z
    refine (projectLat Y T h u Q m j e f s s' hs t (v t) (hv t) (w.map z)).trans ?_
    change _ = (renameMap (congrArg (stage B) e).symm rfl G).map ((up w).map (D.latitude (unitInterval.symm t,z)))
    rw [up_lat,renamedBack]
  · exact (FiniteLayer.project_onStrict u R T h j s').trans
      (suspEval (Z := Z) N (-i).toNat j c e w G u.b hw)
end Boundary

namespace Boundary
open FibreEvaluation.Towers (ops)
open FibreStableCone Column FibreEvaluation.ReductionMaps Extension
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {r i : ℤ}
  {P : Precomposition ops.{u}} {L : Cancellation ops.{u}} {a : classes (bare p l) (n+k+l)}
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁}
  {K : (inclusion X n).Homotopy d₂} [LocallyCompactSpace (sk X n)]
  (Y : FilteredPairing.Outputs ops q)
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
  (u : Lift p k l n ops a) (Q : ∀ r i, Output q k l n ops L r i)
  {S : SectionTower ops P L p q k l unitParam} {U' : FibreThomTower.ThomTower ops L q l}
  (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
  (B : Presentation (FibreThomTower.diagram ops L q l) U'.couple U'.target)
  (C : Comparisons ops P L (source p l unitParam) (target q k))
  (hp : Fibration p) (hq : Fibration q)

def diskSign (i : ℤ) : ℤ := if i < 0 then -1 else 1

lemma diskUnit (i : ℤ) : UnitSign (diskSign i) := by
  unfold diskSign; split <;> simp [UnitSign]

lemma signs {G : Type*} [AddCommGroup G] (i : ℤ) (m : ℕ) (x : G) :
    -((-1 : ℤ)^layerHeight i m • ((-1 : ℤ)^m • x)) = diskSign i • x := by
  have h : (-1:ℤ)^m * (-1)^m = 1 := by rw [← mul_pow]; simp
  rw [smul_smul]
  unfold layerHeight diskSign
  split <;> simp [pow_succ',mul_assoc,h]

omit [LocallyCompactSpace (sk X n)] [Finite (Σ j, Cell X j)] in
lemma negative (D : FilteredData p q k l n a) (hr : r < 0) (x : D.B.S.C.E r i) :
    x = 0 := by
  let G := sectionDiagram D.B.O D.B.P D.B.L (source p l unitParam) (target q k)
  have laws : G.Laws := D.B.S.laws
  have bij (j : ℤ) : Function.Bijective (G.i r j) := by
    constructor
    · intro x y h
      apply (laws.low (r+1) (by omega) j).1
      rw [← laws.compat,← laws.compat,h]
    · intro x
      obtain ⟨y,hy⟩ := (laws.low (r+1) (by omega) j).2 (G.forget r j x)
      exact ⟨y,(laws.low r hr.le j).1 ((laws.compat r j y).trans hy)⟩
  apply (D.B.sec.e r i).injective
  rw [map_zero]
  let y := D.B.sec.e r i x
  have hy : G.k r i y = 0 := by
    apply (bij (i+1)).1
    rw [map_zero]
    exact (laws.ki r i _).mpr ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := (laws.jk r i y).mp hy
  exact hz.symm.trans ((laws.ij r i z).mpr ((bij i).2 z))

omit [LocallyCompactSpace (sk X n)] in
include hp hq in
lemma synchronize (J : Adjunction ops.{u})
    (x : localGroup ops (source p l unitParam) (target q k) r i) :
    ∃ m s w, Encodes p q k l ops r i (layerHeight i m) s x ∧
      u.b = cls (D := sphere (n+k+l)) (E := domR p l n) ((-(i+1)).toNat+m) w := by
  obtain ⟨N,_,v,hv⟩ := FibreFilteredPairing.late ops _ _ u.b 0
  obtain ⟨j,s,hj,hs⟩ := Encoding.represents J k l r i hp hq x (N+1)
  let m := j - (if i < 0 then 0 else 1)
  have hm : j = layerHeight i m := by unfold layerHeight m; split <;> omega
  obtain ⟨w,hw⟩ := FibreFilteredPairing.StablePair.sync ops (D := sphere (n+k+l))
    (E := domR p l n) N v ((-(i+1)).toNat+m) (by unfold m; split <;> omega)
  have aux (d : ℕ) (hd : j = d) : ∃ s, Encodes p q k l ops r i d s x := by
    subst d; exact ⟨s,hs⟩
  obtain ⟨s',hs'⟩ := aux _ hm
  exact ⟨m,s',w,hs',hv.trans hw⟩

set_option maxHeartbeats 5000000 in
lemma naturalAt (d : ℕ) (i : ℤ) (x : S.C.E d i) :
    let G := layerDataOf (S := S) (T := U') hp hq A B C u h T Q
    HEq (FibreThomTower.connecting ops L (FibreThomTower.advance q ((d:ℤ)-n)) _ _ _ _
      (bigStep n k l i) ((Q d i).shift.middle (B.e ((d:ℤ)-n) (i-n) (G.g d i x))))
      (diskSign i • (Q ((d:ℤ)+1) (i+1)).shift.right
        (B.d ((d:ℤ)+1-n) (i+1-n)
          (towerMap Y T h A B u Q hp hq ((d:ℤ)+1) (i+1) (TOP05.Couples.k S.C d i x)))) := by
  let : ∀ j, CompactSpace (TopCat.of (skeleton X j)) := Encoding.compactSkeleton X
  let : ∀ j, T2Space (TopCat.of (skeleton X j)) := fun j => inferInstanceAs (T2Space (skeleton X j))
  let r : ℤ := d
  let D := source p l unitParam
  let E := bare q k
  let X₀ := (C r i).iso.symm (A.e r i x)
  obtain ⟨m,s',w,hs',hw⟩ := synchronize u hp hq S.J X₀
  let j := layerHeight i m
  let c := (-(i+1)).toNat+m
  let b := (i+1).toNat+m
  let M := T.bi c b
  obtain ⟨s,g,hs,hg,hx⟩ := alignedRepresentative L m s' X₀ hs'
  obtain ⟨R⟩ := liftReversed M (Mobile.stage (sourceMobile hp l) c)
    (Mobile.stage (Mobile.stage (coneMobile q hq) k) b) n d h s
  obtain ⟨y,hy,henc⟩ := sectionBoundary S.J (C r i) m M s n R g hg X₀ hx
  let v : I → globalStrict p q k l r (i+1) m := fun t =>
    ⟨(R.lift (.up t)).map,(R.lift (.up t)).over,(R.lift (.up t)).based,R.oldZero _⟩
  have hc : Continuous fun a : I × (stage D c).total => (v a.1).map a.2 :=
    R.continuous_lift.comp ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd)
  have he : v 1 = weaken (r := r) m y :=
    extMap (fun z => congrArg (fun f : C((stage D c).total,(stage E b).total) => f z) hy.symm)
  have H₀ := evaluatedDisk Y T h u Q P m j (heightIn i m) (heightOut i m) s s' hs v hc
    R.marked (fun t => R.agrees (.up t)) y he w hw
  let G := layerDataOf (S := S) (T := U') hp hq A B C u h T Q
  have eg : B.e (r-n) (i-n) (G.g r i x) = FiniteLayer.onStrict u (Q r i) T h j s' := by
    let z := FiniteLayer.layerMap u (Q r i) T h S.J hp hq X₀
    let e := B.e (r-n) (i-n)
    change e ((1 : ℤ) • e.symm z) = _
    rw [one_smul,e.apply_symm_apply]
    exact FiniteLayer.layerMap_eq u (Q r i) T h S.J hp hq X₀ j s' hs'
  let z := TOP05.Couples.k S.C r i x
  have ey : ColumnEncodes p q k l ops (r+1) (i+1) m y (A.d (r+1) (i+1) (((-1:ℤ)^m) • z)) := by
    unfold z
    rw [map_zsmul,A.bd]
    unfold X₀ at henc
    rw [AddEquiv.apply_symm_apply] at henc
    exact henc
  let F := towerMap Y T h A B u Q hp hq (r+1) (i+1)
  let J := (Q (r+1) (i+1)).shift.right
  let B' := B.d (r+1-n) (i+1-n)
  have ew := (congrArg J (tower_read Y T h A B u Q hp hq (((-1:ℤ)^m) • z))).trans
    (commonHeight S.J hp hq Y u T h (Q (r+1) (i+1)) _ m y ey w hw)
  dsimp only
  erw [eg]
  refine H₀.trans (heq_of_eq ?_)
  refine (congrArg (fun t => -((-1 : ℤ)^j • t)) ew.symm).trans ?_
  change -((-1 : ℤ)^j • J (B' (F (((-1:ℤ)^m) • z)))) = diskSign i • J (B' (F z))
  rw [map_zsmul,map_zsmul,map_zsmul]
  exact signs i m _

lemma allDegrees (laws : StableConeLaws ops L) :
    finiteEquation (filteredDataOf (S := S) (T := U') hp hq laws A B C u h T Q) diskSign := by
  let D := filteredDataOf (S := S) (T := U') hp hq laws A B C u h T Q
  intro r i x
  by_cases hr : r < 0
  · refine (normalized_eq D laws r i x).trans (heq_of_eq ?_)
    rw [negative D hr x]
    simp only [map_zero,smul_zero]
  · obtain ⟨d,rfl⟩ : ∃ d : ℕ, r = ↑d := ⟨r.toNat,by omega⟩
    exact naturalAt (S := S) (U' := U') (FibreEvaluation.evaluationData q hq).output
      T h u Q A B C hp hq d i x

omit [LocallyCompactSpace (sk X n)] in
lemma concreteEquation [Nonempty X] (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (a : classes (bare p l) (n+k+l)) :
    finiteEquation (concreteFiltered p q k l n hp hq op a) diskSign := by
  let : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  let : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  unfold concreteFiltered
  apply allDegrees

end Boundary

theorem boundaryComparison : boundaryExistence.{u} := by
  intro X U V cw conn n z hz p q k l hp hq op _ a
  let : Finite (Σ j, Cell X j) := hz.1
  let D := concreteFiltered p q k l n hp hq op a
  exact ⟨Boundary.ofFinite D FibreEvaluation.coneLaws Boundary.diskSign Boundary.diskUnit
    (Boundary.concreteEquation hp hq op a)⟩

end IndexGeometry.TOP08.CollapseComparison
