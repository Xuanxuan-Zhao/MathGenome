import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomNormalForm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreDiskShifts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence
open ThomFamily FibreEvaluationSpec FibreStableCone SectionDegree DiskModel
universe u v
variable {D E W T : DiskModel.Pointed.{u}} {ι : Type v} {A : ι → DiskModel.Pointed.{u}}
local notation "Maps" => SectionModel.Maps

/-- A strict based wedge described by its final topology. -/
structure Bouquet (A : ι → DiskModel.Pointed.{u}) (W : DiskModel.Pointed.{u}) where
  inc : ∀ i, Maps (A i) W
  cover : ∀ x, x = base W ∨ ∃ i y, x = (inc i).map y
  extend : ∀ {Z : Type u} [TopologicalSpace Z] (b : Z) (f : ∀ i, C((A i).total,Z)),
    (∀ i, f i (base (A i)) = b) →
    ∃ g : C(W.total,Z), g (base W) = b ∧ ∀ i x, g ((inc i).map x) = f i x

namespace Bouquet
variable (M : Bouquet A W)

lemma family {Z : Type u} [TopologicalSpace Z] (b : Z) (f : ∀ i, C(I × (A i).total,Z))
    (hf : ∀ i t, f i (t,base (A i)) = b) :
    ∃ g : C(I × W.total,Z), (∀ t, g (t,base W) = b) ∧
      ∀ i t x, g (t,(M.inc i).map x) = f i (t,x) := by
  let k := fun i => ((f i).comp
    (⟨Prod.swap,continuous_swap⟩ : C((A i).total × I,I × (A i).total))).curry
  obtain ⟨g,hb,hg⟩ := M.extend (ContinuousMap.const I b) k
    (fun i => ContinuousMap.ext (hf i))
  exact ⟨g.uncurry.comp ⟨Prod.swap,continuous_swap⟩,
    fun t => DFunLike.congr_fun hb t, fun i t x => DFunLike.congr_fun (hg i x) t⟩

def suspend : Bouquet (fun i => (A i).suspend) W.suspend where
  inc i := up (M.inc i)
  cover := by
    apply FibreSectionModel.Layer.lat_ind
    · exact fun _ => .inl rfl
    · intro t z
      rcases M.cover z with rfl | ⟨i,y,rfl⟩
      · exact .inl (axis W t _)
      · exact .inr ⟨i,(A i).latitude (t,y),(up_lat _ _ _).symm⟩
  extend := by
    intro Z _ b f h
    obtain ⟨g,hg,e⟩ := M.family b (fun i => (f i).comp (A i).latitude)
      (fun i t => (congrArg (f i) (axis (A i) t _)).trans (h i))
    have edge (t : I) (ht : t = 0 ∨ t = 1) (z) : g (t,z) = b := by
      rcases M.cover z with rfl|⟨i,y,rfl⟩
      · exact hg t
      refine (e i t y).trans ?_
      rcases ht with rfl|rfl
      · exact (congrArg (f i) (lat0 y)).trans (h i)
      · exact (congrArg (f i) (lat1 y)).trans (h i)
    let a : C(pt.{u},Z) := .const _ b
    let w : C(W.suspend.total,Z) :=
      ⟨Quot.lift (Sum.elim a g) (by
        intro _ _ r
        cases r with
        | left z => exact edge 0 (.inl rfl) z
        | right z => exact edge 1 (.inr rfl) z
        | axis t x => exact hg t),continuous_quot_lift _
          (continuous_sumElim.mpr ⟨a.continuous,g.continuous⟩)⟩
    refine ⟨w,rfl,fun i => FibreSectionModel.Layer.lat_ind (A i) ?_ ?_⟩
    · exact fun x => (congrArg w ((up (M.inc i)).based x)).trans (h i).symm
    · exact fun t z => (congrArg w (up_lat (M.inc i) t z)).trans (e i t z)

def iterate (M : Bouquet A W) : ∀ n, Bouquet (fun i => stage (A i) n) (stage W n)
  | 0 => M
  | n+1 => (iterate M n).suspend

lemma tracks {f g : Maps W E}
    (h : ∀ i, Track (comp f (M.inc i)) (comp g (M.inc i))) : Track f g := by
  choose H a b c d _ using h
  obtain ⟨K,hk,e⟩ := M.family (base E) H (fun i t => d i t _)
  refine ⟨K,?_,?_,fun _ _ => Subsingleton.elim _ _,fun t _ => hk t,fun _ _ h => h.elim⟩
  · intro z
    rcases M.cover z with rfl|⟨i,y,rfl⟩
    · exact (hk _).trans (f.based _).symm
    · exact (e i _ y).trans (a i y)
  · intro z
    rcases M.cover z with rfl|⟨i,y,rfl⟩
    · exact (hk _).trans (g.based _).symm
    · exact (e i _ y).trans (b i y)
end Bouquet

def Dies : ℕ → {D E : DiskModel.Pointed.{u}} → Maps D E → Prop
  | 0, _, _, f => Track f (nil _ _ ∅)
  | n+1, _, _, f => Dies n (up f)

lemma flipTrack {f g : Maps D E} (h : Track f g) : Track g f := by
  obtain ⟨H,a,b,_,d,_⟩ := h
  refine ⟨⟨fun z => H (unitInterval.symm z.1,z.2), H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
    fun z => ?_,fun z => ?_,fun _ _ => Subsingleton.elim _ _,fun _ _ => d _ _,fun _ _ h => h.elim⟩
  · simpa using b z
  · simpa using a z

lemma diesTrack {f g : Maps D E} (n : ℕ) (h : Track f g) (hg : Dies n g) : Dies n f := by
  induction n generalizing D E with
  | zero => exact FibreSectionModel.Layer.trJoin h hg
  | succ n ih => exact ih (track_up h (up_lat _) (up_lat _)) hg

lemma diesStep {f : Maps D E} {n : ℕ} (h : Dies n f) : Dies (n+1) f := by
  induction n generalizing D E with
  | zero => exact track_up (show Track f (nil D E ∅) from h) (up_lat f) (fun t z => (axis E t _).symm)
  | succ n ih => exact ih (f := up f) h

def eventuallyNull (D E : DiskModel.Pointed.{u}) : Stable D E ∅ → Prop :=
  Quot.lift (fun z : Rep D E ∅ => ∃ n, Dies n z.2) (by
    intro x y h
    apply propext
    cases h with
    | track e =>
      exact ⟨fun ⟨n,h⟩ => ⟨n,diesTrack n (flipTrack e) h⟩,
        fun ⟨n,h⟩ => ⟨n,diesTrack n e h⟩⟩
    | @raise k f g e =>
      have he : g = up f := extLat fun t z => (e t z).trans (up_lat f t z).symm
      subst g
      exact ⟨fun ⟨n,h⟩ => ⟨n,diesStep h⟩,fun ⟨n,h⟩ => ⟨n+1,h⟩⟩)

variable (O : Operations.{u}) (P : Precomposition O)
lemma null_iff (m : ℕ) (f : Maps (stage D m) (stage E m)) :
    cls (D := D) (E := E) m f = (O.group D E ∅).zero ↔ ∃ n, Dies n f := by
  constructor
  · intro h
    change eventuallyNull D E (cls (D := D) (E := E) m f)
    rw [h, ← (O.law D E ∅).1 m (nil _ _ _) (fun _ => rfl)]
    exact ⟨0,
      (nil (stage D m) (stage E m) ∅).map.comp ContinuousMap.snd,fun _ => rfl,fun _ => rfl,
      fun _ _ => Subsingleton.elim _ _,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · rintro ⟨n,h⟩
    induction n generalizing m with
    | zero =>
      exact (Quot.sound (Move.track (show Track f (nil _ _ ∅) from h))).trans
        ((O.law D E ∅).1 m _ (fun _ => rfl))
    | succ n ih =>
      exact (Quot.sound (Move.raise (up_lat f))).trans (ih (m+1) (up f) h)

lemma upComp (f : Maps D E) (g : Maps W D) :
    up (comp f g) = comp (up f) (up g) := by
  apply extLat
  intro t z
  change _ = (up f).map ((up g).map (W.latitude (t,z)))
  rw [up_lat,up_lat,up_lat]
  rfl

namespace Bouquet
variable (M : Bouquet A W)

lemma dies {n : ℕ} {f : Maps W E} (h : ∀ i, Dies n (comp f (M.inc i))) : Dies n f := by
  induction n generalizing A W E with
  | zero =>
    apply M.tracks
    intro i
    exact h i
  | succ n ih =>
    apply ih M.suspend (f := up f)
    intro i
    change Dies n (comp (up f) (up (M.inc i)))
    rw [← upComp]
    exact h i

lemma inc_iterate (m : ℕ) (i : ι) : (M.iterate m).inc i = O.liftMap (M.inc i) m := by
  induction m with
  | zero => exact (O.start _).symm
  | succ m ih => rw [step_eq,← ih]; rfl

include P in
lemma detect [Finite ι] (x : ab O W E) (h : ∀ i, SectionDegree.pull O P E (M.inc i) x = 0) :
    x = 0 := by
  change Stable W E ∅ at x
  induction x using Quot.ind with
  | _ z =>
    obtain ⟨m,f⟩ := z
    have hall : ∀ᶠ n in Filter.atTop, ∀ i, Dies n (comp f ((M.iterate m).inc i)) := by
      apply Filter.eventually_all.mpr
      intro i
      rw [inc_iterate O]
      have hi := h i
      change SectionDegree.pull O P E (M.inc i) (cls (D := W) (E := E) m f) = 0 at hi
      rw [FibreSectionModel.Layer.preCls] at hi
      obtain ⟨n,hn⟩ := (null_iff O (D := A i) (E := E) m
        (comp f (O.liftMap (M.inc i) m))).mp hi
      apply Filter.eventually_atTop.2
      refine ⟨n,fun j hj => ?_⟩
      induction j,hj using Nat.le_induction with
      | base => exact hn
      | succ j _ ih => exact diesStep ih
    obtain ⟨n,hn⟩ := hall.exists
    exact (null_iff O (D := W) (E := E) m f).mpr ⟨n,(M.iterate m).dies hn⟩

lemma projExists (j : ι) : ∃ p : Maps W (A j), comp p (M.inc j) = ident (A j) ∧
    ∀ i, i ≠ j → comp p (M.inc i) = nil _ _ ∅ := by
  let f : ∀ i, Maps (A i) (A j) := fun i =>
    if h : i = j then h ▸ ident (A i) else nil _ _ ∅
  obtain ⟨g,hg,e⟩ := M.extend (base (A j)) (fun i => (f i).map) (fun i => (f i).based _)
  let p : Maps W (A j) := ⟨g,fun _ => Subsingleton.elim _ _,fun _ => hg,fun _ h => h.elim⟩
  have hp (i) : comp p (M.inc i) = f i := extMap (e i)
  refine ⟨p,?_,fun i h => ?_⟩
  · rw [hp]; simp [f]
  · rw [hp]; simp [f,h]

def proj (j : ι) := (M.projExists j).choose

abbrev act (T : DiskModel.Pointed.{u}) (f : Maps D E) : ab O T D →+ ab O T E :=
  post O T f

def atZero (f : Maps D E) : ab O D E := cls (D := D) (E := E) 0 f

lemma restrict_zero (f : Maps D E) (g : Maps T D) :
    SectionDegree.pull O P E g (atZero O f) = atZero O (comp f g) := by
  exact (FibreSectionModel.Layer.preCls O P E g 0 f).trans (by rw [O.start]; rfl)

variable [Fintype ι]

include P in
lemma identitySum (p : ∀ i, Maps W (A i))
    (a : ∀ i, comp (p i) (M.inc i) = ident _)
    (b : ∀ i j, i ≠ j → comp (p j) (M.inc i) = nil _ _ ∅) :
    atZero O (ident W) = ∑ i, atZero O (comp (M.inc i) (p i)) := by
  apply sub_eq_zero.mp
  apply M.detect O P
  intro i
  rw [map_sub,map_sum,restrict_zero,Finset.sum_eq_single i]
  · rw [restrict_zero]
    change atZero O (M.inc i) - atZero O (comp (M.inc i) (comp (p i) (M.inc i))) = 0
    rw [a]
    exact sub_self _
  · intro j _ h
    rw [restrict_zero]
    change atZero O (comp (M.inc j) (comp (p j) (M.inc i))) = 0
    rw [b i j (Ne.symm h)]
    exact (O.law _ _ ∅).1 0 _ (fun z => (M.inc j).based _)
  · simp

variable (L : Cancellation O)

def drop (T W : DiskModel.Pointed.{u}) : ab O T.suspend W.suspend ≃+ ab O T W :=
  L.drop T W ∅

lemma drop_act (f : Maps D E) (x : ab O T.suspend D.suspend) :
    drop O L T E (act O T.suspend (up f) x) = act O T f (drop O L T D x) :=
  natural O L T f x

lemma act_zero (f : Maps D E) (g : Maps T D) :
    act O T f (atZero O g) = atZero O (comp f g) := by
  exact (post_cls O f (F := T) 0 g).trans (by rw [O.start]; rfl)

lemma rename_inverse {D' E' : DiskModel.Pointed.{u}} (a : D' = D) (b : E' = E)
    (f : Maps D E) : renameMap a b (renameMap a.symm b.symm f) = f := by
  subst D' E'
  rfl

include P L in
lemma expand_rep (p : ∀ i, Maps W (A i))
    (a : ∀ i, comp (p i) (M.inc i) = ident _)
    (b : ∀ i j, i ≠ j → comp (p j) (M.inc i) = nil _ _ ∅)
    (m : ℕ) (f : Maps (stage T m) (stage W m)) :
    let x : ab O T W := cls (D := T) (E := W) m f
    x = ∑ i, act O T (M.inc i) (act O T (p i) x) := by
  induction m generalizing T W A with
  | zero =>
    change Maps T W at f
    change atZero O f = ∑ i, act O T (M.inc i) (act O T (p i) (atZero O f))
    have e := congrArg (SectionDegree.pull O P W f) (M.identitySum O P p a b)
    rw [map_sum,restrict_zero] at e
    simp only [restrict_zero] at e
    simp only [act_zero]
    exact e
  | succ m ih =>
    let g := renameMap (tail_eq T m).symm (tail_eq W m).symm f
    have aa (i) : comp (up (p i)) (M.suspend.inc i) = ident _ := by
      change comp (up (p i)) (up (M.inc i)) = _
      rw [← upComp,a]
      exact extLat fun t z => up_lat _ t z
    have bb (i j) (h : i ≠ j) : comp (up (p j)) (M.suspend.inc i) = nil _ _ ∅ := by
      change comp (up (p j)) (up (M.inc i)) = _
      rw [← upComp,b i j h]
      exact extLat fun t z => (up_lat _ t z).trans (axis _ _ _)
    have e := congrArg (drop O L T W) (ih (T := T.suspend) M.suspend
      (fun i => up (p i)) aa bb g)
    let y : ab O T.suspend W.suspend := cls (D := T.suspend) (E := W.suspend) m g
    have hy : drop O L T W y = cls (D := T) (E := W) (m+1) f :=
      (L.formula T W ∅ m g).trans (congrArg (cls (D := T) (E := W) (m+1))
        (rename_inverse (tail_eq T m) (tail_eq W m) f))
    change drop O L T W y = drop O L T W
      (∑ i, act O T.suspend (up (M.inc i)) (act O T.suspend (up (p i)) y)) at e
    simp only [map_sum,drop_act,hy] at e
    exact e

omit [Fintype ι] in
lemma project_insert (i : ι) (x : ab O T (A i)) :
    act O T (M.proj i) (act O T (M.inc i) x) = x := by
  refine (post_comp O T _ _ x).trans ?_
  unfold proj
  rw [(M.projExists i).choose_spec.1]
  exact post_ident O T x

omit [Fintype ι] in
lemma project_other {i j : ι} (h : i ≠ j) (x : ab O T (A i)) :
    act O T (M.proj j) (act O T (M.inc i) x) = 0 := by
  refine (post_comp O T _ _ x).trans ?_
  unfold proj
  rw [(M.projExists j).choose_spec.2 i h]
  exact post_nil O T x

def splitting (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (M : Bouquet A W) (T : DiskModel.Pointed.{u}) :
    ab O T W ≃+ (∀ i, ab O T (A i)) where
  toFun x i := act O T (M.proj i) x
  invFun y := ∑ i, act O T (M.inc i) (y i)
  map_add' x y := funext fun i => map_add _ _ _
  left_inv x := by
    change Stable T W ∅ at x
    induction x using Quot.ind with
    | _ z =>
      obtain ⟨m,f⟩ := z
      exact (M.expand_rep O P L M.proj (fun i => (M.projExists i).choose_spec.1)
        (fun i j => (M.projExists j).choose_spec.2 i) m f).symm
  right_inv y := by
    funext j
    change act O T (M.proj j) (∑ i, act O T (M.inc i) (y i)) = y j
    rw [map_sum,Finset.sum_eq_single j]
    · exact M.project_insert O j _
    · intro i _ hi
      exact M.project_other O hi _
    · simp

lemma splitting_single [DecidableEq ι] (i : ι) (x : ab O T (A i)) :
    (M.splitting O P L T).symm (Pi.single i x) = act O T (M.inc i) x := by
  apply (M.splitting O P L T).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact (M.project_insert O i x).symm
  · rw [Pi.single_eq_of_ne h]
    exact (M.project_other O (Ne.symm h) x).symm
end Bouquet

section Wedge
variable {J : Type u} (D : J → DiskModel.Pointed.{u})

abbrev Pieces := PUnit.{u+1} ⊕ (Σ i, (D i).total)

inductive Identify : Pieces D → Pieces D → Prop
| tip (i : J) : Identify (.inr ⟨i,base (D i)⟩) (.inl .unit)

def wedge : DiskModel.Pointed.{u} :=
  atPt (based (Quot (Identify D)) (Quot.mk _ (.inl .unit)))

def canonical : Bouquet D (wedge D) where
  inc i := ⟨⟨fun z => Quot.mk _ (.inr ⟨i,z⟩),continuous_quot_mk.comp
    (continuous_inr.comp continuous_sigmaMk)⟩,fun _ => rfl,fun _ => Quot.sound (.tip i),
    fun _ h => h.elim⟩
  cover := by
    intro x
    induction x using Quot.ind with
    | _ z =>
      rcases z with ⟨⟩|⟨i,y⟩
      · exact .inl rfl
      · exact .inr ⟨i,y,rfl⟩
  extend := by
    intro Z _ b f h
    let k : C(Pieces D,Z) :=
      ⟨Sum.elim (fun _ => b) (fun p => f p.1 p.2),
        continuous_sumElim.mpr ⟨continuous_const,continuous_sigma_iff.mpr
          (fun i => (f i).continuous)⟩⟩
    exact ⟨⟨Quot.lift k (by intro _ _ r; cases r with | tip i => exact h i),
      continuous_quot_lift _ k.continuous⟩,rfl,fun _ _ => rfl⟩
end Wedge

open FibreCone
open FibreSectionModel.Layer (fromCone cone_ind cBot cTop cAxis)

structure Collar (v : Maps D E) where
  move : C(I × E.total,(cone v).total)
  start : ∀ z, move (0,z) = (incl v).map z
  rim : ∀ t z, move (t,v.map z) = cyl v (t,z)
  pointed : ∀ t, move (t,base E) = base (cone v)

/-- Pushout of a family of based attachments, before taking the relative cone. -/
structure Attachment {B : ι → DiskModel.Pointed.{u}}
    (v : ∀ i, Maps (B i) (A i)) (w : Maps D E) where
  face : ∀ i, Maps (B i) D
  cell : ∀ i, Maps (A i) E
  comm : ∀ i z, (cell i).map ((v i).map z) = w.map ((face i).map z)
  cover : ∀ z, (∃ x, z = w.map x) ∨ ∃ i x, z = (cell i).map x
  extend : ∀ {Z : Type u} [TopologicalSpace Z] (a : C(D.total,Z))
      (f : ∀ i, C((A i).total,Z)),
      (∀ i z, f i ((v i).map z) = a ((face i).map z)) →
      ∃ g : C(E.total,Z), (∀ z, g (w.map z) = a z) ∧ ∀ i z, g ((cell i).map z) = f i z

namespace Attachment
variable {B : ι → DiskModel.Pointed.{u}} {v : ∀ i, Maps (B i) (A i)} {w : Maps D E}
  (H : Attachment v w) (C : ∀ i, Collar (v i))
  (M : Bouquet (fun i => cone (v i)) W)

def diskMap (i : ι) : Maps (cone (v i)) (cone w) :=
  fromCone (v i) (comp (incl w) (H.cell i))
    ⟨fun z => cyl w (z.1,(H.face i).map z.2),(cyl w).continuous.comp
      (continuous_fst.prodMk ((H.face i).map.continuous.comp continuous_snd))⟩
    (fun z => (cBot w _).trans (congrArg (incl w).map (H.comm i z).symm))
    (fun _ => cTop w _) (fun t x => (congrArg (fun z => cyl w (t,z))
      ((H.face i).based x)).trans (cAxis w t x)) (fun _ _ => Subsingleton.elim _ _)

lemma assemble : ∃ F : Maps W (cone w),
    ∀ i z, F.map ((M.inc i).map z) = (H.diskMap i).map z := by
  obtain ⟨f,h,e⟩ := M.extend (base (cone w)) (fun i => (H.diskMap i).map)
    (fun i => (H.diskMap i).based _)
  exact ⟨⟨f,fun _ => Subsingleton.elim _ _,fun _ => h,fun _ k => k.elim⟩,e⟩

lemma contract (w : Maps D E) (f : Maps (cone w) (cone w))
    (k : C(I × E.total,(cone w).total))
    (a : ∀ z, k (0,z) = (incl w).map z)
    (b : ∀ z, k (1,z) = f.map ((incl w).map z))
    (r : ∀ t z, k (t,w.map z) = cyl w (t,z))
    (e : ∀ t z, f.map (cyl w (t,z)) = base (cone w)) :
    Track (ident _) f := by
  let g : C(I × (E.total ⊕ I × D.total),(cone w).total) :=
    ⟨fun z => z.2.elim (fun y => k (z.1,y)) (fun y => cyl w (max z.1 y.1,y.2)),by
      let c : C(I × I × D.total,(cone w).total) :=
        ⟨fun z => cyl w (max z.1 z.2.1,z.2.2),(cyl w).continuous.comp
          ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
      exact ((continuous_sumElim.mpr ⟨k.continuous,c.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨_,_|_⟩ <;> rfl)⟩
  have axisK (t : I) : k (t,base E) = base (cone w) := by
    exact (congrArg (fun y => k (t,y)) (w.based _).symm).trans
      ((r t _).trans (cAxis w t _))
  let G := FibreSectionModel.Layer.descend (r := FibreCone.Rel w) g (by
    intro t _ _ h
    cases h with
    | bottom z =>
      change cyl w (max t 0,z) = k (t,w.map z)
      rw [max_eq_left (show (0:I) ≤ t from t.2.1),r]
    | top z =>
      change cyl w (max t 1,z) = _
      rw [max_eq_right (show t ≤ (1:I) from t.2.2)]
      exact (cTop w z).trans (axisK t).symm
    | axis s x => exact (cAxis w _ _).trans (axisK t).symm)
  refine ⟨G,cone_ind w a ?_,cone_ind w b ?_,fun _ _ => Subsingleton.elim _ _,
    fun t _ => axisK t,fun _ _ h => h.elim⟩
  · intro t z
    change cyl w (max 0 t,z) = cyl w (t,z)
    rw [max_eq_right (show (0:I) ≤ t from t.2.1)]
  · intro t z
    change cyl w (max 1 t,z) = _
    rw [max_eq_left (show t ≤ (1:I) from t.2.2),e]
    exact cTop w z

include C in
lemma collapse : ∃ G : Maps (cone w) W,
    (∀ t z, G.map (cyl w (t,z)) = base W) ∧
    ∀ i z, G.map ((incl w).map ((H.cell i).map z)) = (M.inc i).map ((C i).move (1,z)) := by
  obtain ⟨g,hg,e⟩ := H.extend (ContinuousMap.const _ (base W))
    (fun i => ⟨fun z => (M.inc i).map ((C i).move (1,z)),
      (M.inc i).map.continuous.comp ((C i).move.continuous.comp
        (continuous_const.prodMk continuous_id))⟩)
    (fun i z => (congrArg (M.inc i).map (((C i).rim 1 z).trans (cTop _ z))).trans
      ((M.inc i).based _))
  let m : Maps E W := ⟨g, fun _ => Subsingleton.elim _ _,fun x =>
    (congrArg g (w.based x).symm).trans (hg _),fun _ h => h.elim⟩
  exact ⟨fromCone w m (.const _ (base W)) (fun z => (hg z).symm) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => Subsingleton.elim _ _),fun _ _ => rfl,e⟩

lemma shrink (w : Maps D E) (c : Collar w) :
    ∃ f : Maps (cone w) (cone w), Track (ident _) f ∧
      (∀ z, f.map ((incl w).map z) = c.move (1,z)) ∧
      ∀ t z, f.map (cyl w (t,z)) = base (cone w) := by
  let m : Maps E (cone w) :=
    ⟨⟨fun z => c.move (1,z),c.move.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => Subsingleton.elim _ _,fun _ => c.pointed 1,fun _ h => h.elim⟩
  let f := fromCone w m (.const _ (base (cone w)))
    (fun z => ((c.rim 1 z).trans (cTop w z)).symm) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => Subsingleton.elim _ _)
  exact ⟨f,contract w f c.move c.start (fun _ => rfl) c.rim (fun _ _ => rfl),
    fun _ => rfl,fun _ _ => rfl⟩

include H C M in
lemma assembled : ∃ (F : Maps W (cone w)) (G : Maps (cone w) W),
    (∀ i z, F.map ((M.inc i).map z) = (H.diskMap i).map z) ∧
    (∀ t z, G.map (cyl w (t,z)) = DiskModel.base W) ∧
    (∀ i z, G.map ((incl w).map ((H.cell i).map z)) = (M.inc i).map ((C i).move (1,z))) ∧
    Track (comp G F) (ident W) ∧ Track (comp F G) (ident (cone w)) := by
  obtain ⟨F,hF⟩ := H.assemble M
  obtain ⟨G,hG,kG⟩ := H.collapse C M
  refine ⟨F,G,hF,hG,kG,flipTrack ?_,flipTrack ?_⟩
  · apply M.tracks
    intro i
    obtain ⟨f,h,a,b⟩ := shrink _ (C i)
    have e : comp (comp G F) (M.inc i) = comp (M.inc i) f := by
      apply extMap
      intro z
      change G.map (F.map ((M.inc i).map z)) = (M.inc i).map (f.map z)
      rw [hF]
      revert z
      refine cone_ind (v i) ?_ ?_
      · intro z
        rw [a]
        exact kG i z
      · intro t z
        rw [b]
        exact (hG t ((H.face i).map z)).trans ((M.inc i).based _).symm
    rw [e]
    exact FibreSectionModel.Layer.trComp h (M.inc i) (ident _)
  · let g := ((cyl w).comp (⟨Prod.swap,continuous_swap⟩ : C(D.total × I,I × D.total))).curry
    let f := fun i => (((H.diskMap i).map.comp (C i).move).comp
      (⟨Prod.swap,continuous_swap⟩ : C((A i).total × I,I × (A i).total))).curry
    obtain ⟨k,hk,ek⟩ := H.extend g f (fun i z =>
      ContinuousMap.ext fun t => congrArg (H.diskMap i).map ((C i).rim t z))
    let K : C(I × E.total,(cone w).total) := k.uncurry.comp ⟨Prod.swap,continuous_swap⟩
    have r (t z) : K (t,w.map z) = cyl w (t,z) := DFunLike.congr_fun (hk z) t
    have d (i t z) : K (t,(H.cell i).map z) = (H.diskMap i).map ((C i).move (t,z)) :=
      DFunLike.congr_fun (ek i z) t
    refine contract w _ K ?_ ?_ r ?_
    · intro z
      rcases H.cover z with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · exact (r _ x).trans (cBot w x)
      · exact (d i _ x).trans (congrArg (H.diskMap i).map ((C i).start x))
    · intro z
      change _ = F.map (G.map ((incl w).map z))
      rcases H.cover z with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · rw [r,← cBot w x,hG]
        exact (cTop w _).trans (F.based _).symm
      · rw [kG,hF,d]
    · intro t z
      exact (congrArg F.map (hG t z)).trans (F.based _)
end Attachment

section Relative
open FibreThomTower
variable {J : Type u} [Fintype J] {A B : J → DiskModel.Pointed.{u}}
  {v : ∀ i, Maps (B i) (A i)} {w : Maps D E}

include P in
theorem relativeSplitting (L : Cancellation O) (H : Attachment v w)
    (C : ∀ i, Collar (v i)) (a b : ℕ) :
    Nonempty (layer O w a b ≃+ (∀ i, layer O (v i) a b)) := by
  let M := canonical (fun i => cone (v i))
  obtain ⟨F,G,_,_,_,a₁,a₂⟩ := H.assembled C M
  have h : ConeEquiv _ _ := ⟨F,G,a₁,a₂⟩
  let e := ((coneStage O w b).targetIso O (src a)).some
  let d := ((h.shift O b).targetIso O (src a)).some
  let s := (M.iterate b).splitting O P L (src a)
  let t := fun i => ((coneStage O (v i) b).targetIso O (src a)).some
  exact ⟨((e.trans d.symm).trans s).trans (AddEquiv.piCongrRight (fun i => (t i).symm))⟩
end Relative

namespace DiskCollar
open TOP05.Cofiber FibreThomTower
variable {n : ℕ} {Y : TopCat.{u}} (p : C(Y,disk.{u} n))

def radius (x : disk.{u} n) := ‖vec x‖

lemma contRadius : Continuous (@radius.{u} n) := continuous_uliftDown.subtype_val.norm

def denom (s : I) (x : disk.{u} n) := max (radius x) (1-(s:ℝ)/2)
lemma posDenom (s : I) (x : disk.{u} n) : 0 < denom s x :=
  lt_of_lt_of_le (by linarith [s.2.2] : (0:ℝ) < 1-(s:ℝ)/2) (le_max_right _ _)

def radial (n : ℕ) : C(I × disk.{u} n,disk.{u} n) :=
  ⟨fun z => ULift.up ⟨(denom z.1 z.2)⁻¹ • vec z.2,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr (posDenom _ _)).le,inv_mul_le_iff₀ (posDenom _ _),mul_one]
    exact le_max_left _ _⟩,by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    have h : Continuous (fun z : I × disk.{u} n => denom z.1 z.2) :=
      (contRadius.comp continuous_snd).max
        (continuous_const.sub (continuous_fst.subtype_val.div_const _))
    exact (h.inv₀ (fun z => (posDenom _ _).ne')).smul
      (continuous_uliftDown.comp continuous_snd).subtype_val⟩

lemma radial0 (x : disk.{u} n) : radial n (0,x) = x := by
  apply vec_inj
  change (max ‖vec x‖ (1-0/2))⁻¹ • vec x = vec x
  simp [max_eq_right (small x)]

def travel (t : I) (x : disk.{u} n) : I :=
  ⟨min (t:ℝ) (2*(1-radius x)),le_min t.2.1 (by unfold radius; linarith [small x]),
    (min_le_left _ _).trans t.2.2⟩
def height (t : I) (x : disk.{u} n) : I :=
  ⟨(t:ℝ) - travel t x,sub_nonneg.mpr (min_le_left _ _),
    (sub_le_self _ (travel t x).2.1).trans t.2.2⟩
lemma contTravel : Continuous (fun z : I × disk.{u} n => travel z.1 z.2) :=
  (continuous_fst.subtype_val.min (continuous_const.mul
    (continuous_const.sub (contRadius.comp continuous_snd)))).subtype_mk _
lemma contHeight : Continuous (fun z : I × disk.{u} n => height z.1 z.2) :=
  (continuous_fst.subtype_val.sub contTravel.subtype_val).subtype_mk _

lemma travel0 (x : disk.{u} n) : travel 0 x = 0 :=
  Subtype.ext (min_eq_left (by change (0:ℝ) ≤ 2*(1-‖vec x‖); linarith [small x]))
lemma travelRim (t : I) (x : disk.{u} n) (h : x ∈ rim n) : travel t x = 0 := by
  apply Subtype.ext
  change min (t:ℝ) (2*(1-‖vec x‖)) = 0
  rw [(rim_iff n x).mp h]
  simp [min_eq_right t.2.1]

lemma lands (t : I) (x : disk.{u} n) :
    height t x = 0 ∨ radial n (travel t x,x) ∈ rim n := by
  rcases le_total (t:ℝ) (2*(1-radius x)) with h|h
  · left
    exact Subtype.ext (sub_eq_zero.mpr (min_eq_left h).symm)
  right
  have e : denom (travel t x) x = radius x := by
    unfold denom
    apply max_eq_left
    change 1-min (t:ℝ) (2*(1-radius x))/2 ≤ radius x
    rw [min_eq_right h]
    linarith
  have hp := posDenom (travel t x) x
  rw [e] at hp
  apply (rim_iff _ _).mpr
  change ‖(denom (travel t x) x)⁻¹ • vec x‖ = 1
  rw [e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  exact inv_mul_cancel₀ hp.ne'

lemma paste {Z R : Type u} [TopologicalSpace Z] [TopologicalSpace R]
    (S T : Set Z) (hs : IsClosed S) (ht : IsClosed T) (h : ∀ z, z ∈ S ∨ z ∈ T)
    (f : C(Z,R)) (g : C(T,R)) (e : ∀ z : T, z.val ∈ S → g z = f z.val) :
    ∃ k : C(Z,R), (∀ z ∈ S, k z = f z) ∧ ∀ z : T, k z.val = g z := by
  let k := fun z => if hz : z ∈ T then g ⟨z,hz⟩ else f z
  have a (z) (hz : z ∈ S) : k z = f z := by
    unfold k
    split
    · exact e _ hz
    · rfl
  have b (z : T) : k z.val = g z := by simp [k,z.property]
  have cf : ContinuousOn k S := f.continuous.continuousOn.congr a
  have cg : ContinuousOn k T := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun z => (b z).symm)
  have c := cf.union_of_isClosed cg hs ht
  rw [show S ∪ T = Set.univ from Set.eq_univ_of_forall h,continuousOn_univ] at c
  exact ⟨⟨k,c⟩,a,b⟩

abbrev bd (n : ℕ) := Set.subset_univ (rim.{u} n)
abbrev whole (n : ℕ) : Set (disk.{u} n) := Set.univ
abbrev edgeMap := sub p (bd n)

def moved (n : ℕ) : C(I × disk.{u} n,disk.{u} n) :=
  (radial n).comp ((⟨_,contTravel⟩ : C(I × disk.{u} n,I)).prodMk ContinuousMap.snd)

lemma moved0 (x : disk.{u} n) : moved n (0,x) = x := by
  change radial n (travel 0 x,x) = x
  rw [travel0,radial0]

lemma movedRim (t : I) (x : disk.{u} n) (h : x ∈ rim n) :
    moved n (t,x) = x ∧ height t x = t := by
  change radial n (travel t x,x) = x ∧ _
  rw [travelRim t x h,radial0]
  refine ⟨rfl,Subtype.ext ?_⟩
  change (t:ℝ) - (travel t x : ℝ) = t
  rw [travelRim t x h]
  simp

lemma lift (hp : Fibration p) : ∃ L : C(I × Y,Y),
    (∀ y, L (0,y) = y) ∧ (∀ t y, p (L (t,y)) = moved n (t,p y)) ∧
    ∀ t y, p y ∈ rim n → L (t,y) = y := by
  obtain ⟨K,k,e⟩ := hp Y ((radial n).comp (ContinuousMap.fst.prodMk (p.comp ContinuousMap.snd)))
    (.id _) (fun y => (radial0 (p y)).symm)
  refine ⟨⟨fun z => K (travel z.1 (p z.2),z.2),K.continuous.comp
    ((contTravel.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))).prodMk
      continuous_snd)⟩,?_,fun t y => e _ y,?_⟩
  · intro y
    change K (travel 0 (p y),y) = y
    rw [travel0]
    exact k y
  · intro t y h
    change K (travel t (p y),y) = y
    rw [travelRim _ _ h]
    exact k y

variable {Z : Type u} [TopologicalSpace Z]
def wall (x : C(Z,I × disk.{u} n)) := {z | moved n (x z) ∈ rim n}
lemma paint (x : C(Z,I × disk.{u} n)) (a : C(Z,(atSet p (whole n)).total))
    (b : C(wall x,(atSet p (rim n)).total))
    (e : ∀ z, (edgeMap p).map (b z) = a z.val) :
    ∃ g : C(Z,(cone (edgeMap p)).total),
      (∀ z, height (x z).1 (x z).2 = 0 → g z = (incl (edgeMap p)).map (a z)) ∧
      ∀ (z : Z) (hz : moved n (x z) ∈ rim n),
        g z = cyl (edgeMap p) (height (x z).1 (x z).2,b ⟨z,hz⟩) := by
  let h : C(Z,I) := ⟨_,contHeight.comp x.continuous⟩
  have hw : IsClosed (wall x) := by
    have hr : IsClosed (rim.{u} n) := by
      rw [show rim.{u} n = {x | radius x = 1} from Set.ext (rim_iff n)]
      exact isClosed_eq contRadius continuous_const
    exact hr.preimage ((moved n).continuous.comp x.continuous)
  obtain ⟨g,s,t⟩ := paste {z | h z = 0} (wall x) (isClosed_eq h.continuous continuous_const) hw
    (fun z => lands (x z).1 (x z).2) ((incl (edgeMap p)).map.comp a)
    ((cyl (edgeMap p)).comp ((h.comp ⟨Subtype.val,continuous_subtype_val⟩).prodMk b))
    (by
      intro z hz
      change h z.val = 0 at hz
      change cyl (edgeMap p) (h z.val,b z) = (incl _).map (a z.val)
      rw [hz,cBot,e])
  exact ⟨g,s,fun z hz => t ⟨z,hz⟩⟩

abbrev Loc (n : ℕ) := I × whole.{u} n
def loc (n : ℕ) : C(Loc.{u} n,I × disk.{u} n) :=
  ⟨fun z => (z.1,z.2.val),continuous_fst.prodMk continuous_snd.subtype_val⟩

def tipAt (n : ℕ) (z : Loc.{u} n) : whole n := ⟨moved n (loc n z),Set.mem_univ _⟩
def tipEdge (n : ℕ) (z : wall (loc.{u} n)) : rim n := ⟨moved n (loc n z.val),z.property⟩

lemma tipMotion : ∃ a : C(Loc.{u} n,(cone (edgeMap p)).total),
    (∀ t (x : whole.{u} n), height t x.val = 0 → a (t,x) = (incl (edgeMap p)).map
      (tip (subProj p (whole n)) (tipAt n (t,x)))) ∧
    ∀ t (x : whole.{u} n) (h : moved n (t,x.val) ∈ rim n), a (t,x) =
      cyl (edgeMap p) (height t x.val,tip (subProj p (rim n)) (tipEdge n ⟨(t,x),h⟩)) := by
  obtain ⟨g,s,e⟩ := paint p (loc n)
    ⟨fun z => tip (subProj p (whole n)) (tipAt n z),
      (coneInclusion _).hom.continuous.comp (continuous_inl.comp
        (((moved n).continuous.comp (loc n).continuous).subtype_mk _))⟩
    ⟨fun z => tip (subProj p (rim n)) (tipEdge n z),
      (coneInclusion _).hom.continuous.comp (continuous_inl.comp
        (((moved n).continuous.comp ((loc n).continuous.comp continuous_subtype_val)).subtype_mk _))⟩
    (fun _ => rfl)
  exact ⟨g,fun t x => s (t,x),fun t x => e (t,x)⟩

abbrev Over := preim p (whole n)
abbrev LineLoc := (I × Over p) × I
def lineLoc : C(LineLoc p,I × disk.{u} n) :=
  ⟨fun z => (z.2,z.1.2.val.1.val),continuous_snd.prodMk
    continuous_fst.snd.subtype_val.fst.subtype_val⟩

variable (L : C(I × Y,Y)) (e : ∀ t y, p (L (t,y)) = moved n (t,p y))

def lineAt (z : LineLoc p) : Over p :=
  ⟨(tipAt n (z.2,z.1.2.val.1),L (z.2,z.1.2.val.2)),by
    change moved n (z.2,z.1.2.val.1.val) = p (L (z.2,z.1.2.val.2))
    rw [e,z.1.2.property]⟩

def lineEdge (z : wall (lineLoc p)) : preim p (rim n) :=
  ⟨(⟨moved n (lineLoc p z.val),z.property⟩,L (z.val.2,z.val.1.2.val.2)),
    (lineAt p L e z.val).property⟩

lemma lineMotion : ∃ k : C(LineLoc p,(cone (edgeMap p)).total),
    (∀ s (y : Over p) t, height t y.val.1.val = 0 → k ((s,y),t) = (incl (edgeMap p)).map
      (line (subProj p (whole n)) s (lineAt p L e ((s,y),t)))) ∧
    ∀ s (y : Over p) t (h : moved n (t,y.val.1.val) ∈ rim n), k ((s,y),t) =
      cyl (edgeMap p) (height t y.val.1.val,line (subProj p (rim n)) s
        (lineEdge p L e ⟨((s,y),t),h⟩)) := by
  have hl : Continuous (lineAt p L e) :=
    ((((moved n).continuous.comp (lineLoc p).continuous).subtype_mk _).prodMk
      (L.continuous.comp (continuous_snd.prodMk continuous_fst.snd.subtype_val.snd))).subtype_mk _
  have hr : Continuous (lineEdge p L e) :=
    ((((moved n).continuous.comp ((lineLoc p).continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
      (L.continuous.comp (continuous_subtype_val.snd.prodMk
        continuous_subtype_val.fst.snd.subtype_val.snd))).subtype_mk _
  obtain ⟨g,s,h⟩ := paint p (lineLoc p)
    ⟨fun z => line (subProj p (whole n)) z.1.1 (lineAt p L e z),
      (coneCylinder _).continuous.comp (continuous_fst.fst.prodMk (continuous_inl.comp hl))⟩
    ⟨fun z => line (subProj p (rim n)) z.val.1.1 (lineEdge p L e z),
      (coneCylinder _).continuous.comp (continuous_subtype_val.fst.fst.prodMk
        (continuous_inl.comp hr))⟩ (fun _ => rfl)
  exact ⟨g,fun s' y t => s ((s',y),t),fun s y t => h ((s,y),t)⟩

lemma height0 (x : disk.{u} n) : height 0 x = 0 := by
  apply Subtype.ext
  change ((0:I):ℝ) - (travel 0 x : ℝ) = 0
  rw [travel0]
  simp

theorem existsCollar (hp : Fibration p) : Nonempty (Collar (edgeMap p)) := by
  obtain ⟨L,l,e,r⟩ := lift p hp
  obtain ⟨a,ha,ra⟩ := tipMotion p
  obtain ⟨k,hk,rk⟩ := lineMotion p L e
  let f := a.comp (⟨Prod.swap,continuous_swap⟩ : C(whole.{u} n × I,Loc n))
  have h₀ (y : Over p) : k.curry (0,y) = f.curry y.val.1 := by
    apply ContinuousMap.ext
    intro t
    change k ((0,y),t) = a (t,y.val.1)
    rcases lands t y.val.1.val with h|h
    · rw [hk _ _ _ h,ha _ _ h]
      exact congrArg (incl (edgeMap p)).map (coneCylinder_zero
        (plusMap (subProj p (whole n))) (.inl (lineAt p L e ((0,y),t))))
    · rw [rk _ _ _ h,ra _ _ h]
      exact congrArg (fun z => cyl (edgeMap p) (height t y.val.1.val,z))
        (coneCylinder_zero (plusMap (subProj p (rim n)))
          (.inl (lineEdge p L e ⟨((0,y),t),h⟩)))
  have h₁ (y : Over p) : k.curry (1,y) = ContinuousMap.const I (base (cone (edgeMap p))) := by
    apply ContinuousMap.ext
    intro t
    change k ((1,y),t) = DiskModel.base (cone (edgeMap p))
    rcases lands t y.val.1.val with h|h
    · rw [hk _ _ _ h]
      exact congrArg (incl (edgeMap p)).map (coneCylinder_one
        (plusMap (subProj p (whole n))) (.inl (lineAt p L e ((1,y),t))))
    · rw [rk _ _ _ h]
      exact (congrArg (fun z => cyl (edgeMap p) (height t y.val.1.val,z))
        (coneCylinder_one (plusMap (subProj p (rim n)))
          (.inl (lineEdge p L e ⟨((1,y),t),h⟩)))).trans (cAxis _ _ _)
  let m := out (subProj p (whole n)) (ContinuousMap.const I (base (cone (edgeMap p))))
    f.curry k.curry h₀ h₁
  let K := (show C(space (subProj p (whole n)),C(I,(cone (edgeMap p)).total))
    from m.hom).uncurry.comp ⟨Prod.swap,continuous_swap⟩
  refine ⟨⟨K,?_,?_,fun _ => rfl⟩⟩
  · refine gen (subProj p (whole n)) (P := fun z =>
      K (0,z) = (incl (edgeMap p)).map z) rfl ?_ ?_
    · intro x
      exact (ha _ x (height0 _)).trans (congrArg
        (fun y => (incl (edgeMap p)).map (tip (subProj p (whole n)) y)) (Subtype.ext (moved0 _)))
    · intro s y
      have he : lineAt p L e ((s,y),0) = y :=
        Subtype.ext (Prod.ext (Subtype.ext (moved0 _)) (l _))
      exact (hk _ _ _ (height0 _)).trans (congrArg
        (fun z => (incl (edgeMap p)).map (line (subProj p (whole n)) s z)) he)
  · intro t
    refine gen (subProj p (rim n)) (P := fun z =>
      K (t,(edgeMap p).map z) = cyl (edgeMap p) (t,z)) (cAxis _ _ _).symm ?_ ?_
    · intro x
      obtain ⟨u,v⟩ := movedRim t x.val x.property
      refine (ra t ⟨x.val,Set.mem_univ _⟩ (u.symm ▸ x.property)).trans ?_
      exact congrArg (cyl (edgeMap p)) (Prod.ext v
        (congrArg (tip (subProj p (rim n))) (Subtype.ext u)))
    · intro s y
      obtain ⟨u,v⟩ := movedRim t y.val.1.val y.val.1.property
      let z : Over p := ⟨(⟨y.val.1.val,Set.mem_univ _⟩,y.val.2),y.property⟩
      have h : moved n (t,z.val.1.val) ∈ rim n := u.symm ▸ y.val.1.property
      have he : lineEdge p L e ⟨((s,z),t),h⟩ = y :=
        Subtype.ext (Prod.ext (Subtype.ext u) (r _ _ (y.property ▸ y.val.1.property)))
      exact (rk s z t h).trans (congrArg (cyl (edgeMap p))
        (Prod.ext v (congrArg (line (subProj p (rim n)) s) he)))
end DiskCollar

section Gluing
variable {X U : Type u} {J : Type u} {V B : J → Type u} [TopologicalSpace X] [TopologicalSpace U]
  [∀ i, TopologicalSpace (V i)] [∀ i, TopologicalSpace (B i)]

/-- Conditions on the attaching disks that are preserved on pulling back a family. -/
structure PiecesCover (old : C(U,X)) (new : ∀ i, C(V i,X)) (rimIn : ∀ i, C(B i,V i))
    (face : ∀ i, C(B i,U)) : Prop where
  oldClosed : IsClosedMap old
  newClosed : ∀ i, IsClosedMap (new i)
  hit : ∀ x, (∃ z, x = old z) ∨ ∃ i z, x = new i z
  uniqueOld : Function.Injective old
  edge : ∀ i z, new i (rimIn i z) = old (face i z)
  overlap : ∀ i z y, new i z = old y → ∃ t, z = rimIn i t
  separate : ∀ i j z y, new i z = new j y →
    (i = j ∧ HEq z y) ∨ ∃ t, z = rimIn i t

variable {old : C(U,X)} {new : ∀ i, C(V i,X)} {rimIn : ∀ i, C(B i,V i)}
  {face : ∀ i, C(B i,U)}

lemma PiecesCover.glue [Finite J] (H : PiecesCover old new rimIn face)
    {Z : Type u} [TopologicalSpace Z] (a : C(U,Z)) (b : ∀ i, C(V i,Z))
    (e : ∀ i z, b i (rimIn i z) = a (face i z)) :
    ∃ g : C(X,Z), (∀ z, g (old z) = a z) ∧ ∀ i z, g (new i z) = b i z := by
  have eq (i z y) (h : new i z = old y) : b i z = a y := by
    obtain ⟨t,rfl⟩ := H.overlap _ _ _ h
    exact (e i t).trans (congrArg a (H.uniqueOld ((H.edge _ _).symm.trans h)))
  have ex (x : X) : ∃ y : Z, (∀ z, x = old z → y = a z) ∧
      ∀ i z, x = new i z → y = b i z := by
    rcases H.hit x with ⟨z,rfl⟩|⟨i,z,rfl⟩
    · exact ⟨a z,fun _ h => congrArg a (H.uniqueOld h),fun _ _ h => (eq _ _ _ h.symm).symm⟩
    refine ⟨b i z,eq i z,?_⟩
    intro j y h
    rcases H.separate i j z y h with ⟨rfl,hy⟩|⟨t,rfl⟩
    · cases hy; rfl
    exact (e i t).trans (eq _ _ _ (h.symm.trans (H.edge i t))).symm
  choose g ga gb using ex
  have c : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro S hs
    have ee : g ⁻¹' S = old '' (a ⁻¹' S) ∪ ⋃ i, new i '' (b i ⁻¹' S) := by
      ext x
      constructor
      · intro h
        rcases H.hit x with ⟨z,rfl⟩|⟨i,z,rfl⟩
        · exact .inl ⟨z,show a z ∈ S from (ga _ z rfl) ▸ (show g (old z) ∈ S from h),rfl⟩
        · exact .inr (Set.mem_iUnion.mpr ⟨i,z,show b i z ∈ S from (gb _ i z rfl) ▸
            (show g (new i z) ∈ S from h),rfl⟩)
      · rintro (⟨z,h,rfl⟩|h)
        · exact show g (old z) ∈ S from (ga _ z rfl).symm ▸ (show a z ∈ S from h)
        · obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
          exact show g (new i z) ∈ S from (gb _ i z rfl).symm ▸ (show b i z ∈ S from hz)
    rw [ee]
    exact (H.oldClosed _ (hs.preimage a.continuous)).union
      (isClosed_iUnion_of_finite fun i => H.newClosed i _ (hs.preimage (b i).continuous))
  exact ⟨⟨g,c⟩,fun z => ga _ z rfl,fun i z => gb _ i z rfl⟩
end Gluing

namespace Skeleton
open Set DiskCollar FibreThomTower
variable {X Y : TopCat.{u}} [CWStructure X] {n : ℕ}

abbrev prev (X : TopCat.{u}) [CWStructure X] (n : ℕ) := skeleton X (-(-↑n+1))
abbrev nextSk (X : TopCat.{u}) [CWStructure X] (n : ℕ) := skeleton X (-(-↑n))
lemma prev_eq : prev X n = skeletonLT X n := by
  unfold prev skeleton skeletonLT
  congr 1
  funext m
  rw [show ((m : ℤ) ≤ -(-(n:ℤ)+1)) = (m < n) by exact propext (by omega)]

lemma subSk : prev X n ⊆ nextSk X n := by
  intro x hx
  obtain ⟨m,hm,e⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨m,by omega,e⟩

lemma rimLand (i : CellAt X n) (x : rim.{u} n) : chart n i x.val ∈ prev X n := by
  rw [prev_eq]
  obtain ⟨z,hz⟩ := x.property
  change characteristic X n i.val x.val.down ∈ _
  rw [← hz]
  exact CWStructure.boundary_lands n i.val (mem_univ z)

lemma interior (x : disk.{u} n) (h : x ∉ rim n) :
    ∃ y : OpenDisk n, x.down = interiorInclusion n y := by
  have e := (small x).lt_of_ne (mt (rim_iff _ _).mpr h)
  exact ⟨⟨x.down.val,by simpa [Metric.mem_ball,vec] using e⟩,rfl⟩

lemma land (i : CellAt X n) (x : disk.{u} n) : chart n i x ∈ nextSk X n := by
  by_cases h : x ∈ rim n
  · exact subSk (rimLand i ⟨x,h⟩)
  obtain ⟨y,e⟩ := interior x h
  exact mem_iUnion₂.mpr ⟨n,by omega,mem_iUnion.mpr
    ⟨i.val,y,congrArg (characteristic X n i.val) e.symm⟩⟩

def old (X : TopCat.{u}) [CWStructure X] (n : ℕ) : C(prev X n,nextSk X n) :=
  ⟨Set.inclusion subSk,continuous_subtype_val.subtype_mk _⟩
def newCell (i : CellAt X n) : C(whole.{u} n,nextSk X n) :=
  ⟨fun x => ⟨chart n i x.val,land i _⟩,
    ((chart n i).continuous.comp continuous_subtype_val).subtype_mk _⟩
def boundaryCell (i : CellAt X n) : C(rim.{u} n,prev X n) :=
  ⟨fun x => ⟨chart n i x.val,rimLand i x⟩,
    ((chart n i).continuous.comp continuous_subtype_val).subtype_mk _⟩
def rimIn (_i : CellAt X n) : C(rim.{u} n,whole.{u} n) :=
  ⟨Set.inclusion (bd n),continuous_subtype_val.subtype_mk _⟩

lemma overlap (i : CellAt X n) (x : whole.{u} n) (h : chart n i x.val ∈ prev X n) :
    x.val ∈ rim n := by
  by_contra hn
  obtain ⟨y,hy⟩ := interior x.val hn
  have here : chart n i x.val ∈ openCell X n i.val :=
    ⟨y,congrArg (characteristic X n i.val) hy.symm⟩
  rw [prev_eq] at h
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp h
  obtain ⟨c,hc⟩ := mem_iUnion.mp hc
  have e : (⟨n,i.val⟩ : Σ j, Cell X j) = ⟨m,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ here hc
  exact hm.ne (congrArg Sigma.fst e).symm

variable [Finite (Σ n, Cell X n)]

lemma compactPrev : CompactSpace (prev X n) := by
  apply isCompact_iff_compactSpace.mp
  rw [prev_eq]
  exact P202.Topology.PartialSkeletonAttachment.skeleton_compact n

lemma compactWhole : CompactSpace (whole.{u} n) :=
  isCompact_iff_compactSpace.mp isCompact_univ

lemma cover (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)] (n : ℕ) :
    PiecesCover (old X n) (newCell (X := X) (n := n)) rimIn boundaryCell where
  oldClosed := by
    let : CompactSpace (prev X n) := compactPrev
    exact (old X n).continuous.isClosedMap
  newClosed i := by
    let : CompactSpace (whole.{u} n) := compactWhole
    exact (newCell i).continuous.isClosedMap
  hit x := by
    obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp x.property
    rcases (show m ≤ n by omega).lt_or_eq with h|rfl
    · exact .inl ⟨⟨x.val,mem_iUnion₂.mpr ⟨m,by omega,hc⟩⟩,rfl⟩
    obtain ⟨c,z,hz⟩ := mem_iUnion.mp hc
    exact .inr ⟨⟨c,fun h => h.elim⟩,⟨ULift.up (interiorInclusion m z),mem_univ _⟩,
      Subtype.ext hz.symm⟩
  uniqueOld := fun _ _ h => Subtype.ext (congrArg (fun z : nextSk X n => z.val) h)
  edge _ _ := rfl
  overlap i x y h := by
    have e : chart n i x.val = y.val := congrArg Subtype.val h
    exact ⟨⟨x.val,overlap i x (e.symm ▸ y.property)⟩,rfl⟩
  separate i j x y h := by
    have e : chart n i x.val = chart n j y.val := congrArg Subtype.val h
    by_cases hx : x.val ∈ rim n
    · exact .inr ⟨⟨x.val,hx⟩,rfl⟩
    have hy : y.val ∉ rim n := fun a => hx (overlap i x (e.symm ▸ rimLand j ⟨y.val,a⟩))
    obtain ⟨z,hz⟩ := interior x.val hx
    obtain ⟨t,ht⟩ := interior y.val hy
    have k : interiorMap X n i.val z = interiorMap X n j.val t :=
      (congrArg (characteristic X n i.val) hz.symm).trans
        (e.trans (congrArg (characteristic X n j.val) ht))
    have u : (⟨n,i.val⟩ : Σ j, Cell X j) = ⟨n,j.val⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        (show interiorMap X n i.val z ∈ openCell X n i.val from ⟨z,rfl⟩)
        (show interiorMap X n i.val z ∈ openCell X n j.val from ⟨t,k.symm⟩)
    have hij : i = j := Subtype.ext (eq_of_heq (Sigma.mk.inj u).2)
    subst j
    have zt := (CWStructure.interior_embedding n i.val).injective k
    subst t
    exact .inl ⟨rfl,heq_of_eq (Subtype.ext (ULift.ext (hz.trans ht.symm)))⟩

variable (p : C(Y,X))
abbrev onDisk (i : CellAt X n) := ThomFamily.pull p (chart n i)

def subSq {Z R : TopCat.{u}} (q : C(R,Z)) {S T : Set Z} (h : S ⊆ T) :
    Square (subProj q S) (subProj q T) :=
  ⟨⟨fun z => ⟨(⟨z.val.1.val,h z.val.1.property⟩,z.val.2),z.property⟩,
      (((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd).subtype_mk _⟩,
      ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def diskSq (i : CellAt X n) {S : Set (disk.{u} n)} {T : Set X}
    (h : ∀ z : S, chart n i z.val ∈ T) :
    Square (subProj (onDisk p i) S) (subProj p T) :=
  ⟨⟨fun z => ⟨(⟨chart n i z.val.1.val,h z.val.1⟩,z.val.2.val.2),
      (congrArg (chart n i) z.property).trans z.val.2.property⟩,
    ((((chart n i).continuous.comp continuous_subtype_val.fst.subtype_val).subtype_mk _).prodMk
      continuous_subtype_val.snd.subtype_val.snd).subtype_mk _⟩,
    ⟨fun z => ⟨_,h z⟩,((chart n i).continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ => rfl⟩

abbrev before (n : ℕ) := subSq p (subSk (n := n))
abbrev fresh (i : CellAt X n) :=
  diskSq p i (S := whole n) (fun z => land i z.val)
abbrev face (i : CellAt X n) := diskSq p i (rimLand i)
abbrev edge (i : CellAt X n) := subSq (onDisk p i) (bd n)

omit [Finite (Σ n, Cell X n)] in
def flatten (i : CellAt X n) (S : Set (disk.{u} n)) :
    preim (onDisk p i) S ≃ₜ {z : S × Y // chart n i z.1.val = p z.2} where
  toFun z := ⟨(z.val.1,z.val.2.val.2),(congrArg (chart n i) z.property).trans z.val.2.property⟩
  invFun z := ⟨(z.val.1,⟨(z.val.1.val,z.val.2),z.property⟩),rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property rfl)))
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    continuous_subtype_val.snd.subtype_val.snd).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.prodMk
    ((continuous_subtype_val.fst.subtype_val.prodMk continuous_subtype_val.snd).subtype_mk _)).subtype_mk _

lemma oldClosed : IsClosedMap (before p n).total := by
  let : CompactSpace (prev X n) := compactPrev
  exact ((old X n).continuous.isProperMap.prodMap (isProperMap_id (X := Y))).isClosedMap.restrictPreimage
    {z : nextSk X n × Y | z.1.val = p z.2}

omit [Finite (Σ n, Cell X n)] in
lemma freshClosed (i : CellAt X n) : IsClosedMap (fresh p i).total := by
  let : CompactSpace (whole.{u} n) := compactWhole
  have h := ((newCell i).continuous.isProperMap.prodMap (isProperMap_id (X := Y))).isClosedMap.restrictPreimage
    {z : nextSk X n × Y | z.1.val = p z.2}
  exact h.comp (flatten p i (whole n)).isClosedMap

lemma totalCover (n : ℕ) :
    PiecesCover (before p n).total (fun i : CellAt X n => (fresh p i).total)
      (fun i => (edge p i).total) (fun i => (face p i).total) where
  oldClosed := oldClosed p
  newClosed := freshClosed p
  hit z := by
    rcases (cover X n).hit z.val.1 with ⟨x,hx⟩|⟨i,x,hx⟩
    · exact .inl ⟨⟨(x,z.val.2),(congrArg Subtype.val hx.symm).trans z.property⟩,
        Subtype.ext (Prod.ext hx rfl)⟩
    · let y : pullTotal p (chart n i) :=
        ⟨(x.val,z.val.2),(congrArg Subtype.val hx.symm).trans z.property⟩
      exact .inr ⟨i,⟨(x,y),rfl⟩,Subtype.ext (Prod.ext hx rfl)⟩
  uniqueOld := by
    intro x y h
    exact Subtype.ext (Prod.ext ((cover X n).uniqueOld
      (congrArg (fun z : preim p (nextSk X n) => z.val.1) h))
      (congrArg (fun z : preim p (nextSk X n) => z.val.2) h))
  edge _ _ := rfl
  overlap i z y h := by
    obtain ⟨t,e⟩ := (cover X n).overlap i z.val.1 y.val.1
      (congrArg (fun z : preim p (nextSk X n) => z.val.1) h)
    exact ⟨⟨(t,z.val.2),(congrArg Subtype.val e.symm).trans z.property⟩,
      Subtype.ext (Prod.ext e rfl)⟩
  separate i j z y h := by
    rcases (cover X n).separate i j z.val.1 y.val.1
        (congrArg (fun z : preim p (nextSk X n) => z.val.1) h) with ⟨rfl,hz⟩|⟨t,e⟩
    · exact .inl ⟨rfl,heq_of_eq ((flatten p i _).injective
        (Subtype.ext (Prod.ext (eq_of_heq hz)
          (congrArg (fun z : preim p (nextSk X n) => z.val.2) h))))⟩
    · exact .inr ⟨⟨(t,z.val.2),(congrArg Subtype.val e.symm).trans z.property⟩,
        Subtype.ext (Prod.ext e rfl)⟩

lemma finite (n : ℕ) : Finite (CellAt X n) :=
  Finite.of_injective (fun i => (⟨n,i.val⟩ : Σ n, Cell X n))
    (fun _ _ h => Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

abbrev newMap (i : CellAt X n) := ptMap (fresh p i).map
abbrev faceMap (i : CellAt X n) := ptMap (face p i).map

variable {R : Type u} [TopologicalSpace R]
def atTips {U V : TopCat.{u}} (q : C(U,V)) (a : C((atPt (space q)).total,R)) :
    C(V,R) :=
  ⟨fun x => a (tip q x),a.continuous.comp ((coneInclusion _).hom.continuous.comp continuous_inl)⟩
def atLines {U V : TopCat.{u}} (q : C(U,V)) (a : C((atPt (space q)).total,R)) :
    C(U,C(I,R)) :=
  (show C(U × I,R) from ⟨fun z => a (line q z.2 z.1),
    a.continuous.comp ((coneCylinder _).continuous.comp
      (continuous_snd.prodMk (continuous_inl.comp continuous_fst)))⟩).curry

abbrev atDisk (i : CellAt X n) := subProj (onDisk p i) (whole n)
abbrev atRim (i : CellAt X n) := subProj (onDisk p i) (rim n)
abbrev lower (n : ℕ) := subProj p (prev X n)
abbrev upper (n : ℕ) := subProj p (nextSk X n)

set_option maxHeartbeats 1200000 in
def attachment (n : ℕ) : Attachment
    (fun i : CellAt X n => edgeMap (onDisk p i)) (advance p (-↑n)) where
  face := faceMap p
  cell := newMap p
  comm i := by
    refine gen (atRim p i) (P := fun z => (newMap p i).map ((edgeMap (onDisk p i)).map z) =
      (advance p (-↑n)).map ((faceMap p i).map z)) rfl (fun _ => rfl) (fun _ _ => rfl)
  cover := by
    refine gen (upper p n) (P := fun z => (∃ x, z = (advance p (-↑n)).map x) ∨
      ∃ (i : CellAt X n) (x : space (atDisk p i)), z = (newMap p i).map x) (.inl ⟨(space (lower p n)).point,rfl⟩) ?_ ?_
    · intro z
      rcases (cover X n).hit z with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · exact .inl ⟨tip (lower p n) x,rfl⟩
      · exact .inr ⟨i,tip (atDisk p i) x,rfl⟩
    · intro t z
      rcases (totalCover p n).hit z with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · exact .inl ⟨line (lower p n) t x,rfl⟩
      · exact .inr ⟨i,line (atDisk p i) t x,rfl⟩
  extend := by
    intro Z _ a f e
    let : Finite (CellAt X n) := finite n
    let b := a (space (lower p n)).point
    have fb (i) : f i (space (atDisk p i)).point = b := e i (space (atRim p i)).point
    obtain ⟨g,ga,gf⟩ := (cover X n).glue (atTips (lower p n) a)
      (fun i => atTips (atDisk p i) (f i)) (fun i z => e i (tip (atRim p i) z))
    obtain ⟨k,ka,kf⟩ := (totalCover p n).glue (atLines (lower p n) a)
      (fun i => atLines (atDisk p i) (f i))
      (fun i z => ContinuousMap.ext fun t => e i (line (atRim p i) t z))
    let l : C(I × preim p (nextSk X n),Z) := k.uncurry.comp ⟨Prod.swap,continuous_swap⟩
    have h0 (y : preim p (nextSk X n)) : l (0,y) = g (y.val.1) := by
      rcases (totalCover p n).hit y with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · exact (DFunLike.congr_fun (ka x) 0).trans ((congrArg a
          (coneCylinder_zero (plusMap (lower p n)) (.inl x))).trans (ga x.val.1).symm)
      · exact (DFunLike.congr_fun (kf i x) 0).trans ((congrArg (f i)
          (coneCylinder_zero (plusMap (atDisk p i)) (.inl x))).trans (gf i x.val.1).symm)
    have h1 (y : preim p (nextSk X n)) : l (1,y) = b := by
      rcases (totalCover p n).hit y with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · exact (DFunLike.congr_fun (ka x) 1).trans (congrArg a
          (coneCylinder_one (plusMap (lower p n)) (.inl x)))
      · exact (DFunLike.congr_fun (kf i x) 1).trans ((congrArg (f i)
          (coneCylinder_one (plusMap (atDisk p i)) (.inl x))).trans (fb i))
    let m := (out (upper p n) b g l h0 h1).hom
    refine ⟨m,?_,fun i => ?_⟩
    · exact gen (lower p n) (P := fun z => m ((advance p (-↑n)).map z) = a z)
        rfl ga (fun t x => DFunLike.congr_fun (ka x) t)
    · exact gen (atDisk p i) (P := fun z => m ((newMap p i).map z) = f i z)
        (fb i).symm (gf i) (fun t x => DFunLike.congr_fun (kf i x) t)

include P in
theorem splitting (L : Cancellation O) (hp : Fibration p) (l : ℕ) (b : ℤ) (n : ℕ) :
    Nonempty ((diagram O L p l).E (-↑n) (-↑n-b) ≃+ (∀ i, diskCh O p l b n i)) := by
  let : Finite (CellAt X n) := finite n
  let : Fintype (CellAt X n) := Fintype.ofFinite _
  exact relativeSplitting O P L (attachment p n)
    (fun i => (existsCollar _ (ThomLocalComparison.pullFib hp (chart n i))).some) _ _
end Skeleton

namespace Attachment
open FibreSectionModel.Layer (lat_ind lat interchange)
variable {B : ι → DiskModel.Pointed.{u}} {v : ∀ i, Maps (B i) (A i)} {w : Maps D E}
  (H : Attachment v w)

def suspend : Attachment (fun i => up (v i)) (up w) where
  face i := up (H.face i)
  cell i := up (H.cell i)
  comm i := by
    have h : comp (H.cell i) (v i) = comp w (H.face i) := extMap (H.comm i)
    have e := congrArg up h
    rw [upComp,upComp] at e
    exact fun z => congrArg (fun f => f.map z) e
  cover := by
    refine lat_ind E (fun x => .inl ⟨_,((up w).based x).symm⟩) ?_
    intro t z
    rcases H.cover z with ⟨x,rfl⟩|⟨i,x,rfl⟩
    · exact .inl ⟨D.latitude (t,x),(up_lat w _ _).symm⟩
    · exact .inr ⟨i,(A i).latitude (t,x),(up_lat _ _ _).symm⟩
  extend := by
    intro Z _ a f e
    let b := a (DiskModel.base D.suspend)
    have fb (i) : f i (DiskModel.base (A i).suspend) = b :=
      (congrArg (f i) ((up (v i)).based _).symm).trans
        ((e i (DiskModel.base (B i).suspend)).trans (congrArg a ((up (H.face i)).based _)))
    let k (U : DiskModel.Pointed.{u}) (r : C(U.suspend.total,Z)) :=
      ((r.comp U.latitude).comp (⟨Prod.swap,continuous_swap⟩ : C(U.total × I,I × U.total))).curry
    obtain ⟨g,hg,eg⟩ := H.extend (k D a) (fun i => k (A i) (f i)) (by
      intro i z
      apply ContinuousMap.ext
      intro t
      exact (congrArg (f i) (up_lat (v i) t z).symm).trans
        ((e i _).trans (congrArg a (up_lat _ _ _))))
    have he (t : I) (h : t = 0 ∨ t = 1) (z : E.total) : g z t = b := by
      rcases H.cover z with ⟨x,rfl⟩|⟨i,x,rfl⟩
      · refine (DFunLike.congr_fun (hg x) t).trans ?_
        rcases h with rfl|rfl
        · exact congrArg a (lat0 x)
        · exact congrArg a (lat1 x)
      · refine (DFunLike.congr_fun (eg i x) t).trans ?_
        rcases h with rfl|rfl
        · exact (congrArg (f i) (lat0 x)).trans (fb i)
        · exact (congrArg (f i) (lat1 x)).trans (fb i)
    have ha (t : I) : g (DiskModel.base E) t = b :=
      (congrArg (fun z => g z t) (w.based _).symm).trans
        ((DFunLike.congr_fun (hg _) t).trans (congrArg a (axis D _ _)))
    let r : C(I × E.total,Z) := g.uncurry.comp ⟨Prod.swap,continuous_swap⟩
    let j : C(E.suspend.total,Z) :=
      ⟨Quot.lift (Sum.elim (fun _ => b) r) (by
        intro _ _ h
        cases h with
        | left z => exact he 0 (.inl rfl) z
        | right z => exact he 1 (.inr rfl) z
        | axis t x => exact ha t), continuous_quot_lift _
          (continuous_sumElim.mpr ⟨continuous_const,r.continuous⟩)⟩
    refine ⟨j,lat_ind D ?_ ?_,fun i => lat_ind (A i) ?_ ?_⟩
    · exact fun x => congrArg j ((up w).based x)
    · exact fun t z => (congrArg j (up_lat _ _ _)).trans (DFunLike.congr_fun (hg z) t)
    · exact fun x => (congrArg j ((up _).based x)).trans (fb _).symm
    · exact fun t z => (congrArg j (up_lat _ _ _)).trans (DFunLike.congr_fun (eg _ z) t)

lemma collarUp (c : Collar w) : Nonempty (Collar (up w)) := by
  obtain ⟨a,_,ai,ac,_⟩ := interchange w (up w) (up_lat w)
  let f : C(I × I × E.total,(cone (up w)).total) :=
    ⟨fun z => a.map ((cone w).latitude (z.2.1,c.move (z.1,z.2.2))),a.map.continuous.comp
      ((cone w).latitude.continuous.comp (continuous_snd.fst.prodMk
        (c.move.continuous.comp (continuous_fst.prodMk continuous_snd.snd))))⟩
  let K := liftLat E (cone (up w)) f (by
    rintro t s z (rfl|rfl)
    · exact (congrArg a.map (lat0 _)).trans (a.based _)
    · exact (congrArg a.map (lat1 _)).trans (a.based _))
    (fun t s x => (congrArg (fun z => a.map ((cone w).latitude (s,z))) (c.pointed t)).trans
      ((congrArg a.map (axis _ _ _)).trans (a.based x)))
  refine ⟨⟨K,lat_ind E (fun _ => rfl) ?_,fun t => lat_ind D ?_ ?_,fun _ => rfl⟩⟩
  · exact fun s z => (congrArg (fun y => a.map ((cone w).latitude (s,y))) (c.start z)).trans (ai s z)
  · exact fun x => (congrArg (fun y => K (t,y)) ((up w).based x)).trans (cAxis _ _ _).symm
  · intro s z
    exact (congrArg (fun y => K (t,y)) (up_lat w s z)).trans
      ((congrArg (fun y => a.map ((cone w).latitude (s,y))) (c.rim t z)).trans (ac s t z))

def Collared (v : ∀ i, Maps (B i) (A i)) (w : Maps D E) (f : ∀ i, Maps (B i) D)
    (g : ∀ i, Maps (A i) E) : Prop :=
  ∃ K : Attachment v w, (∀ i, K.face i = f i) ∧ K.cell = g ∧ ∀ i, Nonempty (Collar (v i))

lemma stages (C : ∀ i, Collar (v i)) (m : ℕ) :
    Collared (fun i => O.liftMap (v i) m) (O.liftMap w m)
      (fun i => O.liftMap (H.face i) m) (fun i => O.liftMap (H.cell i) m) := by
  induction m with
  | zero =>
    simp only [O.start]
    exact ⟨H,fun _ => rfl,rfl,fun i => ⟨C i⟩⟩
  | succ m ih =>
    obtain ⟨K,e,g,h⟩ := ih
    simp only [step_eq]
    exact ⟨K.suspend,fun i => congrArg up (e i),funext fun i => congrArg up (congrFun g i),
      fun i => collarUp (h i).some⟩
end Attachment

namespace Attachment
open FibreThomTower
variable {J : Type u} [Fintype J] {A B : J → DiskModel.Pointed.{u}}
  {v : ∀ i, Maps (B i) (A i)} {w : Maps D E} (H : Attachment v w)

omit [Fintype J] in
lemma boundaryDisk (i : J) :
    comp (boundary w) (H.diskMap i) = comp (up (H.face i)) (boundary (v i)) := by
  apply extMap
  refine cone_ind (v i) ?_ ?_
  · exact fun _ => ((up (H.face i)).based _).symm
  · exact fun t z => (up_lat (H.face i) t z).symm

variable (L : Cancellation O)
set_option backward.isDefEq.respectTransparency false in
lemma naturalAlign (f : Maps D E) (a b c d : ℕ) (h : Step a b c d)
    (z : ab O (src a) (stage D b).suspend) :
    FibreThomTower.align O L E a b c d h (Bouquet.act O (src a) (up (O.liftMap f b)) z) =
      induced O f c d (FibreThomTower.align O L D a b c d h z) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [FibreThomTower.align,dite_eq_left]
    exact natural O L (src c) (O.liftMap f b) z
  · simp only [FibreThomTower.align,dite_eq_right (show a ≠ a+1 by omega)]
    unfold induced
    rw [step_eq O f b]
    rfl

/-- Evaluation after the quotient is given by a collapse which is literally
constant off the chosen cell, and runs the collar on that cell. -/
def Projects (v : ∀ i, Maps (B i) (A i)) (w : Maps D E) (cell : ∀ i, Maps (A i) E)
    (T : DiskModel.Pointed.{u}) (e : ab O T (cone w) ≃+ (∀ i, ab O T (cone (v i)))) : Prop :=
  ∀ i, ∃ (R : Maps E (cone (v i))) (C : Collar (v i)),
    (∀ z, R.map (w.map z) = DiskModel.base _) ∧
    (∀ z, R.map ((cell i).map z) = C.move (1,z)) ∧
    (∀ j, j ≠ i → ∀ z, R.map ((cell j).map z) = DiskModel.base _) ∧
    ∀ x, e (Bouquet.act O T (incl w) x) i = Bouquet.act O T R x

include P L in
lemma splitAt [DecidableEq J] (T : DiskModel.Pointed.{u}) (C : ∀ i, Collar (v i)) :
    ∃ e : ab O T (cone w) ≃+ (∀ i, ab O T (cone (v i))),
      Projects O v w H.cell T e ∧
      ∀ i z, e.symm (Pi.single i z) = Bouquet.act O T (H.diskMap i) z := by
  let M := canonical (fun i => cone (v i))
  obtain ⟨F,G,hF,hG,kG,l,r⟩ := H.assembled C M
  let d : ab O T (wedge (fun i => cone (v i))) ≃+ ab O T (cone w) :=
    { toFun := Bouquet.act O T F
      invFun := Bouquet.act O T G
      map_add' := map_add _
      left_inv := fun x => (post_comp O T G F x).trans ((post_track O T l x).trans
        (post_ident O T x))
      right_inv := fun x => (post_comp O T F G x).trans ((post_track O T r x).trans
        (post_ident O T x)) }
  refine ⟨d.symm.trans (M.splitting O P L T),?_,fun i z => ?_⟩
  · intro i
    let R := comp (M.proj i) (comp G (incl w))
    refine ⟨R,C i,?_,?_,?_,?_⟩
    · intro z
      exact (congrArg (M.proj i).map ((congrArg G.map (cBot w z).symm).trans (hG 0 z))).trans
        ((M.proj i).based _)
    · intro z
      refine (congrArg (M.proj i).map (kG i z)).trans ?_
      exact congrArg (fun a => a.map ((C i).move (1,z))) (M.projExists i).choose_spec.1
    · intro j hj z
      refine (congrArg (M.proj i).map (kG j z)).trans ?_
      exact congrArg (fun a => a.map ((C j).move (1,z))) ((M.projExists i).choose_spec.2 j hj)
    · intro x
      exact (congrArg (Bouquet.act O T (M.proj i)) (post_comp O T G (incl w) x)).trans
        (post_comp O T (M.proj i) (comp G (incl w)) x)
  change d ((M.splitting O P L T).symm (Pi.single i z)) = _
  rw [Bouquet.splitting_single]
  refine (post_comp O T F (M.inc i) z).trans ?_
  exact congrArg (fun f => Bouquet.act O T f z)
    (show comp F (M.inc i) = H.diskMap i from extMap (hF i))
end Attachment

namespace Attachment
open FibreThomTower
variable {J : Type u} [Fintype J] {A B : J → DiskModel.Pointed.{u}}
  {v : ∀ i, Maps (B i) (A i)} {w : Maps D E} (H : Attachment v w)
  (L : Cancellation O)

def projectsAt (a b : ℕ) (e : layer O w a b ≃+ (∀ i, layer O (v i) a b)) : Prop :=
  Projects O (fun i => O.liftMap (v i) b) (O.liftMap w b)
    (fun i => O.liftMap (H.cell i) b) (src a) e

set_option backward.isDefEq.respectTransparency false in
include P in
theorem connectingSplit [DecidableEq J] (C : ∀ i, Collar (v i)) (a b c d : ℕ) (h : Step a b c d) :
    ∃ e : layer O w a b ≃+ (∀ i, layer O (v i) a b),
      Projects O (fun i => O.liftMap (v i) b) (O.liftMap w b)
        (fun i => O.liftMap (H.cell i) b) (src a) e ∧
      ∀ i z, connecting O L w a b c d h (e.symm (Pi.single i z)) =
        induced O (H.face i) c d (connecting O L (v i) a b c d h z) := by
  obtain ⟨K,hk,g,k⟩ := H.stages O C b
  obtain ⟨e,pr,he⟩ := K.splitAt O P L (src a) (fun i => (k i).some)
  rw [g] at pr
  refine ⟨e,pr,fun i z => ?_⟩
  refine (congrArg (connecting O L w a b c d h) (he i z)).trans ?_
  simp only [FibreThomTower.connecting,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  apply Eq.trans _ (naturalAlign O L (H.face i) a b c d h _)
  apply congrArg (FibreThomTower.align O L D a b c d h)
  unfold Bouquet.act
  refine (post_comp O (src a) _ _ z).trans (Eq.trans ?_ (post_comp O (src a) _ _ z).symm)
  rw [K.boundaryDisk,hk]
end Attachment

namespace Skeleton
open FibreThomTower DiskCollar
set_option maxHeartbeats 800000
variable (L : Cancellation O) {X Y : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
  (p : C(Y,X)) (l : ℕ) (b : ℤ)


def diskBoundary (n : ℕ) (i : CellAt X n) :
    diskCh O p l b n i →+ (diagram O L p l).D (-↑n+1) ((-↑n-b) + 1) :=
  (induced O (faceMap p i) (pos l ((-↑n-b)+1)) (neg l ((-↑n-b)+1))).comp
    (connecting O L (edgeMap (onDisk p i)) _ _ _ _ (shifts l (-↑n-b)))

def projected (n : ℕ)
    (e : (diagram O L p l).E (-↑n) (-↑n-b) ≃+ (∀ i, diskCh O p l b n i)) : Prop :=
  let degree : ℤ := -(n : ℤ) - b
  (attachment p n).projectsAt O (pos l degree) (neg l degree) e

include P in
theorem splitWithBoundary (hp : Fibration p) (n : ℕ) :
    ∃ e : (diagram O L p l).E (-↑n) (-↑n-b) ≃+ (∀ i, diskCh O p l b n i),
      projected O L p l b n e ∧
      ∀ i z, (diagram O L p l).k (-↑n) (-↑n-b) (e.symm (Pi.single i z)) =
        diskBoundary O L p l b n i z := by
  let : Finite (CellAt X n) := finite n
  let : Fintype (CellAt X n) := Fintype.ofFinite _
  exact (attachment p n).connectingSplit O P L (fun i =>
    (existsCollar _ (ThomLocalComparison.pullFib hp (chart n i))).some) _ _ _ _
    (shifts l (-↑n-b))

def nextQuotient (T : Diagram.{u}) (r i s j : ℤ) (hr : r+1=s) (hi : i+1=j) :
    T.D (r+1) (i+1) →+ T.E s j := by
  subst s j
  exact T.j (r+1) (i+1)

lemma presentation {C : TOP05.Couples.Couple.{u}} (T : Diagram.{u}) {R : TOP05.Couples.Target C}
    (h : T.Presents C R) :
    ∃ e : ∀ p q, C.E p q ≃+ T.E p q,
      ∀ r i s j hr hi x, e s j (dOne C r i s j hr hi x) =
        nextQuotient T r i s j hr hi (T.k r i (e r i x)) := by
  obtain ⟨d,e,_,_,hj,hk,_⟩ := h
  refine ⟨e,?_⟩
  intro r i s j hr hi x
  subst s j
  exact (hj _ _ _).trans (congrArg (T.j _ _) (hk r i x))

def faceQuotient (n : ℕ) (j : CellAt X (n+1)) :
    diskCh O p l b (n+1) j →+ (diagram O L p l).E (-↑n) (-↑n-b) :=
  (nextQuotient (diagram O L p l) (-↑(n+1 : ℕ)) (-↑(n+1 : ℕ)-b) (-↑n) (-↑n-b)
    (by omega) (by omega)).comp (diskBoundary O L p l b (n+1) j)

abbrev Reading (n : ℕ) :=
  (diagram O L p l).E (-↑n) (-↑n-b) ≃+ (∀ i, diskCh O p l b n i)

def compatible (e : ∀ n, Reading O L p l b n) : Prop :=
  ∀ (n : ℕ), projected O L p l b n (e n) ∧ ∀ (i : CellAt X n) (z : diskCh O p l b n i), (diagram O L p l).k (-↑n) (-↑n-b) ((e n).symm (Pi.single i z)) =
    diskBoundary O L p l b n i z

include P in
lemma readings (hp : Fibration p) :
    ∃ e, compatible O L p l b e := by
  choose e he using splitWithBoundary O P L p l b hp
  exact ⟨e,he⟩

theorem differential (R : ThomTower O L p l) (e : ∀ n, Reading O L p l b n)
    (h : compatible O L p l b e) :
    ∃ d : ∀ n, chIndex R.couple b n ≃+ (∀ i, diskCh O p l b n i),
      ∀ n j z, d n (chFirst R.couple b n ((d (n+1)).symm (Pi.single j z))) =
        e n (faceQuotient O L p l b n j z) := by
  obtain ⟨g,hg⟩ := presentation _ R.presents
  let d := fun (n : ℕ) => (g (-↑n) (-↑n-b)).trans (e n)
  refine ⟨d,?_⟩
  intro n j z
  let x := (e (n+1)).symm (Pi.single j z)
  let r : ℤ := -↑(n+1 : ℕ)
  let i := (-↑(n+1 : ℕ)-b)
  have hr : r+1 = -↑n := by unfold r; omega
  have hi : i+1 = (-↑n-b) := by unfold i; omega
  have a := hg r i _ _ hr hi ((g r i).symm x)
  rw [AddEquiv.apply_symm_apply] at a
  exact congrArg (e n) (a.trans (congrArg
    (nextQuotient (diagram O L p l) r i _ _ hr hi) ((h _).2 j z)))

variable (N : Coordinates (thomAt O p l b))

def localFrame (x : X) : thomAt O p l b x ≃+ N.constant :=
  (N.atSite x).trans (N.frame x)

omit [CWStructure X] [Finite (Σ n, Cell X n)] in
lemma frameTransport (h : thomTransport O p l b N) {x y : X} (γ : Path x y)
    (f : Square (atPoint p x) (atPoint p y)) (hf : Along p γ f) (z : thomAt O p l b x) :
    localFrame O p l b N y (induced O (ptMap f.map) _ _ z) = localFrame O p l b N x z := by
  exact (congrArg (N.frame y) (h γ f hf z).symm).trans (N.parallel γ _)

abbrev shiftsToSites :=
  ∀ n (i : CellAt X n), diskCh O p l b n i ≃+ thomAt O p l b (point n i)

omit [Finite (Σ n, Cell X n)] in
lemma shiftsExist (hp : Fibration p) (L : Cancellation O) : Nonempty (shiftsToSites O p l b) :=
  ⟨fun n i => (diskThomShift O L p hp l b n i).some⟩

def readSite (s : shiftsToSites O p l b) (n : ℕ) (i : CellAt X n) :=
  (s n i).trans (localFrame O p l b N (point n i))

def readAll (s : shiftsToSites O p l b) (n : ℕ) :
    (∀ i, diskCh O p l b n i) ≃+ (CellAt X n → N.constant) :=
  AddEquiv.piCongrRight (readSite O p l b N s n)

omit [Finite (Σ n, Cell X n)] in
lemma readSingle (s : shiftsToSites O p l b) (n : ℕ) (j : CellAt X n) (z : N.constant) :
    (readAll O p l b N s n).symm (Pi.single j z) =
      Pi.single j ((readSite O p l b N s n j).symm z) := by
  funext i
  change (readSite O p l b N s n i).symm ((Pi.single j z : CellAt X n → N.constant) i) = _
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

/-- The remaining component map in disk coordinates, before the local degree computation. -/
def component (e : ∀ n, Reading O L p l b n) (s : shiftsToSites O p l b)
    (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) (z : N.constant) : N.constant :=
  readSite O p l b N s n i
    (e n (faceQuotient O L p l b n j ((readSite O p l b N s (n+1) j).symm z)) i)

theorem actualEntries (R : ThomTower O L p l) (e : ∀ n, Reading O L p l b n)
    (h : compatible O L p l b e) (s : shiftsToSites O p l b) :
    ∃ d : ∀ n, chIndex R.couple b n ≃+ (CellAt X n → N.constant),
      ∀ n i j z, d n (chFirst R.couple b n ((d (n+1)).symm (Pi.single j z))) i =
        component O L p l b N e s n i j z := by
  obtain ⟨d,hd⟩ := differential O L p l b R e h
  refine ⟨fun n => (d n).trans (readAll O p l b N s n),?_⟩
  intro n i j z
  change readAll O p l b N s n (d n (chFirst R.couple b n
    ((d (n+1)).symm ((readAll O p l b N s (n+1)).symm (Pi.single j z))))) i = _
  rw [readSingle, hd]
  rfl

include P in
theorem layerCoordinates (R : ThomTower O L p l) (hp : Fibration p) :
    ∃ (e : ∀ n, Reading O L p l b n) (s : shiftsToSites O p l b)
      (d : ∀ n, chIndex R.couple b n ≃+ (CellAt X n → N.constant)),
      compatible O L p l b e ∧
      ∀ n i j z, d n (chFirst R.couple b n ((d (n+1)).symm (Pi.single j z))) i =
        component O L p l b N e s n i j z := by
  obtain ⟨e,h⟩ := readings O P L p l b hp
  obtain ⟨s⟩ := shiftsExist O p l b hp L
  obtain ⟨d,k⟩ := actualEntries O L p l b N R e h s
  exact ⟨e,s,d,h,k⟩
end Skeleton
end IndexGeometry.TOP08.CellPages.ThomIncidence

open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence.Skeleton
open ThomFamily FibreEvaluationSpec FibreStableCone SectionDegree DiskModel FibreThomTower
open JointTopology.Homotopy.HAttachBoundary
universe u
variable {X Y : TopCat.{u}} [CWStructure X] {n r : ℕ} (p : C(Y,X))
  (j : CellAt X (n+1))

def sphereCoord (m : ℕ) : C(CellPages.rim.{u} m,Sphere m) :=
  ⟨fun z => ⟨z.val.down.val,by simpa using (rim_iff m z.val).mp z.property⟩,
    (continuous_uliftDown.comp continuous_subtype_val).subtype_val.subtype_mk _⟩

def asRim {m : ℕ} (x : Sphere m) : CellPages.rim.{u} m :=
  ⟨ULift.up (boundaryInclusion m x),x,rfl⟩

def moveBase (N : Normalization j.val r) : C(I × CellPages.rim.{u} (n+1),prev X (n+1)) :=
  ⟨fun z => ⟨N.G (sphereCoord _ z.2,z.1),(prev_eq (X := X) (n := n+1)).symm.subset (N.stays _)⟩,
    (N.G.continuous.comp (((sphereCoord _).continuous.comp continuous_snd).prodMk
      continuous_fst)).subtype_mk _⟩

def normalized (N : Normalization j.val r) : C(CellPages.rim.{u} (n+1),prev X (n+1)) :=
  ⟨fun z => moveBase j N (1,z),(moveBase j N).continuous.comp
    (continuous_const.prodMk continuous_id)⟩

def follows (N : Normalization j.val r) (s : Square (atRim p j) (lower p (n+1))) : Prop :=
  ∃ L : C(I × preim (onDisk p j) (CellPages.rim (n+1)),Y),
    (∀ z, L (0,z) = z.val.2.val.2) ∧
    (∀ t z, p (L (t,z)) = N.G (sphereCoord _ z.val.1,t)) ∧
    ∀ z, L (1,z) = (s.total z).val.2

lemma deformFace (hp : Fibration p) (N : Normalization j.val r) :
    ∃ s : Square (atRim p j) (lower p (n+1)), s.base = normalized j N ∧ follows p j N s ∧
      Track (faceMap p j) (ptMap s.map) := by
  let h := moveBase j N
  have h0 (z) : h (0,z) = (face p j).base z := Subtype.ext (N.start (sphereCoord _ z))
  let k : C(I × preim (onDisk p j) (CellPages.rim (n+1)),X) :=
    ⟨fun z => (h (z.1,z.2.val.1)).val,continuous_subtype_val.comp
      (h.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst))⟩
  let f : C(preim (onDisk p j) (CellPages.rim (n+1)),Y) :=
    ⟨fun z => z.val.2.val.2,continuous_subtype_val.snd.subtype_val.snd⟩
  obtain ⟨L,a,b⟩ := hp (pullTotal (onDisk p j)
    (show C(TopCat.of (CellPages.rim (n+1)),disk (n+1)) from
      ⟨Subtype.val,continuous_subtype_val⟩)) k f (fun z =>
        ((face p j).total z).property.symm.trans (congrArg Subtype.val (h0 _).symm))
  let K : C(I × preim (onDisk p j) (CellPages.rim (n+1)),preim p (prev X (n+1))) :=
    ⟨fun z => ⟨(h (z.1,z.2.val.1),L z),(b _ _).symm⟩,
      ((h.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
        L.continuous).subtype_mk _⟩
  let s : Square (atRim p j) (lower p (n+1)) :=
    ⟨⟨fun z => K (1,z),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      normalized j N,fun _ => rfl⟩
  let ht : (face p j).total.Homotopy s.total :=
    ⟨K,fun z => Subtype.ext (Prod.ext (h0 _) (a z)),fun _ => rfl⟩
  let hb : (face p j).base.Homotopy s.base := ⟨h,h0,fun _ => rfl⟩
  obtain ⟨R⟩ := ThomFamilies.homotopy (face p j) s ht hb (fun _ _ => rfl)
  exact ⟨s,rfl,⟨L,a,b,fun _ => rfl⟩,R.toHomotopy.toContinuousMap,R.map_zero_left,R.map_one_left,
    fun _ _ => rfl,fun t _ => R.prop t _ rfl,fun _ _ h => h.elim⟩

open JointTopology.Homotopy.HLayer (spoke origin)
variable (N : Normalization j.val r) (i : Fin r)

def targetCell : CellAt X n := ⟨N.c i,fun h => h.elim⟩
def foot := boundaryInclusion (n+1) (N.D.param i (origin n))
def leg : Path (point _ j) (characteristic X _ j.val (foot j N i)) :=
  spoke _ j.val (foot j N i)

variable (s : Square (atRim p j) (lower p (n+1)))
  (v : Square (atPoint p (point _ j)) (atPoint p (characteristic X _ j.val (foot j N i))))

def atFoot : C(fibre p (point _ j),preim (onDisk p j) (CellPages.rim (n+1))) :=
  ⟨fun y => ⟨(asRim (N.D.param i (origin n)),⟨(ULift.up (foot j N i),(v.total y).val),
    (v.total y).property.symm⟩),rfl⟩,
    (continuous_const.prodMk ((continuous_const.prodMk
      v.total.continuous.subtype_val).subtype_mk _)).subtype_mk _⟩

theorem alongRoute (h : follows p j N s) (hv : Along p (leg j N i) v) :
    ∃ w : Square (atPoint p (point _ j)) (atPoint p (point _ (targetCell j N i))),
      Along p (route N i) w ∧ ∀ y, (w.total y).val = (s.total (atFoot p j N i v y)).val.2 := by
  obtain ⟨L,a,b,c⟩ := h
  obtain ⟨K,d,e,f⟩ := hv
  let F := atFoot p j N i v
  let w : Square (atPoint p (point _ j)) (atPoint p (point _ (targetCell j N i))) :=
    ⟨⟨fun y => ⟨L (1,F y),(b 1 (F y)).trans (N.piece i (origin n))⟩,
      (L.continuous.comp (continuous_const.prodMk F.continuous)).subtype_mk _⟩,.id _,fun _ => rfl⟩
  let α := fun y : fibre p (point _ j) =>
    (show Path y.val (v.total y).val from
      ⟨⟨fun t => K (t,y),K.continuous.comp (continuous_id.prodMk continuous_const)⟩,d y,f y⟩)
  let β := fun y : fibre p (point _ j) =>
    (show Path (v.total y).val (w.total y).val from
      ⟨⟨fun t => L (t,F y),L.continuous.comp (continuous_id.prodMk continuous_const)⟩,a _,rfl⟩)
  let M : C(I × fibre p (point _ j),Y) := ⟨fun z => ((α z.2).trans (β z.2)) z.1,
    (Path.trans_continuous_family α (K.continuous.comp continuous_swap)
      β (L.continuous.comp (continuous_snd.prodMk (F.continuous.comp continuous_fst)))).comp
        continuous_swap⟩
  refine ⟨w,⟨M,fun y => ((α y).trans (β y)).source,?_,fun y => ((α y).trans (β y)).target⟩,
    fun y => c (F y)⟩
  intro t y
  change p (((α y).trans (β y)) t) = (route N i) t
  unfold route
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact e _ _
  · exact b _ (F y)

variable (O : Operations.{u}) (L : Cancellation O) (l : ℕ) (b : ℤ)

def viaFace : diskCh O p l b (n+1) j →+ (diagram O L p l).E (-↑n) (-↑n-b) :=
  let m : ℤ := -↑(n+1 : ℕ)-b
  (nextQuotient (diagram O L p l) (-↑(n+1 : ℕ)) m (-↑n) (-↑n-b)
    (by omega) (by unfold m; omega)).comp
    ((induced O (ptMap s.map) (pos l (m+1)) (neg l (m+1))).comp
      (FibreThomTower.connecting O L (DiskCollar.edgeMap (onDisk p j))
        _ _ _ _ (shifts l m)))

lemma viaFace_eq (h : Track (faceMap p j) (ptMap s.map)) :
    faceQuotient O L p l b n j = viaFace p j s O L l b := by
  let m : ℤ := -↑(n+1 : ℕ)-b
  have e : induced O (faceMap p j) (pos l (m+1)) (neg l (m+1)) =
      induced O (ptMap s.map) (pos l (m+1)) (neg l (m+1)) :=
    AddMonoidHom.ext fun z => post_track O _ (FibreSectionModel.Layer.upTrack O h _) z
  unfold faceQuotient diskBoundary
  rw [e]
  rfl

theorem normalizeBoundary (hp : Fibration p) (N : Normalization j.val r) :
    ∃ s : Square (atRim p j) (lower p (n+1)), s.base = normalized j N ∧
      follows p j N s ∧ faceQuotient O L p l b n j = viaFace p j s O L l b := by
  obtain ⟨s,hs,h,t⟩ := deformFace p j hp N
  exact ⟨s,hs,h,viaFace_eq p j s O L l b t⟩

theorem transportOnPiece (h : follows p j N s) (hv : Along p (leg j N i) v)
    (M : Coordinates (thomAt O p l b)) (hM : thomTransport O p l b M) :
    ∃ w : Square (atPoint p (point _ j)) (atPoint p (point _ (targetCell j N i))),
      (∀ y, (w.total y).val = (s.total (atFoot p j N i v y)).val.2) ∧
      ∀ z : thomAt O p l b (point _ j),
        localFrame O p l b M (point _ (targetCell j N i)) (induced O (ptMap w.map) _ _ z) =
          localFrame O p l b M (point _ j) z := by
  obtain ⟨w,hw,e⟩ := alongRoute p j N i s v h hv
  exact ⟨w,e,frameTransport O p l b M hM (route N i) w hw⟩

open JointTopology.Homotopy.HLayer (radialPoint Fundamental)
def radialHomotopy {k : ℕ} (c : CellAt X k) : (constantChart k c).Homotopy (chart k c) :=
  ⟨⟨fun z => characteristic X k c.val (radialPoint z.2.down z.1),
    (characteristic X k c.val).continuous.comp
      ((continuous_fst.subtype_val.smul (continuous_uliftDown.comp continuous_snd).subtype_val).subtype_mk _)⟩,
    fun x => (spoke k c.val x.down).source,fun x => (spoke k c.val x.down).target⟩

abbrev constantDisk {k : ℕ} (c : CellAt X k) := ThomFamily.pull p (constantChart k c)
def overConstant {k : ℕ} (c : CellAt X k) (x : disk.{u} k) :
    C(fibre p (point _ c),pullTotal p (constantChart k c)) :=
  ⟨fun y => ⟨(x,y.val),y.property.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

theorem radialBoth (hp : Fibration p) {k : ℕ} (c : CellAt X k) :
    ∃ (f : Square (constantDisk p c) (onDisk p c))
      (g : Square (onDisk p c) (constantDisk p c))
      (hf : ∀ z, onDisk p c (f.total z) = constantDisk p c z)
      (hg : ∀ z, constantDisk p c (g.total z) = onDisk p c z),
      Track (comp (relativeMap g.total hg (DiskCollar.bd k)) (relativeMap f.total hf (DiskCollar.bd k)))
        (ident _) ∧
      Track (comp (relativeMap f.total hf (DiskCollar.bd k)) (relativeMap g.total hg (DiskCollar.bd k)))
        (ident _) ∧
      ThomFamilies.Change.Along (radialHomotopy c).symm g ∧
      ∀ x : disk.{u} k, ∃ v, Along p (spoke k c.val x.down) v ∧
        ∀ y, (v.total y).val = (f.total (overConstant p c x y)).val.2 := by
  obtain ⟨f,M,a,u,r,w,_⟩ := ThomFamilies.transport p hp (Y := disk k) (radialHomotopy c)
  obtain ⟨g,hg',h₁,h₂,_⟩ := ThomFamilies.Change.transportInverse hp (Y := disk k)
    (radialHomotopy c) (s := f) ⟨a,M,u,r,w⟩
  have b := hg'.1
  have hf (z) : onDisk p c (f.total z) = constantDisk p c z := by rw [f.comm,a]; rfl
  have hg (z) : constantDisk p c (g.total z) = onDisk p c z := by rw [g.comm,b]; rfl
  refine ⟨f,g,hf,hg,relativeInverse f.total hf _ g.total hg h₁,
    relativeInverse g.total hg _ f.total hf h₂,hg',?_⟩
  intro x
  let a := overConstant p c x
  let v : Square (atPoint p (point _ c)) (atPoint p (chart k c x)) :=
    ⟨⟨fun y => ⟨M (1,a y),(r 1 (a y)).trans ((radialHomotopy c).map_one_left x)⟩,
      (M.continuous.comp (continuous_const.prodMk a.continuous)).subtype_mk _⟩,
      .id _,fun _ => rfl⟩
  exact ⟨v,⟨⟨fun z => M (z.1,a z.2),M.continuous.comp
    (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩,
    fun y => u (a y),fun t y => r t (a y),fun _ => rfl⟩,fun y => w (a y)⟩

theorem radialTrivialization (hp : Fibration p) {k : ℕ} (c : CellAt X k) :
    ∃ (f : Square (constantDisk p c) (onDisk p c))
      (g : Square (onDisk p c) (constantDisk p c))
      (hf : ∀ z, onDisk p c (f.total z) = constantDisk p c z)
      (hg : ∀ z, constantDisk p c (g.total z) = onDisk p c z),
      Track (comp (relativeMap g.total hg (DiskCollar.bd k)) (relativeMap f.total hf (DiskCollar.bd k)))
        (ident _) ∧
      Track (comp (relativeMap f.total hf (DiskCollar.bd k)) (relativeMap g.total hg (DiskCollar.bd k)))
        (ident _) ∧
      ∀ x : disk.{u} k, ∃ v, Along p (spoke k c.val x.down) v ∧
        ∀ y, (v.total y).val = (f.total (overConstant p c x y)).val.2 := by
  obtain ⟨f,g,a,b,l,r,_,h⟩ := radialBoth p hp c
  exact ⟨f,g,a,b,l,r,h⟩

theorem signedDeformation (hp : Fibration p) (η : Ori (n+1)) (θ : Cell X n → Ori n)
    (hη : Fundamental (n+1) η) (hθ : ∀ c, Fundamental n (θ c)) :
    ∃ (r : ℕ) (N : Normalization j.val r) (w : Fin r → ℤ)
      (s : Square (atRim p j) (lower p (n+1))),
      Signs N η θ w ∧ s.base = normalized j N ∧ follows p j N s ∧
      faceQuotient O L p l b n j = viaFace p j s O L l b := by
  obtain ⟨r,N,w,hw,_⟩ := incidence_data j.val η θ hη hθ
  obtain ⟨s,h,k,e⟩ := normalizeBoundary p j O L l b hp N
  exact ⟨r,N,w,s,hw,h,k,e⟩
end IndexGeometry.TOP08.CellPages.ThomIncidence.Skeleton

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.RelativeSingularChains
open JointTopology.Incidence JointTopology.Incidence.Splitting
open JointTopology.Homotopy.HAttachBoundary JointTopology.Homotopy.HLayer
open JointTopology.CellQuotients JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence.Ordinary
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

lemma modify {P : Pair.{u}} {m : ℤ} {x : C P.space m} {z : relativeHomology ℤ ℤ P m}
    (h : Represents P m x z) (r : C P.sub m) (v : C P.space (m+1)) :
    Represents P m (x + inc P m r + (K.obj P.space).d (m+1) m v) z := by
  obtain ⟨a,ha,ea⟩ := h
  let R := ordinary ℤ ℤ P
  refine ⟨a + R.toCycles (m+1) m (proj P _ v),?_,?_⟩
  · have hr : proj P m (inc P m r) = 0 := by
      exact CategoryTheory.congr_fun (congrArg (fun f => f.f m)
        (CategoryTheory.Limits.cokernel.condition (inclusion K P))) r
    rw [map_add,ha,map_add,map_add,hr,add_zero,← ModuleCat.comp_apply,toCycles_i]
    exact congrArg (_ + ·) (CategoryTheory.congr_fun ((projection K P).comm _ m) v)
  · rw [map_add,ea,← ModuleCat.comp_apply,toCycles_comp_homologyπ]
    exact add_zero _

lemma unique {P : Pair.{u}} {m : ℤ} {x : C P.space m} {z y : relativeHomology ℤ ℤ P m}
    (h : Represents P m x z) (g : Represents P m x y) : z = y := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact congrArg _ ((ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((ordinary ℤ ℤ P).iCycles m)) (ha.trans hb.symm))


open P202Specs.CellularChains (pairConnecting pairConnecting_eq referenceDiskPair)
lemma diskBoundary {n : ℕ} {η : Ori (n+1)} (ω : DiskOrientation.{u} (n+1))
    (h : Represents (referenceDiskPair (n+1)) ((n+1 : ℕ) : ℤ)
      (insertChain (raiseChain (n+1) η)) (ω 1))
    (b : C (S.{u} n) n)
    (e : (absC (bigDisk (n+1))).d ((n+1 : ℕ) : ℤ) n (insertChain (raiseChain (n+1) η)) =
      (K.map (JointTopology.Homotopy.HAttachBoundary.rim n)).f n b) :
    ∃ a : (K.obj (S.{u} n)).cycles n, (K.obj (S n)).iCycles n a = b ∧
      homologyMap (K.map (rimIso n).hom) n
        (pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n (ω 1)) =
        (K.obj (S n)).homologyπ n a := by
  let P := referenceDiskPair.{u} (n+1)
  let f := K.map (rimIso.{u} n).hom
  let g := K.map (JointTopology.Homotopy.HAttachBoundary.rim.{u} n)
  have fg : f ≫ g = K.map P.inclusion := by unfold f g; rw [← Functor.map_comp]; rfl
  obtain ⟨a,ha,ea⟩ := boundary_representative _ _ _ _ h
  refine ⟨cyclesMap f n a,?_,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
    have inj : Function.Injective (g.f n) := by
      intro x y he
      obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f n)).mp inferInstance x
      obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f n)).mp inferInstance y
      have eq : x = y := by
        apply (exactAt P n).1
        unfold JointTopology.Incidence.Splitting.inc
        rw [← fg]
        exact he
      rw [eq]
    apply inj
    change (f ≫ g).f n _ = _
    rw [fg]
    exact ha.symm.trans e
  · rw [pairConnecting_eq _ _ _ _ (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)]
    change homologyMap f n ((pairExact P).δ ((n+1 : ℕ) : ℤ) n (by simp) (ω 1)) = _
    rw [ea]
    exact CategoryTheory.congr_fun (homologyπ_naturality f (n : ℤ)) a

variable {X : TopCat.{u}} [CWStructure X] {n r : ℕ} (j : CellAt X (n+1))
  (N : Normalization j.val r)

def normalizedPair : restPair.{u} N.D ⟶ JointTopology.CellQuotients.layer (emptyPair X) n :=
  ⟨TopCat.ofHom ⟨fun x => ⟨N.G (x.down,1),Or.inr (N.stays _)⟩,
    (N.G.continuous.comp (continuous_uliftDown.prodMk continuous_const)).subtype_mk _⟩,
    fun _ h => Or.inr (N.rest _ h)⟩

def onSphere : S.{u} n ⟶ (JointTopology.CellQuotients.layer (emptyPair X) n).space :=
  (rimIso n).inv ≫ PairMap.restrict (diskMap (emptyPair X) (n+1) j) ≫
    JointTopology.CellChains.lower (emptyPair X) (n+1)

lemma deform : Nonempty (TopCat.Homotopy (onSphere j) (normalizedPair j N).map) := by
  exact ⟨⟨⟨fun x => ⟨N.G (x.2.down,x.1),Or.inr (N.stays _)⟩,
    (N.G.continuous.comp ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩,
    fun x => Subtype.ext (N.start x.down),fun _ => rfl⟩⟩

def idx (i : Fin r) : CellAt X n := ⟨N.c i,fun h => h.elim⟩

lemma includeDisk (i : Fin r) : Set.MapsTo (enter.{u} N.D i)
    (referenceDiskPair n).subspace (restPair N.D).subspace := by
  intro x h
  exact N.D.bd i x.down h

def inclusionDisk (i : Fin r) : referenceDiskPair n ⟶ restPair.{u} N.D :=
  ⟨enter (P := spherePair n) N.D i,includeDisk j N i⟩

lemma signedProjection (η : Ori n) (ω : DiskOrientation.{u} n)
    (h : Represents (referenceDiskPair n) n (insertChain (raiseChain n η)) (ω 1))
    (w : Fin r → ℤ) (a : (K.obj (S.{u} n)).cycles n)
    (y : C (restPair.{u} N.D).sub n) (v : C (S.{u} n) ((n:ℤ)+1))
    (e : (K.obj (S n)).iCycles n a =
      (∑ i, w i • (K.map (enter N.D i)).f n (insertChain (raiseChain n η))) +
        (show C (S.{u} n) n from inc (restPair N.D) n y) + (K.obj (S n)).d ((n:ℤ)+1) n v) :
    homologyMap (projection K (JointTopology.CellQuotients.layer (emptyPair X) n)) n
      (homologyMap (K.map (normalizedPair j N).map) n ((K.obj (S n)).homologyπ n a)) =
        ∑ i, w i • DeckSpec.diskClass (emptyPair X) n (idx j N i) ω := by
  let P := restPair.{u} N.D
  let Q := JointTopology.CellQuotients.layer (emptyPair X) n
  let f := normalizedPair j N
  let z := fun i => (H n).map (inclusionDisk j N i) (ω 1)
  have hz : Represents P n ((K.obj (S n)).iCycles n a) (∑ i, w i • z i) := by
    rw [e]
    exact modify (weighted w _ z (fun i => h.push (inclusionDisk j N i))) y v
  have k := hz.push f
  have eq (i : Fin r) : inclusionDisk j N i ≫ f = diskMap (emptyPair X) n (idx j N i) := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    ext x
    exact Subtype.ext (N.piece i x.down)
  have u : (H n).map f (∑ i, w i • z i) =
      ∑ i, w i • DeckSpec.diskClass (emptyPair X) n (idx j N i) ω := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    unfold z
    rw [← ModuleCat.comp_apply,← Functor.map_comp,eq]
    rfl
  refine Eq.trans ?_ u
  apply unique _ k
  let g := K.map f.map
  let π := projection K Q
  refine ⟨cyclesMap π n (cyclesMap g n a),?_,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (cyclesMap g _),cyclesMap_i,ModuleCat.comp_apply]
    rfl
  · exact (CategoryTheory.congr_fun (homologyπ_naturality π (n : ℤ)) (cyclesMap g n a)).symm.trans
      (congrArg (homologyMap π n) (CategoryTheory.congr_fun (homologyπ_naturality g (n : ℤ)) a).symm)

lemma cellBoundary (ω : DiskOrientation.{u} (n+1)) :
    ((CCell (emptyPair X)).d (n+1) n).hom (DeckSpec.diskClass (emptyPair X) (n+1) j ω) =
    homologyMap (projection K (JointTopology.CellQuotients.layer (emptyPair X) n)) n
      (homologyMap (K.map (onSphere j)) n
        (homologyMap (K.map (rimIso n).hom) n
          (pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n (ω 1)))) := by
  let f := diskMap (emptyPair X) (n+1) j
  let g := JointTopology.CellChains.lower (emptyPair X) (n+1)
  let P := referenceDiskPair.{u} (n+1)
  let Q := JointTopology.CellQuotients.layer (emptyPair X) (n+1)
  let π := projection K (JointTopology.CellQuotients.layer (emptyPair X) n)
  have e := P202.Homology.pairConnecting_natural ℤ ℤ f n
  have a : (rimIso n).hom ≫ onSphere j = PairMap.restrict f ≫ g := by
    unfold onSphere; rw [Iso.hom_inv_id_assoc]
  have b : homologyMap (K.map (rimIso n).hom) n ≫ homologyMap (K.map (onSphere j)) n =
      homologyMap (K.map (PairMap.restrict f)) n ≫ homologyMap (K.map g) n := by
    rw [← homologyMap_comp,← Functor.map_comp,a,Functor.map_comp,homologyMap_comp]
  have c := congrArg (fun l => l ≫ homologyMap (K.map g) n ≫ homologyMap π n) e.symm
  simp only [Category.assoc] at c
  rw [← Category.assoc (homologyMap (K.map (PairMap.restrict f)) n),← b,Category.assoc] at c
  change (JointTopology.CellChains.complex (emptyPair X) ℤ ℤ).d (n+1) n _ = _
  simp only [JointTopology.CellChains.complex,ChainComplex.of_d]
  exact CategoryTheory.congr_fun c (ω 1)

def Matches {m : ℕ} (η : Ori m) (ω : DiskOrientation.{u} m) : Prop :=
  Fundamental m η ∧ Represents (referenceDiskPair m) m (insertChain (raiseChain m η)) (ω 1)

lemma signedBoundary (ω : ∀ n, DiskOrientation.{u} n)
    (η : ∀ n, Ori n) (h : ∀ n, Matches (η n) (ω n))
    (w : Fin r → ℤ) (hw : Signs N (η (n+1)) (fun _ => η n) w) :
    ((CCell (emptyPair X)).d (n+1) n).hom (DeckSpec.diskClass (emptyPair X) (n+1) j (ω (n+1))) =
      ∑ i, w i • DeckSpec.diskClass (emptyPair X) n (idx j N i) (ω n) := by
  obtain ⟨_,b,y,v,he,eq⟩ := hw
  obtain ⟨a,ha,ea⟩ := diskBoundary _ (h (n+1)).2 b he
  obtain ⟨H⟩ := deform j N
  have u := (P202.PrismHomotopy.ordinaryPrism ℤ ℤ H).homologyMap_eq (n : ℤ)
  rw [cellBoundary,ea,← u]
  exact signedProjection j N _ _ (h n).2 w a y v (ha.trans eq)

lemma matchingOrientation (n : ℕ) (ω : DiskOrientation.{u} n) : ∃ η, Matches η ω := by
  obtain ⟨η,hη⟩ := JointTopology.Homotopy.HLayer.generators n
  obtain ⟨z,e,hz,he⟩ := raised_primitive.{u} n η hη
  obtain ⟨t,ht,et⟩ := change_orientation e ω.symm z (ω 1) he (ω.symm_apply_apply 1)
  rcases ht with rfl|rfl
  · rw [one_smul] at et
    subst z
    exact ⟨η,hη,hz⟩
  have en : -(ω 1) = z := (show (-1 : ℤ) • ω 1 = -(ω 1) by simp).symm.trans et
  clear et
  subst z
  refine ⟨-η,?_,?_⟩
  · obtain ⟨x,hx,f,hf⟩ := hη
    refine ⟨-x,?_,f.trans (LinearEquiv.neg ℤ),?_⟩
    · unfold projectChain insertChain
      rw [map_neg,hx,map_neg,map_neg]
      rfl
    · simp [hf]
  · obtain ⟨x,hx,ex⟩ := hz
    refine ⟨-x,?_,?_⟩
    · have hn : raiseChain.{u} n (-η) = -raiseChain n η :=
        map_neg (Finsupp.mapDomain.addMonoidHom _) η
      rw [hn]
      unfold insertChain
      rw [map_neg,hx,map_neg,map_neg]
      rfl
    · rw [map_neg,ex,neg_neg]

lemma coefficients (ω : ∀ n, DiskOrientation.{u} n)
    (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
    (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
    (η : ∀ n, Ori n) (h : ∀ n, Matches (η n) (ω n))
    (w : Fin r → ℤ) (hw : Signs N (η (n+1)) (fun _ => η n) w) (i : CellAt X n) :
    (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i =
      ∑ t, if idx j N t = i then w t else 0 := by
  rw [hB,signedBoundary j N ω η h w hw]
  simp only [← hB,map_sum,map_zsmul,Module.Basis.repr_self,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,Finsupp.single_apply]
  exact Finset.sum_congr rfl (fun t _ => by split <;> simp)
end IndexGeometry.TOP08.CellPages.ThomIncidence.Ordinary

namespace IndexGeometry.TOP08.CellPages.ThomIncidence.Skeleton
open ThomFamily FibreEvaluationSpec FibreThomTower
universe u
variable {X Y : TopCat.{u}} [CWStructure X] {n r : ℕ} (p : C(Y,X))
  (j : CellAt X (n+1)) (O : Operations.{u}) (L : Cancellation O) (l : ℕ) (b : ℤ)
  (M : Coordinates (thomAt O p l b))
  (ω : ∀ n, DiskOrientation.{u} n)
  (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))

/-- Evaluation of the signed sum of fibre maps, with the very same signs
and attaching homotopy as in the singular chain formula. -/
theorem signedTransport (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
    (η : ∀ n, Ori n) (hη : ∀ n, Ordinary.Matches (η n) (ω n))
    (N : Normalization j.val r) (w : Fin r → ℤ) (hw : Signs N (η (n+1)) (fun _ => η n) w)
    (s : Square (atRim p j) (lower p (n+1))) (hs : follows p j N s)
    (v : ∀ i, Square (atPoint p (point _ j))
      (atPoint p (characteristic X _ j.val (foot j N i))))
    (hv : ∀ i, Along p (leg j N i) (v i)) (hM : thomTransport O p l b M) :
    ∃ f : ∀ i, Square (atPoint p (point _ j)) (atPoint p (point _ (targetCell j N i))),
      (∀ i y, ((f i).total y).val = (s.total (atFoot p j N i (v i) y)).val.2) ∧
      ∀ (c : CellAt X n) (z : thomAt O p l b (point _ j)),
        (∑ i, if targetCell j N i = c then
          w i • localFrame O p l b M (point _ (targetCell j N i))
            (induced O (ptMap (f i).map) _ _ z) else 0) =
          ((B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) c) •
            localFrame O p l b M (point _ j) z := by
  choose f hf ef using fun i =>
    transportOnPiece p j N i s (v i) O l b hs (hv i) M hM
  refine ⟨f,hf,fun c z => ?_⟩
  rw [Ordinary.coefficients j N ω B hB η hη w hw, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ef]
  change (if targetCell j N i = c then _ else _) =
    (if targetCell j N i = c then w i else 0) • _
  split <;> simp

theorem signedFace (hp : Fibration p)
    (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n)) :
    ∃ (η : ∀ n, Ori n) (r : ℕ) (N : Normalization j.val r) (w : Fin r → ℤ)
      (s : Square (atRim p j) (lower p (n+1))),
      (∀ n, Ordinary.Matches (η n) (ω n)) ∧ Signs N (η (n+1)) (fun _ => η n) w ∧
      s.base = normalized j N ∧ follows p j N s ∧
      faceQuotient O L p l b n j = viaFace p j s O L l b ∧
      ∀ c, (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) c =
        ∑ i, if targetCell j N i = c then w i else 0 := by
  choose η h using fun n => Ordinary.matchingOrientation n (ω n)
  obtain ⟨r,N,w,s,hw,hb,hs,e⟩ :=
    signedDeformation p j O L l b hp (η (n+1)) (fun _ => η n) (h _).1 (fun _ => (h _).1)
  exact ⟨η,r,N,w,s,h,hw,hb,hs,e,Ordinary.coefficients j N ω B hB η h w hw⟩
end IndexGeometry.TOP08.CellPages.ThomIncidence.Skeleton

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence
open ThomFamily FibreEvaluationSpec FibreStableCone SectionDegree DiskModel FibreCone
open FibreSectionModel.Layer (fromCone cone_ind cBot cTop cAxis lat lat_ind interchange trComp trJoin)
universe u v
local notation "Maps" => SectionModel.Maps
variable {D E F G W T : DiskModel.Pointed.{u}}

/-- A chosen equivalence, with a specified forward map. -/
structure Comparison (D E : DiskModel.Pointed.{u}) where
  toMap : Maps D E
  inv : Maps E D
  left : Track (comp inv toMap) (ident _)
  right : Track (comp toMap inv) (ident _)

namespace Comparison
variable (a : Comparison D E)
def thenMap (b : Comparison E F) : Comparison D F where
  toMap := comp b.toMap a.toMap
  inv := comp a.inv b.inv
  left := trJoin (trComp b.left a.inv a.toMap) a.left
  right := trJoin (trComp a.right b.toMap b.inv) b.right

def iso (O : Operations.{u}) (T : DiskModel.Pointed.{u}) : ab O T D ≃+ ab O T E where
  toFun := post O T a.toMap
  invFun := post O T a.inv
  map_add' := map_add _
  left_inv x := (post_comp O T _ _ x).trans
    ((post_track O T a.left x).trans (post_ident O T x))
  right_inv x := (post_comp O T _ _ x).trans
    ((post_track O T a.right x).trans (post_ident O T x))

lemma upIdent (D : DiskModel.Pointed.{u}) : up (ident D) = ident D.suspend :=
  extLat fun t z => up_lat _ t z

def suspend : Comparison D.suspend E.suspend where
  toMap := up a.toMap
  inv := up a.inv
  left := by
    rw [← upComp,← upIdent]
    exact track_up a.left (up_lat _) (up_lat _)
  right := by
    rw [← upComp,← upIdent]
    exact track_up a.right (up_lat _) (up_lat _)
end Comparison

/-- An identification of the mapping cone with a quotient in which
the entire cylinder is sent to the base point. -/
structure Collapse (w : Maps D E) (q : Maps E F) extends Comparison (cone w) F where
  onIncl : ∀ z, toMap.map ((incl w).map z) = q.map z
  onCyl : ∀ t z, toMap.map (cyl w (t,z)) = base F

namespace Collapse
variable {w : Maps D E} {q : Maps E F}

lemma kills (a : Collapse w q) (z : D.total) : q.map (w.map z) = base F :=
  (a.onIncl _).symm.trans ((congrArg a.toMap.map (cBot w z).symm).trans (a.onCyl 0 z))

lemma swapCone (w : Maps D E) :
    ∃ e : Comparison (cone (up w)) (cone w).suspend,
      (∀ s z, e.inv.map (lat (cone w) s ((incl w).map z)) = (incl (up w)).map (lat E s z)) ∧
      (∀ s t z, e.inv.map (lat (cone w) s (cyl w (t,z))) = cyl (up w) (t,lat D s z)) ∧
      (∀ s z, e.toMap.map ((incl (up w)).map (lat E s z)) = lat (cone w) s ((incl w).map z)) ∧
      (∀ s t z, e.toMap.map (cyl (up w) (t,lat D s z)) = lat (cone w) s (cyl w (t,z))) := by
  obtain ⟨f,g,fi,fc,gi,gc⟩ := interchange w (up w) (up_lat w)
  have fg : comp f g = ident _ := by
    apply extMap
    refine cone_ind (up w) (p := fun z => f.map (g.map z) = z) ?_ ?_
    · refine lat_ind E ?_ ?_
      · intro x
        rw [(incl _).based,g.based,f.based]
      · intro t z
        rw [gi,fi]
    · intro t
      refine lat_ind D ?_ ?_
      · intro x
        rw [cAxis,g.based,f.based]
      · intro s z
        rw [gc,fc]
  have gf : comp g f = ident _ := by
    apply extLat
    intro t
    refine cone_ind w (p := fun z => g.map (f.map (lat (cone w) t z)) = _) ?_ ?_
    · intro z
      rw [fi,gi]; rfl
    · intro s z
      rw [fc,gc]; rfl
  have re (V : DiskModel.Pointed.{u}) : Track (ident V) (ident V) :=
    ⟨ContinuousMap.snd,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
      fun _ _ => rfl,fun _ _ h => h.elim⟩
  let e : Comparison (cone (up w)) (cone w).suspend :=
    ⟨g,f,by rw [fg]; exact re _,by rw [gf]; exact re _⟩
  exact ⟨e,fi,fc,gi,gc⟩

lemma suspend (a : Collapse w q) : Nonempty (Collapse (up w) (up q)) := by
  obtain ⟨e,_,_,gi,gc⟩ := swapCone w
  let g := e.toMap
  refine ⟨⟨e.thenMap a.toComparison.suspend,lat_ind E ?_ ?_,fun t => lat_ind D ?_ ?_⟩⟩
  · intro x
    rw [(incl _).based,MapRel.based,MapRel.based]
  · intro t z
    change (up a.toMap).map (e.toMap.map _) = _
    rw [gi]
    exact (up_lat _ _ _).trans ((congrArg (fun y => F.latitude (t,y)) (a.onIncl z)).trans
      (up_lat _ _ _).symm)
  · intro x
    rw [cAxis,MapRel.based]
  · intro s z
    change (up a.toMap).map (e.toMap.map _) = _
    rw [gc]
    exact (up_lat _ _ _).trans ((congrArg (fun y => F.latitude (s,y)) (a.onCyl t z)).trans (axis F s _))

lemma stages (a : Collapse w q) (O : Operations.{u}) (m : ℕ) :
    Nonempty (Collapse (O.liftMap w m) (O.liftMap q m)) := by
  induction m with
  | zero => rw [O.start,O.start]; exact ⟨a⟩
  | succ m ih => rw [step_eq,step_eq]; exact ih.some.suspend

end Collapse

namespace Collapse
variable {S : Type u} [TopologicalSpace S] {A : Set S}
  (M : Smash A ∅ T D) (N : Smash S ∅ T E) (V : Smash S A T F)
  (w : Maps D E) (hw : ∀ x y, w.map (M.pair (x,y)) = N.pair (x.val,y))

/- Quotient of a product disk, with its precise values on representatives. -/
include M hw in
theorem ofSmash (c : Collar w) :
    ∃ q : Maps E F, Nonempty (Collapse w q) ∧
      ∀ x y, q.map (N.pair (x,y)) = V.pair (x,y) := by
  obtain ⟨a,ha,ea⟩ := N.extend (base F) V.pair (fun _ h => h.elim) V.right
  let q : Maps E F := ⟨a,fun _ => Subsingleton.elim _ _,fun _ => ha,fun _ h => h.elim⟩
  have hit (z) : q.map (w.map z) = base F := by
    rcases M.cover z with rfl|⟨x,y,rfl⟩
    · exact (congrArg q.map (w.based _)).trans ha
    · rw [hw]
      exact (ea _ _).trans (V.left _ x.property _)
  let f := fromCone w q (.const _ (base F)) (fun z => (hit z).symm)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Subsingleton.elim _ _)
  let k : C(S × T.total,(cone w).total) :=
    ⟨fun z => c.move (1,N.pair z),c.move.continuous.comp
      (continuous_const.prodMk N.pair.continuous)⟩
  obtain ⟨b,hb,eb⟩ := V.extend (base (cone w)) k (by
    intro s h y
    change c.move (1,N.pair (s,y)) = _
    rw [← hw ⟨s,h⟩ y,c.rim,cTop])
    (fun s => (congrArg (fun z => c.move (1,z)) (N.right s)).trans (c.pointed 1))
  let g : Maps F (cone w) := ⟨b,fun _ => Subsingleton.elim _ _,fun _ => hb,fun _ h => h.elim⟩
  have eq (z) : g.map (q.map z) = c.move (1,z) := by
    rcases N.cover z with rfl|⟨s,y,rfl⟩
    · exact (congrArg b ha).trans (hb.trans (c.pointed 1).symm)
    · exact (congrArg b (ea s y)).trans (eb s y)
  have left : Track (comp g f) (ident _) :=
    flipTrack (Attachment.contract w (comp g f) c.move c.start (fun z => (eq z).symm)
      c.rim (fun _ _ => hb))
  let H : C(I × S × T.total,F.total) :=
    ⟨fun z => f.map (c.move (z.1,N.pair z.2)),f.map.continuous.comp
      (c.move.continuous.comp (continuous_fst.prodMk (N.pair.continuous.comp continuous_snd)))⟩
  obtain ⟨K,hK,eK⟩ := V.family (base F) H (by
    intro t s h y
    change f.map (c.move (t,N.pair (s,y))) = _
    rw [← hw ⟨s,h⟩ y,c.rim]
    rfl) (by
    intro t s
    change f.map (c.move (t,N.pair (s,base T))) = _
    rw [N.right,c.pointed]
    exact f.based _)
  refine ⟨q,⟨⟨⟨f,g,left,flipTrack ?_⟩,fun _ => rfl,fun _ _ => rfl⟩⟩,ea⟩
  refine ⟨K,?_,?_,fun _ _ => Subsingleton.elim _ _,fun t _ => hK t,fun _ _ h => h.elim⟩
  · intro z
    rcases V.cover z with rfl|⟨s,y,rfl⟩
    · exact hK 0
    exact (eK 0 s y).trans ((congrArg f.map (c.start _)).trans (ea s y))
  · intro z
    rcases V.cover z with rfl|⟨s,y,rfl⟩
    · exact (hK 1).trans ((comp f g).based _).symm
    exact (eK 1 s y).trans (congrArg f.map (eb s y).symm)
end Collapse

namespace Skeleton
open DiskCollar FibreThomTower
open JointTopology.Homotopy.HLayer (spoke)
variable {X Y : TopCat.{u}} [CWStructure X] (p : C(Y,X)) {n : ℕ} (i : CellAt X n)

def fullDisk (n : ℕ) : disk.{u} n ≃ₜ ↥(whole.{u} n) :=
  ⟨⟨fun z => ⟨z,Set.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
    continuous_id.subtype_mk _,continuous_subtype_val⟩

abbrev constantAt (A : Set (disk.{u} n)) := atSet (constantDisk p i) A
abbrev diskSphere := stage (CellPages.F p (point n i)) n

def fullProduct : Smash (disk.{u} n) ∅ (CellPages.F p (point n i)) (constantAt p i (whole n)) :=
  letI : CompactSpace ↥(whole.{u} n) := isCompact_iff_compactSpace.mp isCompact_univ
  (prodSmash p (point n i) (Z := disk.{u} n) (whole n)).reparam
    (fullDisk n) (fun _ => Iff.rfl)

structure ChartModel where
  out : Square (constantDisk p i) (onDisk p i)
  back : Square (onDisk p i) (constantDisk p i)
  forward : ∀ z, onDisk p i (out.total z) = constantDisk p i z
  backward : ∀ z, constantDisk p i (back.total z) = onDisk p i z
  left : Track (comp (relativeMap back.total backward (bd n))
    (relativeMap out.total forward (bd n))) (ident _)
  right : Track (comp (relativeMap out.total forward (bd n))
    (relativeMap back.total backward (bd n))) (ident _)
  returnAlong : ThomFamilies.Change.Along (radialHomotopy i).symm back
  radial : ∀ x : disk.{u} n, ∃ v, Along p (spoke n i.val x.down) v ∧
    ∀ y, (v.total y).val = (out.total (overConstant p i x y)).val.2
  reduce : Maps (constantAt p i (whole n)) (diskSphere p i)
  model : Collapse (edgeMap (constantDisk p i)) reduce
  value : ∀ s y, reduce.map ((fullProduct p i).pair (s,y)) =
    (sphere (CellPages.F p (point n i)) n).pair (s,y)

theorem chartModel (hp : Fibration p) : Nonempty (ChartModel p i) := by
  obtain ⟨f,g,hf,hg,l,r,ret,h⟩ := radialBoth p hp i
  letI : CompactSpace ↥(whole.{u} n) := isCompact_iff_compactSpace.mp isCompact_univ
  obtain ⟨q,⟨m⟩,e⟩ := Collapse.ofSmash
    (prodSmash p (point n i) (Z := disk.{u} n) (rim n)) (fullProduct p i)
    (sphere _ n) (edgeMap (constantDisk p i)) (prodCone p (point n i) (Z := disk.{u} n) (rim n))
    (existsCollar _ (ThomLocalComparison.pullFib hp (constantChart n i))).some
  exact ⟨⟨f,g,hf,hg,l,r,ret,h,q,m,e⟩⟩

namespace ChartModel
variable {p i} (M : ChartModel p i)

def projection : Maps (atSet (onDisk p i) (whole n)) (diskSphere p i) :=
  comp M.reduce (thomMap M.back.total M.backward (whole n))

def compareDisk : Collapse (edgeMap (onDisk p i)) M.projection where
  toComparison := Comparison.thenMap
    ⟨relativeMap M.back.total M.backward (bd n),relativeMap M.out.total M.forward (bd n),
      M.right,M.left⟩ M.model.toComparison
  onIncl z := M.model.onIncl _
  onCyl t z := M.model.onCyl t _

def stageModel (O : Operations.{u}) (b : ℕ) :
    Collapse (O.liftMap (edgeMap (onDisk p i)) b) (O.liftMap M.projection b) :=
  (M.compareDisk.stages O b).some

def coordinates (O : Operations.{u}) (a b : ℕ) :
    layer O (edgeMap (onDisk p i)) a b ≃+ grp O a b (diskSphere p i) :=
  (M.stageModel O b).toComparison.iso O (src a)
end ChartModel
end Skeleton

namespace Attachment
open FibreThomTower
variable {J : Type u} {A B : J → DiskModel.Pointed.{u}}
  {v : ∀ i, Maps (B i) (A i)} {w : Maps D E} (H : Attachment v w)
  {i : J} {q : Maps (A i) F}

/-- Projection away from the old skeleton and all cells other than i. -/
structure Supported (w : Maps D E) (cell : ∀ j, Maps (A j) E)
    (i : J) (q : Maps (A i) F) (r : Maps E F) : Prop where
  old : ∀ z, r.map (w.map z) = base F
  self : ∀ z, r.map ((cell i).map z) = q.map z
  other : ∀ j, j ≠ i → ∀ z, r.map ((cell j).map z) = base F

lemma supported (a : Collapse (v i) q) : ∃ r, Supported w H.cell i q r := by
  let f : ∀ j, Maps (A j) F := fun j =>
    if h : j = i then h.symm ▸ q else nil _ _ ∅
  have eq : f i = q := by simp [f]
  obtain ⟨g,hg,e⟩ := H.extend (ContinuousMap.const _ (base F)) (fun j => (f j).map) (by
    intro j z
    by_cases h : j = i
    · subst j
      rw [eq]
      exact a.kills _
    · rw [show f j = nil _ _ ∅ by simp [f,h]]
      rfl)
  let r : Maps E F := ⟨g,fun _ => Subsingleton.elim _ _,fun x =>
    (congrArg g (w.based x).symm).trans (hg _),fun _ h => h.elim⟩
  refine ⟨r,hg,fun z => (e i z).trans (congrArg (fun u => u.map z) eq),?_⟩
  intro j h z
  refine (e j z).trans ?_
  rw [show f j = nil _ _ ∅ by simp [f,h]]
  rfl

variable {r : Maps E F}
lemma Supported.lift {cell : ∀ j, Maps (A j) E} (a : Supported w cell i q r)
    (O : Operations.{u}) (m : ℕ) :
    Supported (O.liftMap w m) (fun j => O.liftMap (cell j) m) i
      (O.liftMap q m) (O.liftMap r m) := by
  induction m with
  | zero => simp only [O.start]; exact a
  | succ m ih =>
    simp only [step_eq]
    have zeroUp {U V W : DiskModel.Pointed.{u}} (f : Maps V W) (g : Maps U V)
        (h : ∀ z, f.map (g.map z) = base W) :
        ∀ z, (up f).map ((up g).map z) = base W.suspend := by
      have e : comp f g = nil _ _ ∅ := extMap h
      have d : comp (up f) (up g) = nil _ _ ∅ := by
        rw [← upComp,e]
        exact extLat fun t z => (up_lat _ t z).trans (axis _ _ _)
      exact fun z => congrArg (fun k => k.map z) d
    refine ⟨zeroUp _ _ ih.old,?_,fun j h => zeroUp _ _ (ih.other j h)⟩
    have e : comp (O.liftMap r m) (O.liftMap (cell i) m) = O.liftMap q m := extMap ih.self
    exact fun z => congrArg (fun k => k.map z) ((upComp _ _).symm.trans (congrArg up e))

/-- The collar disappears after passage to a strict quotient. The homotopy
is constant over every attaching rim, hence descends over the pushout. -/
lemma removeCollar (a : Collapse (v i) q) (s : Supported w H.cell i q r)
    (R : Maps E (cone (v i))) (C : Collar (v i))
    (old : ∀ z, R.map (w.map z) = base (cone (v i)))
    (self : ∀ z, R.map ((H.cell i).map z) = C.move (1,z))
    (other : ∀ j, j ≠ i → ∀ z, R.map ((H.cell j).map z) = base (cone (v i))) :
    Track r (comp a.toMap R) := by
  let k := ((a.toMap.map.comp C.move).comp
    (⟨Prod.swap,continuous_swap⟩ : C((A i).total × I,I × (A i).total))).curry
  let b := ContinuousMap.const I (base F)
  let f : ∀ j, C((A j).total,C(I,F.total)) := fun j =>
    if h : j = i then h.symm ▸ k else .const _ b
  have eq : f i = k := by simp [f]
  have ne (j) (h : j ≠ i) : f j = .const _ b := by simp [f,h]
  obtain ⟨g,hg,e⟩ := H.extend (ContinuousMap.const _ b) f (by
    intro j z
    by_cases h : j = i
    · subst j
      rw [eq]
      apply ContinuousMap.ext
      intro t
      exact (congrArg a.toMap.map (C.rim t z)).trans (a.onCyl t z)
    · rw [ne j h]; rfl)
  let G : C(I × E.total,F.total) := g.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have go (t z) : G (t,w.map z) = base F := DFunLike.congr_fun (hg z) t
  have gs (t z) : G (t,(H.cell i).map z) = a.toMap.map (C.move (t,z)) :=
    DFunLike.congr_fun ((e i z).trans (DFunLike.congr_fun eq z)) t
  have gn (t j) (h : j ≠ i) (z) : G (t,(H.cell j).map z) = base F :=
    DFunLike.congr_fun ((e j z).trans (DFunLike.congr_fun (ne j h) z)) t
  refine ⟨G,?_,?_,fun _ _ => Subsingleton.elim _ _,fun t x =>
    (congrArg (fun z => G (t,z)) (w.based x).symm).trans (go _ _),fun _ _ h => h.elim⟩
  · intro z
    rcases H.cover z with ⟨z,rfl⟩|⟨j,z,rfl⟩
    · exact (go _ _).trans (s.old _).symm
    by_cases h : j = i
    · subst j
      rw [gs,C.start,a.onIncl,s.self]
    · exact (gn _ _ h _).trans (s.other _ h _).symm
  · intro z
    change G (1,z) = a.toMap.map (R.map z)
    rcases H.cover z with ⟨z,rfl⟩|⟨j,z,rfl⟩
    · rw [go,old]; exact (a.toMap.based _).symm
    by_cases h : j = i
    · subst j
      rw [gs,self]
    · rw [gn _ _ h,other _ h]; exact (a.toMap.based _).symm
end Attachment
end IndexGeometry.TOP08.CellPages.ThomIncidence

end
end
end

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.ThomIncidence
open ThomFamily FibreEvaluationSpec FibreStableCone SectionDegree DiskModel FibreCone FibreThomTower
open FibreSectionModel.Layer (cone_ind cAxis lat lat_ind)
universe u
local notation "Maps" => SectionModel.Maps
variable {D E F G W : DiskModel.Pointed.{u}}
set_option maxHeartbeats 1200000

def Comparison.rev (e : Comparison D E) : Comparison E D := ⟨e.inv,e.toMap,e.right,e.left⟩

structure Respects {v : Maps D E} {w : Maps F G}
    (k : Maps (cone v) (cone w)) (f : Maps D F) (g : Maps E G) : Prop where
  inc : ∀ z, k.map ((incl v).map z) = (incl w).map (g.map z)
  line : ∀ t z, k.map (cyl v (t,z)) = cyl w (t,f.map z)

variable {v : Maps D E} {w : Maps F G} {f : Maps D F} {g : Maps E G}

lemma Respects.raise {k : Maps (cone v) (cone w)} (h : Respects (v := v) (w := w) k f g)
    (a : Maps (cone (up v)) (cone v).suspend) (b : Maps (cone w).suspend (cone (up w)))
    (ai : ∀ s z, a.map ((incl (up v)).map (lat E s z)) = lat (cone v) s ((incl v).map z))
    (ac : ∀ s t z, a.map (cyl (up v) (t,lat D s z)) = lat (cone v) s (cyl v (t,z)))
    (bi : ∀ s z, b.map (lat (cone w) s ((incl w).map z)) = (incl (up w)).map (lat G s z))
    (bc : ∀ s t z, b.map (lat (cone w) s (cyl w (t,z))) = cyl (up w) (t,lat F s z)) :
    Respects (v := up v) (w := up w) (comp b (comp (up k) a)) (up f) (up g) := by
  refine ⟨lat_ind E ?_ ?_,fun t => lat_ind D ?_ ?_⟩
  · intro x
    rw [(incl _).based,MapRel.based,MapRel.based,MapRel.based]
  · intro s z
    change b.map ((up k).map (a.map _)) = _
    rw [ai]
    exact (congrArg b.map ((up_lat k s _).trans (congrArg (lat _ s) (h.inc z)))).trans
      ((bi _ _).trans (congrArg (incl _).map (up_lat g s z).symm))
  · intro x
    rw [cAxis,MapRel.based,MapRel.based,cAxis]
  · intro s z
    change b.map ((up k).map (a.map _)) = _
    rw [ac]
    exact (congrArg b.map ((up_lat k s _).trans (congrArg (lat _ s) (h.line t z)))).trans
      ((bc _ _ _).trans (congrArg (fun y => cyl (up w) (t,y)) (up_lat f s z).symm))

lemma compareStages {i : Maps F D} {j : Maps G E}
    (e : Comparison (cone v) (cone w))
    (h : Respects (v := v) (w := w) e.toMap f g)
    (k : Respects (v := w) (w := v) e.inv i j)
    (O : Operations.{u}) (m : ℕ) :
    ∃ d : Comparison (cone (O.liftMap v m)) (cone (O.liftMap w m)),
      Respects (v := O.liftMap v m) (w := O.liftMap w m) d.toMap (O.liftMap f m) (O.liftMap g m) ∧
      Respects (v := O.liftMap w m) (w := O.liftMap v m) d.inv (O.liftMap i m) (O.liftMap j m) := by
  induction m with
  | zero => rw [O.start v,O.start w,O.start f,O.start g,O.start i,O.start j]; exact ⟨e,h,k⟩
  | succ m ih =>
    obtain ⟨d,l,r⟩ := ih
    obtain ⟨a,ai,ac,ai',ac'⟩ := Collapse.swapCone (O.liftMap v m)
    obtain ⟨b,bi,bc,bi',bc'⟩ := Collapse.swapCone (O.liftMap w m)
    rw [step_eq O v,step_eq O w,step_eq O f,step_eq O g,step_eq O i,step_eq O j]
    exact ⟨(a.thenMap d.suspend).thenMap b.rev,
      l.raise _ _ ai' ac' bi bc,r.raise _ _ bi' bc' ai ac⟩

lemma liftComposite (O : Operations.{u}) (f : Maps D E) (g : Maps E F) (m : ℕ) :
    O.liftMap (comp g f) m = comp (O.liftMap g m) (O.liftMap f m) := by
  induction m with
  | zero => simp only [O.start]; rfl
  | succ m ih => simp only [step_eq,ih,upComp]; rfl

lemma inducedComposite (O : Operations.{u}) (f : Maps D E) (g : Maps E F) (a b : ℕ)
    (z : grp O a b D) :
    induced O g a b (induced O f a b z) = induced O (comp g f) a b z := by
  unfold induced
  rw [liftComposite]
  exact post_comp O _ _ _ z

lemma Respects.connect (O : Operations.{u}) (L : Cancellation O) (f : Maps D F) (g : Maps E G)
    (a b c d : ℕ) (h : Step a b c d)
    {k : Maps (cone (O.liftMap v b)) (cone (O.liftMap w b))}
    (hk : Respects (v := O.liftMap v b) (w := O.liftMap w b) k (O.liftMap f b) (O.liftMap g b))
    (z : layer O v a b) :
    connecting O L w a b c d h (post O (src a) k z) =
      induced O f c d (connecting O L v a b c d h z) := by
  have eq : comp (boundary (O.liftMap w b)) k =
      comp (up (O.liftMap f b)) (boundary (O.liftMap v b)) := by
    apply extMap
    refine cone_ind _ ?_ ?_
    · intro y
      change (boundary _).map (k.map _) = _
      rw [hk.inc]
      exact ((up (O.liftMap f b)).based _).symm
    · intro t y
      change (boundary _).map (k.map _) = _
      rw [hk.line]
      exact (up_lat (O.liftMap f b) t y).symm
  unfold FibreThomTower.connecting
  apply Eq.trans _ (Attachment.naturalAlign O L f a b c d h _)
  apply congrArg (FibreThomTower.align O L _ _ _ _ _ h)
  exact (post_comp O _ _ _ z).trans ((congrArg (fun u => post O (src a) u z) eq).trans
    (post_comp O _ _ _ z).symm)

namespace Attachment
variable {J : Type u} {A B : J → DiskModel.Pointed.{u}}
  {v : ∀ i, Maps (B i) (A i)} {w : Maps D E} (H : Attachment v w)

lemma projectStrict (O : Operations.{u}) (a b : ℕ)
    (C : ∀ i, Collar (v i))
    {e : layer O w a b ≃+ (∀ i, layer O (v i) a b)} (he : H.projectsAt O a b e)
    (i : J) {q : Maps (A i) F} {r : Maps E F} (s : Supported w H.cell i q r)
    (k : Collapse (O.liftMap (v i) b) (O.liftMap q b)) (z : grp O a b E) :
    post O (src a) k.toMap (e (quotient O w a b z) i) = induced O r a b z := by
  obtain ⟨R,U,old,self,other,act⟩ := he i
  obtain ⟨K,_,hk,_⟩ := H.stages O C b
  have t := s.lift O b
  rw [← hk] at t self other
  have track := K.removeCollar k t R U old self other
  exact (congrArg (post O (src a) k.toMap) (act z)).trans
    ((post_comp O _ _ _ z).trans (post_track O _ track z).symm)
end Attachment

namespace Skeleton
open DiskCollar
variable {X Y : TopCat.{u}} [CWStructure X] {n : ℕ} {p : C(Y,X)}
variable (O : Operations.{u}) (L : Cancellation O) (l : ℕ) (b : ℤ)

lemma recast {U V : TopCat.{u}} {q : C(U,V)} {D : DiskModel.Pointed.{u}}
    (v : Maps (atPt (space q)) D) (r i s j : ℤ) (hr : r+1=s) (hi : i+1=j)
    (f : Square q (subProj p (skeleton X (-(r+1)))))
    (h : Step (pos l i) (neg l i) (pos l j) (neg l j))
    (z : layer O v (pos l i) (neg l i)) :
    nextQuotient (diagram O L p l) r i s j hr hi
      (induced O (ptMap f.map) _ _ (connecting O L v _ _ _ _ (shifts l i) z)) =
    quotient O (advance p s) (pos l j) (neg l j)
      (induced O (ptMap ((subSq p (show skeleton X (-(r+1)) ⊆ skeleton X (-s) by
          rw [hr])).comp f).map) _ _ (connecting O L v _ _ _ _ h z)) := by
  subst s j
  have eq : ptMap ((subSq p (Set.Subset.refl (skeleton X (-(r+1))))).comp f).map =
      ptMap f.map := by
    apply extMap
    exact gen q rfl (fun _ => rfl) (fun _ _ => rfl)
  rw [eq]
  rfl

variable {j : CellAt X (n+1)} {c : CellAt X n}
def raisedFace (s : Square (atRim p j) (lower p (n+1))) : Square (atRim p j) (upper p n) :=
  (subSq p (show prev X (n+1) ⊆ nextSk X n by
    unfold prev nextSk
    rw [show -(-(↑(n+1 : ℕ) : ℤ)+1) = -(-↑n : ℤ) by omega])).comp s

lemma faceCalc (s : Square (atRim p j) (lower p (n+1))) (z : diskCh O p l b (n+1) j) :
    viaFace p j s O L l b z =
    quotient O (advance p (-↑n)) (NormalDisk.a l b n) (NormalDisk.t l b n)
      (induced O (ptMap (raisedFace s).map) _ _
        (connecting O L (edgeMap (onDisk p j)) _ _ _ _ (NormalDisk.step l b n) z)) :=
  recast (p := p) O L l (edgeMap (onDisk p j)) (-↑(n+1 : ℕ)) (-↑(n+1 : ℕ)-b)
    (-(n : ℤ)) (-(n : ℤ)-b) (by omega) (by omega) s (NormalDisk.step l b n) z

namespace ChartModel
variable (M : ChartModel p c)

abbrev front (S : Set (disk.{u} n)) := thomMap M.out.total M.forward S
abbrev rear (S : Set (disk.{u} n)) := thomMap M.back.total M.backward S

def radialComparison : Comparison (cone (edgeMap (constantDisk p c))) (cone (edgeMap (onDisk p c))) :=
  ⟨relativeMap M.out.total M.forward (bd n),relativeMap M.back.total M.backward (bd n),
    M.left,M.right⟩

theorem radialStages (m : ℕ) :
    ∃ d : Comparison (cone (O.liftMap (edgeMap (constantDisk p c)) m))
        (cone (O.liftMap (edgeMap (onDisk p c)) m)),
      Respects (v := O.liftMap (edgeMap (constantDisk p c)) m)
        (w := O.liftMap (edgeMap (onDisk p c)) m) d.toMap
        (O.liftMap (M.front (rim n)) m) (O.liftMap (M.front (whole n)) m) ∧
      Respects (v := O.liftMap (edgeMap (onDisk p c)) m)
        (w := O.liftMap (edgeMap (constantDisk p c)) m) d.inv
        (O.liftMap (M.rear (rim n)) m) (O.liftMap (M.rear (whole n)) m) :=
  compareStages (v := edgeMap (constantDisk p c)) (w := edgeMap (onDisk p c))
    (f := M.front (rim n)) (g := M.front (whole n))
    (i := M.rear (rim n)) (j := M.rear (whole n)) M.radialComparison
    ⟨fun _ => rfl,fun _ _ => rfl⟩ ⟨fun _ => rfl,fun _ _ => rfl⟩ O m

def changeDisk (a m : ℕ) := (M.radialStages O m).choose
    |>.iso O (src a)

def strict (m : ℕ) := (M.model.stages O m).some

def projectedCollapse (m : ℕ) :
    Collapse (O.liftMap (edgeMap (onDisk p c)) m) (O.liftMap M.projection m) where
  toComparison := (M.radialStages O m).choose.rev.thenMap (M.strict O m).toComparison
  onIncl z := by
    have h := (M.radialStages O m).choose_spec.2.inc z
    unfold projection
    rw [liftComposite]
    exact (congrArg (M.strict O m).toMap.map h).trans ((M.strict O m).onIncl _)
  onCyl t z := (congrArg (M.strict O m).toMap.map
    ((M.radialStages O m).choose_spec.2.line t z)).trans ((M.strict O m).onCyl _ _)

lemma pushBoundary (z : NormalDisk.K p O l b (n+1) (point _ j)) (J : ChartModel p j) :
    connecting O L (edgeMap (onDisk p j)) _ _ _ _ (NormalDisk.step l b n)
        (J.changeDisk O _ _ z) =
      induced O (J.front (rim (n+1))) _ _
        (connecting O L (NormalDisk.v p (n+1) (point _ j)) _ _ _ _ (NormalDisk.step l b n) z) :=
  Respects.connect (v := edgeMap (constantDisk p j)) (w := edgeMap (onDisk p j))
    O L _ _ _ _ _ _ (NormalDisk.step l b n) (J.radialStages O _).choose_spec.1 z
end ChartModel

open JointTopology.Homotopy.HAttachBoundary (Normalization route)
open JointTopology.Homotopy.HLayer (origin spoke radialPoint)
open NormalDisk (pair full)
namespace Geometry
variable {r : ℕ} (N : Normalization j.val r) (J : ChartModel p j)
    (s : Square (atRim p j) (lower p (n+1)))
    (hs : s.base = normalized j N)

abbrev enter (x : Sphere (n+1)) (y : fibre p (point _ j)) :
    preim (onDisk p j) (rim (n+1)) :=
  restrictMap J.out.total J.forward (rim (n+1))
    (embed p (point _ j) (rim (n+1)) (asRim x) y)

def liftLine (x : Sphere (n+1)) (y : fibre p (point _ j)) : Y :=
  (s.total (enter J x y)).val.2

include hs in
lemma liftBase (x : Sphere (n+1)) (y : fibre p (point _ j)) :
    p (liftLine J s x y) = N.G (x,1) := by
  exact (s.total (enter J x y)).property.symm.trans
    (congrArg Subtype.val ((s.comm (enter J x y)).trans (DFunLike.congr_fun hs (asRim x))))

def travel {T : DiskModel.Pointed.{u}} (R : Maps (atSet p (nextSk X n)) T) :=
  comp R (comp (ptMap (raisedFace s).map) (J.front (rim (n+1))))

variable {T : DiskModel.Pointed.{u}} {R : Maps (atSet p (nextSk X n)) T}
    {q : Maps (atSet (onDisk p c) (whole n)) T}
    (support : Attachment.Supported (A := fun d : CellAt X n => atSet (onDisk p d) (whole n)) (advance p (-(n : ℤ))) (fun d => newMap p d) c q R)

include hs support in
lemma rest (x : Sphere (n+1)) (hx : x ∈ N.D.rest) (z : (CellPages.F p (point _ j)).total) :
    (travel J s R).map ((pair p (point _ j) (NormalDisk.edge x)).map z) = DiskModel.base T := by
  let a : prev X n := ⟨N.G (x,1),prev_eq.symm.subset (N.rest x hx)⟩
  revert z
  refine gen (atPoint p (point _ j)) (P := fun z =>
    (travel J s R).map ((pair p (point _ j) (NormalDisk.edge x)).map z) = DiskModel.base T)
    (R.based _) ?_ ?_
  · intro _
    refine Eq.trans (congrArg R.map ?_) (support.old (tip (lower p n) a))
    have he : (s.base (asRim x)).val = N.G (x,1) := congrArg Subtype.val (DFunLike.congr_fun hs (asRim x))
    apply congrArg (tip (upper p n))
    apply Subtype.ext
    exact he
  · intro t y
    let u : preim p (prev X n) := ⟨(a,liftLine J s x y),(liftBase N J s hs x y).symm⟩
    refine Eq.trans (congrArg R.map ?_) (support.old (line (lower p n) t u))
    apply congrArg (line (upper p n) t)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    exact (s.total (enter J x y)).property.trans (liftBase N J s hs x y)

variable (i : Fin r) (e : N.c i = c.val)

def diskLine (e : N.c i = c.val) (u : Disk n) (y : fibre p (point _ j))
    (hs : s.base = normalized j N) : pullTotal p (chart n c) :=
  ⟨(ULift.up u,liftLine J s (N.D.param i u) y),
    (show chart n c (ULift.up u) = N.G (N.D.param i u,1) by
      change characteristic X n c.val u = _
      rw [← e]; exact (N.piece i u).symm).trans (liftBase N J s hs _ y).symm⟩

include hs in
lemma pieceAt (e : N.c i = c.val) (u : Disk n) (z : (CellPages.F p (point _ j)).total)
    (B : Maps (atSet (onDisk p c) (whole n)) T)
    (hB : ∀ y, R.map ((newMap p c).map y) = B.map y)
    (f : Square (atPoint p (point _ j)) (atDisk p c))
    (hb : ∀ x, f.base x = full u)
    (ht : ∀ y, (f.total y).val.2 = diskLine N J s i e u y hs) :
    (travel J s R).map ((pair p (point _ j) (NormalDisk.edge (N.D.param i u))).map z) =
      B.map ((ptMap f.map).map z) := by
  have eq : s.base (asRim (N.D.param i u)) = (show prev X (n+1) from
      ⟨chart n c (ULift.up u),by
        change characteristic X n c.val u ∈ _
        rw [← e,← N.piece]
        exact prev_eq.symm.subset (N.stays _)⟩) := by
    rw [hs]
    exact Subtype.ext ((N.piece i u).trans (congrArg (fun d => characteristic X n d u) e))
  refine Eq.trans (congrArg R.map ?_) (hB ((ptMap f.map).map z))
  revert z
  refine gen (atPoint p (point _ j)) (P := fun z =>
    (ptMap (raisedFace s).map).map ((J.front (rim (n+1))).map
      ((pair p (point _ j) (NormalDisk.edge (N.D.param i u))).map z)) =
      (newMap p c).map ((ptMap f.map).map z)) rfl ?_ ?_
  · intro x
    apply congrArg (tip (upper p n))
    apply Subtype.ext
    exact (congrArg Subtype.val eq).trans
      (congrArg (fun z : whole.{u} n => chart n c z.val) (hb x).symm)
  · intro t y
    apply congrArg (line (upper p n) t)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact (congrArg Subtype.val ((s.comm (enter J (N.D.param i u) y)).trans eq)).trans
        (congrArg (fun z : whole.{u} n => chart n c z.val) ((f.comm y).trans (hb _)).symm)
    · exact congrArg (fun z : pullTotal p (chart n c) => z.val.2) (ht y).symm

def allLines (e : N.c i = c.val) (hs : s.base = normalized j N) :
    C(Disk n × fibre p (point _ j),pullTotal p (chart n c)) := by
  let a : C(Disk n,rim.{u} (n+1)) :=
    ⟨fun u => asRim (N.D.param i u),
     (continuous_uliftUp.comp ((N.D.param i).continuous.subtype_val.subtype_mk _)).subtype_mk _⟩
  let k : C(Disk n × fibre p (point _ j),preim (constantDisk p j) (rim (n+1))) :=
    ⟨fun z => embed p (point _ j) (rim (n+1)) (a z.1) z.2,
      ((a.continuous.comp continuous_fst).prodMk
        (((a.continuous.comp continuous_fst).subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _)).subtype_mk _⟩
  exact ⟨fun z => diskLine N J s i e z.1 z.2 hs,
    ((continuous_uliftUp.comp continuous_fst).prodMk (s.total.continuous.comp
      ((restrictMap J.out.total J.forward _).continuous.comp k.continuous)).subtype_val.snd).subtype_mk _⟩

def onPiece (e : N.c i = c.val) (hs : s.base = normalized j N) (u : Disk n) :
    Square (atPoint p (point _ j)) (atDisk p c) :=
  ⟨⟨fun y => ⟨(full u,allLines N J s i e hs (u,y)),rfl⟩,
    (continuous_const.prodMk ((allLines N J s i e hs).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    .const _ (full u),fun _ => rfl⟩

include hs support in
lemma other (h : N.c i ≠ c.val) (u : Disk n) (z : (CellPages.F p (point _ j)).total) :
    (travel J s R).map ((pair p (point _ j) (NormalDisk.edge (N.D.param i u))).map z) = DiskModel.base T := by
  let d := targetCell j N i
  have hd : d ≠ c := fun eq => h (congrArg Subtype.val eq)
  exact pieceAt N J s hs i (c := d) (R := R) rfl u z (nil _ _ ∅)
    (support.other d hd) (onPiece N J s i (c := d) rfl hs u) (fun _ => rfl) (fun _ => rfl)

variable (M : ChartModel p c)
def action (e : N.c i = c.val) (hs : s.base = normalized j N) :
    C(Disk n × fibre p (point _ j),fibre p (point n c)) :=
  ⟨fun z => ⟨(M.back.total (allLines N J s i e hs z)).val.2,
    (M.back.total (allLines N J s i e hs z)).property.symm⟩,
    (M.back.total.continuous.comp (allLines N J s i e hs).continuous).subtype_val.snd.subtype_mk _⟩

def fibreSquare (e : N.c i = c.val) (hs : s.base = normalized j N) (u : Disk n) :
    Square (atPoint p (point _ j)) (atPoint p (point n c)) :=
  ⟨⟨fun y => action N J s i M e hs (u,y),
     (action N J s i M e hs).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    .id _,fun _ => rfl⟩

omit [CWStructure X] in
lemma joint {x y : X} (g : C(Disk n × fibre p x,fibre p y))
    (f : Disk n → Square (atPoint p x) (atPoint p y))
    (h : ∀ u z, (f u).total z = g (u,z)) :
    Continuous fun z : Disk n × (CellPages.F p x).total => (ptMap (f z.1).map).map z.2 := by
  let a : C(pt.{u},C(Disk n,space (atPoint p y))) :=
    .const _ (.const _ (tip (atPoint p y) PUnit.unit))
  let k : C((I × fibre p x) × Disk n,space (atPoint p y)) :=
    ⟨fun z => line (atPoint p y) z.1.1 (g (z.2,z.1.2)),
      (coneCylinder _).continuous.comp (continuous_fst.fst.prodMk (continuous_inl.comp
        (g.continuous.comp (continuous_snd.prodMk continuous_fst.snd))))⟩
  let m := DiskModel.out (atPoint p x) (ContinuousMap.const (Disk n) (space (atPoint p y)).point)
    a k.curry (fun z => ContinuousMap.ext fun u => coneCylinder_zero (plusMap (atPoint p y)) (.inl (g (u,z))))
    (fun z => ContinuousMap.ext fun u => coneCylinder_one (plusMap (atPoint p y)) (.inl (g (u,z))))
  let K := (show C(space (atPoint p x),C(Disk n,space (atPoint p y))) from m.hom).uncurry
  refine (K.continuous.comp continuous_swap).congr ?_
  rintro ⟨u,z⟩
  revert z
  refine gen (atPoint p x) (P := fun z => K (z,u) = (ptMap (f u).map).map z)
    rfl (fun _ => rfl) (fun t v => congrArg (line (atPoint p y) t) (h u v).symm)

include hs in
lemma matching {R : Maps (atSet p (nextSk X n)) (diskSphere p c)} (e : N.c i = c.val)
    (hR : ∀ y, R.map ((newMap p c).map y) = M.projection.map y)
    (u : Disk n) (z : (CellPages.F p (point _ j)).total) :
    (travel J s R).map ((pair p (point _ j) (NormalDisk.edge (N.D.param i u))).map z) =
      M.reduce.map ((pair p (point n c) (full u)).map
        ((ptMap (fibreSquare N J s i M e hs u).map).map z)) := by
  refine (pieceAt (R := R) N J s hs i e u z M.projection hR (onPiece N J s i e hs u)
    (fun _ => rfl) (fun _ => rfl)).trans (congrArg M.reduce.map ?_)
  revert z
  refine gen (atPoint p (point _ j)) (P := fun z =>
    (M.rear (whole n)).map ((ptMap (onPiece N J s i e hs u).map).map z) =
      (pair p (point n c) (full u)).map ((ptMap (fibreSquare N J s i M e hs u).map).map z))
    rfl (fun _ => rfl) ?_
  intro t y
  exact congrArg (line (subProj (constantDisk p c) (whole n)) t)
    (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (M.backward (allLines N J s i e hs (u,y))) rfl))))

lemma reverseAtCenter {x : X} (d : CellAt X n) (D : ChartModel p d)
    (y : C(fibre p x,pullTotal p (chart n d))) (hy : ∀ z, (y z).val.1 = ULift.up (origin n))
    (w w' : Square (atPoint p x) (atPoint p (point n d)))
    (γ : Path x (point n d)) (hw : Along p γ w)
    (hw' : ∀ z, (w.total z).val = (y z).val.2)
    (he : ∀ z, (w'.total z).val = (D.back.total (y z)).val.2) :
    ∃ δ : Path x (point n d), Along p δ w' := by
  obtain ⟨H,h₀,h,h₁⟩ := hw
  obtain ⟨_,K,k₀,k,k₁⟩ := D.returnAlong
  let α := fun z : fibre p x =>
    (show Path z.val (y z).val.2 from
      ⟨⟨fun t => H (t,z),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        h₀ z,(h₁ z).trans (hw' z)⟩)
  let β := fun z : fibre p x =>
    (show Path (y z).val.2 (w'.total z).val from
      ⟨⟨fun t => K (t,y z),K.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        k₀ _,(k₁ _).trans (he z).symm⟩)
  let W : C(I × fibre p x,Y) := ⟨fun z => ((α z.2).trans (β z.2)) z.1,
    (Path.trans_continuous_family α (H.continuous.comp continuous_swap)
      β (K.continuous.comp (continuous_snd.prodMk (y.continuous.comp continuous_fst)))).comp continuous_swap⟩
  refine ⟨γ.trans (spoke n d.val (origin n)).symm,
    W,fun z => ((α z).trans (β z)).source,?_,fun z => ((α z).trans (β z)).target⟩
  intro t z
  change p (((α z).trans (β z)) t) = (γ.trans (spoke n d.val (origin n)).symm) t
  erw [Path.trans_apply,Path.trans_apply]
  split
  · exact h _ _
  · have step (u : I) : p (K (u,y z)) = (spoke n d.val (origin n)).symm u := by
      rw [k,hy]
      rfl
    exact step _
include hs in
lemma centerPath (e : N.c i = c.val) (follows_s : follows p j N s) :
    ∃ γ : Path (point _ j) (point n c),
      Along p γ (fibreSquare N J s i M e hs (origin n)) := by
  have hc : targetCell j N i = c := Subtype.ext e
  subst c
  obtain ⟨v,hv,ev⟩ := J.radial (ULift.up (foot j N i))
  obtain ⟨w,hw0,hw⟩ := alongRoute p j N i s v follows_s hv
  let a := allLines N J s i (c := targetCell j N i) rfl hs
  let d := targetCell j N i
  let y := fun z : fibre p (point _ j) => a (origin n,z)
  have hy : Continuous y := a.continuous.comp (continuous_const.prodMk continuous_id)
  have hw' (z) : (w.total z).val = (y z).val.2 := by
    refine (hw z).trans (congrArg (fun u => (s.total u).val.2) ?_)
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
      (J.forward (overConstant p j (ULift.up (foot j N i)) z)).symm (ev z))))
  exact reverseAtCenter d M ⟨y,hy⟩ (fun _ => rfl) w (fibreSquare N J s i M rfl hs (origin n)) (route N i) hw0 hw' (fun _ => rfl)
end Geometry

open JointTopology.Homotopy.HAttachBoundary (Ori Signs)
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open _root_.IndexGeometry.TOP08.CellPages.ThomIncidence.Skeleton.Geometry

variable [Finite (Σ n, Cell X n)]

lemma entry (hp : Fibration p)
    {e : Reading O L p l b n} (he : projected O L p l b n e)
    (J : ChartModel p j) (M : ChartModel p c)
    (ω : ∀ n, DiskOrientation.{u} n)
    (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
    (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
    (η : ∀ n, Ori n) (hη : ∀ n, Ordinary.Matches (η n) (ω n)) :
    ∃ E : NormalEntry O p l b η n j c,
      (∑ i, if E.A.c i = c.val then E.w i else 0) =
        (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) c ∧
      ∀ z, post O (src (NormalDisk.a l b n)) E.h
        ((M.changeDisk O (NormalDisk.a l b n) (NormalDisk.t l b n)).symm
          (e (faceQuotient O L p l b n j (J.changeDisk O (NormalDisk.a l b (n+1)) (NormalDisk.t l b (n+1)) z)) c)) =
        induced O E.r (NormalDisk.a l b n) (NormalDisk.t l b n)
          (connecting O L (NormalDisk.v p (n+1) (point _ j)) _ _ _ _ (NormalDisk.step l b n) z) := by
  obtain ⟨r,N,w,s,hw,hs,hf,eq⟩ := signedDeformation p j O L l b hp (η (n+1)) (fun _ => η n)
    (hη _).1 (fun _ => (hη _).1)
  obtain ⟨R,hR⟩ := (attachment p n).supported (i := c) (q := M.projection) M.compareDisk
  let m := NormalDisk.t l b n
  let a := NormalDisk.a l b n
  let k := M.strict O m
  have supp : Attachment.Supported (A := fun d : CellAt X n => atSet (onDisk p d) (whole n)) (advance p (-(n : ℤ))) (fun d => newMap p d) c M.projection R := hR
  choose paths along using fun i (h : N.c i = c.val) => centerPath N J s hs i M h hf
  let E : NormalEntry O p l b η n j c :=
    { count := r
      A := N
      w := w
      signs := hw
      T := diskSphere p c
      Q := M.reduce
      kills := M.model.kills
      h := k.toMap
      onIncl := k.onIncl
      onCyl := k.onCyl
      injective := (k.toComparison.iso O (src a)).injective
      r := travel J s R
      rest := rest (c := c) (q := M.projection) (R := R) N J s hs supp
      other := fun i => other (c := c) (q := M.projection) (R := R) N J s hs supp i
      f := fun i h u => ptMap (fibreSquare N J s i M h hs u).map
      continuous := fun i h => joint (action N J s i M h hs)
        (fibreSquare N J s i M h hs) (fun _ _ => rfl)
      piece := fun i h => matching (R := R) N J s hs i M h supp.self
      path := paths
      square := fun i h => fibreSquare N J s i M h hs (origin n)
      along := along
      center := fun _ _ => rfl }
  refine ⟨E,?_,?_⟩
  · rw [Ordinary.coefficients j N ω B hB η hη w hw c]
    apply Finset.sum_congr rfl
    intro i _
    change (if N.c i = c.val then w i else 0) = _
    simp only [Ordinary.idx,Subtype.ext_iff]
  intro z
  erw [eq,faceCalc O L l b s,ChartModel.pushBoundary O L l b z J]
  let y := connecting O L (NormalDisk.v p (n+1) (point _ j)) _ _ _ _ (NormalDisk.step l b n) z
  let f := J.front (rim (n+1))
  let g := ptMap (raisedFace s).map
  let x := induced O g a m (induced O f a m y)
  have pr := (attachment p n).projectStrict O a m (fun d =>
    (existsCollar _ (ThomLocalComparison.pullFib hp (chart n d))).some)
    (e := e) (q := M.projection) (r := R) he c hR (M.projectedCollapse O m) x
  exact (post_comp O (src a) k.toMap (M.radialStages O m).choose.inv _).trans
    (pr.trans ((congrArg (induced O R a m) (inducedComposite O f g a m y)).trans
      (inducedComposite O (comp g f) R a m y)))

variable (A : ∀ n (i : CellAt X n), ChartModel p i)
def readDisk (n : ℕ) (i : CellAt X n) :
    diskCh O p l b n i ≃+ NormalDisk.K p O l b n (point n i) :=
  ((A n i).changeDisk O _ _).symm

def readFamily (n : ℕ) := AddEquiv.piCongrRight (readDisk O l b A n)

omit [Finite (Σ n, Cell X n)] in
lemma readDisk_single (n : ℕ) (j : CellAt X n) (z : NormalDisk.K p O l b n (point n j)) :
    (readFamily O l b A n).symm (Pi.single j z) =
      Pi.single j ((readDisk O l b A n j).symm z) := by
  funext i
  change (readDisk O l b A n i).symm
    ((Pi.single j z : ∀ c : CellAt X n, NormalDisk.K p O l b n (point n c)) i) = _
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
end Skeleton

open Skeleton
theorem prove_normalForm : normalForm.{u} := by
  intro O P L X U V _ _ p q k l hp hq op oq ω B hB b R N hN
  choose η hη using fun n => Ordinary.matchingOrientation n (ω n)
  let A := fun n (i : CellAt X n) => (chartModel q i hq.1).some
  obtain ⟨e,he⟩ := readings O P L q l b hq.1
  obtain ⟨d,hd⟩ := differential O L q l b R e he
  refine ⟨η,fun n => (d n).trans (readFamily O l b A n),fun n => (hη n).1,?_⟩
  intro n j c
  obtain ⟨E,hw,h⟩ := entry O L l b hq.1 (e := e n) (he n).1 (A _ j) (A _ c) ω B hB η hη
  refine ⟨E,hw,fun z => ?_⟩
  simp only [AddEquiv.trans_apply,AddEquiv.symm_trans_apply,readDisk_single,hd]
  exact h z

end IndexGeometry.TOP08.CellPages.ThomIncidence
end
