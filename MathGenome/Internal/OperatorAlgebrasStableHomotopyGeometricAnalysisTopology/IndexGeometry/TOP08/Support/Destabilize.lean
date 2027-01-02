import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Destabilize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreEvaluation

noncomputable section
open scoped unitInterval
namespace IndexGeometry.TOP08.Destabilize
open ThomFamily FibreEvaluationSpec SectionModel FibreStableCone DestabilizeSpec
open FibreSectionModel.Layer (descend sumMap fromLat trJoin trComp lat_ind)
open FibreFilteredPairing.Transport (height shrink same start squeeze)
open CellPages (radiusZero radiusOne)
universe u
variable {X U V : TopCat.{u}} {D E F : Sectioned X}
set_option maxHeartbeats 900000

def collapse (D : Sectioned X) : Maps (fibreCone D.proj) D.suspend := by
  let a : C(X ⊕ X,D.suspend.total) := ⟨Sum.elim D.suspend.sec D.suspend.sec,
    continuous_sumElim.mpr ⟨D.suspend.sec.continuous,D.suspend.sec.continuous⟩⟩
  refine ⟨⟨Quot.lift (Sum.elim a D.latitude) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨a.continuous,D.latitude.continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
  · intro _ _ h
    cases h with
    | bottom z => exact lat0 z
    | top z => exact lat1 z
  · intro z
    induction z using Quot.ind with
    | _ z => rcases z with (x|x)|⟨t,v⟩ <;> rfl

namespace Meridian
variable (p : C(U,X))
local notation "D₀" => fibreCone p
local notation "W" => fibreCone (Sectioned.proj (fibreCone p))

def d (s t : I) : ℝ := t.val * (1+s.val) - s.val
def h (s : I) (z : (fibreCone p).total) : ℝ := s.val + 4 * (height p z).val - 4
def a (s t : I) (z : (fibreCone p).total) := clip (max (-d s t) (h p s z))
def b (s t : I) (z : (fibreCone p).total) := clip (max (d s t) (h p s z))

lemma high (s : I) (z : (fibreCone p).total) (hz : 0 < h p s z) :
    shrink p (s,z) = (fibreCone p).sec ((fibreCone p).proj z) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,v⟩
    · change 0 < s.val + 4 * (0 : I).val - 4 at hz
      simp at hz
      linarith [s.property.2]
    · rfl
    · change 0 < s.val + 4 * t.val - 4 at hz
      have e : squeeze s t = 1 := by
        unfold squeeze
        apply Subtype.ext
        simp [Set.projIcc]
        rw [min_eq_left (by nlinarith [s.property.1,s.property.2] : 1 ≤ t.val + s.val * (t.val - 2⁻¹)), max_eq_right zero_le_one]
      change radius p (squeeze s t,v) = _
      rw [e]
      exact radiusOne p v

/-- Traverse the section meridian backwards and then the squeezed radius. The height cutoff contracts the backtracking path at the pole. -/
def slide (s t : I) (z : (fibreCone p).total) :=
  if d s t ≤ 0 then
    radius (fibreCone p).proj (a p s t z,(fibreCone p).sec ((fibreCone p).proj z))
  else radius (fibreCone p).proj (b p s t z,shrink p (s,z))

lemma seam (s t : I) (z : (fibreCone p).total) (e : d s t = 0) :
    radius (fibreCone p).proj (a p s t z,(fibreCone p).sec ((fibreCone p).proj z)) =
    radius (fibreCone p).proj (b p s t z,shrink p (s,z)) := by
  unfold a b
  rw [e,neg_zero]
  by_cases hz : 0 < h p s z
  · rw [high p s z hz]
  rw [max_eq_left (le_of_not_gt hz),clip_zero,radiusZero,radiusZero,same,Sectioned.law]

def motion : C(I × I × (fibreCone p).total,(fibreCone (fibreCone p).proj).total) :=
  ⟨fun z => slide p z.1 z.2.1 z.2.2,by
    unfold slide
    apply Continuous.if_le
    · unfold a h d clip; fun_prop
    · unfold b h d clip; fun_prop
    · unfold d; fun_prop
    · exact continuous_const
    · intro z e; exact seam p _ _ _ e⟩

lemma hle (s : I) (z : (D₀).total) : h p s z ≤ s.val := by
  unfold h
  linarith [(height p z).property.2]

lemma bottom (s : I) (z : (D₀).total) :
    slide p s 0 z = radius (D₀).proj (s,(D₀).sec ((D₀).proj z)) := by
  have e : d s 0 = -s.val := by simp [d]
  unfold slide a
  rw [e,ite_eq_left (neg_nonpos.mpr s.property.1),neg_neg,max_eq_left (hle p s z),clip_val]

lemma top (s : I) (z : (D₀).total) :
    slide p s 1 z = (W).sec ((D₀).proj z) := by
  have e : d s 1 = 1 := by simp [d]
  unfold slide b
  rw [e,ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0),max_eq_left ((hle p s z).trans s.property.2),
    clip_one,radiusOne,same]

lemma pole (s t : I) (x : X) :
    slide p s t ((D₀).sec x) = radius (D₀).proj (s,(D₀).sec x) ∨
    ∃ u, slide p s t ((D₀).sec x) = radius (D₀).proj (u,(D₀).sec x) ∧ s.val ≤ u.val := by
  have e : h p s ((D₀).sec x) = s.val := by
    change s.val + 4 * (1:I).val - 4 = _
    simp
  have el : -d s t ≤ s.val := by unfold d; nlinarith [t.property.1,s.property.1]
  have er : d s t ≤ 1 := by unfold d; nlinarith [t.property.2,s.property.1]
  unfold slide a b
  rw [e,max_eq_right el,clip_val]
  split
  · exact .inl rfl
  · exact .inr ⟨⟨max (d s t) s.val,le_max_of_le_right s.property.1,max_le er s.property.2⟩,
      congrArg (fun u => radius (D₀).proj (u,(D₀).sec x)) (clip_val ⟨max (d s t) s.val,le_max_of_le_right s.property.1,max_le er s.property.2⟩),le_max_right _ _⟩

lemma first (t : I) (z : (D₀).total) : slide p 0 t z = radius (D₀).proj (t,z) := by
  have e : d 0 t = t.val := by simp [d]
  have ht : h p 0 z ≤ t.val := (hle p 0 z).trans t.property.1
  unfold slide
  split
  · rename_i he
    rw [seam p _ _ _ (le_antisymm he (e.symm ▸ t.property.1))]
    unfold b
    rw [e,max_eq_left ht,clip_val,start]
  · unfold b
    rw [e,max_eq_left ht,clip_val,start]

lemma proj (s t : I) (z : (D₀).total) : (W).proj (slide p s t z) = (D₀).proj z := by
  unfold slide
  split
  · rfl
  · exact same p s z

lemma lastPole (t : I) (x : X) : slide p 1 t ((D₀).sec x) = (W).sec x := by
  rcases pole p 1 t x with e|⟨u,e,h⟩
  · exact e.trans (radiusOne _ _)
  · have hu : u = 1 := Subtype.ext (le_antisymm u.property.2 h)
    rw [hu] at e
    exact e.trans (radiusOne _ _)

def back : Maps (D₀).suspend W :=
  fromLat D₀ W ⟨fun z => slide p 1 z.1 z.2,
    (motion p).continuous.comp (continuous_const.prodMk continuous_id)⟩
    (fun z => (bottom p 1 z).trans (radiusOne _ _)) (top p 1) (lastPole p) (proj p 1)

lemma left : Track (ident W) (comp (back p) (collapse D₀)) := by
  let lo : C(I × X,(W).total) := ⟨fun z => radius (D₀).proj (z.1,(D₀).sec z.2),
    (radius (D₀).proj).continuous.comp (continuous_fst.prodMk ((D₀).sec.continuous.comp continuous_snd))⟩
  let hi : C(I × X,(W).total) := ⟨fun z => (W).sec z.2,(W).sec.continuous.comp continuous_snd⟩
  let H := descend (r := FibreConeRel (D₀).proj) (sumMap (sumMap lo hi) (motion p)) (by
    intro s _ _ e
    cases e with
    | bottom z => exact bottom p s z
    | top z => exact top p s z)
  refine ⟨H,?_,?_,?_,fun _ _ => rfl,fun _ _ e => e.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · exact radiusZero (D₀).proj ((D₀).sec x)
      · rfl
      · exact first p t v
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · exact radiusOne (D₀).proj ((D₀).sec x)
      · rfl
      · rfl
  · intro s z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · rfl
      · rfl
      · exact proj p s t v

lemma right : Track (ident (D₀).suspend) (comp (collapse D₀) (back p)) := by
  let K := (collapse D₀).map.comp (motion p)
  let H := descend (r := (D₀).SuspRel)
    (sumMap ((D₀).suspend.sec.comp (⟨Prod.snd,continuous_snd⟩ : C(I × X,X))) K) (by
      intro s _ _ e
      cases e with
      | left z => exact (congrArg (collapse D₀).map (bottom p s z)).trans (axis D₀ _ _)
      | right z => exact congrArg (collapse D₀).map (top p s z)
      | axis t x =>
        rcases pole p s t x with e|⟨u,e,_⟩
        · exact (congrArg (collapse D₀).map e).trans (axis D₀ s x)
        · exact (congrArg (collapse D₀).map e).trans (axis D₀ u x))
  exact ⟨H,lat_ind D₀ (fun _ => rfl) (fun t z => congrArg (collapse D₀).map (first p t z)),
    lat_ind D₀ (fun _ => rfl) (fun _ _ => rfl),
    fun s => lat_ind D₀ (fun _ => rfl) (fun t z =>
      ((collapse D₀).over _).trans (proj p s t z)),fun _ _ => rfl,fun _ _ e => e.elim⟩
end Meridian

structure Iso (D E : Sectioned X) where
  toMap : Maps D E
  inv : Maps E D
  left : Track (ident D) (comp inv toMap)
  right : Track (ident E) (comp toMap inv)

theorem reflTr (f : Maps D E) : Track f f :=
  FibreEvaluation.track_iff.mpr (.refl _ ⟨f.over,f.based,f.vanishes⟩)

theorem revTr {f g : Maps D E} (h : Track f g) : Track g f :=
  FibreEvaluation.track_iff.mpr (FibreEvaluation.track_iff.mp h).symm

def Iso.trans (a : Iso D E) (b : Iso E F) : Iso D F :=
  ⟨comp b.toMap a.toMap,comp a.inv b.inv,
    trJoin a.left (trComp b.left a.inv a.toMap),
    trJoin b.right (trComp a.right b.toMap b.inv)⟩

lemma up_comp (f : Maps D E) (g : Maps E F) :
    up (comp g f) = comp (up g) (up f) := by
  apply extLat
  intro t z
  rw [up_lat]
  change _ = (up g).map ((up f).map _)
  rw [up_lat,up_lat]
  rfl

lemma up_id (D : Sectioned X) : up (ident D) = ident D.suspend :=
  extLat fun t z => up_lat (ident D) t z

lemma upInv (f : Maps D E) (g : Maps E D) (h : Track (ident D) (comp g f)) :
    Track (ident D.suspend) (comp (up g) (up f)) := by
  rw [← up_comp,← up_id]
  exact track_up h (up_lat _) (up_lat _)

def Iso.susp (a : Iso D E) : Iso D.suspend E.suspend :=
  ⟨up a.toMap,up a.inv,upInv _ _ a.left,upInv _ _ a.right⟩

def arc (p : C(U,X)) : Iso (fibreCone (fibreCone p).proj) (fibreCone p).suspend :=
  ⟨collapse _,Meridian.back p,Meridian.left p,Meridian.right p⟩

variable (p : C(U,X)) (q : C(V,X)) (k l : ℕ)

def arcFamily : ∀ n, Iso (Family p (n+1)) (Family p n).suspend
  | 0 => arc p
  | n+1 => arc (Family p n).proj

lemma arcMap (n : ℕ) : (arcFamily p n).toMap = collapse (Family p n) := by
  cases n <;> rfl

def compare : ∀ n, Iso (Family p n) (Norm p n)
  | 0 => ⟨ident _,ident _,reflTr _,reflTr _⟩
  | n+1 => (arcFamily p n).trans (compare n).susp

def comparison : Comparison (fibreCone p) where
  map n := (compare p n).toMap
  start := rfl
  bottom n x := by
    change (up (compare p n).toMap).map ((arcFamily p n).toMap.map _) = _
    rw [arcMap]
    exact (up (compare p n).toMap).based x
  side n t z := by
    change (up (compare p n).toMap).map ((arcFamily p n).toMap.map _) = _
    rw [arcMap]
    exact up_lat _ t z

def align : ∀ n, Iso (Family p (l+n)) (stage (Norm p l) n)
  | 0 => compare p l
  | n+1 => (arcFamily p (l+n)).trans (align n).susp

def aligned : Aligned p l where
  map n := (align p l n).toMap
  initial := ⟨comparison p,rfl⟩
  bottom n x := by
    change (up (align p l n).toMap).map ((arcFamily p (l+n)).toMap.map _) = _
    rw [arcMap]
    exact (up (align p l n).toMap).based x
  side n t z := by
    change (up (align p l n).toMap).map ((arcFamily p (l+n)).toMap.map _) = _
    rw [arcMap]
    exact up_lat _ t z

def rise (f : Free D E) : Maps (fibreCone D.proj) (fibreCone E.proj) :=
  CellPages.coneMap f.map f.over

lemma freeTrack {f g : Maps D E} (e : Track f g) : hom (forget f) (forget g) := by
  obtain ⟨H,a,b,c,_⟩ := e
  exact ⟨⟨⟨H,a,b⟩,c⟩⟩

lemma riseTrack {f g : Free D E} (e : hom f g) : Track (rise f) (rise g) := by
  obtain ⟨H⟩ := e
  let b : C(I × X,(fibreCone E.proj).total) :=
    ⟨fun z => centre E.proj z.2,(centre E.proj).continuous.comp continuous_snd⟩
  let c : C(I × X,(fibreCone E.proj).total) :=
    ⟨fun z => (fibreCone E.proj).sec z.2,(fibreCone E.proj).sec.continuous.comp continuous_snd⟩
  let v : C(I × I × D.total,(fibreCone E.proj).total) :=
    ⟨fun z => radius E.proj (z.2.1,H (z.1,z.2.2)),(radius E.proj).continuous.comp
      (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let G := descend (r := FibreConeRel D.proj) (sumMap (sumMap b c) v) (by
    intro t _ _ r
    cases r with
    | bottom z => exact (radiusZero E.proj _).trans (congrArg (centre E.proj) (H.prop t z))
    | top z => exact (radiusOne E.proj _).trans (congrArg (fibreCone E.proj).sec (H.prop t z)))
  refine ⟨G,?_,?_,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · rfl
      · rfl
      · exact congrArg (fun u => radius E.proj (t,u)) (H.map_zero_left v)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,v⟩
      · rfl
      · rfl
      · exact congrArg (fun u => radius E.proj (t,u)) (H.map_one_left v)
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨s,v⟩
      · rfl
      · rfl
      · exact H.prop t v

lemma natural (f : Maps D E) :
    comp (collapse E) (rise (forget f)) = comp (up f) (collapse D) := by
  apply extMap
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,v⟩
    · exact ((up f).based x).symm
    · exact ((up f).based x).symm
    · exact (up_lat f t v).symm

abbrev RMap (n : ℕ) := Maps (Family p (l+n)) (Family q (k+n))
abbrev SMap (n : ℕ) := Maps (stage (Norm p l) n) (stage (Norm q k) n)
abbrev UMap (n : ℕ) := Free (Family p (l+n)) (Family q (k+n))

def encode (n : ℕ) (f : RMap p q k l n) : SMap p q k l n :=
  comp (align q k n).toMap (comp f (align p l n).inv)

def decode (n : ℕ) (f : SMap p q k l n) : RMap p q k l n :=
  comp (align q k n).inv (comp f (align p l n).toMap)

def matchesAt (n : ℕ) (f : RMap p q k l n) (g : SMap p q k l n) : Prop :=
  Track (comp (align q k n).toMap f) (comp g (align p l n).toMap)

lemma matchedEncode (n : ℕ) (f : RMap p q k l n) :
    matchesAt p q k l n f (encode p q k l n f) :=
  trComp (align p l n).left (comp (align q k n).toMap f) (ident _)

lemma matchedDecode (n : ℕ) (g : SMap p q k l n) :
    matchesAt p q k l n (decode p q k l n g) g :=
  revTr (trComp (align q k n).right (ident _) (comp g (align p l n).toMap))

lemma matchEncode (n : ℕ) {f : RMap p q k l n} {g : SMap p q k l n}
    (h : matchesAt p q k l n f g) : Track (encode p q k l n f) g :=
  trJoin (trComp h (ident _) (align p l n).inv)
    (revTr (trComp (align p l n).right g (ident _)))

lemma matchDecode (n : ℕ) {f : RMap p q k l n} {g : SMap p q k l n}
    (h : matchesAt p q k l n f g) : Track f (decode p q k l n g) :=
  trJoin (trComp (align q k n).left (ident _) f)
    (trComp h (align q k n).inv (ident _))

lemma matchUp (n : ℕ) {f : RMap p q k l n} {g : SMap p q k l n}
    (h : matchesAt p q k l n f g) :
    matchesAt p q k l (n+1) (rise (forget f)) (up g) := by
  have t := track_up h (up_lat _) (up_lat _)
  rw [up_comp,up_comp] at t
  change Track
    (comp (comp (up (align q k n).toMap) (arcFamily q (k+n)).toMap) (rise (forget f)))
    (comp (up g) (comp (up (align p l n).toMap) (arcFamily p (l+n)).toMap))
  rw [arcMap,arcMap]
  change Track (comp (up (align q k n).toMap)
    (comp (collapse _) (rise (forget f)))) _
  rw [natural]
  exact trComp t (ident _) (collapse _)

def freeClass (n : ℕ) (f : UMap p q k l n) : Classes p q k l := Quot.mk _ ⟨n,f⟩
def stableClass (n : ℕ) (f : SMap p q k l n) : DestabilizeSpec.Sections p q k l :=
  cls (D := Norm p l) (E := Norm q k) n f

lemma raiseFree (n : ℕ) (f : UMap p q k l n) :
    freeClass p q k l n f = freeClass p q k l (n+1) (forget (rise f)) :=
  Quot.sound (.raise (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl))

lemma raiseStable (n : ℕ) (g : SMap p q k l n) :
    stableClass p q k l n g = stableClass p q k l (n+1) (up g) :=
  Quot.sound (.raise (up_lat _))

lemma encodeUp (n : ℕ) (f : RMap p q k l n) :
    stableClass p q k l n (encode p q k l n f) =
    stableClass p q k l (n+1) (encode p q k l (n+1) (rise (forget f))) :=
  (raiseStable p q k l n _).trans (Quot.sound (.track
    (revTr (matchEncode p q k l _ (matchUp p q k l n (matchedEncode p q k l n f))))))

lemma freeExt {f g : Free D E} (h : f.map = g.map) : f = g := by
  cases f; cases g; congr


def toStable : Classes p q k l → DestabilizeSpec.Sections p q k l :=
  Quot.lift (fun r => stableClass p q k l (r.1+1) (encode p q k l _ (rise r.2))) (by
    intro _ _ h
    cases h with
    | @track n f g h =>
      exact Quot.sound (.track (trComp (riseTrack h) (align q k (n+1)).toMap
        (align p l (n+1)).inv))
    | @raise n f g a b c =>
      have e : g = forget (rise f) := by
        have m : g.map = (rise f).map := by
          apply ContinuousMap.ext
          intro z
          change (fibreCone (Family p (l+n)).proj).total at z
          induction z using Quot.ind with
          | _ z =>
            rcases z with (x|x)|⟨t,v⟩
            · exact a x
            · exact b x
            · exact c t v
        exact freeExt m
      subst g
      exact encodeUp p q k l (n+1) (rise f))

def toFree : DestabilizeSpec.Sections p q k l → Classes p q k l :=
  Quot.lift (fun r => freeClass p q k l r.1 (forget (decode p q k l _ r.2))) (by
    intro _ _ h
    cases h with
    | @track n f g h =>
      exact Quot.sound (.track (freeTrack (trComp h (align q k n).inv (align p l n).toMap)))
    | @raise n f g h =>
      have e : g = up f := extLat fun t z => (h t z).trans (up_lat f t z).symm
      subst g
      exact (raiseFree p q k l n _).trans (Quot.sound (.track (freeTrack
        (matchDecode p q k l _ (matchUp p q k l n (matchedDecode p q k l n f)))))))

/-- One unreduced suspension turns a free map or track into a based one. Iterated meridian collapse then compares the two direct limits. -/
def equivalence : Classes p q k l ≃ DestabilizeSpec.Sections p q k l where
  toFun := toStable p q k l
  invFun := toFree p q k l
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ r =>
      obtain ⟨n,f⟩ := r
      exact (Quot.sound (.track (freeTrack (revTr
        (matchDecode p q k l _ (matchedEncode p q k l (n+1) (rise f))))))).trans
        (raiseFree p q k l n f).symm
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ r =>
      obtain ⟨n,g⟩ := r
      exact (encodeUp p q k l n (decode p q k l n g)).symm.trans
        (Quot.sound (.track (matchEncode p q k l n (matchedDecode p q k l n g))))

theorem comparisonFormula (n : ℕ) (f : UMap p q k l n) (g : SMap p q k l n)
    (h : ((aligned q k).map n |>.map.comp f.map).HomotopicWith
      (g.map.comp ((aligned p l).map n).map)
      (fun w => ∀ z, (stage (Norm q k) n).proj (w z) = (Family p (l+n)).proj z)) :
    equivalence p q k l (freeClass p q k l n f) = stableClass p q k l n g := by
  apply (equivalence p q k l).symm.injective
  rw [Equiv.symm_apply_apply]
  change freeClass p q k l n f = freeClass p q k l n (forget (decode p q k l n g))
  apply Quot.sound
  apply Step.track
  obtain ⟨H⟩ := h
  let b := align q k n
  obtain ⟨K,a,c,d,_⟩ := b.left
  let y : UMap p q k l n := ⟨(comp b.inv b.toMap).map.comp f.map,
    fun z => ((comp b.inv b.toMap).over _).trans (f.over _)⟩
  have t : hom f y := by
    refine ⟨⟨⟨⟨fun z => K (z.1,f.map z.2),K.continuous.comp
      (continuous_fst.prodMk (f.map.continuous.comp continuous_snd))⟩,
      fun z => a _,fun z => c _⟩,fun s z => (d s _).trans (f.over _)⟩⟩
  exact ContinuousMap.HomotopicWith.trans t
    ⟨⟨⟨b.inv.map.comp H.toContinuousMap,
      fun z => congrArg b.inv.map (H.map_zero_left z),
      fun z => congrArg b.inv.map (H.map_one_left z)⟩,
      fun s z => (b.inv.over _).trans (H.prop s z)⟩⟩

def Iso.symm (a : Iso D E) : Iso E D := ⟨a.inv,a.toMap,a.right,a.left⟩
lemma Iso.inverse (a : Iso D E) : DestabilizeSpec.inverse (forget a.toMap) :=
  ⟨forget a.inv,freeTrack (revTr a.left),freeTrack (revTr a.right)⟩

lemma raiseInverse (f : Free D E) (h : inverse f) : inverse (forget (rise f)) := by
  obtain ⟨g,h₁,h₂⟩ := h
  exact ⟨forget (rise g),freeTrack (CellPages.coneInverse f.map f.over g.map g.over h₁),
    freeTrack (CellPages.coneInverse g.map g.over f.map f.over h₂)⟩

lemma later (n : ℕ) (f : UMap p q k l n) (hf : inverse f) (m : ℕ) :
    ∃ j ≥ m, ∃ g : UMap p q k l j, inverse g ∧
      freeClass p q k l j g = freeClass p q k l n f := by
  induction m with
  | zero => exact ⟨n,Nat.zero_le _,f,hf,rfl⟩
  | succ m ih =>
    obtain ⟨j,hj,g,hg,e⟩ := ih
    exact ⟨j+1,Nat.succ_le_succ hj,forget (rise g),raiseInverse g hg,
      (raiseFree p q k l j g).symm.trans e⟩

lemma finiteIso (n : ℕ) (a : Iso (stage (Norm p l) n) (stage (Norm q k) n)) (m : ℕ) :
    ∃ j ≥ m, ∃ f : UMap p q k l j, inverse f ∧
      equivalence p q k l (freeClass p q k l j f) = stableClass p q k l n a.toMap := by
  let b := ((align p l n).trans a).trans (align q k n).symm
  obtain ⟨j,hj,f,hf,e⟩ := later p q k l n _ b.inverse m
  exact ⟨j,hj,f,hf,(congrArg (equivalence p q k l) e).trans
    ((equivalence p q k l).apply_symm_apply (stableClass p q k l n a.toMap))⟩

section Cone
open FibreCone FibreEvaluation
variable {D E F : Sectioned X}

def Null (D : Sectioned X) := Track (ident D) (nil D D ∅)
def IsIso (f : Maps D E) := ∃ a : Iso D E, a.toMap = f

lemma afterNil (f : Maps D E) (G : Sectioned X) :
    comp f (nil G D ∅) = nil G E ∅ := extMap fun _ => f.based _

lemma beforeNil (f : Maps D E) (G : Sectioned X) :
    comp (nil E G ∅) f = nil D G ∅ := extMap fun z => congrArg G.sec (f.over z)

lemma nullPost {f : Maps D E} (h : Track f (nil _ _ _)) (g : Maps E F) :
    Track (comp g f) (nil _ _ _) := by
  rw [← afterNil g D]
  exact trComp h g (ident _)

lemma nullPre {f : Maps D E} (h : Track f (nil _ _ _)) (g : Maps F D) :
    Track (comp f g) (nil _ _ _) := by
  rw [← beforeNil g E]
  exact trComp h (ident _) g

lemma coneNull (f : Maps D E) (hf : IsIso f) : Null (cone f) := by
  obtain ⟨a,rfl⟩ := hf
  let v := a.toMap
  have i : Track (comp (incl v) v) (nil _ _ _) :=
    ⟨cyl v,cyl0 v,cyl1 v,fun _ _ => rfl,cyl_axis v,fun _ _ h => h.elim⟩
  have j : Track (comp (ident _) (incl v)) (nil _ _ _) :=
    trJoin (trComp a.right (incl v) (ident _)) (nullPre i a.inv)
  obtain ⟨g,hg⟩ := Puppe.extension (incl v) (ident _) j
  obtain ⟨w,hw⟩ := factor v
  have b : Track (boundary v) (nil _ _ _) :=
    trJoin (trComp a.susp.left (ident _) (boundary v)) (nullPost (null_boundary v) (up a.inv))
  change Track (ident (cone v)) _
  rw [← hg]
  exact trJoin (trComp hw g (ident _)) (nullPost b (comp g w))

lemma halves (f : Maps D E) (g h : Maps E D)
    (a : Track (ident D) (comp g f)) (b : Track (ident E) (comp f h)) : IsIso f := by
  have e : Track g h := trJoin (trComp b g (ident _)) (revTr (trComp a (ident _) h))
  exact ⟨⟨f,h,trJoin a (trComp e (ident _) f),b⟩,rfl⟩

/-- Extend the identity across the cone of the boundary for a left inverse. Lifting along the second boundary gives a right inverse. -/
lemma upIso (f : Maps D E) (hc : Null (cone f)) : IsIso (up f) := by
  have b : Track (comp (ident _) (boundary f)) (nil _ _ _) :=
    nullPost hc (boundary f)
  obtain ⟨g,hg⟩ := Puppe.extension (boundary f) (ident _) b
  have i : Track (comp (incl f) (ident _)) (nil _ _ _) := nullPre hc (incl f)
  obtain ⟨r,hr⟩ := CovariantLift.lift_boundary (incl f) (ident _) i
  rw [up_id] at hr
  refine halves (up f) (comp g (Puppe.rotate f))
    (comp (comp (reverse (ident D.suspend)) (collapseTwice f)) r) ?_ ?_
  · rw [← hg]
    exact trComp (Puppe.rotation f) g (ident _)
  · exact trJoin (revTr hr) (trComp (double_boundary f) (ident _) r)
end Cone

section Patch
open CellPages.SectionIncidence Set Topology
variable {D : Sectioned X}

def sub (A : Set X) : C(TopCat.of A,X) := ⟨Subtype.val,continuous_subtype_val⟩

lemma patch [T4Space X] {x : X} (A : Set X) (ha : IsClosed A) (hx : A ∈ 𝓝 x)
    (hn : Null (rebase (sub A) D)) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ ∃ f : Maps D D, Track (ident D) f ∧
      ∀ z, D.proj z ∈ B → f.map z = D.sec (D.proj z) := by
  classical
  obtain ⟨B,hB,hxB,hBA⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hx))
  obtain ⟨r,hr,hr',hrI⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hxB (disjoint_compl_left.mono_right hBA)
  let w : C(X,I) := ⟨fun y => ⟨r y,hrI y⟩,r.continuous.subtype_mk _⟩
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := hn
  let G (z : I × D.total) : D.total :=
    if h : D.proj z.2 ∈ A then
      (H (z.1 * w (D.proj z.2),⟨(⟨D.proj z.2,h⟩,z.2),rfl⟩)).val.2 else z.2
  have free (z : I × D.total) (hz : D.proj z.2 ∉ interior A) : G z = z.2 := by
    unfold G
    split
    · have e : w (D.proj z.2) = 0 := Subtype.ext (hr hz)
      rw [e,mul_zero]; erw [h₀]
      rfl
    · rfl
  have c : Continuous G := by
    let π := D.proj.comp (ContinuousMap.snd : C(I × D.total,D.total))
    have c₁ : ContinuousOn G (π ⁻¹' A) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g : C(π ⁻¹' A,(rebase (sub A) D).total) :=
        ⟨fun z => ⟨(⟨D.proj z.val.2,z.property⟩,z.val.2),rfl⟩,
          (((D.proj.continuous.comp continuous_subtype_val.snd).subtype_mk _).prodMk
            continuous_subtype_val.snd).subtype_mk _⟩
      refine (show Continuous (fun z : π ⁻¹' A =>
        (H (z.val.1 * w (π z.val),g z)).val.2) by fun_prop).congr ?_
      intro z
      change _ = G z.val
      unfold G
      rw [dite_eq_left (show D.proj z.val.2 ∈ A from z.property)]
      rfl
    have c₂ : ContinuousOn G (π ⁻¹' (interior A)ᶜ) :=
      continuous_snd.continuousOn.congr (fun z hz => free z hz)
    have e : π ⁻¹' A ∪ π ⁻¹' (interior A)ᶜ = univ :=
      eq_univ_of_forall fun z => or_iff_not_imp_left.mpr fun h h' => h (show π z ∈ A from interior_subset h')
    exact continuousOn_univ.mp (e ▸ c₁.union_of_isClosed c₂ (ha.preimage π.continuous)
      (isOpen_interior.isClosed_compl.preimage π.continuous))
  have overG (s : I) (z : D.total) : D.proj (G (s,z)) = D.proj z := by
    unfold G
    split
    · rename_i h
      let y : (rebase (sub A) D).total := ⟨(⟨D.proj z,h⟩,z),rfl⟩
      exact (H (s * w (D.proj z),y)).property.symm.trans (congrArg (sub A) (ho _ y))
    · rfl
  have based (s : I) (x : X) : G (s,D.sec x) = D.sec x := by
    by_cases h : x ∈ A
    · let y : A := ⟨x,h⟩
      unfold G
      rw [dite_eq_left (show D.proj (D.sec x) ∈ A by rwa [D.law])]
      have e : (⟨(⟨D.proj (D.sec x),by rwa [D.law]⟩,D.sec x),rfl⟩ :
          (rebase (sub A) D).total) = (rebase (sub A) D).sec y :=
        Subtype.ext (Prod.ext (Subtype.ext (D.law x)) rfl)
      simp only [e,hs]
      rfl
    · exact free _ (by change D.proj (D.sec x) ∉ _; rw [D.law]; exact fun e => h (interior_subset e))
  let f : Maps D D := ⟨⟨fun z => G (1,z),c.comp (continuous_const.prodMk continuous_id)⟩,
    overG 1,based 1,fun _ h => h.elim⟩
  refine ⟨interior B,isOpen_interior,mem_interior_iff_mem_nhds.mpr hB,f,
    ⟨⟨G,c⟩,?_,fun _ => rfl,overG,based,fun _ _ h => h.elim⟩,?_⟩
  · intro z
    change G (0,z) = z
    unfold G
    split
    · rw [zero_mul]; erw [h₀]; rfl
    · rfl
  · intro z hz
    have hb : D.proj z ∈ B := interior_subset hz
    have e : w (D.proj z) = 1 := Subtype.ext (hr' hb)
    change G (1,z) = _
    unfold G
    rw [dite_eq_left (interior_subset (hBA hb)),e,one_mul]; erw [h₁]
    rfl

/-- Compose finitely many supported deformations. Each later map preserves the section values already reached. -/
theorem globalNull [CompactSpace X] [T2Space X]
    (hl : ∀ x : X, ∃ A ∈ 𝓝 x, IsClosed A ∧ Null (rebase (sub A) D)) : Null D := by
  classical
  have aux (x : X) : ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ ∃ f : Maps D D, Track (ident D) f ∧
      ∀ z, D.proj z ∈ B → f.map z = D.sec (D.proj z) := by
    obtain ⟨A,ha,hc,n⟩ := hl x
    exact patch A hc ha n
  choose B o b f t h using aux
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover B o
    (fun x _ => mem_iUnion.mpr ⟨x,b x⟩)
  have step (T : Finset X) : ∃ g : Maps D D, Track (ident D) g ∧
      ∀ z, D.proj z ∈ ⋃ i ∈ T, B i → g.map z = D.sec (D.proj z) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨ident D,reflTr _,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨comp (f x) g,trJoin hg (trComp (t x) (ident _) g),?_⟩
      intro z hz
      change (f x).map (g.map z) = _
      rw [Finset.set_biUnion_insert] at hz
      rcases hz with hx|hx
      · exact (h x _ (by rwa [g.over])).trans (congrArg D.sec (g.over z))
      · rw [e z hx,MapRel.based]
  obtain ⟨g,hg,e⟩ := step S
  have eg : g = nil D D ∅ := extMap fun z => e z (hS (mem_univ _))
  rw [eg] at hg; exact hg
end Patch

section BaseChange
open CellPages.SectionIncidence FibreCone
variable {Y : TopCat.{u}} {D E : Sectioned X} (r : C(Y,X)) (f : Maps D E)

def pullMap : Maps (rebase r D) (rebase r E) where
  map := ⟨fun z => ⟨(z.val.1,f.map z.val.2),z.property.trans (f.over _).symm⟩,
    (continuous_subtype_val.fst.prodMk (f.map.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩
  «over» _ := rfl
  based _ := Subtype.ext (Prod.ext rfl (f.based _))
  vanishes _ h := h.elim

def coneForward : Maps (cone (pullMap r f)) (rebase r (cone f)) := by
  let a : Maps (rebase r E) (rebase r (cone f)) := pullMap r (incl f)
  let b : C(I × (rebase r D).total,(rebase r (cone f)).total) :=
    ⟨fun z => ⟨(z.2.val.1,cyl f (z.1,z.2.val.2)),z.2.property⟩,
      (continuous_snd.subtype_val.fst.prodMk ((cyl f).continuous.comp
        (continuous_fst.prodMk continuous_snd.subtype_val.snd))).subtype_mk _⟩
  exact FibreSectionModel.Layer.fromCone _ a b
    (fun z => Subtype.ext (Prod.ext rfl (cyl0 f _)))
    (fun z => Subtype.ext (Prod.ext rfl ((cyl1 f _).trans (congrArg (cone f).sec z.property.symm))))
    (fun t y => Subtype.ext (Prod.ext rfl (cyl_axis f t _))) (fun _ _ => rfl)

def coneRead (z : Graph r ((cone f).proj ∘ Quot.mk (Rel f))) :
    (cone (pullMap r f)).total :=
  match z with
  | ⟨(y,.inl w),h⟩ => (incl (pullMap r f)).map ⟨(y,w),h⟩
  | ⟨(y,.inr (t,w)),h⟩ => cyl (pullMap r f) (t,⟨(y,w),h⟩)

variable [T2Space X] [LocallyCompactSpace Y]

def coneBack : C((rebase r (cone f)).total,(cone (pullMap r f)).total) := by
  refine liftGraph (cone f).proj (cone (pullMap r f)).sec (coneRead r f) ?_ ?_
  · apply graphSum ((cone f).proj.continuous.comp (continuous_quot_mk (r := Rel f)))
    · exact (incl (pullMap r f)).map.continuous.comp
        ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd).subtype_mk fun z => z.property)
    · exact (cyl (pullMap r f)).continuous.comp (continuous_subtype_val.snd.fst.prodMk
        ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd).subtype_mk fun z => z.property))
  · intro _ _ h y ha hb
    cases h with
    | bottom z => exact cyl0 (pullMap r f) ⟨(y,z),ha⟩
    | top z =>
      refine (cyl1 (pullMap r f) ⟨(y,z),ha⟩).trans ?_
      exact congrArg (incl (pullMap r f)).map (Subtype.ext (Prod.ext rfl (congrArg E.sec ha)))
    | axis t x =>
      change r y = D.proj (D.sec x) at ha
      rw [D.law] at ha
      subst x
      exact cyl_axis (pullMap r f) t y

lemma readMk (y : Y) (w) (h : r y = (cone f).proj (Quot.mk (Rel f) w)) :
    coneBack r f ⟨(y,Quot.mk _ w),h⟩ = coneRead r f ⟨(y,w),h⟩ := by
  unfold coneBack
  erw [liftGraph_mk]

def backMap : Maps (rebase r (cone f)) (cone (pullMap r f)) where
  map := coneBack r f
  «over» := by
    rintro ⟨⟨y,w⟩,h⟩
    induction w using Quot.ind with
    | _ w => rw [readMk]; cases w <;> rfl
  based y := readMk r f y (.inl (E.sec (r y))) _
  vanishes _ e := e.elim

lemma nullRebase (h : IsIso (pullMap r f)) : Null (rebase r (cone f)) := by
  have e : comp (coneForward r f) (backMap r f) = ident _ := by
    apply extMap
    rintro ⟨⟨y,w⟩,hw⟩
    induction w using Quot.ind with
    | _ w =>
      change (coneForward r f).map (coneBack r f ⟨(y,Quot.mk _ w),hw⟩) = _
      rw [readMk]
      cases w <;> rfl
  unfold Null
  rw [← e]
  exact nullPost (nullPre (coneNull _ h) (backMap r f)) (coneForward r f)
end BaseChange

namespace Transport
open CellPages.SectionIncidence
variable {Y : TopCat.{u}} (H : C(I × Y,X)) {D E : Sectioned X}

abbrev T (Y : TopCat.{u}) := TopCat.of (I × I × Y)
def src : C(T Y,X) := ⟨fun z => H (z.1,z.2.2),
  H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)⟩
def tgt : C(T Y,X) := ⟨fun z => H z.2,H.continuous.comp continuous_snd⟩

def dist (s t : I) : I := ⟨|s.val-t.val|,abs_nonneg _,abs_le.mpr
  ⟨by linarith [s.property.1,t.property.2],by linarith [s.property.2,t.property.1]⟩⟩
def slide (s t u : I) : I := clip (max (s.val-u.val) (min t.val (s.val+u.val)))

def trip : Journey (src H) (tgt H) where
  d := ⟨fun z => dist z.1 z.2.1,by unfold dist; fun_prop⟩
  H := ⟨fun z => H (slide z.2.1 z.2.2.1 z.1,z.2.2.2),by unfold slide clip; fun_prop⟩
  start z := by
    have e (s t : I) : slide s t 0 = s := by
      unfold slide
      rw [show (0:I).val = 0 from rfl,sub_zero,add_zero,max_eq_left (min_le_right _ _),clip_val]
    exact congrArg (fun w => H (w,z.2.2)) (e z.1 z.2.1)
  stop z := by
    have e (s t : I) : slide s t (dist s t) = t := by
      unfold slide dist
      simp only
      rw [min_eq_left (by linarith [neg_le_abs (s.val-t.val)] : t.val ≤ s.val + |s.val-t.val|),
        max_eq_right (by linarith [le_abs_self (s.val-t.val)] : s.val - |s.val-t.val| ≤ t.val),clip_val]
    exact congrArg (fun w => H (w,z.2.2)) (e z.1 z.2.1)

def level (s : I) : C(Y,X) := ⟨fun y => H (s,y),H.continuous.comp (continuous_const.prodMk continuous_id)⟩

variable (a : Motion (trip H) D) (b : Motion (trip H) E)
def walk (s t : I) : Maps (rebase (level H s) D) (rebase (level H t) D) where
  map := ⟨fun z => ⟨(z.val.1,a.move ⟨((s,t,z.val.1),z.val.2),z.property⟩),
      (a.proj ⟨((s,t,z.val.1),z.val.2),z.property⟩).symm⟩,
    (continuous_subtype_val.fst.prodMk (a.move.continuous.comp
      (((continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val.fst)).prodMk
        continuous_subtype_val.snd).subtype_mk _))).subtype_mk _⟩
  «over» _ := rfl
  based y := Subtype.ext (Prod.ext rfl (a.sec (s,t,y)))
  vanishes _ h := h.elim

lemma stationary (s : I) : walk H a s s = ident _ := by
  apply extMap
  intro z
  refine Subtype.ext (Prod.ext rfl (a.fixed ⟨((s,s,z.val.1),z.val.2),z.property⟩ ?_))
  change dist s s = 0
  exact Subtype.ext (by simp [dist])

lemma along (f : Maps D E) (s t : I) :
    Track (pullMap (level H s) f)
      (comp (walk H b t s) (comp (pullMap (level H t) f) (walk H a s t))) := by
  let u : Path s t := ⟨⟨_,Set.Icc.continuous_convexComb s t⟩,Set.Icc.convexComb_zero s t,Set.Icc.convexComb_one s t⟩
  let L := fun i : I => comp (walk H b (u i) s)
    (comp (pullMap (level H (u i)) f) (walk H a s (u i)))
  have hc : Continuous (fun z : I × (rebase (level H s) D).total => (L z.1).map z.2) := by
    unfold L walk pullMap comp
    refine Continuous.subtype_mk (Continuous.prodMk continuous_snd.subtype_val.fst
      (b.move.continuous.comp (Continuous.subtype_mk (Continuous.prodMk
        ((u.continuous.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd.subtype_val.fst))
        (f.map.continuous.comp (a.move.continuous.comp (Continuous.subtype_mk
          (Continuous.prodMk (continuous_const.prodMk ((u.continuous.comp continuous_fst).prodMk continuous_snd.subtype_val.fst)) continuous_snd.subtype_val.snd) _)))) _))) _
  have h := FibreEvaluation.Pinch.familyTrack L hc
  unfold L at h
  rw [u.source,u.target,stationary,stationary] at h
  exact h

def moveIso (s t : I) : Iso (rebase (level H s) D) (rebase (level H t) D) :=
  ⟨walk H a s t,walk H a t s,along H a a (ident D) s t,along H a a (ident D) t s⟩

lemma invariance [LocallyCompactSpace Y] (hd : Mobile D) (he : Mobile E) (f : Maps D E)
    (h : IsIso (pullMap (level H 1) f)) : IsIso (pullMap (level H 0) f) := by
  obtain ⟨a⟩ := hd (trip H)
  obtain ⟨b⟩ := he (trip H)
  obtain ⟨e,eq⟩ := h
  let j := ((moveIso H a 0 1).trans e).trans (moveIso H b 1 0)
  have heq : Track (pullMap (level H 0) f) j.toMap := by
    change Track _ (comp (walk H b 1 0) (comp e.toMap (walk H a 0 1)))
    rw [eq]
    exact along H a b f 0 1
  exact ⟨⟨_,j.inv,trJoin j.left (trComp (revTr heq) j.inv (ident _)),
    trJoin j.right (trComp (revTr heq) (ident _) j.inv)⟩,rfl⟩
end Transport

section Cover
open Refinement Set Topology

lemma contractPatch (X : TopCat.{u}) [T2Space X] (hx : FiniteCW X) (x : X) :
    ∃ A ∈ 𝓝 x, IsClosed A ∧ ∃ y : X, (sub A).Homotopic (.const _ y) := by
  let := ThomFamilies.Radial.compactBase X hx
  obtain ⟨n,K,⟨e⟩⟩ := ThomFamilies.replacement X hx
  let L := {s ∈ K.faces | (e x).val ∉ hull s}
  have cl : IsClosed (⋃ s ∈ L, hull s) :=
    (K.fin.subset (show L ⊆ K.faces from fun _ h => h.1)).isClosed_biUnion fun s _ =>
      (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have o := cl.isOpen_compl.preimage (continuous_subtype_val.comp e.toFun.continuous)
  have m := o.mem_nhds (x := x) (by
    intro h
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp h
    exact hs.2 hx)
  obtain ⟨A,hA,cA,h⟩ := exists_mem_nhds_isClosed_subset m
  let f := sub A
  have inside (z : I × (TopCat.of A)) :
      (1-z.1.val) • (e z.2.val).val + z.1.val • (e x).val ∈ space K := by
    obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp (e z.2.val).property
    have hs' : (e x).val ∈ hull s := by
      by_contra he
      exact h z.2.property (mem_iUnion₂.mpr ⟨s,⟨hs,he⟩,hz⟩)
    exact mem_iUnion₂.mpr ⟨s,hs,convex_convexHull ℝ _ hz hs' (sub_nonneg.mpr z.1.property.2)
      z.1.property.1 (sub_add_cancel _ _)⟩
  let H : C(I × (TopCat.of A),↥(space K)) :=
    ⟨fun z => ⟨_,inside z⟩,by fun_prop⟩
  refine ⟨A,hA,cA,e.invFun (e x),?_⟩
  refine (e.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)).trans ?_
  refine ⟨⟨e.invFun.comp H,?_,?_⟩⟩
  · intro z
    exact congrArg e.invFun (Subtype.ext (by simp [H,f,sub]))
  · intro z
    exact congrArg e.invFun (Subtype.ext (by simp [H]))
end Cover

section Point
open CellPages.SectionIncidence
variable {D E : Sectioned X} (x : X)

def point (D : Sectioned X) : Sectioned pt.{u} :=
  ⟨fibre D.proj x,.const _ .unit,.const _ ⟨D.sec x,D.law x⟩,fun _ => rfl⟩

def atX (f : Maps D E) : Maps (point x D) (point x E) :=
  ⟨onFibre f x,fun _ => rfl,fun _ => Subtype.ext (f.based x),fun _ h => h.elim⟩

variable (Y : TopCat.{u})
def constantMap (g : Maps (point x D) (point x E)) :
    Maps (rebase (.const Y x) D) (rebase (.const Y x) E) where
  map := ⟨fun z => ⟨(z.val.1,(g.map ⟨z.val.2,z.property.symm⟩).val),
      (g.map ⟨z.val.2,z.property.symm⟩).property.symm⟩,
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.comp
      (g.map.continuous.comp (continuous_subtype_val.snd.subtype_mk _)))).subtype_mk _⟩
  «over» _ := rfl
  based _ := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (g.based .unit)))
  vanishes _ h := h.elim

lemma constantInv (g : Maps (point x D) (point x E)) (h : Maps (point x E) (point x D))
    (e : Track (ident _) (comp h g)) :
    Track (ident _) (comp (constantMap x Y h) (constantMap x Y g)) := by
  obtain ⟨H,a,b,_,c,_⟩ := e
  let w : C(I × (rebase (.const Y x) D).total,(point x D).total) :=
    ⟨fun z => H (z.1,⟨z.2.val.2,z.2.property.symm⟩),
      H.continuous.comp (continuous_fst.prodMk (continuous_snd.subtype_val.snd.subtype_mk _))⟩
  exact ⟨⟨fun z => ⟨(z.2.val.1,(w z).val),(w z).property.symm⟩,
      (continuous_snd.subtype_val.fst.prodMk (continuous_subtype_val.comp w.continuous)).subtype_mk _⟩,
    fun z => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (a ⟨z.val.2,z.property.symm⟩))),
    fun z => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (b ⟨z.val.2,z.property.symm⟩))),
    fun _ _ => rfl,fun t _ => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (c t .unit))),
    fun _ _ h => h.elim⟩

lemma constantIso (f : Maps D E) (h : IsIso (atX x f)) :
    IsIso (pullMap (.const Y x) f) := by
  obtain ⟨a,e⟩ := h
  refine ⟨⟨constantMap x Y a.toMap,constantMap x Y a.inv,
    constantInv x Y _ _ a.left,constantInv x Y _ _ a.right⟩,?_⟩
  change constantMap x Y a.toMap = _
  rw [e]
  exact extMap fun _ => rfl
end Point

open CellPages.SectionIncidence in
/-- Contract the base locally to reduce to the pointwise inverses, then glue contractions of the mapping cone. -/
theorem fibreCriterion [T2Space X] (hx : FiniteCW X) {D E : Sectioned X}
    (hd : Mobile D) (he : Mobile E) (f : Maps D E)
    (h : ∀ x, IsIso (atX x f)) : IsIso (up f) := by
  let := ThomFamilies.Radial.compactBase X hx
  apply upIso
  apply globalNull
  intro x
  obtain ⟨A,ha,cA,y,⟨H⟩⟩ := contractPatch X hx x
  let : CompactSpace (TopCat.of A) := isCompact_iff_compactSpace.mp cA.isCompact
  refine ⟨A,ha,cA,nullRebase (sub A) f ?_⟩
  have h₀ : Transport.level H.toContinuousMap 0 = sub A := ContinuousMap.ext H.map_zero_left
  have h₁ : Transport.level H.toContinuousMap 1 = .const _ y := ContinuousMap.ext H.map_one_left
  rw [← h₀]
  apply Transport.invariance _ hd he
  rw [h₁]
  exact constantIso _ _ _ (h y)

open CellPages.SectionIncidence in
theorem ofPointwise (hx : FiniteCW X) (hp : Spherical p k) (hq : Spherical q l)
    (n : ℕ) (f : SMap p q k l n) (h : ∀ x, IsIso (atX x f)) (m : ℕ) :
    ∃ j ≥ m, ∃ g : UMap p q k l j, inverse g ∧
      equivalence p q k l (freeClass p q k l j g) = stableClass p q k l n f := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨a,e⟩ := fibreCriterion ⟨c,hc⟩
    (Mobile.stage (Mobile.stage (coneMobile p hp.1) l) n)
    (Mobile.stage (Mobile.stage (coneMobile q hq.1) k) n) f h
  obtain ⟨j,hj,g,hg,t⟩ := finiteIso p q k l (n+1) a m
  rw [e] at t
  exact ⟨j,hj,g,hg,t.trans (raiseStable p q k l n f).symm⟩

namespace Degree
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.EilenbergZilber JointTopology.Incidence.Raise
open JointTopology.Homotopy C1_1.Spec P202Specs.Topology HDiskClass.Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev homol (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

def raiseH (Z : TopCat.{0}) (n : ℕ) :
    JointTopology.Incidence.Raise.U.{u}.obj ((homol n).obj Z) ≅ (homol n).obj (JointTopology.Incidence.Raise.space.{u} Z) :=
  JointTopology.Incidence.Raise.U.mapIso (ordinaryHomologyIso ℤ Z n) ≪≫
  ((complex ℤ ℤ Z).sc n |>.mapHomologyIso JointTopology.Incidence.Raise.U).symm ≪≫
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (chainIso Z) ≪≫
  (ordinaryHomologyIso ℤ (JointTopology.Incidence.Raise.space Z) n).symm

theorem raiseNat {Z : TopCat.{0}} (f : Z ⟶ Z) (g : JointTopology.Incidence.Raise.space.{u} Z ⟶ JointTopology.Incidence.Raise.space.{u} Z)
    (hfg : ∀ x, ULift.up (f x) = g (ULift.up x)) (n : ℕ) :
    JointTopology.Incidence.Raise.U.{u}.map ((homol n).map f) ≫ (raiseH Z n).hom =
      (raiseH Z n).hom ≫ (homol n).map g := by
  have h := P202.EilenbergZilber.ordinaryHomologyIso_natural ℤ f n
  have h' := P202.EilenbergZilber.ordinaryHomologyIso_natural ℤ g n
  have nat : JointTopology.Incidence.Raise.U.{u}.map (homologyMap (chainMap ℤ ℤ f) n) ≫
      ((complex ℤ ℤ Z).sc n |>.mapHomologyIso JointTopology.Incidence.Raise.U).inv =
      ((complex ℤ ℤ Z).sc n |>.mapHomologyIso JointTopology.Incidence.Raise.U).inv ≫
        homologyMap (JointTopology.Incidence.Raise.V.map (chainMap ℤ ℤ f)) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor _ _ n).map (chainMap ℤ ℤ f)) JointTopology.Incidence.Raise.U
  apply (cancel_mono (ordinaryHomologyIso ℤ (JointTopology.Incidence.Raise.space.{u} Z) n).hom).mp
  simp only [raiseH,CategoryTheory.Iso.trans_hom,Functor.mapIso_hom,
    CategoryTheory.Iso.symm_hom,Category.assoc,CategoryTheory.Iso.inv_hom_id,Category.comp_id]
  erw [h',CategoryTheory.Iso.inv_hom_id_assoc,← Category.assoc,← Functor.map_comp,h,Functor.map_comp,
    Category.assoc,← Category.assoc (JointTopology.Incidence.Raise.U.map _) _ (homologyMap _ _),nat,
    Category.assoc,← HomologicalComplex.homologyMap_comp,chainNat f g hfg,HomologicalComplex.homologyMap_comp]
  rfl

lemma lowerBijective {Z : TopCat.{0}} (f : Z ⟶ Z) (g : JointTopology.Incidence.Raise.space.{u} Z ⟶ JointTopology.Incidence.Raise.space.{u} Z)
    (hfg : ∀ x, ULift.up (f x) = g (ULift.up x)) (n : ℕ)
    (h : Function.Bijective ((homol n).map g)) :
    Function.Bijective ((homol n).map f) := by
  let e := ULift.moduleEquiv.symm.trans (raiseH.{u} Z n).toLinearEquiv
  have he (x) : e ((homol n).map f x) = (homol n).map g (e x) :=
    congrArg (fun j => j (ULift.up x)) (raiseNat f g hfg n)
  constructor
  · intro x y t
    apply e.injective
    exact h.1 ((he x).symm.trans ((congrArg e t).trans (he y)))
  · intro y
    obtain ⟨z,hz⟩ := h.2 (e y)
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨x,e.injective ((he x).trans hz)⟩

lemma involutive {M : Type*} [AddCommGroup M] [Module ℤ M] (e : M ≃ₗ[ℤ] ℤ)
    (f : M →ₗ[ℤ] M) (h : Function.Surjective f) (x : M) : f (f x) = x := by
  let a := e (f (e.symm 1))
  have eq (y : M) : e (f y) = e y * a := by
    have ey : e y • e.symm 1 = y := by apply e.injective; simp
    calc
      _ = e (f (e y • e.symm 1)) := congrArg (fun z => e (f z)) ey.symm
      _ = _ := by rw [map_zsmul,map_zsmul]; rfl
  obtain ⟨b,hb⟩ := h (e.symm 1)
  have ha : a * e b = 1 := by rw [mul_comm,← eq,hb,LinearEquiv.apply_symm_apply]
  apply e.injective
  rw [eq,eq]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ha with t|t <;> simp [t]

/-- A self-map inducing a unit on integral sphere homology squares to the identity up to based homotopy. -/
lemma square (n : ℕ) (x : Sphere (n+2)) (f : PointedMap _ _ x x)
    (h : Function.Bijective ((homol (n+2)).map (TopCat.ofHom f.map))) :
    (f.map.comp f.map).HomotopicRel (.id _) {x} := by
  obtain ⟨⟨q,hq⟩,hd⟩ := C2_6.degree n x
  obtain ⟨e,_⟩ := hd q hq
  let a : PointedMap _ _ x x := ⟨f.map.comp f.map,by simp [f.point]⟩
  let b : PointedMap _ _ x x := ⟨.id _,rfl⟩
  apply CellPages.Degree.classify n x a b
  let m := TopCat.ofHom f.map
  change (homol (n+2)).map (m ≫ m) = (homol (n+2)).map (𝟙 _)
  rw [Functor.map_comp,CategoryTheory.Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact involutive e ((homol (n+2)).map m).hom h.2

lemma homotopic {A B : TopCat.{u}} {f g : C(A,B)} (h : f.Homotopic g) (n : ℕ) :
    (homol n).map (TopCat.ofHom f) = (homol n).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := P202.PrismHomotopy.ordinary ℤ ℤ
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H)
  exact K.symm.homologyMap_eq _

lemma homotopyEquiv {A B : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv A B) (n : ℕ) :
    Function.Bijective ((homol n).map (TopCat.ofHom e.toFun)) := by
  have a := homotopic e.left_inv n
  have b := homotopic e.right_inv n
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  change (homol n).map (f ≫ g) = (homol n).map (𝟙 _) at a
  change (homol n).map (g ≫ f) = (homol n).map (𝟙 _) at b
  rw [Functor.map_comp,CategoryTheory.Functor.map_id] at a b
  exact ⟨Function.LeftInverse.injective (g := (homol n).map g)
    (fun z => ConcreteCategory.congr_hom a z),
    Function.RightInverse.surjective (g := (homol n).map g)
    (fun z => ConcreteCategory.congr_hom b z)⟩

lemma compBij {A B C : TopCat.{u}} (n : ℕ) {f : C(A,B)} {g : C(B,C)}
    (hf : Function.Bijective ((homol n).map (TopCat.ofHom f)))
    (hg : Function.Bijective ((homol n).map (TopCat.ofHom g))) :
    Function.Bijective ((homol n).map (TopCat.ofHom (g.comp f))) := by
  change Function.Bijective ((homol n).map (TopCat.ofHom f ≫ TopCat.ofHom g))
  rw [Functor.map_comp]
  exact hg.comp hf

variable {P Q : Sectioned pt.{u}}

lemma self (n : ℕ) (e : P.total ≃ₜ Sphere (n+2)) (f : Maps P P)
    (h : Function.Bijective ((homol (n+2)).map (TopCat.ofHom f.map))) :
    Track (comp f f) (ident P) := by
  let x := P.sec .unit
  let a : PointedMap _ _ x x := ⟨f.map,f.based .unit⟩
  let b := CellPages.Degree.conjugate e a
  let Z := TopCat.of (Sphere (n+2))
  let W := JointTopology.Incidence.Raise.space.{u} Z
  let j : P.total ≃ₜ W := e.trans Homeomorph.ulift.symm
  let v := j.toHomotopyEquiv
  let m := v.toFun.comp (f.map.comp v.invFun)
  have hb := lowerBijective (TopCat.ofHom b.map) (TopCat.ofHom m)
    (fun _ => rfl) (n+2) (compBij _ (compBij _ (homotopyEquiv v.symm _) h)
      (homotopyEquiv v _))
  have hh := square n _ b hb
  let c : PointedMap _ _ x x := ⟨f.map.comp f.map,by simp [x,f.based]⟩
  let d : PointedMap _ _ x x := ⟨.id _,rfl⟩
  have he : (CellPages.Degree.conjugate e c).map = b.map.comp b.map := by
    apply ContinuousMap.ext; intro z
    change e (f.map (f.map (e.symm z))) = e (f.map (e.symm (e (f.map (e.symm z)))))
    rw [e.symm_apply_apply]
  have hi : (CellPages.Degree.conjugate e d).map = .id _ := ContinuousMap.ext e.apply_symm_apply
  rw [← he,← hi] at hh
  obtain ⟨H⟩ := CellPages.Degree.homotopyBack e (f := c) (g := d) hh
  exact ⟨H.toHomotopy.toContinuousMap,H.map_zero_left,H.map_one_left,fun _ _ => rfl,
    fun t _ => (H.eq_fst t (Set.mem_singleton _)).trans c.point,fun _ _ e => e.elim⟩
end Degree

def Iso.unpointed {P Q : Sectioned pt.{u}} (a : Iso P Q) :
    ContinuousMap.HomotopyEquiv P.total Q.total :=
  ⟨a.toMap.map,a.inv.map,⟨(freeTrack (revTr a.left)).some.toHomotopy⟩,
    ⟨(freeTrack (revTr a.right)).some.toHomotopy⟩⟩

lemma transferIso {P Q A B : Sectioned X} (a : Iso P A) (b : Iso Q B) (f : Maps P Q)
    (h : IsIso (comp b.toMap (comp f a.inv))) : IsIso f := by
  obtain ⟨e,he⟩ := h
  let j := (a.trans e).trans b.symm
  have ht : Track f j.toMap := by
    change Track f (comp b.inv (comp e.toMap a.toMap))
    rw [he]
    exact trJoin (trComp b.left (ident _) f)
      (trComp a.left (comp b.inv (comp b.toMap f)) (ident _))
  exact ⟨⟨_,j.inv,trJoin j.left (trComp (revTr ht) j.inv (ident _)),
    trJoin j.right (trComp (revTr ht) (ident _) j.inv)⟩,rfl⟩

namespace Model
open CellPages.SectionIncidence P202.Cellular

def homeo {P Q : Sectioned pt.{u}} (e : P.total ≃ₜ Q.total)
    (h : e (P.sec .unit) = Q.sec .unit) : Iso P Q := by
  let f : Maps P Q := ⟨⟨e,e.continuous⟩,fun _ => rfl,fun _ => h,fun _ h => h.elim⟩
  let g : Maps Q P := ⟨⟨e.symm,e.symm.continuous⟩,fun _ => rfl,
    fun _ => e.symm_apply_eq.mpr h.symm,fun _ h => h.elim⟩
  refine ⟨f,g,?_,?_⟩
  · rw [show comp g f = ident _ from extMap e.symm_apply_apply]
    exact reflTr _
  · rw [show comp f g = ident _ from extMap e.apply_symm_apply]
    exact reflTr _

def coneIso {A B : TopCat.{u}} {a : C(A,pt.{u})} {b : C(B,pt.{u})}
    (e : ContinuousMap.HomotopyEquiv A B) : Iso (fibreCone a) (fibreCone b) :=
  ⟨CellPages.coneMap e.toFun (fun _ => rfl),CellPages.coneMap e.invFun (fun _ => rfl),
    revTr (CellPages.coneInverse _ _ _ _ (by
      obtain ⟨H⟩ := e.left_inv
      exact ⟨⟨H,fun _ _ => rfl⟩⟩)),
    revTr (CellPages.coneInverse _ _ _ _ (by
      obtain ⟨H⟩ := e.right_inv
      exact ⟨⟨H,fun _ _ => rfl⟩⟩))⟩

def rawSphere (n : ℕ) : Sectioned pt.{u} :=
  fibreCone (show C(TopCat.of (ULift.{u} ↥(Sphere n)),pt.{u}) from .const _ .unit)

def chart [T2Space X] (x : X) {n : ℕ} (e : ContinuousMap.HomotopyEquiv (fibre p x) ↥(Sphere n)) :
    Iso (point x (fibreCone p)) (rawSphere n) := by
  let r : C(pt.{u},X) := .const _ x
  letI : LocallyCompactSpace pt.{u} := inferInstanceAs (LocallyCompactSpace (PUnit : Type u))
  let c := coneChange p r
  let j : (fibreCone (cp p r)).total ≃ₜ (point x (fibreCone p)).total :=
    ⟨⟨fun z => ⟨c.down z,c.proj z⟩,fun z => c.up ⟨(.unit,z.val),z.property.symm⟩,
      c.up_down,fun z => Subtype.ext (c.down_up _)⟩,c.down.continuous.subtype_mk _,
      c.up.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)⟩
  let i : pullTotal p r ≃ₜ fibre p x :=
    ⟨⟨fun z => ⟨z.val.2,z.property.symm⟩,fun z => ⟨(.unit,z.val),z.property.symm⟩,
      fun _ => rfl,fun _ => rfl⟩,continuous_subtype_val.snd.subtype_mk _,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  exact (homeo (P := fibreCone (cp p r)) (Q := point x (fibreCone p)) j
    (Subtype.ext (c.sec _))).symm.trans (coneIso (i.toHomotopyEquiv.trans
      (e.trans Homeomorph.ulift.symm.toHomotopyEquiv)))

def reducePt (P : Sectioned pt.{u}) : P.total ≃ₜ P.reduced := by
  let e : C(P.total ⊕ (PUnit : Type u),P.total) :=
    ⟨Sum.elim id (fun _ => P.sec .unit),continuous_sumElim.mpr ⟨continuous_id,continuous_const⟩⟩
  let g : C(P.reduced,P.total) :=
    ⟨Quot.lift e (by intro _ _ h; cases h; rfl),continuous_quot_lift _ e.continuous⟩
  exact ⟨⟨P.collapse,g,fun _ => rfl,ThomFamilies.sectionInd P
    (P := fun z => P.collapse (g z) = z) (ThomFamilies.section_mk P .unit) (fun _ => rfl)⟩,
    P.collapse.continuous,g.continuous⟩

def positive (n : ℕ) : (rawSphere.{u} (n+1)).total ≃ₜ ↥(Sphere (n+2)) :=
  ((reducePt _).trans (ThomFamilies.FibreModel.coneEquiv _)).trans
    (CellPages.Degree.homeo.{u} n).some

def single (r : ℝ) : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 r
lemma single_val (r : ℝ) : single r 0 = r := by simp [single]
lemma single_norm (r : ℝ) : ‖single r‖ = |r| := by simp [single]
def north : Sphere 1 := ⟨single 1,by simp [single_norm]⟩
def south : Sphere 1 := ⟨single (-1),by simp [single_norm]⟩

lemma poles (x : Sphere 1) : x = north ∨ x = south := by
  have e : single (x.val 0) = x.val := by
    ext i
    rw [Subsingleton.elim i 0,single_val]
  have h : |x.val 0| = 1 := by
    rw [← single_norm,e]
    simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with t|t
  · left; rw [t] at e; exact Subtype.ext e.symm
  · right; rw [t] at e; exact Subtype.ext e.symm

def zero : (rawSphere.{u} 0).total ≃ₜ ↥(Sphere 1) := by
  classical
  let A := TopCat.of (ULift.{u} ↥(Sphere 0))
  let a : C(A,pt.{u}) := .const _ .unit
  letI : IsEmpty A := by
    refine ⟨fun x => ?_⟩
    have hx : ‖x.down.val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using x.down.property
    rw [Subsingleton.elim x.down.val 0,norm_zero] at hx
    exact zero_ne_one hx
  let v : C((pt.{u} ⊕ pt.{u}) ⊕ (I × A),↥(Sphere 1)) :=
    ⟨Sum.elim (Sum.elim (fun _ => north) (fun _ => south)) (fun _ => north),
      continuous_sumElim.mpr ⟨continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩,
        continuous_const⟩⟩
  let f : C((fibreCone a).total,↥(Sphere 1)) :=
    ⟨Quot.lift v (by intro _ _ h; cases h <;> rename_i x <;> exact isEmptyElim x),
      continuous_quot_lift _ v.continuous⟩
  let g (x : Sphere 1) := if x = north then centre a .unit else (fibreCone a).sec .unit
  have ne : south ≠ north := by
    intro e
    have t := congrArg (fun z : Sphere 1 => z.val 0) e
    change single (-1) 0 = single 1 0 at t
    norm_num [single_val] at t
  haveI : Finite ↥(Sphere 1) := Set.finite_univ_iff.mp
    ((Set.finite_singleton north |>.insert south).subset (fun x _ => (poles x).symm))
  letI : DiscreteTopology ↥(Sphere 1) := Finite.instDiscreteTopology
  refine ⟨⟨f,g,?_,?_⟩,f.continuous,continuous_of_discreteTopology⟩
  · intro z
    change (fibreCone a).total at z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨t,z⟩
      · exact ite_eq_left (show north = north from rfl)
      · exact ite_eq_right ne
      · exact isEmptyElim z
  · intro z
    rcases poles z with rfl|rfl <;> simp only [g,ne,ite_true,ite_false] <;> rfl

def sphere : ∀ n : ℕ, (rawSphere.{u} n).total ≃ₜ ↥(Sphere (n+1))
  | 0 => zero
  | n+1 => positive n

def rawFrame [T2Space X] (x : X) (hp : Spherical p k) :
    ∀ n, Iso (point x (Family p n)) (rawSphere (k+n))
  | 0 => chart p x (hp.2 x).some
  | n+1 => chart (Family p n).proj x
      ((rawFrame x hp n).unpointed.trans (sphere (k+n)).toHomotopyEquiv)

lemma restrictTrack (x : X) {D E : Sectioned X} {f g : Maps D E} (h : Track f g) :
    Track (atX x f) (atX x g) := by
  obtain ⟨H,a,b,c,d,_⟩ := h
  exact ⟨⟨fun z => ⟨H (z.1,z.2.val),(c _ _).trans z.2.property⟩,
    (H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩,
    fun z => Subtype.ext (a _),fun z => Subtype.ext (b _),fun _ _ => rfl,
    fun s _ => Subtype.ext (d s x),fun _ _ h => h.elim⟩

def pointIso (x : X) {D E : Sectioned X} (a : Iso D E) :
    Iso (point x D) (point x E) :=
  ⟨atX x a.toMap,atX x a.inv,restrictTrack x a.left,restrictTrack x a.right⟩

def frame [T2Space X] (x : X) (hp : Spherical p k) (n : ℕ) :
    Iso (point x (stage (Norm p l) n)) (rawSphere (k+l+n)) := by
  rw [Nat.add_assoc]
  exact (pointIso x (align p l n)).symm.trans (rawFrame p k x hp (l+n))

end Model

theorem onModel {P Q : Sectioned pt.{u}} (r : ℕ) (hr : 2 ≤ r)
    (a : Iso P (Model.rawSphere r)) (b : Iso Q (Model.rawSphere r))
    (f : Maps P Q) (h : Function.Bijective (forward f.map r)) : IsIso f := by
  apply transferIso a b
  let g := comp b.toMap (comp f a.inv)
  have hg : Function.Bijective ((Degree.homol r).map (TopCat.ofHom g.map)) :=
    Degree.compBij r (Degree.compBij r (Degree.homotopyEquiv a.symm.unpointed r) h)
      (Degree.homotopyEquiv b.unpointed r)
  have sq : Track (comp g g) (ident _) := by
    have t : ∃ j, r = j+2 := ⟨r-2,by omega⟩
    obtain ⟨j,rfl⟩ := t
    exact Degree.self j (Model.positive (j+1)) g hg
  exact ⟨⟨g,g,revTr sq,revTr sq⟩,rfl⟩

/-- The comparison holds on stable classes. Every class of either unit degree has fibre homotopy equivalence representatives arbitrarily far out. -/
theorem destabilize : DestabilizeSpec.statement.{u} := by
  intro X U V p q k l hx hp hq
  refine ⟨aligned p l,aligned q k,equivalence p q k l,comparisonFormula p q k l,?_⟩
  rintro s ⟨n,f,rfl,hr,h⟩ m
  refine ofPointwise p q k l hx hp hq n f ?_ m
  obtain ⟨c,hc⟩ := hx
  intro x
  have b : Iso (point x (stage (Norm q k) n)) (Model.rawSphere (k+l+n)) := by
    rw [Nat.add_comm k l]
    exact Model.frame q l k x hq n
  apply onModel _ hr (Model.frame p k l x hp n) b
  rw [show ((k+l+n : ℕ) : ℤ) = (k+l+n : ℤ) by omega]
  exact h x

end IndexGeometry.TOP08.Destabilize
