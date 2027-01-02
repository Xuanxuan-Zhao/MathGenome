import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseFiltered
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseLayer

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison.Column
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open Relative FibreSectionModel FibreSectionModel.Layer Detection
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {D E : Sectioned X} {A : Set X}
  {O : Operations.{u}} (J : Adjunction O)

def loopRel (s : MapRel D.suspend E A) : MapRel D (loops E) A where
  map := (curried (Extension.absolute s)).map
  «over» := (curried (Extension.absolute s)).over
  based := (curried (Extension.absolute s)).based
  vanishes z hz := Subtype.ext (ContinuousMap.ext fun t => s.vanishes (D.latitude (t,z)) hz)

def Realizes (m : ℕ) (s : MapRel (stage D m) E A) (g : Maps (stage (obj D A) m) E) : Prop :=
  (∀ w z, g.map (atWord _ m w ((includeBase D A).map z)) = s.map (atWord D m w z)) ∧
  ∀ w t z, g.map (atWord _ m w (Relative.cylinder D A (t,z))) = E.sec (D.proj z.val)

include J in
theorem realize (m : ℕ) (s : MapRel (stage D m) E A) :
    ∃ g : Maps (stage (obj D A) m) E, Realizes m s g := by
  induction m generalizing E with
  | zero =>
    let v := flat (normal (Extension.absolute s)) (A := A) (fun z => s.vanishes z.val z.property)
    exact ⟨⟨v.val,v.proj,v.sec,fun _ h => h.elim⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨g,a,b⟩ := ih (loopRel s)
    obtain ⟨v,hv⟩ := deloop J g
    exact ⟨v,fun w z => (hv w.1 _).trans (congrArg (fun y : LoopTotal E => y.val w.1) (a w.2 z)),
      fun w t z => (hv w.1 _).trans (congrArg (fun y : LoopTotal E => y.val w.1) (b w.2 t z))⟩

theorem unique {m : ℕ} {s : MapRel (stage D m) E A} {g g' : Maps (stage (obj D A) m) E}
    (a : Realizes m s g) (b : Realizes m s g') : g = g' := by
  apply Encoding.atWord_ext
  intro w z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|⟨t,z⟩
    · exact (a.1 w z).trans (b.1 w z).symm
    · exact (a.2 w t z).trans (b.2 w t z).symm

variable [CWStructure X] [Finite (Σ j, Cell X j)] (r : ℤ)

include J in
theorem straighten (hd : Mobile D) (he : Mobile E) (m : ℕ)
    (v : Maps (stage (column D r) m) E) :
    ∃ (s : MapRel (stage D m) E (skeleton X (r-1))) (g : Maps (stage (column D r) m) E),
      Track v g ∧ Realizes m s g := by
  induction m generalizing E with
  | zero =>
    by_cases h : 0 ≤ r
    · obtain ⟨d,rfl⟩ : ∃ d : ℕ, r = ↑d := ⟨r.toNat,by omega⟩
      obtain ⟨s,g,t,a,b⟩ := Extension.flattenCone (n := d) hd he v
      exact ⟨s,g,t,fun _ => a,fun _ => b⟩
    · have no (z : part D (skeleton X (r-1))) : False := by
        obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp z.property
        omega
      let f := FibreStableCone.comp v (includeBase D (skeleton X (r-1)))
      exact ⟨⟨f.map,f.over,f.based,fun z hz => (no ⟨z,hz⟩).elim⟩,v,
        (FibreEvaluation.Pinch.rel _ _ _).refl v,fun _ _ => rfl,fun _ _ z => (no z).elim⟩
  | succ m ih =>
    obtain ⟨s,g,⟨H,ha,hb,hp,hs,_⟩,a,b⟩ := ih he.loop (curried v)
    obtain ⟨u,hu⟩ := deloop J g
    obtain ⟨w,hw⟩ := deloop J (Extension.absolute s)
    have eg : curried u = g := FibreStableCone.extMap (fun z =>
      Subtype.ext (ContinuousMap.ext (fun t => hu t z)))
    let t : OverTrack (normal v).curry (normal u).curry :=
      ⟨H,ha,fun z => (hb z).trans (congrArg (fun v => MapRel.map v z) eg.symm),hp,hs⟩
    let T := overDeloop t
    have hw0 (z : (stage D m).suspend.total) (hz : (stage D m).suspend.proj z ∈ skeleton X (r-1)) :
        w.map z = E.sec ((stage D m).suspend.proj z) := by
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨t,z⟩
        · exact w.based x
        · exact (hw t z).trans (congrArg (fun y : LoopTotal E => y.val t) (s.vanishes z hz))
    exact ⟨⟨w.map,w.over,w.based,hw0⟩,u,⟨T.H,T.start,T.stop,T.proj,T.sec,fun _ _ e => e.elim⟩,
      fun i z => (hu i.1 _).trans ((congrArg (fun y : LoopTotal E => y.val i.1) (a i.2 z)).trans
        (hw i.1 _).symm),
      fun i t z => (hu i.1 _).trans (congrArg (fun y : LoopTotal E => y.val i.1) (b i.2 t z))⟩

variable {p : C(U,X)} {q : C(V,X)} (k l : ℕ) (i : ℤ)

omit [Finite (Σ j, Cell X j)] in
include J in
theorem encode (m : ℕ) (s : globalStrict p q k l r i m) :
    ∃! x, ColumnEncodes p q k l O r i m s x := by
  let D := source p l unitParam
  let A := column D r
  obtain ⟨g,hg⟩ := realize J (D := D) ((-i).toNat+m) s
  refine ⟨_,⟨g,hg.1,hg.2,rfl⟩,?_⟩
  rintro _ ⟨v,a,b,rfl⟩
  have e : v = g := unique ⟨a,b⟩ hg
  rw [e]

include J in
theorem represents (hp : Fibration p) (hq : Fibration q)
    (x : SectionDegree.degree O (column (source p l unitParam) r) (target q k) i) (N : ℕ) :
    ∃ m s, N ≤ m ∧ ColumnEncodes p q k l O r i m s x := by
  let D := source p l unitParam
  let A := column D r
  let E := bare q k
  obtain ⟨y,rfl⟩ := (pathEquiv O hq k i (stage A (-i).toNat)).surjective x
  obtain ⟨m,hm,f,rfl⟩ := FibreFilteredPairing.late O _ _ y N
  let c := (-i).toNat+m
  let d := i.toNat+m
  let g := renameMap (flatten A (-i).toNat m) (flatten E i.toNat m) f
  have hd : Mobile D := sourceMobile hp l
  have he : Mobile (stage E d) := Mobile.stage (Mobile.stage (coneMobile q hq) k) d
  obtain ⟨s,u,t,a,b⟩ := straighten J r hd he c g
  exact ⟨m,s,hm,u,a,b,congrArg (FibreStableCone.post O (stage A (-i).toNat) (pathIn O q k i))
      (Quot.sound (.track (Encoding.renameBack (flatten A (-i).toNat m) (flatten E i.toNat m) f u t)))⟩

omit [Finite (Σ j, Cell X j)] in
theorem encode_raise (m : ℕ) (s : globalStrict p q k l r i m) x
    (hx : ColumnEncodes p q k l O r i m s x) :
    ColumnEncodes p q k l O r i (m+1) (FibreStableCone.up s) x := by
  let D := source p l unitParam
  let A := column D r
  let E := codomain q k (i.toNat+m)
  obtain ⟨g,u,v,rfl⟩ := hx
  refine ⟨FibreStableCone.up g,?_,?_,?_⟩
  · intro w z
    exact (FibreStableCone.up_lat g w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z))
      (u w.2 z)).trans (FibreStableCone.up_lat s w.1 _).symm)
  · intro w t z
    exact (FibreStableCone.up_lat g w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z)) (v w.2 t z)).trans
      (FibreStableCone.axis E w.1 _))
  · apply congrArg
    exact Quot.sound (.raise (Encoding.renameRaise (flatten A (-i).toNat m).symm
      (flatten (bare q k) i.toNat m).symm g))

open Encoding (vertical verticalMobile)

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma loopTrack {f g : Maps D.suspend E} (h : Track f g) :
    Track (curried f) (curried g) := by
  obtain ⟨H,a,b,p,s,_⟩ := h
  let K : C((I × D.total) × I,E.total) := ⟨fun z => H (z.1.1,D.latitude (z.2,z.1.2)),
    H.continuous.comp (continuous_fst.fst.prodMk
      (D.latitude.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))⟩
  have pr (z : I × D.total) (t : I) : E.proj (K (z,t)) = D.proj z.2 :=
    p z.1 (D.latitude (t,z.2))
  have e (z : I × D.total) : K (z,0) = E.sec (D.proj z.2) :=
    (congrArg (fun w => H (z.1,w)) (FibreStableCone.lat0 z.2)).trans (s _ _)
  let l (z : I × D.total) : LoopTotal E :=
    ⟨K.curry z,(e z).trans (congrArg E.sec (pr z 0).symm),
      (congrArg (fun w => H (z.1,w)) (FibreStableCone.lat1 z.2)).trans ((s _ _).trans (e z).symm),
      fun t => (pr z t).trans (pr z 0).symm⟩
  exact ⟨⟨l,K.curry.continuous.subtype_mk _⟩,
    fun z => Subtype.ext (ContinuousMap.ext fun t => a (D.latitude (t,z))),
    fun z => Subtype.ext (ContinuousMap.ext fun t => b (D.latitude (t,z))),
    fun t z => pr (t,z) 0,fun t y => Subtype.ext (ContinuousMap.ext fun u =>
      (congrArg (fun z => H (t,z)) (FibreStableCone.axis D u y)).trans (s _ _)),fun _ _ j => j.elim⟩

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma unloopTrack {f g : MapRel D.suspend E A} (h : Track (loopRel f) (loopRel g)) :
    Track f g := by
  obtain ⟨H,a,b,p,s,z⟩ := h
  let t : OverTrack (normal (Extension.absolute f)).curry (normal (Extension.absolute g)).curry :=
    ⟨H,a,b,p,s⟩
  let T := overDeloop t
  refine ⟨T.H,T.start,T.stop,T.proj,T.sec,?_⟩
  intro u y hy
  induction y using Quot.ind with
  | _ y =>
    rcases y with x|⟨w,y⟩
    · exact T.sec u x
    · exact congrArg (fun v : LoopTotal E => v.val w) (z u y hy)

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma curryRealizes {m : ℕ} {s : MapRel (stage D (m+1)) E A}
    {g : Maps (stage (obj D A) (m+1)) E} (a : Realizes (m+1) s g) :
    Realizes m (loopRel s) (curried g) :=
  ⟨fun w z => Subtype.ext (ContinuousMap.ext fun t => a.1 (t,w) z),
    fun w t z => Subtype.ext (ContinuousMap.ext fun u => a.2 (u,w) t z)⟩

/-- Extend a moving trivialization in the vertical path family. The
two end corrections stay strict since both cone edges were constant. -/
theorem strictTrack (hd : Mobile D) (he : Mobile E) (m : ℕ)
    {s t : MapRel (stage D m) E (skeleton X (r-1))}
    {f g : Maps (stage (column D r) m) E}
    (hf : Realizes m s f) (hg : Realizes m t g) (h : Track f g) :
    Track s t := by
  induction m generalizing E with
  | succ m ih =>
    exact unloopTrack (ih he.loop (curryRealizes hf) (curryRealizes hg) (loopTrack h))
  | zero =>
    obtain ⟨F,h0,h1,pr,ax,_⟩ := h
    by_cases pos : 0 ≤ r
    · obtain ⟨d,rfl⟩ : ∃ d : ℕ, r = ↑d := ⟨r.toNat,by omega⟩
      let B := column D d
      let C := (F.comp (show C(B.total × I,I × B.total) from ⟨Prod.swap,continuous_swap⟩)).curry
      let v : Maps B (vertical E) :=
        ⟨⟨fun z => ⟨C z,fun t => (pr t z).trans (pr 0 z).symm⟩,C.continuous.subtype_mk _⟩,
          pr 0,fun x => Subtype.ext (ContinuousMap.ext fun t => ax t x),fun _ j => j.elim⟩
      obtain ⟨u,G,a,b,p,hx,ed⟩ := Extension.strictify (n := d) hd (verticalMobile he)
        (Extension.coneTrivialization v)
      let ev (i : I) : C((vertical E).total,E.total) :=
        ⟨fun z => z.val i,(continuous_eval_const _).comp continuous_subtype_val⟩
      let k (i : I) : MapRel D E (lower X d) :=
        ⟨(ev i).comp u.map,fun z => ((u.map z).property i).trans (u.over z),
          fun x => congrArg (ev i) (u.based x),fun z hz => congrArg (ev i) (u.vanishes z hz)⟩
      have side (i : I) (j : Maps B E) (w : MapRel D E (lower X d)) (hw : Realizes 0 w j)
          (start : ∀ z, F (i,z) = j.map z) : Track w (k i) :=
        ⟨(ev i).comp G,fun z => (congrArg (ev i) (a z)).trans ((start _).trans (hw.1 () z)),
          fun z => congrArg (ev i) (b z),fun t z => ((G (t,z)).property i).trans (p t z),
          fun t x => congrArg (ev i) (hx t x),fun t z hz =>
            (congrArg (ev i) (ed t ⟨z,hz⟩)).trans ((start _).trans (hw.2 () t ⟨z,hz⟩))⟩
      let R := FibreEvaluation.Pinch.rel D E (lower X d)
      refine R.trans (side 0 f s hf h0) (R.trans ?_ (R.symm (side 1 g t hg h1)))
      exact ⟨⟨fun z => (u.map z.2).val z.1,continuous_eval.comp ((continuous_subtype_val.comp
        (u.map.continuous.comp continuous_snd)).prodMk continuous_fst)⟩,fun _ => rfl,fun _ => rfl,
        fun i => (k i).over,fun i => (k i).based,fun i => (k i).vanishes⟩
    · let j := includeBase D (skeleton X (r-1))
      refine ⟨F.comp ⟨fun z => (z.1,j.map z.2),continuous_fst.prodMk (j.map.continuous.comp continuous_snd)⟩,
        fun z => (h0 _).trans (hf.1 () z),fun z => (h1 _).trans (hg.1 () z),
        fun i z => pr i (j.map z),ax,?_⟩
      intro _ _ hz
      obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp hz
      omega

open FibreEvaluation
open FibreEvaluation.Towers (ops)
attribute [local instance] Pinch.stableGroup

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma joined {m : ℕ} {s t : MapRel (stage D (m+1)) E A}
    {f g : Maps (stage (obj D A) (m+1)) E} (a : Realizes (m+1) s f) (b : Realizes (m+1) t g) :
    Realizes (m+1) (Pinch.join s t) (Pinch.join f g) := by
  constructor
  · intro w z
    refine (Pinch.join_lat f g w.1 _).trans (Eq.trans ?_ (Pinch.join_lat s t w.1 _).symm)
    split
    · exact a.1 (_,w.2) z
    · exact b.1 (_,w.2) z
  · intro w u z
    refine (Pinch.join_lat f g w.1 _).trans ?_
    split
    · exact a.2 (_,w.2) u z
    · exact b.2 (_,w.2) u z

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma raised {m : ℕ} {s : MapRel (stage D m) E A}
    {f : Maps (stage (obj D A) m) E} (a : Realizes m s f) :
    Realizes (m+1) (FibreStableCone.up s) (FibreStableCone.up f) := by
  constructor
  · intro w z
    exact (FibreStableCone.up_lat f w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z))
      (a.1 w.2 z)).trans (FibreStableCone.up_lat s w.1 _).symm)
  · intro w t z
    exact (FibreStableCone.up_lat f w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z)) (a.2 w.2 t z)).trans
      (FibreStableCone.axis E w.1 _))

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma renameUp {D' E' : Sectioned X} (a : D = D') (b : E = E') (s : MapRel D E A) :
    Raises (renameMap a b s) (renameMap (congrArg Sectioned.suspend a)
      (congrArg Sectioned.suspend b) (FibreStableCone.up s)) := by
  cases a; cases b; exact FibreStableCone.up_lat s

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma renameTrack {D' E' : Sectioned X} (a : D = D') (b : E = E') (s t : MapRel D E A) :
    Track (renameMap a b s) (renameMap a b t) ↔ Track s t := by cases a; cases b; rfl

variable {r i k l}
abbrev src (p : C(U,X)) (l : ℕ) (r i : ℤ) := stage (column (source p l unitParam) r) (-i).toNat
abbrev StrictGroup (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (r i : ℤ) :=
  Stable (domain p l (-i).toNat) (codomain q k i.toNat) (skeleton X (r-1))

def strictClass (m : ℕ) (s : globalStrict p q k l r i m) : StrictGroup p q k l r i :=
  cls (D := domain p l (-i).toNat) (E := codomain q k i.toNat) (A := skeleton X (r-1)) m
    (renameMap (flatten (source p l unitParam) _ _).symm (flatten (bare q k) _ _).symm s)

def representsStrict (m : ℕ)
    (f : Maps (stage (src p l r i) m) (stage (codomain q k i.toNat) m))
    (y : StrictGroup p q k l r i) : Prop :=
  ∃ (s : globalStrict p q k l r i m)
    (g : Maps (stage (column (source p l unitParam) r) ((-i).toNat+m)) (codomain q k (i.toNat+m))),
    Realizes ((-i).toNat+m) s g ∧
    f = renameMap (flatten (column (source p l unitParam) r) _ _).symm
      (flatten (bare q k) _ _).symm g ∧ y = strictClass m s

omit [Finite (Σ j, Cell X j)] in
lemma step {m f} {y : StrictGroup p q k l r i} (h : representsStrict m f y) :
    ∃ g, Raises f g ∧ representsStrict (m+1) g y := by
  obtain ⟨s,g,a,rfl,rfl⟩ := h
  exact ⟨_,Encoding.renameRaise (flatten (column (source p l unitParam) r) (-i).toNat m).symm
    (flatten (bare q k) i.toNat m).symm g,_,_,raised a,rfl,Quot.sound (.raise
      (renameUp (flatten (source p l unitParam) (-i).toNat m).symm
        (flatten (bare q k) i.toNat m).symm s))⟩

lemma independent (hp : Fibration p) (hq : Fibration q) {m n f g}
    {x y : StrictGroup p q k l r i} (a : representsStrict m f x) (b : representsStrict n g y)
    (e : cls (D := src p l r i) (E := codomain q k i.toNat) m f =
      cls (D := src p l r i) (E := codomain q k i.toNat) n g) : x = y := by
  refine FiniteLayer.descendEq (D := src p l r i) (E := codomain q k i.toNat)
    representsStrict (fun _ _ _ => step) ?_ a b e
  rintro m _ _ _ _ ⟨s,u,hs,rfl,rfl⟩ ⟨t,v,ht,rfl,rfl⟩ h
  exact Quot.sound (.track ((renameTrack _ _ s t).mpr
    (strictTrack r (sourceMobile hp l) (Mobile.stage (Mobile.stage (coneMobile q hq) k)
      (i.toNat+m)) _ hs ht ((renameTrack _ _ u v).mp h))))

omit [Finite (Σ j, Cell X j)] in
lemma sum {m f g} {x y : StrictGroup p q k l r i}
    (a : representsStrict (m+2) f x) (b : representsStrict (m+2) g y) :
    representsStrict (m+2) (Pinch.join f g) (x+y) := by
  obtain ⟨s,u,hs,rfl,rfl⟩ := a
  obtain ⟨t,v,ht,rfl,rfl⟩ := b
  refine ⟨_,_,joined (m := (-i).toNat+(m+1)) hs ht,?_,?_⟩
  · exact (Shift.relabel_join (flatten (column (source p l unitParam) r) (-i).toNat (m+1)).symm
      (flatten (bare q k) i.toNat (m+2)).symm u v).symm
  · unfold strictClass
    refine (Pinch.sum_formula (domain p l (-i).toNat) (codomain q k i.toNat) (skeleton X (r-1)) m _ _).trans ?_
    exact congrArg (cls (D := domain p l (-i).toNat) (E := codomain q k i.toNat)
      (A := skeleton X (r-1)) (m+2)) (Shift.relabel_join
        (flatten (source p l unitParam) (-i).toNat (m+1)).symm
        (flatten (bare q k) i.toNat (m+2)).symm s t).symm

abbrev Col (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (r i : ℤ) :=
  SectionDegree.degree ops (column (source p l unitParam) r) (target q k) i

variable (J₀ : Adjunction ops.{u}) (hp : Fibration p) (hq : Fibration q)

def strictify (x : Col p q k l r i) : StrictGroup p q k l r i :=
  let a := represents J₀ r k l i hp hq x 0
  strictClass (r := r) (i := i) (k := k) (l := l) a.choose a.choose_spec.choose

lemma strictify_eq (x : Col p q k l r i) (m : ℕ) (s : globalStrict p q k l r i m)
    (h : ColumnEncodes p q k l ops r i m s x) :
    strictify J₀ hp hq x = strictClass m s := by
  let a := represents J₀ r k l i hp hq x 0
  obtain ⟨v,hv,tv,ev⟩ := a.choose_spec.choose_spec.2
  obtain ⟨u,hu,tu,eu⟩ := h
  refine independent hp hq (m := a.choose) (n := m)
    ⟨a.choose_spec.choose,v,⟨hv,tv⟩,rfl,rfl⟩ ⟨s,u,⟨hu,tu⟩,rfl,rfl⟩ ?_
  exact (pathEquiv ops hq k i (src p l r i)).injective (ev.symm.trans eu)

lemma late (x : Col p q k l r i) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ f, representsStrict m f (strictify J₀ hp hq x) ∧
      x = pathEquiv ops hq k i (src p l r i)
        (cls (D := src p l r i) (E := codomain q k i.toNat) m f) := by
  obtain ⟨N,s,_,e⟩ := represents J₀ r k l i hp hq x 0
  refine ⟨N,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    rw [strictify_eq J₀ hp hq x N s e]
    obtain ⟨u,a,b,h⟩ := e
    exact ⟨_,⟨s,u,⟨a,b⟩,rfl,rfl⟩,h⟩
  | succ m _ ih =>
    obtain ⟨f,hf,ex⟩ := ih
    obtain ⟨g,a,hg⟩ := step hf
    exact ⟨g,hg,ex.trans (congrArg (pathEquiv ops hq k i (src p l r i)) (Quot.sound (.raise a)))⟩

lemma strictify_add (x y : Col p q k l r i) :
    strictify J₀ hp hq (x+y) = strictify J₀ hp hq x + strictify J₀ hp hq y := by
  obtain ⟨m,hm⟩ := late J₀ hp hq x
  obtain ⟨n,hn⟩ := late J₀ hp hq y
  obtain ⟨d,hd⟩ := late J₀ hp hq (x+y)
  obtain ⟨f,hf,ef⟩ := hm (m+n+2) (by omega)
  obtain ⟨g,hg,eg⟩ := hn (m+n+2) (by omega)
  obtain ⟨v,hv,ev⟩ := hd d le_rfl
  refine independent hp hq hv (sum hf hg) ?_
  apply (pathEquiv ops hq k i (src p l r i)).injective
  refine ev.symm.trans ?_
  rw [ef,eg]
  refine (map_add (pathEquiv ops hq k i (src p l r i)) _ _).symm.trans ?_
  exact congrArg (pathEquiv ops hq k i (src p l r i))
    (Pinch.sum_formula _ _ ∅ (m+n) f g)

def strictHom : Col p q k l r i →+ StrictGroup p q k l r i where
  toFun := strictify J₀ hp hq
  map_add' := strictify_add J₀ hp hq
  map_zero' := by
    have h := strictify_add (r := r) (i := i) (k := k) (l := l) J₀ hp hq 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

open Composition ReductionMaps
open FilteredPairing (R outputStage Outputs)
open FibreStableCone (post)
open Puppe (action)

def pushLift {D Z : Sectioned pt.{u}} (d j : ℕ) (b : Stable (sphere d) D ∅) :
    Stable (stage D j) Z ∅ →+ Stable (sphere (d+j)) Z ∅ := by
  let f := fun x : Stable (stage D j) Z ∅ =>
    FiniteLayer.castSource (flatten (atPt (TOP05.Spaces.plus pt)) d j)
      (act (stage (sphere d) j) x (raiseBoth (sphere d) D j b))
  have add (x y) : f (x+y) = f x + f y := by
    unfold f
    rw [act_add,FiniteLayer.castSource_add]
  exact ⟨⟨f,add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← add,zero_add,add_zero])⟩,add⟩

section
variable (Y : Outputs ops q)
def coordinate {D : Sectioned X} (j : ℕ) (e : D = stage (fibreCone q) j)
    (A : Set X) (h : IsClosed A) : Maps (R (restrict D A)) (outputStage q j A) := by
  subst D
  let E := stage (fibreCone q) j
  let Z := outputStage q j A
  let U := based Z.total (Z.sec .unit)
  let w : C((restrict E A).total,U) :=
    ⟨fun z => (Y.out j).val A z.val,((Y.out j).cont A h).comp_continuous
      continuous_subtype_val (fun z => z.property)⟩
  let g := ThomFamilies.descend (restrict E A) (U := U) w (fun x => (Y.out j).axis A x.val)
  exact ⟨g.hom,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma coordinate_apply {D : Sectioned X} (j : ℕ) (e : D = stage (fibreCone q) j)
    (A : Set X) (h : IsClosed A) (z : (restrict D A).total) :
    ∃ w : (stage (fibreCone q) j).total, HEq w z.val ∧
    (coordinate Y j e A h).map ((restrict D A).collapse z) = (Y.out j).val A w := by
  subst D
  exact ⟨_,HEq.rfl,rfl⟩

variable {n : ℕ} {L : Cancellation ops.{u}}
  {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n ops a) {d₁ d₂ : C(sk X n,X)}
  {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
  (Q : Output q k l n ops L r i)

def shiftedInput (p : C(U,X)) (l n j : ℕ) :
    Maps (stage (R (rebase (inclusion X n) (source p l unitParam))) j)
      (R (rebase (inclusion X n) (domain p l j))) := by
  let D := rebase (inclusion X n) (source p l unitParam)
  let e := (reduction D).e j
  let g := induced (FiniteLayer.input (inclusion X n) (source p l unitParam) j)
  refine ⟨g.hom.comp ⟨e.symm,e.symm.continuous⟩,fun _ => rfl,?_,fun _ h => h.elim⟩
  intro x
  change g (e.symm ((reducedStage D j).sec .unit)) = _
  unfold e
  rw [← (reduction D).based,Homeomorph.symm_apply_apply]
  exact g.point_eq

def shiftedOutput (k n : ℕ) (r i : ℤ) :
    Maps (R (restrict (codomain q k i.toNat) (skeleton X (n-r))))
      (outputStage q (k+i.toNat) (skeleton X (-(r-n)))) := by
  exact renameMap rfl (congrArg (fun s => outputStage q (k+i.toNat) (skeleton X s))
    (show (n:ℤ)-r = -(r-n) by omega))
    (coordinate Y _ (flatten (fibreCone q) k i.toNat) _ (FibreFilteredPairing.closedSkeleton X _))

/-- Evaluate on the shifted families, then apply the lifted collapse
and undo the shift of the Thom tower. -/
def onStrict : StrictGroup p q k l r i →+ (FibreThomTower.diagram ops L q l).D (r-n) (i-n) := by
  letI := Encoding.compactSkeleton X ((n:ℤ)-r)
  letI : T2Space (TopCat.of (skeleton X ((n:ℤ)-r))) := inferInstanceAs (T2Space (skeleton X ((n:ℤ)-r)))
  let E := R (restrict (codomain q k i.toNat) (skeleton X (n-r)))
  let D := R (rebase (inclusion X n) (source p l unitParam))
  let Z := outputStage q (k+i.toNat) (skeleton X (-(r-n)))
  let ev := (T.bi (-i).toNat i.toNat).strictEvaluation (p := r) h
  let pre := action.pre E (shiftedInput p l n (-i).toNat)
  let out := post ops (stage D (-i).toNat) (shiftedOutput Y k n r i)
  let pair := pushLift (Z := Z) (n+k+l) (-i).toNat B.b
  exact Q.shift.right.symm.toAddMonoidHom.comp (pair.comp (out.comp (pre.comp ev)))

def columnHom : Col p q k l r i →+ (FibreThomTower.diagram ops L q l).D (r-n) (i-n) :=
  (onStrict Y B T h Q).comp (strictHom J₀ hp hq)

lemma columnHom_apply (x : Col p q k l r i) (m : ℕ) (s : globalStrict p q k l r i m)
    (hx : ColumnEncodes p q k l ops r i m s x) :
    columnHom J₀ hp hq Y B T h Q x = onStrict Y B T h Q (strictClass m s) :=
  congrArg (onStrict Y B T h Q) (strictify_eq J₀ hp hq x m s hx)

abbrev domR (p : C(U,X)) (l n : ℕ) := R (rebase (inclusion X n) (source p l unitParam))
abbrev targetR (q : C(V,X)) (k n : ℕ) (r i : ℤ) :=
  outputStage q (k+i.toNat) (skeleton X (-(r-n)))

section
variable [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]

def computed (m : ℕ) (s : globalStrict p q k l r i m) :
    Maps (stage (domR p l n) ((-i).toNat+m)) (stage (targetR q k n r i) m) :=
  let s' := renameMap (flatten (source p l unitParam) (-i).toNat m).symm
    (flatten (bare q k) i.toNat m).symm s
  let e := (T.bi (-i).toNat i.toNat).level (p := r) h m s'
  let g := FibreStableCone.comp (ops.liftMap (shiftedOutput Y k n r i) m)
    (FibreStableCone.comp e (ops.liftMap (shiftedInput p l n (-i).toNat) m))
  renameMap (flatten (domR p l n) (-i).toNat m) rfl g

lemma computed_eq (m : ℕ) (s : globalStrict p q k l r i m) :
    Q.shift.right (onStrict Y B T h Q (strictClass m s)) =
      FiniteLayer.applyAt (Z := targetR q k n r i) (n+k+l) (-i).toNat m B.b
        (computed Y T h m s) := by
  let s' := renameMap (flatten (source p l unitParam) (-i).toNat m).symm
    (flatten (bare q k) i.toNat m).symm s
  let e := (T.bi (-i).toNat i.toNat).level (p := r) h m s'
  let j := (-i).toNat
  let D := domR p l n
  let Z := targetR q k n r i
  let w := shiftedOutput Y k n r i
  let f := FibreStableCone.comp e (ops.liftMap (shiftedInput p l n j) m)
  let g := FibreStableCone.comp (ops.liftMap w m) f
  let c := cls (D := stage D j) (E := R (restrict (codomain q k i.toNat) (skeleton X (n-r)))) m f
  refine (Q.shift.right.apply_symm_apply (pushLift (Z := Z) (n+k+l) j B.b
    (post ops (stage D j) w c))).trans ?_
  have eq : post ops (stage D j) w c = cls (D := stage D j) (E := Z) m g :=
    FibreStableCone.post_cls ops w m f
  refine (congrArg (pushLift (Z := Z) (n+k+l) j B.b) eq).trans ?_
  exact congrArg (fun z => pushLift (Z := Z) (n+k+l) j B.b
    (cls (D := stage D j) (E := Z) m z))
    (FiniteLayer.cast_cancel (flatten D j m) rfl g).symm

lemma commonHeight (x : Col p q k l r i) (m : ℕ) (s : globalStrict p q k l r i m)
    (hx : ColumnEncodes p q k l ops r i m s x)
    (v : Maps (stage (sphere (n+k+l)) ((-i).toNat+m)) (stage (domR p l n) ((-i).toNat+m)))
    (hv : B.b = cls (D := sphere (n+k+l)) (E := domR p l n) ((-i).toNat+m) v) :
    Q.shift.right (columnHom J₀ hp hq Y B T h Q x) =
      cls (D := sphere (n+k+l+(-i).toNat)) (E := targetR q k n r i) m
        (renameMap (liftSphere (n+k+l) (-i).toNat m) rfl
          (FibreStableCone.comp (computed Y T h m s) v)) := by
  rw [columnHom_apply J₀ hp hq Y B T h Q x m s hx,computed_eq,hv]
  exact FiniteLayer.applyAt_cls (Z := targetR q k n r i) (n+k+l) (-i).toNat m v _
end
end
section
variable {F : Sectioned X}

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma nestedLift (v : Maps D E) (j m : ℕ) :
    O.liftMap (O.liftMap v j) m =
      renameMap (flatten D j m).symm (flatten E j m).symm (O.liftMap v (j+m)) := by
  induction m with
  | zero => exact O.start _
  | succ m ih =>
    rw [FibreStableCone.step_eq,ih]
    exact (upCast (flatten D j m).symm (flatten E j m).symm _).trans
      (congrArg (renameMap (flatten D j (m+1)).symm (flatten E j (m+1)).symm)
        (FibreStableCone.step_eq O v (j+m)).symm)
where
  upCast {D E D' E' : Sectioned X} (a : D = D') (b : E = E') (u : Maps D E) :
      FibreStableCone.up (renameMap a b u) =
        renameMap (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) (FibreStableCone.up u) := by
    cases a; cases b; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma restrictClass (P : Precomposition O) (v : Maps D E) (q : C(V,X)) (k : ℕ) (i : ℤ)
    (m : ℕ) (g : Maps (stage E ((-i).toNat+m)) (codomain q k (i.toNat+m))) :
    SectionDegree.restriction O P (target q k) v i
      (post O (stage E (-i).toNat) (pathIn O q k i)
        (cls (D := stage E (-i).toNat) (E := codomain q k i.toNat) m
          (renameMap (flatten E _ _).symm (flatten (bare q k) _ _).symm g))) =
    post O (stage D (-i).toNat) (pathIn O q k i)
      (cls (D := stage D (-i).toNat) (E := codomain q k i.toNat) m
        (renameMap (flatten D _ _).symm (flatten (bare q k) _ _).symm
          (comp g (O.liftMap v ((-i).toNat+m))))) := by
  unfold SectionDegree.restriction
  erw [Interval.FlatRow.post_pre,preCls,nestedLift]
  apply congrArg
  apply congrArg
  exact castComp _ _ _ _ _
where
  castComp {A B C A' B' C' : Sectioned X} (a : A = A') (b : B = B') (c : C = C')
      (f : Maps B C) (v : Maps A B) :
      comp (renameMap b c f) (renameMap a b v) = renameMap a c (comp f v) := by
    cases a; cases b; cases c; rfl

def weaken (m : ℕ) (s : globalStrict p q k l (r+1) i m) : globalStrict p q k l r i m :=
  ⟨s.map,s.over,s.based,fun z hz => s.vanishes z (Transport.nested (by omega : r-1 ≤ r+1-1) hz)⟩

omit [Finite (Σ j, Cell X j)] in
lemma encode_inclusion (P : Precomposition O) (m : ℕ) (s : globalStrict p q k l (r+1) i m)
    (x) (e : ColumnEncodes p q k l O (r+1) i m s x) :
    ColumnEncodes p q k l O r i m (weaken (r := r) m s)
      (SectionDegree.restriction O P (target q k) (Relative.advance (source p l unitParam) r) i x) := by
  obtain ⟨g,u,v,rfl⟩ := e
  let D := source p l unitParam
  let c := (-i).toNat+m
  let j := Relative.advance D r
  refine ⟨comp g (O.liftMap j c),?_,?_,restrictClass P j q k i m g⟩
  · intro w z
    exact (congrArg g.map (liftWord O j c w ((includeBase D (skeleton X (r-1))).map z))).trans (u w z)
  · intro w t z
    exact (congrArg g.map (liftWord O j c w (Relative.cylinder D (skeleton X (r-1)) (t,z)))).trans
      (v w t ⟨z.val,Transport.nested (by omega : r-1 ≤ r+1-1) z.property⟩)

omit [Finite (Σ j, Cell X j)] in
lemma projection {P : Precomposition O} {L : Cancellation O}
    (C : SectionModel.Comparison O P L (source p l unitParam) (target q k) (stepIncl r) i)
    (m : ℕ) (s : globalStrict p q k l r i m)
    (x) (e : ColumnEncodes p q k l O r i m s x) :
    Encodes p q k l O r i m (Transport.strictRestriction (Extension.absolute s) r s.vanishes)
      (C.iso.symm (SectionDegree.toLayer O P L (target q k)
        (Relative.advance (source p l unitParam) r) i x)) := by
  obtain ⟨g,u,v,rfl⟩ := e
  let D := source p l unitParam
  let c := (-i).toNat+m
  refine ⟨comp g (O.liftMap C.res c),?_,?_,C.iso.symm_apply_eq.mpr ?_⟩
  · intro w z
    refine ⟨⟨_,Transport.nested (show r+1-1 ≤ r by omega) (Encoding.partWord D c w z).property⟩,
      rfl,?_⟩
    refine (congrArg g.map (liftWord O C.res c w _)).trans ?_
    rw [C.res_piece]
    exact u w z.val
  · intro w t z
    refine (congrArg g.map (liftWord O C.res c w _)).trans ?_
    rw [C.res_edge]
    exact v w t z
  · exact (C.j _).symm.trans (congrArg C.iso (restrictClass P C.res q k i m g))
end
end IndexGeometry.TOP08.CollapseComparison.Column

namespace IndexGeometry.TOP08.CollapseComparison.Shifts
open ThomFamily FibreEvaluationSpec SectionModel FilteredPairing.Transport FibreThomTower
open FibreStableCone FibreEvaluation
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {O : Operations.{u}} {L : Cancellation O}
inductive Shifted (O : Operations.{u}) (L : Cancellation O) (D : Sectioned pt.{u}) (a b : ℕ) :
    ∀ {c d}, (grp O a b D ≃+ grp O c d D) → Prop
| start : Shifted O L D a b (AddEquiv.refl (grp O a b D))
| step {c d} {e : grp O a b D ≃+ grp O c d D} : Shifted O L D a b e →
    Shifted O L D a b (c := c+1) (d := d+1)
      (e.trans (suspendClass O L (src c) (stage D d)))

variable {a b c d : ℕ} {v : Arrow.{u}} {p : FilteredPairing.Transport.Change O v a b c d}

lemma right (h : Route O L v a b p) : Shifted O L v.V a b p.right := by
  induction h with
  | start => exact .start
  | @next c d p _ s ih =>
    have eq : (p.trans s.change).right =
        p.right.trans (suspendClass O L (src c) (stage v.V d)) :=
      AddEquiv.ext fun x => s.right (p.right x)
    rw [eq]
    exact .step ih

variable {D E : Sectioned pt.{u}} {e : grp O a b D ≃+ grp O c d D}
lemma le (h : Shifted O L D a b e) : a ≤ c := by
  induction h with
  | start => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

lemma natural (laws : StableConeLaws O L) (f : Maps D E) (h : Shifted O L D a b e)
    {g : grp O a b E ≃+ grp O c d E} (k : Shifted O L E a b g) (x : grp O a b D) :
    g (FibreThomTower.induced O f a b x) = FibreThomTower.induced O f c d (e x) := by
  induction h with
  | start =>
    cases k with
    | start => rfl
    | step y => have := le y; omega
  | @step c d e h ih =>
    cases k with
    | start => have := le h; omega
    | @step _ _ g k =>
      change suspendClass O L (src c) (stage E d) (g _) = _
      rw [ih k]
      refine (FibreFilteredPairing.Descent.susp_nat O L laws (src c) (O.liftMap f d) (e x)).trans ?_
      rw [one_eq,← step_eq]
      rfl

end IndexGeometry.TOP08.CollapseComparison.Shifts

namespace IndexGeometry.TOP08.CollapseComparison.Column
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation.ReductionMaps
open FibreEvaluation.Towers (ops)
open FilteredPairing (R Outputs outputStage)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {W X U V : TopCat.{u}} {D E : Sectioned X}

def convert {D E : Sectioned X} (e : D = E) (z : D.total) : E.total := e ▸ z

lemma convert_heq (e : D = E) (z : D.total) : HEq (convert e z) z := by cases e; rfl
lemma convert_lat (e : D = E) (t : I) (z : D.total) :
    convert (congrArg Sectioned.suspend e) (D.latitude (t,z)) = E.latitude (t,convert e z) := by
  cases e; rfl

lemma latSurj (D : Sectioned X) (z : D.suspend.total) : ∃ t v, z = D.latitude (t,v) := by
  obtain ⟨w,v,h⟩ := Encoding.readVanishing.allWords D 1 z
  exact ⟨w.1,v,h⟩

lemma castLat {D E D' E' : Sectioned X} (a : D = D') (b : E = E') (v : Maps D E)
    (f : Maps D.suspend E.suspend) (hf : Raises v f) :
    Raises (renameMap a b v)
      (renameMap (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) f) := by
  cases a; cases b; exact hf

variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {r i : ℤ}

omit [Finite (Σ j, Cell X j)] in
lemma input_expansion (p : C(U,X)) (l n j : ℕ) [LocallyCompactSpace (sk X n)]
    (b : Reduction (rebase (inclusion X n) (source p l unitParam))) (m : ℕ)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) (j+m)).total) :
    let ι := inclusion X n
    let D := source p l unitParam
    let A := rebase ι D
    let B := rebase ι (stage D j)
    ∃ y : (stage B m).total,
      (renameMap (flatten (R A) j m) rfl (ops.liftMap (shiftedInput p l n j) m)).map
        (b.e (j+m) ((stage A (j+m)).collapse z)) =
        (reduction B).e m ((stage B m).collapse y) ∧
      convert (congrArg (rebase ι) (flatten D j m)) ((Transport.inputAt ι (stage D j) m).map y) =
        changedInput ι D (j+m) z := by
  let ι := inclusion X n
  let D := source p l unitParam
  let A := rebase ι D
  let B := rebase ι (stage D j)
  have eq (d : ℕ) (v : (stage A d).total) :
      b.e d ((stage A d).collapse v) = (reduction A).e d ((stage A d).collapse v) := by
    induction d with
    | zero => exact (b.zero _).trans ((reduction A).zero _).symm
    | succ d ih =>
      obtain ⟨t,w,rfl⟩ := latSurj (stage A d) v
      rw [b.lat,(reduction A).lat,ih]
  induction m with
  | zero =>
    let y := changedInput ι D j z
    refine ⟨y,?_,?_⟩
    · dsimp only
      rw [eq,ops.start]
      exact (congrArg (fun x => FibreEvaluation.induced (FiniteLayer.input ι D j) x)
        (((reduction A).e j).symm_apply_apply ((stage A j).collapse z))).trans
        ((reduction B).zero _).symm
    · exact Subtype.ext (Prod.ext rfl rfl)
  | succ m ih =>
    obtain ⟨t,w,rfl⟩ := latSurj (stage A (j+m)) z
    obtain ⟨y,ey,hy⟩ := ih w
    refine ⟨(stage B m).latitude (t,y),?_,?_⟩
    · dsimp only
      erw [b.lat,(reduction B).lat]
      refine (castLat (flatten (R A) j m) rfl _ _ (ops.step (shiftedInput p l n j) m) t _).trans ?_
      exact congrArg (fun v => (reducedStage B m).latitude (t,v)) ey
    · exact (convertInput (flatten D j m) t ((Transport.inputAt ι (stage D j) m).map y)).trans
        (congrArg (Transport.latInput t) hy)
where
  convertInput {D E : Sectioned X} (e : D = E) (t : I)
      (z : (rebase (inclusion X n) D).total) :
      convert (congrArg (rebase (inclusion X n)) (congrArg Sectioned.suspend e))
        (Transport.latInput t z) =
        Transport.latInput t (convert (congrArg (rebase (inclusion X n)) e) z) := by
    cases e; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma renamedVal {D D' E E' : Sectioned X} (a : D = D') (b : E = E') (v : Maps D E)
    (z : D.total) :
    (renameMap a b v).map (convert a z) = convert b (v.map z) := by cases a; cases b; rfl

lemma output_expansion (Y : Outputs ops q) (k n : ℕ) (r i : ℤ)
    [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
    (m : ℕ) (z : (restrict (stage (codomain q k i.toNat) m) (skeleton X (n-r))).total) :
    let E := codomain q k i.toNat
    let A := skeleton X (n-r)
    let B := skeleton X (-(r-n))
    let D := restrict E A
    let a := (flatten (bare q k) i.toNat m).trans (flatten (fibreCone q) k (i.toNat+m))
    let b := (flatten (atPt (thomOn q B)) (k+i.toNat) m).trans
      (congrArg (stage (atPt (thomOn q B))) (Nat.add_assoc k i.toNat m))
    convert b ((ops.liftMap (shiftedOutput Y k n r i) m).map
      ((reduction D).e m ((stage D m).collapse ((Transport.outputAt E A m).map z)))) =
      (Y.out (k+(i.toNat+m))).val B (convert a z.val) := by
  let E := codomain q k i.toNat
  let A := skeleton X (n-r)
  let B := skeleton X (-(r-n))
  let D := restrict E A
  let Z := targetR q k n r i
  let a (m : ℕ) := (flatten (bare q k) i.toNat m).trans (flatten (fibreCone q) k (i.toNat+m))
  let b (m : ℕ) := (flatten (atPt (thomOn q B)) (k+i.toNat) m).trans
      (congrArg (stage (atPt (thomOn q B))) (Nat.add_assoc k i.toNat m))
  induction m with
  | zero =>
    dsimp only
    rw [ops.start,(reduction D).zero]
    have ez : (Transport.outputAt E A 0).map z = z :=
      Subtype.ext (Transport.outputAt_down E A 0 z)
    rw [ez]
    let f := coordinate Y _ (flatten (fibreCone q) k i.toNat) A (FibreFilteredPairing.closedSkeleton X _)
    obtain ⟨w,hw,eq⟩ := coordinate_apply Y _ (flatten (fibreCone q) k i.toNat) A
      (FibreFilteredPairing.closedSkeleton X _) z
    have ew : convert (a 0) z.val = w := eq_of_heq ((convert_heq _ _).trans hw.symm)
    let e := show (n:ℤ)-r = -(r-n) by omega
    let G := fun s => outputStage q (k+i.toNat) (skeleton X s)
    change (renameMap rfl (congrArg G e) f).map (D.collapse z) =
      (Y.out (k+i.toNat)).val B (convert (a 0) z.val)
    refine (renamedVal rfl (congrArg G e) f (D.collapse z)).trans ?_
    rw [ew]
    exact (congrArg (convert (congrArg G e)) eq).trans
      (congrArgDep Y (k+i.toNat) w e)
  | succ m ih =>
    obtain ⟨t,v,hv⟩ := latSurj (stage E m) z.val
    have h : (stage E m).proj v ∈ A := by
      have := z.property
      rw [hv] at this
      exact this
    let u : (restrict (stage E m) A).total := ⟨v,h⟩
    have hz : z = ⟨(stage E m).latitude (t,u.val),u.property⟩ := Subtype.ext hv
    subst z
    dsimp only
    erw [Transport.outputAt_lat,(reduction D).lat,ops.step]
    refine (convert_lat (b m) t _).trans ?_
    refine (congrArg (fun y => (outputStage q (k+(i.toNat+m)) B).latitude (t,y)) (ih u)).trans ?_
    refine (Y.lat _ B t _).symm.trans ?_
    exact congrArg ((Y.out _).val B) (convert_lat (a m) t u.val).symm
where
  congrArgDep (Y : Outputs ops q) (j : ℕ) (w : (stage (fibreCone q) j).total) {s t : ℤ}
      (e : s = t) : convert (congrArg (fun s => outputStage q j (skeleton X s)) e)
        ((Y.out j).val (skeleton X s) w) = (Y.out j).val (skeleton X t) w := by cases e; rfl

section
variable {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}
  [LocallyCompactSpace W]

def moveTransport {D' E' : Sectioned X} (a : D = D') (b : E = E')
    (T : Transport D E H K) : Transport D' E' H K := a ▸ b ▸ T

omit [Finite (Σ j, Cell X j)] in
lemma nestedTransport (T : Transport D E H K) (a b m : ℕ) :
    moveTransport (flatten D a m) (flatten E b m) ((T.bi a b).iterate m) =
      T.bi (a+m) (b+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (susp (flatten D a m) (flatten E b m) _).trans (congrArg (fun v => v.suspend) ih)
where
  susp {D E D' E' : Sectioned X} (a : D = D') (b : E = E') (v : Transport D E H K) :
      moveTransport (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) v.suspend =
        (moveTransport a b v).suspend := by cases a; cases b; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] [LocallyCompactSpace W] in
lemma end_cast {D' E' : Sectioned X} (a : D = D') (b : E = E')
    (T : Transport D E H K) {A : Set X} (s : MapRel D' E' A) (z : (rebase ι D).total) :
    convert b (T.endpoint (Extension.absolute (renameMap a.symm b.symm s)) z) =
      (moveTransport a b T).endpoint (Extension.absolute s) (convert (congrArg (rebase ι) a) z) := by
  cases a; cases b; rfl

omit [Finite (Σ j, Cell X j)] in
lemma endpoint (T : Transport D E H K) (a b m : ℕ) {A : Set X}
    (s : MapRel (stage D (a+m)) (stage E (b+m)) A)
    (z : (rebase ι (stage (stage D a) m)).total) :
    convert (flatten E b m) (((T.bi a b).iterate m).endpoint (Extension.absolute
      (renameMap (flatten D a m).symm (flatten E b m).symm s)) z) =
    (T.bi (a+m) (b+m)).endpoint (Extension.absolute s)
      (convert (congrArg (rebase ι) (flatten D a m)) z) := by
  rw [end_cast (flatten D a m) (flatten E b m),nestedTransport]
end

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_trans {A B C : Sectioned X} (a : A = B) (b : B = C) (z : A.total) :
    convert (a.trans b) z = convert b (convert a z) := by cases a; cases b; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma castCompVal {A B C A' : Sectioned X} (a : A = A') (f : Maps A B) (g : Maps B C)
    (z : A'.total) :
    (renameMap a rfl (FibreStableCone.comp g f)).map z = g.map ((renameMap a rfl f).map z) := by
  cases a; rfl


omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_base {ι : C(W,X)} (a : D = E) (z : (rebase ι D).total) :
    (convert (congrArg (rebase ι) a) z).val.1 = z.val.1 := by cases a; rfl

variable {d₁ d₂ : C(sk X n,X)}
  {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (Y : Outputs ops q) (T : Transport (source p l unitParam) (bare q k) H K)
  (h : productSkeleton d₁ d₂ n)
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]

lemma pointwise (b : Reduction (rebase (inclusion X n) (source p l unitParam)))
    (m : ℕ) (s : globalStrict p q k l r i m)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) ((-i).toNat+m)).total) :
    let D := source p l unitParam
    let A := rebase (inclusion X n) D
    let c := (-i).toNat+m
    let d := i.toNat+m
    let w := changedInput (inclusion X n) D c z
    let y := (computed Y T h m s).map (b.e c ((stage A c).collapse z))
    let B := skeleton X (-(r-n))
    let e := (flatten (atPt (thomOn q B)) (k+i.toNat) m).trans
      (congrArg (stage (atPt (thomOn q B))) (Nat.add_assoc k i.toNat m))
    (d₂ w.val.1 ∈ skeleton X (r-1) → y = (stage (targetR q k n r i) m).sec .unit) ∧
    (d₁ w.val.1 ∈ B → convert e y = (Y.out (k+d)).val B
      (convert (flatten (fibreCone q) k d) ((T.bi c d).endpoint (Extension.absolute s) w))) := by
  let ι := inclusion X n
  let D := source p l unitParam
  let A := rebase ι D
  let j := (-i).toNat
  let c := j+m
  let d := i.toNat+m
  let w := changedInput ι D c z
  let U := rebase ι (stage D j)
  let E := bare q k
  let s' := renameMap (flatten D j m).symm (flatten E i.toNat m).symm s
  let v := T.bi j i.toNat
  let out := ops.liftMap (shiftedOutput Y k n r i) m
  obtain ⟨u,hu,eu⟩ := input_expansion p l n j b m z
  let y := (Transport.inputAt ι (stage D j) m).map u
  have base : (stage U m).proj u = w.val.1 :=
    (convert_base (flatten D j m) y).symm.trans (congrArg (fun z => z.val.1) eu)
  have calcEq : (computed Y T h m s).map (b.e c ((stage A c).collapse z)) =
      out.map ((v.level (p := r) h m s').map ((reduction U).e m ((stage U m).collapse u))) := by
    refine (castCompVal (flatten (R A) j m) _ out _).trans ?_
    refine congrArg out.map ((castCompVal (flatten (R A) j m) _ (v.level (p := r) h m s') _).trans ?_)
    exact congrArg (v.level (p := r) h m s').map hu
  dsimp only
  rw [calcEq]
  constructor
  · intro hz
    exact (congrArg out.map (v.level_old h m s' u (base.symm ▸ hz))).trans (out.based _)
  · intro hz
    have h1 : d₁ ((stage U m).proj u) ∈ skeleton X (n-r) := by
      rw [base,show (n:ℤ)-r = -(r-n) by omega]
      exact hz
    let a := (v.iterate m).endpoint (Extension.absolute s') y
    let t : (restrict (stage (codomain q k i.toNat) m) (skeleton X (n-r))).total :=
      ⟨a,((v.iterate m).endpointOver (Extension.absolute s') y).symm ▸ h1⟩
    erw [v.level_new h m s' u h1]
    refine (output_expansion Y k n r i m t).trans ?_
    apply congrArg
    refine (convert_trans (flatten E i.toNat m) (flatten (fibreCone q) k d) a).trans ?_
    exact congrArg (convert (flatten (fibreCone q) k d)) ((endpoint T j i.toNat m s y).trans
      (congrArg ((T.bi c d).endpoint (Extension.absolute s)) eu))

open TOP05.Couples
variable {P : Precomposition ops.{u}} {L : Cancellation ops.{u}}
  {a : classes (bare p l) (n+k+l)}
  {S : SectionTower ops P L p q k l unitParam} {U' : FibreThomTower.ThomTower ops L q l}
  (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
  (B : Presentation (FibreThomTower.diagram ops L q l) U'.couple U'.target)
  (C : Comparisons ops P L (source p l unitParam) (target q k))
  (u : Lift p k l n ops a) (Q : ∀ r i, Output q k l n ops L r i)
  (hp : Fibration p) (hq : Fibration q)

def towerMap (r i : ℤ) : S.C.D r i →+ (translate U'.couple n).D r i :=
  (B.d (r-n) (i-n)).symm.toAddMonoidHom.comp
    ((columnHom S.J hp hq Y u T h (Q r i)).comp (A.d r i).toAddMonoidHom)

lemma formula (x : S.C.D r i) (m : ℕ) (s : globalStrict p q k l r i m)
    (hx : ColumnEncodes p q k l ops r i m s (A.d r i x)) :
    ColumnValue p q k l n (layerDataOf (S := S) (T := U') hp hq A B C u h T Q) Y r i m s
      (B.d (r-n) (i-n) (towerMap Y T h A B u Q hp hq r i x)) := by
  intro v hv
  refine ⟨computed Y T h m s,?_,?_⟩
  · intro z
    obtain ⟨old,new⟩ := pointwise Y T h u.reduction m s z
    refine ⟨old,fun hz => ?_⟩
    let c := (-i).toNat+m
    let d := i.toNat+m
    let w := changedInput (inclusion X n) (source p l unitParam) c z
    let M := T.bi c d
    let E := codomain q k d
    let y : Graph (Y := TopCat.of (I × sk X n)) K.toContinuousMap E.proj :=
      ⟨((1,w.val.1),s.map (M.inFamily (1,w))),((s.over _).trans (M.inputOver 1 w)).symm⟩
    let e : (rebase (inclusion X n) E).total := ⟨(w.val.1,M.back.move y),(M.back.proj y).symm⟩
    let t := (M.endpoint (Extension.absolute s) w)
    refine ⟨y,e,convert (flatten (fibreCone q) k d) t,rfl,rfl,convert_heq _ _,?_⟩
    exact (convert_heq _ _).symm.trans (heq_of_eq (new hz))
  · have e : B.d (r-n) (i-n) (towerMap Y T h A B u Q hp hq r i x) =
        columnHom S.J hp hq Y u T h (Q r i) (A.d r i x) :=
      (B.d (r-n) (i-n)).apply_symm_apply _
    exact (congrArg (Q r i).shift.right e).trans
      (commonHeight S.J hp hq Y u T h (Q r i) _ m s hx v hv)


include hp hq in
omit [LocallyCompactSpace (sk X n)] [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] in
lemma common (x : S.C.D r i) :
    ∃ m s v, ColumnEncodes p q k l ops r i m s (A.d r i x) ∧
      u.b = cls (D := sphere (n+k+l)) (E := domR p l n) ((-i).toNat+m) v := by
  obtain ⟨N,s,_,e⟩ := represents S.J r k l i hp hq (A.d r i x) 0
  obtain ⟨m,hm,v,hv⟩ := FibreFilteredPairing.late ops _ _ u.b N
  obtain ⟨w,hw⟩ := FibreFilteredPairing.StablePair.sync ops (D := sphere (n+k+l))
    (E := domR p l n) m v ((-i).toNat+m) (by omega)
  suffices ∃ t, ColumnEncodes p q k l ops r i m t (A.d r i x) by
    exact ⟨m,this.choose,w,this.choose_spec,hv.trans hw⟩
  clear w hw v hv
  induction m,hm using Nat.le_induction with
  | base => exact ⟨s,e⟩
  | succ m _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨_,encode_raise r k l i m t _ ht⟩

abbrev coordEq (q : C(V,X)) (k j m : ℕ) (A : Set X) :=
  (flatten (atPt (thomOn q A)) (k+j) m).trans
      (congrArg (stage (atPt (thomOn q A))) (Nat.add_assoc k j m))

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma output_nat {A B : Set X} (inc : A ⊆ B) (k j m : ℕ)
    (z : (stage (outputStage q (k+j) A) m).total) :
    convert (coordEq q k j m B)
      ((ops.liftMap (FilteredPairing.outputMap ops q (k+j) inc) m).map z) =
    (FilteredPairing.outputMap ops q (k+(j+m)) inc).map (convert (coordEq q k j m A) z) := by
  induction m with
  | zero => rw [ops.start]; rfl
  | succ m ih =>
    obtain ⟨t,v,rfl⟩ := latSurj (stage (outputStage q (k+j) A) m) z
    erw [ops.step,convert_lat (coordEq q k j m B),ih,convert_lat (coordEq q k j m A)]
    exact (ops.step _ _ _ _).symm

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_proj (a : D = E) (z : D.total) : E.proj (convert a z) = D.proj z := by cases a; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_inj (a : D = E) : Function.Injective (convert a) := by cases a; exact fun _ _ e => e

theorem stepSub (X : TopCat.{u}) [CWStructure X] (n : ℕ) (r : ℤ) :
    skeleton X (-(r+1-n)) ⊆ skeleton X (-(r-n)) := Transport.nested (by omega)

variable [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))]

lemma computed_inc (m : ℕ) (s : globalStrict p q k l (r+1) i m) :
    computed Y T h m (weaken (r := r) m s) =
      FibreStableCone.comp
        (ops.liftMap (FilteredPairing.outputMap ops q (k+i.toNat) (stepSub X n r)) m)
        (computed Y T h m s) := by
  let f := computed Y T h m (weaken (r := r) m s)
  let g := computed Y T h m s
  let j := ops.liftMap (FilteredPairing.outputMap ops q (k+i.toNat) (stepSub X n r)) m
  let D := source p l unitParam
  let A := rebase (inclusion X n) D
  let c := (-i).toNat+m
  let d := i.toNat+m
  apply FibreStableCone.extMap
  intro z
  induction z using reduced_ind (reduction A) c with
  | base => exact (f.based _).trans ((congrArg j.map (g.based _)).trans (j.based _)).symm
  | mk z =>
    let w := changedInput (inclusion X n) D c z
    let b := (reduction A).e c ((stage A c).collapse z)
    let M := T.bi c d
    let y := M.endpoint (Extension.absolute s) w
    let e := flatten (fibreCone q) k d
    let a := coordEq q k i.toNat m (skeleton X (-(r-n)))
    have proj : (stage (fibreCone q) (k+d)).proj (convert e y) = d₁ w.val.1 :=
      (convert_proj e y).trans (M.endpointOver _ w)
    obtain ⟨old,new⟩ := pointwise Y T h (reduction A) m s z
    obtain ⟨old',new'⟩ := pointwise Y T h (reduction A) m (weaken (r := r) m s) z
    change f.map b = j.map (g.map b)
    rcases Transport.covers (p := r+1) h w.val.1 with ho|hn
    · rw [old ho,j.based]
      rcases Transport.covers (p := r) h w.val.1 with ho'|hn'
      · exact old' ho'
      · have kill : y = (codomain q k d).sec (d₁ w.val.1) := by
          apply M.endpointZero
          have a1 := (M.inputOver 1 w).trans (K.apply_one _)
          exact (s.vanishes _ (a1.symm ▸ ho)).trans (congrArg (codomain q k d).sec a1)
        apply convert_inj a
        refine (new' (Transport.nested (by omega) hn')).trans ?_
        change (Y.out (k+d)).val _ (convert e y) = _
        rw [kill,sec_cast,(Y.out (k+d)).axis,sec_cast]
    · apply convert_inj a
      refine (new' (Transport.nested (by omega) hn)).trans ?_
      refine Eq.trans ?_ (output_nat (q := q) (stepSub X n r) k i.toNat m (g.map b)).symm
      refine ((Y.out (k+d)).natural (stepSub X n r) (convert e y)
        (proj.symm ▸ Transport.nested (by omega) hn)).symm.trans ?_
      exact congrArg _ (new (Transport.nested (by omega) hn)).symm
where
  sec_cast {X : TopCat.{u}} {D E : Sectioned X} (e : D = E) (x : X) :
      convert e (D.sec x) = E.sec x := by cases e; rfl


omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma post_common {D D' E F G : Sectioned pt.{u}} (e : D = D') (m : ℕ)
    (v : Maps D E) (f : Maps E (stage F m)) (g : Maps F G) {S : Sectioned pt.{u}}
    (hd : stage S m = D') :
    FibreStableCone.post ops S g (cls (D := S) (E := F) m
      (renameMap (e.trans hd.symm) rfl (FibreStableCone.comp f v))) =
      cls (D := S) (E := G) m (renameMap (e.trans hd.symm) rfl
        (FibreStableCone.comp (FibreStableCone.comp (ops.liftMap g m) f) v)) := by
  cases e
  subst D
  exact FibreStableCone.post_cls ops g m _

omit [Finite (Σ j, Cell X j)] [LocallyCompactSpace (sk X n)]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma read_inc (a b i : ℤ) (e : b = a+1)
    (inc : skeleton X (-b) ⊆ skeleton X (-a))
    (x : U'.couple.D b i) :
    B.d a i ((U'.couple.i a b i e).hom x) =
      FibreThomTower.induced ops (FibreThomTower.sub q inc)
        (FibreThomTower.pos l i) (FibreThomTower.neg l i) (B.d b i x) := by
  subst b
  exact B.inc a i x

omit [Finite (Σ j, Cell X j)] [LocallyCompactSpace (sk X n)]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma shifted_inc (laws : FibreStableCone.StableConeLaws ops L)
    (x : (translate U'.couple n).D (r+1) i) :
    (Q r i).shift.right (B.d (r-n) (i-n) (TOP05.Couples.i (translate U'.couple n) r i x)) =
    FibreThomTower.induced ops (FibreThomTower.sub q (stepSub X n r))
      (n+k+l+(-i).toNat) (k+i.toNat)
      ((Q (r+1) i).shift.right (B.d (r+1-n) (i-n) x)) := by
  refine (congrArg (Q r i).shift.right
    (read_inc B (r-n) (r+1-n) (i-n) (by omega) (stepSub X n r) x)).trans ?_
  exact Shifts.natural laws _ (Shifts.right (Q (r+1) i).route)
    (Shifts.right (Q r i).route) _

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma tower_read (x : S.C.D r i) :
    B.d (r-n) (i-n) (towerMap Y T h A B u Q hp hq r i x) =
      columnHom S.J hp hq Y u T h (Q r i) (A.d r i x) :=
  (B.d (r-n) (i-n)).apply_symm_apply _

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma ci (laws : FibreStableCone.StableConeLaws ops L) (r i : ℤ) (x : S.C.D (r+1) i) :
    towerMap Y T h A B u Q hp hq r i (TOP05.Couples.i S.C r i x) =
      TOP05.Couples.i (translate U'.couple n) r i (towerMap Y T h A B u Q hp hq (r+1) i x) := by
  let : ∀ j, CompactSpace (TopCat.of (skeleton X j)) := Encoding.compactSkeleton X
  let : ∀ j, T2Space (TopCat.of (skeleton X j)) := fun j => inferInstanceAs (T2Space (skeleton X j))
  obtain ⟨m,s,v,hs,hv⟩ := common A u hp hq x
  have hw : ColumnEncodes p q k l ops r i m (weaken (r := r) m s)
      (A.d r i (TOP05.Couples.i S.C r i x)) := by
    rw [A.inc]
    exact encode_inclusion P m s _ hs
  apply (B.d (r-n) (i-n)).injective
  apply (Q r i).shift.right.injective
  refine Eq.trans ?_ (shifted_inc B Q laws _).symm
  erw [tower_read,tower_read,commonHeight S.J hp hq Y u T h (Q r i) _ m _ hw v hv,
    commonHeight S.J hp hq Y u T h (Q (r+1) i) _ m _ hs v hv,computed_inc]
  exact (post_common (S := sphere (n+k+l+(-i).toNat)) (liftSphere (n+k+l) (-i).toNat m)
    m v (computed Y T h m s) (FilteredPairing.outputMap ops q (k+i.toNat) (stepSub X n r)) rfl).symm


section Project
open FibreSectionModel.Layer
omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma outWord (m : ℕ) (A : Set X) (w : Word m) (z : (fibreCone q).total) :
    (Y.out m).val A (atWord (fibreCone q) m w z) =
      atWord (atPt (thomOn q A)) m w ((Y.out 0).val A z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (Y.lat m A w.1 _).trans (congrArg (fun y => (outputStage q m A).latitude (w.1,y)) (ih w.2))

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_symm (e : D = E) (z : D.total) : convert e.symm (convert e z) = z := by cases e; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma convert_sec (e : D = E) (x : X) : convert e (D.sec x) = E.sec x := by cases e; rfl

omit [Finite (Σ j, Cell X j)] [LocallyCompactSpace (sk X n)]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma project_base (z : CollapseComparison.upper (codomain q k i.toNat) n r) :
    let R := Q r i
    let A := skeleton X (-(r-n))
    let e := flatten (fibreCone q) k i.toNat
    R.project.map ((incl _).map ((Y.out (k+i.toNat)).val A (convert e z.val))) =
      insertLayer _ n r z := by
  let R := Q r i
  let A := skeleton X (-(r-n))
  let E := codomain q k i.toNat
  let e := flatten (fibreCone q) k i.toNat
  let j := k+i.toNat
  obtain ⟨w,y,hy⟩ := Encoding.readVanishing.allWords (fibreCone q) j (convert e z.val)
  have hz : (fibreCone q).proj y ∈ A := by
    have eq := (convert_proj e z.val).symm.trans
      ((congrArg (stage (fibreCone q) j).proj hy).trans (Encoding.word_over _ _ _ _))
    exact eq ▸ Transport.nested (by omega : (n:ℤ)-r ≤ -(r-n)) z.property
  dsimp only
  rw [hy,outWord]
  induction y using Quot.ind with
  | _ y =>
    rcases y with (x|x)|⟨t,v⟩
    · obtain ⟨u,hu,eq⟩ := R.centre_eq w ⟨x,hz⟩
      erw [Y.centre_eq A ⟨x,hz⟩]
      exact eq.trans (congrArg (insertLayer E n r) (Subtype.ext
        (eq_of_heq (hu.trans ((heq_of_eq hy.symm).trans (convert_heq e z.val))))))
    · have ha : z.val = E.sec x := by
        apply convert_inj e
        exact hy.trans ((word_axis (fibreCone q) j w x).trans (convert_sec e x).symm)
      erw [(Y.out 0).axis A x,word_axis,(incl _).based,R.project.based]
      exact (LayerSuspension.kill E n r z (.inr ⟨x,ha⟩)).symm
    · obtain ⟨u,hu,eq⟩ := R.radius_eq w t ⟨(⟨q v,hz⟩,v),rfl⟩
      erw [Y.radius_eq A t v hz]
      exact eq.trans (congrArg (insertLayer E n r) (Subtype.ext
        (eq_of_heq (hu.trans ((heq_of_eq hy.symm).trans (convert_heq e z.val))))))

def onQuotient (Q : Output q k l n ops L r i) :
    Maps (targetR q k n r i) (atPt (layerSpace (codomain q k i.toNat) n r)) :=
  FibreStableCone.comp Q.project (incl _)

omit [LocallyCompactSpace (sk X n)]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma project_level (m : ℕ) (z : CollapseComparison.upper (codomain q k (i.toNat+m)) n r)
    (y : (stage (targetR q k n r i) m).total)
    (hy : convert (coordEq q k i.toNat m (skeleton X (-(r-n)))) y =
      (Y.out (k+(i.toNat+m))).val (skeleton X (-(r-n))) (convert (flatten (fibreCone q) k (i.toNat+m)) z.val)) :
    (ops.liftMap (onQuotient (Q r i)) m).map y =
      (Q r i).reduction m (insertLayer _ n r z) := by
  let A := skeleton X (-(r-n))
  let Z := targetR q k n r i
  let e (m : ℕ) := coordEq q k i.toNat m A
  let a (m : ℕ) := flatten (fibreCone q) k (i.toNat+m)
  induction m with
  | zero =>
    change y = _ at hy
    rw [hy,ops.start,(Q r i).zero]
    exact project_base Y Q z
  | succ m ih =>
    let E := codomain q k (i.toNat+m)
    obtain ⟨t,v,hv⟩ := latSurj E z.val
    have hz : E.proj v ∈ skeleton X (n-r) := by
      have h := z.property
      erw [hv] at h
      exact h
    let u : CollapseComparison.upper E n r := ⟨v,hz⟩
    let w := (Y.out (k+(i.toNat+m))).val A (convert (a m) v)
    let b := convert (e m).symm w
    have eb : convert (e m) b = w := convert_symm (e m).symm w
    have ey : y = (stage Z m).latitude (t,b) := by
      apply convert_inj (e (m+1))
      refine hy.trans ?_
      erw [hv,convert_lat (a m),Y.lat,convert_lat (e m),eb]
      rfl
    have ez : z = ⟨E.latitude (t,u.val),u.property⟩ := Subtype.ext hv
    subst y z
    erw [ops.step,ih u b eb,(Q r i).lat]

end Project

lemma computed_quo (m : ℕ) (s : globalStrict p q k l r i m) :
    FiniteLayer.computed u (Q r i) T h m
      (Transport.strictRestriction (Extension.absolute s) r s.vanishes) =
    FibreStableCone.comp (ops.liftMap (onQuotient (Q r i)) m) (computed Y T h m s) := by
  let D := source p l unitParam
  let ι := inclusion X n
  let A := rebase ι D
  let c := (-i).toNat+m
  let d := i.toNat+m
  let E := codomain q k d
  let M := T.bi c d
  let t := Transport.strictRestriction (Extension.absolute s) r s.vanishes
  let φ := FiniteLayer.selected T h r i m t
  let j := ops.liftMap (onQuotient (Q r i)) m
  let f := computed Y T h m s
  let Z := FiniteLayer.reducedTarget q k n r i
  let g := FiniteLayer.computed u (Q r i) T h m t
  apply FibreStableCone.extMap
  intro z
  induction z using reduced_ind u.reduction c with
  | base => exact (g.based _).trans ((congrArg j.map (f.based _)).trans (j.based _)).symm
  | mk z =>
    let w := changedInput ι D c z
    let b := u.reduction.e c ((stage A c).collapse z)
    obtain ⟨old,new⟩ := pointwise Y T h u.reduction m s z
    have hf : M.LayerFormula n r t φ := (M.layer n r h t).choose_spec
    refine (FiniteLayer.level_apply ι u.reduction c (Z := stage Z m)
      ((Q r i).reduction m) ((Q r i).based m) φ z).trans ?_
    change (Q r i).reduction m (φ ((rebase ι (stage D c)).collapse w)) = j.map (f.map b)
    rcases Transport.covers (p := r) h w.val.1 with ho|hn
    · rw [hf.1 w (.inr ho),old ho]
      exact ((Q r i).based m).trans (j.based _).symm
    · let y : CollapseComparison.upper E n r :=
        ⟨M.endpoint (Extension.absolute s) w,(M.endpointOver _ w).symm ▸ hn⟩
      refine Eq.trans ?_ (project_level Y Q m y (f.map b) (new (Transport.nested (by omega) hn))).symm
      apply congrArg
      rcases Transport.covers (p := r+1) h w.val.1 with h2|h1
      · exact hf.2 ⟨w,hn,Transport.nested (by omega) h2⟩
      · have a1 : d₁ w.val.1 ∈ skeleton X (n-r-1) := Transport.nested (by omega) h1
        exact (hf.1 w (.inl a1)).trans
          (LayerSuspension.kill E n r y (.inl ((M.endpointOver _ w).symm ▸ a1))).symm

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-(r+1))))] in
lemma cj (r i : ℤ) (x : S.C.D r i) :
    (layerDataOf (S := S) (T := U') hp hq A B C u h T Q).g r i (j S.C r i x) =
      j (translate U'.couple n) r i (towerMap Y T h A B u Q hp hq r i x) := by
  let : ∀ j, CompactSpace (TopCat.of (skeleton X j)) := Encoding.compactSkeleton X
  let : ∀ j, T2Space (TopCat.of (skeleton X j)) := fun j => inferInstanceAs (T2Space (skeleton X j))
  obtain ⟨m,s,v,hs,hv⟩ := common A u hp hq x
  let t := Transport.strictRestriction (Extension.absolute s) r s.vanishes
  let y := rowAt S A C r i (j S.C r i x)
  let R := Q r i
  let N := n+k+l
  let a := (-i).toNat
  let F := towerMap Y T h A B u Q hp hq r i x
  have ht : Encodes p q k l ops r i m t y := by
    change Encodes _ _ _ _ _ _ _ _ _ ((C r i).iso.symm (A.e r i (j S.C r i x)))
    rw [A.quo]
    exact projection (C r i) m s _ hs
  apply (B.e (r-n) (i-n)).injective
  have eg : B.e (r-n) (i-n)
      ((layerDataOf (S := S) (T := U') hp hq A B C u h T Q).g r i (j S.C r i x)) =
        FiniteLayer.onStrict u R T h m t := by
    let w := FiniteLayer.layerMap u R T h S.J hp hq y
    let b := B.e (r-n) (i-n)
    change b ((1 : ℤ) • b.symm w) = _
    rw [one_smul,b.apply_symm_apply]
    exact FiniteLayer.layerMap_eq u R T h S.J hp hq y m t ht
  refine eg.trans ?_
  apply R.shift.middle.injective
  apply R.detects.1
  have ef : R.shift.right (B.d (r-n) (i-n) F) =
      cls (D := sphere (N+a)) (E := targetR q k n r i) m
        (renameMap (liftSphere N a m) rfl (FibreStableCone.comp (computed Y T h m s) v)) :=
    (congrArg R.shift.right (tower_read Y T h A B u Q hp hq x)).trans
      (commonHeight S.J hp hq Y u T h R _ m s hs v hv)
  refine (FiniteLayer.project_onStrict u R T h m t).trans ?_
  have ej := (congrArg R.shift.middle (B.quo (r-n) (i-n) F)).trans
    (R.shift.j (B.d (r-n) (i-n) F))
  refine Eq.trans ?_ (congrArg (FibreStableCone.post ops (sphere (N+a)) R.project) ej).symm
  unfold FibreThomTower.quotient
  erw [FibreStableCone.post_comp,ef,hv,FiniteLayer.applyAt_cls,computed_quo]
  exact (post_common (S := sphere (N+a)) (liftSphere N a m) m v
    (computed Y T h m s) (onQuotient R) rfl).symm

end IndexGeometry.TOP08.CollapseComparison.Column

namespace IndexGeometry.TOP08.CollapseComparison.Column
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.ReductionMaps
open FibreEvaluation.Towers (ops)
open FibreEvaluation.Puppe (action)
open FibreStableCone (comp post)
open FilteredPairing (R outputStage)
open ThomFamilies.FibreModel (coneIn coneOut coneEquiv)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

variable {X U V : TopCat.{u}} {D E : Sectioned X}

lemma liftLeft (v : Maps D E) (w : Maps E D) (h : ∀ z, w.map (v.map z) = z) (m : ℕ) :
    ∀ z, (ops.liftMap w m).map ((ops.liftMap v m).map z) = z := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro z
    obtain ⟨t,y,rfl⟩ := latSurj (stage D m) z
    erw [ops.step,ops.step,ih]

def outputIso (q : C(V,X)) (k d : ℕ) :
    classes (bare q k) d ≃+ Stable (sphere d) (stage (atPt (space q)) k) ∅ := by
  let v := ptMap (coneOut q)
  let w := ptMap (coneIn q)
  let j := comp (ThomMap.enter (fibreCone q) k) (ops.liftMap w k)
  let b := (reduction (fibreCone q)).e k
  refine CollapseComparison.postEquiv (sphere d) (ThomMap.output q k) j ?_ ?_
  · intro z
    exact (congrArg b.symm (liftLeft v w (coneEquiv q).symm_apply_apply k (b z))).trans
      (b.symm_apply_apply z)
  · intro z
    exact (congrArg (ops.liftMap v k).map (b.apply_symm_apply ((ops.liftMap w k).map z))).trans
      (liftLeft w v (coneEquiv q).apply_symm_apply k z)

open FibreThomTower (grp) in
lemma duplicate {L : Cancellation ops.{u}} {D : Sectioned pt.{u}} {a b c d : ℕ}
    {e : grp ops a b D ≃+ grp ops c d D} (h : Shifts.Shifted ops L D a b e)
    (E : Sectioned pt.{u}) :
    ∃ g : grp ops a b E ≃+ grp ops c d E, Shifts.Shifted ops L E a b g := by
  induction h with
  | start => exact ⟨_,.start⟩
  | step _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨_,.step hg⟩

def addUnit (D : Sectioned X) := FibreFilteredPairing.insertParameter D unitParam (.inl .unit)

lemma unitLeft (v : Maps (tensor D unitParam) D)
    (h : ∀ z, v.map (pair D unitParam (.inl .unit,z)) = z) :
    ∀ z, (addUnit D).map (v.map z) = z := by
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨(_|_),z⟩
    · exact (congrArg (addUnit D).map (v.based x)).trans ((addUnit D).based x)
    · exact congrArg (addUnit D).map (h z)
    · have e := CellPages.tensorBase unitParam D z
      exact (congrArg (fun a => (addUnit D).map (v.map a)) e).trans
        ((congrArg (addUnit D).map (v.based _)).trans (((addUnit D).based _).trans e.symm))

variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {r : ℤ}
  {P : Precomposition ops.{u}} {L : Cancellation ops.{u}}
  {a : classes (bare p l) (n+k+l)}
  {S : SectionTower ops P L p q k l unitParam} {U' : FibreThomTower.ThomTower ops L q l}
  (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
  (B : Presentation (FibreThomTower.diagram ops L q l) U'.couple U'.target)
  (u : Lift p k l n ops a) (Q : ∀ r i, Output q k l n ops L r i)
  (hq : Fibration q)

def secIso : S.T.A 0 ≃+ Stable (bare p l) (bare q k) ∅ := by
  let v := ops.liftMap (addUnit (fibreCone p)) l
  let w := ops.liftMap u.removeUnit l
  have e : comp w v = ident _ := FibreStableCone.extMap (liftLeft _ _ u.unit l)
  have g : comp v w = ident _ := FibreStableCone.extMap (liftLeft _ _ (unitLeft _ u.unit) l)
  let j := preEquiv ops P (bare q k) v w
    (e.symm ▸ (Pinch.rel _ _ _).refl (ident _))
    (g.symm ▸ (Pinch.rel _ _ _).refl (ident _))
  exact ((A.total 0).trans (pathEquiv ops hq k 0 (source p l unitParam)).symm).trans j

def finalShift (Q : ∀ r i, Output q k l n ops L r i) :=
  (duplicate (Shifts.right (Q 0 0).route) (atPt (space q))).choose

def thomIso (k n : ℕ) (Q : ∀ r i, Output q k l n ops L r i) :
    U'.target.A (0-n) ≃+ classes (bare q k) (n+k+l) :=
  ((B.total (0-n)).trans (finalShift Q)).trans (outputIso q k (n+k+l)).symm

omit [Finite (Σ j, Cell X j)] in
lemma totalShift (laws : FibreStableCone.StableConeLaws ops L)
    (x : U'.couple.D (r-n) (0-n)) :
    outputIso q k (n+k+l) (thomIso B k n Q (U'.target.f (r-n) (0-n) x)) =
      post ops (sphere (n+k+l)) (ops.liftMap (ptMap (thomIn q (skeleton X (-(r-n))))) k)
        ((Q r 0).shift.right (B.d (r-n) (0-n) x)) := by
  refine ((outputIso q k (n+k+l)).apply_symm_apply _).trans ?_
  refine (congrArg (finalShift Q) (B.forget (r-n) (0-n) x)).trans ?_
  exact Shifts.natural laws (ptMap (thomIn q (skeleton X (-(r-n)))))
    (Shifts.right (Q r 0).route)
    (duplicate (Shifts.right (Q 0 0).route) (atPt (space q))).choose_spec _

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma zeroRename (m : ℕ) (f : Maps (stage D (0+m)) (stage E (0+m))) :
    cls (D := D) (E := E) m (renameMap (flatten D 0 m).symm (flatten E 0 m).symm f) =
      cls (D := D) (E := E) (0+m) f := by
  exact zeroRenameAux (Nat.zero_add m) f
where
  zeroRenameAux {j : ℕ} (e : j = m) (f : Maps (stage D j) (stage E j)) :
      cls (D := D) (E := E) m (renameMap (congrArg (stage D) e) (congrArg (stage E) e) f) =
        cls (D := D) (E := E) j f := by cases e; rfl

omit [Finite (Σ j, Cell X j)] in
lemma totalSection (x : S.C.D r 0) (m : ℕ) (s : globalStrict p q k l r 0 m)
    (hs : ColumnEncodes p q k l ops r 0 m s (A.d r 0 x)) :
    secIso A u hq (S.T.f r 0 x) = cls (D := bare p l) (E := bare q k) (0+m)
      (comp (Extension.absolute s) (ops.liftMap (ops.liftMap (addUnit (fibreCone p)) l) (0+m))) := by
  let D := source p l unitParam
  let E := bare q k
  let v := Relative.includeBase D (skeleton X (r-1))
  let w := ops.liftMap (addUnit (fibreCone p)) l
  let j := pathEquiv ops hq k 0 D
  have e : j.symm (A.total 0 (S.T.f r 0 x)) =
      cls (D := D) (E := E) (0+m) (Extension.absolute s) := by
    apply j.symm_apply_eq.mpr
    obtain ⟨g,base,_,hx⟩ := hs
    refine (A.forget r 0 x).trans ?_
    rw [hx]
    refine (restrictClass P v q k 0 m g).trans ?_
    have eg : FibreSectionModel.Layer.comp g (ops.liftMap v (0+m)) = Extension.absolute s := by
      apply Encoding.atWord_ext (D := D) (0+m)
      exact fun i z => (congrArg g.map (liftWord ops v (0+m) i z)).trans (base i z)
    erw [eg]
    exact congrArg j (zeroRename m (Extension.absolute s))
  refine (congrArg (SectionDegree.pull ops P E w) e).trans ?_
  exact FibreSectionModel.Layer.preCls ops P E w (0+m) (Extension.absolute s)

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma sameReduction (b c : Reduction D) (m : ℕ) (z : (stage D m).total) :
    b.e m ((stage D m).collapse z) = c.e m ((stage D m).collapse z) := by
  obtain ⟨w,y,rfl⟩ := Encoding.readVanishing.allWords D m z
  exact (EvaluationData.word_reduce b m w y).symm.trans (EvaluationData.word_reduce c m w y)

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma changeHeight {A Z F : Sectioned pt.{u}} {c m : ℕ} (e : c = m)
    (v : Maps (stage A c) (stage F c)) (f : Maps (stage F c) (stage Z m)) :
    cls (D := A) (E := Z) m (renameMap (congrArg (stage A) e) rfl (comp f v)) =
    cls (D := A) (E := Z) c (comp (renameMap rfl (congrArg (stage Z) e.symm) f) v) := by
  cases e; rfl

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma totalOutput (M : EvaluationData q) (A : Set X) (k m : ℕ)
    (z : (stage (bare q k) m).total) (hz : (stage (bare q k) m).proj z ∈ A)
    (y : (stage (outputStage q k A) m).total)
    (ey : convert (flatten (atPt (thomOn q A)) k m) y =
      (M.output.out (k+m)).val A (convert (flatten (fibreCone q) k m) z)) :
    (ops.liftMap (ops.liftMap (ptMap (thomIn q A)) k) m).map y =
      (ops.liftMap (ThomMap.output q k) m).map
        ((reduction (bare q k)).e m ((stage (bare q k) m).collapse z)) := by
  induction m with
  | zero =>
    change y = _ at ey
    rw [ey,ops.start,ops.start,Reduction.zero]
    exact M.in_output A k z hz
  | succ m ih =>
    obtain ⟨t,v,rfl⟩ := latSurj (stage (bare q k) m) z
    let a := flatten (atPt (thomOn q A)) k m
    let w := (M.output.out (k+m)).val A (convert (flatten (fibreCone q) k m) v)
    let b := convert a.symm w
    have eb : convert a b = w := convert_symm a.symm w
    have e : y = (stage (outputStage q k A) m).latitude (t,b) := by
      apply convert_inj (flatten (atPt (thomOn q A)) k (m+1))
      refine ey.trans ?_
      erw [convert_lat (flatten (fibreCone q) k m),M.output.lat,convert_lat a,eb]
      rfl
    subst y
    erw [ops.step,Reduction.lat,ops.step,ih v hz b eb]

variable {d₁ d₂ : C(sk X n,X)}
  {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (M : EvaluationData q) (T : Transport (source p l unitParam) (bare q k) H K)
  (h : productSkeleton d₁ d₂ n)
  [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))]

abbrev totalZ (q : C(V,X)) (k : ℕ) := stage (atPt (space q)) k

def globalMap (m : ℕ) (s : globalStrict p q k l r 0 m) :
    Maps (stage (domR p l n) (0+m)) (stage (totalZ q k) (0+m)) :=
  let A := skeleton X (-(r-n))
  let v := ops.liftMap (ptMap (thomIn q A)) k
  let f := computed M.output T h m s
  comp (ops.liftMap v (0+m)) (renameMap rfl (congrArg (stage (outputStage q k A)) (Nat.zero_add m).symm) f)

lemma global_apply (m : ℕ) (s : globalStrict p q k l r 0 m)
    (z : (stage (rebase (inclusion X n) (source p l unitParam)) (0+m)).total) :
    let D := source p l unitParam
    let A := rebase (inclusion X n) D
    let c := 0+m
    let E := bare q k
    let y := (T.bi c c).endpoint (Extension.absolute s)
      (changedInput (inclusion X n) D c z)
    (globalMap M T h m s).map (u.reduction.e c ((stage A c).collapse z)) =
      (ops.liftMap (ThomMap.output q k) c).map
        ((reduction E).e c ((stage E c).collapse y)) := by
  let D := source p l unitParam
  let A := rebase (inclusion X n) D
  let c := 0+m
  let E := bare q k
  let w := changedInput (inclusion X n) D c z
  let V := T.bi c c
  let y := V.endpoint (Extension.absolute s) w
  let B := skeleton X (-(r-n))
  let b := u.reduction.e c ((stage A c).collapse z)
  let f := computed M.output T h m s
  let a := congrArg (stage (outputStage q k B)) (Nat.zero_add m).symm
  let j := ops.liftMap (ops.liftMap (ptMap (thomIn q B)) k) c
  obtain ⟨old,new⟩ := pointwise M.output T h u.reduction m s z
  refine (congrArg j.map (renamedVal rfl a f b)).trans ?_
  rcases Transport.covers (p := r) h w.val.1 with ho|hn
  · have kill : y = (stage E c).sec (d₁ w.val.1) := by
      apply V.endpointZero
      have e := (V.inputOver 1 w).trans (K.apply_one _)
      exact (s.vanishes _ (e.symm ▸ ho)).trans (congrArg (stage E c).sec e)
    change j.map (convert a (f.map b)) =
      (ops.liftMap (ThomMap.output q k) c).map ((reduction E).e c ((stage E c).collapse y))
    erw [old ho,convert_sec,j.based,kill,ThomFamilies.section_mk,Reduction.based,MapRel.based]
  · have hn' : d₁ w.val.1 ∈ B := Transport.nested (by omega) hn
    apply totalOutput M B k c y ((V.endpointOver _ w).symm ▸ hn')
    exact (convert_trans a (flatten (atPt (thomOn q B)) k c) (f.map b)).symm.trans (new hn')


lemma shortening (m : ℕ) (s : globalStrict p q k l r 0 m)
    (f : Maps (stage (domR p l n) (0+m)) (stage (totalZ q k) (0+m)))
    (hf : ∀ z, let c := 0+m
               let D := source p l unitParam
               let A := rebase (inclusion X n) D
               let E := bare q k
               let w := changedInput (inclusion X n) D c z
               f.map (u.reduction.e c ((stage A c).collapse z)) =
               (ops.liftMap (ThomMap.output q k) c).map
                 ((reduction E).e c ((stage E c).collapse (s.map w.val.2)))) :
    Track f (globalMap M T h m s) := by
  let D := source p l unitParam
  let A := rebase (inclusion X n) D
  let c := 0+m
  let E := bare q k
  let V := T.bi c c
  let v := ops.liftMap (ThomMap.output q k) c
  let a := induced (FiniteLayer.input (inclusion X n) D c)
  let b := (u.reduction.e c).symm
  let e := (reduction E).e c
  obtain ⟨G⟩ := V.totalHomotopy (Extension.absolute s)
  let F : C(I × (reducedStage A c).total,(stage (totalZ q k) c).total) :=
    ⟨fun z => v.map (e (G (z.1,a (b z.2)))),v.map.continuous.comp
      (e.continuous.comp (G.continuous.comp (continuous_fst.prodMk
        (a.hom.continuous.comp (b.continuous.comp continuous_snd)))))⟩
  have axis (t : I) : F (t,(reducedStage A c).sec .unit) = (stage (totalZ q k) c).sec .unit := by
    change v.map (e (G (t,a (b ((reducedStage A c).sec .unit))))) = _
    unfold b e
    rw [← u.reduction.based,Homeomorph.symm_apply_apply,BasedMap.point_eq,
      G.eq_fst t (Set.mem_singleton _),BasedMap.point_eq,Reduction.based,v.based]
  refine ⟨F,?_,?_,fun _ _ => rfl,fun t _ => axis t,fun _ _ j => j.elim⟩
  · intro z
    induction z using reduced_ind u.reduction c with
    | base => exact (axis 0).trans (f.based _).symm
    | mk z =>
      refine Eq.trans ?_ (hf z).symm
      change v.map (e (G (0,a (b (u.reduction.e c ((stage A c).collapse z)))))) = _
      unfold b
      rw [Homeomorph.symm_apply_apply]
      exact congrArg (fun x => v.map (e x)) (G.map_zero_left (a ((stage A c).collapse z)))
  · intro z
    induction z using reduced_ind u.reduction c with
    | base => exact (axis 1).trans ((globalMap M T h m s).based _).symm
    | mk z =>
      refine Eq.trans ?_ (global_apply u M T h m s z).symm
      change v.map (e (G (1,a (b (u.reduction.e c ((stage A c).collapse z)))))) = _
      unfold b
      rw [Homeomorph.symm_apply_apply]
      exact congrArg (fun x => v.map (e x)) (G.map_one_left (a ((stage A c).collapse z)))

lemma evaluation_at (x : S.C.D r 0) (m : ℕ) (s : globalStrict p q k l r 0 m)
    (hs : ColumnEncodes p q k l ops r 0 m s (A.d r 0 x))
    (v : Maps (stage (sphere (n+k+l)) (0+m)) (stage (domR p l n) (0+m)))
    (hv : u.b = cls (D := sphere (n+k+l)) (E := domR p l n) (0+m) v) :
    outputIso q k (n+k+l) (evaluate _ _ _ a (secIso A u hq (S.T.f r 0 x))) =
    cls (D := sphere (n+k+l)) (E := totalZ q k) (0+m) (comp (globalMap M T h m s) v) := by
  let D := source p l unitParam
  let E := bare q k
  let c := 0+m
  let j := ops.liftMap (addUnit (fibreCone p)) l
  let w := ops.liftMap u.removeUnit l
  let g := comp (Extension.absolute s) (ops.liftMap j c)
  let o := ops.liftMap (ThomMap.output q k) c
  obtain ⟨b,hb,ha⟩ := u.supported c v hv
  obtain ⟨R₁,R₂,law⟩ := evaluate_formula _ E _ a
  obtain ⟨f,hf,ef⟩ := law c g (comp b v) ha
  rw [totalSection A u hq x m s hs,ef]
  refine (FibreStableCone.post_cls ops (ThomMap.output q k) c (comp f (comp b v))).trans ?_
  have tr : Track (comp o (comp f b)) (globalMap M T h m s) := by
    apply shortening u M T h
    intro z
    let y := changedInput (inclusion X n) D c z
    change o.map (f.map (b.map _)) = o.map _
    apply congrArg o.map
    refine (congrArg f.map (hb z)).trans ?_
    refine (congrArg f.map (sameReduction u.plain R₁ c _)).trans ?_
    refine (hf _).trans ?_
    refine (sameReduction R₂ (reduction E) c _).trans ?_
    exact congrArg (fun t => (reduction E).e c ((stage E c).collapse (s.map t)))
      (liftLeft w j (liftLeft u.removeUnit (addUnit (fibreCone p)) (unitLeft _ u.unit) l) c y.val.2)
  exact Quot.sound (.track (Puppe.pre_track v tr))

variable (hp : Fibration p)

lemma thom_at (laws : FibreStableCone.StableConeLaws ops L) (x : S.C.D r 0)
    (m : ℕ) (s : globalStrict p q k l r 0 m)
    (hs : ColumnEncodes p q k l ops r 0 m s (A.d r 0 x))
    (v : Maps (stage (sphere (n+k+l)) (0+m)) (stage (domR p l n) (0+m)))
    (hv : u.b = cls (D := sphere (n+k+l)) (E := domR p l n) (0+m) v) :
    outputIso q k (n+k+l) (thomIso B k n Q
      (U'.target.f (r-n) (0-n) (towerMap M.output T h A B u Q hp hq r 0 x))) =
    cls (D := sphere (n+k+l)) (E := totalZ q k) (0+m) (comp (globalMap M T h m s) v) := by
  let Z := outputStage q k (skeleton X (-(r-n)))
  let N := n+k+l
  let f := computed M.output T h m s
  let j := ops.liftMap (ptMap (thomIn q (skeleton X (-(r-n))))) k
  have e : (Q r 0).shift.right (B.d (r-n) (0-n)
        (towerMap M.output T h A B u Q hp hq r 0 x)) =
      cls (D := sphere N) (E := Z) (0+m)
        (comp (renameMap rfl (congrArg (stage Z) (Nat.zero_add m).symm) f) v) := by
    refine (congrArg (Q r 0).shift.right (tower_read M.output T h A B u Q hp hq x)).trans ?_
    refine (commonHeight S.J hp hq M.output u T h (Q r 0) _ m s hs v hv).trans ?_
    exact changeHeight (A := sphere N) (F := domR p l n) (Z := Z) (Nat.zero_add m) v f
  refine (totalShift B Q laws _).trans ?_
  refine (congrArg (post ops (sphere N) j) e).trans ?_
  exact FibreStableCone.post_cls ops j (0+m) _

omit [LocallyCompactSpace (TopCat.of (skeleton X ((n:ℤ)-r)))] in
lemma square (laws : FibreStableCone.StableConeLaws ops L) (r : ℤ) (x : S.C.D r 0) :
    evaluate _ _ _ a (secIso A u hq (S.T.f r 0 x)) =
      thomIso B k n Q (U'.target.f (r-n) (0-n) (towerMap M.output T h A B u Q hp hq r 0 x)) := by
  let : CompactSpace (TopCat.of (skeleton X ((n:ℤ)-r))) := Encoding.compactSkeleton X _
  let : T2Space (TopCat.of (skeleton X ((n:ℤ)-r))) := inferInstanceAs (T2Space (skeleton X _))
  obtain ⟨m,s,v,hs,hv⟩ := common A u hp hq x
  apply (outputIso q k (n+k+l)).injective
  exact (evaluation_at A u hq M T h x m s hs v hv).trans
    (thom_at A B u Q hq M T h hp laws x m s hs v hv).symm

end IndexGeometry.TOP08.CollapseComparison.Column

namespace IndexGeometry.TOP08.CollapseComparison
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation
open FibreEvaluation.Towers (ops)
open FibreEvaluation.Puppe (action)
open FibreEvaluation.Shift (cancel)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {P : Precomposition ops.{u}} {L : Cancellation ops.{u}}
  {a : classes (bare p l) (n+k+l)}
  {S : SectionTower ops P L p q k l unitParam} {T : FibreThomTower.ThomTower ops L q l}
  {d₁ d₂ : C(sk X n,X)}
  {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}

def filteredDataOf [LocallyCompactSpace (sk X n)]
    (hp : Fibration p) (hq : Fibration q) (laws : FibreStableCone.StableConeLaws ops L)
    (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
    (B : Presentation (FibreThomTower.diagram ops L q l) T.couple T.target)
    (C : Comparisons ops P L (source p l unitParam) (target q k))
    (u : Lift p k l n ops a) (h : productSkeleton d₁ d₂ n)
    (v : Transport (source p l unitParam) (bare q k) H K)
    (Q : ∀ r i, Output q k l n ops L r i) : FilteredData p q k l n a := by
  let M := evaluationData q hq
  refine ⟨layerDataOf (S := S) (T := T) hp hq A B C u h v Q,M.output,
    Column.towerMap M.output v h A B u Q hp hq,Column.secIso A u hq,Column.thomIso B k n Q,
    evaluate _ _ _ a,evaluate_formula _ _ _ a,Column.square A B u Q hq M v h hp laws,
    Column.ci M.output v h A B u Q hp hq laws,Column.cj M.output v h A B C u Q hp hq,
    ?_,?_,?_,?_⟩
  · intro r i x N
    exact Column.represents S.J r k l i hp hq (A.d r i x) N
  · intro r i m s
    obtain ⟨y,hy,uniq⟩ := Column.encode S.J r k l i m s
    refine ⟨(A.d r i).symm y,?_,fun z hz =>
      (A.d r i).injective ((uniq _ hz).trans ((A.d r i).apply_symm_apply _).symm)⟩
    change ColumnEncodes _ _ _ _ _ _ _ _ _ (A.d r i ((A.d r i).symm y))
    rwa [AddEquiv.apply_symm_apply]
  · intro r i m s x hx
    exact ⟨_,Column.encode_raise r k l i m s (A.d r i x) hx,FibreStableCone.up_lat s⟩
  · intro r i m s x hx
    let : CompactSpace (TopCat.of (skeleton X ((n:ℤ)-r))) := Encoding.compactSkeleton X _
    let : T2Space (TopCat.of (skeleton X ((n:ℤ)-r))) := inferInstanceAs (T2Space (skeleton X _))
    exact Column.formula M.output v h A B C u Q hp hq x m s hx

/-- The geometric choices are the same as in concreteLayers. -/
def concreteFiltered [Nonempty X] (p : C(U,X)) (q : C(V,X)) (k l n : ℕ)
    (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k)
    (a : classes (bare p l) (n+k+l)) : FilteredData p q k l n a := by
  have : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  have : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  let S := FibreEvaluation.sections p q k l unitParam
  let T := FibreEvaluation.thom q l
  let C := CellPages.SectionIncidence.comparisons ops action cancel (source p l unitParam) (target q k)
  let diag := skeletalDiagonal X n
  let H := diag.choose_spec.choose_spec.2.1.some
  let K := diag.choose_spec.choose_spec.2.2.some
  let v := (Transport.exists_of_mobile (sourceMobile hp.1 l)
    (Mobile.stage (coneMobile q hq.1) k) H K).some
  let Q := fun r i => (QuotientCone.output q ops cancel hq.1 FibreEvaluation.coneLaws k l n r i).some
  exact filteredDataOf (S := S) (T := T) hp.1 hq.1 coneLaws (present S.presents) (present T.presents)
    C (Support.lift p k l n hp op a).some diag.choose_spec.choose_spec.1 v Q

theorem underlying [Nonempty X] (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (a : classes (bare p l) (n+k+l)) :
    (concreteFiltered p q k l n hp hq op a).B = concreteLayers p q k l n hp hq op a := rfl

theorem filtered : filteredExistence.{u} := by
  intro X U V cw conn n z hz p q k l hp hq op _ a
  let : Finite (Σ j, Cell X j) := hz.1
  exact ⟨concreteFiltered p q k l n hp hq op a⟩

end IndexGeometry.TOP08.CollapseComparison

namespace IndexGeometry.TOP08.CollapseComparison.FilteredData
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CellPages CellPages.SectionIncidence CollapseDualitySpec TOP05.Couples
universe u
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)}
  {k l n : ℕ} {a : classes (bare p l) (n+k+l)} (D : FilteredData p q k l n a)
  (ε : ℤ → ℤ)

lemma signed_inc (r i : ℤ) (x : D.B.S.C.D (r+1) i) :
    (ε i • D.f r i) (TOP05.Couples.i D.B.S.C r i x) =
      TOP05.Couples.i (translate D.B.T.couple n) r i ((ε i • D.f (r+1) i) x) := by
  rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,map_zsmul,D.ci]

lemma signed_quo (r i : ℤ) (x : D.B.S.C.D r i) :
    (ε i • D.B.g r i) (j D.B.S.C r i x) =
      j (translate D.B.T.couple n) r i ((ε i • D.f r i) x) := by
  rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,map_zsmul,D.cj]

lemma signed_square (h : ε 0 = 1) (r : ℤ) (x : D.B.S.C.D r 0) :
    D.F (D.s (D.B.S.T.f r 0 x)) =
      D.t (D.B.T.target.f (r-n) (0-n) ((ε 0 • D.f r 0) x)) := by
  rw [h,one_smul]
  exact D.square r x

lemma signed_formula (h : ∀ i, ε i = 1 ∨ ε i = -1) (r i : ℤ) (m : ℕ)
    (s : globalStrict p q k l r i m) (x : D.B.S.C.D r i)
    (hx : ColumnEncodes p q k l D.B.O r i m s (D.B.sec.d r i x)) :
    ColumnValue p q k l n D.B D.Y r i m s
      (ε i • D.B.th.d (r-n) (i-n) ((ε i • D.f r i) x)) := by
  have e : ε i * ε i = 1 := by rcases h i with j|j <;> rw [j] <;> simp
  erw [AddMonoidHom.smul_apply,map_zsmul,smul_smul,e,one_smul]
  exact D.formula r i m s x hx
end IndexGeometry.TOP08.CollapseComparison.FilteredData
