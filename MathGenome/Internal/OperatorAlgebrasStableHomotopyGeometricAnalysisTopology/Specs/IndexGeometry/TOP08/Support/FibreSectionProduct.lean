import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionIncidence
noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
universe u
set_option maxHeartbeats 1200000
variable {X U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {D E : Sectioned X}
section
variable {A B C : Set X} {h : A ⊆ B} {g : B ⊆ C} {r : ℤ}
  (s : Comparison O P L D E h r) (t : Comparison O P L D E g (r+1))

/-- The source map inducing the differential in local coordinates. -/
def face : Maps (stage (localObj D g) (-(r+1)).toNat)
    (stage (localObj D h) (-(r+1)).toNat).suspend :=
  FibreStableCone.comp s.delta (O.liftMap t.res (-(r+1)).toNat)

def facePull : degree O (localObj D h) E r →+ degree O (localObj D g) E (r+1) :=
  (SectionDegree.pull O P (stage E (r+1).toNat) (face s t)).comp
    (align O L (localObj D h) E _ _ _ _ (indices r)).toAddMonoidHom

end

variable [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l : ℕ}

lemma stepIncl (a : ℤ) : skeleton X (a-1) ⊆ skeleton X (a+1-1) := by
  intro x hx
  obtain ⟨n,hn,hc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨n,by omega,hc⟩

abbrev localGroup (O : Operations.{u}) (D E : Sectioned X) (a r : ℤ) :=
  degree O (localObj D (stepIncl a)) E r

abbrev Comparisons (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (D E : Sectioned X) :=
  ∀ a r : ℤ, Comparison O P L D E (stepIncl a) r

variable (s : Comparisons O P L D E)

def localD (a r c v : ℤ) (ha : a+1=c) (hr : r+1=v) :
    localGroup O D E a r →+ localGroup O D E c v := by
  subst c v
  exact facePull (s a r) (s (a+1) (r+1))

abbrev localRow (O : Operations.{u}) (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (b : ℤ) (n : ℕ) :=
  localGroup O (source p l unitParam) (target q k) n (n-b)

abbrev rowD (s : Comparisons O P L (source p l unitParam) (target q k)) (b : ℤ) (n : ℕ) :
    localRow O p q k l b n →+ localRow O p q k l b (n+1) :=
  localD s _ _ _ _ (by omega) (by omega)

abbrev lower (X : TopCat.{u}) [CWStructure X] (n : ℕ) := skeleton X (↑n-1)
abbrev upper (X : TopCat.{u}) [CWStructure X] (n : ℕ) := skeleton X (↑n+1-1)
end IndexGeometry.TOP08.CellPages.SectionIncidence
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y U : TopCat.{u}} {D : Sectioned X} {E : Sectioned Y} {f : C(Y,X)}

section
variable {A B Z : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]

lemma closedRestrict {p : A → B} (hp : IsQuotientMap p) {s : Set B} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage p) := by
  refine (isQuotientMap_iff _).2 ⟨.of_isClosed_preimage_iff_isClosed ?_,
    hp.surjective.restrictPreimage s⟩
  intro t
  rw [(hs.preimage hp.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    Set.image_val_preimage_restrictPreimage,hp.isCoinducing.isClosed_preimage,
    ← hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]

lemma copyQuotient [LocallyCompactSpace Y] {p : A → B} (hp : IsQuotientMap p) :
    IsQuotientMap (fun z : Y × A => (z.1,p z.2)) := by
  refine (isQuotientMap_iff _).2 ⟨?_,?_⟩
  · apply IsCoinducing.of_isOpen_preimage_iff_isOpen
    intro s
    rw [isOpen_iff_continuous_mem,isOpen_iff_continuous_mem]
    exact ⟨fun h => hp.continuous_lift_prod_right h,fun h =>
      h.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  · rintro ⟨y,b⟩
    obtain ⟨a,rfl⟩ := hp.surjective b
    exact ⟨(y,a),rfl⟩

abbrev Graph (f : C(Y,X)) (π : A → X) := {z : Y × A // f z.1 = π z.2}

lemma graphSum [T2Space X] {π : A ⊕ B → X} (hπ : Continuous π)
    (F : Graph f π → Z)
    (hl : Continuous (fun z : Graph f (π ∘ Sum.inl) => F ⟨(z.val.1,.inl z.val.2),z.property⟩))
    (hr : Continuous (fun z : Graph f (π ∘ Sum.inr) => F ⟨(z.val.1,.inr z.val.2),z.property⟩)) :
    Continuous F := by
  rw [continuous_iff_isClosed]
  intro s hs
  have h (W : Type u) [TopologicalSpace W] (j : W → A ⊕ B) (hj : Continuous j)
      (hc : Continuous (fun z : Graph f (π ∘ j) => F ⟨(z.val.1,j z.val.2),z.property⟩)) :
      IsClosed ((fun z : Y × W => (z.1,j z.2)) ⁻¹' (Subtype.val '' (F ⁻¹' s))) := by
    have cl : IsClosed {z : Y × W | f z.1 = π (j z.2)} :=
      isClosed_eq (f.continuous.comp continuous_fst) (hπ.comp (hj.comp continuous_snd))
    have e := cl.isClosedMap_subtype_val _ (hs.preimage hc)
    convert e using 1
    ext z
    constructor
    · rintro ⟨⟨x,hz⟩,ha,eq⟩
      change x = (z.1,j z.2) at eq
      subst x
      exact ⟨⟨z,hz⟩,ha,rfl⟩
    · rintro ⟨⟨x,hz⟩,ha,rfl⟩
      exact ⟨⟨(x.1,j x.2),hz⟩,ha,rfl⟩
  have cl : IsClosed {z : Y × (A ⊕ B) | f z.1 = π z.2} :=
    isClosed_eq (f.continuous.comp continuous_fst) (hπ.comp continuous_snd)
  rw [cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    ← (Homeomorph.prodSumDistrib (X := Y) (Y := A) (Z := B)).symm.isQuotientMap.isCoinducing.isClosed_preimage,
    isClosed_sum_iff]
  exact ⟨h A Sum.inl continuous_inl hl,h B Sum.inr continuous_inr hr⟩

variable [T2Space X] [LocallyCompactSpace Y] {R : A → A → Prop}
  (π : C(Quot R,X)) (base : Y → Z)
  (g : Graph f (π ∘ Quot.mk R) → Z)
  (hg : Continuous g)
  (eq : ∀ a b, R a b → ∀ y ha hb, g ⟨(y,a),ha⟩ = g ⟨(y,b),hb⟩)

def liftGraphFun (eq : ∀ a b, R a b → ∀ y ha hb, g ⟨(y,a),ha⟩ = g ⟨(y,b),hb⟩) :
    Quot R → Y → Z :=
  Quot.lift (fun a y => if h : f y = π (Quot.mk R a) then g ⟨(y,a),h⟩ else base y) (by
    intro a b h
    funext y
    have e := congrArg π (Quot.sound h)
    by_cases ha : f y = π (Quot.mk R a)
    · rw [dite_eq_left ha,dite_eq_left (ha.trans e)]
      exact eq a b h y _ _
    · rw [dite_eq_right ha,dite_eq_right (fun hx => ha (hx.trans e.symm))])

def liftGraph (hg : Continuous g)
    (eq : ∀ a b, R a b → ∀ y ha hb, g ⟨(y,a),ha⟩ = g ⟨(y,b),hb⟩) :
    C(Graph f π,Z) := by
  refine ⟨fun z => liftGraphFun π base g eq z.val.2 z.val.1,?_⟩
  have cl : IsClosed {z : Y × Quot R | f z.1 = π z.2} :=
    isClosed_eq (f.continuous.comp continuous_fst) (π.continuous.comp continuous_snd)
  apply (closedRestrict (copyQuotient isQuotientMap_quot_mk) cl).continuous_iff.mpr
  apply hg.congr
  intro z
  change g z = if h : f z.val.1 = π (Quot.mk R z.val.2) then g ⟨(z.val.1,z.val.2),h⟩ else base z.val.1
  rw [dite_eq_left (show f z.val.1 = π (Quot.mk R z.val.2) from z.property)]

set_option linter.unusedSectionVars false in
lemma liftGraph_mk (a : A) (y : Y) (h : f y = π (Quot.mk R a)) :
    liftGraph π base g hg eq ⟨(y,Quot.mk R a),h⟩ = g ⟨(y,a),h⟩ :=
  dite_eq_left h

end

structure Change (f : C(Y,X)) (D : Sectioned X) (E : Sectioned Y) where
  down : C(E.total,D.total)
  proj : ∀ z, D.proj (down z) = f (E.proj z)
  sec : ∀ y, down (E.sec y) = D.sec (f y)
  up : C(Graph f D.proj,E.total)
  up_proj : ∀ z, E.proj (up z) = z.val.1
  down_up : ∀ z, down (up z) = z.val.2
  up_down : ∀ z, up ⟨(E.proj z,down z),(proj z).symm⟩ = z

lemma Change.up_sec (e : Change f D E) (y : Y) :
    e.up ⟨(y,D.sec (f y)),(D.law _).symm⟩ = E.sec y := by
  refine Eq.trans ?_ (e.up_down (E.sec y))
  exact congrArg e.up (Subtype.ext (Prod.ext (E.law y).symm (e.sec y).symm))

section Cone
variable (p : C(U,X)) (f : C(Y,X))
abbrev cp := ThomFamily.pull p f
def coneDown : C((fibreCone (cp p f)).total,(fibreCone p).total) :=
  let a := ((centre p).comp f)
  let b := (fibreCone p).sec.comp f
  let c : C(I × pullTotal p f,(fibreCone p).total) :=
    ⟨fun z => radius p (z.1,z.2.val.2),
      (radius p).continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.snd)⟩
  ⟨Quot.lift (Sum.elim (Sum.elim a b) c) (by
    intro _ _ h
    cases h with
    | bottom z => exact (show radius p (0,z.val.2) = centre p (p z.val.2) from Quot.sound (.bottom _)).trans (congrArg (centre p) z.property.symm)
    | top z => exact (show radius p (1,z.val.2) = (fibreCone p).sec (p z.val.2) from Quot.sound (.top _)).trans (congrArg (fibreCone p).sec z.property.symm)),
    continuous_quot_lift _ ((a.continuous.sumElim b.continuous).sumElim c.continuous)⟩

lemma coneDown_proj (z : (fibreCone (cp p f)).total) :
    (fibreCone p).proj (coneDown p f z) = f ((fibreCone (cp p f)).proj z) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (y|y)|⟨t,a⟩
    · rfl
    · rfl
    · exact a.property.symm

def coneGen (z : Graph f ((fibreCone p).proj ∘ Quot.mk (FibreConeRel p))) :
    (fibreCone (cp p f)).total :=
  match z with
  | ⟨(y,.inl (.inl _)),_⟩ => centre (cp p f) y
  | ⟨(y,.inl (.inr _)),_⟩ => (fibreCone (cp p f)).sec y
  | ⟨(y,.inr (t,u)),h⟩ => radius (cp p f) (t,⟨(y,u),h⟩)

variable [T2Space X] [LocallyCompactSpace Y]
def coneUp : C(Graph f (fibreCone p).proj,(fibreCone (cp p f)).total) := by
  refine liftGraph (fibreCone p).proj (centre (cp p f)) (coneGen p f) ?_ ?_
  · have hc := (fibreCone p).proj.continuous.comp
      (continuous_quot_mk (r := FibreConeRel p))
    apply graphSum hc
    · apply graphSum (hc.comp continuous_inl)
      · exact (centre (cp p f)).continuous.comp continuous_subtype_val.fst
      · exact (fibreCone (cp p f)).sec.continuous.comp continuous_subtype_val.fst
    · exact (radius (cp p f)).continuous.comp (continuous_subtype_val.snd.fst.prodMk
        ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd).subtype_mk
          fun z => z.property))
  · intro _ _ h y ha hb
    cases h with
    | bottom a => exact Quot.sound (FibreConeRel.bottom (p := cp p f) ⟨(y,a),ha⟩)
    | top a => exact Quot.sound (FibreConeRel.top (p := cp p f) ⟨(y,a),ha⟩)

lemma coneUp_mk (y : Y) (z) (h : f y = (fibreCone p).proj (Quot.mk (FibreConeRel p) z)) :
    coneUp p f ⟨(y,Quot.mk _ z),h⟩ = coneGen p f ⟨(y,z),h⟩ := by
  unfold coneUp
  erw [liftGraph_mk]


def coneChange : Change f (fibreCone p) (fibreCone (cp p f)) where
  down := coneDown p f
  proj := coneDown_proj p f
  sec _ := rfl
  up := coneUp p f
  up_proj := by
    rintro ⟨⟨y,z⟩,h⟩
    induction z using Quot.ind with
    | _ z =>
      rw [coneUp_mk]
      rcases z with (x|x)|⟨t,a⟩ <;> rfl
  down_up := by
    rintro ⟨⟨y,z⟩,h⟩
    induction z using Quot.ind with
    | _ z =>
      rw [coneUp_mk]
      rcases z with (x|x)|⟨t,a⟩
      · exact congrArg (centre p) (show f y = x from h)
      · exact congrArg (fibreCone p).sec (show f y = x from h)
      · rfl
  up_down := by
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (y|y)|⟨t,a⟩
      · exact coneUp_mk p f y (.inl (.inl (f y))) rfl
      · exact coneUp_mk p f y (.inl (.inr (f y))) rfl
      · exact coneUp_mk p f a.val.1 (.inr (t,a.val.2)) a.property

end Cone

universe v
section Smash
open JointGeometry.Spectra.Specs
variable {X Y : TopCat.{max u v}} {D : Sectioned X} {E : Sectioned Y} {f : C(Y,X)}
variable {K : Type v} [TopologicalSpace K] {A : Set K}

structure Shape (D : Sectioned X) (A : Set K) where
  R : (X ⊕ K × D.total) → (X ⊕ K × D.total) → Prop
  param : ∀ k ∈ A, ∀ z, R (.inr (k,z)) (.inl (D.proj z))
  axis : ∀ k x, R (.inr (k,D.sec x)) (.inl x)
  cases : ∀ a b, R a b →
    (∃ k ∈ A, ∃ z, a = .inr (k,z) ∧ b = .inl (D.proj z)) ∨
    (∃ k x, a = .inr (k,D.sec x) ∧ b = .inl x)

namespace Shape
variable (s : Shape D A) (t : Shape E A) (e : Change f D E)

def obj (s : Shape D A) : Sectioned X where
  total := TopCat.of (Quot s.R)
  proj := ⟨Quot.lift (Sum.elim id (fun z => D.proj z.2)) (by
    intro a b h
    rcases s.cases a b h with ⟨k,_,z,rfl,rfl⟩ | ⟨k,x,rfl,rfl⟩
    · rfl
    · exact D.law x), continuous_quot_lift _
      (continuous_id.sumElim (D.proj.continuous.comp continuous_snd))⟩
  sec := ⟨fun x => Quot.mk _ (.inl x),continuous_quot_mk.comp continuous_inl⟩
  law _ := rfl

def put (s : Shape D A) : C(K × D.total,s.obj.total) :=
  ⟨fun z => Quot.mk _ (.inr z),continuous_quot_mk.comp continuous_inr⟩

lemma put_param (k : K) (hk : k ∈ A) (z : D.total) :
    s.put (k,z) = s.obj.sec (D.proj z) := Quot.sound (s.param k hk z)

lemma put_axis (k : K) (x : X) :
    s.put (k,D.sec x) = s.obj.sec x := Quot.sound (s.axis k x)

def down : C(t.obj.total,s.obj.total) := by
  let a := s.obj.sec.comp f
  let b : C(K × E.total,s.obj.total) :=
    ⟨fun z => s.put (z.1,e.down z.2),s.put.continuous.comp
      (continuous_fst.prodMk (e.down.continuous.comp continuous_snd))⟩
  refine ⟨Quot.lift (Sum.elim a b) ?_,continuous_quot_lift _ (a.continuous.sumElim b.continuous)⟩
  intro u v h
  rcases t.cases u v h with ⟨k,hk,z,rfl,rfl⟩ | ⟨k,y,rfl,rfl⟩
  · exact (s.put_param k hk _).trans (congrArg s.obj.sec (e.proj z))
  · exact (congrArg (fun z => s.put (k,z)) (e.sec y)).trans (s.put_axis k (f y))

lemma down_proj (z : t.obj.total) :
    s.obj.proj (down s t e z) = f (t.obj.proj z) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with y|⟨k,a⟩
    · rfl
    · exact e.proj a

def gen (z : Graph f (s.obj.proj ∘ Quot.mk s.R)) : t.obj.total :=
  match z with
  | ⟨(y,.inl _),_⟩ => t.obj.sec y
  | ⟨(y,.inr (k,a)),h⟩ => t.put (k,e.up ⟨(y,a),h⟩)

variable [T2Space X] [LocallyCompactSpace Y]

def up : C(Graph f s.obj.proj,t.obj.total) := by
  refine liftGraph s.obj.proj t.obj.sec (gen s t e) ?_ ?_
  · apply graphSum (s.obj.proj.continuous.comp (continuous_quot_mk (r := s.R)))
    · exact t.obj.sec.continuous.comp continuous_subtype_val.fst
    · exact t.put.continuous.comp (continuous_subtype_val.snd.fst.prodMk
        (e.up.continuous.comp ((continuous_subtype_val.fst.prodMk
          continuous_subtype_val.snd.snd).subtype_mk fun z => z.property)))
  · intro a b h y ha hb
    rcases s.cases a b h with ⟨k,hk,z,rfl,rfl⟩ | ⟨k,x,rfl,rfl⟩
    · exact (t.put_param k hk _).trans (congrArg t.obj.sec (e.up_proj ⟨(y,z),ha⟩))
    · change f y = x at hb
      subst x
      exact (congrArg (fun z => t.put (k,z)) (e.up_sec y)).trans (t.put_axis k y)

lemma up_mk (y : Y) (z) (h : f y = s.obj.proj (Quot.mk s.R z)) :
    up s t e ⟨(y,Quot.mk _ z),h⟩ = gen s t e ⟨(y,z),h⟩ := by
  unfold up
  erw [liftGraph_mk]

def change : Change f s.obj t.obj where
  down := down s t e
  proj := down_proj s t e
  sec _ := rfl
  up := up s t e
  up_proj := by
    rintro ⟨⟨y,z⟩,h⟩
    induction z using Quot.ind with
    | _ z =>
      rw [up_mk]
      rcases z with x|⟨k,a⟩
      · rfl
      · exact e.up_proj ⟨(y,a),h⟩
  down_up := by
    rintro ⟨⟨y,z⟩,h⟩
    induction z using Quot.ind with
    | _ z =>
      rw [up_mk]
      rcases z with x|⟨k,a⟩
      · exact congrArg s.obj.sec (show f y = x from h)
      · exact congrArg (fun v => s.put (k,v)) (e.down_up ⟨(y,a),h⟩)
  up_down := by
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨k,a⟩
      · exact up_mk s t e y (.inl (f y)) rfl
      · exact (up_mk s t e (E.proj a) (.inr (k,e.down a)) (e.proj a).symm).trans
          (congrArg (fun v => t.put (k,v)) (e.up_down a))


variable {X : TopCat.{u}}
def susp (D : Sectioned X) : Shape D ({0,1} : Set I) where
  R := D.SuspRel
  param k hk z := by
    rcases hk with hk | hk
    · subst k; exact .left z
    · change k = 1 at hk
      subst k; exact .right z
  axis := .axis
  cases _ _ h := by
    cases h with
    | left z => exact .inl ⟨0,by simp,z,rfl,rfl⟩
    | right z => exact .inl ⟨1,by simp,z,rfl,rfl⟩
    | axis k x => exact .inr ⟨k,x,rfl,rfl⟩

def paramShape (D : Sectioned X) (W : BasedSpace.{u}) : Shape D ({W.point} : Set W) where
  R := Axis D W
  param k hk z := by
    change k = W.point at hk
    subst k
    exact .base z
  axis := .sec
  cases _ _ h := by
    cases h with
    | base z => exact .inl ⟨W.point,rfl,z,rfl,rfl⟩
    | sec k x => exact .inr ⟨k,x,rfl,rfl⟩

end Shape
end Smash
section Changes
open JointGeometry.Spectra.Specs

variable [T2Space X] [LocallyCompactSpace Y]

def Change.suspend (e : Change f D E) : Change f D.suspend E.suspend :=
  Shape.change (Shape.susp D) (Shape.susp E) e

def Change.tensor (e : Change f D E) (W : BasedSpace.{u}) :
    Change f (tensor D W) (tensor E W) :=
  Shape.change (Shape.paramShape D W) (Shape.paramShape E W) e

def Change.iterate (e : Change f D E) : ∀ m, Change f (stage D m) (stage E m)
  | 0 => e
  | m+1 => (e.iterate m).suspend

def sourceChange (p : C(U,X)) (f : C(Y,X)) (l : ℕ) (W : BasedSpace.{u}) :
    Change f (source p l W) (source (ThomFamily.pull p f) l W) :=
  ((coneChange p f).tensor W).iterate l
end Changes

end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{u}} {D E : Sectioned X} {U V : Sectioned Y} {f : C(Y,X)}

def rebase (f : C(Y,X)) (D : Sectioned X) : Sectioned Y where
  total := TopCat.of (Graph f D.proj)
  proj := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
  sec := ⟨fun y => ⟨(y,D.sec (f y)),(D.law _).symm⟩,
    (continuous_id.prodMk (D.sec.continuous.comp f.continuous)).subtype_mk _⟩
  law _ := rfl

def rebaseChange (f : C(Y,X)) (D : Sectioned X) : Change f D (rebase f D) where
  down := ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
  proj z := z.property.symm
  sec _ := rfl
  up := .id _
  up_proj _ := rfl
  down_up _ := rfl
  up_down _ := rfl

structure OverMap (f : C(Y,X)) (U : Sectioned Y) (D : Sectioned X) where
  val : C(U.total,D.total)
  proj : ∀ z, D.proj (val z) = f (U.proj z)
  sec : ∀ y, val (U.sec y) = D.sec (f y)

def Change.forget (e : Change f D U) : OverMap f U D := ⟨e.down,e.proj,e.sec⟩

lemma Change.inject (b : Change f E V) {z w : V.total}
    (hp : V.proj z = V.proj w) (he : b.down z = b.down w) : z = w :=
  (b.up_down z).symm.trans ((congrArg b.up (Subtype.ext (Prod.ext hp he))).trans (b.up_down w))

namespace OverMap
variable (a : OverMap f U D) (b : Change f E V)

def suspend : OverMap f U.suspend D.suspend := by
  let g : C(I × U.total,D.suspend.total) :=
    ⟨fun z => D.latitude (z.1,a.val z.2),
      D.latitude.continuous.comp (continuous_fst.prodMk (a.val.continuous.comp continuous_snd))⟩
  let v := D.suspend.sec.comp f
  refine ⟨⟨Quot.lift (Sum.elim v g) ?_,continuous_quot_lift _ (v.continuous.sumElim g.continuous)⟩,
    ?_,fun _ => rfl⟩
  · intro _ _ h
    cases h with
    | left z => exact (Quot.sound (Sectioned.SuspRel.left (D := D) (a.val z))).trans (congrArg D.suspend.sec (a.proj z))
    | right z => exact (Quot.sound (Sectioned.SuspRel.right (D := D) (a.val z))).trans (congrArg D.suspend.sec (a.proj z))
    | axis t y =>
      exact (congrArg (fun w => D.latitude (t,w)) (a.sec y)).trans
        (Quot.sound (Sectioned.SuspRel.axis (D := D) t (f y)))
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,u⟩
      · rfl
      · exact a.proj u

def iterate (a : OverMap f U D) : ∀ m, OverMap f (stage U m) (stage D m)
  | 0 => a
  | m+1 => (a.iterate m).suspend

def read (g : Maps D E) : Maps U V where
  map := b.up.comp
    ⟨fun z => ⟨(U.proj z,g.map (a.val z)),((g.over _).trans (a.proj z)).symm⟩,
      (U.proj.continuous.prodMk (g.map.continuous.comp a.val.continuous)).subtype_mk _⟩
  «over» _ := b.up_proj _
  based y := by
    refine Eq.trans ?_ (b.up_sec y)
    exact congrArg b.up (Subtype.ext (Prod.ext (U.law y)
      ((congrArg g.map (a.sec y)).trans (g.based _))))
  vanishes _ h := h.elim

end OverMap
section Restriction
open Relative
variable {A B : Set X} (h : A ⊆ B) (a : OverMap f U D)
  (S : Set Y) (hb : ∀ y, f y ∈ B) (ha : Set.MapsTo f S A)

def partMap (hb : ∀ y, f y ∈ B) : C(U.total,part D B) :=
  ⟨fun z => ⟨a.val z,(a.proj z).symm ▸ hb (U.proj z)⟩,
    a.val.continuous.subtype_mk _⟩

def edgeMap (ha : Set.MapsTo f S A) : C(part U S,part D A) :=
  ⟨fun z => ⟨a.val z.val,(a.proj z.val).symm ▸ ha z.property⟩,
    (a.val.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma partMap_axis (hb : ∀ y, f y ∈ B) (y : Y) :
    partMap a hb (U.sec y) = axisPoint D B ⟨f y,hb y⟩ := Subtype.ext (a.sec y)

lemma edgeMap_axis (ha : Set.MapsTo f S A) (y : S) :
    edgeMap a S ha (axisPoint U S y) = axisPoint D A ⟨f y.val,ha y.property⟩ :=
  Subtype.ext (a.sec y.val)

def onPair (h : A ⊆ B) (a : OverMap f U D) (S : Set Y)
    (hb : ∀ y, f y ∈ B) (ha : Set.MapsTo f S A) : OverMap f (obj U S) (localObj D h) := by
  let w := (piece D h).comp (partMap a hb)
  have axis (y : Y) : w (U.sec y) = (localObj D h).sec (f y) :=
    (congrArg (piece D h) (partMap_axis a hb y)).trans (Quot.sound (LocalRel.based (D := D) (h := h) ⟨f y,hb y⟩))
  let v : C(I × part U S,(localObj D h).total) :=
    ⟨fun z => edge D h (z.1,edgeMap a S ha z.2),
      (edge D h).continuous.comp (continuous_fst.prodMk
        ((edgeMap a S ha).continuous.comp continuous_snd))⟩
  refine ⟨⟨Quot.lift (Sum.elim w v) ?_,continuous_quot_lift _ (w.continuous.sumElim v.continuous)⟩,
    ?_,axis⟩
  · intro _ _ e
    cases e with
    | bottom z => exact Quot.sound (LocalRel.bottom (D := D) (h := h) (edgeMap a S ha z))
    | top z =>
      exact (Quot.sound (LocalRel.top (D := D) (h := h) (edgeMap a S ha z))).trans
        ((congrArg (localObj D h).sec (a.proj z.val)).trans (axis _).symm)
    | axis t y =>
      exact (congrArg (fun z => edge D h (t,z)) (edgeMap_axis a S ha y)).trans
        ((Quot.sound (LocalRel.axis (D := D) (h := h) t ⟨f y.val,ha y.property⟩)).trans (axis _).symm)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|⟨t,z⟩
      · exact a.proj z
      · exact a.proj z.val

end Restriction

section Cells
open Relative SectionDegree P202.Cellular
variable [CWStructure X] (n : ℕ) (i : CellAt X n)

lemma oldOfLT {x : X} (hx : x ∈ skeletonLT X n) :
    x ∈ skeleton X (↑n-1) := by
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩

lemma chartUpper (y : disk.{u} n) : chart n i y ∈ upper X n := by
  have h := (diskToSkeleton X CWStructure.boundary_lands n i.val y.down).property
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩

lemma chartLower : Set.MapsTo (chart n i) (rim n) (lower X n) := by
  intro y hy
  obtain ⟨x,hx⟩ := hy
  change characteristic X n i.val y.down ∈ _
  rw [← hx]
  exact oldOfLT n (CWStructure.boundary_lands n i.val (Set.mem_univ x))

variable {W : TopCat.{u}} (p : C(W,X)) (E : Sectioned X) (l : ℕ)

def chartSource := sourceChange p (chart n i) l unitParam

def chartRelative : OverMap (chart n i)
    (obj (source (ThomFamily.pull p (chart n i)) l unitParam) (rim n))
    (localObj (source p l unitParam) (stepIncl n)) :=
  onPair (stepIncl n) (chartSource n i p l).forget (rim n) (chartUpper n i) (chartLower n i)

end Cells
variable [CWStructure X] (n : ℕ)
def localChart (D : Sectioned X) (i : CellAt X n) :=
  onPair (stepIncl n) (rebaseChange (chart n i) D).forget (rim n)
    (chartUpper n i) (chartLower n i)

end
end IndexGeometry.TOP08.CellPages.SectionIncidence
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
universe u
set_option maxHeartbeats 1200000
variable {X : TopCat.{u}}
variable [CWStructure X] {A B : TopCat.{u}} {p : C(A,X)} {q : C(B,X)}
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {k l : ℕ} {b : ℤ}

abbrev bare (q : C(B,X)) (k : ℕ) := stage (fibreCone q) k

abbrev rawGroup (O : Operations.{u}) (p : C(A,X)) (q : C(B,X)) (k l : ℕ)
    (b : ℤ) (n : ℕ) (i : CellAt X n) :=
  degree O (obj (rebase (chart n i) (source p l unitParam)) (rim n))
    (bare (ThomFamily.pull q (chart n i)) k) (n-b)

def pathIn (O : Operations.{u}) (q : C(B,X)) (k : ℕ) (r : ℤ) :=
  O.liftMap (O.liftMap (unitMap (fibreCone q)) k) r.toNat

abbrev chartDom (p : C(A,X)) (l n : ℕ) (i : CellAt X n) :=
  source (ThomFamily.pull p (chart n i)) l unitParam

abbrev graphDom (p : C(A,X)) (l n : ℕ) (i : CellAt X n) :=
  rebase (chart n i) (source p l unitParam)

def toGraph (p : C(A,X)) (l n : ℕ) (i : CellAt X n) :
    Maps (chartDom p l n i) (graphDom p l n i) :=
  (chartSource n i p l).forget.read (rebaseChange (chart n i) (source p l unitParam))
    (ident _)

abbrev rawRow (O : Operations.{u}) (p : C(A,X)) (q : C(B,X)) (k l : ℕ) (b : ℤ) (n : ℕ) :=
  localGroup O (source p l unitParam) (bare q k) n (n-b)

structure ProductData (T : SectionTower O P L p q k l unitParam) (b : ℤ) where
  comparisons : Comparisons O P L (source p l unitParam) (target q k)
  row : ∀ n, coIndex T.C b n ≃+ localRow O p q k l b n
  face_eq : ∀ n x, row (n+1) (coFirst T.C b n x) = rowD comparisons b n (row n x)
  changeTarget : ∀ n, localRow O p q k l b n ≃+ rawRow O p q k l b n
  changeTarget_inv : ∀ n x, (changeTarget n).symm x =
    FibreStableCone.post O (stage (localObj (source p l unitParam) (stepIncl n))
      (-((n:ℤ)-b)).toNat) (pathIn O q k (n-b)) x
  raw : ∀ n, rawRow O p q k l b n ≃+ (∀ i, rawGroup O p q k l b n i)
  raw_cls : ∀ n (i : CellAt X n) (m : ℕ)
    (g : Maps (stage (stage (localObj (source p l unitParam) (stepIncl n)) (-((n:ℤ)-b)).toNat) m)
      (stage (stage (bare q k) ((n:ℤ)-b).toNat) m)),
    raw n (cls (D := stage (localObj (source p l unitParam) (stepIncl n)) (-((n:ℤ)-b)).toNat)
      (E := stage (bare q k) ((n:ℤ)-b).toNat) m g) i =
    cls (D := stage (obj (graphDom p l n i) (rim n)) (-((n:ℤ)-b)).toNat)
      (E := stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat) m
      ((((localChart n (source p l unitParam) i).iterate (-((n:ℤ)-b)).toNat).iterate m).read
        ((((coneChange q (chart n i)).iterate k).iterate ((n:ℤ)-b).toNat).iterate m) g)
  relativeSource : ∀ n i, Maps (obj (chartDom p l n i) (rim n)) (obj (graphDom p l n i) (rim n))
  on_base : ∀ n i z, (relativeSource n i).map ((includeBase _ (rim n)).map z) =
    (includeBase _ (rim n)).map ((toGraph p l n i).map z)
  on_edge : ∀ n i t (z : part (chartDom p l n i) (rim n)),
    (relativeSource n i).map (cylinder _ (rim n) (t,z)) =
      cylinder (graphDom p l n i) (rim n)
        (t,⟨(toGraph p l n i).map z.val,((toGraph p l n i).over z.val).symm ▸ z.property⟩)
  rawDisk : ∀ n i, rawGroup O p q k l b n i ≃+ diskCo O p q k l b n i
  rawDisk_eq : ∀ n i x, rawDisk n i x =
    FibreStableCone.post O (stage (obj (chartDom p l n i) (rim n)) (-((n:ℤ)-b)).toNat)
      (pathIn O (ThomFamily.pull q (chart n i)) k (n-b))
      (SectionDegree.pull O P (stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat)
        (O.liftMap (relativeSource n i) (-((n:ℤ)-b)).toNat) x)
  product : ∀ n, coIndex T.C b n ≃+ (∀ i, diskCo O p q k l b n i)
  restriction : ∀ n x i, product n x i = rawDisk n i (raw n (changeTarget n (row n x)) i)

def productExists : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
      (_hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
      (b : ℤ) (T : SectionTower O P L p q k l unitParam)
      (M : Coordinates (mapsAt O p q k l b)), mapTransport O P p q k l b M →
      Nonempty (ProductData T b)

end IndexGeometry.TOP08.CellPages.SectionIncidence
