import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreStableCone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreDiskShifts

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples FibreEvaluationSpec
universe u
open P202.Cellular JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
variable {X U V : TopCat.{u}} [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}

open ThomFamily LocalSpec
open scoped unitInterval

omit [CWStructure X] in
lemma radiusZero (p : C(U,X)) (z : U) :
    radius p (0,z) = centre p (p z) := Quot.sound (FibreConeRel.bottom z)
omit [CWStructure X] in
lemma radiusOne (p : C(U,X)) (z : U) :
    radius p (1,z) = (fibreCone p).sec (p z) := Quot.sound (FibreConeRel.top z)

def coneMap (f : C(U,V)) (hf : ∀ z, q (f z) = p z) :
    MapRel (fibreCone p) (fibreCone q) ∅ := by
  let a : C(X ⊕ X,(fibreCone q).total) := ⟨Sum.elim (centre q) (fibreCone q).sec,
    continuous_sumElim.mpr ⟨(centre q).continuous,(fibreCone q).sec.continuous⟩⟩
  let v : C(I × U,(fibreCone q).total) := ⟨fun z => radius q (z.1,f z.2),
    (radius q).continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  refine ⟨⟨Quot.lift (Sum.elim a v) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨a.continuous,v.continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
  · intro _ _ r
    cases r with
    | bottom z => exact (radiusZero q (f z)).trans (congrArg (centre q) (hf z))
    | top z => exact (radiusOne q (f z)).trans (congrArg (fibreCone q).sec (hf z))
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with (x|x)|⟨s,y⟩
      · rfl
      · rfl
      · exact hf y

omit [CWStructure X] in
lemma coneInverse (f : C(U,V)) (hf : ∀ z, q (f z) = p z) (g : C(V,U))
    (hg : ∀ z, p (g z) = q z)
    (h : (g.comp f).HomotopicWith (.id _) (fun w => ∀ z, p (w z) = p z)) :
    Track (FibreStableCone.comp (coneMap g hg) (coneMap f hf)) (ident (fibreCone p)) := by
  obtain ⟨H⟩ := h
  let a : C(X ⊕ X,(fibreCone p).total) := ⟨Sum.elim (centre p) (fibreCone p).sec,
    continuous_sumElim.mpr ⟨(centre p).continuous,(fibreCone p).sec.continuous⟩⟩
  let b : C(X ⊕ X,C(I,(fibreCone p).total)) :=
    ⟨fun z => .const I (a z),ContinuousMap.continuous_const'.comp a.continuous⟩
  let v : C((I × U) × I,(fibreCone p).total) :=
    ⟨fun z => radius p (z.1.1,H (z.2,z.1.2)), (radius p).continuous.comp
      (continuous_fst.fst.prodMk (H.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))⟩
  let w : C((fibreCone p).total,C(I,(fibreCone p).total)) :=
    ⟨Quot.lift (Sum.elim b v.curry) (by
      intro _ _ r
      cases r with
      | bottom z => exact ContinuousMap.ext fun t =>
          (radiusZero p (H (t,z))).trans (congrArg (centre p) (H.prop t z))
      | top z => exact ContinuousMap.ext fun t =>
          (radiusOne p (H (t,z))).trans (congrArg (fibreCone p).sec (H.prop t z))),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨b.continuous,v.curry.continuous⟩)⟩
  refine ⟨w.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨s,y⟩
      · rfl
      · rfl
      · exact congrArg (fun u => radius p (s,u)) (H.map_zero_left y)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨s,y⟩
      · rfl
      · rfl
      · exact congrArg (fun u => radius p (s,u)) (H.map_one_left y)
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with (x|x)|⟨s,y⟩
      · rfl
      · rfl
      · exact H.prop t y

def ConeEquiv (D E : Sectioned X) : Prop :=
  ∃ (a : MapRel D E ∅) (b : MapRel E D ∅),
    Track (FibreStableCone.comp b a) (ident D) ∧ Track (FibreStableCone.comp a b) (ident E)

theorem diskConeEquiv 
    (p : C(U,X)) (hp : Fibration p) (n : ℕ) (c : CellAt X n) :
    ConeEquiv (fibreCone (ThomFamily.pull p (chart n c)))
      (fibreCone (ThomFamily.pull p (show C(disk.{u} n,X) from .const _ (point n c)))) := by
  let : ContractibleSpace ↥(Disk n) := Metric.contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (disk.{u} n) :=
    (Homeomorph.ulift : ULift.{u} ↥(Disk n) ≃ₜ ↥(Disk n)).contractibleSpace
  obtain ⟨x,hx⟩ := id_nullhomotopic (disk.{u} n)
  have hy : (ContinuousMap.const (disk.{u} n) x).Homotopic
      (.const _ (ULift.up (LocalSpec.centre n))) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl (chart n c)).comp (hx.trans hy)
  let g : C(disk.{u} n,X) := .const _ (point n c)
  obtain ⟨a,b,ha,hb,_,h₁,h₂⟩ := FibreSectionModel.transport p hp (Y := disk.{u} n) (f := chart n c) (g := g) H
  have u₁ (z) : ThomFamily.pull p g (a.total z) = ThomFamily.pull p (chart n c) z := by
    rw [a.comm,ha]; rfl
  have u₂ (z) : ThomFamily.pull p (chart n c) (b.total z) = ThomFamily.pull p g z := by
    rw [b.comm,hb]; rfl
  exact ⟨coneMap a.total u₁,coneMap b.total u₂,coneInverse a.total u₁ b.total u₂ h₁,
    coneInverse b.total u₂ a.total u₁ h₂⟩

open SectionModel
variable {D E : Sectioned X}

def onPaths (f : Maps D E) : Maps (paths D) (paths E) where
  map := ⟨fun z => ⟨(f.map z.val.1,z.val.2),(f.over _).trans z.property⟩,
    ((f.map.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩
  «over» _ := rfl
  based x := Subtype.ext (Prod.ext (f.based x) rfl)
  vanishes _ h := h.elim

omit [CWStructure X] in
lemma pathInverse (f : Maps D E) (g : Maps E D)
    (h : Track (FibreStableCone.comp g f) (ident D)) :
    Track (FibreStableCone.comp (onPaths g) (onPaths f)) (ident (paths D)) := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  let K : C(I × (paths D).total,(paths D).total) :=
    ⟨fun z => ⟨(H (z.1,z.2.val.1),z.2.val.2),(ho _ _).trans z.2.property⟩,
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
        continuous_snd.subtype_val.snd).subtype_mk _⟩
  exact ⟨K,fun z => Subtype.ext (Prod.ext (h₀ z.val.1) rfl),
    fun z => Subtype.ext (Prod.ext (h₁ z.val.1) rfl),fun _ _ => rfl,
    fun t x => Subtype.ext (Prod.ext (hs t x) rfl),fun _ _ h => h.elim⟩

omit [CWStructure X] in
lemma ConeEquiv.paths (e : ConeEquiv D E) : ConeEquiv (paths D) (paths E) := by
  obtain ⟨f,g,h,k⟩ := e
  exact ⟨onPaths f,onPaths g,pathInverse f g h,pathInverse g f k⟩

def onPart (f : Maps D E) (A : Set X) : Maps (restrict D A) (restrict E A) where
  map := ⟨fun z => ⟨f.map z.val,(f.over z.val).symm ▸ z.property⟩,
    (f.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  «over» z := Subtype.ext (f.over z.val)
  based x := Subtype.ext (f.based x.val)
  vanishes _ h := h.elim

omit [CWStructure X] in
lemma partInverse (f : Maps D E) (g : Maps E D) (A : Set X)
    (h : Track (FibreStableCone.comp g f) (ident D)) :
    Track (FibreStableCone.comp (onPart g A) (onPart f A)) (ident (restrict D A)) := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  let K : C(I × (restrict D A).total,(restrict D A).total) :=
    ⟨fun z => ⟨H (z.1,z.2.val),(ho z.1 z.2.val).symm ▸ z.2.property⟩,
      (H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩
  exact ⟨K,fun z => Subtype.ext (h₀ z.val),fun z => Subtype.ext (h₁ z.val),
    fun t z => Subtype.ext (ho t z.val),fun t x => Subtype.ext (hs t x.val),fun _ _ h => h.elim⟩

omit [CWStructure X] in
lemma ConeEquiv.restrictTo (e : ConeEquiv D E) (A : Set X) :
    ConeEquiv (restrict D A) (restrict E A) := by
  obtain ⟨f,g,h,k⟩ := e
  exact ⟨onPart f A,onPart g A,partInverse f g A h,partInverse g f A k⟩

open JointGeometry.Spectra.Specs FibreSectionModel.Layer
variable (W : BasedSpace.{u})

omit [CWStructure X] in
lemma tensorBase (D : Sectioned X) (z : D.total) :
    pair D W (W.point,z) = (tensor D W).sec (D.proj z) := Quot.sound (Axis.base z)
omit [CWStructure X] in
lemma tensorSec (D : Sectioned X) (w : W) (x : X) :
    pair D W (w,D.sec x) = (tensor D W).sec x := Quot.sound (Axis.sec w x)

def tensorMap (f : Maps D E) : Maps (tensor D W) (tensor E W) := by
  let g : C(W × D.total,(tensor E W).total) :=
    ⟨fun z => pair E W (z.1,f.map z.2), (pair E W).continuous.comp
      (continuous_fst.prodMk (f.map.continuous.comp continuous_snd))⟩
  refine ⟨⟨Quot.lift (Sum.elim (tensor E W).sec g) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨(tensor E W).sec.continuous,g.continuous⟩)⟩,?_,
    fun _ => rfl,fun _ h => h.elim⟩
  · intro _ _ h
    cases h with
    | base z => exact (tensorBase W E (f.map z)).trans (congrArg (tensor E W).sec (f.over z))
    | sec w x => exact (congrArg (fun z => pair E W (w,z)) (f.based x)).trans (tensorSec W E w x)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,y⟩
      · rfl
      · exact f.over y

omit [CWStructure X] in
lemma tensorInverse (f : Maps D E) (g : Maps E D)
    (h : Track (FibreStableCone.comp g f) (ident D)) :
    Track (FibreStableCone.comp (tensorMap W g) (tensorMap W f)) (ident (tensor D W)) := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  let a : C(I × X,(tensor D W).total) :=
    (tensor D W).sec.comp ⟨Prod.snd,continuous_snd⟩
  let b : C(I × W × D.total,(tensor D W).total) :=
    ⟨fun z => pair D W (z.2.1,H (z.1,z.2.2)), (pair D W).continuous.comp
      (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let K := descend (r := Axis D W) (sumMap a b) (by
    intro t _ _ r
    cases r with
    | base z => exact (tensorBase W D (H (t,z))).trans (congrArg (tensor D W).sec (ho t z))
    | sec w x => exact (congrArg (fun z => pair D W (w,z)) (hs t x)).trans (tensorSec W D w x))
  refine ⟨K,?_,?_,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,y⟩
      · rfl
      · exact congrArg (fun z => pair D W (w,z)) (h₀ y)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,y⟩
      · rfl
      · exact congrArg (fun z => pair D W (w,z)) (h₁ y)
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨w,y⟩
      · rfl
      · exact ho t y

omit [CWStructure X] in
lemma ConeEquiv.parameter (e : ConeEquiv D E) : ConeEquiv (tensor D W) (tensor E W) := by
  obtain ⟨f,g,h,k⟩ := e
  exact ⟨tensorMap W f,tensorMap W g,tensorInverse W f g h,tensorInverse W g f k⟩

omit [CWStructure X] in
lemma ConeEquiv.shift (O : Operations.{u}) (e : ConeEquiv D E) (m : ℕ) :
    ConeEquiv (stage D m) (stage E m) := by
  induction m with
  | zero => exact e
  | succ m ih =>
    obtain ⟨f,g,h,k⟩ := ih
    refine ⟨up O f,up O g,?_,?_⟩
    · have t := upTr O (f := comp g f) h
      rw [upComp,upId] at t
      exact t
    · have t := upTr O (f := comp f g) k
      rw [upComp,upId] at t
      exact t

open Relative
variable (A : Set X)
def relMap (f : Maps D E) : Maps (obj D A) (obj E A) := by
  let a := (includeBase E A).map.comp f.map
  let b : C(I × part D A,(obj E A).total) :=
    ⟨fun z => cylinder E A (z.1,(onPart f A).map z.2),
      (cylinder E A).continuous.comp (continuous_fst.prodMk
        ((onPart f A).map.continuous.comp continuous_snd))⟩
  refine ⟨⟨Quot.lift (Sum.elim a b) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨a.continuous,b.continuous⟩)⟩,?_,
    fun x => congrArg (includeBase E A).map (f.based x),fun _ h => h.elim⟩
  · intro _ _ h
    cases h with
    | bottom z => exact cc0 E A ((onPart f A).map z)
    | top z =>
      exact (cc1 E A ((onPart f A).map z)).trans
        ((congrArg (obj E A).sec (f.over z.val)).trans
          (congrArg (includeBase E A).map (f.based _)).symm)
    | axis t x =>
      exact (congrArg (cc E A t) ((onPart f A).based x)).trans
        ((cca E A t x).trans (congrArg (includeBase E A).map (f.based _)).symm)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨_,y⟩
      · exact f.over x
      · exact f.over y.val

omit [CWStructure X] in
lemma relInverse (f : Maps D E) (g : Maps E D)
    (h : Track (FibreStableCone.comp g f) (ident D)) :
    Track (FibreStableCone.comp (relMap A g) (relMap A f)) (ident (obj D A)) := by
  obtain ⟨H,h₀,h₁,ho,hs,_⟩ := h
  let v : C(I × part D A,part D A) :=
    ⟨fun z => ⟨H (z.1,z.2.val),(ho z.1 z.2.val).symm ▸ z.2.property⟩,
      (H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val)).subtype_mk _⟩
  let a := (includeBase D A).map.comp H
  let b : C(I × I × part D A,(obj D A).total) :=
    ⟨fun z => cylinder D A (z.2.1,v (z.1,z.2.2)),
      (cylinder D A).continuous.comp (continuous_snd.fst.prodMk
        (v.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let K := descend (r := Rel D A) (sumMap a b) (by
    intro t _ _ r
    cases r with
    | bottom z => exact cc0 D A (v (t,z))
    | top z =>
      exact (cc1 D A (v (t,z))).trans
        ((congrArg (obj D A).sec (ho t z.val)).trans
          (congrArg (includeBase D A).map (hs t _)).symm)
    | axis s x =>
      have e : v (t,axisPoint D A x) = axisPoint D A x := Subtype.ext (hs t x.val)
      exact (congrArg (cc D A s) e).trans
        ((cca D A s x).trans (congrArg (includeBase D A).map (hs t _)).symm))
  refine ⟨K,?_,?_,?_,fun t x => congrArg (includeBase D A).map (hs t x),fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,y⟩
      · exact congrArg (includeBase D A).map (h₀ x)
      · have e : v (0,y) = (onPart g A).map ((onPart f A).map y) := Subtype.ext (h₀ y.val)
        exact congrArg (cc D A s) e
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,y⟩
      · exact congrArg (includeBase D A).map (h₁ x)
      · have e : v (1,y) = y := Subtype.ext (h₁ y.val)
        exact congrArg (cc D A s) e
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨_,y⟩
      · exact ho t x
      · exact ho t y.val

omit [CWStructure X] in
lemma ConeEquiv.relative (e : ConeEquiv D E) : ConeEquiv (obj D A) (obj E A) := by
  obtain ⟨f,g,h,k⟩ := e
  exact ⟨relMap A f,relMap A g,relInverse A f g h,relInverse A g f k⟩

open SectionDegree
omit [CWStructure X] in
lemma ConeEquiv.sourceIso (O : Operations.{u}) (P : Precomposition O)
    (e : ConeEquiv D E) (T : Sectioned X) : Nonempty (ab O D T ≃+ ab O E T) := by
  obtain ⟨f,g,h,k⟩ := e
  refine ⟨{ toFun := SectionDegree.pull O P T g
            invFun := SectionDegree.pull O P T f
            map_add' := map_add _
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro x
    exact (FibreSectionModel.Layer.pre_comp O P T g f x).symm.trans
      ((pre_track O P T h x).trans (pre_id O P T x))
  · intro x
    exact (FibreSectionModel.Layer.pre_comp O P T f g x).symm.trans
      ((pre_track O P T k x).trans (pre_id O P T x))

open FibreStableCone in
omit [CWStructure X] in
lemma ConeEquiv.targetIso (O : Operations.{u}) (e : ConeEquiv D E)
    (T : Sectioned X) : Nonempty (ab O T D ≃+ ab O T E) := by
  obtain ⟨f,g,h,k⟩ := e
  refine ⟨{ toFun := post O T f
            invFun := post O T g
            map_add' := map_add _
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro x
    exact (post_comp O T g f x).trans
      ((post_track O T h x).trans (post_ident O T x))
  · intro x
    exact (post_comp O T f g x).trans
      ((post_track O T k x).trans (post_ident O T x))

abbrev constantChart (n : ℕ) (c : CellAt X n) : C(disk.{u} n,X) := .const _ (point n c)

theorem diskSectionReduction (O : Operations.{u}) (P : Precomposition O)
    (p : C(U,X)) (q : C(V,X)) (hp : Fibration p) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n) :
    Nonempty (diskCo O p q k l b n c ≃+
      degree O
        (obj (source (ThomFamily.pull p (constantChart n c)) l unitParam) (rim n))
        (target (ThomFamily.pull q (constantChart n c)) k) (n-b)) := by
  have h := diskConeEquiv p hp n c
  have j := diskConeEquiv q hq n c
  have d := (((h.parameter unitParam).shift O l).relative (rim n)).shift O (-(↑n-b)).toNat
  have t := (j.paths.shift O k).shift O (↑n-b).toNat
  exact ⟨(d.sourceIso O P _).some.trans (t.targetIso O _).some⟩
end IndexGeometry.TOP08.CellPages
namespace IndexGeometry.TOP08.CellPages.DiskModel
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular P202.Topology
open ThomFamily FibreEvaluationSpec SectionModel FibreSectionModel.Layer
open scoped unitInterval
noncomputable section
universe u
abbrev Pointed := Sectioned pt.{u}
abbrev base (D : Pointed.{u}) := D.sec PUnit.unit

/-- The smash of S modulo A (with a disjoint basepoint for empty A) with D,
specified by its points and the universal property of the quotient. -/
structure Smash (S : Type u) [TopologicalSpace S] (A : Set S) (D E : Pointed.{u}) where
  pair : C(S × D.total,E.total)
  left : ∀ s ∈ A, ∀ z, pair (s,z) = base E
  right : ∀ s, pair (s,base D) = base E
  cover : ∀ z, z = base E ∨ ∃ s y, z = pair (s,y)
  extend : ∀ {Z : Type u} [TopologicalSpace Z] (b : Z) (f : C(S × D.total,Z)),
    (∀ s ∈ A, ∀ z, f (s,z) = b) → (∀ s, f (s,base D) = b) →
      ∃ g : C(E.total,Z), g (base E) = b ∧ ∀ s z, g (pair (s,z)) = f (s,z)

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
  {A : Set S} {B : Set T} {D E J : Pointed.{u}}

lemma Smash.family (M : Smash S A D E) {Z : Type u} [TopologicalSpace Z]
    (b : Z) (f : C(I × S × D.total,Z))
    (l : ∀ t s, s ∈ A → ∀ z, f (t,s,z) = b)
    (r : ∀ t s, f (t,s,base D) = b) :
    ∃ g : C(I × E.total,Z), (∀ t, g (t,base E) = b) ∧
      ∀ t s z, g (t,M.pair (s,z)) = f (t,s,z) := by
  let k := (f.comp (⟨Prod.swap,continuous_swap⟩ : C((S × D.total) × I,I × S × D.total))).curry
  obtain ⟨g,hb,hg⟩ := M.extend (ContinuousMap.const I b) k
    (fun s h z => ContinuousMap.ext fun t => l t s h z)
    (fun s => ContinuousMap.ext fun t => r t s)
  exact ⟨g.uncurry.comp ⟨Prod.swap,continuous_swap⟩,
    fun t => DFunLike.congr_fun hb t, fun t s z => DFunLike.congr_fun (hg s z) t⟩

def Smash.reparam (M : Smash S A D E) (e : T ≃ₜ S) (h : ∀ x, x ∈ B ↔ e x ∈ A) :
    Smash T B D E where
  pair := ⟨fun z => M.pair (e z.1,z.2),
    M.pair.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  left x hx := M.left _ ((h _).mp hx)
  right x := M.right _
  cover z := by
    rcases M.cover z with a|⟨s,y,rfl⟩
    · exact .inl a
    · exact .inr ⟨e.symm s,y,congrArg (fun x => M.pair (x,y)) (e.apply_symm_apply s).symm⟩
  extend b f l r := by
    let k := f.comp (⟨fun z => (e.symm z.1,z.2),
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd⟩ : C(S × D.total,T × D.total))
    obtain ⟨g,hg,he⟩ := M.extend b k
      (fun s hs => l (e.symm s) ((h (e.symm s)).mpr (by simpa using hs))) (fun s => r (e.symm s))
    exact ⟨g,hg,fun x y => (he (e x) y).trans
      (congrArg (fun t => f (t,y)) (e.symm_apply_apply x))⟩

def ends (A : Set S) : Set (S × I) := {z | z.1 ∈ A ∨ z.2 = 0 ∨ z.2 = 1}

def Smash.interval (M : Smash S A D E) : Smash (S × I) (ends A) D E.suspend where
  pair := ⟨fun z => E.latitude (z.1.2,M.pair (z.1.1,z.2)),E.latitude.continuous.comp
    (continuous_fst.snd.prodMk (M.pair.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))⟩
  left := by
    rintro ⟨s,t⟩ (h|h|h) y
    · exact (congrArg (lat E t) (M.left s h y)).trans (la _ _)
    · change t = 0 at h
      subst t
      exact l0 _
    · change t = 1 at h
      subst t
      exact l1 _
  right x := (congrArg (lat E x.2) (M.right x.1)).trans (la _ _)
  cover := by
    apply lat_ind
    · exact fun _ => .inl rfl
    · intro t z
      rcases M.cover z with rfl|⟨s,y,rfl⟩
      · exact .inl (la _ _)
      · exact .inr ⟨(s,t),y,rfl⟩
  extend := by
    intro Z _ b f l r
    let k : C(I × S × D.total,Z) :=
      ⟨fun z => f ((z.2.1,z.1),z.2.2),f.continuous.comp
        ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd)⟩
    obtain ⟨g,hg,he⟩ := M.family b k
      (fun t s h => l (s,t) (.inl h)) (fun t s => r (s,t))
    have edge (t : I) (ht : t = 0 ∨ t = 1) (z) : g (t,z) = b := by
      rcases M.cover z with rfl|⟨s,y,rfl⟩
      · exact hg t
      · exact (he t s y).trans (l (s,t) (.inr ht) y)
    let a : C(pt.{u},Z) := .const _ b
    let w : C(E.suspend.total,Z) :=
      ⟨Quot.lift (Sum.elim a g) (by
        intro _ _ e
        cases e with
        | left z => exact edge 0 (.inl rfl) z
        | right z => exact edge 1 (.inr rfl) z
        | axis t x => exact hg t),continuous_quot_lift _
          (continuous_sumElim.mpr ⟨a.continuous,g.continuous⟩)⟩
    exact ⟨w,rfl,fun x => he x.2 x.1⟩

lemma rim_iff (n : ℕ) (x : disk.{u} n) : x ∈ rim n ↔ ‖x.down.val‖ = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    have e : z.val = x.down.val := congrArg Subtype.val hz
    rw [← e]
    simp
  · intro h
    exact ⟨⟨x.down.val,by simpa using h⟩,rfl⟩

def split (n : ℕ) : disk.{u} (n+1) ≃ₜ disk.{u} n × I :=
  Homeomorph.ulift.trans ((DiskCylinder.parametrization n).trans
    (Homeomorph.ulift.symm.prodCongr (Homeomorph.refl I)))

lemma split_rim (n : ℕ) (x : disk.{u} (n+1)) :
    x ∈ rim (n+1) ↔ split n x ∈ ends (rim n) := by
  change _ ↔ (split n x).1 ∈ rim n ∨ _ ∨ _
  rw [rim_iff, rim_iff]
  exact DiskCylinder.parametrization_boundary n x.down

def sphere (D : Pointed.{u}) : ∀ n, Smash (disk.{u} n) (rim n) D (stage D n)
  | 0 =>
    { pair := ⟨Prod.snd,continuous_snd⟩
      left := by
        intro x h
        have e := (rim_iff _ x).mp h
        rw [Subsingleton.elim x.down.val 0,norm_zero] at e
        exact (zero_ne_one e).elim
      right := fun _ => rfl
      cover := fun y => .inr ⟨ULift.up (LocalSpec.centre 0),y,rfl⟩
      extend := by
        intro Z _ b f _ r
        let x : disk.{u} 0 := ULift.up (LocalSpec.centre 0)
        exact ⟨⟨fun y => f (x,y),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          r x,fun s y => congrArg (fun t => f (t,y)) (Subsingleton.elim x s)⟩ }
  | n+1 => (sphere D n).interval.reparam (split n) (split_rim n)

abbrev Raw (n : ℕ) := disk.{u} n ⊕ (I × rim.{u} n)
abbrev vec {n : ℕ} (x : disk.{u} n) := x.down.val
variable {n : ℕ}

lemma small (x : disk.{u} n) : ‖vec x‖ ≤ 1 := by
  simpa only [vec,Metric.mem_closedBall,dist_zero_right] using x.down.property
lemma unit (x : rim.{u} n) : ‖vec x.val‖ = 1 := (rim_iff n x.val).mp x.property

def inner (x : disk.{u} n) : disk.{u} n :=
  ULift.up ⟨(1/2 : ℝ) • vec x,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [small x]⟩
def outer (t : I) (x : rim.{u} n) : disk.{u} n :=
  ULift.up ⟨((1+(t:ℝ))/2) • vec x.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,unit,Real.norm_of_nonneg (by linarith [t.2.1])]
    linarith [t.2.2]⟩

def glue (n : ℕ) : C(Raw.{u} n,disk.{u} n) :=
  ⟨Sum.elim inner (fun z => outer z.1 z.2),by
    apply continuous_sumElim.mpr
    constructor
    · unfold inner
      apply continuous_uliftUp.comp
      apply Continuous.subtype_mk
      exact (continuous_const (y := (1/2:ℝ))).smul (show Continuous (@vec.{u} n) from continuous_uliftDown.subtype_val)
    · unfold outer
      apply continuous_uliftUp.comp
      apply Continuous.subtype_mk
      exact (((continuous_const.add continuous_fst.subtype_val).div_const _).smul
        (continuous_uliftDown.comp continuous_snd.subtype_val).subtype_val)⟩

lemma vec_inj : Function.Injective (@vec.{u} n) :=
  fun _ _ h => ULift.ext (Subtype.ext h)

lemma glue_onto (n : ℕ) : Function.Surjective (glue.{u} n) := by
  intro x
  by_cases h : ‖vec x‖ ≤ 1/2
  · let y : disk.{u} n := ULift.up ⟨(2:ℝ) • vec x,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith⟩
    refine ⟨.inl y,vec_inj ?_⟩
    change (1/2:ℝ) • (2:ℝ) • vec x = _
    rw [smul_smul]; norm_num
  · have hp : 0 < ‖vec x‖ := by linarith
    have he : ‖‖vec x‖⁻¹ • vec x‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    let y : disk.{u} n := ULift.up ⟨‖vec x‖⁻¹ • vec x,by
      rw [Metric.mem_closedBall,dist_zero_right,he]⟩
    let t : I := ⟨2 * ‖vec x‖ - 1,by constructor <;> linarith [small x]⟩
    refine ⟨.inr (t,⟨y,(rim_iff n y).mpr he⟩),vec_inj ?_⟩
    change ((1+(2*‖vec x‖-1))/2) • ‖vec x‖⁻¹ • vec x = _
    rw [show (1+(2*‖vec x‖-1))/2 = ‖vec x‖ by ring,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

lemma outer_norm (t : I) (x : rim.{u} n) : ‖vec (outer t x)‖ = (1+(t:ℝ))/2 := by
  change ‖((1+(t:ℝ))/2) • vec x.val‖ = _
  rw [norm_smul,unit,Real.norm_of_nonneg (by linarith [t.2.1]),mul_one]

lemma inner_outer {x : disk.{u} n} {t : I} {y : rim.{u} n}
    (h : inner x = outer t y) : t = 0 ∧ x = y.val := by
  have e := outer_norm t y
  rw [← h] at e
  change ‖(1/2:ℝ) • vec x‖ = _ at e
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)] at e
  have ht : t = 0 := Subtype.ext (show (t:ℝ) = 0 by linarith [small x,t.2.1])
  subst t
  refine ⟨rfl,vec_inj (smul_right_injective _ (show (1/2:ℝ) ≠ 0 by norm_num) ?_)⟩
  have a := congrArg vec h
  change (1/2:ℝ) • vec x = ((1+((0:I):ℝ))/2) • vec y.val at a
  simpa using a

lemma glue_eq {Z : Type u} (a : disk.{u} n → Z) (b : I → rim.{u} n → Z)
    (h : ∀ x, b 0 x = a x.val) :
    Function.FactorsThrough (Sum.elim a (fun x => b x.1 x.2)) (glue n) := by
  rintro (x|⟨s,x⟩) (y|⟨t,y⟩) e
  · have k : inner x = inner y := e
    exact congrArg a (vec_inj (smul_right_injective _ (show (1/2:ℝ) ≠ 0 by norm_num) (congrArg vec k)))
  · obtain ⟨rfl,rfl⟩ := inner_outer (x := x) (t := t) (y := y) e
    exact (h y).symm
  · obtain ⟨rfl,rfl⟩ := inner_outer (x := y) (t := s) (y := x) e.symm
    exact h x
  · change outer s x = outer t y at e
    have k := outer_norm s x
    rw [e,outer_norm] at k
    have he : s = t := Subtype.ext (show (s:ℝ) = t by linarith)
    subst s
    have eq : x = y := Subtype.ext (vec_inj (smul_right_injective _
      (show (1+(t:ℝ))/2 ≠ 0 by linarith [t.2.1]) (congrArg vec e)))
    exact congrArg (b t) eq

instance diskCompact (n : ℕ) : CompactSpace (disk.{u} n) := by
  let : CompactSpace ↥(Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact inferInstanceAs (CompactSpace (ULift.{u} ↥(Disk n)))
instance diskHausdorff (n : ℕ) : T2Space (disk.{u} n) :=
  inferInstanceAs (T2Space (ULift.{u} ↥(Disk n)))
instance rimCompact (n : ℕ) : CompactSpace (rim.{u} n) := by
  have eq : rim.{u} n = {x : disk.{u} n | ‖vec x‖ = 1} := Set.ext (rim_iff n)
  rw [eq]
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq continuous_uliftDown.subtype_val.norm continuous_const).isCompact

lemma join {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(disk.{u} n × Y,Z)) (b : C(I × rim.{u} n × Y,Z))
    (h : ∀ x y, b (0,x,y) = a (x.val,y)) :
    ∃ g : C(disk.{u} n × Y,Z), (∀ x y, g (inner x,y) = a (x,y)) ∧
      ∀ t x y, g (outer t x,y) = b (t,x,y) := by
  let f : C(Raw.{u} n × Y,disk.{u} n × Y) :=
    ⟨Prod.map (glue n) id,(glue n).continuous.prodMap continuous_id⟩
  have hf : Topology.IsQuotientMap f :=
    ((glue n).continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      f.continuous (by
        rintro ⟨x,y⟩
        obtain ⟨z,rfl⟩ := glue_onto n x
        exact ⟨(z,y),rfl⟩)
  let v : C(Raw.{u} n × Y,Z) := ⟨fun z => z.1.elim
    (fun x => a (x,z.2)) (fun w => b (w.1,w.2,z.2)), by
      let c : C((I × rim.{u} n) × Y,Z) :=
        ⟨fun z => b (z.1.1,z.1.2,z.2),b.continuous.comp
          (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))⟩
      exact ((continuous_sumElim.mpr ⟨a.continuous,c.continuous⟩).comp
        Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨_|_,_⟩ <;> rfl)⟩
  have hv : Function.FactorsThrough v f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    have ey : y = y' := congrArg Prod.snd e
    subst y'
    have hxy := glue_eq (n := n) (fun z => a (z,y)) (fun t z => b (t,z,y)) (fun z => h z y)
    exact @hxy x x' (congrArg Prod.fst e)
  have hl (x : Raw.{u} n) (y : Y) : hf.lift v hv (f (x,y)) = v (x,y) :=
    DFunLike.congr_fun (hf.lift_comp v hv) (x,y)
  exact ⟨hf.lift v hv,fun x => hl (.inl x),fun t x => hl (.inr (t,x))⟩

open FibreCone
lemma coneSmash (M : Smash (rim.{u} n) ∅ D E) (N : Smash (disk.{u} n) ∅ D J)
    (v : Maps E J) (hv : ∀ x y, v.map (M.pair (x,y)) = N.pair (x.val,y)) :
    Nonempty (Smash (disk.{u} n) (rim n) D (cone v)) := by
  let a := (incl v).map.comp N.pair
  let b : C(I × rim.{u} n × D.total,(cone v).total) :=
    ⟨fun z => cyl v (z.1,M.pair z.2),(cyl v).continuous.comp
      (continuous_fst.prodMk (M.pair.continuous.comp continuous_snd))⟩
  obtain ⟨g,hi,ho⟩ := join a b (fun x y =>
    (cBot v (M.pair (x,y))).trans (congrArg (incl v).map (hv x y)))
  refine ⟨⟨g,?_,?_,?_,?_⟩⟩
  · intro s hs z
    let x : rim.{u} n := ⟨s,hs⟩
    have e : outer 1 x = s := by
      apply vec_inj
      change ((1+((1:I):ℝ))/2) • vec s = vec s
      norm_num
    exact (congrArg (fun t => g (t,z)) e.symm).trans ((ho 1 x z).trans (cTop v _))
  · intro s
    obtain ⟨x,rfl⟩ := glue_onto n s
    rcases x with x|⟨t,x⟩
    · exact (hi x _).trans ((congrArg (incl v).map (N.right x)).trans ((incl v).based _))
    · exact (ho t x _).trans
        ((congrArg (fun z => cyl v (t,z)) (M.right x)).trans (cAxis v t _))
  · refine cone_ind v (p := fun z => z = base (cone v) ∨ ∃ s y, z = g (s,y)) ?_ ?_
    · intro y
      rcases N.cover y with rfl|⟨s,z,rfl⟩
      · exact .inl ((incl v).based _)
      · exact .inr ⟨inner s,z,(hi s z).symm⟩
    · intro t y
      rcases M.cover y with rfl|⟨s,z,rfl⟩
      · exact .inl (cAxis v _ _)
      · exact .inr ⟨outer t s,z,(ho t s z).symm⟩
  · intro Z _ z f l r
    let i : C(disk.{u} n × D.total,Z) :=
      ⟨fun w => f (inner w.1,w.2),f.continuous.comp
        (((glue n).continuous.comp (continuous_inl.comp continuous_fst)).prodMk continuous_snd)⟩
    let o : C(I × rim.{u} n × D.total,Z) :=
      ⟨fun w => f (outer w.1 w.2.1,w.2.2),f.continuous.comp
        (((glue n).continuous.comp (continuous_inr.comp
          (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)⟩
    obtain ⟨u,ub,ui⟩ := N.extend z i (fun _ h => h.elim) (fun _ => r _)
    obtain ⟨w,wb,wo⟩ := M.family z o (fun _ _ h => h.elim) (fun _ _ => r _)
    have bot (y) : w (0,y) = u (v.map y) := by
      rcases M.cover y with rfl|⟨s,y,rfl⟩
      · exact (wb 0).trans (ub.symm.trans (congrArg u (v.based _).symm))
      rw [hv,ui,wo]
      have e : outer 0 s = inner s.val := by
        apply vec_inj
        change ((1+((0:I):ℝ))/2) • vec s.val = (1/2:ℝ) • vec s.val
        simp
      exact congrArg (fun t => f (t,y)) e
    have top (y) : w (1,y) = z := by
      rcases M.cover y with rfl|⟨s,y,rfl⟩
      · exact wb 1
      exact (wo 1 s y).trans (l _ ((rim_iff _ _).mpr
        ((outer_norm 1 s).trans (by norm_num))) y)
    let out : C((cone v).total,Z) :=
      ⟨Quot.lift (Sum.elim u w) (by
        intro _ _ h
        cases h with
        | bottom y => exact bot y
        | top y => exact (top y).trans ub.symm
        | axis t x => exact (wb t).trans ub.symm),continuous_quot_lift _
          (continuous_sumElim.mpr ⟨u.continuous,w.continuous⟩)⟩
    refine ⟨out,ub,fun s y => ?_⟩
    obtain ⟨x,rfl⟩ := glue_onto n s
    rcases x with x|⟨t,x⟩
    · exact (congrArg out (hi x y)).trans (ui x y)
    · exact (congrArg out (ho t x y)).trans (wo t x y)

lemma strict {X : TopCat.{u}} {U V : Sectioned X} (f : Maps U V) (g : Maps V U)
    (h : ∀ z, g.map (f.map z) = z) (k : ∀ z, f.map (g.map z) = z) : ConeEquiv U V := by
  have aux {W : Sectioned X} (a : Maps W W) (e : ∀ z, a.map z = z) : Track a (ident W) :=
    ⟨⟨Prod.snd,continuous_snd⟩,fun z => (e z).symm,fun _ => rfl,fun _ _ => rfl,
      fun _ _ => rfl,fun _ _ h => h.elim⟩
  exact ⟨f,g,aux _ h,aux _ k⟩

lemma chain {X : TopCat.{u}} {U V W : Sectioned X} (a : ConeEquiv U V) (b : ConeEquiv V W) :
    ConeEquiv U W := by
  obtain ⟨f,g,h,k⟩ := a
  obtain ⟨i,j,l,r⟩ := b
  exact ⟨comp i f,comp g j,trJoin (trComp l g f) h,trJoin (trComp k i j) r⟩

lemma same (M : Smash S A D E) (N : Smash S A D J) : ConeEquiv E J := by
  obtain ⟨f,hf,h⟩ := M.extend (base J) N.pair N.left N.right
  obtain ⟨g,hg,k⟩ := N.extend (base E) M.pair M.left M.right
  refine strict (U := E) (V := J) ⟨f,fun _ => rfl,fun _ => hf,fun _ a => a.elim⟩
    ⟨g,fun _ => rfl,fun _ => hg,fun _ a => a.elim⟩ ?_ ?_
  · intro z
    change g (f z) = z
    rcases M.cover z with rfl|⟨s,y,rfl⟩
    · rw [hf,hg]
    · rw [h,k]
  · intro z
    change f (g z) = z
    rcases N.cover z with rfl|⟨s,y,rfl⟩
    · rw [hg,hf]
    · rw [k,h]

lemma coneStep (v : Maps D E) (w : Maps D.suspend E.suspend) (hw : Raises v w) :
    ConeEquiv (cone w) (cone v).suspend := by
  obtain ⟨a,b,ai,ac,bi,bc⟩ := interchange v w hw
  refine strict b a ?_ ?_
  · refine cone_ind w (p := fun z => a.map (b.map z) = z) ?_ ?_
    · apply lat_ind
      · intro x
        rw [(incl w).based,b.based,a.based]
      · intro t z
        rw [bi,ai]
    · intro t
      apply lat_ind
      · intro x
        rw [cAxis,b.based,a.based]
      · intro s z
        rw [bc,ac]
  · apply lat_ind
    · intro x
      rw [a.based,b.based]
    · intro t
      refine cone_ind v (p := fun z => b.map (a.map (lat (cone v) t z)) = _) ?_ ?_
      · intro z
        rw [ai,bi]
      · intro s z
        rw [ac,bc]

lemma coneStage (O : Operations.{u}) (v : Maps D E) (m : ℕ) :
    ConeEquiv (cone (O.liftMap v m)) (stage (cone v) m) := by
  induction m with
  | zero =>
    rw [O.start]
    exact strict (ident _) (ident _) (fun _ => rfl) (fun _ => rfl)
  | succ m ih =>
    exact chain (coneStep _ _ (O.step v m)) (ih.shift O 1)

open TOP05.Cofiber
section
variable {X Y : TopCat.{u}} (p : C(Y,X))
abbrev tip (x : X) : space p := coneInclusion (plusMap p) (.inl x)
abbrev line (t : I) (y : Y) : space p := coneCylinder (plusMap p) (t,.inl y)
lemma gen {P : space p → Prop} (a : P (space p).point)
    (b : ∀ x, P (tip p x)) (c : ∀ t y, P (line p t y)) : ∀ z, P z := by
  refine coneInd (plusMap p) (P := P) ?_ ?_
  · rintro (x|_)
    · exact b x
    · exact a
  · rintro t (y|⟨⟩)
    · exact c t y
    · exact (coneCylinder_point (plusMap p) t).symm ▸ a

def out {Z : Type u} [TopologicalSpace Z] (b : Z) (f : C(X,Z))
    (k : C(I × Y,Z)) (h₀ : ∀ y, k (0,y) = f (p y)) (h₁ : ∀ y, k (1,y) = b) :
    BasedMap (space p) (based Z b) := by
  let a : BasedMap (TOP05.Spaces.plus X) (based Z b) :=
    ⟨⟨Sum.elim f (fun _ => b),continuous_sumElim.mpr ⟨f.continuous,continuous_const⟩⟩,rfl⟩
  refine TOP05.Cofiber.glue (plusMap p) a (ThomFamilies.plusInterval (Z := Y)
    (U := TopCat.of Z) k b) ?_ ?_ (fun _ => rfl)
  · rintro (y|_)
    · exact h₀ y
    · rfl
  · rintro (y|_)
    · exact h₁ y
    · rfl

abbrev subProj (A : Set X) := ThomFamily.pull p
  (show C(TopCat.of A,X) from ⟨Subtype.val,continuous_subtype_val⟩)

lemma sub_line {A B : Set X} (h : A ⊆ B) (t : I)
    (z : {z : A × Y // z.1.val = p z.2}) :
    (FibreThomTower.sub p h).map (line (subProj p A) t z) =
      line (subProj p B) t ⟨(⟨z.val.1.val,h z.val.1.property⟩,z.val.2),z.property⟩ := rfl

end

section
variable {X Y Z : TopCat.{u}} (p : C(Y,X)) (x : X)
abbrev prodP (Z : TopCat.{u}) := ThomFamily.pull p (show C(Z,X) from .const _ x)

variable (A : Set Z) [LocallyCompactSpace A]
abbrev ap := subProj (prodP p x Z) A
abbrev embed (s : A) (y : fibre p x) :
    {z : A × pullTotal p (show C(Z,X) from .const _ x) // z.1.val = (prodP p x Z) z.2} :=
  ⟨(s,⟨(s.val,y.val),y.property.symm⟩),rfl⟩

def prodPair : C(A × (F p x).total,space (ap p x A)) := by
  let a : C(pt.{u},C(A,space (ap p x A))) :=
    .const _ ⟨tip (ap p x A),(coneInclusion _).hom.continuous.comp continuous_inl⟩
  let b : C((I × fibre p x) × A,space (ap p x A)) :=
    ⟨fun z => line (ap p x A) z.1.1 (embed p x A z.2 z.1.2),by
      refine (coneCylinder _).continuous.comp (continuous_fst.fst.prodMk (continuous_inl.comp ?_))
      exact (continuous_snd.prodMk (((continuous_snd.subtype_val).prodMk
        (continuous_fst.snd.subtype_val)).subtype_mk _)).subtype_mk _⟩
  let k := out (atPoint p x) (ContinuousMap.const A (space (ap p x A)).point) a b.curry
    (fun y => ContinuousMap.ext fun s => coneCylinder_zero (plusMap (ap p x A)) (.inl (embed p x A s y)))
    (fun y => ContinuousMap.ext fun s => coneCylinder_one (plusMap (ap p x A)) (.inl (embed p x A s y)))
  exact (show C(space (atPoint p x),C(A,space (ap p x A))) from k.hom).uncurry.comp
    ⟨Prod.swap,continuous_swap⟩

def prodSmash : Smash A ∅ (F p x) (atPt (space (ap p x A))) where
  pair := prodPair p x A
  left _ h := h.elim
  right _ := rfl
  cover := by
    refine gen (ap p x A) (P := fun z => z = (space (ap p x A)).point ∨
      ∃ s y, z = prodPair p x A (s,y)) (.inl rfl) ?_ ?_
    · exact fun s => .inr ⟨s,tip (atPoint p x) PUnit.unit,rfl⟩
    · rintro t ⟨⟨s,⟨⟨z,y⟩,hy⟩⟩,hz⟩
      change s.val = z at hz
      subst z
      exact .inr ⟨s,line (atPoint p x) t ⟨y,hy.symm⟩,rfl⟩
  extend := by
    intro W _ w f _ r
    let a : C(A,W) := ⟨fun s => f (s,tip (atPoint p x) PUnit.unit),
      f.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let k : C(I × pullTotal (prodP p x Z)
        (show C(TopCat.of A,Z) from ⟨Subtype.val,continuous_subtype_val⟩),W) :=
      ⟨fun z => f (z.2.val.1,line (atPoint p x) z.1
        ⟨z.2.val.2.val.2,z.2.val.2.property.symm⟩),
        f.continuous.comp (continuous_snd.subtype_val.fst.prodMk
          ((coneCylinder _).continuous.comp (continuous_fst.prodMk
            (continuous_inl.comp (continuous_snd.subtype_val.snd.subtype_val.snd.subtype_mk _)))))⟩
    let g := out (ap p x A) w a k
      (fun y => congrArg (fun z => f (y.val.1,z)) (coneCylinder_zero (plusMap (atPoint p x))
        (.inl ⟨y.val.2.val.2,y.val.2.property.symm⟩)))
      (fun y => (congrArg (fun z => f (y.val.1,z)) (coneCylinder_one (plusMap (atPoint p x))
        (.inl ⟨y.val.2.val.2,y.val.2.property.symm⟩))).trans (r y.val.1))
    exact ⟨g.hom,rfl,fun s => gen (atPoint p x)
      (P := fun z => g (prodPair p x A (s,z)) = f (s,z)) (r s).symm
      (fun _ => rfl) (fun _ _ => rfl)⟩

lemma prodCone {Z : TopCat.{u}} (A : Set Z) [LocallyCompactSpace A]
    [LocallyCompactSpace (↥(Set.univ : Set Z))] (s : A) (y : (F p x).total) :
    (FibreThomTower.sub (prodP p x Z) (Set.subset_univ A)).map (prodPair p x A (s,y)) =
      prodPair p x Set.univ (⟨s.val,Set.mem_univ _⟩,y) := by
  revert y
  exact gen (atPoint p x) (P := fun y =>
    (FibreThomTower.sub (prodP p x Z) (Set.subset_univ A)).map (prodPair p x A (s,y)) =
      prodPair p x Set.univ (⟨s.val,Set.mem_univ _⟩,y)) rfl (fun _ => rfl) (fun _ _ => rfl)
end

open FibreThomTower
variable {X Y Z : TopCat.{u}}

lemma constantCone (p : C(Y,X)) (x : X) (n : ℕ) :
    ConeEquiv (cone (sub (prodP p x (disk.{u} n)) (Set.subset_univ (rim n)))) (stage (F p x) n) := by
  let e : disk.{u} n ≃ₜ ↥(Set.univ : Set (disk.{u} n)) :=
    ⟨⟨fun z => ⟨z,Set.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
      continuous_id.subtype_mk _,continuous_subtype_val⟩
  let A := rim.{u} n
  let : CompactSpace ↥(Set.univ : Set (disk.{u} n)) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  let M := prodSmash p x (Z := disk.{u} n) A
  let N : Smash (disk.{u} n) ∅ (F p x) (atPt (thomOn (prodP p x (disk.{u} n)) Set.univ)) :=
    (prodSmash p x (Z := disk.{u} n) Set.univ).reparam e (fun _ => Iff.rfl)
  obtain ⟨w⟩ := coneSmash M N (sub (prodP p x (disk.{u} n)) (Set.subset_univ A)) (prodCone p x A)
  exact same w (sphere _ n)

variable {p : C(Y,X)} {q : C(Z,X)} (f : C(Y,Z)) (hf : ∀ z, q (f z) = p z)
abbrev atSet (p : C(Y,X)) (S : Set X) := atPt (thomOn p S)
abbrev preim (p : C(Y,X)) (S : Set X) :=
  {z : S × Y // z.1.val = p z.2}
def restrictMap (S : Set X) : C(preim p S,preim q S) :=
  ⟨fun z => ⟨(z.val.1,f z.val.2),z.property.trans (hf _).symm⟩,
   (continuous_subtype_val.fst.prodMk (f.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩

def thomMap (S : Set X) : Maps (atSet p S) (atSet q S) :=
  ptMap (show Square (subProj p S) (subProj q S) from
    ⟨restrictMap f hf S,.id _,fun _ => rfl⟩).map

lemma thom_square {A B : Set X} (h : A ⊆ B) (z : (atSet p A).total) :
    (sub q h).map ((thomMap f hf A).map z) = (thomMap f hf B).map ((sub p h).map z) := by
  revert z
  refine gen (subProj p A) (P := fun z =>
    (sub q h).map ((thomMap f hf A).map z) = (thomMap f hf B).map ((sub p h).map z))
    rfl (fun _ => rfl) (fun _ _ => rfl)

variable {A B : Set X} (h : A ⊆ B)

def relativeMap : Maps (cone (sub p h)) (cone (sub q h)) :=
  let k : C(I × (atSet p A).total,(cone (sub q h)).total) :=
    ⟨fun z => cyl (sub q h) (z.1,(thomMap f hf A).map z.2),
      (cyl _).continuous.comp (continuous_fst.prodMk
        ((thomMap f hf A).map.continuous.comp continuous_snd))⟩
  fromCone (sub p h) (comp (incl (sub q h)) (thomMap f hf B)) k
    (fun z => (cBot _ ((thomMap f hf A).map z)).trans
      (congrArg (incl (sub q h)).map (thom_square f hf h z)))
    (fun _ => cTop _ _) (fun t _ => cAxis (sub q h) t PUnit.unit) (fun _ _ => rfl)

variable (g : C(Z,Y)) (hg : ∀ z, p (g z) = q z)
    (H : C(I × Y,Y)) (hp : ∀ t z, p (H (t,z)) = p z)

def pathOn (S : Set X) (t : I) (y : preim p S) : preim p S :=
  ⟨(y.val.1,H (t,y.val.2)),y.property.trans (hp _ _).symm⟩

def thomPath (S : Set X) : C(I × (atSet p S).total,(atSet p S).total) := by
  let a : C(S,C(I,space (subProj p S))) :=
    ⟨fun s => .const _ (tip (subProj p S) s),ContinuousMap.continuous_const'.comp
      ((coneInclusion _).hom.continuous.comp continuous_inl)⟩
  let k : C((I × preim p S) × I,space (subProj p S)) :=
    ⟨fun z => line (subProj p S) z.1.1 (pathOn H hp S z.2 z.1.2),by
      refine (coneCylinder _).continuous.comp (continuous_fst.fst.prodMk (continuous_inl.comp ?_))
      exact (continuous_fst.snd.subtype_val.fst.prodMk (H.continuous.comp
        (continuous_snd.prodMk continuous_fst.snd.subtype_val.snd))).subtype_mk _⟩
  let m := out (subProj p S) (ContinuousMap.const I (space (subProj p S)).point) a k.curry
    (fun y => ContinuousMap.ext fun t =>
      coneCylinder_zero (plusMap (subProj p S)) (.inl (pathOn H hp S t y)))
    (fun y => ContinuousMap.ext fun t =>
      coneCylinder_one (plusMap (subProj p S)) (.inl (pathOn H hp S t y)))
  exact (show C(space (subProj p S),C(I,space (subProj p S))) from m.hom).uncurry.comp
    ⟨Prod.swap,continuous_swap⟩

lemma path_square (t : I) (z : (atSet p A).total) :
    (sub p h).map (thomPath H hp A (t,z)) = thomPath H hp B (t,(sub p h).map z) := by
  revert z
  exact gen (subProj p A) (P := fun z =>
    (sub p h).map (thomPath H hp A (t,z)) = thomPath H hp B (t,(sub p h).map z))
      rfl (fun _ => rfl) (fun _ _ => rfl)

lemma path_start (h₀ : ∀ y, H (0,y) = g (f y)) (S : Set X) (z : (atSet p S).total) :
    thomPath H hp S (0,z) = (thomMap g hg S).map ((thomMap f hf S).map z) := by
  revert z
  refine gen (subProj p S) (P := fun z =>
    thomPath H hp S (0,z) = (thomMap g hg S).map ((thomMap f hf S).map z))
      rfl (fun _ => rfl) ?_
  intro t y
  have e : pathOn H hp S 0 y = restrictMap g hg S (restrictMap f hf S y) :=
    Subtype.ext (Prod.ext rfl (h₀ y.val.2))
  exact congrArg (line (subProj p S) t) e

lemma path_end (h₁ : ∀ y, H (1,y) = y) (S : Set X) (z : (atSet p S).total) :
    thomPath H hp S (1,z) = z := by
  revert z
  refine gen (subProj p S) (P := fun z => thomPath H hp S (1,z) = z)
    rfl (fun _ => rfl) ?_
  intro t y
  have e : pathOn H hp S 1 y = y := Subtype.ext (Prod.ext rfl (h₁ y.val.2))
  exact congrArg (line (subProj p S) t) e

lemma relativeInverse
    (k : (g.comp f).HomotopicWith (.id _) (fun w => ∀ z, p (w z) = p z)) :
    Track (comp (relativeMap g hg h) (relativeMap f hf h)) (ident (cone (sub p h))) := by
  obtain ⟨L⟩ := k
  let K := L.toHomotopy.toContinuousMap
  have u : ∀ t z, p (K (t,z)) = p z := L.prop
  let v := sub p h
  let i := (incl v).map.comp (thomPath K u B)
  let j : C(I × I × (atSet p A).total,(cone v).total) :=
    ⟨fun z => cyl v (z.2.1,thomPath K u A (z.1,z.2.2)),(cyl v).continuous.comp
      (continuous_snd.fst.prodMk ((thomPath K u A).continuous.comp
        (continuous_fst.prodMk continuous_snd.snd)))⟩
  let W := descend (r := FibreCone.Rel v) (sumMap i j) (by
    intro t _ _ e
    cases e with
    | bottom z =>
      exact (cBot v (thomPath K u A (t,z))).trans
        (congrArg (incl v).map (path_square h K u t z))
    | top z => exact cTop v (thomPath K u A (t,z))
    | axis s x => exact cAxis v s x)
  have a := path_start f hf g hg K u L.map_zero_left
  have b := path_end K u L.map_one_left
  refine ⟨W,?_,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ e => e.elim⟩
  · refine cone_ind v (p := fun z => W (0,z) = (relativeMap g hg h).map ((relativeMap f hf h).map z))
      (fun z => congrArg (incl v).map (a B z)) (fun s z => congrArg (fun y => cyl v (s,y)) (a A z))
  · refine cone_ind v (p := fun z => W (1,z) = z)
      (fun z => congrArg (incl v).map (b B z)) (fun s z => congrArg (fun y => cyl v (s,y)) (b A z))

lemma relativeTransport {U V W : TopCat.{u}} (r : C(U,V)) (hr : Fibration r)
    (a b : C(W,V)) (K : a.Homotopy b) {S T : Set W} (h : S ⊆ T) :
    ConeEquiv (cone (sub (ThomFamily.pull r a) h)) (cone (sub (ThomFamily.pull r b) h)) := by
  obtain ⟨i,j,hi,hj,_,u,v⟩ := FibreSectionModel.transport r hr (Y := W) K
  have e (z) : ThomFamily.pull r b (i.total z) = ThomFamily.pull r a z := by
    rw [i.comm,hi]; rfl
  have d (z) : ThomFamily.pull r a (j.total z) = ThomFamily.pull r b z := by
    rw [j.comm,hj]; rfl
  exact ⟨relativeMap i.total e h,relativeMap j.total d h,
    relativeInverse i.total e h j.total d u,relativeInverse j.total d h i.total e v⟩

theorem diskThomSpace [CWStructure X] (p : C(Y,X)) (hp : Fibration p) (n : ℕ) (c : CellAt X n) :
    ConeEquiv (cone (sub (ThomFamily.pull p (chart n c)) (Set.subset_univ (rim n))))
      (stage (F p (point n c)) n) := by
  let : ContractibleSpace ↥(Disk n) := Metric.contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (disk.{u} n) :=
    (Homeomorph.ulift : ULift.{u} ↥(Disk n) ≃ₜ ↥(Disk n)).contractibleSpace
  obtain ⟨x,hx⟩ := id_nullhomotopic (disk.{u} n)
  have hy : (ContinuousMap.const (disk.{u} n) x).Homotopic
      (.const _ (ULift.up (LocalSpec.centre n))) :=
    ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _)
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl (chart n c)).comp (hx.trans hy)
  exact chain (relativeTransport p hp (chart n c) (constantChart n c) H
    (Set.subset_univ (rim n))) (constantCone p (point n c) n)

lemma stages {V : TopCat.{u}} (U : Sectioned V) (a b : ℕ) :
    stage (stage U a) b = stage U (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Sectioned.suspend ih

open SectionDegree
lemma stabilize (O : Operations.{u}) (L : Cancellation O) (D E : Pointed.{u}) (a b c d : ℕ)
    (h : a+d = c+b) :
    Nonempty (ab O (stage D a) (stage E b) ≃+ ab O (stage D c) (stage E d)) := by
  have aux (i j t : ℕ) : Nonempty (ab O (stage D (i+t)) (stage E (j+t)) ≃+
      ab O (stage D i) (stage E j)) := by
    induction t with
    | zero => exact ⟨AddEquiv.refl _⟩
    | succ t ih =>
      let e : ab O (stage D (i+t)).suspend (stage E (j+t)).suspend ≃+
          ab O (stage D (i+t)) (stage E (j+t)) := L.drop _ _ ∅
      exact ⟨e.trans ih.some⟩
  have e := (aux a b c).some
  rw [Nat.add_comm a c, show b+c = d+a by omega] at e
  exact ⟨e.symm.trans (aux c d a).some⟩

theorem diskThomShift [CWStructure X] (O : Operations.{u}) (L : Cancellation O)
    (p : C(Y,X)) (hp : Fibration p) (l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n) :
    Nonempty (diskCh O p l b n c ≃+ thomAt O p l b (point n c)) := by
  let i := FibreThomTower.pos l (-↑n-b)
  let j := FibreThomTower.neg l (-↑n-b)
  let v := sub (ThomFamily.pull p (chart n c)) (Set.subset_univ (rim n))
  have e := chain (coneStage O v j) ((diskThomSpace p hp n c).shift O j)
  rw [stages] at e
  have t := stabilize O L (atPt unitParam) (F p (point n c)) i (n+j)
    (b+l).toNat (-(b+l)).toNat (by unfold i j FibreThomTower.pos FibreThomTower.neg; omega)
  exact ⟨(e.targetIso O (src i)).some.trans t.some⟩
end
end IndexGeometry.TOP08.CellPages.DiskModel
namespace IndexGeometry.TOP08.CellPages.DiskModel
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open ThomFamily FibreEvaluationSpec SectionModel FibreSectionModel.Layer
open scoped unitInterval
noncomputable section
universe u
variable {X Y Z : TopCat.{u}} {U V : Sectioned X} {D E : Pointed.{u}}

def product (X : TopCat.{u}) (D : Pointed.{u}) : Sectioned X where
  total := TopCat.of (X × D.total)
  proj := ⟨Prod.fst,continuous_fst⟩
  sec := ⟨fun x => (x,base D),continuous_id.prodMk continuous_const⟩
  law _ := rfl

theorem unitTensor (U : Sectioned X) : ConeEquiv (tensor U unitParam) U := by
  let k : C(unitParam.{u} × U.total,U.total) :=
    ⟨fun z => z.1.elim (fun _ => z.2) (fun _ => U.sec (U.proj z.2)),
     ((continuous_sumElim.mpr ⟨continuous_snd,U.sec.continuous.comp
       (U.proj.continuous.comp continuous_snd)⟩).comp
       Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨_|_,_⟩ <;> rfl)⟩
  let f : Maps (tensor U unitParam) U := by
    refine ⟨⟨Quot.lift (Sum.elim U.sec k) ?_,continuous_quot_lift _
      (continuous_sumElim.mpr ⟨U.sec.continuous,k.continuous⟩)⟩,?_,fun _ => rfl,fun _ h => h.elim⟩
    · intro _ _ e
      cases e with
      | base z => rfl
      | sec w x =>
        cases w with
        | inl => rfl
        | inr => exact congrArg U.sec (U.law x)
    · intro z
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨(_|_),z⟩
        · exact U.law x
        · rfl
        · exact U.law _
  let i : Maps U (tensor U unitParam) :=
    ⟨⟨fun z => pair U unitParam (.inl PUnit.unit,z),
      (pair U unitParam).continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ => rfl,fun x => tensorSec _ _ _ x,fun _ h => h.elim⟩
  refine strict f i ?_ (fun _ => rfl)
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨(_|_),z⟩
    · exact i.based x
    · rfl
    · exact (i.based _).trans (tensorBase unitParam U z).symm

lemma productPaths (X : TopCat.{u}) (D : Pointed.{u}) :
    ConeEquiv (paths (product X D)) (product X D) := by
  let U := product X D
  let snd : C(U.total,D.total) := ⟨Prod.snd,continuous_snd⟩
  let f : Maps (paths U) U :=
    ⟨⟨fun z => (z.val.2 1,z.val.1.2),
      ((continuous_eval_const _).comp continuous_subtype_val.snd).prodMk
        (snd.continuous.comp continuous_subtype_val.fst)⟩,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩
  let k : C((I × (paths U).total) × I,X) :=
    ⟨fun z => z.1.2.val.2 (max (unitInterval.symm z.1.1) z.2),by fun_prop⟩
  let L : C(I × (paths U).total,(paths U).total) :=
    ⟨fun z => ⟨((k (z,0),z.2.val.1.2),k.curry z),rfl⟩,
      (((k.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        (snd.continuous.comp continuous_snd.subtype_val.fst)).prodMk k.curry.continuous).subtype_mk _⟩
  refine ⟨f,unitMap U,⟨L,?_,?_,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩,
    ⟨⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ h => h.elim⟩⟩
  · intro z
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (ContinuousMap.ext fun t => ?_))
    · change z.val.2 (max (unitInterval.symm 0) 0) = z.val.2 1
      simp
    · change z.val.2 (max (unitInterval.symm 0) t) = z.val.2 1
      simp
  · intro z
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (ContinuousMap.ext fun t => ?_))
    · change z.val.2 (max (unitInterval.symm 1) 0) = z.val.1.1
      simp only [unitInterval.symm_one,max_self]; exact z.property.symm
    · change z.val.2 (max (unitInterval.symm 1) t) = z.val.2 t
      simp
  · intro t z
    change z.val.2 (max (unitInterval.symm t) 1) = z.val.2 1
    simp

lemma productCone (p : C(Y,X)) (x : X) (Z : TopCat.{u}) [LocallyCompactSpace Z] :
    ConeEquiv (fibreCone (prodP p x Z)) (product Z (F p x)) := by
  let r := prodP p x Z
  let W := fibreCone r
  let a : C(pt.{u},C(Z,W.total)) := .const _ (centre r)
  let k : C((I × fibre p x) × Z,W.total) :=
    ⟨fun z => radius r (z.1.1,⟨(z.2,z.1.2.val),z.1.2.property.symm⟩),
      (radius r).continuous.comp (continuous_fst.fst.prodMk
        ((continuous_snd.prodMk continuous_fst.snd.subtype_val).subtype_mk _))⟩
  let b := out (atPoint p x) W.sec a k.curry
    (fun y => ContinuousMap.ext fun z => radiusZero r ⟨(z,y.val),y.property.symm⟩)
    (fun y => ContinuousMap.ext fun z => radiusOne r ⟨(z,y.val),y.property.symm⟩)
  let j := (show C(space (atPoint p x),C(Z,W.total)) from b.hom).uncurry.comp
    (⟨Prod.swap,continuous_swap⟩ : C(Z × space (atPoint p x),space (atPoint p x) × Z))
  let g : Maps (product Z (F p x)) W := by
    refine ⟨j,?_,fun _ => rfl,fun _ h => h.elim⟩
    rintro ⟨z,y⟩
    exact gen (atPoint p x) (P := fun y => W.proj (j (z,y)) = z) rfl
      (fun _ => rfl) (fun _ _ => rfl) y
  let c : C(Z ⊕ Z,space (atPoint p x)) :=
    ⟨Sum.elim (fun _ => tip (atPoint p x) PUnit.unit) (fun _ => (space (atPoint p x)).point),
      continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩⟩
  let d : C(I × pullTotal p (show C(Z,X) from .const _ x),space (atPoint p x)) :=
    ⟨fun z => line (atPoint p x) z.1 ⟨z.2.val.2,z.2.property.symm⟩,
      (coneCylinder _).continuous.comp (continuous_fst.prodMk
        (continuous_inl.comp (continuous_snd.subtype_val.snd.subtype_mk _)))⟩
  let v : C(W.total,space (atPoint p x)) :=
    ⟨Quot.lift (Sum.elim c d) (by
      intro _ _ e
      cases e with
      | bottom y => exact coneCylinder_zero (plusMap (atPoint p x)) (.inl ⟨y.val.2,y.property.symm⟩)
      | top y => exact coneCylinder_one (plusMap (atPoint p x)) (.inl ⟨y.val.2,y.property.symm⟩)),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨c.continuous,d.continuous⟩)⟩
  let f : Maps W (product Z (F p x)) :=
    ⟨⟨fun z => (W.proj z,v z),W.proj.continuous.prodMk v.continuous⟩,
      fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩
  refine strict f g ?_ ?_
  · intro z
    induction z using Quot.ind with
    | _ w =>
      rcases w with (z|z)|⟨t,y⟩ <;> rfl
  · rintro ⟨z,y⟩
    exact gen (atPoint p x) (P := fun y => f.map (g.map (z,y)) = (z,y))
      rfl (fun _ => rfl) (fun _ _ => rfl) y

structure Triv (V : Sectioned X) (E : Pointed.{u}) where
  read : C(V.total,E.total)
  write : C(X × E.total,V.total)
  sec : ∀ x, read (V.sec x) = base E
  proj : ∀ x z, V.proj (write (x,z)) = x
  rw' : ∀ x z, read (write (x,z)) = z
  wr : ∀ z, write (V.proj z,read z) = z

def trivial (X : TopCat.{u}) (E : Pointed.{u}) : Triv (product X E) E where
  read := ⟨Prod.snd,continuous_snd⟩
  write := .id _
  sec _ := rfl
  proj _ _ := rfl
  rw' _ _ := rfl
  wr _ := rfl

lemma Triv.axis (T : Triv V E) (x : X) : T.write (x,base E) = V.sec x := by
  simpa only [V.law,T.sec] using T.wr (V.sec x)

lemma Triv.equiv (T : Triv V E) : ConeEquiv V (product X E) := by
  let f : Maps V (product X E) :=
    ⟨⟨fun z => (V.proj z,T.read z), V.proj.continuous.prodMk T.read.continuous⟩,
      fun _ => rfl,fun x => Prod.ext (V.law x) (T.sec x),fun _ h => h.elim⟩
  let g : Maps (product X E) V :=
    ⟨T.write,fun z => T.proj z.1 z.2,T.axis,fun _ h => h.elim⟩
  exact strict f g T.wr (fun z => Prod.ext (T.proj z.1 z.2) (T.rw' z.1 z.2))

def Triv.up [LocallyCompactSpace X] (T : Triv V E) : Triv V.suspend E.suspend := by
  let a : C(I × V.total,E.suspend.total) :=
    ⟨fun z => lat E z.1 (T.read z.2),E.latitude.continuous.comp
      (continuous_fst.prodMk (T.read.continuous.comp continuous_snd))⟩
  let r : C(V.suspend.total,E.suspend.total) :=
    ⟨Quot.lift (Sum.elim (fun _ => base E.suspend) a) (by
      intro _ _ h
      cases h with
      | left z => exact l0 (T.read z)
      | right z => exact l1 (T.read z)
      | axis t x => exact (congrArg (lat E t) (T.sec x)).trans (la _ _)),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,a.continuous⟩)⟩
  let b : C((I × E.total) × X,V.suspend.total) :=
    ⟨fun z => lat V z.1.1 (T.write (z.2,z.1.2)),V.latitude.continuous.comp
      (continuous_fst.fst.prodMk (T.write.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))⟩
  let k : C(E.suspend.total,C(X,V.suspend.total)) :=
    ⟨Quot.lift (Sum.elim (fun _ => V.suspend.sec) b.curry) (by
      intro _ _ h
      cases h with
      | left z => exact ContinuousMap.ext fun x =>
          (l0 (T.write (x,z))).trans (congrArg V.suspend.sec (T.proj x z))
      | right z => exact ContinuousMap.ext fun x =>
          (l1 (T.write (x,z))).trans (congrArg V.suspend.sec (T.proj x z))
      | axis t y => exact ContinuousMap.ext fun x =>
          (congrArg (lat V t) (T.axis x)).trans (la _ _)),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,b.curry.continuous⟩)⟩
  let w := k.uncurry.comp (⟨Prod.swap,continuous_swap⟩ : C(X × E.suspend.total,E.suspend.total × X))
  refine ⟨r,w,fun _ => rfl,fun x => ?_,fun x => ?_,?_⟩
  · apply lat_ind
    · exact fun _ => V.suspend.law x
    · exact fun _ z => T.proj x z
  · apply lat_ind
    · exact fun _ => rfl
    · exact fun t z => congrArg (lat E t) (T.rw' x z)
  · apply lat_ind
    · intro x
      change V.suspend.sec (V.suspend.proj (V.suspend.sec x)) = _
      rw [V.suspend.law]
    · exact fun t z => congrArg (lat V t) (T.wr z)

def Triv.iterate [LocallyCompactSpace X] (T : Triv V E) :
    ∀ m, Triv (stage V m) (stage E m)
  | 0 => T
  | m+1 => (T.iterate m).up

structure Reduced (U : Sectioned X) (D : Pointed.{u}) where
  π : C(U.total,D.total)
  sec : ∀ x, π (U.sec x) = base D
  cover : ∀ z, z = base D ∨ ∃ y, z = π y
  extend : ∀ {W : Type u} [TopologicalSpace W] (b : W) (f : C(U.total,W)),
    (∀ x, f (U.sec x) = b) → ∃ g : C(D.total,W), g (base D) = b ∧ ∀ y, g (π y) = f y

lemma Reduced.family (M : Reduced U D) {W : Type u} [TopologicalSpace W]
    (b : W) (f : C(I × U.total,W)) (l : ∀ t x, f (t,U.sec x) = b) :
    ∃ g : C(I × D.total,W), (∀ t, g (t,base D) = b) ∧
      ∀ t y, g (t,M.π y) = f (t,y) := by
  let k := (f.comp (⟨Prod.swap,continuous_swap⟩ : C(U.total × I,I × U.total))).curry
  obtain ⟨g,hb,hg⟩ := M.extend (ContinuousMap.const I b) k
    (fun x => ContinuousMap.ext fun t => l t x)
  exact ⟨g.uncurry.comp ⟨Prod.swap,continuous_swap⟩,
    fun t => DFunLike.congr_fun hb t, fun t y => DFunLike.congr_fun (hg y) t⟩

def Reduced.up (M : Reduced U D) : Reduced U.suspend D.suspend := by
  let k : C(I × U.total,D.suspend.total) :=
    ⟨fun z => lat D z.1 (M.π z.2),D.latitude.continuous.comp
      (continuous_fst.prodMk (M.π.continuous.comp continuous_snd))⟩
  let p : C(U.suspend.total,D.suspend.total) :=
    ⟨Quot.lift (Sum.elim (fun _ => base D.suspend) k) (by
      intro _ _ h
      cases h with
      | left z => exact l0 (M.π z)
      | right z => exact l1 (M.π z)
      | axis t x => exact (congrArg (lat D t) (M.sec x)).trans (la _ _)),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨continuous_const,k.continuous⟩)⟩
  refine ⟨p,fun _ => rfl,?_,?_⟩
  · apply lat_ind
    · exact fun _ => .inl rfl
    · intro t y
      rcases M.cover y with rfl|⟨z,rfl⟩
      · exact .inl (la _ _)
      · exact .inr ⟨lat U t z,rfl⟩
  · intro W _ b f h
    obtain ⟨g,hg,he⟩ := M.family b (f.comp U.latitude)
      (fun t x => (congrArg f (la (D := U) t x)).trans (h x))
    have z₀ (y) : g (0,y) = b := by
      rcases M.cover y with rfl|⟨z,rfl⟩
      · exact hg _
      · exact (he 0 z).trans ((congrArg f (l0 z)).trans (h _))
    have z₁ (y) : g (1,y) = b := by
      rcases M.cover y with rfl|⟨z,rfl⟩
      · exact hg _
      · exact (he 1 z).trans ((congrArg f (l1 z)).trans (h _))
    let w : C(D.suspend.total,W) :=
      ⟨Quot.lift (Sum.elim (fun _ => b) g) (by
        intro _ _ e
        cases e with
        | left z => exact z₀ z
        | right z => exact z₁ z
        | axis t x => exact hg t),continuous_quot_lift _
          (continuous_sumElim.mpr ⟨continuous_const,g.continuous⟩)⟩
    exact ⟨w,rfl,lat_ind U (fun x => (h x).symm) he⟩

def Reduced.iterate (M : Reduced U D) : ∀ m, Reduced (stage U m) (stage D m)
  | 0 => M
  | m+1 => (M.iterate m).up

open Relative
theorem reduceDisk (n : ℕ) (D : Pointed.{u}) :
    Nonempty (Reduced (obj (product (disk.{u} n) D) (rim n)) (stage D n)) := by
  let U := product (disk.{u} n) D
  let A := rim.{u} n
  let M := sphere D n
  let a : C(U.total,(stage D n).total) :=
    ⟨fun z => M.pair (inner z.1,z.2),M.pair.continuous.comp
      (((glue n).continuous.comp (continuous_inl.comp continuous_fst)).prodMk continuous_snd)⟩
  let b : C(I × part U A,(stage D n).total) :=
    ⟨fun z => M.pair (outer z.1 ⟨z.2.val.1,z.2.property⟩,z.2.val.2),by
      let r : C(part U A,A) := ⟨fun z => ⟨U.proj z.val,z.property⟩,
        (U.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let w : C(U.total,D.total) := ⟨Prod.snd,continuous_snd⟩
      exact M.pair.continuous.comp
        (((glue n).continuous.comp (continuous_inr.comp
          (continuous_fst.prodMk (r.continuous.comp continuous_snd)))).prodMk
          (w.continuous.comp continuous_snd.subtype_val))⟩
  let p : C((obj U A).total,(stage D n).total) :=
    ⟨Quot.lift (Sum.elim a b) (by
      intro _ _ h
      cases h with
      | bottom z =>
        let x : A := ⟨z.val.1,z.property⟩
        have e : outer 0 x = inner x.val := by
          apply vec_inj
          change ((1+((0:I):ℝ))/2) • vec x.val = (1/2:ℝ) • vec x.val
          simp
        exact congrArg (fun t => M.pair (t,z.val.2)) e
      | top z =>
        let x : A := ⟨z.val.1,z.property⟩
        exact (M.left (outer 1 x) ((rim_iff _ _).mpr
          ((outer_norm 1 x).trans (by norm_num))) z.val.2).trans (M.right (inner x.val)).symm
      | axis t x => exact (M.right (outer t x)).trans (M.right (inner x.val)).symm),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨a.continuous,b.continuous⟩)⟩
  let inc : C(A × D.total,part U A) :=
    ⟨fun z => ⟨(z.1.val,z.2),z.1.property⟩,
      (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _⟩
  refine ⟨⟨p,fun x => M.right (inner x),?_,?_⟩⟩
  · intro z
    rcases M.cover z with rfl|⟨s,y,rfl⟩
    · exact .inl rfl
    obtain ⟨x,rfl⟩ := glue_onto n s
    rcases x with x|⟨t,x⟩
    · exact .inr ⟨ii U A (x,y),rfl⟩
    · exact .inr ⟨cc U A t (inc (x,y)),rfl⟩
  · intro W _ w f h
    let i : C(disk.{u} n × D.total,W) := f.comp (includeBase U A).map
    let j : C(I × A × D.total,W) :=
      ⟨fun z => f (cc U A z.1 (inc z.2)),f.continuous.comp
        ((cylinder U A).continuous.comp (continuous_fst.prodMk (inc.continuous.comp continuous_snd)))⟩
    obtain ⟨g,hi,ho⟩ := join i j (fun x y => congrArg f (cc0 U A (inc (x,y))))
    have l (s) (hs : s ∈ A) (z) : g (s,z) = w := by
      let x : A := ⟨s,hs⟩
      have e : outer 1 x = s := by
        apply vec_inj
        change ((1+((1:I):ℝ))/2) • vec s = vec s
        norm_num
      exact (congrArg (fun t => g (t,z)) e.symm).trans
        ((ho 1 x z).trans ((congrArg f (cc1 U A (inc (x,z)))).trans (h s)))
    have r (s) : g (s,base D) = w := by
      obtain ⟨x,rfl⟩ := glue_onto n s
      rcases x with x|⟨t,x⟩
      · exact (hi x _).trans (h x)
      · exact (ho t x _).trans ((congrArg f (cca U A t x)).trans (h x.val))
    obtain ⟨out,hw,eq⟩ := M.extend w g l r
    refine ⟨out,hw,?_⟩
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨x,y⟩|⟨t,⟨⟨x,y⟩,hx⟩⟩
      · exact (eq _ _).trans (hi x y)
      · exact (eq _ _).trans (ho t ⟨x,hx⟩ y)

namespace Adj
variable (M : Reduced U D) (T : Triv V E)
def lift (f : Maps D E) : Maps U V where
  map := ⟨fun z => T.write (U.proj z,f.map (M.π z)),T.write.continuous.comp
    (U.proj.continuous.prodMk (f.map.continuous.comp M.π.continuous))⟩
  «over» _ := T.proj _ _
  based x := by
    change T.write (U.proj (U.sec x),f.map (M.π (U.sec x))) = _
    rw [U.law,M.sec,show f.map (base D) = base E from f.based _,T.axis]
  vanishes _ h := h.elim

lemma formula (f : Maps D E) (z) :
    T.read ((lift M T f).map z) = f.map (M.π z) := T.rw' _ _

lemma read_inj (f g : Maps U V) (z) (h : T.read (f.map z) = T.read (g.map z)) :
    f.map z = g.map z := by
  have a := T.wr (f.map z)
  rw [h,f.over,← g.over,T.wr] at a
  exact a.symm

def hom : Maps D E ≃ Maps U V := by
  refine Equiv.ofBijective (lift M T) ⟨?_,?_⟩
  · intro f g h
    apply FibreStableCone.extMap
    intro z
    rcases M.cover z with rfl|⟨y,rfl⟩
    · exact (f.based _).trans (g.based _).symm
    · rw [← formula M T,← formula M T,h]
  · intro g
    obtain ⟨a,ha,e⟩ := M.extend (base E) (T.read.comp g.map)
      (fun x => (congrArg T.read (g.based x)).trans (T.sec x))
    let f : Maps D E := ⟨a,fun _ => rfl,fun _ => ha,fun _ h => h.elim⟩
    refine ⟨f,FibreStableCone.extMap fun z => read_inj T _ _ _ ?_⟩
    rw [formula]
    exact e z

lemma forward {f g : Maps D E} (h : Track f g) :
    Track (hom M T f) (hom M T g) := by
  obtain ⟨H,a,b,c,d,_⟩ := h
  let K : C(I × U.total,V.total) :=
    ⟨fun z => T.write (U.proj z.2,H (z.1,M.π z.2)),T.write.continuous.comp
      ((U.proj.continuous.comp continuous_snd).prodMk (H.continuous.comp
        (continuous_fst.prodMk (M.π.continuous.comp continuous_snd))))⟩
  refine ⟨K,fun z => congrArg (fun y => T.write (U.proj z,y)) (a (M.π z)),
    fun z => congrArg (fun y => T.write (U.proj z,y)) (b (M.π z)),
    fun _ _ => T.proj _ _,?_,fun _ _ h => h.elim⟩
  intro t x
  change T.write (U.proj (U.sec x),H (t,M.π (U.sec x))) = _
  rw [U.law,M.sec,show H (t,base D) = base E from d t _,T.axis]

lemma backward {f g : Maps D E} (h : Track (hom M T f) (hom M T g)) :
    Track f g := by
  obtain ⟨H,a,b,c,d,_⟩ := h
  obtain ⟨K,hk,e⟩ := M.family (base E) (T.read.comp H)
    (fun t x => (congrArg T.read (d t x)).trans (T.sec x))
  refine ⟨K,?_,?_,fun _ _ => rfl,fun _ _ => hk _,fun _ _ h => h.elim⟩
  · intro z
    rcases M.cover z with rfl|⟨y,rfl⟩
    · exact (hk 0).trans (f.based _).symm
    · exact (e 0 y).trans ((congrArg T.read (a y)).trans (formula M T f y))
  · intro z
    rcases M.cover z with rfl|⟨y,rfl⟩
    · exact (hk 1).trans (g.based _).symm
    · exact (e 1 y).trans ((congrArg T.read (b y)).trans (formula M T g y))

variable [LocallyCompactSpace X]
lemma raise {f : Maps D E} {g : Maps D.suspend E.suspend} (h : Raises f g) :
    Raises (hom M T f) (hom M.up T.up g) := by
  intro t z
  exact congrArg (fun y => T.up.write (U.proj z,y)) (h t (M.π z))

lemma unraise {f : Maps D E} {g : Maps D.suspend E.suspend}
    (h : Raises (hom M T f) (hom M.up T.up g)) : Raises f g := by
  intro t z
  rcases M.cover z with rfl|⟨y,rfl⟩
  · exact (congrArg g.map (la (D := D) t _)).trans ((g.based _).trans
      ((congrArg (lat E t) (f.based _)).trans (la _ _)).symm)
  · have e := congrArg T.up.read (h t y)
    exact (formula M.up T.up g (lat U t y)).symm.trans
      (e.trans (congrArg (lat E t) (formula M T f y)))

def toStable : Stable D E ∅ → Stable U V ∅ :=
  Quot.lift (fun z : Rep D E ∅ =>
    cls (D := U) (E := V) z.1 (hom (M.iterate z.1) (T.iterate z.1) z.2)) (by
    intro _ _ h
    cases h with
    | track e => exact Quot.sound (.track (forward _ _ e))
    | raise e => exact Quot.sound (.raise (raise _ _ e)))

def fromStable : Stable U V ∅ → Stable D E ∅ :=
  Quot.lift (fun z : Rep U V ∅ =>
    cls (D := D) (E := E) z.1 ((hom (M.iterate z.1) (T.iterate z.1)).symm z.2)) (by
    intro _ _ h
    cases h with
    | @track m f g e =>
      apply Quot.sound
      apply Move.track
      apply backward (M.iterate m) (T.iterate m)
      simpa only [Equiv.apply_symm_apply] using e
    | @raise m f g e =>
      apply Quot.sound
      apply Move.raise
      apply unraise (M.iterate m) (T.iterate m)
      change Raises (hom (M.iterate m) (T.iterate m)
        ((hom (M.iterate m) (T.iterate m)).symm f))
        (hom (M.iterate (m+1)) (T.iterate (m+1))
          ((hom (M.iterate (m+1)) (T.iterate (m+1))).symm g))
      simp only [Equiv.apply_symm_apply]
      exact fun t z => (congrArg (fun w : Maps (stage U (m+1)) (stage V (m+1)) => w.map ((stage U m).latitude (t,z))) ((hom (M.iterate (m+1)) (T.iterate (m+1))).apply_symm_apply g)).trans (e t z))

omit [LocallyCompactSpace X] in
lemma late {A B : Sectioned X} (m : ℕ) (f : Maps (stage A m) (stage B m)) (n : ℕ) (h : m ≤ n) :
    ∃ g : Maps (stage A n) (stage B n), cls (D := A) (E := B) m f = cls (D := A) (E := B) n g := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨f,rfl⟩
  | succ n _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨FibreStableCone.up g,hg.trans (Quot.sound (Move.raise (FibreStableCone.up_lat g)))⟩

def additive (O : Operations.{u}) : SectionDegree.ab O D E ≃+ SectionDegree.ab O U V := by
  refine ⟨⟨toStable M T,fromStable M T,?_,?_⟩,?_⟩
  · intro x
    induction x using Quot.ind with
    | _ z =>
      obtain ⟨n,f⟩ := z
      exact congrArg (cls (D := D) (E := E) n)
        ((hom (M.iterate n) (T.iterate n)).symm_apply_apply f)
  · intro x
    induction x using Quot.ind with
    | _ z =>
      obtain ⟨n,f⟩ := z
      exact congrArg (cls (D := U) (E := V) n)
        ((hom (M.iterate n) (T.iterate n)).apply_symm_apply f)
  · intro x y
    change Stable D E ∅ at x y
    induction x using Quot.ind with
    | _ z =>
      induction y using Quot.ind with
      | _ w =>
        obtain ⟨i,f⟩ := z
        obtain ⟨j,g⟩ := w
        let n := i+j
        obtain ⟨a,ha⟩ := late (A := D) (B := E) i f (n+2) (by unfold n; omega)
        obtain ⟨b,hb⟩ := late (A := D) (B := E) j g (n+2) (by unfold n; omega)
        let := O.group D E ∅
        let := O.group U V ∅
        change toStable M T (cls (D := D) (E := E) i f + cls (D := D) (E := E) j g) =
          toStable M T (cls (D := D) (E := E) i f) + toStable M T (cls (D := D) (E := E) j g)
        rw [ha,hb]
        let H := hom (M.iterate (n+2)) (T.iterate (n+2))
        obtain ⟨c,hc,ec⟩ := (O.law D E ∅).2 n a b
        obtain ⟨d,hd,ed⟩ := (O.law U V ∅).2 n (H a) (H b)
        refine (congrArg (toStable M T) hc).trans (Eq.trans ?_ hd.symm)
        apply congrArg (cls (D := U) (E := V) (n+2))
        change H c = d
        apply FibreStableCone.extLat
        intro t z
        refine Eq.trans ?_ (ed t z).symm
        let y := (M.iterate (n+1)).π z
        let F := fun w => (T.iterate (n+2)).write ((stage U (n+1)).proj z,w)
        change F (c.map ((stage D (n+1)).latitude (t,y))) = _
        refine (congrArg F (ec t y)).trans ?_
        split <;> rfl
end Adj

open SectionDegree
theorem productSection [CWStructure X] (O : Operations.{u}) (P : Precomposition O)
    (p : C(Y,X)) (q : C(Z,X)) (hp : Fibration p) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n) :
    Nonempty (diskCo O p q k l b n c ≃+
      degree O (obj (product (disk.{u} n) (stage (F p (point n c)) l)) (rim n))
        (product (disk.{u} n) (stage (F q (point n c)) k)) (n-b)) := by
  let W := disk.{u} n
  let x := point n c
  let S := F p x
  let T := F q x
  have h := chain (unitTensor (fibreCone (prodP p x W))) (productCone p x W)
  have j := chain (productCone q x W).paths (productPaths W T)
  have d := ((chain (h.shift O l) ((trivial W S).iterate l).equiv).relative (rim n)).shift O
    (-(↑n-b)).toNat
  have t := (chain (j.shift O k) ((trivial W T).iterate k).equiv).shift O (↑n-b).toNat
  obtain ⟨e⟩ := diskSectionReduction O P p q hp hq k l b n c
  exact ⟨e.trans ((d.sourceIso O P _).some.trans (t.targetIso O _).some)⟩

lemma shiftProduct (O : Operations.{u}) (L : Cancellation O)
    (D E : Pointed.{u}) (k l : ℕ) (b : ℤ) (n : ℕ) :
    Nonempty (degree O (obj (product (disk.{u} n) (stage D l)) (rim n))
        (product (disk.{u} n) (stage E k)) (n-b) ≃+
      ab O (stage D (l+b.toNat)) (stage E (k+(-b).toNat))) := by
  obtain ⟨R⟩ := reduceDisk n (stage D l)
  let T := trivial (disk.{u} n) (stage E k)
  have d := Adj.additive (R.iterate (-(↑n-b)).toNat) (T.iterate (↑n-b).toNat) O
  refine ⟨d.symm.trans ?_⟩
  rw [stages,stages,stages]
  exact (stabilize O L D E _ _ _ _ (by omega)).some

theorem diskSectionShift [CWStructure X] (O : Operations.{u}) (P : Precomposition O)
    (L : Cancellation O) (p : C(Y,X)) (q : C(Z,X)) (hp : Fibration p) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n) :
    Nonempty (diskCo O p q k l b n c ≃+ mapsAt O p q k l b (point n c)) := by
  obtain ⟨a⟩ := productSection O P p q hp hq k l b n c
  exact ⟨a.trans (shiftProduct O L _ _ k l b n).some⟩
end
end IndexGeometry.TOP08.CellPages.DiskModel
