import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesStableInvariance
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CartesianDiagramFibers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Topology Set
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesStableInvariance
open KTheoryFoundations.Homotopy KTheoryFoundations.Topology
open P202.Cellular
open private weakEquivalence_comp weakEquivalence_cancel_left weakEquivalence_homeomorph
  weakEquivalence_of_homotopyEquiv diskCenter diskContract fiberAt fiberAt_weakEquivalence
  pullbackBase pullbackPoint pullbackPath pathPullbackFamily extendPathFamily
  strictFiberRestrictHomeomorph
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Weak := @KTheoryFoundations.TopologyModelSpec.IsWeakEquivalence
abbrev WC (X : Type) [TopologicalSpace X] := Weak (ContinuousMap.const X ())

lemma cancel (f : C(X,Y)) (g : C(Y,Z)) (hg : Weak g) (h : Weak (g.comp f)) : Weak f :=
  (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp _ _
    ((whiteheadCompatibility _).1 hg) ((whiteheadCompatibility _).1 h))

lemma wcOfContraction (x : X) (H : (ContinuousMap.id X).Homotopic (ContinuousMap.const X x)) :
    WC X :=
  weakEquivalence_of_homotopyEquiv
    (⟨ContinuousMap.const X (), ContinuousMap.const Unit x, H.symm,
      ContinuousMap.Homotopic.refl _⟩ : ContinuousMap.HomotopyEquiv X Unit)

lemma wcHomeo (e : X ≃ₜ Y) (h : WC Y) : WC X :=
  weakEquivalence_comp _ _ (weakEquivalence_homeomorph e) h

lemma trivialFiber (p : C(X,Y)) (y : Y) (hp : Weak p) (hq : IsQuasifibration p) :
    WC (StrictFiber p y) := by
  let i := ContinuousMap.id Y
  have hi : IsQuasifibration i := isQuasifibration_of_hasHomotopyLifting i
    (fun _ _ _ H e => ⟨H, fun x => (e x).symm, fun _ _ => rfl⟩)
  let s : CommSq (TopCat.ofHom p) (TopCat.ofHom p) (TopCat.ofHom i) (TopCat.ofHom i) := ⟨rfl⟩
  have h := (squareFiberMap_weakEquivalence_iff s y hq hi).mp
    (KTheoryFoundations.CoherentDiagramRestriction.isWeakEquivalence_fiberMap
      _ _ (congrArg TopCat.Hom.hom s.w.symm) y hp (weakEquivalence_homeomorph (Homeomorph.refl Y)))
  have w : WC (StrictFiber i y) := by
    apply wcOfContraction (⟨y,rfl⟩ : StrictFiber i y)
    have e : ContinuousMap.id (StrictFiber i y) = ContinuousMap.const _ (⟨y,rfl⟩ : StrictFiber i y) :=
      ContinuousMap.ext fun z => Subtype.ext z.property
    rw [e]
  exact weakEquivalence_comp _ _ h w

lemma quasiOfWeak (p : C(X,Y)) (hp : Weak p) (h : ∀ y, WC (StrictFiber p y)) :
    IsQuasifibration p := by
  let i := ContinuousMap.id Y
  have hi : IsQuasifibration i := isQuasifibration_of_hasHomotopyLifting i
    (fun _ _ _ H e => ⟨H, fun x => (e x).symm, fun _ _ => rfl⟩)
  let s : CommSq (TopCat.ofHom p) (TopCat.ofHom p) (TopCat.ofHom i) (TopCat.ofHom i) := ⟨rfl⟩
  have wi : Weak i := weakEquivalence_homeomorph (Homeomorph.refl Y)
  exact isQuasifibration_of_weakEquivalenceSquare s hp wi
    (fun y => cancel _ _ (trivialFiber i y wi hi) (h y)) hi

/-- Pull back the path fibration over a test disk. Its central fiber maps by a
weak equivalence to the pullback. Lift there and straighten the disk coordinate
relative to the boundary by extending the family of paths. -/
lemma weakOfQuasi (p : C(X,Y)) (hq : IsQuasifibration p) (h : ∀ y, WC (StrictFiber p y)) :
    Weak p := by
  apply isWeakEquivalence_of_relativeDiskLifting
  intro n a b hab
  let d := diskCenter n
  have fixed (t : I) : diskContract n (t,d) = d := Subtype.ext (smul_zero _)
  have w := fiberAt_weakEquivalence p b d (diskContract n) fixed
  have wc := weakEquivalence_cancel_left _ (ContinuousMap.const _ ()) (hq (b d)) (h (b d))
  have wd := wcOfContraction d ⟨diskContract n⟩
  have wp : Weak (pullbackBase p b) :=
    cancel _ _ wd (weakEquivalence_cancel_left _ _ w wc)
  let j : C(Sphere n, Disk n) := ⟨boundaryInclusion n, continuous_subtype_val.subtype_mk _⟩
  let paths : C(Sphere n,C(I,Y)) := ⟨fun z => ContinuousMap.const _ (p (a z)),
    ContinuousMap.continuous_const'.comp (p.continuous.comp a.continuous)⟩
  let l := pathPullbackFamily (f := p) (g := b) j a paths (fun _ => rfl) hab
  obtain ⟨c,hc,⟨H⟩⟩ := hasRelativeDiskLifting_of_weakEquivalence _ wp n l
    (ContinuousMap.id _) (fun _ => rfl)
  let u := (pullbackPoint p b).comp c
  have hu (z) : u (boundaryInclusion n z) = a z := congrArg (pullbackPoint p b) (hc z)
  obtain ⟨G,_,hs,ht,hb⟩ := extendPathFamily n ((pullbackPath p b).comp c)
    ((p.comp u).comp ContinuousMap.snd) (b.comp H.symm.toHomotopy.toContinuousMap)
    (paths.comp ContinuousMap.snd) (fun z => (c z).property.1.symm)
    (fun z => (congrArg b (H.symm.apply_zero z)).trans (c z).property.2.symm)
    (fun z => (congrArg (pullbackPath p b) (hc z)).symm)
    (fun z _ => congrArg p (hu z).symm)
    (fun z t => (hab z).trans (congrArg b ((H.symm.prop t _ ⟨z,rfl⟩).trans (congrArg (pullbackBase p b) (hc z))) |>.symm))
  refine ⟨u,hu,ContinuousMap.HomotopicRel.symm ⟨⟨⟨⟨fun q => G (1,q.2) q.1,
    continuous_eval.comp ((G.continuous.comp (continuous_const.prodMk continuous_snd)).prodMk
      continuous_fst)⟩, hs 1, fun z => (ht 1 z).trans (congrArg b (H.symm.apply_one z))⟩, ?_⟩⟩⟩
  rintro t _ ⟨z,rfl⟩
  exact (congrArg (fun k : C(I,Y) => k t) (hb z 1)).trans (congrArg p (hu z).symm)

/-- Unreduced suspension identifies each end separately. -/
def edge (p q : I × X) := p.1 = q.1 ∧ (p.1 = 0 ∨ p.1 = 1)
abbrev U (X : Type) := Quot (edge (X := X))
def mk (t : I) (x : X) : U X := Quot.mk _ (t,x)
omit [TopologicalSpace X] in
lemma edgeEq (t : I) (x y : X) (h : t = 0 ∨ t = 1) : mk t x = mk t y :=
  Quot.sound ⟨rfl,h⟩
def ht : C(U X,I) :=
  ⟨Quot.lift Prod.fst (fun _ _ e => e.1), continuous_quot_lift _ continuous_fst⟩
def up (f : C(X,Y)) : C(U X,U Y) :=
  ⟨Quot.lift (fun p : I × X => mk p.1 (f p.2))
    (fun a b e => Quot.sound (show edge (a.1,f a.2) (b.1,f b.2) from e)),
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd)))⟩

lemma upHt (f : C(X,Y)) (z : U X) : ht (up f z) = ht z :=
  Quot.inductionOn z fun _ => rfl

lemma upHom {f g : C(X,Y)} (h : f.Homotopic g) : (up f).Homotopic (up g) := by
  obtain ⟨H⟩ := h
  let F (s : I) : C(X,Y) := ⟨fun x => H (s,x), H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  refine ⟨⟨⟨fun p => up (F p.1) p.2, ?_⟩, ?_, ?_⟩⟩
  · apply (show IsQuotientMap (Quot.mk (edge (X := X))) from isQuotientMap_quot_mk).continuous_lift_prod_right
    exact continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · intro z
    exact congrArg (fun k => up k z) (ContinuousMap.ext H.apply_zero : F 0 = f)
  · intro z
    exact congrArg (fun k => up k z) (ContinuousMap.ext H.apply_one : F 1 = g)

lemma upComp (f : C(X,Y)) (g : C(Y,Z)) : up (g.comp f) = (up g).comp (up f) :=
  ContinuousMap.ext fun z => Quot.inductionOn z fun _ => rfl

lemma upId : up (ContinuousMap.id X) = ContinuousMap.id (U X) :=
  ContinuousMap.ext fun z => Quot.inductionOn z fun _ => rfl

lemma upEquiv (e : ContinuousMap.HomotopyEquiv X Y) : Weak (up e.toFun) := by
  apply weakEquivalence_of_homotopyEquiv
    (⟨up e.toFun,up e.invFun,?_,?_⟩ : ContinuousMap.HomotopyEquiv _ _)
  · rw [← upComp, ← upId]
    exact upHom e.left_inv
  · rw [← upComp, ← upId]
    exact upHom e.right_inv

def coord (x : X) : U X → X := by
  classical
  exact Quot.lift (fun p : I × X => if p.1 = 0 ∨ p.1 = 1 then x else p.2)
    (fun a b e => by rw [ite_eq_left e.2, ite_eq_left (e.1 ▸ e.2 : b.1 = 0 ∨ b.1 = 1)])

omit [TopologicalSpace X] in
lemma coord_mk (x y : X) (t : I) (h : t ≠ 0 ∧ t ≠ 1) : coord x (mk t y) = y :=
  ite_eq_right (not_or.mpr h)

def mid (X : Type) [TopologicalSpace X] : Set (U X) := {z | ht z ≠ 0 ∧ ht z ≠ 1}
lemma midOpen : IsOpen (mid X) :=
  (isOpen_ne_fun ht.continuous continuous_const).inter (isOpen_ne_fun ht.continuous continuous_const)

lemma coordCont (x : X) : Continuous (fun z : mid X => coord x z.val) := by
  rw [((show IsQuotientMap (Quot.mk (edge (X := X))) from
    isQuotientMap_quot_mk).restrictPreimage_isOpen midOpen).continuous_iff]
  exact (continuous_snd.comp continuous_subtype_val).congr fun z =>
    (coord_mk x z.val.2 z.val.1 z.property).symm

lemma mkCoord (x : X) (z : U X) : mk (ht z) (coord x z) = z := by
  induction z using Quot.inductionOn with
  | _ p =>
    by_cases h : p.1 = 0 ∨ p.1 = 1
    · exact edgeEq p.1 _ _ h
    · rw [show coord x (Quot.mk edge p) = p.2 from coord_mk x _ _ (not_or.mp h)]
      rfl


lemma mkCont {a : Z → I} {b : Z → X} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => mk (a z) (b z) := continuous_quot_mk.comp (ha.prodMk hb)

lemma upCoord (f : C(X,Y)) (x : X) (y : Y) (z : U X) (h : z ∈ mid X) :
    coord y (up f z) = f (coord x z) := by
  induction z using Quot.inductionOn with
  | _ p => exact (coord_mk y (f p.2) p.1 h).trans (congrArg f (coord_mk x p.2 p.1 h)).symm

lemma upMid (f : C(X,Y)) (z : U X) : up f z ∈ mid Y ↔ z ∈ mid X := by
  simp only [mid, mem_ofPred_eq, upHt]

lemma midLift (f : C(X,Y)) (x : X) (hf : HasHomotopyLifting f) :
    HasHomotopyLifting (restrictProjection (up f) (mid Y)) := by
  intro T _ b H e
  let A : C(T,mid X) := ⟨fun t => ⟨(b t).val,(upMid _ _).mp (b t).property⟩,
    (continuous_subtype_val.comp b.continuous).subtype_mk _⟩
  let B : C(T,X) := ⟨fun t => coord x (b t).val, (coordCont x).comp A.continuous⟩
  let G : C(I × T,Y) := ⟨fun z => coord (f x) (H z).val,(coordCont _).comp H.continuous⟩
  have eq (t) : up f (b t).val = (H (0,t)).val := congrArg Subtype.val (e t)
  obtain ⟨L,l,r⟩ := hf T B G (fun t =>
    (upCoord f x (f x) _ (A t).property).symm.trans (congrArg (coord (f x)) (eq t)))
  let F : C(I × T,U X) := ⟨fun z => mk (ht (H z).val) (L z),
    mkCont (ht.continuous.comp (continuous_subtype_val.comp H.continuous)) L.continuous⟩
  have he (z : I × T) : up f (F z) = (H z).val :=
    (congrArg (mk (ht (H z).val)) (r z.1 z.2)).trans (mkCoord _ _)
  refine ⟨⟨fun z => ⟨F z,show up f (F z) ∈ mid Y from (he z).symm ▸ (H z).property⟩,
    F.continuous.subtype_mk _⟩, ?_, fun t u => Subtype.ext (he _)⟩
  intro t
  apply Subtype.ext
  change mk (ht (H (0,t)).val) (L (0,t)) = (b t).val
  rw [← eq, upHt, l]
  exact mkCoord x _

lemma upFiber (f : C(X,Y)) (x : X) (h : ∀ y, WC (StrictFiber f y)) (z : U Y) :
    WC (StrictFiber (up f) z) := by
  by_cases hz : z ∈ mid Y
  · let y := coord (f x) z
    have hm (a : StrictFiber (up f) z) : a.val ∈ mid X :=
      (upMid _ _).mp (a.property.symm ▸ hz)
    let e : StrictFiber (up f) z ≃ₜ StrictFiber f y := {
      toFun := fun a => ⟨coord x a.val,(upCoord f x (f x) _ (hm a)).symm.trans
        (congrArg (coord (f x)) a.property)⟩
      invFun := fun b => ⟨mk (ht z) b.val,
        (congrArg (mk (ht z)) b.property).trans (mkCoord _ _)⟩
      left_inv := fun a => Subtype.ext (by
        change mk (ht z) (coord x a.val) = a.val
        rw [(congrArg ht a.property).symm.trans (upHt f a.val)]
        exact mkCoord _ _)
      right_inv := fun b => Subtype.ext (coord_mk _ _ _ hz)
      continuous_toFun := ((coordCont x).comp (continuous_subtype_val.subtype_mk hm)).subtype_mk _
      continuous_invFun := (mkCont continuous_const continuous_subtype_val).subtype_mk _ }
    exact wcHomeo e (h y)
  · have he : ht z = 0 ∨ ht z = 1 := by
      by_contra hn
      exact hz (not_or.mp hn)
    let a : StrictFiber (up f) z := ⟨mk (ht z) x,
      (edgeEq _ (f x) (coord (f x) z) he).trans (mkCoord _ _)⟩
    apply wcOfContraction a
    have ha : ContinuousMap.id (StrictFiber (up f) z) = ContinuousMap.const _ a := by
      apply ContinuousMap.ext
      intro b
      apply Subtype.ext
      have hh := (upHt f b.val).symm.trans (congrArg ht b.property)
      exact (mkCoord x b.val).symm.trans ((congrArg (fun t => mk t (coord x b.val)) hh).trans
        (edgeEq _ _ x he))
    rw [ha]

def cap (X : Type) [TopologicalSpace X] (a : I) : Set (U X) := {z | ht z ≠ a}
lemma capOpen (a : I) : IsOpen (cap X a) := isOpen_ne_fun ht.continuous continuous_const

lemma capWC (x : X) (a b : I) (hb : b = 0 ∨ b = 1) (hne : b ≠ a)
    (v : I → I → I) (hv : Continuous (Function.uncurry v))
    (h₀ : ∀ t, v 0 t = t) (h₁ : ∀ t, v 1 t = b)
    (hfix : ∀ s, v s b = b) (haway : ∀ s t, t ≠ a → v s t ≠ a)
    (hab : ∀ t : I, t ≠ a → (t = 0 ∨ t = 1) → t = b) :
    WC (cap X a) := by
  apply wcOfContraction (⟨mk b x,hne⟩ : cap X a)
  let F (p : I × cap X a) : cap X a :=
    ⟨mk (v p.1 (ht p.2.val)) (coord x p.2.val), haway _ _ p.2.property⟩
  refine ⟨⟨⟨F,?_⟩,fun z => Subtype.ext ((congrArg (fun t => mk t (coord x z.val))
    (h₀ _)).trans (mkCoord x _)),fun z => Subtype.ext ((congrArg (fun t => mk t (coord x z.val))
    (h₁ _)).trans (edgeEq _ _ _ hb))⟩⟩
  apply ((show IsQuotientMap (Quot.mk (edge (X := X))) from
    isQuotientMap_quot_mk).restrictPreimage_isOpen (capOpen a)).continuous_lift_prod_right
  apply Continuous.subtype_mk
  refine (mkCont (hv.comp (continuous_fst.prodMk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).congr ?_
  rintro ⟨s,⟨⟨t,y⟩,ht'⟩⟩
  change mk (v s t) y = mk (v s t) (coord x (mk t y))
  by_cases e : t = 0 ∨ t = 1
  · rw [hab t ht' e,hfix]
    exact edgeEq _ _ _ hb
  rw [coord_mk _ _ _ (not_or.mp e)]

lemma capWeak (f : C(X,Y)) (x : X) (a : I) (h : ∀ {Z : Type} [TopologicalSpace Z], Z → WC (cap Z a)) :
    Weak (restrictProjection (up f) (cap Y a)) := by
  have he : up f ⁻¹' cap Y a = cap X a := by ext; simp [cap,upHt]
  apply cancel _ _ (h (f x))
  change WC (↥(up f ⁻¹' cap Y a))
  rw [he]
  exact h x

/-- Hatcher, Algebraic Topology, Lemma 4K.3(a). Each open cone is contractible,
and the projection over the overlap has homotopy lifting. -/
lemma upFibration (f : C(X,Y)) (x : X) (hf : HasHomotopyLifting f) (w : Weak f) :
    Weak (up f) := by
  have h := upFiber f x (fun y => trivialFiber f y w (isQuasifibration_of_hasHomotopyLifting _ hf))
  refine weakOfQuasi _ ?_ h
  apply isQuasifibration_of_openCover _ (cap Y 0) (cap Y 1) (capOpen _) (capOpen _)
  · ext z
    simp [cap]
    exact or_iff_not_imp_left.mpr fun e => (not_not.mp e).symm ▸ zero_ne_one
  · apply quasiOfWeak _ (capWeak _ x 0 ?_) (fun y =>
      wcHomeo (strictFiberRestrictHomeomorph _ _ y) (h _))
    intro Z _ z
    exact capWC z 0 1 (.inr rfl) one_ne_zero max (continuous_fst.max continuous_snd)
      (fun t => max_eq_right (bot_le : (0:I) ≤ t)) (fun t => max_eq_left le_top)
      (fun s => max_eq_right le_top) (fun s t ht' => ne_of_gt
        (lt_of_lt_of_le (lt_of_le_of_ne bot_le (Ne.symm ht')) (le_max_right s t)))
      (fun _ e d => d.resolve_left e)
  · apply quasiOfWeak _ (capWeak _ x 1 ?_) (fun y =>
      wcHomeo (strictFiberRestrictHomeomorph _ _ y) (h _))
    intro Z _ z
    exact capWC z 1 0 (.inl rfl) zero_ne_one (fun s => min (unitInterval.symm s))
      ((unitInterval.continuous_symm.comp continuous_fst).min continuous_snd)
      (fun t => by simp; exact le_top) (fun t => by simp)
      (fun s => min_eq_right bot_le) (fun s t ht' => ne_of_lt
        (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne le_top ht')))
      (fun _ e d => d.resolve_right e)
  · exact isQuasifibration_of_hasHomotopyLifting _ (midLift f x hf)

lemma upWeak (f : C(X,Y)) (x : X) (w : Weak f) : Weak (up f) := by
  let i : C(X,MappingPathSpace f) :=
    ⟨fun u => ⟨(u,ContinuousMap.const I (f u)),rfl⟩,
      (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩
  let r : C(MappingPathSpace f,X) :=
    ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let v (s : I) : C(I,I) := ⟨fun t => s*t,continuous_const.mul continuous_id⟩
  have hr : (i.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun z => ⟨(z.2.val.1,z.2.val.2.comp (v z.1)),?_⟩,?_⟩,?_,?_⟩⟩
    · change z.2.val.2 (z.1 * 0) = _
      rw [mul_zero]
      exact z.2.property
    · apply Continuous.subtype_mk
      refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_fst.comp continuous_fst).mul continuous_snd))
    · intro p
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
      change p.val.2 (0*s) = f p.val.1
      rw [zero_mul]
      exact p.property
    · intro p
      refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
      change p.val.2 (1*s) = p.val.2 s
      rw [one_mul]
  let e : ContinuousMap.HomotopyEquiv X (MappingPathSpace f) :=
    ⟨i,r,.refl _,hr⟩
  have h := weakEquivalence_cancel_left i (mappingPathEndpoint f)
    (weakEquivalence_of_homotopyEquiv e) w
  change Weak (up ((mappingPathEndpoint f).comp i))
  rw [upComp]
  exact weakEquivalence_comp _ _ (upEquiv e)
    (upFibration _ (i x) (mappingPathEndpoint_hasHomotopyLifting f) h)

open JointGeometry.Spectra.Specs JointGeometry.CellularSpectrum.Suspension
open TriangleSpec

abbrev clamp : ℝ → I := projIcc 0 1 zero_le_one
lemma clampAt (t : I) : clamp t = t := projIcc_of_mem _ t.property
lemma clamp0 : clamp 0 = 0 := clampAt 0
lemma clamp1 : clamp 1 = 1 := clampAt 1

variable {A B : BasedSpace.{0}}

def red (A : BasedSpace.{0}) (p : I × A) := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.point

def collapse (A : BasedSpace.{0}) : C(U A,suspension A) := by
  let q := fun p : I × A => suspMk A p.1 p.2
  have he (p r : I × A) (h : edge p r) : q p = q r := by
    apply Quot.sound
    exact ⟨h.2.imp id Or.inl, (show r.1 = 0 ∨ r.1 = 1 from h.1 ▸ h.2).imp id Or.inl⟩
  exact ⟨Quot.lift q he, continuous_quot_lift _ (continuous_suspMk A)⟩

/- To collapse the basepoint arc, first deform all labels by D at time one.
Stretch the time coordinate and return along the arc. The cap on the height
only affects labels already deformed to the basepoint. This explicitly extends
the arc contraction as in Hatcher, Proposition 0.17. -/
def slideTime (D : BasepointNDR A) (s t : I) (x : A) : I :=
  let a := (1 + (s:ℝ)) * t
  min (clamp (min a (2-a))) (max (unitInterval.symm s) (D.height x))

def slide (D : BasepointNDR A) (s t : I) (x : A) : U A :=
  if (1+(s:ℝ))*t ≤ 1 then mk (slideTime D s t x) (D.deform (1,x))
  else mk (slideTime D s t x) A.point

lemma slideCont (D : BasepointNDR A) :
    Continuous (fun z : I × I × A => slide D z.1 z.2.1 z.2.2) := by
  have hc : Continuous (fun z : I × I × A => slideTime D z.1 z.2.1 z.2.2) := by
    unfold slideTime
    exact (continuous_projIcc.comp (by fun_prop)).min
      ((unitInterval.continuous_symm.comp continuous_fst).max
      (D.height.continuous.comp (continuous_snd.comp continuous_snd)))
  unfold slide
  refine Continuous.if_le (mkCont hc (D.deform.continuous.comp
    (continuous_const.prodMk (continuous_snd.comp continuous_snd)))) (mkCont hc continuous_const)
    (by fun_prop) continuous_const ?_
  rintro ⟨s,t,x⟩ h
  change (1+(s:ℝ))*t = 1 at h
  rcases lt_or_eq_of_le (show D.height x ≤ 1 from le_top) with hx|hx
  · exact congrArg (mk _) (D.finish x hx)
  · apply edgeEq
    right
    change slideTime D s t x = 1
    dsimp [slideTime]
    rw [h,show (2:ℝ)-1 = 1 by norm_num,min_self,clamp1,hx,max_eq_right (show unitInterval.symm s ≤ 1 from le_top),min_self]

lemma slideBot (D : BasepointNDR A) (s : I) (x : A) :
    slide D s 0 x = mk 0 A.point := by
  have e : slideTime D s 0 x = 0 := by
    dsimp [slideTime]
    rw [mul_zero,sub_zero,min_eq_left (by norm_num : (0:ℝ) ≤ 2),
      clamp0,min_eq_left (show (0:I) ≤ max (unitInterval.symm s) (D.height x) from bot_le)]
  unfold slide
  rw [e]
  split <;> exact edgeEq _ _ _ (.inl rfl)

lemma slideStart (D : BasepointNDR A) (t : I) (x : A) :
    slide D 0 t x = mk t (D.deform (1,x)) := by
  unfold slide slideTime
  simp only [show ((0:I):ℝ) = 0 from rfl,add_zero,one_mul,ite_eq_left t.property.2,
    unitInterval.symm_zero,max_eq_left (show D.height x ≤ 1 from le_top)]
  rw [min_eq_left (show (t:ℝ) ≤ 2-t by linarith [t.property.2]),clampAt,min_eq_left (show t ≤ 1 from le_top)]

lemma slideTop (D : BasepointNDR A) (s : I) (x : A) :
    slide D s 1 x = mk (unitInterval.symm s) A.point := by
  by_cases h : s = 0
  · rw [h,slideStart,unitInterval.symm_zero]
    exact edgeEq _ _ _ (.inr rfl)
  have hs : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (fun e => h (Subtype.ext e.symm))
  unfold slide slideTime
  simp only [show ((1:I):ℝ) = 1 from rfl,mul_one,ite_eq_right (show ¬1+(s:ℝ) ≤ 1 by linarith)]
  rw [min_eq_right (show 2-(1+(s:ℝ)) ≤ 1+s by linarith),
    show 2-(1+(s:ℝ)) = (unitInterval.symm s : ℝ) by change _ = 1-(s:ℝ); ring,
    clampAt,min_eq_left (le_max_left _ _)]

lemma slideLine (D : BasepointNDR A) (s t : I) :
    slide D s t A.point = mk (slideTime D s t A.point) A.point := by
  unfold slide
  rw [D.fixed,ite_self]

lemma slideEnd (D : BasepointNDR A) (p : I × A) (h : red A p) :
    slide D 1 p.1 p.2 = mk 0 A.point := by
  rcases p with ⟨t,x⟩
  change t = 0 ∨ t = 1 ∨ x = A.point at h
  rcases h with rfl|rfl|rfl
  · exact slideBot _ _ _
  · exact (slideTop D 1 x).trans (by rw [unitInterval.symm_one])
  · rw [slideLine]
    simp only [slideTime,unitInterval.symm_one,(D.height_zero _).mpr rfl,max_self,
      min_eq_right (show (0:I) ≤ _ from bot_le)]

lemma slideEdge (D : BasepointNDR A) (s : I) (p q : I × A) (h : edge p q) :
    slide D s p.1 p.2 = slide D s q.1 q.2 := by
  rw [← h.1]
  rcases h.2 with e|e
  · rw [e,slideBot,slideBot]
  · rw [e,slideTop,slideTop]

lemma slideRed (D : BasepointNDR A) (s : I) (p : I × A) (h : red A p) :
    collapse A (slide D s p.1 p.2) = (suspension A).point := by
  rcases p with ⟨t,x⟩
  change t = 0 ∨ t = 1 ∨ x = A.point at h
  rcases h with rfl|rfl|rfl
  · rw [slideBot]; rfl
  · rw [slideTop]
    exact suspMk_eq_point (X := A) (t := unitInterval.symm s) (.inr (.inr rfl))
  · rw [slideLine]
    exact suspMk_eq_point (X := A) (t := slideTime D s t A.point) (.inr (.inr rfl))


def family {R : X → X → Prop} (F : I → X → Y)
    (hc : Continuous (Function.uncurry F)) (he : ∀ s p q, R p q → F s p = F s q) :
    C(I × Quot R,Y) :=
  ⟨fun z => Quot.lift (F z.1) (he z.1) z.2,
    (show IsQuotientMap (Quot.mk R) from isQuotientMap_quot_mk).continuous_lift_prod_right hc⟩

lemma quotientHom {R : X → X → Prop} (F : I → X → Y)
    (hc : Continuous (Function.uncurry F)) (he : ∀ s p q, R p q → F s p = F s q)
    {f g : C(Quot R,Y)}
    (h₀ : ∀ p, F 0 p = f (Quot.mk R p)) (h₁ : ∀ p, F 1 p = g (Quot.mk R p)) :
    f.Homotopic g :=
  ⟨⟨family F hc he,fun z => Quot.inductionOn z h₀,fun z => Quot.inductionOn z h₁⟩⟩

def shrink (D : BasepointNDR A) : C(A,A) :=
  ⟨fun x => D.deform (1,x), D.deform.continuous.comp (continuous_const.prodMk continuous_id)⟩

def back (D : BasepointNDR A) : C(suspension A,U A) :=
  ⟨Quot.lift (fun p : I × A => slide D 1 p.1 p.2)
    (fun p q h => (slideEnd D p h.1).trans (slideEnd D q h.2).symm),
    continuous_quot_lift _ ((slideCont D).comp (continuous_const.prodMk continuous_id))⟩

lemma redDef (D : BasepointNDR A) (s : I) (p : I × A) (h : red A p) :
    suspMk A p.1 (D.deform (s,p.2)) = (suspension A).point :=
  suspMk_eq_point (h.imp id (Or.imp id fun e => (congrArg (fun x => D.deform (s,x)) e).trans
    (D.fixed s)))

lemma collapseWeak (D : BasepointNDR A) : Weak (collapse A) := by
  have hi : (ContinuousMap.id A).Homotopic (shrink D) :=
    ⟨⟨D.deform,D.start,fun _ => rfl⟩⟩
  have hu := upHom hi
  rw [upId] at hu
  have hu' : (up (shrink D)).Homotopic ((back D).comp (collapse A)) :=
    quotientHom (fun s p => slide D s p.1 p.2) (slideCont D) (slideEdge D)
      (fun p => slideStart D p.1 p.2) (fun _ => rfl)
  let k : BasedMap A A := ⟨shrink D,D.fixed 1⟩
  have hr : (ContinuousMap.id (suspension A)).Homotopic (suspMap k).hom := by
    apply quotientHom (R := collapseRel (red A))
      (fun s p => suspMk A p.1 (D.deform (s,p.2)))
    · exact (continuous_suspMk A).comp ((continuous_fst.comp continuous_snd).prodMk
        (D.deform.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    · exact fun s p q h => (redDef D s p h.1).trans (redDef D s q h.2).symm
    · intro p
      rw [D.start]
      rfl
    · intro p; rfl
  have hr' : (suspMap k).hom.Homotopic ((collapse A).comp (back D)) :=
    quotientHom (R := collapseRel (red A))
      (fun s p => collapse A (slide D s p.1 p.2))
      ((collapse A).continuous.comp (slideCont D))
      (fun s p q h => (slideRed D s p h.1).trans (slideRed D s q h.2).symm)
      (fun p => congrArg (collapse A) (slideStart D p.1 p.2)) (fun _ => rfl)
  exact weakEquivalence_of_homotopyEquiv
    (⟨collapse A,back D,(hu.trans hu').symm,(hr.trans hr').symm⟩ :
      ContinuousMap.HomotopyEquiv (U A) (suspension A))

lemma suspWeak (D : BasepointNDR A) (E : BasepointNDR B) (f : BasedMap A B)
    (h : Weak f.hom) : Weak (suspMap f).hom := by
  apply weakEquivalence_cancel_left _ _ (collapseWeak D)
  have eq : (suspMap f).hom.comp (collapse A) = (collapse B).comp (up f.hom) :=
    ContinuousMap.ext fun z => Quot.inductionOn z fun _ => rfl
  rw [eq]
  exact weakEquivalence_comp _ _ (upWeak _ A.point h) (collapseWeak E)


/-- Expand the middle third to the whole interval at time one. -/
def stretch (s t : I) : I := clamp ((1+2*(s:ℝ))*t - s)

lemma stretch0 (s : I) : stretch s 0 = 0 := by
  apply projIcc_of_le_left zero_le_one
  change (1+2*(s:ℝ))*0 - s ≤ 0
  linarith [s.property.1]

lemma stretch1 (s : I) : stretch s 1 = 1 := by
  apply projIcc_of_right_le zero_le_one
  change 1 ≤ (1+2*(s:ℝ))*1 - s
  linarith [s.property.1]

lemma stretchStart (t : I) : stretch 0 t = t := by
  change clamp ((1+2*(0:ℝ))*t - 0) = t
  ring_nf
  exact clampAt t

def gauge (t : I) := clamp (min (3*(t:ℝ)) (3-3*t))

lemma gaugeZero (t : I) : gauge t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro e
    by_contra h
    obtain ⟨h₀,h₁⟩ := not_or.mp h
    have l : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 fun e => h₀ (Subtype.ext e.symm)
    have r : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 fun e => h₁ (Subtype.ext e)
    have hpos : 0 < (gauge t : ℝ) := by
      change 0 < max 0 (min 1 (min (3*(t:ℝ)) (3-3*t)))
      exact lt_of_lt_of_le (lt_min zero_lt_one (lt_min (by linarith) (by linarith))) (le_max_right _ _)
    rw [e] at hpos
    exact lt_irrefl (0:ℝ) hpos
  · rintro (rfl|rfl)
    · apply projIcc_of_le_left zero_le_one
      exact le_trans (min_le_left _ _) (by norm_num)
    · apply projIcc_of_le_left zero_le_one
      exact le_trans (min_le_right _ _) (by norm_num)

lemma gaugeSmall (t : I) (h : gauge t < 1) : stretch 1 t = 0 ∨ stretch 1 t = 1 := by
  have l : min (3*(t:ℝ)) (3-3*t) < 1 := by
    by_contra! he
    exact h.ne (projIcc_of_right_le zero_le_one he)
  rcases min_lt_iff.mp l with a|a
  · left
    apply projIcc_of_le_left zero_le_one
    change (1+2*(1:ℝ))*t - 1 ≤ 0
    linarith
  · right
    apply projIcc_of_right_le zero_le_one
    change 1 ≤ (1+2*(1:ℝ))*t - 1
    linarith

def weight (D : BasepointNDR A) (p : I × A) := min (gauge p.1) (D.height p.2)

lemma weightZero (D : BasepointNDR A) (p : I × A) : weight D p = 0 ↔ red A p := by
  change weight D p = (⊥ : I) ↔ red A p
  rw [← le_bot_iff]
  rw [weight,min_le_iff,le_bot_iff,le_bot_iff]
  change gauge p.1 = 0 ∨ D.height p.2 = 0 ↔ _
  rw [gaugeZero,D.height_zero,or_assoc]
  rfl

def push (D : BasepointNDR A) (s : I) (p : I × A) :=
  suspMk A (stretch s p.1) (D.deform (s,p.2))

lemma pushRed (D : BasepointNDR A) (s : I) (p : I × A) (h : red A p) :
    push D s p = (suspension A).point := by
  apply suspMk_eq_point
  rcases h with e|e|e
  · exact .inl (by rw [e,stretch0])
  · exact .inr (.inl (by rw [e,stretch1]))
  · exact .inr (.inr (by rw [e,D.fixed]))

def suspNDR (D : BasepointNDR A) : BasepointNDR (suspension A) := by
  let h : C(suspension A,I) := ⟨Quot.lift (weight D)
    (fun p q e => ((weightZero D p).mpr e.1).trans ((weightZero D q).mpr e.2).symm),
    continuous_quot_lift _ (by
      unfold weight gauge clamp
      exact (continuous_projIcc.comp (by fun_prop)).min (D.height.continuous.comp continuous_snd))⟩
  let H : C(I × suspension A,suspension A) := family (R := collapseRel (red A))
    (push D) (by
      unfold Function.uncurry push stretch clamp
      exact (continuous_suspMk A).comp (((show Continuous clamp from continuous_projIcc).comp (by fun_prop)).prodMk
        (D.deform.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
    (fun s p q e => (pushRed D s p e.1).trans (pushRed D s q e.2).symm)
  refine ⟨h,H,?_,?_,fun s => pushRed D s (0,A.point) (.inl rfl),?_⟩
  · intro z
    constructor
    · refine Quot.inductionOn z fun p e => ?_
      exact suspMk_eq_point ((weightZero D p).mp e)
    · rintro rfl
      exact (weightZero D (0,A.point)).mpr (.inl rfl)
  · intro z
    refine Quot.inductionOn z fun p => ?_
    change suspMk A (stretch 0 p.1) (D.deform (0,p.2)) = suspMk A p.1 p.2
    rw [stretchStart,D.start]
  · intro z
    refine Quot.inductionOn z fun p e => ?_
    change min (gauge p.1) (D.height p.2) < 1 at e
    change push D 1 p = _
    apply suspMk_eq_point
    rcases min_lt_iff.mp e with ht'|hx
    · exact (gaugeSmall _ ht').imp id Or.inl
    · exact .inr (.inr (D.finish _ hx))

def stageNDR (D : BasepointNDR A) (n : ℕ) : BasepointNDR ((suspensionSpectrum A).stage n) :=
  Nat.rec (motive := fun k => BasepointNDR ((suspensionSpectrum A).stage k))
    D (fun _ d => suspNDR d) n

theorem result : JamesStableInvarianceSpec.result := by
  intro X Y hx hy _ _ D E f hf
  let g := freeMap (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) f
  have hw (n : ℕ) : Weak (g.hom.level n).hom := by
    induction n with
    | zero => exact hf
    | succ n ih => exact suspWeak (stageNDR D n) (stageNDR E n) (g.hom.level n) ih
  exact convenientStableEquivalence.Q_inverts g
    (JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence g.hom
      (fun n => (whiteheadCompatibility _).mp (hw n)))

end IndexGeometry.TOP05.JamesStableInvariance

