import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomSuspensionGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs IndexGeometry.TOP05 CategoryTheory HomologicalComplex
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomSuspensionGroups
open ThomFamily ThomSuspensionSpec
universe u
set_option maxHeartbeats 1000000
variable {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}

lemma castPush {U V : BasedSpace.{u}} (g : BasedMap U V) {a b : ℤ} (h : a = b) :
    push g a ≫ eqToHom (congrArg (R V) h) = eqToHom (congrArg (R U) h) ≫ push g b := by
  subst b
  simp

lemma naturalShift (D : System.{u}) (s : Square p q) (j : ℕ) (n : ℤ) :
    push (act s j) (n+j) ≫ (shift D q n j).hom =
      (shift D p n j).hom ≫ push s.map n := by
  induction j with
  | zero =>
    simp only [ThomSuspensionSpec.shift, act]
    exact castPush s.map (by simp)
  | succ j ih =>
    simp only [ThomSuspensionSpec.shift, Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [← Category.assoc, castPush, Category.assoc, ← Category.assoc (push _ _),
      D.natural, Category.assoc, ih]
    omega

lemma moveDegree (D : System.{u}) (p : C(A,X)) {a b : ℤ} (h : a = b) (j : ℕ) :
    (shift D p a j).hom ≫ eqToHom (congrArg (R (space p)) h) =
      eqToHom (congrArg (R (stage p j)) (congrArg (· + (j : ℤ)) h)) ≫
        (shift D p b j).hom := by
  subst b
  simp

theorem stabilizedComparison : ThomSuspensionSpec.stabilizedComparison.{u} := by
  intro h D k
  obtain ⟨T, hn, ht⟩ := h k
  refine ⟨T, fun j => ?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro P x
    simp only [orientedShift, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc, naturalShift, Category.assoc, hn,
      ← Category.assoc, moveDegree _ _ (zero_add _), Category.assoc]
  · intro P Q s hs
    constructor
    · intro x
      simp only [orientedShift, Iso.trans_hom]
      rw [← Category.assoc, naturalShift, Category.assoc, hs]
    · intro i
      simp only [Iso.trans_hom]
      rw [← Category.assoc, naturalShift, Category.assoc, ht P Q s hs, Category.assoc]
  · intro P x y v hv
    simp only [orientedShift, Iso.trans_hom]
    rw [← Category.assoc, naturalShift, Category.assoc, hv]

variable {U V : BasedSpace.{u}}

def suspendHomeo (e : U ≃ₜ V) (h : e U.point = V.point) :
    suspension U ≃ₜ suspension V :=
  let a : BasedMap U V := ⟨⟨e,e.continuous⟩,h⟩
  let b : BasedMap V U := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩
  { toFun := suspMap a
    invFun := suspMap b
    left_inv := Cofiber.susInd U (fun t x => congrArg (suspMk U t) (e.symm_apply_apply x))
    right_inv := Cofiber.susInd V (fun t x => congrArg (suspMk V t) (e.apply_symm_apply x))
    continuous_toFun := (suspMap a).hom.continuous
    continuous_invFun := (suspMap b).hom.continuous }

lemma models (hc : ThomFamilySpec.quotientCone.{u})
    (hs : ThomFamilySpec.quotientSuspension.{u}) (p : C(A,X)) : Nonempty (Models p) := by
  obtain ⟨e,h,hc,hr⟩ := hc p
  choose d hd hl using fun j => hs (family p j)
  let E : ∀ j, {f : (family p j).reduced ≃ₜ stage p j //
      f (family p j).reduced.point = (stage p j).point} :=
    Nat.rec ⟨e,h⟩ fun j r =>
      ⟨(d j).trans (suspendHomeo r.val r.property), by
        refine (congrArg (suspendHomeo r.val r.property) (hd j)).trans ?_
        exact (suspMap (⟨⟨r.val,r.val.continuous⟩,r.property⟩ :
          BasedMap (family p j).reduced (stage p j))).point_eq⟩
  refine ⟨fun j => (E j).val, fun j => (E j).property,hc,hr,?_⟩
  intro j t z
  exact congrArg (suspendHomeo (E j).val (E j).property) (hl j t z)

open P202Specs.RelativeSingularChains OrdinarySpec
lemma homeoIso (e : U ≃ₜ V) (h : e U.point = V.point) (n : ℤ) :
    IsIso (ThomFamily.push (⟨⟨e,e.continuous⟩,h⟩ : BasedMap U V) n) := by
  let a : BasedMap U V := ⟨⟨e,e.continuous⟩,h⟩
  let b : BasedMap V U := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩
  have aux {L M : BasedSpace.{u}} (f : BasedMap L M) (g : BasedMap M L)
      (h : ∀ x, g (f x) = x) : ThomFamily.push f n ≫ ThomFamily.push g n = 𝟙 _ := by
    unfold ThomFamily.push
    rw [← homologyMap_comp, Ordinary.push_comp, show g.comp f = BasedMap.id L from BasedMap.ext h]
    change homologyMap ((relativeFunctor sing).map (𝟙 (Ordinary.pt L))) n = _
    rw [CategoryTheory.Functor.map_id, homologyMap_id]
    rfl
  exact ⟨ThomFamily.push b n,aux a b e.symm_apply_apply,aux b a e.apply_symm_apply⟩

structure Collar (Z : Type u) [TopologicalSpace Z] (S : Set Z) where
  d : C(Z,I)
  flow : C(I × Z,Z)
  zero : ∀ z, d z = 0 ↔ z ∈ S
  start : ∀ z, flow (0,z) = z
  fix : ∀ t z, z ∈ S → flow (t,z) ∈ S
  dec : ∀ t z, d (flow (t,z)) ≤ d z
  hit : ∀ z, (d z : ℝ) < 1/4 → flow (d z,z) ∈ S

abbrev Good (U : BasedSpace.{u}) := Collar U {U.point}
def ends (U : BasedSpace.{u}) : Set (I × U) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = U.point}

def clip (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x
@[fun_prop] lemma clipCont : Continuous clip := by
  unfold clip
  exact continuous_projIcc
lemma clipSelf (x : I) : clip x = x := Set.projIcc_val _ _
lemma clipL {x : ℝ} (h : x ≤ 0) : clip x = 0 := Set.projIcc_of_le_left _ h
lemma clipR {x : ℝ} (h : 1 ≤ x) : clip x = 1 := Set.projIcc_of_right_le _ h
lemma clipMono : Monotone clip := by
  intro a b h
  exact max_le_max le_rfl (min_le_min le_rfl h)

def expand (t x : I) := clip (x + 2 * (t : ℝ) * (2 * (x : ℝ) - 1))
lemma expandL (t : I) : expand t 0 = 0 := by
  apply clipL
  simp
  nlinarith [t.property.1]
lemma expandR (t : I) : expand t 1 = 1 := by
  apply clipR
  simp
  nlinarith [t.property.1]
lemma expand0 (x : I) : expand 0 x = x := by simp [expand,clipSelf]

def edge (x : I) : I := min x (σ x)
lemma edgeZero (x : I) : edge x = 0 ↔ x = 0 ∨ x = 1 := by
  have : σ x = 0 ↔ x = 1 := by simp
  unfold edge
  rw [← this]
  exact min_eq_bot

lemma expandDec (t x : I) : edge (expand t x) ≤ edge x := by
  by_cases h : x ≤ σ x
  · rw [edge,edge,min_eq_left h]
    apply le_trans (min_le_left _ _)
    change (x : ℝ) ≤ 1 - x at h
    exact (clipMono (show (x : ℝ) + 2*t*(2*x-1) ≤ x by
      nlinarith [t.property.1])).trans_eq (clipSelf x)
  · rw [edge,edge,min_eq_right (le_of_not_ge h)]
    apply le_trans (min_le_right _ _)
    change ¬ (x : ℝ) ≤ 1 - x at h
    have a : x ≤ expand t x := (clipSelf x).symm.le.trans (clipMono (by
      nlinarith [t.property.1]))
    exact sub_le_sub_left (show (x : ℝ) ≤ _ from a) _

lemma expandHit (x : I) (h : (edge x : ℝ) < 1/4) :
    expand (edge x) x = 0 ∨ expand (edge x) x = 1 := by
  unfold edge at *
  rcases le_total x (σ x) with he|he
  · rw [min_eq_left he] at *
    left
    apply clipL
    nlinarith [x.property.1]
  · rw [min_eq_right he] at *
    right
    apply clipR
    change 1 - (x : ℝ) < 1/4 at h
    change 1 ≤ (x : ℝ) + 2 * (1-x) * (2*x-1)
    nlinarith [x.property.2]

def cylinder (c : Good U) : Collar (I × U) (ends U) where
  d := ⟨fun z => min (edge z.1) (c.d z.2),by unfold edge; fun_prop⟩
  flow := ⟨fun z => (expand z.1 z.2.1,c.flow (z.1,z.2.2)), by unfold expand; fun_prop⟩
  zero := by
    rintro ⟨x,z⟩
    change min (edge x) (c.d z) = 0 ↔ x = 0 ∨ x = 1 ∨ z = U.point
    rw [show min (edge x) (c.d z) = 0 ↔ edge x = 0 ∨ c.d z = 0 from min_eq_bot,
      edgeZero,c.zero,or_assoc]
    rfl
  start := by rintro ⟨x,z⟩; exact Prod.ext (expand0 x) (c.start z)
  fix := by
    rintro t ⟨x,z⟩ h
    change x = 0 ∨ x = 1 ∨ z = U.point at h
    rcases h with rfl|rfl|h
    · exact Or.inl (expandL t)
    · exact Or.inr (Or.inl (expandR t))
    · exact Or.inr (Or.inr (c.fix t z h))
  dec := fun t z => min_le_min (expandDec t z.1) (c.dec t z.2)
  hit := by
    rintro ⟨x,z⟩ h
    change (↑(min (edge x) (c.d z)) : ℝ) < 1/4 at h
    change expand (min (edge x) (c.d z)) x = 0 ∨ expand (min (edge x) (c.d z)) x = 1 ∨
      c.flow (min (edge x) (c.d z),z) = U.point
    rcases le_total (edge x) (c.d z) with e|e
    · rw [min_eq_left e] at *
      exact (expandHit x h).imp_right Or.inl
    · rw [min_eq_right e] at *
      exact Or.inr (Or.inr (c.hit z h))

def suspGood (c : Good U) : Good (suspension U) := by
  let D := cylinder c
  let d : C(suspension U,I) := ⟨Quot.lift D.d (fun a b h =>
    ((D.zero a).mpr h.1).trans ((D.zero b).mpr h.2).symm), continuous_quot_lift _ D.d.continuous⟩
  let f : C(I × suspension U,suspension U) := liftInterval
    ((⟨_,continuous_suspMk U⟩ : C(I × U,suspension U)).comp D.flow)
    (fun t a b h => Quot.sound (show collapseRel (· ∈ ends U)
      (D.flow (t,a)) (D.flow (t,b)) from ⟨D.fix t a h.1,D.fix t b h.2⟩))
  refine ⟨d,f,?_,?_,?_,?_,?_⟩
  · intro z
    constructor
    · induction z using Quot.ind with
      | _ w => exact fun h => suspMk_eq_point ((D.zero w).mp h)
    · rintro (rfl : z = (suspension U).point)
      exact (D.zero (0,U.point)).mpr (Or.inl rfl)
  · intro z
    induction z using Quot.ind with
    | _ w => exact congrArg (Quot.mk _) (D.start w)
  · rintro t z (rfl : z = (suspension U).point)
    exact suspMk_eq_point (D.fix t (0,U.point) (Or.inl rfl))
  · intro t z
    induction z using Quot.ind with
    | _ w => exact D.dec t w
  · intro z
    induction z using Quot.ind with
    | _ w => exact fun h => suspMk_eq_point (D.hit w h)

def up (t x : I) := clip ((x : ℝ) + 2 * t * x)
lemma up0 (t : I) : up t 0 = 0 := by simp [up]; exact clipSelf 0
lemma up1 (t : I) : up t 1 = 1 := by
  apply clipR
  simp [t.property.1]

def scalar (f : BasedMap U V) (b : C(V,I)) (v : C(I × U,I))
    (h₀ : ∀ a, v (0,a) = b (f a)) (h₁ : ∀ a, v (1,a) = b V.point)
    (hp : ∀ t, v (t,U.point) = b V.point) : C(mappingCone f,I) := by
  refine ⟨Quot.lift (Sum.elim b v) ?_, continuous_quot_lift _
    (continuous_sumElim.mpr ⟨b.continuous,v.continuous⟩)⟩
  intro _ _ h
  cases h with
  | bottom a => exact h₀ a
  | top a => exact h₁ a
  | base t => exact hp t

def indicator (X : TopCat.{u}) : C(Spaces.plus X,I) :=
  ⟨Sum.elim (fun _ => (1:I)) (fun _ => 0),
    continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩⟩

def coneGood (p : C(A,X)) : Good (space p) := by
  let d := scalar (plusMap p) (indicator X)
    ⟨fun z => min (σ z.1) (indicator A z.2),
      (unitInterval.continuous_symm.comp continuous_fst).min ((indicator A).continuous.comp continuous_snd)⟩
    (by intro a; change min (σ (0:I)) (indicator A a) = _; rw [unitInterval.symm_zero,min_eq_right (show indicator A a ≤ (1:I) from (indicator A a).property.2)]; cases a <;> rfl)
    (by intro a; change min (σ (1:I)) (indicator A a) = (0:I); simp)
    (fun t => min_eq_right (σ t).property.1)
  let f := plusMap p
  let F := Cofiber.family f ((coneInclusion f).hom.comp ⟨_,continuous_snd⟩)
    ((coneCylinder f).comp ⟨fun z => (up z.1 z.2.1,z.2.2),by unfold up; fun_prop⟩)
    (fun t a => (congrArg (fun s => coneCylinder f (s,a)) (up0 t)).trans (coneCylinder_zero f a))
    (fun t a => (congrArg (fun s => coneCylinder f (s,a)) (up1 t)).trans (coneCylinder_one f a))
    (fun t s => coneCylinder_point f _)
  have rad (x : I) (a : A) : (d (coneCylinder f (x,.inl a)) : I) = σ x :=
    min_eq_left (show σ x ≤ (1:I) from (σ x).property.2)
  refine ⟨d,F,?_,?_,?_,?_,?_⟩
  · intro z
    constructor
    · induction z using Cofiber.coneInd f with
      | l y =>
        cases y with
        | inl y => exact fun h => (one_ne_zero (α := I) h).elim
        | inr y => exact fun _ => rfl
      | r x a =>
        cases a with
        | inr a => exact fun _ => coneCylinder_point f x
        | inl a =>
          intro h
          have hx : σ x = 0 := (rad x a).symm.trans h
          have : x = 1 := by simpa using hx
          subst x
          exact coneCylinder_one f _
    · rintro (rfl : z = (space p).point)
      rfl
  · intro z
    induction z using Cofiber.coneInd f with
    | l y => rfl
    | r x a => exact congrArg (fun s => coneCylinder f (s,a)) (by simp [up,clipSelf] : up 0 x = x)
  · rintro t z (rfl : z = (space p).point)
    rfl
  · intro t z
    induction z using Cofiber.coneInd f with
    | l y => exact le_rfl
    | r x a =>
      cases a with
      | inr a => rw [show coneCylinder f (x,.inr a) = (space p).point from coneCylinder_point f x]; exact le_rfl
      | inl a =>
        change (d (coneCylinder f (up t x,.inl a)) : I) ≤ d (coneCylinder f (x,.inl a))
        rw [rad,rad]
        have h : x ≤ up t x := (clipSelf x).symm.le.trans (clipMono (by
          nlinarith [x.property.1,t.property.1]))
        exact sub_le_sub_left (show (x : ℝ) ≤ _ from h) _
  · intro z
    induction z using Cofiber.coneInd f with
    | l y =>
      cases y with
      | inr y => exact fun _ => rfl
      | inl y => exact fun h => (by norm_num : ¬ (1:ℝ) < 1/4) h |>.elim
    | r x a =>
      cases a with
      | inr a => exact fun _ => coneCylinder_point f _
      | inl a =>
        erw [rad]
        intro h
        change 1 - (x : ℝ) < 1/4 at h
        have e : up (σ x) x = 1 := by
          apply clipR
          change 1 ≤ (x : ℝ) + 2*(1-x)*x
          nlinarith [x.property.2]
        exact (congrArg (fun s => coneCylinder f (s,.inl a)) e).trans (coneCylinder_one f _)

def goodStage (p : C(A,X)) : ∀ j, Good (stage p j)
  | 0 => coneGood p
  | j+1 => suspGood (goodStage p j)

open Topology P202Specs.GoodPairQuotient
lemma closedBase (c : Good U) : IsClosed ({U.point} : Set U) := by
  rw [show ({U.point} : Set U) = {z | c.d z = 0} from Set.ext (fun z => (c.zero z).symm)]
  exact isClosed_eq c.d.continuous continuous_const

lemma embedding (c : Good U) : IsClosedEmbedding (coneInclusion (BasedMap.id U)) := by
  let f := BasedMap.id U
  let i := coneInclusion f
  have inj := Ordinary.coneInjective f
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨i.hom.continuous,inj,?_⟩
  intro s hs
  let q := Quot.mk (coneRel f)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
  apply isClosed_sum_iff.mpr
  constructor
  · change IsClosed (i ⁻¹' (i '' s))
    rwa [Set.preimage_image_eq _ inj]
  change IsClosed (coneCylinder f ⁻¹' (i '' s))
  have e : coneCylinder f ⁻¹' (i '' s) =
      ({z : I × U | z.1 = 0} ∩ (Prod.snd ⁻¹' s)) ∪
      (({z : I × U | z.1 = 1} ∪ (Prod.snd ⁻¹' {U.point})) ∩ Set.ofPred (fun _ => U.point ∈ s)) := by
    ext ⟨t,x⟩
    change (∃ y ∈ s, i y = coneCylinder f (t,x)) ↔
      (t = 0 ∧ x ∈ s) ∨ ((t = 1 ∨ x = U.point) ∧ U.point ∈ s)
    constructor
    · rintro ⟨y,hy,h⟩
      have hz := (Ordinary.cylMem f (t,x)).mp ⟨y,h⟩
      change t = 0 ∨ t = 1 ∨ x = U.point at hz
      rcases hz with rfl|rfl|rfl
      · exact .inl ⟨rfl,(show y = x from inj (h.trans (coneCylinder_zero f x))) ▸ hy⟩
      · exact .inr ⟨.inl rfl,(show y = U.point from inj (h.trans (coneCylinder_one f x))) ▸ hy⟩
      · exact .inr ⟨.inr rfl,(show y = U.point from inj (h.trans (coneCylinder_point f t))) ▸ hy⟩
    · rintro (⟨rfl,h⟩|⟨rfl|rfl,h⟩)
      · exact ⟨x,h,(coneCylinder_zero f x).symm⟩
      · exact ⟨_,h,(coneCylinder_one f x).symm⟩
      · exact ⟨_,h,(coneCylinder_point f t).symm⟩
  rw [e]
  exact ((isClosed_eq continuous_fst continuous_const).inter (hs.preimage continuous_snd)).union
    (((isClosed_eq continuous_fst continuous_const).union
      ((closedBase c).preimage continuous_snd)).inter isClosed_const)

lemma goodPair (c : Good U) : ∃ D : Data.{u}, D.pair = Ordinary.imagePair (BasedMap.id U) := by
  let f := BasedMap.id U
  let C := cylinder c
  let d := scalar f (.const _ 0) C.d (fun a => (C.zero _).mpr (.inl rfl))
    (fun a => (C.zero _).mpr (.inr (.inl rfl))) (fun t => (C.zero _).mpr (.inr (.inr rfl)))
  let g : C(I × I × U,I × U) := ⟨fun z => C.flow (z.1 * C.d z.2,z.2), by fun_prop⟩
  have fix (t : I) (z : I × U) (h : z ∈ ends U) : g (t,z) = z := by
    change C.flow (t * C.d z,z) = z
    rw [(C.zero z).mpr h,mul_zero,C.start]
  let F := Cofiber.family f ((coneInclusion f).hom.comp ⟨_,continuous_snd⟩)
    ((coneCylinder f).comp g)
    (fun t a => (congrArg (coneCylinder f) (fix t (0,a) (.inl rfl))).trans (coneCylinder_zero f a))
    (fun t a => (congrArg (coneCylinder f) (fix t (1,a) (.inr (.inl rfl)))).trans (coneCylinder_one f a))
    (fun t x => (congrArg (coneCylinder f) (fix t (x,U.point) (.inr (.inr rfl)))).trans
      (coneCylinder_point f x))
  let W := {z : mappingCone f | (d z : ℝ) < 1/4}
  have dec (t : I) (z : mappingCone f) : d (F (t,z)) ≤ d z := by
    induction z using Cofiber.coneInd f with
    | l => exact le_rfl
    | r x a => exact C.dec _ (x,a)
  let H : C(I × W,W) := ⟨fun z => ⟨F (z.1,z.2.val),
    lt_of_le_of_lt (show (d (F (z.1,z.2.val)) : ℝ) ≤ d z.2.val from dec _ _) z.2.property⟩,
    by fun_prop⟩
  refine ⟨⟨Ordinary.imagePair f,⟨_,U.point,rfl⟩,(embedding c).isClosed_range,W,
    isOpen_lt (by fun_prop) continuous_const,?_,H,?_,?_,?_⟩,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact (by norm_num : (0:ℝ) < 1/4)
  · rintro ⟨z,hz⟩
    apply Subtype.ext
    change F (0,z) = z
    induction z using Cofiber.coneInd f with
    | l => rfl
    | r x a =>
      apply congrArg (coneCylinder f)
      change C.flow (0 * C.d (x,a),(x,a)) = _
      rw [zero_mul,C.start]
  · rintro ⟨z,hz⟩
    change F (1,z) ∈ (Ordinary.imagePair f).subspace
    induction z using Cofiber.coneInd f with
    | l y => exact ⟨y,rfl⟩
    | r x a =>
      apply (Ordinary.cylMem f (g (1,x,a))).mpr
      change C.flow (1 * C.d (x,a),(x,a)) ∈ ends U
      rw [one_mul]
      exact C.hit _ hz
  · rintro t ⟨z,hz⟩ h
    apply Subtype.ext
    change F (t,z) = z
    obtain ⟨y,hy⟩ := h
    change coneInclusion f y = z at hy
    rw [← hy]
    rfl

open CategoryTheory.Limits P202Specs.SingularChains P202Specs.ChainLES
open private collapseFactor coneContract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

lemma quotientQuasi (D : Data.{u}) : QuasiIso (relativeMap sing (quotientPairMap D.pair)) := by
  let g := quotientPairMap D.pair
  have hn : QuasiIso (relativeMap (chainFunctor ℤ ℤ) g) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality ℤ D n)
  apply (quasiIso_iff_comp_left
    (P202.CohomologyExcisionMV.relativeExtensionIso ℤ D.pair).hom (relativeMap sing g)).mp
  rw [P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ g]
  infer_instance

lemma projectionQuasi (c : Good U) : QuasiIso (Ordinary.coneProjection (BasedMap.id U)) := by
  let f := BasedMap.id U
  obtain ⟨D,hD⟩ := goodPair c
  obtain ⟨e,he⟩ := Ordinary.coneCokernel f (embedding c).isEmbedding
  obtain ⟨a,ha⟩ := collapseFactor f
  have h := quotientQuasi D
  rw [hD] at h
  rw [← he]
  apply (quasiIso_iff_comp_left _ _).mpr
  let F := relativeFunctor sing
  change QuasiIso (F.map (Ordinary.collapseMap f))
  rw [← ha,F.map_comp]
  rw [quasiIso_iff]
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  rw [homologyMap_comp]
  have ha : IsIso (homologyMap (F.map a.hom) n) := (homologyMapIso (F.mapIso a) n).isIso_hom
  have hg : IsIso (homologyMap (F.map (quotientPairMap (Ordinary.imagePair f))) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp h n)
  infer_instance

abbrev seq (U : BasedSpace.{u}) := coneSeq (BasedMap.id U)

lemma exactSeq (U : BasedSpace.{u}) : (seq U).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let f := BasedMap.id U
  obtain ⟨r,hr⟩ := Ordinary.pushRetract (coneInclusion f) (Ordinary.coneInjective f) i
  exact (ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ i)) r hr (by
      change Epi ((HomologicalComplex.eval _ _ i).map
        (cokernel.π (OrdinarySpec.push (coneInclusion f))))
      infer_instance)).shortExact

lemma coneZero (U : BasedSpace.{u}) (n : ℤ) : IsZero ((seq U).X₂.homology n) := by
  let X := mappingCone (BasedMap.id U)
  let P := Ordinary.pt X
  let c : P ⟶ P := ⟨TopCat.ofHom (ContinuousMap.const _ X.point),fun _ _ => rfl⟩
  obtain ⟨H⟩ := coneContract U
  have hh : P202Specs.PrismHomotopy.PairHomotopy (𝟙 P) c :=
    ⟨H.toHomotopy, by rintro t ⟨x,hx⟩; exact (H.eq_fst t hx).trans hx⟩
  obtain ⟨_,_,h,_⟩ := JointTopology.Singular.relative ℤ ℤ hh
  have e := h.symm.homologyMap_eq n
  change homologyMap ((relativeFunctor sing).map (𝟙 P)) n =
    homologyMap (OrdinarySpec.push (.const X X)) n at e
  rw [CategoryTheory.Functor.map_id, Ordinary.push_const, homologyMap_id,homologyMap_zero] at e
  rw [IsZero.iff_id_eq_zero]
  exact e

def quotientIso (c : Good U) (n : ℤ) :
    (seq U).X₃.homology n ≅ R (suspension U) n := by
  have := projectionQuasi c
  exact asIso (homologyMap (Ordinary.coneProjection (BasedMap.id U)) n)

def desuspend (c : Good U) (n : ℤ) : R (suspension U) (n+1) ≅ R U n :=
  (quotientIso c (n+1)).symm ≪≫
    (exactSeq U).δIso (n+1) n (by simp) (coneZero U _) (coneZero U _)

lemma desuspend_natural (c : Good U) (d : Good V) (g : BasedMap U V) (n : ℤ) :
    ThomFamily.push (suspMap g) (n+1) ≫ (desuspend d n).hom =
      (desuspend c n).hom ≫ ThomFamily.push g n := by
  let i := BasedMap.id U
  let j := BasedMap.id V
  obtain ⟨_,φ,_,_,h₁,_,hp⟩ := Ordinary.coneMaps i j g g (fun _ => rfl)
  have hq := hp _ _ _ _ (Ordinary.coneBoundary i) (Ordinary.coneBoundary j)
    (Ordinary.coneProjection_eq i) (Ordinary.coneProjection_eq j)
  have sq : homologyMap φ.τ₃ (n+1) ≫ (quotientIso d (n+1)).hom =
      (quotientIso c (n+1)).hom ≫ ThomFamily.push (suspMap g) (n+1) := by
    exact (homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun f => homologyMap f (n+1)) hq).trans (homologyMap_comp _ _ _))
  have δ := HomologySequence.δ_naturality φ (exactSeq U) (exactSeq V) (n+1) n (by simp)
  rw [h₁] at δ
  apply (cancel_epi (quotientIso c (n+1)).hom).mp
  change _ ≫ _ ≫ (quotientIso d (n+1)).inv ≫ (exactSeq V).δ (n+1) n (by simp) =
    _ ≫ ((quotientIso c (n+1)).inv ≫ (exactSeq U).δ (n+1) n (by simp)) ≫ _
  rw [← Category.assoc, ← sq, Category.assoc, Iso.hom_inv_id_assoc]
  refine δ.symm.trans ?_
  exact (Category.assoc (quotientIso c (n+1)).hom
    ((quotientIso c (n+1)).inv ≫ (exactSeq U).δ (n+1) n (by simp))
    (ThomFamily.push g n)).symm.trans (congrArg (fun a => a ≫ ThomFamily.push g n)
      ((quotientIso c (n+1)).hom_inv_id_assoc ((exactSeq U).δ (n+1) n (by simp)))) |>.symm

def system : System.{u} where
  step p j n := desuspend (goodStage p j) n
  natural s j n := desuspend_natural (goodStage _ j) (goodStage _ j) (act s j) n

theorem suspensionGroups : ThomSuspensionSpec.suspensionGroups.{u} := by
  refine ⟨system,fun s j n => naturalShift system s j n,?_⟩
  intro hc hs A X p
  obtain ⟨m⟩ := models hc hs p
  refine ⟨m,fun j n => ?_⟩
  have : IsIso (ThomFamily.push (m.map j) (n+j)) := homeoIso (m.e j) (m.point j) _
  infer_instance

end IndexGeometry.TOP08.ThomSuspensionGroups
