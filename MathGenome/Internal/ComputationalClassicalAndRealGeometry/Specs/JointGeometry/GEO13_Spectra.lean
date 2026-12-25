import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Topology.Homeomorph.Lemmas

/-! Point-set constructions for sequential spectra. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace JointGeometry.Spectra.Specs

structure BasedSpace where
  space : TopCat.{u}
  point : space

instance : CoeSort BasedSpace.{u} (Type u) := ⟨fun X => X.space⟩
instance (X : BasedSpace) : TopologicalSpace X := X.space.str

def based (X : Type u) [TopologicalSpace X] (x : X) : BasedSpace.{u} := ⟨TopCat.of X, x⟩

structure BasedCW extends BasedSpace.{u} where
  hausdorff : T2Space toBasedSpace
  cells : Topology.CWComplex (Set.univ : Set toBasedSpace)
  pointCell : letI := cells
    ∃ i : Topology.CWComplex.cell (Set.univ : Set toBasedSpace) 0,
      point ∈ Topology.CWComplex.openCell (C := Set.univ) 0 i

structure BasedMap (X Y : BasedSpace.{u}) where
  hom : C(X, Y)
  point_eq : hom X.point = Y.point

instance {X Y : BasedSpace.{u}} : CoeFun (BasedMap X Y) (fun _ => X → Y) := ⟨fun f => f.hom⟩
attribute [simp] BasedMap.point_eq

@[ext] theorem BasedMap.ext {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

def BasedMap.id (X : BasedSpace.{u}) : BasedMap X X := ⟨ContinuousMap.id X, rfl⟩

def BasedMap.comp {X Y Z : BasedSpace.{u}} (g : BasedMap Y Z) (f : BasedMap X Y) :
    BasedMap X Z :=
  ⟨g.hom.comp f.hom, by rw [ContinuousMap.comp_apply, f.point_eq, g.point_eq]⟩

def BasedMap.const (X Y : BasedSpace.{u}) : BasedMap X Y :=
  ⟨ContinuousMap.const X Y.point, rfl⟩

def basedHomotopyClasses (X Y : BasedSpace.{u}) : Type u :=
  Quotient ({
    r := fun (f g : BasedMap X Y) => f.hom.HomotopicRel g.hom {X.point}
    iseqv := ⟨fun _ => ContinuousMap.HomotopicRel.refl _, fun h => h.symm,
      fun h k => h.trans k⟩ } : Setoid (BasedMap X Y))

/-- All elements of the designated subset become one point. -/
def collapseRel {A : Type u} (s : A → Prop) (a b : A) : Prop := s a ∧ s b

def smash (X Y : BasedSpace.{u}) : BasedSpace.{u} :=
  letI : TopologicalSpace (X × Y) := TopologicalSpace.compactlyGenerated.{u} (X × Y)
  based (Quot (collapseRel fun p : X × Y => p.1 = X.point ∨ p.2 = Y.point))
    (Quot.mk _ (X.point, Y.point))

def suspension (X : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quot (collapseRel fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point))
    (Quot.mk _ (0, X.point))

def suspMk (X : BasedSpace.{u}) (t : I) (x : X) : suspension X := Quot.mk _ (t, x)

theorem continuous_suspMk (X : BasedSpace.{u}) :
    Continuous (fun p : I × X => suspMk X p.1 p.2) := continuous_quot_mk

@[simp] theorem suspMk_eq_point {X : BasedSpace.{u}} {t : I} {x : X}
    (h : t = 0 ∨ t = 1 ∨ x = X.point) :
    suspMk X t x = (suspension X).point :=
  Quot.sound ⟨h, Or.inl rfl⟩

/-- Descend a map on the reduced cylinder to the suspension. -/
def suspDesc {X Y : BasedSpace.{u}} (f : C(I × X, Y))
    (h : ∀ p : I × X, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point → f p = Y.point) :
    BasedMap (suspension X) Y where
  hom := ⟨Quot.lift f (fun a b hab => (h a hab.1).trans (h b hab.2).symm),
    continuous_quot_lift _ f.continuous⟩
  point_eq := h (0, X.point) (Or.inl rfl)

@[simp] theorem suspDesc_mk {X Y : BasedSpace.{u}} (f : C(I × X, Y)) (h)
    (t : I) (x : X) : suspDesc f h (suspMk X t x) = f (t, x) := rfl

def suspMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedMap (suspension X) (suspension Y) :=
  suspDesc ⟨fun p => suspMk Y p.1 (f p.2),
    (continuous_suspMk Y).comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩
     (by
      rintro ⟨t, x⟩ (ht | ht | hx)
      · exact suspMk_eq_point (Or.inl ht)
      · exact suspMk_eq_point (Or.inr (Or.inl ht))
      · exact suspMk_eq_point (Or.inr (Or.inr (by change f x = _; exact (congrArg f hx).trans f.point_eq))))

@[simp] theorem suspMap_mk {X Y : BasedSpace.{u}} (f : BasedMap X Y) (t : I) (x : X) :
    suspMap f (suspMk X t x) = suspMk Y t (f x) := rfl

structure Spectrum where
  stage : ℕ → BasedSpace.{u}
  structureMap (n : ℕ) : BasedMap (suspension (stage n)) (stage (n + 1))

structure SpectrumMap (E F : Spectrum.{u}) where
  level (n : ℕ) : BasedMap (E.stage n) (F.stage n)
  commute (n : ℕ) (t : I) (x : E.stage n) :
    level (n + 1) (E.structureMap n (suspMk (E.stage n) t x)) =
      F.structureMap n (suspMk (F.stage n) t (level n x))

@[ext] theorem SpectrumMap.ext {E F : Spectrum.{u}} {f g : SpectrumMap E F}
    (h : ∀ n x, f.level n x = g.level n x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun n => BasedMap.ext (h n)

instance : Category Spectrum.{u} where
  Hom := SpectrumMap
  id E := ⟨fun n => BasedMap.id (E.stage n), fun _ _ _ => rfl⟩
  comp f g := ⟨fun n => (g.level n).comp (f.level n), fun n t x =>
    calc
      g.level (n + 1) (f.level (n + 1) ( _ )) = _ :=
        congrArg (g.level (n + 1)) (f.commute n t x)
      _ = _ := g.commute n t (f.level n x)⟩
  id_comp _ := SpectrumMap.ext fun _ _ => rfl
  comp_id _ := SpectrumMap.ext fun _ _ => rfl
  assoc _ _ _ := SpectrumMap.ext fun _ _ => rfl

def suspensionSpectrum (X : BasedSpace.{u}) : Spectrum.{u} where
  stage := Nat.rec X (fun _ Y => suspension Y)
  structureMap _ := BasedMap.id _

def zeroSpace : BasedSpace.{u} := based (PUnit : Type u) PUnit.unit

def forwardShift (E : Spectrum.{u}) : Spectrum.{u} where
  stage n := E.stage (n + 1)
  structureMap n := E.structureMap (n + 1)

def backwardShift (E : Spectrum.{u}) : Spectrum.{u} where
  stage
    | 0 => zeroSpace
    | n + 1 => E.stage n
  structureMap
    | 0 => BasedMap.const _ _
    | n + 1 => E.structureMap n

/-- For positive shifts drop initial levels, and for negative shifts insert point levels. -/
def shift (q : ℤ) (E : Spectrum.{u}) : Spectrum.{u} :=
  match q with
  | .ofNat n => forwardShift^[n] E
  | .negSucc n => backwardShift^[n + 1] E


abbrev CubicalLoop (n : ℕ) (X : BasedSpace.{u}) := GenLoop (Fin n) X X.point

def mapLoop {X Y : BasedSpace.{u}} (f : BasedMap X Y) {n : ℕ} (a : CubicalLoop n X) :
    CubicalLoop n Y :=
  ⟨f.hom.comp a.1, fun v hv => by
    change f.hom (a v) = _
    rw [GenLoop.boundary a v hv, f.point_eq]⟩

theorem mapLoop_homotopic {X Y : BasedSpace.{u}} (f : BasedMap X Y) {n : ℕ}
    {a b : CubicalLoop n X} (h : GenLoop.Homotopic a b) : GenLoop.Homotopic (mapLoop f a) (mapLoop f b) :=
  h.map (fun H => H.compContinuousMap f.hom)

theorem mapLoop_transAt {X Y : BasedSpace.{u}} (f : BasedMap X Y) {n : ℕ}
    (i : Fin n) (a b : CubicalLoop n X) :
    mapLoop f (GenLoop.transAt i a b) = GenLoop.transAt i (mapLoop f a) (mapLoop f b) := by
  apply GenLoop.ext
  intro v
  by_cases hv : (v i : ℝ) ≤ (2 : ℝ)⁻¹ <;>
    simp [mapLoop, GenLoop.transAt, GenLoop.copy, hv] <;> rfl

def piMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) (n : ℕ) :
    HomotopyGroup.Pi (n + 2) X X.point →* HomotopyGroup.Pi (n + 2) Y Y.point where
  toFun := Quotient.map (mapLoop f) (fun _ _ h => mapLoop_homotopic f h)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => f.point_eq)
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    let A := HomotopyGroup.Pi (n + 2) X X.point
    let B := HomotopyGroup.Pi (n + 2) Y Y.point
    let k : A → B := Quotient.map (mapLoop f) (fun _ _ h => mapLoop_homotopic f h)
    let qa : A := ⟦a⟧
    let qb : A := ⟦b⟧
    have hm : qa * qb = ⟦GenLoop.transAt 0 b a⟧ :=
      HomotopyGroup.mul_spec
    have hmap : k ⟦GenLoop.transAt 0 b a⟧ =
        (⟦GenLoop.transAt 0 (mapLoop f b) (mapLoop f a)⟧ : B) :=
      congrArg Quotient.mk' (mapLoop_transAt f 0 b a)
    have hmul : k qa * k qb = (⟦GenLoop.transAt 0 (mapLoop f b) (mapLoop f a)⟧ : B) :=
      HomotopyGroup.mul_spec (p := mapLoop f a) (q := mapLoop f b)
    exact (congrArg k hm).trans (hmap.trans hmul.symm)

theorem continuous_init (n : ℕ) :
    Continuous (fun v : Fin (n + 1) → I => (Fin.init v : Fin n → I)) :=
  continuous_pi fun i => continuous_apply i.castSucc

/-- Suspend a cubical representative in its new, last coordinate. -/
def suspendLoop {X : BasedSpace.{u}} {n : ℕ} (a : CubicalLoop n X) :
    CubicalLoop (n + 1) (suspension X) := by
  refine ⟨⟨fun v => suspMk X (v (Fin.last n)) (a (Fin.init v)), ?_⟩, ?_⟩
  · have h : Continuous (fun v : Fin (n + 1) → I => v (Fin.last n)) :=
      continuous_apply _
    exact (continuous_suspMk X).comp (h.prodMk (a.1.continuous.comp (continuous_init n)))
  · rintro v ⟨i, hi⟩
    change suspMk X (v (Fin.last n)) (a (Fin.init v)) = _
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact suspMk_eq_point (Or.inr (Or.inr (GenLoop.boundary a _ ⟨j, hi⟩)))
    · exact suspMk_eq_point (hi.imp_right Or.inl)

@[simp] theorem suspendLoop_apply {X : BasedSpace.{u}} {n : ℕ} (a : CubicalLoop n X)
    (v : Fin (n + 1) → I) :
    suspendLoop a v = suspMk X (v (Fin.last n)) (a (Fin.init v)) := rfl

theorem suspendLoop_homotopic {X : BasedSpace.{u}} {n : ℕ}
    {a b : CubicalLoop n X} (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (suspendLoop a) (suspendLoop b) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun p => suspMk X (p.2 (Fin.last n)) (H (p.1, Fin.init p.2))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · have h : Continuous (fun v : Fin (n + 1) → I => v (Fin.last n)) :=
      continuous_apply _
    exact (continuous_suspMk X).comp ((h.comp continuous_snd).prodMk
      (H.continuous.comp (continuous_fst.prodMk ((continuous_init n).comp continuous_snd))))
  · intro v
    change suspMk X (v (Fin.last n)) (H (0, Fin.init v)) = suspendLoop a v
    exact congrArg (suspMk X (v (Fin.last n))) (H.map_zero_left _)
  · intro v
    change suspMk X (v (Fin.last n)) (H (1, Fin.init v)) = suspendLoop b v
    exact congrArg (suspMk X (v (Fin.last n))) (H.map_one_left _)
  · rintro t v ⟨i, hi⟩
    change suspMk X (v (Fin.last n)) (H (t, Fin.init v)) = suspendLoop a v
    rw [suspendLoop_apply]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact congrArg (suspMk X (v (Fin.last n))) (H.eq_fst t ⟨j, hi⟩)
    · rw [suspMk_eq_point (hi.imp_right Or.inl), suspMk_eq_point (hi.imp_right Or.inl)]

theorem suspendLoop_transAt {X : BasedSpace.{u}} {n : ℕ}
    (i : Fin n) (a b : CubicalLoop n X) :
    suspendLoop (GenLoop.transAt i a b) =
      GenLoop.transAt i.castSucc (suspendLoop a) (suspendLoop b) := by
  apply GenLoop.ext
  intro v
  by_cases hv : (v i.castSucc : ℝ) ≤ (2 : ℝ)⁻¹ <;>
    simp [GenLoop.transAt, GenLoop.copy, Fin.init_update_castSucc, Fin.init, hv,
      Ne.symm (Fin.castSucc_ne_last i)]

def suspendPi (X : BasedSpace.{u}) (n : ℕ) :
    HomotopyGroup.Pi (n + 2) X X.point →*
      HomotopyGroup.Pi ((n + 1) + 2) (suspension X) (suspension X).point where
  toFun := Quotient.map suspendLoop (fun _ _ h => suspendLoop_homotopic h)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    exact suspMk_eq_point (Or.inr (Or.inr rfl))
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    let A := HomotopyGroup.Pi (n + 2) X X.point
    let B := HomotopyGroup.Pi ((n + 1) + 2) (suspension X) (suspension X).point
    let k : A → B := Quotient.map suspendLoop (fun _ _ h => suspendLoop_homotopic h)
    let i : Fin (n + 2) := 0
    let qa : A := ⟦a⟧
    let qb : A := ⟦b⟧
    have hm : qa * qb = ⟦GenLoop.transAt i b a⟧ :=
      HomotopyGroup.mul_spec
    have hmap : k ⟦GenLoop.transAt i b a⟧ =
        (⟦GenLoop.transAt i.castSucc (suspendLoop b) (suspendLoop a)⟧ : B) :=
      congrArg Quotient.mk' (suspendLoop_transAt i b a)
    have hmul : k qa * k qb =
        (⟦GenLoop.transAt i.castSucc (suspendLoop b) (suspendLoop a)⟧ : B) :=
      HomotopyGroup.mul_spec (p := suspendLoop a) (q := suspendLoop b)
    exact (congrArg k hm).trans (hmap.trans hmul.symm)

def tailStart (j : ℤ) : ℕ := (2 - j).toNat

def excessDegree (j : ℤ) : ℕ := (j - 2).toNat

theorem tail_degree (j : ℤ) (n : ℕ) :
    j + (tailStart j + n : ℕ) = (excessDegree j + n + 2 : ℕ) := by
  unfold tailStart excessDegree
  omega

def stablePiDiagram (E : Spectrum.{u}) (j : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  let stage (n : ℕ) := E.stage (tailStart j + n)
  Functor.ofSequence (X := fun n => AddCommGrpCat.of
    (Additive (HomotopyGroup.Pi (excessDegree j + n + 2) (stage n) (stage n).point)))
    (fun n => AddCommGrpCat.ofHom
      ((piMap (E.structureMap (tailStart j + n)) (excessDegree j + n + 1)).comp
        (suspendPi (stage n) (excessDegree j + n))).toAdditive)

def stablePi (E : Spectrum.{u}) (j : ℤ) : AddCommGrpCat.{u} :=
  colimit (stablePiDiagram E j)

def stablePiNatTrans {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    stablePiDiagram E j ⟶ stablePiDiagram F j :=
  NatTrans.ofSequence
    (fun n => AddCommGrpCat.ofHom (piMap (f.level (tailStart j + n)) (excessDegree j + n)).toAdditive)
    (by
      intro n
      unfold stablePiDiagram
      simp only [Functor.ofSequence_map_homOfLE_succ]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨a⟩
      apply congrArg Quotient.mk'
      apply GenLoop.ext
      intro v
      exact f.commute (tailStart j + n) (v (Fin.last _)) (a (Fin.init v)))

def stablePiMap {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    stablePi E j ⟶ stablePi F j :=
  colimMap (stablePiNatTrans f j)

/-- Stable homotopy is functorial on strict maps of sequential spectra. -/
def stablePiFunctor (j : ℤ) : Spectrum.{u} ⥤ AddCommGrpCat.{u} where
  obj E := stablePi E j
  map f := stablePiMap f j
  map_id E := by
    have h : stablePiNatTrans (𝟙 E) j = 𝟙 _ := by
      apply NatTrans.ext
      funext n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨a⟩
      apply congrArg Quotient.mk'
      exact GenLoop.ext _ _ fun _ => rfl
    change colim.map (stablePiNatTrans (𝟙 E) j) = 𝟙 (colim.obj (stablePiDiagram E j))
    rw [h]
    exact colim.map_id _
  map_comp f g := by
    have h : stablePiNatTrans (f ≫ g) j = stablePiNatTrans f j ≫ stablePiNatTrans g j := by
      apply NatTrans.ext
      funext n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨a⟩
      apply congrArg Quotient.mk'
      exact GenLoop.ext _ _ fun _ => rfl
    change colim.map (stablePiNatTrans (f ≫ g) j) = _
    rw [h, Functor.map_comp]
    rfl

def stableEquivalence : MorphismProperty Spectrum.{u} :=
  fun _ _ f => ∀ j : ℤ, IsIso (stablePiMap f j)

/-- Lifting along a quotient in the second variable is continuous with an interval parameter. -/
def liftInterval {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {r : A → A → Prop}
    (f : C(I × A, B)) (h : ∀ t a b, r a b → f (t, a) = f (t, b)) :
    C(I × Quot r, B) :=
  ⟨fun p => Quot.lift (fun a => f (p.1, a)) (h p.1) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right f.continuous⟩

def wedgeRel {J : Type u} (X : J → BasedSpace.{u}) :
    (PUnit ⊕ Σ i, X i) → (PUnit ⊕ Σ i, X i) → Prop :=
  fun a b => ∃ i, a = Sum.inr ⟨i, (X i).point⟩ ∧ b = Sum.inl PUnit.unit

def wedgeSpace {J : Type u} (X : J → BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quot (wedgeRel X)) (Quot.mk _ (Sum.inl PUnit.unit))

def wedgeInclusion {J : Type u} (X : J → BasedSpace.{u}) (i : J) :
    BasedMap (X i) (wedgeSpace X) where
  hom := ⟨fun x => Quot.mk (wedgeRel X) (Sum.inr ⟨i, x⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩
  point_eq := Quot.sound ⟨i, rfl, rfl⟩

def wedgeInterval {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : ∀ i, BasedMap (suspension (X i)) Y) : C(I × wedgeSpace X, Y) := by
  let g : ∀ i, C(I × X i, Y) := fun i =>
    ⟨fun p => f i (suspMk (X i) p.1 p.2), (f i).hom.continuous.comp (continuous_suspMk (X i))⟩
  let k : C(I × (Σ i, X i), Y) :=
    ⟨fun p => g p.2.1 (p.1, p.2.2), by
      have h : Continuous (fun p : (Σ i, X i) × I => g p.1.1 (p.2, p.1.2)) :=
        let m : (Σ i, X i × I) → Y := fun p => g p.1 (p.2.2, p.2.1)
        ((continuous_sigma (f := m) fun i => (g i).continuous.comp continuous_swap).comp
          Homeomorph.sigmaProdDistrib.continuous).congr (by rintro ⟨⟨i, x⟩, t⟩; rfl)
      exact h.comp continuous_swap⟩
  let l : C(I × (PUnit ⊕ Σ i, X i), Y) :=
    ⟨fun p => p.2.elim (fun _ => Y.point) (fun q => k (p.1, q)), by
      exact ((continuous_sumElim.2 ⟨continuous_const (y := Y.point), k.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x | x⟩ <;> rfl)⟩
  exact liftInterval l (by
    rintro t _ _ ⟨i, rfl, rfl⟩
    change f i (suspMk (X i) t (X i).point) = Y.point
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact (f i).point_eq)

def wedgeStructure {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (f : ∀ i, BasedMap (suspension (X i)) Y) : BasedMap (suspension (wedgeSpace X)) Y :=
  suspDesc (wedgeInterval f) (by
    rintro ⟨t, x⟩ h
    rcases h with ht | ht | hx
    · change t = 0 at ht
      subst t
      refine Quot.inductionOn x ?_
      rintro (_ | ⟨i, x⟩)
      · rfl
      · change f i (suspMk (X i) 0 x) = Y.point
        rw [suspMk_eq_point (Or.inl rfl)]
        exact (f i).point_eq
    · change t = 1 at ht
      subst t
      refine Quot.inductionOn x ?_
      rintro (_ | ⟨i, x⟩)
      · rfl
      · change f i (suspMk (X i) 1 x) = Y.point
        rw [suspMk_eq_point (Or.inr (Or.inl rfl))]
        exact (f i).point_eq
    · change x = (wedgeSpace X).point at hx
      subst x
      rfl)

def wedge {J : Type u} (E : J → Spectrum.{u}) : Spectrum.{u} where
  stage n := wedgeSpace fun i => (E i).stage n
  structureMap n := wedgeStructure fun i =>
    (wedgeInclusion (fun j => (E j).stage (n + 1)) i).comp ((E i).structureMap n)

def wedgeSummand {J : Type u} (E : J → Spectrum.{u}) (i : J) : E i ⟶ wedge E where
  level n := wedgeInclusion (fun j => (E j).stage n) i
  commute _ _ _ := rfl

/-- Relations for gluing the reduced cone to the target of a based map. -/
inductive coneRel {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Y ⊕ (I × X) → Y ⊕ (I × X) → Prop
  | bottom (x : X) : coneRel f (.inr (0, x)) (.inl (f x))
  | top (x : X) : coneRel f (.inr (1, x)) (.inl Y.point)
  | base (t : I) : coneRel f (.inr (t, X.point)) (.inl Y.point)

def mappingCone {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedSpace.{u} :=
  based (Quot (coneRel f)) (Quot.mk _ (Sum.inl Y.point))

def coneInclusion {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedMap Y (mappingCone f) :=
  ⟨⟨fun y => Quot.mk (coneRel f) (.inl y), continuous_quot_mk.comp continuous_inl⟩, rfl⟩

def coneCylinder {X Y : BasedSpace.{u}} (f : BasedMap X Y) : C(I × X, mappingCone f) :=
  ⟨fun p => Quot.mk (coneRel f) (.inr p), continuous_quot_mk.comp continuous_inr⟩

@[simp] theorem coneCylinder_zero {X Y : BasedSpace.{u}} (f : BasedMap X Y) (x : X) :
    coneCylinder f (0, x) = coneInclusion f (f x) := Quot.sound (.bottom x)

@[simp] theorem coneCylinder_one {X Y : BasedSpace.{u}} (f : BasedMap X Y) (x : X) :
    coneCylinder f (1, x) = (mappingCone f).point := Quot.sound (.top x)

@[simp] theorem coneCylinder_point {X Y : BasedSpace.{u}} (f : BasedMap X Y) (t : I) :
    coneCylinder f (t, X.point) = (mappingCone f).point := Quot.sound (.base t)

def coneInterval {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    C(I × mappingCone (f.level n), mappingCone (f.level (n + 1))) := by
  let g := f.level (n + 1)
  let a : C(I × F.stage n, mappingCone g) :=
    ⟨fun p => coneInclusion g (F.structureMap n (suspMk (F.stage n) p.1 p.2)),
     (coneInclusion g).hom.continuous.comp
       ((F.structureMap n).hom.continuous.comp (continuous_suspMk _))⟩
  let b : C(I × (I × E.stage n), mappingCone g) :=
    ⟨fun p => coneCylinder g (p.2.1, E.structureMap n (suspMk (E.stage n) p.1 p.2.2)),
     (coneCylinder g).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
       ((E.structureMap n).hom.continuous.comp ((continuous_suspMk _).comp
         (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))⟩
  let c : C(I × (F.stage n ⊕ (I × E.stage n)), mappingCone g) :=
    ⟨fun p => p.2.elim (fun y => a (p.1, y)) (fun q => b (p.1, q)),
      ((continuous_sumElim.2 ⟨a.continuous, b.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x | x⟩ <;> rfl)⟩
  exact liftInterval c (by
    intro t _ _ h
    cases h with
    | bottom x =>
      change coneCylinder g (0, E.structureMap n (suspMk _ t x)) =
        coneInclusion g (F.structureMap n (suspMk _ t (f.level n x)))
      rw [coneCylinder_zero, f.commute]
    | top x =>
      change coneCylinder g (1, E.structureMap n (suspMk _ t x)) =
        coneInclusion g (F.structureMap n (suspMk _ t (F.stage n).point))
      rw [coneCylinder_one, suspMk_eq_point (Or.inr (Or.inr rfl)), (F.structureMap n).point_eq]
      rfl
    | base s =>
      change coneCylinder g (s, E.structureMap n (suspMk _ t (E.stage n).point)) =
        coneInclusion g (F.structureMap n (suspMk _ t (F.stage n).point))
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), suspMk_eq_point (Or.inr (Or.inr rfl)),
        (E.structureMap n).point_eq, (F.structureMap n).point_eq, coneCylinder_point]
      rfl)

theorem coneInterval_endpoint {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ)
    (t : I) (h : t = 0 ∨ t = 1) (z : mappingCone (f.level n)) :
    coneInterval f n (t, z) = (mappingCone (f.level (n + 1))).point := by
  let g := f.level (n + 1)
  refine Quot.inductionOn z ?_
  rintro (y | ⟨s, x⟩)
  · change coneInclusion g (F.structureMap n (suspMk _ t y)) = _
    rw [suspMk_eq_point (h.imp_right Or.inl), (F.structureMap n).point_eq]
    rfl
  · change coneCylinder g (s, E.structureMap n (suspMk _ t x)) = _
    rw [suspMk_eq_point (h.imp_right Or.inl), (E.structureMap n).point_eq, coneCylinder_point]

def mappingCofiber {E F : Spectrum.{u}} (f : E ⟶ F) : Spectrum.{u} where
  stage n := mappingCone (f.level n)
  structureMap n := suspDesc (coneInterval f n) (by
    rintro ⟨t, z⟩ (h | h | h)
    · exact coneInterval_endpoint f n t (Or.inl h) z
    · exact coneInterval_endpoint f n t (Or.inr h) z
    · change z = (mappingCone (f.level n)).point at h
      subst z
      change coneInclusion (f.level (n + 1))
        (F.structureMap n (suspMk _ t (F.stage n).point)) = _
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), (F.structureMap n).point_eq]
      rfl)

def cofiberInclusion {E F : Spectrum.{u}} (f : E ⟶ F) : F ⟶ mappingCofiber f where
  level n := coneInclusion (f.level n)
  commute _ _ _ := rfl

section CompactlyGenerated

open TopologicalSpace Topology

variable {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

/-- The equalizer test for the weak Hausdorff condition on a compactly generated space. -/
def WeakHausdorff (A : Type*) [TopologicalSpace A] : Prop :=
  ∀ (K : CompHaus.{u}) (a b : C(K, A)), IsClosed {x | a x = b x}

theorem weakHausdorff_of_t2 [T2Space A] : WeakHausdorff.{u} A :=
  fun _ a b => isClosed_eq a.continuous b.continuous

def IsCGWH (X : BasedSpace.{u}) : Prop :=
  UCompactlyGeneratedSpace.{u} X ∧ WeakHausdorff.{u} X

private def probeEval (A : Type*) [TopologicalSpace A]
    (i : Σ K : CompHaus.{u}, C(K, A)) (x : i.1) : A := i.2 x

private theorem probeEval_quotient (A : Type*) [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A] :
    IsQuotientMap (fun p : Σ i : (Σ K : CompHaus.{u}, C(K, A)), i.1 => probeEval A p.1 p.2) := by
  constructor
  · exact ⟨eq_compactlyGenerated⟩
  · intro x
    exact ⟨⟨⟨CompHaus.of PUnit.{u+1}, ContinuousMap.const _ x⟩, PUnit.unit⟩, rfl⟩

private theorem compactlyGenerated_prod_compact [UCompactlyGeneratedSpace.{u} A]
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    UCompactlyGeneratedSpace.{u} (A × K) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro D _ f hf
  apply (probeEval_quotient A).continuous_lift_prod_left
  apply ((continuous_sigma (f := fun p : Σ i : (Σ K : CompHaus.{u}, C(K, A)), i.1 × K =>
      f (probeEval A p.1 p.2.1, p.2.2)) fun i => ?_).comp
        Homeomorph.sigmaProdDistrib.continuous).congr
  · rintro ⟨⟨i, x⟩, y⟩
    rfl
  · exact hf (CompHaus.of (i.1 × K))
      ⟨fun p => (i.2 p.1, p.2), (i.2.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem compactlyGenerated_interval_prod [UCompactlyGeneratedSpace.{u} A] :
    UCompactlyGeneratedSpace.{u} (I × A) := by
  let K := ULift.{u} I
  let : UCompactlyGeneratedSpace.{u} (A × K) := compactlyGenerated_prod_compact K
  let e : A × K ≃ₜ I × A := (Homeomorph.prodCongr (Homeomorph.refl A) Homeomorph.ulift).trans
    (Homeomorph.prodComm A I)
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

private theorem continuous_to_kification {K : CompHaus.{u}} (g : C(K, A)) :
    Continuous[inferInstance, compactlyGenerated.{u} A] g :=
  (@continuous_sigma_iff _ _ _ _ (compactlyGenerated.{u} A)
    (fun p : Σ i : (Σ L : CompHaus.{u}, C(L, A)), i.1 => probeEval A p.1 p.2)).1
      continuous_coinduced_rng ⟨K, g⟩

private theorem continuous_from_kification_id :
    Continuous[compactlyGenerated.{u} A, inferInstance] (id : A → A) :=
  continuous_from_compactlyGenerated _ fun _ g => g.continuous

private theorem compactlyGenerated_kification :
    @UCompactlyGeneratedSpace.{u} A (compactlyGenerated.{u} A) := by
  let t : TopologicalSpace A := inferInstance
  let := compactlyGenerated.{u} A
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro D _ f h
  exact @continuous_from_compactlyGenerated A D t _ f (fun K g =>
    h K ⟨g, @continuous_to_kification A t K g⟩)

private theorem continuous_kprod_test [UCompactlyGeneratedSpace.{u} A]
    {f : A × B → D} (hf : Continuous[compactlyGenerated.{u} (A × B), inferInstance] f)
    (K : CompHaus.{u}) (g : C(K, B)) :
    Continuous (fun p : A × K => f (p.1, g p.2)) := by
  let := compactlyGenerated_prod_compact (A := A) K
  apply continuous_from_uCompactlyGeneratedSpace _
  intro L h
  let hg : C(L, A × B) := ⟨fun p => ((h p).1, g (h p).2),
    (continuous_fst.comp h.continuous).prodMk (g.continuous.comp (continuous_snd.comp h.continuous))⟩
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (A × B)) _ _ _ hf
    (continuous_to_kification hg)

private theorem continuous_kprod_lift_left [UCompactlyGeneratedSpace.{u} A]
    {A' : Type*} [TopologicalSpace A'] {q : A → A'} (hq : IsQuotientMap q)
    {f : A' × B → D}
    (hf : Continuous[compactlyGenerated.{u} (A × B), inferInstance] (fun p => f (q p.1, p.2))) :
    Continuous[compactlyGenerated.{u} (A' × B), inferInstance] f := by
  apply continuous_from_compactlyGenerated
  intro K g
  let b : C(K, B) := ⟨fun p => (g p).2, continuous_snd.comp g.continuous⟩
  have h : Continuous (fun p : A' × K => f (p.1, b p.2)) :=
    hq.continuous_lift_prod_left (continuous_kprod_test hf K b)
  exact h.comp ((continuous_fst.comp g.continuous).prodMk continuous_id)

private theorem continuous_kprod_swap :
    Continuous[compactlyGenerated.{u} (A × B), compactlyGenerated.{u} (B × A)] Prod.swap :=
  @continuous_from_compactlyGenerated (A × B) (B × A) _ (compactlyGenerated.{u} (B × A))
    _ fun K g => @continuous_to_kification (B × A) _ K ⟨Prod.swap ∘ g, continuous_swap.comp g.continuous⟩

private theorem continuous_kprod_lift_right [UCompactlyGeneratedSpace.{u} B]
    {B' : Type*} [TopologicalSpace B'] {q : B → B'} (hq : IsQuotientMap q)
    {f : A × B' → D}
    (hf : Continuous[compactlyGenerated.{u} (A × B), inferInstance] (fun p => f (p.1, q p.2))) :
    Continuous[compactlyGenerated.{u} (A × B'), inferInstance] f :=
  @Continuous.comp _ _ _ (compactlyGenerated.{u} (A × B')) (compactlyGenerated.{u} (B' × A)) _ _ _
    (continuous_kprod_lift_left hq (f := f ∘ Prod.swap)
      (@Continuous.comp _ _ _ (compactlyGenerated.{u} (B × A))
        (compactlyGenerated.{u} (A × B)) _ _ _ hf continuous_kprod_swap))
    continuous_kprod_swap

private theorem continuous_kprod_map {q : A → D}
    (hq : Continuous q) :
    Continuous[compactlyGenerated.{u} (A × A), compactlyGenerated.{u} (D × D)]
      (fun p => (q p.1, q p.2)) :=
  @continuous_from_compactlyGenerated (A × A) (D × D) _ (compactlyGenerated.{u} (D × D))
    _ fun K g => @continuous_to_kification (D × D) _ K ⟨fun k => (q (g k).1, q (g k).2),
      (hq.comp (continuous_fst.comp g.continuous)).prodMk
        (hq.comp (continuous_snd.comp g.continuous))⟩

private theorem kprod_coinduced [UCompactlyGeneratedSpace.{u} A] {q : A → D}
    (hq : IsQuotientMap q) :
    compactlyGenerated.{u} (D × D) =
      coinduced (fun p : A × A => (q p.1, q p.2)) (compactlyGenerated.{u} (A × A)) := by
  let q₂ : A × A → D × D := fun p => (q p.1, q p.2)
  have h₁ : coinduced q₂ (compactlyGenerated.{u} (A × A)) ≤ compactlyGenerated.{u} (D × D) :=
    continuous_iff_coinduced_le.mp (continuous_kprod_map hq.continuous)
  have h₂ : compactlyGenerated.{u} (D × D) ≤ coinduced q₂ (compactlyGenerated.{u} (A × A)) := by
    apply continuous_id_iff_le.mp
    exact @continuous_kprod_lift_left A D (D × D) _ _
      (coinduced q₂ (compactlyGenerated.{u} (A × A))) _ D _ q hq id
      (@continuous_kprod_lift_right A A (D × D) _ _
        (coinduced q₂ (compactlyGenerated.{u} (A × A))) _ D _ q hq
        (fun p => (q p.1, p.2))
        (@continuous_coinduced_rng _ _ q₂ (compactlyGenerated.{u} (A × A))))
  exact le_antisymm h₂ h₁

private theorem weakHausdorff_quotient [UCompactlyGeneratedSpace.{u} A]
    {q : A → B} (hq : IsQuotientMap q)
    (h : ∀ (K : CompHaus.{u}) (a b : C(K, A)), IsClosed {p | q (a p) = q (b p)}) :
    WeakHausdorff.{u} B := by
  have hc : @IsClosed (A × A) (compactlyGenerated.{u} (A × A)) {p | q p.1 = q p.2} := by
    refine @UCompactlyGeneratedSpace.isClosed (A × A) (compactlyGenerated.{u} (A × A))
      (@compactlyGenerated_kification.{u} (A × A) instTopologicalSpaceProd) _ ?_
    intro K g
    have hg := @Continuous.comp _ _ _ _ (@compactlyGenerated.{u} (A × A) instTopologicalSpaceProd)
      instTopologicalSpaceProd (fun x => g x) id
      (@continuous_from_kification_id (A × A) instTopologicalSpaceProd)
      (@ContinuousMap.continuous K (A × A) _ (compactlyGenerated.{u} (A × A)) g)
    exact h K ⟨fun p => (g p).1, continuous_fst.comp hg⟩
      ⟨fun p => (g p).2, continuous_snd.comp hg⟩
  have hd : @IsClosed (B × B) (compactlyGenerated.{u} (B × B)) {p | p.1 = p.2} := by
    rw [kprod_coinduced hq, isClosed_coinduced]
    exact hc
  intro K a b
  exact @IsClosed.preimage K (B × B) _ (compactlyGenerated.{u} (B × B)) _ 
    (@continuous_to_kification (B × B) _ K (a.prodMk b)) _ hd


private def ClosedOnProbes (r : A → A → Prop) : Prop :=
  ∀ (K : CompHaus.{u}) (a b : C(K, A)), IsClosed {p | r (a p) (b p)}

/-- The intersection of closed equivalence relations. -/
private def hausdorffRelation (A : Type u) [TopologicalSpace A] : Setoid A where
  r a b := ∀ r : Setoid A, ClosedOnProbes.{u} r.r → r.r a b
  iseqv := ⟨fun a r _ => r.refl a, fun h r hr => r.symm (h r hr),
    fun h k r hr => r.trans (h r hr) (k r hr)⟩

private theorem hausdorffRelation_closed (A : Type u) [TopologicalSpace A] :
    ClosedOnProbes.{u} (hausdorffRelation A).r := by
  intro K a b
  let S := {r : Setoid A // ClosedOnProbes.{u} r.r}
  have h : {p | (hausdorffRelation A).r (a p) (b p)} =
      ⋂ r : S, {p | r.val.r (a p) (b p)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hp r => hp r.val r.prop, fun hp r hr => hp ⟨r, hr⟩⟩
  rw [h]
  exact isClosed_iInter fun r => r.prop K a b

def weakHausdorffReflection (X : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quotient (hausdorffRelation X)) (Quotient.mk (hausdorffRelation X) X.point)

private def reflectionMap (X : BasedSpace.{u}) : BasedMap X (weakHausdorffReflection X) :=
  ⟨⟨Quotient.mk (hausdorffRelation X), continuous_quotient_mk'⟩, rfl⟩

private theorem reflection_compatible {X Y : BasedSpace.{u}} (hY : WeakHausdorff.{u} Y)
    (f : C(X, Y)) {a b : X} (h : (hausdorffRelation X).r a b) : f a = f b :=
  h (Setoid.ker f) fun K g k => hY K (f.comp g) (f.comp k)

theorem weakHausdorffReflection_isCGWH {X : BasedSpace.{u}}
    (hX : UCompactlyGeneratedSpace.{u} X) : IsCGWH (weakHausdorffReflection X) := by
  let := hX
  refine ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (Quotient (hausdorffRelation X))), ?_⟩
  exact weakHausdorff_quotient (q := Quotient.mk (hausdorffRelation X))
    isQuotientMap_quotient_mk' fun K a b => by
      convert hausdorffRelation_closed X K a b using 1
      ext p
      exact Quotient.eq

private theorem compactlyGenerated_quot [UCompactlyGeneratedSpace.{u} A] (r : A → A → Prop) :
    UCompactlyGeneratedSpace.{u} (Quot r) :=
  uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

private theorem weakHausdorff_prod (hA : WeakHausdorff.{u} A) (hB : WeakHausdorff.{u} B) :
    WeakHausdorff.{u} (A × B) := by
  intro K a b
  convert (hA K ⟨fun p => (a p).1, continuous_fst.comp a.continuous⟩
      ⟨fun p => (b p).1, continuous_fst.comp b.continuous⟩).inter
    (hB K ⟨fun p => (a p).2, continuous_snd.comp a.continuous⟩
      ⟨fun p => (b p).2, continuous_snd.comp b.continuous⟩) using 1
  ext p
  exact Prod.ext_iff

theorem basedCW_isCGWH (X : BasedCW.{u}) : IsCGWH X.toBasedSpace := by
  let := X.hausdorff
  let := X.cells
  refine ⟨uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_, weakHausdorff_of_t2⟩
  apply Topology.CWComplex.closed' s (Set.subset_univ s)
  intro n j
  let disk := Metric.closedBall (0 : Fin n → ℝ) 1
  let : CompactSpace disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : C(ULift.{u} disk, X.toBasedSpace) :=
    ⟨fun x => Topology.CWComplex.map n j x.down.val,
      (continuousOn_iff_continuous_domRestrict.mp (Topology.CWComplex.continuousOn n j)).comp
        continuous_uliftDown⟩
  have hc := (hs (CompHaus.of (ULift.{u} disk)) g).isCompact.image g.continuous
  convert hc.isClosed using 1
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    exact ⟨ULift.up ⟨z, hz⟩, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.down.val, z.down.property, rfl⟩

omit [TopologicalSpace A] in
private theorem eq_collapse (s : A → Prop) (a b : A) :
    Quot.mk (collapseRel s) a = Quot.mk (collapseRel s) b ↔ a = b ∨ s a ∧ s b := by
  constructor
  · intro h
    have he := Quot.eqvGen_exact h
    clear h
    induction he with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ab
      · exact ih₂
      rcases ih₂ with rfl | bc
      · exact Or.inr ab
      exact Or.inr ⟨ab.1, bc.2⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

private theorem collapse_isCGWH [UCompactlyGeneratedSpace.{u} A] (hA : WeakHausdorff.{u} A)
    {s : A → Prop} (hs : IsClosed {x | s x}) :
    UCompactlyGeneratedSpace.{u} (Quot (collapseRel s)) ∧
      WeakHausdorff.{u} (Quot (collapseRel s)) := by
  refine ⟨compactlyGenerated_quot _, weakHausdorff_quotient isQuotientMap_quot_mk ?_⟩
  intro K a b
  convert (hA K a b).union ((hs.preimage a.continuous).inter (hs.preimage b.continuous)) using 1
  ext p
  exact eq_collapse s (a p) (b p)

private theorem isClosed_point (hA : WeakHausdorff.{u} A)
    [UCompactlyGeneratedSpace.{u} A] (a : A) : IsClosed {x | x = a} :=
  UCompactlyGeneratedSpace.isClosed fun K f => hA K f (ContinuousMap.const K a)

theorem suspension_isCGWH (X : BasedSpace.{u}) (hX : IsCGWH X) :
    IsCGWH (suspension X) := by
  let := hX.1
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  exact collapse_isCGWH (weakHausdorff_prod weakHausdorff_of_t2 hX.2)
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_point hX.2 X.point).preimage continuous_snd)))

private theorem wedgeSpace_isCG {J : Type u} (X : J → BasedSpace.{u})
    (hX : ∀ i, UCompactlyGeneratedSpace.{u} (X i)) :
    UCompactlyGeneratedSpace.{u} (wedgeSpace X) := by
  let : ∀ i, UCompactlyGeneratedSpace.{u} (X i) := hX
  let : UCompactlyGeneratedSpace.{u} (Σ i, X i) := inferInstance
  let : UCompactlyGeneratedSpace.{u} (PUnit.{u+1} ⊕ Σ i, X i) := inferInstance
  exact compactlyGenerated_quot (wedgeRel X)

private theorem mappingCone_isCG {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hX : UCompactlyGeneratedSpace.{u} X) (hY : UCompactlyGeneratedSpace.{u} Y) :
    UCompactlyGeneratedSpace.{u} (mappingCone f) := by
  let := hX
  let := hY
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{u} (Y ⊕ (I × X)) := inferInstance
  exact compactlyGenerated_quot (coneRel f)


/-- The quotient maps to every weak Hausdorff target through its universal factor. -/
def reflectionDesc {X Y : BasedSpace.{u}} (hY : WeakHausdorff.{u} Y)
    (f : BasedMap X Y) : BasedMap (weakHausdorffReflection X) Y :=
  ⟨⟨Quotient.lift f (fun _ _ h => reflection_compatible hY f.hom h),
    f.hom.continuous.quotient_lift (fun _ _ h => reflection_compatible hY f.hom h)⟩,
    f.point_eq⟩

@[simp] theorem reflectionDesc_apply {X Y : BasedSpace.{u}} (hY : WeakHausdorff.{u} Y)
    (f : BasedMap X Y) (x : X) :
    reflectionDesc hY f (reflectionMap X x) = f x := rfl

theorem reflectionDesc_unique {X Y : BasedSpace.{u}} (hY : WeakHausdorff.{u} Y)
    (f : BasedMap X Y) (g : BasedMap (weakHausdorffReflection X) Y)
    (h : ∀ x, g (reflectionMap X x) = f x) : g = reflectionDesc hY f := by
  apply BasedMap.ext
  intro x
  exact Quotient.inductionOn x h

private theorem weakHausdorff_kification (h : WeakHausdorff.{u} A) :
    @WeakHausdorff.{u} A (compactlyGenerated.{u} A) := by
  intro K a b
  let intoOriginal (g : @ContinuousMap K A _ (compactlyGenerated.{u} A)) : C(K, A) :=
    ⟨fun k => g k, @Continuous.comp _ _ _ _ (compactlyGenerated.{u} A) _ (fun k => g k) id
      continuous_from_kification_id (@ContinuousMap.continuous K A _ (compactlyGenerated.{u} A) g)⟩
  exact h K (intoOriginal a) (intoOriginal b)

theorem smash_isCGWH (X Y : BasedSpace.{u}) (hX : IsCGWH X) (hY : IsCGWH Y) :
    IsCGWH (smash X Y) := by
  let t : TopologicalSpace (X × Y) := instTopologicalSpaceProd
  let t' := @compactlyGenerated.{u} (X × Y) t
  have hXY : @WeakHausdorff.{u} (X × Y) t' :=
    @weakHausdorff_kification (X × Y) t (@weakHausdorff_prod X Y _ _ hX.2 hY.2)
  let : TopologicalSpace (X × Y) := t'
  let : UCompactlyGeneratedSpace.{u} (X × Y) := @compactlyGenerated_kification.{u} _ t
  let := hX.1
  let := hY.1
  have hpre : @Continuous (X × Y) (X × Y) inferInstance t id :=
    @continuous_from_kification_id _ t
  have hfst : Continuous (fun p : X × Y => p.1) :=
    @Continuous.comp _ _ _ _ t _ id Prod.fst continuous_fst hpre
  have hsnd : Continuous (fun p : X × Y => p.2) :=
    @Continuous.comp _ _ _ _ t _ id Prod.snd continuous_snd hpre
  exact collapse_isCGWH hXY (((isClosed_point hX.2 X.point).preimage hfst).union
    ((isClosed_point hY.2 Y.point).preimage hsnd))

/-- In a compactly generated space the equalizer test implies that compact
Hausdorff probes have closed image. -/
theorem isClosed_range_of_weakHausdorff {X : Type u} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] (hX : WeakHausdorff.{u} X)
    (K : CompHaus.{u}) (f : C(K, X)) : IsClosed (Set.range f) := by
  apply UCompactlyGeneratedSpace.isClosed
  intro L g
  let a : C(CompHaus.of (K × L), X) :=
    ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
  let b : C(CompHaus.of (K × L), X) :=
    ⟨fun p => g p.2, g.continuous.comp continuous_snd⟩
  have h := ((hX (CompHaus.of (K × L)) a b).isCompact.image continuous_snd).isClosed
  convert h using 1
  ext p
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, p), hx, rfl⟩
  · rintro ⟨⟨x, q⟩, h, rfl⟩
    exact ⟨x, h⟩

theorem weakHausdorff_of_isClosed_range {X : Type u} [TopologicalSpace X]
    (h : ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)) :
    WeakHausdorff.{u} X := by
  intro K a b
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hp' : a p ≠ b p := hp
  have hs : IsClosed ({b p} : Set X) := by
    have hc := h (CompHaus.of (PUnit : Type u)) (ContinuousMap.const _ (b p))
    change IsClosed (Set.range (fun _ : PUnit.{u+1} => b p)) at hc
    rwa [Set.range_const] at hc
  let U := (a ⁻¹' {b p})ᶜ
  have hU : IsOpen U := (hs.preimage a.continuous).isOpen_compl
  have hpU : p ∈ U := hp'
  obtain ⟨V, hV, hpV, hVU⟩ :=
    (isCompact_singleton (x := p)).exists_isOpen_closure_subset
      (hU.mem_nhdsSet.2 (Set.singleton_subset_iff.mpr hpU))
  let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let c : C(CompHaus.of (closure V), X) :=
    ⟨fun x => a x.val, a.continuous.comp continuous_subtype_val⟩
  have hW : IsOpen (b ⁻¹' (Set.range c)ᶜ) := (h _ c).isOpen_compl.preimage b.continuous
  have hpW : p ∈ b ⁻¹' (Set.range c)ᶜ := by
    rintro ⟨x, hx⟩
    exact (hVU x.prop : a x.val ≠ b p) hx
  refine Filter.mem_of_superset (Filter.inter_mem (hV.mem_nhds (hpV rfl)) (hW.mem_nhds hpW)) ?_
  rintro z ⟨hzV, hzW⟩ hz
  exact hzW ⟨⟨z, subset_closure hzV⟩, hz⟩

end CompactlyGenerated

/-- The compactly generated weak Hausdorff model uses the same strict level maps. -/
def convenientStages : ObjectProperty Spectrum.{u} :=
  fun E => ∀ n, IsCGWH (E.stage n)

def ConvenientSpectrum := convenientStages.{u}.FullSubcategory
  deriving Category

private def reflectInterval {X Y : BasedSpace.{u}} (hY : UCompactlyGeneratedSpace.{u} Y)
    (f : C(I × X, Y)) :
    C(I × weakHausdorffReflection X, weakHausdorffReflection Y) :=
  liftInterval ((reflectionMap Y).hom.comp f) fun t _ _ h =>
    reflection_compatible (weakHausdorffReflection_isCGWH hY).2
      ((reflectionMap Y).hom.comp ⟨fun x => f (t, x),
        f.continuous.comp (continuous_const.prodMk continuous_id)⟩) h

/-- Apply the weak Hausdorff reflector at each level of a compactly generated spectrum. -/
def reflectSpectrum (E : Spectrum.{u}) (hE : ∀ n, UCompactlyGeneratedSpace.{u} (E.stage n)) :
    ConvenientSpectrum.{u} where
  obj :=
    { stage := fun n => weakHausdorffReflection (E.stage n)
      structureMap := fun n =>
        let f : C(I × E.stage n, E.stage (n + 1)) :=
          ⟨fun p => E.structureMap n (suspMk (E.stage n) p.1 p.2),
            (E.structureMap n).hom.continuous.comp (continuous_suspMk _)⟩
        suspDesc (reflectInterval (hE (n + 1)) f) (by
          rintro ⟨t, x⟩ (ht | ht | hx)
          · refine Quotient.inductionOn x (fun a => ?_)
            change reflectionMap _ (E.structureMap n (suspMk _ t a)) = _
            rw [suspMk_eq_point (Or.inl ht), (E.structureMap n).point_eq]
            rfl
          · refine Quotient.inductionOn x (fun a => ?_)
            change reflectionMap _ (E.structureMap n (suspMk _ t a)) = _
            rw [suspMk_eq_point (Or.inr (Or.inl ht)), (E.structureMap n).point_eq]
            rfl
          · change x = (weakHausdorffReflection (E.stage n)).point at hx
            subst x
            change reflectionMap _ (E.structureMap n (suspMk _ t (E.stage n).point)) = _
            rw [suspMk_eq_point (Or.inr (Or.inr rfl)), (E.structureMap n).point_eq]
            rfl) }
  property n := weakHausdorffReflection_isCGWH (hE n)

def spectrumReflectionMap (E : Spectrum.{u})
    (hE : ∀ n, UCompactlyGeneratedSpace.{u} (E.stage n)) : E ⟶ (reflectSpectrum E hE).obj where
  level n := reflectionMap (E.stage n)
  commute _ _ _ := rfl

/-- The levelwise reflector has the expected universal property for strict spectrum maps. -/
def spectrumReflectionDesc {E : Spectrum.{u}} (hE : ∀ n, UCompactlyGeneratedSpace.{u} (E.stage n))
    {F : ConvenientSpectrum.{u}} (f : E ⟶ F.obj) : reflectSpectrum E hE ⟶ F :=
  ObjectProperty.homMk
    { level := fun n => reflectionDesc (F.property n).2 (f.level n)
      commute := by
        intro n t x
        refine Quotient.inductionOn x (fun a => ?_)
        exact f.commute n t a }

theorem spectrumReflectionDesc_fac {E : Spectrum.{u}}
    (hE : ∀ n, UCompactlyGeneratedSpace.{u} (E.stage n)) {F : ConvenientSpectrum.{u}}
    (f : E ⟶ F.obj) :
    spectrumReflectionMap E hE ≫ (spectrumReflectionDesc hE f).hom = f :=
  SpectrumMap.ext fun _ _ => rfl

theorem spectrumReflectionDesc_unique {E : Spectrum.{u}}
    (hE : ∀ n, UCompactlyGeneratedSpace.{u} (E.stage n)) {F : ConvenientSpectrum.{u}}
    (f : E ⟶ F.obj) (g : reflectSpectrum E hE ⟶ F)
    (h : spectrumReflectionMap E hE ≫ g.hom = f) : g = spectrumReflectionDesc hE f := by
  apply ObjectProperty.hom_ext convenientStages
  apply SpectrumMap.ext
  intro n x
  exact Quotient.inductionOn x (fun a => congrArg (fun k : E ⟶ F.obj => k.level n a) h)

def convenientWedge {J : Type u} (E : J → ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  reflectSpectrum (wedge fun i => (E i).obj)
    (fun n => wedgeSpace_isCG (fun i => (E i).obj.stage n) fun i => ((E i).property n).1)

def convenientWedgeSummand {J : Type u} (E : J → ConvenientSpectrum.{u}) (i : J) :
    E i ⟶ convenientWedge E :=
  ObjectProperty.homMk
    (wedgeSummand (fun i => (E i).obj) i ≫ spectrumReflectionMap _ _)

def convenientMappingCofiber {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) : ConvenientSpectrum.{u} :=
  reflectSpectrum (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) ((E.property n).1) ((F.property n).1))

def convenientCofiberInclusion {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    F ⟶ convenientMappingCofiber f :=
  ObjectProperty.homMk (cofiberInclusion f.hom ≫ spectrumReflectionMap _ _)

private theorem suspensionSpectrum_isCGWH (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    IsCGWH ((suspensionSpectrum X).stage n) := by
  induction n with
  | zero => exact hX
  | succ n ih => exact suspension_isCGWH _ ih

def convenientSuspensionSpectrum (X : BasedCW.{u}) : ConvenientSpectrum.{u} :=
  ⟨suspensionSpectrum X.toBasedSpace, suspensionSpectrum_isCGWH _ (basedCW_isCGWH X)⟩

private theorem zeroSpace_isCGWH : IsCGWH zeroSpace.{u} := by
  change UCompactlyGeneratedSpace.{u} (PUnit : Type u) ∧ WeakHausdorff.{u} (PUnit : Type u)
  exact ⟨inferInstance, weakHausdorff_of_t2⟩

private theorem forwardShift_isCGWH (E : Spectrum.{u}) (h : convenientStages E) :
    convenientStages (forwardShift E) := fun n => h (n + 1)

private theorem backwardShift_isCGWH (E : Spectrum.{u}) (h : convenientStages E) :
    convenientStages (backwardShift E) :=
  fun n => match n with
  | 0 => zeroSpace_isCGWH
  | k + 1 => h k

private theorem iterate_preserves {T : Type*} {p : T → Prop} (f : T → T)
    (hf : ∀ A, p A → p (f A)) (n : ℕ) (A : T) (h : p A) : p (f^[n] A) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf _ ih

def convenientShift (q : ℤ) (E : ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  ⟨shift q E.obj, match q with
    | .ofNat n => iterate_preserves forwardShift forwardShift_isCGWH n E.obj E.property
    | .negSucc n => iterate_preserves backwardShift backwardShift_isCGWH (n + 1) E.obj E.property⟩

def convenientStableEquivalence : MorphismProperty ConvenientSpectrum.{u} :=
  fun _ _ f => stableEquivalence f.hom

abbrev stableCategory := convenientStableEquivalence.{u}.Localization

def stableMap (E F : ConvenientSpectrum.{u}) :=
  convenientStableEquivalence.Q.obj E ⟶ convenientStableEquivalence.Q.obj F

def stableLocalization : ConvenientSpectrum.{u} ⥤ stableCategory.{u} :=
  convenientStableEquivalence.Q

def representedCohomology (E H : ConvenientSpectrum.{u}) (q : ℤ) :=
  stableMap E (convenientShift q H)



end JointGeometry.Spectra.Specs

namespace JointGeometry.Spectra.Specs.Expected

set_option linter.unusedVariables false

def BasedSpace_value := @Specs.BasedSpace

def BasedSpace_type := Type (u + 1)
def BasedCW_value := @Specs.BasedCW

def BasedCW_type := Type (u + 1)
def BasedMap_value := @Specs.BasedMap

def BasedMap_type := BasedSpace.{u} → BasedSpace.{u} → Type u
def basedHomotopyClasses_type := BasedSpace.{u} → BasedSpace.{u} → Type u
def smash_type := BasedSpace.{u} → BasedSpace.{u} → BasedSpace.{u}
def suspension_type := BasedSpace.{u} → BasedSpace.{u}
def suspMap_type :=
  ∀ {X Y : BasedSpace.{u}}, BasedMap X Y → BasedMap (suspension X) (suspension Y)
def Spectrum_value := @Specs.Spectrum

def Spectrum_type := Type (u + 1)
def SpectrumMap_value := @Specs.SpectrumMap

def SpectrumMap_type := Spectrum.{u} → Spectrum.{u} → Type u
def suspensionSpectrum_type := BasedSpace.{u} → Spectrum.{u}
def shift_type := ℤ → Spectrum.{u} → Spectrum.{u}
def stablePiDiagram_type := Spectrum.{u} → ℤ → ℕ ⥤ AddCommGrpCat.{u}
def stablePi_type := Spectrum.{u} → ℤ → AddCommGrpCat.{u}
def stablePiMap_type :=
  ∀ {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ), stablePi E j ⟶ stablePi F j
def stableEquivalence_type := MorphismProperty Spectrum.{u}
def stableCategory_type := Type (u + 1)
def stableMap_type := ConvenientSpectrum.{u} → ConvenientSpectrum.{u} → Type (u + 1)
def representedCohomology_type := ConvenientSpectrum.{u} → ConvenientSpectrum.{u} → ℤ → Type (u + 1)
def wedgeSpace_type := ∀ {J : Type u}, (J → BasedSpace.{u}) → BasedSpace.{u}
def wedge_type := ∀ {J : Type u}, (J → Spectrum.{u}) → Spectrum.{u}
def wedgeSummand_type :=
  ∀ {J : Type u} (E : J → Spectrum.{u}) (i : J), E i ⟶ wedge E
def mappingCone_type :=
  ∀ {X Y : BasedSpace.{u}}, BasedMap X Y → BasedSpace.{u}
def mappingCofiber_type :=
  ∀ {E F : Spectrum.{u}}, (E ⟶ F) → Spectrum.{u}
def cofiberInclusion_type :=
  ∀ {E F : Spectrum.{u}} (f : E ⟶ F), F ⟶ mappingCofiber f

def stablePiFunctor_type := ℤ → Spectrum.{u} ⥤ AddCommGrpCat.{u}
def IsCGWH_type := BasedSpace.{u} → Prop
def ConvenientSpectrum_type := Type (u + 1)
def convenientStableEquivalence_type := MorphismProperty ConvenientSpectrum.{u}
def stableLocalization_type := ConvenientSpectrum.{u} ⥤ stableCategory.{u}
def convenientShift_type := ℤ → ConvenientSpectrum.{u} → ConvenientSpectrum.{u}
def convenientSuspensionSpectrum_type := BasedCW.{u} → ConvenientSpectrum.{u}
def convenientWedge_type := ∀ {J : Type u}, (J → ConvenientSpectrum.{u}) → ConvenientSpectrum.{u}
def convenientWedgeSummand_type :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}) (i : J), E i ⟶ convenientWedge E
def convenientMappingCofiber_type :=
  ∀ {E F : ConvenientSpectrum.{u}}, (E ⟶ F) → ConvenientSpectrum.{u}
def convenientCofiberInclusion_type :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F), F ⟶ convenientMappingCofiber f

end JointGeometry.Spectra.Specs.Expected
