import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.LineBundles

open Set
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

universe u v w z
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {G : Type v} [Group G] [TopologicalSpace G]

abbrev Regularity (G : Type v) (X : Type u) := (X → G) → Set X → Prop

abbrev Presentation (r : Regularity G X) :=
  {T : UnitTransitions G X X // ∀ i j, r (T.g i j) (T.baseSet i ∩ T.baseSet j)}

/-- A chart containing the specified point, used to name a unit vector in each fiber. -/
def anchor {I : Type w} (T : UnitTransitions G X I) (x : X) : I := (T.covers x).choose

theorem mem_anchor {I : Type w} (T : UnitTransitions G X I) (x : X) :
    x ∈ T.baseSet (anchor T x) := (T.covers x).choose_spec

/-- Matrix of a fiberwise unitary map, expressed in the target frame i and source frame j. -/
def matrix {I : Type w} {J : Type z} (T : UnitTransitions G X I) (U : UnitTransitions G X J)
    (f : X → G) (i : J) (j : I) (x : X) : G :=
  U.g i (anchor U x) x * f x * T.g (anchor T x) j x

def Isomorphic {I : Type w} {J : Type z} (r : Regularity G X)
    (T : UnitTransitions G X I) (U : UnitTransitions G X J) : Prop :=
  ∃ f : X → G, ∀ i j, r (matrix T U f i j) (U.baseSet i ∩ T.baseSet j)

/-- Reindex by one chart per base point. This works also on the empty base. -/
def reindex {I : Type w} (T : UnitTransitions G X I) : UnitTransitions G X X where
  baseSet x := T.baseSet (anchor T x)
  isOpen_baseSet x := T.isOpen_baseSet (anchor T x)
  covers x := ⟨x, mem_anchor T x⟩
  g x y := T.g (anchor T x) (anchor T y)
  continuousOn_g x y := T.continuousOn_g (anchor T x) (anchor T y)
  self x := T.self (anchor T x)
  comp x y z := T.comp (anchor T x) (anchor T y) (anchor T z)

def trivial : UnitTransitions G X X where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  covers x := ⟨x, mem_univ x⟩
  g _ _ _ := 1
  continuousOn_g _ _ := continuousOn_const
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := one_mul _

def pull {I : Type w} (T : UnitTransitions G X I) (f : Y → X) (hf : Continuous f) :
    UnitTransitions G Y I where
  baseSet i := f ⁻¹' T.baseSet i
  isOpen_baseSet i := (T.isOpen_baseSet i).preimage hf
  covers y := T.covers (f y)
  g i j y := T.g i j (f y)
  continuousOn_g i j := (T.continuousOn_g i j).comp hf.continuousOn (fun _ h => h)
  self i y := T.self i (f y)
  comp i j k y := T.comp i j k (f y)

/-- Quotient by changes of unit frames. -/
abbrev Classes (r : Regularity G X) :=
  Quot (fun (T U : Presentation r) => Isomorphic r T.val U.val)

def SmoothRegularity {n : ℕ} {a : ModelKind} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a X) : Regularity (UnitScalars K) X :=
  fun f V => SmoothOnBase S (fun x => (f x : K)) V

def ContinuousRegularity : Regularity G X := ContinuousOn

def classGroupLaw {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (r : Regularity A X) : Prop :=
  ∃ _ : CommGroup (Classes r),
    (∃ h, (1 : Classes r) = Quot.mk _ (⟨trivial, h⟩ : Presentation r)) ∧
    (∀ T U : Presentation r, ∃ h,
      (Quot.mk _ T : Classes r) * Quot.mk _ U = Quot.mk _ (⟨reindex (tensor T.val U.val), h⟩ : Presentation r)) ∧
    (∀ T : Presentation r, ∃ h,
      (Quot.mk _ T : Classes r)⁻¹ = Quot.mk _ (⟨dual T.val, h⟩ : Presentation r))

def topologicalGroupType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K],
    classGroupLaw (ContinuousRegularity (G := UnitScalars K) (X := X))

def smoothGroupType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n a} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a X), classGroupLaw (SmoothRegularity (K := K) S)

section Principal

variable {K : Type} [NontriviallyNormedField K]
  {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

/-- The given local frames of a presentation are realized by principal charts. -/
def Presents (T : UnitTransitions (UnitScalars K) X X)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P) : Prop :=
  let V : Cover X X := ⟨T.baseSet, T.isOpen_baseSet, T.covers⟩
  let C : Cocycle V (ULift.{u} (UnitScalars K)) :=
    ⟨fun i j x => ULift.up (T.g i j x.val),
      fun i x hx => congrArg ULift.up (T.self i x hx),
      fun i j k x hi hj hk => congrArg ULift.up (T.comp i j k x hi hj hk),
      fun i j => Homeomorph.ulift.symm.continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp (T.continuousOn_g i j))⟩
  ∃ A : Charts V B, A.Realizes C

/-- The relation induced by frames and association, invariant under changes of presentation. -/
def Corresponds (r : Regularity (UnitScalars K) X) (T : Presentation r)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P) : Prop :=
  ∃ U : Presentation r, Presents U.val B ∧ Isomorphic r T.val U.val

def topologicalCorrespondenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K],
    (∀ T : Presentation (ContinuousRegularity (G := UnitScalars K) (X := X)),
      ∃ (P : Type u) (t : TopologicalSpace P),
        ∃ B : @PrincipalBundle (ULift.{u} (UnitScalars K)) X P _ _ _ t,
          @Presents X _ K _ P t T.val B) ∧
    (∀ {P : Type u} [TopologicalSpace P] (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P),
      ∃ T : Presentation ContinuousRegularity, Presents T.val B) ∧
    (∀ {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
      {B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P}
      {D : PrincipalBundle (ULift.{u} (UnitScalars K)) X Q}
      {T U : Presentation ContinuousRegularity},
      Presents T.val B → Presents U.val D →
        (Isomorphic ContinuousRegularity T.val U.val ↔ Nonempty (PrincipalIso B D)))

def smoothCorrespondenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n a} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a X) {d : ℕ}
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))) (H : LieGroupStructure L)
    (_regularity : ∀ (V : Set X) (hV : IsOpen V) (f : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S V hV) L f),
    (∀ T : Presentation (SmoothRegularity S),
      ∃ (P : Type u) (t : TopologicalSpace P),
        ∃ B : @SmoothPrincipalBundle X (ULift.{u} (UnitScalars K)) _ _ _ n d a S L H P t,
          @Presents X _ K _ P t T.val B.toPrincipalBundle) ∧
    (∀ {P : Type u} [TopologicalSpace P] (B : SmoothPrincipalBundle S L H P),
      ∃ T : Presentation (SmoothRegularity S), Presents T.val B.toPrincipalBundle) ∧
    (∀ {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
      {B : SmoothPrincipalBundle S L H P} {D : SmoothPrincipalBundle S L H Q}
      {T U : Presentation (SmoothRegularity S)},
      Presents T.val B.toPrincipalBundle → Presents U.val D.toPrincipalBundle →
        (Isomorphic (SmoothRegularity S) T.val U.val ↔ Nonempty (SmoothPrincipalIso B D)))

def topologicalPullbackType : Prop :=
  ∀ {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    {K : Type} [NontriviallyNormedField K]
    (T : UnitTransitions (UnitScalars K) X X)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P),
    Presents T B → ∀ (f : Y → X) (hf : Continuous f),
      Presents (reindex (pull T f hf)) (pullback B f hf)

def smoothPullbackType : Prop :=
  ∀ {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K] {n m a b d}
    (S : SmoothManifold n a X) (R : SmoothManifold m b Y)
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))) (H : LieGroupStructure L)
    (_regularityX : ∀ (V : Set X) (hV : IsOpen V) (g : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth S g ↔ IsSmoothMap (openManifold S V hV) L g)
    (_regularityY : ∀ (V : Set Y) (hV : IsOpen V) (g : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth R g ↔ IsSmoothMap (openManifold R V hV) L g),
    ∀ (T : Presentation (SmoothRegularity S)) (B : SmoothPrincipalBundle S L H P),
    Presents T.val B.toPrincipalBundle → ∀ (f : Y → X) (hf : Continuous f),
    IsSmoothMap R S f →
      ∃ U : Presentation (SmoothRegularity R), U.val = reindex (pull T.val f hf) ∧
        ∃ D : SmoothPrincipalPullback B R f hf, Presents U.val D.bundle.toPrincipalBundle

end Principal

def forgetType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n a} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a X),
    ∃ φ : Classes (SmoothRegularity (K := K) S) → Classes ContinuousRegularity,
      ∀ T : Presentation (SmoothRegularity (K := K) S), ∃ h,
        φ (Quot.mk _ T) = Quot.mk _ ⟨T.val, h⟩

def continuousReindexType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K]
    {I : Type v} (T : UnitTransitions (UnitScalars K) X I),
    Isomorphic ContinuousRegularity T (reindex T)

def smoothReindexType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] {n a} {S : SmoothManifold n a X} {I : Type v}
    (T : SmoothUnitTransitions (K := K) S I),
    Isomorphic (SmoothRegularity S) T.toUnitTransitions (reindex T.toUnitTransitions)

def pullbackClassesLaw {A : Type v} [Group A] [TopologicalSpace A]
    (r : Regularity A X) (s : Regularity A Y) (f : Y → X) (hf : Continuous f) : Prop :=
  ∃ φ : Classes r → Classes s,
    ∀ T : Presentation r, ∃ h,
      φ (Quot.mk _ T) = Quot.mk _ (⟨reindex (pull T.val f hf), h⟩ : Presentation s)

def topologicalPullbackClassesType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {K : Type} [NontriviallyNormedField K]
    (f : Y → X) (hf : Continuous f), pullbackClassesLaw
      (ContinuousRegularity (G := UnitScalars K)) ContinuousRegularity f hf

def smoothPullbackClassesType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] {n m a b d}
    (S : SmoothManifold n a X) (R : SmoothManifold m b Y)
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K)))
    (_regX : ∀ (V : Set X) (hV : IsOpen V) (g : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth S g ↔ IsSmoothMap (openManifold S V hV) L g)
    (_regY : ∀ (V : Set Y) (hV : IsOpen V) (g : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth R g ↔ IsSmoothMap (openManifold R V hV) L g)
    (f : Y → X) (hf : Continuous f), IsSmoothMap R S f →
      pullbackClassesLaw (SmoothRegularity (K := K) S) (SmoothRegularity R) f hf

def standardFrameLieGroupsType : Prop :=
  (∃ L : SmoothManifold 0 .euclidean (ULift.{u} Sign), Nonempty (LieGroupStructure L)) ∧
    (∃ L : SmoothManifold 1 .euclidean (ULift.{u} Circle),
      L.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas ∧
        Nonempty (LieGroupStructure L))

structure PrincipalObject (G X : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] where
  total : Type u
  topology : TopologicalSpace total
  bundle : @PrincipalBundle G X total _ _ _ topology

abbrev PrincipalClasses (G X : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] :=
  Quot (fun (B D : PrincipalObject G X) =>
    letI := B.topology
    letI := D.topology
    Nonempty (PrincipalIso B.bundle D.bundle))

structure SmoothPrincipalObject {K : Type} [NontriviallyNormedField K] {n d : ℕ} {a : ModelKind}
    (S : SmoothManifold n a X) (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K)))
    (H : LieGroupStructure L) where
  total : Type u
  topology : TopologicalSpace total
  bundle : @SmoothPrincipalBundle X (ULift.{u} (UnitScalars K)) _ _ _ n d a S L H total topology

def topologicalEquivalenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K],
    ∃ e : Classes (ContinuousRegularity (G := UnitScalars K) (X := X)) ≃
      PrincipalClasses (ULift.{u} (UnitScalars K)) X,
      ∀ (T : Presentation ContinuousRegularity)
        (B : PrincipalObject (ULift.{u} (UnitScalars K)) X),
        @Presents X _ K _ B.total B.topology T.val B.bundle → e (Quot.mk _ T) = Quot.mk _ B

abbrev SmoothPrincipalClasses {K : Type} [NontriviallyNormedField K] {n d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a X} {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}
    (H : LieGroupStructure L) :=
  Quot (fun (B D : SmoothPrincipalObject S L H) =>
    letI := B.topology
    letI := D.topology
    Nonempty (SmoothPrincipalIso B.bundle D.bundle))

def smoothEquivalenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] {n a d} (S : SmoothManifold n a X)
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))) (H : LieGroupStructure L)
    (_regularity : ∀ (V : Set X) (hV : IsOpen V) (f : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S V hV) L f),
    ∃ e : Classes (SmoothRegularity (K := K) S) ≃ SmoothPrincipalClasses (S := S) H,
      ∀ (T : Presentation (SmoothRegularity (K := K) S)) (B : SmoothPrincipalObject S L H),
        letI := B.topology
        Presents T.val B.bundle.toPrincipalBundle → e (Quot.mk _ T) = Quot.mk _ B

def SmoothPrincipalObject.forget {K : Type} [NontriviallyNormedField K] {n d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a X} {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}
    {H : LieGroupStructure L} (B : SmoothPrincipalObject S L H) :
    PrincipalObject (ULift.{u} (UnitScalars K)) X :=
  letI := B.topology
  ⟨B.total, B.topology, B.bundle.toPrincipalBundle⟩

def forgetPrincipal {K : Type} [NontriviallyNormedField K] {n d : ℕ} {a : ModelKind}
    {S : SmoothManifold n a X} {L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))}
    {H : LieGroupStructure L} :
    SmoothPrincipalClasses (S := S) H → PrincipalClasses (ULift.{u} (UnitScalars K)) X :=
  Quot.lift (fun B => Quot.mk _ B.forget) (fun B D h => by
    letI := B.topology
    letI := D.topology
    obtain ⟨φ⟩ := h
    exact Quot.sound ⟨φ.toPrincipalIso⟩)

def forgetSquareType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] {n a d} (S : SmoothManifold n a X)
    (L : SmoothManifold d .euclidean (ULift.{u} (UnitScalars K))) (H : LieGroupStructure L)
    (_test : ∀ (V : Set X) (hV : IsOpen V) (f : V → ULift.{u} (UnitScalars K)),
      OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S V hV) L f),
    ∃ (eT : Classes (ContinuousRegularity (G := UnitScalars K) (X := X)) ≃
        PrincipalClasses (ULift.{u} (UnitScalars K)) X)
      (eS : Classes (SmoothRegularity (K := K) S) ≃ SmoothPrincipalClasses (S := S) H)
      (F : Classes (SmoothRegularity (K := K) S) → Classes ContinuousRegularity),
      (∀ (T : Presentation ContinuousRegularity) (B : PrincipalObject (ULift.{u} (UnitScalars K)) X),
        @Presents X _ K _ B.total B.topology T.val B.bundle → eT (Quot.mk _ T) = Quot.mk _ B) ∧
      (∀ (T : Presentation (SmoothRegularity (K := K) S)) (B : SmoothPrincipalObject S L H),
        letI := B.topology
        Presents T.val B.bundle.toPrincipalBundle → eS (Quot.mk _ T) = Quot.mk _ B) ∧
      (∀ T : Presentation (SmoothRegularity (K := K) S), ∃ h,
        F (Quot.mk _ T) = Quot.mk _ ⟨T.val, h⟩) ∧
      ∀ q, forgetPrincipal (eS q) = eT (F q)

/-- The permutation representation on the scalar line. -/
def scalarRepresentation (K : Type) [NontriviallyNormedField K] :
    ContinuousRepresentation (ULift.{u} (UnitScalars K)) (ULift.{u} K) where
  rep :=
    { toFun := fun g =>
        { toFun := fun v => ULift.up ((g.down : K) * v.down)
          invFun := fun v => ULift.up (((g⁻¹).down : K) * v.down)
          left_inv := fun v => by
            apply congrArg ULift.up
            rw [← mul_assoc]
            change (((g⁻¹ * g).down : K) * v.down) = v.down
            rw [inv_mul_cancel]
            exact one_mul _
          right_inv := fun v => by
            apply congrArg ULift.up
            rw [← mul_assoc]
            change (((g * g⁻¹).down : K) * v.down) = v.down
            rw [mul_inv_cancel]
            exact one_mul _ }
      map_one' := by
        ext v
        exact one_mul v.down
      map_mul' := fun g h => by
        ext v
        exact mul_assoc (g.down : K) h.down.val v.down }
  continuous_apply := Homeomorph.ulift.symm.continuous.comp
    ((continuous_subtype_val.comp (Homeomorph.ulift.continuous.comp continuous_fst)).mul
      (Homeomorph.ulift.continuous.comp continuous_snd))

def unitFrameComparisonType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type u} {K : Type} [NontriviallyNormedField K]
    (T : UnitTransitions (UnitScalars K) X I)
    (B : FramePrincipalType (liftTransitions T)),
    FramePrincipalFormula (liftTransitions T) B →
      @Presents X _ K _ _ (frameCore (liftTransitions T)).toTopologicalSpace (reindex T) B

def associatedLineComparisonType : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P] {K : Type} [NontriviallyNormedField K]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P)
    (T : UnitTransitions (UnitScalars K) X ↥B.charts),
    PrincipalPresentationFormula B (liftTransitions T) →
      letI : ∀ x, Nonempty ((lineCore T).Fiber x) := fun _ => ⟨(0 : K)⟩
      Presents (reindex T) B ∧
      ∃ e : (lineCore T).TotalSpace ≃ₜ AssociatedTotal B (scalarRepresentation K).rep,
        (∀ p, associatedProj B (scalarRepresentation K).rep (e p) = p.proj) ∧
        ∀ (i : ↥B.charts) (x : X) (hi : x ∈ i.val.baseSet) (v : K),
          e ⟨x, ((lineCore T).localTriv i).symm x v⟩ =
            associatedMk B (scalarRepresentation K).rep (i.val.section ⟨x, hi⟩) (ULift.up v)

end Specs.Geo0702.Spin.LineBundles
