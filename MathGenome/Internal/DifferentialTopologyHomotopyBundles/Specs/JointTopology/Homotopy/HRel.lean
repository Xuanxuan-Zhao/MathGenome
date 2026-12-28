import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.HRel.Spec

/- Throughout, n counts horizontal coordinates, so the relative degree is n+1.
The cube and homotopy cylinder are compact Hausdorff. -/
abbrev J (n : ℕ) : Set (UnitCube n × I) :=
  {p | p.1 ∈ CubeBoundary n ∨ p.2 = 0}

abbrev T (n : ℕ) : Set (UnitCube n × I) := {p | p.2 = 1}

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

def admissible (n : ℕ) (A : Set X) (x : A) (f : C(UnitCube n × I, X)) : Prop :=
  (∀ p ∈ J n, f p = x.val) ∧ Set.MapsTo f (T n) A

abbrev relativeCube (n : ℕ) (A : Set X) (x : A) :=
  {f : C(UnitCube n × I, X) // admissible n A x f}

def relativeSetoid (n : ℕ) (A : Set X) (x : A) : Setoid (relativeCube n A x) where
  r f g := ContinuousMap.HomotopicWith f.val g.val (admissible n A x)
  iseqv := ⟨fun f => ContinuousMap.HomotopicWith.refl _ f.property,
    fun h => ContinuousMap.HomotopicWith.symm h,
    fun h k => ContinuousMap.HomotopicWith.trans h k⟩

abbrev relativePi (n : ℕ) (A : Set X) (x : A) := Quotient (relativeSetoid n A x)

def constantClass (n : ℕ) (A : Set X) (x : A) : relativePi n A x :=
  Quotient.mk _ ⟨ContinuousMap.const _ x.val, fun _ _ => rfl, fun _ _ => x.property⟩

variable {n : ℕ} {A : Set X} {x : A} {B : Set Y} {y : B}

def topFace (f : relativeCube n A x) : CubeMap n x :=
  ⟨⟨fun z => ⟨f.val (z, 1), f.property.2 (show (z, 1) ∈ T n from rfl)⟩,
    (f.val.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
    fun z hz => Subtype.ext (f.property.1 (z, 1) (Or.inl hz))⟩

def topHomotopy {f g : relativeCube n A x}
    (H : ContinuousMap.HomotopyWith f.val g.val (admissible n A x)) :
    CubeHomotopy (topFace f) (topFace g) where
  toFun p := ⟨H (p.1, p.2, 1), (H.prop p.1).2 (show (p.2, 1) ∈ T n from rfl)⟩
  continuous_toFun := (H.continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).subtype_mk _
  map_zero_left z := Subtype.ext (H.apply_zero (z, 1))
  map_one_left z := Subtype.ext (H.apply_one (z, 1))
  prop' t z hz := Subtype.ext (((H.prop t).1 (z, 1) (Or.inl hz)).trans
    (f.property.1 (z, 1) (Or.inl hz)).symm)

def boundary (m : ℕ) : relativePi (m+1) A x → HPi.Spec.positivePi m A x :=
  Quotient.lift (fun f => cubeClass (topFace f)) (by
    rintro f g ⟨H⟩
    apply congrArg MulOpposite.op
    exact Quotient.sound (show GenLoop.Homotopic (topFace f) (topFace g) from
      ⟨topHomotopy H⟩))

def endpoint : relativePi 0 A x → HPi.Spec.components A :=
  Quotient.lift (fun f => ZerothHomotopy.mk ((topFace f).val 0)) (by
    rintro f g ⟨H⟩
    let F := (topHomotopy H).toHomotopy
    exact ZerothHomotopy.sound {
      toFun := fun t => F (t, 0)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := F.apply_zero _
      target' := F.apply_one _ })

theorem admissible_comp (k : C(X, Y)) (h : Set.MapsTo k A B) (e : k x = y)
    {f : C(UnitCube n × I, X)} (hf : admissible n A x f) :
    admissible n B y (k.comp f) :=
  ⟨fun p hp => (congrArg k (hf.1 p hp)).trans e, h.comp hf.2⟩

def induced (n : ℕ) (k : C(X, Y)) (h : Set.MapsTo k A B) (e : k x = y) :
    relativePi n A x → relativePi n B y :=
  Quotient.map (fun f => ⟨k.comp f.val, admissible_comp k h e f.property⟩) (by
    rintro f g ⟨H⟩
    exact ⟨⟨(ContinuousMap.Homotopy.refl k).comp H.toHomotopy,
      fun t => admissible_comp k h e (H.prop t)⟩⟩)

def relativeConnected (l : ℕ) (A : Set X) : Prop :=
  (∀ z : X, ∃ a : A, Joined z a.val) ∧
  ∀ n : ℕ, n + 1 ≤ l → ∀ a : A, Subsingleton (relativePi n A a)

abbrev JType := ∀ n : ℕ, Set (UnitCube n × I)
abbrev TType := JType
abbrev admissibleType := ∀ {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X),
  A → C(UnitCube n × I, X) → Prop
abbrev relativeCubeType := ∀ {X : Type u} [TopologicalSpace X] (_ : ℕ) (A : Set X),
  A → Type u
abbrev relativeSetoidType := ∀ {X : Type u} [TopologicalSpace X] (n : ℕ)
  (A : Set X) (x : A), Setoid (relativeCube n A x)
abbrev relativePiType := relativeCubeType.{u}
abbrev constantClassType := ∀ {X : Type u} [TopologicalSpace X] (n : ℕ)
  (A : Set X) (x : A), relativePi n A x
abbrev topFaceType := ∀ {X : Type u} [TopologicalSpace X] {n : ℕ}
  {A : Set X} {x : A}, relativeCube n A x → CubeMap n x
abbrev boundaryType := ∀ {X : Type u} [TopologicalSpace X] {A : Set X} {x : A}
  (m : ℕ), relativePi (m+1) A x → HPi.Spec.positivePi m A x
abbrev endpointType := ∀ {X : Type u} [TopologicalSpace X] {A : Set X} {x : A},
  relativePi 0 A x → HPi.Spec.components A
abbrev inducedType := ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Set X} {x : A} {B : Set Y} {y : B} (n : ℕ) (k : C(X, Y)),
  Set.MapsTo k A B → k x = y → relativePi n A x → relativePi n B y
abbrev relativeConnectedType := ∀ {X : Type u} [TopologicalSpace X], ℕ → Set X → Prop

end JointTopology.Homotopy.HRel.Spec
