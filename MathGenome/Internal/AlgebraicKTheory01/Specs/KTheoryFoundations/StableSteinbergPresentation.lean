import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups

/-! The finite presentations, stable colimit, and functorial kernel of B12.Def. -/

noncomputable section

universe u v w z

namespace KTheoryFoundations.Specs.SteinbergPresentation

open scoped commutatorElement
open ALG02GroupTheory.Extensions
open ElementaryGroups (Elementary ElementarySubgroup elementary)

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]

/-- A root of the finite Steinberg presentation, with its coefficient. -/
structure FiniteGenerator (R : Type u) (n : ℕ) where
  row : Fin n
  col : Fin n
  distinct : row ≠ col
  coeff : R

def FiniteGenerator.castLE {n m : ℕ} (h : n ≤ m)
    (g : FiniteGenerator R n) : FiniteGenerator R m :=
  ⟨Fin.castLE h g.row, Fin.castLE h g.col,
    fun e => g.distinct (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e)), g.coeff⟩

/-- The natural index i encodes the classical index i + 1. -/
def FiniteGenerator.toStable {n : ℕ} (g : FiniteGenerator R n) :
    StableSteinberg.Generator R :=
  ⟨g.row, g.col, fun e => g.distinct (Fin.ext e), g.coeff⟩

/-- The reverse chain equation follows from the additive and forward chain equations. -/
inductive IsFiniteRelator (R : Type u) [Ring R] (n : ℕ) : FreeGroup (FiniteGenerator R n) → Prop
  | add {i j : Fin n} (hij : i ≠ j) (a b : R) :
      IsFiniteRelator R n (FreeGroup.of ⟨i, j, hij, a⟩ * FreeGroup.of ⟨i, j, hij, b⟩ *
        (FreeGroup.of ⟨i, j, hij, a + b⟩)⁻¹)
  | disjoint (g h : FiniteGenerator R n) (hjk : g.col ≠ h.row) (hil : g.row ≠ h.col) :
      IsFiniteRelator R n ⁅FreeGroup.of g, FreeGroup.of h⁆
  | chain {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
      IsFiniteRelator R n
        (⁅FreeGroup.of (⟨i, j, hij, a⟩ : FiniteGenerator R n), FreeGroup.of ⟨j, k, hjk, b⟩⁆ *
          (FreeGroup.of ⟨i, k, hik, a * b⟩)⁻¹)

def finiteRelators (R : Type u) [Ring R] (n : ℕ) : Set (FreeGroup (FiniteGenerator R n)) :=
  {r | IsFiniteRelator R n r}

abbrev FiniteSteinberg (R : Type u) [Ring R] (n : ℕ) := PresentedGroup (finiteRelators R n)

def finiteGenerator {n : ℕ} (g : FiniteGenerator R n) : FiniteSteinberg R n :=
  PresentedGroup.of g

abbrev Steinberg (R : Type u) [Ring R] := StableSteinberg.Steinberg R

abbrev generator (g : StableSteinberg.Generator R) : Steinberg R :=
  StableSteinberg.generator g

abbrev toElementary : Steinberg R →* Elementary R := StableSteinberg.toElementary

abbrev K₂ (R : Type u) [Ring R] : Subgroup (Steinberg R) := StableSteinberg.K₂ R

/-- The inclusion of finite index sets induces the transition on presented groups. -/
def stabilize {n m : ℕ} (h : n ≤ m) : FiniteSteinberg R n →* FiniteSteinberg R m :=
  PresentedGroup.map (FreeGroup.map (FiniteGenerator.castLE h)) (by
    intro r hr
    change IsFiniteRelator R n r at hr
    change IsFiniteRelator R m _
    cases hr with
    | add hij a b =>
      simpa only [map_mul, map_inv, FreeGroup.map.of, FiniteGenerator.castLE] using
        (IsFiniteRelator.add (R := R) (n := m)
          (fun e => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e))) a b)
    | disjoint g k hjk hil =>
      simpa only [map_commutatorElement, FreeGroup.map.of, FiniteGenerator.castLE] using
        (IsFiniteRelator.disjoint (g.castLE h) (k.castLE h)
          (fun e => hjk (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e)))
          (fun e => hil (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e))))
    | chain hij hjk hik a b =>
      simpa only [map_mul, map_inv, map_commutatorElement, FreeGroup.map.of, FiniteGenerator.castLE] using
        (IsFiniteRelator.chain (R := R) (n := m) (fun e => hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e)))
          (fun e => hjk (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e)))
          (fun e => hik (Fin.ext (congrArg (Fin.val : Fin m → ℕ) e))) a b))

theorem stabilize_generator {n m : ℕ} (h : n ≤ m) (g : FiniteGenerator R n) :
    stabilize h (finiteGenerator g) = finiteGenerator (g.castLE h) := by
  unfold stabilize
  change PresentedGroup.mk _ (FreeGroup.map _ (FreeGroup.of g)) = PresentedGroup.mk _ _
  rw [FreeGroup.map.of]

/-- The transition from the stage of rank n + 3 to the stage of rank m + 3. -/
abbrev stageMap {n m : ℕ} (h : n ≤ m) : FiniteSteinberg R (n + 3) →* FiniteSteinberg R (m + 3) :=
  stabilize (Nat.add_le_add_right h 3)

instance stageSystem (R : Type u) [Ring R] :
    DirectedSystem (fun n => FiniteSteinberg R (n + 3)) (fun _ _ h => stageMap h) where
  map_self {i} x := by
    have hh : stageMap (R := R) (n := i) le_rfl = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro g
      change stabilize _ (finiteGenerator g) = finiteGenerator g
      rw [stabilize_generator]
      cases g
      rfl
    exact DFunLike.congr_fun hh x
  map_map {k j i} hij hjk x := by
    have hh : (stageMap (R := R) hjk).comp (stageMap hij) = stageMap (hij.trans hjk) := by
      apply PresentedGroup.ext
      intro g
      change stabilize _ (stabilize _ (finiteGenerator g)) = stabilize _ (finiteGenerator g)
      simp only [stabilize_generator]
      rfl
    exact DFunLike.congr_fun hh x

/-- The directed group colimit over precisely the ranks at least three. -/
abbrev FiniteSteinbergLimit (R : Type u) [Ring R] :=
  DirectLimit (fun n => FiniteSteinberg R (n + 3)) (fun _ _ h => stageMap h)

def ofStage (n : ℕ) : FiniteSteinberg R (n + 3) →* FiniteSteinbergLimit R where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := (DirectLimit.mul_def (f := fun _ _ h => stageMap (R := R) h) n x y).symm

/-- Regard finite index pairs as stable index pairs. -/
def toStable (n : ℕ) : FiniteSteinberg R n →* Steinberg R :=
  PresentedGroup.map (FreeGroup.map FiniteGenerator.toStable) (by
    intro r hr
    change IsFiniteRelator R n r at hr
    change StableSteinberg.Spec.IsRelator R _
    cases hr with
    | add hij a b =>
      simpa only [map_mul, map_inv, FreeGroup.map.of, FiniteGenerator.toStable] using
        (StableSteinberg.Spec.IsRelator.add (R := R) (fun e => hij (Fin.ext e)) a b)
    | disjoint g k hjk hil =>
      simpa only [map_commutatorElement, FreeGroup.map.of, FiniteGenerator.toStable] using
        (StableSteinberg.Spec.IsRelator.disjoint g.toStable k.toStable
          (fun e => hjk (Fin.ext e)) (fun e => hil (Fin.ext e)))
    | chain hij hjk hik a b =>
      simpa only [map_mul, map_inv, map_commutatorElement, FreeGroup.map.of, FiniteGenerator.toStable] using
        (StableSteinberg.Spec.IsRelator.chain (R := R) (fun e => hij (Fin.ext e))
          (fun e => hjk (Fin.ext e)) (fun e => hik (Fin.ext e)) a b))

theorem toStable_generator {n : ℕ} (g : FiniteGenerator R n) :
    toStable n (finiteGenerator g) = generator g.toStable := by
  unfold toStable
  change PresentedGroup.mk _ (FreeGroup.map _ (FreeGroup.of g)) = PresentedGroup.mk _ _
  rw [FreeGroup.map.of]

/-- The canonical comparison from the directed colimit to the stable presentation. -/
def limitToStable : FiniteSteinbergLimit R →* Steinberg R :=
  let f := fun n => toStable (R := R) (n + 3)
  let compat : ∀ n m (h : n ≤ m) x, f n x = f m (stageMap h x) := by
    intro n m h x
    have hh : f n = (f m).comp (stageMap h) := by
      apply PresentedGroup.ext
      intro g
      change toStable _ (finiteGenerator g) = toStable _ (stabilize _ (finiteGenerator g))
      rw [stabilize_generator, toStable_generator, toStable_generator]
      rfl
    exact DFunLike.congr_fun hh x
  { toFun := DirectLimit.lift (fun _ _ h => stageMap h) (fun n => f n) compat
    map_one' := DirectLimit.lift_one f compat
    map_mul' := DirectLimit.lift_mul f compat }

/-- Replace a root coefficient by its image under the given ring map. -/
def mapCoefficient (f : R →+* S) (g : StableSteinberg.Generator R) :
    StableSteinberg.Generator S :=
  ⟨g.row, g.col, g.distinct, f g.coeff⟩

/-- The map acting on the coefficients in the stable presentation. -/
def steinbergMap (f : R →+* S) : Steinberg R →* Steinberg S :=
  StableSteinberg.lift (x := generator ∘ mapCoefficient f) (by
    obtain ⟨hadd, hdisjoint, hchain⟩ := StableSteinberg.steinberg_satisfiesRelations (R := S)
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij a b
      simpa only [Function.comp_apply, mapCoefficient, map_add] using hadd i j hij (f a) (f b)
    · intro g h hjk hil
      exact hdisjoint (mapCoefficient f g) (mapCoefficient f h) hjk hil
    · intro i j k hij hjk hik a b
      simpa only [Function.comp_apply, mapCoefficient, map_mul] using
        hchain i j k hij hjk hik (f a) (f b))

theorem steinbergMap_generator (f : R →+* S) (g : StableSteinberg.Generator R) :
    steinbergMap f (generator g) = generator (mapCoefficient f g) :=
  StableSteinberg.lift_generator _ g

private theorem stableMap_transvection (f : R →+* S) (g : StableSteinberg.Generator R) :
    StableLinear.map f (ElementaryGroups.transvection g) =
      ElementaryGroups.transvection (mapCoefficient f g) := by
  let n := max g.row g.col + 1
  have hi : g.row < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hj : g.col < n := Nat.lt_succ_of_le (le_max_right _ _)
  change StableLinear.map f (StableSteinberg.transvection g) =
    StableSteinberg.transvection (mapCoefficient f g)
  rw [StableSteinberg.transvection_eq_ofFinite g hi hj,
    StableSteinberg.transvection_eq_ofFinite (mapCoefficient f g) hi hj]
  change StableLinear.ofFinite n (StableLinear.finiteMap f n _) = StableLinear.ofFinite n _
  congr 1
  apply Units.ext
  change f.mapMatrix (1 + Matrix.single _ _ g.coeff) = 1 + Matrix.single _ _ (f g.coeff)
  rw [map_add, map_one]
  exact congrArg (1 + ·) (Matrix.map_single _ _ _ f)

/-- The restriction of the stable general linear map to the elementary subgroups. -/
def elementaryMap (f : R →+* S) : Elementary R →* Elementary S :=
  ((StableLinear.map f).comp (ElementarySubgroup R).subtype).codRestrict
    (ElementarySubgroup S) (by
      rintro ⟨x, hx⟩
      change StableLinear.map f x ∈ ElementarySubgroup S
      refine Subgroup.closure_induction (p := fun y _ => StableLinear.map f y ∈ ElementarySubgroup S)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, rfl⟩
        rw [stableMap_transvection]
        exact (elementary (mapCoefficient f g)).property
      · rw [map_one]
        exact (ElementarySubgroup S).one_mem
      · intro a b ha hb hfa hfb
        rw [map_mul]
        exact (ElementarySubgroup S).mul_mem hfa hfb
      · intro a ha hfa
        rw [map_inv]
        exact (ElementarySubgroup S).inv_mem hfa)

theorem elementaryMap_generator (f : R →+* S) (g : StableSteinberg.Generator R) :
    elementaryMap f (elementary g) = elementary (mapCoefficient f g) :=
  Subtype.ext (stableMap_transvection f g)

private theorem projection_natural (f : R →+* S) :
    (toElementary (R := S)).comp (steinbergMap f) = (elementaryMap f).comp toElementary := by
  apply StableSteinberg.hom_ext
  intro g
  simp only [MonoidHom.comp_apply, steinbergMap_generator, toElementary,
    StableSteinberg.toElementary_generator, elementaryMap_generator]

/-- The restriction to the actual kernel of the stable elementary projection. -/
def k₂Map (f : R →+* S) : K₂ R →* K₂ S :=
  ((steinbergMap f).comp (K₂ R).subtype).codRestrict (K₂ S) (by
    intro x
    have hx : toElementary (x : Steinberg R) = 1 := x.property
    change ((toElementary (R := S)).comp (steinbergMap f)) (x : Steinberg R) = 1
    rw [projection_natural f]
    change elementaryMap f (toElementary (x : Steinberg R)) = 1
    rw [hx, map_one])

section DefinitionTypes

set_option linter.checkUnivs false

abbrev FiniteGeneratorType := Type u → ℕ → Type u
abbrev finiteGeneratorModel : FiniteGeneratorType := FiniteGenerator
abbrev FiniteRelatorsType :=
  ∀ (R : Type u) [Ring R] (n : ℕ), Set (FreeGroup (FiniteGenerator R n))
abbrev FiniteSteinbergType := ∀ (R : Type u) [Ring R], ℕ → Type u
abbrev FiniteGeneratorElementType :=
  ∀ {R : Type u} [Ring R] {n : ℕ}, FiniteGenerator R n → FiniteSteinberg R n
abbrev StabilizeType :=
  ∀ {R : Type u} [Ring R] {n m : ℕ}, n ≤ m → (FiniteSteinberg R n →* FiniteSteinberg R m)
abbrev FiniteToStableType :=
  ∀ {R : Type u} [Ring R] (n : ℕ), FiniteSteinberg R n →* Steinberg R
abbrev FiniteSteinbergLimitType := ∀ (R : Type u) [Ring R], Type u
abbrev OfStageType :=
  ∀ {R : Type u} [Ring R] (n : ℕ), FiniteSteinberg R (n + 3) →* FiniteSteinbergLimit R
abbrev LimitToStableType :=
  ∀ {R : Type u} [Ring R], FiniteSteinbergLimit R →* Steinberg R
abbrev SteinbergType := ∀ (R : Type u) [Ring R], Type u
abbrev StableGeneratorElementType :=
  ∀ {R : Type u} [Ring R], StableSteinberg.Generator R → Steinberg R
abbrev ToElementaryType := ∀ {R : Type u} [Ring R], Steinberg R →* Elementary R
abbrev KernelType := ∀ (R : Type u) [Ring R], Subgroup (Steinberg R)
abbrev SteinbergMapType :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S], (R →+* S) → (Steinberg R →* Steinberg S)
abbrev ElementaryMapType :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S], (R →+* S) → (Elementary R →* Elementary S)
abbrev KernelMapType :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S], (R →+* S) → (K₂ R →* K₂ S)

end DefinitionTypes

def FiniteAdd : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : R),
    finiteGenerator ⟨i, j, hij, a⟩ * finiteGenerator ⟨i, j, hij, b⟩ =
      finiteGenerator ⟨i, j, hij, a + b⟩

def FiniteDisjoint : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (g h : FiniteGenerator R n)
    (_hjk : g.col ≠ h.row) (_hil : g.row ≠ h.col),
    ⁅finiteGenerator g, finiteGenerator h⁆ = 1

def FiniteChain : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (a b : R),
    ⁅finiteGenerator ⟨i, j, hij, a⟩, finiteGenerator ⟨j, k, hjk, b⟩⁆ =
      finiteGenerator ⟨i, k, hik, a * b⟩

def FiniteReverseChain : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (a b : R),
    ⁅finiteGenerator ⟨i, j, hij, a⟩, finiteGenerator ⟨k, i, hki, b⟩⁆ =
      finiteGenerator ⟨k, j, hkj, -(b * a)⟩

def FiniteExistsUniqueLift : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} {G : Type z} [Group G] (x : FiniteGenerator R n → G),
    (∀ r ∈ finiteRelators R n, FreeGroup.lift x r = 1) →
      ∃! f : FiniteSteinberg R n →* G, ∀ g, f (finiteGenerator g) = x g

def StabilizeGenerator : Prop :=
  ∀ {R : Type u} [Ring R] {n m : ℕ} (h : n ≤ m) (g : FiniteGenerator R n),
    stabilize h (finiteGenerator g) = finiteGenerator (g.castLE h)

def FiniteToStableGenerator : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (g : FiniteGenerator R n),
    toStable n (finiteGenerator g) = generator g.toStable

def OfStageStabilize : Prop :=
  ∀ {R : Type u} [Ring R] {n m : ℕ} (h : n ≤ m) (x : FiniteSteinberg R (n + 3)),
    ofStage m (stabilize (Nat.add_le_add_right h 3) x) = ofStage n x

def LimitToStableOfStage : Prop :=
  ∀ {R : Type u} [Ring R] (n : ℕ) (x : FiniteSteinberg R (n + 3)),
    limitToStable (ofStage n x) = toStable (n + 3) x

def LimitToStableBijective : Prop :=
  ∀ {R : Type u} [Ring R], Function.Bijective (limitToStable (R := R))

def ExistsStableEquiv : Prop :=
  ∀ {R : Type u} [Ring R], ∃ e : FiniteSteinbergLimit R ≃* Steinberg R,
    ∀ (n : ℕ) (g : FiniteGenerator R (n + 3)),
      e (ofStage n (finiteGenerator g)) = generator g.toStable

def ToElementaryGenerator : Prop :=
  ∀ {R : Type u} [Ring R] (g : StableSteinberg.Generator R),
    toElementary (generator g) = elementary g

def ToElementarySurjective : Prop :=
  ∀ {R : Type u} [Ring R], Function.Surjective (toElementary (R := R))

def KernelEq : Prop :=
  ∀ (R : Type u) [Ring R], K₂ R = (toElementary (R := R)).ker

def SteinbergMapGenerator : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) (g : StableSteinberg.Generator R),
    steinbergMap f (generator g) = generator ⟨g.row, g.col, g.distinct, f g.coeff⟩

def ElementaryMapCoe : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) (x : Elementary R),
    (elementaryMap f x : StableLinear.StableGL S) = StableLinear.map f x

def ElementaryMapGenerator : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) (g : StableSteinberg.Generator R),
    elementaryMap f (elementary g) = elementary ⟨g.row, g.col, g.distinct, f g.coeff⟩

def ProjectionNatural : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S),
    (toElementary (R := S)).comp (steinbergMap f) = (elementaryMap f).comp toElementary

def KernelMapCoe : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) (x : K₂ R),
    (k₂Map f x : Steinberg S) = steinbergMap f x

def SteinbergMapId : Prop :=
  ∀ {R : Type u} [Ring R], steinbergMap (RingHom.id R) = MonoidHom.id (Steinberg R)

def SteinbergMapComp : Prop :=
  ∀ {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T), steinbergMap (g.comp f) = (steinbergMap g).comp (steinbergMap f)

def ElementaryMapId : Prop :=
  ∀ {R : Type u} [Ring R], elementaryMap (RingHom.id R) = MonoidHom.id (Elementary R)

def ElementaryMapComp : Prop :=
  ∀ {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T), elementaryMap (g.comp f) = (elementaryMap g).comp (elementaryMap f)

def KernelMapId : Prop :=
  ∀ {R : Type u} [Ring R], k₂Map (RingHom.id R) = MonoidHom.id (K₂ R)

def KernelMapComp : Prop :=
  ∀ {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T), k₂Map (g.comp f) = (k₂Map g).comp (k₂Map f)

end KTheoryFoundations.Specs.SteinbergPresentation
