import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanRealizationLifting
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularCounitInjectivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanHomotopyPullback
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-! Path lifting for a Kan fibration. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial Topology unitInterval
open SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.KanHomotopyPullback

open TopologyModelSpec

abbrev PathHomotopyPullback := @KanHomotopyPullbackSpec.PathHomotopyPullback
abbrev kanPullbackComparison := @KanHomotopyPullbackSpec.kanPullbackComparison

/-- Restriction of lifted paths to an endpoint has the lifting property with
respect to all monomorphisms, by the pushout-product theorem. The assertion
also holds for restriction along any anodyne extension in place of the
endpoint inclusion. -/
theorem restriction_rlp_monomorphisms
    {A B E Z : SSet.{u}} {i : A ⟶ B} (hi : SSet.anodyneExtensions i)
    (g : E ⟶ Z) [Fibration g]
    (sq : internalHom.PullbackObjObj i g) :
    (MorphismProperty.monomorphisms SSet).rlp sq.π := by
  intro U V j hj
  have : Mono j := hj
  let prism := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prism sq]
  exact (SSet.anodyneExtensions_pushoutObjObjι' prism hi) g
    ((HomotopicalAlgebra.fibration_iff g).1 inferInstance)

/-- The two inclusions of the ends of the cylinder have disjoint images. -/
private theorem mono_cylinder_ends (D : SSet.{u}) :
    Mono (coprod.desc (SSet.ι₀ : D ⟶ _) SSet.ι₁) := by
  let j : D ⨿ D ⟶ D ⊗ Δ[1] := coprod.desc SSet.ι₀ SSet.ι₁
  change Mono j
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  have cover (x : (D ⨿ D).obj m) :
      (∃ a, (coprod.inl : D ⟶ D ⨿ D).app m a = x) ∨
      (∃ a, (coprod.inr : D ⟶ D ⨿ D).app m a = x) := by
    let hc := isColimitOfPreserves ((evaluation _ _).obj m) (coprodIsCoprod D D)
    obtain ⟨⟨k⟩, a, ha⟩ := Types.jointly_surjective_of_isColimit hc x
    cases k
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩
  have ja (a : D.obj m) :
      j.app m ((coprod.inl : D ⟶ D ⨿ D).app m a) = SSet.ι₀.app m a := by
    have h : (coprod.inl : D ⟶ D ⨿ D) ≫ j = SSet.ι₀ := coprod.inl_desc _ _
    exact congrArg (fun k : D ⟶ D ⊗ Δ[1] => k.app m a) h
  have jb (a : D.obj m) :
      j.app m ((coprod.inr : D ⟶ D ⨿ D).app m a) = SSet.ι₁.app m a := by
    have h : (coprod.inr : D ⟶ D ⨿ D) ≫ j = SSet.ι₁ := coprod.inr_desc _ _
    exact congrArg (fun k : D ⟶ D ⊗ Δ[1] => k.app m a) h
  have cut (a b : D.obj m) : SSet.ι₀.app m a ≠ SSet.ι₁.app m b := by
    intro h
    have he := congrArg (fun z : (D ⊗ Δ[1]).obj m =>
      SSet.stdSimplex.asOrderHom z.2 0) h
    change (0 : Fin 2) = 1 at he
    exact Fin.zero_ne_one he
  intro x y h
  rcases cover x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cover y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [ja, ja] at h
    exact congrArg _ (congrArg Prod.fst h)
  · rw [ja, jb] at h
    exact (cut a b h).elim
  · rw [jb, ja] at h
    exact (cut b a h.symm).elim
  · rw [jb, jb] at h
    exact congrArg _ (congrArg Prod.fst h)

/-- An all-monomorphism right lifting property gives a section and a homotopy
over the target after realization. -/
theorem realization_homotopyInverse_of_rlp_monomorphisms {D E : SSet.{u}}
    (p : D ⟶ E) (hp : (MorphismProperty.monomorphisms SSet).rlp p) :
    P202Specs.Topology.HasHomotopyInverse (realization.map p).hom := by
  have h₀ : CommSq (initial.to D) (initial.to E) p (𝟙 E) := ⟨by simp⟩
  have : HasLiftingProperty (initial.to E) p := hp _ inferInstance
  let s : E ⟶ D := h₀.lift
  have hsp : s ≫ p = 𝟙 E := h₀.fac_right
  let j : D ⨿ D ⟶ D ⊗ Δ[1] := coprod.desc SSet.ι₀ SSet.ι₁
  have : Mono j := mono_cylinder_ends D
  have : HasLiftingProperty j p := hp _ inferInstance
  have h₁ : CommSq (coprod.desc (p ≫ s) (𝟙 D)) j p (fst D _ ≫ p) := by
    constructor
    apply coprod.hom_ext <;> simp [j, hsp]
  have e₀ : SSet.ι₀ ≫ h₁.lift = p ≫ s := by
    have h : (coprod.inl : D ⟶ D ⨿ D) ≫ j = SSet.ι₀ :=
      coprod.inl_desc _ _
    rw [← h, Category.assoc]
    rw [h₁.fac_left, coprod.inl_desc]
  have e₁ : SSet.ι₁ ≫ h₁.lift = 𝟙 D := by
    have h : (coprod.inr : D ⟶ D ⨿ D) ≫ j = SSet.ι₁ :=
      coprod.inr_desc _ _
    rw [← h, Category.assoc]
    rw [h₁.fac_left, coprod.inr_desc]
  refine ⟨(realization.map s).hom, ?_, ?_⟩
  · have h := Topology.simplicialCylinderHomotopy h₁.lift e₀ e₁
    change (realization.map (p ≫ s)).hom.Homotopic (realization.map (𝟙 D)).hom at h
    rw [realization.map_comp, realization.map_id, TopCat.hom_comp, TopCat.hom_id] at h
    exact h
  · have e : (realization.map p).hom.comp (realization.map s).hom =
        ContinuousMap.id _ := by
      have h := congrArg (fun k : E ⟶ E => realization.map k) hsp
      change realization.map (s ≫ p) = realization.map (𝟙 E) at h
      rw [realization.map_comp, realization.map_id] at h
      exact congrArg TopCat.Hom.hom h
    rw [e]

section SimplicialPaths

open Opposite

private abbrev Interval : SSet.{u} := Δ[1]

/-- Simplicial paths parameterized by the standard one-simplex. -/
abbrev SimplicialPaths (X : SSet.{u}) : SSet.{u} := (ihom Interval).obj X

private def insertEnd (j : Fin 2) (X : SSet.{u}) : X ⟶ Interval ⊗ X :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 X)

/-- Evaluation of a simplicial path at vertex `j` of the interval. -/
def pathEnd (j : Fin 2) (X : SSet.{u}) : SimplicialPaths X ⟶ X :=
  insertEnd j _ ≫ (ihom.ev Interval).app X

private theorem insertEnd_natural (j : Fin 2) {X Y : SSet.{u}} (f : X ⟶ Y) :
    insertEnd j X ≫ Interval ◁ f = f ≫ insertEnd j Y := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [insertEnd]

@[reassoc]
theorem comp_pathEnd (j : Fin 2) {X T : SSet.{u}} (f : T ⟶ SimplicialPaths X) :
    f ≫ pathEnd j X = insertEnd j T ≫ uncurry f := by
  rw [pathEnd, uncurry_eq, ← Category.assoc, ← insertEnd_natural, Category.assoc]

@[reassoc (attr := simp)]
theorem pathEnd_natural (j : Fin 2) {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom Interval).map f ≫ pathEnd j Y = pathEnd j X ≫ f := by
  rw [comp_pathEnd, pathEnd, Category.assoc, uncurry_ihom_map]

/-- The constant simplicial paths in a simplicial set, for any parameter object. -/
def constantPaths (A X : SSet.{u}) : X ⟶ (ihom A).obj X :=
  curry (snd A X)

@[reassoc (attr := simp)]
theorem constantPaths_pathEnd (j : Fin 2) (X : SSet.{u}) :
    constantPaths Interval X ≫ pathEnd j X = 𝟙 X := by
  rw [comp_pathEnd, constantPaths, uncurry_curry]
  exact lift_snd _ _

@[reassoc (attr := simp)]
theorem constantPaths_natural (A : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantPaths A X ≫ (ihom A).map f = f ≫ constantPaths A Y := by
  rw [constantPaths, constantPaths, ← curry_natural_left, ← curry_natural_right]
  simp

/-- Pointwise minimum on monotone maps into `[1]`. -/
private def intervalMin : Interval.{u} ⊗ Interval.{u} ⟶ Interval.{u} where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk (SSet.stdSimplex.asOrderHom x.1 ⊓ SSet.stdSimplex.asOrderHom x.2))
  naturality m n f := by
    ext x
    rfl

private abbrev intervalConst (j : Fin 2) (X : SSet.{u}) : X ⟶ Interval :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)

private theorem intervalMin_apply {m : SimplexCategoryᵒᵖ}
    (x : (Interval.{u} ⊗ Interval).obj m) (k : Fin (m.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom (intervalMin.app m x) k =
      min (SSet.stdSimplex.asOrderHom x.1 k) (SSet.stdSimplex.asOrderHom x.2 k) := by
  rfl

@[reassoc (attr := simp)]
private theorem intervalMin_zero_left {W : SSet.{u}} (f : W ⟶ Interval) :
    lift (intervalConst 0 W) f ≫ intervalMin = intervalConst 0 W := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  change (SSet.stdSimplex.asOrderHom
    (intervalMin.app m ((lift (intervalConst 0 W) f).app m x)) k).val = (SSet.stdSimplex.asOrderHom ((intervalConst 0 W).app m x) k).val
  rw [intervalMin_apply]
  exact congrArg Fin.val (min_eq_left (Fin.zero_le _))

@[reassoc (attr := simp)]
private theorem intervalMin_zero_right {W : SSet.{u}} (f : W ⟶ Interval) :
    lift f (intervalConst 0 W) ≫ intervalMin = intervalConst 0 W := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  change (SSet.stdSimplex.asOrderHom
    (intervalMin.app m ((lift f (intervalConst 0 W)).app m x)) k).val = (SSet.stdSimplex.asOrderHom ((intervalConst 0 W).app m x) k).val
  rw [intervalMin_apply]
  exact congrArg Fin.val (min_eq_right (Fin.zero_le _))

@[reassoc (attr := simp)]
private theorem intervalMin_one_right {W : SSet.{u}} (f : W ⟶ Interval) :
    lift f (intervalConst 1 W) ≫ intervalMin = f := by
  ext m x
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  change (SSet.stdSimplex.asOrderHom
    (intervalMin.app m ((lift f (intervalConst 1 W)).app m x)) k).val = (SSet.stdSimplex.asOrderHom (f.app m x) k).val
  rw [intervalMin_apply]
  exact congrArg Fin.val (min_eq_left (Fin.le_last _))

/-- Shorten a path by taking the pointwise minimum of its argument and the
cylinder parameter. -/
private def shortenAlong {X T : SSet.{u}} (a : T ⟶ SimplicialPaths X) (s : T ⟶ Interval) :
    T ⟶ SimplicialPaths X :=
  curry (lift (lift (fst Interval T) (snd Interval T ≫ s) ≫ intervalMin)
    (snd Interval T ≫ a) ≫ (ihom.ev Interval).app X)

private theorem comp_shortenAlong {X T W : SSet.{u}} (a : T ⟶ SimplicialPaths X)
    (s : T ⟶ Interval) (f : W ⟶ T) :
    f ≫ shortenAlong a s = shortenAlong (f ≫ a) (f ≫ s) := by
  rw [shortenAlong, shortenAlong, ← curry_natural_left]
  simp only [comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc]

private theorem shortenAlong_zero {X T : SSet.{u}} (a : T ⟶ SimplicialPaths X) :
    shortenAlong a (intervalConst 0 T) = a ≫ pathEnd 0 X ≫ constantPaths Interval X := by
  apply uncurry_injective
  rw [shortenAlong, uncurry_curry, ← Category.assoc a,
    uncurry_natural_left, constantPaths, uncurry_curry, whiskerLeft_snd]
  simp only [SSet.comp_const, intervalMin_zero_right, pathEnd, insertEnd,
    comp_lift_assoc, Category.comp_id]

private theorem shortenAlong_one {X T : SSet.{u}} (a : T ⟶ SimplicialPaths X) :
    shortenAlong a (intervalConst 1 T) = a := by
  apply uncurry_injective
  rw [shortenAlong, uncurry_curry, uncurry_eq]
  simp only [SSet.comp_const, intervalMin_one_right]
  congr 1

@[reassoc (attr := simp)]
private theorem shortenAlong_eval_zero {X T : SSet.{u}} (a : T ⟶ SimplicialPaths X)
    (s : T ⟶ Interval) :
    shortenAlong a s ≫ pathEnd 0 X = a ≫ pathEnd 0 X := by
  rw [comp_pathEnd, shortenAlong, uncurry_curry, comp_pathEnd]
  simp only [uncurry_eq, insertEnd, comp_lift_assoc, lift_fst, lift_snd_assoc,
    Category.id_comp, intervalMin_zero_left, lift_whiskerLeft_assoc]

/-- The space of pairs `(x, γ)` with `g (γ(0)) = f x`. -/
abbrev LiftedPathPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :=
  pullback f (pathEnd 0 Y ≫ g)

/-- Include the strict pullback by taking the constant path at its second point. -/
def constantLiftedPath {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ⟶ LiftedPathPullback f g :=
  pullback.lift (pullback.fst f g) (pullback.snd f g ≫ constantPaths Interval Y)
    (by simp [pullback.condition])

/-- Evaluating the lifted path at its start retracts onto the strict pullback. -/
def evalLiftedPath {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    LiftedPathPullback f g ⟶ pullback f g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pathEnd 0 Y)
    (by simpa using (pullback.condition (f := f) (g := pathEnd 0 Y ≫ g)))

/-- Shortening the lifted path from its start gives the cylinder homotopy
of the lifted path pullback onto the strict pullback. -/
theorem constantLiftedPath_homotopyInverse {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    P202Specs.Topology.HasHomotopyInverse (realization.map (constantLiftedPath f g)).hom := by
  let D := LiftedPathPullback f g
  let P := pullback f g
  let d₁ : D ⟶ X := pullback.fst _ _
  let d₂ : D ⟶ SimplicialPaths Y := pullback.snd _ _
  let H : D ⊗ Interval ⟶ D :=
    pullback.lift (fst D _ ≫ d₁) (shortenAlong (fst D _ ≫ d₂) (snd D _)) (by
      simp only [Category.assoc, shortenAlong_eval_zero_assoc]
      have hd : d₁ ≫ f = d₂ ≫ pathEnd 0 Y ≫ g := pullback.condition
      simpa only [Category.assoc] using congrArg (fun k : D ⟶ Z => fst D Interval ≫ k) hd)
  have h₀ : SSet.ι₀ ≫ H = evalLiftedPath f g ≫ constantLiftedPath f g := by
    apply pullback.hom_ext
    · simp [H, d₁, evalLiftedPath, constantLiftedPath]
    · simp [H, d₂, evalLiftedPath, constantLiftedPath, comp_shortenAlong]
      exact shortenAlong_zero _
  have h₁ : SSet.ι₁ ≫ H = 𝟙 D := by
    apply pullback.hom_ext
    · simp [H, d₁]
    · simp [H, d₂, comp_shortenAlong]
      exact shortenAlong_one _
  have hP : constantLiftedPath f g ≫ evalLiftedPath f g = 𝟙 P := by
    apply pullback.hom_ext <;> simp [P, evalLiftedPath, constantLiftedPath]
  refine ⟨(realization.map (evalLiftedPath f g)).hom, ?_, ?_⟩
  · have h := congrArg (fun k : P ⟶ P => realization.map k) hP
    rw [realization.map_comp, realization.map_id] at h
    rw [← TopCat.hom_comp, h, TopCat.hom_id]
  · have h := Topology.simplicialCylinderHomotopy H h₀ h₁
    change (realization.map (evalLiftedPath f g ≫ constantLiftedPath f g)).hom.Homotopic
      (realization.map (𝟙 D)).hom at h
    rw [realization.map_comp, realization.map_id, TopCat.hom_comp, TopCat.hom_id] at h
    exact h

private theorem deltaZero_anodyne :
    SSet.anodyneExtensions (SSet.stdSimplex.δ (0 : Fin 2) :
      (Δ[0] : SSet.{u}) ⟶ Interval) := by
  have he : Λ[1, (1 : Fin 2)] = SSet.stdSimplex.face.{u} {(0 : Fin 2)}ᶜ := by
    rw [SSet.horn_eq_iSup]
    apply le_antisymm
    · refine iSup_le fun j => ?_
      have hj : j.val = 0 := by
        have hh : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
        exact (hh j.val).resolve_right j.property
      rw [hj]
    · exact le_iSup (fun j : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) =>
        SSet.stdSimplex.face.{u} {j.val}ᶜ) ⟨0, Fin.zero_ne_one⟩
  let e := SSet.stdSimplex.faceSingletonComplIso.{u} (0 : Fin 2) ≪≫
    SSet.Subcomplex.eqToIso he.symm
  refine (SSet.anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk' (SSet.stdSimplex.δ (0 : Fin 2)) Λ[1, (1 : Fin 2)].ι e (Iso.refl _) ?_)).2
    (SSet.anodyneExtensions.horn_ι 1)
  simp [e]

private theorem restrict_deltaZero (Y : SSet.{u}) :
    (pre (SSet.stdSimplex.δ (0 : Fin 2))).app Y =
      pathEnd 1 Y ≫ constantPaths Δ[0] Y := by
  apply uncurry_injective
  rw [← Category.id_comp ((pre _).app Y), uncurry_pre_app, uncurry_id_eq_ev,
    uncurry_natural_left, constantPaths, uncurry_curry, whiskerLeft_snd,
    pathEnd, ← Category.assoc, SSet.stdSimplex.δ_zero_eq_const]
  rfl

private theorem mono_constantZeroPaths (Y : SSet.{u}) :
    Mono (constantPaths (Δ[0] : SSet.{u}) Y) := by
  let A : SSet.{u} := Δ[0]
  let e : (ihom A).obj Y ⟶ A ⊗ (ihom A).obj Y :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have he (f : Y ⟶ (ihom A).obj Y) :
      f ≫ e = lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Y) ≫ A ◁ f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, Category.assoc, lift_fst, whiskerLeft_fst]
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [e, Category.assoc, lift_snd, Category.comp_id, whiskerLeft_snd]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have h : constantPaths A Y ≫ (e ≫ (ihom.ev A).app Y) = 𝟙 Y := by
    rw [← Category.assoc, he, Category.assoc, ← uncurry_eq, constantPaths, uncurry_curry]
    exact lift_snd _ _
  exact mono_of_mono_fac h

/-- A base path and its prescribed lifted endpoint can be lifted relative to
any simplicial subobject on which the lift is already given. -/
theorem lift_paths_with_endpoint {U V Y Z : SSet.{u}} (i : U ⟶ V) [Mono i]
    (g : Y ⟶ Z) [Fibration g] (a : U ⟶ SimplicialPaths Y) (b : V ⟶ Y)
    (c : V ⟶ SimplicialPaths Z) (hb : a ≫ pathEnd 1 Y = i ≫ b)
    (hc : a ≫ (ihom Interval).map g = i ≫ c)
    (hbc : b ≫ g = c ≫ pathEnd 1 Z) :
    ∃ r : V ⟶ SimplicialPaths Y,
      i ≫ r = a ∧ r ≫ pathEnd 1 Y = b ∧ r ≫ (ihom Interval).map g = c := by
  let A : SSet.{u} := Δ[0]
  let d : A ⟶ Interval := SSet.stdSimplex.δ (0 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom d g
  let p : SimplicialPaths Y ⟶ q.pt := q.π
  let e₁ : q.pt ⟶ (ihom A).obj Y := q.fst
  let e₂ : q.pt ⟶ SimplicialPaths Z := q.snd
  have hp₁ : p ≫ e₁ = (pre d).app Y := q.π_fst
  have hp₂ : p ≫ e₂ = (ihom Interval).map g := q.π_snd
  have hq : (MorphismProperty.monomorphisms SSet).rlp p :=
    restriction_rlp_monomorphisms deltaZero_anodyne g q
  have hab : (b ≫ constantPaths A Y) ≫ (ihom A).map g = c ≫ (pre d).app Z := by
    rw [Category.assoc, constantPaths_natural, ← Category.assoc, hbc, Category.assoc,
      restrict_deltaZero]
  let k : V ⟶ q.pt := q.isPullback.lift (b ≫ constantPaths A Y) c hab
  have hk₁ : k ≫ e₁ = b ≫ constantPaths A Y := q.isPullback.lift_fst ..
  have hk₂ : k ≫ e₂ = c := q.isPullback.lift_snd ..
  have h : CommSq a i p k := by
    constructor
    apply q.hom_ext
    · change (a ≫ p) ≫ e₁ = (i ≫ k) ≫ e₁
      simp only [Category.assoc, hp₁, hk₁]
      rw [restrict_deltaZero, ← Category.assoc, hb, Category.assoc]
    · change (a ≫ p) ≫ e₂ = (i ≫ k) ≫ e₂
      simpa only [Category.assoc, hp₂, hk₂] using hc
  have : HasLiftingProperty i p := hq _ (MorphismProperty.monomorphisms.infer_property i)
  let r : V ⟶ SimplicialPaths Y := h.lift
  have hr : r ≫ p = k := h.fac_right
  refine ⟨r, h.fac_left, ?_, ?_⟩
  · have hm := mono_constantZeroPaths Y
    rw [← cancel_mono (constantPaths A Y), Category.assoc, ← restrict_deltaZero,
      ← hp₁, ← Category.assoc, hr, hk₁]
  · rw [← hp₂, ← Category.assoc, hr, hk₂]

/-- The intermediate pullback fixes the starting point of the base path. -/
abbrev StartingPathPullback {X Z : SSet.{u}} (f : X ⟶ Z) :=
  pullback f (pathEnd 0 Z)

/-- The simplicial path homotopy pullback of two maps. Its paths start at the
image under `f` and end at the image under `g`. -/
abbrev SimplicialPathPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :=
  pullback (pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) g

/-- Forget the lift, retaining the base path and the terminal point of its lift. -/
def forgetLiftedPath {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    LiftedPathPullback f g ⟶ SimplicialPathPullback f g := by
  let a : LiftedPathPullback f g ⟶ StartingPathPullback f :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (ihom Interval).map g) (by
      simpa using pullback.condition (f := f) (g := pathEnd 0 Y ≫ g))
  exact pullback.lift a (pullback.snd _ _ ≫ pathEnd 1 Y) (by simp [a])

/-- Forgetting the lifted path has the right lifting property against all
monomorphisms. In particular its realization has a homotopy inverse. -/
theorem forgetLiftedPath_rlp_monomorphisms {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Fibration g] : (MorphismProperty.monomorphisms SSet).rlp (forgetLiftedPath f g) := by
  intro U V i hi
  have : Mono i := hi
  constructor
  intro t b h
  let y : V ⟶ Y := b ≫ pullback.snd _ _
  let c : V ⟶ SimplicialPaths Z := b ≫ pullback.fst _ _ ≫ pullback.snd f (pathEnd 0 Z)
  let x : V ⟶ X := b ≫ pullback.fst _ _ ≫ pullback.fst f (pathEnd 0 Z)
  let a : U ⟶ SimplicialPaths Y := t ≫ pullback.snd _ _
  have hy : a ≫ pathEnd 1 Y = i ≫ y := by
    simpa [a, y, forgetLiftedPath, Category.assoc] using
      congrArg (fun k : U ⟶ SimplicialPathPullback f g => k ≫ pullback.snd _ _) h.w
  have hc : a ≫ (ihom Interval).map g = i ≫ c := by
    simpa [a, c, forgetLiftedPath, Category.assoc] using
      congrArg (fun k : U ⟶ SimplicialPathPullback f g =>
        k ≫ pullback.fst _ _ ≫ pullback.snd f (pathEnd 0 Z)) h.w
  have hx : t ≫ pullback.fst _ _ = i ≫ x := by
    simpa [x, forgetLiftedPath, Category.assoc] using
      congrArg (fun k : U ⟶ SimplicialPathPullback f g =>
        k ≫ pullback.fst _ _ ≫ pullback.fst f (pathEnd 0 Z)) h.w
  have hyc : y ≫ g = c ≫ pathEnd 1 Z := by
    simpa only [y, c, Category.assoc] using congrArg (fun k => b ≫ k)
      (pullback.condition (f := pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) (g := g)).symm
  obtain ⟨r, hr₀, hr₁, hr₂⟩ := lift_paths_with_endpoint i g a y c hy hc hyc
  have hxc : x ≫ f = c ≫ pathEnd 0 Z := by
    simp only [x, c, Category.assoc, pullback.condition]
  have hxr : x ≫ f = r ≫ pathEnd 0 Y ≫ g := by
    rw [hxc, ← hr₂, Category.assoc, pathEnd_natural]
  refine ⟨⟨pullback.lift x r hxr, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · simpa using hx.symm
    · simpa [a] using hr₀
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [forgetLiftedPath, x]
      · simpa [forgetLiftedPath, c] using hr₂
    · simpa [forgetLiftedPath, y] using hr₁

/-- The constant-path inclusion into the simplicial path homotopy pullback. -/
def simplicialPullbackComparison {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ⟶ SimplicialPathPullback f g :=
  constantLiftedPath f g ≫ forgetLiftedPath f g

/-- The realized constant-path map into the simplicial path model has an
actual homotopy inverse. -/
theorem simplicialPullbackComparison_homotopyInverse {X Y Z : SSet.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [Fibration g] :
    P202Specs.Topology.HasHomotopyInverse (realization.map (simplicialPullbackComparison f g)).hom := by
  unfold simplicialPullbackComparison
  rw [realization.map_comp, TopCat.hom_comp]
  exact P202.Topology.homotopyInverse_comp _ _
    (constantLiftedPath_homotopyInverse f g)
    (realization_homotopyInverse_of_rlp_monomorphisms _ (forgetLiftedPath_rlp_monomorphisms f g))

open private productInverse productInverseCurried productInverse_projection productInverse_endpoint
  intervalVertex_zero intervalVertex_one from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- The ordinary cylinder product works here since the interval is locally compact. -/
private def realizedCylinder (X : SSet.{u}) :
    C(realization.obj X × I, realization.obj (X ⊗ Interval)) := by
  let : LocallyCompactSpace (realization.obj Interval.{u}) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hc : Continuous (productInverse (X := X) (Y := Interval)) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Interval)
  exact ⟨fun p => productInverse (p.1, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.2)),
    hc.comp (continuous_fst.prodMk
      (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
        (continuous_uliftUp.comp continuous_snd)))⟩

private theorem realizedCylinder_zero (X : SSet.{u}) (x : realization.obj X) :
    realizedCylinder X (x, 0) = realization.map SSet.ι₀ x := by
  change productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0)) = _
  rw [← intervalVertex_zero, productInverse_endpoint]
  rfl

private theorem realizedCylinder_one (X : SSet.{u}) (x : realization.obj X) :
    realizedCylinder X (x, 1) = realization.map SSet.ι₁ x := by
  change productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1)) = _
  rw [← intervalVertex_one, productInverse_endpoint]
  rfl

private theorem realizedCylinder_projections (X : SSet.{u}) (x : realization.obj X) (t : I) :
    (realization.map (fst X Interval) (realizedCylinder X (x, t)),
     realization.map (snd X Interval) (realizedCylinder X (x, t))) =
       (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)) := by
  obtain ⟨e, he⟩ := Topology.realizationProduct X Interval
  let q : compactlyGeneratedProduct (realization.obj X) (realization.obj Interval) :=
    (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))
  let z := e.inv q
  have hz : (realization.map (fst X Interval) z, realization.map (snd X Interval) z) = q :=
    (he z).symm.trans (e.inv_hom_id_apply q)
  change (_, _) = q
  have hi : realizedCylinder X (x, t) = z := by
    change productInverse q = z
    rw [← hz]
    exact productInverse_projection X Interval z
  rwa [hi]

private theorem realizedCylinder_natural {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : realization.obj X) (t : I) :
    realization.map (f ▷ Interval) (realizedCylinder X (x, t)) =
      realizedCylinder Y (realization.map f x, t) := by
  obtain ⟨e, he⟩ := Topology.realizationProduct Y Interval
  apply (TopCat.homeoOfIso e).injective
  change e.hom _ = e.hom _
  rw [he, he, realizedCylinder_projections]
  apply Prod.ext
  · rw [← TopCat.comp_app, ← Functor.map_comp, whiskerRight_fst,
      Functor.map_comp, TopCat.comp_app]
    exact congrArg (fun p => realization.map f p.1) (realizedCylinder_projections X x t)
  · simp only [← TopCat.comp_app, ← Functor.map_comp, whiskerRight_snd]
    exact congrArg Prod.snd (realizedCylinder_projections X x t)

private def evalRight (X : SSet.{u}) : SimplicialPaths X ⊗ Interval ⟶ X :=
  (β_ (SimplicialPaths X) Interval).hom ≫ (ihom.ev Interval).app X

private theorem endpoint_evalRight (j : Fin 2) (X : SSet.{u}) :
    lift (𝟙 (SimplicialPaths X)) (intervalConst j _) ≫ evalRight X = pathEnd j X := by
  rw [evalRight, ← Category.assoc, pathEnd]
  rfl

/-- Realize a simplicial path to an ordinary compact-open path. -/
def realizePath (X : SSet.{u}) :
    C(realization.obj (SimplicialPaths X), C(I, realization.obj X)) :=
  ((realization.map (evalRight X)).hom.comp (realizedCylinder (SimplicialPaths X))).curry

@[simp]
theorem realizePath_zero (X : SSet.{u}) (x : realization.obj (SimplicialPaths X)) :
    realizePath X x 0 = realization.map (pathEnd 0 X) x := by
  change realization.map (evalRight X) (realizedCylinder _ (x, 0)) = _
  rw [realizedCylinder_zero, ← TopCat.comp_app, ← Functor.map_comp]
  exact CategoryTheory.congr_fun (congrArg realization.map (endpoint_evalRight 0 X)) x

@[simp]
theorem realizePath_one (X : SSet.{u}) (x : realization.obj (SimplicialPaths X)) :
    realizePath X x 1 = realization.map (pathEnd 1 X) x := by
  change realization.map (evalRight X) (realizedCylinder _ (x, 1)) = _
  rw [realizedCylinder_one, ← TopCat.comp_app, ← Functor.map_comp]
  exact CategoryTheory.congr_fun (congrArg realization.map (endpoint_evalRight 1 X)) x

@[simp]
theorem realizePath_const (X : SSet.{u}) (x : realization.obj X) (t : I) :
    realizePath X (realization.map (constantPaths Interval X) x) t = x := by
  change realization.map (evalRight X)
    (realizedCylinder _ (realization.map (constantPaths Interval X) x, t)) = _
  rw [← realizedCylinder_natural, ← TopCat.comp_app, ← Functor.map_comp]
  have h : (constantPaths Interval X ▷ Interval) ≫ evalRight X = fst X Interval := by
    rw [evalRight, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq,
      constantPaths, uncurry_curry, ← lift_snd_fst, lift_snd]
  rw [h]
  exact congrArg Prod.fst (realizedCylinder_projections X x t)

/-- Use both realized projections and the realized path to map the simplicial
path homotopy pullback into the ordinary path homotopy pullback. -/
def realizePathPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    C(realization.obj (SimplicialPathPullback f g),
      PathHomotopyPullback (realization.map f).hom (realization.map g).hom) := by
  let p := pullback.fst (pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) g
  let y := pullback.snd (pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) g
  let x := p ≫ pullback.fst f (pathEnd 0 Z)
  let a := p ≫ pullback.snd f (pathEnd 0 Z)
  let r := (realizePath Z).comp (realization.map a).hom
  have h₀ : a ≫ pathEnd 0 Z = x ≫ f := by
    simp only [a, x, Category.assoc, pullback.condition]
  have h₁ : a ≫ pathEnd 1 Z = y ≫ g := by
    simpa only [a, Category.assoc] using
      (pullback.condition (f := pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) (g := g))
  refine ⟨fun z => ⟨((realization.map x z, realization.map y z), r z), ?_, ?_⟩,
    (((realization.map x).hom.continuous.prodMk (realization.map y).hom.continuous).prodMk
      r.continuous).subtype_mk _⟩
  · change realizePath Z (realization.map a z) 0 = realization.map f (realization.map x z)
    rw [realizePath_zero, ← TopCat.comp_app, ← Functor.map_comp, h₀, Functor.map_comp]
    rfl
  · change realizePath Z (realization.map a z) 1 = realization.map g (realization.map y z)
    rw [realizePath_one, ← TopCat.comp_app, ← Functor.map_comp, h₁, Functor.map_comp]
    rfl

/-- Factoring through the simplicial path object gives the canonical map:
its path is literally constant on the strict pullback. -/
theorem realizePathPullback_comparison {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (realizePathPullback f g).comp (realization.map (simplicialPullbackComparison f g)).hom =
      kanPullbackComparison f g := by
  let p := pullback.fst (pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) g
  let y := pullback.snd (pullback.snd f (pathEnd 0 Z) ≫ pathEnd 1 Z) g
  let x := p ≫ pullback.fst f (pathEnd 0 Z)
  let a := p ≫ pullback.snd f (pathEnd 0 Z)
  let q := simplicialPullbackComparison f g
  have hx : q ≫ x = pullback.fst f g := by
    simp [q, p, x, simplicialPullbackComparison, forgetLiftedPath, constantLiftedPath]
  have hy : q ≫ y = pullback.snd f g := by
    simp [q, y, simplicialPullbackComparison, forgetLiftedPath, constantLiftedPath]
  have ha : q ≫ a = pullback.snd f g ≫ g ≫ constantPaths Interval Z := by
    simp [q, p, a, simplicialPullbackComparison, forgetLiftedPath, constantLiftedPath]
  ext z : 1
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · change realization.map x (realization.map q z) = realization.map (pullback.fst f g) z
      rw [← TopCat.comp_app, ← Functor.map_comp, hx]
    · change realization.map y (realization.map q z) = realization.map (pullback.snd f g) z
      rw [← TopCat.comp_app, ← Functor.map_comp, hy]
  · ext t : 1
    change realizePath Z (realization.map a (realization.map q z)) t =
      realization.map f (realization.map (pullback.fst f g) z)
    rw [← TopCat.comp_app, ← Functor.map_comp, ha, Functor.map_comp, Functor.map_comp,
      TopCat.comp_app, TopCat.comp_app, realizePath_const]
    rw [← TopCat.comp_app, ← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      pullback.condition]

/-- The realized simplicial cylinder is the product with the ordinary interval,
with the homeomorphism given by its canonical projections. -/
def realizationCylinderHomeomorph (T : SSet.{u}) :
    realization.obj (T ⊗ Interval) ≃ₜ realization.obj T × I where
  toFun z := (realization.map (fst T Interval) z,
    (SSet.stdSimplex.toTopObjIsoI.hom (realization.map (snd T Interval) z)).down)
  invFun := realizedCylinder T
  left_inv z := by
    change productInverse (realization.map (fst T Interval) z,
      SSet.stdSimplex.toTopObjIsoI.inv (SSet.stdSimplex.toTopObjIsoI.hom
        (realization.map (snd T Interval) z))) = z
    rw [Iso.hom_inv_id_apply]
    exact productInverse_projection T Interval z
  right_inv := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · change realization.map (fst T Interval) (realizedCylinder T (x, t)) = x
      exact congrArg Prod.fst (realizedCylinder_projections T x t)
    · change (SSet.stdSimplex.toTopObjIsoI.hom
        (realization.map (snd T Interval) (realizedCylinder T (x, t)))).down = t
      have h : realization.map (snd T Interval) (realizedCylinder T (x, t)) =
          SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t) :=
        congrArg Prod.snd (realizedCylinder_projections T x t)
      rw [h, Iso.inv_hom_id_apply]
  continuous_toFun := (realization.map (fst T Interval)).hom.continuous.prodMk
    (continuous_uliftDown.comp (SSet.stdSimplex.toTopObjIsoI.hom.hom.continuous.comp
      (realization.map (snd T Interval)).hom.continuous))
  continuous_invFun := (realizedCylinder T).continuous

private def uncurryRightEquiv (T X : SSet.{u}) :
    (T ⟶ SimplicialPaths X) ≃ (T ⊗ Interval ⟶ X) where
  toFun f := (β_ T Interval).hom ≫ uncurry f
  invFun h := curry ((β_ T Interval).inv ≫ h)
  left_inv f := by simp
  right_inv h := by simp

private theorem uncurryRightEquiv_natural {T W X : SSet.{u}} (f : T ⟶ W)
    (g : W ⟶ SimplicialPaths X) :
    uncurryRightEquiv T X (f ≫ g) = (f ▷ Interval) ≫ uncurryRightEquiv W X g := by
  change (β_ T Interval).hom ≫ uncurry (f ≫ g) = _
  rw [uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]
  rfl

private abbrev PathSpace (Y : TopCat.{u}) := TopCat.of C(I, Y)

private def curryTopEquiv (X Y : TopCat.{u}) :
    (TopCat.of (X × I) ⟶ Y) ≃ (X ⟶ PathSpace Y) where
  toFun f := TopCat.ofHom f.hom.curry
  invFun f := TopCat.ofHom f.hom.uncurry
  left_inv f := by ext ⟨x, t⟩ : 1; rfl
  right_inv f := by ext x t : 2; rfl

/-- Maps into the simplicial path object of the singular complex are exactly
singular families of ordinary paths. -/
def singularPathHomEquiv (T : SSet.{u}) (Y : TopCat.{u}) :
    (T ⟶ SimplicialPaths (TopCat.toSSet.obj Y)) ≃ (T ⟶ TopCat.toSSet.obj (PathSpace Y)) :=
  ((uncurryRightEquiv T (TopCat.toSSet.obj Y)).trans
    ((sSetTopAdj.homEquiv (T ⊗ Interval) Y).symm.trans
      ((Iso.homCongr (TopCat.isoOfHomeo (realizationCylinderHomeomorph T)) (Iso.refl Y)).trans
        (curryTopEquiv (realization.obj T) Y)))).trans
    (sSetTopAdj.homEquiv T (PathSpace Y))

private theorem singularPathHomEquiv_natural {T W : SSet.{u}} (Y : TopCat.{u}) (f : T ⟶ W)
    (g : W ⟶ SimplicialPaths (TopCat.toSSet.obj Y)) :
    singularPathHomEquiv T Y (f ≫ g) = f ≫ singularPathHomEquiv W Y g := by
  apply (sSetTopAdj.homEquiv T (PathSpace Y)).symm.injective
  unfold singularPathHomEquiv
  rw [Adjunction.homEquiv_naturality_left_symm]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [uncurryRightEquiv_natural, Adjunction.homEquiv_naturality_left_symm]
  ext x t : 2
  change ((sSetTopAdj.homEquiv (W ⊗ Interval) Y).symm
      (uncurryRightEquiv W (TopCat.toSSet.obj Y) g))
      (realization.map (f ▷ Interval) (realizedCylinder T (x, t))) =
    ((sSetTopAdj.homEquiv (W ⊗ Interval) Y).symm
      (uncurryRightEquiv W (TopCat.toSSet.obj Y) g))
      (realizedCylinder W (realization.map f x, t))
  rw [realizedCylinder_natural]

/-- On a singular complex the simplicial path object is the singular complex
of the compact-open path space. -/
def singularPathIso (Y : TopCat.{u}) :
    SimplicialPaths (TopCat.toSSet.obj Y) ≅ TopCat.toSSet.obj (PathSpace Y) where
  hom := singularPathHomEquiv _ Y (𝟙 _)
  inv := (singularPathHomEquiv _ Y).symm (𝟙 _)
  hom_inv_id := by
    apply (singularPathHomEquiv _ Y).injective
    rw [singularPathHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← singularPathHomEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Evaluation on the ordinary compact-open interval path space. -/
def evalPath (Y : TopCat.{u}) (t : I) : PathSpace Y ⟶ Y :=
  TopCat.ofHom ⟨fun p => p t, continuous_eval_const t⟩

private def endTime (j : Fin 2) : I :=
  if j = 0 then 0 else 1

private theorem realizedCylinder_end (T : SSet.{u}) (j : Fin 2) (x : realization.obj T) :
    realizedCylinder T (x, endTime j) =
      realization.map (lift (𝟙 T) (intervalConst j T)) x := by
  fin_cases j
  · exact realizedCylinder_zero T x
  · exact realizedCylinder_one T x

/-- The identification of path objects respects both endpoints. -/
theorem singularPathIso_evalPath (Y : TopCat.{u}) (j : Fin 2) :
    (singularPathIso Y).hom ≫ TopCat.toSSet.map (evalPath Y (endTime j)) =
      pathEnd j (TopCat.toSSet.obj Y) := by
  let T := SimplicialPaths (TopCat.toSSet.obj Y)
  let h := evalRight (TopCat.toSSet.obj Y)
  apply (sSetTopAdj.homEquiv T Y).symm.injective
  change (sSetTopAdj.homEquiv T Y).symm
    (singularPathHomEquiv T Y (𝟙 _) ≫ TopCat.toSSet.map (evalPath Y (endTime j))) = _
  rw [Adjunction.homEquiv_naturality_right_symm]
  simp only [singularPathHomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  ext x : 1
  have hh : uncurryRightEquiv T (TopCat.toSSet.obj Y) (𝟙 T) = h := by
    change (β_ T Interval).hom ≫ uncurry (𝟙 T) = h
    rw [uncurry_id_eq_ev]
    rfl
  change ((sSetTopAdj.homEquiv (T ⊗ Interval) Y).symm
      (uncurryRightEquiv T (TopCat.toSSet.obj Y) (𝟙 T)))
      (realizedCylinder T (x, endTime j)) =
    ((sSetTopAdj.homEquiv T Y).symm (pathEnd j (TopCat.toSSet.obj Y))) x
  rw [hh, realizedCylinder_end, ← TopCat.comp_app, ← Adjunction.homEquiv_naturality_left_symm,
    endpoint_evalRight]

end SimplicialPaths

section RealizedStrictPullback

open Opposite Convexity Set
open scoped BigOperators

open private Barycentric Positive realizationChart realizationChart_naturality
  realizationChart_map positive_map_of_epi interiorRealizationEquiv
  InteriorRepresentative InteriorRepresentative.dim InteriorRepresentative.mk
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem sum_weights_below_map {m n : SimplexCategory} (a : m ⟶ n)
    (s : Barycentric m) (j : Fin (n.len + 1)) :
    (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), (s.map a).weights k) =
      ∑ k ∈ Finset.univ.filter (fun k => a.toOrderHom k ≤ j), s.weights k := by
  classical
  let w : Fin (n.len + 1) → ℝ → ℝ := fun k r => if k ≤ j then r else 0
  have h₀ : ∀ k, w k 0 = 0 := by intro k; simp [w]
  have h₁ : ∀ k r t, w k (r + t) = w k r + w k t := by
    intro k r t
    by_cases h : k ≤ j <;> simp [w, h]
  have hw : ((s.map a).weights).sum w = s.weights.sum (fun k => w (a.toOrderHom k)) := by
    rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index h₀ h₁]
    rfl
  rw [Finsupp.sum_fintype _ _ h₀, Finsupp.sum_fintype _ _ (fun k => h₀ _)] at hw
  simpa only [Finset.sum_filter, w] using hw

/-- Positive weights in a simplex distinguish the images under two different
monotone maps. A threshold strictly between the differing values detects a
strict difference in the weights of the two initial segments. -/
private theorem eq_of_barWeight_map_eq {m n : SimplexCategory} {a b : m ⟶ n}
    {s : Barycentric m} (hs : Positive s) (h : s.map a = s.map b) : a = b := by
  classical
  have same j := congrArg
    (fun t : Barycentric n => ∑ k ∈ Finset.univ.filter (fun k => k ≤ j), t.weights k) h
  simp only [sum_weights_below_map] at same
  have compare (a b : m ⟶ n) (h :
      ∀ j : Fin (n.len + 1),
        (∑ k ∈ Finset.univ.filter (fun k => a.toOrderHom k ≤ j), s.weights k) =
          ∑ k ∈ Finset.univ.filter (fun k => b.toOrderHom k ≤ j), s.weights k)
      (i : Fin (m.len + 1)) : b.toOrderHom i ≤ a.toOrderHom i := by
    by_contra! hab
    let j := a.toOrderHom i
    have hle : Finset.univ.filter (fun k => b.toOrderHom k ≤ j) ⊆
        Finset.univ.filter (fun k => a.toOrderHom k ≤ j) := by
      intro k hk
      have hb : b.toOrderHom k ≤ j := (Finset.mem_filter.mp hk).2
      have hki : k ≤ i := by
        by_contra! hki
        exact (not_lt_of_ge hb) (hab.trans_le (b.toOrderHom.monotone hki.le))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.toOrderHom.monotone hki⟩
    have hi : i ∈ Finset.univ.filter (fun k => a.toOrderHom k ≤ j) := by simp [j]
    have hi' : i ∉ Finset.univ.filter (fun k => b.toOrderHom k ≤ j) := by simp [j, hab]
    exact (ne_of_lt (Finset.sum_lt_sum_of_subset hle hi hi' (hs i)
      (fun k _ _ => (hs k).le))) (h j).symm
  apply SimplexCategory.Hom.ext
  ext i
  exact congrArg Fin.val (le_antisymm (compare b a (fun j => (same j).symm) i) (compare a b same i))

/-- The simplex chart at a positive weight vector separates any two
simplices of the same degree, including degenerate simplices. -/
private theorem realizationChart_injective_of_positive {X : SSet.{u}} {n : ℕ}
    {t : Barycentric ⦋n⦌} (ht : Positive t) :
    Function.Injective (fun a : X _⦋n⦌ => realizationChart a t) := by
  intro a b h
  obtain ⟨i, α, hα, x, hx⟩ := X.exists_nonDegenerate a
  obtain ⟨j, β, hβ, y, hy⟩ := X.exists_nonDegenerate b
  change realizationChart a t = realizationChart b t at h
  rw [hx, hy, realizationChart_map, realizationChart_map] at h
  let p : InteriorRepresentative X :=
    InteriorRepresentative.mk i x (t.map α) (positive_map_of_epi α ht)
  let q : InteriorRepresentative X :=
    InteriorRepresentative.mk j y (t.map β) (positive_map_of_epi β ht)
  have e : p = q := (interiorRealizationEquiv X).injective h
  obtain rfl : i = j := congrArg InteriorRepresentative.dim e
  have ex : x = y := by injection e
  have et : t.map α = t.map β := by injection e
  have eα : α = β := eq_of_barWeight_map_eq ht et
  rw [hx, hy, ex, eα]

/-- The degreewise equalizer inside the simplicial product. -/
private def strictPullbackSubcomplex {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (X ⊗ Y).Subcomplex where
  obj m := {p | f.app m p.1 = g.app m p.2}
  map φ := by
    intro p hp
    change f.app _ (X.map φ p.1) = g.app _ (Y.map φ p.2)
    rw [NatTrans.naturality_apply f φ, NatTrans.naturality_apply g φ]
    exact congrArg (Z.map φ) hp

private def strictPullbackIso {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ≅ (strictPullbackSubcomplex f g : SSet.{u}) := by
  let A := strictPullbackSubcomplex f g
  let i := A.ι
  let k := lift (pullback.fst f g) (pullback.snd f g)
  have hk : SSet.Subcomplex.range k ≤ A := by
    intro m _ hp
    obtain ⟨p, rfl⟩ := hp
    change f.app m ((pullback.fst f g).app m p) = g.app m ((pullback.snd f g).app m p)
    exact congrArg (fun l : pullback f g ⟶ Z => l.app m p) pullback.condition
  have hi : (i ≫ fst X Y) ≫ f = (i ≫ snd X Y) ≫ g := by
    ext m p
    exact p.property
  let l := SSet.Subcomplex.lift k hk
  let r := pullback.lift (i ≫ fst X Y) (i ≫ snd X Y) hi
  have hl : l ≫ i = k := rfl
  refine ⟨l, r, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [r, Category.assoc, pullback.lift_fst, ← Category.assoc l, hl, k, lift_fst,
        Category.id_comp]
    · simp only [r, Category.assoc, pullback.lift_snd, ← Category.assoc l, hl, k, lift_snd,
        Category.id_comp]
  · rw [← cancel_mono i, Category.assoc, hl, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [r, k, Category.assoc, lift_fst, lift_snd, pullback.lift_fst, pullback.lift_snd]

private theorem strictPullbackIso_to_prod {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (strictPullbackIso f g).hom ≫ (strictPullbackSubcomplex f g).ι =
      lift (pullback.fst f g) (pullback.snd f g) := rfl

private theorem range_strictPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    {z : realization.obj (X ⊗ Y)}
    (hz : realization.map f (realization.map (fst X Y) z) =
      realization.map g (realization.map (snd X Y) z)) :
    z ∈ Set.range (realization.map (strictPullbackSubcomplex f g).ι) := by
  obtain ⟨p, rfl⟩ := (interiorRealizationEquiv (X ⊗ Y)).surjective z
  obtain ⟨n, a, t, ht⟩ := p
  change realization.map f (realization.map (fst X Y) (realizationChart a.val t)) =
    realization.map g (realization.map (snd X Y) (realizationChart a.val t)) at hz
  rw [realizationChart_naturality, realizationChart_naturality,
    realizationChart_naturality, realizationChart_naturality] at hz
  have he := realizationChart_injective_of_positive ht hz
  let b : (strictPullbackSubcomplex f g : SSet.{u}) _⦋n⦌ := ⟨a.val, he⟩
  refine ⟨realizationChart b t, ?_⟩
  rw [realizationChart_naturality]
  rfl

/-- The realised strict pullback has the universal pointwise lifting
property over compatible pairs. -/
theorem exists_realization_pullback_point {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    {x : realization.obj X} {y : realization.obj Y}
    (h : realization.map f x = realization.map g y) :
    ∃ p : realization.obj (pullback f g),
      realization.map (pullback.fst f g) p = x ∧ realization.map (pullback.snd f g) p = y := by
  obtain ⟨e, he⟩ := Topology.realizationProduct X Y
  let z := e.inv (x, y)
  have hz := (he z).symm.trans (e.inv_hom_id_apply (x, y))
  obtain ⟨w, hw⟩ := range_strictPullback f g
    ((congrArg (realization.map f : realization.obj X → realization.obj Z) (congrArg Prod.fst hz)).trans
      (h.trans ((congrArg (realization.map g : realization.obj Y → realization.obj Z)
        (congrArg Prod.snd hz)).symm)))
  let p := realization.map (strictPullbackIso f g).inv w
  have hp : realization.map (lift (pullback.fst f g) (pullback.snd f g)) p = z := by
    have hm : (strictPullbackIso f g).inv ≫ lift (pullback.fst f g) (pullback.snd f g) =
        (strictPullbackSubcomplex f g).ι := by
      rw [← strictPullbackIso_to_prod, Iso.inv_hom_id_assoc]
    rw [show p = realization.map (strictPullbackIso f g).inv w from rfl,
      ← TopCat.comp_app, ← Functor.map_comp, hm, hw]
  refine ⟨p, ?_, ?_⟩
  · have h₁ := congrArg (realization.map (fst X Y) : _ → realization.obj X) hp
    rw [← TopCat.comp_app, ← realization.map_comp, lift_fst] at h₁
    exact h₁.trans (congrArg Prod.fst hz)
  · have h₂ := congrArg (realization.map (snd X Y) : _ → realization.obj Y) hp
    rw [← TopCat.comp_app, ← realization.map_comp, lift_snd] at h₂
    exact h₂.trans (congrArg Prod.snd hz)

/-- The realized projections together embed the strict pullback in the
compactly generated product. -/
theorem realization_pullback_embedding {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    _root_.Topology.IsEmbedding (Y := compactlyGeneratedProduct (realization.obj X) (realization.obj Y))
      (fun p : realization.obj (pullback f g) =>
        (realization.map (pullback.fst f g) p, realization.map (pullback.snd f g) p)) := by
  obtain ⟨e, he⟩ := Topology.realizationProduct X Y
  have h₁ := (TopCat.homeoOfIso (realization.mapIso (strictPullbackIso f g))).isEmbedding
  have h₂ := (Topology.realizationSubcomplexClosedEmbedding (strictPullbackSubcomplex f g)).isEmbedding
  have h := (TopCat.homeoOfIso e).isEmbedding.comp (h₂.comp h₁)
  let ψ : realization.obj (pullback f g) →
      compactlyGeneratedProduct (realization.obj X) (realization.obj Y) :=
    fun p => (realization.map (pullback.fst f g) p, realization.map (pullback.snd f g) p)
  have hψ : ψ = (TopCat.homeoOfIso e) ∘ (realization.map (strictPullbackSubcomplex f g).ι) ∘
      (TopCat.homeoOfIso (realization.mapIso (strictPullbackIso f g))) := by
    funext p
    change _ = e.hom (realization.map (strictPullbackSubcomplex f g).ι
      (realization.map (strictPullbackIso f g).hom p))
    have hz : realization.map (strictPullbackSubcomplex f g).ι
        (realization.map (strictPullbackIso f g).hom p) =
        realization.map (lift (pullback.fst f g) (pullback.snd f g)) p := by
      change (realization.map (strictPullbackIso f g).hom ≫
        realization.map (strictPullbackSubcomplex f g).ι) p = _
      rw [← realization.map_comp, strictPullbackIso_to_prod]
    rw [hz, he]
    apply Prod.ext
    · change realization.map (pullback.fst f g) p =
        realization.map (fst X Y) (realization.map (lift (pullback.fst f g) (pullback.snd f g)) p)
      rw [← TopCat.comp_app, ← realization.map_comp, lift_fst]
    · change realization.map (pullback.snd f g) p =
        realization.map (snd X Y) (realization.map (lift (pullback.fst f g) (pullback.snd f g)) p)
      rw [← TopCat.comp_app, ← realization.map_comp, lift_snd]
  change _root_.Topology.IsEmbedding ψ
  rw [hψ]
  exact h

/-- Compatible maps from a compact Hausdorff parameter space lift continuously
to the realization of the strict pullback. -/
theorem exists_realization_pullback_lift {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (a : C(D, realization.obj X)) (b : C(D, realization.obj Y))
    (h : ∀ d, realization.map f (a d) = realization.map g (b d)) :
    ∃ l : C(D, realization.obj (pullback f g)),
      (∀ d, realization.map (pullback.fst f g) (l d) = a d) ∧
        (∀ d, realization.map (pullback.snd f g) (l d) = b d) := by
  let T := TopCat.of (ULift.{u} D)
  have : CompactlyGeneratedSpace T :=
    inferInstanceAs (CompactlyGeneratedSpace (ULift.{u} D))
  let l (d : D) := (exists_realization_pullback_point f g (h d)).choose
  have hl := fun d => (exists_realization_pullback_point f g (h d)).choose_spec
  have hc : Continuous l := by
    apply (realization_pullback_embedding f g).continuous_iff.mpr
    have he : (fun p : D => (a p, b p)) =
        (fun p : D => (realization.map (pullback.fst f g) (l p),
          realization.map (pullback.snd f g) (l p))) := by
      funext d
      exact Prod.ext (hl d).1.symm (hl d).2.symm
    change Continuous
      (Y := compactlyGeneratedProduct (realization.obj X) (realization.obj Y))
      (fun p : D => (realization.map (pullback.fst f g) (l p),
        realization.map (pullback.snd f g) (l p)))
    rw [← he]
    have H :
        Continuous (Y := compactlyGeneratedProduct (realization.obj X) (realization.obj Y))
          (fun d : T => (a d.down, b d.down)) :=
      (Topology.compactlyGeneratedProductContinuity T _ _ _).mpr
        ⟨a.continuous.comp continuous_uliftDown, b.continuous.comp continuous_uliftDown⟩
    exact H.comp continuous_uliftUp
  exact ⟨⟨l, hc⟩, fun d => (hl d).1, fun d => (hl d).2⟩

/-- The canonical realization of a pullback is the equalizer subspace inside
the compactly generated product of the two realized legs. -/
def realizationPullbackHomeomorph {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    realization.obj (pullback f g) ≃ₜ
      {p : compactlyGeneratedProduct (realization.obj X) (realization.obj Y) //
        realization.map f p.1 = realization.map g p.2} := by
  let r : realization.obj (pullback f g) →
      compactlyGeneratedProduct (realization.obj X) (realization.obj Y) :=
    fun p => (realization.map (pullback.fst f g) p, realization.map (pullback.snd f g) p)
  have e : Set.range r = {p | realization.map f p.1 = realization.map g p.2} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      change (realization.map (pullback.fst f g) ≫ realization.map f) x =
        (realization.map (pullback.snd f g) ≫ realization.map g) x
      rw [← realization.map_comp, ← realization.map_comp, pullback.condition]
    · intro hp
      have h : realization.map f p.1 = realization.map g p.2 := hp
      obtain ⟨x, hx, hy⟩ := exists_realization_pullback_point f g h
      refine ⟨x, ?_⟩
      exact Prod.ext hx hy
  let he : _root_.Topology.IsEmbedding r := realization_pullback_embedding f g
  exact he.toHomeomorph.trans (Homeomorph.setCongr e)

@[simp]
theorem realizationPullbackHomeomorph_apply {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : realization.obj (pullback f g)) :
    (realizationPullbackHomeomorph f g p).val =
      (realization.map (pullback.fst f g) p, realization.map (pullback.snd f g) p) := rfl

/-- Every compact subset of a realization lies in the realized image of a
simplicial subcomplex with finitely many nondegenerate simplices. -/
theorem compact_subset_realized_finite_subcomplex (X : SSet.{u})
    (K : Set (realization.obj X)) (hK : IsCompact K) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (realization.map A.ι) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let b : C(K, realization.obj X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨A, hA, b₀, hb₀⟩ := Topology.realization_map_factors_finite_subcomplex b
  exact ⟨A, hA, fun z hz => ⟨b₀ ⟨z, hz⟩, DFunLike.congr_fun hb₀ ⟨z, hz⟩⟩⟩

end RealizedStrictPullback

section ComparisonReduction

open P202.Topology P202Specs.Topology

private theorem weakEquivalence_of_homotopyInverse {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (hf : HasHomotopyInverse f) :
    IsWeakHomotopyEquivalence f := by
  obtain ⟨g, hg₁, hg₂⟩ := hf
  have h₁ : IsWeakHomotopyEquivalence (g.comp f) :=
    weakHomotopyEquivalence_of_homotopic hg₁.symm
      (homeomorph_weakHomotopyEquivalence (Homeomorph.refl A))
  have h₂ : IsWeakHomotopyEquivalence (f.comp g) :=
    weakHomotopyEquivalence_of_homotopic hg₂.symm
      (homeomorph_weakHomotopyEquivalence (Homeomorph.refl B))
  constructor
  · have hgf : Function.Bijective (componentMap g ∘ componentMap f) := by
      simpa only [componentMap_comp] using h₁.1
    have hfg : Function.Bijective (componentMap f ∘ componentMap g) := by
      simpa only [componentMap_comp] using h₂.1
    exact hgf.of_comp_left hfg.1.of_comp
  · intro n x
    let f₀ : PointedMap A B x (f x) := ⟨f, rfl⟩
    let g₀ : PointedMap B A (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : PointedMap A B (g (f x)) (f (g (f x))) := ⟨f, rfl⟩
    have hgf : Function.Bijective (higherInduced n (g₀.comp f₀)) := h₁.2 n x
    have hfg : Function.Bijective (higherInduced n (f₁.comp g₀)) := h₂.2 n (f x)
    rw [higherInduced_comp, MonoidHom.coe_comp] at hgf hfg
    exact hgf.of_comp_left hfg.1.of_comp

/-- For a Kan fibration the two comparisons to the ordinary path pullback
are weak equivalences under the same conditions, since the strict pullback
maps to the simplicial path model by a realized homotopy equivalence. -/
theorem kanPullbackWeakEquivalence_iff_realizePathPullback {X Y Z : SSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    IsWeakEquivalence (kanPullbackComparison f g) ↔
      IsWeakEquivalence (realizePathPullback f g) := by
  let q := (realization.map (simplicialPullbackComparison f g)).hom
  let r := realizePathPullback f g
  let c := kanPullbackComparison f g
  have hc : r.comp q = c := realizePathPullback_comparison f g
  have hq := simplicialPullbackComparison_homotopyInverse f g
  rw [Topology.whiteheadCompatibility, Topology.whiteheadCompatibility]
  constructor
  · intro h
    obtain ⟨s, hs₁, hs₂⟩ := hq
    have hs : HasHomotopyInverse s := ⟨q, hs₂, hs₁⟩
    have hcs := weakHomotopyEquivalence_comp s c (weakEquivalence_of_homotopyInverse s hs) h
    have hcomp : (c.comp s).Homotopic r := by
      rw [← hc, ContinuousMap.comp_assoc]
      simpa using (ContinuousMap.Homotopic.refl r).comp hs₂
    exact weakHomotopyEquivalence_of_homotopic hcomp hcs
  · intro h
    change IsWeakHomotopyEquivalence c
    rw [← hc]
    exact weakHomotopyEquivalence_comp q r (weakEquivalence_of_homotopyInverse q hq) h

end ComparisonReduction

section SingularComponents

open Opposite

/-- Evaluation at a vertex recovers the point represented by that singular
zero-simplex. -/
theorem singularRealization_vertex (Y : TopCat.{u}) (a : TopCat.toSSet.obj Y _⦋0⦌) :
    sSetTopAdj.counit.app Y (vertex a) = TopCat.toSSetObj₀Equiv a := by
  let f : (Δ[0] : SSet.{u}) ⟶ TopCat.toSSet.obj Y := SSet.yonedaEquiv.symm a
  have h := sSetTopAdj_homEquiv_stdSimplex_zero ((sSetTopAdj.homEquiv _ Y).symm f)
  rw [Equiv.apply_symm_apply] at h
  have hv := congrArg (fun j : (Δ[0] : SSet.{u}) ⟶ TopCat.toSSet.obj Y =>
    TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv j)) h
  rw [show SSet.yonedaEquiv f = a from SSet.yonedaEquiv.apply_symm_apply a] at hv
  rw [Adjunction.homEquiv_counit] at hv
  have hconst (y : Y) :
      SSet.yonedaEquiv
        (SSet.const (X := (Δ[0] : SSet.{u})) (TopCat.toSSetObj₀Equiv.symm y)) =
        TopCat.toSSetObj₀Equiv.symm y := rfl
  rw [hconst, Equiv.apply_symm_apply] at hv
  exact hv.symm

open private realizationChart_zero intervalVertex_zero intervalVertex_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem joined_vertex {X : SSet.{u}} (x : realization.obj X) :
    ∃ a : X _⦋0⦌, Joined x (vertex a) := by
  obtain ⟨n, a, t, rfl⟩ := Topology.exists_simplexMap_eq X x
  let k : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  let z : SimplexCategory.toTop.{u}.obj n := SimplexCategory.toTop.map k (ULift.up default)
  have hz : simplexMap a z = vertex (X.map k.op a) := by
    change (SimplexCategory.toTop.map k ≫ simplexMap a) (ULift.up default) = _
    rw [Topology.simplexOperators]
    exact realizationChart_zero _ _
  refine ⟨X.map k.op a, hz ▸ ?_⟩
  have h : Joined t.down z.down := PathConnectedSpace.joined _ _
  exact (h.map continuous_uliftUp).map (simplexMap a).hom.continuous

private theorem joined_singular_vertices {Y : TopCat.{u}} {y z : Y} (h : Joined y z) :
    Joined (vertex (TopCat.toSSetObj₀Equiv.symm y))
      (vertex (TopCat.toSSetObj₀Equiv.symm z)) := by
  obtain ⟨γ⟩ := h
  let γ' : TopCat.I.{u} ⟶ Y :=
    TopCat.ofHom ⟨fun t => γ t.down, γ.continuous.comp continuous_uliftDown⟩
  let a : (Δ[1] : SSet.{u}) ⟶ TopCat.toSSet.obj Y :=
    SSet.stdSimplex.toSSetObjI ≫ TopCat.toSSet.map γ'
  let e₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let e₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have h₀ : a.app _ e₀ = TopCat.toSSetObj₀Equiv.symm y := by
    apply TopCat.toSSetObj₀Equiv.injective
    change TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.map γ').app _ (SSet.stdSimplex.toSSetObjI.app _ e₀)) = _
    rw [show SSet.stdSimplex.toSSetObjI.app _ e₀ =
      TopCat.toSSetObj₀Equiv.symm 0 from SSet.stdSimplex.toSSetObj_app_const_zero]
    rw [Equiv.apply_symm_apply]
    exact γ.source
  have h₁ : a.app _ e₁ = TopCat.toSSetObj₀Equiv.symm z := by
    apply TopCat.toSSetObj₀Equiv.injective
    change TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.map γ').app _ (SSet.stdSimplex.toSSetObjI.app _ e₁)) = _
    rw [show SSet.stdSimplex.toSSetObjI.app _ e₁ =
      TopCat.toSSetObj₀Equiv.symm 1 from SSet.stdSimplex.toSSetObj_app_const_one]
    rw [Equiv.apply_symm_apply]
    exact γ.target
  let r : C(I, realization.obj (TopCat.toSSet.obj Y)) :=
    (SSet.stdSimplex.toTopObjIsoI.inv ≫ realization.map a).hom.comp
      ⟨ULift.up, continuous_uliftUp⟩
  refine ⟨⟨r, ?_, ?_⟩⟩
  · change realization.map a (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0)) = _
    rw [← intervalVertex_zero, Topology.vertexNaturality, h₀]
  · change realization.map a (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1)) = _
    rw [← intervalVertex_one, Topology.vertexNaturality, h₁]

/-- The singular realization counit induces a bijection of path components. -/
theorem singularRealization_piZero (Y : TopCat.{u}) :
    Function.Bijective (piZeroMap (sSetTopAdj.counit.app Y).hom) := by
  let ε := (sSetTopAdj.counit.app Y).hom
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective b
    have he : Joined (ε x) (ε z) := Quotient.exact h
    obtain ⟨v, hv⟩ := joined_vertex x
    obtain ⟨w, hw⟩ := joined_vertex z
    have hh := (hv.map ε.continuous).symm.trans (he.trans (hw.map ε.continuous))
    change Joined (sSetTopAdj.counit.app Y (vertex v))
      (sSetTopAdj.counit.app Y (vertex w)) at hh
    rw [singularRealization_vertex, singularRealization_vertex] at hh
    have hh' := joined_singular_vertices hh
    simp only [Equiv.symm_apply_apply] at hh'
    exact Quotient.sound (hv.trans (hh'.trans hw.symm))
  · intro b
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    refine ⟨ZerothHomotopy.mk (vertex (TopCat.toSSetObj₀Equiv.symm y)), ?_⟩
    change ZerothHomotopy.mk (sSetTopAdj.counit.app Y
      (vertex (TopCat.toSSetObj₀Equiv.symm y))) = _
    rw [singularRealization_vertex, Equiv.apply_symm_apply]

private def simplicialCube (n : ℕ) : SSet.{u} :=
  Nat.rec (Δ[0] : SSet.{u}) (fun _ D => D ⊗ Interval) n

private def snocHomeomorph (n : ℕ) : ((I^Fin n) × I) ≃ₜ (I^Fin (n + 1)) where
  toFun p := Fin.snoc p.1 p.2
  invFun t := (Fin.init t, t (Fin.last n))
  left_inv := by rintro ⟨p, t⟩; simp
  right_inv := Fin.snoc_init_self
  continuous_toFun := continuous_fst.finSnoc (A := fun _ : Fin (n + 1) => I) continuous_snd
  continuous_invFun := (continuous_pi fun k => continuous_apply k.castSucc).prodMk
    (continuous_apply (Fin.last n))

private def cubeHomeomorph (n : ℕ) : realization.obj (simplicialCube.{u} n) ≃ₜ (I^Fin n) := by
  let : Unique (realization.obj (simplicialCube.{u} 0)) :=
    inferInstanceAs (Unique (SSet.toTop.obj (Δ[0] : SSet.{u})))
  exact Nat.rec (motive := fun k => realization.obj (simplicialCube.{u} k) ≃ₜ (I^Fin k))
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => default
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
    (fun k e => (realizationCylinderHomeomorph (simplicialCube k)).trans
      ((e.prodCongr (Homeomorph.refl I)).trans (snocHomeomorph k))) n

private theorem cubeHomeomorph_cylinder (n : ℕ) (x : realization.obj (simplicialCube.{u} n))
    (t : I) :
    cubeHomeomorph (n + 1) (realizedCylinder (simplicialCube n) (x, t)) =
      Fin.snoc (cubeHomeomorph n x) t := by
  change snocHomeomorph n
    (((cubeHomeomorph n).prodCongr (Homeomorph.refl I))
      (realizationCylinderHomeomorph (simplicialCube n)
        ((realizationCylinderHomeomorph (simplicialCube n)).symm (x, t)))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Every point on a cube face is in the realization of a map of simplicial
sets whose entire realization lies in that face. -/
private theorem cube_face (n : ℕ) (i : Fin n) (j : Fin 2)
    (p : realization.obj (simplicialCube.{u} n)) (hp : cubeHomeomorph n p i = endTime j) :
    ∃ (T : SSet.{u}) (f : T ⟶ simplicialCube n) (q : realization.obj T),
      realization.map f q = p ∧
        ∀ q' : realization.obj T, cubeHomeomorph n (realization.map f q') i = endTime j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨⟨x, t⟩, rfl⟩ := (realizationCylinderHomeomorph (simplicialCube.{u} n)).symm.surjective p
    change cubeHomeomorph (n + 1) (realizedCylinder (simplicialCube n) (x, t)) i = _ at hp
    rw [cubeHomeomorph_cylinder] at hp
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at hp
      let f : simplicialCube n ⟶ simplicialCube (n + 1) :=
        lift (𝟙 _) (intervalConst j _)
      refine ⟨simplicialCube n, f, x, ?_, ?_⟩
      · rw [hp]
        exact (realizedCylinder_end _ j x).symm
      · intro z
        rw [show realization.map f z = realizedCylinder _ (z, endTime j) from
          (realizedCylinder_end _ j z).symm, cubeHomeomorph_cylinder, Fin.snoc_last]
    | cast k =>
      rw [Fin.snoc_castSucc] at hp
      obtain ⟨T, f, q, hq, hf⟩ := ih k x hp
      refine ⟨T ⊗ Interval, f ▷ Interval, realizedCylinder T (q, t), ?_, ?_⟩
      · change realization.map (f ▷ Interval) (realizedCylinder T (q, t)) =
          realizedCylinder (simplicialCube n) (x, t)
        rw [realizedCylinder_natural, hq]
      · intro z
        obtain ⟨⟨b, s⟩, rfl⟩ := (realizationCylinderHomeomorph T).symm.surjective z
        change cubeHomeomorph (n + 1)
          (realization.map (f ▷ Interval) (realizedCylinder T (b, s))) k.castSucc = _
        rw [realizedCylinder_natural, cubeHomeomorph_cylinder, Fin.snoc_castSucc]
        exact hf b

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- Every based cube in a space lifts to a based cube in its singular
realization when based at the vertex given by the chosen point. -/
theorem lift_based_cube (Y : TopCat.{u}) (y : Y) (n : ℕ)
    (a : P202Specs.Topology.CubeMap n y) :
    ∃ b : P202Specs.Topology.CubeMap n
        (vertex (TopCat.toSSetObj₀Equiv.symm y)),
      ∀ t, sSetTopAdj.counit.app Y (b t) = a t := by
  let C := simplicialCube.{u} n
  let e := cubeHomeomorph.{u} n
  let f : realization.obj C ⟶ Y :=
    TopCat.ofHom (a.val.comp ⟨e, e.continuous⟩)
  let F : C ⟶ TopCat.toSSet.obj Y := sSetTopAdj.homEquiv C Y f
  let b : C(I^Fin n, realization.obj (TopCat.toSSet.obj Y)) :=
    (realization.map F).hom.comp ⟨e.symm, e.symm.continuous⟩
  have hε : realization.map F ≫ sSetTopAdj.counit.app Y = f :=
    (sSetTopAdj.homEquiv_counit C Y F).symm.trans ((sSetTopAdj.homEquiv C Y).symm_apply_apply f)
  have hpoint (t : I^Fin n) (ht : t ∈ Cube.boundary (Fin n)) :
      b t = vertex (TopCat.toSSetObj₀Equiv.symm y) := by
    obtain ⟨i, hi⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j, t i = endTime j := by
      rcases hi with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    have hp : cubeHomeomorph n (e.symm t) i = endTime j := by
      change e (e.symm t) i = _
      rwa [Homeomorph.apply_symm_apply]
    obtain ⟨T, k, p, hk, hface⟩ := cube_face n i j (e.symm t) hp
    have hconst : realization.map k ≫ f = TopCat.const y := by
      ext w : 1
      change a (cubeHomeomorph n (realization.map k w)) = y
      apply GenLoop.boundary
      refine ⟨i, ?_⟩
      rw [hface]
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hσ : k ≫ F = SSet.const (TopCat.toSSetObj₀Equiv.symm y) := by
      change k ≫ sSetTopAdj.homEquiv C Y f = _
      rw [← Adjunction.homEquiv_naturality_left, hconst,
        Adjunction.homEquiv_unit, TopCat.toSSet_map_const, SSet.comp_const]
    change realization.map F (e.symm t) = _
    rw [← hk, ← TopCat.comp_app, ← Functor.map_comp, hσ, realizationMap_const]
  refine ⟨⟨b, hpoint⟩, ?_⟩
  intro t
  change sSetTopAdj.counit.app Y (realization.map F (e.symm t)) = a t
  rw [← TopCat.comp_app, hε]
  change a (e (e.symm t)) = a t
  rw [Homeomorph.apply_symm_apply]

/-- In positive degrees the singular counit is surjective on homotopy groups
based at its canonical vertices. -/
theorem singularRealization_piSucc_surjective (Y : TopCat.{u}) (y : Y) (n : ℕ) :
    Function.Surjective (piSuccMap n
      (⟨(sSetTopAdj.counit.app Y).hom,
        (singularRealization_vertex Y _).trans (Equiv.apply_symm_apply _ y)⟩ :
          BasedMap (vertex (TopCat.toSSetObj₀Equiv.symm y)) y)) := by
  intro c
  obtain ⟨a, rfl⟩ := Quotient.exists_rep c
  obtain ⟨b, hb⟩ := lift_based_cube Y y (n + 1) a
  refine ⟨Quotient.mk _ b, ?_⟩
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (ContinuousMap.ext hb)

open P202.Topology P202Specs.Topology in
private theorem piSucc_surjective_along_path {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (n : ℕ) {v x : A} (d : Path v x)
    (hv : Function.Surjective (piSuccMap n (⟨f, rfl⟩ : BasedMap v (f v)))) :
    Function.Surjective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  let fv : BasedMap v (f v) := ⟨f, rfl⟩
  let fx : BasedMap x (f x) := ⟨f, rfl⟩
  let df := d.map f.continuous
  obtain ⟨S, hS⟩ := higherBasepointTransport n A v x d
  obtain ⟨T, hT⟩ := higherBasepointTransport n B (f v) (f x) df
  have hvr : Function.Surjective (higherInduced n fv) := by
    intro z
    obtain ⟨a, ha⟩ := hv z.unop
    refine ⟨MulOpposite.op a, ?_⟩
    change MulOpposite.op (piSuccMap n fv a) = z
    rw [ha, MulOpposite.op_unop]
  have hcomm : higherInduced n fx ∘ S = T ∘ higherInduced n fv := by
    funext a
    obtain ⟨b, rfl⟩ := cubeClass_surjective a
    obtain ⟨c, ⟨H⟩⟩ := movingCubeLift n A v x d b
    have H' : MovingCubeHomotopy df (cubeMap fv b) (cubeMap fx c) := {
      toHomotopy := {
        toFun := fun p => f (H.toHomotopy p)
        continuous_toFun := f.continuous.comp H.toHomotopy.continuous
        map_zero_left := fun z => congrArg f (H.toHomotopy.apply_zero z)
        map_one_left := fun z => congrArg f (H.toHomotopy.apply_one z) }
      boundary t z hz := by
        change f (H.toHomotopy (t, z)) = f (d t)
        rw [H.boundary t z hz] }

    change higherInduced n fx (S (cubeClass b)) = T (cubeClass (cubeMap fv b))
    rw [hS b c ⟨H⟩]
    exact (hT _ _ ⟨H'⟩).symm
  have hcomp : Function.Surjective (higherInduced n fx ∘ S) := by
    rw [hcomm]
    exact T.surjective.comp hvr
  have hsurj : Function.Surjective (higherInduced n fx) := hcomp.of_comp
  intro z
  obtain ⟨a, ha⟩ := hsurj (MulOpposite.op z)
  exact ⟨a.unop, congrArg MulOpposite.unop ha⟩

private theorem piSucc_surjective_actualBasepoint {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (n : ℕ)
    {x : A} {y : B} (h : f x = y)
    (hs : Function.Surjective (piSuccMap n (⟨f, h⟩ : BasedMap x y))) :
    Function.Surjective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  subst y
  exact hs

/-- The singular realization counit is surjective on positive homotopy
groups at every basepoint of the realization. -/
theorem singularRealization_piSucc_surjective_at (Y : TopCat.{u})
    (x : realization.obj (TopCat.toSSet.obj Y)) (n : ℕ) :
    Function.Surjective (piSuccMap n
      (⟨(sSetTopAdj.counit.app Y).hom, rfl⟩ : BasedMap x (sSetTopAdj.counit.app Y x))) := by
  obtain ⟨v, ⟨d⟩⟩ := joined_vertex x
  obtain ⟨y, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := Y)).symm.surjective v
  let ε := (sSetTopAdj.counit.app Y).hom
  apply piSucc_surjective_along_path ε n d.symm
  exact piSucc_surjective_actualBasepoint ε n _ (singularRealization_piSucc_surjective Y y n)

/-- The actual realization–singular counit is a weak homotopy equivalence. -/
theorem singularRealizationWeakEquivalence :
    KanHomotopyPullbackSpec.singularRealizationWeakEquivalence.{u} := by
  intro Y
  exact ⟨singularRealization_piZero Y, fun n x =>
    ⟨Topology.singularRealization_piSucc_injective_at Y x n,
      singularRealization_piSucc_surjective_at Y x n⟩⟩

end SingularComponents

section SingularKan

open Opposite Convexity Set
open scoped BigOperators

open private realizationChart realizationChart_naturality realizationChart_map
  standardSimplex_chart exists_support_face support_eq_range_of_positive
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev StandardSimplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

private def hornInSimplex (n : ℕ) (i : Fin (n + 2)) :
    realization.obj (Λ[n + 1, i] : SSet.{u}) → StandardSimplex (n + 1) :=
  ⦋n + 1⦌.toTopHomeo ∘ realization.map Λ[n + 1, i].ι

private theorem range_hornInSimplex (n : ℕ) (i : Fin (n + 2)) :
    Set.range (hornInSimplex.{u} n i) =
      {t | ∃ j : Fin (n + 2), j ≠ i ∧ t.weights j = 0} := by
  ext t
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨⟨m⟩, a, ⟨s⟩, rfl⟩ :=
      Topology.exists_simplexMap_eq (Λ[n + 1, i] : SSet.{u}) p
    obtain ⟨j, hji, hj⟩ := (SSet.mem_horn_iff_notMem_range a.val i).mp a.property
    refine ⟨j, hji, ?_⟩
    change (⦋n + 1⦌.toTopHomeo
      (realization.map Λ[n + 1, i].ι (realizationChart a s))).weights j = 0
    rw [realizationChart_naturality]
    change (⦋n + 1⦌.toTopHomeo (realizationChart a.val s)).weights j = 0
    rw [standardSimplex_chart, StdSimplex.weights_map]
    exact Finsupp.mapDomain_of_notMem_range s.weights j hj
  · rintro ⟨j, hji, hj⟩
    obtain ⟨⟨m⟩, b, hm, s, hs, rfl⟩ := exists_support_face t
    have hnot : j ∉ Set.range b.toOrderHom := by
      rw [← support_eq_range_of_positive b hs]
      exact Finsupp.notMem_support_iff.mpr hj
    let a : (Δ[n + 1] : SSet.{u}) _⦋m⦌ := SSet.stdSimplex.objEquiv.symm b
    have ha : a ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ :=
      (SSet.mem_horn_iff_notMem_range a i).mpr ⟨j, hji, hnot⟩
    refine ⟨realizationChart (X := (Λ[n + 1, i] : SSet.{u})) ⟨a, ha⟩ s, ?_⟩
    change ⦋n + 1⦌.toTopHomeo
      (realization.map Λ[n + 1, i].ι
        (realizationChart (X := (Λ[n + 1, i] : SSet.{u})) ⟨a, ha⟩ s)) = _
    rw [realizationChart_naturality]
    change ⦋n + 1⦌.toTopHomeo (realizationChart a s) = _
    rw [standardSimplex_chart]
    change s.map (SSet.stdSimplex.objEquiv a) = s.map b
    rw [Equiv.apply_symm_apply]

private theorem hornInSimplex_embedding (n : ℕ) (i : Fin (n + 2)) :
    _root_.Topology.IsEmbedding (hornInSimplex.{u} n i) :=
  (⦋n + 1⦌.toTopHomeo).isEmbedding.comp
    (Topology.realizationSubcomplexClosedEmbedding Λ[n + 1, i]).isEmbedding

private theorem otherVertices_nonempty {n : ℕ} (i : Fin (n + 2)) :
    (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩

private def hornMin {n : ℕ} (i : Fin (n + 2)) (t : StandardSimplex (n + 1)) : ℝ :=
  (Finset.univ.erase i).inf' (otherVertices_nonempty i) t.weights

private theorem hornMin_nonneg {n : ℕ} (i : Fin (n + 2)) (t : StandardSimplex (n + 1)) :
    0 ≤ hornMin i t := Finset.le_inf' _ _ fun j _ => t.nonneg j

private theorem hornMin_le {n : ℕ} {i j : Fin (n + 2)} (h : j ≠ i)
    (t : StandardSimplex (n + 1)) : hornMin i t ≤ t.weights j :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

private def hornRetractionWeights {n : ℕ} (i : Fin (n + 2))
    (t : StandardSimplex (n + 1)) (j : Fin (n + 2)) : ℝ :=
  t.weights j - hornMin i t + if j = i then ((n : ℝ) + 2) * hornMin i t else 0

private def simplexToHorn {n : ℕ} (i : Fin (n + 2)) (t : StandardSimplex (n + 1)) :
    StandardSimplex (n + 1) where
  weights := Finsupp.equivFunOnFinite.symm (hornRetractionWeights i t)
  nonneg := by
    intro j
    change 0 ≤ hornRetractionWeights i t j
    unfold hornRetractionWeights
    split_ifs with h
    · have ht := t.nonneg j
      have hm := hornMin_nonneg i t
      calc
        0 ≤ t.weights j + ((n : ℝ) + 1) * hornMin i t :=
          add_nonneg ht (mul_nonneg (by positivity) hm)
        _ = _ := by ring
    · linarith [hornMin_le h t]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change ∑ j, hornRetractionWeights i t j = 1
    simp [hornRetractionWeights, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem simplexToHorn_mem {n : ℕ} (i : Fin (n + 2)) (t : StandardSimplex (n + 1)) :
    simplexToHorn i t ∈ Set.range (hornInSimplex.{u} n i) := by
  rw [range_hornInSimplex]
  obtain ⟨j, hj, he⟩ :=
    Finset.exists_mem_eq_inf' (otherVertices_nonempty i) (fun j => t.weights j)
  have hji := (Finset.mem_erase.mp hj).1
  refine ⟨j, hji, ?_⟩
  change hornRetractionWeights i t j = 0
  simp only [hornRetractionWeights, hji, ite_false, add_zero, hornMin, he, sub_self]

private theorem simplexToHorn_fixed {n : ℕ} (i : Fin (n + 2))
    {t : StandardSimplex (n + 1)} (ht : t ∈ Set.range (hornInSimplex.{u} n i)) :
    simplexToHorn i t = t := by
  rw [range_hornInSimplex] at ht
  obtain ⟨j, hji, hj⟩ := ht
  have hm : hornMin i t = 0 :=
    le_antisymm ((hornMin_le hji t).trans (le_of_eq hj)) (hornMin_nonneg i t)
  apply StdSimplex.ext
  ext k
  change hornRetractionWeights i t k = t.weights k
  simp [hornRetractionWeights, hm]

private theorem continuous_simplexToHorn {n : ℕ} (i : Fin (n + 2)) :
    Continuous (simplexToHorn i) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  have hc : Continuous (hornMin i) :=
    Continuous.finset_inf'_apply (otherVertices_nonempty i)
      (fun j _ => StdSimplex.continuous_weights_apply ℝ j)
  apply continuous_pi
  intro j
  change Continuous (fun t => hornRetractionWeights i t j)
  unfold hornRetractionWeights
  split_ifs with h
  · exact ((StdSimplex.continuous_weights_apply ℝ j).sub hc).add (continuous_const.mul hc)
  · exact ((StdSimplex.continuous_weights_apply ℝ j).sub hc).add continuous_const

/-- The realized horn admits the usual retraction obtained by subtracting the
least weight off its distinguished vertex and putting that weight at the vertex. -/
def retractRealizedHorn (n : ℕ) (i : Fin (n + 2)) :
    realization.obj (Δ[n + 1] : SSet.{u}) ⟶ realization.obj (Λ[n + 1, i] : SSet.{u}) :=
  TopCat.ofHom
    ⟨fun t => (hornInSimplex_embedding n i).toHomeomorph.symm
        ⟨simplexToHorn i (⦋n + 1⦌.toTopHomeo t), simplexToHorn_mem i _⟩,
      (hornInSimplex_embedding n i).toHomeomorph.symm.continuous.comp
        (((continuous_simplexToHorn i).comp ⦋n + 1⦌.toTopHomeo.continuous).subtype_mk _)⟩

@[reassoc (attr := simp)]
theorem realization_horn_retract (n : ℕ) (i : Fin (n + 2)) :
    realization.map Λ[n + 1, i].ι ≫ retractRealizedHorn.{u} n i = 𝟙 _ := by
  ext x : 1
  change (hornInSimplex_embedding n i).toHomeomorph.symm
    ⟨simplexToHorn i (hornInSimplex n i x), _⟩ = x
  apply (hornInSimplex_embedding n i).toHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (simplexToHorn_fixed i ⟨x, rfl⟩)

/-- A topological horn retracts inside the simplex, so its singular complex
satisfies the Kan horn-filling condition. -/
theorem singular_kanComplex (Y : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj Y) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let a := hf.desc
  let b := (sSetTopAdj.homEquiv _ Y).symm a
  let c : realization.obj (Δ[n + 1] : SSet.{u}) ⟶ Y := retractRealizedHorn n i ≫ b
  let φ := sSetTopAdj.homEquiv _ Y c
  have h : Λ[n + 1, i].ι ≫ φ = a := by
    apply (sSetTopAdj.homEquiv _ Y).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm]
    change realization.map Λ[n + 1, i].ι ≫ (sSetTopAdj.homEquiv _ Y).symm
      ((sSetTopAdj.homEquiv _ Y) c) = b
    rw [Equiv.symm_apply_apply]
    simp [c]
  refine ⟨φ, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, h]
  exact hf.ι_desc _ _

end SingularKan

section CubicalPathLifting

/-- Backward path lifting for a family over a cube. A lift prescribed at time
one extends over the family, relative to the boundary where the family is
stationary. -/
def HasRelativeCubePathLifting {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (d : ℕ) (a : C((I^Fin d) × I, B)) (b : C(I^Fin d, E)),
    (∀ x, p (b x) = a (x, 1)) →
    (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, a (x, s) = a (x, 1)) →
    ∃ l : C((I^Fin d) × I, E),
      (∀ x s, p (l (x, s)) = a (x, s)) ∧ (∀ x, l (x, 1) = b x) ∧
      (∀ x ∈ Cube.boundary (Fin d), ∀ s : I, l (x, s) = b x)

private theorem kanPullbackComparison_injective {X Y Z : SSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) : Function.Injective (kanPullbackComparison f g) := by
  intro p q h
  apply (realization_pullback_embedding f g).injective
  exact congrArg (fun r : PathHomotopyPullback (realization.map f).hom (realization.map g).hom =>
    r.val.1) h

private abbrev RealizedPathPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :=
  PathHomotopyPullback (realization.map f).hom (realization.map g).hom

/-- The relative lifting property shortens any cube of paths into the strict
pullback, holding the whole cube boundary fixed if it consists of strict pairs. -/
private theorem compressPathCube {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hg : HasRelativeCubePathLifting (realization.map g).hom)
    (d : ℕ) (a : C(I^Fin d, RealizedPathPullback f g))
    (ha : ∀ x ∈ Cube.boundary (Fin d), ∃ p, a x = kanPullbackComparison f g p) :
    ∃ b : C(I^Fin d, realization.obj (pullback f g)),
      (∀ x ∈ Cube.boundary (Fin d), kanPullbackComparison f g (b x) = a x) ∧
      Nonempty (((kanPullbackComparison f g).comp b).HomotopyRel a (Cube.boundary (Fin d))) := by
  let P := RealizedPathPullback f g
  let D := I^Fin d
  let F := (realization.map f).hom
  let G := (realization.map g).hom
  let x : C(D, realization.obj X) :=
    ⟨fun z => (a z).val.1.1, continuous_fst.comp (continuous_fst.comp
      (continuous_subtype_val.comp a.continuous))⟩
  let y : C(D, realization.obj Y) :=
    ⟨fun z => (a z).val.1.2, continuous_snd.comp (continuous_fst.comp
      (continuous_subtype_val.comp a.continuous))⟩
  let paths : C(D, C(I, realization.obj Z)) :=
    ⟨fun z => (a z).val.2, continuous_snd.comp (continuous_subtype_val.comp a.continuous)⟩
  have hx z : paths z 0 = F (x z) := (a z).property.1
  have hy z : paths z 1 = G (y z) := (a z).property.2
  have hs (z : D) (hz : z ∈ Cube.boundary (Fin d)) (s : I) :
      paths z s = paths z 1 := by
    obtain ⟨p, hp⟩ := ha z hz
    change (a z).val.2 s = (a z).val.2 1
    rw [hp]
    rfl
  obtain ⟨l, hl, hl₁, hlbd⟩ := hg d paths.uncurry y (fun z => (hy z).symm) hs
  let l₀ : C(D, realization.obj Y) := l.comp (ContinuousMap.id D |>.prodMk (ContinuousMap.const D 0))
  have h₀ z : F (x z) = G (l₀ z) :=
    (hx z).symm.trans (hl z 0).symm
  obtain ⟨b, hb₁, hb₂⟩ := exists_realization_pullback_lift f g x l₀ h₀
  let J : C((I × D) × I, realization.obj Z) :=
    ⟨fun p => paths p.1.2 (min p.2 p.1.1),
      (paths.continuous.comp (continuous_snd.comp continuous_fst)).eval
        (continuous_snd.min (continuous_fst.comp continuous_fst))⟩
  let W' : C(I × D, (realization.obj X × realization.obj Y) × C(I, realization.obj Z)) :=
    ((x.comp ⟨Prod.snd, continuous_snd⟩).prodMk
      (l.comp ⟨Prod.swap, continuous_swap⟩)).prodMk J.curry
  have hW' (p : I × D) :
      (W' p).2 0 = F (W' p).1.1 ∧ (W' p).2 1 = G (W' p).1.2 := by
    constructor
    · change paths p.2 (min (0 : I) p.1) = F (x p.2)
      rw [min_eq_left unitInterval.nonneg']
      exact hx _
    · change paths p.2 (min (1 : I) p.1) = G (l (p.2, p.1))
      rw [min_eq_right unitInterval.le_one']
      exact (hl _ _).symm
  let W : C(I × D, P) := ⟨fun p => ⟨W' p, hW' p⟩, W'.continuous.subtype_mk hW'⟩
  have hW₀ (z : D) : W (0, z) = kanPullbackComparison f g (b z) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · exact (hb₁ z).symm
      · exact (hb₂ z).symm
    · ext t : 1
      change paths z (min t 0) = realization.map f (realization.map (pullback.fst f g) (b z))
      rw [min_eq_right (show (0 : I) ≤ t from t.property.1), hx, hb₁]
  have hW₁ (z : D) : W (1, z) = a z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext rfl (hl₁ z)
    · ext t : 1
      change paths z (min t 1) = paths z t
      rw [min_eq_left (show t ≤ (1 : I) from t.property.2)]
  have hWbd (z : D) (hz : z ∈ Cube.boundary (Fin d)) (s : I) : W (s, z) = a z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext rfl (hlbd z hz s)
    · ext t : 1
      change paths z (min t s) = paths z t
      exact (hs z hz _).trans (hs z hz _).symm
  have hbd (z : D) (hz : z ∈ Cube.boundary (Fin d)) :
      kanPullbackComparison f g (b z) = a z :=
    (hW₀ z).symm.trans (hWbd z hz 0)
  refine ⟨b, hbd, ⟨{ toHomotopy := ⟨W, hW₀, hW₁⟩, prop' := ?_ }⟩⟩
  intro s z hz
  exact (hWbd z hz s).trans (hbd z hz).symm

private theorem snoc_mem_cubeBoundary {n : ℕ} {w : I^Fin n} {s : I} :
    Fin.snoc w s ∈ Cube.boundary (Fin (n + 1)) ↔
      (s = 0 ∨ s = 1) ∨ w ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl (by simpa only [Fin.snoc_last] using hi)
    | cast j => exact Or.inr ⟨j, by simpa only [Fin.snoc_castSucc] using hi⟩
  · rintro (hs | ⟨i, hi⟩)
    · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using hs⟩
    · exact ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩

/-- The relative cube lifting property on the realized fibration leg suffices
for the canonical constant-path comparison to induce all homotopy bijections. -/
theorem kanPullbackWeakEquivalence_of_relativeCubePathLifting {X Y Z : SSet.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hg : HasRelativeCubePathLifting (realization.map g).hom) :
    IsWeakEquivalence (kanPullbackComparison f g) := by
  let K := kanPullbackComparison f g
  let P := realization.obj (pullback f g)
  let Q := RealizedPathPullback f g
  have hK : Function.Injective K := kanPullbackComparison_injective f g
  constructor
  · constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
      obtain ⟨p⟩ : Joined (K x) (K y) := Quotient.exact hab
      let h : C(I^Fin 1, Q) := p.toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩
      have hbd (z : I^Fin 1) (hz : z ∈ Cube.boundary (Fin 1)) :
          ∃ w, h z = K w := by
        obtain ⟨i, hi⟩ := hz
        have hi₀ : i = 0 := Subsingleton.elim _ _
        rw [hi₀] at hi
        change ∃ w, p (z 0) = K w
        rcases hi with h₀ | h₁
        · exact ⟨x, (congrArg p h₀).trans p.source⟩
        · exact ⟨y, (congrArg p h₁).trans p.target⟩
      obtain ⟨k, hk, _⟩ := compressPathCube f g hg 1 h hbd
      refine ZerothHomotopy.sound ⟨k.comp ⟨fun t (_ : Fin 1) => t,
        continuous_pi fun _ => continuous_id⟩, ?_, ?_⟩
      · apply hK
        exact (hk (fun _ => 0) ⟨0, Or.inl rfl⟩).trans p.source
      · apply hK
        exact (hk (fun _ => 1) ⟨0, Or.inr rfl⟩).trans p.target
    · intro a
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨b, _, ⟨H⟩⟩ := compressPathCube f g hg 0
        (ContinuousMap.const (I^Fin 0) y) (by rintro _ ⟨i, _⟩; exact Fin.elim0 i)
      let w : I^Fin 0 := fun i => Fin.elim0 i
      exact ⟨ZerothHomotopy.mk (b w), ZerothHomotopy.sound (H.toHomotopy.evalAt w)⟩
  · intro n p
    let kp : BasedMap p (K p) := ⟨K, rfl⟩
    let d := n + 1
    constructor
    · intro a b hab
      obtain ⟨a₀, rfl⟩ := Quotient.exists_rep a
      obtain ⟨b₀, rfl⟩ := Quotient.exists_rep b
      have hh : GenLoop.Homotopic (P202Specs.Topology.cubeMap kp a₀)
          (P202Specs.Topology.cubeMap kp b₀) := Quotient.exact hab
      obtain ⟨H⟩ := hh
      let e := snocHomeomorph d
      let a : C(I^Fin (d + 1), Q) := H.toHomotopy.toContinuousMap.comp
        ⟨fun t => ((e.symm t).2, (e.symm t).1), continuous_swap.comp e.symm.continuous⟩
      have a_at (s : I) (z : I^Fin d) : a (Fin.snoc z s) = H.toHomotopy (s, z) := by
        change H.toHomotopy ((e.symm (e (z, s))).2, (e.symm (e (z, s))).1) = _
        rw [Homeomorph.symm_apply_apply]
      have ha (t : I^Fin (d + 1)) (ht : t ∈ Cube.boundary (Fin (d + 1))) :
          ∃ w, a t = K w := by
        obtain ⟨⟨z, s⟩, rfl⟩ := e.surjective t
        change Fin.snoc z s ∈ Cube.boundary (Fin (d + 1)) at ht
        change ∃ w, a (Fin.snoc z s) = K w
        rw [a_at]
        rcases snoc_mem_cubeBoundary.mp ht with (rfl | rfl) | hz
        · exact ⟨a₀ z, H.toHomotopy.apply_zero z⟩
        · exact ⟨b₀ z, H.toHomotopy.apply_one z⟩
        · refine ⟨a₀ z, ?_⟩
          exact H.prop s z hz
      obtain ⟨b, hb, _⟩ := compressPathCube f g hg (d + 1) a ha
      have hb' (s : I) (z : I^Fin d)
          (h : (s = 0 ∨ s = 1) ∨ z ∈ Cube.boundary (Fin d)) :
          K (b (Fin.snoc z s)) = H.toHomotopy (s, z) :=
        (hb _ (snoc_mem_cubeBoundary.mpr h)).trans (a_at s z)
      apply Quotient.sound
      refine ⟨{
        toHomotopy := {
          toFun := fun ⟨s, z⟩ => b (Fin.snoc z s)
          continuous_toFun := b.continuous.comp
            (continuous_snd.finSnoc (A := fun _ : Fin (d + 1) => I) continuous_fst)
          map_zero_left := fun z => hK
            ((hb' 0 z (Or.inl (Or.inl rfl))).trans (H.toHomotopy.apply_zero z))
          map_one_left := fun z => hK
            ((hb' 1 z (Or.inl (Or.inr rfl))).trans (H.toHomotopy.apply_one z)) }
        prop' := fun s z hz => hK ((hb' s z (Or.inr hz)).trans (H.prop s z hz)) }⟩
    · intro a
      obtain ⟨a₀, rfl⟩ := Quotient.exists_rep a
      obtain ⟨b, hb, ⟨H⟩⟩ := compressPathCube f g hg d a₀.val
        (fun t ht => ⟨p, a₀.property t ht⟩)
      let b₀ : P202Specs.Topology.CubeMap d p :=
        ⟨b, fun t ht => hK ((hb t ht).trans (a₀.property t ht))⟩
      exact ⟨Quotient.mk _ b₀, Quotient.sound ⟨H⟩⟩

/-- The relative cubical lifting property is closed under composition. -/
theorem relativeCubePathLifting_comp {A B C : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : C(A, B)} {g : C(B, C)}
    (hf : HasRelativeCubePathLifting f) (hg : HasRelativeCubePathLifting g) :
    HasRelativeCubePathLifting (g.comp f) := by
  intro d a b h₁ hbd
  obtain ⟨l, hl, hl₁, hlbd⟩ := hg d a (f.comp b) h₁ hbd
  obtain ⟨k, hk, hk₁, hkbd⟩ := hf d l b (fun x => (hl₁ x).symm)
    (fun x hx s => (hlbd x hx s).trans (hlbd x hx 1).symm)
  exact ⟨k, fun x s => (congrArg g (hk x s)).trans (hl x s), hk₁, hkbd⟩

/-- A map having simplicial lifts against all monomorphisms is a retract of
a product projection. The graph lift gives continuous relative path lifts
after realization. -/
theorem realization_relativeCubePathLifting_of_rlp_monomorphisms {E B : SSet.{u}}
    (p : E ⟶ B) (hp : (MorphismProperty.monomorphisms SSet).rlp p) :
    HasRelativeCubePathLifting (realization.map p).hom := by
  let j : E ⟶ E ⊗ B := lift (𝟙 E) p
  have : Mono j := inferInstanceAs (Mono (lift (𝟙 E) p))
  have : HasLiftingProperty j p := hp j (MorphismProperty.monomorphisms.infer_property j)
  have h : CommSq (𝟙 E) j p (snd E B) := ⟨by simp [j]⟩
  let r := h.lift
  have hr : r ≫ p = snd E B := h.fac_right
  have hj : j ≫ r = 𝟙 E := h.fac_left
  obtain ⟨e, he⟩ := Topology.realizationProduct E B
  intro d a b h₁ hbd
  let T := TopCat.of (ULift.{u} ((I^Fin d) × I))
  have : CompactlyGeneratedSpace T := inferInstanceAs (CompactlyGeneratedSpace
    (ULift.{u} ((I^Fin d) × I)))
  let φ : ((I^Fin d) × I) → compactlyGeneratedProduct (realization.obj E) (realization.obj B) :=
    fun z => (b z.1, a z)
  have hφ : Continuous φ := by
    have H := (Topology.compactlyGeneratedProductContinuity T (realization.obj E)
      (realization.obj B) (fun t : T => (b t.down.1, a t.down))).mpr
      ⟨b.continuous.comp (continuous_fst.comp continuous_uliftDown),
        a.continuous.comp continuous_uliftDown⟩
    exact H.comp continuous_uliftUp
  let q : C((I^Fin d) × I, realization.obj (E ⊗ B)) := ⟨e.inv ∘ φ, e.inv.hom.continuous.comp hφ⟩
  let l := (realization.map r).hom.comp q
  have hq z : (realization.map (fst E B) (q z), realization.map (snd E B) (q z)) =
      (b z.1, a z) := (he (q z)).symm.trans (e.inv_hom_id_apply (φ z))
  have hgraph (x : I^Fin d) (s : I) (hxs : a (x, s) = realization.map p (b x)) :
      q (x, s) = realization.map j (b x) := by
    apply (TopCat.homeoOfIso e).injective
    change e.hom (q (x, s)) = e.hom (realization.map j (b x))
    rw [he, he, hq]
    apply Prod.ext
    · change b x = realization.map (fst E B) (realization.map j (b x))
      rw [← TopCat.comp_app, ← realization.map_comp, show j ≫ fst E B = 𝟙 E from lift_fst _ _,
        realization.map_id]
      rfl
    · change a (x, s) = realization.map (snd E B) (realization.map j (b x))
      rw [← TopCat.comp_app, ← realization.map_comp, show j ≫ snd E B = p from lift_snd _ _]
      exact hxs
  have hfiber (x : I^Fin d) (s : I) (hxs : a (x, s) = realization.map p (b x)) :
      l (x, s) = b x := by
    change realization.map r (q (x, s)) = _
    rw [hgraph _ _ hxs, ← TopCat.comp_app, ← realization.map_comp, hj, realization.map_id]
    rfl
  refine ⟨l, fun x s => ?_, fun x => hfiber x 1 (h₁ x).symm,
    fun x hx s => hfiber x s ((hbd x hx s).trans (h₁ x).symm)⟩
  change realization.map p (realization.map r (q (x, s))) = a (x, s)
  rw [← TopCat.comp_app, ← realization.map_comp, hr]
  exact congrArg Prod.snd (hq (x, s))

/-- The realized strict Kan pullback maps by a weak equivalence to the
ordinary path homotopy pullback via the constant-path comparison. -/
theorem kanPullbackWeakEquivalence :
    KanHomotopyPullbackSpec.kanPullbackWeakEquivalence.{u} := by
  intro X Y Z _ _ _ f g _
  obtain ⟨M, r, q, rfl, hq, hm, hr⟩ := MinimalKanFactorization.minimalKanFactorization g
  have hcomparison : MinimalKanRealizationLiftingSpec.RealizationPullbackComparison.{u} :=
    fun a b => ⟨realizationPullbackHomeomorph a b, realizationPullbackHomeomorph_apply a b⟩
  have hlift : HasRelativeCubePathLifting (realization.map q).hom :=
    MinimalKanRealizationLifting.minimalRealizationRelativeCubePathLifting
      hcomparison compact_subset_realized_finite_subcomplex q hm
  apply kanPullbackWeakEquivalence_of_relativeCubePathLifting
  rw [realization.map_comp, TopCat.hom_comp]
  exact relativeCubePathLifting_comp
    (realization_relativeCubePathLifting_of_rlp_monomorphisms r hr) hlift

end CubicalPathLifting

/-- The realized simplicial path pullback computes the ordinary path
homotopy pullback when the second leg is a Kan fibration. -/
theorem realizePathPullbackWeakEquivalence {X Y Z : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    IsWeakEquivalence (realizePathPullback f g) :=
  (kanPullbackWeakEquivalence_iff_realizePathPullback f g).mp (kanPullbackWeakEquivalence f g)

section PullbackSymmetry

variable {A B D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

private def reversePullbackPath (f : C(A, D)) (g : C(B, D)) :
    C(PathHomotopyPullback f g, PathHomotopyPullback g f) := by
  let rev : C(I, I) := ⟨unitInterval.symm, unitInterval.symmHomeomorph.continuous⟩
  let map : C(PathHomotopyPullback f g, (B × A) × C(I, D)) :=
    ⟨fun p => (p.val.1.swap, p.val.2.comp rev),
      (continuous_swap.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((ContinuousMap.continuous_precomp rev).comp
          (continuous_snd.comp continuous_subtype_val))⟩
  have hm (p : PathHomotopyPullback f g) :
      (map p).2 0 = g (map p).1.1 ∧ (map p).2 1 = f (map p).1.2 := by
    change p.val.2 (unitInterval.symm 0) = g p.val.1.2 ∧
      p.val.2 (unitInterval.symm 1) = f p.val.1.1
    rw [unitInterval.symm_zero, unitInterval.symm_one]
    exact ⟨p.property.2, p.property.1⟩
  exact ⟨fun p => ⟨map p, hm p⟩, map.continuous.subtype_mk hm⟩

private theorem reversePullbackPath_leftInverse (f : C(A, D)) (g : C(B, D)) :
    Function.LeftInverse (reversePullbackPath g f) (reversePullbackPath f g) := by
  intro p
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · ext t : 1
    change p.val.2 (unitInterval.symm (unitInterval.symm t)) = p.val.2 t
    rw [unitInterval.symm_symm]

private def pathPullbackSymmetry (f : C(A, D)) (g : C(B, D)) :
    PathHomotopyPullback f g ≃ₜ PathHomotopyPullback g f where
  toFun := reversePullbackPath f g
  invFun := reversePullbackPath g f
  left_inv := reversePullbackPath_leftInverse f g
  right_inv := reversePullbackPath_leftInverse g f
  continuous_toFun := (reversePullbackPath f g).continuous
  continuous_invFun := (reversePullbackPath g f).continuous

end PullbackSymmetry

/-- Exchanging the legs and reversing paths gives the constant-path
comparison with a Kan fibration in the first leg. -/
theorem kanPullbackWeakEquivalence_of_leftFibration {X Y Z : SSet.{u}}
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration f] :
    IsWeakEquivalence (kanPullbackComparison f g) := by
  let F := (realization.map f).hom
  let G := (realization.map g).hom
  let e := TopCat.homeoOfIso (realization.mapIso (pullbackSymmetry f g))
  let h := pathPullbackSymmetry F G
  have hfst (p : realization.obj (pullback f g)) :
      realization.map (pullback.fst g f) (e p) = realization.map (pullback.snd f g) p := by
    change (realization.map (pullbackSymmetry f g).hom ≫ realization.map (pullback.fst g f)) p = _
    rw [← realization.map_comp, pullbackSymmetry_hom_comp_fst]
  have hsnd (p : realization.obj (pullback f g)) :
      realization.map (pullback.snd g f) (e p) = realization.map (pullback.fst f g) p := by
    change (realization.map (pullbackSymmetry f g).hom ≫ realization.map (pullback.snd g f)) p = _
    rw [← realization.map_comp, pullbackSymmetry_hom_comp_snd]
  have hc : (h : C(PathHomotopyPullback F G, PathHomotopyPullback G F)).comp
        (kanPullbackComparison f g) =
      (kanPullbackComparison g f).comp (e : C(_, _)) := by
    ext p : 1
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext (hfst p).symm (hsnd p).symm
    · ext t : 1
      change realization.map f (realization.map (pullback.fst f g) p) =
        realization.map g (realization.map (pullback.fst g f) (e p))
      rw [hfst, ← TopCat.comp_app, ← TopCat.comp_app, ← realization.map_comp,
        ← realization.map_comp, pullback.condition]
  apply (Topology.whiteheadCompatibility _).mpr
  refine P202.Topology.weakHomotopyEquivalence_of_comp _ _
    (P202.Topology.homeomorph_weakHomotopyEquivalence h) ?_
  rw [hc]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.homeomorph_weakHomotopyEquivalence e)
    ((Topology.whiteheadCompatibility _).mp (kanPullbackWeakEquivalence g f))

end KTheoryFoundations.KanHomotopyPullback
