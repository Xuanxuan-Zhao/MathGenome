import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs

universe u v

namespace JointGeometry.StableCoefficients

private theorem compactHausdorffLocallyCompact (K : CompHaus.{u}) : LocallyCompactSpace K :=
  @WeaklyLocallyCompactSpace.locallyCompactSpace K K.toTop.str
    (@T2Space.r1Space K K.toTop.str K.is_hausdorff)
    (@instWeaklyLocallyCompactSpaceOfCompactSpace K K.toTop.str K.is_compact)


/-- A compact parameter makes evaluation jointly continuous on a
compactly generated domain. -/
private theorem continuousUncurry {P : Type v} {X Y : Type u}
    [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] [TopologicalSpace Y]
    {f : P → C(X, Y)} (hf : Continuous f) :
    Continuous (fun p : P × X => f p.1 p.2) := by
  let g (x : X) : C(P, Y) := ⟨fun p => f p x, (continuous_eval_const x).comp hf⟩
  have hg : Continuous g := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro K k
    let := compactHausdorffLocallyCompact K
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp
      (((ContinuousMap.continuous_precomp k).comp (hf.comp continuous_snd)).prodMk continuous_fst)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨g, hg⟩).comp continuous_swap

/-- The compact-open space of based maps. -/
abbrev BasedMappingSpace (X Y : BasedSpace.{u}) :=
  { g : C(X, Y) // g X.point = Y.point }

abbrev basedMappingPoint {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedMappingSpace X Y :=
  ⟨f.hom, f.point_eq⟩

/-- Curried form of a homotopy through based maps. -/
private theorem compactProbe_continuous {P : CompHaus.{u}} {X : Type v} [tx : TopologicalSpace X]
    (f : C(P, X)) : Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} X] f := by
  let all : (Σ i : (S : CompHaus.{u}) × C(S, X), i.fst) → X :=
    fun ⟨⟨_, i⟩, p⟩ => i p
  have h : Continuous[inferInstance, TopologicalSpace.coinduced all inferInstance] all :=
    continuous_coinduced_rng
  let j : (S : CompHaus.{u}) × C(S, X) := ⟨P, f⟩
  let parts (i : (S : CompHaus.{u}) × C(S, X)) : Type u := i.fst
  let (i : (S : CompHaus.{u}) × C(S, X)) : TopologicalSpace (parts i) := i.fst.toTop.str
  have hj : Continuous (@Sigma.mk _ parts j) := continuous_sigmaMk
  exact @Continuous.comp' P (Σ i, parts i) X _ _ (TopologicalSpace.coinduced all inferInstance)
    (@Sigma.mk _ parts j) all h hj

/-- The compactly generated topology on the space of based maps. -/
@[ext] structure ConvenientBasedMappingSpace (X Y : BasedSpace.{u}) where
  raw : BasedMappingSpace X Y

instance (X Y : BasedSpace.{u}) : TopologicalSpace (ConvenientBasedMappingSpace X Y) :=
  TopologicalSpace.induced ConvenientBasedMappingSpace.raw (TopologicalSpace.compactlyGenerated.{u} _)

private theorem convenientBasedMappingSpace_continuous {P : CompHaus.{u}} {X Y : BasedSpace.{u}}
    (f : C(P, BasedMappingSpace X Y)) :
    Continuous (fun p => (⟨f p⟩ : ConvenientBasedMappingSpace X Y)) := by
  exact continuous_induced_rng.mpr (compactProbe_continuous f)

private def forgetConvenientBasedMappingSpace (X Y : BasedSpace.{u}) :
    C(ConvenientBasedMappingSpace X Y, BasedMappingSpace X Y) where
  toFun := ConvenientBasedMappingSpace.raw
  continuous_toFun := by
    let t : TopologicalSpace (BasedMappingSpace X Y) := inferInstance
    let kg := @TopologicalSpace.compactlyGenerated.{u} (BasedMappingSpace X Y) t
    have hi : Continuous[kg, t] (id : BasedMappingSpace X Y → BasedMappingSpace X Y) :=
      @continuous_from_compactlyGenerated.{u} _ _ t t id
        (fun K g => @ContinuousMap.continuous K _ K.toTop.str t g)
    exact @Continuous.comp' _ _ _ _ kg t ConvenientBasedMappingSpace.raw id hi (@continuous_induced_dom _ _ ConvenientBasedMappingSpace.raw kg)

abbrev convenientMappingPoint {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    ConvenientBasedMappingSpace X Y := ⟨basedMappingPoint f⟩

private theorem continuousCompactlyGeneratedMap {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y)
    (h : ∀ (K : CompHaus.{u}) (f : C(K, X)), Continuous (φ ∘ f)) :
    Continuous[TopologicalSpace.compactlyGenerated.{u} X, TopologicalSpace.compactlyGenerated.{u} Y] φ :=
  @continuous_from_compactlyGenerated.{u} _ _ inferInstance (TopologicalSpace.compactlyGenerated.{u} Y)
    φ fun K f => compactProbe_continuous (P := K) (show C(K, Y) from ⟨φ ∘ f, h K f⟩)

private theorem continuousConvenientBasedMap {X Y U V : BasedSpace.{u}}
    (φ : BasedMappingSpace X Y → BasedMappingSpace U V)
    (h : ∀ (K : CompHaus.{u}) (f : C(K, BasedMappingSpace X Y)), Continuous (φ ∘ f)) :
    Continuous (fun f : ConvenientBasedMappingSpace X Y =>
      (⟨φ f.raw⟩ : ConvenientBasedMappingSpace U V)) := by
  apply continuous_induced_rng.mpr
  let t₁ := TopologicalSpace.compactlyGenerated.{u} (BasedMappingSpace X Y)
  let t₂ := TopologicalSpace.compactlyGenerated.{u} (BasedMappingSpace U V)
  have hφ := @continuousCompactlyGeneratedMap (BasedMappingSpace X Y) (BasedMappingSpace U V)
    instTopologicalSpaceSubtype instTopologicalSpaceSubtype φ h
  exact @Continuous.comp _ _ _ _ t₁ t₂ ConvenientBasedMappingSpace.raw φ hφ (@continuous_induced_dom _ _ ConvenientBasedMappingSpace.raw t₁)

/-- Precomposition acts continuously on compactly generated based mapping spaces. -/
def convenientBasedPrecomp {U V W : BasedSpace.{u}} (i : BasedMap U V) :
    C(ConvenientBasedMappingSpace V W, ConvenientBasedMappingSpace U W) := by
  let φ (f : BasedMappingSpace V W) : BasedMappingSpace U W :=
    ⟨f.val.comp i.hom, by change f.val (i U.point) = _; rw [i.point_eq]; exact f.property⟩
  exact ⟨fun f => ⟨φ f.raw⟩, continuousConvenientBasedMap φ fun _ g =>
    ((ContinuousMap.continuous_precomp i.hom).comp
      (continuous_subtype_val.comp g.continuous)).subtype_mk _⟩

/-- Suspension followed by postcomposition acts continuously on compactly
generated based mapping spaces. -/
def convenientSuspensionPostcomp {U V W : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} U]
    (k : BasedMap (suspension V) W) :
    C(ConvenientBasedMappingSpace U V, ConvenientBasedMappingSpace (suspension U) W) := by
  let φ (f : BasedMappingSpace U V) : BasedMappingSpace (suspension U) W :=
    basedMappingPoint (k.comp (suspMap (⟨f.val, f.property⟩ : BasedMap U V)))
  refine ⟨fun f => ⟨φ f.raw⟩, continuousConvenientBasedMap φ fun K g => ?_⟩
  let := compactHausdorffLocallyCompact K
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  change Continuous (fun p : K × (I × U) => k (suspMk V p.2.1 ((g p.1).val p.2.2)))
  exact k.hom.continuous.comp ((continuous_suspMk V).comp (continuous_snd.fst.prodMk
    ((continuousUncurry (f := fun t => (g t).val) (continuous_subtype_val.comp g.continuous)).comp
      (continuous_fst.prodMk continuous_snd.snd))))


open CategoryTheory

abbrev stageMappingGroupoid (E F : ConvenientSpectrum.{u}) (n : ℕ) :=
  FundamentalGroupoid (ConvenientBasedMappingSpace (E.obj.stage n) (F.obj.stage n))

abbrev stageSuspendedMappingGroupoid (E F : ConvenientSpectrum.{u}) (n : ℕ) :=
  FundamentalGroupoid
    (ConvenientBasedMappingSpace (suspension (E.obj.stage n)) (F.obj.stage (n+1)))

/-- The structure map of the target acts after suspending a stage map. -/
def stageMappingLeft (E F : ConvenientSpectrum.{u}) (n : ℕ) :
    stageMappingGroupoid E F n ⥤ stageSuspendedMappingGroupoid E F n :=
  letI := (E.property n).1
  FundamentalGroupoid.map (convenientSuspensionPostcomp (F.obj.structureMap n))

/-- The structure map of the source precomposes a map from the next stage. -/
def stageMappingRight (E F : ConvenientSpectrum.{u}) (n : ℕ) :
    stageMappingGroupoid E F (n+1) ⥤ stageSuspendedMappingGroupoid E F n :=
  FundamentalGroupoid.map (convenientBasedPrecomp (E.obj.structureMap n))

abbrev stageMappingObject {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    stageMappingGroupoid E F n :=
  ⟨convenientMappingPoint (f.hom.level n)⟩

private theorem shiftStageMap {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    ((F.obj.structureMap n).comp (suspMap (f.hom.level n))) =
      (f.hom.level (n+1)).comp (E.obj.structureMap n) := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind with
  | mk p => exact (f.hom.commute n p.1 p.2).symm

theorem stageMappingObject_compatible {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    (stageMappingLeft E F n).obj (stageMappingObject f n) =
      (stageMappingRight E F n).obj (stageMappingObject f (n+1)) :=
  congrArg (fun a => FundamentalGroupoid.mk (convenientMappingPoint a)) (shiftStageMap f n)


/-- The strict map that is constant at each target basepoint. -/
def constantSpectrumMap (E F : ConvenientSpectrum.{u}) : E ⟶ F :=
  ⟨⟨fun n => BasedMap.const (E.obj.stage n) (F.obj.stage n), fun n t x => by
    change (F.obj.stage (n+1)).point = F.obj.structureMap n (suspMk _ t (F.obj.stage n).point)
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]⟩⟩

/-- Families of based stage classes satisfying the two structure-map relations. -/
def CoherentStageClasses (E F : ConvenientSpectrum.{u}) :=
  { c : ∀ n, basedHomotopyClasses (E.obj.stage n) (F.obj.stage n) //
    ∃ g : ∀ n, BasedMap (E.obj.stage n) (F.obj.stage n),
      (∀ n, c n = Quotient.mk _ (g n)) ∧
      ∀ n, ((g (n+1)).comp (E.obj.structureMap n)).hom.HomotopicRel
        ((F.obj.structureMap n).comp (suspMap (g n))).hom {(suspension (E.obj.stage n)).point}}

abbrev BasedOrigin (X Y : BasedSpace.{u}) : FundamentalGroupoid (ConvenientBasedMappingSpace X Y) :=
  FundamentalGroupoid.mk (convenientMappingPoint (BasedMap.const X Y))

abbrev OriginLoop (X Y : BasedSpace.{u}) :=
  BasedOrigin X Y ⟶ BasedOrigin X Y

abbrev OriginPath (X Y : BasedSpace.{u}) :=
  Path (convenientMappingPoint (BasedMap.const X Y))
    (convenientMappingPoint (BasedMap.const X Y))

/-- The map from a reduced suspension obtained by evaluating the origin loop. -/
def loopSuspensionMap {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (p : OriginPath X Y) : BasedMap (suspension X) Y :=
  suspDesc ⟨fun z => (p z.1).raw.val z.2,
    continuousUncurry (f := fun t => (p t).raw.val)
      (continuous_subtype_val.comp ((forgetConvenientBasedMappingSpace X Y).continuous.comp
        p.continuous))⟩ (by
    rintro ⟨t, x⟩ (ht | ht | hx)
    · change t = _ at ht
      subst t
      exact congrArg (fun a : ConvenientBasedMappingSpace X Y => a.raw.val x) p.source
    · change t = _ at ht
      subst t
      exact congrArg (fun a : ConvenientBasedMappingSpace X Y => a.raw.val x) p.target
    · change x = _ at hx
      subst x
      exact (p t).raw.property)

/-- Exchange the two interval coordinates in a double suspension. -/
def swapSuspensions (X : BasedSpace.{u}) : BasedMap (suspension (suspension X))
    (suspension (suspension X)) :=
  (StableModels.Specs.suspendedSpectrum (suspensionSpectrum X)).structureMap 0

/-- The path obtained by evaluating a suspension map along the suspension coordinate. -/
def suspensionLoopPath {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    OriginPath X Y := by
  let g : C(I × X, Y) := f.hom.comp ⟨fun z => suspMk X z.1 z.2, continuous_suspMk X⟩
  let h (t : I) : BasedMappingSpace X Y :=
    ⟨g.curry t, by
      change f (suspMk X t X.point) = Y.point
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), f.point_eq]⟩
  refine { toFun := fun t => ⟨h t⟩
           continuous_toFun := ?_
           source' := ?_
           target' := ?_ }
  · apply (convenientBasedMappingSpace_continuous (P := CompHaus.of (ULift.{u} I))
        ⟨fun t => h t.down, by
          have hh : Continuous h := g.curry.continuous.subtype_mk _
          exact hh.comp continuous_uliftDown⟩).comp
      continuous_uliftUp
  · exact ConvenientBasedMappingSpace.ext (Subtype.ext (ContinuousMap.ext fun x => by
      change f (suspMk X 0 x) = Y.point
      rw [suspMk_eq_point (Or.inl rfl), f.point_eq]))
  · exact ConvenientBasedMappingSpace.ext (Subtype.ext (ContinuousMap.ext fun x => by
      change f (suspMk X 1 x) = Y.point
      rw [suspMk_eq_point (Or.inr (Or.inl rfl)), f.point_eq]))

/-- The suspension pinch operation, given by using the two maps on successive
halves of the interval. -/
def suspensionPinchSum {X Y : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} X]
    (f g : BasedMap (suspension X) Y) : BasedMap (suspension X) Y :=
  loopSuspensionMap ((suspensionLoopPath f).trans (suspensionLoopPath g))

/-- Pull loops from the right-hand stage back to the left-hand origin. -/
def rightOriginLoop (E F : ConvenientSpectrum.{u}) (n : ℕ)
    (g : OriginLoop (E.obj.stage (n+1)) (F.obj.stage (n+1))) :
    (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) ⟶
      (stageMappingLeft E F n).obj (BasedOrigin (E.obj.stage n) (F.obj.stage n)) :=
  eqToHom (stageMappingObject_compatible (constantSpectrumMap E F) n) ≫
    (stageMappingRight E F n).map g ≫
    eqToHom (stageMappingObject_compatible (constantSpectrumMap E F) n).symm

/-- The origin-loop difference in the ladder of stage mapping groupoids. -/
def OriginDifferenceSurjective (E F : ConvenientSpectrum.{u}) : Prop :=
  Function.Surjective (fun a : ∀ n, OriginLoop (E.obj.stage n) (F.obj.stage n) =>
    fun n => Groupoid.inv ((stageMappingLeft E F n).map (a n)) ≫
      rightOriginLoop E F n (a (n+1)))

namespace MappingTower.Specs.Expected

def stageEvaluation : Prop :=
  ∃ ev : ∀ {E F : ConvenientSpectrum.{u}}, HasCWStructure E.obj → IsOmegaSpectrum F.obj →
      stableMap E F → CoherentStageClasses E F,
    (∀ {E F : ConvenientSpectrum.{u}} (hE : HasCWStructure E.obj)
      (hF : IsOmegaSpectrum F.obj), Function.Surjective (ev hE hF)) ∧
    (∀ {E F : ConvenientSpectrum.{u}} (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
      (f : E ⟶ F) (n : ℕ),
      (ev hE hF (stableLocalization.map f)).val n = Quotient.mk _ (f.hom.level n)) ∧
    ∀ {A E F : ConvenientSpectrum.{u}} (hA : HasCWStructure A.obj)
      (hE : HasCWStructure E.obj) (hF : IsOmegaSpectrum F.obj)
      (f : A ⟶ E) (a : stableMap E F) (n : ℕ),
      ∃ g : BasedMap (E.obj.stage n) (F.obj.stage n),
        (ev hE hF a).val n = Quotient.mk _ g ∧
        (ev hA hF (stableLocalization.map f ≫ a)).val n =
          Quotient.mk _ (g.comp (f.hom.level n))

def stageDetection : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (_hE : HasCWStructure E.obj) (_hF : IsOmegaSpectrum F.obj),
    OriginDifferenceSurjective E F → ∀ f : E ⟶ F,
      stableLocalization.map f = stableLocalization.map (constantSpectrumMap E F) ↔
        ∀ n, Quotient.mk _ (f.hom.level n) =
          (Quotient.mk _ (BasedMap.const (E.obj.stage n) (F.obj.stage n)) :
            basedHomotopyClasses (E.obj.stage n) (F.obj.stage n))

def loopSuspensionComparison : Prop :=
  ∀ (X Y : BasedSpace.{u}) [UCompactlyGeneratedSpace.{u} X],
    ∃ e : OriginLoop X Y ≃ basedHomotopyClasses (suspension X) Y,
      (∀ p : OriginPath X Y, e (Quotient.mk _ p) = Quotient.mk _ (loopSuspensionMap p)) ∧
      ∀ f g : BasedMap (suspension X) Y,
        e (Quotient.mk _ (suspensionLoopPath f) ≫ Quotient.mk _ (suspensionLoopPath g)) =
          Quotient.mk _ (suspensionPinchSum f g)

def loopStructureComparison : Prop :=
  (∀ {U V W : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} U]
      [UCompactlyGeneratedSpace.{u} (suspension U)] (k : BasedMap (suspension V) W)
      (p : OriginPath U V),
      ∃ q : OriginPath (suspension U) W,
        (∀ t, q t = convenientSuspensionPostcomp k (p t)) ∧
        loopSuspensionMap q = (k.comp (suspMap (loopSuspensionMap p))).comp (swapSuspensions U)) ∧
  ∀ {U V W : BasedSpace.{u}} [UCompactlyGeneratedSpace.{u} U] [UCompactlyGeneratedSpace.{u} V]
      (i : BasedMap U V) (p : OriginPath V W),
      ∃ q : OriginPath U W,
        (∀ t, q t = convenientBasedPrecomp i (p t)) ∧
        loopSuspensionMap q = (loopSuspensionMap p).comp (suspMap i)

def dualTowerDifference_surjective : Prop :=
  ∀ (K : Type) [Field K] (V : ℕ → Type u) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (t : ∀ n, V n →ₗ[K] V (n + 1)),
    Function.Surjective (fun a : ∀ n, V n →ₗ[K] K =>
      fun n => a n - (a (n + 1)).comp (t n))

def dualColimit_bijective : Prop :=
  ∀ {K : Type v} [Field K]
    (V : ℕ ⥤ ModuleCat.{u} K) (W : ModuleCat.{u} K),
    Function.Bijective
      (fun f : ↥(colimit V : ModuleCat.{u} K) →ₗ[K] W =>
        (⟨fun n => f.comp (colimit.ι V n).hom,
          fun n => by
            ext x
            exact congrArg f (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
              (colimit.w V (homOfLE (Nat.le_succ n))).symm) x)⟩ :
          {a : ∀ n, V.obj n →ₗ[K] W // ∀ n,
            a n = (a (n+1)).comp (V.map (homOfLE (Nat.le_succ n))).hom}))

end MappingTower.Specs.Expected
end JointGeometry.StableCoefficients
