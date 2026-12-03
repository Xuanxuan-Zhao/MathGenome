import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.DeckGroup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

/-! Covering spaces, with the path and fundamental-group conventions of the
common topology models. The mapping cylinder uses the ordinary adjunction
quotient, including for continuous maps that are not cellular. -/

noncomputable section

open Set Topology P202Specs.Topology P202.Cellular
open P202.Topology.MappingCylinder
open KTheoryFoundations.TopologyModelSpec (BasedMap PiSucc piSuccMap SpacePair)
open scoped unitInterval

universe u v w

namespace KTheoryFoundations.CoverSpec

abbrev UniversalCover {Y : Type v} [TopologicalSpace Y] (y : Y) :=
  SubgroupCover y (⊥ : Subgroup (Pi1 Y y))

abbrev universalPoint {Y : Type v} [TopologicalSpace Y] (y : Y) : UniversalCover y :=
  SubgroupCover.basepoint ⊥

abbrev universalEndpoint {Y : Type v} [TopologicalSpace Y] (y : Y) : UniversalCover y → Y :=
  SubgroupCover.endpoint ⊥

section Pullback

variable {X : Type u} {Y : Type v} {E : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- The ordinary topological pullback, with its subspace topology. -/
abbrev CoverPullback (f : C(X, Y)) (p : C(E, Y)) :=
  {z : X × E // p z.2 = f z.1}

def pullbackProjection (f : C(X, Y)) (p : C(E, Y)) : C(CoverPullback f p, X) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

def pullbackLift (f : C(X, Y)) (p : C(E, Y)) : C(CoverPullback f p, E) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

def pullbackPoint {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y) :
    CoverPullback f.map p.map :=
  ⟨(x, e), p.point.trans f.point.symm⟩

/-- A deck transformation acts on the second coordinate of the pullback. -/
def pullbackDeck (f : C(X, Y)) (p : C(E, Y)) :
    deck p →* deck (pullbackProjection f p) where
  toFun d :=
    ⟨{
      toFun := fun z => ⟨(z.1.1, d.val z.1.2), (congrFun d.property z.1.2).trans z.2⟩
      invFun := fun z => ⟨(z.1.1, (d⁻¹).val z.1.2),
        (congrFun (d⁻¹).property z.1.2).trans z.2⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (d.val.symm_apply_apply z.1.2))
      right_inv := fun z => Subtype.ext (Prod.ext rfl (d.val.apply_symm_apply z.1.2))
      continuous_toFun := ((pullbackProjection f p).continuous.prodMk
        (d.val.continuous.comp (pullbackLift f p).continuous)).subtype_mk _
      continuous_invFun := ((pullbackProjection f p).continuous.prodMk
        ((d⁻¹).val.continuous.comp (pullbackLift f p).continuous)).subtype_mk _ },
      rfl⟩
  map_one' := by exact Subtype.ext (Homeomorph.ext (fun _ => rfl))
  map_mul' _ _ := by exact Subtype.ext (Homeomorph.ext (fun _ => rfl))

def cylinderBottom (f : C(X, Y)) (p : C(E, Y)) :
    C(CoverPullback f p, CoverPullback (retract f) p) :=
  ⟨fun z => ⟨(bottom f z.1.1, z.1.2), z.2.trans (retract_bottom f z.1.1).symm⟩,
    (((bottom f).continuous.comp (pullbackProjection f p).continuous).prodMk
      (pullbackLift f p).continuous).subtype_mk _⟩

/-- The lifted mapping cylinder paired with the full inverse image of its bottom. -/
def liftedCylinderPair (f : C(X, Y)) (p : C(E, Y)) :
    SpacePair.{max u v w} where
  space := TopCat.of (CoverPullback (retract f) p)
  subspace := pullbackProjection (retract f) p ⁻¹' (range (bottom f))

end Pullback

/-- The precise local hypotheses used by the covering construction follow from the
CW axioms. Connected CW spaces are consequently path connected. -/
def cwCoveringConditions : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [CWStructure Y],
    LocallyPathConnectedSpace Y ∧ SemilocallySimplyConnected Y

def universalCovering : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y] (y : Y),
    Covering (universalEndpoint y) ∧ SimplyConnectedSpace (UniversalCover y)

def basedCoverLift : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y),
    Covering p.map →
    ((∃! L : C(X, E), (∀ z, p.map (L z) = f.map z) ∧ L x = e) ↔
      f.induced.range ≤ p.induced.range)

def universalDeck : Prop :=
  ∀ {Y : Type v} {E : Type w} [TopologicalSpace Y] [TopologicalSpace E]
    [LocallyPathConnectedSpace Y] [SimplyConnectedSpace E]
    (p : C(E, Y)), Covering p → ∀ y (e : Fiber p y),
    ∃ Φ : Pi1 Y y ≃* deck p,
      (∀ g, deckFiber p y (Φ g) e = fiberAction p y e g) ∧
      ∀ z (a b : Fiber p z), ∃! d : deck p, deckFiber p z d a = b

def coverPullback : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : C(X, Y)) (p : C(E, Y)), Covering p → Covering (pullbackProjection f p)

def pullbackSubgroup : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y),
    Covering p.map →
    (⟨pullbackProjection f.map p.map, rfl⟩ :
      BasedMap (pullbackPoint f p) x).induced.range = p.induced.range.comap f.induced

def pullbackRegular : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [PathConnectedSpace X] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace E]
    {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y),
    Covering p.map → Function.Surjective f.induced →
    PathConnectedSpace (CoverPullback f.map p.map) ∧
      Function.Bijective (pullbackDeck f.map p.map) ∧
      (∀ z (a b : Fiber (pullbackProjection f.map p.map) z),
        ∃! d : deck (pullbackProjection f.map p.map),
          deckFiber (pullbackProjection f.map p.map) z d a = b) ∧
      (⟨pullbackProjection f.map p.map, rfl⟩ :
        BasedMap (pullbackPoint f p) x).induced.range = f.induced.ker

def pullbackClassification : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [CWStructure X] [ConnectedSpace X] [SimplyConnectedSpace E]
    {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y),
    Covering p.map → Function.Surjective f.induced →
    ∃ F : CoverPullback f.map p.map ≃ₜ SubgroupCover x f.induced.ker,
      F (pullbackPoint f p) = SubgroupCover.basepoint f.induced.ker ∧
      ∀ q, SubgroupCover.endpoint f.induced.ker (F q) = pullbackProjection f.map p.map q

def liftedMappingCylinder : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [CWStructure X] [ConnectedSpace X] [CWStructure Y] [ConnectedSpace Y]
    [SimplyConnectedSpace E]
    {x : X} {y : Y} {e : E} (f : BasedMap x y) (p : BasedMap e y),
    Covering p.map → Function.Bijective f.induced →
    Covering (pullbackProjection (retract f.map) p.map) ∧
    SimplyConnectedSpace (CoverPullback (retract f.map) p.map) ∧
    SimplyConnectedSpace (CoverPullback f.map p.map) ∧
    IsClosedEmbedding (cylinderBottom f.map p.map) ∧
    range (cylinderBottom f.map p.map) = (liftedCylinderPair f.map p.map).subspace ∧
    (∀ z, pullbackProjection (retract f.map) p.map (cylinderBottom f.map p.map z) =
      bottom f.map (pullbackProjection f.map p.map z)) ∧
    ∀ (d : deck p.map) z,
      cylinderBottom f.map p.map ((pullbackDeck f.map p.map d).val z) =
        (pullbackDeck (retract f.map) p.map d).val (cylinderBottom f.map p.map z)

def higherCovering : Prop :=
  ∀ {Y : Type v} {E : Type w} [TopologicalSpace Y] [TopologicalSpace E]
    {y : Y} {e : E} (p : BasedMap e y), IsCoveringMap p.map →
    ∀ n : ℕ, Function.Bijective (piSuccMap (n + 1) p)

def higherDeckChange : Prop :=
  ∀ {Y : Type v} {E : Type w} [TopologicalSpace Y] [TopologicalSpace E]
    {y : Y} {e : E} (p : BasedMap e y) (d : deck p.map) (n : ℕ),
    let h : BasedMap e (d.val e) := ⟨⟨d.val, d.val.continuous⟩, rfl⟩
    let q : BasedMap (d.val e) y := ⟨p.map, (congrFun d.property e).trans p.point⟩
    (piSuccMap (n + 1) q).comp (piSuccMap (n + 1) h) = piSuccMap (n + 1) p

section DefinitionTypes

set_option linter.checkUnivs false

def UniversalCoverType := type_of% (@UniversalCover)
def universalPointType := type_of% (@universalPoint)
def universalEndpointType := type_of% (@universalEndpoint)
def CoverPullbackType := type_of% (@CoverPullback)
def pullbackProjectionType := type_of% (@pullbackProjection)
def pullbackLiftType := type_of% (@pullbackLift)
def pullbackPointType := type_of% (@pullbackPoint)
def pullbackDeckType := type_of% (@pullbackDeck)
def cylinderBottomType := type_of% (@cylinderBottom)
def liftedCylinderPairType := type_of% (@liftedCylinderPair)

end DefinitionTypes
end KTheoryFoundations.CoverSpec
