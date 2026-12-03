import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.CellularObstructionCocycle
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import Mathlib.RepresentationTheory.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits Set
open P202.Cellular P202.Attachments P202Specs.Topology
open scoped unitInterval Topology MonoidAlgebra

namespace KTheoryFoundations.Plus

open GroupClassifyingSpec TopologyModelSpec CoverSpec CoverHomologySpec
open PlusCellModelSpec PlusExtensionSpec

universe u v

set_option maxHeartbeats 1000000 in
theorem plusPairExists : PlusExtensionSpec.plusPairExists.{u} := by
  intro R _
  obtain ⟨h, κ, edges, bgCW, t, cw₂, U, _, _, _, _, _, b₂, _, _, s, _, _,
    cw₃, A, hA, conn, π, V, hπ, F, _, _, hzero, b₂', b₃, _, _, _, _, hd⟩ :=
    plusCellModel R
  exact ⟨{
    normal := h
    piBG := κ
    edges := edges
    bgCW := bgCW
    two := t
    twoCW := cw₂
    universalTwo := U
    spheres := s
    threeCW := cw₃
    original := A
    original_carrier := hA
    connected := conn
    piPlus := π
    piPlus_eq := hπ
    universalPlus := V
    otherCellsZero := hzero
    twoBasis := b₂'
    threeBasis := b₃
    boundary_eq := hd }⟩

open private classifyingMap_vertex realizedArrowPath realizedArrowPath_natural group_transport_label
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace

private def basedClassifyingRingMap {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    BasedMap (bgPoint (G R)) (bgPoint (G S)) :=
  ⟨classifyingRingMap f,
    classifyingMap_vertex (groupFunctor (Specs.StableLinear.map f)) (groupObject (G R))⟩

private theorem classifyingRingMap_id (R : Type u) [Ring R] :
    classifyingRingMap (RingHom.id R) = ContinuousMap.id (BG (G R)) := by
  have he : groupFunctor (MonoidHom.id (G R)) = 𝟭 (GroupCategory (G R)) := by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
    intro a b g
    exact (group_transport_label _ _ g).symm
  change (classifyingSpace.map (groupFunctor (Specs.StableLinear.map (RingHom.id R))).toCatHom).hom = _
  have hm : Specs.StableLinear.map (RingHom.id R) = MonoidHom.id (G R) := StableGL.map_id R
  rw [hm, he]
  exact congrArg TopCat.Hom.hom (classifyingSpace.map_id _)

private theorem classifyingRingMap_comp {R S T : Type u} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) :
    classifyingRingMap (g.comp f) = (classifyingRingMap g).comp (classifyingRingMap f) := by
  let F := Specs.StableLinear.map f
  let G' := Specs.StableLinear.map g
  have he : groupFunctor (G'.comp F) = groupFunctor F ⋙ groupFunctor G' := rfl
  change (classifyingSpace.map (groupFunctor (Specs.StableLinear.map (g.comp f))).toCatHom).hom = _
  have hm : Specs.StableLinear.map (g.comp f) = G'.comp F := StableGL.map_comp f g
  rw [hm, he]
  exact congrArg TopCat.Hom.hom (classifyingSpace.map_comp
    (groupFunctor F).toCatHom (groupFunctor G').toCatHom)

private theorem sourcePiOne_ringMap {R S : Type u} [Ring R] [Ring S]
    (M : PlusPair R) (N : PlusPair S) (f : R →+* S) (x : G R) :
    (basedClassifyingRingMap f).induced (sourcePiOne M.piBG x) =
      sourcePiOne N.piBG (Specs.StableLinear.map f x) := by
  let F := groupFunctor (Specs.StableLinear.map f)
  obtain ⟨p, hp, hκ⟩ := M.edges x⁻¹
  obtain ⟨q, hq, hτ⟩ := N.edges ((Specs.StableLinear.map f x)⁻¹)
  have hpx : p = realizedArrowPath (a := groupObject (G R)) (b := groupObject (G R)) x⁻¹ :=
    Path.ext (funext hp)
  have hqx : q = realizedArrowPath (a := groupObject (G S)) (b := groupObject (G S))
      ((Specs.StableLinear.map f x)⁻¹) :=
    Path.ext (funext hq)
  have hmap :
      ((p.map (basedClassifyingRingMap f).map.continuous).cast
        (basedClassifyingRingMap f).point.symm (basedClassifyingRingMap f).point.symm) = q := by
    apply Path.ext
    funext t
    change classifyingRingMap f (p t) = q t
    have hInv : (Specs.StableLinear.map f x)⁻¹ = Specs.StableLinear.map f x⁻¹ :=
      (map_inv (Specs.StableLinear.map f) x).symm
    rw [hpx, hqx, congrArg (fun g : G S =>
      realizedArrowPath (a := groupObject (G S)) (b := groupObject (G S)) g) hInv]
    exact realizedArrowPath_natural F x⁻¹ t
  have hp' : sourcePiOne M.piBG x = loopClass p := congrArg MulOpposite.op hκ
  have hq' : sourcePiOne N.piBG (Specs.StableLinear.map f x) = loopClass q :=
    congrArg MulOpposite.op hτ
  rw [hp', hq', P202.Topology.inducedFormula, hmap]

private theorem plusInclusion_induced {R : Type u} [Ring R] (M : PlusPair R) (x : G R) :
    letI := M.normal
    M.basedIncl.induced (sourcePiOne M.piBG x) = M.piPlus (QuotientGroup.mk' (P R) x) := by
  letI := M.normal
  let j : BasedMap M.two.point M.point := ⟨M.fromTwo, rfl⟩
  change (j.comp M.two.basedIncl).induced _ = _
  rw [P202.Topology.induced_comp, MonoidHom.comp_apply, ← M.two.quotient_eq, M.piPlus_eq]

/-- The plus extension property implies functoriality, by comparing lifts of the
same strictly commuting square. -/
theorem ringNaturality_of_extension (extend : PlusExtensionSpec.plusExtension.{u,u}) :
    PlusExtensionSpec.ringNaturality.{u} := by
  classical
  intro M
  have extension {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
      let B := (M S).basedIncl.comp (basedClassifyingRingMap f)
      (∃ F : BasedMap (M R).point (M S).point, F.map.comp (M R).incl = B.map) ∧
      ∀ F₀ F₁ : BasedMap (M R).point (M S).point,
        F₀.map.comp (M R).incl = B.map → F₁.map.comp (M R).incl = B.map →
        F₀.map.HomotopicRel F₁.map (range (M R).incl) := by
    let N := M S
    letI := N.normal
    letI := N.bgCW
    letI := N.twoCW.cw
    letI := N.threeCW.cw
    letI := N.connected
    apply extend R (M R) N.space N.point
    intro j
    rw [P202.Topology.induced_comp, MonoidHom.comp_apply, sourcePiOne_ringMap,
      plusInclusion_induced]
    have hj : Specs.StableLinear.map f j.val ∈ P S :=
      StableGL.map_elementarySubgroup f ⟨j.val, j.property, rfl⟩
    rw [show QuotientGroup.mk' (P S) (Specs.StableLinear.map f j.val) = 1 from
      (QuotientGroup.eq_one_iff _).mpr hj, map_one]
  let maps {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
      BasedMap (M R).point (M S).point := (extension f).1.choose
  have square {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
      (maps f).map.comp (M R).incl = (M S).incl.comp (classifyingRingMap f) :=
    (extension f).1.choose_spec
  refine ⟨@maps, @square, ?_, ?_⟩
  · intro R _
    exact (extension (RingHom.id R)).2 _ (.id _) (square _) (by
      change (ContinuousMap.id _).comp _ = (M R).incl.comp (classifyingRingMap _)
      rw [classifyingRingMap_id, ContinuousMap.comp_id, ContinuousMap.id_comp])
  · intro R S T _ _ _ f g
    exact (extension (g.comp f)).2 _ ((maps g).comp (maps f)) (square _) (by
      change ((maps g).map.comp (maps f).map).comp (M R).incl =
        (M T).incl.comp (classifyingRingMap (g.comp f))
      calc
        _ = (maps g).map.comp ((maps f).map.comp (M R).incl) := rfl
        _ = (maps g).map.comp ((M S).incl.comp (classifyingRingMap f)) :=
          congrArg ((maps g).map.comp) (square f)
        _ = ((maps g).map.comp (M S).incl).comp (classifyingRingMap f) := rfl
        _ = ((M T).incl.comp (classifyingRingMap g)).comp (classifyingRingMap f) :=
          congrArg (fun k => k.comp (classifyingRingMap f)) (square g)
        _ = (M T).incl.comp ((classifyingRingMap g).comp (classifyingRingMap f)) := rfl
        _ = _ := congrArg ((M T).incl.comp) (classifyingRingMap_comp f g).symm)

private theorem pointedMap_eq_of_map_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f g : BasedMap x y) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The fundamental group homomorphism used to pull back the target local
coefficients along a map killing the elementary subgroup. -/
def targetPiOne {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    Q R →* Pi1 Y y := by
  letI := M.normal
  exact QuotientGroup.lift (P R) (f.induced.comp (sourcePiOne M.piBG).toMonoidHom)
    (fun j hj => hf ⟨j, hj⟩)

/-- The map on the two-cell stage induces the prescribed quotient
homomorphism, regardless of the chosen fillings. -/
theorem targetPiOne_eq {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    ∀ (F : BasedMap M.two.point y), F.map.comp M.two.incl = f.map →
      F.induced.comp M.two.piOne.toMonoidHom = targetPiOne M f hf := by
  letI := M.normal
  intro F hF
  have hBased : F.comp M.two.basedIncl = f := pointedMap_eq_of_map_eq _ _ hF
  apply MonoidHom.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (P R) q
  change F.induced (M.two.piOne (QuotientGroup.mk' (P R) x)) = _
  rw [M.two.quotient_eq, ← MonoidHom.comp_apply, ← P202.Topology.induced_comp, hBased]
  rfl

section HigherCoefficients

variable {Y : Type v} [TopologicalSpace Y]

/-- The local coefficients in the abelian higher homotopy group obtained from
a map killing the elementary subgroup. -/
def homotopyCoefficients {R : Type u} [Ring R] (M : PlusPair R)
    (y : Y) (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) (n : ℕ) :
    letI := M.normal
    Representation ℤ (Q R) (Additive (HigherPi (n + 2) Y y)) := by
  letI := M.normal
  let ρ := (higherLoopAction (n + 1) y).comp (targetPiOne M f hf)
  let L (q : Q R) : Additive (HigherPi (n + 2) Y y) →+ Additive (HigherPi (n + 2) Y y) :=
    (ρ q).toMonoidHom.toAdditive
  exact {
    toFun := fun q => (L q).toIntLinearMap
    map_one' := by
      apply LinearMap.ext
      intro a
      exact congrArg (fun e : MulAut (HigherPi (n + 2) Y y) => Additive.ofMul (e a.toMul))
        (map_one ρ)
    map_mul' := by
      intro q r
      apply LinearMap.ext
      intro a
      exact congrArg (fun e : MulAut (HigherPi (n + 2) Y y) => Additive.ofMul (e a.toMul))
        (map_mul ρ q r) }

end HigherCoefficients

open private finalThreeLabel finalThreeLabel_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

private theorem subcomplex_eq_of_carrier_eq {X : Type u} [TopologicalSpace X] [CWStructure X]
    (A B : Subcomplex X) (h : A.carrier = B.carrier) : A = B := by
  have cellSubset (C D : Subcomplex X) (h : C.carrier ⊆ D.carrier) (n : ℕ) (c : Cell X n)
      (hc : c ∈ C.cells n) : c ∈ D.cells n := by
    let z : OpenDisk n := ⟨0, by simp⟩
    let x := interiorMap X n c z
    have hx : x ∈ openCell X n c := ⟨z, rfl⟩
    obtain ⟨m, ⟨d, hd⟩, hy⟩ := Set.mem_iUnion₂.mp
      (h (Set.mem_iUnion₂.mpr ⟨n, ⟨c, hc⟩, hx⟩))
    have he : (⟨n, c⟩ : Σ n, Cell X n) = ⟨m, d⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique hx hy
    cases he
    exact hd
  have hcells : A.cells = B.cells := by
    funext n
    ext c
    exact ⟨cellSubset A B h.le n c, cellSubset B A h.symm.le n c⟩
  cases A
  cases B
  cases hcells
  rfl

private theorem original_eq_attachedSubcomplex {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    M.original = attachedSubcomplex M.threeCW M.twoCW.old := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  apply subcomplex_eq_of_carrier_eq
  rw [M.original_carrier, attachedSubcomplex_carrier, M.twoCW.old_carrier]
  change Set.range (⇑M.fromTwo ∘ ⇑M.two.incl) = M.fromTwo '' Set.range M.two.incl
  exact Set.range_comp _ _

private def relativeCellCongr {R : Type u} [Ring R] (M : PlusPair R) (n : ℕ) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    {c : Cell M.space n // c ∉ M.original.cells n} ≃
    {c : Cell M.space n // c ∉ (attachedSubcomplex M.threeCW M.twoCW.old).cells n} := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  exact Equiv.subtypeEquivRight fun c => by rw [original_eq_attachedSubcomplex M]

/-- Identify the chosen lifts of the three-cells with the actual attached
disks. The labeling in a lifted basis can use any enumeration. -/
def threeCellIndex {R : Type u} [Ring R] (M : PlusPair R) : P R ≃ P R :=
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  M.threeBasis.cellLabel.trans
    ((relativeCellCongr M 3).trans
      (finalThreeLabel M.two M.twoCW M.universalTwo M.spheres M.threeCW).symm)

set_option maxHeartbeats 1000000 in
/-- The chosen three-cell lifts project to the indicated disks of the actual
adjunction. -/
theorem threeCellLift_projects {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    let a := projectedSpheres M.two M.universalTwo M.spheres
    M.universalPlus.projection.map.comp (M.threeBasis.lift j) =
      cell (fun _ : P R => diskBoundary 3) a (threeCellIndex M j) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  rw [M.threeBasis.projects]
  apply M.threeCW.new_chart
  let e := finalThreeLabel M.two M.twoCW M.universalTwo M.spheres M.threeCW
  have heq : e (threeCellIndex M j) = relativeCellCongr M 3 (M.threeBasis.cellLabel j) :=
    e.apply_symm_apply _
  have he : (e (threeCellIndex M j)).val = (M.threeBasis.cellLabel j).val :=
    congrArg Subtype.val heq
  rw [← he]
  exact finalThreeLabel_apply M.two M.twoCW M.universalTwo M.spheres M.threeCW _

open private twoCellLabel attachedRelativeLabels_symm_inl
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

private def relativeTwoCellLabel {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    P R ≃ {c : Cell M.space 2 // c ∉ (attachedSubcomplex M.threeCW M.twoCW.old).cells 2} := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  letI : IsEmpty {j : P R // 3 = 2} := ⟨fun j => by omega⟩
  exact (twoCellLabel M.two M.twoCW).trans
    ((Equiv.sumEmpty _ _).symm.trans (attachedRelativeLabels M.threeCW M.twoCW.old 2).symm)

/-- Identify the chosen two-cell lift with the corresponding disk in the
first adjunction. -/
def twoCellIndex {R : Type u} [Ring R] (M : PlusPair R) : P R ≃ P R :=
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  M.twoBasis.cellLabel.trans ((relativeCellCongr M 2).trans (relativeTwoCellLabel M).symm)

set_option maxHeartbeats 1000000 in
theorem twoCellLift_projects {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    M.universalPlus.projection.map.comp (M.twoBasis.lift j) =
      M.fromTwo.comp (cell (fun _ : P R => diskBoundary 2) M.two.attaching (twoCellIndex M j)) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let e := relativeTwoCellLabel M
  let c := (M.twoBasis.cellLabel j).val
  let k := twoCellIndex M j
  let d := (twoCellLabel M.two M.twoCW k)
  have heq : e k = relativeCellCongr M 2 (M.twoBasis.cellLabel j) := e.apply_symm_apply _
  have he : (e k).val = c := congrArg Subtype.val heq
  have hlabel : M.threeCW.labels 2 c = .inl d.val := by
    rw [← he]
    exact attachedRelativeLabels_symm_inl M.threeCW M.twoCW.old 2 d
  have h₂ : M.twoCW.labels 2 d.val = .inr ⟨k, rfl⟩ :=
    (M.twoCW.labels 2).apply_symm_apply _
  calc
    _ = M.threeCW.cw.characteristic 2 c := M.twoBasis.projects j
    _ = M.fromTwo.comp (M.twoCW.cw.characteristic 2 d.val) := M.threeCW.old_chart 2 _ _ hlabel
    _ = _ := congrArg M.fromTwo.comp (M.twoCW.new_chart _ _ h₂)

/-- The two-cell inclusion induces the prescribed isomorphism on the
fundamental group of the final space. -/
theorem fromTwo_induced_bijective {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    Function.Bijective (PointedMap.mk M.fromTwo (y := M.point) rfl).induced := by
  letI := M.normal
  let e := M.two.piOne.symm.trans M.piPlus
  have he : ⇑(PointedMap.mk M.fromTwo (y := M.point) rfl).induced = ⇑e := by
    funext g
    change (PointedMap.mk M.fromTwo (y := M.point) rfl).induced g = M.piPlus (M.two.piOne.symm g)
    rw [M.piPlus_eq, M.two.piOne.apply_symm_apply]
  rw [he]
  exact e.bijective

open P202.Topology in
/-- The universal cover of the two-cell stage is the pointed pullback of the
plus cover, with the same quotient-group labels on its deck action. -/
theorem exists_equivariantCoverComparison {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    let U := M.universalTwo
    let V := M.universalPlus
    let i := (PointedMap.mk M.fromTwo (y := M.point) rfl)
    ∃ F : U.space ≃ₜ CoverPullback M.fromTwo V.projection.map,
      F U.point = pullbackPoint i V.projection ∧
      (∀ z, pullbackProjection M.fromTwo V.projection.map (F z) = U.projection.map z) ∧
      ∀ (q : Q R) z,
        (F ((U.deckEquiv (M.two.piOne q)).val z)).val.2 =
          (V.deckEquiv (M.piPlus q)).val (F z).val.2 := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  let U := M.universalTwo
  let V := M.universalPlus
  letI := U.simplyConnected
  let i := (PointedMap.mk M.fromTwo (y := M.point) rfl)
  letI : PathConnectedSpace M.two.W :=
    U.regular.1.1.pathConnectedSpace U.projection.map.continuous
  obtain ⟨F, hF, hp⟩ := universalCoverComparison i U V (fromTwo_induced_bijective M)
  refine ⟨F, hF, hp, ?_⟩
  let k : C(U.space, V.space) :=
    (pullbackLift M.fromTwo V.projection.map).comp ⟨F, F.continuous⟩
  have hk (z : U.space) : V.projection.map (k z) = i.map (U.projection.map z) :=
    (F z).property.trans (congrArg i.map (hp z))
  have hk₀ : k U.point = V.point := congrArg (fun z => z.val.2) hF
  intro q z
  let g := M.two.piOne q
  let h := M.piPlus q
  let D := U.deckEquiv g
  let D' := V.deckEquiv h
  let d := PathConnectedSpace.somePath U.point (D.val U.point)
  let a := projectedDeckLoop U g d
  let a' := (a.map i.map.continuous).cast i.point.symm i.point.symm
  have ha' : loopClass a' = h := by
    rw [← P202.Topology.inducedFormula, show loopClass a = g from projectedDeckLoop_class U g d]
    exact (M.piPlus_eq q).symm
  have hDeck : k (D.val U.point) = D'.val (k U.point) := by
    let e : Fiber V.projection.map M.point := ⟨V.point, V.projection.point⟩
    have hL : (fiberAction V.projection.map M.point e (loopClass a')).val = k (D.val U.point) := by
      have hpₐ (t : I) : V.projection.map ((k.comp d.toContinuousMap) t) = a' t := hk (d t)
      have h₀ : (k.comp d.toContinuousMap) 0 = e.val :=
        (congrArg k d.source).trans hk₀
      exact (monodromyEndpointFormula V.space M.space V.projection.map V.regular.1
        M.point e a' _ hpₐ h₀).trans (congrArg k d.target)
    have hV : D'.val V.point = (fiberAction V.projection.map M.point e h).val :=
      congrArg Subtype.val (V.monodromy h)
    exact hL.symm.trans ((congrArg (fun x => (fiberAction V.projection.map M.point e x).val)
      ha').trans (hV.symm.trans (congrArg D'.val hk₀.symm)))
  have hC : (fun x : U.space => V.projection.map (k (D.val x))) =
      fun x => V.projection.map (D'.val (k x)) := by
    funext x
    calc
      V.projection.map (k (D.val x)) = i.map (U.projection.map (D.val x)) := hk _
      _ = i.map (U.projection.map x) := congrArg i.map (congrFun D.property x)
      _ = V.projection.map (k x) := (hk x).symm
      _ = V.projection.map (D'.val (k x)) := (congrFun D'.property (k x)).symm
  exact congrFun ((covering_to_library V.regular.1).eq_of_comp_eq
    (k.continuous.comp D.val.continuous) (D'.val.continuous.comp k.continuous)
    hC U.point hDeck) z

section Cochains

variable {R : Type u} [Ring R] (M : PlusPair R)

private abbrev relativeChains [(P R).Normal] : ChainComplex (ModuleCat.{u} ℤ[Q R]) ℕ :=
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  cellularChains M.universalPlus.projection.map
    (M.piPlus.trans M.universalPlus.deckEquiv).toMonoidHom M.original

private abbrev relativeBoundary [(P R).Normal] :
    (relativeChains M).X 3 →ₗ[ℤ[Q R]] (relativeChains M).X 2 :=
  ((relativeChains M).d 3 2).hom

private theorem bijective_of_basis {S J U V : Type*} [Semiring S]
    [AddCommMonoid U] [Module S U] [AddCommMonoid V] [Module S V]
    (b : Module.Basis J S U) (c : Module.Basis J S V) (d : U →ₗ[S] V)
    (hd : ∀ j, d (b j) = c j) : Function.Bijective d := by
  let e := b.repr.trans c.repr.symm
  have he : e.toLinearMap = d := b.ext (fun j => by simp [e, hd])
  exact he ▸ e.bijective

set_option maxHeartbeats 1000000 in
/-- The relative differential is the linear equivalence carrying each lifted
three-cell basis vector to the corresponding lifted two-cell basis vector. -/
theorem boundary_bijective :
    letI := M.normal
    Function.Bijective (relativeBoundary M) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  exact bijective_of_basis M.threeBasis.basis M.twoBasis.basis (relativeBoundary M) M.boundary_eq

/-- For any local module, precomposition with the relative boundary is
invertible on cochains. -/
theorem coboundary_bijective (V : Type v) [AddCommGroup V] :
    letI := M.normal
    ∀ [Module ℤ[Q R] V], Function.Bijective
      (fun f : (relativeChains M).X 2 →ₗ[ℤ[Q R]] V => f.comp (relativeBoundary M)) := by
  letI := M.normal
  intro _
  let d := LinearEquiv.ofBijective (relativeBoundary M) (boundary_bijective M)
  refine ⟨?_, ?_⟩
  · intro a b h
    ext z
    obtain ⟨w, rfl⟩ := d.surjective z
    exact DFunLike.congr_fun h w
  · intro a
    refine ⟨a.comp d.symm.toLinearMap, ?_⟩
    ext z
    exact congrArg a (d.symm_apply_apply z)

open private cellularBoundary_disk mapIntoCoverHomology stageProjection
  forgetCoverChains from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel
open private characteristicBoundaryToStage from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

open P202Specs.CellularChains in
set_option maxHeartbeats 1000000 in
/-- The fundamental class of a chosen lifted attaching sphere in the
equivariant two-cell layer. Here the orientation is induced by the chosen
orientation of its three-disk via the relative connecting map. -/
def threeCellBoundaryClass {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    (relativeChains M).X 2 := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let p := M.universalPlus.projection.map
  let a := (M.piPlus.trans M.universalPlus.deckEquiv).toMonoidHom
  let b := M.threeBasis
  let s := characteristicBoundaryToStage p M.original 3 (b.cellLabel j).val (b.lift j) (b.projects j)
  exact mapIntoCoverHomology
    (stageProjection p a M.original 3 _ s ≫
      (forgetCoverChains (Q R)).map (cellularSequence p a M.original 2).g) 2
    (pairConnecting ℤ ℤ (referenceDiskPair.{u} 3) 2 (b.orientation 1))

set_option maxHeartbeats 1000000 in
theorem threeCellBoundaryClass_eq_twoBasis {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    threeCellBoundaryClass M j = M.twoBasis.basis j := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let p := M.universalPlus.projection.map
  let a := (M.piPlus.trans M.universalPlus.deckEquiv).toMonoidHom
  let b := M.threeBasis
  have hb := EquivariantPrismChains.characteristicClass_eq_of_spec
    p a M.original 3 (b.cellLabel j).val (b.lift j) (b.projects j) (b.orientation 1)
    (b.basis j) (b.characteristicClass j)
  have h : cellularBoundary p a M.original 2
      (CoverHomology.characteristicClass p a M.original 3 (b.cellLabel j).val (b.lift j)
        (b.projects j) (b.orientation 1)) = threeCellBoundaryClass M j :=
    cellularBoundary_disk p a M.original (b.cellLabel j).val (b.lift j)
      (b.projects j) (b.orientation 1)
  exact h.symm.trans ((congrArg (cellularBoundary p a M.original 2) hb).trans
    (M.boundary_eq j))

end Cochains

section TwoCells

open P202.Topology
open P202.Topology.SurfacePolygonProof
open P202.Topology.DiskBoundaryFilling

private theorem twoDiskBoundaryPoint_surjective :
    Function.Surjective (fun t : I => EdgePresentationSpec.twoDiskBoundaryPoint t) := by
  intro z
  obtain ⟨t, ht⟩ := circleIntervalParam_surjective (euclideanBoundaryCircleHomeomorph z)
  refine ⟨t, euclideanBoundaryCircleHomeomorph.injective ?_⟩
  change euclideanBoundaryCircleHomeomorph (boundarySpherePoint t) = _
  rw [boundarySpherePoint_circle]
  exact ht

private theorem sphereHomotopy_of_loopHomotopy {Y : Type v} [TopologicalSpace Y]
    {y : Y} {p : Path y y} (H : p.Homotopy (Path.refl y))
    (b : C(Sphere 2, Y)) (hb : ∀ t : I, b (EdgePresentationSpec.twoDiskBoundaryPoint t) = p t) :
    b.Nullhomotopic := by
  let e := euclideanBoundaryCircleHomeomorph
  let q : I → Sphere 2 := fun s => EdgePresentationSpec.twoDiskBoundaryPoint s
  have hq (s : I) : e (q s) = circleIntervalParam s :=
    boundarySpherePoint_circle s
  have hqContinuous : Continuous q :=
    (e.symm.continuous.comp circleIntervalParam.continuous).congr fun s => by
      change e.symm (circleIntervalParam s) = q s
      rw [← hq, e.symm_apply_apply]
  let Q : C(I × I, I × Sphere 2) :=
    ⟨fun w => (w.1, q w.2), continuous_fst.prodMk (hqContinuous.comp continuous_snd)⟩
  have hQ : _root_.Topology.IsQuotientMap Q :=
    .of_surjective_continuous
      (fun w => by
        obtain ⟨s, hs⟩ := twoDiskBoundaryPoint_surjective w.2
        exact ⟨(w.1, s), Prod.ext rfl hs⟩) Q.continuous
  have hH : Function.FactorsThrough H Q := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have ht : t = t' := congrArg Prod.fst h
    subst t'
    have hs : q s = q s' := congrArg Prod.snd h
    exact circleIntervalParam_factors (H.eval t) (by rw [← hq s, ← hq s', hs])
  let K := hQ.lift H.toContinuousMap hH
  have hK (t s : I) : K (t, q s) = H (t, s) :=
    DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hH) (t, s)
  refine ⟨y, ⟨{ toContinuousMap := K, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro z
    obtain ⟨s, rfl⟩ := twoDiskBoundaryPoint_surjective z
    exact (hK 0 s).trans ((H.apply_zero s).trans (hb s).symm)
  · intro z
    obtain ⟨s, rfl⟩ := twoDiskBoundaryPoint_surjective z
    exact (hK 1 s).trans (H.apply_one s)

private theorem fillNullSphere {Y : Type v} [TopologicalSpace Y]
    {n : ℕ} (z₀ : Sphere n) (b : C(Sphere n, Y)) (hb : b.Nullhomotopic) :
    ∃ g : C(Disk n, Y), ∀ z : Sphere n, g (diskBoundary n z) = b z := by
  obtain ⟨g, hg⟩ := sphere_filling_of_nullhomotopic z₀ b hb
  have hnorm (x : Disk n) : ‖x.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  let d : C(Disk n, ClosedDisk n) :=
    ⟨fun x => ⟨x.val, hnorm x⟩, continuous_subtype_val.subtype_mk hnorm⟩
  exact ⟨g.comp d, fun z => hg z⟩

private theorem exists_twoCellFilling {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) (j : P R) :
    letI := M.normal
    ∃ g : C(Disk 2, Y), ∀ z : Sphere 2, g (diskBoundary 2 z) = f.map (M.two.attaching j z) := by
  letI := M.normal
  let p := ((M.two.loops j).map f.map.continuous).cast f.point.symm f.point.symm
  have hp : loopClass p = 1 := by
    rw [show loopClass p = f.induced (loopClass (M.two.loops j)) from
      (inducedFormula _ _ _ _ f _).symm, M.two.loopClass_eq]
    exact hf j
  have hnull : p.Homotopic (Path.refl y) :=
    Path.Homotopic.Quotient.eq.mp (congrArg pathClass hp)
  obtain ⟨H⟩ := hnull
  let b := f.map.comp (M.two.attaching j)
  have hb (s : I) : b (EdgePresentationSpec.twoDiskBoundaryPoint s) = p s := by
    change f.map (M.two.attaching j (EdgePresentationSpec.twoDiskBoundaryPoint s)) = _
    rw [M.two.attaching_eq j s]
    rfl
  exact fillNullSphere (EdgePresentationSpec.twoDiskBoundaryPoint 0) b
    (sphereHomotopy_of_loopHomotopy H b hb)

/-- The first stage of the extension, by null homotopies of the elementary loops. -/
theorem extendsOverTwoCells {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    ∃ F : BasedMap M.two.point y, F.map.comp M.two.incl = f.map := by
  classical
  letI := M.normal
  choose g hg using exists_twoCellFilling M f hf
  let F := descend (fun _ : P R => diskBoundary 2) M.two.attaching f.map g
    (fun j z => (hg j z).symm)
  exact ⟨⟨F, f.point⟩, rfl⟩

/-- Once its attaching spheres are null, the three-cell adjunction gives an
extension of the specified map on the two-cell stage. -/
theorem extendsOverThreeCells {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} :
    letI := M.normal
    ∀ (F₂ : BasedMap M.two.point y),
      (∀ j, (F₂.map.comp (projectedSpheres M.two M.universalTwo M.spheres j)).Nullhomotopic) →
      ∃ F : BasedMap M.point y, F.map.comp M.fromTwo = F₂.map := by
  classical
  letI := M.normal
  intro F₂ h
  let a := projectedSpheres M.two M.universalTwo M.spheres
  let z₀ : Sphere 3 := SphereHurewiczSpec.sphereBasepoint.{u}.down
  choose g hg using fun j => fillNullSphere z₀ (F₂.map.comp (a j)) (h j)
  let F := descend (fun _ : P R => diskBoundary 3) a F₂.map g (fun j z => (hg j z).symm)
  exact ⟨⟨F, F₂.point⟩, rfl⟩

end TwoCells

section ThreeCellObstruction

open P202.Topology P202.Topology.CubeCollar P202.Topology.DiskBoundaryFilling

private def twoStageCoverComparison {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    M.universalTwo.space ≃ₜ CoverPullback M.fromTwo M.universalPlus.projection.map :=
  (exists_equivariantCoverComparison M).choose

private theorem twoStageCoverComparison_project {R : Type u} [Ring R] (M : PlusPair R) :
    letI := M.normal
    ∀ z, pullbackProjection M.fromTwo M.universalPlus.projection.map
        (twoStageCoverComparison M z) = M.universalTwo.projection.map z :=
  (exists_equivariantCoverComparison M).choose_spec.2.1

set_option maxHeartbeats 1000000 in
private theorem threeCellLift_boundary_projects {R : Type u} [Ring R] (M : PlusPair R)
    (j : P R) (z : Sphere 3) :
    letI := M.normal
    letI := M.bgCW
    letI := M.twoCW.cw
    letI := M.threeCW.cw
    M.universalPlus.projection.map (M.threeBasis.lift j (boundaryInclusion 3 z)) =
      M.fromTwo (projectedSpheres M.two M.universalTwo M.spheres (threeCellIndex M j) z) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let a := projectedSpheres M.two M.universalTwo M.spheres
  exact (DFunLike.congr_fun (threeCellLift_projects M j) (boundaryInclusion 3 z)).trans
    (cell_boundary (fun _ : P R => diskBoundary 3) a (threeCellIndex M j) z)

set_option maxHeartbeats 1000000 in
/-- The boundary sphere of the specified three-cell lift, viewed in the
universal cover of the two-cell stage. -/
def liftedThreeBoundary {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    C(Sphere 3, M.universalTwo.space) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let a := projectedSpheres M.two M.universalTwo M.spheres
  let b : C(Sphere 3, CoverPullback M.fromTwo M.universalPlus.projection.map) :=
    ⟨fun z => ⟨(a (threeCellIndex M j) z, M.threeBasis.lift j (boundaryInclusion 3 z)),
      threeCellLift_boundary_projects M j z⟩,
      ((a (threeCellIndex M j)).continuous.prodMk
        ((M.threeBasis.lift j).continuous.comp (diskBoundary 3).continuous)).subtype_mk _⟩
  let E := twoStageCoverComparison M
  exact ContinuousMap.comp ⟨E.symm, E.symm.continuous⟩ b

theorem liftedThreeBoundary_projects {R : Type u} [Ring R] (M : PlusPair R) (j : P R) :
    letI := M.normal
    M.universalTwo.projection.map.comp (liftedThreeBoundary M j) =
      projectedSpheres M.two M.universalTwo M.spheres (threeCellIndex M j) := by
  letI := M.normal
  ext z : 1
  let a := projectedSpheres M.two M.universalTwo M.spheres (threeCellIndex M j)
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  let p : CoverPullback M.fromTwo M.universalPlus.projection.map :=
    ⟨(a z, M.threeBasis.lift j (boundaryInclusion 3 z)), threeCellLift_boundary_projects M j z⟩
  let E := twoStageCoverComparison M
  change M.universalTwo.projection.map (E.symm p) = p.val.1
  rw [← twoStageCoverComparison_project M (E.symm p)]
  change (pullbackProjection M.fromTwo M.universalPlus.projection.map) (E (E.symm p)) = _
  rw [E.apply_symm_apply]
  rfl

/-- The three-cell obstruction values from the chosen lifted attaching
spheres, transported to the target basepoint using paths upstairs. -/
private def threeCellObstructionValue {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (j : P R) :
    letI := M.normal
    BasedMap M.two.point y → HigherPi 2 Y y := by
  letI := M.normal
  intro F₂
  let U := M.universalTwo
  letI := U.simplyConnected
  let b := liftedThreeBoundary M j
  let G := F₂.comp U.projection
  let d := PathConnectedSpace.somePath U.point (b (cubeSpherePresentation 1).pole)
  exact transportedSphereClass 1 (G.map.comp b) ((d.map G.map.continuous).cast G.point.symm rfl)

/-- The attaching sphere on a specified lift is null precisely when the
corresponding obstruction value is trivial. -/
private theorem threeCellObstructionValue_eq_one_iff {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (j : P R) :
    letI := M.normal
    ∀ F₂ : BasedMap M.two.point y,
    threeCellObstructionValue M j F₂ = 1 ↔
      (F₂.map.comp (projectedSpheres M.two M.universalTwo M.spheres
        (threeCellIndex M j))).Nullhomotopic := by
  letI := M.normal
  intro F₂
  unfold threeCellObstructionValue
  rw [transportedSphereClass_eq_one_iff]
  change ((F₂.map.comp M.universalTwo.projection.map).comp
    (liftedThreeBoundary M j)).Nullhomotopic ↔ _
  rw [ContinuousMap.comp_assoc, liftedThreeBoundary_projects]

set_option maxHeartbeats 1000000 in
/-- The linear cochain whose basis values are the transported classes of
the actual three-cell attaching spheres. -/
def threeCellObstruction {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    BasedMap M.two.point y →
      ((relativeChains M).X 3 →ₗ[ℤ[Q R]] (homotopyCoefficients M y f hf 0).asModule) := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  intro F₂
  exact M.threeBasis.basis.constr ℤ
    (fun j => Additive.ofMul (threeCellObstructionValue M j F₂))

set_option maxHeartbeats 1000000 in
/-- If the cochain vanishes, the map extends strictly over the three-cell stage. -/
theorem extendsOverThreeCells_of_obstruction_eq_zero {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    ∀ F₂ : BasedMap M.two.point y, threeCellObstruction M f hf F₂ = 0 →
      ∃ F : BasedMap M.point y, F.map.comp M.fromTwo = F₂.map := by
  letI := M.normal
  intro F₂ hF₂
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  apply extendsOverThreeCells M F₂
  intro j
  obtain ⟨k, rfl⟩ := (threeCellIndex M).surjective j
  apply (threeCellObstructionValue_eq_one_iff M k F₂).mp
  have he := Module.Basis.constr_basis
    (M' := (homotopyCoefficients M y f hf 0).asModule) M.threeBasis.basis ℤ
    (fun j => Additive.ofMul (threeCellObstructionValue M j F₂)) k
  exact he.symm.trans (DFunLike.congr_fun hF₂ (M.threeBasis.basis k))

set_option maxHeartbeats 1000000 in
/-- Exact extensions over the three-cell stage are detected by the vanishing
of the attaching-sphere obstruction cochain. -/
theorem threeCellObstruction_eq_zero_iff {R : Type u} [Ring R] (M : PlusPair R)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (f : BasedMap (bgPoint (G R)) y)
    (hf : ∀ j : P R, f.induced (sourcePiOne M.piBG j.val) = 1) :
    letI := M.normal
    ∀ F₂ : BasedMap M.two.point y, threeCellObstruction M f hf F₂ = 0 ↔
      ∃ F : BasedMap M.point y, F.map.comp M.fromTwo = F₂.map := by
  letI := M.normal
  letI := M.bgCW
  letI := M.twoCW.cw
  letI := M.threeCW.cw
  intro F₂
  refine ⟨extendsOverThreeCells_of_obstruction_eq_zero M f hf F₂, ?_⟩
  rintro ⟨F, hF⟩
  apply M.threeBasis.basis.ext
  intro j
  rw [LinearMap.zero_apply]
  have he := Module.Basis.constr_basis
    (M' := (homotopyCoefficients M y f hf 0).asModule) M.threeBasis.basis ℤ
    (fun j => Additive.ofMul (threeCellObstructionValue M j F₂)) j
  apply he.trans
  change threeCellObstructionValue M j F₂ = 1
  apply (threeCellObstructionValue_eq_one_iff M j F₂).mpr
  let a := projectedSpheres M.two M.universalTwo M.spheres
  let j₀ := threeCellIndex M j
  let D := F.map.comp (cell (fun _ : P R => diskBoundary 3) a j₀)
  have hD : D.comp (diskBoundary 3) = F₂.map.comp (a j₀) := by
    ext z : 1
    calc
      _ = F.map (M.fromTwo (a j₀ z)) :=
        congrArg F.map (cell_boundary (fun _ : P R => diskBoundary 3) a j₀ z)
      _ = _ := DFunLike.congr_fun hF (a j₀ z)
  rw [← hD]
  letI : ContractibleSpace (Disk 3) := P202.SpheresDisks.disk_contractible 3
  exact ((id_nullhomotopic (Disk 3)).comp_right D).comp_left (diskBoundary 3)

end ThreeCellObstruction

section Prisms

open P202.Topology.CellularApproximation.Cylinder

/-- The two ends and the side of a disk prism. -/
def prismBoundary (n : ℕ) : Set (I × Disk n) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ ‖p.2.val‖ = 1}

private theorem prism_mem_boundary_iff (n : ℕ) (d : Disk (n + 1)) :
    prismHomeomorph n d ∈ prismBoundary n ↔ ‖d.val‖ = 1 := by
  let p := prismHomeomorph n d
  have hle : ‖d.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using d.property
  have hle' : ‖p.2.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  have hInt := prismHomeomorph_interior n d
  constructor
  · rintro (h | h | h)
    all_goals
      apply le_antisymm hle
      by_contra! hlt
      have hi := hInt.mp hlt
      first
      | have hn := hi.1; rw [h] at hn; exact (lt_irrefl 0) hn
      | have hn := hi.2.1; rw [h] at hn; exact (lt_irrefl 1) hn
      | exact (ne_of_lt hi.2.2) h
  · intro hd
    rcases interval_cases p.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (le_antisymm hle' (le_of_not_gt (fun hlt =>
        (ne_of_lt (hInt.mpr ⟨h.1, h.2, hlt⟩)) hd))))

/-- Parametrize a prism boundary by the sphere bounding the equivalent disk. -/
def prismSphere (n : ℕ) : C(Sphere (n + 1), prismBoundary n) where
  toFun z := ⟨prismHomeomorph n (boundaryInclusion (n + 1) z),
    (prism_mem_boundary_iff n _).mpr (by
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property)⟩
  continuous_toFun := ((prismHomeomorph n).continuous.comp (diskBoundary (n + 1)).continuous)
    |>.subtype_mk _

private theorem prismSphere_surjective (n : ℕ) : Function.Surjective (prismSphere n) := by
  intro p
  let d := (prismHomeomorph n).symm p.val
  have hd : ‖d.val‖ = 1 := (prism_mem_boundary_iff n d).mp (by
    simp [d])
  let z : Sphere (n + 1) :=
    ⟨d.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hd⟩
  exact ⟨z, Subtype.ext ((prismHomeomorph n).apply_symm_apply p.val)⟩

/-- A nullhomotopic boundary map of a disk prism extends with its exact
boundary values, including both disk ends. -/
theorem fillPrism {Y : Type v} [TopologicalSpace Y] (n : ℕ) (z₀ : Sphere (n + 1))
    (b : C(prismBoundary n, Y)) (h : (b.comp (prismSphere n)).Nullhomotopic) :
    ∃ F : C(I × Disk n, Y), ∀ p : prismBoundary n, F p.val = b p := by
  obtain ⟨g, hg⟩ := fillNullSphere z₀ _ h
  refine ⟨g.comp ⟨(prismHomeomorph n).symm, (prismHomeomorph n).symm.continuous⟩, ?_⟩
  intro p
  obtain ⟨z, rfl⟩ := prismSphere_surjective n p
  change g ((prismHomeomorph n).symm (prismHomeomorph n (diskBoundary (n + 1) z))) = _
  rw [(prismHomeomorph n).symm_apply_apply]
  exact hg z

private def prismBottomSide (n : ℕ) : Set (prismBoundary n) :=
  {p | p.val.1 = 0 ∨ ‖p.val.2.val‖ = 1}

private def prismTop (n : ℕ) : Set (prismBoundary n) :=
  {p | p.val.1 = 1}

private theorem prismBottomSide_closed (n : ℕ) : IsClosed (prismBottomSide n) :=
  (isClosed_eq (by fun_prop) continuous_const).union
    (isClosed_eq (by fun_prop) continuous_const)

private theorem prismTop_closed (n : ℕ) : IsClosed (prismTop n) :=
  isClosed_eq (by fun_prop) continuous_const

private theorem prismBoundary_cover (n : ℕ) : prismBottomSide n ∪ prismTop n = univ := by
  apply Set.eq_univ_of_forall
  intro p
  rcases p.property with hp | hp | hp
  · exact Or.inl (Or.inl hp)
  · exact Or.inr hp
  · exact Or.inl (Or.inr hp)

/-- Paste the values on the ends of the cylinder with the specified homotopy
on its side. The matching conditions are on the two actual corners. -/
def prismBoundaryMap {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (d₀ d₁ : C(Disk n, Y)) (b : C(I × Sphere n, Y))
    (h₀ : ∀ z, d₀ (boundaryInclusion n z) = b (0, z))
    (h₁ : ∀ z, d₁ (boundaryInclusion n z) = b (1, z)) : C(prismBoundary n, Y) :=
  closedPaste (prismBottomSide n) (prismTop n) (prismBoundary_cover n)
    ((boundaryPasting n 0 d₀ b h₀).comp
      ⟨fun p => ⟨p.val.val, p.property⟩, by fun_prop⟩)
    (d₁.comp ⟨fun p => p.val.val.2, by fun_prop⟩)
    (by
      intro p hs ht
      rcases hs with h | h
      · exact (zero_ne_one (h.symm.trans ht)).elim
      · let z : Sphere n :=
          ⟨p.val.2.val, by simpa only [Metric.mem_sphere, dist_zero_right] using h⟩
        have hd : boundaryInclusion n z = p.val.2 := Subtype.ext rfl
        have hb : boundaryPasting n 0 d₀ b h₀ ⟨p.val, Or.inr h⟩ = b (p.val.1, z) :=
          boundaryPasting_side n 0 d₀ b h₀ p.val.1 z
        change boundaryPasting n 0 d₀ b h₀ ⟨p.val, Or.inr h⟩ = d₁ p.val.2
        rw [hb]
        change p.val.1 = 1 at ht
        rw [ht, ← h₁, hd])
    (prismBottomSide_closed n) (prismTop_closed n)

/-- Exact disk homotopy once the sphere made from the two fillings and the
prescribed side homotopy is null. -/
theorem diskHomotopy_of_prismNull {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (z₀ : Sphere (n + 1)) (d₀ d₁ : C(Disk n, Y)) (b : C(I × Sphere n, Y))
    (h₀ : ∀ z, d₀ (boundaryInclusion n z) = b (0, z))
    (h₁ : ∀ z, d₁ (boundaryInclusion n z) = b (1, z))
    (h : ((prismBoundaryMap n d₀ d₁ b h₀ h₁).comp (prismSphere n)).Nullhomotopic) :
    ∃ H : d₀.Homotopy d₁, ∀ (t : I) (z : Sphere n), H (t, boundaryInclusion n z) = b (t, z) := by
  obtain ⟨F, hF⟩ := fillPrism n z₀ _ h
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }, ?_⟩
  · intro w
    let p : prismBoundary n := ⟨(0, w), Or.inl rfl⟩
    change F p.val = _
    rw [hF p]
    unfold prismBoundaryMap
    rw [closedPaste_left _ _ _ _ _ _ _ _ _ (show p ∈ prismBottomSide n from Or.inl rfl)]
    exact boundaryPasting_bottom n 0 d₀ b h₀ w
  · intro w
    let p : prismBoundary n := ⟨(1, w), Or.inr (Or.inl rfl)⟩
    change F p.val = _
    rw [hF p]
    unfold prismBoundaryMap
    rw [closedPaste_right _ _ _ _ _ _ _ _ _ (show p ∈ prismTop n from rfl)]
    rfl
  · intro t z
    have hz : ‖(boundaryInclusion n z).val‖ = 1 := by
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    let p : prismBoundary n := ⟨(t, boundaryInclusion n z), Or.inr (Or.inr hz)⟩
    change F p.val = _
    rw [hF p]
    unfold prismBoundaryMap
    rw [closedPaste_left _ _ _ _ _ _ _ _ _ (show p ∈ prismBottomSide n from Or.inr hz)]
    exact boundaryPasting_side n 0 d₀ b h₀ t z

/-- Include the bottom and side in the entire prism boundary. -/
def prismBottomSideInclusion (n : ℕ) : C(BottomSide n, prismBoundary n) :=
  ⟨fun p => ⟨p.val, p.property.elim Or.inl (fun h => Or.inr (Or.inr h))⟩,
    continuous_subtype_val.subtype_mk _⟩

private def prismTopInclusion (n : ℕ) : C(Disk n, prismBoundary n) :=
  ⟨fun x => ⟨(1, x), Or.inr (Or.inl rfl)⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

private def prismTopEdge (n : ℕ) : C(Sphere n, BottomSide n) :=
  ⟨fun z => ⟨(1, diskBoundary n z), Or.inr (by
    change ‖z.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property)⟩,
    (continuous_const.prodMk (diskBoundary n).continuous).subtype_mk _⟩

/-- Extend a homotopy prescribed on the bottom and side of the prism boundary. -/
private theorem extendPrismBoundaryHomotopy {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (g : C(prismBoundary n, Y)) (h : C(I × BottomSide n, Y))
    (h₀ : ∀ p, h (0, p) = g (prismBottomSideInclusion n p)) :
    ∃ K : C(I × prismBoundary n, Y),
      (∀ p, K (0, p) = g p) ∧
      ∀ t p, K (t, prismBottomSideInclusion n p) = h (t, p) := by
  let f := g.comp (prismTopInclusion n)
  let b : C(Sphere n × I, Y) :=
    h.comp (ContinuousMap.snd.prodMk ((prismTopEdge n).comp ContinuousMap.fst))
  have hb (z : Sphere n) : b (z, 0) = f (boundaryInclusion n z) := h₀ (prismTopEdge n z)
  obtain ⟨F, F₀, Fside⟩ :=
    P202.Topology.HomotopyExtension.diskHomotopyExtension n f b hb
  let A : Set (I × prismBoundary n) := Prod.snd ⁻¹' prismBottomSide n
  let B : Set (I × prismBoundary n) := Prod.snd ⁻¹' prismTop n
  let hA : C(A, Y) := h.comp ⟨fun p => (p.val.1, ⟨p.val.2.val, p.property⟩), by fun_prop⟩
  let hB : C(B, Y) := F.comp ⟨fun p => (p.val.2.val.2, p.val.1), by fun_prop⟩
  have hcover : A ∪ B = univ := by
    rw [← Set.preimage_union, prismBoundary_cover, Set.preimage_univ]
  have hglue (p : I × prismBoundary n) (hp : p ∈ A) (hq : p ∈ B) :
      hA ⟨p, hp⟩ = hB ⟨p, hq⟩ := by
    have ht : p.2.val.1 = 1 := hq
    have he : ‖p.2.val.2.val‖ = 1 := hp.resolve_left (fun ha => zero_ne_one (ha.symm.trans ht))
    let z : Sphere n :=
      ⟨p.2.val.2.val, by simpa only [Metric.mem_sphere, dist_zero_right] using he⟩
    have hz : boundaryInclusion n z = p.2.val.2 := rfl
    have hpt : prismTopEdge n z = (⟨p.2.val, hp⟩ : BottomSide n) :=
      Subtype.ext (Prod.ext ht.symm hz)
    change h (p.1, ⟨p.2.val, hp⟩) = F (p.2.val.2, p.1)
    rw [← hz, Fside]
    exact congrArg (fun q : BottomSide n => h (p.1, q)) hpt.symm
  have hAc : IsClosed A := (prismBottomSide_closed n).preimage continuous_snd
  have hBc : IsClosed B := (prismTop_closed n).preimage continuous_snd
  let K := closedPaste A B hcover hA hB hglue hAc hBc
  refine ⟨K, ?_, ?_⟩
  · intro p
    rcases (show (0, p) ∈ A ∨ (0, p) ∈ B by
      rw [← Set.mem_union, hcover]; trivial) with hp | hp
    · rw [show K (0, p) = hA ⟨(0, p), hp⟩ from
        closedPaste_left _ _ _ _ _ _ _ _ _ hp]
      exact h₀ ⟨p.val, hp⟩
    · rw [show K (0, p) = hB ⟨(0, p), hp⟩ from
        closedPaste_right _ _ _ _ _ _ _ _ _ hp]
      change F (p.val.2, 0) = g p
      rw [F₀]
      exact congrArg g (Subtype.ext (Prod.ext hp.symm rfl))
  · intro t p
    have hp : (t, prismBottomSideInclusion n p) ∈ A := p.property
    exact closedPaste_left _ _ _ _ _ _ _ _ _ hp

private def prismBottomSideContraction (n : ℕ) (p₀ : BottomSide n) :
    (ContinuousMap.id (BottomSide n)).HomotopyRel
      (ContinuousMap.const _ p₀) {p₀} := by
  let g : C(I × BottomSide n, Cylinder n) :=
    ⟨fun p =>
      (⟨AffineMap.lineMap (p.2.val.1 : ℝ) (p₀.val.1 : ℝ) (p.1 : ℝ),
        (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).lineMap_mem p.2.val.1.property p₀.val.1.property
          p.1.property⟩,
       ⟨AffineMap.lineMap p.2.val.2.val p₀.val.2.val (p.1 : ℝ),
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).lineMap_mem
          p.2.val.2.property p₀.val.2.property p.1.property⟩), by
      dsimp [AffineMap.lineMap_apply]
      fun_prop⟩
  have hR (p : BottomSide n) : cylinderRetract n p.val = p :=
    Subtype.ext (cylinderSqueeze_fixed n 1 p.val p.property)
  refine ⟨⟨(cylinderRetract n).comp g, ?_, ?_⟩, ?_⟩
  · intro p
    change cylinderRetract n (g (0, p)) = p
    rw [show g (0, p) = p.val by
      apply Prod.ext <;> apply Subtype.ext <;> simp [g], hR]
  · intro p
    change cylinderRetract n (g (1, p)) = p₀
    rw [show g (1, p) = p₀.val by
      apply Prod.ext <;> apply Subtype.ext <;> simp [g], hR]
  · intro t p hp
    simp only [mem_singleton_iff] at hp
    subst p
    change cylinderRetract n (g (t, p₀)) = p₀
    rw [show g (t, p₀) = p₀.val by
      apply Prod.ext <;> apply Subtype.ext <;> simp [g], hR]

/-- A choice of the new filling realizes any prism-boundary map, up to
homotopy fixed at its specified point on the bottom or side. -/
theorem realizePrismBoundary {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (d₀ : C(Disk n, Y)) (b : C(I × Sphere n, Y))
    (h₀ : ∀ z, d₀ (boundaryInclusion n z) = b (0, z))
    (p₀ : BottomSide n) (g : C(prismBoundary n, Y))
    (hpoint : g (prismBottomSideInclusion n p₀) = boundaryPasting n 0 d₀ b h₀ p₀) :
    ∃ (d₁ : C(Disk n, Y)) (h₁ : ∀ z, d₁ (boundaryInclusion n z) = b (1, z)),
      g.HomotopicRel (prismBoundaryMap n d₀ d₁ b h₀ h₁) {prismBottomSideInclusion n p₀} := by
  let f₀ := g.comp (prismBottomSideInclusion n)
  let f₁ := boundaryPasting n 0 d₀ b h₀
  let C := prismBottomSideContraction n p₀
  let K₀ : f₀.HomotopyRel (ContinuousMap.const _ (f₀ p₀)) {p₀} :=
    (C.compContinuousMap f₀).cast rfl rfl
  let K₁ : f₁.HomotopyRel (ContinuousMap.const _ (f₁ p₀)) {p₀} :=
    (C.compContinuousMap f₁).cast rfl rfl
  let K := (K₀.cast rfl (congrArg (ContinuousMap.const _) hpoint)).trans K₁.symm
  obtain ⟨L, L₀, Lside⟩ := extendPrismBoundaryHomotopy n g K.toHomotopy.toContinuousMap
    K.apply_zero
  let d₁ := L.comp ((ContinuousMap.const _ 1).prodMk (prismTopInclusion n))
  have h₁ (z : Sphere n) : d₁ (boundaryInclusion n z) = b (1, z) := by
    change L (1, prismBottomSideInclusion n (prismTopEdge n z)) = _
    exact (Lside 1 (prismTopEdge n z)).trans ((K.apply_one _).trans
      (boundaryPasting_side n 0 d₀ b h₀ 1 z))
  have L₁ (p : prismBoundary n) : L (1, p) = prismBoundaryMap n d₀ d₁ b h₀ h₁ p := by
    unfold prismBoundaryMap
    rcases (show p ∈ prismBottomSide n ∨ p ∈ prismTop n by
      rw [← Set.mem_union, prismBoundary_cover]; trivial) with hp | hp
    · rw [closedPaste_left _ _ _ _ _ _ _ _ _ hp]
      let a : BottomSide n := ⟨p.val, hp⟩
      exact (Lside 1 a).trans (K.apply_one a)
    · rw [closedPaste_right _ _ _ _ _ _ _ _ _ hp]
      change L (1, p) = d₁ p.val.2
      have ht : p.val.1 = 1 := hp
      exact congrArg (fun r : prismBoundary n => L (1, r))
        (Subtype.ext (Prod.ext ht rfl))
  refine ⟨d₁, h₁, ⟨⟨⟨L, L₀, L₁⟩, ?_⟩⟩⟩
  intro t p hp
  simp only [mem_singleton_iff] at hp
  subst p
  change L (t, prismBottomSideInclusion n p₀) = _
  rw [Lside]
  exact K.eq_fst t (mem_singleton p₀)

open P202.Topology.DiskBoundaryFilling P202.Topology

open private moveSpherePoint moveSpherePoint_apply from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SphereHurewicz

private def prismBoundaryHomeomorph (n : ℕ) : Sphere (n + 1) ≃ₜ prismBoundary n := by
  have hinj : Function.Injective (prismSphere n) := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : Disk (n + 1) => z.val)
      ((P202.Topology.CellularApproximation.Cylinder.prismHomeomorph n).injective
        (congrArg Subtype.val hxy))
  let e := Equiv.ofBijective (prismSphere n) ⟨hinj, prismSphere_surjective n⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (prismSphere n).continuous

private def prismBoundaryHomeomorphAt (n : ℕ) (p : prismBoundary (n + 1)) :
    Sphere (n + 2) ≃ₜ prismBoundary (n + 1) :=
  let e := prismBoundaryHomeomorph (n + 1)
  (moveSpherePoint (cubeSpherePresentation n).pole (e.symm p)).trans e

private theorem prismBoundaryHomeomorphAt_pole (n : ℕ) (p : prismBoundary (n + 1)) :
    prismBoundaryHomeomorphAt n p (cubeSpherePresentation n).pole = p := by
  change prismBoundaryHomeomorph (n + 1)
    (moveSpherePoint (cubeSpherePresentation n).pole _ (cubeSpherePresentation n).pole) = p
  rw [moveSpherePoint_apply, Homeomorph.apply_symm_apply]

/-- The cube parametrization of a prism-boundary map based at the prescribed
point of the boundary. -/
def prismBoundaryCube {Y : Type v} [TopologicalSpace Y] {y : Y}
    (n : ℕ) (p : prismBoundary (n + 1)) (b : BasedMap p y) : CubeMap (n + 1) y := by
  let e := prismBoundaryHomeomorphAt n p
  let q := cubeSpherePresentation n
  refine ⟨(b.map.comp ⟨e, e.continuous⟩).comp q.map, ?_⟩
  intro z hz
  change b.map (e (q.map z)) = y
  rw [q.boundary z hz, prismBoundaryHomeomorphAt_pole]
  exact b.point

private theorem nullhomotopic_comp_homeomorph_iff {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {Y : Type v} [TopologicalSpace Y]
    (f : C(B, Y)) (e : A ≃ₜ B) :
    (f.comp ⟨e, e.continuous⟩).Nullhomotopic ↔ f.Nullhomotopic := by
  refine ⟨fun h => ?_, fun h => h.comp_left ⟨e, e.continuous⟩⟩
  have h' := h.comp_left (⟨e.symm, e.symm.continuous⟩ : C(B, A))
  have he : (f.comp ⟨e, e.continuous⟩).comp ⟨e.symm, e.symm.continuous⟩ = f := by
    ext z : 1
    exact congrArg f (e.apply_symm_apply z)
  exact he ▸ h'

/-- The based prism class vanishes exactly when its sphere is nullhomotopic. -/
theorem prismBoundaryCube_class_eq_one_iff {Y : Type v} [TopologicalSpace Y] {y : Y}
    (n : ℕ) (p : prismBoundary (n + 1)) (b : BasedMap p y) :
    cubeClass (prismBoundaryCube n p b) = 1 ↔
      (b.map.comp (prismSphere (n + 1))).Nullhomotopic := by
  let q := cubeSpherePresentation n
  have hSphere (f : C(Sphere (n + 2), Y)) {y : Y} (hy : f q.pole = y) :
      cubeClass (⟨f.comp q.map, fun z hz => (congrArg f (q.boundary z hz)).trans hy⟩ :
        CubeMap (n + 1) y) = 1 ↔ f.Nullhomotopic := by
    subst y
    exact sphereCube_class_eq_one_iff n f
  let e := prismBoundaryHomeomorphAt n p
  let f := b.map.comp (⟨e, e.continuous⟩ : C(Sphere (n + 2), _))
  have h : f q.pole = y := (congrArg b.map (prismBoundaryHomeomorphAt_pole n p)).trans b.point
  exact (hSphere f h).trans ((nullhomotopic_comp_homeomorph_iff b.map e).trans
    (nullhomotopic_comp_homeomorph_iff b.map (prismBoundaryHomeomorph (n + 1))).symm)

/-- Every higher class has a representative on the actual prism boundary
with its value prescribed at the marked point. -/
theorem exists_prismBoundaryRepresentative {Y : Type v} [TopologicalSpace Y] {y : Y}
    (n : ℕ) (p : prismBoundary (n + 1)) (a : HigherPi (n + 1) Y y) :
    ∃ g : BasedMap p y, cubeClass (prismBoundaryCube n p g) = a := by
  obtain ⟨b, rfl⟩ := cubeClass_surjective a
  let q := cubeSpherePresentation n
  let e := prismBoundaryHomeomorphAt n p
  let π : C(UnitCube (n + 1), prismBoundary (n + 1)) :=
    (⟨e, e.continuous⟩ : C(Sphere (n + 2), _)).comp q.map
  have hπ : Topology.IsQuotientMap π :=
    Topology.IsQuotientMap.of_surjective_continuous (e.surjective.comp q.surjective) π.continuous
  have hb : Function.FactorsThrough b.val π := by
    intro z w h
    rcases q.fibers z w (e.injective h) with hw | ⟨hz, hw⟩
    · exact congrArg b hw
    · exact (GenLoop.boundary b z hz).trans (GenLoop.boundary b w hw).symm
  let g := hπ.lift b.val hb
  have h (z : UnitCube (n + 1)) : g (π z) = b z :=
    DFunLike.congr_fun (hπ.lift_comp b.val hb) z
  let z₀ : UnitCube (n + 1) := fun _ => 0
  have hz₀ : z₀ ∈ CubeBoundary (n + 1) := ⟨0, Or.inl rfl⟩
  have hp : π z₀ = p := (congrArg e (q.boundary _ hz₀)).trans (prismBoundaryHomeomorphAt_pole n p)
  refine ⟨⟨g, (congrArg g hp).symm.trans ((h z₀).trans (GenLoop.boundary b z₀ hz₀))⟩, ?_⟩
  apply congrArg cubeClass
  exact GenLoop.ext _ _ h

/-- A homotopy fixed at the prism's marked point preserves its based class. -/
theorem prismBoundaryCubeClass_congr {Y : Type v} [TopologicalSpace Y] {y : Y}
    (n : ℕ) (p : prismBoundary (n + 1)) (b c : BasedMap p y)
    (h : b.map.HomotopicRel c.map {p}) :
    cubeClass (prismBoundaryCube n p b) = cubeClass (prismBoundaryCube n p c) := by
  obtain ⟨H⟩ := h
  let q := cubeSpherePresentation n
  let e := prismBoundaryHomeomorphAt n p
  let π : C(UnitCube (n + 1), prismBoundary (n + 1)) :=
    (⟨e, e.continuous⟩ : C(Sphere (n + 2), _)).comp q.map
  apply (higherClassEquality _ _ _ _ _).mpr
  refine ⟨⟨H.toHomotopy.compContinuousMap π, ?_⟩⟩
  intro t z hz
  have hp : π z = p := (congrArg e (q.boundary _ hz)).trans (prismBoundaryHomeomorphAt_pole _ _)
  exact H.eq_fst t (show π z ∈ ({p} : Set (prismBoundary (n + 1))) from hp)

/-- Keeping the bottom filling and the side fixed, choose a new filling
whose prism boundary represents any prescribed higher class. -/
theorem realizePrismClass {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (d₀ : C(Disk (n + 1), Y)) (b : C(I × Sphere (n + 1), Y))
    (h₀ : ∀ z, d₀ (boundaryInclusion (n + 1) z) = b (0, z))
    (p₀ : BottomSide (n + 1))
    (a : HigherPi (n + 1) Y (boundaryPasting (n + 1) 0 d₀ b h₀ p₀)) :
    ∃ (d₁ : C(Disk (n + 1), Y))
      (h₁ : ∀ z, d₁ (boundaryInclusion (n + 1) z) = b (1, z))
      (hpoint : prismBoundaryMap (n + 1) d₀ d₁ b h₀ h₁ (prismBottomSideInclusion (n + 1) p₀) =
        boundaryPasting (n + 1) 0 d₀ b h₀ p₀),
      cubeClass (prismBoundaryCube n (prismBottomSideInclusion (n + 1) p₀)
        ⟨prismBoundaryMap (n + 1) d₀ d₁ b h₀ h₁, hpoint⟩) = a := by
  let p := prismBottomSideInclusion (n + 1) p₀
  obtain ⟨g, hg⟩ := exists_prismBoundaryRepresentative n p a
  obtain ⟨d₁, h₁, H⟩ := realizePrismBoundary (n + 1) d₀ b h₀ p₀ g.map g.point
  have hp : prismBoundaryMap (n + 1) d₀ d₁ b h₀ h₁ p = boundaryPasting (n + 1) 0 d₀ b h₀ p₀ :=
    (H.some.fst_eq_snd (mem_singleton p)).symm.trans g.point
  exact ⟨d₁, h₁, hp, (prismBoundaryCubeClass_congr n p g ⟨_, hp⟩ H).symm.trans hg⟩

end Prisms

section Homotopies

variable {X : Type u} [TopologicalSpace X] {J : Type u} {Y : Type v} [TopologicalSpace Y]

/-- Paste compatible disk homotopies into a homotopy on a cell adjunction. -/
def pasteAttachmentHomotopy {n : ℕ} (a : J → C(Sphere n, X))
    (F₀ F₁ : C(Attached (fun _ : J => n) a, Y))
    (K : (F₀.comp (inclusion (fun _ : J => n) a)).Homotopy
      (F₁.comp (inclusion (fun _ : J => n) a)))
    (H : ∀ j, (F₀.comp (cell (fun _ : J => diskBoundary n) a j)).Homotopy
      (F₁.comp (cell (fun _ : J => diskBoundary n) a j)))
    (h : ∀ t j z, K (t, a j z) = H j (t, diskBoundary n z)) :
    F₀.Homotopy F₁ where
  toContinuousMap :=
    descendFamily (fun _ => diskBoundary n) a K.toContinuousMap
      (fun j => (H j).toContinuousMap) h
  map_zero_left x := by
    refine Quot.inductionOn x ?_
    rintro (x | ⟨j, z⟩)
    · exact K.apply_zero x
    · exact (H j).apply_zero z
  map_one_left x := by
    refine Quot.inductionOn x ?_
    rintro (x | ⟨j, z⟩)
    · exact K.apply_one x
    · exact (H j).apply_one z

/-- A compatible family of disk homotopies on the two- and three-cells gives
an actual homotopy, relative to the whole original classifying space. -/
theorem homotopy_of_cellHomotopies {R : Type u} [Ring R] (M : PlusPair R)
    (F₀ F₁ : C(M.space, Y)) (hF : F₀.comp M.incl = F₁.comp M.incl) :
    letI := M.normal
    let a₂ := M.two.attaching
    let a₃ := projectedSpheres M.two M.universalTwo M.spheres
    let c₂ := fun j => cell (fun _ : P R => diskBoundary 2) a₂ j
    let c₃ := fun j => cell (fun _ : P R => diskBoundary 3) a₃ j
    ∀ (H₂ : ∀ j, (F₀.comp (M.fromTwo.comp (c₂ j))).Homotopy
          (F₁.comp (M.fromTwo.comp (c₂ j))))
      (H₃ : ∀ j, (F₀.comp (c₃ j)).Homotopy (F₁.comp (c₃ j))),
      let F₀₂ := F₀.comp M.fromTwo
      let F₁₂ := F₁.comp M.fromTwo
      let K := (ContinuousMap.Homotopy.refl (F₀.comp M.incl)).cast rfl hF
      ∀ h₂ : ∀ t j z, K (t, a₂ j z) = H₂ j (t, diskBoundary 2 z),
        (∀ t j z, pasteAttachmentHomotopy a₂ F₀₂ F₁₂ K H₂ h₂ (t, a₃ j z) =
          H₃ j (t, diskBoundary 3 z)) →
        F₀.HomotopicRel F₁ (range M.incl) := by
  letI := M.normal
  intro a₂ a₃ c₂ c₃ H₂ H₃ F₀₂ F₁₂ K h₂ h₃
  refine ⟨⟨pasteAttachmentHomotopy a₃ F₀ F₁
    (pasteAttachmentHomotopy a₂ F₀₂ F₁₂ K H₂ h₂) H₃ h₃, ?_⟩⟩
  rintro t _ ⟨x, rfl⟩
  rfl

end Homotopies

/-! Changing the base of the two adjunctions preserves the identity
differential on the new relative cells. When the base map kills the elementary
loops, the pushed-out pair therefore gives a relative deformation retraction. -/
open _root_.Topology

section ChangeBase

variable {X Y : TopCat.{u}} {J : Type u} {n : ℕ}

/-- The map of attachments that is the given map on the base and the identity
on each copy of the reference disk. -/
private def mapAttachment (a : J → C(Sphere n, X)) (f : C(X,Y)) :
    C(Attached (fun _ => n) a, Attached (fun _ => n) (fun j => f.comp (a j))) :=
  descend (fun _ => diskBoundary n) a
    ((inclusion (fun _ => n) (fun j => f.comp (a j))).comp f)
    (cell (fun _ => diskBoundary n) (fun j => f.comp (a j))) (by
      intro j z
      exact (cell_boundary (fun _ => diskBoundary n) (fun j => f.comp (a j)) j z).symm)

open private attachmentMapsToSkeleton
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

private theorem attachment_mapsTo_base_skeleton [CWStructure X] {a : J → C(Sphere n, X)}
    (W : AttachmentCW n a) :
    ∀ j, MapsTo (a j) univ (skeletonLT X n) := by
  letI := W.cw
  intro j z _
  let c := (W.labels n).symm (.inr ⟨j, rfl⟩)
  have hchar := W.new_chart c j ((W.labels n).apply_symm_apply _)
  have hz := W.cw.boundary_lands n c (x := z) (mem_univ z)
  change W.cw.characteristic n c (diskBoundary n z) ∈ _ at hz
  rw [hchar, cell_boundary (fun _ => diskBoundary n) a j z] at hz
  simp only [skeletonLT, mem_iUnion, exists_prop] at hz ⊢
  obtain ⟨m, hm, d, hd⟩ := hz
  cases hlabel : W.labels m d with
  | inl d' =>
    refine ⟨m, hm, d', ?_⟩
    obtain ⟨w, hw⟩ := hd
    change W.cw.characteristic m d (interiorInclusion m w) = _ at hw
    rw [W.old_chart m d d' hlabel] at hw
    exact ⟨w, W.oldEmbedding.injective hw⟩
  | inr j' => exact (Nat.ne_of_lt hm j'.property.symm).elim

private theorem mapAttachment_mapsTo_skeleton [CWStructure X] [CWStructure Y]
    {a : J → C(Sphere n, X)} (f : C(X, Y)) (W : AttachmentCW n a)
    (W' : AttachmentCW n (fun j => f.comp (a j)))
    (hf : ∀ m, MapsTo f (skeletonLT X m) (skeletonLT Y m)) :
    letI := W.cw
    letI := W'.cw
    ∀ m, MapsTo (mapAttachment a f) (skeletonLT (Attached (fun _ => n) a) m)
      (skeletonLT (Attached (fun _ => n) (fun j => f.comp (a j))) m) := by
  letI := W.cw
  letI := W'.cw
  intro m x hx
  obtain ⟨k, hk, c, w, rfl⟩ : ∃ k, k < m ∧ ∃ c : W.cw.Cell k,
      ∃ w : OpenDisk k, interiorMap _ k c w = x := by
    simpa only [skeletonLT, openCell, mem_iUnion, exists_prop, mem_range] using hx
  cases hl : W.labels k c with
  | inl d =>
    change mapAttachment a f (W.cw.characteristic k c (interiorInclusion k w)) ∈ _
    rw [W.old_chart k c d hl]
    apply attachmentMapsToSkeleton W' m
    apply hf
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr ⟨d, w, rfl⟩⟩⟩
  | inr d =>
    obtain ⟨j, hd⟩ := d
    subst k
    let c' := (W'.labels n).symm (.inr ⟨j, rfl⟩)
    have hc' := W'.new_chart c' j ((W'.labels n).apply_symm_apply _)
    change mapAttachment a f (W.cw.characteristic n c (interiorInclusion n w)) ∈ _
    rw [W.new_chart c j hl]
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr
      ⟨c', w, DFunLike.congr_fun hc' (interiorInclusion n w)⟩⟩⟩

end ChangeBase

section PlusPushout

variable {R : Type u} [Ring R] (M : PlusPair R)
variable {Y : TopCat.{u}} (f : C(BG (G R),Y))

private abbrev firstPushedAttaching : P R → C(Sphere 2,Y) :=
  letI := M.normal
  fun j => f.comp (M.two.attaching j)

private abbrev firstPushout : TopCat.{u} :=
  TopCat.of (Attached (fun _ : P R => 2) (firstPushedAttaching M f))

private abbrev intoFirstPushout : C(Y, firstPushout M f) :=
  inclusion _ (firstPushedAttaching M f)

private abbrev intermediateToPushout : C(M.intermediate,firstPushout M f) :=
  letI := M.normal
  mapAttachment M.two.attaching f

private abbrev finalPushedAttaching : P R → C(Sphere 3,firstPushout M f) :=
  letI := M.normal
  fun j => (intermediateToPushout M f).comp (projectedSpheres M.two M.universalTwo M.spheres j)

private abbrev plusPushout : TopCat.{u} :=
  TopCat.of (Attached (fun _ : P R => 3) (finalPushedAttaching M f))

private abbrev intoFinalPushout : C(firstPushout M f,plusPushout M f) :=
  inclusion _ (finalPushedAttaching M f)

private abbrev intoPushout : C(Y,plusPushout M f) :=
  (intoFinalPushout M f).comp (intoFirstPushout M f)

private abbrev plusToPushout : C(M.space,plusPushout M f) :=
  letI := M.normal
  mapAttachment (projectedSpheres M.two M.universalTwo M.spheres) (intermediateToPushout M f)

private theorem plusPushout_square :
    (plusToPushout M f).comp M.incl = (intoPushout M f).comp f := rfl

/-- Pasting the map from the new base and the map on the plus space in the
actual two adjunctions computes the ordinary pushout. -/
private theorem plusPushout_paste {Z : Type v} [TopologicalSpace Z]
    (g : C(Y,Z)) (h : C(M.space,Z)) (hh : h.comp M.incl = g.comp f) :
    ∃ F : C(plusPushout M f,Z), F.comp (intoPushout M f) = g ∧
      F.comp (plusToPushout M f) = h := by
  letI := M.normal
  let a₂ := M.two.attaching
  let a₃ := projectedSpheres M.two M.universalTwo M.spheres
  let a₂' := firstPushedAttaching M f
  let a₃' := finalPushedAttaching M f
  let h₂ := h.comp M.fromTwo
  let H₂ : C(firstPushout M f,Z) :=
    descend (fun _ => diskBoundary 2) a₂' g
      (fun j => h₂.comp (cell (fun _ => diskBoundary 2) a₂ j)) (by
        intro j z
        change g (f (a₂ j z)) = h₂ (cell (fun _ => diskBoundary 2) a₂ j (diskBoundary 2 z))
        rw [cell_boundary]
        exact (DFunLike.congr_fun hh (a₂ j z)).symm)
  have hmid : H₂.comp (intermediateToPushout M f) = h₂ := by
    apply ContinuousMap.ext
    refine fun z => Quot.inductionOn z ?_
    rintro (x | ⟨j, w⟩)
    · exact (DFunLike.congr_fun hh x).symm
    · rfl
  let H₃ : C(plusPushout M f,Z) :=
    descend (fun _ => diskBoundary 3) a₃' H₂
      (fun j => h.comp (cell (fun _ => diskBoundary 3) a₃ j)) (by
        intro j z
        change H₂ (intermediateToPushout M f (a₃ j z)) =
          h (cell (fun _ => diskBoundary 3) a₃ j (diskBoundary 3 z))
        rw [cell_boundary]
        exact DFunLike.congr_fun hmid (a₃ j z))
  refine ⟨H₃, rfl, ?_⟩
  apply ContinuousMap.ext
  refine fun z => Quot.inductionOn z ?_
  rintro (x | ⟨j, w⟩)
  · exact DFunLike.congr_fun hmid x
  · rfl

variable [CWStructure Y]
variable (hf : letI := M.bgCW; ∀ m, MapsTo f (skeletonLT (BG (G R)) m) (skeletonLT Y m))

private def firstPushoutCW : AttachmentCW 2 (firstPushedAttaching M f) := by
  letI := M.normal
  letI := M.bgCW
  apply cwOfAttached
  intro j z
  rintro ⟨w, rfl⟩
  exact hf 2 (attachment_mapsTo_base_skeleton M.twoCW j (mem_univ w))

private def finalPushoutCW :
    letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
    AttachmentCW 3 (finalPushedAttaching M f) := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  apply cwOfAttached
  intro j z
  rintro ⟨w, rfl⟩
  exact mapAttachment_mapsTo_skeleton f M.twoCW (firstPushoutCW M f hf) hf 3
    (attachment_mapsTo_base_skeleton M.threeCW j (mem_univ w))

@[instance_reducible] private def pushoutCW : CWStructure (plusPushout M f) := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  exact (finalPushoutCW M f hf).cw

private def pushedOriginal : letI := pushoutCW M f hf; Subcomplex (plusPushout M f) := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  exact attachedSubcomplex (finalPushoutCW M f hf) (firstPushoutCW M f hf).old

private theorem pushedOriginal_carrier :
    letI := pushoutCW M f hf
    (pushedOriginal M f hf).carrier = range (intoPushout M f) := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  change (attachedSubcomplex _ _).carrier = _
  rw [attachedSubcomplex_carrier, (firstPushoutCW M f hf).old_carrier]
  exact (range_comp (⇑(intoFinalPushout M f)) (⇑(intoFirstPushout M f))).symm

private theorem plusToPushout_mapsTo_skeleton :
    letI := M.bgCW
    letI : CWStructure M.intermediate := M.twoCW.cw
    letI : CWStructure M.space := M.threeCW.cw
    letI := pushoutCW M f hf
    ∀ m, MapsTo (plusToPushout M f) (skeletonLT M.space m) (skeletonLT (plusPushout M f) m) := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  exact mapAttachment_mapsTo_skeleton (intermediateToPushout M f) M.threeCW
    (finalPushoutCW M f hf)
    (mapAttachment_mapsTo_skeleton f M.twoCW (firstPushoutCW M f hf) hf)


open private attached_pathConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

omit [CWStructure Y] in
private theorem firstPushout_pathConnected [PathConnectedSpace Y] :
    PathConnectedSpace (firstPushout M f) :=
  attached_pathConnected _ (firstPushedAttaching M f)
    (fun _ => EdgePresentationSpec.twoDiskBoundaryPoint 0)

omit [CWStructure Y] in
private theorem plusPushout_pathConnected [PathConnectedSpace Y] :
    PathConnectedSpace (plusPushout M f) := by
  letI := firstPushout_pathConnected M f
  exact attached_pathConnected _ (finalPushedAttaching M f)
    (fun _ => SphereHurewiczSpec.sphereBasepoint.{u}.down)

omit [CWStructure Y] in
private theorem firstPushout_piOne [PathConnectedSpace Y]
    (hk : ∀ j : P R, (PointedMap.mk f rfl).induced (sourcePiOne M.piBG j.val) = 1) :
    Function.Bijective
      (PointedMap.mk (intoFirstPushout M f) (x := f (bgPoint (G R))) rfl).induced := by
  letI := M.normal
  let y := f (bgPoint (G R))
  let p : P R → Path y y := fun j => (M.two.loops j).map f.continuous
  have hp (j : P R) : loopClass (p j) = 1 := by
    have h := hk j
    rw [← M.two.loopClass_eq j] at h
    exact (P202.Topology.inducedFormula _ _ _ _ (PointedMap.mk f rfl) _).symm.trans h
  obtain ⟨a, ha, e, he⟩ := Topology.attachedBasedLoopFamily y p
  have ha' : a = firstPushedAttaching M f := by
    funext j
    ext w
    obtain ⟨t, rfl⟩ := twoDiskBoundaryPoint_surjective w
    exact (ha j t).trans (congrArg f (M.two.attaching_eq j t).symm)
  subst a
  let N := Subgroup.normalClosure (range fun j => loopClass (p j))
  have hN : N = ⊥ := by
    apply le_antisymm _ bot_le
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact Subgroup.mem_bot.mpr (hp j)
  have hq : Function.Bijective (QuotientGroup.mk' N) := by
    refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_, QuotientGroup.mk'_surjective _⟩
    exact (QuotientGroup.ker_mk' N).trans hN
  have hfun : ⇑(PointedMap.mk (intoFirstPushout M f) (x := y) rfl).induced =
      e ∘ QuotientGroup.mk' N := funext fun g => (he g).symm
  exact hfun ▸ e.bijective.comp hq

omit [CWStructure Y] in
private theorem intoPushout_piOne [PathConnectedSpace Y]
    (hk : ∀ j : P R, (PointedMap.mk f rfl).induced (sourcePiOne M.piBG j.val) = 1) :
    Function.Bijective
      (PointedMap.mk (intoPushout M f) (x := f (bgPoint (G R))) rfl).induced := by
  letI := firstPushout_pathConnected M f
  let i : BasedMap (f (bgPoint (G R))) (intoFirstPushout M f (f (bgPoint (G R)))) :=
    ⟨intoFirstPushout M f, rfl⟩
  let j : BasedMap (intoFirstPushout M f (f (bgPoint (G R))))
      (intoPushout M f (f (bgPoint (G R)))) := ⟨intoFinalPushout M f, rfl⟩
  obtain ⟨e, he⟩ := Topology.attachedHigherCellFamily (fun _ : P R => 3)
    (fun _ => le_rfl) (finalPushedAttaching M f) _ 
  have hfun : ⇑j.induced = ⇑e := funext fun g => (he g).symm
  change Function.Bijective (j.comp i).induced
  rw [P202.Topology.induced_comp]
  exact (hfun ▸ e.bijective).comp (firstPushout_piOne M f hk)

end PlusPushout

section NewCells

variable {X : TopCat.{u}} [CWStructure X] {J : Type u} {n : ℕ}
variable {a : J → C(Sphere n, X)} (c : AttachmentCW n a)

private def newCellLabels :
    letI := c.cw
    J ≃ {d : Cell (Attached (fun _ => n) a) n // d ∉ c.old.cells n} := by
  letI := c.cw
  let f (j : J) : {d : Cell (Attached (fun _ => n) a) n // d ∉ c.old.cells n} :=
    ⟨(c.labels n).symm (.inr ⟨j, rfl⟩), by
      rintro h
      obtain ⟨d, hd⟩ := (c.old_label n _).mp h
      rw [Equiv.apply_symm_apply] at hd
      cases hd⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j j' hj
    have h := congrArg (fun d => c.labels n d.val) hj
    change c.labels n ((c.labels n).symm (.inr ⟨j, rfl⟩)) =
      c.labels n ((c.labels n).symm (.inr ⟨j', rfl⟩)) at h
    simpa only [Equiv.apply_symm_apply, Sum.inr.injEq, Subtype.mk.injEq] using h
  · intro d
    cases hd : c.labels n d.val with
    | inl b => exact (d.property ((c.old_label n d.val).mpr ⟨b, hd⟩)).elim
    | inr j =>
      refine ⟨j.val, Subtype.ext ?_⟩
      exact (c.labels n).symm_apply_eq.mpr hd.symm

private theorem newCellLabels_apply (j : J) :
    c.labels n (newCellLabels c j).val = .inr ⟨j, rfl⟩ :=
  (c.labels n).apply_symm_apply _

private theorem attachmentOld_of_ne {m : ℕ} (hm : m ≠ n) (e : c.cw.Cell m) :
    letI := c.cw
    e ∈ c.old.cells m := by
  letI := c.cw
  cases he : c.labels m e with
  | inl d => exact (c.old_label m e).mpr ⟨d, he⟩
  | inr j => exact (hm j.property.symm).elim

end NewCells

section PushoutCells

open private attachedRelativeLabels_symm_inl attachedRelativeLabels_symm_inr
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

variable {R : Type u} [Ring R] (M : PlusPair R)
variable {Y : TopCat.{u}} [CWStructure Y] (f : C(BG (G R),Y))
variable (hf : letI := M.bgCW; ∀ m, MapsTo f (skeletonLT (BG (G R)) m) (skeletonLT Y m))

private def pushedTwoCells :
    letI := pushoutCW M f hf
    P R ≃ {c : Cell (plusPushout M f) 2 // c ∉ (pushedOriginal M f hf).cells 2} := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  letI : IsEmpty {j : P R // 3 = 2} := ⟨fun j => by omega⟩
  exact (newCellLabels (firstPushoutCW M f hf)).trans
    ((Equiv.sumEmpty _ _).symm.trans
      (attachedRelativeLabels (finalPushoutCW M f hf) (firstPushoutCW M f hf).old 2).symm)

private def pushedThreeCells :
    letI := pushoutCW M f hf
    P R ≃ {c : Cell (plusPushout M f) 3 // c ∉ (pushedOriginal M f hf).cells 3} := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  let c₂ := firstPushoutCW M f hf
  letI : IsEmpty {d : Cell (firstPushout M f) 3 // d ∉ c₂.old.cells 3} :=
    ⟨fun d => d.property (attachmentOld_of_ne c₂ (by decide) d.val)⟩
  exact (Equiv.subtypeUnivEquiv (fun _ : P R => (rfl : 3 = 3))).symm.trans
    ((Equiv.emptySum _ _).symm.trans (attachedRelativeLabels (finalPushoutCW M f hf) c₂.old 3).symm)

private theorem pushedOnlyTwoThree (m : ℕ) (h₂ : m ≠ 2) (h₃ : m ≠ 3) :
    letI := pushoutCW M f hf
    ∀ c : Cell (plusPushout M f) m, c ∈ (pushedOriginal M f hf).cells m := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  intro c
  by_contra hc
  cases (attachedRelativeLabels (finalPushoutCW M f hf) (firstPushoutCW M f hf).old m ⟨c,hc⟩) with
  | inl d => exact d.property (attachmentOld_of_ne (firstPushoutCW M f hf) h₂ d.val)
  | inr d => exact h₃ d.property.symm

set_option maxHeartbeats 1000000 in
private theorem pushedTwo_chart (j : P R) :
    letI := pushoutCW M f hf
    characteristic (plusPushout M f) 2 (pushedTwoCells M f hf j).val =
      (intoFinalPushout M f).comp (cell (fun _ => diskBoundary 2) (firstPushedAttaching M f) j) := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  let c₂ := firstPushoutCW M f hf
  let c₃ := finalPushoutCW M f hf
  let d := newCellLabels c₂ j
  have hd : c₃.labels 2 (pushedTwoCells M f hf j).val = .inl d.val :=
    attachedRelativeLabels_symm_inl c₃ c₂.old 2 d
  exact (c₃.old_chart _ _ _ hd).trans (congrArg (intoFinalPushout M f).comp
    (c₂.new_chart _ _ (newCellLabels_apply c₂ j)))

private theorem pushedThree_chart (j : P R) :
    letI := pushoutCW M f hf
    characteristic (plusPushout M f) 3 (pushedThreeCells M f hf j).val =
      cell (fun _ => diskBoundary 3) (finalPushedAttaching M f) j := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  let c₃ := finalPushoutCW M f hf
  exact c₃.new_chart _ _ (attachedRelativeLabels_symm_inr c₃ (firstPushoutCW M f hf).old 3 ⟨j,rfl⟩)

private def pushoutBaseHomeomorph :
    letI := pushoutCW M f hf
    Y ≃ₜ pushedOriginal M f hf := by
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI := pushoutCW M f hf
  let e := ((finalPushoutCW M f hf).oldEmbedding.comp (firstPushoutCW M f hf).oldEmbedding).isEmbedding
  exact e.toHomeomorph.trans (Homeomorph.setCongr (pushedOriginal_carrier M f hf).symm)

private theorem pushoutBaseHomeomorph_val (y : Y) :
    letI := pushoutCW M f hf
    (pushoutBaseHomeomorph M f hf y).val = intoPushout M f y := rfl

end PushoutCells

open HomologicalComplex P202Specs.CellularChains P202Specs.RelativeSingularChains
open P202Specs.SingularChains P202Specs.ChainLES RelativeObstructionStageSpec P202.Topology
section MapsOfLayers

variable {X Y E F : TopCat.{u}} [CWStructure X] [CWStructure Y]
variable (p : C(E, X)) (q : C(F, Y)) (A : Subcomplex X) (B : Subcomplex Y)
variable (L : C(E, F))
variable (h : ∀ m, MapsTo L (p ⁻¹' stageSet A m) (q ⁻¹' stageSet B m))

private def mapStageLayer (m : ℕ) : stageLayerPair p A m ⟶ stageLayerPair q B m :=
  ⟨TopCat.ofHom ⟨fun x => ⟨L x.val, h (m+1) x.property⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ hx => h m hx⟩

private theorem mapStageLayer_disk (m : ℕ) (c : Cell X m) (d : Cell Y m)
    (K : C(Disk m, E)) (hK : p.comp K = characteristic X m c)
    (hK' : q.comp (L.comp K) = characteristic Y m d) :
    diskToStageLayer p A m c K hK ≫ mapStageLayer p q A B L h m =
      diskToStageLayer q B m d (L.comp K) hK' := by
  apply PairMap.ext
  ext x : 1
  exact Subtype.ext rfl

private abbrev projectedLowerChain {X E : TopCat.{u}} [CWStructure X]
    (p : C(E, X)) (A : Subcomplex X) (m : ℕ) :=
  (ordinaryFunctor ℤ ℤ).map (lowerStageToPrevious p A m) ≫
    projection (ordinaryFunctor ℤ ℤ) (stageLayerPair p A m)

private abbrev stageBoundary {X E : TopCat.{u}} [CWStructure X]
    (p : C(E, X)) (A : Subcomplex X) (m : ℕ) :=
  pairConnecting ℤ ℤ (stageLayerPair p A (m + 1)) m ≫
    homologyMap (projectedLowerChain p A m) (m : ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem stageBoundary_natural (m : ℕ) :
    (relativeIntegralHomology ((m + 1 : ℕ) : ℤ)).map (mapStageLayer p q A B L h (m+1)) ≫
        stageBoundary q B m =
      stageBoundary p A m ≫
        (relativeIntegralHomology (m : ℤ)).map (mapStageLayer p q A B L h m) := by
  let C := ordinaryFunctor.{0,0,u} ℤ ℤ
  let H := mapStageLayer p q A B L h m
  let J := mapStageLayer p q A B L h (m+1)
  have he : J.restrict ≫ lowerStageToPrevious q B m =
      lowerStageToPrevious p A m ≫ H.map := rfl
  have hproj : C.map J.restrict ≫ projectedLowerChain q B m =
      projectedLowerChain p A m ≫ relativeMap C H := by
    change C.map J.restrict ≫ C.map (lowerStageToPrevious q B m) ≫ _ =
      (C.map (lowerStageToPrevious p A m) ≫ _) ≫ _
    rw [← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc,
      Category.assoc, projection_map]
  change homologyMap (relativeMap C J) ((m+1 : ℕ) : ℤ) ≫
      (pairConnecting ℤ ℤ _ m ≫ homologyMap (projectedLowerChain q B m) (m : ℤ)) =
    (pairConnecting ℤ ℤ _ m ≫ homologyMap (projectedLowerChain p A m) (m : ℤ)) ≫
      homologyMap (relativeMap C H) (m : ℤ)
  calc
    _ = (pairConnecting ℤ ℤ (stageLayerPair p A (m+1)) m ≫
        homologyMap (C.map J.restrict) (m : ℤ)) ≫
          homologyMap (projectedLowerChain q B m) (m : ℤ) := by
      rw [P202.Homology.pairConnecting_natural ℤ ℤ J, Category.assoc]
    _ = _ := by
      simp only [Category.assoc, ← homologyMap_comp, hproj]

end MapsOfLayers

section LayerIdentification

open PlusCellModelSpec

private structure LayerIdentification {Z E : TopCat.{u}} [CWStructure Z]
    {D : Type u} [Group D] (p : C(E,Z)) (a : D →* deck p) (A : Subcomplex Z) where
  iso : ∀ (m : ℕ) (_ : 2 ≤ m),
      (restrictIntegral D).obj ((cellularChains p a A).X m) ≅
        relativeHomology ℤ ℤ (stageLayerPair p A m) (m : ℤ)
  represents : ∀ m hm c L hL ω x, IsCharacteristicClass p a A m c L hL ω x →
    (iso m hm).hom x =
      (relativeIntegralHomology (m : ℤ)).map (diskToStageLayer p A m c L hL) ω
  boundary : ∀ m (hm : 2 ≤ m) x,
    (iso m hm).hom (cellularBoundary p a A m x) =
      stageBoundary p A m ((iso (m + 1) (Nat.le_succ_of_le hm)).hom x)

private theorem exists_layerIdentification {Z E : TopCat.{u}} [CWStructure Z]
    {D : Type u} [Group D] (p : C(E,Z)) (a : D →* deck p) (A : Subcomplex Z)
    (hr : IsRegular p a) : Nonempty (LayerIdentification p a A) := by
  obtain ⟨_, _, e, _, _, hchar, hs, hd⟩ :=
    RelativeObstructionStages.relativeStageLayerComparison p a hr A
  refine ⟨⟨e, hchar, ?_⟩⟩
  intro m hm x
  have h := ConcreteCategory.congr_hom (hd m hm) x
  change (e m hm).hom (cellularBoundary p a A m x) =
    (homologyMap (projectedLowerChain p A m) (m : ℤ))
      ((connecting (hs m) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp))
        ((e (m+1) (Nat.le_succ_of_le hm)).hom x)) at h
  rw [← pairConnecting_eq ℤ ℤ (stageLayerPair p A (m + 1)) m (hs m)] at h
  exact h

variable {X Y E F : TopCat.{u}} [CWStructure X] [CWStructure Y]
variable (p : C(E, X)) (q : C(F,Y)) (A : Subcomplex X) (B : Subcomplex Y)
variable (L : C(E,F)) (h : ∀ m, MapsTo L (p ⁻¹' stageSet A m) (q ⁻¹' stageSet B m))
variable {D D' J : Type u} [Group D] [Group D']
variable {a : D →* deck p} {a' : D' →* deck q}
variable (e : LayerIdentification p a A) (e' : LayerIdentification q a' B)

set_option maxHeartbeats 1200000 in
private theorem layerMap_on_liftedBasis (n : ℕ) (hn : 2 ≤ n)
    (b : LiftedBasis p a A n J) (b' : LiftedBasis q a' B n J)
    (hL : ∀ j, b'.lift j = L.comp (b.lift j))
    (ho : b'.orientation = b.orientation) (j : J) :
    (relativeIntegralHomology (n : ℤ)).map (mapStageLayer p q A B L h n)
        ((e.iso n hn).hom (b.basis j)) = (e'.iso n hn).hom (b'.basis j) := by
  rw [e.represents n hn _ _ _ _ _ (b.characteristicClass j),
    e'.represents n hn _ _ _ _ _ (b'.characteristicClass j), ho]
  let H := relativeIntegralHomology (n : ℤ)
  let d := diskToStageLayer p A n (b.cellLabel j).val (b.lift j) (b.projects j)
  let Fₙ := mapStageLayer p q A B L h n
  have hc := mapStageLayer_disk p q A B L h n (b.cellLabel j).val (b'.cellLabel j).val
    (b.lift j) (b.projects j)
    (show q.comp (L.comp (b.lift j)) = characteristic Y n (b'.cellLabel j).val from
      hL j ▸ b'.projects j)
  have he : d ≫ Fₙ = diskToStageLayer q B n (b'.cellLabel j).val (b'.lift j) (b'.projects j) := by
    refine hc.trans ?_
    apply PairMap.ext
    ext z : 1
    apply Subtype.ext
    exact congrArg (fun f : C(Disk n, F) => f z.down) (hL j).symm
  exact (ConcreteCategory.congr_hom (H.map_comp d Fₙ) (b.orientation 1)).symm.trans
    (congrArg (fun f => H.map f (b.orientation 1)) he)

include h in
set_option maxHeartbeats 1200000 in
private theorem boundary_eq_of_mapped_lifts
    (hp : IsRegular p a) (hq : IsRegular q a')
    (b₂ : LiftedBasis p a A 2 J) (b₃ : LiftedBasis p a A 3 J)
    (b₂' : LiftedBasis q a' B 2 J) (b₃' : LiftedBasis q a' B 3 J)
    (h₂ : ∀ j, b₂'.lift j = L.comp (b₂.lift j)) (h₃ : ∀ j, b₃'.lift j = L.comp (b₃.lift j))
    (ho₂ : b₂'.orientation = b₂.orientation) (ho₃ : b₃'.orientation = b₃.orientation)
    (hd : ∀ j, cellularBoundary p a A 2 (b₃.basis j) = b₂.basis j) :
    ∀ j, cellularBoundary q a' B 2 (b₃'.basis j) = b₂'.basis j := by
  obtain ⟨e⟩ := exists_layerIdentification p a A hp
  obtain ⟨e'⟩ := exists_layerIdentification q a' B hq
  intro j
  apply (ConcreteCategory.bijective_of_isIso (e'.iso 2 le_rfl).hom).injective
  let F₂ := (relativeIntegralHomology 2).map (mapStageLayer p q A B L h 2)
  let F₃ := (relativeIntegralHomology 3).map (mapStageLayer p q A B L h 3)
  let x₃ := (e.iso 3 (by decide)).hom (b₃.basis j)
  have h₂' := layerMap_on_liftedBasis p q A B L h e e' 2 le_rfl b₂ b₂' h₂ ho₂ j
  have h₃' := layerMap_on_liftedBasis p q A B L h e e' 3 (by decide) b₃ b₃' h₃ ho₃ j
  have hcomm := ConcreteCategory.congr_hom (stageBoundary_natural p q A B L h 2) x₃
  change stageBoundary q B 2 (F₃ x₃) = F₂ (stageBoundary p A 2 x₃) at hcomm
  have hSource : stageBoundary p A 2 x₃ = (e.iso 2 le_rfl).hom (b₂.basis j) :=
    (e.boundary 2 le_rfl (b₃.basis j)).symm.trans (congrArg (e.iso 2 le_rfl).hom (hd j))
  have hTarget := e'.boundary 2 le_rfl (b₃'.basis j)
  exact hTarget.trans ((congrArg (stageBoundary q B 2) h₃'.symm).trans
    (hcomm.trans ((congrArg F₂ hSource).trans h₂')))

end LayerIdentification

section Vanishing

open private totalChainRestrictionIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

private theorem twoThree_exact {C : Type*} [Category* C] [Abelian C]
    (K : ChainComplex C ℕ) (hz : ∀ j, j ≠ 2 → j ≠ 3 → IsZero (K.X j))
    [IsIso (K.d 3 2)] (j : ℕ) : K.ExactAt j := by
  rcases eq_or_ne j 2 with rfl | h₂
  · change (K.sc 2).Exact
    apply ShortComplex.exact_of_iso
      (K.isoSc' 3 2 1 (ChainComplex.prev _ _) (ChainComplex.next_nat_succ 1)).symm
    apply ((K.sc' 3 2 1).exact_iff_epi ?_).mpr
    · change Epi (K.d 3 2)
      infer_instance
    · change K.d 2 1 = 0
      exact (hz 1 (by decide) (by decide)).eq_zero_of_tgt _
  rcases eq_or_ne j 3 with rfl | h₃
  · change (K.sc 3).Exact
    apply ShortComplex.exact_of_iso
      (K.isoSc' 4 3 2 (ChainComplex.prev _ _) (ChainComplex.next_nat_succ 2)).symm
    apply ((K.sc' 4 3 2).exact_iff_mono ?_).mpr
    · change Mono (K.d 3 2)
      infer_instance
    · change K.d 4 3 = 0
      exact (hz 4 (by decide) (by decide)).eq_zero_of_src _
  · exact (K.sc j).exact_of_isZero_X₂ (hz j h₂ h₃)

private theorem relativeHomology_vanishes {Z E : TopCat.{u}} [CWStructure Z]
    {D : Type u} [Group D] (p : C(E, Z)) (a : D →* deck p) (A : Subcomplex Z)
    (ha : IsRegular p a)
    (hz : ∀ j, j ≠ 2 → j ≠ 3 → IsZero ((cellularChains p a A).X j))
    [IsIso (cellularBoundary p a A 2)] (j : ℤ) :
    IsZero ((relativeIntegralHomology j).obj (liftedPair p A.carrier)) := by
  let K := cellularChains p a A
  haveI : IsIso (K.d 3 2) := by
    change IsIso (cellularBoundary p a A 2)
    infer_instance
  have hExact : (cellularIntegralGraded p a A).ExactAt j := by
    by_cases hj : 0 ≤ j
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      exact (K.extend_exactAt_iff (degreeEmbedding 0)
        (show (degreeEmbedding 0).f k = (k : ℤ) by change (0 : ℤ) + k = k; simp)).mpr
        (twoThree_exact K hz k)
    · exact (cellularIntegralGraded p a A).exactAt_of_isSupported (degreeEmbedding 0) j
        (fun k hk => hj (by rw [← hk]; change 0 ≤ (0 : ℤ) + k; simp))
  obtain ⟨F, _, hF⟩ := CoverHomology.equivariantComparison p a ha A
  haveI := hF
  let e := (CoverHomology.integralHomologyIso (singularChains p a A.carrier) j).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso (totalChainRestrictionIso p a A.carrier)
  have h : IsZero ((singularChains p a A.carrier).homology j) :=
    (asIso (homologyMap F j)).isZero_iff.mp hExact.isZero_homology
  exact e.isZero_iff.mp
    (ModuleCat.isZero_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp h : Subsingleton ((singularChains p a A.carrier).homology j)))

private theorem subspaceHomology_iso {P : SpacePair.{u}}
    (h : ∀ n : ℤ, IsZero ((relativeIntegralHomology n).obj P)) (n : ℤ) :
    IsIso ((integralHomology n).map P.inclusion) := by
  let S := sequence (ordinaryFunctor ℤ ℤ) P
  have hS := shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  let f := homologyMap S.f n
  have h₀ (j : ℤ) : IsZero (S.X₃.homology j) := h j
  haveI : Mono f := (hS.homology_exact₁ (n+1) n (by simp)).mono_g
    ((h₀ (n+1)).eq_zero_of_src _)
  haveI : Epi f := (hS.homology_exact₂ n).epi_f ((h₀ n).eq_zero_of_tgt _)
  change IsIso f
  exact isIso_of_mono_of_epi f

end Vanishing

private theorem higher_of_covering {X E : Type u} [TopologicalSpace X]
    [TopologicalSpace E] {x : X} {e : E} (p : BasedMap e x)
    (hp : Covering p.map) (n : ℕ) :
    Function.Bijective (higherInduced (n + 1) p) := by
  have h := KTheoryFoundations.Topology.higherCovering p (covering_to_library hp) n
  change Function.Bijective
    ((MulOpposite.op ∘ (rawHigherMap (n + 1) p : _ → _)) ∘ MulOpposite.unop)
  exact (MulOpposite.op_bijective.comp h).comp MulOpposite.unop_bijective

private theorem weak_of_cover_square {X Y E F : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace F]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    {x : X} {e : E} {b : F}
    (i : C(X,Y)) (j : BasedMap e b) (p : BasedMap e x) (q : BasedMap b (i x))
    (h : i.comp p.map = q.map.comp j.map)
    (hp : Covering p.map) (hq : Covering q.map)
    (hi : Function.Bijective (PointedMap.mk i (x := x) rfl).induced)
    (hj : ∀ n, Function.Bijective (higherInduced n j)) : IsWeakHomotopyEquivalence i := by
  let i₀ : BasedMap x (i x) := ⟨i, rfl⟩
  have hs : i₀.comp p = q.comp j := pointedMap_eq_of_map_eq _ _ h
  have h₀ (n : ℕ) : Function.Bijective (higherInduced n i₀) := by
    cases n with
    | zero =>
      have hcomp : ⇑(higherPiOneEquiv (i x)) ∘ ⇑(higherInduced 0 i₀) =
          ⇑i₀.induced ∘ ⇑(higherPiOneEquiv x) :=
        funext (higherPiOneNaturality _ _ _ _ i₀)
      apply (Function.Bijective.of_comp_iff' (higherPiOneEquiv (i x)).bijective _).mp
      rw [hcomp]
      exact hi.comp (higherPiOneEquiv x).bijective
    | succ n =>
      have hcomp : ⇑(higherInduced (n+1) i₀) ∘ ⇑(higherInduced (n+1) p) =
          ⇑(higherInduced (n+1) q) ∘ ⇑(higherInduced (n+1) j) :=
        by
          have H : (higherInduced (n+1) i₀).comp (higherInduced (n+1) p) =
              (higherInduced (n+1) q).comp (higherInduced (n+1) j) := by
            rw [← higherInduced_comp, hs, higherInduced_comp]
          exact congrArg DFunLike.coe H
      apply (Function.Bijective.of_comp_iff _ (higher_of_covering p hp n)).mp
      rw [hcomp]
      exact (higher_of_covering q hq n).comp (hj _)
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun c => ⟨⟦x⟧, Subsingleton.elim _ _⟩⟩, ?_⟩
  intro n w
  let d := PathConnectedSpace.somePath x w
  let I₀ := CubeCollar.equiv (n := n) d
  let I₁ := CubeCollar.equiv (n := n) (d.map i.continuous)
  have hcomp : ⇑(higherInduced n (PointedMap.mk i (x := w) rfl)) ∘ ⇑I₀ =
      ⇑I₁ ∘ ⇑(higherInduced n i₀) :=
    funext (higherTransport_natural i d)
  apply (Function.Bijective.of_comp_iff _ I₀.bijective).mp
  rw [hcomp]
  exact I₁.bijective.comp (h₀ n)

set_option maxHeartbeats 1800000 in
private theorem weakSubcomplex_of_liftedHomology {Y : TopCat.{u}} [CWStructure Y]
    (A : Subcomplex Y) [PathConnectedSpace A] (z : A)
    (U : BasedUniversalCover Y z.val)
    (hi : Function.Bijective (pointedSubspaceInclusion z).induced)
    (hh : ∀ n : ℤ, IsIso ((integralHomology n).map
      (liftedPair U.projection.map A.carrier).inclusion)) :
    IsWeakHomotopyEquivalenceInclusion A.carrier := by
  let p := U.projection.map
  letI := U.simplyConnected
  letI : PathConnectedSpace Y := U.regular.1.1.pathConnectedSpace p.continuous
  letI : CWStructure (TopCat.of A) := RelativeObstructionStages.subcomplexCWStructure A
  letI : CWStructure U.space := CoverHomology.liftedCWStructure p U.regular.1
  let B := CoverHomology.liftedSubcomplex p U.regular.1 A
  have hB : B.carrier = p ⁻¹' A.carrier := CoverHomology.liftedSubcomplex_carrier p U.regular.1 A
  letI : CWStructure (TopCat.of B) := RelativeObstructionStages.subcomplexCWStructure B
  let i := pointedSubspaceInclusion z
  have hr : range i.map = A.carrier := by
    change range (Subtype.val : A → Y) = A.carrier
    exact Subtype.range_coe_subtype
  have hEmb : IsEmbedding i.map := by
    change IsEmbedding (Subtype.val : A → Y)
    exact IsEmbedding.subtypeVal
  let F₁ : CoverPullback i.map p ≃ₜ (p ⁻¹' range i.map : Set U.space) :=
    pullbackAsPreimage (X := TopCat.of A) i.map p hEmb
  let F : CoverPullback i.map p ≃ₜ B :=
    F₁.trans
      (Homeomorph.setCongr ((congrArg (Set.preimage p) hr).trans hB.symm))
  obtain ⟨V⟩ := existsBasedUniversalCover (TopCat.of A) z
  obtain ⟨K, _, _⟩ := universalCoverComparison (X := TopCat.of A) (Y := Y) i V U hi
  letI : SimplyConnectedSpace B :=
    (K.trans F).toHomotopyEquiv.simplyConnectedSpace_iff.mp V.simplyConnected
  let e := F (pullbackPoint i U.projection)
  let P := pullbackProjection i.map p
  let q := P.comp (⟨F.symm, F.symm.continuous⟩ : C(B, CoverPullback i.map p))
  have hq₀ : q e = z := by
    change P (F.symm (F _)) = _
    rw [F.symm_apply_apply]
    rfl
  have hP := KTheoryFoundations.Topology.coverPullback i.map p U.regular.1
  have hq : Covering q :=
    (coveringBridge B A q).mpr
      ⟨(covering_to_library hP).comp_homeomorph F.symm,
        hP.1.comp F.symm.surjective⟩
  let L : SpacePair.{u} := ⟨U.space, B.carrier⟩
  let k : C(B, U.space) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : k e = U.point := rfl
  have hsq : i.map.comp q = p.comp k := by
    ext x : 1
    have h := (F.symm x).property.symm
    change i.map (q x) = p x.val
    have hx : (F.symm x).val.2 = x.val := congrArg Subtype.val (F.apply_symm_apply x)
    exact h.trans (congrArg p hx)
  have hh' : ∀ n : ℤ, IsIso ((integralHomology n).map L.inclusion) := by
    have heq : L = liftedPair p A.carrier := by
      change (⟨U.space, B.carrier⟩ : SpacePair) = ⟨U.space, p ⁻¹' A.carrier⟩
      rw [hB]
    exact heq.symm ▸ hh
  have hW := RelativeHurewicz.simplyConnectedHomologyWhitehead
    (TopCat.of B) U.space L.inclusion hh'
  have hW' : IsWeakHomotopyEquivalence k := (KTheoryFoundations.Topology.whiteheadCompatibility k).mp hW
  let j : BasedMap e U.point := ⟨k, he⟩
  have hj (n : ℕ) : Function.Bijective (higherInduced n j) := hW'.2 n e
  exact weak_of_cover_square i.map j ⟨q, hq₀⟩ U.projection hsq hq U.regular.1 hi hj


section PushoutComparison

open RelativeObstructionStageSpec
open private coveringAction_reindex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

variable {R : Type u} [Ring R] (M : PlusPair R)
variable {Y : TopCat.{u}} (f : C(BG (G R),Y))

private abbrev pushoutPoint : plusPushout M f := intoPushout M f (f (bgPoint (G R)))

private theorem liftToPushoutCover (V : BasedUniversalCover (plusPushout M f) (pushoutPoint M f)) :
    ∃ L : C(M.universalPlus.space, V.space),
      V.projection.map.comp L = (plusToPushout M f).comp M.universalPlus.projection.map := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : CWStructure M.space := M.threeCW.cw
  let U := M.universalPlus
  letI : SimplyConnectedSpace U.space := U.simplyConnected
  letI : CWStructure U.space := CoverHomology.liftedCWStructure U.projection.map U.regular.1
  let g : BasedMap U.point (pushoutPoint M f) :=
    ⟨(plusToPushout M f).comp U.projection.map,
      congrArg (plusToPushout M f) U.projection.point⟩
  have hloc := (Topology.cwCoveringConditions U.space).1
  have hRange : g.induced.range = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a 1, map_one]
    exact Subgroup.one_mem _
  obtain ⟨L, ⟨hL, _⟩, _⟩ :=
    (Topology.basedCoverLift g V.projection V.regular.1).mpr (by rw [hRange]; exact bot_le)
  exact ⟨L, ContinuousMap.ext hL⟩

variable [CWStructure Y]
variable (hf : letI := M.bgCW; ∀ m, MapsTo f (skeletonLT (BG (G R)) m) (skeletonLT Y m))

set_option maxHeartbeats 1800000 in
private theorem pushout_relativeHomology (V : BasedUniversalCover (plusPushout M f) (pushoutPoint M f)) :
    letI := pushoutCW M f hf
    ∀ n : ℤ, IsZero ((relativeIntegralHomology n).obj
      (liftedPair V.projection.map (pushedOriginal M f hf).carrier)) := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : CWStructure M.space := M.threeCW.cw
  letI : CWStructure (firstPushout M f) := (firstPushoutCW M f hf).cw
  letI : CWStructure (plusPushout M f) := pushoutCW M f hf
  let U := M.universalPlus
  let p := U.projection.map
  let q := V.projection.map
  let a := (M.piPlus.trans U.deckEquiv).toMonoidHom
  let a' := V.deckEquiv.toMonoidHom
  let B := pushedOriginal M f hf
  let F := plusToPushout M f
  have hp : IsRegular p a := coveringAction_reindex p U.deckEquiv.toMonoidHom U.regular M.piPlus
  obtain ⟨L, hL⟩ := liftToPushoutCover M f V
  have hA : MapsTo F M.original.carrier B.carrier := by
    change MapsTo (plusToPushout M f) M.original.carrier (pushedOriginal M f hf).carrier
    rw [M.original_carrier, pushedOriginal_carrier]
    rintro _ ⟨z,rfl⟩
    exact ⟨f z, (DFunLike.congr_fun (plusPushout_square M f) z).symm⟩
  have hs : ∀ m, MapsTo L (p ⁻¹' stageSet M.original m) (q ⁻¹' stageSet B m) := by
    intro m w hw
    change p w ∈ M.original.carrier ∪ skeletonLT M.space m at hw
    change q (L w) ∈ B.carrier ∪ skeletonLT (plusPushout M f) m
    rw [show q (L w) = F (p w) from DFunLike.congr_fun hL w]
    exact hw.elim (fun h => Or.inl (hA h))
      (fun h => Or.inr ((plusToPushout_mapsTo_skeleton M f hf m) h))
  let c₂ := (twoCellIndex M).trans (pushedTwoCells M f hf)
  let c₃ := (threeCellIndex M).trans (pushedThreeCells M f hf)
  have h₂ (j : P R) : q.comp (L.comp (M.twoBasis.lift j)) =
      characteristic (plusPushout M f) 2 (c₂ j).val := by
    calc
      _ = F.comp (p.comp (M.twoBasis.lift j)) := by
        rw [← ContinuousMap.comp_assoc, hL, ContinuousMap.comp_assoc]
      _ = _ := by
        rw [twoCellLift_projects]
        exact (pushedTwo_chart M f hf (twoCellIndex M j)).symm
  have h₃ (j : P R) : q.comp (L.comp (M.threeBasis.lift j)) =
      characteristic (plusPushout M f) 3 (c₃ j).val := by
    calc
      _ = F.comp (p.comp (M.threeBasis.lift j)) := by
        rw [← ContinuousMap.comp_assoc, hL, ContinuousMap.comp_assoc]
      _ = _ := by
        rw [threeCellLift_projects]
        exact (pushedThree_chart M f hf (threeCellIndex M j)).symm
  obtain ⟨b₂, _, hl₂, ho₂⟩ := chosenLiftBasis q a' V.regular B 2 c₂
    (fun j => L.comp (M.twoBasis.lift j)) h₂ M.twoBasis.orientation
  obtain ⟨b₃, _, hl₃, ho₃⟩ := chosenLiftBasis q a' V.regular B 3 c₃
    (fun j => L.comp (M.threeBasis.lift j)) h₃ M.threeBasis.orientation
  have hδ := boundary_eq_of_mapped_lifts p q M.original B L hs hp V.regular
    M.twoBasis M.threeBasis b₂ b₃ (fun j => congrFun hl₂ j) (fun j => congrFun hl₃ j)
    ho₂ ho₃ M.boundary_eq
  haveI : IsIso (cellularBoundary q a' B 2) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_of_basis b₃.basis b₂.basis (cellularBoundary q a' B 2).hom hδ)
  exact relativeHomology_vanishes q a' B V.regular
    (fun j h₂ h₃ => cellularDegreeIsZero q a' V.regular B j (pushedOnlyTwoThree M f hf j h₂ h₃))

private theorem homeomorph_piOne {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (PointedMap.mk ⟨e, e.continuous⟩ (x := x) (y := e x) rfl).induced := by
  let f : BasedMap x (e x) := ⟨⟨e, e.continuous⟩, rfl⟩
  let g : BasedMap (e x) x := ⟨⟨e.symm, e.symm.continuous⟩, e.symm_apply_apply x⟩
  have h₀ : g.comp f = PointedMap.id x := pointedMap_eq_of_map_eq _ _
    (ContinuousMap.ext e.symm_apply_apply)
  have h₁ : f.comp g = PointedMap.id (e x) := pointedMap_eq_of_map_eq _ _
    (ContinuousMap.ext e.apply_symm_apply)
  have hg : Function.LeftInverse g.induced f.induced := by
    intro a
    change (g.induced.comp f.induced) a = a
    rw [← P202.Topology.induced_comp, h₀, P202.Topology.induced_id]
    rfl
  have hgf : Function.RightInverse g.induced f.induced := by
    intro a
    change (f.induced.comp g.induced) a = a
    rw [← P202.Topology.induced_comp, h₁, P202.Topology.induced_id]
    rfl
  exact ⟨hg.injective, hgf.surjective⟩

include hf in
set_option maxHeartbeats 1400000 in
private theorem pushout_deformation [PathConnectedSpace Y]
    (hk : ∀ j : P R, (PointedMap.mk f rfl).induced (sourcePiOne M.piBG j.val) = 1) :
    ∃ r : C(plusPushout M f,Y), r.comp (intoPushout M f) = ContinuousMap.id Y ∧
      (ContinuousMap.id (plusPushout M f)).HomotopicRel ((intoPushout M f).comp r)
        (range (intoPushout M f)) := by
  letI : CWStructure (plusPushout M f) := pushoutCW M f hf
  letI : PathConnectedSpace (plusPushout M f) := plusPushout_pathConnected M f
  let A := pushedOriginal M f hf
  let e := pushoutBaseHomeomorph M f hf
  let y := f (bgPoint (G R))
  let z : A := e y
  let i := pointedSubspaceInclusion z
  let j : BasedMap y z := ⟨⟨e, e.continuous⟩, rfl⟩
  letI : PathConnectedSpace A := e.pathConnectedSpace
  obtain ⟨V⟩ := existsBasedUniversalCover (plusPushout M f) z.val
  have hcomp :
      Function.Bijective (i.induced.comp j.induced) := by
    rw [← P202.Topology.induced_comp]
    exact intoPushout_piOne M f hk
  have hi := (Function.Bijective.of_comp_iff i.induced (homeomorph_piOne e y)).mp hcomp
  have hV := pushout_relativeHomology M f hf V
  have hw := weakSubcomplex_of_liftedHomology A z V hi (subspaceHomology_iso hV)
  obtain ⟨r₀, H₀, hr₀, Hstart, Hend, Hfix⟩ := P202.Topology.whiteheadSubcomplexRetraction A hw
  let r : C(plusPushout M f,Y) := (⟨e.symm, e.symm.continuous⟩ : C(A,Y)).comp r₀
  refine ⟨r, ContinuousMap.ext (fun x => ?_), ?_⟩
  · change e.symm (r₀ (e x).val) = x
    rw [hr₀, e.symm_apply_apply]
  · refine ⟨⟨⟨H₀.comp ContinuousMap.prodSwap, Hstart, ?_⟩, ?_⟩⟩
    · intro x
      change H₀ (x, 1) = (e (e.symm (r₀ x))).val
      rw [Hend, e.apply_symm_apply]
    · intro t x hx
      obtain ⟨x, rfl⟩ := hx
      exact Hfix (e x) t

end PushoutComparison

section ExtensionAssembly

variable {R : Type u} [Ring R] (M : PlusPair R)

private theorem twoInclusion_kills (j : P R) :
    M.two.basedIncl.induced (sourcePiOne M.piBG j.val) = 1 := by
  letI := M.normal
  rw [← M.two.quotient_eq,
    show QuotientGroup.mk' (P R) j.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr j.property, map_one]

open private attachmentMapsToSkeleton from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

private theorem plusInclusion_kills (j : P R) :
    M.basedIncl.induced (sourcePiOne M.piBG j.val) = 1 := by
  letI := M.normal
  rw [plusInclusion_induced,
    show QuotientGroup.mk' (P R) j.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr j.property, map_one]

/-- A map back to the two-cell stage extending its original inclusion of BG.
It is obtained by retracting the pushout along that inclusion. -/
private theorem backToTwo :
    ∃ k : BasedMap M.point M.two.point, k.map.comp M.incl = M.two.incl := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : SimplyConnectedSpace M.universalTwo.space := M.universalTwo.simplyConnected
  letI : PathConnectedSpace M.intermediate :=
    M.universalTwo.regular.1.1.pathConnectedSpace M.universalTwo.projection.map.continuous
  obtain ⟨r, hr, _⟩ := pushout_deformation M M.two.incl
    (attachmentMapsToSkeleton M.twoCW) (twoInclusion_kills M)
  let F := plusToPushout M M.two.incl
  have h : (r.comp F).comp M.incl = M.two.incl := by
    calc
      _ = r.comp (F.comp M.incl) := rfl
      _ = r.comp ((intoPushout M M.two.incl).comp M.two.incl) :=
        congrArg r.comp (plusPushout_square M M.two.incl)
      _ = (r.comp (intoPushout M M.two.incl)).comp M.two.incl := rfl
      _ = _ := by rw [hr, ContinuousMap.id_comp]
  exact ⟨⟨r.comp F, DFunLike.congr_fun h (bgPoint (G R))⟩, h⟩

set_option maxHeartbeats 1100000 in
private theorem plus_relHomotopy {Y : TopCat.{v}} {y : Y}
    (F₀ F₁ : BasedMap M.point y) (h : F₁.map.comp M.incl = F₀.map.comp M.incl) :
    F₀.map.HomotopicRel F₁.map (range M.incl) := by
  letI := M.normal
  letI := M.bgCW
  letI : CWStructure M.intermediate := M.twoCW.cw
  letI : CWStructure M.space := M.threeCW.cw
  letI : PathConnectedSpace M.space := M.connected
  have hCell m : MapsTo M.incl (skeletonLT (BG (G R)) m) (skeletonLT M.space m) :=
    (attachmentMapsToSkeleton M.threeCW m).comp (attachmentMapsToSkeleton M.twoCW m)
  obtain ⟨r, _, ⟨H⟩⟩ := pushout_deformation M M.incl hCell (plusInclusion_kills M)
  let j := intoPushout M M.incl
  let k := plusToPushout M M.incl
  obtain ⟨g, hg₀, hg₁⟩ := plusPushout_paste M M.incl F₀.map F₁.map h
  let I₀ := ContinuousMap.id M.space
  obtain ⟨s, hs₀, hs₁⟩ := plusPushout_paste M M.incl I₀ I₀ rfl
  have hmap : MapsTo k (range M.incl) (range j) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.incl x, (DFunLike.congr_fun (plusPushout_square M M.incl) x).symm⟩
  let K : k.HomotopyRel (j.comp (r.comp k)) (range M.incl) :=
    ⟨(H.toHomotopy.compContinuousMap k).cast (ContinuousMap.id_comp _) rfl,
      fun t x hx => H.eq_fst t (hmap hx)⟩
  have hEnd : g.comp (j.comp (r.comp k)) = F₀.map.comp (r.comp k) := by
    change (g.comp j).comp (r.comp k) = _
    rw [hg₀]
  have hStart : (F₀.map.comp s).comp k = F₀.map := by
    change F₀.map.comp (s.comp k) = _
    rw [hs₁, ContinuousMap.comp_id]
  have hEnd₀ : (F₀.map.comp s).comp (j.comp (r.comp k)) = F₀.map.comp (r.comp k) := by
    change F₀.map.comp ((s.comp j).comp (r.comp k)) = _
    rw [hs₀, ContinuousMap.id_comp]
  exact ⟨((K.compContinuousMap (F₀.map.comp s)).cast hStart hEnd₀).trans
    ((K.compContinuousMap g).cast hg₁ hEnd).symm⟩

end ExtensionAssembly

/-- Extension over the ring plus cells, with uniqueness relative to BG. -/
theorem plusExtension : PlusExtensionSpec.plusExtension.{u,v} := by
  intro R _ M Y _ _ y f hf
  letI := M.normal
  obtain ⟨F₂, hF₂⟩ := extendsOverTwoCells M f hf
  obtain ⟨k, hk⟩ := backToTwo M
  constructor
  · refine ⟨F₂.comp k, ?_⟩
    change F₂.map.comp (k.map.comp M.incl) = f.map
    rw [hk, hF₂]
  · intro F₀ F₁ h₀ h₁
    exact plus_relHomotopy M F₀ F₁ (h₁.trans h₀.symm)

/-- The based extensions of ring maps give strict squares and coherent
identity and composition up to homotopy relative to BG. -/
theorem ringNaturality : PlusExtensionSpec.ringNaturality.{u} :=
  ringNaturality_of_extension plusExtension.{u,u}

end KTheoryFoundations.Plus
