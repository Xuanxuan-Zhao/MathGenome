import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactClassification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactDatumDetermines
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactFundamentalGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactDatumFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CentralJointKernel

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactDatumRealization
open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.D02.CompactClassification

open Specs.GeoEleven
open Specs.GeoEleven.D02
open Specs.GeoEleven.D02.CompactClassification
open CoverRootComparison (TorusChart)
open CompactDatumFunctor (Marking)
open CompactAlgebraReconstruction (TorusModel PeriodDatum Realizes)
open C05.Complexification (space ofReal)
open C05.AdjointWeights (complexSubalgebra)
open C05.ComplexLieBaseChange (map)
open C05.RealRootComparison (cartanPoint)
open IntegralRootDatum
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

noncomputable section

local notation "𝔡" L => LieAlgebra.derivedSeries ℝ L 1
local notation "κ" => ((2 * Real.pi : ℝ) : ℂ) * Complex.I
local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G

section Torus

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [ConnectedSpace G]

local instance : LieRing 𝔤[E,G] := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ 𝔤[E,G] := TangentLie.tangentLieAlgebraValue (E := E) (G := G)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem period_iff {T : Subgroup G} (hT : TorusDefs.IsMaximalTorusValue T)
    (t : TorusChart (W := E) T) (x : t.model) :
    x ∈ t.lattice hT ↔ Exponential.expValue (E := E) (t.coordinates x : 𝔤[E,G]) = 1 := by
  letI := t.atlas
  letI := t.lieGroup
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : SecondCountableTopology T := t.embedding.2.secondCountableTopology
  have hexp : (Exponential.expValue (G := T) x : G) =
      Exponential.expValue (E := E) (t.coordinates x : 𝔤[E,G]) :=
    (GeoEleven.Exponential.map_exp (E := t.model) (F := E) T.subtype t.embedding.1.1 x).trans
      (congrArg (Exponential.expValue (E := E) (G := G)) (t.differential x).symm)
  rw [← hexp]
  exact (GeoEleven.D02.PeriodNormalization.memPeriodLattice (E := t.model) (T := T) x).trans
    ⟨congrArg Subtype.val, fun h => T.subtype_injective h⟩

private def chartModel {T : Subgroup G} (t : TorusChart (W := E) T) :
    TorusModel (V := E) T :=
  ⟨t.algebra, t.directions, t.atlas, t.lieGroup, t.embedding, t.coordinates, t.differential⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem chartMarking [FiniteDimensional ℂ (space (𝔡 𝔤[E,G]))]
    {T : Subgroup G} (hT : TorusDefs.IsMaximalTorusValue T)
    (t : TorusChart (W := E) T) (B : IntegralRootDatum (t.lattice hT))
    (p : Realification (t.lattice hT) ≃ₗ[ℝ] t.model) (ht : t.HasNormalized hT B p) :
    ∃ M : Marking (L := 𝔤[E,G]) (Exponential.expValue (E := E))
        (ClosedDirections.directionsValue T) (t.lattice hT),
      M.datum = B ∧ Nonempty {a : PeriodDatum (chartModel t) hT // a.datum = B} := by
  classical
  let L := 𝔤[E,G]
  let D := 𝔡 L
  let A := t.algebra
  let f := p.trans t.coordinates
  let j : Realification (t.lattice hT) →ₗ[ℝ] L := A.incl.toLinearMap.comp f.toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp f.injective
  have hjrange : j.range = A.toSubmodule := by
    rw [LinearMap.range_comp_of_range_eq_top _ f.range]
    exact Submodule.range_subtype _
  obtain ⟨n⟩ := ht
  obtain ⟨Λ, _, _, ⟨M⟩⟩ :=
    GeoEleven.D02.CompactDatumFunctor.markingExists (E := E) (G := G) T hT
  obtain ⟨A₀, hA₀, f₀, B₀, _, _, hss, hmax, r₀, _, hcoroot₀, hspan₀, hker₀⟩ := M
  have hA : A₀ = t.algebra := SetLike.coe_injective (hA₀.trans t.directions.symm)
  subst A₀
  let j₀ : Realification Λ →ₗ[ℝ] L := A.incl.toLinearMap.comp f₀.toLinearMap
  -- Both data identify their paired coroots with the same complex coroots.
  have hspan : (corootSpan B.coroots).map j = D.toSubmodule ⊓ A.toSubmodule := by
    rw [← hspan₀]
    change (corootSpan B.coroots).map j = (corootSpan B₀.coroots).map j₀
    simp only [corootSpan, Submodule.map_span, Set.image_image]
    congr 1
    have hmatch (α : B.roots) :
        j (toReal (B.pairing α).val) =
          j₀ (toReal (B₀.pairing (r₀.symm (n.roots α))).val) := by
      apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
      change ofReal L (j (toReal (B.pairing α).val)) =
        ofReal L (f₀ (toReal (B₀.pairing (r₀.symm (n.roots α))).val) : L)
      rw [hcoroot₀, r₀.apply_symm_apply]
      have hc := n.coroot α
      push_cast at hc
      exact (congrArg (fun y => ofReal L (t.coordinates y : L))
        (n.realification (B.pairing α).val)).trans hc
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨α, hα⟩ := B.pairing.surjective ⟨y, hy⟩
      have hy' := congrArg Subtype.val hα
      exact ⟨_, (B₀.pairing (r₀.symm (n.roots α))).property,
        (hmatch α).symm.trans (congrArg (fun z => j (toReal z)) hy')⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨β, hβ⟩ := B₀.pairing.surjective ⟨y, hy⟩
      let α := n.roots.symm (r₀ β)
      have he : r₀.symm (n.roots α) = β := by simp [α]
      exact ⟨_, (B.pairing α).property,
        ((hmatch α).trans (congrArg (fun γ => j₀ (toReal (B₀.pairing γ).val)) he)).trans
          (congrArg (fun z => j₀ (toReal z)) (congrArg Subtype.val hβ))⟩
  let Z : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
  have hj₀range : j₀.range = A.toSubmodule := by
    rw [LinearMap.range_comp_of_range_eq_top _ f₀.range]
    exact Submodule.range_subtype _
  have hsplit : (D.toSubmodule ⊓ A.toSubmodule) ⊔ Z = A.toSubmodule := by
    change (D.toSubmodule ⊓ A.toSubmodule) ⊔ (LieAlgebra.center ℝ L).toSubmodule = _
    rw [← hspan₀, ← hker₀]
    change (corootSpan B₀.coroots).map j₀ ⊔ (rootKernel B₀.roots).map j₀ = A.toSubmodule
    rw [← Submodule.map_sup, B₀.isCompl.sup_eq_top, Submodule.map_top, hj₀range]
  have hZ : (Z.comap j).map j = Z :=
    Submodule.map_comap_eq_of_le (hjrange ▸ (le_sup_right.trans_eq hsplit))
  -- The center lies in the common root kernel and already complements the coroot span.
  have hker : (rootKernel B.roots).map j = Z := by
    have hle : Z.comap j ≤ rootKernel B.roots := by
      intro x hx
      rw [rootKernel, Submodule.mem_iInf]
      intro α
      change realRoot α.val x = 0
      have hz := n.vanishes_center α (p x) hx
      change realRoot α.val (p.symm (p x)) = 0 at hz
      rwa [p.symm_apply_apply] at hz
    have htop : corootSpan B.coroots ⊔ Z.comap j = ⊤ := by
      apply Submodule.map_injective_of_injective hj
      rw [Submodule.map_sup, hspan, hZ, hsplit, Submodule.map_top, hjrange]
    have heq : Z.comap j = rootKernel B.roots :=
      eq_of_le_of_inf_le_of_le_sup hle
        (by rw [inf_comm, B.isCompl.inf_eq_bot]; exact bot_le)
        (by rw [sup_comm, htop]; exact le_top)
    rwa [← heq]
  refine ⟨{
    torus := t.algebra
    torus_eq := t.directions
    realify := f
    datum := B
    lattice_injective := fun x y h => Subtype.ext ((n.realification x).symm.trans
      ((congrArg p h).trans (n.realification y)))
    periods := ?_
    semisimple := hss
    maximal_toral := hmax
    rootEquiv := n.roots
    root_eval := ?_
    coroot_eq := ?_
    coroot_span := hspan
    root_kernel := hker }, rfl, ?_⟩
  · intro X
    obtain ⟨x, rfl⟩ := t.coordinates.surjective X
    rw [← period_iff hT t]
    exact ⟨fun hx => ⟨⟨x, hx⟩, congrArg t.coordinates (n.realification _)⟩,
      fun ⟨y, hy⟩ => (t.coordinates.injective
        ((congrArg t.coordinates (n.realification y)).symm.trans hy)) ▸ y.property⟩
  · intro α y
    have hr := n.root_apply α y
    push_cast at hr
    exact hr
  · intro _ α
    have hc := n.coroot α
    push_cast at hc
    exact (congrArg (fun y => ofReal L (t.coordinates y : L))
      (n.realification (B.pairing α).val)).trans hc

  · refine ⟨⟨⟨B, p, ?_, ?_⟩, rfl⟩⟩
    · intro r x
      change ↥(t.lattice hT) at x
      change p (r ⊗ₜ[ℤ] x) = r • x.val
      rw [show r ⊗ₜ[ℤ] x = r • toReal x by
        change r ⊗ₜ[ℤ] x = r • ((1 : ℝ) ⊗ₜ[ℤ] x)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, n.realification]
    · let C := A.comap D.incl
      let s := corootSpan B.coroots
      let I : Submodule ℝ L := D.toSubmodule ⊓ A.toSubmodule
      let i : C →ₗ[ℝ] I :=
        (D.incl.toLinearMap.comp C.incl.toLinearMap).codRestrict I
          (fun x => ⟨(x : D).property, x.property⟩)
      let e : C ≃ₗ[ℝ] I := LinearEquiv.ofBijective i
        ⟨fun x y h => by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : I => z.val) h,
          fun x => ⟨⟨⟨x.val, x.property.1⟩, x.property.2⟩, rfl⟩⟩
      let q : s ≃ₗ[ℝ] C :=
        (Submodule.equivMapOfInjective j hj s).trans ((LinearEquiv.ofEq _ _ hspan).trans e.symm)
      have hq (x : s) : ((q x : D) : L) = j x.val :=
        congrArg Subtype.val (e.apply_symm_apply ((LinearEquiv.ofEq _ _ hspan)
          (Submodule.equivMapOfInjective j hj s x)))
      change Realizes B A f
      refine ⟨hker, q, n.roots, hq, ?_, ?_⟩
      · intro α x
        have he : (⟨(q x : D), (q x).property⟩ : A) = f x.val := Subtype.ext (hq x)
        have hi : t.coordinates.symm (⟨(q x : D), (q x).property⟩ : A) = p x.val := by
          rw [he]
          exact t.coordinates.symm_apply_apply _
        have hr := n.root_apply α (q x)
        change (n.roots α).val (cartanPoint C 1 (q x)) =
          κ * (realRoot α.val (p.symm
            (t.coordinates.symm (⟨(q x : D), (q x).property⟩ : A))) : ℂ) at hr
        rwa [hi, p.symm_apply_apply] at hr
      · intro α
        let x := DatumSimpleBasesSpecs.corootVector B α
        apply Subtype.ext
        apply (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
          D.incl.toLinearMap Subtype.val_injective)
        change ofReal L (((q x : C) : D) : L) =
          map D.incl (κ • (coroot_value (complexSubalgebra C) (n.roots α).val : space D))
        rw [hq, map_smul]
        exact (congrArg (fun y => ofReal L (t.coordinates y : L))
          (n.realification (B.pairing α).val)).trans (n.coroot α)

end Torus

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem classifiedByDatum.{u,g,v,h} :
    classifiedByDatumType.{u,g,v,h} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T S hT hS t s A B a b ht hs
  obtain ⟨M, hM, ⟨m, hm⟩⟩ := chartMarking hT t A a ht
  obtain ⟨N, hN, ⟨n, hn⟩⟩ := chartMarking hS s B b hs
  constructor
  · rintro ⟨f⟩
    obtain ⟨_, _, e, _⟩ :=
      GeoEleven.D02.CompactDatumFunctor.compactDatumFunctor f T S hT hS M N
    exact ⟨hN ▸ hM ▸ e⟩
  · rintro ⟨e⟩
    have e' : Iso m.datum n.datum := hn.symm ▸ hm.symm ▸ e
    obtain ⟨f, _, _⟩ :=
      GeoEleven.D02.CompactDatumDetermines.compactDatumDetermines
        T S hT hS (chartModel t) (chartModel s) m n e'
    exact ⟨f⟩

/-- Result D02.08 conditional on realization of every reduced integral datum. -/
theorem compactClassification_conditional.{u,g,v,h}
    (realization : Specs.GeoEleven.D02.CompactDatumRealization.realizationType.{u}) :
    compactClassificationType.{u,g,v,h} :=
  ⟨GeoEleven.D02.CompactFundamentalGroup.compactFundamentalGroup, classifiedByDatum,
    realization, GeoEleven.D02.centralJointKernel⟩

end

end GeoEleven.D02.CompactClassification

universe v8_closure_03a68f81876ef495_u0 v8_closure_03a68f81876ef495_u1 v8_closure_03a68f81876ef495_u2 v8_closure_03a68f81876ef495_u3
theorem _root_.«GeoEleven».«D02».«CompactClassification».«compactClassification» : _root_.«Specs».«GeoEleven».«D02».«CompactClassification».«compactClassificationType».{v8_closure_03a68f81876ef495_u0, v8_closure_03a68f81876ef495_u1, v8_closure_03a68f81876ef495_u2, v8_closure_03a68f81876ef495_u3} :=
  @_root_.«GeoEleven».«D02».«CompactClassification».«compactClassification_conditional».{v8_closure_03a68f81876ef495_u0, v8_closure_03a68f81876ef495_u1, v8_closure_03a68f81876ef495_u2, v8_closure_03a68f81876ef495_u3} (@_root_.«GeoEleven».«D02».«CompactDatumRealization».«realization».{v8_closure_03a68f81876ef495_u0})
