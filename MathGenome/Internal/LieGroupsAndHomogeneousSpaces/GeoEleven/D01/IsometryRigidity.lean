import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryRigidity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace GeoEleven.IsometryRigidity

open Specs.GeoEleven.IsometryRigidity
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.RiemannianDefs
open Specs.GeoEleven.NormalCoordinates (expAt)

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IE M
local notation "Metric" => RiemannianMetricData (M := M) IE
local notation "Conn" => AffineConnectionValue (M := M) IE

private theorem map_expAt {g : Metric} {C : Conn} (hC : IsLeviCivitaValue g C)
    (f : RiemannianIsometryValue g g) (x : M) (v : TangentSpace IE x)
    (hv : v ∈ geodesicExpDomainValue C x) :
    expAt C (f.val x) (mfderiv IE IE f.val x v) = f.val (expAt C x v) := by
  obtain ⟨hv', he⟩ := GeodesicNaturality.exponential hC hC f.val f.property x ⟨v, hv⟩
  rw [expAt, dite_eq_left hv', expAt, dite_eq_left hv]
  exact he

/-- Agreement on a tangent fiber includes agreement at its base point. -/
private def jetAgreement (f h : M → M) : Set M :=
  {x | ∀ v : TangentSpace IE x, tangentMap IE IE f ⟨x, v⟩ = tangentMap IE IE h ⟨x, v⟩}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] in
private theorem tangentBundle_t2Space : T2Space TM := by
  refine t2Space_iff_disjoint_nhds.mpr ?_
  intro a b hab
  by_cases hproj : a.proj = b.proj
  · let e := trivializationAt E (TangentSpace IE) a.proj
    have ha : a ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt E _ a.proj)
    have hb : b ∈ e.source := e.mem_source.mpr (hproj ▸ e.mem_source.mp ha)
    have hne : e a ≠ e b := fun he => hab (e.toOpenPartialHomeomorph.injOn ha hb he)
    exact (e.toOpenPartialHomeomorph.continuousAt ha).disjoint
      (disjoint_nhds_nhds.mpr hne) (e.toOpenPartialHomeomorph.continuousAt hb)
  · have hc := FiberBundle.continuous_proj E (TangentSpace IE : M → Type _)
    exact (hc.continuousAt (x := a)).disjoint (disjoint_nhds_nhds.mpr hproj)
      (hc.continuousAt (x := b))

omit [FiniteDimensional ℝ E] [SecondCountableTopology M] in
/-- The complement is the bundle projection of the open set of unequal tangent-map values. -/
private theorem isClosed_jetAgreement {f h : M → M}
    (hf : ContMDiff IE IE ∞ f) (hh : ContMDiff IE IE ∞ h) :
    IsClosed (jetAgreement (E := E) f h : Set M) := by
  classical
  rw [← isOpen_compl_iff]
  have he : (jetAgreement (E := E) f h)ᶜ =
      (π E (TangentSpace IE)) '' {w : TM | tangentMap IE IE f w ≠ tangentMap IE IE h w} := by
    ext x
    simp only [jetAgreement, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨⟨x, v⟩, hv, rfl⟩
    · rintro ⟨⟨y, v⟩, hv, rfl⟩
      exact ⟨v, hv⟩
  rw [he]
  let : T2Space TM := tangentBundle_t2Space
  exact FiberBundle.isOpenMap_proj E (TangentSpace IE) _ <|
    isOpen_ne_fun (hf.continuous_tangentMap (by simp)) (hh.continuous_tangentMap (by simp))

private theorem normalNeighborhood_agreement {g : Metric} {C : Conn}
    (hC : IsLeviCivitaValue g C) (f h : RiemannianIsometryValue g g)
    {x : M} (hx : x ∈ jetAgreement (E := E) f.val h.val) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ EqOn (⇑f.val) (⇑h.val) U := by
  obtain ⟨_, b, _, _, hzero, hcenter, hb⟩ := NormalCoordinates.normalBall g C hC x
  have hxTarget : x ∈ b.target := hcenter ▸ b.map_source hzero
  refine ⟨b.target, b.open_target, hxTarget, ?_⟩
  intro y hy
  let u : E := b.symm y
  let v : TangentSpace IE x := (tangentSpaceCastModel IE x).symm u
  obtain ⟨hv, hbu⟩ := hb u (b.map_target hy)
  have hyexp : y = expAt C x v := (b.right_inv hy).symm.trans hbu
  have hExps : expAt C (f.val x) (mfderiv IE IE f.val x v) =
      expAt C (h.val x) (mfderiv IE IE h.val x v) :=
    congrArg (fun w : TM => expAt C w.proj w.2) (hx v)
  rw [hyexp]
  exact (map_expAt hC f x v hv).symm.trans (hExps.trans (map_expAt hC h x v hv))

private theorem isOpen_jetAgreement {g : Metric} {C : Conn} (hC : IsLeviCivitaValue g C)
    (f h : RiemannianIsometryValue g g) : IsOpen (jetAgreement (E := E) f.val h.val) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hEq⟩ := normalNeighborhood_agreement hC f h hx
  refine mem_of_superset (hU.mem_nhds hxU) ?_
  intro y hy v
  let w : TM := ⟨y, v⟩
  have hUniq : UniqueMDiffWithinAt IE U y := hU.uniqueMDiffWithinAt hy
  have hf := tangentMapWithin_eq_tangentMap (I := IE) (I' := IE) (p := w) (f := ⇑f.val)
    hUniq (f.val.mdifferentiable (by simp) y)
  have hh := tangentMapWithin_eq_tangentMap (I := IE) (I' := IE) (p := w) (f := ⇑h.val)
    hUniq (h.val.mdifferentiable (by simp) y)
  exact hf.symm.trans ((tangentMapWithin_congr (I := IE) (I' := IE) hEq w hy).trans hh)

/-- The value and differential at one point determine a global Riemannian
isometry on a connected manifold. -/
theorem eqOfFirstJet : eqOfFirstJetType := by
  intro E M _ _ _ _ _ _ _ _ _ g f h p hp hd
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g
  have hpJet : p ∈ jetAgreement (E := E) f.val h.val := by
    intro v
    exact congrArg₂ (fun (q : M) (w : E) => (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) M))
      hp (congrArg (fun A : E →L[ℝ] E => A v) hd)
  have hclopen : IsClopen (jetAgreement (E := E) f.val h.val) :=
    ⟨isClosed_jetAgreement (E := E) f.val.contMDiff h.val.contMDiff, isOpen_jetAgreement hC f h⟩
  have hall := hclopen.eq_univ ⟨p, hpJet⟩
  apply Subtype.ext
  apply Diffeomorph.ext
  intro x
  have hx : x ∈ jetAgreement (E := E) f.val h.val := hall.symm ▸ mem_univ x
  exact congrArg TotalSpace.proj (hx 0)

end
end GeoEleven.IsometryRigidity
