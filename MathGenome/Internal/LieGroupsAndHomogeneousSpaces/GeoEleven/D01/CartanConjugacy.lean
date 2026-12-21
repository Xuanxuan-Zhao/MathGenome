import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRegular
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanConjugacy
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped ContDiff Manifold
open Set NormedSpace Filter

noncomputable section

namespace GeoEleven.D01.CartanConjugacy

open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanData (Data kValue pValue killingFormValue)
open Specs.GeoEleven.D01.RestrictedRootDefs (isMaximalAbelianValue rankValue)
open Specs.GeoEleven.D01.CartanConjugacy

open private expUnit expUnit_val compact_directions from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

universe u v

section AdjointGroup

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local instance : NormedAddCommGroup L := coordinateNorm L
local instance : NormedSpace ℝ L := coordinateNormedSpace L
local instance : CompleteSpace (End L) := endComplete L

local notation "R" => End L
local notation "U" => Rˣ
local notation "K" => compactSubgroupValue

private theorem compact_mem_iff_commutes (d : Data L) (A : identityComponentValue L) :
    A.val ∈ K d ↔ ∀ x : L, d.theta (A.val.val x) = A.val.val (d.theta x) := by
  constructor
  · intro hA x
    have h := Subgroup.mem_centralizer_iff.mp hA.2 (thetaUnit d) (mem_singleton _)
    exact congrArg (fun B : U => B.val x) h
  · intro h
    refine ⟨A.property, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro T hT
    obtain rfl : T = thetaUnit d := mem_singleton_iff.mp hT
    exact Units.ext (ContinuousLinearMap.ext h)

private theorem preserves_p (d : Data L) (A : L →ₗ[ℝ] L)
    (commutes : ∀ x, d.theta (A x) = A (d.theta x)) (hA : Function.Injective A) (x : L) :
    A x ∈ pValue L d ↔ x ∈ pValue L d := by
  rw [CartanAlgebra.mem_p_iff, CartanAlgebra.mem_p_iff, commutes, ← A.map_neg]
  exact hA.eq_iff

set_option maxHeartbeats 800000 in
/-- Maximize the Killing pairing with a regular element on the compact adjoint subgroup. -/
private theorem adjoint_orbit_meets (d : Data L) (a : Submodule ℝ L)
    (ha : isMaximalAbelianValue L d a) (Y : L) (hY : Y ∈ pValue L d) :
    ∃ A : K d, A.val.val Y ∈ a := by
  obtain ⟨H, hH⟩ := RestrictedRegular.exists_regular L d a ha
  have hcentral := (RestrictedRegular.regular_centralizer L d a ha H hH).2.1
  let B := killingFormValue L
  let pairing : L →L[ℝ] ℝ := (B.flip (H : L)).toContinuousLinearMap
  let objective (A : U) : ℝ := pairing (A.val Y)
  have hcontinuous : Continuous objective :=
    pairing.continuous.comp ((ContinuousLinearMap.apply ℝ L Y).continuous.comp
      Units.continuous_val)
  obtain ⟨A, hA, hmax⟩ := (AdjointPolar.compactAndFixed d).1.exists_isMaxOn
    ⟨1, (K d).one_mem⟩ hcontinuous.continuousOn
  let Y' := A.val Y
  have hY' : Y' ∈ pValue L d :=
    (preserves_p d A.val.toLinearMap ((compact_mem_iff_commutes d ⟨A, hA.1⟩).mp hA)
      (ContinuousLinearEquiv.unitsEquiv ℝ L A).injective Y).2 hY
  have hstationary (Z : L) (hZ : Z ∈ kValue L d) : B ⁅Z, Y'⁆ H = 0 := by
    have hdir : adEnd Z ∈ Specs.GeoEleven.ClosedDirections.directionsValue (K d) := by
      rw [compact_directions]
      exact ⟨Z, hZ, rfl⟩
    let curve (t : ℝ) := expUnit (t • adEnd Z) * A
    have hcurve (t : ℝ) : curve t ∈ K d := (K d).mul_mem (hdir t) hA
    let evalPair : R →L[ℝ] ℝ := pairing.comp (ContinuousLinearMap.apply ℝ L Y')
    have heval (t : ℝ) : objective (curve t) = evalPair (exp (t • adEnd Z)) := by
      change pairing ((expUnit (t • adEnd Z)).val Y') = _
      rw [expUnit_val]
      rfl
    have hzero : objective (curve 0) = objective A := by
      rw [heval, zero_smul, exp_zero]
      rfl
    have hlocal : IsLocalMax (fun t : ℝ => evalPair (exp (t • adEnd Z))) 0 := by
      apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
      apply isMaxOn_univ_iff.mpr
      intro t
      rw [← heval, ← heval, hzero]
      exact hmax (hcurve t)
    have hd : HasDerivAt (fun t : ℝ => exp (t • adEnd Z)) (adEnd Z) 0 := by
      simpa only [zero_smul, exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (adEnd Z) (0 : ℝ)
    change evalPair (adEnd Z) = 0
    exact hlocal.hasDerivAt_eq_zero (evalPair.hasFDerivAt.comp_hasDerivAt 0 hd)
  let W : L := ⁅Y', (H : L)⁆
  have hW : W ∈ kValue L d := CartanAlgebra.bracket_pp d hY' (ha.1 H.property)
  have hBW : B W W = 0 :=
    (LieModule.traceForm_apply_lie_apply ℝ L L W Y' H).symm.trans (hstationary W hW)
  have hWzero : W = 0 := by
    by_contra hne
    exact (ne_of_lt (CartanAlgebra.killing_negative_on_k d hW hne)) hBW
  refine ⟨⟨A, hA⟩, ?_⟩
  change Y' ∈ a
  rw [← hcentral]
  refine ⟨LinearMap.mem_ker.mpr ?_, hY'⟩
  change ⁅(H : L), Y'⁆ = 0
  rw [← lie_skew, show ⁅Y', (H : L)⁆ = 0 from hWzero, neg_zero]

end AdjointGroup

section LieGroup

open Specs.GeoEleven.TangentLie

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G

local instance : LieRing L := tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := tangentLieAlgebraValue (E := E) (G := G)
local instance : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)

private def adjointLieEquiv (g : G) : L ≃ₗ⁅ℝ⁆ L :=
  { (ContinuousLinearEquiv.unitsEquiv ℝ E (GeoEleven.adjoint (E := E) g)).toLinearEquiv with
    map_lie' := fun {x y} => GeoEleven.adjoint_preservesBracket (E := E) g x y }

private theorem adjointLieEquiv_apply (g : G) (x : L) :
    adjointLieEquiv g x = adjointMap g x := rfl

end LieGroup

open Specs.GeoEleven.TangentLie

theorem element_conjugacy : ElementConjugacy.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold elementConjugacyConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  intro d hcenter a ha Y hY
  obtain ⟨A, hA⟩ := adjoint_orbit_meets d a ha Y hY
  obtain ⟨_, _, _, _, _, _, _, f, hf, hsurj, _⟩ :=
    GeoEleven.D01.adjointCover (E := E) (G := G) d.radical_eq_bot hcenter
  obtain ⟨g, hg⟩ := hsurj ⟨A.val, A.property.1⟩
  have hact (x : L) : A.val.val x = adjointMap g x := by
    have heq := hf g x
    rw [hg] at heq
    exact heq
  refine ⟨g, fun x => ?_, (hact Y) ▸ hA⟩
  rw [← hact, ← hact]
  exact (compact_mem_iff_commutes d ⟨A.val, A.property.1⟩).mp A.property x

theorem subspace_conjugacy : SubspaceConjugacy.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold subspaceConjugacyConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  intro d hcenter a b ha hb
  obtain ⟨H, hH⟩ := RestrictedRegular.exists_regular L d b hb
  obtain ⟨g, hg, hgH⟩ := element_conjugacy (E := E) (G := G) d hcenter a ha H (hb.1 H.property)
  let e := adjointLieEquiv (E := E) g
  have he (x : L) : e x = adjointMap g x := adjointLieEquiv_apply g x
  have hp (x : L) : e x ∈ pValue L d ↔ x ∈ pValue L d :=
    preserves_p d e.toLinearEquiv.toLinearMap (fun z => by
      change d.theta (e z) = e (d.theta z)
      simpa only [he] using hg z) e.injective x
  have hcentral := (RestrictedRegular.regular_centralizer L d b hb H hH).2.1
  change e (H : L) ∈ a at hgH
  refine ⟨g, hg, ?_⟩
  change b.map e.toLinearEquiv.toLinearMap = a
  have hle : a ≤ b.map e.toLinearEquiv.toLinearMap := by
    intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    refine Submodule.mem_map.mpr ⟨y, ?_, rfl⟩
    rw [← hcentral]
    refine ⟨LinearMap.mem_ker.mpr ?_, (hp y).mp (ha.1 hx)⟩
    change ⁅(H : L), y⁆ = 0
    apply e.injective
    change e ⁅(H : L), y⁆ = e 0
    calc
      e ⁅(H : L), y⁆ = ⁅e (H : L), e y⁆ := e.map_lie _ _
      _ = 0 := ha.2.1 _ hgH _ hx
      _ = e 0 := (map_zero e).symm
  refine le_antisymm (ha.2.2 _ ?_ ?_ hle) hle
  · rintro x ⟨y, hy, rfl⟩
    exact (hp y).mpr (hb.1 hy)
  · rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
    change ⁅e x', e y'⁆ = 0
    rw [← e.map_lie, hb.2.1 x' hx' y' hy', map_zero]

theorem rank_independent : RankIndependent.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold rankConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  intro d hcenter a b ha hb
  obtain ⟨g, _, hg⟩ := subspace_conjugacy (E := E) (G := G) d hcenter a b ha hb
  let e := (adjointLieEquiv (E := E) g).toLinearEquiv
  change b.map e.toLinearMap = a at hg
  change Module.finrank ℝ a = Module.finrank ℝ b
  rw [← hg, e.finrank_map_eq]

end GeoEleven.D01.CartanConjugacy
