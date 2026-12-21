import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.ReductionCorrespondence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.LiftReduction
import Batteries.Tactic.OpenPrivate

open Function Set MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.ReductionQuotient
open Specs.GeoEleven.LiftReduction
open Specs.GeoEleven.ReductionCorrespondence
open Specs.GeoEleven.AssociatedBundle (unitSection)
open private base_unit act_unit smooth_unit from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle

namespace ReductionCorrespondence

variable {EB EP EG EH ER B P G : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace G] [ChartedSpace EG G]
  [Group G] [MulAction Gᵐᵒᵖ P]
  {H : Subgroup G} [ChartedSpace EH H]
  {π : P → B} {over : RightActionOverValue G π}
  [ChartedSpace ER (OrbitQuotient P H)]

local notation "IB" => 𝓘(ℝ, EB)
local notation "IP" => 𝓘(ℝ, EP)
local notation "IR" => 𝓘(ℝ, ER)
local notation "R" => OrbitQuotient P H
local notation "β" => orbitBase H π over

/-- Descend the class of any point of a reduction fiber. Principal charts
show that the class is independent of the point and varies smoothly. -/
private theorem descendReduction {S : Set P}
    (hS : IsReduction (EB := EB) (EP := EP) (EG := EG) (EH := EH) H π over S)
    (horbit : ContMDiff IP IR ∞ (orbitMk H : P → R)) :
    ∃ s : B → R, SmoothBundleSectionValue (EB := EB) (EP := ER) β s ∧
      reductionSet H π s = S := by
  classical
  obtain ⟨stable, cS, _, hinc, hprincipal, _⟩ := hS
  letI := subbundleAction stable
  letI := cS
  let ρ : S → B := π ∘ Subtype.val
  let q (b : B) : S := (hprincipal.2.1 b).choose
  have hq (b : B) : ρ (q b) = b := (hprincipal.2.1 b).choose_spec
  let s (b : B) : R := orbitMk H (q b).val
  have sameClass {x y : S} (hxy : ρ x = ρ y) :
      orbitMk H x.val = orbitMk H y.val := by
    obtain ⟨c, hc⟩ := hprincipal.2.2.2.2 (ρ x)
    have hx := act_unit c (p := x) hc hprincipal.2.2.2.1
    have hy := act_unit c (p := y) (show ρ y ∈ c.baseSet from hxy ▸ hc) hprincipal.2.2.2.1
    have hx' := congrArg (fun u : S => orbitMk H u.val) hx
    have hy' := congrArg (fun u : S => orbitMk H u.val) hy
    change orbitMk H (op ((c.chart x).2 : G) • (unitSection c (ρ x)).val) =
      orbitMk H x.val at hx'
    change orbitMk H (op ((c.chart y).2 : G) • (unitSection c (ρ y)).val) =
      orbitMk H y.val at hy'
    rw [orbitMk_smul] at hx' hy'
    rw [← hx', ← hy', hxy]
  have desc (x : S) : s (ρ x) = orbitMk H x.val :=
    sameClass (hq (ρ x))
  refine ⟨s, ⟨?_, hq⟩, ?_⟩
  · apply contMDiff_of_locally_contMDiffOn
    intro b
    obtain ⟨c, hc⟩ := hprincipal.2.2.2.2 b
    refine ⟨c.baseSet, c.baseSet.isOpen, hc, ?_⟩
    have hlocal := horbit.comp_contMDiffOn
      (hinc.1.1.comp_contMDiffOn (smooth_unit c))
    refine hlocal.congr fun y hy => ?_
    calc
      s y = s (ρ (unitSection c y)) := congrArg s (base_unit c hy).symm
      _ = orbitMk H (unitSection c y).val := desc _
  · ext p
    change (orbitMk H p = s (π p)) ↔ p ∈ S
    constructor
    · intro hp
      obtain ⟨h, hh⟩ := Quotient.exact hp
      change op ((unop h : H) : G) • (q (π p)).val = p at hh
      exact hh ▸ stable (q (π p)) (unop h)
    · intro hp
      exact (desc ⟨p, hp⟩).symm

omit [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace G] in
private theorem inverseImage_injective
    {s t : B → R} (hs : ∀ b, β (s b) = b)
    (h : reductionSet H π s = reductionSet H π t) : s = t := by
  funext b
  obtain ⟨p, hp⟩ := Quotient.exists_rep (s b)
  change orbitMk H p = s b at hp
  have hb : π p = b := (congrArg β hp).trans (hs b)
  have hs' : p ∈ reductionSet H π s := by
    change orbitMk H p = s (π p)
    rwa [hb]
  have ht' : p ∈ reductionSet H π t := h ▸ hs'
  change orbitMk H p = t (π p) at ht'
  exact hp.symm.trans (hb ▸ ht')

end ReductionCorrespondence

open ReductionCorrespondence

/-- Smooth sections of the subgroup orbit quotient classify embedded reductions
of the structure group by taking their full inverse images. -/
theorem reductionCorrespondence : reductionCorrespondenceType := by
  classical
  intro EB EP EG B P G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H hH π hp
  let c (b : B) := (hp.2.2.2.2 b).choose
  have cover (b : B) : ∃ i, b ∈ (c i).baseSet := ⟨b, (hp.2.2.2.2 b).choose_spec⟩
  obtain ⟨tR, sR, _, _, A, D, cH, cF, mH, lH, iH, mF, pF, _, cQ, cR, mQ, mR,
    hβ, hsurj, horbit, iso, hIso, hInv, hBase, d, hd, hcoord⟩ :=
    reductionQuotient (EB := EB) H hH π hp c cover
  letI := cH
  letI := cF
  letI := cQ
  letI := cR
  letI := mH
  letI := lH
  let R := OrbitQuotient P H
  let Sections := {s : B → R // SmoothBundleSectionValue (EB := EB) (EP := EB × D)
    (orbitBase H π hp.2.2.2.1) s}
  let Reductions := {S : Set P // IsReduction (EB := EB) (EP := EP) (EG := EG) (EH := A)
    H π hp.2.2.2.1 S}
  have lift (s : Sections) : IsReduction (EB := EB) (EP := EP) (EG := EG) (EH := A)
      H π hp.2.2.2.1 (reductionSet H π s.val) := by
    refine ⟨fun p h => ?_, ?_⟩
    · change orbitMk H (op (h : G) • p.val) = s.val (π (op (h : G) • p.val))
      rw [orbitMk_smul, hp.2.2.2.1]
      exact p.property
    · exact liftReduction (EB := EB) H π hp A D iH pF c cover d hd hcoord s.val s.property
  let forward (s : Sections) : Reductions := ⟨reductionSet H π s.val, lift s⟩
  have bijective : Bijective forward := by
    constructor
    · intro s t h
      exact Subtype.ext (inverseImage_injective s.property.2 (congrArg Subtype.val h))
    · intro S
      obtain ⟨s, hs, hset⟩ := descendReduction S.property horbit
      exact ⟨⟨s, hs⟩, Subtype.ext hset⟩
  let e := Equiv.ofBijective forward bijective
  refine ⟨tR, sR, A, D, cH, cF, cQ, cR, mH, lH, iH, mF, mQ, mR,
    hβ, hsurj, horbit, iso, hIso, hInv, hBase, e, fun _ => rfl, ?_⟩
  intro S p
  have he : reductionSet H π (e.symm S).val = S.val :=
    congrArg Subtype.val (e.apply_symm_apply S)
  exact (show p.val ∈ reductionSet H π (e.symm S).val from he.symm ▸ p.property).symm

end GeoEleven
