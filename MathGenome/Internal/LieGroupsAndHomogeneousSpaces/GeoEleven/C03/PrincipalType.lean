import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.LocalPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.PrincipalType
import Mathlib.Topology.LocallyConstant.Basic

open Set Topology
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions Specs.GeoEleven.OrbitTypes
open Specs.GeoEleven.LocalPrincipal Specs.GeoEleven.CompactSubconjugacy

/-- A dense subset of a connected space is connected if it has connected
intersections with an open neighborhood of each point of the ambient space. -/
private theorem isConnected_of_local_intersections {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {S : Set X} (hne : S.Nonempty) (hd : Dense S)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected (U ∩ S)) :
    IsConnected S := by
  refine ⟨hne, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro A B hA hB hcover hdisjoint
  have hsubset : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    exact (hcover hx).elim (fun ha => Or.inl ⟨hx, ha⟩) (fun hb => Or.inr ⟨hx, hb⟩)
  have hclose : univ ⊆ closure (S ∩ A) ∪ closure (S ∩ B) := by
    rw [← closure_union, ← hd.closure_eq]
    exact closure_mono hsubset
  have hempty : univ ∩ (closure (S ∩ A) ∩ closure (S ∩ B)) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, _, hxA, hxB⟩
    obtain ⟨U, hU, hxU, hconn⟩ := hloc x
    have hsub : U ∩ S ⊆ A ∪ B := fun _ hy => hcover hy.2
    have hemptyU : (U ∩ S) ∩ (A ∩ B) = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨y, hy, hyAB⟩
      exact Set.not_nonempty_iff_eq_empty.mpr hdisjoint ⟨y, hy.2, hyAB⟩
    have left := mem_closure_iff.mp hxA U hU hxU
    have right := mem_closure_iff.mp hxB U hU hxU
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.2 A B hA hB hsub hemptyU with h | h
    · obtain ⟨y, hyU, hyS, hyB⟩ := right
      exact Set.not_nonempty_iff_eq_empty.mpr hdisjoint ⟨y, hyS, h ⟨hyU, hyS⟩, hyB⟩
    · obtain ⟨y, hyU, hyS, hyA⟩ := left
      exact Set.not_nonempty_iff_eq_empty.mpr hdisjoint ⟨y, hyS, hyA, h ⟨hyU, hyS⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_univ (α := X)) _ _ isClosed_closure isClosed_closure hclose hempty
      with h | h
  · left
    intro x hx
    rcases hcover hx with ha | hb
    · exact ha
    · obtain ⟨y, hyB, hyS, hyA⟩ := mem_closure_iff.mp (h (mem_univ x)) B hB hb
      exact (Set.not_nonempty_iff_eq_empty.mpr hdisjoint ⟨y, hyS, hyA, hyB⟩).elim
  · right
    intro x hx
    rcases hcover hx with ha | hb
    · obtain ⟨y, hyA, hyS, hyB⟩ := mem_closure_iff.mp (h (mem_univ x)) A hA ha
      exact (Set.not_nonempty_iff_eq_empty.mpr hdisjoint ⟨y, hyS, hyA, hyB⟩).elim
    · exact hb

universe e g f m

private theorem principalOrbit_of_below
    {E : Type e} {G : Type g} {F : Type f} {M : Type m}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
    (ih : PrincipalOrbitBelow.{e,g,f} (Module.finrank ℝ F))
    (hs : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F))
    (hp : ProperLeftActionValue G M) (hc : ConnectedSpace (LeftOrbitSpaceValue G M)) :
    PrincipalOrbitConclusion (G := G) (M := M) := by
  classical
  let X := LeftOrbitSpaceValue G M
  have : ConnectedSpace X := hc
  let L := orbitTypeLocusValue (G := G) (M := M)
  obtain ⟨q₀⟩ : Nonempty X := inferInstance
  choose U a hU hmem hleast hopen hdense hconn using localPrincipal ih hs hp
  have hmatch : ∀ q r : X, r ∈ U q → a r = a q := by
    intro q r hr
    obtain ⟨z, hzR, hzQ⟩ :=
      mem_closure_iff.mp (hdense q hr) (U r) (hU r) (hmem r)
    obtain ⟨w, hwQ, hwR⟩ :=
      mem_closure_iff.mp (hdense r hzR) (U q ∩ L (a q)) (hopen q) hzQ
    exact hwR.2.symm.trans hwQ.2
  have hlc : IsLocallyConstant a :=
    (IsLocallyConstant.iff_exists_open a).mpr fun q => ⟨U q, hU q, hmem q, hmatch q⟩
  have hconst : ∀ q : X, a q = a q₀ := fun q => hlc.apply_eq_of_preconnectedSpace q q₀
  have hlocal (q : X) :
      IsOpen (U q ∩ L (a q₀)) ∧ U q ⊆ closure (U q ∩ L (a q₀)) ∧
        IsConnected (U q ∩ L (a q₀)) :=
    hconst q ▸ ⟨hopen q, hdense q, hconn q⟩
  have ha : LeastTypeOn (M := M) univ (a q₀) := by
    refine ⟨(hleast q₀).1.mono (inter_subset_inter_left _ (subset_univ _)), ?_⟩
    intro q _
    exact hconst q ▸ (hleast q).2 q (hmem q)
  have ho : IsOpen (L (a q₀)) := by
    refine isOpen_iff_forall_mem_open.mpr fun q hq => ?_
    exact ⟨U q ∩ L (a q₀), inter_subset_right, (hlocal q).1, hmem q, hq⟩
  have hd : Dense (L (a q₀)) := fun q =>
    closure_mono inter_subset_right ((hlocal q).2.1 (hmem q))
  have hcon : IsConnected (L (a q₀)) :=
    isConnected_of_local_intersections (ha.1.mono inter_subset_right) hd
      (fun q => ⟨U q, hU q, hmem q, (hlocal q).2.2⟩)
  have : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) := hs
  have : ContinuousSMul G M :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) ∞
  have hprojection : IsOpenQuotientMap (leftOrbitProjectionValue (G := G) (M := M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  refine ⟨a q₀, ha, ?_, ho.preimage hprojection.continuous, hd.preimage hprojection.isOpenMap,
    ho, hd, hcon⟩
  intro b hb
  obtain ⟨p, _, hpa⟩ := ha.1
  obtain ⟨q, _, hqb⟩ := hb.1
  have occurs_compact (v : X) : ∃ H : Subgroup G, IsCompact (H : Set G) ∧
      orbitTypeOfSubgroupValue H = quotientOrbitTypeValue v := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep v
    exact ⟨leftStabilizerValue x, properLeftStabilizer_isCompact hp x, rfl⟩
  let A : CompactOrbitTypeValue G := ⟨a q₀, hpa ▸ occurs_compact p⟩
  let B : CompactOrbitTypeValue G := ⟨b, hqb ▸ occurs_compact q⟩
  have hba : orbitTypeSubconjugateValue b (a q₀) := hpa ▸ hb.2 p (mem_univ p)
  have hab : orbitTypeSubconjugateValue (a q₀) b := hqb ▸ ha.2 q (mem_univ q)
  have horder := compactOrbitTypeSubconjugate_isPartialOrder (E := E) (G := G)
  exact congrArg Subtype.val (horder.toAntisymm.antisymm B A hba hab)

-- The sphere models are small. First close the induction for small spaces.
private theorem principalOrbitBelow_small (n : ℕ) : PrincipalOrbitBelow.{e,g,0} n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A H B N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt hs hp hc
    exact principalOrbit_of_below (ih _ hlt) hs hp hc

-- A small model still uses the small induction hypothesis when the manifold
-- itself lies in a larger universe.
private theorem principalOrbitBelow_all (n : ℕ) : PrincipalOrbitBelow.{e,g,f} n := by
  intro A H B N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hp hc
  exact principalOrbit_of_below (principalOrbitBelow_small (Module.finrank ℝ B)) hs hp hc

/-- A proper smooth action with connected nonempty orbit space has a unique
least occurring orbit type and an open dense principal locus with connected quotient. -/
theorem principalOrbitType : Specs.GeoEleven.PrincipalType.principalOrbitType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hp hc
  exact principalOrbit_of_below (principalOrbitBelow_all (Module.finrank ℝ F)) hs hp hc

end GeoEleven
