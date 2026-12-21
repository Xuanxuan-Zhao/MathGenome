import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.QuotientLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.RadicalMaximal
import Mathlib.GroupTheory.GroupAction.ConjAct

noncomputable section

set_option linter.overlappingInstances false

open Set Function
open scoped ContDiff Manifold

namespace GeoEleven.RadicalMaximal

open Specs.GeoEleven.RadicalMaximal
open Specs.GeoEleven.ClosedDirections (directionsValue)

theorem abelianGroup_lieBracket_eq_zero : abelianGroup_lieBracket_eq_zeroType := by
  intro E G _ _ _ _ _ _ _ _ _ _ hcomm x y
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨A, _, hA⟩ := exists_adjoint (E := E) (G := G)
  have hconj (g : G) : Specs.GeoEleven.LieGroups.conjugationValue g = id := by
    funext z
    change g * z * g⁻¹ = z
    rw [hcomm g z, mul_inv_cancel_right]
  have hconst : (A : G → (E →L[ℝ] E)ˣ) = fun _ => 1 := by
    funext g
    apply Units.ext
    rw [hA]
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Specs.GeoEleven.LieGroups.conjugationValue g) (1 : G)) = _
    rw [hconj, mfderiv_id]
    rfl
  have h := adjointDifferential_eq_ad (E := E) A hA x y
  rw [hconst, mfderiv_const] at h
  exact h.symm

section LieGroup

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

private theorem eq_zero_of_exp_smul_eq_one (x : 𝔤)
    (hx : ∀ t : ℝ, Exponential.exp (E := E) (G := G) (t • x) = 1) : x = 0 := by
  have he : Exponential.gamma x = fun _ => 1 := by
    funext t
    exact (Exponential.gamma_eq_exp_smul x t).trans (hx t)
  have hv := (Exponential.gamma_hasInitialVelocity x).2.2.2
  change (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Exponential.gamma x) 0 (1 : ℝ)) = x at hv
  rw [he, mfderiv_const] at hv
  exact hv.symm

private theorem mem_directions_ker_iff
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace F K] [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K]
    (f : G →* K) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : 𝔤) :
    x ∈ directionsValue f.ker ↔ groupHomDifferential (E := E) (F := F) f x = 0 := by
  let D := groupHomDifferential (E := E) (F := F) f
  have he (t : ℝ) :
      f (Exponential.exp (E := E) (G := G) (t • x)) =
        Exponential.exp (E := F) (G := K) (t • D x) := by
    rw [Exponential.map_exp f hf, map_smul]
    rfl
  constructor
  · intro hx
    apply eq_zero_of_exp_smul_eq_one (E := F) (G := K)
    intro t
    exact (he t).symm.trans (hx t)
  · intro hx t
    change f (Exponential.exp (E := E) (G := G) (t • x)) = 1
    rw [he, show D x = 0 from hx, smul_zero, Exponential.exp_zero]

local instance : LieRing 𝔤 := Specs.GeoEleven.TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ 𝔤 := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

private theorem exists_directions_ideal (H : Subgroup G) [H.Normal]
    (hH : IsClosed (H : Set G)) :
    ∃ J : LieIdeal ℝ 𝔤, (J : Set 𝔤) = directionsValue H := by
  obtain ⟨t, s, A, B, _, _, c, d, mH, mQ, lH, lQ, _, hf, i, p, _, hp, _, _, _, _⟩ :=
    exists_quotientLieExactSequence (E := E) H hH
  let := t
  let := s
  let := d
  let := mQ
  let := lQ
  refine ⟨p.ker, Set.ext fun x => ?_⟩
  have h := mem_directions_ker_iff (F := B) (QuotientGroup.mk' H) hf.1 x
  rw [QuotientGroup.ker_mk'] at h
  exact (LieHom.mem_ker.trans ((congrArg (· = 0) (hp x)).to_iff.trans h.symm))

private theorem lie_mem_directions_of_commutator_le
    (H K : Subgroup G) [K.Normal] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hcomm : ⁅H, H⁆ ≤ K) {x y : 𝔤} (hx : x ∈ directionsValue H)
    (hy : y ∈ directionsValue H) : ⁅x, y⁆ ∈ directionsValue K := by
  obtain ⟨L, hL, c, m, l, hinc, ⟨e, he⟩, _, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := m
  let : LieGroup 𝓘(ℝ, A) ∞ H := l
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  -- The quotient of H by its intersection with K is abelian.
  let K' := K.comap H.subtype
  have hK' : IsClosed (K' : Set H) := hK.preimage continuous_subtype_val
  let : K'.Normal := inferInstanceAs ((K.comap H.subtype).Normal)
  have hc : commutator H ≤ K' := by
    rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top, Subgroup.range_subtype]
    exact hcomm
  have : IsMulCommutative (H ⧸ K') :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  obtain ⟨t, s, C, B, _, _, c', d, m', mQ, l', lQ, _, hf, i, p, _, hp, _, _, _, _⟩ :=
    exists_quotientLieExactSequence (E := A) K' hK'
  let := t
  let := s
  let := d
  let := mQ
  let := lQ
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := H ⧸ K')
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := H ⧸ K')
  obtain ⟨v, hv⟩ := e.surjective ⟨x, by change x ∈ (L : Set 𝔤); rwa [hL]⟩
  obtain ⟨w, hw⟩ := e.surjective ⟨y, by change y ∈ (L : Set 𝔤); rwa [hL]⟩
  have hz : p ⁅v, w⁆ = 0 :=
    (p.map_lie v w).trans (abelianGroup_lieBracket_eq_zero (E := B) (G := H ⧸ K')
      mul_comm' (p v) (p w))
  have hd := (mem_directions_ker_iff (E := A) (F := B)
    (QuotientGroup.mk' K') hf.1 ⁅v, w⁆).2 ((hp _).symm.trans hz)
  rw [QuotientGroup.ker_mk'] at hd
  have hbr : (e ⁅v, w⁆ : 𝔤) = ⁅x, y⁆ :=
    (congrArg (fun z : L => (z : 𝔤)) (e.map_lie v w)).trans
      (congrArg₂ (fun a b : L => ((⁅a, b⁆ : L) : 𝔤)) hv hw)
  intro r
  have hr := hd r
  change H.subtype (Exponential.exp (E := A) (G := H) (r • ⁅v, w⁆)) ∈ K at hr
  have hD : Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := A) (F := E)
      H.subtype ⁅v, w⁆ = ⁅x, y⁆ := (he _).symm.trans hbr
  rwa [Exponential.map_exp (E := A) (F := E) H.subtype hinc.1.1, map_smul, hD] at hr

end LieGroup

open scoped commutatorElement in
private theorem commutator_topologicalClosure_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    ⁅H.topologicalClosure, H.topologicalClosure⁆ ≤ ⁅H, H⁆.topologicalClosure := by
  let f : G × G → G := fun p => ⁅p.1, p.2⁆
  have hf : Continuous f :=
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  have hc : IsClosed (f ⁻¹' (↑(⁅H, H⁆.topologicalClosure) : Set G)) :=
    (Subgroup.isClosed_topologicalClosure _).preimage hf
  have hsubset : closure ((H : Set G) ×ˢ (H : Set G)) ⊆
      f ⁻¹' (↑(⁅H, H⁆.topologicalClosure) : Set G) :=
    hc.closure_subset_iff.mpr fun p hp => Subgroup.le_topologicalClosure _ <|
      Subgroup.commutator_mem_commutator hp.1 hp.2
  rw [closure_prod_eq] at hsubset
  exact Subgroup.commutator_le.mpr fun a ha b hb => hsubset (show (a, b) ∈ _ from ⟨ha, hb⟩)

theorem exists_solvableClosureLieIdeal : exists_solvableClosureLieIdealType := by
  intro E G _ _ _ _ _ _ _ _ _ _ N _ hs
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  classical
  let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
  -- Take closures after moving the abstract derived subgroups into G.
  let D (j : ℕ) := (derivedSeries N j).map N.subtype
  let A (j : ℕ) := (D j).topologicalClosure
  let (j : ℕ) : (A j).Normal := by
    let : (D j).Normal := inferInstanceAs (((derivedSeries N j).map N.subtype).Normal)
    exact Subgroup.is_normal_topologicalClosure (D j)
  have hA (j : ℕ) : IsClosed (A j : Set G) := Subgroup.isClosed_topologicalClosure _
  have hcomm (j : ℕ) : ⁅A j, A j⁆ ≤ A (j + 1) := by
    have hD : D (j + 1) = ⁅D j, D j⁆ := by
      dsimp [D]
      rw [Subgroup.map_commutator]
    simpa only [A, hD] using commutator_topologicalClosure_le (D j)
  choose J hJ using fun j => exists_directions_ideal (E := E) (A j) (hA j)
  refine ⟨J 0, ?_, ?_⟩
  · simpa only [A, D, derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype] using hJ 0
  obtain ⟨n, hn⟩ := hs.solvable
  have hAn : A n = ⊥ := by
    change ((derivedSeries N n).map N.subtype).topologicalClosure = ⊥
    rw [hn, Subgroup.map_bot]
    exact SetLike.coe_injective (by rw [Subgroup.coe_topologicalClosure_bot, isClosed_singleton.closure_eq, Subgroup.coe_bot])
  have hJn : J n = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    have hx' : x ∈ directionsValue (⊥ : Subgroup G) := by
      rwa [← hAn, ← hJ]
    have hz := eq_zero_of_exp_smul_eq_one x fun t => Subgroup.mem_bot.mp (hx' t)
    subst x
    exact zero_mem _
  have hstep (j : ℕ) : ⁅J j, J j⁆ ≤ J (j + 1) :=
    (LieSubmodule.lie_le_iff _ _ _).mpr fun x hx y hy => by
      change x ∈ (J j : Set 𝔤) at hx
      change y ∈ (J j : Set 𝔤) at hy
      change ⁅x, y⁆ ∈ (J (j + 1) : Set 𝔤)
      rw [hJ] at hx hy ⊢
      exact lie_mem_directions_of_commutator_le _ _ (hA _) (hA _) (hcomm j) hx hy
  -- The Lie derived series is bounded by the Lie ideals of the closed terms.
  have hseries (j : ℕ) : LieAlgebra.derivedSeriesOfIdeal ℝ 𝔤 j (J 0) ≤ J j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]
      exact (LieSubmodule.mono_lie ih ih).trans (hstep j)
  exact LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff (J 0) n).mpr
    (le_bot_iff.mp (hJn ▸ hseries n)))

theorem connectedSolvableNormal_le_of_radical_le : connectedSolvableNormal_le_of_radical_leType := by
  intro E G _ _ _ _ _ _ _ _ _ _ N H _ _ hconn _ hrad
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨J, hJ, hsol⟩ := exists_solvableClosureLieIdeal (E := E) N
  have hle : J ≤ LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := le_sSup hsol
  let K := N.topologicalClosure
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn.closure
  obtain ⟨L, hL, c, m, l, hinc, ⟨e, he⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) K (Subgroup.isClosed_topologicalClosure _)
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A K := c
  let : IsManifold 𝓘(ℝ, A) ∞ K := m
  let : LieGroup 𝓘(ℝ, A) ∞ K := l
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology ↥(K : Set G))
  let S : Specs.GeoEleven.ImmersedSubgroup.Inclusion A K E G :=
    ⟨K.subtype, Subtype.val_injective, hinc.1.1, hinc.1.2⟩
  have hExp : ∀ v : Specs.GeoEleven.ImmersedSubgroup.algebraImageValue S,
      Exponential.exp (E := E) (G := G) v.val ∈ H := by
    intro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hv
    have hImage : (e w : GroupLieAlgebra 𝓘(ℝ, E) G) = v := (he w).trans hw
    have hvL : v ∈ L := hImage ▸ (e w).property
    have hvJ : v ∈ J := by
      change v ∈ (J : Set _)
      rwa [hJ, ← hL]
    simpa using (hrad (hle hvJ)) (1 : ℝ)
  have hgen := LieI.immersedSubgroup_generated S univ Filter.univ_mem
  apply (Subgroup.le_topologicalClosure N).trans
  change K ≤ H
  rw [← K.range_subtype]
  change S.inclusion.range ≤ H
  rw [← hgen]
  apply (Subgroup.closure_le H).mpr
  rintro _ ⟨v, -, rfl⟩
  exact hExp v

end GeoEleven.RadicalMaximal
