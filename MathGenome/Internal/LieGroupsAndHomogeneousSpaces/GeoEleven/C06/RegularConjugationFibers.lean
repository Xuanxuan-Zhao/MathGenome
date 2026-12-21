import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RegularConjugationFibers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ConjugacyQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationJacobian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylFaithful
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import Batteries.Tactic.OpenPrivate

open Set Filter Topology
open scoped ContDiff Manifold

namespace GeoEleven.RegularConjugationFibers

open Specs.GeoEleven.RegularConjugationFibers
open Specs.GeoEleven.ClosedDirections (directionsValue)
open Specs.GeoEleven.ConjugationDifferential (conjugationMapValue)
open Specs.GeoEleven.WeylDefs (WeylGroupValue weylGroupMkValue weylTorusActionValue)
open private maximalTorus_map_conj le_centralizerComponent from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ConjugacyQuotient

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section LieGroup

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem mem_fixedSpace (g : G) (X : E) :
    X ∈ fixedSpace (E := E) g ↔ adjointLinear g X = X := by
  change X - adjointLinear g X = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

theorem directions_centralizer : directions_centralizerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ x
  ext X
  change X ∈ directionsValue (E := E) (Subgroup.centralizer ({x} : Set G)) ↔
    (show E from X) ∈ fixedSpace (E := E) x
  rw [mem_fixedSpace]
  let f : G →* G := (MulAut.conj x).toMonoidHom
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  constructor
  · intro h
    obtain ⟨hγ, hzero, _, hderiv⟩ := Exponential.gamma_hasInitialVelocity (G := G) X
    have heq : (f : G → G) ∘ Exponential.gamma (G := G) X = Exponential.gamma X := by
      funext s
      have hExp : Exponential.gamma X s ∈ Subgroup.centralizer ({x} : Set G) :=
        (Exponential.gamma_eq_exp_smul X s).symm ▸ h s
      have hs := Subgroup.mem_centralizer_singleton_iff.mp hExp
      change x * Exponential.gamma X s * x⁻¹ = Exponential.gamma X s
      rw [← hs, mul_assoc, mul_inv_cancel, mul_one]
    have hd := mfderiv_comp_apply_of_eq (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (0 : ℝ)
      (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)) hzero (1 : ℝ)
    rw [heq, hderiv] at hd
    exact hd.symm
  · intro h s
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hD (Y : TangentSpace 𝓘(ℝ, E) (1 : G)) :
        groupHomDifferential (E := E) (F := E) f Y =
          (show TangentSpace 𝓘(ℝ, E) (1 : G) from adjointLinear (E := E) x Y) :=
      (groupHomDifferential_apply f Y).trans rfl
    have hY : adjointLinear (E := E) x (s • (show E from X)) = s • (show E from X) :=
      (map_smul (adjointLinear (E := E) x) s (show E from X)).trans (congrArg (s • ·) h)
    have he : x * Exponential.exp (E := E) (s • X) * x⁻¹ = Exponential.exp (E := E) (s • X) :=
      (Exponential.map_exp f hf (s • X)).trans
        (congrArg (fun Y : TangentSpace 𝓘(ℝ, E) (1 : G) => Exponential.exp Y)
          ((hD (s • X)).trans hY))
    exact ((mul_inv_eq_iff_eq_mul).mp he).symm

private theorem fixedSpace_finrank_conj (a t : G) :
    Module.finrank ℝ (fixedSpace (E := E) (a * t * a⁻¹)) =
      Module.finrank ℝ (fixedSpace (E := E) t) := by
  let A := adjoint (E := E) (G := G)
  have mulApply (b c : G) (X : E) :
      adjointLinear (b * c) X = adjointLinear b (adjointLinear c X) :=
    congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E) X) (A.map_mul b c)
  have invApply (b : G) (X : E) : adjointLinear b⁻¹ (adjointLinear b X) = X := by
    rw [← mulApply, inv_mul_cancel]
    exact congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E) X) A.map_one
  have transport (b c : G) (X : E) (h : X ∈ fixedSpace c) :
      adjointLinear b X ∈ fixedSpace (b * c * b⁻¹) := by
    rw [mem_fixedSpace] at h ⊢
    rw [mulApply, invApply, mulApply, h]
  have hback : a⁻¹ * (a * t * a⁻¹) * (a⁻¹)⁻¹ = t := by simp [← mul_assoc]
  let e : fixedSpace (E := E) t ≃ₗ[ℝ] fixedSpace (E := E) (a * t * a⁻¹) :=
    { toFun := fun X => ⟨adjointLinear a X, transport a t X X.2⟩
      invFun := fun X => ⟨adjointLinear a⁻¹ X, by
        have hX := transport a⁻¹ _ X X.2
        rw [hback] at hX
        exact hX⟩
      left_inv := fun X => Subtype.ext (invApply a X)
      right_inv := fun X => Subtype.ext (by simpa only [inv_inv] using invApply a⁻¹ (X : E))
      map_add' := fun X Y => Subtype.ext (map_add (adjointLinear (E := E) a) (X : E) (Y : E))
      map_smul' := fun r X => Subtype.ext (map_smul (adjointLinear (E := E) a) r (X : E)) }
  exact e.finrank_eq.symm

private theorem torus_le_centralizer {T : Subgroup G} (hT : IsTorus T) (t : T) :
    T ≤ Subgroup.centralizer ({(t : G)} : Set G) := by
  intro x hx
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hT.2.2 (⟨x, hx⟩ : T) t))

theorem preimage_regularValues : preimage_regularValuesType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  obtain ⟨L, hL, _⟩ := ClosedDirections.exists_closedLieSubalgebra (E := E) T hT.1.1.isClosed
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let B : Submodule ℝ E := L.toSubmodule
  have hB : (B : Set E) = directionsValue (E := E) T := hL
  have hspan : Submodule.span ℝ (directionsValue (E := E) T) = B := by
    exact (congrArg (Submodule.span ℝ) hB.symm).trans (Submodule.span_eq B)
  ext p
  obtain ⟨q, t⟩ := p
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  change Module.finrank ℝ (fixedSpace (E := E) (a * (t : G) * a⁻¹)) =
      Module.finrank ℝ (Submodule.span ℝ (directionsValue (E := E) T)) ↔
    (QuotientGroup.mk a, t) ∈ (Set.univ : Set (G ⧸ T)) ×ˢ regularTorus (E := E) T
  rw [fixedSpace_finrank_conj (E := E), hspan]
  simp only [Set.mem_prod, Set.mem_univ, true_and, regularTorus, Set.mem_ofPred_eq, ← hB]
  have hle : B ≤ fixedSpace (E := E) (t : G) := by
    intro X hX
    have hXT : X ∈ directionsValue (E := E) T := hB ▸ hX
    change X ∈ (fixedSpace (E := E) (t : G) : Set E)
    rw [← directions_centralizer]
    exact fun s => torus_le_centralizer hT.1 t (hXT s)
  exact ⟨fun h => congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq hle h.symm).symm,
    fun h => congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) (SetLike.coe_injective h)⟩

theorem centralizerComponent_eq_torus : centralizerComponent_eq_torusType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT t ht
  letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  let C := Subgroup.centralizer ({(t : G)} : Set G)
  have hTC : T ≤ C := torus_le_centralizer hT.1 t
  refine le_antisymm ?_ (le_centralizerComponent hT.1.2.1 hTC)
  obtain ⟨L, hL, c, m, l, hEmb, ⟨e, he⟩, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) C (Set.isClosed_centralizer _)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let A : Submodule ℝ E := L.toSubmodule
  letI := c
  letI := m
  letI := l
  letI : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := C)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := C)
  change (fixedSpace (E := E) (t : G) : Set E) = directionsValue (E := E) T at ht
  let D : Subgroup C := T.subgroupOf C
  obtain ⟨d, _, h1, _, _, hd, _⟩ := ExpLocal.exists_localLog (E := A) (G := C)
  have hnhds : (D : Set C) ∈ 𝓝 (1 : C) := by
    apply Filter.mem_of_superset (d.open_target.mem_nhds h1)
    intro y hy
    let X : A := d.symm y
    let v := Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := A) (F := E) C.subtype X
    have hDX : v ∈ directionsValue (E := E) T := by
      have hv : (e X : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ directionsValue (E := E) C :=
        hL ▸ (e X).property
      have heX : (e X : GroupLieAlgebra 𝓘(ℝ, E) G) = v := he X
      rw [heX, directions_centralizer] at hv
      exact ht ▸ hv
    have hexp := Exponential.map_exp (E := A) (F := E) C.subtype hEmb.1.1 X
    have hxy : Exponential.exp (G := C) (E := A) X = y := hd hy
    change C.subtype (Exponential.exp (G := C) (E := A) X) =
      Exponential.exp (G := G) (E := E) v at hexp
    rw [hxy] at hexp
    change C.subtype y ∈ T
    rw [hexp]
    have hv := hDX 1
    change Exponential.exp (G := G) (E := E) ((1 : ℝ) • v) ∈ T at hv
    rwa [one_smul] at hv
  have hopen := D.isOpen_of_mem_nhds hnhds
  have hle : Subgroup.connectedComponentOfOne C ≤ D :=
    (show IsClopen (D : Set C) from ⟨D.isClosed_of_isOpen hopen, hopen⟩).connectedComponent_subset D.one_mem
  exact (Subgroup.map_mono (f := C.subtype) hle).trans (Subgroup.map_subgroupOf_eq_of_le hTC).le

private theorem range_subtype_eq_directions {H : Subgroup G} (hH : IsClosed (H : Set G))
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [cF : ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    (hi : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (H.subtype : H → G)) :
    let D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (H.subtype : H → G) 1
    (LinearMap.range D.toLinearMap : Set E) = directionsValue (E := E) H := by
  let D : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (H.subtype : H → G) 1
  change (LinearMap.range D.toLinearMap : Set E) = _
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hD (w : TangentSpace 𝓘(ℝ, F) (1 : H)) :
      groupHomDifferential (E := F) (F := E) H.subtype w =
        (show TangentSpace 𝓘(ℝ, E) (1 : G) from
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (H.subtype : H → G) 1 w) :=
    (groupHomDifferential_apply H.subtype w).trans rfl
  apply Set.Subset.antisymm
  · rintro X ⟨w, rfl⟩ s
    have hm := Exponential.map_exp (E := F) (F := E) H.subtype hi.1.1 (s • w)
    have heq := hm.trans (congrArg
      (fun v : TangentSpace 𝓘(ℝ, E) (1 : G) => Exponential.exp v)
      ((hD (s • w)).trans (map_smul D s (show F from w))))
    exact (congrArg (fun g : G => g ∈ H) heq).mp
      (Exponential.exp (G := H) (s • w)).property
  · obtain ⟨L, hL, c, m, l, hEmb, ⟨e, he⟩, _, hsame⟩ :=
      closedSubgroup.{_, _, 0, 0, w} (E := E) H hH
    let A : Submodule ℝ E := L.toSubmodule
    letI : ChartedSpace A H := c
    letI : IsManifold 𝓘(ℝ, A) ∞ H := m
    letI : LieGroup 𝓘(ℝ, A) ∞ H := l
    letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
    letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
    have hs : SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, A) H cF c :=
      hsame (F := F) cF ⟨inferInstance, hi⟩
    obtain ⟨d, hd⟩ := hs
    let j : H → H := d.symm
    have hj (z : H) : j z = z := by
      change d.symm z = z
      have hh := (hd (d.symm z)).symm
      exact hh.trans (d.apply_symm_apply z)
    intro X hX
    have hxL : (show GroupLieAlgebra 𝓘(ℝ, E) G from X) ∈ L := by
      change X ∈ (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G))
      rw [hL]
      exact hX
    let v : GroupLieAlgebra 𝓘(ℝ, A) H := e.symm ⟨X, hxL⟩
    have hv : (e v : GroupLieAlgebra 𝓘(ℝ, E) G) = (show GroupLieAlgebra 𝓘(ℝ, E) G from X) :=
      congrArg Subtype.val (e.apply_symm_apply ⟨X, hxL⟩)
    have hj1 := hj (1 : H)
    have hcomp : (H.subtype : H → G) ∘ j = H.subtype :=
      funext fun z => congrArg (H.subtype : H → G) (hj z)
    let Dinv : A →L[ℝ] F := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) j (1 : H)
    refine ⟨Dinv v, ?_⟩
    have hjSmooth : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, F) ∞ j := d.symm.contMDiff
    have hc := mfderiv_comp_apply_of_eq (1 : H) (hi.1.1.mdifferentiableAt (by simp))
      (hjSmooth.mdifferentiableAt (by simp)) hj1 v
    have hsameDeriv :
        (show E from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) ((H.subtype : H → G) ∘ j) 1 v) =
          (show E from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) 1 v) :=
      congrArg (fun f : H → G => (show E from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) f 1 v)) hcomp
    have hdv : (show E from mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) 1 v) =
        (groupHomDifferential (E := A) (F := E) H.subtype v : E) :=
      (groupHomDifferential_apply (E := A) (F := E) H.subtype v).symm
    exact hc.symm.trans (hsameDeriv.trans (hdv.trans ((he v).symm.trans hv)))

end LieGroup

section Fibers

variable {G : Type*} [Group G] [TopologicalSpace G]
  {T : Subgroup G} (hT : IsMaximalTorus T)

private abbrev Fiber (x : G) := {p : (G ⧸ T) × T // conjugationMapValue T hT p = x}

private theorem fiber_ext {x : G} {u v : Fiber hT x}
    (h : u.val.1 = v.val.1) : u = v := by
  rcases u with ⟨⟨p, s⟩, hp⟩
  rcases v with ⟨⟨q, t⟩, hq⟩
  change p = q at h
  subst q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have he : (MulAut.conj g) (s : G) = (MulAut.conj g) (t : G) := hp.trans hq.symm
  have hst : s = t := Subtype.ext ((MulAut.conj g).injective he)
  subst t
  rfl

private def fiberPoint (t : T) (n : Subgroup.normalizer (T : Set G)) : Fiber hT (t : G) :=
  ⟨(QuotientGroup.mk (n : G), weylTorusActionValue hT.1 (weylGroupMkValue T n⁻¹) t), by
    change (n : G) * ((weylTorusActionValue hT.1 (weylGroupMkValue T n⁻¹) t : T) : G) *
      (n : G)⁻¹ = (t : G)
    rw [show ((weylTorusActionValue hT.1 (weylGroupMkValue T n⁻¹) t : T) : G) =
          (n : G)⁻¹ * (t : G) * ((n : G)⁻¹)⁻¹ from weylTorusAction_mk hT.1 n⁻¹ t]
    simp [← mul_assoc]⟩

private def weylToFiber (t : T) : WeylGroupValue T → Fiber hT (t : G) :=
  Quotient.lift (fiberPoint hT t) fun n m h => by
    apply fiber_ext hT
    apply QuotientGroup.eq.mpr
    change (QuotientGroup.leftRel (T.subgroupOf (Subgroup.normalizer (T : Set G)))) n m at h
    exact (QuotientGroup.leftRel_apply (s := T.subgroupOf (Subgroup.normalizer (T : Set G)))).mp h

private theorem weylToFiber_injective (t : T) : Function.Injective (weylToFiber hT t) := by
  intro u v
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective v
  intro h
  apply QuotientGroup.eq.mpr
  have hp : (QuotientGroup.mk (n : G) : G ⧸ T) = QuotientGroup.mk (m : G) :=
    congrArg (fun p : Fiber hT (t : G) => p.val.1) h
  exact (QuotientGroup.eq (s := T)).mp hp

private theorem conjugationMap_smul (a : G) (p : (G ⧸ T) × T) :
    conjugationMapValue T hT (a • p.1, p.2) =
      a * conjugationMapValue T hT p * a⁻¹ := by
  obtain ⟨p, t⟩ := p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  change (a * g) * (t : G) * (a * g)⁻¹ = a * (g * (t : G) * g⁻¹) * a⁻¹
  simp [mul_inv_rev, mul_assoc]

private def conjugateFiber (a : G) (x : G) :
    Fiber hT x ≃ Fiber hT (a * x * a⁻¹) where
  toFun p := ⟨(a • p.val.1, p.val.2), by rw [conjugationMap_smul, p.property]⟩
  invFun p := ⟨(a⁻¹ • p.val.1, p.val.2), by
    rw [conjugationMap_smul, p.property]
    simp [← mul_assoc] ⟩
  left_inv p := fiber_ext hT (inv_smul_smul a p.val.1)
  right_inv p := fiber_ext hT (smul_inv_smul a p.val.1)

end Fibers

theorem regularTorusFiber : regularTorusFiberType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT t ht
  letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  have hcomponent := centralizerComponent_eq_torus (E := E) T hT t ht
  have hsurj : Function.Surjective (weylToFiber hT t) := by
    rintro ⟨⟨p, s⟩, hp⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    change a * (s : G) * a⁻¹ = (t : G) at hp
    let S := T.map (MulAut.conj a).toMonoidHom
    have hS : IsMaximalTorus S := maximalTorus_map_conj hT a
    have htS : (t : G) ∈ S := ⟨s, s.property, hp⟩
    have hST : S ≤ T := by
      rw [← hcomponent]
      exact le_centralizerComponent hS.1.2.1 (torus_le_centralizer hS.1 ⟨t, htS⟩)
    have ha : a ∈ Subgroup.normalizer (T : Set G) :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mpr (hS.2 T hT.1 hST).symm
    refine ⟨weylGroupMkValue T ⟨a, ha⟩, ?_⟩
    exact fiber_ext hT rfl
  exact ⟨Equiv.ofBijective _ ⟨weylToFiber_injective hT t, hsurj⟩, fun _ => rfl⟩

theorem regularFiber_card : regularFiber_cardType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT x hx
  obtain ⟨t, hxt⟩ := C05.conjugateIntoMaximalTorus (E := E) T hT x
  obtain ⟨a, ha⟩ := isConj_iff.mp hxt.symm
  have ht : t ∈ regularTorus (E := E) T := by
    have hp : (QuotientGroup.mk a, t) ∈ conjugationMapValue T hT ⁻¹' regularValues (E := E) T :=
      show a * (t : G) * a⁻¹ ∈ regularValues (E := E) T from ha.symm ▸ hx
    rw [preimage_regularValues (E := E) T hT] at hp
    exact hp.2
  obtain ⟨e, _⟩ := regularTorusFiber (E := E) T hT t ht
  let e' : WeylGroupValue T ≃ Fiber hT x := ha ▸ e.trans (conjugateFiber hT a (t : G))
  letI := C05.weylGroup_finite (E := E) hT
  exact ⟨Finite.of_equiv _ e', (Nat.card_congr e').symm⟩

theorem regularValues_localDiffeomorph : regularValues_localDiffeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hTclosed : IsClosed (T : Set G) := hT.1.1.isClosed
  letI : LocallyCompactSpace T := hTclosed.locallyCompactSpace
  obtain ⟨ht2, hsc, A, B, _, cT, cQ, mT, lT, mQ, hi, hp, hq,
    _, _, hrange, _, _, hlocal, _⟩ :=
    GeoEleven.ConjugationJacobian.conjugationJacobian (E := E) T hT
  letI := ht2
  letI := hsc
  letI := cT
  letI := cQ
  letI := mT
  letI := lT
  letI := mQ
  refine ⟨A, B, cT, cQ, mT, lT, mQ, hi, hp, hq, ?_⟩
  have hA : (A : Set E) = directionsValue (E := E) T :=
    (congrArg (fun S : Submodule ℝ E => (S : Set E)) hrange).symm.trans
      (range_subtype_eq_directions (F := A) hTclosed hi)
  let q := conjugationMapValue T hT
  have hpoint (p : (G ⧸ T) × T) :
      IsLocalDiffeomorphAt (𝓘(ℝ, B).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞ q p ↔
        q p ∈ regularValues (E := E) T := by
    rw [hlocal p]
    change fixedSpace (E := E) (p.2 : G) = A ↔
      p ∈ q ⁻¹' regularValues (E := E) T
    rw [preimage_regularValues (E := E) T hT]
    exact ⟨fun h => ⟨Set.mem_univ _, (congrArg (fun S : Submodule ℝ E => (S : Set E)) h).trans hA⟩,
      fun h => SetLike.coe_injective (h.2.trans hA.symm)⟩
  intro x
  constructor
  · intro hx p hp
    exact (hpoint p).mpr ((congrArg (fun y : G => y ∈ regularValues (E := E) T) hp).mpr hx)
  · intro hx
    obtain ⟨t, hxt⟩ := C05.conjugateIntoMaximalTorus (E := E) T hT x
    obtain ⟨a, ha⟩ := isConj_iff.mp hxt.symm
    let p : (G ⧸ T) × T := (QuotientGroup.mk a, t)
    have hp : q p = x := ha
    exact (congrArg (fun y : G => y ∈ regularValues (E := E) T) hp).mp ((hpoint p).mp (hx p hp))

end GeoEleven.RegularConjugationFibers
