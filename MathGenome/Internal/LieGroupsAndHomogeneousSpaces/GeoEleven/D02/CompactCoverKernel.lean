import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCoverKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedPeriods
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverRootComparison
open scoped ContDiff Manifold TensorProduct
open Function Set

namespace GeoEleven.D02.CompactCoverKernel

open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.D02.CompactCoverKernel
open _root_.Specs.GeoEleven.D02.CoverRootComparison
open _root_.Specs.GeoEleven.ClosedDirections (directionsValue)
open _root_.Specs.GeoEleven.Exponential (expValue gammaValue)
open _root_.Specs.GeoEleven.C05.Complexification (space ofReal)
open _root_.Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open _root_.Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open _root_.Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open _root_.Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open _root_.Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

open private smooth_curve_of_embedding from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedPeriods

private theorem embedded_exp
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (T : Subgroup G) (B : Submodule ℝ E)
    [ChartedSpace B T]
    (hi : GeoEleven.SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, E) (T.subtype : T → G))
    (x : B)
    (hx : LieGroups.groupHomDifferentialValue (E := B) (F := E) T.subtype x ∈
      directionsValue T) :
    (expValue (G := T) x : G) =
      expValue (LieGroups.groupHomDifferentialValue (E := B) (F := E) T.subtype x) := by
  let X := LieGroups.groupHomDifferentialValue (E := B) (F := E) T.subtype x
  let γ := gammaValue (G := G) X
  obtain ⟨hs, hzero, hadd, hv⟩ := GeoEleven.Exponential.gamma_hasInitialVelocity (G := G) X
  have hmem (t : ℝ) : γ t ∈ T := by
    change GeoEleven.Exponential.gamma X t ∈ T
    rw [GeoEleven.Exponential.gamma_eq_exp_smul]
    exact hx t
  let δ : ℝ → T := fun t => ⟨γ t, hmem t⟩
  have hδs := smooth_curve_of_embedding (T.subtype : T → G) hi δ hs
  have hδ0 : δ 0 = 1 := Subtype.ext hzero
  have hδv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, B) δ 0 (1 : ℝ) = x := by
    apply hi.1.2 (1 : T)
    have h := mfderiv_comp_apply_of_eq (0 : ℝ)
      ((hi.1.1 (1 : T)).mdifferentiableAt (by simp))
      ((hδs 0).mdifferentiableAt (by simp)) hδ0 (1 : ℝ)
    exact h.symm.trans (hv.trans (groupHomDifferential_apply (E := B) (F := E) T.subtype x))
  have hδ : OneParameter.HasInitialVelocity x δ :=
    ⟨hδs, hδ0, fun s t => Subtype.ext (hadd s t), hδv⟩
  obtain ⟨hgs, hg0, hga, hgv⟩ :
      OneParameter.HasInitialVelocity x (gammaValue (G := T) x) :=
    Classical.epsilon_spec ⟨δ, hδ⟩
  let i : T → G := T.subtype
  have hγ : OneParameter.HasInitialVelocity X (i ∘ gammaValue x) := by
    refine ⟨hi.1.1.comp hgs, congrArg i hg0, fun s t => congrArg i (hga s t), ?_⟩
    exact (mfderiv_comp_apply_of_eq (0 : ℝ)
      ((hi.1.1 (1 : T)).mdifferentiableAt (by simp))
      ((hgs 0).mdifferentiableAt (by simp)) hg0 (1 : ℝ)).trans
      ((congrArg _ hgv).trans (groupHomDifferential_apply (E := B) (F := E) T.subtype x).symm)
  exact congrFun (GeoEleven.Exponential.gamma_unique _ _ hγ) 1

/-- Both torus charts identify the ambient coroots through the same complex Cartan. -/
private theorem coroot_span_map_eq
    {U L D : Type*} [AddCommGroup U] [Module ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [LieRing D] [LieAlgebra ℝ D]
    [FiniteDimensional ℂ (space D)]
    {Λ : Submodule ℤ U} (B : IntegralRootDatum Λ) (k : U →ₗ[ℝ] L)
    (j : D →ₗ⁅ℝ⁆ L) (C : LieSubalgebra ℝ D)
    (r : B.roots ≃ rootSet_value (complexSubalgebra C))
    (coroot : ∀ α : B.roots,
      ofReal L (k ((B.pairing α).val : U)) =
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
          map j (coroot_value (complexSubalgebra C) (r α).val : space D)) :
    Submodule.map (k.restrictScalars ℤ)
        (Submodule.span ℤ ((↑) '' B.coroots : Set U)) =
      Submodule.span ℤ
        {v : L | ∃ α : rootSet_value (complexSubalgebra C),
          ofReal L v = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
            map j (coroot_value (complexSubalgebra C) α.val : space D)} := by
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨α, hα⟩ := B.pairing.surjective ⟨a, ha⟩
    exact ⟨r α, (congrArg (fun z : B.coroots => ofReal L (k (z.val : U))) hα).symm.trans
      (coroot α)⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨α, rfl⟩ := r.surjective β
    refine ⟨_, ⟨_, (B.pairing α).property, rfl⟩, ?_⟩
    apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
    exact (coroot α).trans hβ.symm

private theorem map_corootLattice
    {U : Type*} [AddCommGroup U] [Module ℝ U] {Λ : Submodule ℤ U}
    (B : IntegralRootDatum Λ) :
    Submodule.map Λ.subtype (corootLatticeValue B) =
      Submodule.span ℤ ((↑) '' B.coroots : Set U) := Submodule.map_span _ _

private theorem radical_eq_bot_of_equiv
    {L S : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieRing S] [LieAlgebra ℝ S] [FiniteDimensional ℝ S]
    (m : L ≃ₗ⁅ℝ⁆ S) (hS : LieAlgebra.radical ℝ S = ⊥) :
    LieAlgebra.radical ℝ L = ⊥ := by
  apply (SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ L).mpr
  have h := (SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ S).mp hS
  constructor
  · intro a ha
    apply m.injective
    rw [map_zero]
    apply h.1
    intro b
    obtain ⟨b, rfl⟩ := m.surjective b
    exact (LieAlgebra.killingForm_of_equiv_apply m a b).trans (ha b)
  · intro b hb
    apply m.injective
    rw [map_zero]
    apply h.2
    intro a
    obtain ⟨a, rfl⟩ := m.surjective a
    exact (LieAlgebra.killingForm_of_equiv_apply m a b).trans (hb a)

section Chart
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local instance : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  TangentLie.tangentLieAlgebraValue (E := E) (G := G)

private abbrev chartInclusion {T : Subgroup G} (g : TorusChart (W := E) T) :
    g.model →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
  g.algebra.incl.toLinearMap.comp g.coordinates.toLinearMap

private theorem ambient_exp_eq_chart_exp {T : Subgroup G} (g : TorusChart (W := E) T)
    (x : g.model) :
    (letI := g.atlas; (expValue (G := T) x : G)) =
      expValue (G := G) (chartInclusion g x) := by
  letI := g.atlas
  change (expValue (G := T) x : G) = expValue (G := G) (g.coordinates x : GroupLieAlgebra 𝓘(ℝ, E) G)
  rw [g.differential]
  apply embedded_exp T g.model g.embedding
  rw [← g.differential, ← g.directions]
  exact (g.coordinates x).property

set_option maxHeartbeats 800000 in
private theorem chart_coroot_span_eq_periods [CompactSpace G] [SimplyConnectedSpace G]
    (hss : LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥)
    (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T)
    (g : TorusChart (W := E) T)
    (B : IntegralRootDatum (g.lattice hT))
    (b : IntegralRootDatum.Realification (g.lattice hT) ≃ₗ[ℝ] g.model)
    [FiniteDimensional ℂ (space (LieAlgebra.derivedSeries ℝ
      (GroupLieAlgebra 𝓘(ℝ, E) G) 1))]
    (hn : g.HasNormalized hT B b) :
    ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      v ∈ Submodule.map ((chartInclusion g).restrictScalars ℤ)
            (Submodule.span ℤ ((↑) '' B.coroots : Set g.model)) ↔
        v ∈ directionsValue T ∧ expValue (G := G) v = 1 := by
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  obtain ⟨A, hA, atlas, grp, hemb, e, he, core, ρ, hρ, c, a, p, datum, r, q,
    hperiod, hc, hp, ha, hr, hq, hcomparison, htop⟩ :=
    SimplyConnectedPeriods.simplyConnectedPeriods (V := E) (G := G) hss T hT
  -- The two inclusions have the same image of exponential directions.
  have hAeq : A = g.algebra := SetLike.coe_injective (hA.trans g.directions.symm)
  subst A
  letI := atlas
  let P : Submodule ℝ E := g.algebra.toSubmodule
  let Λ := PeriodNormalization.periodLatticeValue P T
  let C := g.algebra.comap D.incl
  let i : P →ₗ[ℝ] L := g.algebra.incl.toLinearMap.comp e.toLinearMap
  have hicoroot (α : datum.roots) :
      ofReal L (i ((datum.pairing α).val : P)) =
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
          map D.incl (coroot_value (complexSubalgebra C) (r α).val : space D) := by
    let y := corootVector datum α
    have hy : ((q y : C) : D).val = i ((datum.pairing α).val : P) := by
      refine (hq y).trans (congrArg (fun z => (e z : L)) ?_)
      exact (hp 1 _).trans (one_smul ℝ _)
    have hh := congrArg (fun z : complexSubalgebra C => map D.incl (z : space D))
      (hcomparison.2.1 α)
    have hh' : map D.incl ((1 : ℂ) ⊗ₜ[ℝ] (q y : D)) =
        map D.incl ((2 * (Real.pi : ℂ) * Complex.I) •
          (coroot_value (complexSubalgebra C) (r α).val : space D)) := hh
    rw [map_smul] at hh'
    rw [← hy, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact hh'
  rcases hn with ⟨hn⟩
  rw [coroot_span_map_eq B (chartInclusion g) D.incl C hn.roots hn.coroot,
    ← coroot_span_map_eq datum i D.incl C r hicoroot, ← map_corootLattice datum, htop,
    ← Submodule.map_comp, Submodule.map_top]
  intro v
  constructor
  · rintro ⟨x, rfl⟩
    have hdir : i x ∈ directionsValue T :=
      g.directions ▸ (e (x : P)).property
    have hexp : expValue (G := T) (x : P) = 1 := (hperiod _).mp x.property
    have h := embedded_exp T P hemb (x : P) (by rwa [← he])
    rw [← he] at h
    exact ⟨hdir, h.symm.trans (congrArg Subtype.val hexp)⟩
  · rintro ⟨hv, hvexp⟩
    let y : g.algebra := ⟨v, by change v ∈ (g.algebra : Set L); rwa [g.directions]⟩
    let x := e.symm y
    have hix : i x = v := congrArg Subtype.val (e.apply_symm_apply y)
    have h := embedded_exp T P hemb x (by rwa [← he, show (e x : L) = v from hix])
    have hx : x ∈ Λ := (hperiod x).mpr (Subtype.ext
      (h.trans (by rwa [← he, show (e x : L) = v from hix])))
    exact ⟨⟨x, hx⟩, hix⟩

end Chart

set_option maxHeartbeats 600000 in
private theorem transported_exponential
    {E G V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group P] [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace V P] [IsManifold 𝓘(ℝ, V) ∞ P] [LieGroup 𝓘(ℝ, V) ∞ P]
    {T : Subgroup G} (g : TorusChart (W := E) T)
    (U : Subgroup P) (hClosed : IsClosed (U : Set P)) (hConn : IsConnected (U : Set P))
    (hComm : ∀ x y : U, x * y = y * x)
    (D : GroupLieAlgebra 𝓘(ℝ, V) P →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
    (hBij : BijOn D (directionsValue (E := V) U) (directionsValue (E := E) T)) :
    ∃ f : Multiplicative g.model →* U,
      Surjective f ∧
      ∀ (X : g.model) (v : GroupLieAlgebra 𝓘(ℝ, V) P),
        v ∈ directionsValue (E := V) U → D v = (g.coordinates X : _) →
        (f (Multiplicative.ofAdd X) : P) = expValue (E := V) v := by
  letI := TangentLie.tangentLieRingValue (E := V) (G := P)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := P)
  obtain ⟨L, hL, c, m, grp, hi, ⟨e, he⟩, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := V) U hClosed
  let B : Submodule ℝ V := L.toSubmodule
  letI : ChartedSpace B U := c
  letI : IsManifold 𝓘(ℝ, B) ∞ U := m
  letI : LieGroup 𝓘(ℝ, B) ∞ U := grp
  letI : CommGroup U := { Subgroup.toGroup U with mul_comm := hComm }
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hConn
  letI : T2Space U := Topology.IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let l : B →ₗ[ℝ] _ := L.incl.toLinearMap.comp e.toLinearEquiv.toLinearMap
  have dl (x : B) : l x ∈ directionsValue (E := V) U := hL ▸ (e x).property
  let h : B →ₗ[ℝ] g.model := g.coordinates.symm.toLinearMap.comp
    ((D.comp l).codRestrict g.algebra.toSubmodule (fun x => by
      change D (l x) ∈ (g.algebra : Set (GroupLieAlgebra 𝓘(ℝ, E) G))
      rw [g.directions]
      exact hBij.mapsTo (dl x)))
  have hh (x : B) : (g.coordinates (h x) : _) = D (l x) :=
    congrArg Subtype.val (g.coordinates.apply_symm_apply _)
  have hH : Bijective h := by
    constructor
    · intro a b hab
      apply e.injective
      apply Subtype.ext
      apply hBij.injOn (dl a) (dl b)
      rw [← hh, ← hh, hab]
    · intro y
      have hy : (g.coordinates y : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ directionsValue (E := E) T :=
        g.directions ▸ (g.coordinates y).property
      obtain ⟨x, hx, hxy⟩ := hBij.surjOn hy
      let z : L := ⟨x, by change x ∈ (L : Set _); rwa [hL]⟩
      obtain ⟨a, ha⟩ := e.surjective z
      refine ⟨a, g.coordinates.injective (Subtype.ext ?_)⟩
      rw [hh, show l a = x from congrArg Subtype.val ha, hxy]
  let equiv := LinearEquiv.ofBijective h hH
  obtain ⟨ex, hex, _, hsurj, _⟩ := AbelianExponential.exists_expHom (E := B) (G := U)
  let f := ex.comp (equiv.symm.toLinearMap.toAddMonoidHom.toMultiplicative)
  refine ⟨f, hsurj.comp equiv.symm.surjective, ?_⟩
  intro X v hv hdp
  let a := equiv.symm X
  have ha : h a = X := equiv.apply_symm_apply X
  have hv' : l a = v := hBij.injOn (dl a) hv (by rw [← hh, ha, hdp])
  change (ex (Multiplicative.ofAdd a) : P) = expValue v
  rw [hex, ← hv']
  change (expValue (E := B) (G := U) a : P) = expValue (E := V) (e a : _)
  rw [he]
  exact Exponential.map_exp U.subtype hi.1.1 a

private theorem quotient_by_coroots
    {V P G : Type*} [AddCommGroup V] [Module ℝ V] [Group P] [Group G]
    {Λ : Submodule ℤ V} (B : IntegralRootDatum Λ)
    (U : Subgroup P) (p : P →* G) (f : Multiplicative V →* U)
    (hp : ∀ x : V, p (f (Multiplicative.ofAdd x) : P) = 1 ↔ x ∈ Λ)
    (hk : ∀ x : V, f (Multiplicative.ofAdd x) = 1 ↔
      x ∈ Submodule.span ℤ ((↑) '' B.coroots : Set V))
    (hs : Surjective f) (hU : p.ker ≤ U) :
    ∃ φ : (Multiplicative Λ ⧸ (corootLatticeValue B).toAddSubgroup.toSubgroup) ≃* p.ker,
      ∀ X : Λ, (φ (QuotientGroup.mk (Multiplicative.ofAdd X)) : P) =
        (f (Multiplicative.ofAdd (X : V)) : P) := by
  let r : Multiplicative Λ →* p.ker :=
    { toFun := fun x => ⟨(f (Multiplicative.ofAdd (x.toAdd : V)) : P),
        (hp _).mpr x.toAdd.property⟩
      map_one' := Subtype.ext (congrArg (fun a : U => (a : P)) f.map_one)
      map_mul' := fun x y => Subtype.ext (congrArg (fun a : U => (a : P)) (f.map_mul
        (Multiplicative.ofAdd (x.toAdd : V)) (Multiplicative.ofAdd (y.toAdd : V)))) }
  have hr : Surjective r := by
    intro y
    obtain ⟨x, hx⟩ := hs ⟨(y : P), hU y.property⟩
    have hxΛ : x.toAdd ∈ Λ := (hp _).mp (congrArg (fun z : U => p z) hx |>.trans y.property)
    exact ⟨Multiplicative.ofAdd ⟨x.toAdd, hxΛ⟩, Subtype.ext (congrArg (fun a : U => (a : P)) hx)⟩
  have hker : (corootLatticeValue B).toAddSubgroup.toSubgroup = r.ker := by
    ext x
    change x.toAdd ∈ corootLatticeValue B ↔ r x = 1
    have hmem : x.toAdd ∈ corootLatticeValue B ↔
        (x.toAdd : V) ∈ Submodule.span ℤ ((↑) '' B.coroots : Set V) := by
      rw [← map_corootLattice]
      constructor
      · exact Submodule.mem_map_of_mem
      · rintro ⟨y, hy, he⟩
        exact (Subtype.ext he : y = x.toAdd) ▸ hy
    exact (hmem.trans (hk x.toAdd).symm).trans
      ⟨fun h => Subtype.ext (congrArg (fun a : U => (a : P)) h),
        fun h => Subtype.ext (congrArg (fun a : p.ker => (a : P)) h)⟩
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective r hr), ?_⟩
  intro X
  rfl

universe u v w x

set_option maxHeartbeats 1800000 in
theorem coverKernel_conditional (compareCover : compareCoverType.{u,v,w,x}) :
    coverKernelType.{u,v,w,x} := by
  intro E G F K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    L N Z S A _ _ p mark dp hp hCompl hSemi hSum T TK hT hTK hTKdir U hPre hConn hBij
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI := TangentLie.tangentLieRingValue (E := F) (G := K)
  letI := TangentLie.tangentLieAlgebraValue (E := F) (G := K)
  letI : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ N := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, F) (1 : K)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, F) (1 : K)).injective
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective S.incl.toLinearMap Subtype.val_injective
  letI : FiniteDimensional ℝ Z := FiniteDimensional.of_injective Z.incl.toLinearMap Subtype.val_injective
  letI : FiniteDimensional ℂ (space S) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
  letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  letI : IsManifold 𝓘(ℝ, Z) ∞ A := VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ A := VectorGroup.lieGroup
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  let P := A × K
  let VP := GroupLieAlgebra 𝓘(ℝ, Z × F) P
  let d₁ := LieGroups.groupHomDifferentialValue (E := Z × F) (F := Z) (MonoidHom.fst A K)
  let d₂ := LieGroups.groupHomDifferentialValue (E := Z × F) (F := F) (MonoidHom.snd A K)
  let zCoord (v : VP) : Z := VectorGroup.tangentCoordinatesValue (1 : A) (d₁ v)
  let j : K →* P := MonoidHom.inr A K
  let q := p.comp j
  have hfst : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, Z) ∞ (MonoidHom.fst A K : P → A) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, F) ∞ (MonoidHom.snd A K : P → K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Z × F) ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hq (v : N) : LieGroups.groupHomDifferentialValue q v = (mark v : L) := by
    let dj := LieGroups.groupHomDifferentialValue (E := F) (F := Z × F) j
    have hj₁ : d₁ (dj v) = 0 := by
      have heq := DFunLike.congr_fun (groupHomDifferential_comp j (MonoidHom.fst A K) hj hfst) v
      change LieGroups.groupHomDifferentialValue (E := F) (F := Z)
        ((MonoidHom.fst A K).comp j) v = d₁ (dj v) at heq
      rw [← heq]
      change groupHomDifferential (E := F) (F := Z) ((MonoidHom.fst A K).comp j) v = 0
      rw [groupHomDifferential_apply]
      have hc : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Z) ((MonoidHom.fst A K).comp j : K → A) 1 = 0 :=
        mfderiv_const
      rw [hc, zero_apply, map_zero]
    have hj₂ : d₂ (dj v) = v := by
      have heq := DFunLike.congr_fun (groupHomDifferential_comp j (MonoidHom.snd A K) hj hsnd) v
      change LieGroups.groupHomDifferentialValue (E := F) (F := F) (MonoidHom.id K) v =
        d₂ (dj v) at heq
      rw [← heq, groupHomDifferential_id]
      rfl
    have heq := DFunLike.congr_fun (groupHomDifferential_comp j p hj hp) v
    change _ = dp (dj v) at heq
    rw [heq, hSum, hj₁, hj₂, map_zero]
    exact zero_add _
  obtain ⟨g, k, B, Bk, b, bk, d, roots, hn, hnk, hper, hperk, hd, hroots, hcoroot, hspan⟩ :=
    compareCover (W := E) (G := G) (V := F) (K := K) q mark T TK hT hTK hq hTKdir
  have hComm (a b : U) : a * b = b * a := by
    apply Subtype.ext
    exact Prod.ext (mul_comm _ _) (congrArg Subtype.val
      (hTK.1.2.2 ⟨a.val.2, a.property.2⟩ ⟨b.val.2, b.property.2⟩))
  have hClosed : IsClosed (U : Set P) := isClosed_univ.prod hTK.1.1.isClosed
  obtain ⟨f, hSurj, hf⟩ := transported_exponential g U hClosed hConn hComm
    dp.toLinearMap hBij
  have hNat (v : VP) : p (expValue (E := Z × F) v) = expValue (E := E) (dp v) :=
    Exponential.map_exp p hp v
  have hf₁ (v : VP) : (expValue (E := Z × F) v : P).1 = Multiplicative.ofAdd (zCoord v) :=
    (Exponential.map_exp (MonoidHom.fst A K) hfst v).trans (VectorGroup.exp_eq (d₁ v))
  have hf₂ (v : VP) : (expValue (E := Z × F) v : P).2 = expValue (E := F) (d₂ v) :=
    Exponential.map_exp (MonoidHom.snd A K) hsnd v
  have hw (v : VP) (hv : v ∈ directionsValue (E := Z × F) U) :
      d₂ v ∈ directionsValue (E := F) TK := by
    intro a
    have hx := (hv a).2
    rw [hf₂, map_smul] at hx
    exact hx
  have hd' (x : k.model) : (g.coordinates (d x) : L) = (mark (chartInclusion k x) : L) :=
    (hd x).trans (hq _)
  have hPeriod (X : g.model) : p (f (Multiplicative.ofAdd X) : P) = 1 ↔ X ∈ g.lattice hT := by
    have hX : (g.coordinates X : L) ∈ directionsValue T :=
      g.directions ▸ (g.coordinates X).property
    obtain ⟨v, hv, hvX⟩ := hBij.surjOn hX
    rw [hf X v hv hvX, hNat, hvX, hper]
    have hex := ambient_exp_eq_chart_exp g X
    letI := g.atlas
    change expValue (G := G) (chartInclusion g X) = 1 ↔ expValue (G := T) X = 1
    rw [← hex]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun t : T => (t : G)) h⟩
  letI : FiniteDimensional ℝ (LieAlgebra.derivedSeries ℝ N 1) :=
    FiniteDimensional.of_injective (LieAlgebra.derivedSeries ℝ N 1).incl.toLinearMap Subtype.val_injective
  letI : FiniteDimensional ℂ (space (LieAlgebra.derivedSeries ℝ N 1)) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] (LieAlgebra.derivedSeries ℝ N 1)))
  have hK := chart_coroot_span_eq_periods (radical_eq_bot_of_equiv mark hSemi) TK hTK k Bk bk hnk
  let split := Submodule.prodEquivOfIsCompl Z.toSubmodule S.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr hCompl)
  -- A period in the product has zero vector coordinate and is a period on K.
  have hKernel (X : g.model) : f (Multiplicative.ofAdd X) = 1 ↔
      X ∈ Submodule.span ℤ ((↑) '' B.coroots : Set g.model) := by
    have hX : (g.coordinates X : L) ∈ directionsValue T :=
      g.directions ▸ (g.coordinates X).property
    obtain ⟨v, hv, hvX⟩ := hBij.surjOn hX
    have hExp : f (Multiplicative.ofAdd X) = 1 ↔ expValue (E := Z × F) v = 1 := by
      constructor
      · intro h
        rw [← hf X v hv hvX, h]
        rfl
      · intro h
        exact Subtype.ext ((hf X v hv hvX).trans h)
    rw [hExp, ← hspan]
    constructor
    · intro he
      have hz : zCoord v = 0 := by
        have h := hf₁ v
        rw [he] at h
        exact Multiplicative.ofAdd.injective h.symm
      have h₁ : expValue (E := F) (d₂ v) = 1 := (hf₂ v).symm.trans
        (congrArg Prod.snd he)
      obtain ⟨y, hy, hey⟩ := (hK (d₂ v)).mpr ⟨hw v hv, h₁⟩
      refine ⟨y, hy, g.coordinates.injective (Subtype.ext ?_)⟩
      change chartInclusion k y = d₂ v at hey
      change (g.coordinates (d y) : L) = (g.coordinates X : L)
      rw [hd', hey, ← hvX, hSum]
      change _ = (zCoord v : L) + _
      rw [hz]
      exact (zero_add _).symm
    · rintro ⟨y, hy, rfl⟩
      have hvY : dp v = (g.coordinates (d y) : L) := hvX
      have hcmp : split (zCoord v, mark (d₂ v)) = split (0, mark (chartInclusion k y)) := by
        change (zCoord v : L) + (mark (d₂ v) : L) =
          (0 : Z).val + (mark (chartInclusion k y) : L)
        rw [← hSum, hvY, hd']
        exact (zero_add _).symm
      have hPair := split.injective hcmp
      have hz : zCoord v = 0 := congrArg Prod.fst hPair
      have hs : d₂ v = chartInclusion k y := mark.injective (congrArg Prod.snd hPair)
      have hmem : chartInclusion k y ∈ Submodule.map ((chartInclusion k).restrictScalars ℤ)
            (Submodule.span ℤ ((↑) '' Bk.coroots : Set k.model)) := ⟨y, hy, rfl⟩
      exact Prod.ext ((hf₁ v).trans (congrArg Multiplicative.ofAdd hz))
        (by rw [hf₂, hs]; exact ((hK _).mp hmem).2)
  have hU : p.ker ≤ U := by
    rw [← hPre]
    intro a ha
    change p a ∈ T
    rw [MonoidHom.mem_ker.mp ha]
    exact T.one_mem
  exact ⟨g, B, b, f, hn, hper, hf, hSurj, hPeriod, hKernel,
    quotient_by_coroots B U p f hPeriod hKernel hSurj hU⟩

end

end GeoEleven.D02.CompactCoverKernel

universe v8_closure_3070f3c2f1f015ea_u0 v8_closure_3070f3c2f1f015ea_u1 v8_closure_3070f3c2f1f015ea_u2 v8_closure_3070f3c2f1f015ea_u3
theorem _root_.«GeoEleven».«D02».«CompactCoverKernel».«coverKernel» : _root_.«Specs».«GeoEleven».«D02».«CompactCoverKernel».«coverKernelType».{v8_closure_3070f3c2f1f015ea_u0, v8_closure_3070f3c2f1f015ea_u1, v8_closure_3070f3c2f1f015ea_u2, v8_closure_3070f3c2f1f015ea_u3} :=
  @_root_.«GeoEleven».«D02».«CompactCoverKernel».«coverKernel_conditional».{v8_closure_3070f3c2f1f015ea_u0, v8_closure_3070f3c2f1f015ea_u1, v8_closure_3070f3c2f1f015ea_u2, v8_closure_3070f3c2f1f015ea_u3} (@_root_.«GeoEleven».«D02».«CoverRootComparison».«compareCover».{v8_closure_3070f3c2f1f015ea_u0, v8_closure_3070f3c2f1f015ea_u1, v8_closure_3070f3c2f1f015ea_u2, v8_closure_3070f3c2f1f015ea_u3})
