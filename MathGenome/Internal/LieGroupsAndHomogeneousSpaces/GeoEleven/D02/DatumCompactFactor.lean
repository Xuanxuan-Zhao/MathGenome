import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactFactor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedPeriods
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieIII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.NegativeIntegrationCompact
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTorusClosure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TransportLieRoots

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedPeriods
open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.D02.DatumCompactFactor

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open DatumSerreAlgebraSpecs SerreCartanSpecs DatumCompactFormSpecs
open LieAlgebrasAndRepresentations.Serre LieAlgebrasAndRepresentations.RealForms
open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open _root_.Specs.GeoEleven.C05.Complexification (space)
open _root_.Specs.GeoEleven.C05.ComplexLieBaseChange (mapEquiv)
open _root_.Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open _root_.Specs.LieAlgebrasAndRepresentations
open MaximalTori (IsToral_value IsMaximalToral_value)
open SolvableRadical (IsSemisimple_value)
open RootDecomposition (rootSet_value)
open RootForm (coroot_value)

universe u

private theorem periodScalar_ne_zero : periodScalar ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem radical_eq_bot_of_negative {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L]
    (h : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    LieAlgebra.radical ℝ L = ⊥ := by
  apply (LieAlgebrasAndRepresentations.semisimple_iff_killingForm_nondegenerate ℝ L).mpr
  have left : ∀ x : L, (∀ y : L, killingForm ℝ L x y = 0) → x = 0 := by
    intro x hx
    by_contra hn
    exact (ne_of_lt (h x hn)) (hx x)
  exact ⟨left, fun x hx => left x fun y => (LieModule.traceForm_comm ℝ L L x y).trans (hx y)⟩

private theorem toral_map {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (A : LieSubalgebra ℂ L) (hA : IsToral_value A) :
    IsToral_value (A.map e.toLieHom) := by
  let eA := e.ofSubalgebras A (A.map e.toLieHom) rfl
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := eA.surjective x
    obtain ⟨y, rfl⟩ := eA.surjective y
    change ⁅eA x, eA y⁆ = 0
    rw [← eA.map_lie, hA.1.trivial, map_zero]
  · intro x
    obtain ⟨x, rfl⟩ := eA.surjective x
    change (LieAlgebra.ad ℂ M (e x)).IsSemisimple
    apply (LinearEquiv.isSemisimple_iff (LieAlgebra.ad ℂ L (x : L))
      (LieAlgebra.ad ℂ M (e x)) e.toLinearEquiv ?_).mp (hA.2 x)
    ext y
    exact e.map_lie x y

private theorem maximalToral_map {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (A : LieSubalgebra ℂ L) (hA : IsMaximalToral_value A) :
    IsMaximalToral_value (A.map e.toLieHom) := by
  refine ⟨toral_map e A hA.1, ?_⟩
  intro B hB hAB m hm
  have hback : A ≤ B.map e.symm.toLieHom := by
    intro x hx
    exact ⟨e x, hAB ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hle := hA.2 (toral_map e.symm B hB) hback
  exact ⟨e.symm m, hle ⟨m, hm, rfl⟩, e.apply_symm_apply m⟩

private theorem semisimple_map {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ L] [FiniteDimensional ℂ M]
    (e : L ≃ₗ⁅ℂ⁆ M) (hs : IsSemisimple_value ℂ L) :
    IsSemisimple_value ℂ M := by
  change LieAlgebra.radical ℂ M = ⊥
  apply (LieAlgebrasAndRepresentations.semisimple_iff_killingForm_nondegenerate ℂ M).mpr
  have hn := (LieAlgebrasAndRepresentations.semisimple_iff_killingForm_nondegenerate ℂ L).mp hs
  constructor
  · intro x hx
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← e.map_zero]
    apply congrArg e
    exact hn.1 x fun y => (LieAlgebra.killingForm_of_equiv_apply e x y).symm.trans (hx (e y))
  · intro x hx
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← e.map_zero]
    apply congrArg e
    exact hn.2 x fun y => (LieAlgebra.killingForm_of_equiv_apply e y x).symm.trans (hx (e y))

open _root_.Specs.GeoEleven.C05.ComplexLieBaseChange (map)

private theorem map_complexCartan {M N : Type*} [LieRing M] [LieAlgebra ℂ M]
    [LieRing N] [LieAlgebra ℝ N]
    (e : M ≃ₗ⁅ℂ⁆ space N) (H : LieSubalgebra ℂ M) (A : LieSubalgebra ℝ N)
    (f : H ≃ₗ⁅ℂ⁆ space A) (hf : ∀ x : H, e x = map A.incl (f x)) :
    H.map e.toLieHom = complexSubalgebra A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f ⟨y, hy⟩, (hf ⟨y, hy⟩).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := f.surjective z
    exact ⟨t, t.property, hf t⟩

private theorem extension_incl {L N : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing N] [LieAlgebra ℝ N] (e : L ≃ₗ⁅ℝ⁆ N)
    (C : LieSubalgebra ℝ L) (A : LieSubalgebra ℝ N) (hc : C.map e.toLieHom = A)
    (z : space C) :
    mapEquiv e (map C.incl z) =
      map A.incl (mapEquiv (e.ofSubalgebras C A hc) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul z x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem cartanPoint_injective {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L) : Function.Injective (cartanPoint A 1) := by
  intro x y h
  have hxy : (1 : ℂ) ⊗ₜ[ℝ] (x : L) = (1 : ℂ) ⊗ₜ[ℝ] (y : L) :=
    congrArg Subtype.val h
  apply Subtype.ext
  simpa using (TensorProduct.lid ℝ L).congr_arg
    (congrArg (TensorProduct.map Complex.reLm (LinearMap.id : L →ₗ[ℝ] L)) hxy)

private theorem coroot_span_image {Λ : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    (D : IntegralRootDatum Λ) :
    (corootLatticeValue D).map toReal =
      Submodule.span ℤ (Set.range fun α : D.roots =>
        (corootVector D α : Realification Λ)) := by
  unfold corootLatticeValue
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨α, hα⟩ := D.pairing.surjective ⟨a, ha⟩
    exact ⟨α, congrArg (fun t : D.coroots => toReal t.val) hα⟩
  · rintro ⟨α, rfl⟩
    exact ⟨_, (D.pairing α).property, rfl⟩

private theorem map_complexSubalgebra {L N : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing N] [LieAlgebra ℝ N] (e : L ≃ₗ⁅ℝ⁆ N)
    (C : LieSubalgebra ℝ L) (A : LieSubalgebra ℝ N) (hc : C.map e.toLieHom = A) :
    (complexSubalgebra C).map (mapEquiv e).toLieHom = complexSubalgebra A := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (extension_incl e C A hc z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (mapEquiv (e.ofSubalgebras C A hc)).surjective z
    exact ⟨_, ⟨w, rfl⟩, extension_incl e C A hc w⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem periods_of_marking
    (periods : _root_.Specs.GeoEleven.D02.SimplyConnectedPeriods.simplyConnectedPeriodsType.{0, 0})
    {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ConnectedSpace K] [SimplyConnectedSpace K] [ChartedSpace E K]
    [IsManifold 𝓘(ℝ, E) ∞ K] [LieGroup 𝓘(ℝ, E) ∞ K] [CompactSpace K] :
    let L := GroupLieAlgebra 𝓘(ℝ, E) K
    letI := TangentLie.tangentLieRingValue (E := E) (G := K)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := K)
    ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
      (T : Subgroup K) (A : LieSubalgebra ℝ L)
      (j : corootSpan D.coroots ≃ₗ[ℝ] A)
      (hT : TorusDefs.IsMaximalTorusValue T)
      (hAdir : (A : Set L) = ClosedDirections.directionsValue T)
      (hss : LieAlgebra.radical ℝ L = ⊥)
      (hssCL : IsSemisimple_value ℂ (space L))
      (htH : IsMaximalToral_value (complexSubalgebra A))
      (r : D.roots ≃ rootSet_value (complexSubalgebra A)),
      (∀ α : D.roots, cartanPoint A 1 (j (corootVector D α)) =
        periodScalar • coroot_value (complexSubalgebra A) (r α).val) →
      ∀ y : corootSpan D.coroots, Exponential.expValue (G := K) (j y : L) = 1 ↔
        y.val ∈ (corootLatticeValue D).map toReal := by
  classical
  let L := GroupLieAlgebra 𝓘(ℝ, E) K
  letI := TangentLie.tangentLieRingValue (E := E) (G := K)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := K)
  letI : Module.Finite ℝ L :=
    FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : K)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : K)).injective
  dsimp only
  intro Λ _ _ D T A j hT hAdir hss hssCL htH r hco
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  obtain ⟨A', hA'dir, atlas, lieT, hemb, eT, heT, core, ρ, hρ, c, aT, p, datum,
    rT, q, hker, hc, hp, haT, hdatum, hq, hcompare, hspan⟩ :=
    periods (V := E) (G := K) hss T hT
  have hAA : A' = A := SetLike.coe_injective (hA'dir.trans hAdir.symm)
  subst A'
  let U : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := lieT
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : T2Space T := Topology.IsEmbedding.subtypeVal.t2Space
  let J := LieAlgebra.derivedSeries ℝ L 1
  have hJ : J = ⊤ := by
    simpa only [J, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] using LieAlgebrasAndRepresentations.semisimple_perfect ℝ L hss
  let d : J ≃ₗ⁅ℝ⁆ L := LieEquiv.ofBijective J.incl
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hJ.symm ▸ LieSubmodule.mem_top y⟩, rfl⟩⟩
  letI : FiniteDimensional ℝ J := FiniteDimensional.of_injective d.toLinearEquiv.toLinearMap d.injective
  let B := A.comap J.incl
  have hdA : A.map d.symm.toLieHom = B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change d (d.symm z) ∈ A
      simpa only [d.apply_symm_apply]
    · intro hy
      exact ⟨d y, hy, d.symm_apply_apply y⟩
  let eD := mapEquiv d.symm
  let H := complexSubalgebra A
  let H' := complexSubalgebra B
  have hD : H.map eD.toLieHom = H' := map_complexSubalgebra d.symm A B hdA
  let kD := eD.ofSubalgebras H H' hD
  let aD := d.symm.ofSubalgebras A B hdA
  have hkD (v : A) : kD (cartanPoint A 1 v) = cartanPoint B 1 (aD v) := by
    apply Subtype.ext
    rfl
  have hssJ : IsSemisimple_value ℂ (space J) := semisimple_map eD hssCL
  have htH' : IsMaximalToral_value H' := hD ▸ maximalToral_map eD H htH
  have htransD := _root_.GeoEleven.TransportLieRoots.transportsRoots
    hssCL hssJ eD H H' hD htH htH'
  obtain ⟨F, hF⟩ := htransD.roots
  let s : D.roots ≃ datum.roots := (r.trans F).trans rT.symm
  have hs (α : D.roots) : rT (s α) = F (r α) := rT.apply_symm_apply _
  have hmark (α : D.roots) :
      (eT ((datum.pairing (s α)).val : U) : L) = (j (corootVector D α) : L) := by
    let β := s α
    have hB : q (corootVector datum β) = aD (j (corootVector D α)) := by
      apply cartanPoint_injective B
      calc
        cartanPoint B 1 (q (corootVector datum β)) =
            periodScalar • coroot_value H' (rT β).val := by
          have hh := hcompare.2.1 β
          change cartanPoint B 1 (q (corootVector datum β)) =
            ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) • coroot_value H' (rT β).val at hh
          simpa only [periodScalar, Complex.ofReal_mul, Complex.ofReal_ofNat] using hh
        _ = kD (cartanPoint A 1 (j (corootVector D α))) := by
          rw [hco, map_smul, htransD.coroot, hs, hF]
        _ = _ := hkD _
    have hcoord := hq (corootVector datum β)
    change ((q (corootVector datum β) : J) : L) =
      (eT (p (1 ⊗ₜ[ℤ] (datum.pairing β).val)) : L) at hcoord
    rw [hp, one_smul, hB] at hcoord
    change d (d.symm (j (corootVector D α) : L)) = _ at hcoord
    exact hcoord.symm.trans (d.apply_symm_apply _)
  let iU : U →ₗ[ℤ] L := (A.incl.toLinearMap.comp eT.toLinearMap).restrictScalars ℤ
  let iV : corootSpan D.coroots →ₗ[ℤ] L :=
    (A.incl.toLinearMap.comp j.toLinearMap).restrictScalars ℤ
  let P := PeriodNormalization.periodLatticeValue U T
  let Q : Submodule ℤ (corootSpan D.coroots) := Submodule.span ℤ (Set.range (corootVector D))
  have himages : P.map iU = Q.map iV := by
    have htop : Submodule.span ℤ datum.coroots = ⊤ := hspan
    have htopP : Submodule.map P.subtype ⊤ = P := by simp
    change P.map iU = (Submodule.span ℤ (Set.range (corootVector D))).map iV
    rw [← htopP, ← htop, ← Submodule.map_comp, Submodule.map_span, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨β, hβ⟩ := datum.pairing.surjective ⟨w, hw⟩
      let α := s.symm β
      have heq : s α = β := s.apply_symm_apply β
      refine ⟨corootVector D α, ⟨α, rfl⟩, ?_⟩
      have hh := hmark α
      rw [heq, hβ] at hh
      exact hh.symm
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      exact ⟨_, (datum.pairing (s α)).property, hmark α⟩
  have hperiod (y : corootSpan D.coroots) :
      Exponential.expValue (G := K) (j y : L) = 1 ↔
        y.val ∈ (corootLatticeValue D).map toReal := by
    let z := eT.symm (j y)
    have hz : (eT z : L) = (j y : L) := congrArg Subtype.val (eT.apply_symm_apply _)
    have hfun := _root_.GeoEleven.Exponential.map_exp T.subtype hemb.1.1 z
    rw [← heT, hz] at hfun
    have hu : Function.Injective iU := Subtype.val_injective.comp eT.injective
    have hv : Function.Injective iV := Subtype.val_injective.comp j.injective
    let v : corootSpan D.coroots →ₗ[ℤ] Realification Λ :=
      (corootSpan D.coroots).subtype.restrictScalars ℤ
    have hQ : Q.map v = (corootLatticeValue D).map toReal := by
      change (Submodule.span ℤ (Set.range (corootVector D))).map v = _
      rw [coroot_span_image, Submodule.map_span, ← Set.range_comp]
      rfl
    calc
      Exponential.expValue (G := K) (j y : L) = 1 ↔ Exponential.expValue (G := T) z = 1 := by
        rw [← hfun, ← T.subtype.map_one]
        exact (show Function.Injective (T.subtype : T → K) from Subtype.val_injective).eq_iff
      _ ↔ z ∈ P := (hker z).symm
      _ ↔ iU z ∈ P.map iU := by
        change z ∈ P ↔ z ∈ (P.map iU).comap iU
        rw [Submodule.comap_map_eq_of_injective hu]
      _ ↔ iV y ∈ Q.map iV := by rw [himages, show iU z = iV y from hz]
      _ ↔ y ∈ Q := by
        change y ∈ (Q.map iV).comap iV ↔ y ∈ Q
        rw [Submodule.comap_map_eq_of_injective hv]
      _ ↔ y.val ∈ (corootLatticeValue D).map toReal := by
        rw [← hQ]
        change y ∈ Q ↔ y ∈ (Q.map v).comap v
        rw [Submodule.comap_map_eq_of_injective (f := v) Subtype.val_injective]
  exact hperiod

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem realization_conditional
    (periods : _root_.Specs.GeoEleven.D02.SimplyConnectedPeriods.simplyConnectedPeriodsType.{0, 0}) :
    _root_.Specs.GeoEleven.D02.DatumCompactFactor.realizationType.{u} := by
  classical
  intro Λ _ _ D
  obtain ⟨x, hx⟩ := IntegralRootDatum.exists_regular D
  let x₀ : {x // isRegularValue D x} := ⟨x, hx⟩
  let M := Algebra (cartanMatrixValue D x₀)
  let H₀ := cartanValue D x₀
  obtain ⟨finM, σ, finS, C, j₀, f, fC, r₀, hnegative, hab, hcentral, _, hfC, _, hroot, hcoroot, _⟩ :=
    DatumCompactForm.realization D x₀
  letI : Module.Finite ℂ M := finM
  let S := σ.fixed
  letI : Module.Finite ℝ S := finS
  obtain ⟨E, K, normedE, spaceE, finiteE, groupK, topologyK, hausdorffK,
    secondCountableK, connectedK, simplyConnectedK, atlasK, manifoldK, lieK, ⟨m⟩⟩ :=
    lieIII.{0, 0, 0, 0, u}.1 S
  let L := GroupLieAlgebra 𝓘(ℝ, E) K
  letI := TangentLie.tangentLieRingValue (E := E) (G := K)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := K)
  letI : Module.Finite ℝ L :=
    FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : K)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : K)).injective
  letI compactK : CompactSpace K := NegativeIntegrationCompact.compact_of_negativeKillingForm_integration
    (E := E) (G := K) m.symm hnegative
  have hss : LieAlgebra.radical ℝ L = ⊥ := by
    apply radical_eq_bot_of_negative
    intro y hy
    rw [← LieAlgebra.killingForm_of_equiv_apply m y y]
    exact hnegative (m y) (fun he => hy (m.injective (he.trans m.map_zero.symm)))
  let A : LieSubalgebra ℝ L := C.map m.symm.toLieHom
  let a : C ≃ₗ⁅ℝ⁆ A := m.symm.ofSubalgebras C A rfl
  let j := j₀.trans a.toLinearEquiv
  have hAab : ∀ y ∈ A, ∀ z ∈ A, ⁅y, z⁆ = 0 := by
    rintro y ⟨v, hv, rfl⟩ z ⟨w, hw, rfl⟩
    change ⁅m.symm v, m.symm w⁆ = (0 : L)
    calc
      _ = m.symm ⁅v, w⁆ := (m.symm.map_lie v w).symm
      _ = m.symm 0 := congrArg m.symm (congrArg Subtype.val (hab.trivial ⟨v, hv⟩ ⟨w, hw⟩))
      _ = 0 := m.symm.map_zero
  have hAmax (B : LieSubalgebra ℝ L)
      (hb : ∀ y ∈ B, ∀ z ∈ B, ⁅y, z⁆ = 0) (hle : A ≤ B) : B = A := by
    apply le_antisymm _ hle
    intro y hy
    have hc : m y ∈ C := hcentral (m y) fun t => by
      have ht : m.symm (t : S) ∈ A := ⟨t, t.property, rfl⟩
      have hbr := hb _ (hle ht) y hy
      calc
        ⁅(t : S), m y⁆ = ⁅m (m.symm t), m y⁆ := by rw [m.apply_symm_apply]
        _ = m ⁅m.symm t, y⁆ := (m.map_lie _ _).symm
        _ = m (0 : L) := congrArg m hbr
        _ = 0 := m.map_zero
    exact ⟨m y, hc, m.symm_apply_apply y⟩
  obtain ⟨T, hTexp, hT, hAdir⟩ :=
    _root_.GeoEleven.exists_maximalTorus_exp (E := E) (G := K) A hAab hAmax
  refine ⟨E, K, normedE, spaceE, finiteE, groupK, topologyK, hausdorffK, secondCountableK,
    connectedK, simplyConnectedK, atlasK, manifoldK, lieK, compactK,
    hss, T, A, j, hT, hAdir, hTexp, ?_⟩
  let e : M ≃ₗ⁅ℂ⁆ space L := f.symm.trans (mapEquiv m.symm)
  let b : H₀ ≃ₗ⁅ℂ⁆ space A := fC.symm.trans (mapEquiv a)
  have hmap : H₀.map e.toLieHom = complexSubalgebra A := by
    apply map_complexCartan e H₀ A b
    intro t
    obtain ⟨w, rfl⟩ := fC.surjective t
    change mapEquiv m.symm (f.symm (fC w : M)) =
      map A.incl (mapEquiv a (fC.symm (fC w)))
    rw [hfC, f.symm_apply_apply, fC.symm_apply_apply]
    exact extension_incl m.symm C A rfl w
  let k := e.ofSubalgebras H₀ (complexSubalgebra A) hmap
  have hk (y : corootSpan D.coroots) :
      k (fC (1 ⊗ₜ[ℝ] j₀ y)) = cartanPoint A 1 (j y) := by
    apply Subtype.ext
    change mapEquiv m.symm (f.symm (fC (1 ⊗ₜ[ℝ] j₀ y) : M)) = _
    rw [hfC, f.symm_apply_apply]
    rfl
  have hssM : IsSemisimple_value ℂ M := DatumSerreAlgebra.semisimple D x₀
  have hssCL : IsSemisimple_value ℂ (space L) := semisimple_map e hssM
  have htH₀ : IsMaximalToral_value H₀ := (SerreCartan.cartan_properties D x₀).2.2.1
  have htH : IsMaximalToral_value (complexSubalgebra A) :=
    hmap ▸ maximalToral_map e H₀ htH₀
  have htransport := _root_.GeoEleven.TransportLieRoots.transportsRoots
    hssM hssCL e H₀ (complexSubalgebra A) hmap htH₀ htH
  obtain ⟨r₁, hr₁⟩ := htransport.roots
  let r := r₀.trans r₁
  have hr (α : D.roots) (y : corootSpan D.coroots) :
      (r α).val (cartanPoint A 1 (j y)) =
        periodScalar * (restrictRoot D.coroots α.val y : ℂ) := by
    change (r₁ (r₀ α)).val _ = _
    rw [hr₁, ← hk y]
    change (r₀ α).val (k.symm (k (fC (1 ⊗ₜ[ℝ] j₀ y)))) = _
    rw [k.symm_apply_apply]
    exact hroot α y
  have hco (α : D.roots) :
      cartanPoint A 1 (j (corootVector D α)) =
        periodScalar • coroot_value (complexSubalgebra A) (r α).val := by
    rw [← hk, show (r α).val = _ from hr₁ (r₀ α), ← htransport.coroot, ← map_smul]
    apply congrArg k
    rw [hcoroot, smul_smul, mul_inv_cancel₀ periodScalar_ne_zero, one_smul]
  have hperiod := periods_of_marking periods D T A j hT hAdir hss hssCL htH r hco
  exact ⟨hperiod, r, hr, hco⟩

end GeoEleven.D02.DatumCompactFactor

universe v8_closure_7450e5ba97572eab_u0
theorem _root_.«GeoEleven».«D02».«DatumCompactFactor».«realization» : _root_.«Specs».«GeoEleven».«D02».«DatumCompactFactor».«realizationType».{v8_closure_7450e5ba97572eab_u0} :=
  @_root_.«GeoEleven».«D02».«DatumCompactFactor».«realization_conditional».{v8_closure_7450e5ba97572eab_u0} (@_root_.«GeoEleven».«D02».«SimplyConnectedPeriods».«simplyConnectedPeriods».{0, 0})
