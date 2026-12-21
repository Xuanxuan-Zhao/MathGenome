import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumRealization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumCompactQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TransportLieRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.PeriodNormalization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumFullLattice

open scoped ContDiff Manifold TensorProduct Topology

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace GeoEleven.D02.CompactDatumRealization

open IntegralRootDatum
open Specs.GeoEleven
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.D02.CompactDatumRealization

universe u

/-- A marking with the prescribed exponential kernel identifies the original
lattice with the full period lattice. -/
private theorem markedPeriodLattice
    {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {C Q : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CommGroup Q]
    [TopologicalSpace Q] [ChartedSpace C Q]
    (d : Realification Λ ≃ₗ[ℝ] C)
    (hd : ∀ x : Realification Λ, d x ∈ periodLatticeValue C Q ↔ x ∈ toReal.range) :
    ∃ b : Λ ≃ₗ[ℤ] periodLatticeValue C Q, ∀ l : Λ, (b l : C) = d (toReal l) := by
  let f : Λ →ₗ[ℤ] C := (d.toLinearMap.restrictScalars ℤ).comp toReal
  let j : Λ →ₗ[ℤ] periodLatticeValue C Q :=
    f.codRestrict _ fun x => (hd _).2 ⟨x, rfl⟩
  have hi := (toReal_closedDiscrete (Λ := Λ)).1
  refine ⟨LinearEquiv.ofBijective j ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y h
    exact hi (d.injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨l, hl⟩ := (hd (d.symm y)).1 (by simp [y.property])
    refine ⟨l, Subtype.ext ?_⟩
    change d (toReal l) = (y : C)
    rw [hl, d.apply_symm_apply]

/-- A full period marking transports the smooth character and cocharacter
identifications, including the normalized pairing and the real character forms. -/
private theorem markedCharacters
    {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {C Q : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [CommGroup Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]
    [ConnectedSpace Q] [CompactSpace Q]
    (d : Realification Λ ≃ₗ[ℝ] C)
    (hd : ∀ x : Realification Λ, Specs.GeoEleven.Exponential.expValue (G := Q) (d x) = 1 ↔
      x ∈ toReal.range) :
    ∃ (c : SmoothCocharacterValue C Q ≃+ Λ)
      (a : SmoothCharacterValue C Q ≃+ Module.Dual ℤ Λ),
      (∀ κ : SmoothCocharacterValue C Q, ∀ s : ℝ,
        cocharacterHomValue κ (Circle.exp (2 * Real.pi * s)) =
          Specs.GeoEleven.Exponential.expValue (s • d (toReal (c κ)))) ∧
      (∀ χ : SmoothCharacterValue C Q, ∀ x : Realification Λ,
        realCharacterValue χ (d x) = realRoot (a χ) x) ∧
      (∀ χ κ, characterPairingValue χ κ = a χ (c κ)) := by
  obtain ⟨b, hb⟩ := markedPeriodLattice (Q := Q) d fun x =>
    (PeriodNormalization.memPeriodLattice (E := C) (T := Q) (d x)).trans (hd x)
  obtain ⟨c, a, hc, ha, hp⟩ := PeriodNormalization.latticeIdentifications (E := C) (T := Q)
  let c' := c.trans b.symm.toAddEquiv
  let a' := a.trans b.dualMap.toAddEquiv
  have hbc (κ : SmoothCocharacterValue C Q) : b (c' κ) = c κ := b.apply_symm_apply _
  have hab (χ : SmoothCharacterValue C Q) (l : Λ) : a' χ l = a χ (b l) := rfl
  refine ⟨c', a', ?_, ?_, ?_⟩
  · intro κ s
    rw [hc, ← hb, hbc]
  · intro χ
    have he : (realCharacterValue χ).comp d.toLinearMap = realRoot (a' χ) := by
      let f := Module.Free.chooseBasis ℤ Λ
      apply (f.baseChange ℝ).ext
      intro i
      rw [show f.baseChange ℝ i = toReal (f i) from f.baseChange_apply ℝ i]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hb, (ha χ).1, realRoot_toReal, hab]
    exact LinearMap.congr_fun he
  · intro χ κ
    rw [hab, hbc, (hp χ κ).1]

section Differential

variable {B C G Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace B G] [IsManifold 𝓘(ℝ, B) ∞ G]
  [LieGroup 𝓘(ℝ, B) ∞ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [Group Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]

local notation "𝓑" => 𝓘(ℝ, B)
local notation "𝓒" => 𝓘(ℝ, C)

private theorem differential_eq_of_exp_smul
    {x y : GroupLieAlgebra 𝓑 G}
    (h : ∀ s : ℝ, GeoEleven.Exponential.exp (s • x) = GeoEleven.Exponential.exp (s • y)) :
    x = y := by
  have he : GeoEleven.Exponential.gamma x = GeoEleven.Exponential.gamma y := by
    funext s
    rw [GeoEleven.Exponential.gamma_eq_exp_smul, GeoEleven.Exponential.gamma_eq_exp_smul]
    exact h s
  have hx := (GeoEleven.Exponential.gamma_hasInitialVelocity x).2.2.2
  have hy := (GeoEleven.Exponential.gamma_hasInitialVelocity y).2.2.2
  rw [he] at hx
  exact hx.symm.trans hy

/-- The identity differential of the quotient covering is a Lie equivalence. -/
private noncomputable def coveringDifferential (p : Q →* G)
    (hp : IsLocalDiffeomorph 𝓒 𝓑 ∞ p) :
    GroupLieAlgebra 𝓒 Q ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓑 G := by
  let D := GeoEleven.lieHomDifferential p hp.contMDiff
  let e := hp.mfderivToContinuousLinearEquiv (by simp) (1 : Q)
  let T := tangentSpaceCast 𝓑 (p 1) 1
  have he : (D : GroupLieAlgebra 𝓒 Q → GroupLieAlgebra 𝓑 G) = T ∘ e := by
    funext v
    exact GeoEleven.groupHomDifferential_apply p v
  exact LieEquiv.ofBijective D (he ▸ T.bijective.comp e.bijective)

set_option backward.isDefEq.respectTransparency false in
/-- An embedded Lie group has exactly the exponential directions obtained from
its identity differential. -/
private theorem range_differential_eq_directions (t : Q →* G)
    (ht : GeoEleven.SmoothEmbedding 𝓒 𝓑 t) :
    Set.range (LieGroups.groupHomDifferentialValue (E := C) (F := B) t) =
      ClosedDirections.directionsValue t.range := by
  classical
  let d := LieGroups.groupHomDifferentialValue (E := C) (F := B) t
  let expG := GeoEleven.Exponential.exp (E := B) (G := G)
  let expQ := GeoEleven.Exponential.exp (E := C) (G := Q)
  ext X
  constructor
  · rintro ⟨Y, rfl⟩ s
    exact ⟨expQ (s • Y), (GeoEleven.Exponential.map_exp t ht.1.1 (s • Y)).trans
      (congrArg expG (d.map_smul s Y))⟩
  · intro hX
    choose q hq using hX
    let v : ℕ → ℝ := fun n => (n : ℝ)⁻¹
    have hv : Filter.Tendsto v Filter.atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_nhds_zero_nat
    have hx0 : Filter.Tendsto (fun n => v n • X) Filter.atTop (𝓝 (0 : B)) := by
      simpa only [zero_smul] using hv.smul_const (show B from X)
    have hq0 : Filter.Tendsto (fun n => q (v n)) Filter.atTop (𝓝 (1 : Q)) := by
      apply ht.2.tendsto_nhds_iff.mpr
      have he := ((GeoEleven.Exponential.contMDiff_exp (E := B) (G := G)).continuous.tendsto 0).comp hx0
      change Filter.Tendsto (fun n => t (q (v n))) Filter.atTop (𝓝 (t 1))
      simp only [map_one, hq]
      change Filter.Tendsto (expG ∘ fun n => v n • (show B from X)) Filter.atTop (𝓝 1)
      have h0 : expG 0 = 1 := GeoEleven.Exponential.exp_zero
      rw [← h0]
      exact he
    obtain ⟨g, hg0, _, _, hginv, _, _⟩ := GeoEleven.ExpLocal.exists_localLog (E := B) (G := G)
    obtain ⟨k, hk0, hk1, _, hkinv, hkright, _⟩ := GeoEleven.ExpLocal.exists_localLog (E := C) (G := Q)
    have hkz : k.symm (1 : Q) = 0 := by
      have hh := hkinv hk0
      change k.symm (expQ 0) = 0 at hh
      have he : expQ 0 = 1 := GeoEleven.Exponential.exp_zero
      rwa [he] at hh
    have hkcont : ContinuousAt k.symm (1 : Q) :=
      k.symm.contMDiffOn.continuousOn.continuousAt (k.open_target.mem_nhds hk1)
    have hkd : Filter.Tendsto (fun n => d (k.symm (q (v n)))) Filter.atTop (𝓝 (0 : B)) := by
      have he := (d.continuous.tendsto (k.symm (1 : Q))).comp (hkcont.tendsto.comp hq0)
      change Filter.Tendsto (fun n => d (k.symm (q (v n)))) Filter.atTop
        (𝓝 (d (k.symm (1 : Q)))) at he
      have hd0 : (d (k.symm (1 : Q)) : B) = 0 := by
        calc
          _ = (d 0 : B) := congrArg (fun z : C => (d z : B)) hkz
          _ = 0 := d.map_zero
      have hh := congrArg (fun w : B => 𝓝 w) hd0
      exact hh ▸ he
    have hEventually : ∀ᶠ n in Filter.atTop,
        1 ≤ n ∧ v n • X ∈ g.source ∧ q (v n) ∈ k.target ∧
          d (k.symm (q (v n))) ∈ g.source := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        hx0.eventually (g.open_source.mem_nhds hg0),
        hq0.eventually (k.open_target.mem_nhds hk1),
        hkd.eventually (g.open_source.mem_nhds hg0)] with n hn ha hb hc
      exact ⟨hn, ha, hb, hc⟩
    obtain ⟨n, hn, ha, hb, hc⟩ := hEventually.exists
    have hEq : expG (d (k.symm (q (v n)))) = expG (v n • X) := by
      exact ((GeoEleven.Exponential.map_exp t ht.1.1
        (show GroupLieAlgebra 𝓒 Q from k.symm (q (v n)))).symm).trans
          ((congrArg t (hkright hb)).trans (hq _))
    have he : d (k.symm (q (v n))) = v n • X :=
      (hginv hc).symm.trans ((congrArg g.symm hEq).trans (hginv ha))
    have hvn : v n ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    refine ⟨(v n)⁻¹ • k.symm (q (v n)), ?_⟩
    change d _ = X
    change d ((v n)⁻¹ • (show GroupLieAlgebra 𝓒 Q from k.symm (q (v n)))) = X
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hvn, one_smul]

end Differential

section Product

open LieAlgebra

variable {Z K L : Type*} [LieRing Z] [LieAlgebra ℝ Z]
  [LieRing K] [LieAlgebra ℝ K] [LieRing L] [LieAlgebra ℝ L]

/-- An abelian summand contributes nothing to the derived ideal of a product
with a perfect Lie algebra. -/
private theorem derivedEquivOfProduct
    (e : (Z × K) ≃ₗ⁅ℝ⁆ L)
    (hz : derivedSeries ℝ Z 1 = ⊥) (hk : derivedSeries ℝ K 1 = ⊤) :
    ∃ f : K ≃ₗ⁅ℝ⁆ derivedSeries ℝ L 1, ∀ x, (f x : L) = e (0, x) := by
  let j := e.toLieHom.comp (LieHom.inr ℝ Z K)
  let π := (LieHom.fst ℝ Z K).comp e.symm.toLieHom
  have hj (x : K) : j x ∈ derivedSeries ℝ L 1 :=
    LieIdeal.derivedSeries_map_le (f := j) 1
      (LieIdeal.mem_map (show x ∈ derivedSeries ℝ K 1 from by rw [hk]; exact LieSubmodule.mem_top x))
  let g : K →ₗ⁅ℝ⁆ derivedSeries ℝ L 1 :=
    { j.toLinearMap.codRestrict _ hj with map_lie' := fun {x y} => Subtype.ext (j.map_lie x y) }
  refine ⟨LieEquiv.ofBijective g ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y h
    have hxy := e.injective (congrArg Subtype.val h)
    exact congrArg Prod.snd hxy
  · intro y
    have hy := LieIdeal.derivedSeries_map_le (f := π) 1 (LieIdeal.mem_map (f := π) y.property)
    rw [hz] at hy
    have hy0 : (e.symm (y : L)).1 = 0 := (LieSubmodule.mem_bot _).mp hy
    refine ⟨(e.symm (y : L)).2, Subtype.ext ?_⟩
    change e (0, (e.symm (y : L)).2) = (y : L)
    rw [← hy0, Prod.eta, e.apply_symm_apply]

end Product

section Split

open Specs.GeoEleven.D02.DatumCentralKernel (split)
open DatumSimpleBasesSpecs (corootVector)

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)

private theorem split_sum (x : Realification Λ) :
    ((split D x).1 : Realification Λ) + ((split D x).2 : Realification Λ) = x :=
  (split D).symm_apply_apply x

private theorem realRoot_split (α : D.roots) (x : Realification Λ) :
    realRoot α.val x = restrictRoot D.coroots α.val (split D x).2 := by
  have hz : realRoot α.val ((split D x).1 : Realification Λ) = 0 :=
    LinearMap.mem_ker.mp ((iInf_le (fun a : D.roots => (realRoot a.val).ker) α)
      (split D x).1.property)
  nth_rw 1 [← split_sum D x]
  rw [map_add, hz, zero_add]
  rfl

private theorem split_coroot (α : D.roots) :
    split D (toReal (D.pairing α).val) = (0, corootVector D α) := by
  apply (split D).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = (0 : Realification Λ) + (toReal (D.pairing α).val)
  rw [zero_add]

end Split

section Remarking

variable {B C U G Q T : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace B G] [IsManifold 𝓘(ℝ, B) ∞ G] [LieGroup 𝓘(ℝ, B) ∞ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [Group Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [Group T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ChartedSpace U T] [IsManifold 𝓘(ℝ, U) ∞ T] [LieGroup 𝓘(ℝ, U) ∞ T]

set_option backward.isDefEq.respectTransparency false in
private theorem compareTorusPresentations (q : Q →* G) (t : T →* G)
    (hq : GeoEleven.SmoothEmbedding 𝓘(ℝ, C) 𝓘(ℝ, B) q)
    (ht : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, B) t)
    (h : q.range = t.range) :
    ∃ f : GroupLieAlgebra 𝓘(ℝ, C) Q ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, U) T,
      (∀ x, LieGroups.groupHomDifferentialValue (E := U) (F := B) t (f x) =
        LieGroups.groupHomDifferentialValue (E := C) (F := B) q x) ∧
      (∀ x, Specs.GeoEleven.Exponential.expValue (f x) = 1 ↔
        Specs.GeoEleven.Exponential.expValue x = 1) := by
  let dq := LieGroups.groupHomDifferentialValue (E := C) (F := B) q
  let dt := LieGroups.groupHomDifferentialValue (E := U) (F := B) t
  have hqinj : Function.Injective dq := by
    intro x y hxy
    apply hq.1.2 1
    apply (tangentSpaceCast 𝓘(ℝ, B) (q 1) 1).injective
    exact (GeoEleven.groupHomDifferential_apply q x).symm.trans
      (hxy.trans (GeoEleven.groupHomDifferential_apply q y))
  have htinj : Function.Injective dt := by
    intro x y hxy
    apply ht.1.2 1
    apply (tangentSpaceCast 𝓘(ℝ, B) (t 1) 1).injective
    exact (GeoEleven.groupHomDifferential_apply t x).symm.trans
      (hxy.trans (GeoEleven.groupHomDifferential_apply t y))
  have hR : dq.toLinearMap.range = dt.toLinearMap.range := by
    ext y
    change y ∈ Set.range dq ↔ y ∈ Set.range dt
    rw [show Set.range dq = _ from range_differential_eq_directions q hq,
      show Set.range dt = _ from range_differential_eq_directions t ht, h]
  let f := (LinearEquiv.ofInjective dq.toLinearMap hqinj).trans
    ((LinearEquiv.ofEq _ _ hR).trans (LinearEquiv.ofInjective dt.toLinearMap htinj).symm)
  have hf (x) : dt (f x) = dq x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective dt.toLinearMap htinj).apply_symm_apply
      (LinearEquiv.ofEq _ _ hR (LinearEquiv.ofInjective dq.toLinearMap hqinj x)))
  refine ⟨f, hf, fun x => ?_⟩
  have he := (GeoEleven.Exponential.map_exp t ht.1.1 (f x)).trans
    ((congrArg (GeoEleven.Exponential.exp (G := G) (E := B)) (hf x)).trans
      (GeoEleven.Exponential.map_exp q hq.1.1 x).symm)
  constructor
  · intro hs
    apply hq.2.injective
    rw [← he, hs, map_one, map_one]
  · intro hs
    apply ht.2.injective
    rw [he, hs, map_one, map_one]

end Remarking

section MarkedCartan

open Specs.GeoEleven.D02.DatumCentralKernel (split)
open DatumCompactFormSpecs (periodScalar)
open LieAlgebra

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)

private theorem split_left (z : rootKernel D.roots) : split D z = (z, 0) := by
  apply (split D).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (z : Realification Λ) = (z : Realification Λ) + 0
  rw [add_zero]

private theorem split_right (y : corootSpan D.coroots) : split D y = (0, y) := by
  apply (split D).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (y : Realification Λ) = 0 + (y : Realification Λ)
  rw [zero_add]

variable {K L : Type*} [LieRing K] [LieAlgebra ℝ K] [LieRing L] [LieAlgebra ℝ L]

/-- The Cartan of the semisimple factor maps onto the intersection of the
tangent torus with the derived ideal. -/
private theorem derivedCartan_map
    (A : LieSubalgebra ℝ K) (B : LieSubalgebra ℝ L)
    (j : corootSpan D.coroots ≃ₗ[ℝ] A)
    (e : (rootKernel D.roots × K) ≃ₗ[ℝ] L)
    (f : K ≃ₗ⁅ℝ⁆ derivedSeries ℝ L 1) (hf : ∀ y, (f y : L) = e ((0 : rootKernel D.roots), y))
    (hB : (B : Set L) = Set.range (fun x : Realification Λ =>
      e ((split D x).1, (j (split D x).2 : K)))) :
    A.map f.toLieHom = B.comap (derivedSeries ℝ L 1).incl := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    change (f b : L) ∈ (B : Set L)
    rw [hf, hB]
    obtain ⟨v, hv⟩ := j.surjective ⟨b, hb⟩
    refine ⟨v, ?_⟩
    change e ((split D (v : Realification Λ)).1, (j (split D (v : Realification Λ)).2 : K)) =
      e (0, b)
    rw [split_right D v, ← show (j v : K) = b from congrArg Subtype.val hv]
  · intro hy
    change (y : L) ∈ (B : Set L) at hy
    rw [hB] at hy
    obtain ⟨x, hx⟩ := hy
    obtain ⟨k, rfl⟩ := f.surjective y
    change e ((split D x).1, (j (split D x).2 : K)) = (f k : L) at hx
    rw [hf] at hx
    have hcoord := e.injective hx
    refine ⟨j (split D x).2, (j (split D x).2).property, ?_⟩
    exact congrArg f (congrArg Prod.snd hcoord)

/-- Equality on the semisimple and central summands determines the normalized
complex differential on the whole real torus algebra. -/
private theorem rootDifferential_eq_of_split (α : D.roots)
    (δ : Realification Λ →ₗ[ℝ] ℂ)
    (hZ : ∀ z : rootKernel D.roots, δ z = 0)
    (hA : ∀ y : corootSpan D.coroots,
      δ y = periodScalar * (restrictRoot D.coroots α.val y : ℂ))
    (x : Realification Λ) :
    δ x = periodScalar * (realRoot α.val x : ℂ) := by
  rw [realRoot_split D α x]
  nth_rw 1 [← split_sum D x]
  rw [map_add, hZ, zero_add, hA]

end MarkedCartan

section AdjointCharacters

open C05.Complexification (space)

variable {B C G Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [Group G] [TopologicalSpace G] [ChartedSpace B G] [LieGroup 𝓘(ℝ, B) ∞ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [Group Q] [TopologicalSpace Q] [ChartedSpace C Q]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, B) G

/-- A representation agreeing with the complexified adjoint action on simple
tensors gives exactly the adjoint characters in the realization statement. -/
private def adjointCharacterEquiv
    (t : Q →* G) (ρ : Q →* (space 𝔤 →ₗ[ℂ] space 𝔤))
    (hρ : ∀ q (z : ℂ) (x : 𝔤),
      ρ q (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := B) (t q) x) :
    {χ : SmoothCharacterValue C Q // χ ≠ 0 ∧ characterWeightSpaceValue ρ χ ≠ ⊥} ≃
      AdjointRootCharacters (B := B) (C := C) t := by
  have h (q : Q) : ρ q =
      ((Adjoint.adjointLinearValue (E := B) (t q)).toLinearMap.baseChange ℂ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    exact hρ q
  let e := Equiv.refl (SmoothCharacterValue C Q)
  apply e.subtypeEquiv
  intro χ
  apply and_congr_right
  intro _
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hn⟩
    refine ⟨v, hn, fun q => ?_⟩
    have he : ρ q v = (characterHomValue χ q : ℂ) • v := hv q
    rwa [h q] at he
  · rintro ⟨v, hn, hv⟩
    refine ⟨v, fun q => ?_, hn⟩
    rw [h q]
    exact hv q

end AdjointCharacters

section MatchRoot

open DatumCompactFormSpecs (periodScalar)
variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
  {C Q : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [CommGroup Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]
  [ConnectedSpace Q] [CompactSpace Q]

private theorem character_eq_of_markedDifferential
    (d : Realification Λ ≃ₗ[ℝ] C) (χ : SmoothCharacterValue C Q)
    (α a : Module.Dual ℤ Λ) (ha : ∀ x, realCharacterValue χ (d x) = realRoot a x)
    (hχ : ∀ x, characterDifferentialValue χ (d x) = periodScalar * (realRoot α x : ℂ)) :
    a = α := by
  have hperiod : periodScalar ≠ 0 := by
    unfold periodScalar
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  ext l
  have h := (PeriodNormalization.realCharacterFormula χ (d (toReal l))).2
  have hp : periodScalar = 2 * (Real.pi : ℂ) * Complex.I := by simp [periodScalar]
  rw [← hp] at h
  rw [hχ, ha, realRoot_toReal, realRoot_toReal] at h
  have he := mul_left_cancel₀ hperiod h
  exact_mod_cast he.symm

end MatchRoot

section CoverMarking

variable {Z E B C J K G Q : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Group J] [TopologicalSpace J] [T2Space J] [SecondCountableTopology J]
  [ChartedSpace Z J] [IsManifold 𝓘(ℝ, Z) ∞ J] [LieGroup 𝓘(ℝ, Z) ∞ J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
  [ChartedSpace E K] [IsManifold 𝓘(ℝ, E) ∞ K] [LieGroup 𝓘(ℝ, E) ∞ K]

local notation "𝔧" => GroupLieAlgebra 𝓘(ℝ, Z) J
local notation "𝔨" => GroupLieAlgebra 𝓘(ℝ, E) K
local notation "𝔭" => GroupLieAlgebra 𝓘(ℝ, Z × E) (J × K)

local instance : ChartedSpace (Z × E) (J × K) := prodChartedSpace Z J E K

local instance : LieGroup 𝓘(ℝ, Z × E) ∞ (J × K) := by
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E))

local instance : IsManifold 𝓘(ℝ, Z × E) ∞ (J × K) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E)) J K

private theorem exponential_product_coordinates
    (e : 𝔭 ≃ₗ⁅ℝ⁆ (𝔧 × 𝔨))
    (he : ∀ v, e v =
      (LieGroups.groupHomDifferentialValue (E := Z × E) (F := Z) (MonoidHom.fst J K) v,
       LieGroups.groupHomDifferentialValue (E := Z × E) (F := E) (MonoidHom.snd J K) v))
    (z : 𝔧) (k : 𝔨) :
    Specs.GeoEleven.Exponential.expValue (e.symm (z, k)) =
      (Specs.GeoEleven.Exponential.expValue z, Specs.GeoEleven.Exponential.expValue k) := by
  have hfst : ContMDiff 𝓘(ℝ, Z × E) 𝓘(ℝ, Z) ∞ (MonoidHom.fst J K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, Z × E) 𝓘(ℝ, E) ∞ (MonoidHom.snd J K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have h := he (e.symm (z, k))
  rw [e.apply_symm_apply] at h
  exact Prod.ext
    ((GeoEleven.Exponential.map_exp (MonoidHom.fst J K) hfst _).trans
      (congrArg (Specs.GeoEleven.Exponential.expValue (G := J)) (congrArg Prod.fst h).symm))
    ((GeoEleven.Exponential.map_exp (MonoidHom.snd J K) hsnd _).trans
      (congrArg (Specs.GeoEleven.Exponential.expValue (G := K)) (congrArg Prod.snd h).symm))

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace B G] [IsManifold 𝓘(ℝ, B) ∞ G] [LieGroup 𝓘(ℝ, B) ∞ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [Group Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]

/-- A commuting exponential diagram determines the identity differential of
the marked torus in the group presented by the covering. -/
private theorem torusDifferential_of_exponentialDiagram
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : J × K →* G) (t : Q →* G)
    (hp : ContMDiff 𝓘(ℝ, Z × E) 𝓘(ℝ, B) ∞ p)
    (ht : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, B) ∞ t)
    (d : V →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, C) Q) (m : V →ₗ[ℝ] 𝔭)
    (h : ∀ x, t (Specs.GeoEleven.Exponential.expValue (d x)) =
      p (Specs.GeoEleven.Exponential.expValue (m x)))
    (x : V) :
    LieGroups.groupHomDifferentialValue (E := C) (F := B) t (d x) =
      LieGroups.groupHomDifferentialValue (E := Z × E) (F := B) p (m x) := by
  apply differential_eq_of_exp_smul
  intro s
  calc
    _ = t (Specs.GeoEleven.Exponential.expValue (d (s • x))) := by
      rw [map_smul, GeoEleven.Exponential.map_exp t ht, map_smul]
    _ = p (Specs.GeoEleven.Exponential.expValue (m (s • x))) := h _
    _ = _ := by rw [map_smul, GeoEleven.Exponential.map_exp p hp, map_smul]

/-- In the product coordinates on the covering group, the derivative of its
projection transports both summands of the marked torus. -/
private theorem coveringTorusCoordinates
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : J × K →* G) (t : Q →* G)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, Z × E) 𝓘(ℝ, B) ∞ p)
    (ht : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, B) ∞ t)
    (d : V →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, C) Q)
    (m : V →ₗ[ℝ] (𝔧 × 𝔨))
    (h : ∀ x, t (Specs.GeoEleven.Exponential.expValue (d x)) =
      p (Specs.GeoEleven.Exponential.expValue (m x).1,
         Specs.GeoEleven.Exponential.expValue (m x).2)) :
    ∃ e : (𝔧 × 𝔨) ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, B) G,
      ∀ x, LieGroups.groupHomDifferentialValue (E := C) (F := B) t (d x) = e (m x) := by
  obtain ⟨k, hk⟩ := GeoEleven.exists_lieEquivProd (E := Z) (G := J) (F := E) (H := K)
  let e := k.symm.trans (coveringDifferential p hp)
  refine ⟨e, fun x => ?_⟩
  let n := k.symm.toLinearEquiv.toLinearMap.comp m
  change LieGroups.groupHomDifferentialValue t (d x) =
    LieGroups.groupHomDifferentialValue p (n x)
  apply torusDifferential_of_exponentialDiagram p t hp.contMDiff ht d n _ x
  intro v
  change t (Specs.GeoEleven.Exponential.expValue (d v)) =
    p (Specs.GeoEleven.Exponential.expValue (k.symm (m v)))
  rw [← Prod.eta (m v), exponential_product_coordinates k hk]
  exact h v

end CoverMarking

section RootTransport

open DatumCompactFormSpecs (periodScalar)
open DatumSimpleBasesSpecs (corootVector)
open C05.AdjointWeights (complexSubalgebra)
open C05.Complexification (space)
open C05.ComplexLieBaseChange (mapEquiv)
open C05.RealRootComparison (cartanPoint)
open Specs.GeoEleven.D02.TransportLieRoots
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
  {K L : Type*} [LieRing K] [LieAlgebra ℝ K] [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℂ (space K)] [FiniteDimensional ℂ (space L)]

/-- Both the marked root evaluation and the full-turn coroot vector survive
the same Cartan transport. -/
private theorem normalizedCartanTransport
    (e : K ≃ₗ⁅ℝ⁆ L) (A : LieSubalgebra ℝ K) (B : LieSubalgebra ℝ L)
    (h : (complexSubalgebra A).map (mapEquiv e).toLieHom = complexSubalgebra B)
    (g : A ≃ₗ[ℝ] B) (hg : ∀ y, (g y : L) = e y)
    (htransport : TransportsRoots (mapEquiv e) (complexSubalgebra A) (complexSubalgebra B) h)
    (j : corootSpan D.coroots ≃ₗ[ℝ] A) (r : D.roots ≃ rootSet_value (complexSubalgebra A))
    (hroot : ∀ (α : D.roots) (y : corootSpan D.coroots),
      (r α).val (cartanPoint A 1 (j y)) = periodScalar * (restrictRoot D.coroots α.val y : ℂ))
    (hcoroot : ∀ α : D.roots, cartanPoint A 1 (j (corootVector D α)) =
      periodScalar • coroot_value (complexSubalgebra A) (r α).val) :
    ∃ s : D.roots ≃ rootSet_value (complexSubalgebra B),
      (∀ (α : D.roots) (y : corootSpan D.coroots),
        (s α).val (cartanPoint B 1 (g (j y))) = periodScalar * (restrictRoot D.coroots α.val y : ℂ)) ∧
      (∀ α : D.roots, cartanPoint B 1 (g (j (corootVector D α))) =
        periodScalar • coroot_value (complexSubalgebra B) (s α).val) := by
  let c := (mapEquiv e).ofSubalgebras (complexSubalgebra A) (complexSubalgebra B) h
  have hpoint (y : A) : c (cartanPoint A 1 y) = cartanPoint B 1 (g y) := by
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] e (y : K) = (1 : ℂ) ⊗ₜ[ℝ] (g y : L)
    rw [hg]
  obtain ⟨R, hR⟩ := htransport.roots
  let s := r.trans R
  have hs (α : D.roots) : (s α).val =
      transportWeight (mapEquiv e) (complexSubalgebra A) (complexSubalgebra B) h (r α).val :=
    hR (r α)
  refine ⟨s, ?_, ?_⟩
  · intro α y
    rw [hs, ← hpoint]
    change (r α).val (c.symm (c (cartanPoint A 1 (j y)))) = _
    rw [c.symm_apply_apply, hroot]
  · intro α
    rw [← hpoint, hcoroot, map_smul, hs]
    exact congrArg (periodScalar • ·) (htransport.coroot (r α).val)

end RootTransport

open Specs.GeoEleven.D02.DatumCentralKernel (split)
open DatumCompactFormSpecs (periodScalar)
open DatumSimpleBasesSpecs (corootVector)
open C05.AdjointWeights (complexSubalgebra)
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (mapEquiv map)
open C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

open private map_complexSubalgebra maximalToral_map
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumCompactFactor
open private scalarExtension_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the semisimple Cartan marking and combine it with the exact
period marking of the quotient torus. -/
private theorem realizationOfCoverCoordinates
    {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    {B C G Q : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace B G] [IsManifold 𝓘(ℝ, B) ∞ G] [LieGroup 𝓘(ℝ, B) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [CommGroup Q] [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    [ChartedSpace C Q] [IsManifold 𝓘(ℝ, C) ∞ Q] [LieGroup 𝓘(ℝ, C) ∞ Q]
    {Lk : Type*} [LieRing Lk] [LieAlgebra ℝ Lk] [FiniteDimensional ℝ Lk]
    (t : Q →* G) (ht : GeoEleven.SmoothEmbedding 𝓘(ℝ, C) 𝓘(ℝ, B) t)
    (hT : TorusDefs.IsMaximalTorusValue t.range)
    (d : Realification Λ ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, C) Q)
    (hd : ∀ x, Specs.GeoEleven.Exponential.expValue (d x) = 1 ↔ x ∈ toReal.range)
    (A : LieSubalgebra ℝ Lk) (j : corootSpan D.coroots ≃ₗ[ℝ] A)
    (hss : LieAlgebra.radical ℝ Lk = ⊥)
    (rK : D.roots ≃ rootSet_value (complexSubalgebra A))
    (hrootK : ∀ (α : D.roots) (y : corootSpan D.coroots),
      (rK α).val (cartanPoint A 1 (j y)) = periodScalar * (restrictRoot D.coroots α.val y : ℂ))
    (hcorootK : ∀ α : D.roots, cartanPoint A 1 (j (corootVector D α)) =
      periodScalar • coroot_value (complexSubalgebra A) (rK α).val) :
    let Lg := GroupLieAlgebra 𝓘(ℝ, B) G
    let S := LieAlgebra.derivedSeries ℝ Lg 1
    ∀ (e' : (rootKernel D.roots × Lk) ≃ₗ[ℝ] Lg) (g : Lk ≃ₗ⁅ℝ⁆ S),
      (∀ y, (g y : Lg) = e' (0, y)) →
      (∀ x, LieGroups.groupHomDifferentialValue (E := C) (F := B) t (d x) =
        e' ((split D x).1, (j (split D x).2 : Lk))) →
      (∀ z, e' (z, 0) ∈ LieAlgebra.center ℝ Lg) → realizationFor D := by
  classical
  letI := D.free
  letI := D.finite
  let V := Realification Λ
  intro Lg S e' g hg' hcoords hcenter
  let U := t.range
  obtain ⟨M, hM, hMZ, atU, lU, hU, eU, heU, core, ρ, hρ, i, hi, rU, hrU, hzU, _⟩ :=
    GeoEleven.C05.CompactRootSpaces.compactRootSpaces (E := B) (G := G) U hT
  let N : Submodule ℝ B := M.toSubmodule
  letI : CommGroup U := { Subgroup.toGroup U with mul_comm := hT.1.2.2 }
  letI : ChartedSpace N U := atU
  letI : LieGroup 𝓘(ℝ, N) ∞ U := lU
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : SecondCountableTopology U := hU.2.secondCountableTopology
  letI : NormedAddCommGroup (space Lg) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space Lg) := InnerProductSpace.ofCore core.toCore
  let incl : U →* G := U.subtype
  have hincl : incl.range = U := Subgroup.range_subtype U
  -- Transfer the marking to the embedded subgroup atlas.
  obtain ⟨b, hb, hbexp⟩ := compareTorusPresentations t incl ht hU hincl.symm
  let dU := d.trans b
  have hdU (x : V) : Specs.GeoEleven.Exponential.expValue (dU x) = 1 ↔ x ∈ toReal.range :=
    (hbexp (d x)).trans (hd x)
  let dt := LieGroups.groupHomDifferentialValue (E := N) (F := B) incl
  have hcoord (x : V) : dt (dU x) = e' ((split D x).1, (j (split D x).2 : Lk)) :=
    (hb (d x)).trans (hcoords x)
  have hMrange : (M : Set Lg) = Set.range dt := by
    rw [hM, range_differential_eq_directions incl hU, hincl]
  have hMcoord : (M : Set Lg) = Set.range (fun x : V =>
      e' ((split D x).1, (j (split D x).2 : Lk))) := by
    rw [hMrange]
    simp only [← hcoord]
    exact (dU.surjective.range_comp dt).symm
  -- The semisimple Cartan is the intersection with the derived ideal.
  let P := M.comap S.incl
  let H := complexSubalgebra P
  have hAP : A.map g.toLieHom = P := derivedCartan_map D A M j e' g hg' hMcoord
  have hcomplex : (complexSubalgebra A).map (mapEquiv g).toLieHom = H :=
    map_complexSubalgebra g A P hAP
  have htoral : Specs.LieAlgebrasAndRepresentations.MaximalTori.IsMaximalToral_value H := by
    obtain ⟨M', hM', _, _, _, _, ht', _⟩ :=
      GeoEleven.C05.AdjointWeights.adjointWeights (E := B) (G := G) U hT
    have hEq : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
    subst M'
    exact ht'
  have htoralK : Specs.LieAlgebrasAndRepresentations.MaximalTori.IsMaximalToral_value
      (complexSubalgebra A) := by
    have h := maximalToral_map (mapEquiv g).symm H htoral
    have heq : H.map (mapEquiv g).symm.toLieHom = complexSubalgebra A := by
      rw [← hcomplex]
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        change (mapEquiv g).symm (mapEquiv g y) ∈ complexSubalgebra A
        rwa [LieEquiv.symm_apply_apply]
      · intro hx
        exact ⟨mapEquiv g x, ⟨x, hx, rfl⟩, (mapEquiv g).symm_apply_apply x⟩
    exact heq ▸ h
  letI : FiniteDimensional ℝ Lg := inferInstanceAs (FiniteDimensional ℝ B)
  have hsK : LieAlgebrasAndRepresentations.IsSemisimple ℂ (space Lk) :=
    LieAlgebrasAndRepresentations.semisimple_complexification Lk hss
  obtain ⟨_, _, _, _, _, _, _, hsG⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := B) (G := G)
  have htransport := GeoEleven.TransportLieRoots.transportsComplexifiedRoots
    hsK hsG g (complexSubalgebra A) H hcomplex htoralK htoral
  let gA := (g.ofSubalgebras A P hAP).toLinearEquiv
  obtain ⟨s, hs, hcoroot⟩ := normalizedCartanTransport D g A P hcomplex gA
    (fun _ => rfl) htransport j rK hrootK hcorootK
  let rep := Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentation ρ
  let bU := adjointCharacterEquiv (B := B) (C := N) incl rep hρ
  let r := s.trans (rU.symm.trans bU)
  have hrv (α : D.roots) : (r α).val = (rU.symm (s α)).val := rfl
  have hEval (χ : {χ : SmoothCharacterValue N U //
      χ ≠ 0 ∧ characterWeightSpaceValue rep χ ≠ ⊥}) (y : P) :
      (rU χ).val (cartanPoint P 1 y) =
        characterDifferentialValue χ.val (eU.symm ⟨(y : S), y.property⟩) := by
    let yM : M := ⟨(y : S), y.property⟩
    let yH := cartanPoint P 1 y
    have hi' : i yH = (1 : ℂ) ⊗ₜ[ℝ] yM :=
      scalarExtension_injective M.incl Subtype.val_injective ((hi yH).trans rfl)
    change (rU χ).val yH = characterDifferentialValue χ.val (eU.symm yM)
    rw [show (rU χ).val yH = complexCharacterDifferentialValue χ.val
      ((eU.symm.toLinearMap.baseChange ℂ) (i yH)) from LinearMap.congr_fun (hrU χ) yH]
    rw [hi', LinearMap.baseChange_tmul, GeoEleven.complexCharacterDifferential_tmul, one_mul]
    rfl
  have hcompare (α : D.roots) (y : P) (x : V) (hx : ((y : S) : Lg) = dt (dU x)) :
      (s α).val (cartanPoint P 1 y) = characterDifferentialValue (r α).val (dU x) := by
    let χ := rU.symm (s α)
    have h := hEval χ y
    rw [rU.apply_symm_apply] at h
    rw [hrv]
    change _ = characterDifferentialValue χ.val (dU x)
    rw [h]
    congr 1
    apply eU.injective
    apply Subtype.ext
    rw [eU.apply_symm_apply, heU]
    exact hx
  have hdiff (α : D.roots) (x : V) :
      characterDifferentialValue (r α).val (dU x) =
        periodScalar * (realRoot α.val x : ℂ) := by
    apply rootDifferential_eq_of_split D α
      ((characterDifferentialValue (r α).val).toLinearMap.comp dU.toLinearMap) _ _ x
    · intro z
      let v : LieAlgebra.center ℝ Lg := ⟨e' (z, 0), hcenter z⟩
      have hv : (v : Lg) = dt (dU (z : V)) := by
        rw [hcoord, split_left D z, map_zero]
        rfl
      have heq : eU.symm ⟨(v : Lg), hMZ v.property⟩ = dU (z : V) := by
        apply eU.injective
        apply Subtype.ext
        rw [eU.apply_symm_apply, heU]
        exact hv
      change characterDifferentialValue (r α).val (dU (z : V)) = 0
      rw [hrv, ← heq]
      exact hzU (rU.symm (s α)) v
    · intro y
      have hy : (((gA (j y)) : S) : Lg) = dt (dU (y : V)) := by
        rw [hcoord, split_right D y]
        exact hg' (j y)
      exact (hcompare α (gA (j y)) y hy).symm.trans (hs α y)
  have hcoro (α : D.roots) :
      ofReal Lg (dt (dU (toReal (D.pairing α).val))) =
        periodScalar • map S.incl (coroot_value H (s α).val : space S) := by
    rw [hcoord, split_coroot D α, ← hg']
    have h := congrArg (fun h : H => map S.incl (h : space S)) (hcoroot α)
    change ofReal Lg (g (j (corootVector D α)) : Lg) =
      map S.incl (periodScalar • (coroot_value H (s α).val : space S)) at h
    rwa [map_smul] at h
  obtain ⟨c, a, hturn, ha, hpair⟩ := markedCharacters (Q := U) (C := N) dU hdU
  refine ⟨B, N, G, U, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, atU, inferInstance, lU, inferInstance, inferInstance,
    incl, M, dU, hU, ?_, hMrange, c, a, r, s, hdU, hturn, ha, hpair,
    ?_, hdiff, hcompare, hcoro⟩
  · rwa [hincl]
  · intro α
    exact character_eq_of_markedDifferential dU (r α).val α.val (a (r α).val) (ha _) (hdiff α)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Realize the datum on the compact central quotient and its maximal torus. -/
theorem realization :
    Specs.GeoEleven.D02.CompactDatumRealization.realizationType.{u} := by
  classical
  intro Λ _ _ D
  letI := D.finite
  let V := Realification Λ
  letI := Specs.GeoEleven.VectorGroup.basisNormValue V
  letI := Specs.GeoEleven.VectorGroup.basisNormedSpaceValue V
  letI := Specs.GeoEleven.VectorGroup.chartedSpaceValue V
  let Z := rootKernel D.roots
  letI := Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  let lattice : Subgroup (Multiplicative V) := toReal.range.toAddSubgroup.toSubgroup
  let Q := Multiplicative V ⧸ lattice
  obtain ⟨E, K, nE, sE, fE, gK, topK, t2K, scK, connK, simpK, atK, mK, lK, compK, rest⟩ :=
    GeoEleven.D02.DatumCompactQuotient.realization (Λ := Λ) D
  letI := nE
  letI := sE
  letI := fE
  letI := gK
  letI := topK
  letI := atK
  obtain ⟨hss, T, A, j, _, _, _, _, hroots, rest⟩ := rest
  let F : Submodule ℝ E := A.toSubmodule
  obtain ⟨atT, mT, lT, hbase, eT, heT, _, rest⟩ := rest
  letI : ChartedSpace F T := atT
  letI : IsManifold 𝓘(ℝ, F) ∞ T := mT
  obtain ⟨f, hf, _, _, hcentral, _, _, _, _, _, rest⟩ := rest
  let ΓT := lattice.map f
  let ι : Multiplicative Z × T →* Multiplicative Z × K := (MonoidHom.id _).prodMap T.subtype
  let Γ := ΓT.map ι
  letI := Γ.normal_of_le_center hcentral
  let G := (Multiplicative Z × K) ⧸ Γ
  obtain ⟨ht2G, hscG, hconnG, hcompG, ht2Q, hscQ, hconnQ, hcompQ, rest⟩ := rest
  obtain ⟨B, C, atG, atQ, mG, lG, mQ, lQ, _, hp, _, rest⟩ := rest
  obtain ⟨t, htq, ht, _, hT, d, _, hdexp, hd⟩ := rest
  letI := D.free
  letI : ChartedSpace C Q := atQ
  letI : IsManifold 𝓘(ℝ, C) ∞ Q := mQ
  letI : LieGroup 𝓘(ℝ, C) ∞ Q := lQ
  letI : CompactSpace Q := hcompQ
  letI : ConnectedSpace Q := hconnQ
  letI : T2Space Q := ht2Q
  letI : SecondCountableTopology Q := hscQ
  letI : CompactSpace G := hcompG
  letI : ConnectedSpace G := hconnG
  letI := t2K
  letI := scK
  letI := mK
  letI := lK
  letI := lT
  letI : SecondCountableTopology T := hbase.2.secondCountableTopology
  letI := ht2G
  letI := hscG
  letI := atG
  letI := mG
  letI := lG
  let B₀ := Z × E
  let J := Multiplicative Z
  let p : J × K →* G := QuotientGroup.mk' Γ
  letI : T2Space J := (GeoEleven.VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology J := (GeoEleven.VectorGroup.topology (E := Z)).2
  letI : LieGroup 𝓘(ℝ, Z) ∞ J := GeoEleven.VectorGroup.lieGroup
  letI : IsManifold 𝓘(ℝ, Z) ∞ J := GeoEleven.VectorGroup.isManifold
  letI : ChartedSpace B₀ (J × K) := prodChartedSpace Z J E K
  letI : LieGroup 𝓘(ℝ, B₀) ∞ (J × K) := by
    rw [show 𝓘(ℝ, B₀) = (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) from modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E))
  letI : IsManifold 𝓘(ℝ, B₀) ∞ (J × K) := by
    rw [show 𝓘(ℝ, B₀) = (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) from modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, E)) J K
  have hp' : IsLocalDiffeomorph 𝓘(ℝ, B₀) 𝓘(ℝ, B) ∞ p := by
    rw [show 𝓘(ℝ, B₀) = (𝓘(ℝ, Z).prod 𝓘(ℝ, E)) from modelWithCornersSelf_prod]
    exact hp
  let Lk := GroupLieAlgebra 𝓘(ℝ, E) K
  let Lg := GroupLieAlgebra 𝓘(ℝ, B) G
  let Lz := GroupLieAlgebra 𝓘(ℝ, Z) J
  let mZ := (GeoEleven.VectorGroup.tangentCoordinates (1 : J)).symm.toLinearEquiv.toLinearMap
  let mA := (A.incl.toLinearMap.comp j.toLinearMap)
  let m : V →ₗ[ℝ] (Lz × Lk) := (mZ.prodMap mA).comp (split D).toLinearMap
  -- Exponential naturality identifies the marked torus under the covering.
  have hm (x : V) : t (Specs.GeoEleven.Exponential.expValue (d x)) =
      p (Specs.GeoEleven.Exponential.expValue (m x).1,
         Specs.GeoEleven.Exponential.expValue (m x).2) := by
    rw [hdexp, htq, hf]
    change p (Multiplicative.ofAdd (split D x).1,
      T.subtype (Specs.GeoEleven.Exponential.expValue (eT.symm (j (split D x).2)))) = _
    have hleft : Specs.GeoEleven.Exponential.expValue (m x).1 =
        Multiplicative.ofAdd (split D x).1 := by
      change GeoEleven.Exponential.exp (G := J) (E := Z) (m x).1 = _
      rw [GeoEleven.VectorGroup.exp_eq (E := Z)]
      exact congrArg Multiplicative.ofAdd
        ((GeoEleven.VectorGroup.tangentCoordinates (1 : J)).apply_symm_apply _)
    have hright : T.subtype (Specs.GeoEleven.Exponential.expValue (eT.symm (j (split D x).2))) =
        Specs.GeoEleven.Exponential.expValue (m x).2 := by
      rw [GeoEleven.Exponential.map_exp T.subtype hbase.1.1, ← heT, eT.apply_symm_apply]
      rfl
    rw [hleft, hright]
  obtain ⟨e, he⟩ := coveringTorusCoordinates p t hp' ht.1.1 d.toLinearMap m hm
  have hz : LieAlgebra.derivedSeries ℝ Lz 1 = ⊥ := by
    change ⁅(⊤ : LieIdeal ℝ Lz), (⊤ : LieIdeal ℝ Lz)⁆ = ⊥
    rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ y _
    exact GeoEleven.VectorGroup.bracket_eq_zero (E := Z) x y
  have hk : LieAlgebra.derivedSeries ℝ Lk 1 = ⊤ :=
    GeoEleven.D02.SemisimpleAlgebra.semisimple_perfect ℝ Lk hss
  -- The vector factor is central and the compact semisimple factor is perfect.
  obtain ⟨g, hg⟩ := derivedEquivOfProduct e hz hk
  let e' := ((GeoEleven.VectorGroup.tangentCoordinates (1 : J)).symm.toLinearEquiv.prodCongr
    (LinearEquiv.refl ℝ Lk)).trans e.toLinearEquiv
  have hg' (x : Lk) : (g x : Lg) = e' (0, x) := by
    change (g x : Lg) = e (mZ 0, x)
    rw [hg, map_zero]
  have hcenter (z : Z) : e' (z, 0) ∈ LieAlgebra.center ℝ Lg := by
    apply (LieModule.mem_maxTrivSubmodule ℝ Lg Lg _).mpr
    intro w
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective w
    change ⁅e (u, v), e (mZ z, 0)⁆ = 0
    rw [← e.map_lie]
    have heq : ⁅(u, v), (mZ z, (0 : Lk))⁆ = 0 := by
      exact Prod.ext (GeoEleven.VectorGroup.bracket_eq_zero u (mZ z)) (lie_zero _)
    rw [heq, map_zero]
  obtain ⟨rK, hrootK, hcorootK⟩ := hroots
  exact realizationOfCoverCoordinates D t ht hT d hd A j hss rK hrootK hcorootK
    e' g hg' (fun x => he x) hcenter

end GeoEleven.D02.CompactDatumRealization
