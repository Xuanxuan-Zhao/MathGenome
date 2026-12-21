import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.WeightParity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SpinCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Connected.TotallyDisconnected

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHighestNecessity
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Quaternion IsMulCommutative
open Function Set Topology
open Specs.GeoEleven
open Specs.GeoEleven.QuaternionAction Specs.GeoEleven.QuaternionMatrices
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions Specs.GeoEleven.D03.HighestCharacters
open Specs.GeoEleven.D03.WeightParity
open AN06.Groups

namespace GeoEleven.D03.WeightParity

universe u

noncomputable section

open private recovered_mem recovery_right from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.QuaternionMatrices

private def circleQuaternion : Circle →* UnitQuaternion where
  toFun z := ⟨((z : ℂ) : ℍ), by
    have hn : Quaternion.normSq (((z : ℂ) : ℍ)) = 1 := by
      simpa [Quaternion.normSq_def', Complex.normSq_apply, pow_two] using
        (Complex.normSq_eq_norm_sq (z : ℂ)).trans (by simp)
    rw [Quaternion.normSq_eq_norm_mul_self] at hn
    have hz := (mul_self_inj_of_nonneg (norm_nonneg (((z : ℂ) : ℍ))) zero_le_one).mp
      (hn.trans (one_mul 1).symm)
    exact mem_sphere_zero_iff_norm.mpr hz⟩
  map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp)

private theorem diagonalCircle :
    ∃ δ : Circle →* SU₂, Continuous δ ∧ CompactSpace SU₂ ∧
      ∀ z, subgroupMatrixValValue SU₂ (δ z) = !![(z : ℂ), 0; 0, ((z⁻¹ : Circle) : ℂ)] := by
  obtain ⟨_, _, e, hf, _, he, _⟩ := GeoEleven.QuaternionMatrices.unitQuaternionSU2
  have hq : Continuous circleQuaternion := by
    have h : Continuous (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ) :=
      Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
    exact (h.comp continuous_subtype_val).subtype_mk _
  exact ⟨e.toMonoidHom.comp circleQuaternion, hf.continuous.comp hq,
    Function.Surjective.compactSpace hf.continuous e.surjective, fun z => by
      change subgroupMatrixValValue SU₂ (e (circleQuaternion z)) = _
      rw [he]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [circleQuaternion, quaternionMatrixValue, quaternionEntries, Complex.ext_iff]⟩

private theorem diagonalCentralizer (δ : Circle →* SU₂)
    (hδ : ∀ z, subgroupMatrixValValue SU₂ (δ z) = !![(z : ℂ), 0; 0, ((z⁻¹ : Circle) : ℂ)]) :
    δ.range = Subgroup.centralizer (δ.range : Set SU₂) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm w z]
  · intro U hU
    let A : Mat₂ := subgroupMatrixValValue SU₂ U
    let i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    have hi : (((i⁻¹ : Circle) : ℂ)) = -Complex.I := by
      rw [Circle.coe_inv_eq_conj]
      exact Complex.conj_I
    have hh := Subgroup.mem_centralizer_iff.mp hU (δ i) ⟨i, rfl⟩
    have hM := congrArg (subgroupMatrixValValue SU₂) hh
    rw [map_mul, map_mul, hδ, hi] at hM
    change !![Complex.I, 0; 0, -Complex.I] * A =
      A * !![Complex.I, 0; 0, -Complex.I] at hM
    have h01 : A 0 1 = 0 := by
      have h := congrArg (fun M : Mat₂ => M 0 1) hM
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have h' : (2 * Complex.I) * A 0 1 = 0 := by linear_combination h
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have h10 : A 1 0 = 0 := by
      have h := congrArg (fun M : Mat₂ => M 1 0) hM
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have h' : (2 * Complex.I) * A 1 0 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hq := norm_eq_of_mem_sphere (⟨matrixQuaternionValue A, recovered_mem U⟩ : UnitQuaternion)
    have hn : Complex.normSq (A 0 0) = 1 := by
      have h := congrArg (fun x : ℝ => x * x) hq
      rw [← Quaternion.normSq_eq_norm_mul_self] at h
      simpa [Quaternion.normSq_def', matrixQuaternionValue, h01, Complex.normSq_apply, pow_two] using h
    let z : Circle := ⟨A 0 0, mem_sphere_zero_iff_norm.mpr (by
      rw [Complex.norm_def, hn, Real.sqrt_one])⟩
    have h11 : A 1 1 = star (A 0 0) := by
      have h := congrArg (fun M : Mat₂ => M 1 1) (recovery_right U)
      exact h.symm
    refine ⟨z, (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).injective ?_⟩
    change subgroupMatrixValValue SU₂ (δ z) = A
    rw [hδ]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [z, h01, h10, h11]
    change (((z⁻¹ : Circle) : ℂ)) = star (A 0 0)
    exact Circle.coe_inv_eq_conj z

private theorem maximalTorusImage
    {L G : Type*} [Group L] [TopologicalSpace L] [T1Space L] [IsTopologicalGroup L]
    [Group G] [TopologicalSpace G]
    (p : L →* G) (hp : Continuous p) (hsurj : Surjective p)
    (D : Subgroup L) (hD : TorusDefs.IsTorusValue D)
    (hcentral : D = Subgroup.centralizer (D : Set L))
    (hker : p.ker ≤ D) (hfinite : (p.ker : Set L).Finite) :
    TorusDefs.IsMaximalTorusValue D ∧ TorusDefs.IsMaximalTorusValue (D.map p) ∧
      connectedTorusLift p (D.map p) = D := by
  have centralizes (x : L) (hx : ∀ y ∈ D, p y * p x = p x * p y) : x ∈ D := by
    rw [hcentral, Subgroup.mem_centralizer_iff]
    intro y hy
    let f : L → L := fun y => (y * x) * (x * y)⁻¹
    have hf : Continuous f := (continuous_id.mul continuous_const).mul
      (continuous_const.mul continuous_id).inv
    have hmaps : MapsTo f (D : Set L) (p.ker : Set L) := by
      intro s hs
      change p ((s * x) * (x * s)⁻¹) = 1
      simp [hx s hs]
    have he := hD.2.1.isPreconnected.constant_of_mapsTo hfinite.isDiscrete
      hf.continuousOn hmaps hy D.one_mem
    change (y * x) * (x * y)⁻¹ = (1 * x) * (x * 1)⁻¹ at he
    apply mul_inv_eq_one.mp
    simpa only [one_mul, mul_one, mul_inv_cancel] using he
  have hpre : (D.map p).comap p = D := by
    apply le_antisymm
    · rintro x ⟨y, hy, he⟩
      have hh : y⁻¹ * x ∈ p.ker := by
        change p (y⁻¹ * x) = 1
        simp [he]
      simpa using D.mul_mem hy (hker hh)
    · exact fun x hx => ⟨x, hx, rfl⟩
  have hImage : TorusDefs.IsTorusValue (D.map p) := by
    refine ⟨hD.1.image hp, hD.2.1.image p hp.continuousOn, ?_⟩
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul]
    exact congrArg (fun u : L => p u)
      (congrArg Subtype.val (hD.2.2 ⟨x, hx⟩ ⟨y, hy⟩))
  refine ⟨⟨hD, ?_⟩, ⟨hImage, ?_⟩, ?_⟩
  · intro U hU hle
    apply le_antisymm _ hle
    intro x hx
    rw [hcentral, Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (hU.2.2 ⟨y, hle hy⟩ ⟨x, hx⟩)
  · intro U hU hle
    apply le_antisymm _ hle
    intro x hx
    obtain ⟨y, rfl⟩ := hsurj x
    refine ⟨y, centralizes y (fun z hz => ?_), rfl⟩
    exact congrArg Subtype.val (hU.2.2 ⟨p z, hle ⟨z, hz, rfl⟩⟩ ⟨p y, hx⟩)
  · unfold connectedTorusLift
    let : ConnectedSpace ↥((D.map p).comap p) :=
      isConnected_iff_connectedSpace.mp (hpre.symm ▸ hD.2.1)
    apply le_antisymm
    · rintro _ ⟨y, _, rfl⟩
      exact hpre.le y.property
    · intro x hx
      refine ⟨⟨x, hpre.ge hx⟩, ?_, rfl⟩
      change (⟨x, hpre.ge hx⟩ : (D.map p).comap p) ∈ connectedComponent (1 : (D.map p).comap p)
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial

private theorem unitaryDescendsIff
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (p : SU₂ →* SO₃) (hp : GeoElevenSpecs.D02.BasedCover p 1 1)
    (ρ : UnitaryRepresentation SU₂ V) (hirr : ρ.IsIrreducible) :
    (∃ σ : UnitaryRepresentation SO₃ V, σ.IsIrreducible ∧
      σ.toMonoidHom.comp p = ρ.toMonoidHom) ↔ p.ker ≤ ρ.toMonoidHom.ker := by
  constructor
  · rintro ⟨σ, _, hσ⟩ z hz
    change ρ.toMonoidHom z = 1
    rw [← hσ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hz, map_one]
  · intro hkill
    let τ := p.liftOfSurjective hp.2.1 ⟨ρ.toMonoidHom, hkill⟩
    have hτ : τ.comp p = ρ.toMonoidHom :=
      p.liftOfRightInverse_comp (Function.surjInv hp.2.1)
        (Function.rightInverse_surjInv hp.2.1) ⟨ρ.toMonoidHom, hkill⟩
    let σ : UnitaryRepresentation SO₃ V := ⟨τ, fun w => by
      apply (hp.1.isQuotientMap hp.2.1).continuous_iff.mpr
      change Continuous (fun l : SU₂ => (τ.comp p) l w)
      rw [hτ]
      exact ρ.continuous_orbit w⟩
    refine ⟨σ, ⟨hirr.1, ?_⟩, hτ⟩
    intro S hclosed hinv
    apply hirr.2 S hclosed
    intro g w hw
    have hg := hinv (p g) w hw
    change (τ.comp p) g w ∈ S at hg
    rwa [hτ] at hg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option linter.style.haveILetI false in
theorem weightParity_conditional
    (necessity : Specs.GeoEleven.D03.CompactHighestNecessity.compactHighestNecessityType.{0, 0, u, 0}) :
    weightParityType.{u} := by
  classical
  obtain ⟨c, d, mc, gc, md, gd, p, hpMatrix, hpSmooth, hpLocal, hpCover,
    ⟨z, hzMatrix, _, hzKernel⟩, _, _⟩ := GeoEleven.D02.spinCover
  letI : ChartedSpace SU2Model SU₂ := c
  letI : ChartedSpace SO3Model SO₃ := d
  letI : IsManifold 𝓘(ℝ, SU2Model) ∞ SU₂ := mc
  letI : IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ := md
  letI : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := gc
  letI : LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ := gd
  letI : IsTopologicalGroup SU₂ := topologicalGroup_of_lieGroup 𝓘(ℝ, SU2Model) ∞
  letI : T2Space SU₂ := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).t2Space
  letI : SecondCountableTopology SU₂ :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).secondCountableTopology
  letI : SimplyConnectedSpace SU₂ := hpCover.2
  obtain ⟨δ, hδCont, hcompact, hδ⟩ := diagonalCircle
  letI : CompactSpace SU₂ := hcompact
  let D := δ.range
  letI : SecondCountableTopology D := IsEmbedding.subtypeVal.secondCountableTopology
  let T := D.map p
  have hcentral := diagonalCentralizer δ hδ
  have htorus : TorusDefs.IsTorusValue D := by
    have hr : (D : Set SU₂) = Set.range δ := rfl
    refine ⟨hr ▸ isCompact_range hδCont, hr ▸ isConnected_range hδCont, ?_⟩
    intro x y
    obtain ⟨u, hu⟩ := δ.rangeRestrict_surjective x
    obtain ⟨v, hv⟩ := δ.rangeRestrict_surjective y
    rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm u v]
  have hz : z = δ (-1) := by
    apply (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).injective
    change subgroupMatrixValValue SU₂ z = subgroupMatrixValValue SU₂ (δ (-1))
    rw [hzMatrix, hδ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hkernel (x : SU₂) : p x = 1 ↔ x = 1 ∨ x = δ (-1) := by simpa [hz] using hzKernel x
  have hker : p.ker ≤ D := by
    intro x hx
    rcases (hkernel x).mp hx with rfl | rfl
    · exact D.one_mem
    · exact ⟨-1, rfl⟩
  have hfinite : (p.ker : Set SU₂).Finite := by
    apply ((Set.finite_singleton (δ (-1))).insert 1).subset
    intro x hx
    exact (hkernel x).mp hx
  obtain ⟨hD, hT, hLift⟩ :=
    maximalTorusImage p hpSmooth.continuous hpCover.1.2.1 D htorus hcentral hker hfinite
  obtain ⟨A, _, hZ, a, gD, hembed, e, he, j, hj, hhighest⟩ :=
    necessity (E := SU2Model) D hD
  let U : Submodule ℝ SU2Model := A.toSubmodule
  letI : ChartedSpace U D := a
  letI : LieGroup 𝓘(ℝ, U) ∞ D := gD
  letI : IsMulCommutative D := ⟨⟨hD.1.2.2⟩⟩
  letI : CommGroup D := { (inferInstance : Group D) with mul_comm := hD.1.2.2 }
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.1.1
  letI : ConnectedSpace D := isConnected_iff_connectedSpace.mp hD.1.2.1
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, U) ∞ δ.rangeRestrict :=
    GeoEleven.continuousHomomorphism_smooth δ.rangeRestrict (hδCont.subtype_mk _)
  let co : SmoothCocharacterValue U D :=
    Additive.ofMul ⟨δ.rangeRestrict, hs⟩
  obtain ⟨v, ⟨_, hv⟩, _⟩ := GeoEleven.C05.TorusLattices.cocharacterVelocity co
  have χeq (χ : SmoothCharacterValue U D) :
      ∃ l : U →ₗ[ℝ] ℝ,
        (∀ t : ℝ, characterHomValue χ (δ.rangeRestrict (Circle.exp t)) = Circle.exp (l (t • v))) ∧
        characterDifferentialValue χ v = (l v : ℂ) * Complex.I := by
    obtain ⟨l, ⟨_, hl, hd⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm χ
    refine ⟨l, fun t => ?_, hd v⟩
    change characterHomValue χ (cocharacterHomValue co (Circle.exp t)) = _
    rw [hv, hl]
  have hvreg : IsRegular (E := SU2Model) (T := D) v := by
    intro α hα hzero
    obtain ⟨l, hl, hd⟩ := χeq α
    have hzero' : l v = 0 := by
      simpa [hd, Complex.mul_im] using hzero
    have hαzero : α = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      obtain ⟨z, rfl⟩ := δ.rangeRestrict_surjective x
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      change characterHomValue α (δ.rangeRestrict (Circle.exp t)) = 1
      rw [hl, map_smul, hzero']
      simp
    exact hα.1 hαzero
  refine ⟨c, d, mc, gc, md, gd, p, hpMatrix, hpLocal, hpCover, δ, hδ,
    hcentral, hD, hT, hLift, hkernel, U, a, gD, hembed, ⟨v, hvreg⟩, ?_⟩
  intro x hx V _ _ _ ρ hρ
  have hirr := (GeoEleven.D03.unitaryIrreducibleIff ρ).mp hρ
  obtain ⟨_, hn, _⟩ := hhighest x hx
  obtain ⟨χ, hχ, huniq, _, _, _⟩ := hn (unitaryToContinuous ρ) hirr
  obtain ⟨l, ⟨_, hl, _⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm χ
  obtain ⟨⟨n, hangle, _⟩, _⟩ := GeoEleven.C05.TorusLattices.pairingInteger χ co l v hl hv
  change (∀ t : ℝ, characterHomValue χ (δ.rangeRestrict (Circle.exp t)) =
    Circle.exp ((n : ℝ) * t)) at hangle
  have hπ : Circle.exp Real.pi = -1 := by
    apply Subtype.ext
    simp [Circle.coe_exp]
  have hminus : (characterHomValue χ (δ.rangeRestrict (-1)) : ℂ) = (-1 : ℂ) ^ n := by
    rw [← hπ, hangle, Circle.exp_intCast_mul, hπ]
    simp only [Circle.coe_zpow, Circle.coe_neg, Circle.coe_one]
  have hvector := hχ
  obtain ⟨w, hw, hwne, _⟩ := hvector
  have hw' : ∀ t : D, ρ t w = (characterHomValue χ t : ℂ) • w := hw
  have hneg : δ (-1) ∈ p.ker := (hkernel _).2 (Or.inr rfl)
  have hmneg : subgroupMatrixValValue SU₂ (δ (-1)) = -1 := hz ▸ hzMatrix
  have hcomm (g : SU₂) : δ (-1) * g = g * δ (-1) := by
    apply (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).injective
    change subgroupMatrixValValue SU₂ (δ (-1) * g) =
      subgroupMatrixValValue SU₂ (g * δ (-1))
    rw [map_mul, map_mul, hmneg]
    simp
  let R := unitaryToRepresentation ρ
  letI : R.IsIrreducible := hirr
  let L := (R (δ (-1))).intertwiningMap_of_isIntertwiningMap R R (by
    intro g y
    change (R (δ (-1)) * R g) y = (R g * R (δ (-1))) y
    rw [← map_mul, ← map_mul, hcomm])
  obtain ⟨k, hk⟩ := GeoEleven.D03.intertwinerScalar R L
  change ∀ y, ρ (δ (-1)) y = k • y at hk
  have hscalar (y : V) : ρ (δ (-1)) y = ((-1 : ℂ) ^ n) • y := by
    have hkw : k = (characterHomValue χ (δ.rangeRestrict (-1)) : ℂ) :=
      smul_left_injective ℂ hwne ((hk w).symm.trans (hw' (δ.rangeRestrict (-1))))
    rw [hk, hkw, hminus]
  refine ⟨χ, n, hχ, huniq, hangle, hscalar, (unitaryDescendsIff p hpCover.1 ρ hρ).trans ?_⟩
  have hparity : (-1 : ℂ) ^ n = 1 ↔ Even n := by
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    rw [neg_one_zpow_eq_ite]
    by_cases he : Even n <;> simp [he, hne]
  constructor
  · intro hkill
    apply hparity.mp
    apply smul_left_injective ℂ hwne
    have h := MonoidHom.mem_ker.mp (hkill hneg)
    simpa [show ρ (δ (-1)) = 1 from h] using (hscalar w).symm
  · intro hn
    intro z hz
    rcases (hkernel z).mp hz with rfl | rfl
    · exact ρ.toMonoidHom.ker.one_mem
    · change ρ (δ (-1)) = 1
      ext v
      simpa [hparity.mpr hn] using hscalar v

end

end GeoEleven.D03.WeightParity

universe v8_closure_8111daa93f97f268_u0
theorem _root_.«GeoEleven».«D03».«WeightParity».«weightParity» : _root_.«Specs».«GeoEleven».«D03».«WeightParity».«weightParityType».{v8_closure_8111daa93f97f268_u0} :=
  @_root_.«GeoEleven».«D03».«WeightParity».«weightParity_conditional».{v8_closure_8111daa93f97f268_u0} (@_root_.«GeoEleven».«D03».«CompactHighestNecessity».«compactHighestNecessity».{0, 0, v8_closure_8111daa93f97f268_u0, 0})
