import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactTorusClosure

open Set
open scoped ContDiff Manifold

namespace GeoEleven

noncomputable section

set_option linter.overlappingInstances false

open Specs.GeoEleven.CompactTorusClosure
open Exponential (exp gamma)

theorem isTorus_topologicalClosure : isTorus_topologicalClosureType := by
  intro G _ _ _ _ _ H hConnected hComm
  let : IsMulCommutative H := IsMulCommutative.of_comm hComm
  exact ⟨isClosed_closure.isCompact, hConnected.closure, isMulCommutative_iff.mp inferInstance⟩

section LieGroup

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra I G
local instance : LieRing 𝔤 := Specs.GeoEleven.TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ 𝔤 := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

private theorem commute_exp_of_lie_eq_zero (X Y : 𝔤) (h : ⁅X, Y⁆ = 0) :
    Commute (exp X) (exp Y) := by
  let c : G →* G := (MulAut.conj (exp X)).toMonoidHom
  have hc : ContMDiff I I ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hAdj : adjointLinear (E := E) (exp X) Y = Y := by
    change Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (exp X) Y = _
    rw [adjoint_exp]
    have hZero : adOperator (E := E) (G := G) X Y = 0 := h
    -- On a vector killed by B, the exponential series has only its constant term.
    have hExp (B : E →L[ℝ] E) (v : E) (hv : B v = 0) :
        NormedSpace.exp B v = v := by
      let : CompleteSpace E := FiniteDimensional.complete ℝ E
      have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL
        (ContinuousLinearMap.apply ℝ E v)
      have hterm (n : ℕ) : (B ^ (n + 1)) v = 0 := by
        rw [pow_succ]
        change (B ^ n) (B v) = 0
        rw [hv, map_zero]
      let term (n : ℕ) : E := (n.factorial : ℝ)⁻¹ • (B ^ n) v
      have hs := hasSum_single (f := term) 0 (fun n hn => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        change ((n + 1).factorial : ℝ)⁻¹ • (B ^ (n + 1)) v = 0
        rw [hterm, smul_zero])
      simpa [term] using hsum.unique hs
    exact hExp _ _ hZero
  have hD : groupHomDifferential (E := E) (F := E) c Y = Y := by
    rw [groupHomDifferential_apply]
    exact hAdj
  have hMap := Exponential.map_exp (E := E) (F := E) c hc Y
  change c (exp Y) = exp (groupHomDifferential (E := E) (F := E) c Y) at hMap
  rw [hD] at hMap
  change exp X * exp Y * (exp X)⁻¹ = exp Y at hMap
  exact (mul_inv_eq_iff_eq_mul.mp hMap : _)

private theorem exp_add_of_commuting_curves (X Y : 𝔤)
    (hComm : ∀ s t : ℝ, Commute (gamma X s) (gamma Y t)) :
    exp (X + Y) = exp X * exp Y := by
  obtain ⟨hX, hX0, hXadd, hXvel⟩ := Exponential.gamma_hasInitialVelocity X
  obtain ⟨hY, hY0, hYadd, hYvel⟩ := Exponential.gamma_hasInitialVelocity Y
  let γ : ℝ → G := fun t => gamma X t * gamma Y t
  have hγ : Specs.GeoEleven.OneParameter.HasInitialVelocity (X + Y) γ := by
    refine ⟨hX.mul hY, ?_, ?_, ?_⟩
    · change gamma X 0 * gamma Y 0 = 1
      rw [hX0, hY0, one_mul]
    · intro s t
      change gamma X (s + t) * gamma Y (s + t) = _
      rw [hXadd, hYadd]
      change (gamma X s * gamma X t) * (gamma Y s * gamma Y t) =
        (gamma X s * gamma Y s) * (gamma X t * gamma Y t)
      rw [mul_assoc, ← mul_assoc (gamma X t), (hComm t s).eq, mul_assoc, ← mul_assoc]
    · let p : ℝ → G × G := fun t => (gamma X t, gamma Y t)
      let m : G × G → G := fun z => z.1 * z.2
      have hp0 : p 0 = (1, 1) := Prod.ext hX0 hY0
      have hm : MDifferentiableAt (ModelWithCorners.prod I I) I m (1, 1) :=
        (contMDiff_mul I ∞).mdifferentiableAt (by simp)
      have hX' := hX.mdifferentiableAt (x := (0 : ℝ)) (by simp)
      have hY' := hY.mdifferentiableAt (x := (0 : ℝ)) (by simp)
      let w : TangentSpace Iℝ (0 : ℝ) := (1 : ℝ)
      change mfderiv Iℝ I (m ∘ p) 0 w = X + Y
      rw [mfderiv_comp_apply_of_eq 0 hm (hX'.prodMk hY') hp0]
      have hp : mfderiv Iℝ (ModelWithCorners.prod I I) p 0 =
          (mfderiv Iℝ I (gamma X) 0).prod (mfderiv Iℝ I (gamma Y) 0) :=
        hX'.mfderiv_prod hY'
      rw [hp]
      exact (congrArg (mfderiv (ModelWithCorners.prod I I) I m (1, 1)) (Prod.ext hXvel hYvel)).trans
        (mfderiv_mul_one_apply X Y)
  exact (congrFun (Exponential.gamma_unique (X + Y) γ hγ) 1).symm

theorem exp_add_of_lie_eq_zero : exp_add_of_lie_eq_zeroType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X Y h
  apply exp_add_of_commuting_curves X Y
  intro s t
  rw [Exponential.gamma_eq_exp_smul, Exponential.gamma_eq_exp_smul]
  apply commute_exp_of_lie_eq_zero
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
  let : LieRingModule (GroupLieAlgebra 𝓘(ℝ, E) G) (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    lieRingSelfModule
  let : LieModule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    lieAlgebraSelfModule
  calc
    ⁅s • X, t • Y⁆ = t • ⁅s • X, Y⁆ := lie_smul (R := ℝ) t (s • X) Y
    _ = t • (s • ⁅X, Y⁆) := congrArg (t • ·) (smul_lie (R := ℝ) s X Y)
    _ = 0 := by rw [h, smul_zero, smul_zero]

theorem exists_expSubgroup : exists_expSubgroupType := by
  intro E G _ _ _ _ _ _ _ _ _ _ A hA
  let f : Multiplicative A →* G :=
    { toFun := fun x => exp (x.toAdd : GroupLieAlgebra 𝓘(ℝ, E) G)
      map_one' := Exponential.exp_zero
      map_mul' := fun x y => exp_add_of_lie_eq_zero _ _ (hA _ x.toAdd.prop _ y.toAdd.prop) }
  have hImage : (f.range : Set G) = exp '' (A : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) := by
    ext g
    exact ⟨fun ⟨x, hx⟩ => ⟨x.toAdd, x.toAdd.prop, hx⟩,
      fun ⟨x, hx, he⟩ => ⟨Multiplicative.ofAdd ⟨x, hx⟩, he⟩⟩
  refine ⟨f.range, hImage, ?_, ?_⟩
  · rw [hImage]
    exact (A.toSubmodule.convex.isConnected ⟨0, A.zero_mem⟩).image _
      (Exponential.contMDiff_exp (E := E) (G := G)).continuous.continuousOn
  · intro ⟨x, ⟨u, hu⟩⟩ ⟨y, ⟨v, hv⟩⟩
    apply Subtype.ext
    change x * y = y * x
    rw [← hu, ← hv, ← f.map_mul, ← f.map_mul, mul_comm]

theorem torus_eq_exp_lieSubalgebra : torus_eq_exp_lieSubalgebraType := by
  intro E G _ _ _ _ _ _ _ _ _ _ T hT
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, c, m, g, hi, ⟨e, he⟩, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T (IsTorus.isClosed hT)
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A T := c
  let : IsManifold 𝓘(ℝ, A) ∞ T := m
  let : LieGroup 𝓘(ℝ, A) ∞ T := g
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.2.1
  let : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space T := Topology.IsEmbedding.subtypeVal.t2Space
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := T)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := T)
  refine ⟨L, hL, ?_, ?_⟩
  · intro X hX Y hY
    obtain ⟨u, hu⟩ := e.surjective ⟨X, hX⟩
    obtain ⟨v, hv⟩ := e.surjective ⟨Y, hY⟩
    have hb : ⁅e u, e v⁆ = 0 := by
      have hZero : ⁅u, v⁆ = 0 := AbelianExponential.bracket_eq_zero (E := A) (G := T) u v
      exact (e.map_lie u v).symm.trans ((congrArg e hZero).trans e.map_zero)
    change e u = ⟨X, hX⟩ at hu
    change e v = ⟨Y, hY⟩ at hv
    rw [hu, hv] at hb
    exact congrArg Subtype.val hb
  · obtain ⟨f, hf, _, hSurj, _⟩ := AbelianExponential.exists_expHom (E := A) (G := T)
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := hSurj ⟨x, hx⟩
      let w : GroupLieAlgebra 𝓘(ℝ, A) T := v.toAdd
      refine ⟨e w, (e w).prop, ?_⟩
      change exp (E := E) (e w : GroupLieAlgebra 𝓘(ℝ, E) G) = x
      rw [he]
      have hExp := Exponential.map_exp (E := A) (F := E) T.subtype hi.1.1 w
      have hf' : f v = exp (E := A) w := hf w
      exact hExp.symm.trans (congrArg Subtype.val (hf'.symm.trans hv))
    · rintro ⟨X, hX, rfl⟩
      have hDir : X ∈ ClosedDirections.directions T := by
        change X ∈ Specs.GeoEleven.ClosedDirections.directionsValue T
        rw [← hL]
        exact hX
      change exp (E := E) X ∈ T
      have hm := hDir 1
      erw [one_smul] at hm
      exact hm

theorem exists_torus_expClosure : exists_torus_expClosureType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ A hA
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨H, hH, hConnected, hComm⟩ := exists_expSubgroup (E := E) A hA
  let T := H.topologicalClosure
  have hT : IsTorus T := isTorus_topologicalClosure H hConnected hComm
  obtain ⟨L, hL, hAb, hImage⟩ := torus_eq_exp_lieSubalgebra (E := E) T hT
  refine ⟨T, L, congrArg closure hH, hT, hL, ?_, hAb, hImage⟩
  intro X hX
  have hDir : X ∈ ClosedDirections.directions T := by
    intro t
    apply Subgroup.le_topologicalClosure H
    rw [← SetLike.mem_coe, hH]
    exact ⟨t • X, A.smul_mem t hX, rfl⟩
  change X ∈ (L : Set _)
  rw [hL]
  exact hDir

theorem exists_maximalTorus_exp : exists_maximalTorus_expType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ A hA hMax
  obtain ⟨T, L, _, hT, hL, hLe, hAb, hImage⟩ := exists_torus_expClosure (E := E) A hA
  have hEq : L = A := hMax L hAb hLe
  subst L
  refine ⟨T, hImage, ⟨hT, ?_⟩, hL⟩
  intro U hU hTU
  obtain ⟨B, hB, hBAb, hUImage⟩ := torus_eq_exp_lieSubalgebra (E := E) U hU
  have hAB : A ≤ B := by
    intro X hX
    have hDir : X ∈ ClosedDirections.directions T := by
      change X ∈ Specs.GeoEleven.ClosedDirections.directionsValue T
      rw [← hL]
      exact hX
    have hDir' : X ∈ ClosedDirections.directions U := fun t => hTU (hDir t)
    change X ∈ (B : Set _)
    rw [hB]
    exact hDir'
  rw [hMax B hBAb hAB] at hUImage
  exact SetLike.coe_injective (hUImage.trans hImage.symm)

end LieGroup
end
end GeoEleven
