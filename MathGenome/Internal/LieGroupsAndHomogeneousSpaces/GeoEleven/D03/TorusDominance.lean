import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TorusDominance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestCharacters
import Mathlib.LinearAlgebra.TensorProduct.Prod

open scoped Classical ContDiff Manifold TensorProduct IsMulCommutative

namespace GeoEleven.D03.TorusDominance

open Specs.GeoEleven
open Specs.GeoEleven.D03.TorusDominance
open GeoEleven.D03.HighestCharacters
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.C05.CompactCoroot (CorootFor)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive simple)
open private complexAdjointHom complexAdjoint_differential scalarExtension_injective
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
open private mfderiv_linear_comp character_coe_smooth differential_injective
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition
open private exp_radialDerivative angle_unique from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices

noncomputable section

private theorem complex_split {Z B F : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup F] [Module ℝ F]
    (f : Z →ₗ[ℝ] F) (g : B →ₗ[ℝ] F) (h : Function.Bijective (f.coprod g)) :
    Function.Bijective ((f.baseChange ℂ).coprod (g.baseChange ℂ)) := by
  let e := LinearEquiv.ofBijective (f.coprod g) h
  let s := TensorProduct.prodRight ℝ ℂ ℂ Z B
  have he : ((f.baseChange ℂ).coprod (g.baseChange ℂ)).comp s.toLinearMap =
      (e.toLinearMap.baseChange ℂ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z p
    change ((f.baseChange ℂ).coprod (g.baseChange ℂ)) (s (z ⊗ₜ[ℝ] p)) =
      z ⊗ₜ[ℝ] (f p.1 + g p.2)
    simp [s, LinearMap.coprod_apply, TensorProduct.tmul_add]
  have hcomp : Function.Bijective
      (((f.baseChange ℂ).coprod (g.baseChange ℂ)) ∘ s) := by
    change Function.Bijective (((f.baseChange ℂ).coprod (g.baseChange ℂ)).comp s.toLinearMap)
    rw [he]
    exact (LinearEquiv.baseChange ℝ ℂ _ _ e).bijective
  constructor
  · intro p q hpq
    obtain ⟨a, rfl⟩ := s.surjective p
    obtain ⟨b, rfl⟩ := s.surjective q
    exact congrArg s (hcomp.1 hpq)
  · intro x
    obtain ⟨y, hy⟩ := hcomp.2 x
    exact ⟨s y, hy⟩

private theorem differential_tmul {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Group T] [TopologicalSpace T] [ChartedSpace U T] (χ : SmoothCharacterValue U T)
    (z : ℂ) (x : TangentSpace 𝓘(ℝ, U) (1 : T)) :
    complexCharacterDifferentialValue χ (z ⊗ₜ[ℝ] x) = z * characterDifferentialValue χ x :=
  rfl

private theorem characterDifferential_add
    {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace U T] [IsManifold 𝓘(ℝ, U) ∞ T] [LieGroup 𝓘(ℝ, U) ∞ T]
    [CompactSpace T] [ConnectedSpace T] (α β : SmoothCharacterValue U T) :
    complexCharacterDifferentialValue (α + β) =
      complexCharacterDifferentialValue α + complexCharacterDifferentialValue β := by
  obtain ⟨a, ⟨_, ha, da⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm α
  obtain ⟨b, ⟨_, hb, db⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm β
  obtain ⟨c, ⟨_, hc, dc⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm (α + β)
  have h x : c x = a x + b x := by
    apply angle_unique
    intro t
    have ht := hc (t • x)
    rw [GeoEleven.characterHom_add] at ht
    simpa only [MonoidHom.mul_apply, ha, hb, map_smul, smul_eq_mul, ← Circle.exp_add,
      mul_add] using ht.symm
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  simp only [LinearMap.add_apply, differential_tmul]
  rw [da (show U from x), db (show U from x), dc (show U from x), h, Complex.ofReal_add]
  ring

private theorem cocharacter_velocity
    {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]
    (c : SmoothCocharacterValue U T) (v : U)
    (hc : ∀ t : ℝ, cocharacterHomValue c (Circle.exp t) =
      Exponential.expValue (G := T) (t • v)) :
    LieGroups.groupHomDifferentialValue (E := EuclideanSpace ℝ (Fin 1)) (F := U)
      (cocharacterHomValue c) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = v := by
  have h := exp_radialDerivative (T := T) v
  rw [← funext hc] at h
  have hc' : MDifferentiableAt (𝓡 1) 𝓘(ℝ, U) (cocharacterHomValue c) (1 : Circle) :=
    (GeoEleven.cocharacterHom_smooth c 1).mdifferentiableAt (by simp)
  have he' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (0 : ℝ) :=
    (contMDiff_circleExp (m := ∞) (0 : ℝ)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ) hc' he' Circle.exp_zero
    (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ))
  exact (GeoEleven.groupHomDifferential_apply (cocharacterHomValue c) _).trans
    (hchain.symm.trans h)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem torusDominance_conditional : torusDominanceType := by
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  let Z := LieAlgebra.center ℝ L
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  intro T hT
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  obtain ⟨suAtlas, suGrp, δ, _, s, _, _, hcor⟩ :=
    GeoEleven.C05.CompactCoroot.compactCoroot (V := V) (G := G)
  obtain ⟨A, hA, atlas, grp, emb, e, he, core, ρ, hρ, i, hi, r₀, hr₀, hw₀, hcor⟩ := hcor T hT
  obtain ⟨A', hA', hcentral, _⟩ := GeoEleven.maximalTorus_lieCentralizer (E := V) T hT
  have heq : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  have hZ : Z.toLieSubalgebra ≤ A := by
    intro z hz
    apply (hcentral z).mp
    intro y _
    rw [← lie_skew z y, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz y, neg_zero]
  obtain ⟨_, _, _, _, hZD, _, _, _⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := V) (G := G)
  let B := A.comap D.incl
  let H := complexSubalgebra B
  let U : Submodule ℝ V := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : InnerProductSpace.Core ℂ (space L) := core
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  let j := (e.symm.toLinearMap.baseChange ℂ).comp i
  refine ⟨A, hA, hZ, atlas, grp, emb, e, he, j, ?_, ?_⟩
  · intro h
    have hcancel : e.toLinearMap.baseChange ℂ (j h) = i h := by
      change ((e.toLinearMap.baseChange ℂ).comp (e.symm.toLinearMap.baseChange ℂ)) (i h) = _
      rw [← LinearMap.baseChange_comp, LinearEquiv.comp_symm, LinearMap.baseChange_id]
      rfl
    exact (congrArg (map A.incl) hcancel).trans (hi h)
  let f := e.symm.toLinearMap.comp (centerInclusion A hZ)
  let gA : B →ₗ[ℝ] A :=
    { toFun := fun b => ⟨((b : D) : L), b.prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g := e.symm.toLinearMap.comp gA
  have hsplit : Function.Bijective (f.coprod g) := by
    constructor
    · apply (LinearMap.ker_eq_bot.mp ?_)
      rw [Submodule.eq_bot_iff]
      rintro ⟨z, b⟩ hp
      have hsum : (z : L) + ((b : D) : L) = 0 := by
        have hh : centerInclusion A hZ z + gA b = 0 := e.symm.injective (by
          rw [map_add, map_zero]
          exact hp)
        exact congrArg Subtype.val hh
      have hz : (z : L) ∈ D := by
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact D.neg_mem (b : D).prop
      have hz' : (z : L) = 0 := by
        have hmem : (z : L) ∈ Z ⊓ D := ⟨z.prop, hz⟩
        rw [hZD.inf_eq_bot] at hmem
        exact (LieSubmodule.mem_bot (R := ℝ) (L := L) (z : L)).mp hmem
      have hb' : ((b : D) : L) = 0 := by simpa [hz'] using hsum
      exact Prod.ext (Subtype.ext hz') (Subtype.ext (Subtype.ext hb'))
    · intro x
      have htop : Z.toSubmodule ⊔ D.toSubmodule = ⊤ := by
        rw [← LieSubmodule.sup_toSubmodule, hZD.sup_eq_top, LieSubmodule.top_toSubmodule]
      obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp
        (show (e x : L) ∈ Z.toSubmodule ⊔ D.toSubmodule by rw [htop]; trivial)
      have hyA : y ∈ A := by
        have hh := A.sub_mem (e x).prop (hZ hz)
        rwa [← hzy, add_sub_cancel_left] at hh
      refine ⟨(⟨z, hz⟩, ⟨⟨y, hy⟩, hyA⟩), e.injective ?_⟩
      change e (e.symm _ + e.symm _) = e x
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      exact Subtype.ext hzy
  let m := (map B.incl).toLinearMap
  let hB : space B ≃ₗ[ℂ] H :=
    LinearEquiv.ofInjective m (scalarExtension_injective _ Subtype.val_injective)
  have hj : j.comp hB.toLinearMap = g.baseChange ℂ := by
    rw [LinearMap.baseChange_comp]
    apply TensorProduct.AlgebraTensorModule.ext
    intro z b
    change e.symm.toLinearMap.baseChange ℂ (i (hB (z ⊗ₜ[ℝ] b))) =
      e.symm.toLinearMap.baseChange ℂ (gA.baseChange ℂ (z ⊗ₜ[ℝ] b))
    congr 1
    have hinj : Function.Injective (map A.incl) :=
      scalarExtension_injective _ Subtype.val_injective
    apply hinj
    rw [hi]
    rfl
  have hsplitC : Function.Bijective ((f.baseChange ℂ).coprod j) := by
    let p := (LinearEquiv.refl ℂ (space Z)).prodCongr hB
    have hcomp : ((f.baseChange ℂ).coprod j).comp p.toLinearMap =
        ((f.baseChange ℂ).coprod (g.baseChange ℂ)) := by
      apply LinearMap.ext
      intro q
      change (f.baseChange ℂ) q.1 + (j.comp hB.toLinearMap) q.2 = _
      rw [hj]
      rfl
    have hb := complex_split f g hsplit
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := p.surjective x
      obtain ⟨b, rfl⟩ := p.surjective y
      apply congrArg p (hb.1 ?_)
      rw [← hcomp]
      exact hxy
    · intro x
      obtain ⟨a, ha⟩ := hb.2 x
      refine ⟨p a, ?_⟩
      change (((f.baseChange ℂ).coprod j).comp p.toLinearMap) a = x
      rwa [hcomp]
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hsplitC.2 x
    exact ⟨p, hp.symm, fun q hq => hsplitC.1 (hq.symm.trans hp.symm)⟩
  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
  have hρ' (t : T) (v : space L) : ρ t v = complexAdjointHom (E := V) (t : G) v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul z x => exact hρ t z x
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  have hW (α : SmoothCharacterValue U T) :
      adjointWeightSpace (E := V) α = W α := by
    ext v
    rw [mem_adjointWeightSpace_iff, GeoEleven.mem_characterWeightSpace]
    apply forall_congr'
    intro t
    change complexAdjointHom (E := V) (t : G) v = _ ↔ ρ t v = _
    rw [hρ' t v]
  let R := roots (E := V) U T
  let u : R ≃ {α : SmoothCharacterValue U T // α ≠ 0 ∧ W α ≠ ⊥} :=
    Equiv.subtypeEquivRight fun α => by
      change (α ≠ 0 ∧ adjointWeightSpace (E := V) α ≠ ⊥) ↔ _
      rw [hW]
  let r := u.trans r₀
  refine ⟨r, fun α => hr₀ (u α), ?_⟩
  let dχ := fun χ : SmoothCharacterValue U T => complexCharacterDifferentialValue χ
  have hroot (α : R) : (r α).val = (dχ α.val).comp j := hr₀ (u α)
  have hzero : dχ 0 = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    rw [differential_tmul]
    have h : characterDifferentialValue (0 : SmoothCharacterValue U T) x = 0 := by
      change mfderiv 𝓘(ℝ, U) 𝓘(ℝ, ℂ) (fun _ : T => (1 : ℂ)) 1 x = 0
      rw [mfderiv_const]
      rfl
    simp [h]
  have hAdd (α β : SmoothCharacterValue U T) : dχ (α + β) = dχ α + dχ β :=
    characterDifferential_add α β
  have hcenter (α : R) (z : space Z) : dχ α.val (f.baseChange ℂ z) = 0 := by
    obtain ⟨v, hv, hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot α.prop.2
    have horbit : (fun t : T => complexAdjointHom (E := V) (t : G) v) =
        fun t => (characterHomValue α.val t : ℂ) • v :=
      funext ((mem_adjointWeightSpace_iff α.val v).mp hv)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul a z =>
      rw [LinearMap.baseChange_tmul, differential_tmul]
      have hd := complexAdjoint_differential (E := V) (F := U) (core := core) T.subtype emb.1.1 v (f z)
      change mfderiv 𝓘(ℝ, U) 𝓘(ℝ, space L)
        (fun t : T => (show space L from complexAdjointHom (E := V) (t : G) v)) 1 (f z) = _ at hd
      rw [horbit] at hd
      have hz : LieGroups.groupHomDifferentialValue T.subtype (f z) = (z : L) := by
        rw [← he]
        change ((e (e.symm (centerInclusion A hZ z))) : L) = _
        rw [e.apply_symm_apply]
        rfl
      rw [hz] at hd
      have hz0 : LieAlgebra.ad ℝ L (z : L) = 0 := by
        ext y
        change ⁅(z : L), y⁆ = 0
        rw [← lie_skew (z : L) y, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp z.prop y, neg_zero]
      rw [hz0] at hd
      have heval := mfderiv_linear_comp
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ)
        ((character_coe_smooth α.val 1).mdifferentiableAt (by simp)) (f z)
      change mfderiv 𝓘(ℝ, U) 𝓘(ℝ, space L)
        (fun t : T => (characterHomValue α.val t : ℂ) • v) 1 (f z) =
          characterDifferentialValue α.val (f z) • v at heval
      have hz' : characterDifferentialValue α.val (f z) = 0 := by
        apply smul_left_injective ℂ hnv
        exact heval.symm.trans (hd.trans (by simp))
      simp [hz']
  have hinj (α β : SmoothCharacterValue U T)
      (ha : ∀ z : space Z, dχ α (f.baseChange ℂ z) = 0)
      (hb : ∀ z : space Z, dχ β (f.baseChange ℂ z) = 0)
      (h : (dχ α).comp j = (dχ β).comp j) : α = β := by
    apply differential_injective
    ext x
    have hx : dχ α ((1 : ℂ) ⊗ₜ[ℝ] x) = dχ β ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      obtain ⟨⟨z, b⟩, hb'⟩ := hsplitC.2 ((1 : ℂ) ⊗ₜ[ℝ] x)
      change f.baseChange ℂ z + j b = _ at hb'
      rw [← hb', map_add, map_add, ha, hb, zero_add, zero_add]
      exact LinearMap.congr_fun h b
    simpa only [dχ, differential_tmul, one_mul] using hx
  have hjAdd (α β : SmoothCharacterValue U T) :
      (dχ (α + β)).comp j = (dχ α).comp j + (dχ β).comp j := by
    rw [hAdd, LinearMap.add_comp]
  have coexists (α : R) :
      ∃ c : SmoothCocharacterValue U T, IsCoroot (E := V) α.val c ∧
        let h := coroot_value H (r α).val
        ∃ v : U,
          (1 : ℂ) ⊗ₜ[ℝ] v = Complex.I • j h ∧
          ofReal L (LieGroups.groupHomDifferentialValue T.subtype v) =
            Complex.I • map D.incl (h : space D) ∧
          (∀ t : ℝ, cocharacterHomValue c (Circle.exp t) =
            Exponential.expValue (G := T) (t • v)) ∧
          ∀ χ : SmoothCharacterValue U T, dχ χ (j h) = (characterPairingValue χ c : ℂ) := by
    let h := coroot_value H (r α).val
    obtain ⟨⟨a, b, ht, ha, hb⟩, v, hv, hvt, c, hc, _, hpair, _, _⟩ := hcor (u α)
    have hb0 : b ≠ 0 := by
      intro hb0
      have hh := ht.2.2.2.2.2.1
      exact ht.1 (by simpa only [hb0, map_zero, neg_eq_zero] using hh.symm)
    have hneg : -(r α).val ∈ rootSet_value H :=
      ⟨neg_ne_zero.mpr (r α).prop.1, (Submodule.ne_bot_iff _).mpr ⟨b, hb, hb0⟩⟩
    let β := r.symm ⟨-(r α).val, hneg⟩
    have hβ : (r β).val = -(r α).val := congrArg Subtype.val (r.apply_symm_apply _)
    have hnegChar : β.val = -α.val := by
      apply eq_neg_of_add_eq_zero_left
      apply hinj (β.val + α.val) 0
      · intro z
        rw [hAdd, LinearMap.add_apply, hcenter β, hcenter α, add_zero]
      · intro z
        rw [hzero, LinearMap.zero_apply]
      · rw [hjAdd, ← hroot β, ← hroot α, hβ, neg_add_cancel, hzero, LinearMap.zero_comp]
    let J := map D.incl
    have hJ : Function.Injective J := scalarExtension_injective _ Subtype.val_injective
    have ham : J a ∈ adjointWeightSpace (E := V) α.val := by
      rw [hW]
      change J a ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) (u α).val
      rw [← hw₀ (u α)]
      exact ⟨a, ha, rfl⟩
    have hbm : J b ∈ adjointWeightSpace (E := V) (-α.val) := by
      rw [← hnegChar, hW]
      change J b ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) (u β).val
      rw [← hw₀ (u β)]
      refine ⟨b, ?_, rfl⟩
      change b ∈ rootSpace_value H (r β).val
      rw [hβ]
      exact hb
    have hcv : corootVector (E := V) c = J (h : space D) := by
      change (-Complex.I) ⊗ₜ[ℝ] LieGroups.groupHomDifferentialValue T.subtype _ = _
      rw [cocharacter_velocity c v hc]
      have hm := congrArg (fun y : space L => -Complex.I • y) hv
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hm
      change -Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.groupHomDifferentialValue T.subtype v) =
        J (h : space D) at hm
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hm
    refine ⟨c, ?_, v, hvt, hv, hc, fun χ => (hpair χ).symm⟩
    change α.val ∈ R ∧ ∃ a' ∈ adjointWeightSpace (E := V) α.val,
      ∃ b' ∈ adjointWeightSpace (E := V) (-α.val), a' ≠ 0 ∧ b' ≠ 0 ∧
      ⁅a', b'⁆ = corootVector (E := V) c ∧
      ⁅corootVector (E := V) c, a'⁆ = (2 : ℂ) • a' ∧
      ⁅corootVector (E := V) c, b'⁆ = -(2 : ℂ) • b'
    refine ⟨α.prop, J a, ham, J b, hbm, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun e => ht.1 (hJ (e.trans J.map_zero.symm))
    · exact fun e => hb0 (hJ (e.trans J.map_zero.symm))
    · rw [hcv, ← LieHom.map_lie]
      exact congrArg J ht.2.2.2.1
    · rw [hcv, ← LieHom.map_lie, ← map_smul]
      exact congrArg J ht.2.1
    · rw [hcv, ← LieHom.map_lie, ← map_smul]
      exact congrArg J ht.2.2.1
  choose c hc hnorm using coexists
  refine ⟨fun α => ⟨c α, hc α⟩, hnorm, ?_, ?_⟩
  · intro χ z h
    exact (dχ χ).map_add _ _
  intro x hx
  obtain ⟨⟨z, b⟩, hxb⟩ := hsplitC.2 ((1 : ℂ) ⊗ₜ[ℝ] x)
  change f.baseChange ℂ z + j b = _ at hxb
  let φ : Direction H := Complex.imLm.comp ((Module.Dual.eval ℂ H b).restrictScalars ℝ)
  have hφ (α : R) : φ (r α).val = (characterDifferentialValue α.val x).im := by
    have hh : dχ α.val (j b) = dχ α.val ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [← hxb, map_add, hcenter α, zero_add]
    change ((r α).val b).im = _
    rw [hroot, LinearMap.comp_apply, hh]
    simp only [dχ, differential_tmul, one_mul]
  have hpos (α : R) : α.val ∈ positiveRoots (E := V) x ↔ (r α).val ∈ positive H φ := by
    change (α.val ∈ R ∧ _) ↔ ((r α).val ∈ rootSet_value H ∧ _)
    exact ⟨fun hp => ⟨(r α).prop, (hφ α).symm ▸ hp.2⟩,
      fun hp => ⟨α.prop, hφ α ▸ hp.2⟩⟩
  have hsum (α β γ : R) : α.val = β.val + γ.val ↔ (r α).val = (r β).val + (r γ).val := by
    rw [hroot α, hroot β, hroot γ, ← hjAdd]
    refine ⟨fun h => by rw [h], fun h => hinj _ _ (hcenter α) (fun z => ?_) h⟩
    rw [hAdd, LinearMap.add_apply, hcenter β, hcenter γ, add_zero]
  have hsimp (α : R) : α.val ∈ simpleRoots (E := V) x ↔ (r α).val ∈ simple H φ := by
    change (_ ∧ ¬ ∃ _, _) ↔ (_ ∧ ∀ _, _)
    rw [hpos α]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h p hp q hq hpq
      let β := r.symm ⟨p, hp.1⟩
      let γ := r.symm ⟨q, hq.1⟩
      have hb : (r β).val = p := congrArg Subtype.val (r.apply_symm_apply _)
      have hg : (r γ).val = q := congrArg Subtype.val (r.apply_symm_apply _)
      exact h ⟨β.val, (hpos β).mpr (by rwa [hb]), γ.val, (hpos γ).mpr (by rwa [hg]),
        (hsum α β γ).mpr (by rwa [hb, hg])⟩
    · rintro h ⟨p, hp, q, hq, hpq⟩
      let β : R := ⟨p, hp.1⟩
      let γ : R := ⟨q, hq.1⟩
      exact h _ ((hpos β).mp hp) _ ((hpos γ).mp hq) ((hsum α β γ).mp hpq)
  refine ⟨φ, ?_, hφ, hpos, hsimp, ?_⟩
  · intro β hβ
    let α := r.symm ⟨β, hβ⟩
    have hh : (r α).val = β := congrArg Subtype.val (r.apply_symm_apply _)
    rw [← hh, hφ]
    exact hx α.val α.prop
  intro χ
  constructor
  · intro h β
    let α := r.symm ⟨β.val, β.prop.1.1⟩
    have hα : (r α).val = β.val := congrArg Subtype.val (r.apply_symm_apply _)
    let a : simpleRoots (E := V) x := ⟨α.val, (hsimp α).mpr (by rw [hα]; exact β.prop)⟩
    have hn : 0 ≤ characterPairingValue χ (c α) := h a
    obtain ⟨v, _, _, _, hp⟩ := hnorm α
    refine ⟨(characterPairingValue χ (c α)).toNat, ?_⟩
    change dχ χ (j (coroot_value H β.val)) = _
    rw [← hα, hp]
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  · intro h α
    let a : R := ⟨α.val, α.prop.1.1⟩
    let β : simple H φ := ⟨(r a).val, (hsimp a).mp α.prop⟩
    obtain ⟨n, hn⟩ := h β
    obtain ⟨v, _, _, _, hp⟩ := hnorm a
    change dχ χ (j (coroot_value H (r a).val)) = (n : ℂ) at hn
    rw [hp] at hn
    change 0 ≤ characterPairingValue χ (c a)
    have hh : characterPairingValue χ (c a) = (n : ℤ) := by exact_mod_cast hn
    rw [hh]
    exact Int.natCast_nonneg n

end

end GeoEleven.D03.TorusDominance

theorem _root_.«GeoEleven».«D03».«TorusDominance».«torusDominance» : _root_.«Specs».«GeoEleven».«D03».«TorusDominance».«torusDominanceType» :=
  @_root_.«GeoEleven».«D03».«TorusDominance».«torusDominance_conditional»
