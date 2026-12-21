import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RootTriples

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.CompactRootSpaces

open Specs.GeoEleven.C05.CompactRootSpaces
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open LieAlgebrasAndRepresentations

open private scalarExtension_injective mem_complexSubalgebra lie_ofReal lie_ofReal_eq_zero tensorParts_map
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

open private differential_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition

noncomputable section

private theorem bracket_mem_complexDerived {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x : L) (v : space L) :
    ⁅ofReal L x, v⁆ ∈ complexSubalgebra (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra := by
  rw [mem_complexSubalgebra, lie_ofReal]
  have hp := tensorParts_map (LieAlgebra.ad ℝ L x) v
  rw [hp.1, hp.2]
  have hmem (y : L) : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact ⟨hmem _, hmem _⟩

/-- In a common eigenbasis, any nonzero coordinate of a joint eigenvector detects its weight. -/
private theorem weight_eq_of_eigenvector {ι K V H : Type*} [Field K]
    [AddCommGroup V] [Module K V] (b : Module.Basis ι K V)
    (f : H → Module.End K V) (weights : ι → H → K)
    (hb : ∀ i h, f h (b i) = weights i h • b i)
    (α : H → K) {v : V} (hv : v ≠ 0) (he : ∀ h, f h v = α h • v) :
    ∃ i, weights i = α := by
  have hn : ∃ i, b.repr v i ≠ 0 := by
    by_contra! hz
    exact hv (b.repr.injective (by ext i; simpa using hz i))
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, funext fun h => mul_right_cancel₀ hi ?_⟩
  have hc : (b.coord i).comp (f h) = weights i h • b.coord i := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
    by_cases hik : k = i
    · subst k
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, hik]
  have hh := LinearMap.congr_fun hc v
  rw [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply] at hh
  exact hh.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identify the nontrivial torus characters in the adjoint action with the roots of the derived algebra. -/
theorem compactRootSpaces : compactRootSpacesType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  let D := LieAlgebra.derivedSeries ℝ L 1
  let Z := LieAlgebra.center ℝ L
  obtain ⟨A, hA, hZ, _, _, _, hmax, _, atlas, instG, hemb, e, he, _, _, _, core, _,
    ρ, hρ, hsmooth, hderiv, _, _, _, _⟩ :=
      AdjointWeights.adjointWeights (E := E) T hT
  obtain ⟨_, _, _, _, hZD, _, _, hss⟩ :=
    CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  let F : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F T := atlas
  letI : LieGroup 𝓘(ℝ, F) ∞ T := instG
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : SecondCountableTopology T := hemb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  letI : FiniteDimensional ℂ (space L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  let B := A.comap D.incl
  let H := complexSubalgebra B
  let j := map D.incl
  have hj : Function.Injective j := scalarExtension_injective _ Subtype.val_injective
  let k := map A.incl
  have hk : Function.Injective k := scalarExtension_injective _ Subtype.val_injective
  have hiRange (h : H) : j (h : space D) ∈ k.toLinearMap.range := by
    change j (h : space D) ∈ complexSubalgebra A
    have hm := (mem_complexSubalgebra B (h : space D)).mp h.property
    apply (mem_complexSubalgebra A _).mpr
    have hp := tensorParts_map D.incl.toLinearMap (h : space D)
    exact ⟨hp.1.symm ▸ hm.1, hp.2.symm ▸ hm.2⟩
  let i : H →ₗ[ℂ] space A :=
    (LinearEquiv.ofInjective k.toLinearMap hk).symm.toLinearMap.comp
      ((j.toLinearMap.comp H.incl.toLinearMap).codRestrict k.toLinearMap.range hiRange)
  have hi (h : H) : k (i h) = j (h : space D) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective k.toLinearMap hk).apply_symm_apply
      ⟨j (h : space D), hiRange h⟩)
  have hsplit (a : A) : ∃ (z : Z) (y : B), (z : L) + ((y : D) : L) = a := by
    have htop : Z.toSubmodule ⊔ D.toSubmodule = ⊤ := by
      rw [← LieSubmodule.sup_toSubmodule, hZD.sup_eq_top, LieSubmodule.top_toSubmodule]
    obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp
      (show (a : L) ∈ Z.toSubmodule ⊔ D.toSubmodule by rw [htop]; trivial)
    have hyA : y ∈ A := by
      have hh := A.sub_mem a.property (hZ hz)
      rwa [← hzy, add_sub_cancel_left] at hh
    exact ⟨⟨z, hz⟩, ⟨⟨y, hy⟩, hyA⟩, hzy⟩
  let W := characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)
  let δ (χ : SmoothCharacterValue F T) : Module.Dual ℂ (space A) :=
    (complexCharacterDifferentialValue χ).comp (e.symm.toLinearMap.baseChange ℂ)
  let β (χ : SmoothCharacterValue F T) : Module.Dual ℂ H := (δ χ).comp i
  have hδ (χ : SmoothCharacterValue F T) (z : ℂ) (a : A) :
      δ χ (z ⊗ₜ[ℝ] a) = z * characterDifferentialValue χ (e.symm a) :=
    GeoEleven.complexCharacterDifferential_tmul χ z (e.symm a)
  have hreal (χ : SmoothCharacterValue F T) (v : space L) :
      v ∈ W χ ↔ ∀ a : A, ⁅ofReal L (a : L), v⁆ =
        characterDifferentialValue χ (e.symm a) • v := by
    have h := TorusWeightDecomposition.mem_weightSpace_iff_derived (E := F) ρ hsmooth χ v
    constructor
    · intro hv a
      have hh := (h.mp hv) (e.symm a)
      exact (congrArg (fun z : A => ⁅ofReal L (z : L), v⁆) (e.apply_symm_apply a)).symm.trans
        ((hderiv v (e.symm a)).symm.trans hh)
    · intro hv
      apply h.mpr
      intro X
      exact (hderiv v X).trans ((hv (e X)).trans
        (congrArg (fun X => characterDifferentialValue χ X • v) (e.symm_apply_apply X)))
  have heigen (χ : SmoothCharacterValue F T) (v : space L) (hv : v ∈ W χ)
      (a : space A) : ⁅k a, v⁆ = δ χ a • v := by
    induction a using TensorProduct.inductionOn with
    | tmul z a =>
      rw [hδ]
      change ⁅z ⊗ₜ[ℝ] (a : L), v⁆ = _
      have hz : z ⊗ₜ[ℝ] (a : L) = z • ofReal L (a : L) := by
        change z ⊗ₜ[ℝ] (a : L) = z • ((1 : ℂ) ⊗ₜ[ℝ] (a : L))
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz]
      exact (smul_lie z (ofReal L (a : L)) v).trans
        ((congrArg (z • ·) ((hreal χ v).mp hv a)).trans (smul_smul z _ v))
    | add a b ha hb =>
      rw [map_add, map_add, add_smul]
      exact (add_lie (k a) (k b) v).trans (congrArg₂ (· + ·) ha hb)
  have hzeroDiff (X : TangentSpace 𝓘(ℝ, F) (1 : T)) :
      characterDifferentialValue (0 : SmoothCharacterValue F T) X = 0 := by
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (fun _ : T => (1 : ℂ)) 1 X = 0
    rw [mfderiv_const]
    rfl
  have hzeroβ : β 0 = 0 := by
    have hd : δ 0 = 0 := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro z a
      simp [hδ, hzeroDiff]
    simp [β, hd]
  have hbracketZ (z : Z) (v : space L) : ⁅ofReal L (z : L), v⁆ = 0 := by
    exact (lie_ofReal_eq_zero _ _).mpr
      ⟨by rw [← lie_skew]; simp [(LieModule.mem_maxTrivSubmodule ℝ L L z.val).mp z.property],
       by rw [← lie_skew]; simp [(LieModule.mem_maxTrivSubmodule ℝ L L z.val).mp z.property]⟩
  have hcenter (χ : SmoothCharacterValue F T) (hχ : W χ ≠ ⊥) (z : Z) :
      characterDifferentialValue χ (e.symm ⟨(z : L), hZ z.property⟩) = 0 := by
    obtain ⟨v, hv, hn⟩ := (Submodule.ne_bot_iff _).mp hχ
    apply smul_left_injective ℂ hn
    simpa [hbracketZ z v] using ((hreal χ v).mp hv ⟨(z : L), hZ z.property⟩).symm
  let realH (y : B) : H := ⟨ofReal D (y : D), ⟨ofReal B y, rfl⟩⟩
  let realA (y : B) : A := ⟨((y : D) : L), y.property⟩
  have hiReal (y : B) : i (realH y) = ofReal A (realA y) := by
    apply hk
    rw [hi]
    rfl
  have hβReal (χ : SmoothCharacterValue F T) (y : B) :
      β χ (realH y) = characterDifferentialValue χ (e.symm (realA y)) := by
    change δ χ (i (realH y)) = _
    rw [hiReal]
    change δ χ ((1 : ℂ) ⊗ₜ[ℝ] realA y) = _
    simpa only [one_mul] using hδ χ 1 (realA y)
  have hdEq (χ ψ : SmoothCharacterValue F T)
      (hχ : ∀ z : Z, characterDifferentialValue χ (e.symm ⟨(z : L), hZ z.property⟩) = 0)
      (hψ : ∀ z : Z, characterDifferentialValue ψ (e.symm ⟨(z : L), hZ z.property⟩) = 0)
      (hb : β χ = β ψ) : χ = ψ := by
    apply differential_injective
    ext X
    obtain ⟨z, y, hzy⟩ := hsplit (e X)
    let a : A := ⟨(z : L), hZ z.property⟩
    have ha : a + realA y = e X := Subtype.ext hzy
    have hy := LinearMap.congr_fun hb (realH y)
    rw [hβReal, hβReal] at hy
    have hX : X = e.symm (a + realA y) := by rw [ha, e.symm_apply_apply]
    rw [hX, map_add, map_add, map_add, hχ z, hψ z, hy]
  let Ch := {χ : SmoothCharacterValue F T // χ ≠ 0 ∧ W χ ≠ ⊥}
  have hβne (χ : Ch) : β χ.val ≠ 0 := by
    intro hz
    apply χ.property.1
    exact hdEq _ _ (hcenter _ χ.property.2) (fun _ => hzeroDiff _) (hz.trans hzeroβ.symm)
  have himage (χ : Ch) : (rootSpace H (β χ.val)).map j.toLinearMap = W χ.val := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply (hreal χ.val _).mpr
      intro a
      obtain ⟨z, y, hzy⟩ := hsplit a
      let az : A := ⟨(z : L), hZ z.property⟩
      have ha : az + realA y = a := Subtype.ext hzy
      have hxy := (mem_rootSpace H (β χ.val) x).mp hx (realH y)
      have hxy' := congrArg j hxy
      rw [LieHom.map_lie, map_smul, hβReal] at hxy'
      change ⁅ofReal L (((y : B) : D) : L), j x⁆ = _ at hxy'
      have hBracket : ⁅ofReal L (a : L), j x⁆ = ⁅ofReal L (((y : B) : D) : L), j x⁆ := by
        rw [← hzy, map_add, add_lie, hbracketZ, zero_add]
      have hDiff : characterDifferentialValue χ.val (e.symm a) =
          characterDifferentialValue χ.val (e.symm (realA y)) := by
        rw [← ha, map_add, map_add, hcenter χ.val χ.property.2 z, zero_add]
      exact hBracket.trans (hxy'.trans (congrArg (· • j x) hDiff.symm))
    · intro hv
      have hn : ∃ a : A, characterDifferentialValue χ.val (e.symm a) ≠ 0 := by
        by_contra! hz
        apply χ.property.1
        apply differential_injective
        ext X
        simpa [hzeroDiff] using hz (e X)
      obtain ⟨a, ha⟩ := hn
      have hb := bracket_mem_complexDerived (a : L) v
      rw [(hreal χ.val v).mp hv a] at hb
      have hmem : v ∈ complexSubalgebra D.toLieSubalgebra := by
        have hh := (complexSubalgebra D.toLieSubalgebra).smul_mem
          (characterDifferentialValue χ.val (e.symm a))⁻¹ hb
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hh
      obtain ⟨x, hx⟩ := hmem
      change j x = v at hx
      refine ⟨x, (mem_rootSpace H (β χ.val) x).mpr fun h => hj ?_, hx⟩
      rw [LieHom.map_lie, map_smul, hx, ← hi h]
      exact heigen χ.val v hv (i h)
  let toRoot (χ : Ch) : rootSet H := ⟨β χ.val, hβne χ, fun h => by
    have heq := himage χ
    change rootSpace H (β χ.val) = ⊥ at h
    rw [h, Submodule.map_bot] at heq
    exact χ.property.2 heq.symm⟩
  have hinj : Function.Injective toRoot := by
    intro χ ψ heq
    exact Subtype.ext (hdEq _ _ (hcenter _ χ.property.2) (hcenter _ ψ.property.2) (congrArg Subtype.val heq))
  have hsurj : Function.Surjective toRoot := by
    intro α
    obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp α.property.2
    have hv : j x ≠ 0 := fun h => hn (hj (h.trans (map_zero j).symm))
    obtain ⟨b, ψ, hb⟩ := TorusWeightDecomposition.exists_weightBasis (E := F) ρ hsmooth
    have hm (h : H) : ⁅j (h : space D), j x⁆ = α.val h • j x := by
      rw [← LieHom.map_lie, (mem_rootSpace H α.val x).mp hx, map_smul]
    obtain ⟨n, hnβ⟩ := weight_eq_of_eigenvector b.toBasis
      (fun h : H => LieAlgebra.ad ℂ (space L) (j (h : space D)))
      (fun n h => β (ψ n) h)
      (fun n h => by
        change ⁅j (h : space D), b n⁆ = β (ψ n) h • b n
        rw [← hi]
        exact heigen (ψ n) (b n) (hb n) (i h)) α.val hv hm
    have hnχ : W (ψ n) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨b n, hb n, b.toBasis.ne_zero n⟩
    have hne : ψ n ≠ 0 := by
      intro h
      apply α.property.1
      apply LinearMap.ext
      intro h'
      exact (congrFun hnβ h').symm.trans (LinearMap.congr_fun (by rw [h, hzeroβ]) h')
    exact ⟨⟨ψ n, hne, hnχ⟩, Subtype.ext (LinearMap.ext (congrFun hnβ))⟩
  let r := Equiv.ofBijective toRoot ⟨hinj, hsurj⟩
  refine ⟨A, hA, hZ, atlas, instG, hemb, e, he, core, ρ, hρ, i, hi, r,
    fun _ => rfl, fun χ => hcenter χ.val χ.property.2, himage, ?_, ?_⟩
  · intro χ
    change Module.finrank ℂ (W χ.val) = 1
    rw [← himage χ]
    calc
      _ = Module.finrank ℂ (rootSpace H (β χ.val)) :=
        (Submodule.equivMapOfInjective j.toLinearMap hj _).finrank_eq.symm
      _ = 1 := finrank_rootSpace_eq_one hss H hmax _ (toRoot χ).property
  · intro α hα β hβ c hc
    exact proportional_root_eq hss H hmax α β hα hβ c hc

end
end GeoEleven.C05.CompactRootSpaces
