import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaSolvable
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.Group.Pointwise

open scoped ContDiff Manifold Pointwise RightActions
open Set Topology Function

noncomputable section

namespace GeoEleven.D01.IwasawaAdjointProduct

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.IwasawaAdjointProduct

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private smooth_subgroup_lift from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaSolvable
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
open private adEnd_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar

universe u

section

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "R" => End L
local notation "U" => (End L)ˣ
local notation "IR" => 𝓘(ℝ, End L)

local instance : IsTopologicalGroup U := topologicalGroup_of_lieGroup IR ∞
local instance : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
local instance : SecondCountableTopology U :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- The tangent image in ambient endomorphisms depends only on the embedded subgroup. -/
private theorem inclusion_range_eq {S : Subgroup U} (hS : IsClosed (S : Set U))
    {V W : Submodule ℝ R} [ChartedSpace V S] [LieGroup 𝓘(ℝ, V) ∞ S]
    [ChartedSpace W S] [LieGroup 𝓘(ℝ, W) ∞ S]
    (hV : SmoothEmbedding 𝓘(ℝ, V) IR (S.subtype : S → U))
    (hW : SmoothEmbedding 𝓘(ℝ, W) IR (S.subtype : S → U)) :
    range (mfderiv 𝓘(ℝ, V) IR (fun z : S => z.val.val) 1) =
      range (mfderiv 𝓘(ℝ, W) IR (fun z : S => z.val.val) 1) := by
  let : T2Space S := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  have hcross (X Y : Submodule ℝ R)
      [ChartedSpace X S] [LieGroup 𝓘(ℝ, X) ∞ S]
      [ChartedSpace Y S] [LieGroup 𝓘(ℝ, Y) ∞ S]
      (hX : SmoothEmbedding 𝓘(ℝ, X) IR (S.subtype : S → U))
      (hY : SmoothEmbedding 𝓘(ℝ, Y) IR (S.subtype : S → U)) :
      range (mfderiv 𝓘(ℝ, X) IR (fun z : S => z.val.val) 1) ⊆
        range (mfderiv 𝓘(ℝ, Y) IR (fun z : S => z.val.val) 1) := by
    have hId : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ (id : S → S) := by
      exact smooth_subgroup_lift hS hY S.subtype (fun s => s.property) hX.1.1
    have hval : ContMDiff 𝓘(ℝ, Y) IR ∞ (fun z : S => z.val.val) :=
      Units.contMDiff_val.comp hY.1.1
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (mfderiv_comp_apply (I' := 𝓘(ℝ, Y)) (f := id) (1 : S)
      (hval.mdifferentiableAt (by simp)) (hId.mdifferentiableAt (by simp)) v).symm⟩
  exact Subset.antisymm (hcross V W hV hW) (hcross W V hW hV)

private theorem inclusion_derivative_injective {S : Type u} [TopologicalSpace S]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V S]
    {f : S → U} (hf : SmoothEmbedding 𝓘(ℝ, V) IR f) {z : S} (hz : f z = 1) :
    Injective (mfderiv 𝓘(ℝ, V) IR (fun x => (f x).val) z) := by
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, V)) (I' := IR) (I'' := IR)
    z ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.1.1.mdifferentiableAt (by simp)) hz
  rw [unitsDerivative] at h
  intro v w hvw
  exact hf.1.2 z ((h v).symm.trans (hvw.trans (h w)))

private theorem adjoint_inclusion_range (d : CartanData.Data L)
    {V : Submodule ℝ R} [ChartedSpace V (identityComponentValue L)]
    [LieGroup 𝓘(ℝ, V) ∞ (identityComponentValue L)]
    (hV : SmoothEmbedding 𝓘(ℝ, V) IR
      ((identityComponentValue L).subtype : identityComponentValue L → U)) :
    range (mfderiv 𝓘(ℝ, V) IR (fun g : identityComponentValue L => g.val.val) 1) =
      range (AdjointPolar.adEnd (L := L)) := by
  obtain ⟨X, c, m, g, hX, e, he⟩ :=
    (GeoEleven.AutomorphismLie.automorphismLieGroups (L := L)).2
  letI := c
  letI := m
  letI := g
  letI := TangentLie.tangentLieRingValue (E := X) (G := identityComponentValue L)
  letI := TangentLie.tangentLieAlgebraValue (E := X) (G := identityComponentValue L)
  have had (x : L) : AdjointPolar.adEnd x =
      (LieDerivation.ad ℝ L x).toLinearMap.toContinuousLinearMap := by
    ext y
    change ⁅x, y⁆ = (LieDerivation.ad ℝ L x).toLinearMap y
    simp only [LieDerivation.coe_ad_apply_eq_ad_apply]
    rfl
  rw [inclusion_range_eq (GeoEleven.AutomorphismLie.identityComponentClosed (L := L)) hV hX]
  ext T
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨x, hx, _⟩ :=
      GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique ℝ L d.radical_eq_bot (e v)
    refine ⟨x, ?_⟩
    rw [had, hx]
    exact he v
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := e.surjective (LieDerivation.ad ℝ L x)
    refine ⟨v, ?_⟩
    have hv' : e v = LieDerivation.ad ℝ L x := hv
    rw [← he v, had, hv']

private theorem compact_inclusion_range (d : CartanData.Data L)
    {W : Submodule ℝ R} [ChartedSpace W (AdjointPolar.compactSubgroupValue d)]
    [LieGroup 𝓘(ℝ, W) ∞ (AdjointPolar.compactSubgroupValue d)]
    (hW : SmoothEmbedding 𝓘(ℝ, W) IR
      ((AdjointPolar.compactSubgroupValue d).subtype : AdjointPolar.compactSubgroupValue d → U)) :
    range (mfderiv 𝓘(ℝ, W) IR
      (fun k : AdjointPolar.compactSubgroupValue d => k.val.val) 1) =
        AdjointPolar.adEnd '' (CartanData.kValue L d : Set L) := by
  obtain ⟨_, X, _, c, _, m, _, g, _, hX, hRange, _⟩ := GeoEleven.D01.AdjointPolar.polar d
  letI := c
  letI := m
  letI := g
  rw [inclusion_range_eq ((GeoEleven.D01.AdjointPolar.compactAndFixed d).1.isClosed) hW hX]
  exact hRange

private theorem identity_component_connected : ConnectedSpace (identityComponentValue L) := by
  let F := automorphismsValue L
  let F₀ := Subgroup.connectedComponentOfOne F
  let H := identityComponentValue L
  let i : F₀ → H := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
  let : ConnectedSpace F₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact Function.Surjective.connectedSpace (f := i)
    (fun ⟨_, h⟩ => by
      rcases h with ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

end

section

variable {E F V R : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]
  {K B H : Type u} [Group K] [Group B] [Group H]
  [TopologicalSpace K] [TopologicalSpace B] [TopologicalSpace H]
  [ChartedSpace E K] [ChartedSpace F B] [ChartedSpace V H]
  [LieGroup 𝓘(ℝ, E) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ B] [LieGroup 𝓘(ℝ, V) ∞ H]

omit [LieGroup 𝓘(ℝ, E) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ B] in
private theorem product_derivative
    {f : K → R} {g : B → R}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, R) ∞ g)
    (hf₁ : f 1 = 1) (hg₁ : g 1 = 1) (v : E × F) :
    (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, R)
      (fun p : K × B => f p.1 * g p.2) (1, 1) v : R) =
      (· + · : R → R → R) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) f 1 v.1) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) g 1 v.2) := by
  let J := 𝓘(ℝ, E).prod 𝓘(ℝ, F)
  have hf' := (hf.mdifferentiableAt (x := (1 : K)) (by simp)).hasMFDerivAt.comp
    (1, 1) (hasMFDerivAt_fst (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) ((1, 1) : K × B))
  have hg' := (hg.mdifferentiableAt (x := (1 : B)) (by simp)).hasMFDerivAt.comp
    (1, 1) (hasMFDerivAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) ((1, 1) : K × B))
  have h := congrArg (fun D : (E × F) →L[ℝ] R => D v) (hf'.mul' hg').mfderiv
  simp only [Function.comp_apply, hf₁, hg₁] at h
  let df : E →L[ℝ] R := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) f 1
  let dg : F →L[ℝ] R := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) g 1
  change _ = 1 * dg v.2 + df v.1 * 1 at h
  change (mfderiv J 𝓘(ℝ, R) (fun p : K × B => f p.1 * g p.2) (1, 1) v : R) =
    df v.1 + dg v.2
  exact h.trans (by simp [add_comm])

private def shift (p : K × B) :
    Diffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (K × B) (K × B) ∞ where
  toFun x := (p.1⁻¹ * x.1, x.2 * p.2⁻¹)
  invFun x := (p.1 * x.1, x.2 * p.2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (contMDiff_const.mul contMDiff_fst).prodMk
    (contMDiff_snd.mul contMDiff_const)
  contMDiff_invFun := (contMDiff_const.mul contMDiff_fst).prodMk
    (contMDiff_snd.mul contMDiff_const)

private def translate (a b : H) : Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) H H ∞ where
  toFun x := a * x * b
  invFun x := a⁻¹ * x * b⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  contMDiff_toFun := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  contMDiff_invFun := (contMDiff_const.mul contMDiff_id).mul contMDiff_const

private theorem product_localDiffeomorph (i : K →* H) (j : B →* H)
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun p : K × B => i p.1 * j p.2) (1, 1)) :
    IsLocalDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun p : K × B => i p.1 * j p.2) := by
  intro p
  let s := shift (E := E) (F := F) p
  let t := translate (V := V) (i p.1) (j p.2)
  have hs : s p = (1, 1) := by change (p.1⁻¹ * p.1, p.2 * p.2⁻¹) = _; simp
  -- These translations reduce the multiplication map near any pair to the identity pair.
  have hprod := (s.isLocalDiffeomorph p).comp 𝓘(ℝ, V) H (hs.symm ▸ (show
    IsLocalDiffeomorphAt _ _ _ (fun p : K × B => i p.1 * j p.2) (1, 1) from h))
  have ht := hprod.comp 𝓘(ℝ, V) H (t.isLocalDiffeomorph _)
  have heq : (t : H → H) ∘ ((fun p : K × B => i p.1 * j p.2) ∘ s) =
      fun p : K × B => i p.1 * j p.2 := by
    funext x
    change i p.1 * (i (p.1⁻¹ * x.1) * j (x.2 * p.2⁻¹)) * j p.2 = _
    simp [mul_assoc]
  exact heq ▸ ht

end

set_option maxHeartbeats 1600000 in
theorem adjointProduct : adjointProductType.{u} := by
  classical
  intro L _ _ _ d a ha H₀ hreg H K V W cH gH cK gK hH hK
  let R := End L
  let U := Rˣ
  let I := 𝓘(ℝ, R)
  let J := 𝓘(ℝ, V)
  let IK := 𝓘(ℝ, W)
  let s := a ⊔ IwasawaAlgebra.positiveSubspaceValue L a H₀
  let k := CartanData.kValue L d
  let D := AdjointPolar.adEnd (L := L)
  have hc : IsCompl k s := (GeoEleven.D01.IwasawaAlgebra.linear_decomposition L d a ha H₀ hreg).2
  let : IsTopologicalGroup U := topologicalGroup_of_lieGroup I ∞
  let : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology U := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : T2Space H := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space K := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  let : ConnectedSpace H := identity_component_connected
  obtain ⟨A, N, B, hA, hN, _, hBclosed, htrivial, VA, VN, VB, cA, cN, cB,
    gA, gN, gB, hAE, hNE, hBE, hBrange, eAN, heAN⟩ :=
      GeoEleven.D01.IwasawaSolvable.solvable L d a ha H₀ hreg V hH
  letI := cA
  letI := cN
  letI := cB
  letI := gA
  letI := gN
  letI := gB
  let : T2Space B := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  letI : NormedAddCommGroup (W × VB) := Prod.normedAddCommGroup
  letI : NormedSpace ℝ (W × VB) := Prod.normedSpace
  let IB := 𝓘(ℝ, VB)
  let P := IK.prod IB
  let i : K →* H := Subgroup.inclusion (show K ≤ H from inf_le_left)
  let j : B →* H := B.subtype
  let f (p : K × B) : H := i p.1 * j p.2
  let valH (h : H) : R := h.val.val
  let valK (x : K) : R := x.val.val
  let valB (y : B) : R := y.val.val.val
  have hi : ContMDiff IK J ∞ i :=
    smooth_subgroup_lift (GeoEleven.AutomorphismLie.identityComponentClosed (L := L))
      hH K.subtype (fun x => x.property.1) hK.1.1
  have hf : ContMDiff P J ∞ f :=
    (hi.comp contMDiff_fst).mul (hBE.1.1.comp contMDiff_snd)
  have hvalH : ContMDiff J I ∞ valH := Units.contMDiff_val.comp hH.1.1
  have hvalK : ContMDiff IK I ∞ valK := Units.contMDiff_val.comp hK.1.1
  have hvalB : ContMDiff IB I ∞ valB := Units.contMDiff_val.comp (hH.1.1.comp hBE.1.1)
  let dH : V →L[ℝ] R := mfderiv J I valH 1
  let dK : W →L[ℝ] R := mfderiv IK I valK 1
  let dB : VB →L[ℝ] R := mfderiv IB I valB 1
  let df : (W × VB) →L[ℝ] V := mfderiv P J f (1, 1)
  have hHran : range dH = range D := adjoint_inclusion_range d hH
  have hKran : range dK = D '' (k : Set L) := compact_inclusion_range d hK
  have hAd : IwasawaAdjointN.adEnd (L := L) = (D : L → R) := by
    funext x
    ext y
    change (LieDerivation.ad ℝ L x).toLinearMap y = ⁅x, y⁆
    simp only [LieDerivation.coe_ad_apply_eq_ad_apply]
    rfl
  have hBran : range dB = D '' (s : Set L) := by
    rw [← hAd]
    exact hBrange
  have hHi : Injective dH := inclusion_derivative_injective hH rfl
  have hKi : Injective dK := inclusion_derivative_injective hK rfl
  have hBi : Injective dB := by
    have hcomp := mfderiv_comp_apply_of_eq (I := IB) (I' := J) (I'' := I)
      (1 : B) (hvalH.mdifferentiableAt (by simp))
      (hBE.1.1.mdifferentiableAt (by simp)) (show j 1 = 1 from rfl)
    intro x y hxy
    apply hBE.1.2 1
    apply hHi
    exact (hcomp x).symm.trans (hxy.trans (hcomp y))
  -- In ambient endomorphisms the two identity derivatives add.
  have hdf (v : W × VB) : (dH (df v) : R) = dK v.1 + dB v.2 := by
    have hcomp := mfderiv_comp_apply_of_eq (I := P) (I' := J) (I'' := I)
      ((1 : K), (1 : B)) (hvalH.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) (show f (1, 1) = 1 by simp [f]) v
    exact hcomp.symm.trans (product_derivative hvalK hvalB rfl rfl v)
  have hinj : Injective df := by
    suffices hzero : ∀ v : W × VB, df v = 0 → v = 0 by
      intro v w h
      exact sub_eq_zero.mp (hzero (v - w) ((df.map_sub v w).trans (sub_eq_zero.mpr h)))
    intro v hv
    have hkv : dK v.1 ∈ D '' (k : Set L) := hKran ▸ mem_range_self v.1
    have hbv : dB v.2 ∈ D '' (s : Set L) := hBran ▸ mem_range_self v.2
    obtain ⟨x, hx, hxe⟩ := hkv
    obtain ⟨y, hy, hye⟩ := hbv
    have hxy : D (x + y) = D 0 := by rw [map_add, hxe, hye, ← hdf, hv, map_zero, map_zero]
    have hxny := eq_neg_of_add_eq_zero_left ((adEnd_injective d) hxy)
    have hx0 : x = 0 := Submodule.disjoint_def.mp hc.disjoint x hx
      (hxny.symm ▸ s.neg_mem hy)
    have hy0 : y = 0 := by simpa [hx0] using ((adEnd_injective d) hxy)
    apply Prod.ext
    · apply hKi
      change dK v.1 = dK 0
      rw [← hxe, hx0, map_zero, map_zero]
    · apply hBi
      change dB v.2 = dB 0
      rw [← hye, hy0, D.map_zero]
      exact dB.toLinearMap.map_zero.symm
  have hsurj : Surjective df := by
    intro w
    have hw : dH w ∈ range D := hHran ▸ mem_range_self w
    obtain ⟨z, hz⟩ := hw
    have hmem : z ∈ k ⊔ s := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨v, hv⟩ : D x ∈ range dK := hKran.symm ▸ mem_image_of_mem D hx
    obtain ⟨t, ht⟩ : D y ∈ range dB := hBran.symm ▸ mem_image_of_mem D hy
    refine ⟨(v, t), hHi ?_⟩
    rw [hdf, hv, ht, ← map_add, hz]
  have hlocal₁ : IsLocalDiffeomorphAt P J ∞ f (1, 1) := by
    have hmodel : 𝓘(ℝ, W × VB) = P := modelWithCornersSelf_prod
    letI : ChartedSpace (W × VB) (K × B) :=
      (inferInstance : ChartedSpace (ModelProd W VB) (K × B))
    letI : IsManifold 𝓘(ℝ, W × VB) ∞ (K × B) := hmodel.symm ▸
      (inferInstance : IsManifold P ∞ (K × B))
    have hbij : Bijective (mfderiv P J f (1, 1)) := ⟨hinj, hsurj⟩
    rw [← hmodel] at hf hbij ⊢
    exact (GeoEleven.localInverse hf hbij).choose
  have hlocal : IsLocalDiffeomorph P J ∞ f := product_localDiffeomorph i j hlocal₁
  have hfInj : Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    change i x * j y = i x' * j y' at h
    have heq : i (x'⁻¹ * x) = j (y' * y⁻¹) := by
      simp only [map_mul, map_inv]
      calc
        (i x')⁻¹ * i x = (i x')⁻¹ * (i x * j y) * (j y)⁻¹ := by simp [mul_assoc]
        _ = j y' * (j y)⁻¹ := by rw [h]; simp
    have hmem : (j (y' * y⁻¹)).val ∈ K := by
      rw [← heq]
      exact (x'⁻¹ * x).property
    have hy : y' = y := mul_inv_eq_one.mp (htrivial (y' * y⁻¹) hmem)
    subst y'
    have hix : i x = i x' := mul_right_cancel h
    have hx : x = x' := Subtype.ext (congrArg (fun z : H => z.val) hix)
    exact Prod.ext hx rfl
  -- Compute closedness in the ambient group of units.
  have hfClosed : IsClosed (range f) := by
    let C : Set U := (fun h : H => h.val) '' (B : Set H)
    have heq : range f = (fun h : H => h.val) ⁻¹' ((K : Set U) * C) := by
      ext h
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact Set.mem_mul.mpr ⟨x.val, x.property, y.val.val, ⟨y.val, y.property, rfl⟩, rfl⟩
      · intro hh
        rcases Set.mem_mul.mp hh with ⟨x, hx, _, ⟨y, hy, rfl⟩, he⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext he⟩
    rw [heq]
    exact (hBclosed.mul_left_of_isCompact
      (GeoEleven.D01.AdjointPolar.compactAndFixed d).1).preimage continuous_subtype_val
  have hfSurj : Surjective f := range_eq_univ.mp
    (IsClopen.eq_univ ⟨hfClosed, hlocal.isOpen_range⟩ (range_nonempty f))
  let eKB := hlocal.diffeomorphOfBijective ⟨hfInj, hfSurj⟩
  let IAN := 𝓘(ℝ, VA).prod 𝓘(ℝ, VN)
  let eProd : Diffeomorph (IK.prod IAN) P (K × A × N) (K × B) ∞ :=
    { toEquiv := (Equiv.refl K).prodCongr eAN.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (eAN.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (eAN.symm.contMDiff.comp contMDiff_snd) }
  let e := eProd.trans eKB
  refine ⟨A, N, hA, hN, VA, VN, cA, cN, gA, gN, hAE, hNE, e, ?_⟩
  intro p
  change p.1.val * ((eAN p.2).val : H).val = _
  rw [heAN]
  exact (mul_assoc _ _ _).symm

end GeoEleven.D01.IwasawaAdjointProduct
