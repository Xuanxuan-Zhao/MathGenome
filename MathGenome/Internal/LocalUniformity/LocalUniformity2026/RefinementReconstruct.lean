import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RefinementReconstruct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingLocalStep
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.RefinementReconstruct

open StateSpec FiberSpec VerticalSpec VerticalProductSpec MiddleGluingSpec
  RefinementPrepareSpec RefinementReconstructSpec
open scoped Topology Matrix Manifold ContDiff

universe u v
noncomputable section

set_option backward.isDefEq.respectTransparency false

section Product

variable {H G' : Type*} [Group H] [Group G']
variable (U : Subgroup (H × G')) (K : Subgroup H) [K.Normal]

/-- The projection to the old quotient in the first factor and the identity in
the second factor, restricted to the common middle subgroup. -/
def middleProjection : U →* (H ⧸ K) × G' :=
  (((QuotientGroup.mk' K).comp (MonoidHom.fst H G')).prod
    (MonoidHom.snd H G')).comp U.subtype

/-- The kernel of the restricted projection, viewed in the old first factor. -/
theorem projectedKernel_eq :
    (middleProjection U K).ker.map ((MonoidHom.fst H G').comp U.subtype) =
      K ⊓ U.comap (MonoidHom.inl H G') := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (QuotientGroup.mk' K y.val.1, y.val.2) = (1, 1) := hy
    have hx : y.val.1 ∈ K := (QuotientGroup.eq_one_iff y.val.1).mp (congrArg Prod.fst hy')
    have hy₂ : y.val.2 = 1 := congrArg Prod.snd hy'
    refine ⟨hx, ?_⟩
    change (y.val.1, 1) ∈ U
    rw [← hy₂]
    exact y.property
  · rintro ⟨hx, hxU⟩
    refine ⟨⟨(x, 1), hxU⟩, ?_, rfl⟩
    change (QuotientGroup.mk' K x, (1 : G')) = (1, 1)
    exact Prod.ext ((QuotientGroup.eq_one_iff x).mpr hx) rfl

/-- Omitting a point of the old vertical subgroup forces a proper projected kernel. -/
theorem projectedKernel_lt (hU : ¬ K.prod (⊥ : Subgroup G') ≤ U) :
    (middleProjection U K).ker.map ((MonoidHom.fst H G').comp U.subtype) < K := by
  rw [projectedKernel_eq]
  refine lt_of_le_of_ne inf_le_left ?_
  intro hEq
  apply hU
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hy₁ : y = 1 := Subgroup.mem_bot.mp hy
  subst y
  have hx' : x ∈ K ⊓ U.comap (MonoidHom.inl H G') := hEq.symm ▸ hx
  exact hx'.2

end Product

/-- Equality of the projected middle factors determines equality modulo the kernel
of the projection on the first-coordinate image. -/
theorem projection_quotient_eq {U H R : Type*} [Group U] [Group H] [Group R]
    (f : U →* H) (π : U →* R) {K : Subgroup H} [K.Normal]
    (hK : π.ker ≤ K.comap f) {x y : U} (h : π x = π y) :
    QuotientGroup.mk' K (f x) = QuotientGroup.mk' K (f y) := by
  have hxy : x⁻¹ * y ∈ π.ker := by
    change π (x⁻¹ * y) = 1
    simp [h]
  have hf := hK hxy
  change f (x⁻¹ * y) ∈ K at hf
  rw [map_mul, map_inv] at hf
  exact QuotientGroup.eq.mpr hf

private theorem map_exponentialPreimage {H H' : NilpotentLieGroup.{u,v}}
    {K' : Subgroup H'.G} (f : H'.G →* H.G) (J : H'.Algebra →ₗ[ℝ] H.Algebra)
    (hexp : ∀ z, H.exp (J z) = f (H'.exp z)) (W' : Submodule ℝ H'.Algebra)
    (hW' : (W' : Set H'.Algebra) = H'.exp ⁻¹' (K' : Set H'.G))
    (hinj : Function.Injective H.exp) (hsurj' : Function.Surjective H'.exp) :
    (W'.map J : Set H.Algebra) = H.exp ⁻¹' (K'.map f : Set H.G) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
    have hz' : z ∈ (W' : Set H'.Algebra) := hz
    rw [hW'] at hz'
    exact ⟨H'.exp z, hz', (hexp z).symm⟩
  · intro x hx
    obtain ⟨g, hg, hfg⟩ := hx
    obtain ⟨z, rfl⟩ := hsurj' g
    have hJ : J z = x := hinj ((hexp z).trans hfg)
    exact Submodule.mem_map.mpr ⟨z, by
      change z ∈ (W' : Set H'.Algebra)
      rw [hW']
      exact hg, hJ⟩

theorem retainCommonDenominator {ι : Type*} {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (S : Finset ι) (γ : ι → X.AdaptedPolynomial) {R : ℕ} (hR : 0 < R)
    (hγ : ∀ p ∈ S, ∃ q : ℕ, 0 < q ∧ q ≤ R ∧
      NormalSublatticeSpec.CoefficientGrid B.basis q (γ p)) :
    ∃ (T : Finset ι) (q : ℕ), T ⊆ S ∧
      (S.card : ℝ) / R ≤ (T.card : ℝ) ∧ 0 < q ∧ q ≤ R ∧
      ∀ p ∈ T, NormalSublatticeSpec.CoefficientGrid B.basis q (γ p) := by
  classical
  have h (p : ι) : ∃ q : ℕ, p ∈ S → 0 < q ∧ q ≤ R ∧
      NormalSublatticeSpec.CoefficientGrid B.basis q (γ p) := by
    by_cases hp : p ∈ S
    · obtain ⟨q, hq, hqR, hGrid⟩ := hγ p hp
      exact ⟨q, fun _ => ⟨hq, hqR, hGrid⟩⟩
    · exact ⟨1, fun hx => (hp hx).elim⟩
  choose q hq using h
  have hMap : ∀ p ∈ S, q p ∈ Finset.Icc 1 R :=
    fun p hp => Finset.mem_Icc.mpr ⟨(hq p hp).1, (hq p hp).2.1⟩
  have hNonempty : (Finset.Icc 1 R).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR⟩⟩
  have hCount : (Finset.Icc 1 R).card = R := by simp
  have hAvg : (Finset.Icc 1 R).card • ((S.card : ℝ) / R) ≤ (S.card : ℝ) := by
    rw [hCount, nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hR))).le
  obtain ⟨q₀, hq₀, hSize⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hMap hNonempty hAvg
  refine ⟨S.filter (fun p => q p = q₀), q₀, Finset.filter_subset _ _, hSize,
    (Finset.mem_Icc.mp hq₀).1, (Finset.mem_Icc.mp hq₀).2, ?_⟩
  intro p hp
  obtain ⟨hpS, hqEq⟩ := Finset.mem_filter.mp hp
  simpa only [hqEq] using (hq p hpS).2.2



open private coordinates_matrix from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback

/-- A rational section for the restriction of a map to one coefficient
subspace, extended linearly to the entire target. -/
theorem boundedSectionOnSubspace {N R : NilpotentLieGroup.{u,v}}
    {d e n M : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (c : Module.Basis (Fin e) ℝ R.Algebra) (L : N.Algebra →ₗ[ℝ] R.Algebra)
    (W : Submodule ℝ N.Algebra) (a : Module.Basis (Fin n) ℝ W) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    let H := RationalOpsSpec.sumBound d (M * M)
    let Q := RationalOpsSpec.sumBound n (M * RationalOpsSpec.inverseBound n H)
    ∃ S : R.Algebra →ₗ[ℝ] N.Algebra,
      (∀ z, S z ∈ W) ∧
      (∀ z ∈ W.map L, L (S z) = z) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (S (c i)) j) Q) := by
  classical
  dsimp only
  let H := RationalOpsSpec.sumBound d (M * M)
  have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    have hM₀ : 0 < M := hM
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos hM₀ hM₀) _)))
  have hLA (i j) : RationalEntryHeightAtMost
      (c.repr ((L.comp W.subtype) (a i)) j) H :=
    VerticalModels.linearMap_coordinate_height b c L hM hM hL (ha i) j
  obtain ⟨A, hA, hAction⟩ := coordinates_matrix a c (L.comp W.subtype) H hLA
  obtain ⟨J, hJ, hAJA, _⟩ := RationalOps.section A H hH hA
  let Jr := (J.map (Rat.castHom ℝ)).mulVecLin
  let S : R.Algebra →ₗ[ℝ] N.Algebra :=
    W.subtype.comp (a.equivFun.symm.toLinearMap.comp (Jr.comp c.equivFun.toLinearMap))
  have hAJA' : A.map (Rat.castHom ℝ) * J.map (Rat.castHom ℝ) *
      A.map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) := by
    simpa only [Matrix.map_mul] using
      congrArg (fun K : Matrix (Fin e) (Fin n) ℚ => K.map (Rat.castHom ℝ)) hAJA
  refine ⟨S, fun z => (a.equivFun.symm (Jr (c.equivFun z))).property, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    let w : W := ⟨x, hx⟩
    apply c.equivFun.injective
    change c.equivFun ((L.comp W.subtype)
      (a.equivFun.symm (Jr (c.equivFun ((L.comp W.subtype) w))))) =
      c.equivFun ((L.comp W.subtype) w)
    rw [hAction, LinearEquiv.apply_symm_apply, hAction]
    change A.map (Rat.castHom ℝ) *ᵥ
      (J.map (Rat.castHom ℝ) *ᵥ (A.map (Rat.castHom ℝ) *ᵥ a.equivFun w)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAJA']
  · intro i j
    have hJHeight : 1 ≤ RationalOpsSpec.inverseBound n H := by
      unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    apply VerticalModels.linearMap_coordinate_height a b W.subtype hM hJHeight ha
    intro r
    refine ⟨J r i, ?_, ?_⟩
    · change (J r i : ℝ) = (a.equivFun (a.equivFun.symm (Jr (c.equivFun (c i))))) r
      rw [LinearEquiv.apply_symm_apply]
      simp [Jr, Matrix.mulVec, dotProduct, Module.Basis.equivFun_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
    · have hb : rationalHeight (J r i) ≤ RationalOpsSpec.inverseBound n H := by
        simpa only [Fintype.card_fin, rationalHeight, RationalOpsSpec.height] using hJ r i
      exact_mod_cast hb

open private rational_of_exponential_preimage from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback

/-- An image basis certifies the exact first projection, in the original
ambient coordinates. The same bound applies separately to every layer. -/
theorem projectedSubgroupHeight {N R : NilpotentLieGroup.{u,v}} {k d e n M : ℕ}
    {Y : FilteredNilmanifold R k} (D : AdaptedIntegralBasis Y e)
    (b : Module.Basis (Fin d) ℝ N.Algebra)
    (π : N.G →* R.G) (L : N.Algebra →ₗ[ℝ] R.Algebra)
    (hexp : ∀ z, R.exp (L z) = π (N.exp z))
    (U : Subgroup N.G) (W : Submodule ℝ N.Algebra)
    (hW : (W : Set N.Algebra) = N.exp ⁻¹' (U : Set N.G))
    (a : Module.Basis (Fin n) ℝ W) (hM : 1 ≤ M)
    (hD : ChartSpec.RationalBasis D.basis M)
    (hL : ∀ i j, RationalEntryHeightAtMost (D.basis.repr (L (b i)) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    D.subgroupHeightAtMost (U.map π) (max M (RationalOpsSpec.sumBound d (M * M)) : ℕ) := by
  let Q := max M (RationalOpsSpec.sumBound d (M * M))
  have hImage := map_exponentialPreimage π L hexp W hW
    (Bch.diffeomorphism R).1.injective (Bch.diffeomorphism N).2.1.surjective
  obtain ⟨r, w, _, hw⟩ := VerticalModels.basisOf_image_height b D.basis L W a hM hM hL ha
  have hw' (i j) : RationalEntryHeightAtMost (D.basis.repr (w i : R.Algebra) j) Q := by
    obtain ⟨q, he, hb⟩ := hw i j
    exact ⟨q, he, hb.trans (by exact_mod_cast le_max_right M (RationalOpsSpec.sumBound d (M * M)))⟩
  exact ⟨rational_of_exponential_preimage Y D _ (W.map L) r w M Q hM hD
    (le_max_left _ _) hImage hw', W.map L, r, w, hImage, hw'⟩

open private log_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice

/-- The kernel of the projected middle group has exactly the intersection
of the original exponential preimage with the linear kernel. -/
theorem restrictedKernelExponential {N R : NilpotentLieGroup.{u,v}}
    (U : Subgroup N.G) (W : Submodule ℝ N.Algebra)
    (hW : (W : Set N.Algebra) = N.exp ⁻¹' (U : Set N.G))
    (π : N.G →* R.G) (L : N.Algebra →ₗ[ℝ] R.Algebra)
    (hexp : ∀ z, π (N.exp z) = R.exp (L z)) :
    ((W ⊓ L.ker : Submodule ℝ N.Algebra) : Set N.Algebra) =
      N.exp ⁻¹' (((π.comp U.subtype).ker.map U.subtype : Subgroup N.G) : Set N.G) := by
  have hzero : R.exp 0 = 1 := by
    have h := (Bch.diffeomorphism R).2.1 1
    rwa [log_one R] at h
  ext z
  constructor
  · rintro ⟨hz, hL⟩
    have hzU : N.exp z ∈ U := by
      change z ∈ N.exp ⁻¹' (U : Set N.G)
      rwa [← hW]
    refine ⟨⟨N.exp z,hzU⟩, ?_, rfl⟩
    change π (N.exp z) = 1
    rw [hexp, LinearMap.mem_ker.mp hL, hzero]
  · rintro ⟨x, hx, he⟩
    have hxU : z ∈ W := by
      change z ∈ (W : Set N.Algebra)
      rw [hW]
      change N.exp z ∈ U
      exact he ▸ x.property
    refine ⟨hxU, LinearMap.mem_ker.mpr ?_⟩
    apply (Bch.diffeomorphism R).1.injective
    rw [hzero, ← hexp, ← he]
    exact hx

/-- The restricted linear kernel is the image of the original subspace
under the complementary projection. -/
theorem kernelAsImage {A C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup C] [Module ℝ C] (W : Submodule ℝ A)
    (L : A →ₗ[ℝ] C) (S : C →ₗ[ℝ] A)
    (hS : ∀ z, S z ∈ W) (hRight : ∀ z ∈ W.map L, L (S z) = z) :
    W.map (LinearMap.id - S.comp L) = W ⊓ L.ker := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hRight (L x) ⟨x, hx, rfl⟩
    refine ⟨W.sub_mem hx (hS (L x)), LinearMap.mem_ker.mpr ?_⟩
    change L (x - S (L x)) = 0
    rw [map_sub, h, sub_self]
  · rintro ⟨hz, hk⟩
    refine ⟨z, hz, ?_⟩
    change z - S (L z) = z
    rw [LinearMap.mem_ker.mp hk, map_zero, sub_zero]


open private lattice_comap layer_lattice_comap from MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupFiltration

/-- Transfer the actual image layers and intersection lattice to an intrinsic
realization of the first projection. -/
theorem realizeImageFiltration {G H : NilpotentLieGroup.{u,v}} {k d R : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (A : ℕ → Subgroup G.G)
    (hA₁ : A 1 = A 0) (hAnti : Antitone A)
    (hTriv : ∀ i, k < i → A i = ⊥)
    (hCom : ∀ i j, ⁅A i, A j⁆ ≤ A (i + j))
    (hHeight : ∀ i, B.subgroupHeightAtMost (A i) R)
    (f : H.G ≃* A 0) (hf : Continuous f) (hfs : Continuous f.symm) :
    ∃ Y : FilteredNilmanifold H k,
      let incl := (A 0).subtype.comp f.toMonoidHom
      Topology.IsEmbedding incl ∧ Y.lattice = X.lattice.comap incl ∧
      ∀ i, (Y.layer i).map incl = A i := by
  let F : H.G ≃ₜ A 0 := ⟨f.toEquiv, hf, hfs⟩
  let incl : H.G →* G.G := (A 0).subtype.comp f.toMonoidHom
  have hi : Topology.IsEmbedding incl := Topology.IsEmbedding.subtypeVal.comp F.isEmbedding
  have hRange : incl.range = A 0 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (f y).property
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
  let T (i : ℕ) : Subgroup H.G := (A i).comap incl
  have hT (i : ℕ) : (T i).map incl = A i := by
    change ((A i).comap incl).map incl = A i
    rw [Subgroup.map_comap_eq, hRange, inf_eq_right.mpr (hAnti (Nat.zero_le i))]
  have hLat : IsLattice (X.lattice.comap incl) :=
    lattice_comap f hf hfs _ (hHeight 0).1.2
  have hLC (i : ℕ) : IsLattice ((X.lattice.subgroupOf (A 0)).subgroupOf
      ((A i).subgroupOf (A 0))) := by
    let g := Subgroup.subgroupOfEquivOfLe (hAnti (Nat.zero_le i))
    exact lattice_comap g ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      ((continuous_subtype_val.subtype_mk _).subtype_mk _) _ (hHeight i).1.2
  let Y : FilteredNilmanifold H k :=
    { lattice := X.lattice.comap incl
      isLattice := hLat
      layer := T
      layer_zero := by ext x; simp only [Subgroup.mem_top, iff_true]; exact hRange.le ⟨x,rfl⟩
      layer_one := by
        change (A 1).comap incl = _
        rw [hA₁]
        ext x
        simp only [Subgroup.mem_top, iff_true]
        exact hRange.le ⟨x,rfl⟩
      decreasing := fun _ _ h => Subgroup.comap_mono (hAnti h)
      trivial := fun i h => by
        change (A i).comap incl = ⊥
        rw [hTriv i h]
        exact (incl.ker_eq_bot_iff).mpr hi.injective
      commutator_le := fun i j => by
        change ⁅T i, T j⁆ ≤ (A (i + j)).comap incl
        rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, hT i, hT j]
        exact hCom i j
      closed := fun i => (HaarSubgroupGeometry.rationalSubgroup_isClosed X _ (hHeight i).1).preimage hi.continuous
      connected := fun i => by
        refine ⟨⟨1, (T i).one_mem⟩, hi.isInducing.isPreconnected_image.mp ?_⟩
        change IsPreconnected (((T i).map incl : Subgroup G.G) : Set G.G)
        rw [hT]
        exact (hHeight i).1.1.2
      rational := fun i => layer_lattice_comap f hf hfs _ _ (hLC i) }
  exact ⟨Y, hi, rfl, hT⟩

/-- Construct the projected model with its own image filtration and the
intersection lattice inherited from the original nilmanifold. -/
theorem realizeProjectedSubgroup {N G : NilpotentLieGroup.{u,v}}
    {m k d R : ℕ} {Z : FilteredNilmanifold N m} {X : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis X d) (U : Subgroup N.G) (π : N.G →* G.G)
    (hπ : ∀ i, (Z.layer i).map π ≤ X.layer i)
    (hHeight : ∀ i, B.subgroupHeightAtMost ((U ⊓ Z.layer i).map π) R) :
    ∃ (H : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold H k)
      (f : H.G ≃* U.map π) (J : H.Algebra →ₗ[ℝ] G.Algebra),
      let incl := (U.map π).subtype.comp f.toMonoidHom
      Continuous f ∧ Continuous f.symm ∧ Topology.IsEmbedding incl ∧ Function.Injective J ∧
      (∀ x, G.exp (J x) = incl (H.exp x)) ∧
      Y.lattice = X.lattice.comap incl ∧
      ∀ i, (Y.layer i).map incl = (U ⊓ Z.layer i).map π := by
  let A (i : ℕ) := (U ⊓ Z.layer i).map π
  have h0 : A 0 = U.map π := by simp [A, Z.layer_zero]
  have h1 : A 1 = A 0 := by simp [A, Z.layer_zero, Z.layer_one]
  have hLayer (i : ℕ) : A i ≤ X.layer i := (Subgroup.map_mono inf_le_right).trans (hπ i)
  have hAnti : Antitone A := fun i j hij => Subgroup.map_mono (inf_le_inf_left _ (Z.decreasing hij))
  have hTriv (i : ℕ) (hi : k < i) : A i = ⊥ :=
    le_bot_iff.mp ((hLayer i).trans (X.trivial i hi).le)
  have hCom (i j : ℕ) : ⁅A i, A j⁆ ≤ A (i + j) := by
    change ⁅(U ⊓ Z.layer i).map π, (U ⊓ Z.layer j).map π⁆ ≤ (U ⊓ Z.layer (i+j)).map π
    rw [← Subgroup.map_commutator]
    apply Subgroup.map_mono
    exact le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans
      (Subgroup.commutator_le.mpr fun _ hx _ hy => U.mul_mem
        (U.mul_mem (U.mul_mem hx hy) (U.inv_mem hx)) (U.inv_mem hy)))
      ((Subgroup.commutator_mono inf_le_right inf_le_right).trans (Z.commutator_le i j))
  have hU : IsRationalSubgroup X.lattice (U.map π) := h0 ▸ (hHeight 0).1
  obtain ⟨S, H, f, L, _, _, hf, hfs, hExp, _, _⟩ :=
    HaarSubgroupFiltration.intrinsicFiltration X (U.map π) hU
  have hTransfer : ∀ (f : H.G ≃* A 0) (hf : Continuous f) (hfs : Continuous f.symm),
      ∃ Y : FilteredNilmanifold H k,
        let incl := (A 0).subtype.comp f.toMonoidHom
        Topology.IsEmbedding incl ∧ Y.lattice = X.lattice.comap incl ∧
        ∀ i, (Y.layer i).map incl = A i :=
    fun f hf hfs => realizeImageFiltration B A h1 hAnti hTriv hCom hHeight f hf hfs
  have hTransfer' : ∀ (f : H.G ≃* U.map π) (hf : Continuous f) (hfs : Continuous f.symm),
      ∃ Y : FilteredNilmanifold H k,
        let incl := (U.map π).subtype.comp f.toMonoidHom
        Topology.IsEmbedding incl ∧ Y.lattice = X.lattice.comap incl ∧
        ∀ i, (Y.layer i).map incl = A i := by
    convert hTransfer using 1
    rw [h0]
  obtain ⟨Y, hemb, hlat, hYL⟩ := hTransfer' f hf hfs
  let J := S.toSubmodule.subtype.comp L.toLinearMap
  exact ⟨H, Y, f, J, hf, hfs, hemb, Subtype.val_injective.comp L.injective,
    fun x => (hExp x).symm, hlat, hYL⟩

open private evalArray_injective from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingCoordinates

open private section_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback

section QuantitativeGradedLift

open MiddleGluingSpec

variable {N R : NilpotentLieGroup.{u,v}} {k d e M : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold R k}
    (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    (W : GradedSubgroup X.toFilteredLieGroup)
    (P : N.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (W' : GradedSubgroup Y.toFilteredLieGroup)
    (hP : ∀ i, W'.space i = (W.space i).map P.toLinearMap)
    (π : N.G →* R.G) (hexp : ∀ z, π (N.exp z) = R.exp (P z))
    (S : Fin (k + 1) → R.Algebra →ₗ[ℝ] N.Algebra)
    (hS : ∀ (i : Fin (k + 1)) z, S i z ∈ W.space i)
    (hRight : ∀ (i : Fin (k + 1)) z, z ∈ (W.space i).map P.toLinearMap → P (S i z) = z)
    (hM : 1 ≤ M)
    (hEntry : ∀ i a b, RationalEntryHeightAtMost (B.basis.repr (S i (D.basis a)) b) M)

include hP hexp hS hRight hM hEntry in
/-- The graded section lifts each normalized coefficient and preserves its
degree, using the same interval length before and after lifting. -/
theorem liftSmoothGraded {g : ℝ → R.G} {H Q : ℝ}
    (hg : W'.Contains g)
    (hsmooth : D.smoothOn g ⟨0, H⟩ Q) :
    ∃ f : ℝ → N.G, W.Contains f ∧ (∀ t, π (f t) = g t) ∧
      B.smoothOn f ⟨0, H⟩ (((e : ℝ) * M) * Q) := by
  obtain ⟨a, ha, hEval⟩ := hg
  obtain ⟨_, hH, x, hx, hLog⟩ := hsmooth
  have hEq : x = fun i => H ^ i.val • a i := by
    apply evalArray_injective D.basis
    funext t
    have ht := hLog (t * H)
    rw [hEval, (Bch.diffeomorphism R).1] at ht
    change _ = ∑ i : Fin (k + 1), ((t * H - 0) / H) ^ i.val • x i at ht
    rw [sub_zero, mul_div_cancel_right₀ _ (ne_of_gt hH)] at ht
    unfold MiddleGluing.evalArray
    rw [← ht]
    simp [smul_smul, mul_pow]
  let p : X.AdaptedPolynomial :=
    ⟨fun i => S i (a i), fun i => W.layer_le i (hS i _)⟩
  refine ⟨p.eval, ⟨_, fun i => hS i _, fun _ => rfl⟩, ?_,
    ⟨⟨p, rfl⟩, hH, fun i => S i (x i), ?_, ?_⟩⟩
  · intro t
    change π (N.exp (∑ i : Fin (k + 1), t ^ i.val • S i (a i))) = g t
    rw [hexp, hEval]
    congr 1
    change P.toLinearMap _ = _
    have hr (i : Fin (k + 1)) : P (S i (a i)) = a i :=
      hRight i _ (by rw [← hP]; exact ha i)
    simp [map_sum, hr]
  · intro i
    exact ((section_bounds B D (S i) hM (hEntry i)).1 (x i)).trans
      (mul_le_mul_of_nonneg_left (hx i) (by positivity))
  · intro t
    change N.log (N.exp (∑ i : Fin (k + 1), t ^ i.val • S i (a i))) = _
    rw [(Bch.diffeomorphism N).1, hEq]
    change _ = ∑ i : Fin (k + 1), ((t - 0) / H) ^ i.val • S i (H ^ i.val • a i)
    simp only [sub_zero, map_smul, smul_smul, ← mul_pow, div_mul_cancel₀ _ (ne_of_gt hH)]

include hP hexp hS hRight hM hEntry in
/-- The same graded sections clear all denominators simultaneously. The
numerators of the original and lifted polynomials can be unbounded. -/
theorem liftRationalGraded {g : ℝ → R.G} {Q : ℝ}
    (hg : W'.Contains g)
    (hrat : D.denominatorAtMost g Q) :
    ∃ f : ℝ → N.G, W.Contains f ∧ (∀ t, π (f t) = g t) ∧
      B.denominatorAtMost f ((M : ℝ) ^ ((k + 1) * (e * d)) * Q) := by
  classical
  obtain ⟨a, ha, hEval⟩ := hg
  obtain ⟨_, q, hq, hqQ, x, hx, hLog⟩ := hrat
  have hax : a = x := by
    apply evalArray_injective D.basis
    funext t
    have ht := hLog t
    rw [hEval, (Bch.diffeomorphism R).1] at ht
    exact ht
  subst x
  have hClear i := (section_bounds B D (S i) hM (hEntry i)).2
  choose c hc hcM hClear using hClear
  have hGrid i j : ∃ z : ℤ, ((c i * q : ℕ) : ℝ) * B.basis.repr (S i (a i)) j = z := by
    choose m hm using hx i
    choose n hn using fun l : Fin e => hClear i l j
    refine ⟨∑ l : Fin e, m l * n l, ?_⟩
    have hx' : B.basis.repr (S i (a i)) j =
        ∑ l : Fin e, D.basis.repr (a i) l * B.basis.repr (S i (D.basis l)) j := by
      conv_lhs => rw [← D.basis.sum_repr (a i)]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hx', Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Int.cast_mul, ← hm l, ← hn l]
    ring
  let C := ∏ i : Fin (k + 1), c i
  have hC : 0 < C := Finset.prod_pos fun i _ => hc i
  have hCM : C ≤ M ^ ((k + 1) * (e * d)) := by
    calc
      C ≤ ∏ _ : Fin (k + 1), M ^ (e * d) := by
        exact Finset.prod_le_prod fun i _ => (hcM i).trans_eq (by rw [Nat.mul_comm])
      _ = M ^ ((k + 1) * (e * d)) := by
        simp [← pow_mul, Nat.mul_comm (e * d) (k + 1)]
  let p : X.AdaptedPolynomial :=
    ⟨fun i => S i (a i), fun i => W.layer_le i (hS i _)⟩
  refine ⟨p.eval, ⟨_, fun i => hS i _, fun _ => rfl⟩, ?_,
    ⟨⟨p, rfl⟩, C * q, Nat.mul_pos hC hq, ?_, fun i => S i (a i), ?_, ?_⟩⟩
  · intro t
    change π (N.exp (∑ i : Fin (k + 1), t ^ i.val • S i (a i))) = g t
    rw [hexp, hEval]
    congr 1
    change P.toLinearMap _ = _
    have hr (i : Fin (k + 1)) : P (S i (a i)) = a i :=
      hRight i _ (by rw [← hP]; exact ha i)
    simp [map_sum, hr]
  · push_cast
    exact mul_le_mul (by exact_mod_cast hCM) hqQ (Nat.cast_nonneg _) (by positivity)
  · intro i j
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (f := c) (Finset.mem_univ i)
    obtain ⟨z, hz⟩ := hGrid i j
    refine ⟨(m : ℤ) * z, ?_⟩
    dsimp only [C]
    rw [hm, Int.cast_mul, Int.cast_natCast, ← hz]
    push_cast
    ring
  · intro t
    change N.log (N.exp (∑ i : Fin (k + 1), t ^ i.val • S i (a i))) = _
    rw [(Bch.diffeomorphism N).1]

end QuantitativeGradedLift

/-- Rationality passes to a subgroup inside the intrinsic first projection
equipped with its intersection lattice. -/

theorem rationalInImageModel {G H : NilpotentLieGroup.{u,v}}
    {k m : ℕ} (X : FilteredNilmanifold G k) (Y : FilteredNilmanifold H m)
    (U K : Subgroup G.G) (hKU : K ≤ U)
    (f : H.G ≃* U) (hf : Continuous f) (hfs : Continuous f.symm)
    (hLat : Y.lattice = X.lattice.comap (U.subtype.comp f.toMonoidHom))
    (hK : IsRationalSubgroup X.lattice K) :
    IsRationalSubgroup Y.lattice (K.comap (U.subtype.comp f.toMonoidHom)) := by
  let e : H.G ≃ₜ U := ⟨f.toEquiv, hf, hfs⟩
  let g := Subgroup.subgroupOfEquivOfLe hKU
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hgs : Continuous g.symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hr : IsLattice ((X.lattice.subgroupOf U).subgroupOf (K.subgroupOf U)) :=
    lattice_comap g hg hgs _ hK.2
  refine ⟨?_, ?_⟩
  · change IsConnected (e ⁻¹' (K.subgroupOf U : Set U))
    apply e.isConnected_preimage.mpr
    refine ⟨⟨1, (K.subgroupOf U).one_mem⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    change IsPreconnected (((↑) : U → G.G) '' (((↑) : U → G.G) ⁻¹' (K : Set G.G)))
    have hImage : ((↑) : U → G.G) '' (((↑) : U → G.G) ⁻¹' (K : Set G.G)) =
        (K : Set G.G) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
    rw [hImage]
    exact hK.1.2
  · rw [hLat]
    exact layer_lattice_comap f hf hfs _ _ hr

open private inverseBound_mono sumBound_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- Choose sections in all degrees with one fixed-depth height budget. -/
theorem boundedGradedSections {N R : NilpotentLieGroup.{u,v}} {k d e M : ℕ}
    {F : FilteredLieGroup N k}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ R.Algebra)
    (L : N.Algebra →ₗ[ℝ] R.Algebra) (W : MiddleGluingSpec.GradedSubgroup F)
    (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (hW : ∀ i : Fin (k + 1),
      ∃ (n : ℕ) (a : Module.Basis (Fin n) ℝ (W.space i)),
        ∀ p j, RationalEntryHeightAtMost (b.repr (a p : N.Algebra) j) M) :
    ∃ J : Fin (k + 1) → R.Algebra →ₗ[ℝ] N.Algebra,
      (∀ (i : Fin (k + 1)) z, J i z ∈ W.space i) ∧
      (∀ (i : Fin (k + 1)) z, z ∈ (W.space i).map L → L (J i z) = z) ∧
      ∀ i p j, RationalEntryHeightAtMost (b.repr (J i (c p)) j) (GridsSpec.budget d M 3) := by
  classical
  have h (i : Fin (k + 1)) : ∃ J : R.Algebra →ₗ[ℝ] N.Algebra,
      (∀ z, J z ∈ W.space i) ∧ (∀ z ∈ (W.space i).map L, L (J z) = z) ∧
      ∀ p j, RationalEntryHeightAtMost (b.repr (J (c p)) j) (GridsSpec.budget d M 3) := by
    obtain ⟨n, a, ha⟩ := hW i
    have hn : n ≤ d := by
      have hf := Submodule.finrank_le (W.space i)
      rwa [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis b,
        Fintype.card_fin, Fintype.card_fin] at hf
    obtain ⟨J, hJ, hRight, hEntry⟩ := boundedSectionOnSubspace b c L (W.space i) a hM hL ha
    let H₀ := GridsSpec.budget d M 0
    let H₁ := GridsSpec.budget d M 1
    let H₂ := GridsSpec.budget d M 2
    let H₃ := GridsSpec.budget d M 3
    have h₀ : M ≤ H₀ := GridsInducedCoordinates.inputHeight_le_budget hM
    have h01 : H₀ ≤ H₁ := (RationalOps.iteratedGrowth d M 0 d hM le_rfl).1.1
    have h12 : H₁ ≤ H₂ := (RationalOps.iteratedGrowth d M 1 n hM hn).1.1
    have hHeight : RationalOpsSpec.sumBound d (M * M) ≤ H₁ :=
      (sumBound_mono (Nat.mul_le_mul h₀ h₀)).trans
        (RationalOps.iteratedGrowth d M 0 d hM le_rfl).1.2.2.1
    have hInv : RationalOpsSpec.inverseBound n (RationalOpsSpec.sumBound d (M * M)) ≤ H₂ :=
      (inverseBound_mono hHeight).trans
        (RationalOps.iteratedGrowth d M 1 n hM hn).1.2.2.2.2.1
    have hTotal : RationalOpsSpec.sumBound n
        (M * RationalOpsSpec.inverseBound n (RationalOpsSpec.sumBound d (M * M))) ≤ H₃ :=
      (sumBound_mono (Nat.mul_le_mul (h₀.trans (h01.trans h12)) hInv)).trans
        (RationalOps.iteratedGrowth d M 2 n hM hn).1.2.2.1
    refine ⟨J, hJ, hRight, fun p j => ?_⟩
    obtain ⟨q, he, hb⟩ := hEntry p j
    exact ⟨q, he, hb.trans (by exact_mod_cast hTotal)⟩
  choose J hJ hRight hEntry using h
  exact ⟨J, hJ, hRight, hEntry⟩

theorem absorbGradedCorrections {N : NilpotentLieGroup.{u,v}} {R : Type*} [Group R]
    {k d : ℕ} {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    (W : MiddleGluingSpec.GradedSubgroup X.toFilteredLieGroup) (π : N.G →* R)
    (p r : ℕ) {g g₀ u σ : ℝ → N.G}
    (hg : W.Contains g) (hu : W.Contains u) (hσ : W.Contains σ)
    (hEq : ∀ t, π (g t) = π (u t) * π (MiddleGluingSpec.restrictGrid p r g₀ t) * π (σ t)) :
    let f := u⁻¹ * g * σ⁻¹
    W.Contains f ∧ ∀ t, π (f t) = π (MiddleGluingSpec.restrictGrid p r g₀ t) := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  obtain ⟨S, _⟩ := MiddleGluing.stageSystem B W L (fun i => (hL i).1)
  have hMem (f) : W.Contains f ↔ f ∈ S.group (k + 1) := (S.last f).symm
  refine ⟨(hMem _).2 ((S.group (k + 1)).mul_mem
    ((S.group (k + 1)).mul_mem ((S.group (k + 1)).inv_mem ((hMem _).1 hu))
      ((hMem _).1 hg))
    ((S.group (k + 1)).inv_mem ((hMem _).1 hσ))), ?_⟩
  intro t
  change π ((u t)⁻¹ * g t * (σ t)⁻¹) = _
  simp [hEq, mul_assoc]

open private exp_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback

/-- Project a polynomial in the middle group to the intrinsic first image,
using its actual image layer for each coefficient. -/
theorem projectMiddlePolynomial {N H G : NilpotentLieGroup.{u,v}} {k m : ℕ}
    {F : FilteredLieGroup N m} {Y : FilteredNilmanifold H k}
    (W : MiddleGluingSpec.GradedSubgroup F) (hk : k ≤ m)
    (π : N.G →* G.G) (L : N.Algebra →ₗ[ℝ] G.Algebra)
    (hExp : ∀ z, G.exp (L z) = π (N.exp z))
    (incl : H.G →* G.G) (J : H.Algebra →ₗ[ℝ] G.Algebra)
    (hInclExp : ∀ z, G.exp (J z) = incl (H.exp z))
    (hLayers : ∀ i z, z ∈ W.space i → π (N.exp z) ∈ (Y.layer i).map incl)
    {g : ℝ → N.G} (hg : W.Contains g) :
    ∃ p : Y.AdaptedPolynomial, ∀ t, incl (FilteredLieGroup.AdaptedPolynomial.eval p t) = π (g t) := by
  classical
  obtain ⟨a, ha, hEval⟩ := hg
  let j : Fin (k + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_succ hk)
  have hPre (i : Fin (k + 1)) : ∃ z ∈ Y.lieLayer i, J z = L (a (j i)) := by
    obtain ⟨g, hg, he⟩ := hLayers i (a (j i)) (ha (j i))
    refine ⟨H.log g, ?_, ?_⟩
    · change H.exp (H.log g) ∈ Y.layer i
      rwa [(Bch.diffeomorphism H).2.1]
    · apply (Bch.diffeomorphism G).1.injective
      rwa [hInclExp, (Bch.diffeomorphism H).2.1, hExp]
  choose x hx hX using hPre
  refine ⟨⟨x, hx⟩, fun t => ?_⟩
  change incl (H.exp (∑ i : Fin (k+1), t ^ i.val • x i)) = _
  rw [← hInclExp, hEval, ← hExp, map_sum, map_sum]
  congr 1
  simp only [map_smul, hX]
  let c (i : ℕ) : G.Algebra := if hi : i < m + 1 then t ^ i • L (a ⟨i, hi⟩) else 0
  have hc (i : Fin (m + 1)) : c i = t ^ i.val • L (a i) := by
    simp only [c, dite_eq_left i.isLt, Fin.eta]
  have hck (i : Fin (k + 1)) : c i = t ^ i.val • L (a (j i)) := by
    simp only [c, j, dite_eq_left (i.isLt.trans_le (Nat.succ_le_succ hk))]
    rfl
  simp_rw [← hc, ← hck, Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro i hi hni
  let v : Fin (m + 1) := ⟨i, Finset.mem_range.mp hi⟩
  have hL := hLayers i (a v) (ha v)
  rw [Y.trivial i (by simpa using hni), Subgroup.map_bot, Subgroup.mem_bot] at hL
  have hZ : L (a v) = 0 := (Bch.diffeomorphism G).1.injective
    ((hExp _).trans (hL.trans (exp_zero G).symm))
  have hv : i < m + 1 := Finset.mem_range.mp hi
  simp only [c, dite_eq_left hv]
  change t ^ i • L (a v) = 0
  rw [hZ, smul_zero]

/-- The intersection defining the new kernel has a bounded rational basis.
The bound comes from the complementary projection for the restricted map. -/
theorem boundedRestrictedKernel {N R : NilpotentLieGroup.{u,v}} {d e M n : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ R.Algebra)
    (W : Submodule ℝ N.Algebra) (a : Module.Basis (Fin n) ℝ W)
    (L : N.Algebra →ₗ[ℝ] R.Algebra) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    let N₀ := RationalOpsSpec.sumBound n
      (M * RationalOpsSpec.inverseBound n (RationalOpsSpec.sumBound d (M * M)))
    let N₁ := RationalOpsSpec.sumBound e (N₀ * M)
    let N₂ := 2 * N₁
    ∃ (r : ℕ) (w : Module.Basis (Fin r) ℝ (W ⊓ L.ker : Submodule ℝ N.Algebra)),
      ∀ i j, RationalEntryHeightAtMost (b.repr (w i : N.Algebra) j)
        (RationalOpsSpec.sumBound d (N₂ * M) : ℕ) := by
  classical
  dsimp only
  let H := RationalOpsSpec.sumBound d (M * M)
  let N₀ := RationalOpsSpec.sumBound n (M * RationalOpsSpec.inverseBound n H)
  let N₁ := RationalOpsSpec.sumBound e (N₀ * M)
  let N₂ := 2 * N₁
  have hM₀ : 0 < M := hM
  have hN₀ : 1 ≤ N₀ := by
    apply Nat.one_le_iff_ne_zero.mpr
    dsimp [N₀, H, RationalOpsSpec.sumBound, RationalOpsSpec.inverseBound, RationalOpsSpec.detBound]
    positivity
  have hN₂ : 1 ≤ N₂ := by
    apply Nat.one_le_iff_ne_zero.mpr
    have h : 0 < N₀ := hN₀
    dsimp [N₂, N₁, RationalOpsSpec.sumBound]
    positivity
  obtain ⟨S, hS, hRight, hSHeight⟩ := boundedSectionOnSubspace b c L W a hM hL ha
  let P : N.Algebra →ₗ[ℝ] N.Algebra := LinearMap.id - S.comp L
  have hP (i j) : RationalEntryHeightAtMost (b.repr (P (b i)) j) N₂ := by
    obtain ⟨q, hq, hqN⟩ := VerticalModels.linearMap_coordinate_height c b S hN₀ hM hSHeight (hL i) j
    let t : ℚ := if i = j then 1 else 0
    have ht : (t : ℝ) = b.repr (b i) j := by
      by_cases hij : i = j <;> simp [t, hij, Module.Basis.repr_self]
    have ht1 : RationalOpsSpec.height t = 1 := by
      by_cases hij : i = j <;> simp [t, hij, RationalOpsSpec.height]
    refine ⟨t - q, ?_, ?_⟩
    · push_cast
      rw [ht, hq]
      change _ = b.repr (b i - S (L (b i))) j
      simp [map_sub, Finsupp.sub_apply]
    · have hqN' : RationalOpsSpec.height q ≤ N₁ := by
        have : rationalHeight q ≤ N₁ := by exact_mod_cast hqN
        exact this
      have hBound := (RationalOps.arithmetic t q).2.2.1
      rw [ht1, one_mul] at hBound
      exact_mod_cast (hBound.trans (Nat.mul_le_mul_left 2 hqN'))
  obtain ⟨r, w, _, hw⟩ := VerticalModels.basisOf_image_height b b P W a hN₂ hM hP ha
  have hEq : W.map P = W ⊓ L.ker := kernelAsImage W L S hS hRight
  rw [← hEq]
  exact ⟨r, w, hw⟩

private theorem entryBoundMono {x A B : ℝ} (h : RationalEntryHeightAtMost x A)
    (hle : A ≤ B) : RationalEntryHeightAtMost x B := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hle⟩

private theorem subgroupHeightMono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {Y : FilteredNilmanifold N k} (D : AdaptedIntegralBasis Y d)
    {U : Subgroup N.G} {A B : ℝ} (h : D.subgroupHeightAtMost U A)
    (hle : A ≤ B) : D.subgroupHeightAtMost U B := by
  obtain ⟨hU, V, n, b, he, hb⟩ := h
  exact ⟨hU, V, n, b, he, fun i j => entryBoundMono (hb i j) hle⟩

/-- A coefficientwise lift of the common core. -/
theorem liftMiddle {N R : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {Y : FilteredLieGroup R k}
    (U : GradedSubgroup F) (V : GradedSubgroup Y)
    (P : N.Algebra →ₗ[ℝ] R.Algebra)
    (hV : ∀ i, V.space i = (U.space i).map P)
    (π : N.G →* R.G) (hexp : ∀ x, π (N.exp x) = R.exp (P x))
    {g : ℝ → R.G} (hg : V.Contains g) :
    ∃ g₀ : ℝ → N.G, U.Contains g₀ ∧ ∀ t, π (g₀ t) = g t := by
  obtain ⟨a, ha, he⟩ := hg
  have h (i : Fin (k + 1)) : ∃ z ∈ U.space i, P z = a i := by
    have h := ha i
    rw [hV] at h
    exact h
  choose z hz hP using h
  refine ⟨fun t => N.exp (∑ i : Fin (k + 1), t ^ i.val • z i),
    ⟨z, hz, fun _ => rfl⟩, fun t => ?_⟩
  rw [hexp, he]
  congr 1
  simp [map_sum, hP]

theorem middle_values_mem {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} (U : GradedSubgroup F) (S : Subgroup N.G)
    (hS : (U.space 0 : Set N.Algebra) = N.exp ⁻¹' (S : Set N.G))
    {g : ℝ → N.G} (hg : U.Contains g) (t : ℝ) : g t ∈ S := by
  obtain ⟨a, ha, he⟩ := hg
  rw [he]
  change (∑ i : Fin (k + 1), t ^ i.val • a i) ∈ N.exp ⁻¹' (S : Set N.G)
  rw [← hS]
  exact Submodule.sum_mem _ fun i _ =>
    (U.space 0).smul_mem _ (U.decreasing (Nat.zero_le _) (ha i))

private theorem subgroupDimension_map {N G : NilpotentLieGroup.{u,v}}
    (π : N.G →* G.G) (L : N.Algebra →ₗ[ℝ] G.Algebra)
    (hL : Function.Injective L) (hexp : ∀ z, G.exp (L z) = π (N.exp z))
    (K : Subgroup N.G) :
    subgroupDimension (K.map π) = subgroupDimension K := by
  have hImage : L '' (N.exp ⁻¹' (K : Set N.G)) = G.exp ⁻¹' (K.map π : Set G.G) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨N.exp x, hx, (hexp x).symm⟩
    · rintro ⟨x, hx, he⟩
      obtain ⟨y, rfl⟩ := (Bch.diffeomorphism N).2.1.surjective x
      exact ⟨y, hx, (Bch.diffeomorphism G).1.injective ((hexp y).trans he)⟩
  rw [subgroupDimension, ← hImage, ← Submodule.map_span, subgroupDimension]
  exact (Submodule.equivMapOfInjective L hL _).finrank_eq.symm

private theorem subgroupDimension_strict {N : NilpotentLieGroup.{u,v}}
    {S K : Subgroup N.G} (h : S < K)
    {V W : Submodule ℝ N.Algebra}
    (hV : (V : Set N.Algebra) = N.exp ⁻¹' (S : Set N.G))
    (hW : (W : Set N.Algebra) = N.exp ⁻¹' (K : Set N.G)) :
    subgroupDimension S < subgroupDimension K := by
  have hVW : V < W := by
    apply lt_of_le_of_ne
    · intro x hx
      change x ∈ (V : Set N.Algebra) at hx
      change x ∈ (W : Set N.Algebra)
      rw [hV] at hx
      rw [hW]
      exact h.le hx
    · intro he
      obtain ⟨g, hg, hng⟩ := IsConcreteLE.exists_of_lt h
      obtain ⟨x, rfl⟩ := (Bch.diffeomorphism N).2.1.surjective g
      apply hng
      change x ∈ N.exp ⁻¹' (S : Set N.G)
      rw [← hV, he, hW]
      exact hg
  unfold subgroupDimension
  rw [← hV, ← hW, Submodule.span_eq, Submodule.span_eq]
  exact Submodule.finrank_lt_finrank_of_lt hVW

open private budget_mono_depth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem budget_dim_mono {d D H j : ℕ} (h : d ≤ D) (hH : 1 ≤ H) :
    GridsSpec.budget d H j ≤ GridsSpec.budget D H j := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right H (Nat.add_le_add_right h 2)) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _))

private theorem budget_power {D H j e q : ℕ} (hH : 1 ≤ H)
    (he : e ≤ (D + 2) ^ (3 * q)) :
    GridsSpec.budget D H j ^ e ≤ GridsSpec.budget D H (j + q) := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  rw [← pow_mul, Nat.mul_add, pow_add]
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ he)

private theorem budget_square {D H j : ℕ} (hH : 1 ≤ H) :
    GridsSpec.budget D H j ^ 2 ≤ GridsSpec.budget D H (j + 1) :=
  budget_power hH (by
    exact (by decide : 2 ≤ 2 ^ (3 * 1)).trans (Nat.pow_le_pow_left (by omega) _))

private theorem budget_fixedPower {D H j e : ℕ} (hH : 1 ≤ H) :
    GridsSpec.budget D H j ^ e ≤ GridsSpec.budget D H (j + e) := by
  apply budget_power hH
  exact e.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ 3 * e)).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ D + 2) _))

private theorem budget_dimension {D H j : ℕ} (hH : 1 ≤ H) :
    D + 2 ≤ GridsSpec.budget D H j := by
  apply le_trans _ (budget_mono_depth hH (Nat.zero_le j))
  simpa [GridsSpec.budget, RationalOpsSpec.iteratedBudget] using
    (Nat.mul_le_mul_left (D + 2) hH)

open private smoothMonotone denominatorMonotone from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingLocalStep
open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

/-- Bounds for the two successive multiplications needed in each outer factor. -/
private theorem tripleProductBounds (k : ℕ) :
    ∃ C : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold G k} {d D H j : ℕ}
      (B : AdaptedIntegralBasis X d) (hd : d ≤ D) (hH : 1 ≤ H)
      (hB : ChartSpec.RationalBasis B.basis H) {I : ℝ} (hI : 0 < I)
      (a b c : ℝ → G.G),
      let P := GridsSpec.budget D H j
      let R := GridsSpec.budget D H (j + C)
      (B.smoothOn a (gridInterval I) P → B.smoothOn b (gridInterval I) P →
        B.smoothOn c (gridInterval I) P → B.smoothOn (a * b * c) (gridInterval I) R) ∧
      (B.denominatorAtMost a P → B.denominatorAtMost b P →
        B.denominatorAtMost c P → B.denominatorAtMost (a * b * c) R) := by
  obtain ⟨K, C, e, J, hK, hC, hProd⟩ := MiddleGluingLocalStep.logProductBounds.{u,v} k k
  let n := ⌈max K C⌉₊ + k.factorial + 1
  have hKn : K ≤ (n : ℝ) := (le_max_left _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈max K C⌉₊ ≤ n by dsimp [n]; omega)))
  have hCn : C ≤ (n : ℝ) := (le_max_right _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈max K C⌉₊ ≤ n by dsimp [n]; omega)))
  let r := n + J + 2 + (2 * e + 2)
  refine ⟨r + r, ?_⟩
  intro G X d D H j B hd hH hB I hI a b c
  dsimp only
  let U (j : ℕ) := GridsSpec.budget D H j
  have hHj (j : ℕ) : H ≤ U j :=
    (GridsInducedCoordinates.inputHeight_le_budget hH).trans (budget_mono_depth hH (Nat.zero_le j))
  have hMono {i j : ℕ} (h : i ≤ j) : U i ≤ U j := budget_mono_depth hH h
  obtain ⟨F, _⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  have hs := lowerCentral_trivial F
  have hTwo (j : ℕ) : 2 ≤ U j := (by omega : 2 ≤ D + 2).trans (budget_dimension hH)
  have hN (j : ℕ) : n ≤ U (j + n) :=
    n.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (hTwo j) n).trans (budget_fixedPower hH))
  have hpair (j : ℕ) (x y : ℝ → G.G) :
      (B.smoothOn x (gridInterval I) (U j) → B.smoothOn y (gridInterval I) (U j) →
        B.smoothOn (x * y) (gridInterval I) (U (j + r))) ∧
      (B.denominatorAtMost x (U j) → B.denominatorAtMost y (U j) →
        B.denominatorAtMost (x * y) (U (j + r))) := by
    let v := j + n + 1
    let v' := v + J + 1
    have hv : 1 ≤ U v := hH.trans (hHj v)
    have hBv : B.structureConstantsHeightAtMost (U v) := fun i j s =>
      entryBoundMono (hB i j s) (by exact_mod_cast hHj v)
    have hscale : K * U j ≤ (U v : ℝ) := by
      calc
        K * U j ≤ (U (j + n) : ℝ)^2 :=
          (mul_le_mul (hKn.trans (by exact_mod_cast hN j : (n : ℝ) ≤ U (j + n)))
            (by exact_mod_cast hMono (show j ≤ j + n by omega) : (U j : ℝ) ≤ U (j + n))
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
        _ ≤ (U v : ℝ) := by exact_mod_cast budget_square (j := j + n) hH
    have hR : GridsSpec.budget d (U v) J ≤ U v' :=
      (budget_dim_mono (j := J) hd hv).trans (GridsInducedCoordinates.iteratedBudget_comp hH)
    have hjv' : j ≤ v' := by dsimp [v', v]; omega
    have hnv' : n ≤ U v' := (hN j).trans (hMono (by dsimp [v', v]; omega))
    obtain ⟨hs, hr⟩ := hProd G X d (U v) B hs hv hBv x y
    constructor
    · intro hx hy
      refine smoothMonotone _ (hs I (U j) hI (by positivity) hscale hx hy) ?_
      calc
        C * (GridsSpec.budget d (U v) J : ℝ) ≤ (U v' : ℝ) ^ 2 :=
          (mul_le_mul (hCn.trans (by exact_mod_cast hnv' : (n : ℝ) ≤ U v'))
            (by exact_mod_cast hR : (GridsSpec.budget d (U v) J : ℝ) ≤ U v')
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
        _ ≤ (U (v' + 1) : ℝ) := by exact_mod_cast budget_square (j := v') hH
        _ ≤ (U (j + r) : ℝ) := by
          exact_mod_cast hMono (show v' + 1 ≤ j + r by dsimp [v', v, r]; omega)
    · intro hx hy
      refine denominatorMonotone _ (hr _ _ hx hy) ?_
      have hu : (U j : ℝ) ≤ U v' := by exact_mod_cast hMono hjv'
      have hfact : (k.factorial : ℝ) ≤ U v' := by
        exact_mod_cast (show k.factorial ≤ n by dsimp [n]; omega).trans hnv'
      calc
        (GridsSpec.budget d (U v) J : ℝ) * ((U j : ℝ) * U j) ^ e * k.factorial ≤
            (U v' : ℝ) * ((U v' : ℝ) * U v') ^ e * U v' := by gcongr
        _ = (U v' : ℝ) ^ (2 * e + 2) := by
          rw [← pow_two, ← pow_mul, pow_add, pow_two]
          ring
        _ ≤ (U (j + r) : ℝ) := by
          have h := budget_fixedPower (D := D) (j := v') (e := 2 * e + 2) hH
          have heq : v' + (2 * e + 2) = j + r := by dsimp [v', v, r]; omega
          rw [heq] at h
          exact_mod_cast h
  constructor
  · intro ha hb hc
    simpa only [Nat.add_assoc] using (hpair (j + r) (a * b) c).1 ((hpair j a b).1 ha hb)
      (smoothMonotone _ hc (by exact_mod_cast hMono (show j ≤ j + r by omega)))
  · intro ha hb hc
    simpa only [Nat.add_assoc] using (hpair (j + r) (a * b) c).2 ((hpair j a b).2 ha hb)
      (denominatorMonotone _ hc (by exact_mod_cast hMono (show j ≤ j + r by omega)))

section Prepared

local instance productCharts (G H : NilpotentLieGroup.{u,v}) :
    ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

local instance productLieGroup (G H : NilpotentLieGroup.{u,v}) :
    LieGroup (𝓘(ℝ, G.Model × H.Model)) (minSmoothness ℝ 3) (G.G × H.G) := by
  let := (productGroup G H).lieGroup
  exact LieGroup.of_le (n := ∞) (by simp)

variable {G G' : NilpotentLieGroup.{u,v}} {k l d f Q₀ M R : ℕ}
  {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
  {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
  {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
  {A : Family T B F a Q₀} {L : Cover A} {B' : AdaptedIntegralBasis X' f}
  {g' : X'.AdaptedPolynomial} {W : VerticalData A L B' g' M}

private theorem labelPreimage (S : Finset ℕ) (hS : S ⊆ W.labels.image Subtype.val) :
    ∃ S₀ : Finset ↑T.labels, S₀ ⊆ W.labels ∧ S₀.image Subtype.val = S ∧
      S₀.card = S.card := by
  classical
  let S₀ := W.labels.filter (fun p => p.val ∈ S)
  have he : S₀.image Subtype.val = S := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hS hp)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩
  refine ⟨S₀, Finset.filter_subset _ _, he, ?_⟩
  rw [← he, Finset.card_image_of_injective _ Subtype.val_injective]

private theorem firstLayer (i : ℕ) :
    (W.Z.layer i).map A.model.incl ≤ X.layer i := by
  have he := congrArg (fun Y : FilteredLieGroup A.model.H k => Y.layer i) W.filtration_eq
  change (W.Z.toFilteredLieGroup.layer i).map A.model.incl ≤ X.layer i
  rw [he]
  exact A.model.layer_le i

private theorem sourceFirstMap (w : Prepared W R) {H : ℕ} (hR : R ≤ H) :
    ∃ J : (productGroup A.model.H G').Algebra →ₗ[ℝ] G.Algebra,
      (∀ z, G.exp (J z) = firstProjection (G' := G') A
        ((productGroup A.model.H G').exp z)) ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (w.sourceBasis.basis i)) j) H := by
  let J := W.inclusion.comp (LinearMap.fst ℝ A.model.H.Algebra G'.Algebra)
  refine ⟨J, fun z => ?_, fun i j =>
    entryBoundMono (w.firstInclusion_height i j) (by exact_mod_cast hR)⟩
  rw [VerticalProduct.exponential A.model.H G']
  exact W.inclusion_exp z.1

open private project_bounds project_adapted log_projection from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback

/-- Quantitative transport of the source outer factors through the original first
inclusion. The first projection drops the padded degrees before inclusion. -/
private theorem projectSourceBounds (w : Prepared W R) {H : ℕ} (hH : 1 ≤ H) (hM : M ≤ H) :
    (∀ {g Q}, w.sourceBasis.smoothOn g (gridInterval (T.V / T.P)) Q →
      B.smoothOn (firstProjection (G' := G') A ∘ g) (gridInterval (T.V / T.P))
        (((W.dim : ℝ) * H) * Q)) ∧
    (∀ {g Q}, w.sourceBasis.denominatorAtMost g Q →
      B.denominatorAtMost (firstProjection (G' := G') A ∘ g) ((H : ℝ) ^ (d * W.dim) * Q)) := by
  let π := MonoidHom.fst A.model.H.G G'.G
  let J := LinearMap.fst ℝ A.model.H.Algebra G'.Algebra
  have hExp₀ z : π ((productGroup A.model.H G').exp z) = A.model.H.exp (J z) := by
    rw [VerticalProduct.exponential A.model.H G']
    rfl
  have hπ : ∀ i z, z ∈ (productSpace W.Z X' (le_max_left k l) (le_max_right k l)).lieLayer i →
      J z ∈ W.Z.lieLayer i := by
    intro i z hz
    change (productGroup A.model.H G').exp z ∈ (W.Z.layer i).prod (X'.layer i) at hz
    rw [VerticalProduct.exponential A.model.H G'] at hz
    exact hz.1
  have hp := project_bounds w.sourceBasis W.basis (le_max_left k l) π J
    hExp₀ hπ (fun i => w.sourceIndices.symm (.inl i))
    (fun z i => (w.sourceCoords z (.inl i)).symm)
  have hI : ∀ i z, z ∈ W.Z.lieLayer i → W.inclusion z ∈ X.lieLayer i := by
    intro i z hz
    change G.exp (W.inclusion z) ∈ X.layer i
    rw [W.inclusion_exp]
    exact firstLayer (W := W) i ⟨_, hz, rfl⟩
  have hExp (z) : A.model.incl (A.model.H.exp z) = G.exp (W.inclusion z) :=
    (W.inclusion_exp z).symm
  obtain ⟨hNorm, c, hc, hcH, hcEntry⟩ := section_bounds B W.basis W.inclusion hH
    (fun i j => entryBoundMono (W.inclusion_height i j) (by exact_mod_cast hM))
  have had {g : ℝ → A.model.H.G} (hg : W.Z.IsAdapted g) :
      X.IsAdapted (fun t => A.model.incl (g t)) :=
    project_adapted le_rfl A.model.incl W.inclusion hExp hI hg
  have hLog (x : A.model.H.G) : G.log (A.model.incl x) = W.inclusion (A.model.H.log x) :=
    log_projection A.model.incl W.inclusion hExp x
  constructor
  · intro g Q hg
    obtain ⟨ha, hLen, x, hx, he⟩ := hp.1 hg
    refine ⟨had ha, hLen, fun i => W.inclusion (x i), fun i => ?_, fun t => ?_⟩
    · exact (hNorm (x i)).trans (mul_le_mul_of_nonneg_left (hx i) (by positivity))
    · change G.log (A.model.incl (π (g t))) = _
      rw [hLog, he, map_sum]
      simp only [map_smul]
  · intro g Q hg
    obtain ⟨ha, q, hq, hqQ, x, hx, he⟩ := hp.2 hg
    refine ⟨had ha, c * q, Nat.mul_pos hc hq, ?_, fun i => W.inclusion (x i), ?_, fun t => ?_⟩
    · push_cast
      exact mul_le_mul (by exact_mod_cast hcH) hqQ (Nat.cast_nonneg _) (by positivity)
    · intro i j
      choose m hm using hx i
      choose n hn using fun l => hcEntry l j
      refine ⟨∑ l : Fin W.dim, m l * n l, ?_⟩
      have hrepr : B.basis.repr (W.inclusion (x i)) j =
          ∑ l : Fin W.dim, W.basis.basis.repr (x i) l * B.basis.repr (W.inclusion (W.basis.basis l)) j := by
        conv_lhs => rw [← W.basis.basis.sum_repr (x i)]
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [hrepr, Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Int.cast_mul, ← hm l, ← hn l]
      ring
    · change G.log (A.model.incl (π (g t))) = _
      rw [hLog, he, map_sum]
      simp only [map_smul]

private theorem restrictedKernel_eq_inf {N R : NilpotentLieGroup.{u,v}}
    (U : Subgroup N.G) (π : N.G →* R.G) :
    (π.comp U.subtype).ker.map U.subtype = U ⊓ π.ker := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hz, hπ⟩
    exact ⟨⟨z, hz⟩, hπ, rfl⟩

private theorem firstKernel_lt (w : Prepared W R) :
    (W.subgroup ⊓ w.projection.ker).map (MonoidHom.fst A.model.H.G G'.G) < A.K := by
  letI := A.normal
  have hKer : (w.projection.comp W.subgroup.subtype).ker = (middleProjection W.subgroup A.K).ker := by
    ext x
    change w.projection x.val = 1 ↔ (QuotientGroup.mk' A.K x.val.1, x.val.2) = (1, 1)
    rw [w.projection_eq]
    change (w.quotientMap x.val.1, x.val.2) = (1, 1) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq]
    have h : w.quotientMap x.val.1 = 1 ↔ QuotientGroup.mk' A.K x.val.1 = 1 := by
      rw [← w.quotientMap_eq, ← w.quotientEquiv.map_one, w.quotientEquiv.injective.eq_iff]
    exact and_congr_left' h
  rw [← restrictedKernel_eq_inf W.subgroup w.projection, hKer, Subgroup.map_map]
  exact projectedKernel_lt W.subgroup A.K W.omission

/-- Quantitative bounds on each first image layer and on the projected kernel. -/
private theorem imageHeightBounds (w : Prepared W R) {H : ℕ}
    (hH : 1 ≤ H) (hR : R ≤ H) (hB : ChartSpec.RationalBasis B.basis H) :
    let N := GridsSpec.budget (d + f) H 7
    (∀ i, B.subgroupHeightAtMost
      ((W.subgroup ⊓ (W.Z.layer i).prod (X'.layer i)).map (firstProjection (G' := G') A)) N) ∧
    B.subgroupHeightAtMost ((W.subgroup ⊓ w.projection.ker).map (firstProjection (G' := G') A)) N := by
  dsimp only
  let b := w.sourceBasis.basis
  let c := w.targetBasis.basis
  let D := d + f
  let U (j : ℕ) := GridsSpec.budget D H j
  have hbDim : W.dim + f ≤ D := Nat.add_le_add_right W.dim_le f
  have hcDim : w.quotientDim + f ≤ D := (Nat.add_le_add_right w.quotientDim_le f).trans hbDim
  have hU (j : ℕ) : H ≤ U j :=
    (GridsInducedCoordinates.inputHeight_le_budget hH).trans (budget_mono_depth hH (Nat.zero_le j))
  have hstep (j n : ℕ) (hn : n ≤ D) := (RationalOps.iteratedGrowth D H j n hH hn).1
  have hsum {n A B : ℕ} {j : ℕ} (hn : n ≤ D) (ha : A ≤ U j) (hb : B ≤ U j) :
      RationalOpsSpec.sumBound n (A * B) ≤ U (j + 1) :=
    (sumBound_mono (Nat.mul_le_mul ha hb)).trans (hstep j n hn).2.2.1
  have hmono {i j : ℕ} (h : i ≤ j) : U i ≤ U j := budget_mono_depth hH h
  obtain ⟨J, hJexp, hJ⟩ := sourceFirstMap w hR
  have hW i := w.sourceMiddle_basis i
  have hP i j := entryBoundMono (w.projection_height i j) (by exact_mod_cast hR : (R : ℝ) ≤ H)
  constructor
  · intro i
    obtain ⟨n, bᵢ, hbᵢ⟩ := hW i
    apply subgroupHeightMono B
      (projectedSubgroupHeight B b (firstProjection A) J hJexp _ _ (w.sourceMiddle_eq i)
        bᵢ hH hB hJ (fun a j => entryBoundMono (hbᵢ a j) (by exact_mod_cast hR)))
    exact_mod_cast (max_le (hU 7) ((hsum hbDim (hU 0) (hU 0)).trans (hmono (by decide : 1 ≤ 7))))
  · obtain ⟨n, e, he⟩ := hW 0
    have hn : n ≤ D := by
      have h := Submodule.finrank_le (w.sourceMiddle.space 0)
      rw [Module.finrank_eq_card_basis e, Module.finrank_eq_card_basis b,
        Fintype.card_fin, Fintype.card_fin] at h
      exact h.trans hbDim
    have hker := restrictedKernelExponential W.subgroup (w.sourceMiddle.space 0)
      (by simpa [W.Z.layer_zero, X'.layer_zero, Subgroup.top_prod_top] using w.sourceMiddle_eq 0)
      w.projection w.lieProjection.toLinearMap w.projection_exp
    have hker' := hker.trans (congrArg (fun K : Subgroup (productGroup A.model.H G').G =>
      (productGroup A.model.H G').exp ⁻¹' (K : Set _))
      (restrictedKernel_eq_inf W.subgroup w.projection))
    obtain ⟨r, e', he'⟩ := boundedRestrictedKernel b c (w.sourceMiddle.space 0) e
      w.lieProjection.toLinearMap hH hP
      (fun i j => entryBoundMono (he i j) (by exact_mod_cast hR))
    have h₁ := hsum hbDim (hU 0) (hU 0)
    have h₂ := (inverseBound_mono (n := n) h₁).trans (hstep 1 n hn).2.2.2.2.1
    have h₃ := hsum hn (hU 2) h₂
    have h₄ := hsum hcDim h₃ (hU 3)
    have h₅ : 2 * RationalOpsSpec.sumBound (w.quotientDim + f)
        (RationalOpsSpec.sumBound n (H * RationalOpsSpec.inverseBound n
          (RationalOpsSpec.sumBound (W.dim + f) (H * H))) * H) ≤ U 5 := by
      have hTwo : 2 ≤ U 4 := by
        apply le_trans _ (hmono (by decide : 0 ≤ 4))
        change 2 ≤ ((D + 2) * H) ^ ((D + 2) ^ (3 * 0))
        simpa using (Nat.mul_le_mul (by omega : 2 ≤ D + 2) hH)
      exact (Nat.mul_le_mul hTwo h₄).trans (by simpa [pow_two] using
        (budget_square (D := D) (j := 4) hH))
    have h₆ := hsum hbDim h₅ (hU 5)
    have hU6 : 1 ≤ U 6 := hH.trans (hU 6)
    have hB6 : ChartSpec.RationalBasis B.basis (U 6) := fun i j s =>
      entryBoundMono (hB i j s) (by exact_mod_cast hU 6)
    have hJ6 i j := entryBoundMono (hJ i j) (by exact_mod_cast hU 6 : (H : ℝ) ≤ U 6)
    apply subgroupHeightMono B
      (projectedSubgroupHeight B b (firstProjection A) J hJexp _ _ hker' e' hU6 hB6 hJ6
        (fun i j => entryBoundMono (he' i j) (by exact_mod_cast h₆)))
    exact_mod_cast (max_le (hmono (by decide : 6 ≤ 7)) (hsum hbDim le_rfl le_rfl))

set_option maxHeartbeats 800000 in
private theorem realizePrepared (w : Prepared W R) {H : ℕ} (hH : 1 ≤ H) (hR : R ≤ H)
    (hB : ChartSpec.RationalBasis B.basis H) {N : ℕ} (hN : GridsSpec.budget (d + f) H 7 ≤ N) :
    ∃ (model : SubgroupModel X B N) (K : Subgroup model.H.G) (hNormal : K.Normal)
      (f : W.subgroup →* model.H.G) (J : model.H.Algebra →ₗ[ℝ] G.Algebra),
      (∀ z, G.exp (J z) = model.incl (model.H.exp z)) ∧
      (∀ i, (model.Y.layer i).map model.incl =
        (W.subgroup ⊓ (W.Z.layer i).prod (X'.layer i)).map (firstProjection (G' := G') A)) ∧
      (∀ x, model.incl (f x) = firstProjection (G' := G') A x.val) ∧
      (w.projection.comp W.subgroup.subtype).ker ≤ K.comap f ∧
      IsRationalSubgroup model.Y.lattice K ∧ B.subgroupHeightAtMost (K.map model.incl) N ∧
      K.map model.incl = (W.subgroup ⊓ w.projection.ker).map (firstProjection (G' := G') A) ∧
      subgroupDimension K < subgroupDimension A.K := by
  let π := firstProjection (G' := G') A
  let Z := productSpace W.Z X' (le_max_left k l) (le_max_right k l)
  obtain ⟨hLayer, hKer⟩ := imageHeightBounds w hH hR hB
  have hLayer' (i : ℕ) : B.subgroupHeightAtMost
      ((W.subgroup ⊓ Z.layer i).map π) N :=
    subgroupHeightMono B (hLayer i) (by exact_mod_cast hN)
  have hπ (i : ℕ) : (Z.layer i).map π ≤ X.layer i := by
    rintro _ ⟨x, hx, rfl⟩
    exact firstLayer (W := W) i ⟨x.1, hx.1, rfl⟩
  obtain ⟨G₁, Y, e, J, he, hei, hemb, hJ, hExp, hLat, hLayerEq⟩ :=
    realizeProjectedSubgroup (Z := Z) B W.subgroup π hπ hLayer'
  let incl := (W.subgroup.map π).subtype.comp e.toMonoidHom
  have hRange : incl.range = W.subgroup.map π := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have hLayerBound : ∀ i, B.subgroupHeightAtMost ((Y.layer i).map incl) N := fun i =>
    hLayerEq i ▸ hLayer' i
  let model : SubgroupModel X B N :=
    { H := G₁
      Y := Y
      incl := incl
      embedding := hemb
      lattice_eq := hLat
      layer_le := fun i => (hLayerEq i).symm ▸ ((Subgroup.map_mono inf_le_right).trans (hπ i))
      height := by
        rw [hRange]
        simpa only [Z.layer_zero, inf_top_eq] using hLayer' 0
      layer_height := hLayerBound }
  let f : W.subgroup →* G₁.G :=
    e.symm.toMonoidHom.comp ((π.comp W.subgroup.subtype).codRestrict (W.subgroup.map π)
      (fun x => ⟨x.val, x.property, rfl⟩))
  have hf (x : W.subgroup) : incl (f x) = π x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨π x.val, ⟨x.val, x.property, rfl⟩⟩)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, heq⟩ := (e y).property
    refine ⟨⟨x, hx⟩, hemb.injective ?_⟩
    exact (hf ⟨x, hx⟩).trans heq
  let K := (w.projection.comp W.subgroup.subtype).ker.map f
  letI hNormal : K.Normal :=
    (show (w.projection.comp W.subgroup.subtype).ker.Normal from inferInstance).map f hfs
  have hKerEq : K.map incl = (W.subgroup ⊓ w.projection.ker).map π := by
    rw [← restrictedKernel_eq_inf W.subgroup w.projection, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    exact hf x
  have hKB : B.subgroupHeightAtMost (K.map incl) N := hKerEq ▸ subgroupHeightMono B hKer
    (by exact_mod_cast hN)
  have hKComap : K = (K.map incl).comap incl :=
    (Subgroup.comap_map_eq_self_of_injective hemb.injective K).symm
  have hKRat : IsRationalSubgroup Y.lattice K := by
    rw [hKComap]
    exact rationalInImageModel X Y _ _ (hRange ▸ K.map_le_range incl) e he hei hLat hKB.1
  have hOldLt : K.map incl < A.K.map A.model.incl := by
    rw [hKerEq, show π = A.model.incl.comp (MonoidHom.fst A.model.H.G G'.G) from rfl,
      ← Subgroup.map_map]
    exact (Subgroup.map_lt_map_iff_of_injective A.model.embedding.injective).2 (firstKernel_lt w)
  have hKB' := hKB
  obtain ⟨_, VK, _, _, hVK, _⟩ := hKB'
  obtain ⟨_, VA, _, _, hVA, _⟩ := A.heightK
  have hDim := subgroupDimension_strict hOldLt hVK hVA
  rw [subgroupDimension_map incl J hJ hExp,
    subgroupDimension_map A.model.incl W.inclusion W.inclusion_injective W.inclusion_exp] at hDim
  exact ⟨model, K, hNormal, f, J, hExp, hLayerEq, hf, fun x hx => ⟨x, hx, rfl⟩,
    hKRat, hKB, hKerEq, hDim⟩

/-- Corrected middle factors, with the two lifted corrections kept separate
from the original outer factors. -/
private theorem liftPreparedGluing (w : Prepared W R) (S : Finset ℕ) {Q : ℝ}
    (hGlue : Glued w S Q) {H : ℕ} (hH : 1 ≤ H) (hR : R ≤ H) (hQ : Q ≤ H) :
    let N := GridsSpec.budget (d + f) H (6 + max k l)
    ∃ (S₀ : Finset ↑T.labels) (g₀ : ℝ → (productGroup A.model.H G').G),
      S₀ ⊆ W.labels ∧ S₀.image Subtype.val = S ∧ S₀.card = S.card ∧
      w.sourceMiddle.Contains g₀ ∧
      ∀ p ∈ S₀, ∃ (u b σ : ℝ → (productGroup A.model.H G').G),
        w.sourceMiddle.Contains b ∧
        w.sourceBasis.smoothOn u (gridInterval (T.V / T.P)) N ∧
        w.sourceBasis.denominatorAtMost σ N ∧
        (∀ m, w.projection (b m) = w.projection (g₀ (gridSubstitution T p m))) ∧
        (∀ m, (W.factors p).middle m = u m * b m * σ m) := by
  classical
  dsimp only
  obtain ⟨hS, _, g, hg, hup⟩ := hGlue
  obtain ⟨S₀, hS₀, he, hc⟩ := labelPreimage (W := W) S hS
  let D := d + f
  let m := max k l
  let U (j : ℕ) := GridsSpec.budget D H j
  have hD : W.dim + f ≤ D := Nat.add_le_add_right W.dim_le f
  have hE : w.quotientDim + f ≤ D := (Nat.add_le_add_right w.quotientDim_le f).trans hD
  have hU (j : ℕ) : H ≤ U j :=
    (GridsInducedCoordinates.inputHeight_le_budget hH).trans (budget_mono_depth hH (Nat.zero_le j))
  have hUpos (j : ℕ) : 1 ≤ U j := hH.trans (hU j)
  have hE3 : w.quotientDim + f ≤ U 3 :=
    hE.trans ((Nat.le_add_right _ _).trans (budget_dimension hH))
  obtain ⟨J, hJ, hRight, hEntry⟩ := boundedGradedSections w.sourceBasis.basis w.targetBasis.basis
    w.lieProjection.toLinearMap w.sourceMiddle hH
    (fun i j => entryBoundMono (w.projection_height i j) (by exact_mod_cast hR))
    (fun i => by
      obtain ⟨n, b, hb⟩ := w.sourceMiddle_basis i
      exact ⟨n, b, fun j s => entryBoundMono (hb j s) (by exact_mod_cast hR)⟩)
  have hEntry' i p j := entryBoundMono (hEntry i p j)
    (by exact_mod_cast budget_dim_mono (j := 3) hD hH : (GridsSpec.budget (W.dim + f) H 3 : ℝ) ≤ U 3)
  obtain ⟨g₀, hg₀, hg₀eq⟩ := liftMiddle w.sourceMiddle w.targetMiddle
    w.lieProjection.toLinearMap w.targetMiddle_eq w.projection w.projection_exp hg
  refine ⟨S₀, g₀, hS₀, he, hc, hg₀, fun p hp => ?_⟩
  have hpW := hS₀ hp
  have hpS : p.val ∈ S := he ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩
  obtain ⟨u, σ, hu, hσ, hus, hσr, hFactor⟩ := hup p.val hpS
  obtain ⟨u₀, hu₀, hue, hu₀s⟩ := liftSmoothGraded w.sourceBasis w.targetBasis
    w.sourceMiddle w.lieProjection w.targetMiddle w.targetMiddle_eq w.projection w.projection_exp
    J hJ hRight (hUpos 3) hEntry' hu hus
  obtain ⟨σ₀, hσ₀, hσe, hσ₀r⟩ := liftRationalGraded w.sourceBasis w.targetBasis
    w.sourceMiddle w.lieProjection w.targetMiddle w.targetMiddle_eq w.projection w.projection_exp
    J hJ hRight (hUpos 3) hEntry' hσ hσr
  obtain ⟨hrs, _, hmid, _, _, hmidMem, _⟩ := w.restrict_factors p hpW
  have hEq t : w.projection ((W.factors p).middle t) =
      w.projection (u₀ t) * w.projection (restrictGrid p.val (w.residues p.val) g₀ t) *
        w.projection (σ₀ t) := by
    have ht := congrFun hFactor t
    simpa only [hmid, Function.comp_apply, Pi.mul_apply, restrictGrid, hg₀eq, hue, hσe] using ht
  obtain ⟨hb, hbe⟩ := absorbGradedCorrections w.sourceBasis w.sourceMiddle w.projection
    p.val (w.residues p.val) hmidMem hu₀ hσ₀ hEq
  refine ⟨u₀, u₀⁻¹ * (W.factors p).middle * σ₀⁻¹, σ₀, hb, ?_, ?_, ?_, ?_⟩
  · refine smoothMonotone _ hu₀s ?_
    have hb : ((w.quotientDim + f : ℕ) : ℝ) ≤ U 3 := by exact_mod_cast hE3
    have hQ' : Q ≤ (U 3 : ℝ) := hQ.trans (by exact_mod_cast hU 3)
    obtain ⟨_, _, x, hx, _⟩ := hus
    have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hx 0)
    calc
      (((w.quotientDim + f : ℕ) : ℝ) * U 3) * Q ≤ (U 3 : ℝ) ^ 3 := by
        nlinarith [mul_le_mul (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) hQ' hQ0
          (by positivity : 0 ≤ (U 3 : ℝ) * U 3)]
      _ ≤ (U 4 : ℝ) := by
        exact_mod_cast budget_power (j := 3) (q := 1) hH
          ((by decide : 3 ≤ 2 ^ (3 * 1)).trans (Nat.pow_le_pow_left (by omega) _))
      _ ≤ (U (6 + m) : ℝ) := by exact_mod_cast budget_mono_depth hH (by omega : 4 ≤ 6 + m)
  · refine denominatorMonotone _ hσ₀r ?_
    have hd : (w.quotientDim + f) * (W.dim + f) ≤ D * D := Nat.mul_le_mul hE hD
    have hpow : U 3 ^ ((w.quotientDim + f) * (W.dim + f)) ≤ U 4 :=
      (Nat.pow_le_pow_right (hUpos 3) hd).trans (RationalOps.iteratedGrowth D H 3 D hH le_rfl).1.2.1
    have hQ' : Q ≤ (U 4 : ℝ) := hQ.trans (by exact_mod_cast hU 4)
    obtain ⟨_, q, _, hq, _⟩ := hσr
    have hQ0 : 0 ≤ Q := (Nat.cast_nonneg q).trans hq
    rw [Nat.mul_comm (max k l + 1), pow_mul]
    calc
      ((U 3 : ℝ) ^ ((w.quotientDim + f) * (W.dim + f))) ^ (m + 1) * Q ≤
          (U 4 : ℝ) ^ (m + 1) * U 4 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow) _) hQ' hQ0 (by positivity)
      _ = (U 4 : ℝ) ^ (m + 2) := (pow_succ (U 4 : ℝ) (m + 1)).symm
      _ ≤ (U (6 + m) : ℝ) := by
        have h := budget_fixedPower (D := D) (j := 4) (e := m + 2) hH
        rw [show 4 + (m + 2) = 6 + m by omega] at h
        exact_mod_cast h
  · intro t
    simpa only [restrictGrid, gridSubstitution, hrs] using hbe t
  · intro t
    simp only [Pi.mul_apply, Pi.inv_apply]
    group

private theorem coefficientGrid_of_denominator {g : ℝ → G.G} {C : ℕ}
    (hg : B.denominatorAtMost g C) :
    ∃ (p : X.AdaptedPolynomial) (q : ℕ), FilteredLieGroup.AdaptedPolynomial.eval p = g ∧
      0 < q ∧ q ≤ C ∧ NormalSublatticeSpec.CoefficientGrid B.basis q p := by
  obtain ⟨⟨p, hp⟩, q, hq, hqC, a, ha, he⟩ := hg
  have hEq : p.coefficient = a := by
    apply evalArray_injective B.basis
    funext t
    have ht := he t
    rw [← hp] at ht
    change G.log (G.exp (∑ i : Fin (k + 1), t ^ i.val • p.coefficient i)) = _ at ht
    rw [(Bch.diffeomorphism G).1] at ht
    exact ht
  refine ⟨p, q, hp, hq, by exact_mod_cast hqC, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := ha i j
  refine ⟨z, (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).2 ?_⟩
  rw [hEq, mul_comm, hz]

private theorem oldDenominator (p : ↑T.labels) :
    B.denominatorAtMost (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p)) Q₀ := by
  refine ⟨⟨A.γ p, rfl⟩, A.denominator, A.denominator_pos,
    by exact_mod_cast A.denominator_bound, (A.γ p).coefficient, ?_, ?_⟩
  · intro i j
    obtain ⟨z, hz⟩ := A.rationalγ p i j
    exact ⟨z, by rw [hz, mul_div_cancel₀ _ (by exact_mod_cast A.denominator_pos.ne' : (A.denominator : ℝ) ≠ 0)]⟩
  · intro t
    exact (Bch.diffeomorphism G).1 _

end Prepared

/-- Reconstruction from the prepared witnesses and the pointwise gluing output. -/
theorem reconstruct_conditional : reconstructStatement.{u,v} := by
  classical
  intro k l
  obtain ⟨C, hMult⟩ := tripleProductBounds.{u,v} k
  let j := 7 + max k l
  let c := j + C
  refine ⟨c + 1, ?_⟩
  intro G G' d f Q₀ M R H X X' T B F a A L B' g' W w S Q hGlue hH hQ₀ hM hR hQ hB hCount
  let D := d + f
  let m := max k l
  let U (dpt : ℕ) := GridsSpec.budget D H dpt
  have hHj (j : ℕ) : H ≤ U j :=
    (GridsInducedCoordinates.inputHeight_le_budget hH).trans (budget_mono_depth hH (Nat.zero_le j))
  have hUpos (j : ℕ) : 1 ≤ U j := hH.trans (hHj j)
  have hMono {i j : ℕ} (h : i ≤ j) : U i ≤ U j := budget_mono_depth hH h
  have hD : W.dim ≤ D := W.dim_le.trans (Nat.le_add_right _ _)
  have hd : d ≤ D := Nat.le_add_right _ _
  have hI : 0 < T.V / T.P := div_pos T.positiveV T.positiveP
  obtain ⟨S₀, g₀, hS₀, _, hc₀, hg₀, hLocal⟩ := liftPreparedGluing w S hGlue hH hR hQ
  obtain ⟨Y, K, hNormal, lift, J, hExp, hLayers, hLift, hK, hRat, hHeight, hKer, hDrop⟩ :=
    realizePrepared w hH hR hB (hMono (by dsimp [c, j]; omega : 7 ≤ c + 1))
  letI := hNormal
  let π := firstProjection (G' := G') A
  obtain ⟨J₀, hExp₀, _⟩ := sourceFirstMap w hR
  have hLayer (i : ℕ) z (hz : z ∈ w.sourceMiddle.space i) :
      π ((productGroup A.model.H G').exp z) ∈ (Y.Y.layer i).map Y.incl := by
    have h := w.sourceMiddle_eq i
    change z ∈ (w.sourceMiddle.space i : Set _) at hz
    rw [h] at hz
    rw [hLayers]
    exact ⟨_, hz, rfl⟩
  have hProj {g : ℝ → (productGroup A.model.H G').G} (hg : w.sourceMiddle.Contains g) :=
    projectMiddlePolynomial w.sourceMiddle (le_max_left k l) π J₀ hExp₀
      Y.incl J hExp hLayer hg
  obtain ⟨β, hβ⟩ := hProj hg₀
  have hU₀ : (w.sourceMiddle.space 0 : Set _) = (productGroup A.model.H G').exp ⁻¹'
      (W.subgroup : Set _) := by
    simpa [W.Z.layer_zero, X'.layer_zero, Subgroup.top_prod_top] using w.sourceMiddle_eq 0
  have hCompare (b : ℝ → (productGroup A.model.H G').G) (hb : w.sourceMiddle.Contains b)
      (z : Y.Y.AdaptedPolynomial)
      (hz : ∀ t, Y.incl (FilteredLieGroup.AdaptedPolynomial.eval z t) = π (b t))
      (p : ↑T.labels) (hp : ∀ t, w.projection (b t) = w.projection (g₀ (gridSubstitution T p t))) :
      ∀ t, QuotientGroup.mk' K (FilteredLieGroup.AdaptedPolynomial.eval z t) =
        QuotientGroup.mk' K (FilteredLieGroup.AdaptedPolynomial.eval β (gridSubstitution T p t)) := by
    intro t
    let x : W.subgroup := ⟨b t, middle_values_mem w.sourceMiddle W.subgroup hU₀ hb t⟩
    let y : W.subgroup := ⟨g₀ (gridSubstitution T p t),
      middle_values_mem w.sourceMiddle W.subgroup hU₀ hg₀ _⟩
    have hx : lift x = FilteredLieGroup.AdaptedPolynomial.eval z t :=
      Y.embedding.injective ((hLift x).trans (hz t).symm)
    have hy : lift y = FilteredLieGroup.AdaptedPolynomial.eval β (gridSubstitution T p t) :=
      Y.embedding.injective ((hLift y).trans (hβ _).symm)
    rw [← hx, ← hy]
    exact projection_quotient_eq lift (w.projection.comp W.subgroup.subtype) hK (hp t)
  obtain ⟨hSmooth, hDenom⟩ := projectSourceBounds w hH hM
  have hOuterSmooth {g : ℝ → (productGroup A.model.H G').G}
      (hg : w.sourceBasis.smoothOn g (gridInterval (T.V / T.P)) (U (6 + m))) :
      B.smoothOn (π ∘ g) (gridInterval (T.V / T.P)) (U j) := by
    have hW : W.dim ≤ U (6 + m) := hD.trans ((Nat.le_add_right _ _).trans (budget_dimension hH))
    refine smoothMonotone _ (hSmooth hg) ?_
    calc
      ((W.dim : ℝ) * H) * U (6 + m) ≤ (U (6 + m) : ℝ)^3 := by
        simpa [pow_succ, mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hW)
            (by exact_mod_cast hHj (6 + m)) (by positivity : 0 ≤ (H : ℝ)) (by positivity))
            (Nat.cast_nonneg (U (6 + m)))
      _ ≤ (U j : ℝ) := by
        have h := budget_power (D := D) (j := 6 + m) (e := 3) (q := 1) hH
          ((by decide : 3 ≤ 2 ^ (3 * 1)).trans (Nat.pow_le_pow_left (by omega) _))
        have hj : 6 + m + 1 = j := by dsimp [m, j]; omega
        rw [hj] at h
        exact_mod_cast h
  have hOuterRat {g : ℝ → (productGroup A.model.H G').G}
      (hg : w.sourceBasis.denominatorAtMost g (U (6 + m))) :
      B.denominatorAtMost (π ∘ g) (U j) := by
    refine denominatorMonotone _ (hDenom hg) ?_
    have hN : H ^ (d * W.dim) ≤ U 1 :=
      (Nat.pow_le_pow_left (hHj 0) _).trans
        ((Nat.pow_le_pow_right (hUpos 0) (Nat.mul_le_mul hd hD)).trans
          (RationalOps.iteratedGrowth D H 0 D hH le_rfl).1.2.1)
    calc
      (H : ℝ) ^ (d * W.dim) * U (6 + m) ≤ (U (6 + m) : ℝ)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN.trans (hMono (by omega : 1 ≤ 6 + m))) (by positivity)
      _ ≤ (U j : ℝ) := by
        have h := budget_square (D := D) (j := 6 + m) hH
        have hj : 6 + m + 1 = j := by dsimp [m, j]; omega
        rw [hj] at h
        exact_mod_cast h
  have hdata (p : ↑S₀) :
      ∃ (h : Y.Y.AdaptedPolynomial) (E γ : X.AdaptedPolynomial) (q : ℕ),
      0 < q ∧ q ≤ U c ∧ NormalSublatticeSpec.CoefficientGrid B.basis q γ ∧
      B.smoothOn (FilteredLieGroup.AdaptedPolynomial.eval E) (gridInterval (T.V / T.P)) (U c) ∧
      (∀ t, QuotientGroup.mk' K (FilteredLieGroup.AdaptedPolynomial.eval h t) =
        QuotientGroup.mk' K (FilteredLieGroup.AdaptedPolynomial.eval β (gridSubstitution T p.val t))) ∧
      ∀ t, (FilteredLieGroup.AdaptedPolynomial.eval (A.E p.val)) t *
        A.model.incl ((FilteredLieGroup.AdaptedPolynomial.eval (A.h p.val)) t) *
        (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p.val)) t =
          FilteredLieGroup.AdaptedPolynomial.eval E t *
            Y.incl (FilteredLieGroup.AdaptedPolynomial.eval h t) *
            FilteredLieGroup.AdaptedPolynomial.eval γ t := by
    obtain ⟨u, b, σ, hb, hu, hσ, hbπ, hbEq⟩ := hLocal p.val p.property
    obtain ⟨h, hh⟩ := hProj hb
    obtain ⟨_, _, _, _, he, _, hr⟩ := w.restrict_factors p.val (hS₀ p.property)
    have hbound : (R : ℝ) ≤ U (6 + m) := by exact_mod_cast hR.trans (hHj (6 + m))
    let wₚ := W.factors p.val
    let E₀ := FilteredLieGroup.AdaptedPolynomial.eval (A.E p.val)
    let γ₀ := FilteredLieGroup.AdaptedPolynomial.eval (A.γ p.val)
    let E' := E₀ * (π ∘ wₚ.left) * (π ∘ u)
    let γ' := (π ∘ σ) * (π ∘ wₚ.right) * γ₀
    have hOld : (Q₀ : ℝ) ≤ U j := by exact_mod_cast hQ₀.trans (hHj j)
    have hEs : B.smoothOn E' (gridInterval (T.V / T.P)) (U c) :=
      (hMult B hd hH hB hI E₀ (π ∘ wₚ.left) (π ∘ u)).1
        (smoothMonotone _ (A.smooth p.val) hOld) (hOuterSmooth (smoothMonotone _ he hbound)) (hOuterSmooth hu)
    have hγr : B.denominatorAtMost γ' (U c) :=
      (hMult B hd hH hB hI (π ∘ σ) (π ∘ wₚ.right) γ₀).2
        (hOuterRat hσ) (hOuterRat (denominatorMonotone _ hr hbound))
        (denominatorMonotone _ (oldDenominator (A := A) p.val) hOld)
    obtain ⟨E, hE⟩ := hEs.1
    obtain ⟨γ, q, hγ, hq, hqB, hGrid⟩ := coefficientGrid_of_denominator hγr
    refine ⟨h, E, γ, q, hq, hqB, hGrid, hE.symm ▸ hEs, hCompare b hb h hh p.val hbπ, ?_⟩
    intro t
    obtain ⟨_, _, _, _, _, _, _, hw⟩ := W.factors_spec p.val (hS₀ p.property)
    have hfac := hw t
    have hf := congrArg π hfac
    change A.model.incl (FilteredLieGroup.AdaptedPolynomial.eval (A.h p.val) t) =
      π (wₚ.left t * wₚ.middle t * wₚ.right t) at hf
    rw [hf, hbEq t, hE, hγ]
    simp only [map_mul, E', γ', E₀, γ₀, Pi.mul_apply, Function.comp_apply]
    rw [← hh t]
    group
  choose h E γ q hq hqB hGrid hEs hp hfac using hdata
  let labels := S₀.attach
  obtain ⟨S₁, q₀, hS₁, hCard, hq₀, hq₀B, hGrid₀⟩ :=
    retainCommonDenominator B labels γ (hUpos c) (fun p _ => ⟨q p, hq p, hqB p, hGrid p⟩)
  let S' := S₁.image Subtype.val
  have hEqCard : S'.card = S₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS'S : S' ⊆ S₀ := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact x.property
  let toOld (p : ↑S') : ↑S₀ := ⟨p.val, hS'S p.property⟩
  have hmem (p : ↑S') : toOld p ∈ S₁ := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp p.property
    exact (Subtype.ext he : x = toOld p) ▸ hx
  have hCard₀ : T.P / (H : ℝ) ≤ (S₀.card : ℝ) := by rwa [hc₀]
  have hLoss : H * U c ≤ U (c + 1) :=
    (Nat.mul_le_mul_right _ (hHj c)).trans (by simpa [pow_two] using budget_square (j := c) hH)
  have hFinal : T.P / (U (c + 1) : ℝ) ≤ (S'.card : ℝ) := by
    rw [hEqCard]
    calc
      T.P / (U (c + 1) : ℝ) ≤ T.P / ((H : ℝ) * U c) :=
        div_le_div_of_nonneg_left T.positiveP.le
          (mul_pos (by exact_mod_cast (show 0 < H from hH))
            (by exact_mod_cast (show 0 < U c from hUpos c))) (by exact_mod_cast hLoss)
      _ = (T.P / H) / (U c : ℝ) := (div_div _ _ _).symm
      _ ≤ (S₀.card : ℝ) / U c := div_le_div_of_nonneg_right hCard₀ (by positivity)
      _ ≤ (S₁.card : ℝ) := by simpa [labels] using hCard
  refine ⟨⟨S', ?_, hFinal, Y, hLayers, K, hNormal, hRat, hHeight, hKer, hDrop, β,
      h ∘ toOld, E ∘ toOld, γ ∘ toOld, q₀, hq₀, hq₀B.trans (hMono (Nat.le_succ c)),
      ?_, fun p => hGrid₀ _ (hmem p), fun p => hp (toOld p), fun p => hfac (toOld p)⟩⟩
  · intro p hp
    have : p.val ∈ S₀.image Subtype.val := Finset.mem_image.mpr ⟨p, hS'S hp, rfl⟩
    rwa [‹S₀.image Subtype.val = S›] at this
  · intro p
    exact smoothMonotone _ (hEs (toOld p)) (by exact_mod_cast hMono (Nat.le_succ c))

end
end LocalUniformity.RefinementReconstruct

universe v8_closure_dc12511709783b23_u0 v8_closure_dc12511709783b23_u1
theorem _root_.«LocalUniformity».«RefinementReconstruct».«reconstruct» : _root_.«LocalUniformity».«RefinementReconstructSpec».«reconstructStatement».{v8_closure_dc12511709783b23_u0, v8_closure_dc12511709783b23_u1} :=
  @_root_.«LocalUniformity».«RefinementReconstruct».«reconstruct_conditional».{v8_closure_dc12511709783b23_u0, v8_closure_dc12511709783b23_u1}
