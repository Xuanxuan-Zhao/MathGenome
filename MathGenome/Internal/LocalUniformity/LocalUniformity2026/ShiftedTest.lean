import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ShiftedTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.ShiftedTest

open ShiftedTestSpec
open scoped Matrix

universe u v
noncomputable section

def shiftedTest : shiftedTestType.{v} := @ShiftedTestSpec.shiftedTest

private theorem decoratedCoset_eq {A G : Type v} [Group A] [Group G]
    (Δ : Subgroup A) (Γstar Γ Γplus : Subgroup G)
    (hstar : Γstar ≤ Γ) (hplus : Γ ≤ Γplus) (hn : (Γstar.subgroupOf Γplus).Normal)
    (f : A →* G) (hf : Δ ≤ Γstar.comap f) (u : G) (y : Γplus)
    (x z : A) (hxz : (QuotientGroup.mk x : A ⧸ Δ) = QuotientGroup.mk z) :
    (QuotientGroup.mk (u * f x * y) : G ⧸ Γ) = QuotientGroup.mk (u * f z * y) := by
  have hδ : f (x⁻¹ * z) ∈ Γstar := hf (QuotientGroup.eq.mp hxz)
  let b : Γplus := ⟨f (x⁻¹ * z), hplus (hstar hδ)⟩
  have hb : (↑(y⁻¹ * b * y) : G) ∈ Γstar := by
    exact hn.conj_mem' b hδ y
  apply QuotientGroup.eq.mpr
  apply hstar
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at hb
  change (y : G)⁻¹ * f (x⁻¹ * z) * (y : G) ∈ Γstar at hb
  rw [map_mul, map_inv] at hb
  convert hb using 1
  group

theorem representative : representativeStatement.{v} := by
  intro A G _ _ Δ Γstar Γ Γplus hstar hplus hn f hf F u y x
  unfold ShiftedTestSpec.shiftedTest
  apply congrArg F
  exact decoratedCoset_eq Δ Γstar Γ Γplus hstar hplus hn f hf u y _ _
    (Quotient.out_eq _)

theorem residue : residueStatement.{v} := by
  intro A G _ _ Δ Γstar Γ Γplus hstar f F u y z hyz
  funext p
  unfold ShiftedTestSpec.shiftedTest
  apply congrArg F
  have h : y⁻¹ * z ∈ Γstar.subgroupOf Γplus := QuotientGroup.eq.mp hyz
  change (y : G)⁻¹ * (z : G) ∈ Γstar at h
  apply QuotientGroup.eq.mpr
  convert hstar h using 1
  group

theorem index : indexStatement.{v} := by
  intro G _ H Γstar Γ _ hfin
  have he : Γ.subgroupOf H = (Γ ⊓ H).subgroupOf H := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
  rw [he, Subgroup.relIndex_subgroupOf inf_le_right]
  exact Subgroup.relIndex_le_of_le_right inf_le_left hfin

/-- A discrete superlattice has finite index over a cocompact subgroup. -/
private theorem latticeRelIndex_ne_zero {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] (Γstar Γ : Subgroup G) (hle : Γstar ≤ Γ)
    (hdisc : DiscreteTopology Γ) (hcomp : CompactSpace (G ⧸ Γstar)) :
    Γstar.relIndex Γ ≠ 0 := by
  let _ : DiscreteTopology Γ := hdisc
  let _ : CompactSpace (G ⧸ Γstar) := hcomp
  let q : G → G ⧸ Γstar := QuotientGroup.mk
  let R : Set (G ⧸ Γstar) := q '' (Γ : Set G)
  have hclosed {U : Set (G ⧸ Γstar)} (hU : U ⊆ R) : IsClosed U := by
    rw [← (QuotientGroup.isQuotientMap_mk Γstar).isClosed_preimage]
    have hsub : q ⁻¹' U ⊆ (Γ : Set G) := by
      intro x hx
      obtain ⟨g, hg, he⟩ := hU hx
      have h : g⁻¹ * x ∈ Γstar := QuotientGroup.eq.mp he
      rw [← mul_inv_cancel_left g x]
      exact Γ.mul_mem hg (hle h)
    have he : (Subtype.val : Γ → G) '' (Subtype.val ⁻¹' (q ⁻¹' U)) = q ⁻¹' U :=
      Set.image_preimage_eq_of_subset (by simpa using hsub)
    rw [← he]
    exact Γ.isClosed_of_discreteTopology.isClosedMap_subtype_val _
      (discreteTopology_iff_forall_isClosed.mp hdisc _)
  have hR : CompactSpace R := isCompact_iff_compactSpace.mp (hclosed subset_rfl).isCompact
  have hRd : DiscreteTopology R := by
    refine discreteTopology_iff_forall_isClosed.mpr fun V => ?_
    have hv : IsClosed ((Subtype.val : R → G ⧸ Γstar) '' V) :=
      hclosed fun _ hy => by obtain ⟨p, _, rfl⟩ := hy; exact p.property
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      hv.preimage (continuous_subtype_val : Continuous (Subtype.val : R → G ⧸ Γstar))
  let _ : CompactSpace R := hR
  let _ : DiscreteTopology R := hRd
  have : Finite R := finite_of_compact_of_discrete
  -- Use the canonical map to the ambient quotient and restrict its range.
  let f : (Γ ⧸ Γstar.subgroupOf Γ) → R :=
    Quotient.lift (fun g : Γ => (⟨q g, g, g.property, rfl⟩ : R))
      (fun x y h => by
        have hxy : x⁻¹ * y ∈ Γstar.subgroupOf Γ := QuotientGroup.leftRel_apply.mp h
        exact Subtype.ext (QuotientGroup.eq.mpr
          (show (x : G)⁻¹ * (y : G) ∈ Γstar from hxy)))
  have hf : Function.Injective f := by
    intro x y he
    induction x using QuotientGroup.induction_on with
    | _ x =>
      induction y using QuotientGroup.induction_on with
      | _ y =>
        apply QuotientGroup.eq.mpr
        have heq : q (x : G) = q (y : G) := congrArg Subtype.val he
        exact (QuotientGroup.eq.mp heq : (x : G)⁻¹ * (y : G) ∈ Γstar)
  have : Finite (Γ ⧸ Γstar.subgroupOf Γ) := Finite.of_injective f hf
  exact Subgroup.index_ne_zero_of_finite

theorem latticeIndex : latticeIndexStatement.{v} := by
  intro G _ _ _ _ H Γstar Γ hle hstar hΓ
  have hf := latticeRelIndex_ne_zero Γstar Γ hle hΓ.1 hstar.2
  exact ⟨hf, index H Γstar Γ hle hf⟩

theorem sup : supStatement.{v} := by
  intro A G _ _ Δ Γ f F u y S hS z
  exact hS _

open private quotientDistance_le_of_lift budget_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

theorem lipschitz : lipschitzStatement.{u,v} := by
  intro s t k l
  obtain ⟨C, hC⟩ := ChainMetric.translationComparison.{u,v} s k
  obtain ⟨D, hD⟩ := ChainMetric.lieMapComparison.{u,v} t s l k
  refine ⟨C, D, ?_⟩
  intro N P d e M X Y B E hs ht hM hB hE Γstar Γplus hstar hplus hn
    f A hA hlog hf u hu F L hL hF y x z
  have hleft := (hC N d M X B hs hM hB u hu).1
  have hincl := (hD P N e d M Y X E B ht hs hM hE hB f A hA hlog
    (fun _ hx => hstar (hf hx))).1
  let g : P.G → N.G := fun a => u * f a * y
  let K := ChainMetricSpec.budget d M C * ChainMetricSpec.budget (e + d) M D
  have hK : 0 ≤ K := mul_nonneg (budget_nonneg ..) (budget_nonneg ..)
  have hg (a b : P.G) :
      B.chainDistance (g a) (g b) ≤ K * E.chainDistance a b := by
    change B.chainDistance (u * f a * (y : N.G)) (u * f b * (y : N.G)) ≤ _
    rw [ChainMetric.chainDistance_mul_right]
    exact (hleft (f a) (f b)).1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hincl a b) (budget_nonneg ..))
  have hcoset (a : P.G) (δ : Y.lattice) :
      (QuotientGroup.mk (g (a * δ)) : X.Quotient) = QuotientGroup.mk (g a) :=
    decoratedCoset_eq Y.lattice Γstar X.lattice Γplus hstar hplus hn f hf u y _ _
      (QuotientGroup.mk_mul_of_mem a δ.property)
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction z using QuotientGroup.induction_on with
    | _ b =>
      rw [representative Y.lattice Γstar X.lattice Γplus hstar hplus hn f hf F u y a,
        representative Y.lattice Γstar X.lattice Γplus hstar hplus hn f hf F u y b]
      exact (hF _ _).trans (by
        rw [mul_assoc L]
        exact mul_le_mul_of_nonneg_left
          (quotientDistance_le_of_lift E B g K hK hcoset hg a b) hL)

private theorem rationalBasis_mono {N : NilpotentLieGroup.{u,v}} {d M K : ℕ}
    {b : Module.Basis (Fin d) ℝ N.Algebra} (h : ChartSpec.RationalBasis b M)
    (hMK : M ≤ K) : ChartSpec.RationalBasis b K := by
  intro i j l
  obtain ⟨q, hq, hh⟩ := h i j l
  exact ⟨q, hq, hh.trans (by exact_mod_cast hMK)⟩

private theorem repr_map_eq_sum {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W)
    (T : V →ₗ[ℝ] W) (v : V) (j : Fin e) :
    c.repr (T v) j = ∑ i, b.repr v i * c.repr (T (b i)) j := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem height_sum_mul {d M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (x y : Fin d → ℝ) (hx : ∀ i, RationalEntryHeightAtMost (x i) M)
    (hy : ∀ i, RationalEntryHeightAtMost (y i) K) :
    RationalEntryHeightAtMost (∑ i, x i * y i) (RationalOpsSpec.sumBound d (M * K)) := by
  choose q hq hq' using hx
  choose r hr hr' using hy
  have hbound : RationalOpsSpec.Bounded (M * K) (fun i => q i * r i) := by
    intro i
    have hqi : RationalOpsSpec.height (q i) ≤ M := by exact_mod_cast hq' i
    have hri : RationalOpsSpec.height (r i) ≤ K := by exact_mod_cast hr' i
    exact (RationalOps.arithmetic (q i) (r i)).1.trans (Nat.mul_le_mul hqi hri)
  have h := (RationalOps.sumProduct _ _ (show 1 ≤ M * K from Nat.mul_le_mul hM hK) hbound).1
  refine ⟨∑ i, q i * r i, ?_, ?_⟩
  · simp only [Rat.cast_sum, Rat.cast_mul, hq, hr]
  · rw [Fintype.card_fin] at h
    exact_mod_cast h

private def coordinatesOfLinearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W) (T : V →ₗ[ℝ] W) :
    (Fin d → ℝ) →L[ℝ] (Fin e → ℝ) :=
  (c.equivFun.toLinearMap.comp (T.comp b.equivFun.symm.toLinearMap)).toContinuousLinearMap

private theorem coordinatesOfLinearMap_norm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e M : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (c : Module.Basis (Fin e) ℝ W) (T : V →ₗ[ℝ] W)
    (h : ∀ i j, RationalEntryHeightAtMost (c.repr (T (b i)) j) M) :
    ‖coordinatesOfLinearMap b c T‖ ≤ (d : ℝ) * (M : ℝ) := by
  choose q hq hq' using h
  let A : Matrix (Fin e) (Fin d) ℚ := fun j i => q i j
  have hA : RationalOpsSpec.MatrixBounded M A := by
    intro j i
    exact_mod_cast hq' i j
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have heq : coordinatesOfLinearMap b c T x = A.map ((↑) : ℚ → ℝ) *ᵥ x := by
    funext j
    change c.repr (T (b.equivFun.symm x)) j = _
    rw [repr_map_eq_sum b c T]
    change ∑ i, (b.equivFun (b.equivFun.symm x)) i * c.repr (T (b i)) j = _
    rw [b.equivFun.apply_symm_apply]
    change (∑ i, x i * c.repr (T (b i)) j) = ∑ i, (q i j : ℝ) * x i
    simp only [hq, mul_comm]
  rw [heq]
  simpa using RationalOps.realSize A M hA x

open private chartLog_exponential from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

theorem fromGrids : fromGridsStatement.{u,v} := by
  intro s k
  obtain ⟨C₀, hGrid⟩ := Grids.adaptedBasisFromGrids.{u,v} s k
  obtain ⟨C₁, hSubgroup⟩ := Grids.subgroupGrids.{u,v} s k
  obtain ⟨C₂, C₃, hLip⟩ := lipschitz.{u,v} s s k k
  refine ⟨C₀, C₁, C₂, C₃, ?_⟩
  intro N d M X B S e a Γstar Γplus inner outer hs hM hB ha hstar hplus hn hi ho hg
  dsimp only
  let K₀ := GridsSpec.budget d M C₀
  let K₁ := max K₀ (RationalOpsSpec.sumBound d (M * K₀))
  let K₂ := GridsSpec.budget d K₁ C₁
  let K := max M (max K₂ ((e + 1)^3 * M * K₂^2))
  have hK₀ : 1 ≤ K₀ := hM.trans (GridsInducedCoordinates.inputHeight_le_budget hM)
  have hK₁ : 1 ≤ K₁ := hK₀.trans (le_max_left ..)
  have hMK : M ≤ K := le_max_left ..
  have hK₂K : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨Xstar, Bstar, hXstar, hLayers, _, hChange, hBstar⟩ :=
    hGrid N d M X.toFilteredLieGroup Γstar B.basis hs hM hB
      (GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B) inner outer hi ho hg
  have hastar (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (Bstar.basis.repr (a i : N.Algebra) j) K₁ := by
    have hsum := height_sum_mul hM hK₀ (fun l => B.basis.repr (a i : N.Algebra) l)
      (fun l => Bstar.basis.repr (B.basis l) j) (ha i) (fun l => hChange.2 l j)
    have he := repr_map_eq_sum B.basis Bstar.basis LinearMap.id (a i : N.Algebra) j
    simp only [LinearMap.id_apply] at he
    rw [he]
    obtain ⟨q, hq, hh⟩ := hsum
    have hbound : RationalOpsSpec.sumBound d (M * K₀) ≤ K₁ := le_max_right ..
    exact ⟨q, hq, hh.trans (by exact_mod_cast hbound)⟩
  obtain ⟨H, hH, hRat, _, _, P, Y, f, T, b, _, _, hsP, hExp, hLat, hLayer,
    hChangeS, _, _, _, E, hChangeE, hE⟩ :=
    hSubgroup N d K₁ Xstar Bstar S e a hs hK₁
      (rationalBasis_mono hBstar (le_max_left ..)) hastar
  rw [hXstar] at hLat hRat
  refine ⟨H, P, Y, f, E, hH, hRat, hLat, ?_, hE, ?_⟩
  · intro i
    rw [hLayer, hLayers]
    rfl
  let j : P.G →* N.G := H.subtype.comp f.toMonoidHom
  let A₁ := coordinatesOfLinearMap E.basis (b.map T.toLinearEquiv) T.toLinearEquiv.toLinearMap
  -- The integral basis is compared first to the reference basis of the
  -- subgroup, then to the prescribed rational basis of its Lie algebra.
  let A₂ := coordinatesOfLinearMap (b.map T.toLinearEquiv) a
    (LinearMap.id : S →ₗ[ℝ] S)
  let A₃ := coordinatesOfLinearMap a B.basis S.toSubmodule.subtype
  let A := A₃.comp (A₂.comp A₁)
  have hA₁ : ‖A₁‖ ≤ (e : ℝ) * (K₂ : ℝ) := by
    apply coordinatesOfLinearMap_norm
    intro i l
    change RationalEntryHeightAtMost
      (b.repr (T.toLinearEquiv.symm (T.toLinearEquiv (E.basis i))) l) K₂
    rw [LinearEquiv.symm_apply_apply]
    exact hChangeE.1 i l
  have hA₂ : ‖A₂‖ ≤ (e : ℝ) * (K₂ : ℝ) := by
    exact coordinatesOfLinearMap_norm _ _ _ hChangeS.1
  have hA₃ : ‖A₃‖ ≤ (e : ℝ) * (M : ℝ) :=
    coordinatesOfLinearMap_norm _ _ _ ha
  have hAlog (x : P.G) :
      ChartSpec.logCoords B.basis (j x) = A (ChartSpec.logCoords E.basis x) := by
    obtain ⟨z, rfl⟩ := (Bch.diffeomorphism P).2.1.surjective x
    change ChartSpec.logCoords B.basis (f (P.exp z) : N.G) = _
    rw [hExp, chartLog_exponential B (Bch.diffeomorphism N).1.injective,
      chartLog_exponential E (Bch.diffeomorphism P).1.injective]
    simp [A, A₁, A₂, A₃, coordinatesOfLinearMap]
    rfl
  have hLat' : Y.lattice ≤ Γstar.comap j := by
    intro x hx
    have hx' : f x ∈ Y.lattice.map f.toMonoidHom := ⟨x, hx, rfl⟩
    rw [hLat] at hx'
    exact hx'
  intro u hu F L hL hF y x z
  exact hLip N P d e K X Y B E hs hsP (hM.trans hMK) (rationalBasis_mono hB hMK)
    (rationalBasis_mono hE hK₂K) Γstar Γplus hstar hplus hn j A
    (by
      have h : ‖A‖ ≤ ((e : ℝ) * M) * (((e : ℝ) * K₂) * ((e : ℝ) * K₂)) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        apply mul_le_mul hA₃ _ (norm_nonneg _) (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hA₂ hA₁ (norm_nonneg _) (by positivity))
      calc
        ‖A‖ ≤ (e : ℝ)^3 * M * (K₂ : ℝ)^2 := h.trans (by ring_nf; exact le_rfl)
        _ ≤ ((e : ℝ) + 1)^3 * M * (K₂ : ℝ)^2 := by gcongr; linarith
        _ ≤ (K : ℝ) := by
          exact_mod_cast (le_max_right K₂ ((e + 1)^3 * M * K₂^2)).trans
            (le_max_right M (max K₂ ((e + 1)^3 * M * K₂^2))))
    hAlog hLat' u (hu.trans (by exact_mod_cast hMK)) F L hL hF y x z

end
end LocalUniformity.ShiftedTest
