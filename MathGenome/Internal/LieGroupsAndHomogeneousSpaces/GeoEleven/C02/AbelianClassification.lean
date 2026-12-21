import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AbelianClassification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.CirclePeriod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.DiscreteLattice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient

open Function Set Module Filter
open scoped ContDiff Manifold Topology BigOperators GeoEleven.VectorGroup

namespace GeoEleven.C02

set_option linter.overlappingInstances false

section SmoothDescent

variable {E F H M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace P] [ChartedSpace H P]

/-- Smoothness descends through a map with smooth local right inverses. -/
private theorem smooth_of_local_sections
    {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃]
    [ChartedSpace H₁ M₁] [ChartedSpace H₂ M₂] [ChartedSpace H₃ M₃]
    {I : ModelWithCorners ℝ E H₁} {J : ModelWithCorners ℝ F H₂}
    {K : ModelWithCorners ℝ H H₃} {f : M₁ → M₂} {g : M₂ → M₃}
    (hs : ∀ y, ∃ s : M₂ → M₁, ContMDiffAt J I ∞ s y ∧ f ∘ s =ᶠ[𝓝 y] id)
    (hg : ContMDiff I K ∞ (g ∘ f)) : ContMDiff J K ∞ g := by
  intro y
  obtain ⟨s, hsm, hsec⟩ := hs y
  apply ((hg (s y)).comp y hsm).congr_of_eventuallyEq
  filter_upwards [hsec] with z hz
  exact (congrArg g hz).symm

end SmoothDescent

section ExponentialQuotient

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [ConnectedSpace G]

local notation "I" => 𝓘(ℝ, E)

omit [ConnectedSpace G] in
private theorem exp_sections (f : Multiplicative E →* G)
    (hexp : ∀ X : E, f (Multiplicative.ofAdd X) = Exponential.exp X)
    (hf : Surjective f) :
    ∀ y, ∃ s : G → Multiplicative E, ContMDiffAt I I ∞ s y ∧
      f ∘ s =ᶠ[𝓝 y] id := by
  obtain ⟨d, _, h1, _, _, hright, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  intro y
  obtain ⟨x, rfl⟩ := hf y
  let t : G → G := fun z => (f x)⁻¹ * z
  let s : G → Multiplicative E := fun z => x * Multiplicative.ofAdd (d.symm (t z))
  have ht : ContMDiff I I ∞ t := contMDiff_const.mul contMDiff_id
  have ht1 : t (f x) = 1 := inv_mul_cancel _
  have hd : ContMDiffAt I I ∞ (d.symm : G → Multiplicative E) (t (f x)) :=
    d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds (ht1 ▸ h1))
  refine ⟨s, contMDiffAt_const.mul (hd.comp (f x) ht.contMDiffAt), ?_⟩
  have hev : ∀ᶠ z in 𝓝 (f x), t z ∈ d.target :=
    ht.continuous.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds (ht1 ▸ h1))
  filter_upwards [hev] with z hz
  change f (x * Multiplicative.ofAdd (d.symm (t z))) = z
  have hz' : Exponential.exp (G := G) (d.symm (t z)) = t z := hright hz
  rw [map_mul, hexp, hz']
  exact mul_inv_cancel_left (f x) z

omit [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G] in
private theorem exp_quotient (f : Multiplicative E →* G)
    (hs : ∀ y, ∃ s : G → Multiplicative E, ContMDiffAt I I ∞ s y ∧ f ∘ s =ᶠ[𝓝 y] id)
    (hf : ContMDiff I I ∞ f) (hsurj : Surjective f) (hdisc : DiscreteTopology f.ker) :
    let Q := Multiplicative E ⧸ f.ker
    let p : Multiplicative E →* Q := QuotientGroup.mk' f.ker
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B Q),
      let := c
      ∃ (_ : LieGroup 𝓘(ℝ, B) ∞ Q),
        IsLocalDiffeomorph I 𝓘(ℝ, B) ∞ p ∧
        ∃ e : Diffeomorph 𝓘(ℝ, B) I Q G ∞,
          (∀ x, e (p x) = f x) ∧ (∀ x y, e (x * y) = e x * e y) := by
  let Q := Multiplicative E ⧸ f.ker
  let p : Multiplicative E →* Q := QuotientGroup.mk' f.ker
  let : SecondCountableTopology (Multiplicative E) := (VectorGroup.topology (E := E)).2
  let : ConnectedSpace (Multiplicative E) := inferInstanceAs (ConnectedSpace E)
  have hc : f.ker ≤ Subgroup.center (Multiplicative E) := by rw [Subgroup.center_eq_top]; exact le_top
  obtain ⟨_, _, _, B, c, m, l, hp, _, hpsurj, hplocal, _⟩ :=
    D02.discreteCentralQuotient (E := E) (L := Multiplicative E) f.ker hc
      (show IsDiscrete (f.ker : Set (Multiplicative E)) from ⟨hdisc⟩)
  let := c
  let := l
  let e : Q ≃* G := QuotientGroup.quotientKerEquivOfSurjective f hsurj
  have he (x : Multiplicative E) : e (p x) = f x := rfl
  have he' (x : Multiplicative E) : e.symm (f x) = p x := by rw [← he, e.symm_apply_apply]
  have hsP (y : Q) : ∃ s : Q → Multiplicative E, ContMDiffAt 𝓘(ℝ, B) I ∞ s y ∧
      p ∘ s =ᶠ[𝓝 y] id := by
    obtain ⟨x, rfl⟩ := hpsurj y
    exact ⟨(hplocal x).localInverse, (hplocal x).contMDiffAt_localInverse,
      (hplocal x).localInverse_eventuallyEq_right⟩
  have hForward : ContMDiff 𝓘(ℝ, B) I ∞ e :=
    smooth_of_local_sections hsP (show ContMDiff I I ∞ ((e : Q → G) ∘ p) by
      rwa [show (e : Q → G) ∘ p = f from funext he])
  have hBackward : ContMDiff I 𝓘(ℝ, B) ∞ e.symm :=
    smooth_of_local_sections hs (show ContMDiff I 𝓘(ℝ, B) ∞ ((e.symm : G → Q) ∘ f) by
      rwa [show (e.symm : G → Q) ∘ f = p from funext he'])
  exact ⟨B, c, l, hplocal,
    ⟨e.toEquiv, hForward, hBackward⟩, he, e.map_mul⟩

end ExponentialQuotient

section LatticeCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem lattice_coordinates (Γ : AddSubgroup E) [DiscreteTopology Γ] :
    let r := finrank ℤ Γ.toIntSubmodule
    let n := finrank ℝ E
    r ≤ n ∧
    ∃ e : E ≃ₗ[ℝ] ((Fin (n - r) → ℝ) × (Fin r → ℝ)),
      ∀ x, x ∈ Γ ↔ ∃ z : Fin r → ℤ, e x = (0, fun i => (z i : ℝ)) := by
  classical
  let W := Submodule.span ℝ (Γ : Set E)
  obtain ⟨hr, b, hb⟩ := discreteLattice Γ
  let r := finrank ℤ Γ.toIntSubmodule
  let n := finrank ℝ E
  change r = finrank ℝ W at hr
  let b' : Basis (Fin r) ℝ W := b.reindex (finCongr hr.symm)
  have hb' : Submodule.span ℤ (Set.range fun i => (b' i : E)) = Γ.toIntSubmodule := by
    convert hb using 2
    simpa only [b', Basis.reindex_apply, Function.comp_def] using
      (finCongr hr.symm).symm.surjective.range_comp (fun i => (b i : E))
  let v : Fin r → E := fun i => b' i
  have hv : LinearIndependent ℝ v := b'.linearIndependent.map' W.subtype (by simp)
  -- Retain the lattice vectors as the left block of the extended basis.
  let b₀ := Basis.sumExtend hv
  let D := Basis.sumExtendIndex hv
  let : Finite (Fin r ⊕ D) := Module.Finite.finite_basis b₀
  let : Finite D := Finite.of_injective (Sum.inr : D → Fin r ⊕ D) Sum.inr_injective
  let : Fintype D := Fintype.ofFinite D
  have hn : n = r + Fintype.card D := by
    rw [show n = Fintype.card (Fin r ⊕ D) from finrank_eq_card_basis b₀,
      Fintype.card_sum, Fintype.card_fin]
  let eD : D ≃ Fin (n - r) := Fintype.equivFinOfCardEq (by omega)
  let B := b₀.reindex (Equiv.sumCongr (Equiv.refl (Fin r)) eD)
  let e := B.equivFun.trans ((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin (n - r)) ℝ ℝ).trans
    (LinearEquiv.prodComm ℝ (Fin r → ℝ) (Fin (n - r) → ℝ)))
  have hB (i : Fin r) : B (Sum.inl i) = v i := by
    dsimp only [B]
    rw [Basis.reindex_apply]
    change b₀ (Sum.inl i) = _
    dsimp only [b₀, Basis.sumExtend]
    rw [Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  have hcoords (z : Fin r → ℤ) :
      e (∑ i, z i • v i) = (0, fun i => (z i : ℝ)) := by
    apply Prod.ext
    · funext j
      change B.coord (Sum.inr j) (∑ i, z i • v i) = 0
      simp [map_sum, ← hB, Basis.coord_apply, Basis.repr_self]
    · funext j
      change B.coord (Sum.inl j) (∑ i, z i • v i) = (z j : ℝ)
      simp [map_sum, ← hB, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  refine ⟨by omega, e, fun x => ?_⟩
  have hmem : x ∈ Γ ↔ ∃ z : Fin r → ℤ, ∑ i, z i • v i = x := by
    change x ∈ Γ.toIntSubmodule ↔ _
    rw [← hb', Submodule.mem_span_range_iff_exists_fun]
  exact hmem.trans (exists_congr fun z => ⟨fun h => h ▸ hcoords z,
    fun h => e.injective ((hcoords z).trans h.symm)⟩)

end LatticeCoordinates

section CircleProduct

variable (k r : ℕ)

local notation "V" => (Fin k → ℝ)
local notation "W" => (Fin r → ℝ)
local notation "C" => (Fin r → UnitAddCircle)
local notation "K" => (ModelWithCorners.prod 𝓘(ℝ, V) (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1)))

private def circleReduction : (V × W) →+ (V × C) where
  toFun x := (x.1, fun i => (x.2 i : UnitAddCircle))
  map_zero' := by
    change ((0 : V), fun _ : Fin r => ((0 : ℝ) : UnitAddCircle)) = (0, 0)
    simp [Pi.zero_def]
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext i
      exact (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add _ _

variable {k r}

private theorem circleReduction_surjective : Surjective (circleReduction k r) := by
  classical
  intro y
  choose w hw using fun i : Fin r =>
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))) (y.2 i)
  exact ⟨(y.1, w), Prod.ext rfl (funext hw)⟩

private theorem circleReduction_zero (x : V × W) :
    circleReduction k r x = 0 ↔ ∃ z : Fin r → ℤ, x = (0, fun i => (z i : ℝ)) := by
  classical
  constructor
  · intro hx
    have h₁ : x.1 = 0 := congrArg Prod.fst hx
    have h₂ (i : Fin r) : (x.2 i : UnitAddCircle) = 0 :=
      congrFun (congrArg Prod.snd hx) i
    choose z hz using fun i => (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (h₂ i)
    refine ⟨z, Prod.ext h₁ (funext fun i => ?_)⟩
    simpa using (hz i).symm
  · rintro ⟨z, rfl⟩
    refine Prod.ext rfl ?_
    funext i
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z i, by simp⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle]

private theorem circleReduction_smooth
    (h : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => (t : UnitAddCircle))) :
    ContMDiff 𝓘(ℝ, V × W) K ∞ (circleReduction k r) := by
  refine contDiff_fst.contMDiff.prodMk (contMDiff_pi_iff.mpr fun i => ?_)
  exact h.contMDiff.comp (((ContinuousLinearMap.proj i : W →L[ℝ] ℝ).contDiff.comp
    contDiff_snd).contMDiff)

private theorem circleReduction_sections
    (h : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => (t : UnitAddCircle))) :
    ∀ y : V × C, ∃ s : V × C → V × W, ContMDiffAt K 𝓘(ℝ, V × W) ∞ s y ∧
      (circleReduction k r : V × W → V × C) ∘ s =ᶠ[𝓝 y] id := by
  classical
  intro y
  obtain ⟨x, rfl⟩ := circleReduction_surjective y
  let s : V × C → V × W := fun z => (z.1, fun i => (h (x.2 i)).localInverse (z.2 i))
  refine ⟨s, ?_, ?_⟩
  · refine contMDiffAt_fst.prodMk_space (contMDiffAt_pi_module_iff.mpr fun i => ?_)
    have hEval : ContMDiffAt K (𝓡 1) ∞ (fun z : V × C => z.2 i) (circleReduction k r x) :=
      contMDiffAt_apply.comp _ contMDiffAt_snd
    exact (h (x.2 i)).contMDiffAt_localInverse.comp (circleReduction k r x) hEval
  · have he (i : Fin r) : ∀ᶠ z in 𝓝 (circleReduction k r x),
        (((h (x.2 i)).localInverse (z.2 i) : ℝ) : UnitAddCircle) = z.2 i :=
      ((h (x.2 i)).localInverse_eventuallyEq_right).comp_tendsto
        ((continuous_apply i).comp continuous_snd).continuousAt
    filter_upwards [Filter.eventually_all.mpr he] with z hz
    exact Prod.ext rfl (funext hz)

end CircleProduct

section Classification

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [ConnectedSpace G]

omit [FiniteDimensional ℝ E] [CommGroup G] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G] in
private theorem compact_vector_dimension [ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle]
    {k r : ℕ}
    (d : Diffeomorph 𝓘(ℝ, E)
      (𝓘(ℝ, Fin k → ℝ).prod (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1)))
      G ((Fin k → ℝ) × (Fin r → UnitAddCircle)) ∞) [CompactSpace G] :
    k = 0 := by
  by_contra hk
  let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hsurj : Surjective (fun g : G => (d g).1 i) := by
    intro x
    exact ⟨d.symm (fun _ => x, 0), by simp⟩
  have hcont : Continuous (fun g : G => (d g).1 i) :=
    (continuous_apply i).comp (continuous_fst.comp d.contMDiff.continuous)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
    (hsurj.compactSpace hcont)

end Classification

/-- Classification via the exponential quotient and the period-one circle. -/
theorem abelianClassification : Specs.GeoEleven.AbelianClassification.classificationType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨f, hexp, hf, hsurj, hdisc⟩ := AbelianExponential.exists_expHom (E := E) (G := G)
  let Γ := f.ker.toAddSubgroup'
  let : DiscreteTopology Γ := hdisc
  let n := finrank ℝ E
  let r := finrank ℤ Γ.toIntSubmodule
  let k := n - r
  let V := Fin k → ℝ
  let W := Fin r → ℝ
  let P := V × (Fin r → UnitAddCircle)
  have hs := exp_sections f hexp hsurj
  obtain ⟨hle, e, he⟩ := lattice_coordinates Γ
  obtain ⟨c, _, lc, hcircle, _, _⟩ := CirclePeriod.circleQuotient
  let := c
  let K := 𝓘(ℝ, V).prod (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1))
  let a := circleReduction k r
  let q : Multiplicative E →* Multiplicative P :=
    (a.comp e.toLinearMap.toAddMonoidHom).toMultiplicative
  have hqsurj : Surjective q := circleReduction_surjective.comp e.surjective
  have hker : f.ker = q.ker := by
    ext x
    change x.toAdd ∈ Γ ↔ a (e x.toAdd) = 0
    exact (he _).trans (circleReduction_zero _).symm
  -- Both surjections induce equivalences from the same quotient.
  let u : (Multiplicative E ⧸ f.ker) ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective f hsurj
  let v : (Multiplicative E ⧸ f.ker) ≃* Multiplicative P :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hqsurj)
  let g := u.symm.trans v
  have hg (x : Multiplicative E) : g (f x) = q x := by
    change v (u.symm (u (QuotientGroup.mk x))) = _
    rw [u.symm_apply_apply]
    change (QuotientGroup.quotientKerEquivOfSurjective q hqsurj)
      (QuotientGroup.quotientMulEquivOfEq hker (QuotientGroup.mk x)) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hg' (x : Multiplicative E) : g.symm (q x) = f x := by rw [← hg, g.symm_apply_apply]
  have heSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V × W) ∞ e :=
    e.toContinuousLinearEquiv.contDiff.contMDiff
  have heInvSmooth : ContMDiff 𝓘(ℝ, V × W) 𝓘(ℝ, E) ∞ e.symm :=
    e.symm.toContinuousLinearEquiv.contDiff.contMDiff
  have hqSmooth : ContMDiff 𝓘(ℝ, E) K ∞ (fun x : Multiplicative E => (q x).toAdd) :=
    (circleReduction_smooth hcircle).comp heSmooth
  have hqSec (y : P) : ∃ s : P → Multiplicative E, ContMDiffAt K 𝓘(ℝ, E) ∞ s y ∧
      (fun x : Multiplicative E => (q x).toAdd) ∘ s =ᶠ[𝓝 y] id := by
    obtain ⟨s, hsm, hsec⟩ := circleReduction_sections hcircle y
    refine ⟨e.symm ∘ s, heInvSmooth.contMDiffAt.comp y hsm, ?_⟩
    filter_upwards [hsec] with z hz
    change a (e (e.symm (s z))) = z
    rwa [e.apply_symm_apply]
  have hSmooth : ContMDiff 𝓘(ℝ, E) K ∞ (fun x : G => (g x).toAdd) :=
    smooth_of_local_sections hs (show ContMDiff 𝓘(ℝ, E) K ∞ ((fun x : G => (g x).toAdd) ∘ f) by
      rwa [show (fun x : G => (g x).toAdd) ∘ f = q from funext hg])
  have hInvSmooth : ContMDiff K 𝓘(ℝ, E) ∞ (fun z : P => g.symm (Multiplicative.ofAdd z)) :=
    smooth_of_local_sections hqSec
      (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((fun z : P => g.symm (Multiplicative.ofAdd z)) ∘ q) by
        rwa [show (fun z : P => g.symm (Multiplicative.ofAdd z)) ∘ q = f from funext hg'])
  let d : Diffeomorph 𝓘(ℝ, E) K G P ∞ := ⟨g.toEquiv, hSmooth, hInvSmooth⟩
  refine ⟨f, hexp, exp_quotient f hs hf hsurj hdisc, hle, ?_, c, lc, hcircle, d, g.map_mul⟩
  intro hc
  let := hc
  have hk : k = 0 := compact_vector_dimension d
  change r = n
  change r ≤ n at hle
  change n - r = 0 at hk
  omega

end GeoEleven.C02
