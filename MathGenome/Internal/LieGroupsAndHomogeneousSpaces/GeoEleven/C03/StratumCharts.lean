import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Slice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CompactSubconjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.StratumCharts
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyConstant.Basic

open Function Set Filter Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold Pointwise

namespace GeoEleven.StratumCharts

open Specs.GeoEleven.StratumCharts
open Specs.GeoEleven.SmoothActions Specs.GeoEleven.OrbitTypes
open Specs.GeoEleven.CosetPrincipal Specs.GeoEleven.SliceLocal Specs.GeoEleven.Slice
open Specs.GeoEleven.NormalSlice
open Specs.GeoEleven.AssociatedBundle (Total mk orbitSetoid)

theorem slicePointStabilizer : slicePointStabilizerType := by
  intro G B _ H _ g v
  letI := rightMulAction H
  ext a
  change (mk (H := H) (a * g) v = mk (H := H) g v) ↔
    a ∈ MulAut.conj g • sliceStabilizer H v
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · intro he
    obtain ⟨h, he, hf⟩ := Quotient.exact (s := orbitSetoid H) he.symm
    change g * h.val = a * g at he
    change h⁻¹ • v = v at hf
    have hh : h • v = v := by
      calc
        h • v = h • (h⁻¹ • v) := congrArg (h • ·) hf.symm
        _ = v := smul_inv_smul h v
    exact ⟨h.val, ⟨h, hh, rfl⟩, by
      change (g * h.val) * g⁻¹ = a
      rw [he, mul_inv_cancel_right]⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    symm
    apply Quotient.sound (s := orbitSetoid H)
    refine ⟨h, ?_, ?_⟩
    · change g * h.val = ((g * h.val) * g⁻¹) * g
      simp
    · change h⁻¹ • v = v
      calc
        h⁻¹ • v = h⁻¹ • (h • v) := congrArg (h⁻¹ • ·) hh.symm
        _ = v := inv_smul_smul h v

private theorem sliceStabilizer_le {G B : Type*} [Group G] (H : Subgroup G)
    [MulAction H B] (v : B) : sliceStabilizer H v ≤ H := by
  rintro _ ⟨h, _, rfl⟩
  exact h.property

theorem slicePoint_hasType_iff : slicePoint_hasType_iffType := by
  intro E G B _ _ _ _ _ _ _ _ _ H hH _ _ _ _ g v
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hc : IsCompact (sliceStabilizer H v : Set G) := by
    change IsCompact (Subtype.val '' (MulAction.stabilizer H v : Set H))
    exact (isClosed_eq (continuous_id.smul continuous_const) continuous_const).isCompact.image
      continuous_subtype_val
  have he : orbitTypeOfSubgroupValue (sliceStabilizer H v) =
      orbitTypeOfSubgroupValue (MulAut.conj g • sliceStabilizer H v) :=
    (GeoEleven.orbitTypeOfSubgroup_eq_iff _ _).2 ⟨g, rfl⟩
  rw [← he, GeoEleven.orbitTypeOfSubgroup_eq_iff]
  constructor
  · intro h
    have heq := GeoEleven.eq_of_le_of_stabilizerConjugate (E := E) hc (sliceStabilizer_le H v) h
    intro k
    have hk : k.val ∈ sliceStabilizer H v := heq.symm ▸ k.property
    obtain ⟨l, hl, e⟩ := hk
    exact (Subtype.ext e : l = k) ▸ hl
  · intro h
    have heq : sliceStabilizer H v = H := le_antisymm (sliceStabilizer_le H v)
      (fun a ha => ⟨⟨a, ha⟩, h ⟨a, ha⟩, rfl⟩)
    exact ⟨1, by rw [map_one, one_smul, heq]⟩

theorem properOrbitQuotientTopology : properOrbitQuotientTopologyType := by
  intro G M _ _ _ _ _ _ hp
  letI : ProperSMul G M := hp
  have hq : IsOpenQuotientMap (leftOrbitProjectionValue (G := G) (M := M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact ⟨hq, inferInstance, hq.secondCountableTopology⟩

private theorem associatedMk_isOpenQuotientMap {G B : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace B]
    (H : Subgroup G) [MulAction H B] [ContinuousConstSMul H B] :
    letI := rightMulAction H
    IsOpenQuotientMap (fun p : G × B => mk (H := H) p.1 p.2) := by
  letI := rightMulAction H
  let q : G × B → Total H G B := fun p => mk p.1 p.2
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  refine .of_isOpenMap_isQuotientMap (fun U hU => hq.isOpen_preimage.mp ?_) hq
  have he : q ⁻¹' (q '' U) =
      ⋃ h : H, (fun p : G × B => (p.1 * h.val, h⁻¹ • p.2)) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨z, hz, hpz⟩
      obtain ⟨h, h₁, h₂⟩ := Quotient.exact (s := orbitSetoid H) hpz.symm
      have eq : (p.1 * h.val, h⁻¹ • p.2) = z := Prod.ext h₁ h₂
      exact mem_iUnion.mpr ⟨h, show (p.1 * h.val, h⁻¹ • p.2) ∈ U from eq ▸ hz⟩
    · intro hp
      obtain ⟨h, hh⟩ := mem_iUnion.mp hp
      exact ⟨_, hh, (Quotient.sound (s := orbitSetoid H) ⟨h, rfl, rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion fun h => hU.preimage
    ((continuous_mul_const h.val).comp continuous_fst |>.prodMk
      ((continuous_const_smul h⁻¹).comp continuous_snd))

private theorem isOpenQuotientMap_toImage {X Y W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {q : X → Y} {i : W → X} (hq : IsOpenQuotientMap q) (hi : IsEmbedding i)
    (hs : ∀ (x : X) (w : W), q x = q (i w) → x ∈ range i) :
    IsOpenQuotientMap (rangeFactorization (q ∘ i)) := by
  let S := range (q ∘ i)
  let j : W → q ⁻¹' S := fun w => ⟨i w, w, rfl⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have hsurj : Surjective j := by
    intro x
    obtain ⟨w, hw⟩ := x.property
    obtain ⟨v, hv⟩ := hs x.val w hw.symm
    exact ⟨v, Subtype.ext hv⟩
  let e := hj.toHomeomorphOfSurjective hsurj
  exact (hq.restrictPreimage S).comp ⟨e.surjective, e.continuous, e.isOpenMap⟩

private theorem homeomorph_of_openQuotients {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {q : X → Z} (hp : IsOpenQuotientMap p) (hq : IsOpenQuotientMap q)
    (he : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (p x) = q x := by
  let f : Y → Z := fun y => q (hp.surjective y).choose
  have hf (x) : f (p x) = q x := (he _ _).mp (hp.surjective (p x)).choose_spec
  have hcomp : f ∘ p = q := funext hf
  have hb : Bijective f := by
    constructor
    · intro y z
      obtain ⟨x, rfl⟩ := hp.surjective y
      obtain ⟨w, rfl⟩ := hp.surjective z
      rw [hf, hf]
      exact (he x w).mpr
    · exact Surjective.of_comp (show Surjective (f ∘ p) from hcomp.symm ▸ hq.surjective)
  have hfq : IsOpenQuotientMap (f ∘ p) := hcomp.symm ▸ hq
  have hf' := hp.of_comp_iff.mp hfq
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf'.continuous hf'.isOpenMap, hf⟩


theorem sliceFixedProduct : sliceFixedProductType := by
  intro G V _ _ _ _ _ _ H ρ b r hi hB
  let B : TopologicalSpace.Opens V := ⟨normalBall b r, hB⟩
  let A := fixedBall ρ B
  let i : A → B := fun v => ⟨v.val.val, v.property⟩
  letI := rightMulAction H
  letI : MulAction H B := ballAction ρ b r hi
  let m : G × B → Total H G B := fun p => mk (H := H) p.1 p.2
  let q := leftOrbitProjectionValue (G := H) (M := B)
  let j : G × A → G × B := Prod.map id i
  let p : G × A → (G ⧸ H) × A := Prod.map QuotientGroup.mk id
  have hfix (h : H) (v : A) : h • i v = i v := Subtype.ext (v.val.property h)
  letI : ContinuousConstSMul H B :=
    ⟨fun h => ((ρ h).toLinearMap.continuous_of_finiteDimensional.comp
      continuous_subtype_val).subtype_mk _⟩
  have hi' : IsEmbedding i := by
    have hsub : IsEmbedding (Subtype.val : fixedDirections ρ → V) :=
      (fixedDirections ρ).isEmbedding_subtype
    have hval : IsEmbedding (Subtype.val : A → fixedDirections ρ) := .subtypeVal
    have he : IsEmbedding ((Subtype.val : B → V) ∘ i) := hsub.comp hval
    exact IsEmbedding.subtypeVal.of_comp_iff.mp he
  have hj : IsEmbedding j := IsEmbedding.id.prodMap hi'
  have hmr : IsOpenQuotientMap (rangeFactorization (m ∘ j)) := by
    refine isOpenQuotientMap_toImage (associatedMk_isOpenQuotientMap H) hj ?_
    rintro ⟨g, w⟩ ⟨k, v⟩ h
    obtain ⟨a, _, ha⟩ := Quotient.exact (s := orbitSetoid H) h.symm
    change a⁻¹ • i v = w at ha
    exact ⟨(g, v), Prod.ext rfl ((hfix a⁻¹ v).symm.trans ha)⟩
  have hqr : IsOpenQuotientMap (rangeFactorization (q ∘ i)) := by
    refine isOpenQuotientMap_toImage MulAction.isOpenQuotientMap_quotientMk hi' ?_
    intro w v h
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact h))
    exact ⟨v, (hfix a v).symm.trans ha⟩
  have hp : IsOpenQuotientMap p :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  obtain ⟨e, he⟩ := homeomorph_of_openQuotients hp hmr (by
    rintro ⟨g, v⟩ ⟨k, w⟩
    change ((g : G ⧸ H), v) = ((k : G ⧸ H), w) ↔
      rangeFactorization (m ∘ j) (g, v) = rangeFactorization (m ∘ j) (k, w)
    rw [Prod.mk.injEq, QuotientGroup.eq]
    constructor
    · rintro ⟨hg, rfl⟩
      apply Subtype.ext
      exact Quotient.sound (s := orbitSetoid H) ⟨⟨g⁻¹ * k, hg⟩, by
        change g * (g⁻¹ * k) = k
        simp, hfix _ v⟩
    · intro h
      obtain ⟨a, hg, hv⟩ := Quotient.exact (s := orbitSetoid H) (congrArg Subtype.val h)
      change g * a.val = k at hg
      change a⁻¹ • i v = i w at hv
      exact ⟨by rw [← hg, inv_mul_cancel_left]; exact a.property,
        hi'.injective ((hfix a⁻¹ v).symm.trans hv)⟩)
  obtain ⟨f, hf⟩ := homeomorph_of_openQuotients IsOpenQuotientMap.id hqr (by
    intro v w
    change v = w ↔ rangeFactorization (q ∘ i) v = rangeFactorization (q ∘ i) w
    constructor
    · rintro rfl
      rfl
    · intro h
      obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val h)))
      exact hi'.injective (ha.symm.trans (hfix a w)))
  exact ⟨e, f, fun g v => congrArg Subtype.val (he (g, v)),
    fun v => congrArg Subtype.val (hf v)⟩

theorem stabilizer_of_slice_representative
    {G B M : Type*} [Group G] [MulAction G M]
    (H : Subgroup G) [MulAction H B] :
    letI := rightMulAction H
    ∀ (f : Total H G B → M), Injective f →
      (∀ a y, f (leftTranslate H a y) = a • f y) →
      ∀ (g : G) (v : B), leftStabilizerValue (f (mk (H := H) g v)) =
        MulAut.conj g • sliceStabilizer H v := by
  letI := rightMulAction H
  intro f hf he g v
  ext a
  change a • f (mk (H := H) g v) = f (mk (H := H) g v) ↔
    a ∈ MulAut.conj g • sliceStabilizer H v
  rw [← he]
  exact hf.eq_iff.trans (Set.ext_iff.mp (slicePointStabilizer H g v) a)

/-- The transition between two quotient charts is the other chart projection
composed with a lift from the first chart. The target models may differ. -/
theorem quotientChart_transition
    {E A B L S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace L] [ChartedSpace E L] [TopologicalSpace S]
    (p : L → S) (a : OpenPartialHomeomorph S A) (b : OpenPartialHomeomorph S B)
    (s : A → L) (hs : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ s a.target)
    (hps : ∀ x ∈ a.target, p (s x) = a.symm x)
    (hb : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (b ∘ p) (p ⁻¹' b.source)) :
    ContDiffOn ℝ ∞ (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source) := by
  apply contMDiffOn_iff_contDiffOn.mp
  refine (hb.comp (hs.mono inter_subset_left) ?_).congr ?_
  · intro x hx
    change p (s x) ∈ b.source
    rw [hps x hx.1]
    exact hx.2
  · intro x hx
    simp only [comp_apply, hps x hx.1]

theorem quotientAtlas_of_localSections
    {E A L S ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace L] [ChartedSpace E L] [TopologicalSpace S]
    (p : L → S) (hp : Continuous p) (a : ι → OpenPartialHomeomorph S A)
    (hcover : ∀ y : S, ∃ i, y ∈ (a i).source)
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (a i ∘ p) (p ⁻¹' (a i).source))
    (hs : ∀ i, ∃ s : A → L, ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ s (a i).target ∧
        ∀ z ∈ (a i).target, p (s z) = (a i).symm z) :
    ∃ C : ChartedSpace A S, letI := C
      IsManifold 𝓘(ℝ, A) ∞ S ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ p ∧
      ∀ i, a i ∈ atlas A S := by
  classical
  let C : ChartedSpace A S :=
    { atlas := range a
      chartAt := fun y => a (hcover y).choose
      mem_chart_source := fun y => (hcover y).choose_spec
      chart_mem_atlas := fun y => mem_range_self _ }
  letI := C
  have hm : IsManifold 𝓘(ℝ, A) ∞ S := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨s, hs', hps⟩ := hs i
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.coe_trans] using
      quotientChart_transition p (a i) (a j) s hs' hps (ha j)
  refine ⟨C, hm, ?_, fun i => mem_range_self i⟩
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hp.continuousAt, ?_⟩
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ ((a (hcover (p x)).choose) ∘ p) x
  exact (ha _).contMDiffAt
    (((a _).open_source.preimage hp).mem_nhds (hcover (p x)).choose_spec)


theorem smoothSubmersion_of_localSections
    {E A L S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L]
    [TopologicalSpace S] [ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S]
    {p : L → S} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ p)
    (h : ∀ x, ∃ s : S → L, ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ s (p x) ∧
      s (p x) = x ∧ p ∘ s =ᶠ[nhds (p x)] id) :
    SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, A) p := by
  refine ⟨hp, fun x => ?_⟩
  obtain ⟨s, hs, hx, hid⟩ := h x
  have hd := mfderiv_comp_of_eq (hp.mdifferentiableAt (by simp) (x := x))
    (hs.mdifferentiableAt (by simp)) hx
  rw [hid.mfderiv_eq, mfderiv_id, mfderiv_congr_point hx] at hd
  intro v
  refine ⟨mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) s (p x) v,
    ?_⟩
  exact (congrArg (fun d : TangentSpace 𝓘(ℝ, A) (p x) →L[ℝ]
      TangentSpace 𝓘(ℝ, A) (p x) => d v) hd).symm

theorem sameSmoothStructure_of_surjectiveSubmersions
    {E A B L S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    (C : ChartedSpace A S) (D : ChartedSpace B S)
    {p : L → S} (hp : Surjective p)
    (hC : letI := C; IsManifold 𝓘(ℝ, A) ∞ S ∧ SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, A) p)
    (hD : letI := D; IsManifold 𝓘(ℝ, B) ∞ S ∧ SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) p) :
    SameSmoothStructure 𝓘(ℝ, A) 𝓘(ℝ, B) S C D := by
  obtain ⟨hC, hsC⟩ := hC
  obtain ⟨hD, hsD⟩ := hD
  letI := C
  letI := D
  letI := hC
  letI := hD
  refine ⟨{ toEquiv := Equiv.refl S
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }, fun _ => rfl⟩
  · exact (GeoEleven.surjectiveSubmersion_contMDiff_iff hsC hp id).2 hsD.1
  · exact (GeoEleven.surjectiveSubmersion_contMDiff_iff hsD hp id).2 hsC.1

theorem normalBall_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (hn : ∀ v, 0 ≤ b v v)
    {r : ℝ} (hr : 0 < r) : Convex ℝ (normalBall b r) := by
  intro x hx y hy a c ha hc hsum
  change Real.sqrt (b x x) < r at hx
  change Real.sqrt (b y y) < r at hy
  change Real.sqrt (b (a • x + c • y) (a • x + c • y)) < r
  have hx' : b x x < r * r := by simpa [pow_two] using (Real.sqrt_lt' hr).mp hx
  have hy' : b y y < r * r := by simpa [pow_two] using (Real.sqrt_lt' hr).mp hy
  apply (Real.sqrt_lt' hr).mpr
  rw [pow_two]
  have hpos : 0 ≤ a * c * (b x x - b x y - b y x + b y y) := by
    apply mul_nonneg (mul_nonneg ha hc)
    have h := hn (x - y)
    simp only [map_sub, LinearMap.sub_apply] at h
    linarith
  have hi : b (a • x + c • y) (a • x + c • y) =
      a * (a * b x x + c * b y x) + c * (a * b x y + c * b y y) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hbound : a * b x x + c * b y y < r * r := by
    rcases ha.eq_or_lt with he | ha'
    · subst a
      simp only [zero_add] at hsum
      subst c
      simpa using hy'
    · calc
        a * b x x + c * b y y < a * (r * r) + c * (r * r) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha')
            (mul_le_mul_of_nonneg_left hy'.le hc)
        _ = r * r := by rw [← add_mul, hsum, one_mul]
  have hdiff : (a + c) * (a * b x x + c * b y y) -
      b (a • x + c • y) (a • x + c • y) =
      a * c * (b x x - b x y - b y x + b y y) := by rw [hi]; ring
  rw [hsum, one_mul] at hdiff
  linarith

theorem orbitProjection_invariantOpen
    {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    [ContinuousConstSMul G M] (U : TopologicalSpace.Opens M)
    (hU : ∀ g : G, ∀ y ∈ U, g • y ∈ U) :
    letI := invariantOpenAction U hU
    ∃ e : LeftOrbitSpaceValue G U ≃ₜ
        range (leftOrbitProjectionValue (G := G) ∘ (Subtype.val : U → M)),
      ∀ v : U, (e (leftOrbitProjectionValue (G := G) v)).val =
        leftOrbitProjectionValue (G := G) v.val := by
  letI := invariantOpenAction U hU
  letI : ContinuousConstSMul G U :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let p := leftOrbitProjectionValue (G := G) (M := M)
  let q := leftOrbitProjectionValue (G := G) (M := U)
  have hp : IsOpenQuotientMap p := MulAction.isOpenQuotientMap_quotientMk
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have hpr : IsOpenQuotientMap (rangeFactorization (p ∘ (Subtype.val : U → M))) := by
    refine isOpenQuotientMap_toImage hp IsEmbedding.subtypeVal ?_
    intro x v he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he))
    exact ⟨⟨x, hg ▸ hU g _ v.property⟩, rfl⟩
  obtain ⟨e, he⟩ := homeomorph_of_openQuotients hq hpr (by
    intro u v
    constructor
    · intro h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact h))
      exact Subtype.ext (Quotient.sound (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g, congrArg Subtype.val hg⟩)))
    · intro h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val h)))
      exact Quotient.sound (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩)))
  exact ⟨e, fun v => congrArg Subtype.val (he v)⟩

theorem orbitStratum_inter_eq_of_preconnected
    {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    {q : LeftOrbitSpaceValue G M} {U : Set (LeftOrbitSpaceValue G M)}
    (hq : q ∈ U) (hU : IsPreconnected (U ∩ orbitTypeLocusValue (quotientOrbitTypeValue q))) :
    U ∩ quotientOrbitStratumValue q = U ∩ orbitTypeLocusValue (quotientOrbitTypeValue q) := by
  apply Subset.antisymm
  · exact inter_subset_inter_right _ (connectedComponentIn_subset _ _)
  · exact subset_inter inter_subset_left
      (hU.subset_connectedComponentIn ⟨hq, rfl⟩ inter_subset_right)


theorem orbitType_of_proper_slice
    {E G B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [TopologicalSpace M] [MulAction G M] (hp : ProperLeftActionValue G M)
    (H : Subgroup G) [MulAction H B] :
    letI := rightMulAction H
    ∀ (f : Total H G B → M), Injective f →
      (∀ a y, f (leftTranslate H a y) = a • f y) →
      ∀ (g : G) (v : B),
        orbitTypeValue (f (mk (H := H) g v)) = orbitTypeOfSubgroupValue H ↔
          ∀ h : H, h • v = v := by
  letI := rightMulAction H
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro f hf he g v
  have hstab := stabilizer_of_slice_representative H f hf he g v
  have hc : IsCompact (sliceStabilizer H v : Set G) := by
    have hc' := GeoEleven.properLeftStabilizer_isCompact hp (f (mk (H := H) g v))
    rw [hstab] at hc'
    have heq : MulAut.conj g⁻¹ • (MulAut.conj g • sliceStabilizer H v) =
        sliceStabilizer H v := by rw [map_inv, inv_smul_smul]
    rw [← heq]
    change IsCompact (MulAut.conj g⁻¹ '' _)
    exact hc'.image ((continuous_const.mul continuous_id).mul continuous_const)
  change orbitTypeOfSubgroupValue (leftStabilizerValue (f (mk (H := H) g v))) =
    orbitTypeOfSubgroupValue H ↔ _
  rw [hstab]
  have hclass : orbitTypeOfSubgroupValue (sliceStabilizer H v) =
      orbitTypeOfSubgroupValue (MulAut.conj g • sliceStabilizer H v) :=
    (GeoEleven.orbitTypeOfSubgroup_eq_iff _ _).2 ⟨g, rfl⟩
  rw [← hclass, GeoEleven.orbitTypeOfSubgroup_eq_iff]
  constructor
  · intro h
    have hK := GeoEleven.eq_of_le_of_stabilizerConjugate (E := E) hc (sliceStabilizer_le H v) h
    intro k
    have hk : k.val ∈ sliceStabilizer H v := hK.symm ▸ k.property
    obtain ⟨l, hl, hlk⟩ := hk
    exact (Subtype.ext hlk : l = k) ▸ hl
  · intro h
    have heq : sliceStabilizer H v = H := le_antisymm (sliceStabilizer_le H v)
      (fun a ha => ⟨⟨a, ha⟩, h ⟨a, ha⟩, rfl⟩)
    exact ⟨1, by rw [map_one, one_smul, heq]⟩


/-- A fixed slice parameter space maps homeomorphically to the part of
the connected orbit-type component in the slice neighborhood. -/
theorem orbitStratum_chartOfFixedSlice
    {E G B M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [TopologicalSpace M] [MulAction G M] (hp : ProperLeftActionValue G M)
    [TopologicalSpace B] [TopologicalSpace A] [PreconnectedSpace A]
    (H : Subgroup G) [MulAction H B] (i : A → B)
    (hi : ∀ v, (∀ h : H, h • v = v) ↔ v ∈ range i)
    (j : A ≃ₜ range (leftOrbitProjectionValue (G := H) ∘ i))
    (hj : ∀ a, (j a).val = leftOrbitProjectionValue (G := H) (i a))
    (U : TopologicalSpace.Opens M) (hU : ∀ g : G, ∀ y ∈ U, g • y ∈ U) :
    letI := rightMulAction H
    letI := invariantOpenAction U hU
    ∀ (f : Total H G B ≃ₜ U) (hf : ∀ g z, f (leftTranslate H g z) = g • f z)
      (k : LeftOrbitSpaceValue G U ≃ₜ LeftOrbitSpaceValue H B)
      (hk : ∀ (g : G) (v : B), k (leftOrbitProjectionValue (G := G) (f (mk (H := H) g v))) =
         leftOrbitProjectionValue (G := H) v)
      (x : U) (_ : leftStabilizerValue (G := G) x.val = H),
      let p := leftOrbitProjectionValue (G := G) (M := M)
      let W := p '' (U : Set M)
      let S := quotientOrbitStratumValue (p x.val)
      W ∩ S = W ∩ orbitTypeLocusValue (M := M) (quotientOrbitTypeValue (p x.val)) ∧
      ∃ e : A ≃ₜ ↥(W ∩ S),
        ∀ a : A, (e a).val = p (f (mk (H := H) 1 (i a))).val := by
  letI := rightMulAction H
  letI := invariantOpenAction U hU
  letI : ProperSMul G M := hp
  intro f hf k hk x hx
  let p := leftOrbitProjectionValue (G := G) (M := M)
  let pB := leftOrbitProjectionValue (G := H) (M := B)
  let W := p '' (U : Set M)
  let P := orbitTypeLocusValue (M := M) (quotientOrbitTypeValue (p x.val))
  let S := quotientOrbitStratumValue (p x.val)
  let F : Total H G B → M := Subtype.val ∘ f
  have htype (g : G) (v : B) : p (F (mk (H := H) g v)) ∈ P ↔ ∀ h : H, h • v = v := by
    change orbitTypeValue (F (mk (H := H) g v)) = orbitTypeValue x.val ↔ _
    change _ = orbitTypeOfSubgroupValue (leftStabilizerValue (G := G) x.val) ↔ _
    rw [hx]
    exact orbitType_of_proper_slice (E := E) hp H F
      (Subtype.val_injective.comp f.injective) (fun g z => congrArg Subtype.val (hf g z)) g v
  obtain ⟨eU, heU⟩ := orbitProjection_invariantOpen U hU
  have hrange : range (p ∘ (Subtype.val : U → M)) = W := by
    rw [range_comp, Subtype.range_val]
  let e := k.symm.trans (eU.trans (Homeomorph.setCongr hrange))
  have he (g : G) (v : B) : (e (pB v)).val = p (F (mk (H := H) g v)) := by
    change (((eU.trans (Homeomorph.setCongr hrange)) (k.symm (pB v))) : W).val = _
    have hg : k (leftOrbitProjectionValue (G := G) (f (mk (H := H) g v))) = pB v := hk g v
    rw [← hg, k.symm_apply_apply]
    exact heU _
  have hmem (z : LeftOrbitSpaceValue H B) :
      z ∈ range (pB ∘ i) ↔ (e z).val ∈ P := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    rw [show (Quotient.mk (MulAction.orbitRel H B) v) = pB v from rfl, he (1 : G), htype]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact (s := MulAction.orbitRel H B) ha.symm))
      have hfix := (hi (i a)).2 (mem_range_self a)
      have hv : v = i a := hh.symm.trans (hfix h)
      rw [hv]
      exact hfix
    · intro h
      obtain ⟨a, rfl⟩ := (hi v).mp h
      exact mem_range_self a
  let eP := e.subtype (p := (· ∈ range (pB ∘ i))) (q := fun w : W => w.val ∈ P) hmem
  let e' := Equiv.subtypeSubtypeEquivSubtypeInter (p := (· ∈ W)) (q := (· ∈ P))
  have he' : IsInducing ((Subtype.val : ↥(W ∩ P) → _) ∘ e') :=
    show IsInducing ((Subtype.val : W → _) ∘ (Subtype.val : {w : W // w.val ∈ P} → W)) from
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
  let eWP : {w : W // w.val ∈ P} ≃ₜ ↥(W ∩ P) :=
    e'.toHomeomorphOfIsInducing (IsInducing.subtypeVal.of_comp_iff.mp he')
  let h := j.trans (eP.trans eWP)
  have hW : p x.val ∈ W := ⟨x.val, x.property, rfl⟩
  have hpre : IsPreconnected (W ∩ P) := by
    rw [isPreconnected_iff_preconnectedSpace]
    exact h.surjective.denseRange.preconnectedSpace h.continuous
  have hWS : W ∩ S = W ∩ P := orbitStratum_inter_eq_of_preconnected hW hpre
  refine ⟨hWS, h.trans (Homeomorph.setCongr hWS.symm), ?_⟩
  intro a
  change (e (j a).val).val = _
  have hja : (j a).val = pB (i a) := hj a
  rw [hja, he (1 : G)]
  rfl

/-- Smoothness of the fixed-slice product follows by lifting the coset
coordinate locally and applying the smooth representative map. -/
theorem fixedProduct_contMDiff
    {E K F G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Subgroup G) [ChartedSpace K (G ⧸ H)] [T2Space (G ⧸ H)]
    [SecondCountableTopology (G ⧸ H)] [IsManifold 𝓘(ℝ, K) ∞ (G ⧸ H)]
    (p : SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, K) (QuotientGroup.mk : G → G ⧸ H))
    (ρ : H →* (V ≃ₗ[ℝ] V)) (B : Opens V)
    (m : G × B → M) (hm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ m)
    (f : (G ⧸ H) × fixedBall ρ B → M)
    (hf : ∀ (g : G) (v : fixedBall ρ B), f ((g : G ⧸ H), v) = m (g, ⟨v.val.val, v.property⟩)) :
    ContMDiff (𝓘(ℝ, K).prod 𝓘(ℝ, fixedDirections ρ)) 𝓘(ℝ, F) ∞ f := by
  let A := fixedBall ρ B
  let i : A → B := fun v => ⟨v.val.val, v.property⟩
  have hi : ContMDiff 𝓘(ℝ, fixedDirections ρ) 𝓘(ℝ, V) ∞ i :=
    (ContMDiff.subtypeVal_comp_iff B i).mp
      ((fixedDirections ρ).subtypeL.contDiff.contMDiff.comp contMDiff_subtype_val)
  intro ⟨q, v⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨W, s, hW, hgW, hs, hsg, hps⟩ := GeoEleven.submersionLocalSection p g
  have hfst : ContMDiff (𝓘(ℝ, K).prod 𝓘(ℝ, fixedDirections ρ)) 𝓘(ℝ, K) ∞
      (Prod.fst : (G ⧸ H) × A → G ⧸ H) := contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ, K).prod 𝓘(ℝ, fixedDirections ρ)) 𝓘(ℝ, fixedDirections ρ) ∞
      (Prod.snd : (G ⧸ H) × A → A) := contMDiff_snd
  have hsm := hs.comp hfst.contMDiffOn
    (show MapsTo (Prod.fst : (G ⧸ H) × A → G ⧸ H) (Prod.fst ⁻¹' W) W from fun _ h => h)
  have hlift := hsm.prodMk (hi.comp hsnd).contMDiffOn
  have hh := hm.comp_contMDiffOn hlift
  refine (hh.congr ?_).contMDiffAt ((hW.preimage continuous_fst).mem_nhds hgW)
  rintro ⟨z, w⟩ hz
  change f (z, w) = m (s z, i w)
  rw [← hf, hps z hz]

theorem fixedProduct_smoothEmbedding
    {E K F G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (H : Subgroup G) [ChartedSpace K (G ⧸ H)] [T2Space (G ⧸ H)]
    [SecondCountableTopology (G ⧸ H)] [IsManifold 𝓘(ℝ, K) ∞ (G ⧸ H)]
    (p : SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, K) (QuotientGroup.mk : G → G ⧸ H))
    (ρ : H →* (V ≃ₗ[ℝ] V)) (B : Opens V) [MulAction H B]
    (hfix : ∀ (h : H) (v : fixedBall ρ B), h • (⟨v.val.val, v.property⟩ : B) = ⟨v.val.val, v.property⟩) :
    letI := rightMulAction H
    ∀ (e : Total H G B ≃ₜ M)
      (hm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
        (fun z : G × B => e (mk (H := H) z.1 z.2)))
      (hl : ∀ y : M, ∃ W : Opens M, y ∈ W ∧ ∃ l : W → G × B,
        ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l ∧
        ∀ z : W, e (mk (H := H) (l z).1 (l z).2) = z.val)
      (f : (G ⧸ H) × fixedBall ρ B → M) (he : IsEmbedding f)
      (hf : ∀ (g : G) (v : fixedBall ρ B),
        f ((g : G ⧸ H), v) = e (mk (H := H) g ⟨v.val.val, v.property⟩)),
      SmoothEmbedding (𝓘(ℝ, K).prod 𝓘(ℝ, fixedDirections ρ)) 𝓘(ℝ, F) f ∧
      ∀ x, ∃ (W : Opens M) (l : M → (G ⧸ H) × fixedBall ρ B), f x ∈ W ∧
        ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, fixedDirections ρ)) ∞ l W ∧
        ∀ w, f w ∈ W → l (f w) = w := by
  classical
  letI := rightMulAction H
  intro e hm hl f he hf
  let D := fixedDirections ρ
  let A := fixedBall ρ B
  let i : A → B := fun v => ⟨v.val.val, v.property⟩
  have hfs := fixedProduct_contMDiff H p ρ B _ hm f hf
  obtain ⟨D', hD'⟩ := D.exists_isCompl
  let P := D.projectionOntoL D'
    (Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hD'
      D.closed_of_finiteDimensional)
  have hP (v : D) : P v.val = v := Submodule.projectionOntoL_apply_left _ v
  have hleft (l : M → (G ⧸ H) × A) (x : (G ⧸ H) × A)
      (hs : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, D)) ∞ l (f x))
      (hid : l ∘ f =ᶠ[nhds x] id) :
      Injective (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ, D)) 𝓘(ℝ, F) f x) := by
    have hd := mfderiv_comp x (hs.mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at hd
    intro v w hv
    have hvl := congrArg (fun d : TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ, D)) x →L[ℝ]
      TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ, D)) x => d v) hd
    have hwl := congrArg (fun d : TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ, D)) x →L[ℝ]
      TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ, D)) x => d w) hd
    exact hvl.trans ((congrArg (mfderiv 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, D)) l (f x)) hv).trans hwl.symm)
  suffices h : ∀ x, ∃ (W : Opens M) (l : M → (G ⧸ H) × A), f x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, D)) ∞ l W ∧
      ∀ w, f w ∈ W → l (f w) = w by
    refine ⟨⟨⟨hfs, fun x => ?_⟩, he⟩, h⟩
    obtain ⟨W, l, hx, hs, hl⟩ := h x
    refine hleft l x (hs.contMDiffAt (W.isOpen.mem_nhds hx)) ?_
    filter_upwards [((W.isOpen.preimage hfs.continuous).mem_nhds hx)] with w hw
    exact hl w hw
  intro x
  obtain ⟨W, hxW, l, hs, hls⟩ := hl (f x)
  let a : W → G ⧸ H := fun z => QuotientGroup.mk (l z).1
  let b : W → D := fun z => P (l z).2.val
  have ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, K) ∞ a := p.1.comp (contMDiff_fst.comp hs)
  have hb : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, D) ∞ b :=
    P.contDiff.contMDiff.comp (contMDiff_subtype_val.comp (contMDiff_snd.comp hs))
  have hrep (w : (G ⧸ H) × A) (hw : f w ∈ W) :
      (a ⟨f w, hw⟩, b ⟨f w, hw⟩) = (w.1, w.2.val) := by
    rcases w with ⟨q, v⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have heq := e.injective ((hls ⟨f ((g : G ⧸ H), v), hw⟩).trans (hf g v))
    obtain ⟨h, hg, hh⟩ := Quotient.exact (s := orbitSetoid H) heq.symm
    change g * h.val = (l _).1 at hg
    change h⁻¹ • i v = (l _).2 at hh
    refine Prod.ext ?_ ?_
    · change ((l _).1 : G ⧸ H) = g
      rw [← hg, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact h.property
    · change P (l _).2.val = v.val
      rw [← hh, hfix]
      exact hP v.val
  let WA : Opens W := ⟨b ⁻¹' (A : Set D), A.isOpen.preimage hb.continuous⟩
  let W' : Opens M := ⟨Subtype.val '' (WA : Set W),
    W.isOpen.isOpenMap_subtype_val _ WA.isOpen⟩
  have hxW' : f x ∈ W' := ⟨⟨f x, hxW⟩, by
    change b ⟨f x, hxW⟩ ∈ A
    have heq : b ⟨f x, hxW⟩ = x.2.val := congrArg Prod.snd (hrep x hxW)
    rw [heq]
    exact x.2.property, rfl⟩
  have hmem (y : W') : y.val ∈ W ∧ b ⟨y.val, by
      obtain ⟨z, _, hz⟩ := y.property
      exact hz ▸ z.property⟩ ∈ A := by
    obtain ⟨z, hz, hr⟩ := y.property
    exact ⟨hr ▸ z.property, (Subtype.ext hr : z = ⟨y.val, _⟩) ▸ hz⟩
  let J : W' → W := fun y => ⟨y.val, (hmem y).1⟩
  have hJ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ J :=
    (ContMDiff.subtypeVal_comp_iff W J).mp contMDiff_subtype_val
  let L : M → (G ⧸ H) × A := fun y => if hy : y ∈ W' then
    (a (J ⟨y, hy⟩), ⟨b (J ⟨y, hy⟩), (hmem ⟨y, hy⟩).2⟩) else x
  have hLA : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, D)) ∞ (fun y : W' => L y.val) := by
    have ht : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, D) ∞
        (fun y : W' => (⟨b (J y), (hmem y).2⟩ : A)) :=
      (ContMDiff.subtypeVal_comp_iff A _).mp (hb.comp hJ)
    have ht' := (ha.comp hJ).prodMk ht
    convert ht' using 1
    funext y
    simp only [L, dite_eq_left y.property]
    rfl
  refine ⟨W', L, hxW', ?_, fun w hw => ?_⟩
  · intro z hz
    exact (((contMDiffAt_subtype_iff (U := W') (x := ⟨z, hz⟩)).mp
      hLA.contMDiffAt).contMDiffWithinAt)
  change L (f w) = w
  have hw' : f w ∈ W' := hw
  simp only [L, dite_eq_left hw']
  have hr := hrep w (hmem ⟨f w, hw'⟩).1
  have ha' : a (J ⟨f w, hw'⟩) = w.1 := congrArg Prod.fst hr
  have hb' : b (J ⟨f w, hw'⟩) = w.2.val := congrArg Prod.snd hr
  exact Prod.ext ha' (Subtype.ext hb')

theorem orbitStratum_hasLocalSmoothProduct
    {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
    (hact : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F))
    (hp : ProperLeftActionValue G M) (x : M) :
    let T := orbitTangent (E := E) (F := F) (G := G) x
    letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
    let p := leftOrbitProjectionValue (G := G) (M := M)
    let H := leftStabilizerValue (G := G) x
    let S := quotientOrbitStratumValue (p x)
    ∃ (A : Submodule ℝ (F ⧸ T)) (B : Opens A) (U : Opens M)
      (K : Submodule ℝ E) (C : ChartedSpace K (G ⧸ H)),
      letI := C
      T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
      IsManifold 𝓘(ℝ, K) ∞ (G ⧸ H) ∧ x ∈ U ∧
      (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∃ f : (G ⧸ H) × B → U,
        SmoothEmbedding (𝓘(ℝ, K).prod 𝓘(ℝ, A)) 𝓘(ℝ, F) f ∧
        range f = {u | p u.val ∈ S} ∧
        (∀ z, ∃ (W : Opens U) (l : U → (G ⧸ H) × B), f z ∈ W ∧
          ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, A)) ∞ l W ∧
          ∀ y, f y ∈ W → l (f y) = y) ∧
        ∃ w : B ≃ₜ ↥((p '' (U : Set M)) ∩ S),
          ∀ z, (w z.2).val = p (f z).val := by
  let T := orbitTangent (E := E) (F := F) (G := G) x
  letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
  let V := F ⧸ T
  let H := leftStabilizerValue (G := G) x
  letI := rightMulAction H
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hq := (properOrbitQuotientTopology hp).1
  obtain ⟨ρ, b, hρ, hb, hbpos, hi, s, hs, r, hB, hT2, hsc, K, C, hm, ε, hε, hεr, hslice⟩ :=
    GeoEleven.exists_slice hact hp x
  obtain ⟨hD, hd⟩ := hslice ε hε le_rfl
  let D : Opens V := ⟨normalBall b ε, hD⟩
  letI : MulAction H D := ballAction ρ b ε hi
  obtain ⟨R, e, he, hproj, hl, U, hU, horb, d, hx, hrep, heq, k, hk⟩ := hd
  letI := invariantOpenAction U hU
  let f : Total H G D ≃ₜ U := e.trans d.toHomeomorph
  let y : U := ⟨x, by simpa only [one_smul] using horb (1 : G)⟩
  obtain ⟨eA, j, heA, hj⟩ := sliceFixedProduct H ρ b ε hi hD
  let A := fixedBall ρ D
  let i : A → D := fun v => ⟨v.val.val, v.property⟩
  have hfn (v : V) : 0 ≤ b v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hbpos v hv).le
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp
    (((normalBall_convex b hfn hε).linear_preimage (fixedDirections ρ).subtype).isPreconnected)
  have hfix (v : D) : (∀ h : H, h • v = v) ↔ v ∈ range i := by
    constructor
    · intro h
      refine ⟨⟨⟨v.val, fun a => congrArg Subtype.val (h a)⟩, v.property⟩, Subtype.ext rfl⟩
    · rintro ⟨w, rfl⟩ h
      exact Subtype.ext (w.val.property h)
  obtain ⟨hWS, w, hw⟩ :=
    orbitStratum_chartOfFixedSlice (E := E) hp H i hfix j hj U hU f heq k hk y rfl
  let p := leftOrbitProjectionValue (G := G) (M := M)
  let S := quotientOrbitStratumValue (p x)
  let W := p '' (U : Set M)
  have hUc : IsCompact (H : Set G) := GeoEleven.properLeftStabilizer_isCompact hp x
  obtain ⟨hQ2, hQsc, _, K', _, _, C', hM, _, hsQ⟩ :=
    GeoEleven.exists_homogeneousSpace (E := E) H hUc.isClosed
  letI := C'
  letI := hM
  letI := hQ2
  letI := hQsc
  letI := C
  letI := hm
  let fA : (G ⧸ H) × A → U := f ∘ Subtype.val ∘ eA
  have hfa (g : G) (v : A) : fA ((g : G ⧸ H), v) = f (mk g (i v)) :=
    congrArg f (heA g v)
  have hemb : IsEmbedding fA :=
    f.isEmbedding.comp (IsEmbedding.subtypeVal.comp eA.isEmbedding)
  have hm' : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun z : G × D => f (mk z.1 z.2)) := d.contMDiff.comp hproj
  have hl' (z : U) : ∃ W' : Opens U, z ∈ W' ∧ ∃ l' : W' → G × D,
      ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l' ∧
      ∀ t : W', f (mk (l' t).1 (l' t).2) = t.val := by
    obtain ⟨Z, hzZ, l, hs, hls⟩ := hl (d.symm z)
    let W' : Opens U := ⟨d.symm ⁻¹' (Z : Set R), Z.isOpen.preimage d.symm.continuous⟩
    let J : W' → Z := fun z => ⟨d.symm z.val, z.property⟩
    have hJ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, K × V) ∞ J :=
      (ContMDiff.subtypeVal_comp_iff Z J).mp (d.symm.contMDiff.comp contMDiff_subtype_val)
    refine ⟨W', hzZ, l ∘ J, hs.comp hJ, fun t => ?_⟩
    change d (e (mk (H := H) (l (J t)).1 (l (J t)).2)) = t.val
    rw [hls (J t)]
    exact d.apply_symm_apply t.val
  have hE := fixedProduct_smoothEmbedding H hsQ ρ D
    (fun h v => Subtype.ext (v.val.property h)) f hm' hl' fA hemb hfa
  have htype (g : G) (v : D) : p (f (mk g v)).val ∈ S ↔ ∀ h : H, h • v = v := by
    let F' : Total H G D → M := Subtype.val ∘ f
    have heq' (a : G) (z : Total H G D) : F' (leftTranslate H a z) = a • F' z :=
      congrArg Subtype.val (heq a z)
    have ht := orbitType_of_proper_slice (E := E) hp H F'
      (Subtype.val_injective.comp f.injective) heq' g v
    have hW : p (f (mk g v)).val ∈ W := ⟨_, (f (mk g v)).property, rfl⟩
    have hs (z : LeftOrbitSpaceValue G M) (hz : z ∈ W) :
        z ∈ S ↔ z ∈ orbitTypeLocusValue (M := M) (quotientOrbitTypeValue (p x)) := by
      constructor
      · intro h
        exact (show z ∈ W ∩ _ from hWS ▸ (show z ∈ W ∩ S from ⟨hz, h⟩)).2
      · intro h
        exact (show z ∈ W ∩ S from hWS.symm ▸ (show z ∈ W ∩ _ from ⟨hz, h⟩)).2
    exact (hs _ hW).trans ht
  refine ⟨fixedDirections ρ, A, U, K', C', hQ2, hQsc, hM, y.property, hU, fA, hE.1, ?_, hE.2, w, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨q, v⟩, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change p (fA ((g : G ⧸ H), v)).val ∈ S
      rw [hfa]
      exact (htype g (i v)).mpr ((hfix (i v)).mpr (mem_range_self v))
    · intro hz
      have hsurj : Surjective (fun u : G × D => f (mk (H := H) u.1 u.2)) := by
        intro u
        obtain ⟨⟨g, v⟩, heq⟩ := Quotient.exists_rep (f.symm u)
        exact ⟨(g, v), (congrArg f heq).trans (f.apply_symm_apply u)⟩
      obtain ⟨⟨g, v⟩, rfl⟩ := hsurj z
      obtain ⟨v', rfl⟩ := (hfix v).mp ((htype g v).mp hz)
      exact ⟨((g : G ⧸ H), v'), hfa g v'⟩
  · rintro ⟨q, v⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change (w v).val = p (fA ((g : G ⧸ H), v)).val
    rw [hw, hfa]
    apply Quotient.sound (s := MulAction.orbitRel G M)
    apply MulAction.orbitRel_apply.mpr
    refine MulAction.mem_orbit_iff.mpr ⟨g⁻¹, ?_⟩
    change (g⁻¹ • f (mk (H := H) g (i v)) : U).val = _
    have hh : f (mk (H := H) (g⁻¹ * g) (i v)) = g⁻¹ • f (mk (H := H) g (i v)) :=
      heq g⁻¹ (mk (H := H) g (i v))
    rw [← hh, inv_mul_cancel]

/-- An embedding has ambient slice charts on an open neighborhood of every image point. -/
theorem embeddedRange_hasAdaptedChart
    {E F N M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E N]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F) ∞ M]
    {j : N → M} (hj : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) j) (x : N) :
    let r := Module.finrank ℝ E
    ∃ a : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, RankCoordinates r (Module.finrank ℝ F - r)) M
        (RankCoordinates r (Module.finrank ℝ F - r)) ∞,
      j x ∈ a.source ∧ IsSliceChart (range j) a := by
  obtain ⟨_, a, b, hxa, ha0, hxb, hb0, hab, hform⟩ := immersionNormalForm hj.1.1 (hj.1.2 x)
  obtain ⟨O, hO, hpre⟩ := hj.2.isInducing.isOpen_iff.mp a.open_source
  let P (y : M) : RankCoordinates (Module.finrank ℝ E)
      (Module.finrank ℝ E - Module.finrank ℝ E) := ((b y).1, 0)
  let W := b.source ∩ P ⁻¹' a.target
  have hc : ContinuousOn P b.source :=
    (continuous_fst.prodMk continuous_const).comp_continuousOn b.contMDiffOn.continuousOn
  have hW : IsOpen W := hc.isOpen_inter_preimage b.open_source a.open_target
  let V := W ∩ O
  have hV : IsOpen V := hW.inter hO
  have hxV : j x ∈ V := by
    refine ⟨⟨hxb, ?_⟩, ?_⟩
    · change ((b (j x)).1, 0) ∈ a.target
      simpa only [hb0, Prod.fst_zero, Prod.mk_zero_zero, ha0] using a.map_source hxa
    · change x ∈ j ⁻¹' O
      rwa [hpre]
  let c := b.toOpenPartialHomeomorph.restrOpen V hV
  have hs : c.source ⊆ b.source := inter_subset_left
  have ht : c.target ⊆ b.target := by
    intro y hy
    have he := c.right_inv hy
    change b (c.symm y) = y at he
    exact he ▸ b.map_source (hs (c.map_target hy))
  let d : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, RankCoordinates (Module.finrank ℝ E)
      (Module.finrank ℝ F - Module.finrank ℝ E)) M _ ∞ :=
    ⟨c.toPartialEquiv, c.open_source, c.open_target,
      b.contMDiffOn.mono hs, b.symm.contMDiffOn.mono ht⟩
  refine ⟨d, ⟨hxb, hxV⟩, ?_⟩
  intro y hy
  have hyV : y ∈ V := (show y ∈ b.source ∩ V from hy).2
  change y ∈ range j ↔ (b y).2 = 0
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ∈ a.source := hpre.symm ▸ hyV.2
    rw [hform z hz]
  · intro hy0
    let u := a.symm (P y)
    have hu := a.map_target hyV.1.2
    have ha := a.right_inv hyV.1.2
    refine ⟨u, b.injOn (hab hu) hyV.1.1 ?_⟩
    change b (j u) = b y
    rw [hform u hu]
    have hh : (a u).1 = (b y).1 := congrArg Prod.fst ha
    exact Prod.ext hh hy0.symm

/-- Smooth chart changes with smooth local inverses preserve the dimension. -/
theorem finrank_eq_of_smooth_localInverse
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {g : B → A} {x : A}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) (hfg : f ∘ g =ᶠ[𝓝 (f x)] id) :
    Module.finrank ℝ A = Module.finrank ℝ B := by
  have hx : g (f x) = x := hgf.eq_of_nhds
  have hA : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ A := by
    rw [← fderiv_comp x hg hf, hgf.fderiv_eq, fderiv_id]
  have hB : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ B := by
    have hf' : DifferentiableAt ℝ f (g (f x)) := hx.symm ▸ hf
    have hh := fderiv_comp (f x) hf' hg
    rw [hfg.fderiv_eq, fderiv_id, hx] at hh
    exact hh.symm
  let e : A ≃ₗ[ℝ] B := LinearEquiv.ofLinearMap
    (fderiv ℝ f x).toLinearMap (fderiv ℝ g (f x)).toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap hB)
    (congrArg ContinuousLinearMap.toLinearMap hA)
  exact e.finrank_eq


theorem finrank_eq_of_smooth_chartOverlap
    {A B S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace S]
    (a : OpenPartialHomeomorph S A) (b : OpenPartialHomeomorph S B)
    {z : S} (ha : z ∈ a.source) (hb : z ∈ b.source)
    (hab : ContDiffOn ℝ ∞ (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source))
    (hba : ContDiffOn ℝ ∞ (a ∘ b.symm) (b.target ∩ b.symm ⁻¹' a.source)) :
    Module.finrank ℝ A = Module.finrank ℝ B := by
  have ha' : a z ∈ (a.symm.trans b).source :=
    ⟨a.map_source ha, by change a.symm (a z) ∈ b.source; simpa only [a.left_inv ha] using hb⟩
  have hb' : b z ∈ (b.symm.trans a).source :=
    ⟨b.map_source hb, by change b.symm (b z) ∈ a.source; simpa only [b.left_inv hb] using ha⟩
  have hbc : (b ∘ a.symm) (a z) = b z := congrArg b (a.left_inv ha)
  have hf : DifferentiableAt ℝ (b ∘ a.symm) (a z) :=
    (hab.contDiffAt ((a.symm.trans b).open_source.mem_nhds ha')).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (a ∘ b.symm) ((b ∘ a.symm) (a z)) := by
    rw [hbc]
    exact (hba.contDiffAt ((b.symm.trans a).open_source.mem_nhds hb')).differentiableAt (by simp)
  refine finrank_eq_of_smooth_localInverse hf hg ?_ ?_
  · filter_upwards [(a.symm.trans b).open_source.mem_nhds ha'] with x hx
    have he := (a.symm.trans b).left_inv hx
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply, comp_apply, id_eq] using he
  · rw [hbc]
    filter_upwards [(b.symm.trans a).open_source.mem_nhds hb'] with y hy
    have he := (b.symm.trans a).left_inv hy
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply, comp_apply, id_eq] using he

theorem exists_common_dimension_of_connectedCover
    {S ι : Type*} [TopologicalSpace S] [PreconnectedSpace S] [Nonempty S]
    (U : ι → Set S) (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (d : ι → ℕ) (hagree : ∀ i j, (U i ∩ U j).Nonempty → d i = d j) :
    ∃ n, ∀ i, (U i).Nonempty → d i = n := by
  classical
  let f : S → ℕ := fun x => d (hcover x).choose
  have hval (i : ι) (x : S) (hx : x ∈ U i) : f x = d i :=
    hagree (hcover x).choose i ⟨x, (hcover x).choose_spec, hx⟩
  have hf : IsLocallyConstant f := IsLocallyConstant.iff_isOpen_fiber.mpr fun n => by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hnx : f x = n := hx
    filter_upwards [(hopen (hcover x).choose).mem_nhds (hcover x).choose_spec] with y hy
    exact (hval _ _ hy).trans hnx
  let x₀ : S := Classical.arbitrary S
  have hc := hf.eq_const x₀
  exact ⟨f x₀, fun i ⟨x, hx⟩ => (hval i x hx).symm.trans (congrFun hc x)⟩


universe uF uM uQ uA uK uN

private structure StratumProduct
    {F : Type uF} {M : Type uM} {Q : Type uQ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [TopologicalSpace Q] (p : M → Q) (S : Set Q) where
  A : Type uA
  K : Type uK
  N : Type uN
  [normA : NormedAddCommGroup A]
  [spaceA : NormedSpace ℝ A]
  [finiteA : FiniteDimensional ℝ A]
  [normK : NormedAddCommGroup K]
  [spaceK : NormedSpace ℝ K]
  [finiteK : FiniteDimensional ℝ K]
  [topN : TopologicalSpace N]
  [chartN : ChartedSpace K N]
  [manifoldN : IsManifold 𝓘(ℝ, K) ∞ N]
  [t2N : T2Space N]
  [secondN : SecondCountableTopology N]
  B : Opens A
  U : Opens M
  nonempty : Nonempty (N × B)
  saturated : p ⁻¹' (p '' (U : Set M)) ⊆ U
  f : N × B → U
  embedding : SmoothEmbedding (𝓘(ℝ, K).prod 𝓘(ℝ, A)) 𝓘(ℝ, F) f
  image_eq : range f = {u | p u.val ∈ S}
  inverse : ∀ z, ∃ (W : Opens U) (l : U → N × B), f z ∈ W ∧
    ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, K).prod 𝓘(ℝ, A)) ∞ l W ∧
    ∀ y, f y ∈ W → l (f y) = y
  base : B ≃ₜ ↥((p '' (U : Set M)) ∩ S)
  comm : ∀ z, (base z.2).val = p (f z).val

namespace StratumProduct

attribute [local instance] normA spaceA finiteA normK spaceK finiteK topN chartN manifoldN t2N secondN

variable {F : Type uF} {M : Type uM} {Q : Type uQ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [TopologicalSpace Q] {p : M → Q} {S : Set Q}
  (P : StratumProduct.{uF,uM,uQ,uA,uK,uN} (F := F) p S)


private def projection (p : M → Q) (S : Set Q) : ↥(p ⁻¹' S) → S :=
  fun x => ⟨p x.val, x.property⟩

private noncomputable abbrev model := 𝓘(ℝ, P.K).prod 𝓘(ℝ, P.A)

private def img (z : P.N × P.B) : M := (P.f z).val

private theorem image_img : range P.img = (p ⁻¹' S) ∩ (P.U : Set M) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨by change p (P.f z).val ∈ S; rw [← P.comm z]; exact (P.base z.2).property.2,
      (P.f z).property⟩
  · rintro ⟨hy, hU⟩
    have h : (⟨y,hU⟩ : P.U) ∈ range P.f := P.image_eq.symm ▸ hy
    obtain ⟨z, hz⟩ := h
    exact ⟨z, congrArg Subtype.val hz⟩

private def lift (z : P.N × P.B) : ↥(p ⁻¹' S) :=
  ⟨P.img z, (show P.img z ∈ (p ⁻¹' S) ∩ P.U by rw [← P.image_img]; exact mem_range_self z).1⟩

private theorem smooth_img : ContMDiff P.model 𝓘(ℝ, F) ∞ P.img :=
  contMDiff_subtype_val.comp P.embedding.1.1

private theorem isEmbedding_img : IsEmbedding P.img :=
  IsEmbedding.subtypeVal.comp P.embedding.2

private theorem ambientInverse (z : P.N × P.B) :
    ∃ (W : Opens M) (l : M → P.N × P.B), P.img z ∈ W ∧
      ContMDiffOn 𝓘(ℝ, F) P.model ∞ l W ∧
      ∀ w, P.img w ∈ W → l (P.img w) = w := by
  classical
  obtain ⟨V, a, hz, ha, hinv⟩ := P.inverse z
  let W : Opens M := ⟨Subtype.val '' (V : Set P.U),
    P.U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  let l : M → P.N × P.B := Function.extend Subtype.val a (fun _ => z)
  have hl (y : P.U) : l y.val = a y :=
    Subtype.val_injective.extend_apply a (fun _ => z) y
  refine ⟨W, l, ⟨P.f z, hz, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := P.U) (x := y)).mp
    exact (ha.contMDiffAt (V.isOpen.mem_nhds hy)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hl)
  · intro w hw
    obtain ⟨v, hv, he⟩ := hw
    change l (P.f w).val = w
    rw [hl]
    exact hinv w ((Subtype.ext he : v = P.f w) ▸ hv)

private def baseOpen (hp : IsOpenMap p) : Opens S :=
  ⟨Subtype.val ⁻¹' (p '' (P.U : Set M)), (hp _ P.U.isOpen).preimage continuous_subtype_val⟩

private noncomputable def baseEquiv (hp : IsOpenMap p) : P.B ≃ₜ P.baseOpen hp := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (p := (· ∈ S))
    (q := (· ∈ p '' (P.U : Set M)))
  have he : IsInducing ((Subtype.val : ↥(S ∩ (p '' (P.U : Set M))) → Q) ∘ e) :=
    show IsInducing ((Subtype.val : S → Q) ∘
      (Subtype.val : P.baseOpen hp → S)) from
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
  exact P.base.trans ((Homeomorph.setCongr (inter_comm _ _)).trans
    (e.toHomeomorphOfIsInducing (IsInducing.subtypeVal.of_comp_iff.mp he)).symm)

private theorem baseEquiv_comm (hp : IsOpenMap p) (z : P.N × P.B) :
    ((P.baseEquiv hp z.2).val : S) = projection p S (P.lift z) :=
  Subtype.ext (P.comm z)

private theorem sat_iff (hp : IsOpenMap p) (x : ↥(p ⁻¹' S)) :
    projection p S x ∈ P.baseOpen hp ↔ x.val ∈ P.U :=
  ⟨fun h => P.saturated (show x.val ∈ p ⁻¹' (p '' (P.U : Set M)) from h),
    fun h => ⟨x.val, h, rfl⟩⟩

private theorem exists_param (hp : IsOpenMap p) (x : ↥(p ⁻¹' S))
    (hx : projection p S x ∈ P.baseOpen hp) : ∃ z, P.lift z = x := by
  have hr : x.val ∈ range P.img := by
    rw [P.image_img]
    exact ⟨x.property, (P.sat_iff hp x).mp hx⟩
  obtain ⟨z,hz⟩ := hr
  exact ⟨z, Subtype.ext hz⟩

private noncomputable def quotientChart (hp : IsOpenMap p) : OpenPartialHomeomorph S P.A :=
  let hB : Nonempty P.B := P.nonempty.map Prod.snd
  let hW : Nonempty (P.baseOpen hp) := hB.map (P.baseEquiv hp)
  (((P.baseOpen hp).openPartialHomeomorphSubtypeCoe hW).symm.trans
    (P.baseEquiv hp).symm.toOpenPartialHomeomorph).trans (P.B.openPartialHomeomorphSubtypeCoe hB)

private theorem chart_source (hp : IsOpenMap p) :
    (P.quotientChart hp).source = (P.baseOpen hp : Set S) := by
  simp [quotientChart]

private theorem chart_target (hp : IsOpenMap p) :
    (P.quotientChart hp).target = (P.B : Set P.A) := by
  simp [quotientChart]

private theorem chart_apply (hp : IsOpenMap p) (z : P.N × P.B) :
    P.quotientChart hp (projection p S (P.lift z)) = z.2.val := by
  rw [← P.baseEquiv_comm hp z]
  simp only [quotientChart, OpenPartialHomeomorph.trans_apply]
  rw [← Opens.openPartialHomeomorphSubtypeCoe_coe (P.baseOpen hp) (by
    exact (P.nonempty.map Prod.snd).map (P.baseEquiv hp))]
  rw [OpenPartialHomeomorph.left_inv _ (by simp)]
  simp

private theorem chart_symm_apply (hp : IsOpenMap p) (z : P.N × P.B) :
    (P.quotientChart hp).symm z.2.val = projection p S (P.lift z) := by
  rw [← P.chart_apply hp z]
  apply OpenPartialHomeomorph.left_inv
  rw [P.chart_source]
  exact (P.sat_iff hp (P.lift z)).mpr (P.f z).property

end StratumProduct

private theorem mfderiv_injective_of_local_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y HX HY : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace HX] [TopologicalSpace HY] [ChartedSpace HX X] [ChartedSpace HY Y]
    {I : ModelWithCorners ℝ E HX} {J : ModelWithCorners ℝ F HY}
    {f : X → Y} {g : Y → X} {x : X}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hi : g ∘ f =ᶠ[nhds x] id) : Injective (mfderiv I J f x) := by
  have hd := mfderiv_comp x hg hf
  rw [hi.mfderiv_eq, mfderiv_id] at hd
  intro v w h
  have hv := congrArg (fun d : TangentSpace I x →L[ℝ] TangentSpace I x => d v) hd
  have hw := congrArg (fun d : TangentSpace I x →L[ℝ] TangentSpace I x => d w) hd
  exact hv.trans ((congrArg (mfderiv J I g (f x)) h).trans hw.symm)

namespace StratumProduct
attribute [local instance] normA spaceA finiteA normK spaceK finiteK topN chartN manifoldN t2N secondN

variable {F M Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Q]
  {p : M → Q} {S : Set Q}
  (P R : StratumProduct.{_,_,_,uA,uK,uN} (F := F) p S)

private theorem smoothEmbedding_img : SmoothEmbedding P.model 𝓘(ℝ, F) P.img := by
  refine ⟨⟨P.smooth_img, fun x => ?_⟩, P.isEmbedding_img⟩
  obtain ⟨W,l,hx,hl,he⟩ := P.ambientInverse x
  refine mfderiv_injective_of_local_inverse
    (P.smooth_img.mdifferentiableAt (by simp))
    ((hl.contMDiffAt (W.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) ?_
  filter_upwards [(W.isOpen.preimage P.smooth_img.continuous).mem_nhds hx] with w hw
  exact he w hw

private theorem dim_total_eq (hp : IsOpenMap p) (hs : Surjective p)
    (h : ((P.baseOpen hp : Set S) ∩ (R.baseOpen hp : Set S)).Nonempty) :
    Module.finrank ℝ (P.K × P.A) = Module.finrank ℝ (R.K × R.A) := by
  obtain ⟨s,hP,hR⟩ := h
  obtain ⟨x,hx⟩ := hs s.val
  let y : ↥(p ⁻¹' S) := ⟨x, by change p x ∈ S; rw [hx]; exact s.property⟩
  have hy : projection p S y = s := Subtype.ext hx
  obtain ⟨z,hz⟩ := P.exists_param hp y (hy.symm ▸ hP)
  obtain ⟨w,hw⟩ := R.exists_param hp y (hy.symm ▸ hR)
  have hzw : P.img z = R.img w := congrArg Subtype.val (hz.trans hw.symm)
  suffices hle : ∀ (P R : StratumProduct.{_,_,_,uA,uK,uN} (F := F) p S) (z : P.N × P.B) (w : R.N × R.B),
      P.img z = R.img w → Module.finrank ℝ (P.K × P.A) ≤ Module.finrank ℝ (R.K × R.A) by
    exact le_antisymm (hle P R z w hzw) (hle R P w z hzw.symm)
  clear hP hR
  intro P R z w hzw
  obtain ⟨V,a,hz,ha,haz⟩ := P.ambientInverse z
  obtain ⟨W,b,hw,hb,hbw⟩ := R.ambientInverse w
  let f := b ∘ P.img
  let g := a ∘ R.img
  have hfw : f z = w := by
    change b (P.img z) = w
    rw [hzw, hbw w hw]
  have hf : ContMDiffAt P.model R.model ∞ f z :=
    (hb.contMDiffAt (W.isOpen.mem_nhds (hzw.symm ▸ hw))).comp z P.smooth_img.contMDiffAt
  have hg : ContMDiffAt R.model P.model ∞ g (f z) := by
    rw [hfw]
    exact (ha.contMDiffAt (V.isOpen.mem_nhds (hzw ▸ hz))).comp w R.smooth_img.contMDiffAt
  have hid : g ∘ f =ᶠ[nhds z] id := by
    have hU : P.img z ∈ R.U := hzw.symm ▸ (R.f w).property
    filter_upwards [((V.isOpen.inter (W.isOpen.inter R.U.isOpen)).preimage
      P.smooth_img.continuous).mem_nhds ⟨hz, hzw.symm ▸ hw, hU⟩] with t ht
    have hrange : P.img t ∈ range R.img := by
      rw [R.image_img]
      exact ⟨(P.lift t).property, ht.2.2⟩
    obtain ⟨r,hr⟩ := hrange
    change a (R.img (b (P.img t))) = t
    rw [← hr, hbw r (hr ▸ ht.2.1), hr, haz t ht.1]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv P.model R.model f z).toLinearMap)
    (mfderiv_injective_of_local_inverse (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) hid)

/-- A quotient coordinate, pulled back through a smooth ambient map into the stratum. -/
private theorem coordinate_smoothAt (hp : IsOpenMap p)
    {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace D X] {g : X → ↥(p ⁻¹' S)} {x : X}
    (hm : ContinuousAt (Subtype.val ∘ g : X → M) x)
    (hg : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (Subtype.val ∘ g : X → M) x)
    (hx : projection p S (g x) ∈ P.baseOpen hp) :
    ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, P.A) ∞
      (P.quotientChart hp ∘ projection p S ∘ g) x := by
  obtain ⟨z,hz⟩ := P.exists_param hp (g x) hx
  obtain ⟨W,l,hw,hl,he⟩ := P.ambientInverse z
  have hz' : P.img z = (g x).val := congrArg Subtype.val hz
  have hs : ContMDiffAt 𝓘(ℝ, F) P.model ∞ l (g x).val :=
    hl.contMDiffAt (W.isOpen.mem_nhds (hz' ▸ hw))
  have hfst : ContMDiff P.model 𝓘(ℝ, P.A) ∞ (fun w : P.N × P.B => w.2.val) :=
    contMDiff_subtype_val.comp contMDiff_snd
  apply ((hfst.contMDiffAt.comp _ hs).comp x hg).congr_of_eventuallyEq
  have hn : ∀ᶠ t in nhds x, (g t).val ∈ (W : Set M) ∩ P.U :=
    hm ((W.isOpen.inter P.U.isOpen).mem_nhds (show (g x).val ∈ _ from
      hz' ▸ (show P.img z ∈ (W : Set M) ∩ P.U from ⟨hw, (P.f z).property⟩)))
  filter_upwards [hn] with t ht
  have hr : (g t).val ∈ range P.img := by
    rw [P.image_img]
    exact ⟨(g t).property, ht.2⟩
  obtain ⟨u,hu⟩ := hr
  have hu' : P.lift u = g t := Subtype.ext hu
  change P.quotientChart hp (projection p S (g t)) = (l (g t).val).2.val
  rw [← hu', P.chart_apply, show (P.lift u).val = P.img u from rfl, he u (hu.symm ▸ ht.1)]

private theorem chart_overlap_smooth (hp : IsOpenMap p) :
    ContDiffOn ℝ ∞ (R.quotientChart hp ∘ (P.quotientChart hp).symm)
      ((P.quotientChart hp).target ∩ (P.quotientChart hp).symm ⁻¹' (R.quotientChart hp).source) := by
  let a := P.quotientChart hp
  let b := R.quotientChart hp
  obtain ⟨c, v⟩ := P.nonempty
  intro v hv
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  have hvB : v ∈ (P.B : Set P.A) := by rw [← P.chart_target hp]; exact hv.1
  let j : P.B → ↥(p ⁻¹' S) := fun w => P.lift (c,w)
  have hj : ContMDiff 𝓘(ℝ, P.A) 𝓘(ℝ, F) ∞ (Subtype.val ∘ j : P.B → M) :=
    P.smooth_img.comp (contMDiff_const.prodMk contMDiff_id)
  have hmem : projection p S (j ⟨v,hvB⟩) ∈ R.baseOpen hp := by
    change projection p S (j ⟨v,hvB⟩) ∈ (R.baseOpen hp : Set S)
    rw [← P.chart_symm_apply hp (c,⟨v,hvB⟩), ← R.chart_source hp]
    exact hv.2
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (U := P.B) (x := ⟨v,hvB⟩)).mp
  exact (R.coordinate_smoothAt hp hj.continuous.continuousAt hj.contMDiffAt hmem).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      change b (a.symm w.val) = b (projection p S (j w))
      rw [P.chart_symm_apply hp (c,w)])

private theorem dim_base_eq (hp : IsOpenMap p)
    (h : ((P.baseOpen hp : Set S) ∩ (R.baseOpen hp : Set S)).Nonempty) :
    Module.finrank ℝ P.A = Module.finrank ℝ R.A := by
  obtain ⟨y,hy,hy'⟩ := h
  exact finrank_eq_of_smooth_chartOverlap (P.quotientChart hp) (R.quotientChart hp)
    (z := y) (P.chart_source hp ▸ hy) (R.chart_source hp ▸ hy')
    (P.chart_overlap_smooth R hp) (R.chart_overlap_smooth P hp)

end StratumProduct

namespace StratumProduct
attribute [local instance] normA spaceA finiteA normK spaceK finiteK topN chartN manifoldN t2N secondN

variable {F M Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Q]
  {p : M → Q} {S : Set Q} (P : StratumProduct (F := F) p S)

private theorem adaptedChart [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, F) ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ (P.K × P.A) = Module.finrank ℝ V)
    (d : ℕ) (hd : Module.finrank ℝ F - Module.finrank ℝ V = d)
    (z : P.N × P.B) :
    ∃ a : PartialDiffeomorph 𝓘(ℝ, F)
        𝓘(ℝ, V × EuclideanSpace ℝ (Fin d)) M _ ∞,
      P.img z ∈ a.source ∧ IsSliceChart (p ⁻¹' S) a := by
  letI : ChartedSpace (P.K × P.A) (P.N × P.B) := prodChartedSpace P.K P.N P.A P.B
  letI : IsManifold 𝓘(ℝ, P.K × P.A) ∞ (P.N × P.B) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, P.K)) (I' := 𝓘(ℝ, P.A)) (n := ∞) P.N P.B
  have hj : SmoothEmbedding 𝓘(ℝ, P.K × P.A) 𝓘(ℝ, F) P.img := by
    simpa only [modelWithCornersSelf_prod] using P.smoothEmbedding_img
  obtain ⟨b,hz,hb⟩ := embeddedRange_hasAdaptedChart hj z
  let c := b.toOpenPartialHomeomorph.restrOpen (P.U : Set M) P.U.isOpen
  have hs : c.source ⊆ b.source := inter_subset_left
  have ht : c.target ⊆ b.target := by
    intro y hy
    have he := c.right_inv hy
    change b (c.symm y) = y at he
    exact he ▸ b.map_source (hs (c.map_target hy))
  let restricted : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, _) M _ ∞ :=
    ⟨c.toPartialEquiv, c.open_source, c.open_target, b.contMDiffOn.mono hs, b.symm.contMDiffOn.mono ht⟩
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ (P.K × P.A))) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin.trans hV)
  let e' : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (P.K × P.A))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hV, hd])
  let a := restricted.trans (e.prodCongr e').toDiffeomorph.toPartialDiffeomorph
  have hsrc : a.source = c.source := by
    simp [a, restricted, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
  refine ⟨a, hsrc.symm ▸ (show P.img z ∈ c.source from ⟨hz,(P.f z).property⟩), fun y hy => ?_⟩
  rw [hsrc] at hy
  have hyU : y ∈ P.U := hy.2
  have heq : (a y).2 = e' ((b y).2) := rfl
  rw [heq, ← e'.map_zero, e'.injective.eq_iff, ← hb _ (hs hy), P.image_img]
  exact ⟨fun h => ⟨h,hyU⟩, And.left⟩

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private noncomputable def normalizedChart (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) :
    OpenPartialHomeomorph S A := (P.quotientChart hp).transHomeomorph e.toHomeomorph

private theorem normalized_source (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) :
    (P.normalizedChart hp e).source = (P.baseOpen hp : Set S) := by
  simp [normalizedChart, P.chart_source hp]

private theorem normalized_target (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) :
    (P.normalizedChart hp e).target = e.symm ⁻¹' (P.B : Set P.A) := by
  simp [normalizedChart, P.chart_target hp]

private theorem normalized_apply (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) (z : P.N × P.B) :
    P.normalizedChart hp e (projection p S (P.lift z)) = e z.2.val := by
  change e (P.quotientChart hp (projection p S (P.lift z))) = _
  rw [P.chart_apply]

private theorem normalized_smoothOn
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D ↥(p ⁻¹' S)]
    (h : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (Subtype.val : ↥(p ⁻¹' S) → M))
    (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) :
    ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, A) ∞
      (P.normalizedChart hp e ∘ projection p S)
      ((projection p S) ⁻¹' (P.normalizedChart hp e).source) := by
  intro x hx
  have hx' : projection p S x ∈ P.baseOpen hp :=
    show projection p S x ∈ (P.baseOpen hp : Set S) from (P.normalized_source hp e) ▸ hx
  have hh := P.coordinate_smoothAt (g := id) hp
    continuous_subtype_val.continuousAt h.contMDiffAt hx'
  exact (e.contDiff.contMDiff.contMDiffAt.comp x hh).contMDiffWithinAt

private theorem normalized_section [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, F) ∞ M]
    {D C : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [m : ChartedSpace D ↥(p ⁻¹' S)] [IsManifold 𝓘(ℝ, D) ∞ ↥(p ⁻¹' S)]
    (h : IsSliceAtlas (E := F) C (p ⁻¹' S) m)
    (hp : IsOpenMap p) (e : P.A ≃L[ℝ] A) [FiniteDimensional ℝ A]
    (n : P.N) :
    ∃ s : A → ↥(p ⁻¹' S),
      ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, D) ∞ s (P.normalizedChart hp e).target ∧
      (∀ z ∈ (P.normalizedChart hp e).target,
        projection p S (s z) = (P.normalizedChart hp e).symm z) ∧
      ∀ v : P.B, s (e v.val) = P.lift (n,v) := by
  classical
  let V : Opens A := ⟨e.symm ⁻¹' (P.B : Set P.A), P.B.isOpen.preimage e.symm.continuous⟩
  let j : V → P.B := fun v => ⟨e.symm v.val, v.property⟩
  have hj : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, P.A) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff P.B j).mp
      (e.symm.contDiff.contMDiff.comp contMDiff_subtype_val)
  let k : V → ↥(p ⁻¹' S) := fun v => P.lift (n,j v)
  have hk : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, F) ∞ (Subtype.val ∘ k : V → M) :=
    P.smooth_img.comp (contMDiff_const.prodMk hj)
  have hks : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, D) ∞ k :=
    fun v => embeddedSliceFactor (B := C) h k v hk.contMDiffAt
  let v₀ : P.B := Classical.choice (P.nonempty.map Prod.snd)
  let s : A → ↥(p ⁻¹' S) := Function.extend Subtype.val k (fun _ => P.lift (n,v₀))
  have hs (v : V) : s v.val = k v :=
    Subtype.val_injective.extend_apply k _ v
  have hsB (v : P.B) : s (e v.val) = P.lift (n,v) := by
    have hv : e v.val ∈ V := by change e.symm (e v.val) ∈ P.B; simp [v.property]
    rw [hs (⟨e v.val,hv⟩ : V)]
    have h : j ⟨e v.val,hv⟩ = v := Subtype.ext (e.symm_apply_apply v.val)
    change P.lift (n,j ⟨e v.val,hv⟩) = _
    rw [h]
  refine ⟨s, ?_, ?_, hsB⟩
  · intro v hv
    have hv' : v ∈ (V : Set A) := by
      change v ∈ e.symm ⁻¹' (P.B : Set P.A)
      rw [← P.normalized_target hp e]
      exact hv
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := V) (x := ⟨v,hv'⟩)).mp
    exact hks.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hs)
  · intro v hv
    have hv' : v ∈ (V : Set A) := by
      change v ∈ e.symm ⁻¹' (P.B : Set P.A)
      rw [← P.normalized_target hp e]
      exact hv
    let b := j ⟨v,hv'⟩
    have he : e b.val = v := e.apply_symm_apply v
    rw [← he, hsB, ← P.normalized_apply hp e (n,b)]
    symm
    apply OpenPartialHomeomorph.left_inv
    rw [P.normalized_source]
    exact (P.sat_iff hp (P.lift (n,b))).mpr (P.f (n,b)).property

end StratumProduct

open StratumProduct
attribute [local instance] StratumProduct.normA StratumProduct.spaceA StratumProduct.finiteA
  StratumProduct.normK StratumProduct.spaceK StratumProduct.finiteK StratumProduct.topN
  StratumProduct.chartN StratumProduct.manifoldN StratumProduct.t2N StratumProduct.secondN

set_option maxHeartbeats 2000000 in
theorem exists_orbitStratumManifold : exists_orbitStratumManifoldType.{uK,uN,uF,uM,uA} := by
  classical
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hproper q
  let p := leftOrbitProjectionValue (G := G) (M := M)
  let S := quotientOrbitStratumValue q
  let L := p ⁻¹' S
  let π := projection p S
  have hq : q ∈ S := mem_connectedComponentIn rfl
  let s₀ : S := ⟨q,hq⟩
  letI : Nonempty S := ⟨s₀⟩
  letI : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨hpop, hT2, hsc⟩ := properOrbitQuotientTopology hproper
  letI := hT2
  letI := hsc
  have hp : IsOpenMap p := hpop.isOpenMap
  have hs : Surjective p := hpop.surjective
  have hπ : Continuous π := (hpop.continuous.comp continuous_subtype_val).subtype_mk _
  have hπsurj : Surjective π := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    exact ⟨⟨x, by change p x ∈ S; rw [hx]; exact y.property⟩, Subtype.ext hx⟩
  have hpatch (y : S) : ∃ R : StratumProduct.{uF,uM,uM,uF,uK,uN} (F := F) p S, y ∈ R.baseOpen hp := by
    obtain ⟨x,hx⟩ := hs y.val
    have hy : p x ∈ S := hx.symm ▸ y.property
    have ht : quotientOrbitTypeValue (p x) = quotientOrbitTypeValue q :=
      connectedComponentIn_subset (orbitTypeLocusValue (M := M) (quotientOrbitTypeValue q)) q hy
    have hc : quotientOrbitStratumValue (p x) = S := by
      unfold quotientOrbitStratumValue
      rw [ht]
      exact (connectedComponentIn_eq hy).symm
    obtain ⟨A,B,U,K,C,hQ2,hQsc,hMC,hxU,hU,f,hf,himg,hinv,w,hw⟩ :=
      orbitStratum_hasLocalSmoothProduct hact hproper x
    letI : IsClosed ((orbitTangent (E := E) (G := G) (F := F) x : Submodule ℝ F) : Set F) :=
      Submodule.closed_of_finiteDimensional _
    letI := C
    letI := hMC
    letI := hQ2
    letI := hQsc
    have hnon : Nonempty ((G ⧸ leftStabilizerValue (G := G) x) × B) := by
      have z : (⟨x,hxU⟩ : U) ∈ range f := by
        rw [himg]
        change p x ∈ quotientOrbitStratumValue (p x)
        rwa [hc]
      obtain ⟨u,_⟩ := z
      exact ⟨u⟩
    change range f = {u | p u.val ∈ quotientOrbitStratumValue (p x)} at himg
    rw [hc] at himg
    let R : StratumProduct.{uF,uM,uM,uF,uK,uN} (F := F) p S :=
      { A := A
        K := K
        N := G ⧸ leftStabilizerValue (G := G) x
        B := B
        U := U
        nonempty := hnon
        saturated := by
          intro z hz
          obtain ⟨u,hu,he⟩ := hz
          have he' : p z = p u := he.symm
          obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
            (MulAction.orbitRel_apply.mp (Quotient.exact (s := MulAction.orbitRel G M) he'))
          exact hg ▸ hU g u hu
        f := f
        embedding := hf
        image_eq := himg
        inverse := hinv
        base := w.trans (Homeomorph.setCongr (by rw [hc]))
        comm := hw }
    exact ⟨R, x, hxU, hx⟩
  let P (y : S) := (hpatch y).choose
  have hcover (y : S) : y ∈ (P y).baseOpen hp := (hpatch y).choose_spec
  have hopen (y : S) : IsOpen ((P y).baseOpen hp : Set S) := ((P y).baseOpen hp).isOpen
  obtain ⟨a,ha⟩ := exists_common_dimension_of_connectedCover _ hopen
    (fun y => ⟨y,hcover y⟩) (fun y => Module.finrank ℝ (P y).A)
    (fun i j => (P i).dim_base_eq (P j) hp)
  obtain ⟨r,hr⟩ := exists_common_dimension_of_connectedCover _ hopen
    (fun y => ⟨y,hcover y⟩) (fun y => Module.finrank ℝ ((P y).K × (P y).A))
    (fun i j => (P i).dim_total_eq (P j) hp hs)
  have ha' (y : S) : Module.finrank ℝ (P y).A = a := ha y ⟨y,hcover y⟩
  have hr' (y : S) : Module.finrank ℝ ((P y).K × (P y).A) = r := hr y ⟨y,hcover y⟩
  have har : a ≤ r := by
    rw [← ha' s₀, ← hr' s₀, Module.finrank_prod]
    exact Nat.le_add_left _ _
  let c := r - a
  let d := Module.finrank ℝ F - r
  let V := RankCoordinates a c
  let A := EuclideanSpace ℝ (Fin a)
  let B := EuclideanSpace ℝ (Fin d)
  have hV : Module.finrank ℝ V = r := by
    simp only [V, RankCoordinates, Module.finrank_prod, finrank_euclideanSpace_fin]
    exact Nat.add_sub_of_le har
  have hchart (x : L) : ∃ b : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, V × B) M (V × B) ∞,
      x.val ∈ b.source ∧ IsSliceChart L b := by
    let y := π x
    obtain ⟨z,hz⟩ := (P y).exists_param hp x (hcover y)
    have hd : Module.finrank ℝ F - Module.finrank ℝ V = d := by rw [hV]
    obtain ⟨b,hb,hb'⟩ := (P y).adaptedChart ((hr' y).trans hV.symm) d hd z
    exact ⟨b, congrArg Subtype.val hz ▸ hb, hb'⟩
  obtain ⟨C,hC,hCM,hEmb⟩ := embeddedSliceAtlas (E := F) (A := V) (B := B) L hchart
  letI := C
  letI := hCM
  let e (y : S) : (P y).A ≃L[ℝ] A :=
    ContinuousLinearEquiv.ofFinrankEq ((ha' y).trans finrank_euclideanSpace_fin.symm)
  let b (y : S) := (P y).normalizedChart hp (e y)
  have hbs (y : S) : (b y).source = ((P y).baseOpen hp : Set S) :=
    (P y).normalized_source hp (e y)
  have hb (y : S) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, A) ∞ (b y ∘ π) (π ⁻¹' (b y).source) :=
    (P y).normalized_smoothOn hEmb.1.1 hp (e y)
  have hsections (y : S) (n : (P y).N) :
      ∃ s : A → L,
        ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, V) ∞ s (b y).target ∧
        (∀ z ∈ (b y).target, π (s z) = (b y).symm z) ∧
        ∀ v : (P y).B, s (e y v.val) = (P y).lift (n,v) :=
    (P y).normalized_section hC hp (e y) n
  obtain ⟨D,hDM,hπsm,hbmem⟩ := quotientAtlas_of_localSections π hπ b
    (fun y => ⟨y, (hbs y).symm ▸ hcover y⟩) hb (fun y => by
      obtain ⟨n,v⟩ := (P y).nonempty
      obtain ⟨s,hs,hs',_⟩ := hsections y n
      exact ⟨s,hs,hs'⟩)
  letI := D
  letI := hDM
  have hSub : SmoothSubmersion 𝓘(ℝ, V) 𝓘(ℝ, A) π := by
    refine smoothSubmersion_of_localSections hπsm (fun x => ?_)
    let y := π x
    have hy : y ∈ (b y).source := (hbs y).symm ▸ hcover y
    obtain ⟨z,hz⟩ := (P y).exists_param hp x (hcover y)
    obtain ⟨s,hsm,hsec,hsz⟩ := hsections y z.1
    have hby : b y y = e y z.2.val := by
      exact (congrArg (b y) (congrArg π hz.symm)).trans
        ((P y).normalized_apply hp (e y) z)
    have hchartsm := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, A)) (n := ∞) (hbmem y)) hy
    refine ⟨s ∘ b y, (hsm.contMDiffAt ((b y).open_target.mem_nhds
      ((b y).map_source hy))).comp y hchartsm, ?_, ?_⟩
    · change s (b y y) = x
      rw [hby,hsz,hz]
    · filter_upwards [(b y).open_source.mem_nhds hy] with v hv
      change π (s (b y v)) = v
      rw [hsec _ ((b y).map_source hv), (b y).left_inv hv]
  refine ⟨a,c,d,C,D,hC,⟨hCM,hDM,hEmb,hπsurj,hSub⟩, ?_⟩
  intro K _ _ _ D' hD'
  exact sameSmoothStructure_of_surjectiveSubmersions D' D hπsurj hD' ⟨hDM,hSub⟩
end GeoEleven.StratumCharts
