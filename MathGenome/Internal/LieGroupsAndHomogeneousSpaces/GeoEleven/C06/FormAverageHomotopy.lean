import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormAverageHomotopy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormCylinder
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GroupLocalPaths
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory Function
open scoped ContDiff Manifold Topology BigOperators

namespace GeoEleven.FormAverageHomotopy

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

open GeoEleven.Forms
open Specs.GeoEleven.FormAverageHomotopy Specs.GeoEleven.DeRhamAlgebra
open Specs.GeoEleven.FormIntegrals (FormTime)
open AN06.Groups.Haar (compactHaar)

noncomputable section

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
local notation "T" => (𝓡∂ 1)

open private timeCoordinate timeAxis hasAmbientSmoothAtlas_prod hasAmbientSmoothAtlas_time
  partialSmooth_timeContraction from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormCylinder
open private timeCoordinate_eq from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormCylinder

section Ambient

variable {E F B H L Q M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Q]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace L N] [ChartedSpace Q P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F L} {D : ModelWithCorners ℝ B Q}

private theorem ambient_boundaryless [I.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N}
    (hf : ContMDiff I J ∞ f) : AmbientSmooth I J f := by
  refine ⟨hf.continuous.continuousOn, fun x _ => ?_⟩
  let a := extChartAt I x
  let b := extChartAt J (f x)
  let W := a.target ∩ a.symm ⁻¹' (univ ∩ f ⁻¹' b.source)
  have hW : IsOpen W := by
    simpa only [W, univ_inter, preimage_comp] using
      (hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := I) x)).isOpen_inter_preimage
        (isOpen_extChartAt_target x) (isOpen_extChartAt_source (I := J) (f x))
  have hcenter : a x ∈ W := ⟨mem_extChartAt_target x, mem_univ _, by
    rw [a.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source _⟩
  have h1 : ContMDiffOn 𝓘(ℝ, E) J ∞ (f ∘ a.symm) W :=
    (hf.contMDiffOn.comp (t := univ) (contMDiffOn_extChartAt_symm x)
      (fun _ _ => mem_univ _)).mono inter_subset_left
  have hb : ContMDiffOn J 𝓘(ℝ, F) ∞ b b.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I := J) (n := ∞) (x := f x)
  have h2 := hb.comp h1 (fun _ hy => hy.2.2)
  exact ⟨W, _, hW, hcenter, h2.contDiffOn, fun _ _ => rfl, rfl⟩

private theorem ambient_comp {f : M → N} {g : N → P}
    (hg : AmbientSmooth J D g) (hf : AmbientSmooth I J f) :
    AmbientSmooth I D (g ∘ f) := by
  have cf := continuousOn_univ.mp hf.1
  have cg := continuousOn_univ.mp hg.1
  refine ⟨(cg.comp cf).continuousOn, fun x _ => ?_⟩
  let a := extChartAt I x
  let b := extChartAt J (f x)
  let c := extChartAt D (g (f x))
  obtain ⟨U, F, hU, hxU, hF, eF, vF⟩ := hf.2 x (mem_univ _)
  obtain ⟨V, G, hV, hyV, hG, eG, vG⟩ := hg.2 (f x) (mem_univ _)
  have hmid : ∀ᶠ z in 𝓝[a.target] (a x), f (a.symm z) ∈ b.source := by
    have hca := (continuousOn_extChartAt_symm x) (a x) (mem_extChartAt_target x)
    exact (cf.continuousAt.comp_continuousWithinAt hca).eventually_mem
      (isOpen_extChartAt_source (f x) |>.mem_nhds (by
        change f (a.symm (a x)) ∈ b.source
        rw [a.left_inv (mem_extChartAt_source x)]
        exact mem_extChartAt_source _))
  obtain ⟨W, hW, hWmid⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmid
  obtain ⟨W', hW'W, hW', hxW'⟩ := mem_nhds_iff.mp hW
  have hO : IsOpen (U ∩ F ⁻¹' V ∩ W') :=
    (hF.continuousOn.isOpen_inter_preimage hU hV).inter hW'
  have hcenter : F (a x) = b (f x) := by
    change _ = b (f (a.symm (a x))) at vF
    rwa [a.left_inv (mem_extChartAt_source x)] at vF
  refine ⟨_, G ∘ F, hO, ⟨⟨hxU, by change F (a x) ∈ V; rwa [hcenter]⟩, hxW'⟩,
    (hG.comp (hF.mono fun _ hz => hz.1.1) fun _ hz => hz.1.2), ?_, ?_⟩
  · intro z hz
    have hm : f (a.symm z) ∈ b.source := hWmid ⟨hW'W hz.2.2, hz.1.1⟩
    have hFz : F z = b (f (a.symm z)) :=
      eF ⟨⟨hz.1.1, mem_univ _, hm⟩, hz.2.1.1⟩
    have hGz := eG (x := F z) ⟨⟨hFz ▸ b.map_source hm, mem_univ _, by
      rw [hFz, b.left_inv hm]
      exact hz.1.2.2⟩, hz.2.1.2⟩
    change G (F z) = c (g (b.symm (F z))) at hGz
    change G (F z) = c (g (f (a.symm z)))
    rw [hFz]
    rwa [hFz, b.left_inv hm] at hGz
  · change G (F (a x)) = c (g (f (a.symm (a x))))
    change G (b (f x)) = c (g (b.symm (b (f x)))) at vG
    rw [hcenter, a.left_inv (mem_extChartAt_source x)]
    rwa [b.left_inv (mem_extChartAt_source (f x))] at vG

private theorem ambient_prod_id {f : M → N} (hf : AmbientSmooth I J f) :
    AmbientSmooth (I.prod D) (J.prod D) (fun z : M × P => (f z.1, z.2)) := by
  refine ⟨((continuousOn_univ.mp hf.1).prodMap continuous_id).continuousOn, ?_⟩
  rintro ⟨x,p⟩ -
  obtain ⟨U, F, hU, hxU, hF, eF, vF⟩ := hf.2 x (mem_univ _)
  rw [extChartAt_prod, extChartAt_prod]
  refine ⟨U ×ˢ univ, Prod.map F id, hU.prod isOpen_univ, ⟨hxU, mem_univ _⟩,
    hF.prodMap contDiffOn_id, ?_, Prod.ext vF ?_⟩
  · intro z hz
    refine Prod.ext (eF ⟨⟨hz.1.1.1, mem_univ _, hz.1.2.2.1⟩, hz.2.1⟩) ?_
    exact ((extChartAt D p).right_inv hz.1.1.2).symm
  · exact ((extChartAt D p).right_inv (mem_extChartAt_target p)).symm

private theorem ambient_id_prod {f : M → N} (hf : AmbientSmooth I J f) :
    AmbientSmooth ((D).prod I) ((D).prod J) (fun z : P × M => (z.1, f z.2)) := by
  refine ⟨(continuous_id.prodMap (continuousOn_univ.mp hf.1)).continuousOn, ?_⟩
  rintro ⟨p,x⟩ -
  obtain ⟨U, F, hU, hxU, hF, eF, vF⟩ := hf.2 x (mem_univ _)
  rw [extChartAt_prod, extChartAt_prod]
  refine ⟨univ ×ˢ U, Prod.map id F, isOpen_univ.prod hU, ⟨mem_univ _, hxU⟩,
    contDiffOn_id.prodMap hF, ?_, Prod.ext ?_ vF⟩
  · intro z hz
    exact Prod.ext ((extChartAt D p).right_inv hz.1.1.1).symm
      (eF ⟨⟨hz.1.1.2, mem_univ _, hz.1.2.2.2⟩, hz.2.2⟩)
  · exact ((extChartAt D p).right_inv (mem_extChartAt_target p)).symm

private theorem ambient_assoc :
    AmbientSmooth ((D).prod (I.prod J)) (((D).prod I).prod J)
      (fun z : P × (M × N) => ((z.1, z.2.1), z.2.2)) := by
  refine ⟨by fun_prop, ?_⟩
  rintro ⟨p,x,y⟩ -
  simp only [extChartAt_prod]
  refine ⟨univ, fun z => ((z.1,z.2.1),z.2.2), isOpen_univ, mem_univ _,
    (by fun_prop), ?_, ?_⟩
  · intro z hz
    exact Prod.ext (Prod.ext ((extChartAt D p).right_inv hz.1.1.1).symm
      ((extChartAt I x).right_inv hz.1.1.2.1).symm)
      ((extChartAt J y).right_inv hz.1.1.2.2).symm
  · exact Prod.ext (Prod.ext ((extChartAt D p).right_inv (mem_extChartAt_target p)).symm
      ((extChartAt I x).right_inv (mem_extChartAt_target x)).symm)
      ((extChartAt J y).right_inv (mem_extChartAt_target y)).symm

end Ambient

private theorem ambient_time_val : AmbientSmooth T 𝓘(ℝ, ℝ) (Subtype.val : FormTime → ℝ) := by
  refine ⟨continuous_subtype_val.continuousOn, fun t _ => ?_⟩
  let v : EuclideanSpace ℝ (Fin 1) → ℝ :=
    if (t : ℝ) < 1 then fun z => z 0 else fun z => 1 - z 0
  have hv : ContDiff ℝ ∞ v := by unfold v; split <;> fun_prop
  have he (z : (EuclideanSpace ℝ (Fin 1))) (hz : z ∈ (extChartAt T t).target) :
      v z = (((extChartAt T t).symm z : FormTime) : ℝ) := by
    let r := (extChartAt T t).symm z
    have hr : extChartAt T t r = z := (extChartAt T t).right_inv hz
    change v z = (r : ℝ)
    rw [← hr, timeCoordinate_eq]
    by_cases h : (t : ℝ) < 1 <;> simp [v, timeCoordinate, h, timeAxis]
  refine ⟨univ, v, isOpen_univ, mem_univ _, hv.contDiffOn, fun z hz => ?_, ?_⟩
  · simpa [extChartAt_model_space_eq_id] using he z hz.1.1
  · simpa [extChartAt_model_space_eq_id] using he _ (mem_extChartAt_target t)


section LocalPaths

open TopologicalSpace (Opens)

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H} {U : Opens G}
  {γ : ℝ × G → G}

local notation "R" => 𝓘(ℝ, ℝ)
local notation "D" => 𝓘(ℝ, E)
local notation "Ω" => Form (M := M) I

private theorem ambient_local_homotopy
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G))) (g : U) :
    AmbientSmooth ((T).prod I) I (fun z : FormTime × M => γ (z.1, g) • z.2) := by
  have h : ContMDiff R D ∞ (fun t : ℝ => γ (t, g)) :=
    contMDiffOn_univ.mp (hγ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ _ => ⟨mem_univ _, g.property⟩))
  exact ambient_comp hact (ambient_prod_id (ambient_comp (ambient_boundaryless h) ambient_time_val))

private theorem ambient_joint_homotopy
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G))) :
    AmbientSmooth ((D).prod ((T).prod I)) I
      (fun z : U × (FormTime × M) => γ (z.2.1, z.1) • z.2.2) := by
  have h : ContMDiff ((D).prod R) D ∞ (fun z : U × ℝ => γ (z.2, z.1)) :=
    contMDiffOn_univ.mp (hγ.comp
      (contMDiff_snd.prodMk (contMDiff_subtype_val.comp contMDiff_fst)).contMDiffOn
      (fun z _ => ⟨mem_univ _, z.1.property⟩))
  exact ambient_comp hact <| ambient_comp (ambient_prod_id (ambient_boundaryless h)) <|
    ambient_comp ambient_assoc (ambient_id_prod (ambient_prod_id ambient_time_val))

/-- Multiply a locally smooth family by a weight supported in its open domain
and extend the resulting family by zero. -/
private def weightedExtension {q : ℕ} (U : Opens G) (ρ : G → ℝ) (η : U → Ω q ℝ) :
    G → Ω q ℝ := fun g => by
  classical
  exact if hg : g ∈ U then ρ g • η ⟨g, hg⟩ else 0

private theorem partialSmooth_weightedExtension {q : ℕ}
    {ρ : G → ℝ} (hρ : ContMDiff D R ∞ ρ) (hs : tsupport ρ ⊆ U)
    {η : U → Ω q ℝ} (hη : IsSmoothFormFamily D I η) :
    HasPartialSmoothFormFamily I (weightedExtension U ρ η) := by
  classical
  intro x
  apply partialSmooth_of_jointExtensions (A := E)
  intro g z hz
  by_cases hg : g ∈ U
  · let p : U := ⟨g, hg⟩
    let c := extChartAt D p
    let d := extChartAt D g
    let W : Set G := d.source ∩ U
    have hW : IsOpen W := (isOpen_extChartAt_source g).inter U.isOpen
    have hgW : g ∈ W := ⟨mem_extChartAt_source _, hg⟩
    have hcd (r : U) : c r = d r := rfl
    have hsrc (r : U) (hr : (r : G) ∈ d.source) : r ∈ c.source := by
      rw [extChartAt_source]
      change r ∈ ((chartAt E g).subtypeRestr ⟨p⟩).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      rw [show d.source = (chartAt E g).source from extChartAt_source _ _] at hr
      exact hr
    have hcρ : ContDiffOn ℝ ∞ (ρ ∘ d.symm) d.target :=
      (hρ.contMDiffOn.comp (t := univ) (contMDiffOn_extChartAt_symm g)
        (fun _ _ => mem_univ _)).contDiffOn
    obtain ⟨O, A, hO, hpO, hA, he, _⟩ := hη p x (c p, z) ⟨mem_extChartAt_target p, hz⟩
    let B := d.target
    have hB : IsOpen B := isOpen_extChartAt_target g
    refine ⟨W, d, O ∩ Prod.fst ⁻¹' B, fun v => ρ (d.symm v.1) • A v,
      hW, hgW, (continuousOn_extChartAt g).mono inter_subset_left,
      hO.inter (hB.preimage continuous_fst), ⟨hpO, mem_extChartAt_target g⟩, ?_, ?_⟩
    · exact (hcρ.comp contDiff_fst.contDiffOn
          (fun _ hv => hv.2)).smul (hA.mono inter_subset_left)
    · intro r hr y hy hv
      let s : U := ⟨r, hr.2⟩
      have hs' : s ∈ c.source := hsrc s hr.1
      have h := he (x := (d r, y)) ⟨⟨hcd s ▸ c.map_source hs', hy⟩, hv.1⟩
      change A (d r, y) = coefficients I (η (c.symm (d r))) x y at h
      rw [← hcd s, c.left_inv hs'] at h
      simp only [weightedExtension, d.left_inv hr.1]
      rw [dite_eq_left (show r ∈ U from hr.2)]
      change ρ r • A (d r, y) = ρ r • coefficients I (η s) x y
      exact congrArg (ρ r • ·) h
  · have hgt : g ∈ (tsupport ρ)ᶜ := fun h => hg (hs h)
    refine ⟨(tsupport ρ)ᶜ, fun _ => 0, univ, fun _ => 0, isOpen_compl_iff.mpr isClosed_closure,
      hgt, continuousOn_const, isOpen_univ, mem_univ _, contDiff_const.contDiffOn, ?_⟩
    intro r hr y hy _
    have hzero : ρ r = 0 := notMem_support.1 (fun hn => hr (subset_tsupport _ hn))
    by_cases hrU : r ∈ U <;>
      simp only [weightedExtension, hrU, dite_eq_left, hzero, zero_smul] <;>
      ext v <;> rfl

end LocalPaths


section Averaging

open TopologicalSpace (Opens)
open private smooth_family_of_total_pullback ambient_product_atlas from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.FormAverage
open private d_smul from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M]

local notation "R" => 𝓘(ℝ, ℝ)
local notation "D" => 𝓘(ℝ, E)
local notation "Ω" => Form (M := M) I
local notation "dR" => exteriorDerivative I
local notation "t₀" => (Subtype.mk 0 (left_mem_Icc.mpr zero_le_one) : FormTime)
local notation "t₁" => (Subtype.mk 1 (right_mem_Icc.mpr zero_le_one) : FormTime)

private abbrev cylinderFamily (γ : ℝ × G → G) (g : G) (z : FormTime × M) : M :=
  γ (z.1, g) • z.2

private theorem contraction_partialSmooth
    (hI : HasAmbientSmoothAtlas I M) {f : FormTime × M → M}
    (hf : AmbientSmooth ((T).prod I) I f) {q : ℕ} {α : Ω (q + 1) ℝ}
    (hα : IsSmooth I α) :
    HasPartialSmoothFormFamily I (timeContraction I (pullback ((T).prod I) I f α)) :=
  partialSmooth_timeContraction
    (isSmooth_pullback_ambient (hasAmbientSmoothAtlas_prod hasAmbientSmoothAtlas_time hI) hf hα)

private theorem cylinder_add (hI : HasAmbientSmoothAtlas I M)
    {f : FormTime × M → M} (hf : AmbientSmooth ((T).prod I) I f)
    {q : ℕ} {α β : Ω (q + 1) ℝ} (hα : IsSmooth I α) (hβ : IsSmooth I β) :
    homotopyOperator I I f (α + β) = homotopyOperator I I f α + homotopyOperator I I f β := by
  have he : timeContraction I (pullback ((T).prod I) I f (α + β)) =
      timeContraction I (pullback ((T).prod I) I f α) +
        timeContraction I (pullback ((T).prod I) I f β) := by
    ext t x v
    rfl
  change integralTimeForm I (timeContraction I (pullback ((T).prod I) I f _)) = _
  rw [he]
  exact integralForm_add (μ := formTimeMeasure)
    (contraction_partialSmooth hI hf hα) (contraction_partialSmooth hI hf hβ)

private theorem cylinder_smul {f : FormTime × M → M}
    {q : ℕ} (α : Ω (q + 1) ℝ) (c : ℝ) :
    homotopyOperator I I f (c • α) = c • homotopyOperator I I f α := by
  have he : timeContraction I (pullback ((T).prod I) I f (c • α)) =
      c • timeContraction I (pullback ((T).prod I) I f α) := by
    ext t x v
    rfl
  change integralTimeForm I (timeContraction I (pullback ((T).prod I) I f _)) = _
  rw [he]
  exact integralForm_smul (μ := formTimeMeasure) c _

variable (C : Construction I (actionMaps (M := M) G))

private theorem full_smooth {q : ℕ} (a : C.full.forms q) : IsSmooth I a.val :=
  ((C.full.mem_forms _).mp a.property).1

private def localContribution {q : ℕ} (U : Opens G) (γ : ℝ × G → G) (ρ : G → ℝ)
    (a : Ω (q + 1) ℝ) : G → Ω q ℝ :=
  weightedExtension U ρ (fun g => homotopyOperator I I (cylinderFamily γ g) a)

set_option maxHeartbeats 1200000 in
private theorem localContribution_partialSmooth {U : Opens G} {γ : ℝ × G → G}
    {ρ : G → ℝ} (hρ : ContMDiff D R ∞ ρ) (hs : tsupport ρ ⊆ U)
    (hI : HasAmbientSmoothAtlas I M)
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G)))
    {q : ℕ} {α : Ω (q + 1) ℝ} (hα : IsSmooth I α) :
    HasPartialSmoothFormFamily I (localContribution U γ ρ α) := by
  apply partialSmooth_weightedExtension hρ hs
  have hf := ambient_joint_homotopy hact hγ
  have hp : HasAmbientSmoothAtlas D U := hasAmbientSmoothAtlas_of_boundaryless D
  exact homotopyOperator_smoothFamily (M := M) (N := M) (P := U) (q := q) (V := ℝ)
    (I := I) (J := I) («D» := D) (fun z : U × (FormTime × M) => γ (z.2.1, z.1) • z.2.2)
    α hp hI hf hα

private def integratedContribution (μ : Measure G) [IsFiniteMeasure μ]
    (U : Opens G) (γ : ℝ × G → G) (ρ : G → ℝ)
    (hρ : ContMDiff D R ∞ ρ) (hs : tsupport ρ ⊆ U)
    (hI : HasAmbientSmoothAtlas I M)
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G))) (q : ℕ) :
    C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q where
  toFun a := ⟨integralForm I μ (localContribution U γ ρ a.val), (C.full.mem_forms _).mpr
    ⟨isSmooth_integralForm (localContribution_partialSmooth hρ hs hI hact hγ
      (full_smooth C a)), by simp⟩⟩
  map_add' a b := by
    classical
    apply Subtype.ext
    change integralForm I μ (localContribution U γ ρ (a.val + b.val)) =
      integralForm I μ (localContribution U γ ρ a.val) +
        integralForm I μ (localContribution U γ ρ b.val)
    have he : localContribution U γ ρ (a.val + b.val) =
        localContribution U γ ρ a.val + localContribution U γ ρ b.val := by
      funext g
      by_cases hg : g ∈ U
      · simp [localContribution, weightedExtension, hg, Pi.add_apply,
          cylinder_add hI (ambient_local_homotopy hact hγ ⟨g, hg⟩)
            (full_smooth C a) (full_smooth C b), smul_add]
      · simp [localContribution, weightedExtension, hg]
    rw [he]
    exact integralForm_add
      (localContribution_partialSmooth hρ hs hI hact hγ (full_smooth C a))
      (localContribution_partialSmooth hρ hs hI hact hγ (full_smooth C b))
  map_smul' c a := by
    classical
    apply Subtype.ext
    change integralForm I μ (localContribution U γ ρ (c • a.val)) =
      c • integralForm I μ (localContribution U γ ρ a.val)
    have he : localContribution U γ ρ (c • a.val) = c • localContribution U γ ρ a.val := by
      funext g
      by_cases hg : g ∈ U
      · simp [localContribution, weightedExtension, hg, cylinder_smul, Pi.smul_apply,
          smul_comm (ρ g) c]
      · simp [localContribution, weightedExtension, hg]
    rw [he]
    exact integralForm_smul c _

private theorem contribution_formula {U : Opens G} {γ : ℝ × G → G} {ρ : G → ℝ}
    (hs : tsupport ρ ⊆ U)
    (hI : HasAmbientSmoothAtlas I M)
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G)))
    (h₀ : ∀ g ∈ U, γ (0, g) = 1) (h₁ : ∀ g ∈ U, γ (1, g) = g)
    {q : ℕ} {α : Ω (q + 1) ℝ} (hα : IsSmooth I α) (g : G) :
    dR (localContribution U γ ρ α g) +
      localContribution U γ ρ (dR α) g =
        ρ g • (pullback I I (fun x : M => g • x) α - α) := by
  classical
  by_cases hg : g ∈ U
  · have h := (homotopyFormula (I := I) (J := I) (cylinderFamily γ g) α hI
      (ambient_local_homotopy hact hγ ⟨g, hg⟩) hα).2
    have e₀ : (fun x : M => cylinderFamily γ g (t₀, x)) = id := by
      funext x
      change γ (0, g) • x = x
      rw [h₀ g hg, one_smul]
    have e₁ : (fun x : M => cylinderFamily γ g (t₁, x)) = (fun x : M => g • x) := by
      funext x
      exact congrArg (· • x) (h₁ g hg)
    rw [e₀, e₁] at h
    have hid : Specs.GeoEleven.Forms.pullbackValue I I id α = α := pullback_id α
    rw [hid] at h
    simp only [localContribution, weightedExtension, dite_eq_left hg, d_smul, ← smul_add]
    exact congrArg (ρ g • ·) h
  · have hz : ρ g = 0 := notMem_support.1 fun hn => hg (hs (subset_tsupport _ hn))
    simp only [localContribution, weightedExtension, dite_eq_right hg, hz, zero_smul, add_zero]
    simpa using (d_smul (I := I) 0 (0 : Ω q ℝ))

private theorem contribution_formula_zero {U : Opens G} {γ : ℝ × G → G} {ρ : G → ℝ}
    (hs : tsupport ρ ⊆ U)
    (hI : HasAmbientSmoothAtlas I M)
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    (hγ : ContMDiffOn ((R).prod D) D ∞ γ (univ ×ˢ (U : Set G)))
    (h₀ : ∀ g ∈ U, γ (0, g) = 1) (h₁ : ∀ g ∈ U, γ (1, g) = g)
    {α : Ω 0 ℝ} (hα : IsSmooth I α) (g : G) :
    localContribution U γ ρ (dR α) g =
        ρ g • (pullback I I (fun x : M => g • x) α - α) := by
  classical
  by_cases hg : g ∈ U
  · have h := homotopyFormulaZero (I := I) (J := I) (cylinderFamily γ g) α hI
      (ambient_local_homotopy hact hγ ⟨g, hg⟩) hα
    have e₀ : (fun x : M => cylinderFamily γ g (t₀, x)) = id := by
      funext x
      change γ (0, g) • x = x
      rw [h₀ g hg, one_smul]
    have e₁ : (fun x : M => cylinderFamily γ g (t₁, x)) = (fun x : M => g • x) := by
      funext x
      exact congrArg (· • x) (h₁ g hg)
    rw [e₀, e₁] at h
    have hid : Specs.GeoEleven.Forms.pullbackValue I I id α = α := pullback_id α
    rw [hid] at h
    simp only [localContribution, weightedExtension, dite_eq_left hg]
    exact congrArg (ρ g • ·) h
  · have hz : ρ g = 0 := notMem_support.1 fun hn => hg (hs (subset_tsupport _ hn))
    simp [localContribution, weightedExtension, hg, hz]


private def evaluateForm {q : ℕ} (x : M) (v : Fin q → TangentSpace I x) :
    Ω q ℝ →ₗ[ℝ] ℝ where
  toFun a := a x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem integrable_eval {μ : Measure G} {q : ℕ} {η : G → Ω q ℝ}
    (x : M) (v : Fin q → TangentSpace I x)
    (hη : Integrable (fun g => fiberCoordinates I (η g) x) μ) :
    Integrable (fun g => evaluateForm x v (η g)) μ :=
  (ContinuousAlternatingMap.apply ℝ F ℝ
    (fun i => tangentSpaceCastModel I x (v i))).integrable_comp hη

private theorem integral_partition {n : ℕ} {μ : Measure G} [IsProbabilityMeasure μ]
    (ρ : SmoothPartitionOfUnity (Fin n) D G) {f : Fin n → G → ℝ} {b : G → ℝ}
    {a : ℝ} (hf : ∀ j, Integrable (f j) μ) (hb : Integrable b μ)
    (he : ∀ j g, f j g = ρ j g • (b g - a)) :
    (∑ j, ∫ g, f j g ∂μ) = (∫ g, b g ∂μ) - a := by
  rw [← integral_finsetSum _ (fun j _ => hf j)]
  have hsum (g : G) : (∑ j, f j g) = b g - a := by
    simp only [he, ← Finset.sum_smul]
    have hρ := ρ.sum_eq_one (mem_univ g)
    rw [finsum_eq_sum_of_fintype] at hρ
    rw [hρ, one_smul]
  simp_rw [hsum]
  rw [integral_sub hb (integrable_const a), integral_const]
  simp [Measure.real]

set_option maxHeartbeats 2000000 in
private theorem averaging_homotopy_of_paths
    (hI : HasAmbientSmoothAtlas I M)
    (hact : AmbientSmooth ((D).prod I) I (fun z : G × M => z.1 • z.2))
    {n : ℕ} (U : Fin n → Opens G) (γ : Fin n → ℝ × G → G)
    (ρ : SmoothPartitionOfUnity (Fin n) D G)
    (hs : ∀ j, tsupport (ρ j) ⊆ U j)
    (hγ : ∀ j, ContMDiffOn ((R).prod D) D ∞ (γ j) (univ ×ˢ (U j : Set G)))
    (h₀ : ∀ j g, g ∈ U j → γ j (0, g) = 1)
    (h₁ : ∀ j g, g ∈ U j → γ j (1, g) = g)
    (A : Specs.GeoEleven.FormAverage.ChainProjection (E := E) I C) :
    ∃ K : ∀ q, C.full.forms (q+1) →ₗ[ℝ] C.full.forms q, IsAveragingHomotopy C A K := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup D ∞
  letI : ContMDiffSMul D I ∞ G M :=
    ⟨contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hact)⟩
  let μ := compactHaar G
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (compactHaar G))
  let L (j : Fin n) (q : ℕ) :=
    integratedContribution C μ (U j) (γ j) (ρ j) (ρ j).contMDiff (hs j) hI hact (hγ j) q
  let K (q : ℕ) : C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q := ∑ j, L j q
  let B {q : ℕ} (a : C.full.forms (q + 1)) (j : Fin n) :=
    localContribution (U j) (γ j) (ρ j) a.val
  have hB {q : ℕ} (a : C.full.forms (q + 1)) (j : Fin n) : HasPartialSmoothFormFamily I (B a j) :=
    localContribution_partialSmooth (ρ j).contMDiff (hs j) hI hact (hγ j) (full_smooth C a)
  have hd {q : ℕ} (a : C.full.forms (q + 1)) (j : Fin n) :=
    exteriorDerivative_integralForm (μ := μ) (hB a j)
  have hKB {q : ℕ} (a : C.full.forms (q + 1)) :
      (K q a).val = ∑ j, integralForm I μ (B a j) := by
    change ((C.full.forms q).subtype) ((∑ j, L j q) a) = _
    rw [LinearMap.sum_apply, map_sum]
    rfl
  let η {q : ℕ} (a : C.full.forms q) (g : G) := pullback I I (fun x : M => g • x) a.val
  have hη {q : ℕ} (a : C.full.forms q) : HasPartialSmoothFormFamily I (η a) :=
    smooth_family_of_total_pullback
      (isSmooth_pullback_ambient (ambient_product_atlas hI) hact (full_smooth C a))
  have havg {q : ℕ} (a : C.full.forms q) :
      (C.inclusion.forms q (A.project q a)).val = integralForm I μ (η a) := by
    rw [C.inclusion.forms_eq, A.project_eq]
    rfl
  have evalAvg {q : ℕ} (a : C.full.forms q) (x : M) (v : Fin q → TangentSpace I x) :
      evaluateForm x v ((C.inclusion.forms q (A.project q a)).val - a.val) =
        (∫ g, evaluateForm x v (η a g) ∂μ) - evaluateForm x v a.val := by
    rw [map_sub, havg]
    exact congrArg (fun r => r - evaluateForm x v a.val)
      (integralForm_apply (η a) x v (integrable_formFamily (hη a) x))
  refine ⟨K, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change evaluateForm x v (K 0 (C.full.d 0 a)).val =
      evaluateForm x v ((C.inclusion.forms 0 (A.project 0 a)).val - a.val)
    rw [evalAvg, hKB, map_sum]
    let b := C.full.d 0 a
    have hi (j : Fin n) := integrable_formFamily (μ := μ) (hB b j) x
    have he (j : Fin n) : evaluateForm x v (integralForm I μ (B b j)) =
        ∫ g, evaluateForm x v (B b j g) ∂μ :=
      integralForm_apply (B b j) x v (hi j)
    trans (∑ j, ∫ g, evaluateForm x v (B b j g) ∂μ)
    · exact Finset.sum_congr rfl (fun j _ => he j)
    apply integral_partition ρ (fun j => integrable_eval x v (hi j))
      (integrable_eval x v (integrable_formFamily (hη a) x))
    intro j g
    have e := contribution_formula_zero (hs j) hI hact (hγ j) (h₀ j) (h₁ j) (full_smooth C a) g
    change evaluateForm x v (localContribution (U j) (γ j) (ρ j) b.val g) = _
    rw [show b.val = dR a.val from C.full.d_apply a, e, map_smul, map_sub]
  · intro q a
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change evaluateForm x v ((C.full.d q (K q a)).val + (K (q+1) (C.full.d (q+1) a)).val) =
      evaluateForm x v ((C.inclusion.forms (q+1) (A.project (q+1) a)).val - a.val)
    let b := C.full.d (q+1) a
    have hD : (C.full.d q (K q a)).val =
        ∑ j, integralForm I μ (fun g => dR (B a j g)) := by
      change ((C.full.forms (q+1)).subtype) (C.full.d q ((∑ j, L j q) a)) = _
      rw [LinearMap.sum_apply, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (C.full.d_apply (L j q a)).trans (hd a j).2
    rw [evalAvg, hD, hKB, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    have hi (j : Fin n) := integrable_formFamily (μ := μ) (hB b j) x
    have hiD (j : Fin n) := (hd a j).1 x
    have he (j : Fin n) :
        evaluateForm x v (integralForm I μ (fun g => dR (B a j g))) +
            evaluateForm x v (integralForm I μ (B b j)) =
          ∫ g, evaluateForm x v (dR (B a j g)) + evaluateForm x v (B b j g) ∂μ := by
      rw [show evaluateForm x v (integralForm I μ (fun g => dR (B a j g))) =
          ∫ g, evaluateForm x v (dR (B a j g)) ∂μ from integralForm_apply _ x v (hiD j),
        show evaluateForm x v (integralForm I μ (B b j)) =
          ∫ g, evaluateForm x v (B b j g) ∂μ from integralForm_apply _ x v (hi j)]
      exact (integral_add (integrable_eval x v (hiD j)) (integrable_eval x v (hi j))).symm
    trans (∑ j, ∫ g, evaluateForm x v (dR (B a j g)) + evaluateForm x v (B b j g) ∂μ)
    · exact Finset.sum_congr rfl (fun j _ => he j)
    apply integral_partition ρ (fun j => (integrable_eval x v (hiD j)).add (integrable_eval x v (hi j)))
      (integrable_eval x v (integrable_formFamily (hη a) x))
    intro j g
    have e := contribution_formula (hs j) hI hact (hγ j) (h₀ j) (h₁ j) (full_smooth C a) g
    simp only [Pi.add_apply]
    rw [← map_add]
    change evaluateForm x v (dR (localContribution (U j) (γ j) (ρ j) a.val g) +
      localContribution (U j) (γ j) (ρ j) b.val g) = _
    rw [show b.val = dR a.val from C.full.d_apply a, e, map_smul, map_sub]

end Averaging

theorem exists_averagingHomotopy : exists_averagingHomotopyType := by
  classical
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hI hact C
  letI : IsManifold I ∞ M := hasAmbientSmoothAtlas_isManifold hI
  obtain ⟨A⟩ := FormAverage.exists_chainProjection_ambient hI hact C
  obtain ⟨n, U, center, r, γ, ρ, ε, hr, hε, hε', hc, hs, hγ⟩ :=
    GroupLocalPaths.existsLocalPaths (E := E) (G := G)
  let V (j : Fin n) : TopologicalSpace.Opens G := ⟨U j, (hγ j).1⟩
  obtain ⟨K, hK⟩ := averaging_homotopy_of_paths C hI hact V γ ρ hs
    (fun j => (hγ j).2.2.1)
    (fun j g hg => ((hγ j).2.2.2 g hg).1 0 hε.le)
    (fun j g hg => ((hγ j).2.2.2 g hg).2 1 (sub_le_self _ hε.le)) A
  exact ⟨A, K, hK⟩

theorem exists_averagingHomotopy_boundaryless : exists_averagingHomotopy_boundarylessType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ C
  exact exists_averagingHomotopy (hasAmbientSmoothAtlas_of_boundaryless I)
    (ambient_boundaryless (contMDiff_smul (I := 𝓘(ℝ, E)) (I' := I) (n := ∞))) C

end
end GeoEleven.FormAverageHomotopy
