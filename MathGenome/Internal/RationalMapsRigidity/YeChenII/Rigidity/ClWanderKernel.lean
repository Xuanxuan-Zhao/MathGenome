import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWanderKernel
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open ClWanderKernelSpec
open DiskSpec (S unitDisk sphereFinite planeArea)
open CoefficientSpec (SphereVectorField sphereVectorIn sphereCoefficientIn
  planeVectorPull planeBeltramiPull)
open QcSpec (HasWeakDbar HasSphereVectorDbar sourceCoordinateDomain)
open QcweakSpec (ConformalPlaneCoordinate)
open GermSpec (chosenChart chart density derivativeNorm coordinateMap)
open ClSectionSpec (sectionValueIn)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet fatouSet fatouComponent iterateFamily)

open private chart_continuous density_pos transition_metric derivative_norm_chosen coordinate_deriv_comp
  holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private coordinate_open coordinate_target tangentChange_self from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
open private iterate_holomorphic mem_fatouSet_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private weakDbar_congr weakDbar_mono from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain
open private conformal_deriv_ne_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private normalized_affine from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private def vectorNorm (V : SphereVectorField) (p : S) : ℝ :=
  ‖vectorFieldSection V p‖ * density .sphere (chart (chosenChart .sphere p) p)

private theorem vectorNorm_in (V : SphereVectorField) {p : S} {c : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) :
    vectorNorm V p =
      ‖sphereVectorIn c V (sphereCoordinate c p)‖ * density .sphere (sphereCoordinate c p) := by
  have h := vectorFieldSection_in V c (sphereCoordinate c p)
  change sectionValueIn id c (vectorFieldSection V)
    ((sphereCoordinate c).symm (sphereCoordinate c p)) =
      sphereVectorIn c V (sphereCoordinate c p) at h
  rw [(sphereCoordinate c).left_inv hc] at h
  rw [← h]
  unfold vectorNorm sectionValueIn ClSectionSpec.sectionValueIn
  rw [norm_mul, mul_comm ‖ClSectionSpec.tangentChange _ _ _‖, mul_assoc]
  congr 1
  exact (transition_metric (M := .sphere) (Germs.chart_valid .sphere p) hc).symm

private theorem vectorNorm_continuous (V : SphereVectorField)
    (hV : ∀ c, ContinuousOn (sphereVectorIn c V) (sourceCoordinateDomain univ c)) :
    Continuous (vectorNorm V) := by
  rw [continuous_iff_continuousAt]
  intro p
  let c := chosenChart .sphere p
  have hp : p ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere p
  have ht : (sphereCoordinate c).target = univ := eq_univ_of_forall (coordinate_target c)
  have hdom : sourceCoordinateDomain univ c = univ := by
    simp [sourceCoordinateDomain, ht]
  have hcont : Continuous (sphereVectorIn c V) := continuousOn_univ.mp (hdom ▸ hV c)
  have hd : Continuous (density .sphere) := by
    change Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹)
    exact (show Continuous (fun z : ℂ => 1 + ‖z‖ ^ 2) by fun_prop).inv₀
      (fun z => by positivity)
  have hh : ContinuousAt (fun x => ‖sphereVectorIn c V (sphereCoordinate c x)‖ *
      density .sphere (sphereCoordinate c x)) p := by
    have he := chart_continuous (M := .sphere) c hp
    exact ((hcont.continuousAt.comp he).norm).mul (hd.continuousAt.comp he)
  apply hh.congr
  filter_upwards [(coordinate_open c).mem_nhds hp] with x hx
  exact (vectorNorm_in V hx).symm

private theorem vector_iterate {d : ℕ} (f : Rat d) (V : SphereVectorField)
    (h : infinitesimalConjugacy f.val (vectorFieldSection V) = 0) (n : ℕ) (p : S) :
    vectorNorm V (ratIterate f n p) =
      derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f n) p * vectorNorm V p := by
  have hcoord : ∀ n p, vectorFieldSection V (ratIterate f n p) =
      sphereDifferential (ratIterate f n) p * vectorFieldSection V p := by
    intro n
    induction n with
    | zero =>
        intro p
        have hd := tangentChange_self (chosenChart .sphere p) p
        change ClSectionSpec.tangentChange (chosenChart .sphere p) (chosenChart .sphere p) p = 1 at hd
        change vectorFieldSection V p =
          ClSectionSpec.tangentChange (chosenChart .sphere p) (chosenChart .sphere p) p *
            vectorFieldSection V p
        rw [hd, one_mul]
    | succ n ih =>
        intro p
        have he := congrFun h (ratIterate f n p)
        change vectorFieldSection V (f.val (ratIterate f n p)) -
          sphereDifferential f.val (ratIterate f n p) * vectorFieldSection V (ratIterate f n p) = 0 at he
        have hg := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ _).mp
          (iterate_holomorphic f n)
        have hf := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp
          (rat_holomorphic f)
        let a := chosenChart .sphere p
        let b := chosenChart .sphere (ratIterate f n p)
        let c := chosenChart .sphere (f.val (ratIterate f n p))
        have ha := Germs.chart_valid .sphere p
        have hb := Germs.chart_valid .sphere (ratIterate f n p)
        have hc := Germs.chart_valid .sphere (f.val (ratIterate f n p))
        have hcomp := coordinate_deriv_comp (e := c) (hg.2 p trivial).1 ha hb
          ((hg.2 p trivial).2 a b ha hb) ((hf.2 _ trivial).2 b c hb hc)
        change sphereDifferential (f.val ∘ ratIterate f n) p =
          sphereDifferential f.val (ratIterate f n p) * sphereDifferential (ratIterate f n) p at hcomp
        have hi : ratIterate f (n + 1) = f.val ∘ ratIterate f n := Function.iterate_succ' _ _
        rw [hi, hcomp, Function.comp_apply, sub_eq_zero.mp he, ih, mul_assoc]
  unfold vectorNorm
  rw [hcoord n p, norm_mul, derivative_norm_chosen]
  have hd : sphereDifferential (ratIterate f n) p =
      deriv (coordinateMap (chosenChart .sphere p) (chosenChart .sphere (ratIterate f n p))
        (ratIterate f n)) (chart (chosenChart .sphere p) p) := rfl
  rw [← hd]
  field_simp [(density_pos .sphere (chart (chosenChart .sphere p) p)).ne']

theorem kernel_zero_on_julia : kernel_zero_on_julia_type := by
  intro d f V hV h p hp
  by_contra hn
  have hcont := vectorNorm_continuous V hV
  have hpos : 0 < vectorNorm V p :=
    mul_pos (norm_pos_iff.mpr hn) (density_pos .sphere _)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
  let ε := vectorNorm V p / 2
  have hε : 0 < ε := by positivity
  let U : Set S := {x | ε < vectorNorm V x}
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have hpU : p ∈ U := by change vectorNorm V p / 2 < vectorNorm V p; linarith
  have hnU : NormalSpec.NormalOn U (iterateFamily f) := by
    apply (normalOn_iff_locallyBoundedSphericalDerivatives (M := .sphere) hU ?_).2
    · intro K _ hKU
      refine ⟨max B 0 / ε, ?_⟩
      rintro _ ⟨n, rfl⟩ x hx
      have hx' : ε ≤ vectorNorm V x := (hKU hx).le
      have hle := hB (mem_image_of_mem _ (mem_univ (ratIterate f n x)))
      rw [vector_iterate f V h] at hle
      apply (le_div_iff₀ hε).2
      refine (mul_le_mul_of_nonneg_left hx' ?_).trans (hle.trans (le_max_left _ _))
      rw [derivative_norm_chosen]
      exact div_nonneg (mul_nonneg (norm_nonneg _) (density_pos .sphere _).le)
        (density_pos .sphere _).le
    · rintro _ ⟨n, rfl⟩
      exact holomorphic_restrict (iterate_holomorphic f n) hU (subset_univ _)
  exact hp (mem_fatouSet_iff.mpr ⟨U, hpU, hnU⟩)

private theorem boundary_point (g : OpenPartialHomeomorph ℂ ℂ)
    (hb : Bornology.IsBounded g.target) {z : ℂ} (hz : z ∈ g.source) :
    ∃ b ∈ frontier g.target, infDist (g z) (frontier g.target) = dist (g z) b ∧
      infDist (g z) (frontier g.target) = infDist (g z) g.targetᶜ := by
  have hproper : g.target ≠ univ := fun he => NormedSpace.unbounded_univ ℂ ℂ (he ▸ hb)
  obtain ⟨b, hbf, he⟩ := exists_mem_frontier_infDist_compl_eq_dist (g.map_source hz) hproper
  have hsub : frontier g.target ⊆ g.targetᶜ := by
    rw [frontier, g.open_target.interior_eq]
    exact sdiff_subset_compl _ _
  have he' : infDist (g z) (frontier g.target) = infDist (g z) g.targetᶜ :=
    le_antisymm ((infDist_le_dist_of_mem hbf).trans_eq he.symm)
      (infDist_le_infDist_of_subset hsub ⟨b, hbf⟩)
  exact ⟨b, hbf, he'.trans he, he'⟩

private theorem inverse_deriv_norm (g : OpenPartialHomeomorph ℂ ℂ)
    (hg : ConformalPlaneCoordinate g) {z : ℂ} (hz : z ∈ g.source) :
    ‖deriv g.symm (g z)‖ * ‖deriv g z‖ = 1 := by
  have hg' := (hg.1 z hz).differentiableAt (g.open_source.mem_nhds hz)
  have hi := (hg.2 _ (g.map_source hz)).differentiableAt
    (g.open_target.mem_nhds (g.map_source hz))
  have he : (g.symm ∘ g : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    mem_of_superset (g.open_source.mem_nhds hz) fun w hw => g.left_inv hw
  rw [← norm_mul, ← deriv_comp z hi hg', he.deriv_eq, deriv_id, norm_one]

private theorem boundary_distance_upper (g : OpenPartialHomeomorph ℂ ℂ)
    (hg : ConformalPlaneCoordinate g) (hs : g.source = unitDisk)
    {z : ℂ} (hz : z ∈ g.source) {r : ℝ} (hr : 0 < r)
    (hball : ball (g z) r ⊆ g.target) :
    r ≤ (1 - ‖z‖ ^ 2) * ‖deriv g z‖ := by
  let A := fun w : ℂ => g z + (r : ℂ) * w
  have hA (w : ℂ) : HasDerivAt A (r : ℂ) w := by
    simpa [A] using (((hasDerivAt_id w).const_mul (r : ℂ)).const_add (g z))
  have hm : MapsTo A unitDisk g.target := by
    intro w hw
    apply hball
    rw [mem_ball, dist_eq_norm]
    change ‖g z + (r : ℂ) * w - g z‖ < r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hr
  have hd (w : ℂ) (hw : w ∈ unitDisk) :
      HasDerivAt (g.symm ∘ A) (deriv g.symm (A w) * (r : ℂ)) w :=
    (((hg.2 _ (hm hw)).differentiableAt (g.open_target.mem_nhds (hm hw))).hasDerivAt).comp w (hA w)
  have hm' : MapsTo (g.symm ∘ A) unitDisk unitDisk := fun w hw => hs ▸ g.map_target (hm hw)
  have h0 : (0 : ℂ) ∈ unitDisk := by exact mem_ball_self zero_lt_one
  have hi := (diskSchwarzPick (g.symm ∘ A) ⟨isOpen_ball, fun w hw => (hd w hw).differentiableAt⟩
    hm' 0 h0).2
  have hc : (g.symm ∘ A) 0 = z := by simp [A, g.left_inv hz]
  rw [hc, (hd 0 h0).deriv] at hi
  have hA0 : A 0 = g z := by simp [A]
  rw [hA0, SchwarzSpec.diskDensity, SchwarzSpec.diskDensity, norm_zero, zero_pow (by decide),
    sub_zero, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hi
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp (show z ∈ unitDisk by rwa [← hs])
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hh : ‖deriv g.symm (g z)‖ * r ≤ 1 - ‖z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hi
    linarith
  have hm' := mul_le_mul_of_nonneg_right hh (norm_nonneg (deriv g z))
  rwa [mul_right_comm, inverse_deriv_norm g hg hz, one_mul] at hm'

theorem disk_boundary_distance : disk_boundary_distance_type := by
  intro g hg hs hb z hz
  dsimp only
  have hzs : z ∈ g.source := hs.symm ▸ hz
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let τ := 1 - ‖z‖
  let δ := infDist (g z) (frontier g.target)
  have ht : 0 < τ := sub_pos.mpr hz'
  have hsub : ball z τ ⊆ unitDisk := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    rw [mem_ball, dist_eq_norm] at hw
    have hw' := norm_add_le (w - z) z
    rw [sub_add_cancel] at hw'
    dsimp [τ] at hw
    linarith
  have hu : DiskSpec.UnivalentOn DiskSpec.unitDisk g := by
    rw [← hs]
    exact ⟨⟨g.open_source, fun w hw => (hg.1 w hw).differentiableAt
      (g.open_source.mem_nhds hw)⟩, g.injOn⟩
  obtain ⟨b, hbf, he, he'⟩ := boundary_point g hb hzs
  have hlow : τ * ‖deriv g z‖ / 4 ≤ δ := by
    by_contra! hl
    have hb' : b ∈ ball (g z) (τ * ‖deriv g z‖ / 4) := by
      rw [mem_ball, dist_comm, ← he]
      exact hl
    have hin := quarter g z τ ht
      ⟨⟨isOpen_ball, fun w hw => hu.1.2 w (hsub hw)⟩, hu.2.mono hsub⟩ hb'
    obtain ⟨w, hw, rfl⟩ := hin
    apply hbf.2
    rw [g.open_target.interior_eq]
    exact g.map_source (by rw [hs]; exact hsub hw)
  have hdp : 0 < δ :=
    lt_of_lt_of_le (by positivity [norm_pos_iff.mpr (conformal_deriv_ne_zero hg hzs)]) hlow
  have hup := boundary_distance_upper g hg hs hzs hdp
    (show ball (g z) δ ⊆ g.target by
      change infDist (g z) (frontier g.target) = _ at he'
      simpa only [δ, he'] using (ball_infDist_compl_subset (x := g z) (s := g.target)))
  have hfactor : 1 - ‖z‖ ^ 2 ≤ 2 * τ := by
    dsimp [τ]
    nlinarith [sq_nonneg (1 - ‖z‖)]
  refine ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)), ?_⟩
  have hn := normalized_affine (F := g) (a := 0) zero_lt_one hu
  have hd := (koebeDerivative _ hn.1 z hz).1
  rw [hn.2 z hz] at hd
  simp only [Complex.ofReal_one, one_mul, zero_add, norm_div] at hd
  have h0p := norm_pos_iff.mpr (conformal_deriv_ne_zero (z := 0) hg (by rwa [hs]))
  have hd' := (le_div_iff₀ h0p).mp hd
  have hden : (1 + ‖z‖) ^ 3 ≤ 8 := by
    calc
      (1 + ‖z‖) ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr; linarith
      _ = 8 := by norm_num
  have hsmall : τ / 8 ≤ τ / (1 + ‖z‖) ^ 3 :=
    div_le_div_of_nonneg_left ht.le (by positivity) hden
  have hder := (mul_le_mul_of_nonneg_right hsmall h0p.le).trans hd'
  have hprod := mul_le_mul_of_nonneg_left hder ht.le
  change ‖deriv g 0‖ / 32 * τ ^ 2 ≤ δ
  calc
    ‖deriv g 0‖ / 32 * τ ^ 2 = (τ * (τ / 8 * ‖deriv g 0‖)) / 4 := by ring
    _ ≤ τ * ‖deriv g z‖ / 4 := by linarith only [hprod]
    _ ≤ δ := hlow

private theorem closure_component_mem {X : Type*} [TopologicalSpace X]
    {F : Set X} {x y : X} (hy : y ∈ closure (connectedComponentIn F x)) (hyF : y ∈ F) :
    y ∈ connectedComponentIn F x := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx] at hy ⊢
    have hh : (⟨y, hyF⟩ : F) ∈ closure (connectedComponent (⟨x, hx⟩ : F)) :=
      closure_subtype.mpr hy
    rw [isClosed_connectedComponent.closure_eq] at hh
    exact ⟨⟨y, hyF⟩, hh, rfl⟩
  · rw [connectedComponentIn_eq_empty hx, closure_empty] at hy
    exact hy.elim

private theorem boundary_in_julia {d : ℕ} (f : Rat d) (x : S) {U : Set ℂ}
    (hU : IsOpen U) (hcomp : sphereFinite '' U = fatouComponent f x)
    {b : ℂ} (hb : b ∈ frontier U) :
    sphereFinite b ∈ juliaSet f := by
  intro hF
  have hh := image_closure_subset_closure_image D12Complex.continuous_sphereFinite
    (mem_image_of_mem sphereFinite hb.1)
  rw [hcomp] at hh
  have hm := closure_component_mem hh hF
  change sphereFinite b ∈ fatouComponent f x at hm
  rw [← hcomp] at hm
  obtain ⟨a, ha, he⟩ := hm
  have hab := D12Complex.sphereFinite_injective he
  apply hb.2
  rw [hU.interior_eq, ← hab]
  exact ha

/-- Halving a segment extends a local logarithmic modulus to pairs at a bounded distance. -/
private theorem log_modulus_on_convex_set {K : Set ℂ} (hK : Convex ℝ K)
    (v : ℂ → ℂ) {A ε : ℝ} (hA : 0 ≤ A)
    (hlocal : ∀ x ∈ K, ∀ y ∈ K, 0 < dist x y → dist x y < ε →
      ‖v x - v y‖ ≤ A * dist x y * (1 + |Real.log (dist x y)|)) (n : ℕ) :
    ∀ x ∈ K, ∀ y ∈ K, 0 < dist x y → dist x y < 2 ^ n * ε →
      ‖v x - v y‖ ≤ A * 2 ^ n * dist x y * (1 + |Real.log (dist x y)|) := by
  induction n with
  | zero => simpa using hlocal
  | succ n ih =>
      intro x hx y hy hxy hsmall
      let m := midpoint ℝ x y
      have hm : m ∈ K := hK.midpoint_mem hx hy
      have hxmid : dist x m = dist x y / 2 := by
        rw [dist_comm x m, dist_midpoint_left (𝕜 := ℝ)]
        norm_num [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
      have hmidy : dist m y = dist x y / 2 := by
        rw [dist_midpoint_right (𝕜 := ℝ)]
        norm_num [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
      have hd : 0 < dist x y / 2 := half_pos hxy
      have hdsmall : dist x y / 2 < 2 ^ n * ε := by
        rw [pow_succ] at hsmall
        linarith only [hsmall]
      have h₁ := ih x hx m hm (hxmid ▸ hd) (hxmid ▸ hdsmall)
      have h₂ := ih m hm y hy (hmidy ▸ hd) (hmidy ▸ hdsmall)
      rw [hxmid] at h₁
      rw [hmidy] at h₂
      have hlog : 1 + |Real.log (dist x y / 2)| ≤ 2 * (1 + |Real.log (dist x y)|) := by
        rw [Real.log_div hxy.ne' (by norm_num)]
        have habs : |Real.log (dist x y) - Real.log 2| ≤
            |Real.log (dist x y)| + |Real.log 2| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (Real.log (dist x y)) (-Real.log 2)
        have htwo : |Real.log 2| ≤ 1 := by
          rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          norm_num at h
          exact h
        linarith [abs_nonneg (Real.log (dist x y))]
      calc
        ‖v x - v y‖ ≤ ‖v x - v m‖ + ‖v m - v y‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (v x - v m) (v m - v y)
        _ ≤ A * 2 ^ n * (dist x y / 2) * (1 + |Real.log (dist x y / 2)|) +
            A * 2 ^ n * (dist x y / 2) * (1 + |Real.log (dist x y / 2)|) := add_le_add h₁ h₂
        _ = A * 2 ^ n * dist x y * (1 + |Real.log (dist x y / 2)|) := by ring
        _ ≤ A * 2 ^ n * dist x y * (2 * (1 + |Real.log (dist x y)|)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by rw [pow_succ]; ring

private theorem logarithm_boundary_bound {a δ R τ : ℝ} (ha : 0 < a) (ht : 0 < τ)
    (hlo : a * τ ^ 2 ≤ δ) (hhi : δ ≤ R) :
    1 + |Real.log δ| ≤
      (3 + |Real.log a| + |Real.log R|) * (1 + |Real.log τ|) := by
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hlo
  have hl := Real.log_le_log (show 0 < a * τ ^ 2 by positivity) hlo
  rw [Real.log_mul ha.ne' (pow_ne_zero _ ht.ne'), Real.log_pow] at hl
  norm_num at hl
  have hu := Real.log_le_log hδ hhi
  have hh : |Real.log δ| ≤ |Real.log a| + |Real.log R| + 2 * |Real.log τ| := by
    apply abs_le.mpr
    constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log R),
      neg_abs_le (Real.log τ), abs_nonneg (Real.log a), abs_nonneg (Real.log R),
      abs_nonneg (Real.log τ)]
  nlinarith [mul_nonneg (abs_nonneg (Real.log a)) (abs_nonneg (Real.log τ)),
    mul_nonneg (abs_nonneg (Real.log R)) (abs_nonneg (Real.log τ)),
    abs_nonneg (Real.log a), abs_nonneg (Real.log R), abs_nonneg (Real.log τ)]

theorem kernel_disk_pullback : kernel_disk_pullback_type := by
  intro d f V ν x g ω hV hk hweak hg hs hcomp hb _ hω
  dsimp only
  let M := (eLpNorm ω ∞ (planeArea.restrict unitDisk)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hzero := kernel_zero_on_julia f V hV hk
  have hdom : sourceCoordinateDomain univ .finite = univ := by
    have ht := eq_univ_of_forall (coordinate_target .finite)
    simp [sourceCoordinateDomain, ht]
  have hfin : HasWeakDbar univ V.finite (sphereCoefficientIn .finite ν) := by
    have hh := hweak.2 SphereCoordinate.finite
    change HasWeakDbar (sourceCoordinateDomain univ .finite) V.finite
      (sphereCoefficientIn .finite ν) at hh
    rwa [hdom] at hh
  have hT := conformal_vector_dbar g hg (weakDbar_mono hfin g.open_target (subset_univ _))
  change HasWeakDbar g.source (planeVectorPull g V.finite)
    (planeBeltramiPull g (sphereCoefficientIn .finite ν)) at hT
  rw [hs] at hT
  refine ⟨weakDbar_congr hT EventuallyEq.rfl hω.symm, ?_, ?_⟩
  · have hcont : Continuous V.finite := by
      apply continuousOn_univ.mp
      have hh := hV .finite
      change ContinuousOn V.finite (sourceCoordinateDomain univ .finite) at hh
      rwa [hdom] at hh
    rw [← hs]
    intro z hz
    have hz' := g.open_source.mem_nhds hz
    have hg' := (hg.1 z hz).differentiableAt hz'
    have hd := ((hg.1.analyticOnNhd g.open_source) z hz).deriv.continuousAt
    exact ((hcont.continuousAt.comp hg'.continuousAt).div hd
      (conformal_deriv_ne_zero hg hz)).continuousWithinAt
  intro B ε hB hε hmod
  let R := Metric.diam (closure g.target)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ε) (one_lt_two : (1 : ℝ) < 2)
  have hR : R < 2 ^ n * ε := (div_lt_iff₀ hε).mp hn
  let B' := B * (2 : ℝ) ^ n
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  let a := ‖deriv g 0‖ / 32
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (norm_pos_iff.mpr (conformal_deriv_ne_zero hg (hs.symm ▸
      (mem_ball_self (x := (0 : ℂ)) zero_lt_one)))) (by norm_num)
  let L := 3 + |Real.log a| + |Real.log R|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨2 * B' * L, by positivity, ?_⟩
  intro z hz
  let τ := 1 - ‖z‖
  have ht : 0 < τ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hzs : z ∈ g.source := hs.symm ▸ hz
  have hgt := g.map_source hzs
  let δ := infDist (g z) (frontier g.target)
  obtain ⟨b, hbf, he, he'⟩ := boundary_point g hb hzs
  have hzB : g z ∈ closure g.target := subset_closure hgt
  have hdR : δ ≤ R := he.trans_le (dist_le_diam_of_mem hb.closure hzB hbf.1)
  obtain ⟨_, hup, hlo⟩ := disk_boundary_distance g hg hs hb z hz
  have hδ : 0 < δ := lt_of_lt_of_le (show 0 < a * τ ^ 2 by positivity) hlo
  have hlog : 1 + |Real.log δ| ≤ L * (1 + |Real.log τ|) :=
    logarithm_boundary_bound ha ht hlo hdR
  have hvb : V.finite b = 0 := hzero _ (boundary_in_julia f x g.open_target hcomp hbf)
  -- The whole segment to a nearest boundary point is in the closed inscribed disk.
  have hball : ball (g z) δ ⊆ g.target := by
    simpa only [δ, he'] using (ball_infDist_compl_subset (x := g z) (s := g.target))
  have hclosed : closedBall (g z) δ ⊆ closure g.target := by
    rw [← closure_ball _ hδ.ne']
    exact closure_mono hball
  have hbball : b ∈ closedBall (g z) δ := by
    rw [mem_closedBall, dist_comm, ← he]
  have hvalue := log_modulus_on_convex_set (convex_closedBall (g z) δ) V.finite
    (mul_nonneg hB hM) (fun _ hx _ hy => hmod _ (hclosed hx) _ (hclosed hy)) n
    (g z) (mem_closedBall_self hδ.le) b hbball (he ▸ hδ) (he ▸ hdR.trans_lt hR)
  have hvalue' : ‖V.finite (g z)‖ ≤ B' * M * δ * (1 + |Real.log δ|) := by
    rw [hvb, sub_zero, ← he] at hvalue
    have hfactor : B' * M = B * M * (2 : ℝ) ^ n := by
      dsimp [B']
      ring
    rwa [hfactor]
  have hderiv := norm_pos_iff.mpr (conformal_deriv_ne_zero hg hzs)
  change ‖V.finite (g z) / deriv g z‖ ≤ 2 * B' * L * M * τ * (1 + |Real.log τ|)
  rw [norm_div, div_le_iff₀ hderiv]
  calc
    ‖V.finite (g z)‖ ≤ B' * M * δ * (1 + |Real.log δ|) := hvalue'
    _ ≤ B' * M * (2 * τ * ‖deriv g z‖) * (L * (1 + |Real.log τ|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hup (mul_nonneg hB' hM)) hlog (by positivity)
        (by positivity)
    _ = _ := by ring

end YeChenII
