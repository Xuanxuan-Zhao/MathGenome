import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_07
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic Filter
open JointAnalysis.AN07 (productCompact productOpen splitCoords productSpan productApproximation)
open scoped Topology NNReal
namespace JointAnalysis.AN11.LocalKernel
open LocalSpec LocalKernelSpec
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] {ι : Type}

omit [UniformSpace E] [IsUniformAddGroup E] in
private lemma triangle (q : Seminorm ℂ E) (u : ι → E) (s : Finset ι) :
    q (∑ i ∈ s, u i) ≤ ∑ i ∈ s, q (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)

section
variable [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]

omit [T2Space E] in
lemma absoluteSummable (u : ι → E)
    (h : ∀ q : Seminorm ℂ E, Continuous q → Summable fun i => q (u i)) :
    Summable u := by
  apply summable_iff_vanishing.mpr
  intro V hV
  obtain ⟨q,hq,hs⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hV
  obtain ⟨s,h⟩ := (h q hq).vanishing (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  exact ⟨s, fun t ht => hs (q.mem_ball_zero.mpr ((triangle q u t).trans_lt (h t ht)))⟩

lemma sumMap {d : ℕ} {M : Compacts (Space d)} (c : ι → Stage M →ₗ[ℂ] ℂ) (v : ι → E)
    (h : ∀ q : Seminorm ℂ E, Continuous q → ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ,
      Summable (fun i => q (c i φ • v i)) ∧
      (∑' i, q (c i φ • v i)) ≤ C * coordinateSupSeminorm ℂ M m φ) :
    ∃ T : Stage M →L[ℂ] E, (∀ φ, HasSum (fun i => c i φ • v i) (T φ)) ∧
      ∀ q : Seminorm ℂ E, Continuous q → ∀ φ, q (T φ) ≤ ∑' i, q (c i φ • v i) := by
  let s := fun φ i => c i φ • v i
  have hs (φ) : Summable (s φ) := by
    apply absoluteSummable
    intro q hq
    obtain ⟨_,_,_,hh⟩ := h q hq
    exact (hh φ).1
  let A : Stage M →ₗ[ℂ] E := {
    toFun := fun φ => ∑' i, s φ i
    map_add' := by
      intro x y
      simpa only [s, map_add, add_smul] using
        (show (∑' i, s (x+y) i) = ∑' i, (s x i + s y i) by simp [s,add_smul]).trans
          ((hs x).tsum_add (hs y))
    map_smul' := by
      intro r x
      change (∑' i, c i (r • x) • v i) = r • ∑' i, c i x • v i
      simp only [map_smul, smul_eq_mul, mul_smul]
      exact ((hs x).hasSum.const_smul r).tsum_eq }
  have hb (q : Seminorm ℂ E) (hq : Continuous q) (φ) :
      q (A φ) ≤ ∑' i, q (s φ i) := by
    obtain ⟨_,_,_,hh⟩ := h q hq
    exact le_of_tendsto_of_tendsto' (hq.continuousAt.tendsto.comp (hs φ).hasSum)
      (hh φ).1.hasSum (triangle q (s φ))
  refine ⟨⟨A, ?_⟩, fun φ => (hs φ).hasSum, hb⟩
  apply ((PolynormableSpace.withSeminorms ℂ E).continuous_iff_continuous_comp A).mpr
  intro q
  obtain ⟨C,m,hC,hc⟩ := h q.val q.property
  let r : ℝ≥0 := ⟨C,hC⟩
  apply Seminorm.continuous_of_le (q := r • coordinateSupSeminorm ℂ M m)
  · exact ((coordinateStageTopology d ℂ M).continuous_seminorm m).const_smul r
  · exact fun φ => (hb q.val q.property φ).trans (hc φ).2
end

private lemma cancelPowers {x y w A D F G : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxw : x ≤ w) (hyw : y ≤ w) (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (r s m n : ℕ) :
    A / w^(r+s+m+n) * (D * (F * x^r) * (G * y^s)) ≤
      A * (D * F * G) * ((x^m)⁻¹ * (y^n)⁻¹) := by
  have hw := hx.trans_le hxw
  have hh : x^r * y^s * x^m * y^n ≤ w^(r+s+m+n) := by
    simp only [pow_add]
    gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  apply le_of_eq
  field_simp

variable {a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
    {H K : Compacts (Space a)} {J L : Compacts (Space b)}

set_option maxHeartbeats 800000 in
lemma estimate [ContinuousSMul ℂ E] [T2Space E]
    (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E)
    (h₁ : ∀ g, Continuous (fun f => B f g)) (h₂ : ∀ f, Continuous (B f))
    (hH : (H : Set (Space a)) ⊆ X) (hJ : (J : Set (Space b)) ⊆ Y)
    {f : Lattice a → Stage H} {g : Lattice b → Stage J}
    {u : Lattice a → Stage K →ₗ[ℂ] ℂ} {v : Lattice b → Stage L →ₗ[ℂ] ℂ}
    (hf : Factor f u) (hg : Factor g v)
    (c : Lattice a × Lattice b → Stage (productCompact K L) →ₗ[ℂ] ℂ)
    (hc : ∀ N : ℤ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ p,
      ‖c p φ‖ ≤ C * coordinateSupSeminorm ℂ (productCompact K L) m φ /
        (1 + frequencyNorm p.1 + frequencyNorm p.2)^N)
    (q : Seminorm ℂ E) (hq : Continuous q) :
    let s := fun φ (p : Lattice a × Lattice b) => q (c p φ •
      B (stageInclusion ℂ hH (f p.1)) (stageInclusion ℂ hJ (g p.2)))
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ, Summable (s φ) ∧
      (∑' p, s φ p) ≤ C * coordinateSupSeminorm ℂ (productCompact K L) m φ := by
  intro s
  obtain ⟨i,j,D,hD,hb⟩ := D04_02.fixedSupports B h₁ h₂ hH hJ q hq
  obtain ⟨F,r,hF,hf'⟩ := hf.1 _ ((coordinateStageTopology a ℂ H).continuous_seminorm i)
  obtain ⟨G,t,hG,hg'⟩ := hg.1 _ ((coordinateStageTopology b ℂ J).continuous_seminorm j)
  obtain ⟨A,m,hA,ha⟩ := hc (↑(r+t+(a+1)+(b+1) : ℕ))
  let w := fun p : Lattice a × Lattice b =>
    ((1 + frequencyNorm p.1)^(a+1))⁻¹ * ((1 + frequencyNorm p.2)^(b+1))⁻¹
  have hw : Summable w := summable_mul_of_summable_norm
    (lattice_weight_inv_pow_summable a (a+1) (by omega)).norm
    (lattice_weight_inv_pow_summable b (b+1) (by omega)).norm
  have hw' : 0 ≤ ∑' p, w p := tsum_nonneg fun p => by
    have := frequencyNorm_nonneg p.1
    have := frequencyNorm_nonneg p.2
    unfold w
    positivity
  refine ⟨A * (D * F * G) * (∑' p, w p),m,by positivity,fun φ => ?_⟩
  let P := coordinateSupSeminorm ℂ (productCompact K L) m φ
  have hp : 0 ≤ P := apply_nonneg _ _
  have hdom (p) : s φ p ≤ A * P * (D * F * G) * w p := by
    have h1 := frequencyNorm_nonneg p.1
    have h2 := frequencyNorm_nonneg p.2
    have h := ha φ p
    rw [zpow_natCast] at h
    unfold s
    rw [map_smul_eq_mul]
    refine le_trans ?_ (cancelPowers (x := 1 + frequencyNorm p.1)
      (y := 1 + frequencyNorm p.2) (w := 1 + frequencyNorm p.1 + frequencyNorm p.2)
      (by positivity) (by positivity) (by linarith) (by linarith)
      (mul_nonneg hA hp) hD.le hF hG r t (a+1) (b+1))
    refine mul_le_mul h ((hb _ _).trans ?_) (apply_nonneg _ _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf' _) hD.le) (hg' _)
      (apply_nonneg _ _) (by positivity)
  have hw2 := hw.mul_left (A * P * (D * F * G))
  have hs := hw2.of_nonneg_of_le (fun _ => apply_nonneg _ _) hdom
  refine ⟨hs, (hs.tsum_le_tsum hdom hw2).trans ?_⟩
  rw [tsum_mul_left]
  unfold P
  exact le_of_eq (by ring)

set_option maxHeartbeats 700000 in
theorem existence : LocalKernelSpec.existence := by
  intro a b X Y E _ _ _ _ _ _ _ B h₁ h₂ Q R K L hK hL hQ hR
  obtain ⟨H,J,f,g,u,v,c,t,_,hH,_,hJ,hf,hg,ht,hc,hr,he⟩ :=
    localDecomposition Q R K L hK hL
  let I := stageInclusion ℂ (hH.trans hQ)
  let W := stageInclusion ℂ (hJ.trans hR)
  let z := fun p : Lattice a × Lattice b => B (I (f p.1)) (W (g p.2))
  have hb := estimate B h₁ h₂ (hH.trans hQ) (hJ.trans hR) hf hg c hr
  obtain ⟨T,hs,hle⟩ := sumMap c z hb
  refine ⟨T,H,J,hH,hJ,f,g,c,t,?_,ht,fun φ => ⟨(he φ).1, hs φ⟩,?_⟩
  · intro x y φ hφ
    obtain ⟨x',hx,hxs⟩ := hf.2 x
    obtain ⟨y',hy,hys⟩ := hg.2 y
    have ex : I x' = stageInclusion ℂ (hK.trans hQ) x := TestFunction.ext hx
    have ey : W y' = stageInclusion ℂ (hL.trans hR) y := TestFunction.ext hy
    rw [← ex, ← ey]
    let A : TestSpace ℂ X →L[ℂ] E := ⟨B.flip (W y'), h₁ _⟩
    have hrow (k : Lattice a) :
        HasSum (fun l => c (k,l) φ • z (k,l)) (A (I (u k x • f k))) := by
      let D : TestSpace ℂ Y →L[ℂ] E := ⟨B (I (u k x • f k)), h₂ _⟩
      have h := (hys.mapL W).mapL D
      change HasSum (fun l => B (I (u k x • f k)) (W (v l y • g l)))
        (B (I (u k x • f k)) (W y')) at h
      change HasSum _ (B (I (u k x • f k)) (W y'))
      simpa only [hc x y φ hφ, z, map_smul, LinearMap.smul_apply, ← mul_smul, mul_comm] using h
    exact ((hs φ).prod_fiberwise hrow).unique ((hxs.mapL I).mapL A)
  · intro q hq
    obtain ⟨C,m,hC,h⟩ := hb q hq
    exact ⟨C,m,hC,fun φ => ⟨(h φ).1,hle q hq φ,(h φ).2⟩⟩

def onSupport {d : ℕ} {U : Opens (Space d)} {M : Compacts (Space d)}
    (h : (U : Set (Space d)) ⊆ M) : TestSpace ℂ U →ₗ[ℂ] Stage M where
  toFun x := .of_support_subset x.contDiff
    ((subset_tsupport x).trans (x.tsupport_subset.trans h))
  map_add' _ _ := ContDiffMapSupportedIn.ext fun _ => rfl
  map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ => rfl

lemma onSupport_limit {d : ℕ} {U : Opens (Space d)} {M N : Compacts (Space d)}
    (h : (U : Set (Space d)) ⊆ M) (hn : (N : Set (Space d)) ⊆ U)
    {x : Stage N} {s : ℕ → Stage N} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun i => onSupport h (stageInclusion ℂ hn (s i))) atTop
      (𝓝 (onSupport h (stageInclusion ℂ hn x))) := by
  let A : Stage N →L[ℂ] Stage M := ContDiffMapSupportedIn.monoCLM ℂ
  have he (y : Stage N) : onSupport h (stageInclusion ℂ hn y) = A y := by
    apply ContDiffMapSupportedIn.ext
    intro z
    change y z = (ContDiffMapSupportedIn.monoCLM ℂ y : Stage M) z
    rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl, hn.trans h⟩]
  simp only [he]
  exact A.continuous.continuousAt.tendsto.comp hs

theorem overlap : LocalKernelSpec.overlap := by
  intro a b X Y E _ _ _ _ _ B K K' L L' hK hL hK' hL' T T' ht ht' U V hu hu' hv hv' φ ψ he hs
  have h : (productOpen U V : Set (Space (a+b))) ⊆ productCompact K L :=
    fun _ hz => ⟨hu hz.1,hv hz.2⟩
  have h' : (productOpen U V : Set (Space (a+b))) ⊆ productCompact K' L' :=
    fun _ hz => ⟨hu' hz.1,hv' hz.2⟩
  let w : TestSpace ℂ (productOpen U V) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have eq (x : TestSpace ℂ (productOpen U V)) (hx : x ∈ productSpan U V) :
      T (onSupport h x) = T' (onSupport h' x) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,g,hfg⟩ := hy
      rw [ht (onSupport hu f) (onSupport hv g) _ hfg,
        ht' (onSupport hu' f) (onSupport hv' g) _ hfg]
      congr 2
    | zero => simp
    | add x y _ _ ih jh => simp only [map_add, ih, jh]
    | smul r x _ ih => simp only [map_smul, ih]
  obtain ⟨N,hn,x,s,hx,hm,hts⟩ := productApproximation a b U V w
  have hl := T.continuous.continuousAt.tendsto.comp (onSupport_limit h hn hts)
  have hr := T'.continuous.continuousAt.tendsto.comp (onSupport_limit h' hn hts)
  have e := tendsto_nhds_unique_of_eventuallyEq hl hr
    (Eventually.of_forall fun n => eq _ (hm n))
  rw [hx, show onSupport h w = φ from ContDiffMapSupportedIn.ext fun _ => rfl,
    show onSupport h' w = ψ from ContDiffMapSupportedIn.ext he] at e
  exact e

end JointAnalysis.AN11.LocalKernel
