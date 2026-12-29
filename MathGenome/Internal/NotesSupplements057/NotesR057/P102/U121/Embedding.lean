import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Embedding
import MathGenome.Internal.LinearPDE.P201.Common.SobolevScalars

/-! R057-P1-02-121. Real to complex transport on the Sobolev graph. -/
noncomputable section
open TopologicalSpace MeasureTheory P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal
namespace NotesR057.P102.U121
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma pairing (F : ℂ →L[ℝ] ℝ) (φ : TestSpace ℂ Ω) (v : DomainLp ℝ Ω p) :
    F (lpTestPairing Ω p φ (Complex.ofRealCLM.compLp v)) =
      lpTestPairing Ω p (TestFunction.postcompCLM F φ) v := by
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral]
  let w := Complex.ofRealCLM.compLp v
  have hi : Integrable (fun x => φ x * w x) volume :=
    φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (domainLp_locallyIntegrable Ω p w)
  have hi' : Integrable (fun x => w x * φ x) (volume.restrict (Ω : Set (Space d))) := by
    simpa only [mul_comm] using (hi.restrict (s := (Ω : Set (Space d))))
  rw [← F.integral_comp_comm hi']
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with x hx
  change F (Complex.ofRealCLM.compLp v x * φ x) = v x * F (φ x)
  rw [hx]
  simpa [Complex.real_smul] using F.map_smul (v x) (φ x)

private lemma graph (u : Sobolev ℝ Ω 1 p) :
    WithLp.toLp 1 (fun i => Complex.ofRealCLM.compLp (u.val i)) ∈
      sobolevSubmodule ℂ Ω 1 p := by
  apply (mem_sobolevSubmodule_iff Ω 1 p _).mpr
  intro i φ
  suffices h : ∀ F : ℂ →L[ℝ] ℝ,
      F (lpTestPairing Ω p φ (Complex.ofRealCLM.compLp (u.val i))) =
      F ((-1 : ℂ) ^ i.val.card * lpTestPairing Ω p
        (testPartialWord Ω (i.val.sort (· ≤ ·)) φ)
        (Complex.ofRealCLM.compLp (u.val (zeroSobolevIndex d 1)))) from
    Complex.ext (h Complex.reCLM) (h Complex.imCLM)
  intro F
  have hs (z : ℂ) : F ((-1 : ℂ) ^ i.val.card * z) = (-1 : ℝ) ^ i.val.card * F z := by
    simpa [Complex.real_smul] using F.map_smul ((-1 : ℝ) ^ i.val.card) z
  rw [hs, pairing, pairing, ← P201.SobolevScalars.testPartial_postcomp]
  exact (mem_sobolevSubmodule_iff Ω 1 p _).mp u.property i _

omit [Fact (1 ≤ p)] in
private lemma sizes (v : DomainLp ℝ Ω p) (r : ℝ≥0∞) :
    eLpNorm (Complex.ofRealCLM.compLp v) r (volume.restrict (Ω : Set (Space d))) =
      eLpNorm v r (volume.restrict (Ω : Set (Space d))) := by
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with x hx
  rw [hx]
  exact Complex.norm_real _

/-- Complexification in the sum norm on the full first-order graph. -/
def ofRealSobolev (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Sobolev ℝ Ω 1 p →ₗᵢ[ℝ] Sobolev ℂ Ω 1 p where
  toFun u := ⟨_, graph u⟩
  map_add' u v := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    exact map_add (Complex.ofRealCLM.compLpL p (volume.restrict (Ω : Set (Space d))))
      (u.val i) (v.val i)
  map_smul' c u := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    exact map_smul (Complex.ofRealCLM.compLpL p (volume.restrict (Ω : Set (Space d))))
      c (u.val i)
  norm_map' u := by
    rw [sobolev_norm, sobolev_norm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal (sizes (u.val i) p)

private lemma smooth (u : Sobolev ℝ Ω 1 p) (hu : u ∈ smoothSobolevSubmodule ℝ Ω 1 p) :
    ofRealSobolev Ω p u ∈ smoothSobolevSubmodule ℂ Ω 1 p := by
  obtain ⟨φ, hφ⟩ := hu
  have he : testToDomainLp Ω p φ = sobolevUnderlying u := hφ
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM φ, ?_⟩
  change testToDomainLp Ω p _ = Complex.ofRealCLM.compLp (sobolevUnderlying u)
  rw [← he]
  apply Lp.ext
  filter_upwards [testToDomainLp_ae Ω p (TestFunction.postcompCLM Complex.ofRealCLM φ),
    Complex.ofRealCLM.coeFn_compLp (testToDomainLp Ω p φ), testToDomainLp_ae Ω p φ]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private lemma zeroBoundary (u : SobolevZero ℝ Ω 1 p) :
    ofRealSobolev Ω p u.val ∈ sobolevZeroSubmodule ℂ Ω 1 p := by
  have hm : Set.MapsTo (ofRealSobolev Ω p) (smoothSobolevSubmodule ℝ Ω 1 p : Set _)
      (smoothSobolevSubmodule ℂ Ω 1 p : Set _) := fun v hv => smooth v hv
  exact hm.closure (ofRealSobolev Ω p).continuous u.property

/-- R057-P1-02-121. Restriction to the zero-boundary spaces. -/
def ofRealZero (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevZero ℝ Ω 1 p →ₗᵢ[ℝ] SobolevZero ℂ Ω 1 p where
  toFun u := ⟨_, zeroBoundary u⟩
  map_add' u v := Subtype.ext (map_add (ofRealSobolev Ω p) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (ofRealSobolev Ω p) c u.val)
  norm_map' u := (ofRealSobolev Ω p).norm_map u.val

theorem embedding : EmbeddingStatement := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω
  refine ⟨ofRealZero Ω d, fun u => ?_⟩
  have coord (i : SobolevIndex d 1) : ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
      sobolevDerivative (ofRealZero Ω d u).val i x = (sobolevDerivative u.val i x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp (sobolevDerivative u.val i)
  refine ⟨coord, ?_, sizes (sobolevUnderlying u.val), ?_⟩
  · filter_upwards [ae_all_iff.mpr coord] with x hx
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [weakGradient, PiLp.toLp_apply, firstWeakDerivative, hx, Complex.norm_real]
  · intro α
    apply lintegral_congr_ae
    filter_upwards [coord (zeroSobolevIndex d 1)] with x hx
    simp only [sobolevUnderlying, hx, Complex.norm_real]

end NotesR057.P102.U121
