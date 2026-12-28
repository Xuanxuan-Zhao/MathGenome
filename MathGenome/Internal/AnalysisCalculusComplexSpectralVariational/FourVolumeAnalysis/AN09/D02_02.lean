import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.UnitaryExtension

namespace FourVolumeAnalysis.AN09

theorem existsMinimalUnitaryDilation : Specs.FourVolumeAnalysis.AN09.existsMinimalUnitaryDilation := by
  intro H _ _ _ T hT
  obtain ⟨_, _, j, V, _, _, hV⟩ := defectSpaceDilation T hT
  obtain ⟨i, U, _, _, _, hu⟩ := unitaryExtension T j V hT hV
  exact ⟨ExtensionSpace V, inferInstance, inferInstance, inferInstance, i.comp j, U, hu⟩


variable {H K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma orbitInner (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hu : MinimalUnitaryPowerDilationValue T j U) (m n : ℤ) (h k : H) (hm : n ≤ m) :
    inner ℂ ((U ^ m) (j h)) ((U ^ n) (j k)) =
    inner ℂ ((T ^ (m-n).toNat) h) k := by
  have e : U ^ m = U ^ n * U ^ (m-n).toNat := by
    rw [← zpow_natCast, ← zpow_add, show n + ↑(m-n).toNat = m by omega]
  rw [e, ← hu.1 (m-n).toNat h, ContinuousLinearMap.adjoint_inner_left]
  exact (U ^ n).inner_map_map _ _

omit [CompleteSpace K] [CompleteSpace L] in
private lemma graphNorm (s : Set (K × L))
    (hs : ∀ x ∈ s, ∀ y ∈ s, inner ℂ x.1 y.1 = inner ℂ x.2 y.2)
    (z : K × L) (hz : z ∈ (Submodule.span ℂ s).topologicalClosure) :
    ‖z.1‖ = ‖z.2‖ := by
  suffices closure (↑(Submodule.span ℂ s) : Set (K × L)) ⊆
      {x | ‖x.1‖ = ‖x.2‖} from this hz
  apply closure_minimal _ (isClosed_eq continuous_fst.norm continuous_snd.norm)
  intro x hx
  change x ∈ Submodule.span ℂ s at hx
  have hh : ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ Submodule.span ℂ s,
      inner ℂ a.1 b.1 = inner ℂ a.2 b.2 := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb => exact hs a ha b hb
      | zero => simp
      | add b c _ _ h g => simp [inner_add_right, h, g]
      | smul c b _ h => simp [inner_smul_right, h]
    | zero => simp
    | add a c _ _ h g => simp [inner_add_left, h, g]
    | smul c a _ h => simp [inner_smul_left, h]
  change ‖x.1‖ = ‖x.2‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x.2, hh x hx x hx]

omit [CompleteSpace K] in
private lemma ontoOfSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (p : E →ₗᵢ[ℂ] K) {s : Set K}
    (hd : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (hs : ∀ x ∈ s, ∃ y, p y = x) : Function.Surjective p := by
  have h : (⊤ : Submodule ℂ K) ≤ p.range := by
    rw [← hd]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hs)
      p.isometry.isClosedEmbedding.isClosed_range
  exact fun x => h (show x ∈ (⊤ : Submodule ℂ K) from trivial)

private lemma matchOrbits (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (i : H →ₗᵢ[ℂ] L) (V : L ≃ₗᵢ[ℂ] L)
    (hu : MinimalUnitaryPowerDilationValue T j U)
    (hv : MinimalUnitaryPowerDilationValue T i V) :
    ∃ Q : K ≃ₗᵢ[ℂ] L, ∀ (n : ℤ) h, Q ((U ^ n) (j h)) = (V ^ n) (i h) := by
  let s : Set (K × L) := {z | ∃ (n : ℤ) (h : H), ((U ^ n) (j h), (V ^ n) (i h)) = z}
  have hs : ∀ x ∈ s, ∀ y ∈ s, inner ℂ x.1 y.1 = inner ℂ x.2 y.2 := by
    rintro _ ⟨m,h,rfl⟩ _ ⟨n,k,rfl⟩
    dsimp only
    rcases le_total n m with hn | hm
    · rw [orbitInner T j U hu m n h k hn, orbitInner T i V hv m n h k hn]
    · rw [← inner_conj_symm, orbitInner T j U hu n m k h hm,
          ← inner_conj_symm ((V ^ m) (i h)), orbitInner T i V hv n m k h hm]
  let G := (Submodule.span ℂ s).topologicalClosure
  let : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p : G →ₗᵢ[ℂ] K := {
    toLinearMap := (LinearMap.fst ℂ K L).comp G.subtype
    norm_map' := by
      intro z
      change ‖z.val.1‖ = ‖z.val‖
      rw [Prod.norm_def, graphNorm s hs z z.property, max_self] }
  let q : G →ₗᵢ[ℂ] L := {
    toLinearMap := (LinearMap.snd ℂ K L).comp G.subtype
    norm_map' := by
      intro z
      change ‖z.val.2‖ = ‖z.val‖
      rw [Prod.norm_def, graphNorm s hs z z.property, max_self] }
  let a (n : ℤ) (h : H) : G := ⟨((U ^ n) (j h), (V ^ n) (i h)),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (show _ ∈ s from ⟨n,h,rfl⟩))⟩
  have hp : Function.Surjective p := by
    apply ontoOfSpan p hu.2
    rintro _ ⟨n,h,rfl⟩
    exact ⟨a n h, rfl⟩
  have hq : Function.Surjective q := by
    apply ontoOfSpan q hv.2
    rintro _ ⟨n,h,rfl⟩
    exact ⟨a n h, rfl⟩
  let P := LinearIsometryEquiv.ofSurjective p hp
  let R := LinearIsometryEquiv.ofSurjective q hq
  refine ⟨P.symm.trans R, fun n h => ?_⟩
  change R (P.symm (P (a n h))) = R (a n h)
  rw [P.symm_apply_apply]

omit [CompleteSpace L] in
private lemma orbitExt (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hu : MinimalUnitaryPowerDilationValue T j U) (A B : K ≃ₗᵢ[ℂ] L)
    (e : ∀ (n : ℤ) h, A ((U ^ n) (j h)) = B ((U ^ n) (j h))) : A = B := by
  have he : A.toLinearIsometry.toContinuousLinearMap = B.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hu.2)
    rintro _ ⟨n,h,rfl⟩
    exact e n h
  ext x
  exact DFunLike.congr_fun he x

omit [CompleteSpace K] in
private lemma orbitStep (U : K ≃ₗᵢ[ℂ] K) (n : ℤ) (x : K) :
    U ((U ^ n) x) = (U ^ (n + 1)) x := by
  rw [add_comm, zpow_add, zpow_one]
  rfl

theorem uniqueMinimalUnitaryDilation : Specs.FourVolumeAnalysis.AN09.uniqueMinimalUnitaryDilation := by
  intro H K L _ _ _ _ _ _ _ _ _ T j U i V hu hv
  obtain ⟨Q, hQ⟩ := matchOrbits T j U i V hu hv
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro h
    simpa using hQ 0 h
  · have e : U.trans Q = Q.trans V := by
      apply orbitExt T j U hu
      intro n h
      change Q (U ((U ^ n) (j h))) = V (Q ((U ^ n) (j h)))
      rw [orbitStep, hQ, hQ, orbitStep]
    exact fun x => DFunLike.congr_fun e x
  · rintro R ⟨fixH, intertwine⟩
    apply orbitExt T j U hu
    intro n h
    rw [hQ]
    induction n using Int.induction_on with
    | zero => simp [fixH]
    | succ n ih => rw [← orbitStep, intertwine, ih, orbitStep]
    | pred n ih =>
      apply V.injective
      rw [← intertwine, orbitStep, orbitStep, sub_add_cancel]
      exact ih

end FourVolumeAnalysis.AN09
