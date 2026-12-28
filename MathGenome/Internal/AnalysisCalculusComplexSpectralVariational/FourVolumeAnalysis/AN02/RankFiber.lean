import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.RankFiber
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_03

open Set Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank
open D04.ConstantRank

namespace FourVolumeAnalysis.AN02
variable {n m d : ℕ}

private theorem zeroBlock {k : ℕ} (hn : k ≤ n) (hm : k ≤ m) :
    ∃ (J : E (n-k) →L[ℝ] E n) (P : E n →L[ℝ] E (n-k)),
      Function.LeftInverse P J ∧ Set.range J = {u | normalProjection n m k u = 0} := by
  let S := coordinateSplit n k hn
  let T := coordinateSplit m k hm
  let J := S.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E k) (E (n-k)))
  let P := (ContinuousLinearMap.snd ℝ (E k) (E (n-k))).comp S.toContinuousLinearMap
  refine ⟨J, P, ?_, ?_⟩
  · intro v
    change (S (S.symm (0, v))).2 = v
    rw [S.apply_symm_apply]
  ext u
  change (∃ v, S.symm (0, v) = u) ↔ normalProjection n m k u = 0
  rw [← coordinateSplit_projection n m k hn hm]
  change _ ↔ T.symm ((S u).1, 0) = 0
  constructor
  · rintro ⟨v, rfl⟩
    rw [S.apply_symm_apply]
    exact map_zero T.symm
  · intro h
    have e := T.symm.injective (h.trans (map_zero T.symm).symm)
    refine ⟨(S u).2, ?_⟩
    have he : (S u).1 = 0 := congrArg Prod.fst e
    rw [← he, Prod.mk.eta, S.symm_apply_apply]

private theorem tangentMap {a : E n} {G : E n → E m} {θ : E d → E n} {π : E n → E d}
    (hθ : DifferentiableAt ℝ θ 0) (hπ : DifferentiableAt ℝ π a)
    (hG : DifferentiableAt ℝ G a) (ha : θ 0 = a)
    (hi : π ∘ θ =ᶠ[𝓝 0] id) (hc : G ∘ θ =ᶠ[𝓝 0] fun _ => G a)
    (hd : d = n - Module.finrank ℝ (LinearMap.range (fderiv ℝ G a).toLinearMap)) :
    Function.Injective (fderiv ℝ θ 0) ∧
    LinearMap.range (fderiv ℝ θ 0).toLinearMap = LinearMap.ker (fderiv ℝ G a).toLinearMap := by
  subst a
  have hi' := (hπ.hasFDerivAt.comp 0 hθ.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : E d)).congr_of_eventuallyEq hi)
  have hinj : Function.Injective (fderiv ℝ θ 0) := by
    intro x y h
    have he := congrArg (fderiv ℝ π (θ 0)) h
    change ((fderiv ℝ π (θ 0)).comp (fderiv ℝ θ 0)) x =
      ((fderiv ℝ π (θ 0)).comp (fderiv ℝ θ 0)) y at he
    rw [hi'] at he
    exact he
  refine ⟨hinj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · have hz := (hG.hasFDerivAt.comp 0 hθ.hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (G (θ 0)) (0 : E d)).congr_of_eventuallyEq hc)
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hz v
  · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ θ 0).toLinearMap) hinj,
      finrank_euclideanSpace_fin]
    refine hd.trans ?_
    have h := (fderiv ℝ G (θ 0)).toLinearMap.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at h
    omega

private theorem velocities {a : E n} {G : E n → E m} {θ : E d → E n} {U : Set (E n)}
    (hθ : ContDiffAt ℝ 2 θ 0) (hG : DifferentiableAt ℝ G a) (ha : θ 0 = a)
    (hc : ∀ᶠ w in 𝓝 (0 : E d), θ w ∈ U ∧ G (θ w) = G a)
    (hr : LinearMap.range (fderiv ℝ θ 0).toLinearMap = LinearMap.ker (fderiv ℝ G a).toLinearMap)
    (v : E n) : fderiv ℝ G a v = 0 ↔
      ∃ γ : ℝ → E n, γ 0 = a ∧ ContDiffAt ℝ 1 γ 0 ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ G (γ t) = G a := by
  constructor
  · intro hv
    have hm : v ∈ LinearMap.range (fderiv ℝ θ 0).toLinearMap := by
      rw [hr]
      exact hv
    obtain ⟨w, rfl⟩ := hm
    let l : ℝ → E d := fun t => t • w
    have hl : l 0 = 0 := zero_smul ℝ w
    have hdl : HasDerivAt l w 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
    have ht : ContDiffAt ℝ 1 θ (l 0) := by rw [hl]; exact hθ.of_le (by decide)
    refine ⟨θ ∘ l, (congrArg θ hl).trans ha, ht.comp 0
      (contDiffAt_id.smul contDiffAt_const), ?_, ?_⟩
    · have h := (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hdl
      rw [hl] at h
      exact h
    · exact (show Tendsto l (𝓝 0) (𝓝 0) by
        simpa only [hl] using hdl.continuousAt.tendsto).eventually hc
  · rintro ⟨γ, h0, _, hd, hf⟩
    have hg : DifferentiableAt ℝ G (γ 0) := h0.symm ▸ hG
    have h := hg.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [h0] at h
    exact h.unique ((hasDerivAt_const 0 (G a)).congr_of_eventuallyEq
      (hf.mono fun _ ht => ht.2))

theorem rankFiber : Specs.FourVolumeAnalysis.AN02.rankFiber := by
  intro n m U G a c k hU hG ha hac hk
  subst c
  obtain ⟨hb, Φ, Ψ, haΦ, hsub, h0, haΨ, hΨ0, hΦ, hΦi, _, _, hmap, hnf⟩ :=
    constant_rank_finite 2 U G a k (by decide) hU hG ha hk
  obtain ⟨J, P, hPJ, hJ⟩ := zeroBlock (le_min_iff.mp hb).1 (le_min_iff.mp hb).2
  have level (x) (hx : x ∈ Φ.source) : G x = G a ↔ Φ x ∈ Set.range J := by
    rw [hJ, mem_ofPred_eq, ← hnf _ (Φ.map_source hx), Φ.left_inv hx, ← hΨ0]
    exact ⟨congrArg Ψ, fun h => Ψ.injOn (hmap hx) haΨ h⟩
  let V := J ⁻¹' Φ.target
  let θ := Φ.symm ∘ J
  let π := P ∘ Φ
  have ho : IsOpen V := Φ.open_target.preimage J.continuous
  have hz : (0 : E (n-k)) ∈ V := by
    change J 0 ∈ Φ.target
    rw [map_zero, ← h0]
    exact Φ.map_source haΦ
  have hθ0 : θ 0 = a := by
    change Φ.symm (J 0) = a
    rw [map_zero, ← h0, Φ.left_inv haΦ]
  have hθ : ContDiffOn ℝ 2 θ V :=
    hΦi.comp J.contDiff.contDiffOn (fun _ h => h)
  have hπ : ContDiffOn ℝ 2 π Φ.source :=
    P.contDiff.comp_contDiffOn hΦ
  have hθm : MapsTo θ V (Φ.source ∩ G ⁻¹' {G a}) := by
    intro w hw
    have hs : θ w ∈ Φ.source := Φ.map_target hw
    exact ⟨hs, (level _ hs).mpr ⟨w, (Φ.right_inv hw).symm⟩⟩
  have hright : RightInvOn θ π V := by
    intro w hw
    change P (Φ (Φ.symm (J w))) = w
    rw [Φ.right_inv hw, hPJ w]
  have hfix (x) (hx : x ∈ Φ.source ∩ G ⁻¹' {G a}) : J (π x) = Φ x := by
    obtain ⟨w, hw⟩ := (level _ hx.1).mp hx.2
    change J (P (Φ x)) = Φ x
    rw [← hw, hPJ w]
  have hπm : MapsTo π (Φ.source ∩ G ⁻¹' {G a}) V := by
    intro x hx
    change J (π x) ∈ Φ.target
    rw [hfix x hx]
    exact Φ.map_source hx.1
  have hleft : LeftInvOn θ π (Φ.source ∩ G ⁻¹' {G a}) := by
    intro x hx
    change Φ.symm (J (π x)) = x
    rw [hfix x hx, Φ.left_inv hx.1]
  have hθa := hθ.contDiffAt (ho.mem_nhds hz)
  have hGa := (hG.contDiffAt (hU.mem_nhds ha)).differentiableAt (by decide)
  have ev : ∀ᶠ w in 𝓝 (0 : E (n-k)), w ∈ V := ho.mem_nhds hz
  have hc : ∀ᶠ w in 𝓝 (0 : E (n-k)), θ w ∈ U ∧ G (θ w) = G a :=
    ev.mono fun _ hw => ⟨hsub (hθm hw).1, (hθm hw).2⟩
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ G a).toLinearMap) = k :=
    hk.self_of_nhds
  obtain ⟨hinj, hr⟩ := tangentMap (hθa.differentiableAt (by decide))
    ((hπ.contDiffAt (Φ.open_source.mem_nhds haΦ)).differentiableAt (by decide))
    hGa hθ0 (ev.mono fun _ hw => hright hw) (hc.mono fun _ h => h.2)
    (congrArg (n - ·) hrank.symm)
  refine ⟨hb, Φ, J, V, θ, π, haΦ, hsub, h0, hΦ, hΦi, hPJ.injective, hJ, level,
    rfl, ho, hz, rfl, hθ0, hθ, hπ, hθm, hπm, ⟨hleft, hright⟩, hinj, hr,
    velocities hθa hGa hθ0 hc hr, ?_⟩
  intro he
  apply Set.Subset.antisymm
  · intro x hx
    have hzero : π x = 0 := by
      apply PiLp.ext
      intro j
      have := j.isLt
      omega
    exact (hleft hx).symm.trans ((congrArg θ hzero).trans hθ0)
  · exact singleton_subset_iff.mpr ⟨haΦ, rfl⟩

end FourVolumeAnalysis.AN02
