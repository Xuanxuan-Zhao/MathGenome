import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace Set
open scoped Topology Manifold FourierTransform

variable {d : ℕ} {Ω : Opens (Space d)}

theorem cutoffDecay : Expected.cutoffDecay := by
  intro d w h Γ Δ ho hr hc hcl hs a
  rw [show Expected.localizedFourierValue w a = _ from
    funext fun ξ => (cutoffConvolution w h a ξ).2]
  exact coneDecay w h Γ Δ ho hr hc hcl hs a

private def rays (L : Set (Space d)) : Set (Space d) :=
  {ξ | ∃ v ∈ L, ∃ t : ℝ, 0 < t ∧ ξ = t • v}

private theorem slice {L : Set (Space d)} (h : L ⊆ Metric.sphere 0 1) :
    rays L ∩ Metric.sphere 0 1 = L := by
  ext ξ
  constructor
  · rintro ⟨⟨v,hv,t,ht,rfl⟩,hx⟩
    have hy := h hv
    rw [Metric.mem_sphere, dist_zero_right] at hy hx
    rw [norm_smul, Real.norm_of_nonneg ht.le, hy, mul_one] at hx
    rwa [hx, one_smul]
  · exact fun hx => ⟨⟨ξ,hx,1,one_pos,(one_smul ℝ ξ).symm⟩,h hx⟩

private theorem piece (u : DistributionSpace ℂ Ω) (χ a : TestSpace ℂ Ω)
    (ha : ∀ x ∈ tsupport a, χ x = 1) {Γ L : Set (Space d)}
    (ho : IsOpenCone Γ) (hr : RapidDecayOn (localizedFourier u χ) Γ)
    (hl : IsClosed L) (hs : L ⊆ Metric.sphere 0 1) (hi : L ⊆ Γ) :
    RapidDecayOn (localizedFourier u a) (rays L) := by
  obtain ⟨h,he⟩ := localizedFourier_spec u χ
  rw [he] at hr
  let b : WholeTests d ℂ := ⟨a, a.contDiff, a.hasCompactSupport, subset_univ _⟩
  have eq : localizedFourier u a = Expected.localizedFourierValue (localize u χ) b := by
    funext ξ
    unfold localizedFourier Expected.localizedFourierValue
    dsimp only
    unfold localize
    rw [(localize_spec u χ).2]
    congr 1
    ext x
    let z := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
    change z.val x * a x = z.val x * a x * χ x
    by_cases hx : x ∈ tsupport a
    · rw [ha x hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  rw [eq]
  apply cutoffDecay (localize u χ) h Γ (rays L) ho hr _ _ _ b
  · rintro _ ⟨v,hv,t,ht,rfl⟩ r hr'
    exact ⟨v,hv,r*t,mul_pos hr' ht,smul_smul r t v⟩
  · rwa [slice hs]
  · rwa [slice hs]

private theorem sumDecay {ι : Type} [Fintype ι] (f : ι → Space d → ℂ)
    (S : Set (Space d)) (hf : ∀ i, RapidDecayOn (f i) S) :
    RapidDecayOn (fun ξ => ∑ i, f i ξ) S := by
  intro N
  choose C hC using fun i => hf i N
  refine ⟨∑ i, C i, fun ξ hx => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i ξ hx)

private theorem partitionDecay {ι : Type} [Fintype ι]
    (u : DistributionSpace ℂ Ω) (a : TestSpace ℂ Ω)
    (V : ι → Set (Space d)) (hv : ∀ i, IsOpen (V i))
    (hc : tsupport a ⊆ ⋃ i, V i) (S : Set (Space d))
    (hp : ∀ i (b : TestSpace ℂ Ω), tsupport b ⊆ V i → RapidDecayOn (localizedFourier u b) S) :
    RapidDecayOn (localizedFourier u a) S := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Space d)) (isClosed_tsupport a) V hv hc
  let c : ι → SmoothCoefficient ℂ Ω := fun i =>
    ⟨fun x => (ρ i x : ℂ),
      (Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff).contDiffOn⟩
  let b := fun i => coefficientTestProduct (c i) a
  have hb (i : ι) : tsupport (b i) ⊆ V i := by
    change tsupport (fun x => (ρ i x : ℂ) * a x) ⊆ V i
    exact tsupport_mul_subset_left.trans
      ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ i)).trans (hρ i))
  have he (e : SmoothCoefficient ℂ Ω) :
      coefficientTestProduct e a = ∑ i, coefficientTestProduct e (b i) := by
    ext x
    change e.val x * a x =
      (FunLike.coeAddMonoidHom (TestSpace ℂ Ω) (Space d) ℂ
        (∑ i, coefficientTestProduct e (b i))) x
    rw [map_sum, Finset.sum_apply]
    change _ = ∑ i, e.val x * ((ρ i x : ℂ) * a x)
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport a
    · have hsum : ∑ i, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      have hh : ∑ i, (ρ i x : ℂ) = 1 := by exact_mod_cast hsum
      rw [hh, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have eq : localizedFourier u a = fun ξ => ∑ i, localizedFourier u (b i) ξ := by
    funext ξ
    unfold localizedFourier Expected.localizedFourierValue
    dsimp only
    rw [he, map_sum]
  rw [eq]
  exact sumDecay (fun i => localizedFourier u (b i)) S (fun i => hp i _ (hb i))

private theorem nearDirection (u : DistributionSpace ℂ Ω)
    (K L : Set (Space d)) (hk : IsCompact K) (hu : K ⊆ Ω)
    (hl : IsClosed L) (hs : L ⊆ Metric.sphere 0 1)
    (hd : Disjoint (K ×ˢ L) (wavefrontSet u))
    (a : TestSpace ℂ Ω) (ha : tsupport a ⊆ K) (v : Space d) (hv : v ∈ L) :
    ∃ T ∈ 𝓝[L] v, RapidDecayOn (localizedFourier u a) (rays T) := by
  classical
  have hn : v ≠ 0 := by
    have h := hs hv
    rintro rfl
    simp at h
  have hw (x : K) : ∃ χ : TestSpace ℂ Ω, (∀ᶠ y in 𝓝 x.val, χ y = 1) ∧
      ∃ Γ : Set (Space d), IsOpenCone Γ ∧ v ∈ Γ ∧ RapidDecayOn (localizedFourier u χ) Γ := by
    by_contra h
    exact ((Set.disjoint_left.mp hd) (a := (x.val,v))) ⟨x.property,hv⟩ ⟨hu x.property,hn,h⟩
  choose χ hχ Γ ho hΓ hr using hw
  let V (x : K) := interior {y | χ x y = 1}
  have hc : K ⊆ ⋃ x, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hχ ⟨x,hx⟩)⟩
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover V (fun _ => isOpen_interior) hc
  have hc' : tsupport a ⊆ ⋃ i : s, V i.val := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs' (ha hx))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  have hg : (⋂ i : s, Γ i.val) ∈ 𝓝 v :=
    (isOpen_iInter_of_finite (fun i : s => (ho i.val).1)).mem_nhds
      (mem_iInter.mpr fun i => hΓ i.val)
  obtain ⟨B,hb,hbc,hbg⟩ := exists_mem_nhds_isClosed_subset hg
  refine ⟨B ∩ L, by rw [inter_comm]; exact inter_mem_nhdsWithin L hb, ?_⟩
  apply partitionDecay u a (fun i : s => V i.val) (fun _ => isOpen_interior) hc'
  intro i b h
  exact piece u (χ i.val) b (fun _ hx => (show V i.val ⊆ {y | χ i.val y = 1} from interior_subset) (h hx)) (ho i.val) (hr i.val)
    (hbc.inter hl) (inter_subset_right.trans hs)
    (inter_subset_left.trans (hbg.trans (iInter_subset _ i)))

theorem wavefrontCutoffDecay : Expected.wavefrontCutoffDecay := by
  intro d Ω u K L hk hu hl hs hd a ha
  have hc := (isCompact_sphere (0 : Space d) 1).of_isClosed_subset hl hs
  apply hc.induction_on (p := fun T => RapidDecayOn (localizedFourier u a) (rays T))
  · intro N
    exact ⟨0, by rintro ξ ⟨v,hv,_⟩; exact False.elim hv⟩
  · intro S T h hT N
    obtain ⟨C,hC⟩ := hT N
    exact ⟨C, by rintro ξ ⟨v,hv,ht⟩; exact hC ξ ⟨v,h hv,ht⟩⟩
  · intro S T hS hT N
    obtain ⟨C,hC⟩ := hS N
    obtain ⟨D,hD⟩ := hT N
    refine ⟨max C D, ?_⟩
    rintro ξ ⟨v,hv,ht⟩
    rcases hv with hv | hv
    · exact (hC ξ ⟨v,hv,ht⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hD ξ ⟨v,hv,ht⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact nearDirection u K L hk hu hl hs hd a ha

end JointAnalysis.AN11
