import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.GraphExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_01

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Sobolev.Extension
open scoped ENNReal NNReal Topology ContDiff
namespace JointAnalysis.AN11
theorem integerHalfSpace : Expected.integerHalfSpace := flatExtension

theorem densityOfExtension (h : Expected.integerExtension) : Expected.ambientDensity := by
  intro n 𝕜 _ Ω hΩ m hm p _ hp u
  obtain ⟨_,_,E,hE⟩ := h 𝕜 Ω hΩ m hm p
  obtain ⟨φ,v,hv,ht,_⟩ := sobolev_wholeSpaceDensity m p hp (E u)
  let R : Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p →L[𝕜] Sobolev 𝕜 Ω m p :=
    sobolevRestrictCLM Ω
  have hr (w) : sobolevUnderlying (R w) =ᵐ[volume.restrict Ω] sobolevUnderlying w :=
    P102.U4.domainLpRestrict_ae Ω _
  have hu : R (E u) = u := by
    apply P102.U4.sobolevUnderlying_injective Ω m p
    exact Lp.ext ((hr _).trans (hE u).1)
  refine ⟨φ, fun j => R (v j), fun j => (hr _).trans ?_, ?_⟩
  · exact ae_restrict_of_ae (by simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord] using! hv j (zeroSobolevIndex _ _))
  · simpa only [hu] using! (R.continuous.tendsto (E u)).comp ht

namespace LocalExtension
variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U V : Opens (Space d)}

def coord (β : SobolevIndex d m) : Sobolev 𝕜 U m p →L[𝕜] DomainLp 𝕜 U p :=
  (PiLp.proj 1 _ β).comp (sobolevSubmodule 𝕜 U m p).subtypeL

theorem lower (u : Sobolev 𝕜 U m p) (β : MultiIndex d) (h : β.card < m) :
    ∃ v : Sobolev 𝕜 U 1 p, sobolevUnderlying v = sobolevDerivative u ⟨β,h.le⟩ ∧
      ∀ j, firstWeakDerivative v j = sobolevDerivative u ⟨j ::ₘ β,by simpa using h⟩ := by
  apply firstOrder_graph
  intro j
  rw [← sobolev_derivative_distribution U m p u ⟨β,h.le⟩,
    ← derivative_add d 𝕜 U, Multiset.singleton_add]
  exact sobolev_derivative_distribution U m p u ⟨j ::ₘ β,by simpa using h⟩

theorem consPartial (j : Fin d) (α : MultiIndex d) (w : DistributionSpace 𝕜 U) :
    distributionPartial (j ::ₘ α) w = distributionPartial α (distributionPartial {j} w) := by
  rw [← Multiset.singleton_add, add_comm, derivative_add]

/-- The derivative of the output of A is represented by a bounded linear map into Lp. -/
def Rep (α : MultiIndex d) (A : Sobolev 𝕜 U m p →L[𝕜] DomainLp 𝕜 V p) : Prop :=
  ∃ B : Sobolev 𝕜 U m p →L[𝕜] DomainLp 𝕜 V p, ∀ u,
    distributionPartial α (regularDistribution V (A u)) = regularDistribution V (B u)

/-- Assemble bounded coordinates into the closed Sobolev graph. -/
theorem liftMap (A : Sobolev 𝕜 U m p →L[𝕜] DomainLp 𝕜 V p)
    (h : ∀ α : SobolevIndex d m, Rep α.val A) :
    ∃ T : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 V m p, ∀ u, sobolevUnderlying (T u) = A u := by
  unfold Rep at h
  choose B hB using h
  have hz (u) : B (zeroSobolevIndex d m) u = A u := by
    apply regularLp_injective V p
    dsimp only
    rw [← hB]
    exact derivative_zero d 𝕜 V _
  let T : Sobolev 𝕜 U m p →L[𝕜] SobolevTuple 𝕜 V m p :=
    (PiLp.continuousLinearEquiv 1 𝕜
      (fun _ : SobolevIndex d m => DomainLp 𝕜 V p)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi B)
  refine ⟨T.codRestrict (sobolevSubmodule 𝕜 V m p) ?_, hz⟩
  intro u
  apply (mem_sobolevSubmodule_iff V m p _).mpr
  intro α
  apply (distributionPartial_eq_regularLp_iff V p α.val
    (B (zeroSobolevIndex d m) u) (B α u)).mp
  rw [hz,hB]

/-- Apply the first-order product rule to a lower derivative and induct on the remaining order. -/
theorem mulRep (α β : MultiIndex d) (h : α.card + β.card ≤ m) (a : WholeTests d 𝕜) :
    Rep α ((domainTestMul U p a).comp
      (coord (m := m) ⟨β,by omega⟩)) := by
  induction α using Multiset.induction_on generalizing β a with
  | empty => exact ⟨_,fun _ => derivative_zero d 𝕜 U _⟩
  | @cons j α ih =>
    rw [Multiset.card_cons] at h
    obtain ⟨B,hB⟩ := ih β (by omega) (testPartialWord ⊤ [j] a)
    obtain ⟨C,hC⟩ := ih (j ::ₘ β) (by rw [Multiset.card_cons]; omega) a
    refine ⟨B+C,fun u => ?_⟩
    obtain ⟨v,hv,hd⟩ := lower u β (by omega)
    have he := domainTestMul_weakDerivative U p a v j
    rw [hv,hd] at he
    rw [consPartial]
    change distributionPartial α (distributionPartial {j} (regularDistribution U
      (domainTestMul U p a (sobolevDerivative u ⟨β,by omega⟩)))) = _
    rw [he]
    apply (distributionPartial_eq_regularLp_iff U p _ _ _).mpr
    intro φ
    have hb := (distributionPartial_eq_regularLp_iff U p _ _ _).mp (hB u) φ
    have hc := (distributionPartial_eq_regularLp_iff U p _ _ _).mp (hC u) φ
    simp only [add_apply, map_add, hb, hc, mul_add]
    rfl

theorem relative (U V : Opens (Space d)) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : WholeTests d 𝕜) (ha : tsupport a ∩ (V : Set _) ⊆ U) :
    ∃ T : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 V m p, ∀ u,
      sobolevUnderlying (T u) =ᵐ[volume.restrict V] fun x => a x * sobolevUnderlying u x := by
  obtain ⟨M,hM⟩ := liftMap ((domainTestMul U p a).comp (coord (zeroSobolevIndex d m)))
    (fun α => mulRep α.val 0 (by simpa using α.property) a)
  have hm (u) : sobolevUnderlying (M u) =ᵐ[volume.restrict U]
      fun x => a x * sobolevUnderlying u x := by
    rw [hM]
    exact domainTestMul_ae U p a _
  have hz (u) : ∀ᵐ x ∂volume.restrict U, x ∉ tsupport a → sobolevUnderlying (M u) x = 0 := by
    filter_upwards [hm u] with x hx hn
    rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]
  let K : Compacts (Space d) := ⟨tsupport a,a.hasCompactSupport⟩
  refine ⟨relativeZeroOperator U V m p M K ha hz, fun u => ?_⟩
  filter_upwards [relativeZeroOperator_underlying_ae U V m p M K ha hz u,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp (hm u)),
    self_mem_ae_restrict V.isOpen.measurableSet] with x hx hu hv
  rw [hx]
  by_cases h : x ∈ (U : Set _)
  · rw [indicator_of_mem h,hu h]
  · rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a from
      fun hx => h (ha ⟨hx,hv⟩)),zero_mul]

/-- For a rigid motion the Jacobian is constant, so the next weak derivative is a finite linear combination of pullbacks. -/
theorem pullRep (hd : 0 < d) (g : BiLipschitzChart U V 1 1)
    (f : Space d →ᴬ[ℝ] Space d) (hf : g.toFun = ⇑f)
    (α β : MultiIndex d) (h : α.card + β.card ≤ m) :
    Rep α ((g.lpPullback 𝕜 p).comp (coord (m := m) ⟨β,by omega⟩)) := by
  classical
  induction α using Multiset.induction_on generalizing β with
  | empty => exact ⟨_,fun _ => derivative_zero d 𝕜 V _⟩
  | @cons j α ih =>
    rw [Multiset.card_cons] at h
    have hβ : β.card < m := by omega
    let b (i : Fin d) : SobolevIndex d m := ⟨i ::ₘ β,by simpa using hβ⟩
    let c (i : Fin d) : 𝕜 := (f.contLinear (coordinateVector d j) i : ℝ)
    have aux (i : Fin d) := ih (i ::ₘ β) (by rw [Multiset.card_cons]; omega)
    unfold Rep at aux
    choose B hB using aux
    refine ⟨∑ i, c i • B i,fun u => ?_⟩
    obtain ⟨v,hv,hdv⟩ := lower u β hβ
    obtain ⟨T,hT,hD,_⟩ := bilipschitz_sobolevPullback d hd 𝕜 U V 1 1 g p
    have h0 : sobolevUnderlying (T v) =
        g.lpPullback 𝕜 p (sobolevDerivative u ⟨β,hβ.le⟩) := by
      rw [← hv]
      exact Lp.ext ((hT v).trans (g.lpPullback_ae 𝕜 p _).symm)
    let w (i : Fin d) := g.lpPullback 𝕜 p (sobolevDerivative u (b i))
    have h1 : firstWeakDerivative (T v) j = ∑ i, c i • w i := by
      apply Lp.ext
      apply (hD v j).trans
      apply EventuallyEq.trans _ (domainLp_sum_ae V p (fun i => c i • w i)).symm
      have hi (i : Fin d) : (fun x => chartDerivative g x (coordinateVector d j) i •
          firstWeakDerivative v i (g.toFun x)) =ᵐ[volume.restrict V] ⇑(c i • w i) := by
        filter_upwards [g.lpPullback_ae 𝕜 p (sobolevDerivative u (b i)),
          Lp.coeFn_smul (c i) (w i)] with x hx hy
        rw [hy,Pi.smul_apply,hdv]
        change _ = c i • g.lpPullback 𝕜 p (sobolevDerivative u (b i)) x
        rw [hx]
        simp only [chartDerivative,hf,ContinuousAffineMap.fderiv,c,RCLike.real_smul_eq_coe_mul,
          smul_eq_mul,Function.comp_apply,b]
      filter_upwards [ae_all_iff.mpr hi] with x hx
      exact Finset.sum_congr rfl (fun i _ => hx i)
    have he := sobolev_derivative_distribution V 1 p (T v) (firstSobolevIndex j)
    change distributionPartial {j} (regularDistribution V (sobolevUnderlying (T v))) =
      regularDistribution V (firstWeakDerivative (T v) j) at he
    rw [h0,h1] at he
    rw [consPartial]
    change distributionPartial α (distributionPartial {j} (regularDistribution V
      (g.lpPullback 𝕜 p (sobolevDerivative u ⟨β,hβ.le⟩)))) = _
    rw [he]
    apply (distributionPartial_eq_regularLp_iff V p _ _ _).mpr
    intro φ
    simp only [sum_apply,smul_apply,map_sum,
      map_smul,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(distributionPartial_eq_regularLp_iff V p _ _ _).mp (hB i u) φ,mul_left_comm]
    rfl

def rigid (U V : Opens (Space d)) (f : Space d ≃ᵃⁱ[ℝ] Space d)
    (h : ∀ x, f x ∈ U ↔ x ∈ V) : BiLipschitzChart U V 1 1 where
  toFun := f
  invFun := f.symm
  mapsTo := fun x hx => (h x).mpr hx
  inv_mapsTo := fun x hx => (h _).mp (by simpa using hx)
  left_inv := fun x _ => f.symm_apply_apply x
  right_inv := fun x _ => f.apply_symm_apply x
  lipschitz := f.lipschitzWith.lipschitzOnWith
  inv_lipschitz := f.symm.lipschitzWith.lipschitzOnWith

theorem pull (hd : 0 < d) (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Space d ≃ᵃⁱ[ℝ] Space d) (h : ∀ x, f x ∈ U ↔ x ∈ V) :
    ∃ T : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 V m p, ∀ u,
      sobolevUnderlying (T u) =ᵐ[volume.restrict V] sobolevUnderlying u ∘ f := by
  let g := rigid U V f h
  obtain ⟨T,hT⟩ := liftMap ((g.lpPullback 𝕜 p).comp (coord (zeroSobolevIndex d m)))
    (fun α => pullRep hd g f.toContinuousAffineEquiv.toContinuousAffineMap rfl
      α.val 0 (by simpa using α.property))
  refine ⟨T,fun u => ?_⟩
  rw [hT]
  exact g.lpPullback_ae 𝕜 p _

variable {n : ℕ}
local notation "X" => Space (n+1)
local notation "W" => (⊤ : Opens X)

/-- At infinity the localized map lands in the compact-support submodule. For finite exponents the graph cutoff acts as the identity on the input. -/
theorem onGraph {G : Opens X} (hG : IsGlobalEpigraph G) (hm : 1 ≤ m)
    {K : Set X} (hK : IsCompact K)
    (A : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 G m p)
    (hA : ∀ u, ∀ᵐ x ∂volume.restrict G, x ∉ K → sobolevUnderlying (A u) x = 0) :
    ∃ T : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 W m p, ∀ u,
      sobolevUnderlying (T u) =ᵐ[volume.restrict G] sobolevUnderlying (A u) := by
  obtain ⟨χ,_,_,hχ,hf,_,_,S,hS,E,hE⟩ := graphExtension 𝕜 G hG m hm K hK
  by_cases hp : p = ⊤
  · subst p
    let B := A.codRestrict S (fun u => (hS _).mpr (hA u))
    exact ⟨E.comp B, fun u => (hE (B u)).1⟩
  obtain ⟨F,hF⟩ := hf p hp
  refine ⟨F.comp A, fun u => (hF (A u)).1.trans ?_⟩
  filter_upwards [hA u] with x hx
  by_cases h : x ∈ K
  · rw [show χ x = 1 from subset_of_mem_nhdsSet hχ h,one_mul]
  · rw [hx h,mul_zero]

theorem rotated {G H : Opens X} (hG : IsGlobalEpigraph G) (hm : 1 ≤ m)
    (f : X ≃ᵃⁱ[ℝ] X) (hf : ∀ x, f x ∈ H ↔ x ∈ G)
    {K : Set X} (hK : IsCompact K)
    (A : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 H m p)
    (hA : ∀ u, ∀ᵐ x ∂volume.restrict H, x ∉ K → sobolevUnderlying (A u) x = 0) :
    ∃ T : Sobolev 𝕜 U m p →L[𝕜] Sobolev 𝕜 W m p, ∀ u,
      sobolevUnderlying (T u) =ᵐ[volume.restrict H] sobolevUnderlying (A u) := by
  obtain ⟨P,hP⟩ := pull (by omega) 𝕜 m p f hf
  have hs (u) : ∀ᵐ x ∂volume.restrict G, x ∉ f.symm '' K →
      sobolevUnderlying (P.comp A u) x = 0 := by
    filter_upwards [hP (A u),(rigid H G f hf).ae_comp (hA u)] with x hx hy hn
    exact hx.trans (hy (fun h => hn ⟨f x,h,f.symm_apply_apply x⟩))
  obtain ⟨T,hT⟩ := onGraph hG hm (hK.image f.symm.continuous) (P.comp A) hs
  obtain ⟨Q,hQ⟩ := pull (U := W) (V := W) (by omega) 𝕜 m p f.symm (fun _ => Iff.rfl)
  have hr (x) : f.symm x ∈ G ↔ x ∈ H := by rw [← hf,f.apply_symm_apply]
  refine ⟨Q.comp T,fun u => ?_⟩
  have hq := hQ (T u)
  simp only [Opens.coe_top,Measure.restrict_univ] at hq
  filter_upwards [ae_restrict_of_ae hq,(rigid G H f.symm hr).ae_comp
    ((hT u).trans (hP (A u)))] with x hx hy
  exact hx.trans (hy.trans (congrArg (⇑(sobolevUnderlying (A u))) (f.apply_symm_apply x)))

open P102.U4.GraphPieces P102.Sobolev.Geometry

def Piece (Ω : Opens X) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : WholeTests (n+1) 𝕜) : Prop :=
  ∃ (K : Compacts X) (T : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 W m p), ∀ u,
    (sobolevUnderlying (T u) =ᵐ[volume.restrict Ω] fun x => a x * sobolevUnderlying u x) ∧
    ∀ᵐ x ∂volume, x ∉ K → sobolevUnderlying (T u) x = 0

theorem interiorPiece (Ω : Opens X) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : WholeTests (n+1) 𝕜) (ha : tsupport a ⊆ Ω) : Piece Ω m p a := by
  obtain ⟨T,hT⟩ := relative Ω W m p a (fun _ h => ha h.1)
  refine ⟨⟨tsupport a,a.hasCompactSupport⟩,T,fun u => ?_⟩
  have ht := hT u
  simp only [Opens.coe_top,Measure.restrict_univ] at ht
  refine ⟨ae_restrict_of_ae ht,?_⟩
  filter_upwards [ht] with x hx hn
  rw [hx,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a from hn),zero_mul]

/-- Restrict the output to the chart with a second cutoff equal to one on the input support. -/
theorem chartPiece {Ω H G : Opens X} (m : ℕ) (hm : 1 ≤ m) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : WholeTests (n+1) 𝕜) (O : Opens X) (ha : tsupport a ⊆ O)
    (side : ∀ x ∈ O, x ∈ H ↔ x ∈ Ω)
    (f : X ≃ᵃⁱ[ℝ] X) (hf : ∀ x, f x ∈ H ↔ x ∈ G) (hG : IsGlobalEpigraph G) :
    Piece Ω m p a := by
  obtain ⟨A,hA⟩ := relative Ω H m p a (fun x hx => (side x (ha hx.1)).mp hx.2)
  have hz (u) : ∀ᵐ x ∂volume.restrict H, x ∉ tsupport a → sobolevUnderlying (A u) x = 0 := by
    filter_upwards [hA u] with x hx hn
    rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]
  obtain ⟨T,hT⟩ := rotated hG hm f hf a.hasCompactSupport A hz
  obtain ⟨b,_,Y,hY,_,hb⟩ := cutoff (n+1) O ⟨tsupport a,a.hasCompactSupport⟩ ha
  let bWhole : WholeTests (n+1) ℝ := ⟨⇑b,b.contDiff,b.hasCompactSupport,subset_univ _⟩
  let c := scalarTest 𝕜 bWhole
  have hc : tsupport c ⊆ O :=
    (tsupport_comp_subset (map_zero (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜)) (⇑b)).trans b.tsupport_subset
  have hc1 (x) (hx : x ∈ tsupport a) : c x = 1 := by
    change (b x : 𝕜) = 1
    rw [hb x (hY hx), RCLike.ofReal_one]
  obtain ⟨M,hM⟩ := relative W W m p c (fun _ _ => trivial)
  refine ⟨⟨tsupport c,c.hasCompactSupport⟩,M.comp T,fun u => ?_⟩
  have ht := hM (T u)
  simp only [Opens.coe_top,Measure.restrict_univ] at ht
  constructor
  · have he := (ae_restrict_iff' H.isOpen.measurableSet).mp ((hT u).trans (hA u))
    filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae he,
      self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx hy hΩ
    change sobolevUnderlying (M (T u)) x = _
    rw [hx]
    by_cases ho : x ∈ O
    · rw [hy ((side x ho).mpr hΩ)]
      by_cases h : x ∈ tsupport a
      · rw [hc1 x h,one_mul]
      · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport c from mt (@hc x) ho),
        image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a from mt (@ha x) ho),zero_mul,zero_mul]
  · filter_upwards [ht] with x hx hn
    exact hx.trans (by rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport c from hn),zero_mul])

theorem boundaryPiece {e : Ambient n ≃ₗᵢ[ℝ] X} {Ω : Opens X} (D : Localization e Ω)
    (i : Fin D.count) (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (hm : 1 ≤ m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Piece Ω m p (localizationScalarTest D 𝕜 i.succ) := by
  let C := D.chart i
  obtain ⟨γ,hγ,heq⟩ := C.graph_lipschitz.extend_real
  let H := globalGraphOpen e C.frame hγ
  let f := ((splitCoordinates n).symm.toAffineIsometryEquiv.trans C.frame).trans
    e.toAffineIsometryEquiv
  let G : Opens X := ⟨f ⁻¹' (H : Set X),H.isOpen.preimage f.continuous⟩
  have hg : IsGlobalEpigraph G := by
    refine ⟨γ,C.constant,hγ,fun x => ?_⟩
    change e (C.frame ((splitCoordinates n).symm x)) ∈ globalGraphOpen e C.frame hγ ↔ _
    rw [mem_globalGraphOpen,LinearIsometryEquiv.symm_apply_apply,AffineIsometryEquiv.symm_apply_apply]
    exact sub_pos
  let O : Opens X := ⟨e '' chartImage C.frame C.graphFunction C.center C.radius C.height,
    e.toHomeomorph.isOpenMap _ (chartImage_open C.frame C.graph_lipschitz)⟩
  apply chartPiece (H := H) m hm p _ O _ _ f (fun _ => Iff.rfl) hg
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := localizationScalarTest_tsupport_subset D 𝕜 i.succ hx
    exact ⟨z,D.boundary_support i hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact globalGraphOpen_side e C hγ heq hz

end LocalExtension
open LocalExtension

/-- AN11-C05-01. Sum the localized extensions over a finite partition, including the interior member. -/
theorem integerExtension : Expected.integerExtension := by
  classical
  intro n 𝕜 _ Ω hΩ m hm p _
  let e := P102.Fractional.geometryCoordinates n
  let D : Localization e Ω := (localization_exists e Ω hΩ).some
  let a := localizationScalarTest D 𝕜
  have hp (i : Fin (D.count+1)) : Piece Ω m p (a i) := by
    refine Fin.cases ?_ (fun j => boundaryPiece D j 𝕜 m hm p) i
    exact interiorPiece Ω m p _ (localizationScalarTest_interior_support D 𝕜)
  unfold Piece at hp
  choose K T hT using hp
  refine ⟨⋃ i, (K i : Set (Space (n+1))),isCompact_iUnion (fun i => (K i).isCompact),
    ∑ i, T i,fun u => ?_⟩
  have he : sobolevUnderlying ((∑ i, T i) u) = ∑ i, sobolevUnderlying (T i u) := by
    change sobolevUnderlyingCLM ⊤ m p ((∑ i, T i) u) = _
    simp only [sum_apply,map_sum]
    rfl
  rw [he]
  have hs := domainLp_sum_ae (⊤ : Opens (Space (n+1))) p (fun i => sobolevUnderlying (T i u))
  simp only [Opens.coe_top,Measure.restrict_univ] at hs
  constructor
  · filter_upwards [ae_restrict_of_ae hs,ae_all_iff.mpr (fun i => (hT i u).1),
      self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx hx' hΩx
    rw [hx]
    change ∑ i, sobolevUnderlying (T i u) x = _
    have hval (i) : sobolevUnderlying (T i u) x =
        (D.cutoff i (e.symm x) : 𝕜) * sobolevUnderlying u x := hx' i
    have hpart := D.partition (e.symm x) (show e (e.symm x) ∈ Ω by simpa using hΩx)
    simp only [hval,← Finset.sum_mul,← RCLike.ofReal_sum,hpart,RCLike.ofReal_one,one_mul]
  · filter_upwards [hs,ae_all_iff.mpr (fun i => (hT i u).2)] with x hx hx' hn
    rw [hx]
    exact Finset.sum_eq_zero (fun i _ => hx' i (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)))

theorem ambientDensity : Expected.ambientDensity := densityOfExtension integerExtension

end JointAnalysis.AN11
