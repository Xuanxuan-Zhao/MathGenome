import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProjectedFlow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C06_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfStepPropagation

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfStepPropagation
open TopologicalSpace Set Filter Topology
namespace JointExpansions.AN19.Propagation
open RealPrincipal.Geometry ProjectedFlow C04_01

theorem elliptic_conditional :
    Expected.elliptic := by
  intro n U m P hP A hA u s z c hz hc hn
  have he := (Conic.kernelPrincipal ProperCalculus.uniqueSymbol (z := z) hc hz.2).mpr hn
  exact ((OperatorAction.wavefront hP).2 A hA s u |>.2.2 z he).1.symm.not

variable {n : ℕ} {U : Opens (E n)} {q : Phase n → ℝ} {a b : ℝ}

private lemma bothDirections {S O R : Set (Phase n)}
    (reach : ∀ d : ℝ, d = 1 ∨ d = -1 → ∀ a b : ℝ, a ≤ b →
        ∀ γ, Trajectory U q d γ (Icc a b) → γ a ∈ O →
        (∀ t ∈ Icc a b, γ t ∈ S ∧ NonradialAt q (γ t)) →
        MapsTo γ (Icc a b) R)
    {γ : ℝ → Phase n} (h : Trajectory U q 1 γ (Icc a b))
    (hs : ∀ t ∈ Icc a b, γ t ∈ S ∧ NonradialAt q (γ t))
    {t : ℝ} (ht : t ∈ Icc a b) (ho : γ t ∈ O) : MapsTo γ (Icc a b) R := by
  intro x hx
  rcases le_total t x with he|he
  · have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
    apply reach 1 (.inl rfl) t b ht.2 γ _ ho (fun y hy => hs y (sub hy)) (show x ∈ Icc t b from ⟨he,hx.2⟩)
    intro y hy
    obtain ⟨hu,hn,hd⟩ := h y (sub hy)
    exact ⟨hu,hn,hd.mono sub⟩
  · have sub : MapsTo (fun r : ℝ => -r) (Icc (-t) (-a)) (Icc a b) := by
      rintro y ⟨h₁,h₂⟩
      exact ⟨by dsimp; linarith, by dsimp; linarith [ht.2]⟩
    have rev : Trajectory U q (-1) (γ ∘ fun r => -r) (Icc (-t) (-a)) := by
      intro y hy
      obtain ⟨hu,hn,hd⟩ := h _ (sub hy)
      refine ⟨hu,hn,?_⟩
      simpa only [Function.comp_apply, one_smul] using
        hd.scomp y (hasDerivAt_id' y).neg.hasDerivWithinAt sub
    simpa using reach (-1) (.inr rfl) (-t) (-a) (neg_le_neg ht.1) _ rev
      (by simpa using ho) (fun y hy => hs _ (sub hy))
      (show -x ∈ Icc (-t) (-a) from ⟨neg_le_neg he, neg_le_neg hx.1⟩)

private lemma transfer (step : HalfStepPropagation.Expected.propagate)
    {m : ℝ} {p : Phase n → ℝ} (hp : RealHomogeneousOn (puncturedChart U) m p)
    {γ : ℝ → Phase n} (h : BicharacteristicSegment U p γ a b)
    (hn : ∀ t ∈ Icc a b, NonradialAt p (γ t))
    {S O : Set (Phase n)} (hS : ConicPhaseOpen U S) (hO : ConicPhaseOpen U O)
    (hs : MapsTo γ (Icc a b) S) (ho : ∃ t ∈ Icc a b, γ t ∈ O)
    {Q : Kernel U} (hQ : IsProperPsi 1 Q) (hq : HasPrincipal 1 Q (reduced m p))
    {B} (hB : LocalMapping.DualAction Q B) (u : DistributionSpace U) :
    ∃ R, ConicPhaseOpen U R ∧ MapsTo γ (Icc a b) R ∧
      ∀ s, microlocallySobolevOn s (B u) S → microlocallySobolevOn s u O →
        microlocallySobolevOn s u R := by
  obtain ⟨hr,_,hfield⟩ := ProjectedFlow.rescaling hp
  obtain ⟨R,hR,_,reach,reg⟩ := step hr S O hS hO
  refine ⟨R,hR,?_,fun s => reg Q hQ hq B hB s u⟩
  obtain ⟨c,e,σ,⟨_,_,_,_,him,_⟩,_,traj⟩ := (ProjectedFlow.curves hp (γ := γ) (a := a) (b := b)).1 h
  have mem {t} (ht : t ∈ Icc c e) : σ t ∈ Icc a b :=
    him ▸ (mem_image_of_mem σ ht : σ t ∈ σ '' Icc c e)
  have good (t) (ht : t ∈ Icc a b) :
      cosphereProjection (γ t) ∈ S ∧ NonradialAt (reduced m p) (cosphereProjection (γ t)) := by
    have hc := h.2.2 ht
    have pos := inv_pos.mpr (norm_pos_iff.mpr hc.1.2)
    refine ⟨hS.2.2 _ (hs ht) _ pos, ?_⟩
    have desc := (ProjectedFlow.descent hr).2
    apply (desc (cosphereProjection (γ t)) ⟨hc.1.1,smul_ne_zero pos.ne' hc.1.2⟩).1.mp
    unfold cosphereProjection
    rw [(desc _ hc.1).2 _ pos]
    exact (desc _ hc.1).1.mpr ((hfield _ hc).2.2.mpr (hn t ht))
  obtain ⟨t,ht,hot⟩ := ho
  obtain ⟨y,hy,rfl⟩ := (show t ∈ σ '' Icc c e by rw [him]; exact ht)
  have all := bothDirections reach traj (fun r hr' => good _ (mem hr')) hy
    (hO.2.2 _ hot _ (inv_pos.mpr (norm_pos_iff.mpr (h.2.2 (mem hy)).1.2)))
  intro x hx
  obtain ⟨r,hr',rfl⟩ := (show x ∈ σ '' Icc c e by rw [him]; exact hx)
  have pos := norm_pos_iff.mpr (h.2.2 (mem hr')).1.2
  simpa [cosphereProjection,smul_smul,pos.ne'] using hR.2.2 _ (all hr') _ pos

open MeasureTheory DetectorConstruction
open scoped Manifold ContDiff

private lemma localOfEmpty
    {s : ℝ} {v : DistributionSpace U} (h : ∀ z, z ∉ sobolevWavefrontSet s v) :
    memLocalSobolev s v := by
  classical
  intro χ
  have loc (x : tsupport χ) : ∃ W : Set (E n), IsOpen W ∧ x.val ∈ W ∧
      ∀ ψ : TestSpace U, tsupport ψ ⊆ W →
        MemLp (sobolevWeight s (localizedFourier v ψ)) 2 (euclideanVolume n) := by
    have hx := χ.tsupport_subset x.property
    have good : x.val ∉ Prod.fst '' sobolevWavefrontSet s v :=
      fun ⟨z,hz,_⟩ => h z hz
    rw [Detection.sobolevProjection] at good
    obtain ⟨W,hW,_,hw⟩ := not_not.mp (fun hn => good ⟨hx,hn⟩)
    exact ⟨interior W,isOpen_interior,mem_interior_iff_mem_nhds.mpr hW,
      fun ψ hψ => hw ψ (hψ.trans interior_subset)⟩
  choose W hw hx hh using loc
  obtain ⟨F,hF⟩ := (show IsCompact (tsupport χ) from χ.hasCompactSupport).elim_finite_subcover
    W hw (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E n)
    (isClosed_tsupport χ) (fun i : F => W i.val) (fun i => hw _) (by
      intro x h
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hF h)
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,he⟩)
  let ψ : F → TestSpace U := fun i =>
    ⟨fun x => (f i x : ℂ) * χ x,
      (Complex.ofRealCLM.contDiff.comp (f i).contMDiff.contDiff).mul χ.contDiff,
      χ.hasCompactSupport.mul_left,tsupport_mul_subset_right.trans χ.tsupport_subset⟩
  have hs (i : F) : tsupport (ψ i) ⊆ W i.val := by
    refine Subset.trans (closure_mono ?_) (hf i)
    intro x he
    exact fun e => he (by change (f i x : ℂ) * χ x = 0; simp [show f i x = 0 from e])
  have ht (a : P102.U4.SmoothCoefficient ℂ U) :
      P102.U4.coefficientTestProduct a χ = ∑ i, P102.U4.coefficientTestProduct a (ψ i) := by
    ext x
    have eval (G : F → TestSpace U) : (∑ i, G i) x = ∑ i, G i x := by
      induction (Finset.univ : Finset F) using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => simp [Finset.sum_insert hi,ih]
    rw [eval]
    change a.val x * χ x = ∑ i, a.val x * ((f i x : ℂ) * χ x)
    rw [← Finset.mul_sum,← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hx' : x ∈ tsupport χ
    · have he := f.sum_eq_one hx'
      rw [finsum_eq_sum_of_fintype] at he
      rw [he,Complex.ofReal_one,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx']
  have eq : sobolevWeight s (localizedFourier v χ) =
      ∑ i, sobolevWeight s (localizedFourier v (ψ i)) := by
    funext ξ
    simp only [Finset.sum_apply,sobolevWeight,localizedFourier,
      JointAnalysis.AN11.localizedFourier,JointAnalysis.AN11.Expected.localizedFourierValue]
    rw [ht,map_sum,Finset.smul_sum]
  rw [eq]
  exact memLp_finsetSum' Finset.univ fun i _ => hh i.val _ (hs i)

private lemma regularCone (H : TestSpace U → Set (E n) → Prop) :
    ConicPhaseOpen U {z : Phase n | z ∈ puncturedChart U ∧
      ∃ χ : TestSpace U, (∀ᶠ x in 𝓝 z.1, χ x = 1) ∧
      ∃ Γ, JointAnalysis.AN11.IsOpenCone Γ ∧ z.2 ∈ Γ ∧ H χ Γ} := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun _ h => h.1,?_⟩
  · rintro z ⟨hz,χ,hχ,Γ,hΓ,hξ,h⟩
    apply mem_nhds_prod_iff.mpr
    refine ⟨_,inter_mem (U.isOpen.mem_nhds hz.1) hχ.eventually_nhds,Γ,
      hΓ.1.mem_nhds hξ,?_⟩
    rintro y ⟨⟨hu,hy⟩,hη⟩
    exact ⟨⟨hu,fun e => hΓ.2.1 (e ▸ hη)⟩,χ,hy,Γ,hΓ,hη,h⟩
  · rintro z ⟨hz,χ,hχ,Γ,hΓ,hξ,h⟩ r hr
    exact ⟨⟨hz.1,smul_ne_zero hr.ne' hz.2⟩,χ,hχ,Γ,hΓ,hΓ.2.2 _ hξ _ hr,h⟩

/-- The region R works for every order. Choose a single detector in R and use ellipticity
to transfer smooth regularity of its output back to the input. -/
private lemma allOrders
    {R : Set (Phase n)} (hR : ConicPhaseOpen U R) {u : DistributionSpace U}
    (h : ∀ k : ℕ, microlocallySobolevOn k u R) (z) (hz : z ∈ R) :
    z ∉ smoothWavefrontSet u := by
  have hg : ConicNeighborhood U z R :=
    ⟨⟨hR.1,fun y hy => ⟨(hR.2.1 hy).1,(hR.2.1 hy).2,hR.2.2 y hy⟩⟩,hz⟩
  obtain ⟨K,hK,A,hA,_⟩ := DetectorConstruction.sobolev 0 u z R hg (by simpa using h 0 z hz)
  obtain ⟨hp,hcomp,he⟩ := Detection.facts hK
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := hK
  have hall : ∀ k : ℕ, memLocalSobolev k (A u) := by
    intro k
    apply localOfEmpty
    intro y hy
    have inc := ((OperatorAction.wavefront hp).2 A hA k u).1
    rw [sub_zero] at inc
    have hw := inc hy
    exact hw.1.2.2 (h k y (hm hw.2))
  exact (Detection.smooth u z (hR.2.1 hz).1 (hR.2.1 hz).2).mpr
    ⟨K,hp,hcomp,he,A,hA,SobolevEmbedding.localSmooth _ hall⟩

private lemma smoothToSob {u : DistributionSpace U} {R : Set (Phase n)}
    (h : microlocallySmoothOn u R) (k : ℕ) : microlocallySobolevOn k u R := by
  intro z hz
  obtain ⟨χ,hχ,Γ,hΓ,hξ,hr⟩ := h z hz
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized u χ
  exact ⟨χ,hχ,Γ,hΓ,hξ,DetectorConstruction.rapid_square hΓ.1.measurableSet hc.continuous hr k⟩

theorem propagation_conditional
    (step : HalfStepPropagation.Expected.propagate) :
    Expected.propagation := by
  intro n U m P p hP hcl hp hpr A hA u γ a b h hn
  obtain ⟨_,Q,_,_,_,_,_,hQ,_,hq,action⟩ := ProjectedFlow.reduction hP hcl hp hpr
  obtain ⟨B,hB,hshift⟩ := action A hA
  have hz (t) (ht : t ∈ Icc a b) := (h.2.2 ht).1
  constructor
  · rintro s hs ⟨t,ht,ho⟩
    let G := fun v : DistributionSpace U =>
      {z : Phase n | z ∈ puncturedChart U ∧ sobolevRegularAt s v z}
    have cone (v) : ConicPhaseOpen U (G v) :=
      regularCone (fun χ Γ => weightedSquareFiniteOn s (localizedFourier v χ) Γ)
    have src : MapsTo γ (Icc a b) (G (B u)) := by
      intro r hr
      exact ⟨hz r hr,(notMem_sobolevWavefrontSet_iff s _ _ (hz r hr).1 (hz r hr).2).mp
        (fun he => hs r hr ((hshift u s).1 he))⟩
    have start : γ t ∈ G u :=
      ⟨hz t ht,(notMem_sobolevWavefrontSet_iff s _ _ (hz t ht).1 (hz t ht).2).mp ho⟩
    obtain ⟨R,_,image,reg⟩ := transfer step hp h hn
      (cone (B u)) (cone u) src ⟨t,ht,start⟩ hQ hq hB u
    intro r hr
    exact (notMem_sobolevWavefrontSet_iff s _ _ (hz r hr).1 (hz r hr).2).mpr
      (reg s (fun _ hy => hy.2) (fun _ hy => hy.2) _ (image hr))
  · rintro hs ⟨t,ht,ho⟩
    let G := fun v : DistributionSpace U =>
      {z : Phase n | z ∈ puncturedChart U ∧ smoothRegularAt v z}
    have cone (v) : ConicPhaseOpen U (G v) :=
      regularCone (fun χ Γ => rapidOn (localizedFourier v χ) Γ)
    have src : MapsTo γ (Icc a b) (G (B u)) := by
      intro r hr
      exact ⟨hz r hr,(notMem_smoothWavefrontSet_iff _ _ (hz r hr).1 (hz r hr).2).mp
        (fun he => hs r hr ((hshift u 0).2 he))⟩
    have start : γ t ∈ G u :=
      ⟨hz t ht,(notMem_smoothWavefrontSet_iff _ _ (hz t ht).1 (hz t ht).2).mp ho⟩
    obtain ⟨R,hR,image,reg⟩ := transfer step hp h hn
      (cone (B u)) (cone u) src ⟨t,ht,start⟩ hQ hq hB u
    have good (v) : microlocallySmoothOn v (G v) := fun _ hy => hy.2
    intro r hr
    exact allOrders hR (u := u) (fun k =>
      reg k (smoothToSob (good _) k) (smoothToSob (good _) k)) _ (image hr)

end JointExpansions.AN19.Propagation

theorem _root_.«JointExpansions».«AN19».«Propagation».«elliptic» : _root_.«JointExpansions».«AN19».«Propagation».«Expected».«elliptic» :=
  @_root_.«JointExpansions».«AN19».«Propagation».«elliptic_conditional»
theorem _root_.«JointExpansions».«AN19».«Propagation».«propagation» : _root_.«JointExpansions».«AN19».«Propagation».«Expected».«propagation» :=
  @_root_.«JointExpansions».«AN19».«Propagation».«propagation_conditional» (@_root_.«JointExpansions».«AN19».«HalfStepPropagation».«propagate»)
