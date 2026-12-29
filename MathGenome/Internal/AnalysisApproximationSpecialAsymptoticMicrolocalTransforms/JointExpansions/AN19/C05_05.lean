import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionEdges
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompositionInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingDecay
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompositionBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompositionEdges
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompositionInterior
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory Module
open scoped ContDiff
namespace JointExpansions.AN19.Composition
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem graph_conditional : Expected.graph := by
  intro x y w D H F G R T hR hT
  subst R T
  refine ⟨?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨u, ⟨hu,hp⟩, hz, he⟩
      change u = G p.2 at he
      subst u
      exact ⟨⟨hz,hu⟩,hp⟩
    · rintro ⟨⟨hz,hu⟩,hp⟩
      exact ⟨G p.2, ⟨hu,hp⟩,hz,rfl⟩
  · rintro p ⟨⟨hz,hu⟩,hp⟩
    exact ⟨G p.2, ⟨⟨hu,hp⟩,hz,rfl⟩,fun _ h => h.2.2⟩
  · intro z _ A B M P
    have eq (u : LinearMap.ker M) : u.val.1 = B u.val.2 := by
      apply sub_eq_zero.mp
      exact LinearMap.mem_ker.mp u.property
    refine ⟨fun u => ⟨(u,0), by simp [M]⟩, ?_, ?_⟩
    · have h : LinearMap.ker P = ⊥ := by
        apply LinearMap.ker_eq_bot'.mpr
        intro u hu
        have hz : u.val.2 = 0 := congrArg Prod.snd hu
        apply Subtype.ext
        exact Prod.ext (by rw [eq, hz, map_zero]; rfl) hz
      rw [h,finrank_bot]
    · ext p
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u.val.2, Prod.ext (congrArg A (eq u).symm) rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨⟨(B v,v), LinearMap.mem_ker.mpr (by simp [M])⟩,rfl⟩

theorem cleanProduct_conditional : Expected.cleanProduct := by
  intro x y w n k U V W P Q L b S e Λ h
  refine ⟨(Matching.geometry L b P.rep.2.1 Q.rep.2.1 h.cone h.legs h.clean).2, ?_⟩
  intro χ ψ hc hw
  constructor
  · apply Matching.amplitude L b (U.isOpen.prod V.isOpen) (V.isOpen.prod W.isOpen)
      h.cone _ _ _ hc hw.1 hw.2.1 hw.2.2
    · intro q hq
      obtain ⟨hp,hr⟩ := h.legs q hq
      exact ⟨(P.rep.1 hp).1, (Q.rep.1 hr).1,
        (P.rep.2.1.1.1.2 _ hp).1, (Q.rep.2.1.1.1.2 _ hr).1⟩
    · simpa [finrank_prod, E] using P.rep.2.2.2.1
    · simpa [finrank_prod, E] using Q.rep.2.2.2.1
  · obtain ⟨K,hK,hS,hψ⟩ := hw.1
    refine ⟨K,hK,hS,fun q hq => hψ q (closure_mono ?_ hq)⟩
    intro p hp
    exact fun hz => hp (by simp [product,hz])

/-- On a nonempty clean phase the full independence required of a
nondegenerate phase is equivalent to zero excess. -/
theorem nondegenerate_iff {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {N e : ℕ} {Ω : Set (Z × E N)}
    {φ : Z × E N → ℝ} {Γ : Set (Cot Z)} (h : IsCleanPhase Ω φ e Γ)
    (hne : Γ.Nonempty) : NondegeneratePhase Ω φ ↔ e = 0 := by
  have formula (q) (hq : q ∈ criticalSet Ω φ) (v : Z × E N) (i : Fin N) :
      phaseThetaDifferential φ q v i = fderiv ℝ (phasePartial φ i) q v := by
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) q :=
      ((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hq.1)).fderiv_right
        (m := ∞) (by simp)).differentiableAt (by simp)
    have hh (j : Fin N) : DifferentiableAt ℝ (phasePartial φ j) q :=
      hd.clm_apply (differentiableAt_const _)
    rw [phaseThetaDifferential,fderiv_pi hh]
    rfl
  constructor
  · intro hd
    obtain ⟨q,hq⟩ := Set.image_nonempty.mp (show (phaseLift φ '' criticalSet Ω φ).Nonempty by
      rw [h.2.2.1]; exact hne)
    let D := phaseThetaDifferential φ q
    have sur : Function.Surjective D := by
      apply LinearMap.dualMap_injective_iff.mp
      apply (injective_iff_map_eq_zero _).2
      intro b hb
      let a := fun i : Fin N => b (Pi.single i 1)
      have expand (t : Fin N → ℝ) : ∑ i, a i * t i = b t := by
        have hb' := congrArg b ((Pi.basisFun ℝ (Fin N)).sum_repr t)
        simpa only [map_sum,map_smul,Pi.basisFun_apply,Pi.basisFun_repr,smul_eq_mul,a,
          mul_comm] using hb'
      have hs : ∑ i, a i • fderiv ℝ (phasePartial φ i) q = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [sum_apply]
        simp only [smul_apply,smul_eq_mul,← formula q hq]
        exact (expand (D v)).trans (DFunLike.congr_fun hb v)
      have hz := Fintype.linearIndependent_iff.mp (hd.2 q hq).1 a hs
      apply LinearMap.ext
      intro t
      rw [← expand t]
      simp [hz]
    have hr : finrank ℝ (LinearMap.range D) = N - e := (h.2.2.2.2 q hq).1
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_fin] at hr
    have := h.2.1
    omega
  · rintro rfl
    refine ⟨h.1,?_⟩
    intro q hq
    refine ⟨?_,(h.2.2.2.1 _ (h.2.2.1 ▸ Set.mem_image_of_mem (phaseLift φ) hq)).1⟩
    have sur : Function.Surjective (phaseThetaDifferential φ q) := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      simpa using (h.2.2.2.2 q hq).1
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    obtain ⟨v,hv⟩ := sur (Pi.single i 1)
    have he := DFunLike.congr_fun ha v
    rw [sum_apply] at he
    simp [← formula q hq,hv,Pi.single_apply] at he
    exact he

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)

def CutLimit (K : RectangleTest U W →L[ℂ] ℂ) : Prop :=
  ∃ χ ψ T R S D A B F G,
    FrequencyCutoff χ ∧ FrequencyCutoff ψ ∧
    FioLimits.Realizes P χ T R S D ∧ FioLimits.Realizes Q ψ A B F G ∧
    ∀ v u, K (productTest v u) = phaseAction P.K (A u) v ∧
      Tendsto (fun r : ℝ × ℝ => FioLimits.pair v (S r.1 (F r.2 u)))
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (K (productTest v u)))

theorem cutoffKernelExists : ∃ K, CutLimit P Q K := by
  obtain ⟨χ,hχ⟩ := existsCut n
  obtain ⟨ψ,hψ⟩ := existsCut k
  obtain ⟨T,R,h⟩ := FioLimits.limits.1 P
  obtain ⟨A,B,h'⟩ := FioLimits.limits.1 Q
  obtain ⟨S,D,hP⟩ := h χ hχ
  obtain ⟨F,G,hQ⟩ := h' ψ hψ
  obtain ⟨K,hK,_⟩ := FioLimits.limits.2 hP hQ
  exact ⟨K,χ,ψ,T,R,S,D,A,B,F,G,hχ,hψ,hP,hQ,hK⟩

theorem composeOfSplit
    (reduce : ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
      (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
      Data P Q L b S e Λ → ∀ K, CutLimit P Q K → Split P Q L b S e Λ K) :
    Expected.compose := by
  intro x y w n k U V W P Q L b S e Λ h
  obtain ⟨K,hK⟩ := cutoffKernelExists P Q
  refine ⟨K,reduce P Q L b S e Λ h K hK,?_⟩
  obtain ⟨χ,ψ,T,R,S',D,A,B,F,G,_,_,_,hQ,hlim⟩ := hK
  exact fun v u => ⟨A u,fun f => hQ.action f u,(hlim v u).1⟩

theorem reducedOrder (d N j e : ℕ) (m : ℝ) :
    Reduction.order (phaseOrder d N m) N j e =
      phaseOrder d j (m + e/2) := by
  unfold Reduction.order phaseOrder
  ring

open private scaleDiff baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma scaleCritical {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ} (h : IsPhase Ω φ)
    (q) (hq : q ∈ criticalSet Ω φ) (s : ℝ) (hs : 0 < s) :
      (q.1,s • q.2) ∈ criticalSet Ω φ ∧
      (phaseLift φ (q.1,s • q.2)).2 = s • (phaseLift φ q).2 := by
    have hm := (h.1.2 q hq.1).2 s hs
    constructor
    · refine ⟨hm, fun j => ?_⟩
      let v : Z × E N := (0,EuclideanSpace.single j 1)
      have eq := scaleDiff h hq.1 hs v
      rw [show (v.1,s • v.2) = s • v by simp [v,Prod.smul_mk], map_smul,
        smul_eq_mul] at eq
      exact (mul_left_cancel₀ hs.ne' eq).trans (hq.2 j)
    · rw [baseEq h hm,baseEq h hq.1]
      apply ContinuousLinearMap.ext
      intro z
      change fderiv ℝ φ (q.1,s • q.2) (z,0) = s * fderiv ℝ φ q (z,0)
      simpa only [smul_zero] using scaleDiff h hq.1 hs (z,0)

lemma continuousLift {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ} (h : IsPhase Ω φ) :
    ContinuousOn (phaseLift φ) Ω := by
  have df : ContinuousOn (fderiv ℝ φ) Ω := by
    intro q hq
    exact (((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).fderiv_right
      (m := ∞) (by simp)).continuousAt).continuousWithinAt
  let B := (ContinuousLinearMap.compL ℝ Z (Z × E N) ℝ).flip
    (ContinuousLinearMap.inl ℝ Z (E N))
  exact (continuousOn_fst.prodMk (B.continuous.comp_continuousOn df)).congr
    fun q hq => Prod.ext rfl (baseEq h hq)

/-- On a fixed stationary fiber the covector norm recovers the radius
from the angular direction. This gives compactness without requiring
the whole open phase cone to have closed critical image. -/
theorem compactFiber {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {N e : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {Γ : Set (Cot Z)} {a : Z × E N → ℂ} (hc : IsCleanPhase Ω φ e Γ)
    (ha : angularLocalization Ω a) (p : Cot Z) (hp : p ∈ Γ) :
    IsCompact (stationaryFiber Ω φ p ∩ tsupport a) := by
  obtain ⟨K,hK,hsub,hdir⟩ := ha
  have h := hc.1
  have df : ContinuousOn (fderiv ℝ φ) Ω := by
    intro q hq
    exact (((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).fderiv_right
      (m := ∞) (by simp)).continuousAt).continuousWithinAt
  have lift := continuousLift h
  let G := fun q j => phasePartial φ j q
  have cg : ContinuousOn G K := by
    apply continuousOn_pi.mpr
    intro j
    exact (df.mono hsub).clm_apply continuousOn_const
  let C := K ∩ G ⁻¹' {0}
  have ck : IsCompact C := hK.of_isClosed_subset
    (cg.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) Set.inter_subset_left
  have cc : C ⊆ criticalSet Ω φ :=
    fun _ hq => ⟨hsub hq.1, fun j => congrFun (show G _ = 0 from hq.2) j⟩
  have nz (q) (hq : q ∈ criticalSet Ω φ) : (phaseLift φ q).2 ≠ 0 :=
    (hc.2.2.2.1 _ (hc.2.2.1 ▸ Set.mem_image_of_mem (phaseLift φ) hq)).1
  let r := fun q => ‖p.2‖ / ‖(phaseLift φ q).2‖
  let F := fun q : Z × E N => (q.1,r q • q.2)
  have cf : ContinuousOn F C := continuousOn_fst.prodMk
    ((continuousOn_const.div (lift.snd.norm.mono (fun _ hu => (cc hu).1))
      (fun _ hu => norm_ne_zero_iff.mpr (nz _ (cc hu)))).smul continuousOn_snd)
  have sub : F '' C ⊆ criticalSet Ω φ := by
    rintro _ ⟨q,hq,rfl⟩
    exact (scaleCritical h q (cc hq) (r q) (div_pos (norm_pos_iff.mpr (hc.2.2.2.1 p hp).1)
      (norm_pos_iff.mpr (nz q (cc hq))))).1
  have cp := ck.image_of_continuousOn cf
  have cl := (lift.mono (fun _ hu => (sub hu).1)).preimage_isClosed_of_isClosed
    cp.isClosed (isClosed_singleton (x := p))
  have eq : stationaryFiber Ω φ p ∩ tsupport a =
      (F '' C ∩ phaseLift φ ⁻¹' {p}) ∩ tsupport a := by
    ext q
    constructor
    · rintro ⟨hq,ha'⟩
      refine ⟨⟨?_,hq.2⟩,ha'⟩
      have hn := norm_pos_iff.mpr (h.1.2 q hq.1.1).1
      obtain ⟨hcrit,he⟩ := scaleCritical h q hq.1 _ (inv_pos.mpr hn)
      refine ⟨_,⟨hdir q ha' (h.1.2 q hq.1.1).1,funext hcrit.2⟩,?_⟩
      have ep : phaseLift φ q = p := hq.2
      have en := norm_pos_iff.mpr (nz q hq.1)
      have er : r (q.1,‖q.2‖⁻¹ • q.2) = ‖q.2‖ := by
        unfold r
        rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,← ep]
        field_simp
      simp [F,er,smul_inv_smul₀ hn.ne']
    · exact fun hq => ⟨⟨sub hq.1.1,hq.1.2⟩,hq.2⟩
  rw [eq]
  exact (cp.of_isClosed_subset cl Set.inter_subset_left).inter_right (isClosed_tsupport _)

theorem localizedProduct {L : Coordinates n k y} {b : E y} {S e Λ}
    (h : Data P Q L b S e Λ) {χ ψ} (hc : SymbolCutoff χ) (hw : Window S ψ) :
    localizedCleanPhase ⊤ S (combined L b P.φ Q.φ) e Λ
      (phaseOrder (x+w) (n+k+y) (P.order + Q.order)) (product P Q L b χ ψ) := by
  obtain ⟨hg,ha⟩ := cleanProduct_conditional P Q L b S e Λ h
  obtain ⟨hs,hl⟩ := ha χ ψ hc hw
  exact ⟨fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩, hg,hs,hl,compactFiber hg hl⟩

def decayPatch : MatchingDecay.Patch x w y n k where
  U := (U : Set _) ×ˢ (V : Set _)
  V := (V : Set _) ×ˢ (W : Set _)
  Ω := P.Ω
  Λ := Q.Ω
  φ := P.φ
  ψ := Q.φ
  uOpen := U.isOpen.prod V.isOpen
  vOpen := V.isOpen.prod W.isOpen
  sub₁ := P.rep.1
  sub₂ := Q.rep.1
  phase₁ := P.rep.2.1
  phase₂ := Q.rep.2.1

/-- The sum of nonmatching shells represents a smooth remainder even
after taking the distributional limit against a rectangle test. -/
theorem nonmatching (χ : MatchingDecay.Point x w y n k → ℂ)
    (hc : ContDiff ℝ ∞ χ)
    (hl : MatchingDecay.localized (decayPatch P Q) (MatchingDecay.region χ))
    (hn : ∀ p ∈ MatchingDecay.region χ, ¬ MatchingDecay.isMatch (decayPatch P Q) p) :
    let f := MatchingDecay.shell (decayPatch P Q) P.a Q.a χ
    ContDiff ℝ ∞ (fun z => ∑' i, f i z) ∧
      ∀ v : RectangleTest U W, HasSum (fun i => ∫ z, f i z * v z)
        (∫ z, (∑' i, f i z) * v z) := by
  intro f
  obtain ⟨hs,_,hj,hr⟩ := MatchingDecay.decay (decayPatch P Q) _ _ P.a Q.a
    P.rep.2.2.2.1.1 Q.rep.2.2.2.1.1 χ hc hl hn
  refine ⟨hr,?_⟩
  intro v
  obtain ⟨B,hB,hb⟩ := hj 0
  have hnorm (i z) : ‖f i z‖ ≤ B i := by
    simpa only [norm_iteratedFDeriv_zero] using hb i z
  apply hasSum_integral_of_dominated_convergence (fun i z => B i * ‖v z‖)
  · exact fun i => ((hs i).continuous.mul v.contDiff.continuous).aestronglyMeasurable
  · intro i
    exact Filter.Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hnorm i z) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun z => hB.mul_right _
  · simp_rw [tsum_mul_right]
    exact (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm.const_mul _
  · exact Filter.Eventually.of_forall fun z =>
      (hB.of_norm_bounded (fun i => hnorm i z)).hasSum.mul_right (v z)

section Leading
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}

def RadialTop (U : Set Z) (m : ℝ) (a a₀ : Z × E N → ℂ) : Prop :=
  ∀ q : Z × E N, q.1 ∈ U → q.2 ≠ 0 →
    Tendsto (fun r : ℝ => (r ^ (-m) : ℝ) • a (Matching.dilate r q)) atTop (𝓝 (a₀ q))

lemma cutoffAlongRay {χ : E N → ℂ} (hc : SymbolCutoff χ) {t : E N} (ht : t ≠ 0) :
    ∀ᶠ r : ℝ in atTop, χ (r • t) = 1 := by
  obtain ⟨R,hR⟩ := hc.2.2
  filter_upwards [eventually_gt_atTop (R/‖t‖),eventually_gt_atTop (0:ℝ)] with r hr hr'
  apply hR
  rw [norm_smul,Real.norm_of_nonneg hr'.le]
  exact (div_lt_iff₀ (norm_pos_iff.mpr ht)).mp hr

lemma radialTopExists {U : Set Z} {m : ℝ} {a : Z × E N → ℂ}
    (ho : IsOpen U) (ha : classicalPhaseAmplitude U m a) :
    ∃ a₀, RadialTop U m a a₀ := by
  obtain ⟨_,χ,A,hχ,hA,hrem⟩ := ha
  refine ⟨A 0,?_⟩
  intro q hq hn
  have hj := symbolJet (hrem 1 (by decide)) ho (isCompact_singleton (x := q))
    (by rintro _ rfl; exact hq) (by rintro _ rfl; exact hn) 0
  rw [Jet] at hj
  obtain ⟨C,hC,hb⟩ := hj.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop (1:ℝ),cutoffAlongRay hχ hn] with r hr he
  have hr' := lt_of_lt_of_le zero_lt_one hr
  have bnd := hb r hr q (Set.mem_singleton q)
  have hom : A 0 (Matching.dilate r q) = (r ^ m : ℝ) • A 0 q := by
    simpa [Matching.dilate] using (hA 0).2 q.1 hq q.2 hn r hr'
  have cut : χ (Matching.dilate r q).2 = 1 := he
  simp only [Function.comp_apply, Finset.sum_range_one, cut, one_mul, hom,
    Nat.cast_one] at bnd
  have aux := mul_le_mul_of_nonneg_left bnd (Real.rpow_nonneg hr'.le (-m))
  rw [← Real.norm_of_nonneg (Real.rpow_nonneg hr'.le (-m)), ← norm_smul,
    smul_sub,smul_smul,← Real.rpow_add hr',neg_add_cancel,Real.rpow_zero,one_smul] at aux
  refine aux.trans_eq ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _),mul_left_comm,← Real.rpow_add hr',show -m + (m-1) = -1 by ring,Real.rpow_neg_one]

end Leading

/-- Local application of the mixed reduction interface. The open neighborhood
is selected before the angular partition, independently of the amplitudes. -/
theorem normalFormNear (reduce : Reduction.Expected.reduction)
    {d N e : ℕ} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {Γ : Set (Cot (E d))} (hc : IsCleanPhase Ω φ e Γ) (q) (hq : q ∈ Γ) :
    ∃ V : Set (Cot (E d)), IsOpen V ∧ q ∈ V ∧
      ∀ (a : E d × E N → ℂ) (m : ℝ) (a₀ : E d × E N → ℂ),
        Reduction.TopTerm ⊤ (phaseOrder d N m) a a₀ →
        localizedCleanPhase ⊤ Ω φ e Γ (phaseOrder d N m) a →
        (∀ u ∈ criticalSet Ω φ ∩ tsupport a, ∃ r : ℝ, 0 < r ∧
          ((phaseLift φ u).1,r • (phaseLift φ u).2) ∈ V) →
        NormalForm Ω φ Γ e a m := by
  obtain ⟨I,J,A,B,g,O,V,s,hIJ,hAB,hO,_,hV,_,hs,hg,hsm,hinv,hcoord,
    V₀,hV₀,hq₀,hsub,_,hr⟩ :=
    reduce (U := ⊤) (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩) hc q hq
  refine ⟨V₀,hV₀,hq₀,?_⟩
  intro a m a₀ ht ha hloc
  obtain ⟨c,h,hex,hi,hlead⟩ := hr _ a ha hloc
  rw [reducedOrder] at hex
  refine ⟨ha,I,J,A,B,g,O,V,s,c,h,hIJ,hAB,hO,hV,hs,hg,hsm,hinv,?_,?_,
    hex,hi,a₀,ht,hlead a₀ ht⟩
  · intro p hp
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := hcoord p hp
    exact ⟨h1,h2,h3,h4,h5⟩
  · intro u hu
    obtain ⟨r,hr',hu'⟩ := hloc u hu
    exact ⟨r,hr',hsub (subset_closure hu')⟩

theorem productLeading {L : Coordinates n k y} {b : E y} {S e Λ}
    (h : Data P Q L b S e Λ) {χ ψ} (hc : SymbolCutoff χ) (hw : Window S ψ) :
    ∃ a₀ c₀, RadialTop (rectangle U V) (phaseOrder (x+y) n P.order) P.a a₀ ∧
      RadialTop (rectangle V W) (phaseOrder (y+w) k Q.order) Q.a c₀ ∧
      ∀ q ∈ S, Tendsto (fun r : ℝ =>
        (r ^ (-phaseOrder (x+w) (n+k+y) (P.order+Q.order)) : ℝ) •
          product P Q L b χ ψ (Matching.dilate r q))
        atTop (𝓝 (term L b ψ a₀ c₀ q)) := by
  obtain ⟨a₀,ha⟩ := radialTopExists (rectangle U V).isOpen P.rep.2.2.2.1
  obtain ⟨c₀,hc'⟩ := radialTopExists (rectangle V W).isOpen Q.rep.2.2.2.1
  simp only [finrank_prod, E, finrank_euclideanSpace, Fintype.card_fin] at ha hc'
  refine ⟨a₀,c₀,ha,hc',?_⟩
  have patch : Matching.Patch L b (rectangle U V) (rectangle V W) S ψ := by
    refine ⟨(rectangle U V).isOpen,(rectangle V W).isOpen,h.cone,?_,hw.1,hw.2.1,hw.2.2⟩
    intro q hq
    obtain ⟨hp,hr⟩ := h.legs q hq
    exact ⟨(P.rep.1 hp).1,(Q.rep.1 hr).1,
      (P.rep.2.1.1.1.2 _ hp).1, (Q.rep.2.1.1.1.2 _ hr).1⟩
  intro q hq
  obtain ⟨hu,hv,hn,hk⟩ := patch.legs q hq
  have lim := (ha _ hu hn).mul (hc' _ hv hk)
  rw [show term L b ψ a₀ c₀ q = multiplier L ψ q *
    (a₀ (left L b q) * c₀ (right L b q)) by unfold term multiplier; ring]
  apply (lim.const_mul (multiplier L ψ q)).congr'
  filter_upwards [cutoffAlongRay hc (h.cone.2 q hq).1,eventually_gt_atTop (0:ℝ)] with r he hr
  have ep : product P Q L b χ ψ (Matching.dilate r q) =
      term L b ψ P.a Q.a (Matching.dilate r q) := by
    unfold product term
    rw [show χ (Matching.dilate r q).2 = 1 from he,one_mul]
  rw [ep, termScale hr, multiplier_scale patch hq hr,
    ← (Matching.normalization x y w n k P.order Q.order).1]
  have ar (s t : ℝ) : r ^ (-(s+t-y)) * r ^ (-(y:ℝ)) = r ^ (-s) * r ^ (-t) := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  simp only [Complex.real_smul]
  have ac := congrArg Complex.ofReal (ar (phaseOrder (x+y) n P.order)
    (phaseOrder (y+w) k Q.order))
  simp only [Complex.ofReal_mul] at ac
  linear_combination -multiplier L ψ q * P.a (Matching.dilate r (left L b q)) *
    Q.a (Matching.dilate r (right L b q)) * ac

namespace Transport
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N e : ℕ}

lemma embedded (D : X ≃L[ℝ] Y) {S : Set X} {q d T}
    (h : EmbeddedPatchAt S q d T) :
    EmbeddedPatchAt (D '' S) (D q) d (T.map D.toLinearEquiv.toLinearMap) := by
  obtain ⟨U,V,f,g,hu,hv,hq,hs,hf,hg,he,hl,ht⟩ := h
  refine ⟨U,D.symm ⁻¹' V,D ∘ f,g ∘ D.symm,hu,hv.preimage D.symm.continuous,
    by simpa,Set.mem_image_of_mem D hs,D.contDiff.comp_contDiffOn hf,
    hg.comp D.symm.contDiff.contDiffOn (fun _ h => h),?_,?_,?_⟩
  · rw [Set.image_comp,he,Set.image_inter D.injective]
    congr 1
    ext p
    exact ⟨by rintro ⟨u,h,rfl⟩; simpa,fun h => ⟨_,h,D.apply_symm_apply p⟩⟩
  · intro z hz
    simpa using hl hz
  · rw [Function.comp_apply,D.symm_apply_apply,D.comp_fderiv,← ht]
    exact LinearMap.range_comp _ _

variable (D : X ≃L[ℝ] Y)
abbrev base (N : ℕ) := D.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
def cot : Cot Y ≃L[ℝ] Cot X :=
  D.symm.prodCongr (D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

lemma cot_apply (q : Cot Y) : cot D q = (D.symm q.1,q.2.comp D.toContinuousLinearMap) := by
  apply Prod.ext
  · rfl
  · ext z
    rfl

lemma lagrangian [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {Γ : Set (Cot Y)} (h : ConicLagrangianPatch Γ) :
    ConicLagrangianPatch (cot D '' Γ) := by
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨hne,hr,T,hT,hi⟩ := h q hq
  refine ⟨?_,?_,T.map (cot D).toLinearEquiv.toLinearMap,?_,?_⟩
  · exact (D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).map_ne_zero_iff.mpr hne
  · intro r hpos
    refine ⟨_,hr r hpos,?_⟩
    exact Prod.ext rfl (map_smul (D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) r q.2)
  · rw [D.toLinearEquiv.finrank_eq]
    exact embedded (cot D) hT
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    change v.2 (D (D.symm w.1)) - w.2 (D (D.symm v.1)) = 0
    simpa using hi v hv w hw

variable {φ : Y × E N → ℝ}
lemma theta (q : X × E N) (i : Fin N) :
    phasePartial (φ ∘ base D N) i q = phasePartial φ i (base D N q) := by
  rw [phasePartial,phasePartial,(base D N).comp_right_fderiv]
  change fderiv ℝ φ _ (D 0,_) = _
  rw [map_zero]
  rfl

lemma crit (Ω : Set (Y × E N)) :
    criticalSet (base D N ⁻¹' Ω) (φ ∘ base D N) =
      (base D N).symm '' criticalSet Ω φ := by
  ext q
  rw [show (base D N).symm '' criticalSet Ω φ = base D N ⁻¹' criticalSet Ω φ by
    ext p
    exact ⟨by rintro ⟨u,hu,rfl⟩; simpa,fun hp => ⟨_,hp,(base D N).symm_apply_apply p⟩⟩]
  simp only [criticalSet,Set.mem_ofPred_eq,Set.mem_preimage,theta]

lemma lift (φ : Y × E N → ℝ) :
    phaseLift (φ ∘ base D N) = cot D ∘ (phaseLift φ ∘ base D N) := by
  funext q
  rw [Function.comp_apply,Function.comp_apply,cot_apply]
  refine Prod.ext (D.symm_apply_apply q.1).symm ?_
  exact D.comp_right_fderiv (f := fun z => φ (z,q.2)) (x := q.1)

lemma thetaDiff (q : X × E N) :
    phaseThetaDifferential (φ ∘ base D N) q =
      (phaseThetaDifferential φ (base D N q)).comp (base D N).toLinearEquiv.toLinearMap := by
  have h : (fun p j => phasePartial (φ ∘ base D N) j p) =
      (fun p j => phasePartial φ j p) ∘ base D N := funext fun p => funext (theta D p)
  rw [phaseThetaDifferential,h,(base D N).comp_right_fderiv]
  rfl

lemma derivatives (v : List X) (a : Y → ℂ) :
    partials v (a ∘ D) = (partials (v.map D) a) ∘ D := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    funext q
    change fderiv ℝ (partials v (a ∘ D)) q z = fderiv ℝ (partials (v.map D) a) (D q) (D z)
    rw [ih,D.comp_right_fderiv]
    rfl

lemma symbol {m : ℝ} {a : Y × E N → ℂ} (ha : phaseSymbol Set.univ m a) :
    phaseSymbol Set.univ m (a ∘ base D N) := by
  refine ⟨ha.1.comp (base D N).contDiff.contDiffOn (fun _ _ => ⟨trivial,trivial⟩),?_⟩
  intro K _ hK v w
  obtain ⟨C,hC,hb⟩ := ha.2 (D '' K) (Set.subset_univ _) (hK.image D.continuous) (v.map D) w
  refine ⟨C,hC,?_⟩
  intro q hq
  rw [derivatives,Function.comp_apply,List.map_append,List.map_map,List.map_map]
  have H := hb (base D N q) ⟨Set.mem_image_of_mem D hq.1,trivial⟩
  rw [List.map_map] at H
  simpa only [base,Function.comp_def,ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply,map_zero] using H

lemma amplitude {m : ℝ} {a : Y × E N → ℂ} (ha : classicalPhaseAmplitude Set.univ m a) :
    classicalPhaseAmplitude Set.univ m (a ∘ base D N) := by
  obtain ⟨hs,χ,A,hχ,hA,hr⟩ := ha
  refine ⟨symbol D hs,χ,fun j => A j ∘ base D N,hχ,fun j => ⟨?_,?_⟩,?_⟩
  · exact (hA j).1.comp (base D N).contDiff.contDiffOn fun _ h => ⟨trivial,h.2⟩
  · exact fun z _ => (hA j).2 (D z) trivial
  · exact fun k hk => symbol D (hr k hk)

lemma angular {Ω : Set (Y × E N)} {a : Y × E N → ℂ} (ha : angularLocalization Ω a) :
    angularLocalization (base D N ⁻¹' Ω) (a ∘ base D N) := by
  obtain ⟨K,hK,hΩ,ha⟩ := ha
  refine ⟨(base D N).symm '' K,hK.image (base D N).symm.continuous,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    change base D N ((base D N).symm z) ∈ Ω
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hΩ hz
  · intro q hq hn
    have ht : base D N q ∈ tsupport a :=
      closure_minimal (s := Function.support (a ∘ base D N))
        (t := base D N ⁻¹' tsupport a) (fun _ h => subset_closure h)
        ((isClosed_tsupport a).preimage (base D N).continuous) hq
    exact ⟨_,ha _ ht hn,Prod.ext (D.symm_apply_apply q.1) rfl⟩

lemma clean [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {Ω : Set (Y × E N)} {Γ : Set (Cot Y)} (h : IsCleanPhase Ω φ e Γ) :
    IsCleanPhase (base D N ⁻¹' Ω) (φ ∘ base D N) e (cot D '' Γ) := by
  let B := base D N
  let C := cot D
  have hp := h.1
  refine ⟨⟨⟨hp.1.1.preimage B.continuous,?_⟩,
    hp.2.1.comp B.contDiff.contDiffOn (fun _ hq => hq),?_⟩,h.2.1,?_,
    lagrangian D h.2.2.2.1,?_⟩
  · intro q hq
    exact hp.1.2 (B q) hq
  · intro q hq
    exact hp.2.2 (B q) hq
  · have hi : B '' (B.symm '' criticalSet Ω φ) = criticalSet Ω φ := by
      rw [Set.image_image]
      simp
    rw [lift,crit,Set.image_comp,Set.image_comp,hi,h.2.2.1]
  intro q hq
  have hq' : B q ∈ criticalSet Ω φ := by
    exact ⟨hq.1,fun i => (theta D q i).symm.trans (hq.2 i)⟩
  obtain ⟨hr,hc,hl,hk⟩ := h.2.2.2.2 _ hq'
  let R := phaseThetaDifferential φ (B q)
  let R' := phaseThetaDifferential (φ ∘ B) q
  let T := LinearMap.ker R
  let T' := LinearMap.ker R'
  let P := (fderiv ℝ (phaseLift φ) (B q)).toLinearMap.comp T.subtype
  let P' := (fderiv ℝ (phaseLift (φ ∘ B)) q).toLinearMap.comp T'.subtype
  have eq : R' = R.comp B.toLinearEquiv.toLinearMap := thetaDiff D q
  have mem (v : X × E N) : v ∈ T' ↔ B v ∈ T := by
    change R' v = 0 ↔ R (B v) = 0
    rw [eq]
    rfl
  have et : T' = T.map B.symm.toLinearEquiv.toLinearMap := by
    ext v
    rw [mem]
    exact ⟨fun hv => ⟨_,hv,B.symm_apply_apply v⟩,by
      rintro ⟨u,hu,rfl⟩
      change B (B.symm u) ∈ T
      simpa⟩
  have ep (v : T') : P' v = C (P ⟨B v,(mem v).mp v.property⟩) := by
    change fderiv ℝ (phaseLift (φ ∘ base D N)) q v.val = _
    rw [lift,(cot D).comp_fderiv,(base D N).comp_right_fderiv]
    rfl
  have er : LinearMap.range P' = (LinearMap.range P).map C.toLinearEquiv.toLinearMap := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,⟨_,rfl⟩,(ep v).symm⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      have hu : B.symm u ∈ T' := (mem _).mpr (by simp)
      refine ⟨⟨B.symm u,hu⟩,(ep _).trans ?_⟩
      exact congrArg C (congrArg P (Subtype.ext (B.apply_symm_apply u)))
  change finrank ℝ (LinearMap.range R') = N - e ∧
    EmbeddedPatchAt _ q (finrank ℝ X + e) T' ∧
    EmbeddedPatchAt _ _ (finrank ℝ X) (LinearMap.range P') ∧ finrank ℝ (LinearMap.ker P') = e
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr B.surjective)]
    exact hr
  · rw [crit,D.toLinearEquiv.finrank_eq,et]
    have he := embedded B.symm hc
    rw [B.symm_apply_apply] at he
    exact he
  · rw [lift,Function.comp_apply,Function.comp_apply,D.toLinearEquiv.finrank_eq,er]
    exact embedded C hl
  · have m := P'.finrank_range_add_finrank_ker
    have n := P.finrank_range_add_finrank_ker
    have mt : finrank ℝ T' = finrank ℝ T := by rw [et,LinearEquiv.finrank_map_eq]
    rw [er,LinearEquiv.finrank_map_eq,mt,← n] at m
    exact (Nat.add_left_cancel m).trans hk
end Transport

theorem volumeCoords (x w : ℕ) :
    ∃ D : E (x+w) ≃L[ℝ] (E x × E w), MeasurePreserving D := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (E x) (E w)
  have hd : finrank ℝ (WithLp 2 (E x × E w)) = x+w := by
    rw [A.toLinearEquiv.finrank_eq]
    simp [finrank_prod,E]
  let B := (stdOrthonormalBasis ℝ (WithLp 2 (E x × E w))).reindex (finCongr hd)
  exact ⟨B.repr.symm.toContinuousLinearEquiv.trans A,
    (WithLp.volume_preserving_ofLp (E x) (E w)).comp B.measurePreserving_repr_symm⟩

/-- The frequency coordinates can always be chosen with unit volume
Jacobian, including when a frequency space has dimension zero. -/
theorem volumeFrequencies (n k y : ℕ) : ∃ L : Coordinates n k y, MeasurePreserving L := by
  obtain ⟨D,hD⟩ := volumeCoords (n+k) y
  obtain ⟨A,hA⟩ := volumeCoords n k
  let B := A.prodCongr (ContinuousLinearEquiv.refl ℝ (E y))
  have hB : MeasurePreserving B := hA.prod (MeasurePreserving.id (volume : Measure (E y)))
  exact ⟨(D.trans B).trans (ContinuousLinearEquiv.prodAssoc ℝ (E n) (E k) (E y)),
    volume_preserving_prodAssoc.comp (hB.comp hD)⟩

/-- A finite partition equal to one on a neighborhood, with an arbitrary
downward closed constraint on the support of each function. -/
theorem finitePartition {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {K : Set Z} (hk : IsCompact K)
    (good : Set Z → Prop)
    (mono : ∀ {A B}, A ⊆ B → good B → good A)
    (loc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, good U) :
    ∃ l : ℕ, ∃ f : Fin l → Z → ℂ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ good (tsupport (f i))) ∧
      ∀ z ∈ K, ∀ᶠ u in 𝓝 z, ∑ i, f i u = 1 := by
  classical
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ _ => 0,fun i => Fin.elim0 i,fun _ hz => hz.elim⟩
  · intro s t h h'
    obtain ⟨l,f,hf,hs⟩ := h'
    exact ⟨l,f,hf,fun z hz => hs z (h hz)⟩
  · intro s t h₁ h₂
    obtain ⟨m,f,hf,hs⟩ := h₁
    obtain ⟨n,g,hg,ht⟩ := h₂
    let a := fun z => 1 - ∑ i, f i z
    let b : Fin m ⊕ Fin n → Z → ℂ := Sum.elim f (fun j z => a z * g j z)
    let E : Fin (m+n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
    refine ⟨m+n,b ∘ E,?_,?_⟩
    · intro i
      change ContDiff ℝ ∞ (b (E i)) ∧ HasCompactSupport (b (E i)) ∧ good (tsupport (b (E i)))
      cases E i with
      | inl j => exact hf j
      | inr j =>
        have ha : ContDiff ℝ ∞ a :=
          contDiff_const.sub (ContDiff.sum fun i _ => (hf i).1)
        refine ⟨ha.mul (hg j).1,(hg j).2.1.mul_left,mono (closure_mono ?_) (hg j).2.2⟩
        intro z hz h
        exact hz (mul_eq_zero_of_right _ h)
    · intro z hz
      have eq (u : Z) : ∑ i, (b ∘ E) i u =
          (∑ i, f i u) + (1 - ∑ i, f i u) * ∑ j, g j u := by
        rw [show (∑ i, (b ∘ E) i u) = ∑ j, b j u from E.sum_comp (fun i => b i u),
          Fintype.sum_sum_type,Finset.mul_sum]
        rfl
      rcases hz with hz|hz
      · filter_upwards [hs z hz] with u hu
        rw [eq,hu,sub_self,zero_mul,add_zero]
      · filter_upwards [ht z hz] with u hu
        rw [eq,hu]
        ring
  · intro z hz
    obtain ⟨U,hu,hgood⟩ := loc z hz
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
    obtain ⟨b,hb,_,he,hb'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Metric.ball z r)
      Metric.isOpen_ball Metric.isClosed_closedBall
      (Metric.closedBall_subset_ball (half_lt_self hr))
    let g : Z → ℂ := Complex.ofRealCLM ∘ b
    have sub : tsupport g ⊆ Metric.closedBall z r := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro u hu
      apply Metric.ball_subset_closedBall
      rw [← he]
      exact fun h => hu (by simp [g,show b u = 0 from h])
    refine ⟨Metric.ball z (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (half_pos hr)),
      1,fun _ => g,fun _ => ⟨Complex.ofRealCLM.contDiff.comp hb,
        (isCompact_closedBall z r).of_isClosed_subset (isClosed_tsupport _) sub,
        mono (sub.trans hsub) hgood⟩,?_⟩
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with u hu
    simp [g,(hb' u).mp (Metric.ball_subset_closedBall hu)]

section Directions
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}

def direction (q : Z × E N) := (q.1,‖q.2‖⁻¹ • q.2)

lemma directionSmooth (q : Z × E N) (hn : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ direction q :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul
    contDiffAt_snd)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
lemma directionScale (q : Z × E N) (r : ℝ) (hr : 0 < r) :
    direction (q.1,r • q.2) = direction q := by
  simp only [direction,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

lemma supportDirection {g : Z × E N → ℂ} {q : Z × E N} (hn : q.2 ≠ 0)
    (hq : q ∈ tsupport (g ∘ direction)) : direction q ∈ tsupport g := by
  by_contra h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (directionSmooth q hn).continuousAt

lemma windowOfSupport {S : Set (Point x w n k y)}
    {g : Point x w n k y → ℂ} (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hu : tsupport g ⊆ S) :
    Window S (g ∘ direction) := by
  refine ⟨⟨_,hk,hu,fun q hq hn => supportDirection hn hq⟩,?_,?_⟩
  · intro q hq
    exact (hg.contDiffAt.comp q (directionSmooth q hq)).contDiffWithinAt
  · intro q _ r hr
    exact congrArg g (directionScale q r hr)

end Directions

open Transport

/-- The product of the original principal amplitudes, with the middle
Jacobian and the window, gives the top term on every nonzero ray.
This includes points on the boundary of the angular patch. -/
theorem productTop {L : Coordinates n k y} {b : E y} {S e Λ}
    (h : Data P Q L b S e Λ) {χ ψ}
    (hc : SymbolCutoff χ) (hw : Window S ψ) :
    ∃ a₀ c₀, RadialTop (rectangle U V) (phaseOrder (x+y) n P.order) P.a a₀ ∧
      RadialTop (rectangle V W) (phaseOrder (y+w) k Q.order) Q.a c₀ ∧
      RadialTop Set.univ (phaseOrder (x+w) (n+k+y) (P.order+Q.order))
        (product P Q L b χ ψ) (Matching.term L b ψ a₀ c₀) := by
  obtain ⟨a₀,c₀,ha,hc',hf⟩ := productLeading P Q h hc hw
  refine ⟨a₀,c₀,ha,hc',?_⟩
  intro q _ hq
  by_cases hs : q ∈ S
  · exact hf _ hs
  obtain ⟨K,_,hKS,hψ⟩ := hw.1
  have hz (r : ℝ) (hr : 0 < r) : ψ (Matching.dilate r q) = 0 := by
    by_contra hne
    have hm : direction (q.1,r • q.2) ∈ K :=
      hψ _ (subset_tsupport _ hne) (smul_ne_zero hr.ne' hq)
    rw [directionScale q r hr] at hm
    have hh := (h.cone.2 _ (hKS hm)).2 ‖q.2‖ (norm_pos_iff.mpr hq)
    exact hs (by simpa [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr hq)] using hh)
  have hq' : ψ q = 0 := by simpa [Matching.dilate] using hz 1 zero_lt_one
  apply (tendsto_const_nhds (x := Matching.term L b ψ a₀ c₀ q)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp [Matching.term,product,hq',hz r hr]

/-- A linear change of the base coordinates preserves the radial limit. -/
lemma transportedTop {μ : ℝ} {a a₀ : Point x w n k y → ℂ}
    (D : E (x+w) ≃L[ℝ] (E x × E w)) (ha : RadialTop Set.univ μ a a₀) :
    Reduction.TopTerm ⊤ μ (a ∘ base D (n+k+y)) (a₀ ∘ base D (n+k+y)) :=
  fun z _ t ht => ha (D z,t) trivial ht

/-- Choose all the angular windows before the low-frequency cutoff. The
chart assigned to each window works for every such cutoff. -/
theorem normalWindows (reduce : Reduction.Expected.reduction)
    {L : Coordinates n k y} {b : E y} {S e Λ} (h : Data P Q L b S e Λ)
    (D : E (x+w) ≃L[ℝ] (E x × E w))
    {K : Set (Point x w n k y)} (hk : IsCompact K)
    (hs : K ⊆ criticalSet S (combined L b P.φ Q.φ)) :
    ∃ l : ℕ, ∃ ψ : Fin l → Point x w n k y → ℂ,
      (∀ q : Point x w n k y, q.2 ≠ 0 → direction q ∈ K →
        ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) ∧
      ∀ i, Window S (ψ i) ∧ ∀ χ, SymbolCutoff χ →
        NormalForm (base D (n+k+y) ⁻¹' S) (combined L b P.φ Q.φ ∘ base D (n+k+y))
          (cot D '' Λ) e (product P Q L b χ (ψ i) ∘ base D (n+k+y)) (P.order+Q.order) := by
  let F := base D (n+k+y)
  let φ := combined L b P.φ Q.φ
  let H := cot D ∘ phaseLift φ
  let Ω := F ⁻¹' S
  let Γ := cot D '' Λ
  have hc : IsCleanPhase S φ e Λ := (cleanProduct_conditional P Q L b S e Λ h).1
  have ht : IsCleanPhase Ω (φ ∘ F) e Γ := Transport.clean D hc
  let usable := fun V : Set (Cot (E (x+w))) =>
    ∀ (a : E (x+w) × E (n+k+y) → ℂ) (m : ℝ) (a₀ : E (x+w) × E (n+k+y) → ℂ),
      Reduction.TopTerm ⊤ (phaseOrder (x+w) (n+k+y) m) a a₀ →
      localizedCleanPhase ⊤ Ω (φ ∘ F) e Γ (phaseOrder (x+w) (n+k+y) m) a →
      (∀ u ∈ criticalSet Ω (φ ∘ F) ∩ tsupport a, ∃ r : ℝ, 0 < r ∧
        ((phaseLift (φ ∘ F) u).1,r • (phaseLift (φ ∘ F) u).2) ∈ V) →
      NormalForm Ω (φ ∘ F) Γ e a m
  let good := fun A : Set (Point x w n k y) => A ⊆ S ∧ ∃ V, usable V ∧ Set.MapsTo H A V
  have mono : ∀ {A B}, A ⊆ B → good B → good A := by
    rintro A B hab ⟨hb,V,hv,hm⟩
    exact ⟨hab.trans hb,V,hv,fun _ ha => hm (hab ha)⟩
  have localGood : ∀ q ∈ K, ∃ A ∈ 𝓝 q, good A := by
    intro q hq
    have hm : phaseLift φ q ∈ Λ := hc.2.2.1 ▸ Set.mem_image_of_mem _ (hs hq)
    obtain ⟨V,hv,hqv,hu⟩ := normalFormNear reduce ht (H q) (Set.mem_image_of_mem _ hm)
    have sn := h.cone.1.mem_nhds (hs hq).1
    have ch : ContinuousAt H q :=
      (cot D).continuous.continuousAt.comp ((continuousLift hc.1).continuousAt sn)
    exact ⟨S ∩ H ⁻¹' V,inter_mem sn (ch (hv.mem_nhds hqv)),
      Set.inter_subset_left,V,hu,fun _ hu => hu.2⟩
  obtain ⟨l,g,hg,hpart⟩ := finitePartition hk good mono localGood
  refine ⟨l,fun i => g i ∘ direction,?_,?_⟩
  · intro q hn hq
    exact (directionSmooth q hn).continuousAt.eventually (hpart _ hq)
  intro i
  obtain ⟨hg',hgk,hsub,V,hu,hmap⟩ := hg i
  have hw := windowOfSupport hg' hgk hsub
  refine ⟨hw,?_⟩
  intro χ hχ
  obtain ⟨ha,hl⟩ := (cleanProduct_conditional P Q L b S e Λ h).2 χ _ hχ hw
  have hal := Transport.angular D hl
  obtain ⟨a₀,c₀,_,_,htop⟩ := productTop P Q h hχ hw
  apply hu _ _ (Matching.term L b (g i ∘ direction) a₀ c₀ ∘ F) (transportedTop D htop)
    ⟨fun _ _ => ⟨trivial,trivial⟩,ht,Transport.amplitude D ha,hal,compactFiber ht hal⟩
  rintro u ⟨hc',hs'⟩
  have hn := (ht.1.1.2 u hc'.1).1
  have sg : F u ∈ tsupport (g i ∘ direction) := by
    apply closure_minimal (s := Function.support (product P Q L b χ (g i ∘ direction) ∘ F))
      (t := F ⁻¹' tsupport (g i ∘ direction)) _ ((isClosed_tsupport _).preimage F.continuous) hs'
    intro z hz
    apply subset_closure
    exact fun he => hz (by simp only [Function.comp_apply,product,Function.mem_support] at *
                           simp [he])
  have hm := hmap (supportDirection (q := F u) hn sg)
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨_,hpos,?_⟩
  have he : phaseLift (φ ∘ F) (direction u) ∈ V := by
    rw [Transport.lift]
    exact hm
  rw [← (scaleCritical ht.1 u hc' _ hpos).2]
  exact he

section Essential
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    {a : Z × E N → ℂ}

lemma essentialScale {Ω : Set (Z × E N)} (h : PhaseCone Ω)
    {q} (hq : q ∈ Ω ∩ phaseEssentialSupport a) {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ Ω ∩ phaseEssentialSupport a := by
  refine ⟨(h.2 _ hq.1).2 r hr,smul_ne_zero hr.ne' hq.2.1,?_⟩
  rintro ⟨V,hV,hp,hb⟩
  apply hq.2.2
  exact ⟨V,hV,by simpa [inv_smul_smul₀ hr.ne'] using
    (hV.2 _ hp).2 r⁻¹ (inv_pos.mpr hr),hb⟩

lemma partialsZero (v : List Z) {a : Z → ℂ} {q} (hq : q ∉ tsupport a) :
    partials v a q = 0 := by
  induction v generalizing q with
  | nil => exact image_eq_zero_of_notMem_tsupport hq
  | cons z v ih =>
    have he : partials v a =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hq] with u hu
      exact ih hu
    change fderiv ℝ (partials v a) q z = 0
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl

lemma essentialDirections {Ω : Set (Z × E N)} (h : PhaseCone Ω)
    (ha : angularLocalization Ω a) :
    ∃ K, IsCompact K ∧ K ⊆ Ω ∩ phaseEssentialSupport a ∧
      ∀ q ∈ Ω ∩ phaseEssentialSupport a, direction q ∈ K := by
  obtain ⟨K,hk,hs,hl⟩ := ha
  refine ⟨K ∩ closure (phaseEssentialSupport a),hk.inter_right isClosed_closure,?_,?_⟩
  · rintro q ⟨h₁,h₂⟩
    refine ⟨hs h₁,(h.2 _ (hs h₁)).1,?_⟩
    rintro ⟨V,hV,hq,hb⟩
    obtain ⟨p,hp,he⟩ := mem_closure_iff.mp h₂ V hV.1 hq
    exact he.2 ⟨V,hV,hp,hb⟩
  intro q hq
  refine ⟨?_,subset_closure (essentialScale h hq (inv_pos.mpr (norm_pos_iff.mpr hq.2.1))).2⟩
  by_contra hh
  let A := {p : Z × E N | p.2 ≠ 0 ∧ direction p ∉ K}
  have hop : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem (continuous_snd.continuousAt.eventually_ne hp.1)
      ((directionSmooth p hp.1).continuousAt (hk.isClosed.isOpen_compl.mem_nhds hp.2))
  have cone : PhaseCone A := by
    refine ⟨hop,fun p hp => ⟨hp.1,fun r hr => ⟨smul_ne_zero hr.ne' hp.1,?_⟩⟩⟩
    rw [directionScale p r hr]
    exact hp.2
  apply hq.2.2
  refine ⟨A,cone,⟨hq.2.1,hh⟩,?_⟩
  intro m v w
  refine ⟨0,le_rfl,?_⟩
  intro p hp
  have hn : p ∉ tsupport a := fun h' => hp.1.2 (hl p h' hp.1.1)
  rw [partialsZero _ hn,norm_zero,zero_mul]

end Essential

namespace Balance
abbrev Space (x y w n k : ℕ) := ℝ × Leg x y n × Leg y w k

def test (p : Space x y w n k) (z : Block n k y) :=
  p.1 * fderiv ℝ P.φ p.2.1 ((0,z.2.2),z.1) +
  (1-p.1) * fderiv ℝ Q.φ p.2.2 ((z.2.2,0),z.2.1)

def Matched (p : Space x y w n k) : Prop :=
  p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a ∧
  p.2.2 ∈ Q.Ω ∩ phaseEssentialSupport Q.a ∧
  p.2.1.1.2 = p.2.2.1.1 ∧ ∀ z, test P Q p z = 0

lemma interior {p} (hp : Matched P Q p) : 0 < p.1 ∧ 0 < 1-p.1 := by
  obtain ⟨ht,hu,hv,_,he⟩ := hp
  constructor
  · apply lt_of_le_of_ne ht.1
    intro hz
    have hne := (lt_min_iff.mp (FioLimits.slopePositive Q hv)).1
    apply (norm_pos_iff.mp hne)
    apply ContinuousLinearMap.ext
    intro v
    simpa only [test,← hz,sub_zero,zero_mul,one_mul,zero_add] using! he (0,v.2,v.1)
  · apply lt_of_le_of_ne (sub_nonneg.mpr ht.2)
    intro hz
    have hne := (lt_min_iff.mp (FioLimits.slopePositive P hu)).2
    apply (norm_pos_iff.mp hne)
    apply ContinuousLinearMap.ext
    intro v
    simpa only [test,← sub_eq_zero.mp hz.symm,sub_self,one_mul,zero_mul,add_zero] using!
      he (v.2,0,v.1)

lemma compact {A : Set (Leg x y n)} {B : Set (Leg y w k)}
    (ha : IsCompact A) (hb : IsCompact B)
    (hu : A ⊆ P.Ω ∩ phaseEssentialSupport P.a)
    (hv : B ⊆ Q.Ω ∩ phaseEssentialSupport Q.a) :
    IsCompact {p : Space x y w n k | p.2.1 ∈ A ∧ p.2.2 ∈ B ∧ Matched P Q p} := by
  let C := Set.Icc (0:ℝ) 1 ×ˢ A ×ˢ B
  have hc : IsCompact C := isCompact_Icc.prod (ha.prod hb)
  let H := fun p : Space x y w n k => (p.2.1.1.2 - p.2.2.1.1, test P Q p)
  have ch : ContinuousOn H C := by
    apply ContinuousOn.prodMk
    · fun_prop
    apply continuousOn_pi.mpr
    intro z
    have df := (P.rep.2.1.1.2.1.fderiv_of_isOpen P.rep.2.1.1.1.1 (m := ∞) (by simp)).continuousOn
    have dg := (Q.rep.2.1.1.2.1.fderiv_of_isOpen Q.rep.2.1.1.1.1 (m := ∞) (by simp)).continuousOn
    exact (continuousOn_fst.mul ((df.comp continuousOn_snd.fst
        (fun _ hp => (hu hp.2.1).1)).clm_apply continuousOn_const)).add
      ((continuousOn_const.sub continuousOn_fst).mul ((dg.comp continuousOn_snd.snd
        (fun _ hp => (hv hp.2.2).1)).clm_apply continuousOn_const))
  have eq : {p : Space x y w n k | p.2.1 ∈ A ∧ p.2.2 ∈ B ∧ Matched P Q p} =
      C ∩ H ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨hp,hq,ht,_,_,he,hz⟩
      exact ⟨⟨ht,hp,hq⟩,Prod.ext (sub_eq_zero.mpr he) (funext hz)⟩
    · rintro ⟨⟨ht,hp,hq⟩,he⟩
      change H p = 0 at he
      exact ⟨hp,hq,ht,hu hp,hv hq,sub_eq_zero.mp (congrArg Prod.fst he),
        congrFun (congrArg Prod.snd he)⟩
  rw [eq]
  exact hc.of_isClosed_subset (ch.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    Set.inter_subset_left

open private radpos decode_scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
variable (L : Coordinates n k y) (b : E y)

def block (p : Space x y w n k) : Block n k y :=
  (p.1 • p.2.1.2,(1-p.1) • p.2.2.2,p.2.1.1.2)

def pack (p : Space x y w n k) : Point x w n k y :=
  ((p.2.1.1.1,p.2.2.1.2),L.symm (encode b (block p)))

lemma continuousPack : Continuous (pack (x := x) (w := w) L b) := by
  unfold pack encode block radius
  fun_prop

lemma packedLegs {p : Space x y w n k} (hu : p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a)
    (ht : 0 < p.1) (he : p.2.1.1.2 = p.2.2.1.1) :
    left L b (pack L b p) = (p.2.1.1,p.1 • p.2.1.2) ∧
    right L b (pack L b p) = (p.2.2.1,(1-p.1) • p.2.2.2) := by
  have hr : 0 < radius (block p) := radpos (smul_ne_zero ht.ne' hu.2.1)
  simp only [left,right,pack,L.apply_symm_apply,(Matching.change b _ hr).1]
  exact ⟨rfl,by change ((p.2.1.1.2,p.2.2.1.2),_) = _; rw [he]; rfl⟩

lemma testEq {p : Space x y w n k} (hu : p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a)
    (hv : p.2.2 ∈ Q.Ω ∩ phaseEssentialSupport Q.a)
    (ht : 0 < p.1) (hs : 0 < 1-p.1) (he : p.2.1.1.2 = p.2.2.1.1) (z : Block n k y) :
    test P Q p z = equations L b P.φ Q.φ (pack L b p)
      (p.1 • z.1,(1-p.1) • z.2.1,z.2.2) := by
  obtain ⟨h₁,h₂⟩ := packedLegs P L b hu ht he
  rw [equations,h₁,h₂,test,← scaleDiff P.rep.2.1.1 hu.1 ht,← scaleDiff Q.rep.2.1.1 hv.1 hs]

lemma relevantPack {p} (hp : Matched P Q p) : Relevant P Q L b (pack L b p) := by
  obtain ⟨ht,hs⟩ := interior P Q hp
  obtain ⟨_,hu,hv,he,hz⟩ := hp
  obtain ⟨h₁,h₂⟩ := packedLegs P L b hu ht he
  refine ⟨h₁.symm ▸ essentialScale P.rep.2.1.1.1 hu ht,
    h₂.symm ▸ essentialScale Q.rep.2.1.1.1 hv hs,?_⟩
  intro z
  have eq := (testEq P Q L b hu hv ht hs he (p.1⁻¹ • z.1,(1-p.1)⁻¹ • z.2.1,z.2.2)).symm.trans
    (hz _)
  simpa only [smul_inv_smul₀ ht.ne',smul_inv_smul₀ hs.ne'] using eq

lemma represent {S e Λ} (h : Data P Q L b S e Λ)
    (q : Point x w n k y) (hq : Relevant P Q L b q) :
    ∃ p : Space x y w n k, p.2.1 = direction (left L b q) ∧ p.2.2 = direction (right L b q) ∧
      Matched P Q p ∧ direction (pack L b p) = direction q := by
  let u := left L b q
  let v := right L b q
  have hu : 0 < ‖u.2‖ := norm_pos_iff.mpr hq.1.2.1
  have hv : 0 < ‖v.2‖ := norm_pos_iff.mpr hq.2.1.2.1
  let r := (‖u.2‖+‖v.2‖)⁻¹
  have hr : 0 < r := inv_pos.mpr (add_pos hu hv)
  let p : Space x y w n k := (r * ‖u.2‖,direction u,direction v)
  have ht : 0 < p.1 := mul_pos hr hu
  have es : 1-p.1 = r * ‖v.2‖ := by
    change 1-r * ‖u.2‖ = _
    rw [sub_eq_iff_eq_add,← mul_add,add_comm ‖v.2‖,inv_mul_cancel₀ (add_pos hu hv).ne']
  have hs : 0 < 1-p.1 := es.symm ▸ mul_pos hr hv
  have au : p.2.1 ∈ P.Ω ∩ phaseEssentialSupport P.a :=
    essentialScale P.rep.2.1.1.1 hq.1 (inv_pos.mpr hu)
  have av : p.2.2 ∈ Q.Ω ∩ phaseEssentialSupport Q.a :=
    essentialScale Q.rep.2.1.1.1 hq.2.1 (inv_pos.mpr hv)
  have ep : pack L b p = (q.1,r • q.2) := by
    have eb : block p = decode b (L (r • q.2)) := by
      rw [block,es,map_smul]
      have e₁ : p.1 • p.2.1.2 = r • u.2 := by
        change (r * ‖u.2‖) • (‖u.2‖⁻¹ • u.2) = _
        rw [mul_smul,smul_inv_smul₀ hu.ne']
      have e₂ : (r * ‖v.2‖) • p.2.2.2 = r • v.2 := by
        change (r * ‖v.2‖) • (‖v.2‖⁻¹ • v.2) = _
        rw [mul_smul,smul_inv_smul₀ hv.ne']
      rw [e₁,e₂]
      exact Prod.ext rfl (Prod.ext rfl (decode_scale b _ hr).symm)
    have hn : (L (r • q.2)).1 ≠ 0 := by
      rw [map_smul]
      exact smul_ne_zero hr.ne' (norm_pos_iff.mp hu)
    rw [pack,eb,(Matching.change b _ (radpos hn)).2.1,L.symm_apply_apply]
    rfl
  refine ⟨p,rfl,rfl,⟨⟨ht.le,by linarith⟩,au,av,rfl,?_⟩,by rw [ep,directionScale q r hr]⟩
  intro z
  rw [testEq P Q L b au av ht hs rfl,ep]
  obtain ⟨eq,hclean⟩ := Matching.geometry L b P.rep.2.1 Q.rep.2.1 h.cone h.legs h.clean
  have hc : q ∈ criticalSet S (combined L b P.φ Q.φ) :=
    eq.symm ▸ (show q ∈ matchingSet L b P.φ Q.φ S from ⟨h.covers q hq,hq.2.2⟩)
  have hcrit := (scaleCritical hclean.1 q hc r hr).1
  rw [eq] at hcrit
  exact hcrit.2 _

theorem compactDirections {S e Λ} (h : Data P Q L b S e Λ) :
    ∃ K, IsCompact K ∧ K ⊆ criticalSet S (combined L b P.φ Q.φ) ∧
      ∀ q, Relevant P Q L b q → direction q ∈ K := by
  obtain ⟨A,ha,hu,ha'⟩ := essentialDirections P.rep.2.1.1.1 P.rep.2.2.1
  obtain ⟨B,hb,hv,hb'⟩ := essentialDirections Q.rep.2.1.1.1 Q.rep.2.2.1
  obtain ⟨eq,hclean⟩ := Matching.geometry L b P.rep.2.1 Q.rep.2.1 h.cone h.legs h.clean
  let C := {p : Space x y w n k | p.2.1 ∈ A ∧ p.2.2 ∈ B ∧ Matched P Q p}
  have hc : IsCompact C := compact P Q ha hb hu hv
  have hs (p) (hp : p ∈ C) : pack L b p ∈ criticalSet S (combined L b P.φ Q.φ) := by
    have hm := relevantPack P Q L b hp.2.2
    rw [eq]
    exact ⟨h.covers _ hm,hm.2.2⟩
  have hn (p) (hp : p ∈ C) := (h.cone.2 _ (hs p hp).1).1
  refine ⟨(direction ∘ pack L b) '' C,hc.image_of_continuousOn ?_,?_,?_⟩
  · intro p hp
    exact ((directionSmooth _ (hn p hp)).continuousAt.comp
      (continuousPack L b).continuousAt).continuousWithinAt
  · rintro _ ⟨p,hp,rfl⟩
    exact (scaleCritical hclean.1 _ (hs p hp) _ (inv_pos.mpr (norm_pos_iff.mpr (hn p hp)))).1
  · intro q hq
    obtain ⟨p,he,hf,hm,hg⟩ := represent P Q L b h q hq
    exact ⟨p,⟨he.symm ▸ ha' _ hq.1,hf.symm ▸ hb' _ hq.2.1,hm⟩,hg⟩
end Balance

/-- Distributional comparison remaining after the geometric construction.
The smooth remainder accommodates any prescribed high frequency cutoff. -/
def Regularization : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ → ∀ K, CutLimit P Q K →
    ∀ l : ℕ, ∀ ψ : Fin l → Point x w n k y → ℂ,
      (∀ i, Window S (ψ i)) →
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) →
      ∀ χ, SymbolCutoff χ → ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧
        ∀ τ, FrequencyCutoff τ → ∀ v : RectangleTest U W,
          Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel (combined L b P.φ Q.φ)
            (product P Q L b χ (ψ i)) τ ε z) * v z) (𝓝[>] 0) (𝓝 (K v))

section Cutoffs
open FioLimits
open private smoothIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_01

def convolution (χ : E n → ℂ) (ψ : E k → ℂ) (r : ℝ × ℝ) (z : E x × E w) :=
  ∫ t : E y, cut P χ r.1 (z.1,t) * cut Q ψ r.2 (t,z.2)

variable {χ : E n → ℂ} {ψ : E k → ℂ} {r : ℝ × ℝ}

theorem convolutionSmooth (hχ : FrequencyCutoff χ) (hψ : FrequencyCutoff ψ)
    (hr : 0 < r.1) (hs : 0 < r.2) : ContDiff ℝ ∞ (convolution P Q χ ψ r) := by
  obtain ⟨X,Y,hx,_,hy,_,ha⟩ := P.properSupport
  let H := fun z : (E x × E w) × E y =>
    cut P χ r.1 (z.1.1,z.2) * cut Q ψ r.2 (z.2,z.1.2)
  have sm : ContDiff ℝ ∞ H :=
    ((cut_smooth P hχ hr).comp (contDiff_fst.fst.prodMk contDiff_snd)).mul
      ((cut_smooth Q hψ hs).comp (contDiff_snd.prodMk contDiff_fst.snd))
  have eq : convolution P Q χ ψ r = fun z => ∫ t in Y, H (z,t) := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro t ht
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (fun h => ht (cut_support P hx hy ha χ r.1 h).2)) _
  rw [eq,← contDiffOn_univ]
  exact contDiffOn_infty.mpr fun j =>
    smoothIntegral isOpen_univ hy hy id measurable_id (fun _ h => h) j H sm.contDiffOn

theorem pairedConvolution (hχ : FrequencyCutoff χ) (hψ : FrequencyCutoff ψ)
    (hr : 0 < r.1) (hs : 0 < r.2) (v : TestSpace U) (u : TestSpace W) :
    (∫ z, convolution P Q χ ψ r z * productTest v u z) =
      ∫ a, v a * (∫ t, cut P χ r.1 (a,t) * (∫ c, cut Q ψ r.2 (t,c) * u c)) := by
  have hi : Integrable (fun z => convolution P Q χ ψ r z * productTest v u z)
      (volume.prod volume) :=
    ((convolutionSmooth P Q hχ hψ hr hs).continuous.mul
      (productTest v u).contDiff.continuous).integrable_of_hasCompactSupport
        (productTest v u).hasCompactSupport.mul_left
  change (∫ z, convolution P Q χ ψ r z * productTest v u z ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with a
  let H := fun z : E y × E w =>
    (cut P χ r.1 (a,z.1) * cut Q ψ r.2 z) * (v a * u z.2)
  have hc : Continuous H :=
    (((cut_smooth P hχ hr).continuous.comp (continuous_const.prodMk continuous_fst)).mul
      (cut_smooth Q hψ hs).continuous).mul
        (continuous_const.mul (u.contDiff.continuous.comp continuous_snd))
  obtain ⟨Y,Z,hy,_,hz,_,ha⟩ := Q.properSupport
  have hk : HasCompactSupport (cut Q ψ r.2) :=
    (hy.prod hz).of_isClosed_subset (isClosed_tsupport _) (cut_support Q hy hz ha ψ r.2)
  have hH : HasCompactSupport H := hk.mul_left.mul_right
  have hint : Integrable H (volume.prod volume) := hc.integrable_of_hasCompactSupport hH
  simp only [convolution,← integral_mul_const]
  change (∫ c, ∫ t, H (t,c)) = _
  rw [← integral_prod_symm _ hint,integral_prod _ hint,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with c
  unfold H
  dsimp
  ring

theorem convolutionLimit {K} (h : CutLimit P Q K) :
    ∃ χ ψ, FrequencyCutoff χ ∧ FrequencyCutoff ψ ∧
      ∀ v u, Tendsto (fun r => ∫ z, convolution P Q χ ψ r z * productTest v u z)
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (K (productTest v u))) := by
  obtain ⟨χ,ψ,T,R,S,D,A,B,F,G,hχ,hψ,hP,hQ,hlim⟩ := h
  refine ⟨χ,ψ,hχ,hψ,?_⟩
  intro v u
  apply (hlim v u).2.congr'
  filter_upwards [Filter.Eventually.prod_mk
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)] with r hr
  rw [pairedConvolution P Q hχ hψ hr.1 hr.2]
  simp only [pair,hP.eval _ hr.1,hQ.eval _ hr.2]

/-- Exact two-frequency formula before removing either cutoff. The
zero-dimensional phase convention is the one in phaseRepresentation. -/
theorem frequencyProduct (χ : E n → ℂ) (ψ : E k → ℂ) (r : ℝ × ℝ) (z : E x × E w) :
    convolution P Q χ ψ r z =
      phaseFactor (x+w) (n+k+y) * ∫ t : E y, ∫ u : E n, ∫ v : E k,
        Complex.exp (Complex.I * ↑((if n = 0 then 0 else P.φ ((z.1,t),u)) +
          (if k = 0 then 0 else Q.φ ((t,z.2),v)))) *
          (P.a ((z.1,t),u) * Q.a ((t,z.2),v) * χ (r.1 • u) * ψ (r.2 • v)) := by
  unfold convolution FioLimits.cut phaseCutoffKernel
  simp only [finrank_prod,E,finrank_euclideanSpace,Fintype.card_fin,euclideanVolume]
  rw [← (Matching.normalization x y w n k P.order Q.order).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_mul_mul_comm,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [ite_apply,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem identify {K J : RectangleTest U W →L[ℂ] ℂ} (h : CutLimit P Q K)
    (hj : ∀ χ ψ, FrequencyCutoff χ → FrequencyCutoff ψ → ∀ v u,
      Tendsto (fun r => ∫ z, convolution P Q χ ψ r z * productTest v u z)
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (J (productTest v u)))) : K = J := by
  obtain ⟨χ,ψ,hχ,hψ,he⟩ := convolutionLimit P Q h
  exact KernelPairing.rectangle_ext K J fun v u => tendsto_nhds_unique
    (he v u) (hj χ ψ hχ hψ v u)
end Cutoffs

namespace Regularizers
open FioLimits
open private jets jets.common from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N e : ℕ}
    {Ω : Set (Z × E N)} {a : Z × E N → ℂ} {φ : Z × E N → ℝ}
    {μ : ℝ} {Γ : Set (Mixed.Cot Z)} {σ τ : E N → ℂ}

/-- The cutoff only needs to be bounded in radius along the chosen
angular patch. This includes cutoffs which ignore the middle variable. -/
def BoundedOnRays (Ω : Set (Z × E N)) (σ : E N → ℂ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ∀ s : ℝ, 0 < s → σ (s • p.2) ≠ 0 → s ≤ C

structure Allowed (Ω : Set (Z × E N)) (σ : E N → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ σ
  one : ∀ᶠ t in 𝓝 0, σ t = 1
  bounded : BoundedOnRays Ω σ

lemma cutoffBound {d : ℕ} {χ : E d → ℂ} (hc : FrequencyCutoff χ) :
    ∃ C : ℝ, ∀ u, χ u ≠ 0 → ‖u‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.2.1.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨C,fun u hu => hC u (subset_tsupport χ hu)⟩

omit [NormedSpace ℝ Z] in
lemma lowerProjection {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (π : X →L[ℝ] Y) {K : Set (Z × X)} (hk : IsCompact K)
    (hn : ∀ p ∈ K, π p.2 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ s : ℝ, 0 < s → s * c ≤ ‖π (s • p.2)‖ := by
  obtain ⟨c,hc,hl⟩ := hk.exists_forall_le'
    (f := fun p => ‖π p.2‖) (π.continuous.comp continuous_snd).norm.continuousOn
    (fun p hp => norm_pos_iff.mpr (hn p hp))
  refine ⟨c,hc,?_⟩
  intro p hp s hr
  rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (hl p hp) hr.le

omit [NormedSpace ℝ Z] in
lemma boundedProjection {d : ℕ} (π : E N →L[ℝ] E d)
    (hn : ∀ p ∈ Ω, π p.2 ≠ 0) {χ : E d → ℂ} (hc : FrequencyCutoff χ)
    (h : ∀ u, σ u ≠ 0 → χ (π u) ≠ 0) : BoundedOnRays Ω σ := by
  intro K hs hk
  obtain ⟨c,hc',hl⟩ := lowerProjection π hk (fun p hp => hn p (hs hp))
  obtain ⟨C,hC⟩ := cutoffBound hc
  refine ⟨C/c,?_⟩
  intro p hp s hpos hne
  exact (le_div_iff₀ hc').mpr ((hl p hp s hpos).trans (hC _ (h _ hne)))

lemma ordinary (h : PhaseCone Ω) (hc : FrequencyCutoff σ) : Allowed Ω σ :=
  ⟨hc.1,hc.2.2,boundedProjection (ContinuousLinearMap.id ℝ (E N))
    (fun p hp => (h.2 p hp).1) hc (fun _ h => h)⟩

def joint (L : Coordinates n k y) (χ : E n → ℂ) (ψ : E k → ℂ) (t : E (n+k+y)) :=
  χ (L t).1 * ψ (L t).2.1

lemma jointAllowed {L : Coordinates n k y} {b : E y} {S e Λ}
    (h : Data P Q L b S e Λ) {χ : E n → ℂ} {ψ : E k → ℂ}
    (hc : FrequencyCutoff χ) (hp : FrequencyCutoff ψ) : Allowed S (joint L χ ψ) := by
  let π := (ContinuousLinearMap.fst ℝ (E n) (E k × E y)).comp L.toContinuousLinearMap
  refine ⟨(hc.1.comp L.contDiff.fst).mul (hp.1.comp L.contDiff.snd.fst),?_,
    boundedProjection π (fun p hv => (P.rep.2.1.1.1.2 _ (h.legs p hv).1).1)
      hc (fun _ hn => left_ne_zero_of_mul hn)⟩
  have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have t₁ : Tendsto (fun u => (L u).1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto.comp t
  have t₂ : Tendsto (fun u => (L u).2.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp t)
  filter_upwards [t₁.eventually hc.2.2,t₂.eventually hp.2.2] with u hu hv
  exact (congrArg₂ (· * ·) hu hv).trans (one_mul _)

omit [NormedSpace ℝ Z] in
lemma difference (hs : Allowed Ω σ) (ht : Allowed Ω τ) :
    BoundedOnRays Ω (σ - τ) ∧ ∀ᶠ u in 𝓝 0, (σ - τ) u = 0 := by
  constructor
  · intro K hu hk
    obtain ⟨A,ha⟩ := hs.bounded K hu hk
    obtain ⟨B,hb⟩ := ht.bounded K hu hk
    refine ⟨max A B,?_⟩
    intro p hp s hr he
    by_cases hz : σ (s • p.2) = 0
    · exact le_max_of_le_right (hb p hp s hr (fun h => he (by simp [hz,h])))
    exact le_max_of_le_left (ha p hp s hr hz)
  · filter_upwards [hs.one,ht.one] with u hu hv
    simp [hu,hv]

/-- A common compact support after rescaling. Either the profile or the
amplitude must vanish near zero to stay in the open phase cone. -/
lemma support (h : PhaseCone Ω) (ha : angularLocalization Ω a)
    (hb : BoundedOnRays Ω σ) (hz : ∀ᶠ u in 𝓝 0, σ u = 0) :
    ∃ K ⊆ Ω, IsCompact K ∧ ∀ R : ℝ, 0 < R → ∀ p : Z × E N,
      a (p.1,R • p.2) ≠ 0 → σ p.2 ≠ 0 → p ∈ K := by
  obtain ⟨A,hA,hs,hl⟩ := ha
  obtain ⟨C,hC⟩ := hb A hs hA
  let F := fun q : (Z × E N) × ℝ => (q.1.1,q.2 • q.1.2)
  have hk := (hA.prod (isCompact_Icc (a := (0:ℝ)) (b := C))).image
    (show Continuous F by unfold F; fun_prop)
  refine ⟨_,?_,hk.inter_right ((isClosed_tsupport σ).preimage continuous_snd),?_⟩
  · rintro _ ⟨⟨⟨p,s⟩,⟨hp,hs'⟩,rfl⟩,hu⟩
    have hn : 0 < s := by
      apply lt_of_le_of_ne hs'.1
      rintro rfl
      apply (notMem_tsupport_iff_eventuallyEq.mpr hz)
      simpa [F] using hu
    exact (h.2 p (hs hp)).2 s hn
  intro R hr p hp hu
  have hn : p.2 ≠ 0 := fun he => hu (he.symm ▸ hz.self_of_nhds)
  have hd : direction p ∈ A := by
    rw [← directionScale p R hr]
    exact hl _ (subset_tsupport _ hp) (smul_ne_zero hr.ne' hn)
  have hnorm := norm_pos_iff.mpr hn
  have eq : ‖p.2‖ • (direction p).2 = p.2 := smul_inv_smul₀ hnorm.ne' _
  exact ⟨⟨(direction p,‖p.2‖),⟨hd,hnorm.le,hC _ hd _ hnorm (by rwa [eq])⟩,
    Prod.ext rfl eq⟩,subset_tsupport _ hu⟩

variable [FiniteDimensional ℝ Z] in
lemma differential (h : IsCleanPhase Ω φ e Γ) {p : Z × E N} (hp : p ∈ Ω) :
    fderiv ℝ φ p ≠ 0 := by
  intro hz
  have hc : p ∈ criticalSet Ω φ := ⟨hp, fun i => by simp [phasePartial,hz]⟩
  have hm : phaseLift φ p ∈ Γ := h.2.2.1 ▸ Set.mem_image_of_mem _ hc
  apply (h.2.2.2.1 _ hm).1
  rw [baseEq h.1 hp,hz,ContinuousLinearMap.zero_comp]

def amplitude (a : Z × E N → ℂ) (μ R : ℝ) (σ : E N → ℂ) (v : Z → ℂ)
    (p : Z × E N) := renorm a μ R p * (σ p.2 * v p.1)

lemma renormSmooth (ha : phaseSymbol Set.univ μ a) (R : ℝ) :
    ContDiff ℝ ∞ (renorm a μ R) := by
  have hs := ha.1
  rw [Set.univ_prod_univ,contDiffOn_univ] at hs
  exact contDiff_const.smul (hs.comp (dil Z N R).contDiff)

lemma ampSmooth (ha : phaseSymbol Set.univ μ a) (hs : ContDiff ℝ ∞ σ)
    {v : Z → ℂ} (hv : ContDiff ℝ ∞ v) (R : ℝ) :
    ContDiff ℝ ∞ (amplitude a μ R σ v) :=
  (renormSmooth ha R).mul ((hs.comp contDiff_snd).mul (hv.comp contDiff_fst))

lemma ampSupport {v : Z → ℂ} {R : ℝ} {K : Set (Z × E N)} (hk : IsCompact K)
    (hs : ∀ p : Z × E N, a (p.1,R • p.2) ≠ 0 → σ p.2 ≠ 0 → p ∈ K) :
    tsupport (amplitude a μ R σ v) ⊆ K := by
  apply closure_minimal _ hk.isClosed
  intro p hp
  change (R ^ (-μ) : ℝ) • a (p.1,R • p.2) * (σ p.2 * v p.1) ≠ 0 at hp
  exact hs p (fun he => hp (by rw [he,smul_zero,zero_mul]))
    (fun he => hp (by rw [he,zero_mul,mul_zero]))

lemma waveRegular {g : Z × E N → ℂ} (h : IsPhase Ω φ)
    (hg : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ Ω) (R : ℝ) :
    ContDiff ℝ ∞ (waveAmp φ R g) ∧ tsupport (waveAmp φ R g) ⊆ tsupport g := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,tsupport_mul_subset_right⟩
  intro p
  by_cases hp : p ∈ tsupport g
  · have hφ := h.2.1.contDiffAt (h.1.1.mem_nhds (ht hp))
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hφ)).cexp.mul
      hg.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (show p ∉ tsupport (waveAmp φ R g) from fun h' => hp (tsupport_mul_subset_right h')))

variable [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]

lemma ibp (h : IsCleanPhase Ω φ e Γ) (ha : phaseSymbol Set.univ μ a)
    {K : Set (Z × E N)} (hk : IsCompact K) (hu : K ⊆ Ω)
    (hs : ContDiff ℝ ∞ σ) {v : Z → ℂ} (hv : ContDiff ℝ ∞ v)
    (ht : ∀ R : ℝ, 1 ≤ R → tsupport (amplitude a μ R σ v) ⊆ K)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖∫ p, waveAmp φ R (amplitude a μ R σ v) p ∂volume.prod volume‖ ≤ C * (R ^ m)⁻¹ := by
  let A := Set.Ici (1:ℝ)
  have hφ := h.1
  have hc := hφ.2.1.fderiv_of_isOpen hφ.1.1 (m := ∞) (by simp)
  obtain ⟨c,hpos,hl⟩ := hk.exists_forall_le' (hc.continuousOn.norm.mono hu)
    (fun p hp => norm_pos_iff.mpr (differential h (hu hp)))
  have hz : phaseSymbol (⊤ : Opens Z) μ a := ha
  have hj := rescaledJets hz hk (fun p hp => ⟨trivial,(hφ.1.2 _ (hu hp)).1⟩)
    (symbolRays hz hk (fun _ _ => ⟨trivial,trivial⟩)) (r := fun r : A => r.val)
    (fun r => r.property) m
  have hg : ContDiff ℝ ∞ (fun p : Z × E N => σ p.2 * v p.1) :=
    (hs.comp contDiff_snd).mul (hv.comp contDiff_fst)
  obtain ⟨B,hB⟩ := jets.common (mulJets (fun i => renormSmooth ha _) (fun _ => hg) hj
    (fixedJets hk hg))
  have hpn (j : ℕ) := hk.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ j φ) (fun p hp =>
      (((hφ.2.1.contDiffAt (hφ.1.1.mem_nhds (hu hp))).iteratedFDeriv_right (m := ∞)
        (by simp)).continuousAt.continuousWithinAt))
  choose D hD using hpn
  let M := ∑ j ∈ Finset.range (m+2), |D j|
  obtain ⟨C,hC,he⟩ := Shells.uniformIBP (volume.prod volume) hk m c (max M B) hpos
  refine ⟨C,hC,?_⟩
  intro R hr
  refine he φ _ Ω hφ.1.1 hφ.2.1 (ampSmooth ha hs hv R) (ht R hr) ?_ R hr
  intro p hp
  have hp' := ht R hr hp
  refine ⟨hu hp',hl p hp',?_,fun j hj => le_max_of_le_right (hB ⟨R,hr⟩ p hp' j hj)⟩
  intro j hj
  exact le_max_of_le_left ((hD j p hp').trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |D k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))))

def pairing (φ : Z × E N → ℝ) (a : Z × E N → ℂ) (σ : E N → ℂ)
    (ε : ℝ) (v : Z → ℂ) :=
  ∫ x, phaseCutoffKernel φ a σ ε x * v x

lemma rescale (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ μ a)
    (hs : ContDiff ℝ ∞ σ) {v : Z → ℂ} (hv : ContDiff ℝ ∞ v)
    {R : ℝ} (hr : 0 < R) {K : Set (Z × E N)} (hk : IsCompact K)
    (hu : K ⊆ Ω) (ht : tsupport (amplitude a μ R σ v) ⊆ K) :
    pairing φ a σ R⁻¹ v = phaseFactor (finrank ℝ Z) N * ↑(R ^ N * R ^ μ : ℝ) *
      ∫ p, waveAmp φ R (amplitude a μ R σ v) p ∂volume.prod volume := by
  let B := amplitude a μ R σ v
  have hw := waveRegular h (ampSmooth ha hs hv R) (ht.trans hu) R
  have hg : HasCompactSupport (waveAmp φ R B) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (hw.2.trans ht)
  rw [pairing,integral_prod _ (hw.1.continuous.integrable_of_hasCompactSupport hg),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let G := fun t : E N => Complex.exp (Complex.I * ↑(φ (x,t))) * (a (x,t) * σ (R⁻¹ • t))
  have eq : (∫ t, G t) = (R ^ N : ℝ) • ∫ u, G (R • u) := by
    simpa [smul_inv_smul₀ hr.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun u => G (R • u)) hr.le
  change phaseFactor (finrank ℝ Z) N * (∫ t, G t) * v x = _
  rw [eq,Complex.real_smul,← integral_const_mul,← integral_const_mul,
    ← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have eb : B (x,u) = (R ^ (-μ) : ℝ) • (a (x,R • u) * (σ u * v x)) :=
    smul_mul_assoc (R ^ (-μ) : ℝ) (a (x,R • u)) (σ u * v x)
  change _ = _ * (Complex.exp (Complex.I * R * ↑(φ (x,u))) * B (x,u))
  rw [eb]
  simp only [G,inv_smul_smul₀ hr.ne']
  by_cases hz : a (x,R • u) * (σ u * v x) = 0
  · rw [hz,smul_zero,mul_zero,mul_zero]
    simp only [mul_eq_zero] at hz
    rcases hz with hz|hz|hz <;> simp [hz]
  have hm : (x,u) ∈ tsupport B :=
    subset_tsupport _ (show B (x,u) ≠ 0 by
      rw [eb]
      exact smul_ne_zero (Real.rpow_pos_of_pos hr _).ne' hz)
  rw [h.2.2 (x,u) (hu (ht hm)) R hr,Complex.ofReal_mul,← mul_assoc Complex.I,
    Complex.real_smul,Real.rpow_neg hr.le,Complex.ofReal_inv,Complex.ofReal_mul]
  have hn : ((R ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hr μ).ne'
  field_simp

lemma decay (h : IsCleanPhase Ω φ e Γ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hs : ContDiff ℝ ∞ σ) (hb : BoundedOnRays Ω σ)
    (hz : ∀ᶠ t in 𝓝 0, σ t = 0) {v : Z → ℂ} (hv : ContDiff ℝ ∞ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ‖pairing φ a σ R⁻¹ v‖ ≤ C * R⁻¹ := by
  obtain ⟨K,hu,hk,hK⟩ := support h.1.1 hl hb hz
  have ht (R : ℝ) (hr : 1 ≤ R) : tsupport (amplitude a μ R σ v) ⊆ K :=
    ampSupport hk (hK R (zero_lt_one.trans_le hr))
  obtain ⟨m,hm⟩ := exists_nat_gt ((N:ℝ) + μ + 0 + 1)
  obtain ⟨C,hC,he⟩ := ibp h ha hk hu hs hv ht m
  refine ⟨‖phaseFactor (finrank ℝ Z) N‖ * C,by positivity,?_⟩
  intro R hr
  have hpos := zero_lt_one.trans_le hr
  have b := FioLimits.powers (N := N) (M := m) (s := μ) hr 0 (by simpa using hm.le)
  rw [pow_zero,mul_one] at b
  rw [rescale h.1 ha hs hv hpos hk hu (ht R hr),norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (he R hr) (by positivity :
    0 ≤ ‖phaseFactor (finrank ℝ Z) N‖ * (R ^ N * R ^ μ))).trans
  convert mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg (phaseFactor (finrank ℝ Z) N)) hC) using 1
  ring

def lowZero (a : Z × E N → ℂ) : Prop := ∀ᶠ t in 𝓝 0, ∀ z, a (z,t) = 0

def integrand (φ : Z × E N → ℝ) (a : Z × E N → ℂ) (σ : E N → ℂ)
    (ε : ℝ) (p : Z × E N) :=
  Complex.exp (Complex.I * ↑(φ p)) * (a p * σ (ε • p.2))

omit [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
    [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma regular (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hz : lowZero a) (hs : Allowed Ω σ)
    {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ ∞ (integrand φ a σ ε) ∧ HasCompactSupport (integrand φ a σ ε) := by
  classical
  let b := fun t : E N => if ∀ z, a (z,t) = 0 then 0 else σ (ε • t)
  have hb : BoundedOnRays Ω b := by
    intro K hu hk
    obtain ⟨C,hC⟩ := hs.bounded K hu hk
    refine ⟨C/ε,?_⟩
    intro p hp s hr hn
    apply (le_div_iff₀ he).mpr
    rw [mul_comm]
    apply hC _ hp _ (mul_pos he hr)
    rw [mul_smul]
    exact fun h' => hn (by simp [b,h'])
  have bz : ∀ᶠ t in 𝓝 0, b t = 0 := by
    filter_upwards [hz] with t ht
    exact ite_eq_left ht
  obtain ⟨K,hu,hk,hsup⟩ := support h.1 hl hb bz
  let g := fun p : Z × E N => a p * σ (ε • p.2)
  have ht : tsupport g ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    change a p * σ (ε • p.2) ≠ 0 at hp
    have hn := left_ne_zero_of_mul hp
    apply hsup 1 zero_lt_one p
    · simpa using hn
    · simpa only [b,ite_eq_right (show ¬ ∀ z, a (z,p.2) = 0 from fun e => hn (e p.1))]
        using right_ne_zero_of_mul hp
  have hg : ContDiff ℝ ∞ g := by
    have h' := ha.1
    rw [Set.univ_prod_univ,contDiffOn_univ] at h'
    exact h'.mul (hs.smooth.comp ((contDiff_const (c := ε)).smul contDiff_snd))
  obtain ⟨hr,ht'⟩ := waveRegular h hg (ht.trans hu) 1
  have eq : integrand φ a σ ε = waveAmp φ 1 g := by
    funext p
    simp [integrand,waveAmp,g]
  rw [eq]
  exact ⟨hr,hk.of_isClosed_subset (isClosed_tsupport _) (ht'.trans ht)⟩

omit [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma kernelSmooth (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hz : lowZero a) (hs : Allowed Ω σ)
    {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ ∞ (phaseCutoffKernel φ a σ ε) := by
  obtain ⟨hr,hc⟩ := regular h ha hl hz hs he
  exact contDiff_const.mul (integrateSmooth volume hr hc)

lemma pairingSub (h : IsPhase Ω φ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hz : lowZero a) (hs : Allowed Ω σ) (ht : Allowed Ω τ)
    {ε : ℝ} (he : 0 < ε) {v : Z → ℂ} (hv : Continuous v) (hc : HasCompactSupport v) :
    pairing φ a σ ε v - pairing φ a τ ε v = pairing φ a (σ - τ) ε v := by
  have hi (χ) (hh : Allowed Ω χ) :
      Integrable (fun x => phaseCutoffKernel φ a χ ε x * v x) :=
    ((kernelSmooth h ha hl hz hh he).continuous.mul hv).integrable_of_hasCompactSupport hc.mul_left
  have hf (χ) (hh : Allowed Ω χ) (x : Z) :
      Integrable (fun t => integrand φ a χ ε (x,t)) :=
    sliceInt volume (regular h ha hl hz hh he).1.continuous (regular h ha hl hz hh he).2 x
  rw [pairing,pairing,pairing,← integral_sub (hi σ hs) (hi τ ht)]
  apply integral_congr_ae
  filter_upwards with x
  change phaseFactor (finrank ℝ Z) N * (∫ t, integrand φ a σ ε (x,t)) * v x -
    phaseFactor (finrank ℝ Z) N * (∫ t, integrand φ a τ ε (x,t)) * v x = _
  rw [← sub_mul,← mul_sub,← integral_sub (hf σ hs x) (hf τ ht x)]
  simp only [integrand,phaseCutoffKernel,euclideanVolume,Pi.sub_apply,mul_sub]

/-- The comparison is for the clean phase itself, including positive excess.
After pairing, the full gradient cannot vanish at a critical point. -/
theorem replaceCutoff (h : IsCleanPhase Ω φ e Γ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hz : lowZero a) (hs : Allowed Ω σ) (ht : Allowed Ω τ)
    {v : Z → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Tendsto (fun ε => pairing φ a σ ε v - pairing φ a τ ε v) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hb,hn⟩ := difference hs ht
  obtain ⟨C,_,he⟩ := decay h ha hl (hs.smooth.sub ht.smooth) hb hn hv
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ε hp hu
  change 0 < ε at hp
  rw [pairingSub h.1 ha hl hz hs ht hp hv.continuous hc]
  simpa only [inv_inv] using! he ε⁻¹ ((one_le_inv₀ hp).mpr hu)

theorem replaceSum {l : ℕ} {b : Fin l → Z × E N → ℂ}
    (h : IsCleanPhase Ω φ e Γ) (ha : ∀ i, phaseSymbol Set.univ μ (b i))
    (hl : ∀ i, angularLocalization Ω (b i)) (hz : ∀ i, lowZero (b i))
    (hs : Allowed Ω σ) (ht : Allowed Ω τ)
    {v : Z → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {r : Z → ℂ} (hr : Continuous r) {c : ℂ}
    (lim : Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel φ (b i) τ ε z) * v z)
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel φ (b i) σ ε z) * v z)
      (𝓝[>] 0) (𝓝 c) := by
  have each (i : Fin l) := replaceCutoff h (ha i) (hl i) (hz i) hs ht hv hc
  have sum : Tendsto (fun ε => ∑ i, (pairing φ (b i) σ ε v - pairing φ (b i) τ ε v))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => each i)
  have eq (χ) (hh : Allowed Ω χ) (ε : ℝ) (he : 0 < ε) :
      (∫ z, (r z + ∑ i, phaseCutoffKernel φ (b i) χ ε z) * v z) =
        (∫ z, r z * v z) + ∑ i, pairing φ (b i) χ ε v := by
    have hi (i : Fin l) : Integrable (fun z => phaseCutoffKernel φ (b i) χ ε z * v z) :=
      ((kernelSmooth h.1 (ha i) (hl i) (hz i) hh he).continuous.mul hv.continuous
        ).integrable_of_hasCompactSupport hc.mul_left
    simp only [add_mul,Finset.sum_mul,pairing]
    have hi₀ : Integrable (fun z => r z * v z) := (hr.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_left
    rw [integral_add hi₀
      (integrable_finsetSum Finset.univ (fun i _ => hi i)),integral_finsetSum Finset.univ (fun i _ => hi i)]
  have res := lim.add sum
  rw [add_zero] at res
  apply res.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [eq τ ht ε he,eq σ hs ε he,Finset.sum_sub_distrib]
  abel

lemma productLow (L : Coordinates n k y) (b : E y) {χ : E (n+k+y) → ℂ}
    (hχ : SymbolCutoff χ) (ψ : Point x w n k y → ℂ) :
    lowZero (product P Q L b χ ψ) := by
  filter_upwards [hχ.2.1] with t ht
  intro z
  simp [product,ht]

def JointComparison : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ → ∀ K, CutLimit P Q K →
    ∀ l : ℕ, ∀ ψ : Fin l → Point x w n k y → ℂ,
      (∀ i, Window S (ψ i)) →
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) →
      ∀ χ, SymbolCutoff χ → ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧
        ∃ α β, FrequencyCutoff α ∧ FrequencyCutoff β ∧ ∀ v : RectangleTest U W,
          Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel (combined L b P.φ Q.φ)
            (product P Q L b χ (ψ i)) (joint L α β) ε z) * v z) (𝓝[>] 0) (𝓝 (K v))

theorem regularizationOfJoint (hj : JointComparison) : Regularization := by
  intro x y w n k U V W P Q L b S e Λ h K hk l ψ hw hm χ hχ
  obtain ⟨r,hr,α,β,hα,hβ,lim⟩ := hj P Q L b S e Λ h K hk l ψ hw hm χ hχ
  refine ⟨r,hr,?_⟩
  intro τ hτ v
  obtain ⟨hc,ha⟩ := cleanProduct_conditional P Q L b S e Λ h
  have : (volume : Measure (E x × E w)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  exact replaceSum hc (fun i => (ha χ (ψ i) hχ (hw i)).1.1)
    (fun i => (ha χ (ψ i) hχ (hw i)).2) (fun i => productLow P Q L b hχ (ψ i))
    (ordinary h.cone hτ) (jointAllowed P Q h hα hβ) v.contDiff v.hasCompactSupport
    hr.continuous (lim v)

variable (L : Coordinates n k y) (b : E y) (χ : E (n+k+y) → ℂ)
    (ψ : Point x w n k y → ℂ) (α : E n → ℂ) (β : E k → ℂ)
    (ε : ℝ) (z : E x × E w)

def physical (u : Block n k y) :=
  let t := L.symm (encode b u)
  Complex.exp (Complex.I * ↑(P.φ ((z.1,u.2.2),u.1) + Q.φ ((u.2.2,z.2),u.2.1))) *
    (χ t * ψ (z,t) * P.a ((z.1,u.2.2),u.1) * Q.a ((u.2.2,z.2),u.2.1) *
      (α (ε • u.1) * β (ε • u.2.1)))

def pulled (u : Block n k y) :=
  integrand (combined L b P.φ Q.φ) (product P Q L b χ ψ) (joint L α β) ε (z,L.symm u)

lemma pull_eq (u : Block n k y) :
    pulled P Q L b χ ψ α β ε z u =
      ((radius u ^ y)⁻¹ : ℝ) • physical P Q L b χ ψ α β ε z (decode b u) := by
  have aux : encode b (decode b u) = u ∨ (radius u ^ y)⁻¹ = 0 := by
    rcases (Real.sqrt_nonneg (‖u.1‖^2 + ‖u.2.1‖^2)).eq_or_lt with hz|hp
    · change 0 = radius u at hz
      by_cases hy : y = 0
      · subst y
        left
        exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      · right
        rw [← hz,zero_pow hy,inv_zero]
    · exact Or.inl (Matching.change b u hp).2.1
  simp only [pulled,integrand,combined,left,right,product,joint,map_smul,L.apply_symm_apply,
    Prod.smul_fst,Prod.smul_snd,physical,Complex.real_smul]
  rcases aux with h|h
  · rw [h]
    simp only [decode]
    ring
  · simp [h]

lemma middle (hχ : SymbolCutoff χ) (θ : E n) (η : E k) :
    (∫ v : E y, pulled P Q L b χ ψ α β ε z (θ,η,v)) =
      ∫ t : E y, physical P Q L b χ ψ α β ε z (θ,η,t) := by
  let R := radius (θ,η,(0:E y))
  let f := fun t => physical P Q L b χ ψ α β ε z (θ,η,t)
  simp only [pull_eq]
  change (∫ v : E y, (R ^ y)⁻¹ • f (b + R⁻¹ • v)) = ∫ t, f t
  rw [integral_smul]
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E y))
    (fun t => f (b+t)) hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, E,integral_add_left_eq_self] at hs
  rw [hs]
  rcases hr.eq_or_lt with hz|hp
  · have ht : ‖θ‖ ^ 2 + ‖η‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hz.symm
    have hθ : θ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖η‖])
    have hη : η = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖θ‖])
    have hf : f = 0 := by
      funext t
      have enc : encode b (θ,η,t) = 0 := by simp [encode,radius,hθ,hη]
      simp [f,physical,enc,hχ.2.1.self_of_nhds]
    simp [hf]
  · exact inv_smul_smul₀ (pow_ne_zero y hp.ne') _

theorem physicalKernel {S e Λ} (h : Data P Q L b S e Λ) (hχ : SymbolCutoff χ)
    (hw : Window S ψ) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (he : 0 < ε) :
    phaseCutoffKernel (combined L b P.φ Q.φ) (product P Q L b χ ψ) (joint L α β) ε z =
      phaseFactor (x+w) (n+k+y) *
        ∫ θ, ∫ η, ∫ t, physical P Q L b χ ψ α β ε z (θ,η,t) := by
  obtain ⟨hc,hp⟩ := cleanProduct_conditional P Q L b S e Λ h
  obtain ⟨hs,hl⟩ := hp χ ψ hχ hw
  obtain ⟨hf,hk⟩ := regular hc.1 hs.1 hl (productLow P Q L b hχ ψ)
    (jointAllowed P Q h ha hb) he
  let g := pulled P Q L b χ ψ α β ε z
  have cg : Continuous g := hf.continuous.comp (continuous_const.prodMk L.symm.continuous)
  have kg : HasCompactSupport g :=
    (sliceSupport hk.isCompact Set.Subset.rfl z).comp_homeomorph L.symm.toHomeomorph
  have eq := h.volume.integral_comp L.toHomeomorph.toMeasurableEquiv.measurableEmbedding g
  simp only [g,pulled,L.symm_apply_apply] at eq
  unfold phaseCutoffKernel
  rw [show finrank ℝ (E x × E w) = x+w by simp [finrank_prod,E]]
  congr 1
  refine eq.trans ?_
  change (∫ u, g u ∂(volume.prod volume)) = _
  rw [integral_prod _ (cg.integrable_of_hasCompactSupport kg)]
  apply integral_congr_ae
  filter_upwards with θ
  change (∫ u, g (θ,u) ∂(volume.prod volume)) = _
  rw [integral_prod _ (sliceInt (volume.prod volume) cg kg θ)]
  exact integral_congr_ae (Eventually.of_forall (middle P Q L b χ ψ α β ε z hχ θ))

def PhysicalComparison : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ → ∀ K, CutLimit P Q K →
    ∀ l : ℕ, ∀ ψ : Fin l → Point x w n k y → ℂ,
      (∀ i, Window S (ψ i)) →
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) →
      ∀ χ, SymbolCutoff χ → ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧
        ∃ α β, FrequencyCutoff α ∧ FrequencyCutoff β ∧ ∀ v : RectangleTest U W,
          Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseFactor (x+w) (n+k+y) *
            (∫ θ, ∫ η, ∫ t, physical P Q L b χ (ψ i) α β ε z (θ,η,t))) * v z)
              (𝓝[>] 0) (𝓝 (K v))

theorem regularizationOfPhysical (hp : PhysicalComparison) : Regularization := by
  apply regularizationOfJoint
  intro x y w n k U V W P Q L b S e Λ h K hk l ψ hw hm χ hχ
  obtain ⟨r,hr,α,β,hα,hβ,lim⟩ := hp P Q L b S e Λ h K hk l ψ hw hm χ hχ
  refine ⟨r,hr,α,β,hα,hβ,?_⟩
  intro v
  apply (lim v).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply integral_congr_ae
  filter_upwards with z
  have eq (i) := physicalKernel P Q L b χ (ψ i) α β ε z h hχ (hw i) hα hβ he
  simp only [eq]

end Regularizers
namespace Limit

/-- To control all radii, run a geometric sequence starting at each
radius. Fixed-ratio comparisons identify all the resulting limits. -/
lemma dyadic (F : ℝ → ℂ) {C : ℝ}
    (step : ∀ r : ℝ, 0 < r → r ≤ 1 → dist (F r) (F (r * (1/2))) ≤ C * r)
    (compare : ∀ r : ℝ, 0 < r →
      Tendsto (fun t => F (r*t) - F t) (𝓝[>] 0) (𝓝 0)) :
    ∃ c, Tendsto F (𝓝[>] 0) (𝓝 c) := by
  let u (n : ℕ) := (1/2 : ℝ)^n
  have hu (n) : 0 < u n := by unfold u; positivity
  have hle (n) : u n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd (n) : dist (F (u n)) (F (u (n+1))) ≤ C * (1/2)^n := by
    simpa only [u,pow_succ] using step _ (hu n) (hle n)
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) C (by norm_num) hd)
  have ht : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num),Eventually.of_forall hu⟩
  refine ⟨c,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have lim : Tendsto (fun r : ℝ => C*r/(1-1/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => C*r/(1-1/2)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hb
  change 0 < r at hr
  have hlim : Tendsto (fun n => F (r * u n)) atTop (𝓝 c) := by
    simpa [Function.comp_def] using ((compare r hr).comp ht).add hc
  have hh (n) : dist (F (r*u n)) (F (r*u (n+1))) ≤ C*r*(1/2)^n := by
    simpa only [u,pow_succ,mul_assoc] using step (r*u n) (mul_pos hr (hu n))
      ((mul_le_of_le_one_left (hu n).le hb).trans (hle n))
  simpa [u] using dist_le_of_le_geometric_of_tendsto₀ (1/2) (C*r) (by norm_num) hh hlim

lemma continuousLimit {d : ℕ} {O : Opens (E d)}
    (g : ℝ → TestSpace O →L[ℂ] ℂ) (f : TestSpace O → ℂ)
    (h : ∀ v, Tendsto (fun r => g r v) (𝓝[>] 0) (𝓝 (f v))) :
    ∃ J : TestSpace O →L[ℂ] ℂ, ∀ v, J v = f v := by
  let T : TestSpace O →ₗ[ℂ] ℂ := linearMapOfTendsto f (fun r => (g r).toLinearMap)
    (tendsto_pi_nhds.mpr h)
  have ht : Continuous T := by
    apply (TestFunction.continuous_iff_continuous_comp T).mpr
    intro K hk
    obtain ⟨_,hm,_,hc,_⟩ := P102.U4.fixedSupportFrechet d ℂ K
    have : (uniformity (P102.U4.FixedSupport d ℂ K)).IsCountablyGenerated :=
      IsUniformAddGroup.uniformity_countably_generated
    have : BaireSpace (P102.U4.FixedSupport d ℂ K) := BaireSpace.of_completelyPseudoMetrizable
    let i : P102.U4.FixedSupport d ℂ K →L[ℂ] TestSpace O := TestFunction.ofSupportedInCLM ℂ hk
    have lim : Tendsto (fun r v => ((g r).comp i) v) (𝓝[>] 0) (𝓝 (f ∘ i)) :=
      tendsto_pi_nhds.mpr fun v => h (i v)
    exact (continuousLinearMapOfTendsto (fun r => (g r).comp i) lim).continuous
  exact ⟨⟨T,ht⟩,fun _ => rfl⟩

variable {x w : ℕ} {U : Opens (E x)} {W : Opens (E w)}

open _root_.JointExpansions.AN19.Composition.Dyadic (scale zoom increment block complement)

lemma scalePos (i) : 0 < scale i := by unfold scale; positivity

lemma scaleLimit : Tendsto scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num),Eventually.of_forall scalePos⟩

theorem extend (F : ℝ → E x × E w → ℂ) (hs : ∀ r, 0 < r → Continuous (F r))
    (hp : ∀ v : RectangleTest U W, ∃ c, Tendsto (fun r => ∫ z, F r z * v z)
      (𝓝[>] 0) (𝓝 c))
    (K : RectangleTest U W →L[ℂ] ℂ)
    (ht : ∀ v u, Tendsto (fun r => ∫ z, F (scale r) z * productTest v u z)
      atTop (𝓝 (K (productTest v u)))) :
    ∀ v : RectangleTest U W, Tendsto (fun r => ∫ z, F r z * v z)
      (𝓝[>] 0) (𝓝 (K v)) := by
  choose c hc using hp
  let g : ℝ → RectangleTest U W →L[ℂ] ℂ := fun r =>
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume (F r)
  have hg (v : RectangleTest U W) : Tendsto (fun r => g r v) (𝓝[>] 0) (𝓝 (c v)) := by
    apply (hc v).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    unfold g
    rw [TestFunction.integralAgainstBilinCLM_eq_integral
      ((hs r hr).locallyIntegrable.locallyIntegrableOn _)]
    rfl
  obtain ⟨J,hJ⟩ := continuousLimit (fun r => (g r).comp KernelPairing.expand)
    (c ∘ KernelPairing.expand) (fun v => hg _)
  have eq (v : RectangleTest U W) : J (KernelPairing.flatten v) = c v := by
    rw [hJ,Function.comp_apply,KernelPairing.expand_flatten]
  have he : K = J.comp KernelPairing.flatten :=
    KernelPairing.rectangle_ext _ _ fun v u => (tendsto_nhds_unique (ht v u)
      ((hc (productTest v u)).comp scaleLimit)).trans (eq _).symm
  intro v
  rw [he,ContinuousLinearMap.comp_apply,eq]
  exact hc v

open Regularizers
section Clean
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N e : ℕ}
    {Ω : Set (Z × E N)} {a : Z × E N → ℂ} {φ : Z × E N → ℝ}
    {μ : ℝ} {Γ : Set (Mixed.Cot Z)} {σ : E N → ℂ}

omit [NormedSpace ℝ Z] in
lemma dilate (hs : Allowed Ω σ) {r : ℝ} (hr : 0 < r) :
    Allowed Ω (fun u => σ (r • u)) := by
  refine ⟨hs.smooth.comp ((contDiff_const (c := r)).smul (contDiff_id (E := E N))),?_,?_⟩
  · have ht : Tendsto (fun u : E N => r • u) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u : E N => r • u) by fun_prop).tendsto 0
    exact ht.eventually hs.one
  intro K hu hk
  obtain ⟨C,hC⟩ := hs.bounded K hu hk
  refine ⟨C / r,?_⟩
  intro p hp s ht hne
  rw [le_div_iff₀ hr,mul_comm]
  exact hC p hp (r*s) (mul_pos hr ht) (by rwa [mul_smul])

variable [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
    [Measure.IsAddHaarMeasure (volume : Measure Z)]

lemma cleanLimit (h : IsCleanPhase Ω φ e Γ) (ha : phaseSymbol Set.univ μ a)
    (hl : angularLocalization Ω a) (hz : lowZero a) (hs : Allowed Ω σ)
    {v : Z → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ c, Tendsto (fun ε => pairing φ a σ ε v) (𝓝[>] 0) (𝓝 c) := by
  have ht := dilate hs (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨hb,hn⟩ := difference hs ht
  obtain ⟨C,_,he⟩ := decay h ha hl (hs.smooth.sub ht.smooth) hb hn hv
  have eq (r t : ℝ) : pairing φ a (fun u => σ (r • u)) t v =
      pairing φ a σ (r*t) v := by simp only [pairing,phaseCutoffKernel,mul_smul]
  apply dyadic _ (C := C)
  · intro r hr hu
    rw [dist_eq_norm,mul_comm r,← eq, pairingSub h.1 ha hl hz hs ht hr hv.continuous hc]
    simpa only [inv_inv] using! he r⁻¹ ((one_le_inv₀ hr).mpr hu)
  · intro r hr
    simp_rw [← eq r]
    exact replaceCutoff h ha hl hz (dilate hs hr) hs hv hc

end Clean

variable {y n k : ℕ} {V : Opens (E y)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)

/-- It suffices to prove the comparison on tensor products of tests. -/
def TensorComparison : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ → ∀ K, CutLimit P Q K →
    ∀ l : ℕ, ∀ ψ : Fin l → Point x w n k y → ℂ,
      (∀ i, Window S (ψ i)) →
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) →
      ∀ χ, SymbolCutoff χ → ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧
        ∃ α β, FrequencyCutoff α ∧ FrequencyCutoff β ∧ ∀ v u,
          Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseFactor (x+w) (n+k+y) *
            (∫ θ, ∫ η, ∫ t, physical P Q L b χ (ψ i) α β (scale ε) z (θ,η,t))) * productTest v u z)
              atTop (𝓝 (K (productTest v u)))

theorem regularizationOfTensor (ht : TensorComparison) : Regularization := by
  apply regularizationOfJoint
  intro x y w n k U V W P Q L b S e Λ h K hk l ψ hw hm χ hχ
  obtain ⟨r,hr,α,β,hα,hβ,lim⟩ := ht P Q L b S e Λ h K hk l ψ hw hm χ hχ
  refine ⟨r,hr,α,β,hα,hβ,?_⟩
  have : (volume : Measure (E x × E w)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨hc,hp⟩ := cleanProduct_conditional P Q L b S e Λ h
  let φ := combined L b P.φ Q.φ
  let a := fun i => product P Q L b χ (ψ i)
  let σ := joint L α β
  have hs := jointAllowed P Q h hα hβ
  have hd (i) (ε : ℝ) (he : 0 < ε) : Continuous (phaseCutoffKernel φ (a i) σ ε) :=
    (kernelSmooth hc.1 (hp χ _ hχ (hw i)).1.1 (hp χ _ hχ (hw i)).2
      (productLow P Q L b hχ (ψ i)) hs he).continuous
  apply extend (fun ε z => r z + ∑ i, phaseCutoffKernel φ (a i) σ ε z) _ _ K
  · intro v u
    apply (lim v u).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with z
    have eq (i) := physicalKernel P Q L b χ (ψ i) α β (scale ε) z h hχ (hw i) hα hβ (scalePos ε)
    simp only [φ,a,σ,eq]
  · exact fun ε he => hr.continuous.add (continuous_finsetSum _ fun i _ => hd i ε he)
  · intro v
    choose c hlim using fun i => cleanLimit hc (hp χ _ hχ (hw i)).1.1 (hp χ _ hχ (hw i)).2
      (productLow P Q L b hχ (ψ i)) hs v.contDiff v.hasCompactSupport
    refine ⟨(∫ z, r z * v z) + ∑ i, c i,?_⟩
    apply (tendsto_const_nhds.add (tendsto_finsetSum Finset.univ (fun i _ => hlim i))).congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hi (i) : Integrable (fun z => phaseCutoffKernel φ (a i) σ ε z * v z) :=
      ((hd i ε he).mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
    have hi₀ : Integrable (fun z => r z * v z) :=
      (hr.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
    simp only [add_mul,Finset.sum_mul,pairing]
    rw [integral_add hi₀ (integrable_finsetSum Finset.univ (fun i _ => hi i)),
      integral_finsetSum Finset.univ (fun i _ => hi i)]

section Series

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma telescope (g : ℕ → X → ℂ) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), increment g i = g m := by
  induction m with
  | zero => simp [increment]
  | succ m ih => rw [Finset.sum_range_succ,ih,increment]; abel

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma square (D : ℕ → ℕ → X → ℂ) (m : ℕ) :
    ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1), block D p = D m m := by
  rw [Finset.sum_product_right]
  simp only [block,telescope]

lemma smoothBlock {D : ℕ → ℕ → X → ℂ} (h : ∀ i j, ContDiff ℝ ∞ (D i j)) :
    ∀ p, ContDiff ℝ ∞ (block D p) := by
  have hd (i j) : ContDiff ℝ ∞ (increment (D i) j) := by
    cases j with
    | zero => exact h i 0
    | succ j => exact (h i _).sub (h i j)
  rintro ⟨_|i,j⟩
  · exact hd 0 j
  · exact (hd (i+1) j).sub (hd i j)

def SummableJets (D : ℕ → ℕ → X → ℂ) : Prop :=
  ∀ j : ℕ, ∃ B : ℕ × ℕ → ℝ, Summable B ∧ ∀ p z, ‖iteratedFDeriv ℝ j (block D p) z‖ ≤ B p

theorem remainder {D : ℕ → ℕ → X → ℂ} (h : ∀ i j, ContDiff ℝ ∞ (D i j))
    (hj : SummableJets D) [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)] :
    ∃ r : X → ℂ, ContDiff ℝ ∞ r ∧ ∀ v : X → ℂ, Continuous v → HasCompactSupport v →
      Tendsto (fun m => ∫ z, D m m z * v z) atTop (𝓝 (∫ z, r z * v z)) := by
  choose B hB hb using hj
  let f := block D
  have hs := smoothBlock h
  refine ⟨fun z => ∑' p, f p z,contDiff_tsum (v := B) hs (fun j _ => hB j)
    (fun j p z _ => hb j p z),?_⟩
  intro v hv hk
  have hn (p z) : ‖f p z‖ ≤ B 0 p := by simpa using hb 0 p z
  have he : HasSum (fun p => ∫ z, f p z * v z) (∫ z, (∑' p, f p z) * v z) := by
    apply hasSum_integral_of_dominated_convergence (fun p z => B 0 p * ‖v z‖)
    · exact fun p => ((hs p).continuous.mul hv).aestronglyMeasurable
    · intro p
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hn p z) (norm_nonneg _)
    · exact Eventually.of_forall fun z => (hB 0).mul_right _
    · simp_rw [tsum_mul_right]
      exact (hv.integrable_of_hasCompactSupport hk).norm.const_mul _
    · exact Eventually.of_forall fun z =>
        ((hB 0).of_norm_bounded (fun p => hn p z)).hasSum.mul_right (v z)
  have ht := tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun m : ℕ => Finset.range (m+1) ×ˢ Finset.range (m+1)) atTop atTop :=
    tendsto_finsetProd_atTop.comp (by rw [← prod_atTop_atTop_eq]; exact ht.prodMk ht)
  apply (he.comp hd).congr'
  filter_upwards with m
  simp only [Function.comp_apply]
  have hi (p) : Integrable (fun z => f p z * v z) :=
    ((hs p).continuous.mul hv).integrable_of_hasCompactSupport hk.mul_left
  rw [← integral_finsetSum _ (fun p _ => hi p)]
  simp only [← Finset.sum_mul,f,← Finset.sum_apply,square]

end Series

lemma zoomCut {d : ℕ} {α : E d → ℂ} (h : FrequencyCutoff α) (m : ℕ) :
    FrequencyCutoff (zoom α m) := by
  refine ⟨h.1.comp ((contDiff_const (c := scale m)).smul (contDiff_id (E := E d))),
    h.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 _ (scalePos m).ne')),?_⟩
  have ht : Tendsto (fun u : E d => scale m • u) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun u : E d => scale m • u) by fun_prop).tendsto 0
  exact ht.eventually h.2.2

variable (L : Coordinates n k y) (b : E y) {l : ℕ}
  (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
  (α : E n → ℂ) (β : E k → ℂ)

theorem smoothComplement {S e Λ} (h : Data P Q L b S e Λ) (hχ : SymbolCutoff χ)
    (hw : ∀ i, Window S (ψ i)) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (i j : ℕ) : ContDiff ℝ ∞ (complement P Q L b χ ψ α β i j) := by
  obtain ⟨hc,hp⟩ := cleanProduct_conditional P Q L b S e Λ h
  apply (convolutionSmooth P Q (r := (scale i,scale j)) ha hb (scalePos i) (scalePos j)).sub
  apply ContDiff.sum
  intro a _
  have eq := physicalKernel P Q L b χ (ψ a) (zoom α i) (zoom β j) 1
  have he (z) := eq z h hχ (hw a) (zoomCut ha i) (zoomCut hb j) zero_lt_one
  simp only [physical,one_smul] at he
  simp_rw [← he]
  exact kernelSmooth hc.1 (hp χ _ hχ (hw a)).1.1 (hp χ _ hχ (hw a)).2
    (productLow P Q L b hχ (ψ a)) (jointAllowed P Q h (zoomCut ha i) (zoomCut hb j)) zero_lt_one

/-- The two low-frequency edges are included as index zero in each variable.
All estimates are on ordinary, finite cutoff kernels. -/
def ShellEstimate : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ →
    ∀ l : ℕ, ∀ ψ : Fin l → Point x w n k y → ℂ,
      (∀ i, Window S (ψ i)) →
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) →
      ∀ α β, FrequencyCutoff α → FrequencyCutoff β →
      ∀ χ, SymbolCutoff χ → SummableJets (complement P Q L b χ ψ α β)

lemma highCutoff (d : ℕ) : ∃ χ : E d → ℂ, SymbolCutoff χ := by
  obtain ⟨σ,hσ⟩ := existsCut d
  obtain ⟨C,hC⟩ := cutoffBound hσ
  refine ⟨fun t => 1 - σ t,contDiff_const.sub hσ.1,?_,C,?_⟩
  · filter_upwards [hσ.2.2] with t ht
    exact sub_eq_zero.mpr ht.symm
  · intro t ht
    have hz : σ t = 0 := by_contra fun hn => ht.not_ge (hC t hn)
    simp [hz]

/-- The edge bound covers both coordinate axes, including their intersection.
For every other block both indices are positive. The two bounds are
nonnegative everywhere and can be added before summation. -/
theorem shellEstimate (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges)
    (interior : Dyadic.Expected.interior) : ShellEstimate := by
  intro x y w n k U V W P Q L b S e Λ h l ψ hw hm α β ha hb χ hχ d
  obtain ⟨A,hA,hA₀,hEA⟩ := edges P Q L b S e Λ h ψ hw hm α β χ ha hb hχ d
  obtain ⟨B,hB,hB₀,hIB⟩ := interior P Q L b S e Λ h ψ hw hm α β χ ha hb hχ d
  refine ⟨fun p => A p + B p,hA.add hB,?_⟩
  intro p z
  rw [blocks P Q L b S e Λ h ψ hw hm α β χ ha hb hχ p]
  by_cases he : p.1 = 0 ∨ p.2 = 0
  · exact (hEA p he z).trans (le_add_of_nonneg_right (hB₀ p))
  · obtain ⟨hi,hj⟩ := not_or.mp he
    exact (hIB p (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) z).trans
      (le_add_of_nonneg_left (hA₀ p))

theorem regularizationOfShellEstimate (hs : ShellEstimate) : Regularization := by
  apply regularizationOfTensor
  intro x y w n k U V W P Q L b S e Λ h K hk l ψ hw hm χ hχ
  obtain ⟨α,β,ha,hb,hl⟩ := convolutionLimit P Q hk
  have hj := hs P Q L b S e Λ h l ψ hw hm α β ha hb χ hχ
  have hd := smoothComplement P Q L b χ ψ α β h hχ hw ha hb
  obtain ⟨r,hr,ht⟩ := remainder hd hj
  refine ⟨r,hr,α,β,ha,hb,?_⟩
  intro v u
  let g := productTest v u
  let F (m : ℕ) := convolution P Q α β (scale m,scale m)
  let D := complement P Q L b χ ψ α β
  have lim : Tendsto (fun m => ∫ z, F m z * g z) atTop (𝓝 (K g)) :=
    (hl v u).comp (scaleLimit.prodMk scaleLimit)
  have diff := (tendsto_const_nhds (x := ∫ z, r z * g z)).sub
    (ht g g.contDiff.continuous g.hasCompactSupport)
  have hh := diff.add lim
  rw [sub_self,zero_add] at hh
  apply hh.congr'
  filter_upwards with m
  have hi (f : E x × E w → ℂ) (hf : ContDiff ℝ ∞ f) :
      Integrable (fun z => f z * g z) :=
    (hf.continuous.mul g.contDiff.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  have hF : ContDiff ℝ ∞ (F m) := convolutionSmooth P Q ha hb (scalePos m) (scalePos m)
  have hsub : Integrable (fun z => r z * g z - D m m z * g z) := (hi r hr).sub (hi (D m m) (hd m m))
  rw [← integral_sub (hi r hr) (hi (D m m) (hd m m)),
    ← integral_add hsub (hi (F m) hF)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [D,F,complement,convolution,Regularizers.physical,zoom,g]
  ring
end Limit

/-- The dyadic bounds suffice for the distribution identity for any finite
partition near the matching essential supports. -/
theorem regularization (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges)
    (interior : Dyadic.Expected.interior) : Regularization :=
  Limit.regularizationOfShellEstimate (Limit.shellEstimate blocks edges interior)

theorem composeOfRegularization (reduce : Reduction.Expected.reduction)
    (reg : Regularization) : Expected.compose := by
  apply composeOfSplit
  intro x y w n k U V W P Q L b S e Λ h K hK
  obtain ⟨D,hD⟩ := volumeCoords x w
  obtain ⟨C,hc,hs,hd⟩ := Balance.compactDirections P Q L b h
  obtain ⟨l,ψ,hn,hw⟩ := normalWindows P Q reduce h D hc hs
  have hm (q) (hq : Relevant P Q L b q) := hn q (h.cone.2 q (h.covers q hq)).1 (hd q hq)
  obtain ⟨χ,hχ⟩ := Limit.highCutoff (n+k+y)
  obtain ⟨r,hr,he⟩ := reg P Q L b S e Λ h K hK l ψ (fun i => (hw i).1) hm χ hχ
  refine ⟨D,hD,l,ψ,χ,r,hχ,hr,hm,fun i => ⟨(hw i).1,?_⟩,he⟩
  have eq : ⇑(cot D) = (fun p => (D.symm p.1,p.2.comp D.toContinuousLinearMap)) :=
    funext (cot_apply D)
  have hi := (hw i).2 χ hχ
  rw [eq] at hi
  exact hi

/-- Parent assembly with the separate mixed reduction input made explicit. -/
theorem composeOfReduction (reduce : Reduction.Expected.reduction)
    (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges) (interior : Dyadic.Expected.interior) :
    Expected.compose :=
  composeOfRegularization reduce (regularization blocks edges interior)

theorem compose_conditional (blocks : Dyadic.Expected.identity)
    (edges : Dyadic.Expected.edges) (interior : Dyadic.Expected.interior) :
    Expected.compose :=
  composeOfReduction Reduction.reduction blocks edges interior

section CleanComposition

variable {L : Coordinates n k y} {b : E y} {S : Set (Point x w n k y)} {e : ℕ}
  {Λ : Set (Cot (E x × E w))}

/-- A single angular cutoff suffices before choosing the mixed charts. -/
theorem matchingWindow (h : Data P Q L b S e Λ) :
    ∃ ψ, Window S ψ ∧ ∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ψ p = 1 := by
  obtain ⟨K,hK,hs,hd⟩ := Balance.compactDirections P Q L b h
  obtain ⟨A,hA,hKA,hAS,hAc⟩ := exists_open_between_and_isCompact_closure
    hK h.cone.1 (fun q hq => (hs hq).1)
  obtain ⟨B,hB,hKB,hBA,_⟩ := exists_open_between_and_isCompact_closure hK hA hKA
  obtain ⟨f,hf,_,hfs,hfB⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hA isClosed_closure hBA
  let g := Complex.ofRealCLM ∘ f
  have hg : tsupport g ⊆ closure A := by
    apply closure_mono
    rw [← hfs]
    intro p hp
    exact fun he => hp (by simp [g,show f p = 0 from he])
  refine ⟨g ∘ direction,windowOfSupport (Complex.ofRealCLM.contDiff.comp hf)
    (hAc.of_isClosed_subset (isClosed_tsupport g) hg) (hg.trans hAS),?_⟩
  intro q hq
  have hdq := (directionSmooth q (h.cone.2 _ (h.covers q hq)).1).continuousAt
  filter_upwards [hdq (hB.mem_nhds (hKB (hd _ hq)))] with p hp
  simp [g,(hfB _).mp (subset_closure hp)]

/-- Distributional clean-phase formula, prior to mixed stationary reduction.
Here the order in the symbol estimates includes the Jacobian from the
change of middle variable. -/
theorem cleanComposition (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges)
    (interior : Dyadic.Expected.interior) (h : Data P Q L b S e Λ) :
    ∃ (K : RectangleTest U W →L[ℂ] ℂ) (χ : E (n+k+y) → ℂ)
      (ψ : Point x w n k y → ℂ) (r : E x × E w → ℂ),
      (∀ v u, ∃ t : TestSpace V, (∀ f, FioLimits.pair f t = phaseAction Q.K u f) ∧
        K (productTest v u) = phaseAction P.K t v) ∧
      SymbolCutoff χ ∧ Window S ψ ∧ (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ψ p = 1) ∧
      ContDiff ℝ ∞ r ∧
      localizedCleanPhase ⊤ S (combined L b P.φ Q.φ) e Λ
        (phaseOrder (x+w) (n+k+y) (P.order+Q.order)) (product P Q L b χ ψ) ∧
      (∃ a₀ c₀, RadialTop (rectangle U V) (phaseOrder (x+y) n P.order) P.a a₀ ∧
        RadialTop (rectangle V W) (phaseOrder (y+w) k Q.order) Q.a c₀ ∧
        RadialTop Set.univ (phaseOrder (x+w) (n+k+y) (P.order+Q.order))
          (product P Q L b χ ψ) (Matching.term L b ψ a₀ c₀)) ∧
      ∀ τ, FrequencyCutoff τ → ∀ v : RectangleTest U W,
        Tendsto (fun ε => ∫ z, (r z + phaseCutoffKernel (combined L b P.φ Q.φ)
          (product P Q L b χ ψ) τ ε z) * v z) (𝓝[>] 0) (𝓝 (K v)) := by
  obtain ⟨K,hK⟩ := cutoffKernelExists P Q
  obtain ⟨ψ,hw,hm⟩ := matchingWindow P Q h
  obtain ⟨χ,hχ⟩ := Limit.highCutoff (n+k+y)
  obtain ⟨r,hr,he⟩ := regularization blocks edges interior P Q L b S e Λ h K hK 1
    (fun _ => ψ) (fun _ => hw) (by simpa using hm) χ hχ
  refine ⟨K,χ,ψ,r,?_,hχ,hw,hm,hr,localizedProduct P Q h hχ hw,productTop P Q h hχ hw,?_⟩
  · obtain ⟨_,_,_,_,_,_,A,_,_,_,_,_,_,hQ,hlim⟩ := hK
    exact fun v u => ⟨A u,fun f => hQ.action f u,(hlim v u).1⟩
  · simpa using he

/-- Empty essential fiber product, including a zero-dimensional frequency
on either leg. There is no mixed stationary contribution. -/
theorem composeWithoutMatches (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges)
    (interior : Dyadic.Expected.interior) (h : Data P Q L b S e Λ)
    (hn : ∀ q, ¬Relevant P Q L b q) :
    ∃ K : RectangleTest U W →L[ℂ] ℂ, Split P Q L b S e Λ K ∧
      (∀ v u, ∃ t : TestSpace V, (∀ f, FioLimits.pair f t = phaseAction Q.K u f) ∧
        K (productTest v u) = phaseAction P.K t v) ∧
      ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧ ∀ v, K v = ∫ z, r z * v z := by
  obtain ⟨K,hK⟩ := cutoffKernelExists P Q
  obtain ⟨D,hD⟩ := volumeCoords x w
  obtain ⟨χ,hχ⟩ := Limit.highCutoff (n+k+y)
  obtain ⟨r,hr,he⟩ := regularization blocks edges interior P Q L b S e Λ h K hK 0
    (fun _ _ => 0) (fun i => Fin.elim0 i) (fun q hq => (hn q hq).elim) χ hχ
  refine ⟨K,⟨D,hD,0,fun _ _ => 0,χ,r,hχ,hr,fun q hq => (hn q hq).elim,
    fun i => Fin.elim0 i,he⟩,?_,r,hr,?_⟩
  · obtain ⟨_,_,_,_,_,_,A,_,_,_,_,_,_,hQ,hlim⟩ := hK
    exact fun v u => ⟨A u,fun f => hQ.action f u,(hlim v u).1⟩
  · obtain ⟨τ,hτ⟩ := existsCut (n+k+y)
    intro v
    have hv := he τ hτ v
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hv
    exact tendsto_nhds_unique hv tendsto_const_nhds

end CleanComposition

namespace Graph

/-- Apply the sign twist to the second leg, in product base coordinates. -/
def twist {i j : ℕ} : Cot (E i × E j) →L[ℝ] Axis i × Axis j :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((p.1.1,p.2.comp (ContinuousLinearMap.inl ℝ (E i) (E j))),
      (p.1.2,-p.2.comp (ContinuousLinearMap.inr ℝ (E i) (E j))))
    map_add' := by intro p q; simp [ContinuousLinearMap.add_comp,add_comm]
    map_smul' := by intro r p; simp [ContinuousLinearMap.smul_comp]
  }

lemma twist_zero {i j : ℕ} {p : Cot (E i × E j)} (hp : twist p = 0) : p = 0 := by
  have h₁ : p.2.comp (ContinuousLinearMap.inl ℝ (E i) (E j)) = 0 :=
    congrArg (fun a => a.1.2) hp
  have h₂ : p.2.comp (ContinuousLinearMap.inr ℝ (E i) (E j)) = 0 :=
    neg_eq_zero.mp (congrArg (fun a => a.2.2) hp)
  refine Prod.ext (Prod.ext (congrArg (fun a => a.1.1) hp) (congrArg (fun a => a.2.1) hp)) ?_
  rw [← ContinuousLinearMap.coprod_comp_inl_inr p.2,h₁,h₂]
  apply ContinuousLinearMap.ext
  intro v
  change (0 : E i →L[ℝ] ℝ) v.1 + (0 : E j →L[ℝ] ℝ) v.2 = 0
  simp

lemma twist_mem {u : Leg x y n} (hu : u ∈ criticalSet P.Ω P.φ) :
    twist (phaseLift P.φ u) ∈ twistedRelation P.Ω P.φ := by
  refine ⟨u,hu,?_⟩
  have hf := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt
  have hf₁ := hf.comp u.1.1
    (((hasFDerivAt_id (𝕜 := ℝ) u.1.1).prodMk (hasFDerivAt_const u.1.2 _)).prodMk
      (hasFDerivAt_const u.2 _))
  have hf₂ := hf.comp u.1.2
    (((hasFDerivAt_const u.1.1 _).prodMk (hasFDerivAt_id (𝕜 := ℝ) u.1.2)).prodMk
      (hasFDerivAt_const u.2 _))
  simp only [Function.comp_def,id_eq] at hf₁ hf₂
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · exact hf₁.fderiv.trans (by
      change _ = (phaseLift P.φ u).2.comp _
      rw [baseEq P.rep.2.1.1 hu.1]
      rfl)
  · exact congrArg Neg.neg (hf₂.fderiv.trans (by
      change _ = (phaseLift P.φ u).2.comp _
      rw [baseEq P.rep.2.1.1 hu.1]
      rfl))

variable {L : Coordinates n k y} {b : E y} {S : Set (Point x w n k y)} {e : ℕ}
  {Λ : Set (Cot (E x × E w))}

lemma match_legs (h : Data P Q L b S e Λ) {q}
    (hq : q ∈ matchingSet L b P.φ Q.φ S) :
    left L b q ∈ criticalSet P.Ω P.φ ∧ right L b q ∈ criticalSet Q.Ω Q.φ ∧
    (twist (phaseLift P.φ (left L b q))).2 = (twist (phaseLift Q.φ (right L b q))).1 ∧
    (twist (phaseLift P.φ (left L b q))).1 = (twist (outer L b P.φ Q.φ q)).1 ∧
    (twist (phaseLift Q.φ (right L b q))).2 = (twist (outer L b P.φ Q.φ q)).2 := by
  obtain ⟨hp,hr⟩ := h.legs q hq.1
  refine ⟨⟨hp,?_⟩,⟨hr,?_⟩,Prod.ext rfl ?_,Prod.ext rfl ?_,Prod.ext rfl ?_⟩
  · intro i
    have he : phasePartial P.φ i (left L b q) + fderiv ℝ Q.φ (right L b q) 0 = 0 :=
      hq.2 (EuclideanSpace.single i 1,0,0)
    simpa only [map_zero,add_zero] using he
  · intro i
    have he : fderiv ℝ P.φ (left L b q) 0 + phasePartial Q.φ i (right L b q) = 0 :=
      hq.2 (0,EuclideanSpace.single i 1,0)
    simpa only [map_zero,zero_add] using he
  · change -(phaseLift P.φ (left L b q)).2.comp _ =
      (phaseLift Q.φ (right L b q)).2.comp _
    rw [baseEq P.rep.2.1.1 hp,baseEq Q.rep.2.1.1 hr]
    apply ContinuousLinearMap.ext
    intro v
    exact neg_eq_of_add_eq_zero_right (hq.2 (0,0,v))
  · change _ = (outer L b P.φ Q.φ q).2.comp (ContinuousLinearMap.inl ℝ (E x) (E w))
    rw [outer,ContinuousLinearMap.coprod_comp_inl]
    rfl
  · change _ = -(outer L b P.φ Q.φ q).2.comp (ContinuousLinearMap.inr ℝ (E x) (E w))
    rw [outer,ContinuousLinearMap.coprod_comp_inr]
    rfl

/-- The twisted projection lies on the composed graph. An angular patch
may restrict the input domain, so the equality uses its actual projection. -/
theorem relation (h : Data P Q L b S e Λ)
    {D : Set (Axis y)} {H : Set (Axis w)} {F : Axis y → Axis x} {G : Axis w → Axis y}
    (hp : twistedRelation P.Ω P.φ ⊆ GraphOn D F)
    (hq : twistedRelation Q.Ω Q.φ ⊆ GraphOn H G) :
    let R := twist '' Λ
    Prod.snd '' R ⊆ H ∩ G ⁻¹' D ∧ R = GraphOn (Prod.snd '' R) (F ∘ G) := by
  intro R
  have sub : R ⊆ GraphOn (H ∩ G ⁻¹' D) (F ∘ G) := by
    rw [← (graph_conditional D H F G _ _ rfl rfl).1]
    rintro _ ⟨p,ha,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (show p ∈ outer L b P.φ Q.φ '' matchingSet L b P.φ Q.φ S by
      rw [h.clean.1]; exact ha)
    obtain ⟨hl,hr,hm,h₁,h₂⟩ := match_legs P Q h hu
    refine ⟨(twist (phaseLift P.φ (left L b u))).2,?_,?_⟩
    · rw [← h₁]
      exact hp (twist_mem P hl)
    · rw [hm,← h₂]
      exact hq (twist_mem Q hr)
  refine ⟨Set.image_subset_iff.mpr (fun _ hp => (sub hp).1),Set.Subset.antisymm
    (fun p hp => ⟨Set.mem_image_of_mem _ hp,(sub hp).2⟩) ?_⟩
  rintro p ⟨⟨a,ha,eq⟩,he⟩
  have hh : a = p := Prod.ext ((sub ha).2.trans ((congrArg (F ∘ G) eq).trans he.symm)) eq
  exact hh ▸ ha

section Tangents
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {M : Set X} {q : X} {T : Submodule ℝ X} {d : ℕ} {z : X}

private lemma tangent_eq (h : EmbeddedPatchAt M q d T) (hz : z ∈ T)
    {f g : X → Y} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (he : Set.EqOn f g M) : fderiv ℝ f q z = fderiv ℝ g q z := by
  obtain ⟨A,B,b,c,hA,_,hB,hq,hb,_,hi,hl,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := (show q ∈ b '' A by rw [hi]; exact ⟨hB,hq⟩)
  rw [hl ha] at hz
  obtain ⟨v,rfl⟩ := hz
  have db := ((hb.contDiffAt (hA.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hev : f ∘ b =ᶠ[𝓝 a] g ∘ b := by
    filter_upwards [hA.mem_nhds ha] with p hp
    exact he ((show b p ∈ B ∩ M by rw [← hi]; exact ⟨p,hp,rfl⟩).2)
  exact DFunLike.congr_fun ((hf.hasFDerivAt.comp a db).unique
    ((hg.hasFDerivAt.comp a db).congr_of_eventuallyEq hev)) v

/-- If a twisted phase lift factors through the output on the matching
manifold, its tangent vanishes on the kernel of the output differential.
The nondegenerate critical immersion then recovers the leg tangent. -/
private lemma leg_zero (h : EmbeddedPatchAt M q d T) (hz : z ∈ T)
    {a : X → Leg x y n} (ha : DifferentiableAt ℝ a q)
    (hc : Set.MapsTo a M (criticalSet P.Ω P.φ))
    {out : X → Y} (ho : DifferentiableAt ℝ out q) (hzero : fderiv ℝ out q z = 0)
    (g : Y → Axis x × Axis y) (hg : DifferentiableAt ℝ g (out q))
    (he : Set.EqOn (twist ∘ phaseLift P.φ ∘ a) (g ∘ out) M) :
    fderiv ℝ a q z = 0 := by
  have hq : q ∈ M := by
    obtain ⟨_,_,_,_,_,_,_,hq,_⟩ := h
    exact hq
  have hm := hc hq
  obtain ⟨hs,hc',hs',hi⟩ := phaseGeometry P.rep.2.1
  have hn := P.rep.2.1.1.1.1.mem_nhds hm.1
  have dg := (hs.contDiffAt hn).differentiableAt (by simp)
  have dl := (hs'.contDiffAt hn).differentiableAt (by simp)
  obtain ⟨_,_,_,_,hinj,_⟩ := hi (a q) hm
  refine hinj ?_ (Submodule.zero_mem _) ?_
  · let R := fun p => (fderiv ℝ P.φ p).comp (ContinuousLinearMap.inr ℝ (E x × E y) (E n))
    have hR : Set.EqOn (R ∘ a) (fun _ => 0) M := by
      intro p hp
      have hp' := hc hp
      rw [hc'] at hp'
      exact hp'.2
    have eq := tangent_eq h hz (dg.comp q ha) (differentiableAt_const _) hR
    rw [fderiv_comp q dg ha,fderiv_const_apply,zero_apply] at eq
    exact congrArg (ContinuousLinearMap.coeLM ℝ) eq
  · rw [map_zero]
    apply twist_zero
    have h₁ := twist.hasFDerivAt.comp q (dl.hasFDerivAt.comp q ha.hasFDerivAt)
    have h₂ := hg.hasFDerivAt.comp q ho.hasFDerivAt
    have eq := tangent_eq h hz h₁.differentiableAt h₂.differentiableAt he
    rw [h₁.fderiv,h₂.fderiv,ContinuousLinearMap.comp_apply (f := fderiv ℝ out q),
      hzero,map_zero] at eq
    exact eq

end Tangents

open private unpack unpackSmooth unpackOnto from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

/-- On a nonempty matching patch the excess appearing in the clean phase
is zero as soon as the second relation is a smooth graph. The intermediate
point is then fixed by the input. -/
theorem excess_zero (h : Data P Q L b S e Λ) (hΛ : Λ.Nonempty)
    {H : Set (Axis w)} {G : Axis w → Axis y}
    (hg : twistedRelation Q.Ω Q.φ ⊆ GraphOn H G)
    (hd : ∀ z ∈ H, DifferentiableAt ℝ G z) : e = 0 := by
  let M := matchingSet L b P.φ Q.φ S
  let O := outer L b P.φ Q.φ
  obtain ⟨q,hq⟩ : M.Nonempty := Set.image_nonempty.mp (show (O '' M).Nonempty by
    rw [show O '' M = Λ from h.clean.1]; exact hΛ)
  obtain ⟨T,_,_,hem,_,he⟩ := h.clean.2.2.2 q hq
  let D := (fderiv ℝ O q).toLinearMap.comp T.subtype
  suffices hker : LinearMap.ker D = ⊥ by
    change finrank ℝ (LinearMap.ker D) = e at he
    rw [hker,finrank_bot] at he
    exact he.symm
  have hL : Set.MapsTo (left L b) M (criticalSet P.Ω P.φ) :=
    fun _ hp => (match_legs P Q h hp).1
  have hR : Set.MapsTo (right L b) M (criticalSet Q.Ω Q.φ) :=
    fun _ hp => (match_legs P Q h hp).2.1
  have hn : (L q.2).1 ≠ 0 := (P.rep.2.1.1.1.2 _ (hL hq).1).1
  have i := hasFDerivAt_id (𝕜 := ℝ) q
  have du := ((unpackSmooth L b hn).differentiableAt (by simp)).hasFDerivAt.comp q i.snd
  have dl := (i.fst.fst.prodMk du.snd.snd).prodMk du.fst
  have dr := (du.snd.snd.prodMk i.fst.snd).prodMk du.snd.fst
  change HasFDerivAt (left L b) _ q at dl
  change HasFDerivAt (right L b) _ q at dr
  have dh : DifferentiableAt ℝ O q := by
    have l := (((phaseGeometry P.rep.2.1).2.2.1.contDiffAt
      (P.rep.2.1.1.1.1.mem_nhds (hL hq).1)).differentiableAt (by simp)).comp q dl.differentiableAt
    have r := (((phaseGeometry Q.rep.2.1).2.2.1.contDiffAt
      (Q.rep.2.1.1.1.1.mem_nhds (hR hq).1)).differentiableAt (by simp)).comp q dr.differentiableAt
    exact differentiableAt_fst.prodMk
      (((l.snd.clm_comp (differentiableAt_const (ContinuousLinearMap.inl ℝ (E x) (E y)))).clm_comp
        (differentiableAt_const (ContinuousLinearMap.fst ℝ (E x) (E w)))).add
       ((r.snd.clm_comp (differentiableAt_const (ContinuousLinearMap.inr ℝ (E y) (E w)))).clm_comp
        (differentiableAt_const (ContinuousLinearMap.snd ℝ (E x) (E w)))))
  let mid := fun p : Cot (E x × E w) => G (twist p).2
  have hmid (p) (hp : p ∈ M) : (twist (O p)).2 ∈ H ∧
      (twist (phaseLift Q.φ (right L b p))).1 = mid (O p) := by
    have eq := (match_legs P Q h hp).2.2.2.2
    unfold mid O
    rw [← eq]
    exact hg (twist_mem Q (hR hp))
  have dt : DifferentiableAt ℝ twist (O q) := twist.differentiableAt
  have dm : DifferentiableAt ℝ mid (O q) :=
    (hd _ (hmid q hq).1).comp (O q) (f := fun p => (twist p).2) dt.snd
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have hzero : fderiv ℝ O q z = 0 := hz
  have hl := leg_zero P hem z.property dl.differentiableAt hL dh hzero
    (fun p => ((twist p).1,mid p)) (dt.fst.prodMk dm) (by
      intro p hp
      obtain ⟨_,_,hm,h₁,_⟩ := match_legs P Q h hp
      exact Prod.ext h₁ (hm.trans (hmid p hp).2))
  have hr := leg_zero Q hem z.property dr.differentiableAt hR dh hzero
    (fun p => (mid p,(twist p).2)) (dm.prodMk dt.snd) (by
      intro p hp
      exact Prod.ext (hmid p hp).2 (match_legs P Q h hp).2.2.2.2)
  rw [dl.fderiv] at hl
  rw [dr.fderiv] at hr
  have hinj : Function.Injective (fderiv ℝ (unpack L b) q.2).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank L.toLinearEquiv.finrank_eq).mpr
      (unpackOnto L b hn)
  apply Subtype.ext
  refine Prod.ext (Prod.ext (congrArg (fun p => p.1.1) hl) (congrArg (fun p => p.1.2) hr)) ?_
  apply hinj
  change _ = (fderiv ℝ (unpack L b) q.2).toLinearMap 0
  rw [map_zero]
  exact Prod.ext (congrArg Prod.snd hl)
    (Prod.ext (congrArg Prod.snd hr) (congrArg (fun p => p.1.2) hl))

private lemma restrictAmplitude {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (U : Set Z) {μ : ℝ} {a : Z × E N → ℂ}
    (ha : classicalPhaseAmplitude Set.univ μ a) : classicalPhaseAmplitude U μ a := by
  have mono {f : Z × E N → ℂ} {m} (hf : phaseSymbol Set.univ m f) : phaseSymbol U m f :=
    ⟨hf.1.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
      fun K _ hK => hf.2 K (Set.subset_univ _) hK⟩
  obtain ⟨hs,χ,A,hχ,hA,hR⟩ := ha
  exact ⟨mono hs,χ,A,hχ,fun j => ⟨(hA j).1.mono (Set.prod_mono (Set.subset_univ _)
    Set.Subset.rfl),fun p _ => (hA j).2 p trivial⟩,fun j hj => mono (hR j hj)⟩

open Regularizers

/-- For a graph on the second leg, the clean formula already gives a
nondegenerate representation of order m₁ + m₂ modulo a smooth kernel. -/
theorem order (blocks : Dyadic.Expected.identity) (edges : Dyadic.Expected.edges) (interior : Dyadic.Expected.interior)
    {L : Coordinates n k y} {b : E y} {S e Λ} (h : Data P Q L b S e Λ)
    {H : Set (Axis w)} {G : Axis w → Axis y}
    (hg : twistedRelation Q.Ω Q.φ ⊆ GraphOn H G)
    (hd : ∀ z ∈ H, DifferentiableAt ℝ G z) :
    ∃ (K J : RectangleTest U W →L[ℂ] ℂ) (χ : E (n+k+y) → ℂ) (ψ : Point x w n k y → ℂ)
      (r : E x × E w → ℂ),
      (∀ v u, ∃ t : TestSpace V, (∀ f, FioLimits.pair f t = phaseAction Q.K u f) ∧
        K (productTest v u) = phaseAction P.K t v) ∧
      ContDiff ℝ ∞ r ∧ (∀ v, K v = J v + ∫ z, r z * v z) ∧
      SymbolCutoff χ ∧ Window S ψ ∧ (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ψ p = 1) ∧
      productPhaseKernel U W S (combined L b P.φ Q.φ) (P.order + Q.order)
        (product P Q L b χ ψ) J := by
  obtain ⟨K,χ,ψ,r,hK,hχ,hw,hm,hr,hl,_,hlim⟩ := cleanComposition P Q blocks edges interior h
  let R : RectangleTest U W →L[ℂ] ℂ :=
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume r
  have he (v : RectangleTest U W) : R v = ∫ z, r z * v z := by
    unfold R
    rw [TestFunction.integralAgainstBilinCLM_eq_integral
      (hr.continuous.locallyIntegrable.locallyIntegrableOn _)]
    rfl
  let φ := combined L b P.φ Q.φ
  let a := product P Q L b χ ψ
  obtain ⟨_,hc,ha,hang,_⟩ := hl
  have hnd : NondegeneratePhase S φ := by
    rcases Λ.eq_empty_or_nonempty with h₀|hne
    · refine ⟨hc.1,?_⟩
      intro q hq
      have hh : phaseLift φ q ∈ Λ := hc.2.2.1 ▸ Set.mem_image_of_mem _ hq
      simp [h₀] at hh
    · exact (nondegenerate_iff hc hne).mpr (excess_zero P Q h hne hg hd)
  refine ⟨K,K-R,χ,ψ,r,hK,hr,?_,hχ,hw,hm,?_,hnd,hang,?_,?_⟩
  · intro v
    rw [sub_apply,he,sub_add_cancel]
  · intro q hq
    obtain ⟨hp,hq'⟩ := h.legs _ hq
    exact ⟨⟨(P.rep.1 hp).1.1,(Q.rep.1 hq').1.2⟩,trivial⟩
  · simpa [finrank_prod,E] using restrictAmplitude (rectangle U W) ha
  intro τ hτ v
  rw [sub_apply,he]
  apply ((hlim τ hτ v).sub_const (∫ z, r z * v z)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : Integrable (fun z => phaseCutoffKernel φ a τ ε z * v z) :=
    ((kernelSmooth hc.1 ha.1 hang (productLow P Q L b hχ ψ)
      (ordinary h.cone hτ) hε).continuous.mul v.contDiff.continuous
      ).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
  have hi₀ : Integrable (fun z => r z * v z) :=
    (hr.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
  simp only [add_mul]
  rw [integral_add hi₀ hi,add_sub_cancel_left]
  split
  · next heq =>
      have hz : ∀ t : E (n+k+y), t = 0 := by rw [heq]; exact fun _ => Subsingleton.elim _ _
      have ez : product P Q L b χ ψ = 0 := by
        funext q
        simp [product,hz q.2,hχ.2.1.self_of_nhds]
      simp [φ,a,ez,phaseCutoffKernel]
  · rfl

end Graph

namespace ShellGeometry
open private basisZero from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  (L : Coordinates n k y) (b : E y)

def legs (p : MatchingDecay.Point x w y n k) : Balance.Space x y w n k :=
  (p.1,MatchingDecay.left p,MatchingDecay.right p)

lemma freqZero {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {φ : Z × E N → ℝ} {Ω} {p} (hp : p ∈ criticalSet Ω φ) (z : Z) (u : E N) :
    fderiv ℝ φ p (z,u) = fderiv ℝ φ p (z,0) := by
  have hz : fderiv ℝ φ p (0,u) = 0 :=
    basisZero ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ Z (E N))) hp.2 u
  rw [show (z,u) = (z,0) + (0,u) by simp,map_add,hz,add_zero]

lemma matched {p : MatchingDecay.Point x w y n k} (ht : p.1 ∈ Set.Icc (0:ℝ) 1)
    (hl : MatchingDecay.left p ∈ phaseEssentialSupport P.a)
    (hr : MatchingDecay.right p ∈ phaseEssentialSupport Q.a)
    (hm : MatchingDecay.isMatch (decayPatch P Q) p) : Balance.Matched P Q (legs p) := by
  obtain ⟨hu,hv,he⟩ := hm
  refine ⟨ht,⟨hu.1,hl⟩,⟨hv.1,hr⟩,rfl,?_⟩
  intro z
  let D := decayPatch P Q
  have l := ((D.phase₁.1.2.1.contDiffAt (D.phase₁.1.1.1.mem_nhds hu.1)).differentiableAt
    (by simp)).hasFDerivAt
  have r := ((D.phase₂.1.2.1.contDiffAt (D.phase₂.1.1.1.mem_nhds hv.1)).differentiableAt
    (by simp)).hasFDerivAt
  have d := hasFDerivAt_id (𝕜 := ℝ) p.2.2.1
  have eq := DFunLike.congr_fun he z.2.2
  unfold MatchingDecay.firstY MatchingDecay.secondY at eq
  erw [(l.comp p.2.2.1 (((hasFDerivAt_const _ _).prodMk d).prodMk
    (hasFDerivAt_const p.2.2.2.1 p.2.2.1))).fderiv,
    (r.comp p.2.2.1 ((d.prodMk (hasFDerivAt_const _ _)).prodMk
    (hasFDerivAt_const p.2.2.2.2 p.2.2.1))).fderiv] at eq
  change p.1 * fderiv ℝ D.φ (MatchingDecay.left p) ((0,z.2.2),z.1) +
    (1-p.1) * fderiv ℝ D.ψ (MatchingDecay.right p) ((z.2.2,0),z.2.1) = 0
  rw [freqZero hu,freqZero hv]
  exact eq

def chart (p : MatchingDecay.Point x w y n k) := Balance.pack L b (legs p)

lemma chartContinuous : Continuous (chart (x := x) (w := w) L b) := by
  apply (Balance.continuousPack L b).comp
  unfold legs MatchingDecay.left MatchingDecay.right
  fun_prop

theorem excluded {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ}
    (hm : ∀ q, Relevant P Q L b q → ∀ᶠ u in 𝓝 q, ∑ i, ψ i u = 1)
    {p : MatchingDecay.Point x w y n k} (ht : p.1 ∈ Set.Icc (0:ℝ) 1)
    (hl : MatchingDecay.left p ∈ phaseEssentialSupport P.a)
    (hr : MatchingDecay.right p ∈ phaseEssentialSupport Q.a)
    (h : MatchingDecay.isMatch (decayPatch P Q) p) :
    p ∉ tsupport (fun u => 1 - ∑ i, ψ i (chart L b u)) := by
  have he := hm _ (Balance.relevantPack P Q L b (matched P Q ht hl hr h))
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(chartContinuous L b).continuousAt.eventually he] with u hu
  exact sub_eq_zero.mpr hu.symm

end ShellGeometry
end JointExpansions.AN19.Composition

/-!
## From a clean phase to the order of the distribution

The hypotheses of the clean reduction apply on a neighborhood of each
critical point. We will select the angular supports inside such neighborhoods.
In mixed coordinates, the partial Fourier transform has two parts. On the
chosen sector we recover the classical amplitude by removing the generating
phase. The complementary sector misses the projected critical rays, so its
inverse transform is smooth. Partial Fourier inversion on arbitrary tests
keeps track of the distribution throughout the construction.
-/

namespace JointExpansions.AN19.Composition.Bridge
open scoped Real
open Mixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {d k N e : ℕ} {I J : Submodule ℝ (E d)} {A : E d →L[ℝ] I} {B : E d →L[ℝ] J}
  {Γ : Set (Cot (E d))} {O : Set (Coord I J)} {s : Coord I J → ℝ}

/-! ### The nondegenerate mixed phase -/

section
structure Chart (Γ : Set (Cot (E d))) (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
    (O : Set (Coord I J)) (s : Coord I J → ℝ) : Prop where
  compl : IsCompl I J
  split : ∀ z, (A z : E d) + (B z : E d) = z
  opened : IsOpen O
  nz : ∀ p ∈ O, p.2 ≠ 0
  smooth : ContDiffOn ℝ ∞ s (Reduction.rays O)
  hom : ∀ p ∈ O, ∀ r : ℝ, 0 < r → s (Reduction.scale p r) = r * s p
  lift : ∀ p ∈ O, ∃ u ∈ Γ, project I J A u = p ∧
    ∀ v : Coord I J, fderiv ℝ s p v = u.2 v.1 - v.2 (B u.1)

lemma memRays {p : Coord I J} (hp : p ∈ O) : p ∈ Reduction.rays O :=
  ⟨p,hp,1,one_pos,by simp [Reduction.scale]⟩

def zoom (I J : Submodule ℝ (E d)) (r : ℝ) : Coord I J →L[ℝ] Coord I J :=
  (ContinuousLinearMap.id ℝ I).prodMap (r • ContinuousLinearMap.id ℝ _)

lemma openRays (ho : IsOpen O) : IsOpen (Reduction.rays O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,hp,r,hr,rfl⟩
  have h : zoom I J r⁻¹ (Reduction.scale p r) = p :=
    Prod.ext rfl (inv_smul_smul₀ hr.ne' p.2)
  filter_upwards [(zoom I J r⁻¹).continuous.continuousAt.eventually
    (ho.eventually_mem (h.symm ▸ hp))] with q hq
  exact ⟨_,hq,r,hr,Prod.ext rfl (smul_inv_smul₀ hr.ne' q.2).symm⟩

lemma chartScale (h : Chart Γ A B O s) (hΓ : ConicLagrangianPatch Γ)
    {p : Coord I J} (hp : p ∈ Reduction.rays O) :
    p.2 ≠ 0 ∧ (∀ t : ℝ, 0 < t → s (Reduction.scale p t) = t * s p) ∧
    ∃ u ∈ Γ, project I J A u = p ∧
      ∀ v : Coord I J, fderiv ℝ s p v = u.2 v.1 - v.2 (B u.1) := by
  obtain ⟨q,hq,r,hr,rfl⟩ := hp
  obtain ⟨u,hu,he,hd⟩ := h.lift q hq
  refine ⟨smul_ne_zero hr.ne' (h.nz _ hq),?_,(u.1,r • u.2),(hΓ u hu).2.1 r hr,?_,?_⟩
  · intro t ht
    rw [h.hom q hq r hr,← mul_assoc,← h.hom q hq _ (mul_pos ht hr)]
    simp [Reduction.scale,smul_smul]
  · rw [← he]
    rfl
  intro v
  let D := zoom I J r
  have eq : s ∘ D =ᶠ[𝓝 q] fun p => r * s p :=
    (h.opened.eventually_mem hq).mono fun p hp => h.hom p hp _ hr
  have h₁ := (h.smooth.contDiffAt ((openRays h.opened).mem_nhds (memRays hq))).differentiableAt
    (by simp)
  have h₂ := (h.smooth.contDiffAt ((openRays h.opened).mem_nhds
    (show D q ∈ Reduction.rays O from ⟨_,hq,r,hr,rfl⟩))).differentiableAt (by simp)
  have eq' := (h₂.hasFDerivAt.comp q D.hasFDerivAt).unique
    ((h₁.hasFDerivAt.const_smul r).congr_of_eventuallyEq eq)
  have h' := DFunLike.congr_fun eq' (v.1,r⁻¹ • v.2)
  change fderiv ℝ s (Reduction.scale q r) (v.1,r • r⁻¹ • v.2) =
    r • fderiv ℝ s q (v.1,r⁻¹ • v.2) at h'
  rw [smul_inv_smul₀ hr.ne',hd] at h'
  simp only [smul_apply,smul_sub,smul_inv_smul₀ hr.ne'] at h'
  exact h'

def param (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) :
    E d × E k →L[ℝ] Coord I J := A.prodMap L.toContinuousLinearMap

def phase (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
    (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (s : Coord I J → ℝ) (z : E d × E k) :=
  (L z.2) (B z.1) + s (param A L z)

variable (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) {z : E d × E k}

lemma phaseDeriv (h : Chart Γ A B O s) (hz : param A L z ∈ Reduction.rays O)
    (w : E d × E k) :
    fderiv ℝ (phase A B L s) z w = L z.2 (B w.1) + L w.2 (B z.1) +
      fderiv ℝ s (param A L z) (param A L w) := by
  have h1 := (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (E d) (E k))).hasFDerivAt (x := z)
  have h2 := (B.comp (ContinuousLinearMap.fst ℝ (E d) (E k))).hasFDerivAt (x := z)
  have h3 := ((h.smooth.contDiffAt ((openRays h.opened).mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp z (param A L).hasFDerivAt
  exact DFunLike.congr_fun ((h1.clm_apply h2).add h3).fderiv w

open private expandVec baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma theta (h : Chart Γ A B O s) (hz : param A L z ∈ Reduction.rays O)
    (v : E k) :
    fderiv ℝ (phase A B L s) z (0,v) =
      L v (B z.1) + fderiv ℝ s (param A L z) (0,L v) := by
  rw [phaseDeriv L h hz]
  simp [param]

lemma smoothPhase (h : Chart Γ A B O s) :
    ContDiffOn ℝ ∞ (phase A B L s) ((param A L) ⁻¹' Reduction.rays O) := by
  exact (((L.toContinuousLinearMap.contDiff.comp contDiff_snd).clm_apply
    (B.contDiff.comp contDiff_fst)).contDiffOn).add
    (h.smooth.comp (param A L).contDiff.contDiffOn (Set.mapsTo_preimage _ _))

lemma thetaJ (h : Chart Γ A B O s) (hz : param A L z ∈ Reduction.rays O)
    (j : Fin k) (y : J) :
    fderiv ℝ (phasePartial (phase A B L s) j) z (y.val,0) =
      L (EuclideanSpace.single j 1) y := by
  let v := EuclideanSpace.single j (1:ℝ)
  let g := phasePartial (phase A B L s) j
  let f := fun t : J => (z.1 + t.val,z.2)
  have df : HasFDerivAt f ((ContinuousLinearMap.inl ℝ (E d) (E k)).comp J.subtypeL) 0 :=
    ((J.subtypeL.hasFDerivAt.const_add z.1).prodMk (hasFDerivAt_const z.2 (0:J)))
  have h0 : f 0 = z := by simp [f]
  have e : g ∘ f = fun t => L v t + g z := by
    funext t
    have E := Reduction.firstProj h.compl h.split (0 : I) t
    simp only [ZeroMemClass.coe_zero,zero_add] at E
    have hp : param A L (f t) = param A L z :=
      Prod.ext (by change A (z.1+t.val) = _; rw [map_add,E.1,add_zero]; rfl) rfl
    change fderiv ℝ (phase A B L s) (f t) (0,v) = L v t + fderiv ℝ (phase A B L s) z (0,v)
    rw [theta L h (hp.symm ▸ hz),theta L h hz,hp]
    simp only [f,map_add,E.2]
    abel
  have hf := (smoothPhase L h).contDiffAt
    (((openRays h.opened).preimage (param A L).continuous).mem_nhds hz)
  have H : DifferentiableAt ℝ g (f 0) := h0.symm ▸
    (((hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (0,v)))).differentiableAt
      (by simp))
  have hh := (H.hasFDerivAt.comp (0:J) df).fderiv
  rw [e,h0,((L v).hasFDerivAt.add_const _).fderiv] at hh
  exact DFunLike.congr_fun hh.symm y

def patch (U : Set (E d)) (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ))
    (O : Set (Coord I J)) := {z : E d × E k | z.1 ∈ U ∧ param A L z ∈ Reduction.rays O}

lemma geometry (h : Chart Γ A B O s) (hg : ConicLagrangianPatch Γ)
    {U : Set (E d)} (hu : IsOpen U) :
    NondegeneratePhase (patch U A L O) (phase A B L s) ∧
    phaseLift (phase A B L s) '' criticalSet (patch U A L O) (phase A B L s) ⊆ Γ := by
  have hφ : IsPhase (patch U A L O) (phase A B L s) := by
    refine ⟨⟨(hu.preimage continuous_fst).inter ((openRays h.opened).preimage
      (param A L).continuous),?_⟩,?_,?_⟩
    · rintro z ⟨hz,hp⟩
      have eq (r : ℝ) : param A L (z.1,r • z.2) = Reduction.scale (param A L z) r :=
        Prod.ext rfl (map_smul L r z.2)
      refine ⟨fun he => (chartScale h hg hp).1 (show L z.2 = 0 by rw [he,map_zero]),
        fun r hr => ⟨hz,?_⟩⟩
      rw [eq]
      obtain ⟨p,hp,t,ht,hz⟩ := hp
      exact ⟨p,hp,r*t,mul_pos hr ht,by rw [hz]; simp [Reduction.scale,smul_smul]⟩
    · exact (((L.toContinuousLinearMap.contDiff.comp contDiff_snd).clm_apply
        (B.contDiff.comp contDiff_fst)).contDiffOn).add
        (h.smooth.comp (param A L).contDiff.contDiffOn (show Set.MapsTo (param A L) (patch U A L O) _ from fun _ hz => hz.2))
    · intro z hz r hr
      have eq : param A L (z.1,r • z.2) = Reduction.scale (param A L z) r :=
        Prod.ext rfl (map_smul L r z.2)
      simp [phase,eq,(chartScale h hg hz.2).2.1 r hr,mul_add]
  have mem (z) (hz : z ∈ criticalSet (patch U A L O) (phase A B L s)) :
      phaseLift (phase A B L s) z ∈ Γ := by
    obtain ⟨u,hu,hp,hd⟩ := (chartScale h hg hz.1.2).2.2
    have hA : A u.1 = A z.1 := congrArg Prod.fst hp
    have hB : B z.1 = B u.1 := by
      have hv (v : E k) : L v (B z.1 - B u.1) = 0 := by
        have hb : fderiv ℝ (phase A B L s) z (0,v) = 0 := by
          have eq : (0,v) = ∑ i, v i • ((0:E d),EuclideanSpace.single i (1:ℝ)) :=
            by
            simpa only [map_sum,map_smul,ContinuousLinearMap.inr_apply] using congrArg (ContinuousLinearMap.inr ℝ (E d) (E k)) (expandVec v).symm
          rw [eq,map_sum]
          exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; exact smul_eq_zero_of_right _ (hz.2 i)
        rw [theta L h hz.1.2,hd] at hb
        simpa [map_sub,sub_eq_add_neg] using hb
      obtain ⟨v,hv'⟩ := L.surjective (InnerProductSpace.toDual ℝ J (B z.1 - B u.1))
      have hh := hv v
      rw [hv',InnerProductSpace.toDual_apply_apply,inner_self_eq_zero] at hh
      exact sub_eq_zero.mp hh
    have he : phaseLift (phase A B L s) z = u := by
      refine Prod.ext ((h.split z.1).symm.trans ?_) ?_
      · rw [← hA,hB,h.split]
      rw [baseEq hφ hz.1]
      ext x
      change fderiv ℝ (phase A B L s) z (x,0) = u.2 x
      rw [phaseDeriv L h hz.1.2,hd]
      have hu' : u.2.comp J.subtypeL = L z.2 := congrArg Prod.snd hp
      have ee : L z.2 (B x) = u.2 (B x) := by rw [← hu']; rfl
      change L z.2 (B x) + L 0 (B z.1) + (u.2 (A x) - L 0 (B u.1)) = u.2 x
      rw [ee,map_zero,zero_apply,zero_apply,
        add_zero,sub_zero,add_comm,← map_add,h.split]
    rwa [he]
  refine ⟨⟨hφ,fun z hz => ⟨?_,(hg _ (mem z hz)).1⟩⟩,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have eq : L (WithLp.toLp 2 c) = 0 := by
      ext y
      have he := DFunLike.congr_fun hc (y.val,(0:E k))
      rw [← expandVec (WithLp.toLp 2 c),map_sum]
      simp only [sum_apply,smul_apply,thetaJ L h hz.1.2] at he
      simpa only [sum_apply,map_smul,smul_apply,zero_apply] using he
    exact congrArg (fun t : E k => t i) (L.map_eq_zero_iff.mp eq)
  · rintro _ ⟨z,hz,rfl⟩
    exact mem _ hz

end

/-! ### Recovering symbol estimates from rescaled frequencies -/

section
open private asPartial weightRatio from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open Matching (dilate rescalePartials)

/-- Bounds on rescaled unit frequencies give the global symbol estimates.
The finite frequency range uses ordinary compactness. -/
lemma symbolUnit {f : E d × E k → ℂ} (hf : ContDiff ℝ ∞ f) {m : ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ q : E d × E k, ‖q.2‖ = c →
      ‖iteratedFDeriv ℝ j (fun z => R ^ (-m) • f (dilate R z)) q‖ ≤ C) :
    phaseSymbol Set.univ m f := by
  refine ⟨hf.contDiffOn,?_⟩
  intro K _ hk v w
  let l := v.map (fun x => (x,(0:E k))) ++ w.map (fun t => ((0:E d),t))
  let u := m - (w.length : ℝ)
  obtain ⟨C,hb⟩ := hb l.length
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and hb)
  let M := Metric.sphere (0:E k) c
  obtain ⟨D,hD⟩ := weightRatio (K := {(0:E 0)} ×ˢ M) (isCompact_singleton.prod (isCompact_sphere _ _))
    (by rintro ⟨x,y⟩ ⟨_,hy⟩; dsimp; rintro rfl; simp [M] at hy; exact hc.ne' hy.symm) (-u)
  have pos (t : E k) : 0 < rho t := by unfold rho; positivity
  have cs : Continuous (partials l f) := by
    have sm (l : List (E d × E k)) : ContDiff ℝ ∞ (partials l f) := by
      induction l with
      | nil => exact hf
      | cons x l ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (sm l).continuous
  have cr : Continuous (fun q : E d × E k => rho q.2 ^ u) :=
    (show Continuous (fun q : E d × E k => rho q.2) by unfold rho; fun_prop).rpow_const
      fun q => Or.inl (pos _).ne'
  obtain ⟨F,hF⟩ := (hk.prod (isCompact_closedBall (0:E k) (r*c))).exists_bound_of_continuousOn
    (cs.norm.div cr (fun q => (Real.rpow_pos_of_pos (pos _) u).ne')).continuousOn
  let W := ∏ i : Fin l.length, ‖l.get i‖
  have hw : 0 ≤ W := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨max (max F 0) (|C| * W * D),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro z hz
  change ‖partials l f z‖ ≤ _ * rho z.2 ^ u
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (pos _) u)]
  by_cases h : ‖z.2‖ ≤ r*c
  · exact le_max_of_le_left (le_max_of_le_left ((le_abs_self _).trans (hF z
      ⟨hz.1,by simpa [Metric.mem_closedBall] using h⟩)))
  let t := ‖z.2‖ / c
  obtain ⟨ht,he⟩ := hr t ((le_div_iff₀ hc).mpr (not_le.mp h).le)
  have hp := zero_lt_one.trans_le ht
  let q := (z.1,t⁻¹ • z.2)
  have eq : dilate t q = z := Prod.ext rfl (smul_inv_smul₀ hp.ne' z.2)
  have hq : ‖q.2‖ = c := by
    simp only [q,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    rw [← show t * c = ‖z.2‖ from div_mul_cancel₀ _ hc.ne',inv_mul_cancel_left₀ hp.ne']
  let g := fun p => t ^ (-m) • f (dilate t p)
  have hg : ContDiff ℝ ∞ g := (hf.comp (dilate t).contDiff).const_smul _
  have hd := asPartial isOpen_univ hg.contDiffOn l.get (Set.mem_univ q)
  dsimp only at hd
  rw [List.ofFn_get] at hd
  have H : t ^ (-u) * ‖partials l f z‖ ≤ |C| * W := by
    have hh := (iteratedFDeriv ℝ l.length g q).le_opNorm l.get
    rw [hd] at hh
    refine le_trans (le_of_eq ?_) (hh.trans (mul_le_mul_of_nonneg_right ((he q hq).trans
      (le_abs_self _)) hw))
    let dirs : List ((E d × E k) × ℕ) := v.map (fun x => ((x,(0:E k)),0)) ++
      w.map (fun x => (((0:E d),x),1))
    have heig : ∀ y ∈ dirs, dilate t y.1 = (t ^ (y.2:ℝ)) • y.1 := by
      simp [dirs,dilate,Prod.smul_mk]
      rintro x y n (⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩) <;> simp
    have sc := Reduction.scaleWord isOpen_univ hf.contDiffOn (dilate t) hp m dirs heig q trivial
    have e₁ : dirs.map Prod.fst = l := by simp [dirs,l,Function.comp_def]
    have e₂ : (dirs.map Prod.snd).sum = w.length := by simp [dirs,Function.comp_def,List.map_const']
    rw [e₁,e₂,← neg_sub,eq] at sc
    rw [← Real.norm_of_nonneg (Real.rpow_nonneg hp.le (-u)),← norm_smul]
    exact congrArg norm sc.symm
  have hy : (rho z.2 / t) ^ (-u) ≤ D := by
    have ee : (rho (t • q.2) / t) ^ (-u) ≤ D := hD t ht (0,q.2) ⟨rfl,by simpa [M,Metric.mem_sphere]⟩
    rwa [show t • q.2 = z.2 from smul_inv_smul₀ hp.ne' z.2] at ee
  have H' := mul_le_mul H hy (Real.rpow_nonneg (div_nonneg (pos _).le hp.le) _) (by positivity)
  rw [Real.div_rpow (pos _).le hp.le,Real.rpow_neg (pos _).le] at H'
  apply le_max_of_le_right
  convert H' using 1
  have := (Real.rpow_pos_of_pos hp (-u)).ne'
  field_simp

end

/-! ### Transport of the classical expansion -/

section
set_option synthInstance.maxSize 16384
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma jetEq {g f : X → ℂ} {p} (e : f =ᶠ[𝓝 p] g) (j) :
    Localization.jetNorm j f p = Localization.jetNorm j g p :=
  congrArg norm (e.iteratedFDeriv ℝ j).eq_of_nhds
lemma jetNormed {g : X → ℂ} {p} (hg : ContDiffAt ℝ ∞ g p) {R m C : ℝ} (hr : 0 < R)
    {j} (hb : Localization.jetNorm j g p ≤ C * R ^ m) :
    Localization.jetNorm j (fun x => R ^ (-m) • g x) p ≤ C := by
  unfold Localization.jetNorm at *
  change ‖iteratedFDeriv ℝ j (R ^ (-m) • g) p‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply (hg.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),Real.rpow_neg hr.le]
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (hb.trans_eq (mul_comm _ _))
lemma smoothL {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) :
    ContDiff ℝ ∞ f := f.contDiff
end

open private cutoffOn from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
open Matching (dilate)

structure Weight (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (O : Set (Coord I J))
    (c : ℝ) (w : E d × E k → ℂ) : Prop where
  pos : 0 < c
  smooth : ContDiffOn ℝ ∞ w {q | q.2 ≠ 0}
  hom : ∀ q, ∀ R : ℝ, 0 < R → w (dilate R q) = w q
  compact : IsCompact (tsupport w ∩ {q | ‖q.2‖ = c})
  inside : ∀ q ∈ tsupport w, ‖q.2‖ = c → param A L q ∈ O

variable {L : E k ≃L[ℝ] (J →L[ℝ] ℝ)} {w : E d × E k → ℂ} {c m : ℝ}
  {b : Coord I J → ℂ} {h : ℕ → Coord I J → ℂ} {χ : E k → ℂ}

lemma param_dilate (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (R : ℝ)
    (q : E d × E k) :
    param A L (dilate R q) = Reduction.scale (param A L q) R :=
  Prod.ext rfl (map_smul L R q.2)

lemma Weight.rays (hw : Weight A L O c w) {q} (hq : q ∈ tsupport w) (hn : q.2 ≠ 0) :
    param A L q ∈ Reduction.rays O := by
  let r := c / ‖q.2‖
  have hr := div_pos hw.pos (norm_pos_iff.mpr hn)
  have h : dilate r q ∈ tsupport w :=
    tsupport_comp_subset_preimage w (dilate r).continuous
      (show q ∈ tsupport (w ∘ dilate r) from by
        rw [show w ∘ dilate r = w from funext fun p => hw.hom p r hr]; exact hq)
  have hd : ‖(dilate r q).2‖ = c := by
    change ‖r • q.2‖ = c
    rw [norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  refine ⟨_,hw.inside _ h hd,_,inv_pos.mpr hr,?_⟩
  rw [param_dilate]
  exact Prod.ext rfl (inv_smul_smul₀ hr.ne' _).symm

lemma Weight.coeff (hw : Weight A L O c w) (ho : IsOpen O)
    (hb : ContDiffOn ℝ ∞ b (Reduction.rays O)) :
    ContDiffOn ℝ ∞ (fun q => w q * b (param A L q)) {q | q.2 ≠ 0} := by
  have hm : ContDiff ℝ ∞ (param A L) := (smoothL (X := E d × E k) (Y := Coord I J) (param A L))
  intro q hq
  by_cases hz : q ∈ tsupport w
  · exact (hw.smooth q hq).mul (((hb.contDiffAt ((openRays ho).mem_nhds
      (hw.rays hz hq))).comp q hm.contDiffAt).contDiffWithinAt)
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with p hp
  exact mul_eq_zero_of_left hp _

def main (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (w : E d × E k → ℂ)
    (χ : E k → ℂ) (b : Coord I J → ℂ) (q : E d × E k) := χ q.2 * (w q * b (param A L q))

lemma Weight.smoothMain (hw : Weight A L O c w) (ho : IsOpen O)
    (hb : ContDiffOn ℝ ∞ b (Reduction.rays O)) (hc : SymbolCutoff χ) :
    ContDiff ℝ ∞ (main A L w χ b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hz : q.2 = 0
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    have he : Tendsto Prod.snd (𝓝 q) (𝓝 (0:E k)) := hz ▸ continuousAt_snd
    filter_upwards [he.eventually hc.2.1] with p hp
    exact mul_eq_zero_of_left hp _
  exact (hc.1.contDiffAt.comp q contDiffAt_snd).mul
    ((hw.coeff ho hb).contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz))

lemma Weight.truncate (hw : Weight A L O c w) (ho : IsOpen O) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ (param A L) ⁻¹' O ∧
      ∀ q : E d × E k, ‖q.2‖ = c → g =ᶠ[𝓝 q] w := by
  let V := (param A L) ⁻¹' O ∩ {q | q.2 ≠ 0}
  have hv : IsOpen V := (ho.preimage (param A L).continuous).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  have ss : tsupport w ∩ {q | ‖q.2‖ = c} ⊆ V := fun q h =>
    ⟨hw.inside _ h.1 h.2,norm_pos_iff.mp ((show ‖q.2‖ = c from h.2).symm ▸ hw.pos)⟩
  obtain ⟨K,hK,hin,hsub⟩ := exists_compact_between hw.compact hv ss
  obtain ⟨g,hg,kg,sg,eg⟩ := cutoffOn hK hv hsub
  refine ⟨fun q => g q * w q,Reduction.smoothWeight hv hg sg (hw.smooth.mono Set.inter_subset_right),
    kg.mul_right,tsupport_mul_subset_left.trans (sg.trans Set.inter_subset_left),?_⟩
  intro q hq
  by_cases ht : q ∈ tsupport w
  · filter_upwards [isOpen_interior.eventually_mem (hin ⟨ht,hq⟩)] with p hp
    exact (congrArg (· * w p) (eg p (interior_subset hp))).trans (one_mul _)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with p hp
  simp [show w p = 0 from hp]

lemma Weight.symbol (hw : Weight A L O c w) (ho : IsOpen O)
    (hb : ContDiffOn ℝ ∞ b (Reduction.rays O)) (hc : SymbolCutoff χ)
    (bd : ∀ K ⊆ O, IsCompact K → ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
      Localization.jetNorm j (fun x => b (Reduction.scale x R)) p ≤ C * R ^ m) :
    phaseSymbol Set.univ m (main A L w χ b) := by
  obtain ⟨g,hg,kg,sg,eg⟩ := hw.truncate ho
  let G := fun (R : ℝ) (p : Coord I J) => R ^ (-m) • b (Reduction.scale p R)
  have hs (R : ℝ) (hr : 1 ≤ R) : ContDiffOn ℝ ∞ (fun x => b (Reduction.scale x R)) O :=
    hb.comp (f := ⇑(zoom I J R)) (smoothL (X := Coord I J) (Y := Coord I J) (zoom I J R)).contDiffOn (show Set.MapsTo (zoom I J R) O _ from
      fun x hx => ⟨x,hx,R,zero_lt_one.trans_le hr,rfl⟩)
  have bound (j) : ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p ∈ param A L '' tsupport g,
      Localization.jetNorm j (G R) p ≤ C := by
    obtain ⟨C,H⟩ := bd _ (Set.image_subset_iff.mpr sg)
      (kg.isCompact.image (param A L).continuous) j
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
    intro p hp
    have hR := zero_lt_one.trans_le hr
    have hm := (Set.image_subset_iff.mpr sg) hp
    exact jetNormed ((hs R hr).contDiffAt (ho.mem_nhds hm)) hR (H R hr p hp)
  apply symbolUnit (hw.smoothMain ho hb hc) hw.pos
  intro j
  obtain ⟨C,H⟩ := Reduction.transportJet (ho.preimage (param A L).continuous) ho hg kg sg
    (smoothL (X := E d × E k) (Y := Coord I J) (param A L)).contDiffOn (Set.mapsTo_preimage _ _)
    (fun r hr => (hs r hr).const_smul _) bound j
  obtain ⟨T,hT⟩ := hc.2.2
  refine ⟨C,?_⟩
  filter_upwards [H,eventually_gt_atTop (T/c),eventually_gt_atTop (0:ℝ)] with R hR ht hr
  intro q hq
  have e : (fun z => R ^ (-m) • main A L w χ b (dilate R z)) =ᶠ[𝓝 q]
      fun z => g z * G R (param A L z) := by
    have hn : T < ‖(dilate R q).2‖ := by
      change T < ‖R • q.2‖
      rwa [norm_smul,Real.norm_of_nonneg hr.le,hq,← div_lt_iff₀ hw.pos]
    filter_upwards [eg q hq,(dilate R).continuous.snd.norm.continuousAt.eventually
      (lt_mem_nhds hn)] with z hz hz'
    simp only [main,G,param_dilate,hw.hom _ _ hr,hT _ hz',one_mul,hz,Complex.real_smul,
      mul_left_comm]
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hR q

lemma Weight.classical (hw : Weight A L O c w) (ho : IsOpen O)
    (hb : Reduction.Expansion O m b h) (hc : SymbolCutoff χ) :
    classicalPhaseAmplitude Set.univ m (main A L w χ b) := by
  have hr (n : ℕ) : phaseSymbol Set.univ (m - n)
      (main A L w χ (fun p => b p - ∑ i ∈ Finset.range n, h i p)) := by
    apply hw.symbol ho (hb.1.sub (ContDiffOn.sum (fun i _ => (hb.2.1 i).1))) hc
    intro K hK hk j
    obtain ⟨C,_,H⟩ := hb.2.2 K hK hk n j
    refine ⟨C,fun R hR p hp => ?_⟩
    have he : (fun x => b (Reduction.scale x R) - ∑ i ∈ Finset.range n, h i (Reduction.scale x R))
        =ᶠ[𝓝 p] fun x => b (Reduction.scale x R) -
          ∑ i ∈ Finset.range n, R ^ (m - i) • h i x := by
      filter_upwards [ho.eventually_mem (hK hp)] with x hx
      simp only [fun i => (hb.2.1 i).2 x (memRays hx) R (zero_lt_one.trans_le hR)]
    rw [jetEq he j]
    exact H R hR p hp
  refine ⟨by simpa using hr 0,χ,fun i q => w q * h i (param A L q),hc,fun i =>
    ⟨(hw.coeff ho (hb.2.1 i).1).mono (fun _ hx => hx.2),?_⟩,?_⟩
  · intro x _ t ht R hR
    let q := (x,t)
    change w (dilate R q) * h i (param A L (dilate R q)) = _ • (w q * h i (param A L q))
    rw [hw.hom _ _ hR,param_dilate]
    by_cases hq : w q = 0
    · simp [hq]
    rw [(hb.2.1 i).2 _ (hw.rays (subset_tsupport _ hq) ht) _ hR,mul_smul_comm]
  intro n _
  have H := hr n
  unfold main at H ⊢
  simpa only [mul_sub,Finset.mul_sum] using H

end

/-! ### Bounds for the cutoff distributions on translates of a test -/

section
def shift (F v : E d → ℂ) (t : E d) := ∫ z, F z * v (z+t)

lemma continuousShift {v : E d → ℂ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    {D : Set (E d)} (hd : IsCompact D) :
    ∃ K, ∃ g : D → P102.U4.FixedSupport d ℂ K, Continuous g ∧ ∀ t z, g t z = v (z+t.val) := by
  let K : Compacts (E d) := ⟨(fun p : E d × E d => p.1 - p.2) '' (tsupport v ×ˢ D),
    (hk.isCompact.prod hd).image (continuous_fst.sub continuous_snd)⟩
  let f : D → P102.U4.FixedSupport d ℂ K := fun t =>
    ⟨fun z => v (z + t.val),hv.comp (contDiff_id.add contDiff_const),by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport (fun h => hz
        ⟨(z+t.val,t.val),⟨h,t.property⟩,add_sub_cancel_right _ _⟩)⟩
  have cf : Continuous f := by
    rw [ContDiffMapSupportedIn.continuous_iff_comp]
    intro i
    have uc := (hk.iteratedFDeriv (𝕜 := ℝ) i).uniformContinuous_of_continuous
      (hv.continuous_iteratedFDeriv (by simp))
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp uc (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun a ha => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
      (half_pos hε).le).mpr ?_) (half_lt_self hε)⟩
    intro x
    simp only [Function.comp_apply,ContDiffMapSupportedIn.structureMapCLM_apply,le_top,ite_true]
    change dist (iteratedFDeriv ℝ i (fun z => v (z+a.val)) x)
      (iteratedFDeriv ℝ i (fun z => v (z+b.val)) x) ≤ ε/2
    rw [iteratedFDeriv_comp_add_right,iteratedFDeriv_comp_add_right]
    exact (h (by rw [dist_add_left]; exact ha)).le
  exact ⟨K,f,cf,fun _ _ => rfl⟩

/-- An oscillatory cutoff limit remains bounded on all translates of a test.
Compact support reduces this to one space of fixed-support tests. -/
lemma shifts {F : ℕ → E d → ℂ} (hf : ∀ n, Continuous (F n)) {K : Set (E d)}
    (hk : IsCompact K) (hs : ∀ n, tsupport (F n) ⊆ K)
    (hl : ∀ v : TestSpace (⊤ : Opens (E d)), ∃ c, Tendsto (fun n => ∫ z, F n z * v z)
      atTop (𝓝 c)) {v : E d → ℂ} (hv : ContDiff ℝ ∞ v) (hkv : HasCompactSupport v) :
    ∃ g : E d → ℂ, Continuous g ∧ (∀ t, Tendsto (fun n => shift (F n) v t) atTop (𝓝 (g t))) ∧
      ∃ C : ℝ, ∀ n t, ‖shift (F n) v t‖ ≤ C := by
  let U : Opens (E d) := ⊤
  let T : ℕ → TestSpace U →L[ℂ] ℂ := fun n =>
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume (F n)
  have et (n) (u : TestSpace U) : T n u = ∫ z, F n z * u z := by
    unfold T
    rw [TestFunction.integralAgainstBilinCLM_eq_integral
      ((hf n).locallyIntegrable.locallyIntegrableOn _)]
    rfl
  choose c hc using hl
  have ht (u) : Tendsto (fun n => T n u) atTop (𝓝 (c u)) := by simpa only [et] using hc u
  let g := fun t => limUnder atTop (fun n => shift (F n) v t)
  have localData (D : Set (E d)) (hd : IsCompact D) :
      ContinuousOn g D ∧ (∀ t ∈ D, Tendsto (fun n => shift (F n) v t) atTop (𝓝 (g t))) ∧
      ∃ C, ∀ n t, t ∈ D → ‖shift (F n) v t‖ ≤ C := by
    obtain ⟨L,u,cu,eu⟩ := continuousShift hv hkv hd
    obtain ⟨_,hm,_,hc,_⟩ := P102.U4.fixedSupportFrechet d ℂ L
    have : (uniformity (P102.U4.FixedSupport d ℂ L)).IsCountablyGenerated :=
      IsUniformAddGroup.uniformity_countably_generated
    have : BaireSpace (P102.U4.FixedSupport d ℂ L) := BaireSpace.of_completelyPseudoMetrizable
    let i : P102.U4.FixedSupport d ℂ L →L[ℂ] TestSpace U :=
      TestFunction.ofSupportedInCLM ℂ (fun _ _ => trivial)
    let V := fun n => (T n).comp i
    have he (t : D) (n : ℕ) : shift (F n) v t = V n (u t) := by
      change _ = T n (i (u t))
      rw [et]
      exact integral_congr_ae (Eventually.of_forall fun z => congrArg (F n z * ·) (eu t z).symm)
    have h (t : D) : Tendsto (fun n => shift (F n) v t) atTop (𝓝 (c (i (u t)))) :=
      (ht _).congr' (Eventually.of_forall fun n => (he t n).symm)
    have eg (t : D) : g t = c (i (u t)) := (h t).limUnder_eq
    have lim : Tendsto (fun n x => V n x) atTop (𝓝 (c ∘ i)) := tendsto_pi_nhds.mpr fun x => ht (i x)
    have cg : Continuous (c ∘ i) := (continuousLinearMapOfTendsto V lim).continuous
    refine ⟨continuousOn_iff_continuous_domRestrict.mpr ((cg.comp cu).congr fun t => (eg t).symm),
      fun t ht => by rw [show g t = _ from eg ⟨t,ht⟩]; exact h ⟨t,ht⟩,?_⟩
    have eqc := (PolynormableSpace.banach_steinhaus (𝓕 := V) (fun x =>
      (ht (i x)).isVonNBounded_range ℂ)).equicontinuous
    have bd : ∃ C : ℝ, ∀ x ∈ Set.range u, ∀ n, ‖V n x‖ ≤ C := by
      have : CompactSpace D := isCompact_iff_compactSpace.mp hd
      refine (isCompact_range cu).induction_on
        (p := fun S => ∃ C : ℝ, ∀ x ∈ S, ∀ n, ‖V n x‖ ≤ C)
        ⟨0,by simp⟩ (fun _ _ h ⟨C,H⟩ => ⟨C,fun x hx => H _ (h hx)⟩) ?_ ?_
      · rintro _ _ ⟨A,hA⟩ ⟨B,hB⟩
        exact ⟨max A B,fun x hx n => hx.elim (fun hx => le_max_of_le_left (hA _ hx n))
          (fun hx => le_max_of_le_right (hB _ hx n))⟩
      intro x _
      obtain ⟨C,hC⟩ := (ht (i x)).norm.bddAbove_range
      refine ⟨_,mem_nhdsWithin_of_mem_nhds (Metric.equicontinuousAt_iff_right.mp
        (eqc x) 1 one_pos),C+1,?_⟩
      intro y hy n
      have e : dist (V n x) (V n y) < 1 := hy n
      have b : ‖V n x‖ ≤ C := hC (Set.mem_range_self n)
      rw [dist_comm,dist_eq_norm_sub] at e
      linarith [norm_sub_norm_le (V n y) (V n x)]
    obtain ⟨C,hC⟩ := bd
    refine ⟨C,fun n t ht => ?_⟩
    have hh := hC _ (Set.mem_range_self (f := u) ⟨t,ht⟩) n
    rw [show shift (F n) v t = _ from he ⟨t,ht⟩ n]
    exact hh
  refine ⟨g,continuous_iff_continuousAt.mpr (fun t => (localData _ (isCompact_closedBall t 1)).1.continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)),fun t => (localData _ isCompact_singleton).2.1 t rfl,?_⟩
  let D := (fun p : E d × E d => p.1 - p.2) '' (tsupport v ×ˢ K)
  obtain ⟨C,hC⟩ := (localData D ((hkv.isCompact.prod hk).image (continuous_fst.sub continuous_snd))).2.2
  refine ⟨max C 0,fun n t => ?_⟩
  by_cases ht : t ∈ D
  · exact le_max_of_le_left (hC n _ ht)
  apply le_max_of_le_right
  rw [shift,integral_eq_zero_of_ae,norm_zero]
  filter_upwards with z
  by_cases hz : F n z = 0
  · exact mul_eq_zero_of_left hz _
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h =>
    ht ⟨(_,z),⟨h,hs _ (subset_tsupport _ hz)⟩,add_sub_cancel_left _ _⟩)

end

/-! ### Approximate identity in the complementary subspace -/

section
open FourierTransform
open private windowSwap from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03

section Approx
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {τ : X → ℂ}

def invConst (k : ℕ) : ℂ := (↑((2 * π : ℝ) ^ k) : ℂ)⁻¹

def approx (τ : X → ℂ) (r : ℝ) (t : X) :=
  invConst (finrank ℝ X) * ∫ v, Complex.exp (Complex.I * inner ℝ v t) * τ (r • v)

lemma approxData (hs : ContDiff ℝ ∞ τ) (hk : HasCompactSupport τ) (h1 : τ 0 = 1) :
    Continuous (approx τ 1) ∧ Integrable (approx τ 1) ∧ (∫ t, approx τ 1 t) = 1 := by
  let a := 2 * π
  have ha : 0 < a := by unfold a; positivity
  let b := fun v : X => τ (a • v)
  have hb : ContDiff ℝ ∞ b := hs.comp (contDiff_const.smul contDiff_id)
  have k : HasCompactSupport b := hk.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
  let f := k.toSchwartzMap hb
  have he : approx τ 1 = ⇑(𝓕⁻ f : SchwartzMap X ℂ) := by
    funext t
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',approx,invConst]
    simp only [one_smul]
    let G := fun v : X => Complex.exp (Complex.I * inner ℝ v t) * τ v
    have h := Measure.integral_comp_smul_of_nonneg volume G a (hR := ha.le)
    rw [Complex.real_smul,Complex.ofReal_inv] at h
    rw [← show (∫ v, G (a • v)) = _ from h]
    apply integral_congr_ae
    filter_upwards with v
    change Complex.exp (Complex.I * ↑(inner ℝ (a • v) t)) * τ (a • v) =
      Complex.exp (↑(a * inner ℝ v t) * Complex.I) * τ (a • v)
    rw [real_inner_smul_left,mul_comm Complex.I]
  rw [he]
  refine ⟨(𝓕⁻ f : SchwartzMap X ℂ).continuous,(𝓕⁻ f : SchwartzMap X ℂ).integrable,?_⟩
  have e := congrArg (fun g : SchwartzMap X ℂ => g 0) (fourier_fourierInv_eq (F := SchwartzMap X ℂ) f)
  change (𝓕 (𝓕⁻ f : SchwartzMap X ℂ) : SchwartzMap X ℂ) 0 = τ (a • (0:X)) at e
  rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at e
  simpa [h1] using e

lemma approxScale {r : ℝ} (hr : 0 < r) (t : X) :
    approx τ r t = ((r ^ finrank ℝ X : ℝ)⁻¹ : ℝ) • approx τ 1 (r⁻¹ • t) := by
  let G := fun v : X => Complex.exp (Complex.I * ↑(inner ℝ v (r⁻¹ • t))) * τ v
  have he (v : X) : G (r • v) = Complex.exp (Complex.I * ↑(inner ℝ v t)) * τ (r • v) := by
    simp [G,real_inner_smul_left,real_inner_smul_right,← mul_assoc,hr.ne']
  unfold approx
  simp only [one_smul,← he]
  rw [Measure.integral_comp_smul_of_nonneg volume G r (hR := hr.le),mul_smul_comm]

lemma approxLim (hs : ContDiff ℝ ∞ τ) (hk : HasCompactSupport τ) (h1 : τ 0 = 1)
    {g : X → ℂ} (hg : Continuous g) {C : ℝ} (hb : ∀ t, ‖g t‖ ≤ C) :
    Tendsto (fun r : ℝ => ∫ t, approx τ r t * g t) (𝓝[>] 0) (𝓝 (g 0)) := by
  obtain ⟨hc,hi,he⟩ := approxData hs hk h1
  have hh : Tendsto (fun r : ℝ => ∫ t, approx τ 1 t * g (r • t)) (𝓝[>] 0)
      (𝓝 (∫ t, approx τ 1 t * g 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖approx τ 1 t‖ * C)
    · exact Eventually.of_forall fun r =>
        (hc.mul (hg.comp (continuous_const.smul continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun r => Eventually.of_forall fun t => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · exact hi.norm.mul_const _
    · filter_upwards with t
      simpa only [zero_smul] using
        (show Continuous (fun r : ℝ => approx τ 1 t * g (r • t)) by fun_prop).continuousWithinAt
          (x := 0) (s := Set.Ioi 0) |>.tendsto
  rw [integral_mul_const,he,one_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp_rw [approxScale hr,smul_mul_assoc]
  rw [integral_smul]
  have he' := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun t => approx τ 1 t * g (r • t)) hr.le
  simp only [smul_inv_smul₀ hr.ne'] at he'
  rw [he',inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

end Approx

def invPiece (A : E d →L[ℝ] I) (B : E d →L[ℝ] J) (F : Coord I J → ℂ)
    (τ : J → ℂ) (r : ℝ) (z : E d) :=
  invConst (finrank ℝ J) * ∫ v : J, Complex.exp (Complex.I * inner ℝ v (B z)) *
    F (A z,InnerProductSpace.toDual ℝ J v) * τ (r • v)

lemma swapPiece (hab : ∀ z, (A z : E d) + (B z : E d) = z) {F : E d → ℂ}
    (hf : Continuous F) (hk : HasCompactSupport F) {τ : J → ℂ}
    (hs : ContDiff ℝ ∞ τ) (ht : HasCompactSupport τ) (h1 : τ 0 = 1)
    {r : ℝ} (hr : 0 < r) {v : E d → ℂ} (hv : Continuous v) (hkv : HasCompactSupport v) :
    (∫ z, invPiece A B (Reduction.ft F) τ r z * v z) =
      ∫ t : J, approx τ r t * shift F v t.val := by
  obtain ⟨ca,ia,_⟩ := approxData hs ht h1
  have c : Continuous (approx τ r) := by
    simp_rw [show approx τ r = _ from funext (approxScale (τ := τ) hr)]
    exact (continuous_const (y := (r ^ finrank ℝ J)⁻¹)).smul (ca.comp ((continuous_const (y := r⁻¹)).smul continuous_id))
  have i : Integrable (approx τ r) := by
    rw [show approx τ r = _ from funext (approxScale (τ := τ) hr)]
    exact (ia.comp_smul (inv_ne_zero hr.ne')).smul ((r ^ finrank ℝ J)⁻¹)
  have e (z) : invPiece A B (Reduction.ft F) τ r z =
      ∫ t : J, F (z-t.val) * approx τ r t := by
    let f : J → ℂ := fun y => F ((A z:E d) + y)
    have hL : Isometry (fun y : J => (A z:E d) + y) := Isometry.of_dist_eq
      fun x y => by rw [dist_add_left]; rfl
    have cf : Continuous f := hf.comp hL.continuous
    have if' : Integrable f := cf.integrable_of_hasCompactSupport (hk.comp_isClosedEmbedding hL.isClosedEmbedding)
    have cp : Continuous (fun v : J => τ (r • v)) := hs.continuous.comp (show Continuous (fun v : J => r • v) by fun_prop)
    have ip := cp.integrable_of_hasCompactSupport (μ := volume) (ht.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne'))
    have H := windowSwap _ _ cf if' cp ip (B z) (invConst (finrank ℝ J))
    change (∫ y, f y * approx τ r (B z-y)) = invPiece A B (Reduction.ft F) τ r z at H
    rw [← H,← integral_sub_left_eq_self (fun t : J => F (z-t.val) * approx τ r t) volume (B z)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      have hy : z - ((B z - y : J) : E d) = (A z:E d) + y := by
        rw [Submodule.coe_sub,sub_sub_eq_add_sub,add_sub_right_comm,← eq_sub_iff_add_eq.mpr (hab z)]
      dsimp only; rw [hy])
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hk
  have ii : Integrable (fun p : E d × J => (F (p.1 - p.2.val) * approx τ r p.2) * v p.1)
      (volume.prod volume) := by
    apply ((hv.integrable_of_hasCompactSupport hkv).mul_prod i).norm.const_mul C |>.mono'
    · exact ((hf.comp (continuous_fst.sub (J.subtypeL.continuous.comp continuous_snd)) |>.mul
        (c.comp continuous_snd)).mul (hv.comp continuous_fst)).aestronglyMeasurable
    filter_upwards with p
    simp only [norm_mul]
    rw [mul_comm ‖v _‖,← mul_assoc]
    gcongr
    exact hC _
  simp_rw [e,← integral_mul_const]
  rw [integral_integral_swap ii]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_add_right_eq_self _ t.val,shift,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [add_sub_cancel_right]; ring)

end

/-! ### Partial Fourier convergence through zero frequency -/

section
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 400000
variable {Ω : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}
open Reduction (partialTransform partialLimit RestrictedProjection)
open private compactAround from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- Modulating the input moves an arbitrary compact frequency window off zero. -/
lemma translateTransform (h : localizedCleanPhase ⊤ Ω φ e Γ μ a)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) (u : J →L[ℝ] ℝ) :
    ∃ a', localizedCleanPhase ⊤ Ω φ e Γ μ a' ∧ RestrictedProjection J Ω φ a' ∧
      ∀ χ R (p : Coord I J), partialTransform φ a χ R p =
        partialTransform φ a' χ R (p.1,p.2-u) := by
  let M := fun z : E d × E N => Complex.exp (-Complex.I * u (B z.1))
  have hm : ContDiff ℝ ∞ M := contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((u.comp B).contDiff.comp contDiff_fst)) |>.cexp
  let a' := fun z => M z * a z
  have he : tsupport a' = tsupport a := by
    exact congrArg closure (Set.ext fun z => by simp [Function.mem_support,a',M])
  have ha : classicalPhaseAmplitude (⊤ : Opens (E d)) μ a' :=
    Principal.multiplierEuclidean h.2.2.1 hm (hm.contDiffOn.mul h.2.2.1.1.1) (T := 0) (fun _ _ => rfl)
  have ag {D} (ha : angularLocalization D a) : angularLocalization D a' := by
    unfold angularLocalization
    rw [he]
    exact ha
  obtain ⟨D,hD,hD',haD,pr⟩ := hj
  refine ⟨a',⟨h.1,h.2.1,ha,ag h.2.2.2.1,by rw [he]; exact h.2.2.2.2⟩,
    ⟨D,hD,hD',ag haD,pr⟩,?_⟩
  intro χ R p
  apply integral_congr_ae
  filter_upwards with y
  have ht := (Reduction.firstProj hij hab p.1 y).2
  simp only [Reduction.slice,phaseCutoffKernel,a',M,ht,sub_apply,
    Complex.ofReal_sub]
  simp only [← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he : Complex.exp (-Complex.I * (↑(p.2 y) - ↑(u y))) * Complex.exp (-Complex.I * u y) =
      Complex.exp (-Complex.I * p.2 y) := by rw [← Complex.exp_add]; congr 1; ring
  rw [← he]
  ring

lemma properCompact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] {K : Set X} (hk : IsCompact K) : ¬ Set.univ ⊆ K := fun hc => noncompact_univ _ (hk.of_isClosed_subset isClosed_univ hc)

lemma fullTransform (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) [Nontrivial (J →L[ℝ] ℝ)]
    {K : Set (Coord I J)} (hk : IsCompact K) {χ : E N → ℂ} (hχ : FrequencyCutoff χ) :
    ContDiffOn ℝ ∞ (partialLimit φ a) (interior K) ∧
    (∀ p ∈ K, Tendsto (fun R => partialTransform φ a χ R p) atTop (𝓝 (partialLimit φ a p))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
      ‖partialTransform φ a χ R p - partialLimit φ a p‖ ≤ C * R⁻¹ := by
  have hn : ¬ Set.univ ⊆ Prod.snd '' K := by
    intro hc
    exact properCompact (X := J →L[ℝ] ℝ) (hk.image continuous_snd) hc
  obtain ⟨u,_,hu⟩ := Set.not_subset.mp hn
  obtain ⟨b,hb,hj',he⟩ := translateTransform h hj hij hab u
  let F := fun p : Coord I J => (p.1,p.2-u)
  have cf : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hf : F '' K ⊆ Reduction.punctured I J := by
    rintro _ ⟨p,hp,rfl⟩
    exact fun h => hu ⟨p,hp,sub_eq_zero.mp h⟩
  have eq (p : Coord I J) : partialLimit φ a p = partialLimit φ b (F p) := by
    unfold partialLimit
    simp_rw [he]
    rfl
  obtain ⟨ht,C,hC,bd⟩ := Reduction.partialConvergence hb hne hj' (hk.image cf.continuous) hf hχ
  refine ⟨((Reduction.partialSmooth hb hne hj').comp cf.contDiffOn
    (show Set.MapsTo F (interior K) _ from fun p hp => hf (Set.mem_image_of_mem F
      (interior_subset hp)))).congr (fun p _ => eq p),?_,C,hC,?_⟩
  · intro p hp
    simp_rw [eq,he]
    exact ht _ (Set.mem_image_of_mem F hp)
  filter_upwards [bd] with R hr
  intro p hp
  rw [eq,he]
  exact hr _ (Set.mem_image_of_mem F hp)

lemma smoothTransform (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) [Nontrivial (J →L[ℝ] ℝ)] :
    ContDiff ℝ ∞ (partialLimit (I := I) (J := J) φ a) := by
  obtain ⟨χ,hχ⟩ := existsCut N
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨K,hK,hp,_⟩ := compactAround (X := Coord I J) isOpen_univ (Set.mem_univ p)
  exact (fullTransform h hne hj hij hab hK hχ).1.contDiffAt
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hp))

end

/-! ### Inversion on arbitrary tests -/

section
variable {Ω : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}
  {τ : J → ℂ} {χ : E N → ℂ}
open Reduction (partialTransform partialLimit RestrictedProjection)
open private smoothPartial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03

lemma pairLimit {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace X] [MeasureSpace Y]
    [BorelSpace X] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure X)]
    [IsLocallyFiniteMeasure (volume : Measure Y)] [SecondCountableTopology X]
    [SecondCountableTopology Y] {g : X × Y → ℂ} (hg : Continuous g)
    (hk : HasCompactSupport g) {f : ℕ → X × Y → ℂ} (hf : ∀ n, Continuous (f n))
    {l : X × Y → ℂ} (hl : Continuous l)
    (h : ∀ p ∈ tsupport g, Tendsto (fun n => f n p) atTop (𝓝 (l p)))
    {C : ℝ} (hc : ∀ᶠ n in atTop, ∀ p ∈ tsupport g, ‖f n p‖ ≤ C) :
    Tendsto (fun n => ∫ x, ∫ y, f n (x,y) * g (x,y)) atTop
      (𝓝 (∫ x, ∫ y, l (x,y) * g (x,y))) := by
  have he (a : X × Y → ℂ) (ha : Continuous a) :
      (∫ x, ∫ y, a (x,y) * g (x,y)) = ∫ p, a p * g p ∂volume.prod volume :=
    (integral_prod _ ((ha.mul hg).integrable_of_hasCompactSupport hk.mul_left)).symm
  simp_rw [fun n => he (f n) (hf n),he l hl]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => C * ‖g p‖)
    (Eventually.of_forall fun n => ((hf n).mul hg).aestronglyMeasurable) ?_
    ((hg.integrable_of_hasCompactSupport hk).norm.const_mul C) ?_
  · filter_upwards [hc] with n hn
    filter_upwards with p
    by_cases hp : p ∈ tsupport g
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hn p hp) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hp]
  filter_upwards with p
  by_cases hp : p ∈ tsupport g
  · exact (h p hp).mul_const _
  simp [image_eq_zero_of_notMem_tsupport hp]

lemma inverseWindow (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) [Nontrivial (J →L[ℝ] ℝ)]
    (hχ : FrequencyCutoff χ) (hs : ContDiff ℝ ∞ τ) (ht : HasCompactSupport τ)
    {r : ℝ} (hr : 0 < r) {v : E d → ℂ} (hv : Continuous v) (hkv : HasCompactSupport v) :
    Tendsto (fun n : ℕ => ∫ z, invPiece A B (Reduction.ft (phaseCutoffKernel φ a χ ((2^n:ℝ)⁻¹))) τ r z * v z)
      atTop (𝓝 (∫ z, invPiece A B (partialLimit φ a) τ r z * v z)) := by
  let p : E d × J → Coord I J := fun z => (A z.1,InnerProductSpace.toDual ℝ J z.2)
  have cp : Continuous p := (A.continuous.comp continuous_fst).prodMk
    ((InnerProductSpace.toDual ℝ J).continuous.comp continuous_snd)
  let g := fun z : E d × J => invConst (finrank ℝ J) * Complex.exp (Complex.I * inner ℝ z.2 (B z.1)) *
    τ (r • z.2) * v z.1
  have cg : Continuous g := by unfold g; have := hs.continuous; fun_prop
  have kg : HasCompactSupport g := by
    have ht' : HasCompactSupport (fun y : J => τ (r • y)) :=
      ht.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
    refine HasCompactSupport.intro (hkv.isCompact.prod ht'.isCompact) fun z hz => ?_
    by_cases h : z.1 ∈ tsupport v
    · have he : τ (r • z.2) = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y : J => τ (r • y)) (fun h' => hz ⟨h,h'⟩)
      simp [g,he]
    simp [g,image_eq_zero_of_notMem_tsupport h]
  let F := fun n : ℕ => partialTransform φ a χ (2^n) ∘ p
  let l := partialLimit φ a ∘ p
  have cf (n) : Continuous (F n) := by
    obtain ⟨hf,hk⟩ := Reduction.cutoffKernelRegular h hne _ hχ ((2^n:ℝ)⁻¹) (by positivity)
    exact (smoothPartial (I := I) (J := J) hf hk).continuous.comp cp
  have cl : Continuous l := (smoothTransform h hne hj hij hab).continuous.comp cp
  obtain ⟨_,eq,C,hC,bd⟩ := fullTransform h hne hj hij hab (kg.isCompact.image cp) hχ
  obtain ⟨M,hM⟩ := kg.isCompact.exists_bound_of_continuousOn cl.continuousOn
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have hh : ∀ᶠ n in atTop, ∀ z ∈ tsupport g, ‖F n z‖ ≤ C + M := by
    filter_upwards [ht.eventually bd] with n hn
    intro z hz
    have H : ‖F n z - l z‖ ≤ C * (2^n:ℝ)⁻¹ := hn _ (Set.mem_image_of_mem _ hz)
    have hi : (2^n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith [norm_sub_norm_le (F n z) (l z),hM z hz,mul_le_of_le_one_right hC hi]
  have he (b : Coord I J → ℂ) (x : E d) :
      invPiece A B b τ r x * v x = ∫ y, b (p (x,y)) * g (x,y) := by
    rw [invPiece,← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [g,p]; ring
  simp_rw [he]
  exact pairLimit cg kg cf cl (fun z hz => (eq _ (Set.mem_image_of_mem _ hz)).comp ht) hh

lemma inverseLimit (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) [Nontrivial (J →L[ℝ] ℝ)]
    (hz : Regularizers.lowZero a) (hχ : FrequencyCutoff χ)
    (hs : ContDiff ℝ ∞ τ) (ht : HasCompactSupport τ) (h1 : τ 0 = 1)
    {v : E d → ℂ} (hv : ContDiff ℝ ∞ v) (hkv : HasCompactSupport v) :
    ∃ c, Tendsto (fun ε => ∫ z, phaseCutoffKernel φ a χ ε z * v z) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun r => ∫ z, invPiece A B (partialLimit φ a) τ r z * v z) (𝓝[>] 0) (𝓝 c) := by
  let F := fun n : ℕ => phaseCutoffKernel φ a χ ((2^n:ℝ)⁻¹)
  have hF (n) := Reduction.cutoffKernelRegular h hne _ hχ ((2^n:ℝ)⁻¹) (by positivity)
  have e : Tendsto (fun n : ℕ => (2^n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have lim (u) (hu : ContDiff ℝ ∞ u) (ku : HasCompactSupport u) :=
    Limit.cleanLimit h.2.1 (show phaseSymbol Set.univ μ a from h.2.2.1.1) h.2.2.2.1 hz
      (Regularizers.ordinary h.2.1.1.1 hχ) hu ku
  obtain ⟨K,hK,_,hL⟩ := h.2.2.2.1
  have hf (n : ℕ) : tsupport (F n) ⊆ Prod.fst '' K := by
    refine closure_minimal ?_ (hK.image continuous_fst).isClosed
    intro z hq
    by_contra hn
    apply hq
    have eq (t : E N) : a (z,t) = 0 := by
      by_cases ht : t = 0
      · subst t; exact hz.self_of_nhds z
      exact image_eq_zero_of_notMem_tsupport fun ha => hn ⟨_,hL _ ha ht,rfl⟩
    simp [F,phaseCutoffKernel,eq]
  obtain ⟨g,cg,hg,C,bd⟩ := shifts (fun n => (hF n).1.continuous) (hK.image continuous_fst)
    hf (fun u => (lim u u.contDiff u.hasCompactSupport).imp (fun c hc => hc.comp e)) hv hkv
  obtain ⟨c,hc⟩ := lim v hv hkv
  have eg : c = g 0 := tendsto_nhds_unique (hc.comp e) (by simpa [shift,Function.comp_def,F,Regularizers.pairing] using hg 0)
  refine ⟨c,hc,?_⟩
  rw [eg]
  apply (approxLim hs ht h1 (cg.comp J.subtypeL.continuous)
    (C := C) (fun t => le_of_tendsto (hg t.val).norm (Eventually.of_forall fun n => bd n _))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  refine tendsto_nhds_unique (f := fun n => ∫ z, invPiece A B (Reduction.ft (F n)) τ r z * v z)
    ?_ (inverseWindow h hne hj hij hab hχ hs ht hr hv.continuous hkv)
  simp_rw [fun n => swapPiece (F := F n) hab (hF n).1.continuous (hF n).2 hs ht h1 hr hv.continuous hkv]
  obtain ⟨ca,ia,_⟩ := approxData hs ht h1
  have car : Continuous (approx τ r) := by
    rw [show approx τ r = _ from funext (approxScale (τ := τ) hr)]
    exact (continuous_const (y := (r ^ finrank ℝ J)⁻¹)).smul (ca.comp
      ((continuous_const (y := r⁻¹)).smul continuous_id))
  have iar : Integrable (approx τ r) := by
    rw [show approx τ r = _ from funext (approxScale (τ := τ) hr)]
    exact (ia.comp_smul (inv_ne_zero hr.ne')).smul ((r ^ finrank ℝ J)⁻¹)
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖approx τ r t‖ * C) ?_
    (Eventually.of_forall fun n => Eventually.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bd n _) (norm_nonneg _))
    (iar.norm.mul_const _) (Eventually.of_forall fun t => (hg t.val).const_mul _)
  filter_upwards with n
  refine car.aestronglyMeasurable.mul ?_
  exact (show Continuous (fun p : J × E d => F n p.2 * v (p.2 + p.1.val)) from
    ((hF n).1.continuous.comp continuous_snd).mul
      (hv.continuous.comp (continuous_snd.add (J.subtypeL.continuous.comp continuous_fst)))
    ).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end

/-! ### Rapid decrease off the projected critical rays -/

section
open Reduction Localization
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

variable {Ω D : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}

lemma enlarge {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {K O : Set X} (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O) :
    ∃ P, IsCompact P ∧ K ⊆ interior P ∧ P ⊆ O := exists_compact_between hk ho hs

/-- In an open cone avoiding projected stationary rays the rescaled partial
transform and every derivative are rapidly decreasing. -/
lemma awayBounds (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hD : IsPhase D φ) (ds : D ⊆ Ω) (hd : angularLocalization D a)
    (pr : projected J D φ) (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0)
    (hij : IsCompl I J) (hab : ∀ z, (A z : E d) + (B z : E d) = z)
    (ho : IsOpen O) (hn : O ⊆ punctured I J)
    (hex : ∀ u ∈ criticalSet D φ, ∀ r : ℝ, 0 < r →
      scale (project I J A (phaseLift φ u)) r ∉ O)
    (m : ℝ) (K : Set (Coord I J)) (hK : K ⊆ O) (hk : IsCompact K) (j : ℕ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
      jetNorm j (fun x => partialLimit φ a (scale x R)) p ≤ C * R ^ m := by
  obtain ⟨P,hP,hi,hP'⟩ := enlarge (X := Coord I J) hk ho hK
  obtain ⟨χ,hχ,kχ⟩ := smallCut N
  obtain ⟨b,hb,eb⟩ := mixedMask hD hd pr (delta_annular hχ) ho hn hP hP'
  have hb' : Localized I J Ω φ O b := by
    refine ⟨hb.1,hb.2.1,?_⟩
    intro z he ht
    obtain ⟨hq,hw,hp,hc⟩ := hb.2.2 _ he ht
    exact ⟨ds hq,hw,hp,fun h => hc ⟨hq,h.2⟩⟩
  have ha : Away I J Ω φ b := by
    intro z he ht hc eq bad
    obtain ⟨hq,hw,_,_⟩ := hb.2.2 _ he ⟨ht.1.le,ht.2.le⟩
    have hp := sub_pos.mpr ht.2
    let u := point I J z.1.1 z.1.2
    have q : u ∈ criticalSet D φ := ⟨hq,eq.2⟩
    apply hex u q ((1-z.2)⁻¹ * z.2) (mul_pos (inv_pos.mpr hp) ht.1)
    have ee : scale (project I J A (phaseLift φ u)) ((1-z.2)⁻¹ * z.2) = z.1.1 := by
      apply Prod.ext (firstProj hij hab z.1.1.1 z.1.2.1).1
      change ((1-z.2)⁻¹ * z.2) • (phaseLift φ u).2.comp J.subtypeL = _
      rw [mul_smul]
      exact (congrArg ((1-z.2)⁻¹ • ·) bad).trans (inv_smul_smul₀ hp.ne' _)
    rwa [ee]
  let S : Coord I J → ℝ := fun _ => 0
  have H := (localization I J (volume.prod volume) h.2.1.1 h.1 h.2.2.1.1
    ho (contDiffOn_const (c := (0:ℝ))) hb').2
  have rapid : Rapid (tailSum φ a S b) := ⟨fun R hR => (H.1 R hR).1,H.2 ha⟩
  obtain ⟨C,_,bound⟩ := (rapid.constMul (phaseFactor d N)).any j m
  obtain ⟨c,hc⟩ := profiles h.2.2.1
  let ρ : Param I J N → ℝ := fun _ => 0
  have hr : Bump ρ := ⟨contDiff_const,HasCompactSupport.zero,fun _ => le_rfl⟩
  have sr : ∀ u ∈ tsupport ρ, readInput u ∈ Ω := by simp [ρ]
  refine ⟨C,fun R hR p hp => ?_⟩
  have eq : (fun x => partialLimit φ a (scale x R)) =ᶠ[𝓝 p] phaseFactor d N • tailSum φ a S b R := by
    filter_upwards [isOpen_interior.eventually_mem (hi hp)] with x hx
    have hxx := interior_subset hx
    have hx' : x.2 ≠ 0 := hn (hP' hxx)
    have em : Matches a (delta χ) ρ b x := by
      intro L R hl hr u
      have ht : L/(L+R) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
      simpa [ρ,Normal.point,point] using eb x hxx u _ ht L hl
    have E := seriesIdentity h hne ⟨D,ds,hD,hd,pr⟩ hc ho (S := S) contDiffOn_const
      hb' hr sr hχ kχ hz hR x hx' em
    simpa [S,removePhase,ρ,stationaryIntegral,localizedWave,smul_eq_mul] using E
  rw [jetEq eq]
  exact bound R hR p

end

/-! ### Differentiation under a rapidly converging integral -/

section
open private dp dpData from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FixedFiberExpansion

section Integration
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E d × E k → F}

def Dom (f : E d × E k → F) : Prop :=
  ∀ j : ℕ, ∃ G : E k → ℝ, Integrable G ∧
    ∀ x t, ‖iteratedFDeriv ℝ j (fun z => f (z,t)) x‖ ≤ G t

omit [CompleteSpace F] in
lemma domD (hf : ContDiff ℝ ∞ f) (h : Dom f) : Dom (dp f) := by
  intro j
  obtain ⟨G,hG,H⟩ := h (j+1)
  refine ⟨G,hG,fun x t => ?_⟩
  have he : (fun z => dp f (z,t)) = fderiv ℝ (fun z => f (z,t)) := by
    funext z
    exact ((hf.differentiable (by simp) (z,t)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z t)).fderiv.symm
  rw [he,norm_iteratedFDeriv_fderiv]
  exact H x t

omit [CompleteSpace F] in
lemma dom0 (h : Dom f) : ∃ G : E k → ℝ, Integrable G ∧ ∀ x t, ‖f (x,t)‖ ≤ G t := by
  obtain ⟨G,hG,H⟩ := h 0
  exact ⟨G,hG,fun x t => by simpa using H x t⟩

lemma smoothIntegral (hf : ContDiff ℝ ∞ f) (h : Dom f) :
    ContDiff ℝ ∞ (fun x => ∫ t, f (x,t)) := by
  rw [contDiff_infty]
  intro j
  induction j generalizing F with
  | _ =>
    have hd := (dpData hf).1
    have hh := domD hf h
    obtain ⟨G,hG,H⟩ := dom0 hh
    obtain ⟨W,hW,H'⟩ := dom0 h
    have derv (p : E d) : HasFDerivAt (fun x => ∫ t, f (x,t)) (∫ t, dp f (p,t)) p := by
      have meas (q : E d) := (hf.continuous.comp
        ((continuous_const (y := q)).prodMk (continuous_id' (X := E k)))).aestronglyMeasurable (μ := volume)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun q x => f (q,x))
        (F' := fun q x => dp f (q,x)) (bound := G)
        (Filter.univ_mem) (.of_forall meas) (hW.mono' (meas p) (.of_forall (H' p)))
        (hd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (.of_forall fun t x _ => H x t) hG (.of_forall fun t x _ =>
          (hf.differentiable (by simp) (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t))
    first
    | exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p => (derv p).continuousAt)
    | rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (derv p).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (fun x => ∫ t, f (x,t)) = _ from funext fun x => (derv x).fderiv]
      solve_by_elim
end Integration

lemma partSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    (h : ContDiff ℝ ∞ f) (l : List X) : ContDiff ℝ ∞ (partials l f) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def Fast (b : E k → E d → ℂ) : Prop :=
  (∀ t, ContDiff ℝ ∞ (b t)) ∧
  ∀ (l : List (E d)) (n : ℕ), ∃ C : ℝ, ∀ x t,
    rho t ^ n * ‖partials l (b t) x‖ ≤ C

lemma rhoBig (t : E k) : 0 < rho t ∧ ‖t‖ ≤ rho t ∧ 1 ≤ rho t := by
  unfold rho
  exact ⟨by positivity,Real.le_sqrt_of_sq_le (by linarith),Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖t‖])⟩

lemma symbolFast {b : E d × E k → ℂ} (hb : ∀ m, phaseSymbol Set.univ m b)
    {K : Set (E d)} (hk : IsCompact K) (hs : ∀ q ∈ tsupport b, q.1 ∈ K) :
    Fast (fun t x => b (x,t)) := by
  have hh : ContDiff ℝ ∞ b := by simpa [contDiffOn_univ] using (hb 0).1
  refine ⟨fun t => hh.comp (contDiff_id.prodMk contDiff_const),?_⟩
  intro l n
  let u := fun x : E d => (x,(0:E k))
  have eq (t : E k) (l : List (E d)) :
      partials l (fun x => b (x,t)) = fun x => partials (l.map u) b (x,t) := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      funext x
      change fderiv ℝ (partials l (fun z => b (z,t))) x v = _
      rw [ih]
      have hd := ((partSmooth hh (l.map u)).differentiable (by simp) (x,t)).hasFDerivAt.comp (f := fun u => (u,t)) x (hasFDerivAt_prodMk_left x t)
      exact DFunLike.congr_fun hd.fderiv v
  obtain ⟨C,hC,H⟩ := (hb (-(n:ℝ))).2 K (Set.subset_univ _) hk l []
  refine ⟨C,fun x t => ?_⟩
  rw [eq]
  by_cases h : x ∈ K
  · specialize H (x,t) ⟨h,trivial⟩
    simp only [List.length_nil,List.map_nil,List.append_nil,Nat.cast_zero,sub_zero,
      Real.rpow_neg (rhoBig t).1.le,Real.rpow_natCast] at H
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos (rhoBig t).1 n)).mp
      (by rwa [div_eq_mul_inv]))
  have he : b =ᶠ[𝓝 (x,t)] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun e => h (hs _ e))
  have hz : ∀ l, partials l b =ᶠ[𝓝 (x,t)] 0 := by
    intro l
    induction l with
    | nil => exact he
    | cons v l ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
      change fderiv ℝ (partials l b) z v = 0
      simp [hz]
  dsimp only
  rw [show partials (l.map u) b (x,t) = 0 from (hz _).eq_of_nhds,norm_zero,mul_zero]
  exact hC

lemma partAppend (l : List (E d)) (v : E d) (b : E d → ℂ) :
    partials (l ++ [v]) b = partials l (fun z => fderiv ℝ b z v) := by
  simp [partials,List.foldr_append]

lemma partAdd {a b : E d → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (l : List (E d)) (c : ℂ) : partials l (fun z => c * a z + b z) =
      fun z => c * partials l a z + partials l b z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    funext z
    change fderiv ℝ (partials l _) z x = _
    have d := (((partSmooth ha l).differentiable (by simp) z).hasFDerivAt.const_mul c).add
      ((partSmooth hb l).differentiable (by simp) z).hasFDerivAt
    rw [ih]
    exact DFunLike.congr_fun d.fderiv x

lemma Fast.step {b : E k → E d → ℂ} (hb : Fast b) (v : E d)
    (c : E k → ℂ) {D : ℝ} (hd : 0 ≤ D) (hc : ∀ t, ‖c t‖ ≤ D * rho t) :
    Fast (fun t z => c t * b t z + fderiv ℝ (b t) z v) := by
  have h (t) := partSmooth (hb.1 t) [v]
  refine ⟨fun t => (contDiff_const.mul (hb.1 t)).add (h t),fun l n => ?_⟩
  obtain ⟨C,H⟩ := hb.2 l (n+1)
  obtain ⟨E',H'⟩ := hb.2 (l ++ [v]) n
  refine ⟨D*C+E',fun x t => ?_⟩
  have hp := (rhoBig t).1
  change rho t ^ n * ‖partials l (fun z => c t * b t z + partials [v] (b t) z) x‖ ≤ _
  rw [partAdd (hb.1 t) (h t)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,norm_mul]
  apply add_le_add _ (by simp_rw [partAppend] at H'; exact H' x t)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc t) (norm_nonneg _))
    (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (H x t) hd using 1
  ring

end

/-! ### Oscillatory factors and integrable derivative bounds -/

section
set_option synthInstance.maxSize 32768
open private boundedJets asPartial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable (B : E d →L[ℝ] J) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ))

def osc (b : E d × E k → ℂ) (q : E d × E k) :=
  Complex.exp (Complex.I * ↑(L q.2 (B q.1))) * b q

lemma oscSmooth {b : E d × E k → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (osc B L b) := by
  have he : ContDiff ℝ ∞ (fun q : E d × E k => L q.2 (B q.1)) :=
    (L.toContinuousLinearMap.contDiff.comp contDiff_snd).clm_apply (B.contDiff.comp contDiff_fst)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp he)).cexp.mul hb

lemma oscFast (hL : ∀ t, ‖L t‖ = ‖t‖) {b : E k → E d → ℂ} (hb : Fast b) :
    ∀ (l : List (E d)) (n : ℕ), ∃ C : ℝ, ∀ x t, rho t ^ n *
      ‖partials l (fun z => Complex.exp (Complex.I * ↑(L t (B z))) * b t z) x‖ ≤ C := by
  intro l
  induction l using List.reverseRecOn generalizing b with
  | nil =>
    intro n
    obtain ⟨C,H⟩ := hb.2 [] n
    refine ⟨C,fun x t => ?_⟩
    simpa [partials,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_comm Complex.I] using H x t
  | append_singleton l v ih =>
    let c := fun t => Complex.I * ↑(L t (B v))
    have hc (t) : ‖c t‖ ≤ ‖B v‖ * rho t := by
      simp only [c,norm_mul,Complex.norm_I,Complex.norm_real,one_mul]
      refine ((L t).le_opNorm _).trans ?_
      rw [hL,mul_comm]
      exact mul_le_mul_of_nonneg_left (rhoBig t).2.1 (norm_nonneg _)
    intro n
    obtain ⟨C,H⟩ := ih (hb.step v c (by positivity) hc) n
    refine ⟨C,fun x t => ?_⟩
    rw [partAppend]
    have he : (fun z => fderiv ℝ (fun y => Complex.exp (Complex.I * ↑(L t (B y))) * b t y) z v)
        = fun z => Complex.exp (Complex.I * ↑(L t (B z))) * (c t * b t z + fderiv ℝ (b t) z v) := by
      funext z
      have derv := (((Complex.ofRealCLM.comp ((L t).comp B)).hasFDerivAt (x := z)).const_mul
        Complex.I).cexp.mul ((hb.1 t).differentiable (by simp) z).hasFDerivAt
      refine (DFunLike.congr_fun derv.fderiv v).trans ?_
      simp [c]
      ring
    rw [he]
    exact H x t

lemma oscDom (hL : ∀ t, ‖L t‖ = ‖t‖) {b : E d × E k → ℂ} (hb : ∀ m, phaseSymbol Set.univ m b)
    {K : Set (E d)} (hk : IsCompact K) (hs : ∀ q ∈ tsupport b, q.1 ∈ K) :
    Dom (osc B L b) := by
  have hh : ContDiff ℝ ∞ b := by simpa [contDiffOn_univ] using (hb 0).1
  intro j
  let n := finrank ℝ (E k) + 1
  have hj : (finrank ℝ (E k) : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
  have hi : Integrable (fun t : E k => ((1 + ‖t‖)^n)⁻¹) := by
    refine (integrable_one_add_norm (E := E k) (μ := volume) hj).congr ?_
    filter_upwards with t
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  let T := fun q : E d × E k => rho q.2 ^ n •
    iteratedFDeriv ℝ j (fun z => osc B L b (z,q.2)) q.1
  obtain ⟨C,H⟩ := boundedJets T (by
    intro v
    obtain ⟨C,H⟩ := oscFast B L hL (symbolFast hb hk hs) (List.ofFn v) n
    refine ⟨C,fun q => ?_⟩
    have he := asPartial isOpen_univ ((oscSmooth B L hh).comp
      (contDiff_id.prodMk (contDiff_const (c := q.2)))).contDiffOn v (Set.mem_univ q.1)
    simp only [T,smul_apply,norm_smul,
      Real.norm_of_nonneg (pow_nonneg (rhoBig q.2).1.le n)]
    change _ * ‖iteratedFDeriv ℝ j ((osc B L b) ∘ fun z => (id z,q.2)) q.1 v‖ ≤ _
    rw [show iteratedFDeriv ℝ j _ _ v = _ from he]
    exact H q.1 q.2)
  refine ⟨_,hi.const_mul ((2:ℝ)^n*C),fun x t => ?_⟩
  specialize H (x,t)
  simp only [T,norm_smul,Real.norm_of_nonneg (pow_nonneg (rhoBig t).1.le n)] at H
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have h : 1 + ‖t‖ ≤ 2 * rho t := by linarith [(rhoBig t).2.1,(rhoBig t).2.2]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end

/-! ### Removal of a frequency cutoff in the smooth remainder -/

section
def truncated (c : ℂ) (f : E d × E k → ℂ) (σ : E k → ℂ) (r : ℝ) (x : E d) :=
  c * ∫ t, f (x,t) * σ (r • t)

lemma truncLimit {f : E d × E k → ℂ} (hf : ContDiff ℝ ∞ f) (h : Dom f)
    {σ : E k → ℂ} (hc : FrequencyCutoff σ) (c : ℂ)
    {v : E d → ℂ} (hv : ContDiff ℝ ∞ v) (kv : HasCompactSupport v) :
    Tendsto (fun r => ∫ x, truncated c f σ r x * v x) (𝓝[>] 0)
      (𝓝 (∫ x, c * (∫ t, f (x,t)) * v x)) ∧
    ∀ r, Integrable (fun x => truncated c f σ r x * v x) := by
  obtain ⟨G,hG,H⟩ := dom0 h
  obtain ⟨M,hM⟩ := hc.1.continuous.bounded_above_of_compact_support hc.2.1
  let W := fun t => G t * M
  have iw : Integrable W := hG.mul_const M
  have bd (x : E d) (r : ℝ) (t : E k) : ‖f (x,t) * σ (r • t)‖ ≤ W t := by
    rw [norm_mul]
    exact mul_le_mul (H x t) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (H x t))
  have cm (r : ℝ) : Continuous (fun q : E d × E k => f q * σ (r • q.2)) :=
    hf.continuous.mul (hc.1.continuous.comp ((continuous_const (y := r)).smul continuous_snd))
  have meas (r : ℝ) : AEStronglyMeasurable (fun x => truncated c f σ r x * v x) volume :=
    (aestronglyMeasurable_const.mul (cm r).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).mul
      hv.continuous.aestronglyMeasurable
  have ib := (hv.continuous.integrable_of_hasCompactSupport (μ := volume) kv).norm.const_mul
    (‖c‖ * ∫ t, W t)
  have bound (r : ℝ) (x : E d) : ‖truncated c f σ r x * v x‖ ≤ (‖c‖ * ∫ t, W t) * ‖v x‖ := by
    rw [norm_mul,truncated,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le iw (.of_forall (bd x r))) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨tendsto_integral_filter_of_dominated_convergence _ (.of_forall meas)
    (.of_forall fun r => .of_forall (bound r)) ib (.of_forall fun x => ?_),
    fun r => ib.mono' (meas r) (.of_forall (bound r))⟩
  apply Tendsto.mul_const
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence W (.of_forall fun r =>
    ((cm r).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun r => .of_forall (bd x r)) iw (.of_forall fun t => ?_)
  have ht : Tendsto (fun r : ℝ => r • t) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun r : ℝ => r • t) := by fun_prop
    simpa only [zero_smul] using (hh.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually hc.2.2] with r hr
  simp [hr]

end

/-! ### Homogeneous localization on the output side -/

section
open Reduction
open private cutoffOn from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
open Matching (dilate)

variable (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (c : ℝ)
def sect (p : Coord I J) := scale p (c / ‖L.symm p.2‖)

lemma sectScale (p : Coord I J) {r : ℝ} (hr : 0 < r) :
    sect L c (scale p r) = sect L c p := by
  unfold sect scale
  simp only [map_smul,norm_smul,Real.norm_of_nonneg hr.le,smul_smul,div_eq_mul_inv,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

lemma sectSelf (p : Coord I J) (hc : 0 < c) (hp : ‖L.symm p.2‖ = c) : sect L c p = p := by
  simp [sect,hp,div_self hc.ne',scale]

lemma diffPair {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : X × Y} {g : X × Y → ℝ} (h : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (fun q => (q.1, g q • q.2)) p := contDiffAt_fst.prodMk (h.smul contDiffAt_snd)
lemma sectSmooth {p : Coord I J} (hn : p.2 ≠ 0) : ContDiffAt ℝ ∞ (sect L c) p := by
  have hh : ContDiffAt ℝ ∞ (fun z : Coord I J => L.symm z.2) p :=
    ((smoothL (X := J →L[ℝ] ℝ) (Y := E k) L.symm.toContinuousLinearMap).comp contDiff_snd).contDiffAt
  have hz : L.symm p.2 ≠ 0 := fun e => hn (L.symm.map_eq_zero_iff.mp e)
  exact diffPair (X := I) (Y := J →L[ℝ] ℝ) (g := fun p => c / ‖L.symm p.2‖) (contDiffAt_const.div (hh.norm ℝ hz) (norm_ne_zero_iff.mpr hz))

def sector (U : Set (Coord I J)) := {p : Coord I J | p.2 ≠ 0 ∧ sect L c p ∈ U}
lemma sectorOpen {U : Set (Coord I J)} (hu : IsOpen U) : IsOpen (sector L c U) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp.1)
    ((sectSmooth L c hp.1).continuousAt (hu.mem_nhds hp.2))

variable (A : E d →L[ℝ] I)
def weight (f : E d → ℂ) (m : Coord I J → ℂ) (q : E d × E k) :=
  f q.1 * m (sect L c (param A L q))

lemma weightSupport {f : E d → ℂ} {m : Coord I J → ℂ} {q}
    (h : q ∈ tsupport (weight L c A f m)) : q.1 ∈ tsupport f :=
  tsupport_comp_subset_preimage f continuous_fst (tsupport_mul_subset_left h)

lemma weightData {f : E d → ℂ} {m : Coord I J → ℂ} (hc : 0 < c) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hm : ContDiff ℝ ∞ m)
    (hs : ∀ p ∈ tsupport m, ‖L.symm p.2‖ = c → p ∈ O) :
    Weight A L O c (weight L c A f m) := by
  have pn (q : E d × E k) (hq : q.2 ≠ 0) : (param A L q).2 ≠ 0 :=
    fun e => hq (L.map_eq_zero_iff.mp e)
  have hd (q : E d × E k) (hq : q.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun p => sect L c (param A L p)) q :=
    (sectSmooth L c (pn q hq)).comp q (smoothL (Y := Coord I J) (param A L)).contDiffAt
  refine ⟨hc,fun q hq => ((hf.contDiffAt.comp q contDiffAt_fst).mul
    (hm.contDiffAt.comp q (hd q hq))).contDiffWithinAt,?_,?_,?_⟩
  · intro q r hr
    simp only [weight,param_dilate,sectScale L c _ hr]
    rfl
  · apply (hk.isCompact.prod (isCompact_sphere (0:E k) c)).of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_eq continuous_snd.norm continuous_const))
    intro q hq
    exact ⟨weightSupport L c A hq.1,by simpa [Metric.mem_sphere] using hq.2⟩
  intro q hq he
  have hn : q.2 ≠ 0 := norm_pos_iff.mp (he.symm ▸ hc)
  have ee : ‖L.symm (param A L q).2‖ = c := by
    change ‖L.symm (L q.2)‖ = c
    rw [L.symm_apply_apply,he]
  apply hs _ _ ee
  by_contra h
  have hv := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
    (show Tendsto (fun p => sect L c (param A L p)) (𝓝 q) (𝓝 (param A L q)) by
      simpa only [ContinuousAt,sectSelf L c _ hc ee] using (hd q hn).continuousAt)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [hv] with p hp
  exact mul_eq_zero_of_right _ hp

lemma weightAngular {f : E d → ℂ} {m : Coord I J → ℂ} {χ b}
    (hw : Weight A L O c (weight L c A f m)) (hk : HasCompactSupport f)
    {U : Set (E d)} (hs : tsupport f ⊆ U) :
    angularLocalization (patch U A L O) (main A L (weight L c A f m) χ b) := by
  let w := weight L c A f m
  refine ⟨tsupport w ∩ {q | ‖q.2‖ = 1},?_,?_,?_⟩
  · apply (hk.isCompact.prod (isCompact_sphere (0:E k) 1)).of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_eq continuous_snd.norm continuous_const))
    intro q hq
    exact ⟨weightSupport L c A hq.1,by simpa [Metric.mem_sphere] using hq.2⟩
  · intro q hq
    exact ⟨hs (weightSupport L c A hq.1), hw.rays hq.1
      (norm_pos_iff.mp (by rw [show ‖q.2‖ = 1 from hq.2]; exact one_pos))⟩
  intro q hq hn
  have ht : q ∈ tsupport w := tsupport_mul_subset_left (tsupport_mul_subset_right hq)
  have hr := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨tsupport_comp_subset_preimage w (dilate ‖q.2‖⁻¹).continuous
    (show q ∈ tsupport (w ∘ dilate ‖q.2‖⁻¹) from by
      rw [show w ∘ dilate ‖q.2‖⁻¹ = w from funext fun p => hw.hom p _ hr]; exact ht),?_⟩
  exact norm_smul _ _ |>.trans ((congrArg (· * ‖q.2‖) (Real.norm_of_nonneg hr.le)).trans
    (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)))

end

/-! ### Matching the input and output cones -/

section
open Reduction
open private cutoffOn from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
variable {Ω D : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}
  {L : E k ≃L[ℝ] (J →L[ℝ] ℝ)} {c : ℝ} {P : Set (Coord I J)}
  {m : Coord I J → ℂ} {f : E d → ℂ} {σ : E k → ℂ}

structure Mask (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (c : ℝ)
    (O P : Set (Coord I J)) (m : Coord I J → ℂ) : Prop where
  pos : 0 < c
  opened : IsOpen P
  nz : P ⊆ punctured I J
  inside : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → Weight A L O c (weight L c A f m)
  outside : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
    Weight A L P c (weight L c A f (fun p => 1 - m p))

lemma sectorData (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) {q : Cot (E d)}
    (hp : IsPhase Ω φ) (ho : IsOpen O)
    (hq : project I J A q ∈ O) (hn : (project I J A q).2 ≠ 0)
    {V : Set (Cot (E d))} (hv : IsOpen V) (hvq : q ∈ V) :
    ∃ (D : Set (E d × E N)), ∃ P c m, D ⊆ Ω ∧ IsPhase D φ ∧ projected J D φ ∧
      Mask A L c O P m ∧
      (∀ u ∈ criticalSet D φ, phaseLift φ u ∈ directions V ∧
        ∀ r : ℝ, 0 < r → scale (project I J A (phaseLift φ u)) r ∉ P) ∧
      ∀ u ∈ Ω, phaseLift φ u = q → u ∈ D := by
  let p := project I J A q
  let c := ‖L.symm p.2‖
  have hc : 0 < c := norm_pos_iff.mpr (fun h => hn (L.symm.map_eq_zero_iff.mp h))
  obtain ⟨K,hK,hi,hs⟩ := enlarge (X := Coord I J) isCompact_singleton ho (Set.singleton_subset_iff.mpr hq)
  obtain ⟨K₂,hK₂,between,hs₂⟩ := enlarge (X := Coord I J) hK ho hs
  obtain ⟨m,hm,_,hsub,he⟩ := cutoffOn (X := Coord I J) hK₂ ho hs₂
  let P := sector L c Kᶜ
  let U := V ∩ (project I J A) ⁻¹' sector L c (interior K)
  have hu : IsOpen U := hv.inter ((sectorOpen L c isOpen_interior).preimage (project I J A).continuous)
  have hp' : sect L c p = p := sectSelf L c p hc rfl
  refine ⟨safe Ω φ U,P,c,m,fun _ h => h.1,safePhase hp hu,safeProjected A (fun _ h => h.2.1),
    ⟨hc,sectorOpen L c hK.isClosed.isOpen_compl,fun _ h => h.1,
      fun f hf kf => weightData L c A hc hf kf hm (fun _ h _ => hsub h),?_⟩,?_,?_⟩
  · intro f hf kf
    apply weightData L c A hc hf kf (contDiff_const.sub hm)
    intro z hz eq
    have nz : z.2 ≠ 0 := by intro e; rw [e,map_zero,norm_zero] at eq; exact hc.ne eq
    refine ⟨nz,?_⟩
    rw [sectSelf L c _ hc eq]
    intro h
    -- The complement may meet the boundary, so use a second enlargement.
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [isOpen_interior.eventually_mem (between h)] with y hy
    exact sub_eq_zero.mpr (he y (interior_subset hy)).symm
  · intro u h
    obtain ⟨r,hr,hy,hz⟩ := h.1.2 ⟨h.1.1,h.2⟩
    refine ⟨⟨r,hr,hy⟩,fun t ht bad => ?_⟩
    have h₁ : sect L c (scale (project I J A (phaseLift φ u)) r) ∈ interior K := hz.2
    have h₂ : sect L c (scale (project I J A (phaseLift φ u)) t) ∉ K := bad.2
    rw [sectScale _ _ _ hr] at h₁
    rw [sectScale _ _ _ ht] at h₂
    exact h₂ (interior_subset h₁)
  · intro u hu eq
    refine ⟨hu,fun _ => ⟨1,one_pos,?_⟩⟩
    rw [eq,show stretch q 1 = q by simp [stretch]]
    exact ⟨hvq,hn,show sect L c p ∈ interior K by rw [hp']; exact hi (Set.mem_singleton p)⟩

def high {i : ℕ} (σ : E i → ℂ) (t : E i) := 1 - σ t

lemma highCut (hσ : FrequencyCutoff σ) : SymbolCutoff (high σ) := by
  obtain ⟨C,hC⟩ := Regularizers.cutoffBound hσ
  refine ⟨contDiff_const.sub hσ.1,?_,C,?_⟩
  · filter_upwards [hσ.2.2] with t ht
    exact sub_eq_zero.mpr ht.symm
  · intro t ht
    have hz : σ t = 0 := by_contra fun hn => ht.not_ge (hC t hn)
    simp [high,hz]

def remAmp (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (c : ℝ) (A : E d →L[ℝ] I)
    (f : E d → ℂ) (m : Coord I J → ℂ) (σ : E k → ℂ) (F : Coord I J → ℂ) :=
  (fun q : E d × E k => σ q.2 * (f q.1 * F (param A L q))) +
    main A L (weight L c A f (fun p => 1 - m p)) (high σ) F

lemma rapidRem (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hD : IsPhase D φ) (ds : D ⊆ Ω) (hd : angularLocalization D a)
    (pr : projected J D φ) (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0)
    (hij : IsCompl I J) (hab : ∀ z, (A z : E d) + (B z : E d) = z)
    [Nontrivial (J →L[ℝ] ℝ)] (hm : Mask A L c O P m)
    (hex : ∀ u ∈ criticalSet D φ, ∀ r : ℝ, 0 < r →
      scale (project I J A (phaseLift φ u)) r ∉ P)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hσ : FrequencyCutoff σ) :
    ∀ n, phaseSymbol Set.univ n (remAmp L c A f m σ (partialLimit φ a)) := by
  intro n
  have hh := smoothTransform h hne ⟨D,ds,hD,hd,pr⟩ hij hab
  have comp : ContDiff ℝ ∞ (fun q => partialLimit φ a (param A L q)) :=
    hh.comp (smoothL (X := E d × E k) (Y := Coord I J) (param A L))
  have prod : ContDiff ℝ ∞ (fun q : E d × E k => σ q.2 * (f q.1 * partialLimit φ a (param A L q))) :=
    (hσ.1.comp contDiff_snd).mul ((hf.comp contDiff_fst).mul comp)
  refine Principal.Lowering.sumSymbol (O := ⊤) (a := fun q : E d × E k =>
    σ q.2 * (f q.1 * partialLimit φ a (param A L q))) ?_ ?_
  · obtain ⟨C,hC⟩ := Regularizers.cutoffBound hσ
    refine Principal.Lowering.eventualSymbol prod.contDiffOn (Principal.Lowering.homogeneousZero _ _) (R := C) ?_
    intro q _ hq
    have hx : σ q.2 = 0 := by_contra fun e => hq.not_ge (hC _ e)
    rw [hx,zero_mul]
  exact (hm.outside f hf hk).symbol hm.opened hh.contDiffOn (highCut hσ)
    (awayBounds h hne hD ds hd pr hz hij hab hm.opened hm.nz hex n)

lemma remSupport {F : Coord I J → ℂ} {q}
    (h : q ∈ tsupport (remAmp L c A f m σ F)) : q.1 ∈ tsupport f := by
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (continuousAt_fst (p := q))] with z hz
  simp [remAmp,main,weight,show f z.1 = 0 from hz]

end

/-! ### Fourier normalization in orthonormal coordinates -/

section
open Reduction
open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {Ω : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}
  {b : Coord I J → ℂ}

lemma invEq (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hj : RestrictedProjection J Ω φ a) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z) [Nontrivial (J →L[ℝ] ℝ)]
    (hi : Inversion φ a O s b) (p : Coord I J) (hp : p ∈ rays O) :
    partialLimit φ a p = conversion d (finrank ℝ J) (s p) * b p := by
  obtain ⟨χ,hχ⟩ := existsCut N
  obtain ⟨x,y⟩ := p
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ J).surjective y
  have ha := (fullTransform h hne hj hij hab (isCompact_singleton (x := (x,InnerProductSpace.toDual ℝ J v)))
    hχ).2.1 _ (Set.mem_singleton _)
  exact tendsto_nhds_unique ha (((hi χ hχ x).1 v hp).comp tendsto_inv_atTop_nhdsGT_zero)

lemma dualCoords (J : Submodule ℝ (E d)) :
    ∃ (ι : E (finrank ℝ J) ≃ₗᵢ[ℝ] J) (L : E (finrank ℝ J) ≃L[ℝ] (J →L[ℝ] ℝ)),
      (∀ t, L t = InnerProductSpace.toDual ℝ J (ι t)) ∧ (∀ t, ‖L t‖ = ‖t‖) := by
  let ι : E (finrank ℝ J) ≃ₗᵢ[ℝ] J := (stdOrthonormalBasis ℝ J).repr.symm
  let L : E (finrank ℝ J) ≃L[ℝ] (J →L[ℝ] ℝ) :=
    ι.toContinuousLinearEquiv.trans (InnerProductSpace.toDual ℝ J).toContinuousLinearEquiv
  refine ⟨ι,L,fun t => rfl,fun t => ?_⟩
  change ‖InnerProductSpace.toDual ℝ J (ι t)‖ = _
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]

lemma changeVariables (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
    (ι : E k ≃ₗᵢ[ℝ] J) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ))
    (hι : ∀ t, L t = InnerProductSpace.toDual ℝ J (ι t)) (F : Coord I J → ℂ)
    (σ : E k → ℂ) (r : ℝ) (x : E d) :
    invPiece A B F (σ ∘ ι.symm) r x =
      invConst (finrank ℝ J) * ∫ t : E k, Complex.exp (Complex.I * ↑(L t (B x))) *
        F (param A L (x,t)) * σ (r • t) := by
  unfold invPiece
  congr 1
  rw [← ι.measurePreserving.integral_comp ι.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with t
  change _ = Complex.exp (Complex.I * ↑(L t (B x))) * F (A x,L t) * σ (r • t)
  rw [hι,InnerProductSpace.toDual_apply_apply,Function.comp_apply,map_smul,ι.symm_apply_apply]

end

/-! ### Splitting the regularized inverse transform -/

section
open Reduction
open Regularizers (integrand)
variable {L : E k ≃L[ℝ] (J →L[ℝ] ℝ)} {c : ℝ}
  {m b F : Coord I J → ℂ} {f : E d → ℂ} {σ : E k → ℂ}

lemma splitAlgebra {a s : ℝ} {b F f u σ τ : ℂ} {d k : ℕ}
    (h : ((1-σ)*(f*u)) * F = ((1-σ)*(f*u)) * (conversion d k s * b)) :
    f * (invConst k * (Complex.exp (Complex.I * ↑a) * F * τ)) =
    invConst k * (Complex.exp (Complex.I * ↑a) *
      (σ * (f * F) + (1-σ)*(f*(1-u) * F)) * τ) +
    phaseFactor d k * (Complex.exp (Complex.I * ↑(a+s)) * ((1-σ) * (f*u*b) * τ)) := by
  have e : invConst k * (↑((2 * π : ℝ) ^ k) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [Complex.ofReal_add,mul_add Complex.I,Complex.exp_add]
  unfold conversion at h
  linear_combination
    invConst k * Complex.exp (Complex.I * ↑a) * τ * h +
    (phaseFactor d k * Complex.exp (Complex.I * ↑a) * Complex.exp (Complex.I * ↑s) *
    ((1-σ)*(f*u*b)*τ)) * e

lemma mainLow (A : E d →L[ℝ] I) (L : E k ≃L[ℝ] (J →L[ℝ] ℝ)) (w b)
    (hc : FrequencyCutoff σ) : Regularizers.lowZero (main A L w (high σ) b) := by
  filter_upwards [(highCut hc).2.1] with t ht z
  exact mul_eq_zero_of_left ht _

lemma invSplit (ι : E k ≃ₗᵢ[ℝ] J) (hι : ∀ t, L t = InnerProductSpace.toDual ℝ J (ι t))
    (hd : finrank ℝ J = k) (hσ : FrequencyCutoff σ)
    (hw : Weight A L O c (weight L c A f m))
    (he : ∀ p ∈ rays O, F p = conversion d k (s p) * b p)
    (hs : ContDiff ℝ ∞ (osc B L (remAmp L c A f m σ F)))
    {U : Set (E d)} {μ : ℝ}
    (hp : IsPhase (patch U A L O) (phase A B L s))
    (hb : phaseSymbol Set.univ μ (main A L (weight L c A f m) (high σ) b))
    (ha : angularLocalization (patch U A L O) (main A L (weight L c A f m) (high σ) b))
    {r : ℝ} (hr : 0 < r) (x : E d) :
    f x * invPiece A B F (σ ∘ ι.symm) r x =
      truncated (invConst k) (osc B L (remAmp L c A f m σ F)) σ r x +
      phaseCutoffKernel (phase A B L s) (main A L (weight L c A f m) (high σ) b) σ r x := by
  let g := osc B L (remAmp L c A f m σ F)
  have ig : Integrable (fun t => g (x,t) * σ (r • t)) :=
    ((hs.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hσ.1.continuous.comp (show Continuous (fun t : E k => r • t) by fun_prop))
    ).integrable_of_hasCompactSupport
      (hσ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')).mul_left
  obtain ⟨hh,hk⟩ := Regularizers.regular hp hb ha (mainLow _ _ _ _ hσ)
    (Regularizers.ordinary hp.1 hσ) hr
  let G := integrand (phase A B L s) (main A L (weight L c A f m) (high σ) b) σ r
  have iG : Integrable (fun t => G (x,t)) := by
    apply (hh.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_snd)
      (fun t ht => ⟨(x,t),subset_tsupport G ht,rfl⟩)
  rw [changeVariables A B ι L hι,hd,truncated,phaseCutoffKernel,show finrank ℝ (E d) = d by simp [E],
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (integral_add (ig.const_mul (invConst k)) (iG.const_mul (phaseFactor d k)))
  apply integral_congr_ae
  filter_upwards with t
  let q := (x,t)
  apply splitAlgebra (s := s (param A L q)) (a := L t (B x)) (b := b (param A L q))
    (F := F (param A L q)) (f := f x) (u := m (sect L c (param A L q)))
    (σ := σ t) (τ := σ (r • t)) (d := d) (k := k)
  by_cases ht : t = 0
  · rw [ht,hσ.2.2.self_of_nhds,sub_self,zero_mul,zero_mul,zero_mul]
  by_cases hn : f x * m (sect L c (param A L q)) = 0
  · simp [hn]
  rw [he _ (hw.rays (subset_tsupport _ hn) ht)]

end

/-! ### The local representation with a smooth remainder -/

section
open Reduction
open private cutoffOn from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {Ω D : Set (E d × E N)} {φ : E d × E N → ℝ} {μ : ℝ} {a : E d × E N → ℂ}
  {L : E k ≃L[ℝ] (J →L[ℝ] ℝ)} {c : ℝ} {P : Set (Coord I J)}
  {m b : Coord I J → ℂ} {f : E d → ℂ} {σ : E k → ℂ} {U : Set (E d)}

def Represents (U : Set (E d)) (Γ : Set (Cot (E d))) (n : ℝ)
    (φ : E d × E N → ℝ) (a : E d × E N → ℂ) : Prop :=
  ∃ (k : ℕ) (W : Set (E d × E k)) (ψ : E d × E k → ℝ) (g : E d × E k → ℂ)
    (r : E d → ℂ) (σ : E k → ℂ), k ≠ 0 ∧ W ⊆ U ×ˢ Set.univ ∧
    NondegeneratePhase W ψ ∧ phaseLift ψ '' criticalSet W ψ ⊆ Γ ∧
    classicalPhaseAmplitude Set.univ (phaseOrder d k n) g ∧ angularLocalization W g ∧
    ContDiff ℝ ∞ r ∧ FrequencyCutoff σ ∧
    ∀ χ, FrequencyCutoff χ → ∀ v : E d → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∀ y : ℂ, Tendsto (fun ε => ∫ z, phaseCutoffKernel ψ g σ ε z * v z) (𝓝[>] 0) (𝓝 y) →
        Tendsto (fun ε => ∫ z, phaseCutoffKernel φ a χ ε z * v z)
          (𝓝[>] 0) (𝓝 ((∫ z, r z * v z) + y))

lemma baseCut (hu : IsOpen U) (hd : angularLocalization D a)
    (ds : D ⊆ U ×ˢ Set.univ) (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0) :
    ∃ f, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ (φ : E d × E N → ℝ) (χ : E N → ℂ) ε z,
        f z * phaseCutoffKernel φ a χ ε z = phaseCutoffKernel φ a χ ε z := by
  obtain ⟨K,hk,hs,hl⟩ := hd
  obtain ⟨f,hf,kf,sf,ef⟩ := cutoffOn (hk.image continuous_fst) hu (by
    rintro _ ⟨z,hy,rfl⟩; exact (ds (hs hy)).1)
  refine ⟨f,hf,kf,sf,fun φ χ ε z => ?_⟩
  by_cases h : f z = 1
  · rw [h,one_mul]
  have zero (t : E N) : a (z,t) = 0 := by
    by_cases ht : t = 0
    · exact hz (z,t) (by simp [ht])
    by_contra hn
    exact h (ef z ⟨_,hl (z,t) (subset_tsupport a hn) ht,rfl⟩)
  simp [phaseCutoffKernel,zero]

lemma low (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0) : Regularizers.lowZero a := by
  filter_upwards [Metric.closedBall_mem_nhds (0:E N) one_pos] with t ht z
  exact hz (z,t) (by simpa [Metric.mem_closedBall] using ht)

lemma represent (h : localizedCleanPhase ⊤ Ω φ e Γ μ a) (hne : Γ.Nonempty)
    (hD : IsPhase D φ) (ds : D ⊆ Ω) (hd : angularLocalization D a)
    (pr : projected J D φ) (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0)
    (chart : Chart Γ A B O s) [Nontrivial (J →L[ℝ] ℝ)] (hm : Mask A L c O P m)
    (hex : ∀ u ∈ criticalSet D φ, ∀ r : ℝ, 0 < r →
      scale (project I J A (phaseLift φ u)) r ∉ P)
    (ι : E k ≃ₗᵢ[ℝ] J) (hι : ∀ t, L t = InnerProductSpace.toDual ℝ J (ι t))
    (hL : ∀ t, ‖L t‖ = ‖t‖) (dim : finrank ℝ J = k) (hk : k ≠ 0)
    {n : ℝ} {H : ℕ → Coord I J → ℂ} (hb : Expansion O (phaseOrder d k n) b H)
    (hi : Inversion φ a O s b) (hu : IsOpen U) (hs : D ⊆ U ×ˢ Set.univ) :
    Represents U Γ n φ a := by
  obtain ⟨σ,hσ⟩ := existsCut k
  obtain ⟨f,hf,kf,sf,ef⟩ := baseCut hu hd hs hz
  let w := weight L c A f m
  let g := main A L w (high σ) b
  let F := partialLimit (I := I) (J := J) φ a
  let R := remAmp L c A f m σ F
  let r := fun x => invConst k * ∫ t, osc B L R (x,t)
  have hr : ∀ n, phaseSymbol Set.univ n R :=
    rapidRem h hne hD ds hd pr hz chart.compl chart.split hm hex hf kf hσ
  have hR : ContDiff ℝ ∞ (osc B L R) := oscSmooth B L (by simpa [contDiffOn_univ] using (hr 0).1)
  have dom := oscDom B L hL hr kf.isCompact (fun _ h => remSupport h)
  have hw := hm.inside f hf kf
  have hg := hw.classical chart.opened hb (highCut hσ)
  have ha := weightAngular L c A (χ := high σ) (b := b) hw kf sf
  obtain ⟨hp,hl⟩ := geometry L chart h.2.1.2.2.2.1 hu
  refine ⟨k,patch U A L O,phase A B L s,g,r,σ,hk,fun _ h => ⟨h.1,trivial⟩,
    hp,hl,hg,ha,contDiff_const.mul (smoothIntegral hR dom),hσ,?_⟩
  intro χ hχ v hv kv y hy
  have hj : RestrictedProjection J Ω φ a := ⟨D,ds,hD,hd,pr⟩
  have hh (p) (hp : p ∈ rays O) : F p = conversion d k (s p) * b p := by
    have eq := invEq h hne hj chart.compl chart.split hi p hp
    rwa [dim] at eq
  obtain ⟨z,hz₁,hz₂⟩ := inverseLimit h hne hj chart.compl chart.split (low hz) hχ
    (τ := σ ∘ ι.symm) (hσ.1.comp ι.symm.toContinuousLinearEquiv.contDiff)
    (hσ.2.1.comp_homeomorph ι.symm.toHomeomorph) (by simpa using hσ.2.2.self_of_nhds)
    (hf.mul hv) kv.mul_left
  obtain ⟨ht,it⟩ := truncLimit hR dom hσ (invConst k) hv kv
  have he : z = (∫ x, r x * v x) + y := by
    refine tendsto_nhds_unique hz₂ ((ht.add hy).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have cg : Continuous (phaseCutoffKernel (phase A B L s) g σ ε) :=
      (Regularizers.kernelSmooth hp.1 hg.1 ha (mainLow _ _ _ _ hσ)
        (Regularizers.ordinary hp.1.1 hσ) hε).continuous
    have ig : Integrable (fun x => phaseCutoffKernel (phase A B L s) g σ ε x * v x) :=
      (cg.mul hv.continuous).integrable_of_hasCompactSupport kv.mul_left
    rw [← integral_add (it ε) ig]
    apply integral_congr_ae
    filter_upwards with x
    rw [← add_mul,← invSplit ι hι dim hσ hw hh hR hp.1 hg.1 ha hε]
    ring
  rw [← he]
  apply hz₁.congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc,mul_comm _ (f x),ef]

end

/-! ### Reduction near a critical point -/

section
variable {Ω : Set (E d × E N)} {φ : E d × E N → ℝ} {U : Set (E d)}

lemma supported {a : E d × E N → ℂ} (h : PhaseCone Ω) (hd : angularLocalization Ω a)
    {q : E d × E N} (hn : q.2 ≠ 0) (hq : q ∈ tsupport a) : q ∈ Ω := by
  obtain ⟨K,hk,hs,hl⟩ := hd
  have hp := norm_pos_iff.mpr hn
  have he := (h.2 _ (hs (hl q hq hn))).2 _ hp
  simpa [smul_inv_smul₀ hp.ne'] using he

/-- Choose the smaller input cone before choosing an amplitude. -/
lemma near (hc : IsCleanPhase Ω φ e Γ) (hu : IsOpen U) (hs : Ω ⊆ U ×ˢ Set.univ)
    {z} (hz : z ∈ criticalSet Ω φ) :
    ∃ D ⊆ Ω, IsOpen D ∧ z ∈ D ∧ ∀ (a : E d × E N → ℂ) (n : ℝ),
      classicalPhaseAmplitude Set.univ (phaseOrder d N n) a → angularLocalization D a →
      (∀ q : E d × E N, ‖q.2‖ ≤ 1 → a q = 0) → Represents U Γ (n + e/2) φ a := by
  let q := phaseLift φ z
  have hq : q ∈ Γ := hc.2.2.1 ▸ Set.mem_image_of_mem _ hz
  obtain ⟨I,J,A,B,g,O,V,s,hIJ,hAB,hO,hp,_,_,_,_,hsm,_,hcoord,V₀,hV₀,hq₀,_,_,hr⟩ :=
    Reduction.reduction (U := ⊤) (fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩) hc q hq
  have chart : Chart Γ A B O s := by
    refine ⟨hIJ,hAB,hO,fun p h => (hcoord p h).2.2.1,hsm,fun p h => (hcoord p h).2.2.2.1,?_⟩
    intro p h
    obtain ⟨hm,he,_,_,hd,_⟩ := hcoord p h
    exact ⟨g p,hm.2,he,hd⟩
  have hn := chart.nz _ hp
  let : Nontrivial (J →L[ℝ] ℝ) := ⟨_,_,hn⟩
  let : Nontrivial J := (InnerProductSpace.toDual ℝ J).symm.injective.nontrivial
  have hk : finrank ℝ J ≠ 0 := (finrank_pos_iff.mpr inferInstance).ne'
  obtain ⟨ι,L,hι,hL⟩ := dualCoords J
  obtain ⟨D,P,c,m,ds,hD,pr,mask,hex,mem⟩ := sectorData L hc.1 hO hp hn hV₀ hq₀
  refine ⟨D,ds,hD.1.1,mem _ hz.1 rfl,?_⟩
  intro a n ha hd hzero
  have hl : angularLocalization Ω a := by
    obtain ⟨K,hk,hs,he⟩ := hd
    exact ⟨K,hk,hs.trans ds,he⟩
  have h : localizedCleanPhase ⊤ Ω φ e Γ (phaseOrder d N n) a :=
    ⟨fun _ _ => ⟨trivial,trivial⟩,hc,ha,hl,compactFiber hc hl⟩
  obtain ⟨b,H,hb,hi,_⟩ := hr _ _ h (fun u h =>
    (hex u ⟨supported hD.1 hd (hc.1.1.2 _ h.1.1).1 h.2,h.1.2⟩).1)
  rw [reducedOrder] at hb
  exact represent h ⟨q,hq⟩ hD ds hd pr hzero chart mask (fun u h => (hex u h).2)
    ι hι hL rfl hk hb hi hu (ds.trans hs)

end

/-! ### Transport back to the original rectangle -/

section
open Transport
variable {x w : ℕ} {U : Opens (E x)} {W : Opens (E w)} {n : ℝ}
  {Λ : Set (Cot (E x × E w))} {D : E (x+w) ≃L[ℝ] (E x × E w)}

def Single (U : Opens (E x)) (W : Opens (E w)) (Λ : Set (Cot (E x × E w))) (n : ℝ)
    (T : RectangleTest U W →L[ℂ] ℂ) :=
  ∃ (k : ℕ) (O : Set ((E x × E w) × E k)) (ψ : (E x × E w) × E k → ℝ)
    (g : (E x × E w) × E k → ℂ),
      productPhaseKernel U W O ψ n g T ∧ phaseLift ψ '' criticalSet O ψ ⊆ Λ

def Piece (U : Opens (E x)) (W : Opens (E w)) (Λ : Set (Cot (E x × E w))) (n : ℝ)
    (φ : (E x × E w) × E N → ℝ) (a : (E x × E w) × E N → ℂ) :=
  ∃ (T : RectangleTest U W →L[ℂ] ℂ) (r : E x × E w → ℂ), Single U W Λ n T ∧
    ContDiff ℝ ∞ r ∧ ∀ χ, FrequencyCutoff χ → ∀ v : RectangleTest U W,
    Tendsto (fun ε => ∫ z, phaseCutoffKernel φ a χ ε z * v z) (𝓝[>] 0)
      (𝓝 ((∫ z, r z * v z) + T v))

lemma pullLift {O : Set (E (x+w) × E k)} {ψ : E (x+w) × E k → ℝ}
    (hs : phaseLift ψ '' criticalSet O ψ ⊆ cot D '' Λ) :
    phaseLift (ψ ∘ base D.symm k) '' criticalSet (base D.symm k ⁻¹' O)
      (ψ ∘ base D.symm k) ⊆ Λ := by
  rw [crit,lift]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := hs (Set.mem_image_of_mem _ hp)
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,← he]
  have ee : cot D.symm (cot D q) = q := by
    rw [cot_apply,cot_apply]
    apply Prod.ext (D.apply_symm_apply _)
    apply ContinuousLinearMap.ext
    intro y
    change q.2 (D (D.symm y)) = q.2 y
    rw [D.apply_symm_apply]
  rwa [ee]

lemma compare (hD : MeasurePreserving D) (φ : (E x × E w) × E N → ℝ)
    (a : (E x × E w) × E N → ℂ) (χ : E N → ℂ) (ε : ℝ) (v : E x × E w → ℂ) :
    (∫ z, phaseCutoffKernel (φ ∘ base D N) (a ∘ base D N) χ ε z * v (D z)) =
    ∫ z, phaseCutoffKernel φ a χ ε z * v z := by
  rw [← hD.integral_comp D.toHomeomorph.measurableEmbedding
    (fun z => phaseCutoffKernel φ a χ ε z * v z)]
  simp only [phaseCutoffKernel,Function.comp_apply,finrank_prod,E,finrank_euclideanSpace,Fintype.card_fin]
  rfl

lemma onRectangle (hD : MeasurePreserving D) {φ : (E x × E w) × E N → ℝ}
    {a : (E x × E w) × E N → ℂ}
    (h : Represents (D ⁻¹' (rectangle U W : Set (E x × E w))) (cot D '' Λ) n
      (φ ∘ base D N) (a ∘ base D N)) :
    Piece U W Λ n φ a := by
  obtain ⟨k,O,ψ,g,r,σ,hk,hs,hp,hl,hg,ha,hr,hσ,ht⟩ := h
  let G := base D.symm k
  have hsub : G ⁻¹' O ⊆ (rectangle U W : Set (E x × E w)) ×ˢ Set.univ := by
    intro z hz
    have hz' : D (D.symm z.1) ∈ rectangle U W := (hs (show G z ∈ O from hz)).1
    exact ⟨by rwa [D.apply_symm_apply] at hz',trivial⟩
  have hnd : NondegeneratePhase (G ⁻¹' O) (ψ ∘ G) :=
    Principal.linearPhase (O := ⊤) D.symm (fun _ _ => ⟨trivial,trivial⟩) hp
  have amp : classicalPhaseAmplitude (rectangle U W)
      (phaseOrder (finrank ℝ (E x × E w)) k n) (g ∘ G) := by
    simpa [E,finrank_prod,G] using Graph.restrictAmplitude (rectangle U W) (Transport.amplitude D.symm hg)
  have : (volume : Measure (E x × E w)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨T,hT⟩ := Principal.existsDistribution hsub hnd (Transport.angular D.symm ha) amp
  refine ⟨T,r ∘ D.symm,⟨k,G ⁻¹' O,ψ ∘ G,g ∘ G,hT,pullLift hl⟩,hr.comp D.symm.contDiff,?_⟩
  intro χ hχ v
  have lim := hT.2.2.2.2 σ hσ v
  simp only [hk, ↓reduceIte] at lim
  have ev : (∫ z, r z * v (D z)) = ∫ z, (r ∘ D.symm) z * v z := by
    rw [← hD.integral_comp D.toHomeomorph.measurableEmbedding (fun z => (r ∘ D.symm) z * v z)]
    simp only [Function.comp_apply,D.symm_apply_apply]
  rw [← ev]
  have ek (ε) : (∫ z, phaseCutoffKernel ψ g σ ε z * v (D z)) =
      ∫ z, phaseCutoffKernel (ψ ∘ G) (g ∘ G) σ ε z * v z := by
    rw [← compare hD]
    have ee : G ∘ base D k = id := by
      funext q
      exact (base D k).symm_apply_apply q
    rw [Function.comp_assoc,Function.comp_assoc g,ee,Function.comp_id,Function.comp_id]
  have hv := ht χ hχ (v ∘ D) (v.contDiff.comp D.contDiff)
    (v.hasCompactSupport.comp_homeomorph D.toHomeomorph) (T v) (by simpa only [Function.comp_apply,ek] using lim)
  exact hv.congr' (Eventually.of_forall fun ε => compare hD φ a χ ε v)

end

/-! ### Windows for the order formula -/

section
open Transport Matching
variable {x y w n : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  {L : Coordinates n k y} {b : E y} {S : Set (Point x w n k y)} {Λ : Set (Cot (E x × E w))}

/-- A finite partition by mixed-coordinate neighborhoods, including all
directions of the angular supports of the new amplitudes. -/
lemma pieces (h : Data P Q L b S e Λ) :
    ∃ l : ℕ, ∃ (ψ : Fin l → Point x w n k y → ℂ) (χ : E (n+k+y) → ℂ),
      SymbolCutoff χ ∧ (∀ i, Window S (ψ i)) ∧
      (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) ∧
      ∀ i, Piece U W Λ (P.order + Q.order + (e:ℝ)/2) (combined L b P.φ Q.φ)
        (product P Q L b χ (ψ i)) := by
  obtain ⟨D,hD⟩ := volumeCoords x w
  obtain ⟨K,hk,hs,hl⟩ := Balance.compactDirections P Q L b h
  let F := base D (n+k+y)
  let φ := combined L b P.φ Q.φ
  let Ω := F ⁻¹' S
  let Γ := cot D '' Λ
  let R := D ⁻¹' (rectangle U W : Set (E x × E w))
  have hc : IsCleanPhase S φ e Λ := (cleanProduct_conditional P Q L b S e Λ h).1
  have ht : IsCleanPhase Ω (φ ∘ F) e Γ := Transport.clean D hc
  have sub : Ω ⊆ R ×ˢ Set.univ := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := h.legs (F z) hz
    exact ⟨⟨(P.rep.1 h₁).1.1,(Q.rep.1 h₂).1.2⟩,trivial⟩
  let good := fun A : Set (Point x w n k y) =>
    A ⊆ S ∧ ∀ a : E (x+w) × E (n+k+y) → ℂ,
      classicalPhaseAmplitude Set.univ (phaseOrder (x+w) (n+k+y) (P.order+Q.order)) a →
      angularLocalization (F ⁻¹' A) a → (∀ q : E (x+w) × E (n+k+y), ‖q.2‖ ≤ 1 → a q = 0) →
        Represents R Γ (P.order + Q.order + (e:ℝ)/2) (φ ∘ F) a
  have mono : ∀ {A B}, A ⊆ B → good B → good A := by
    rintro A B hab ⟨hb,hh⟩
    refine ⟨hab.trans hb,fun a ha hloc => hh a ha ?_⟩
    obtain ⟨C,hk,hC,hl⟩ := hloc
    exact ⟨C,hk,hC.trans (Set.preimage_mono hab),hl⟩
  have loc : ∀ z ∈ K, ∃ A ∈ 𝓝 z, good A := by
    intro z hz
    have hz' : F.symm z ∈ criticalSet Ω (φ ∘ F) := by
      rw [show criticalSet Ω (φ ∘ F) = F.symm '' criticalSet S φ from Transport.crit D S]
      exact Set.mem_image_of_mem _ (hs hz)
    obtain ⟨A,sa,ha,hm,he⟩ := near ht ((rectangle U W).isOpen.preimage D.continuous) sub hz'
    refine ⟨F.symm ⁻¹' A,(ha.preimage F.symm.continuous).mem_nhds hm,?_,?_⟩
    · intro p hp
      have hh : F (F.symm p) ∈ S := sa hp
      rwa [F.apply_symm_apply] at hh
    intro a ha hl
    apply he a (P.order+Q.order) ha
    obtain ⟨C,hk,hC,hl⟩ := hl
    refine ⟨C,hk,fun p hp => ?_,hl⟩
    have hm : F.symm (F p) ∈ A := hC hp
    rwa [F.symm_apply_apply] at hm
  obtain ⟨l,g,hg,hpart⟩ := finitePartition hk good mono loc
  obtain ⟨σ,hσ,h₁⟩ := Reduction.largeCut (n+k+y)
  have hχ := highCut hσ
  have hw (i) := windowOfSupport (hg i).1 (hg i).2.1 (hg i).2.2.1
  refine ⟨l,fun i => g i ∘ direction,high σ,hχ,hw,?_,?_⟩
  · intro q hq
    exact (directionSmooth q (h.cone.2 q (h.covers _ hq)).1).continuousAt.eventually
      (hpart _ (hl q hq))
  intro i
  have ha := (cleanProduct_conditional P Q L b S e Λ h).2 (high σ) _ hχ (hw i)
  apply onRectangle hD
  apply (hg i).2.2.2 _ (Transport.amplitude D ha.1)
  · apply Transport.angular
    refine ⟨_,(hg i).2.1,Set.Subset.rfl,fun q hq hn => supportDirection hn ?_⟩
    apply closure_mono _ hq
    intro z hz he
    apply hz
    simp only [product,show (g i ∘ direction) z = 0 from he,mul_zero,zero_mul]
  intro q hq
  simp [Function.comp_def,product,base,high,h₁ _ hq]

end

/-! ### Comparison with the prescribed split -/

section
open Transport Matching
variable {x y w n : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  {L : Coordinates n k y} {b : E y} {S : Set (Point x w n k y)} {Λ : Set (Cot (E x × E w))}

open Regularizers

lemma testInt {r : E x × E w → ℂ} (hr : ContDiff ℝ ∞ r) (v : RectangleTest U W) :
    Integrable (fun z => r z * v z) :=
  (hr.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left

lemma sumLimit (h : Data P Q L b S e Λ) {l : ℕ} {ψ : Fin l → Point x w n k y → ℂ}
    {χ τ : E (n+k+y) → ℂ} (hw : ∀ i, Window S (ψ i)) (hχ : SymbolCutoff χ)
    (hτ : FrequencyCutoff τ) {r : E x × E w → ℂ} (hr : ContDiff ℝ ∞ r)
    {v : RectangleTest U W} {z : ℂ}
    (lim : Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel (combined L b P.φ Q.φ)
        (product P Q L b χ (ψ i)) τ ε z) * v z) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun ε => ∑ i, ∫ z, phaseCutoffKernel (combined L b P.φ Q.φ)
        (product P Q L b χ (ψ i)) τ ε z * v z) (𝓝[>] 0) (𝓝 (z - ∫ p, r p * v p)) := by
  obtain ⟨hc,ha⟩ := cleanProduct_conditional P Q L b S e Λ h
  apply (lim.sub_const (∫ p, r p * v p)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hi (i) : Integrable (fun z => phaseCutoffKernel (combined L b P.φ Q.φ)
        (product P Q L b χ (ψ i)) τ ε z * v z) :=
    testInt (kernelSmooth hc.1 (ha χ _ hχ (hw i)).1.1 (ha χ _ hχ (hw i)).2
      (productLow P Q L b hχ (ψ i)) (ordinary h.cone hτ) he) v
  simp only [add_mul,Finset.sum_mul]
  rw [integral_add (testInt hr v) (integrable_finsetSum Finset.univ (fun i _ => hi i)),
    integral_finsetSum Finset.univ (fun i _ => hi i),add_sub_cancel_left]

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- The same windows and cutoff in two weak formulas eliminate their
oscillatory sums. This compares an arbitrary Split to the reference kernel. -/
lemma compareSplit (reg : Regularization) (h : Data P Q L b S e Λ)
    {K J₀ : RectangleTest U W →L[ℂ] ℂ}
    (hs : Split P Q L b S e Λ K) (hj : CutLimit P Q J₀) :
    ∃ r : E x × E w → ℂ, ContDiff ℝ ∞ r ∧
      ∀ v : RectangleTest U W, K v = (∫ z, r z * v z) + J₀ v := by
  obtain ⟨_,_,l,ψ,χ,r,hχ,hr,hm,hw,lim⟩ := hs
  have hwin := fun i => (hw i).1
  obtain ⟨r₁,hr₁,lim₁⟩ := reg P Q L b S e Λ h J₀ hj l ψ hwin hm χ hχ
  obtain ⟨τ,hτ⟩ := existsCut (n+k+y)
  refine ⟨fun z => r z - r₁ z,hr.sub hr₁,fun v => ?_⟩
  have eq := tendsto_nhds_unique (sumLimit P Q h hwin hχ hτ hr (lim _ hτ v))
    (sumLimit P Q h hwin hχ hτ hr₁ (lim₁ _ hτ v))
  simp only [sub_mul]
  rw [integral_sub (testInt hr v) (testInt hr₁ v)]
  linear_combination eq

end

end JointExpansions.AN19.Composition.Bridge

namespace JointExpansions.AN19.Composition
open Bridge
open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- Kernel order on every rectangle test, with the excess shift from
the mixed stationary expansion and a smooth remainder for the given K. -/
theorem kernelOrder_conditional (blocks : Dyadic.Expected.identity)
    (edges : Dyadic.Expected.edges) (interior : Dyadic.Expected.interior) :
    Expected.kernelOrder := by
  intro x y w n k U V W P Q L b S e Λ h K hs
  have reg : Regularization := regularization blocks edges interior
  obtain ⟨J,hj⟩ := cutoffKernelExists P Q
  obtain ⟨r₀,hr₀,he⟩ := compareSplit P Q reg h hs hj
  obtain ⟨l,ψ,χ,hχ,hw,hm,hp⟩ := pieces P Q h
  obtain ⟨r,hr,lim⟩ := reg P Q L b S e Λ h J hj l ψ hw hm χ hχ
  unfold Piece at hp
  choose T g ht hg hl using hp
  obtain ⟨τ,hτ⟩ := existsCut (n+k+y)
  have cg : ContDiff ℝ ∞ (fun z => ∑ i, g i z) := ContDiff.sum (fun i _ => hg i)
  refine ⟨l,T,fun z => (r₀ z + r z) + ∑ i, g i z,(hr₀.add hr).add cg,ht,?_⟩
  intro v
  have eq := tendsto_nhds_unique (sumLimit P Q h hw hχ hτ hr (lim _ hτ v))
    (tendsto_finsetSum Finset.univ (fun i _ => hl i τ hτ v))
  rw [Finset.sum_add_distrib] at eq
  rw [he v]
  simp only [add_mul]
  have hi : Integrable (fun z => r₀ z * v z + r z * v z) := (testInt hr₀ v).add (testInt hr v)
  have hig : Integrable (fun z => (∑ i, g i z) * v z) := testInt cg v
  rw [integral_add hi hig,
    integral_add (testInt hr₀ v) (testInt hr v)]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => testInt (hg i) v)]
  linear_combination eq

end JointExpansions.AN19.Composition
end

theorem _root_.«JointExpansions».«AN19».«Composition».«cleanProduct» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«cleanProduct» :=
  @_root_.«JointExpansions».«AN19».«Composition».«cleanProduct_conditional»
theorem _root_.«JointExpansions».«AN19».«Composition».«compose» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«compose» :=
  @_root_.«JointExpansions».«AN19».«Composition».«compose_conditional» (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«block_eq_bandIntegral») (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«edgeEstimate») (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«interior_bound»)
theorem _root_.«JointExpansions».«AN19».«Composition».«graph» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«graph» :=
  @_root_.«JointExpansions».«AN19».«Composition».«graph_conditional»
theorem _root_.«JointExpansions».«AN19».«Composition».«kernelOrder» : _root_.«JointExpansions».«AN19».«Composition».«Expected».«kernelOrder» :=
  @_root_.«JointExpansions».«AN19».«Composition».«kernelOrder_conditional» (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«block_eq_bandIntegral») (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«edgeEstimate») (@_root_.«JointExpansions».«AN19».«Composition».«Dyadic».«interior_bound»)
