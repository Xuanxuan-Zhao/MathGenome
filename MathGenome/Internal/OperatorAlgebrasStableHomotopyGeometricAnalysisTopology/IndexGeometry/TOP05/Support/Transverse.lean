import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Approx
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_5
import Mathlib.Topology.Homotopy.Basic
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors

open JointTopology JointTopology.Differential SmoothManifolds
  SmoothManifolds.DifferentialData Set Filter Topology
open private quotient_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
open private tube from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_3
open private Flat flatSmooth flatSquare RegularAt pullShift scaleShift radialBall scaleOnto smoothSection zeroSlice from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
open private selectSlice transfer extensionCD from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_5

noncomputable section
namespace IndexGeometry.TOP05.Transverse
open TransverseSpec
set_option maxHeartbeats 800000
variable {m n k : ℕ} {a b c : ModelKind} {M N : Type}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N} {s : Set N}
  {R : Manifold k c s} {f : M → N}

private theorem induced {A B D E : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
    (L : A →ₗ[ℝ] B) (I : D →ₗ[ℝ] B) (K : E →ₗ[ℝ] A)
    (ht : LinearMap.range L ⊔ LinearMap.range I = ⊤)
    (hk : LinearMap.range K = (LinearMap.range I).comap L) :
    InducesNormalIso L I K := by
  let F := (LinearMap.range I).mkQ.comp L
  have e : LinearMap.range K = LinearMap.ker F := by
    rw [hk, LinearMap.ker_comp, Submodule.ker_mkQ]
  refine ⟨(Submodule.quotEquivOfEq _ _ e).trans
    (F.quotKerEquivOfSurjective ((quotient_iff L _).mpr ht)), ?_⟩
  intro v
  rfl

private theorem matrices (hf : IsSmooth S T f) : SmoothMatrices S T f := by
  intro e he d hd
  refine ⟨FiniteRegularityData.chartDerivative e d f,?_⟩
  intro x hx hy
  refine ⟨Tensors.chartDerivative_smoothAt S T f hf e d he hd x hx hy,?_⟩
  intro L hL E F hE hF v
  obtain ⟨U,ho,hu,G,hG,eg⟩ := (hf x).2 e he d hd hx hy
  have eq : FiniteRegularityData.chartDerivative e d f x = fderiv ℝ G (e x).val :=
    FiniteRegularity.coordinateDerivative_eq e _ x hx _
      ⟨G,((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,eg⟩
  rw [eq]
  exact differential_jacobian S T f hf x L hL e d he hd hx hy E F hE hF U G ho hu hG eg v

theorem normalImage (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (hi : IsSmoothEmbedding R T Subtype.val) (hf : IsSmooth S T f)
    (ht : IsTransverse S T R f) (hb : IsBoundaryTransverse S T R f)
    (hk : IsCompact (f ⁻¹' s)) : NormalImage S T R f := by
  obtain ⟨he,_,P,hP,hb',hd,der⟩ := JointTopology.Transverse.preimage S T R f hT hR hi hf ht hb
  refine ⟨hk,he,P,hP,hb',fun h => ⟨(hd h).1,(hd h).2.1⟩,?_,
    matrices hf,matrices hi.1,matrices hP.1,?_⟩
  · apply (DTransversality.corestrict P T R _ hi).mpr
    exact manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hP.1 hf
  intro p
  obtain ⟨L,I,K,hL,hI,hK,_,eq⟩ := der p
  refine ⟨L,I,K,hL,hI,hK,?_⟩
  apply induced
  · exact (DTransversality.p104 S T R f hf hi).mp ht _ p.property L I hL hI
  · exact eq

open SmoothManifolds.FiniteRegularityData
private def testAt (S : Manifold m a M) (T : Manifold n b N) (R : Manifold k c s)
    (f : M → N) (x : M) (y : N) : Prop :=
  ∀ h : y ∈ s,
    ∃ (F : FiberModel S.smoothStructure.val x)
      (G : FiberModel T.smoothStructure.val y)
      (H : FiberModel R.smoothStructure.val ⟨y,h⟩),
      letI := F.group
      letI := F.module
      letI := G.group
      letI := G.module
      letI := H.group
      letI := H.module
      ∃ (L : Tangent S x →ₗ[ℝ] Tangent T y)
        (I : Tangent R ⟨y,h⟩ →ₗ[ℝ] Tangent T y),
        (MapData.ManifoldContDiffAt 1 S.smoothStructure.val T.smoothStructure.val f x ∧
        (∀ e d he hd hx hy v,
          G.coordinates d hd hy (L v) = FiniteRegularityData.chartDerivative e d f x (F.coordinates e he hx v))) ∧
        HasDifferential R T Subtype.val ⟨y,h⟩ H G I ∧
        Function.Surjective ((LinearMap.range I).mkQ.comp L)

private theorem germ {g : M → N} {x : M} (ht : IsTransverseAt S T R f x)
    (he : f =ᶠ[𝓝 x] g) : IsTransverseAt S T R g x := by
  change testAt S T R g x (g x)
  rw [← he.eq_of_nhds]
  intro h
  obtain ⟨F,G,H,L,I,⟨hf,hL⟩,hi,hs⟩ := ht h
  refine ⟨F,G,H,L,I,⟨manifoldContDiffAt_congr hf he,?_⟩,hi,hs⟩
  intro e d h₁ h₂ hx hy v
  obtain ⟨P,hP,ep⟩ := FiniteRegularity.chartDerivative_exists 1 le_rfl e d f x
    (hf.2 e h₁ d h₂ hx hy)
  have eq : FiniteRegularityData.chartDerivative e d g x = FiniteRegularityData.chartDerivative e d f x :=
    FiniteRegularity.coordinateDerivative_eq e _ x hx _
      ⟨P,hP,ep.trans (he.fun_comp (fun z => (d z).val))⟩
  rw [eq]
  exact hL e d h₁ h₂ hx hy v

private theorem perturb (hT : IsBoundaryless T) (hs : IsClosed s) (hR : IsBoundaryless R)
    (hi : IsSmoothEmbedding R T Subtype.val) (hf : IsSmooth S T f)
    (hk : IsCompact (f ⁻¹' s)) {C : Set M} (hc : IsClosed C)
    (ht : IsTransverseOn S T R f C) (hb : IsBoundaryTransverseOn S T R f C)
    {O : Set (M × N)} (ho : IsOpen O) (hO : ∀ x, (x,f x) ∈ O) :
    ∃ (g : M → N) (H : unitInterval × M → N),
      IsSmooth S T g ∧ IsTransverse S T R g ∧ IsBoundaryTransverse S T R g ∧
      Continuous H ∧ (∀ x, H (0,x) = f x) ∧ (∀ x, H (1,x) = g x) ∧
      (∀ t x, (x,H (t,x)) ∈ O) ∧ ∀ t x, x ∈ C → H (t,x) = f x := by
  obtain ⟨h₁,h₂⟩ := closedFailures S T R f hf hs hR hi
  let B := {x | ¬ IsTransverseAt S T R f x} ∪ {x | ¬ IsBoundaryTransverseAt S T R f x}
  have hB : IsCompact B := by
    apply hk.of_isClosed_subset (h₁.union h₂)
    intro x hx
    by_contra hn
    rcases hx with h|h
    · exact h fun hy => (hn hy).elim
    · exact h fun _ _ _ hy => (hn hy).elim
  obtain ⟨η,hη,hK,hsub,V,_,hV,one⟩ :=
    fixedCutoff S B Cᶜ hB hc.isOpen_compl (by
      intro x hx hx'
      exact hx.elim (fun h => h (ht x hx')) (fun h => h (hb x hx')))
  let K := tsupport (fun x => (η x).val)
  let ρ := fun x => (1 - (1 - (η x).val)^2)^2
  have flat : Flat S ρ := flatSquare (flatSmooth (flatSquare hη))
  have bounds (x) : ρ x ∈ Icc (0:ℝ) 1 := by
    have h := (η x).property
    have h' : (1 - (η x).val)^2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h.2) (sub_le_self _ h.1)
    exact ⟨sq_nonneg _,pow_le_one₀ (sub_nonneg.mpr h') (sub_le_self _ (sq_nonneg _))⟩
  have off (x) (hx : x ∉ K) : ρ x = 0 := by
    have hz : (η x).val = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support (fun y => (η y).val) from hn))
    simp [ρ,hz]
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  obtain ⟨d,_,r,hr,P,hP,reg⟩ := spanningShifts T hT (f '' K) (hK.image cf)
  let E := EuclideanSpace ℝ (Fin d)
  let A := fun w : E × M => P (w.1,f w.2)
  let F := fun w : E × M => A (ρ w.2 • w.1,w.2)
  have a0 (x) : A (0,x) = f x := hP _
  have ra (z : E × M) (hz : z.1 ∈ Metric.ball (0:E) r) : RegularAt S T A z := by
    have H := reg (z.1,f z.2) hz
    exact pullShift (z := z) (P := P) hf ⟨H.1,H.2.1⟩
  have rf (z : E × M) (hz : z.1 ∈ Metric.ball (0:E) r) : RegularAt S T F z :=
    scaleShift (F := A) (z := z) flat (ra _ (radialBall hz (bounds z.2)))
  have f0 (x) : F (0,x) = f x := by simp only [F,smul_zero,a0]
  have fixed (x) (hx : ρ x = 0) (p : E) : F (p,x) = f x := by
    simp only [F,hx,zero_smul,a0]
  have small : ∀ᶠ p in 𝓝 (0:E), ∀ x ∈ K, (x,F (p,x)) ∈ O := by
    apply tube (p := fun z : E × M => (z.2,F z) ∈ O) hK
    intro x _
    exact (continuousAt_snd.prodMk_nhds (rf (0,x) (Metric.mem_ball_self hr)).1)
      (ho.mem_nhds (by simpa only [f0] using hO x))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds (0:E) hr) small)
  have good : ∃ p ∈ Metric.ball (0:E) δ, IsTransverse S T R (fun x => F (p,x)) ∧
      IsBoundaryTransverse S T R (fun x => F (p,x)) := by
    apply selectSlice hT hR hi F _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
      (fun p hp x => rf (p,x) (hδ' hp).1)
    intro p hp x
    have hpr := (hδ' hp).1
    rcases (bounds x).1.eq_or_lt with h|h
    · right
      have hu : x ∉ B := by
        intro hx
        simp [ρ,one x (hV hx)] at h
      have hfull : IsTransverseAt S T R f x := Classical.byContradiction fun hn => hu (Or.inl hn)
      have hbd : IsBoundaryTransverseAt S T R f x := Classical.byContradiction fun hn => hu (Or.inr hn)
      have hsm : IsSmooth S T (fun y => F (p,y)) :=
        smoothSection (F := F) (p := p) (fun y => rf (p,y) hpr)
      have de : ∀ j ∈ S.smoothStructure.val, ∀ t ∈ T.smoothStructure.val,
          x ∈ j.source → f x ∈ t.source →
          FiniteRegularityData.chartDerivative j t (fun y => F (p,y)) x =
          FiniteRegularityData.chartDerivative j t f x := by
        intro j hj t ht' hx hy
        obtain ⟨G,H,hG,hH,hD⟩ := zeroSlice flat a0 h.symm
          (ra (0,x) (Metric.mem_ball_self hr)) p hj ht' hx hy
        exact (extensionCD hx hG).trans (hD.trans (extensionCD hx hH).symm)
      constructor
      · have hid : IsSmooth S S id := manifoldContDiff_id _ _ S.smoothStructure.property.1
        exact transfer hi hf hsm hid x hfull (fixed x h.symm p) de
      · intro hx Z hZ
        exact transfer hi hf hsm hZ.1 ⟨x,hx⟩ (hbd hx Z hZ) (fixed x h.symm p) de
    · left
      have hx : x ∈ K := Classical.byContradiction fun hn => h.ne (off x hn).symm
      obtain ⟨e,he,hy,onto⟩ :=
        (reg (ρ x • p,f x) (radialBall hpr (bounds x))).2.2 ⟨x,hx,rfl⟩
      exact ⟨e,he,hy,scaleOnto (g := fun t => (e (P (t,f x))).val) h onto⟩
  obtain ⟨p,hp,hm,hb'⟩ := good
  refine ⟨fun x => F (p,x),fun z => F (z.1.val • p,z.2),
    smoothSection (F := F) (p := p) (fun x => rf (p,x) (hδ' hp).1),hm,hb',?_,?_,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (rf (z.1.val • p,z.2) (radialBall (hδ' hp).1 z.1.property)).1.comp
      (f := fun w : unitInterval × M => (w.1.val • p,w.2)) (by fun_prop)
  · intro x
    simpa using f0 x
  · intro x
    simp
  · intro t x
    by_cases hx : x ∈ K
    · exact (hδ' (radialBall hp t.property)).2 x hx
    · change (x,F (t.val • p,x)) ∈ O
      rw [fixed x (off x hx)]
      exact hO x
  · intro t x hx
    exact fixed x (off x fun hh => hsub hh hx) _

theorem localRelative : TransverseSpec.localRelative := by
  intro m n k a b c M N _ _ S T s R hT hs hR hi f C U O cf hk hc hloc ht hb hu hU ho hO
  let : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨D,hD,hCD,hd⟩ := hloc
  have into : f ⁻¹' s ⊆ U ∩ (Cᶜ ∪ D) := by
    intro x hx
    exact ⟨hU hx,or_iff_not_imp_left.mpr fun h => hCD ⟨not_not.mp h,hx⟩⟩
  obtain ⟨η,hη,hK,hKU',V,hV,hfV,one⟩ :=
    fixedCutoff S _ _ hk (hu.inter (hc.isOpen_compl.union hD)) into
  have hKU := hKU'.trans inter_subset_left
  let K := tsupport (fun x => (η x).val)
  have hVK : V ⊆ K := by
    intro x hx
    apply subset_closure
    change (η x).val ≠ 0
    rw [one x hx]
    exact one_ne_zero
  -- Keep a full neighborhood of the relevant part of the prescribed set.
  obtain ⟨χ,_,ha,had,W,hw,hW,hw'⟩ :=
    fixedCutoff S (K ∩ C) D (hK.inter_right hc) hD (fun _ hx =>
      (hKU' hx.1).2.resolve_left fun hn => hn hx.2)
  let A := tsupport (fun x => (χ x).val)
  have hWA : W ⊆ A := by
    intro x hx
    apply subset_closure
    change (χ x).val ≠ 0
    rw [hw' x hx]
    exact one_ne_zero
  -- Graph control prevents hits outside the plateau of η at every time.
  let Q := O ∩ (Prod.fst ⁻¹' V ∪ Prod.snd ⁻¹' sᶜ)
  have hQ : IsOpen Q := ho.inter ((hV.preimage continuous_fst).union
    (hs.isOpen_compl.preimage continuous_snd))
  have qf (x) : (x,f x) ∈ Q :=
    ⟨hO x, or_iff_not_imp_left.mpr fun hn hx => hn (hfV hx)⟩
  obtain ⟨u,hu',eu,H,cH,h0,h1,hfix,hq⟩ :=
    Approx.relativeApproximation S T A f Q hT ha.isClosed cf
      (fun x hx => ⟨D,hD,had hx,f,hd,fun _ _ => rfl⟩) hQ qf
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu' x).1
  have qu (x) : (x,u x) ∈ Q := h1 x ▸ hq 1 x
  have loc {y : N} {x : M} (h : (x,y) ∈ Q) (hy : y ∈ s) : x ∈ V :=
    h.2.resolve_right (fun hn => hn hy)
  have ku : IsCompact (u ⁻¹' s) :=
    hK.of_isClosed_subset (hs.preimage cu) (fun x hx => hVK (loc (qu x) hx))
  have eg (x) (hx : x ∈ K ∩ C) : f =ᶠ[𝓝 x] u :=
    Filter.Eventually.mono (hw.mem_nhds (hW hx)) fun _ hy => (eu (hWA hy)).symm
  have tu : IsTransverseOn S T R u (K ∩ C) :=
    fun x hx => germ (ht x hx.2) (eg x hx)
  have bu : IsBoundaryTransverseOn S T R u (K ∩ C) := by
    intro x hx hx' Z hZ
    exact germ (hb x hx.2 hx' Z hZ)
      ((eg x hx).comp_tendsto (continuous_subtype_val.tendsto (⟨x,hx'⟩ : boundary S)))
  obtain ⟨g,J,hg,tg,bg,cJ,j0,j1,jq,jfix⟩ :=
    perturb hT hs hR hi hu' ku (hK.isClosed.inter hc) tu bu hQ qu
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).1
  have gv : g ⁻¹' s ⊆ V := by
    intro x hx
    apply loc (jq 1 x)
    rw [j1]
    exact hx
  have kg : IsCompact (g ⁻¹' s) := hK.of_isClosed_subset (hs.preimage cg) (gv.trans hVK)
  let F : ContinuousMap.Homotopy (⟨f,cf⟩ : C(M,N)) ⟨u,cu⟩ := ⟨⟨H,cH⟩,h0,h1⟩
  let G : ContinuousMap.Homotopy (⟨u,cu⟩ : C(M,N)) ⟨g,cg⟩ := ⟨⟨J,cJ⟩,j0,j1⟩
  let L := F.trans G
  have track (t : unitInterval) (x : M) :
      (x,L (t,x)) ∈ Q ∧ (x ∈ K ∩ C → L (t,x) = f x) := by
    unfold L
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact ⟨hq _ _,fun hx => hfix _ (hWA (hW hx))⟩
    · exact ⟨jq _ _,fun hx => (jfix _ x hx).trans (eu (hWA (hW hx)))⟩
  have cη : Continuous η := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x =>
      (continuous_apply (0 : Fin 1)).continuousAt.comp (hη x).1
  refine ⟨fun z => L (z.1 * η z.2,z.2), K,V,g,
    L.continuous.comp ((continuous_fst.mul (cη.comp continuous_snd)).prodMk continuous_snd),
    ?_,fun t x => (track _ x).1.1,hK,hKU,?_,hV,hVK.trans hKU,hfV,
    fun t x => loc (track _ x).1,?_,gv,hg,tg,bg,normalImage hT hR hi hg tg bg kg⟩
  · intro x
    change L (0 * η x,x) = f x
    rw [zero_mul]
    exact L.apply_zero x
  · intro t x hx
    by_cases h : x ∈ K
    · exact (track _ x).2 ⟨h,hx.resolve_left (not_not.mpr h)⟩
    · have hz : η x = 0 := by
        apply Subtype.ext
        change (η x).val = 0
        by_contra hn
        exact h (subset_closure (show x ∈ Function.support (fun y => (η y).val) from hn))
      change L (t * η x,x) = f x
      rw [hz,mul_zero]
      exact L.apply_zero x
  · intro x hx
    change L (1 * η x,x) = g x
    rw [one_mul,show η x = 1 from Subtype.ext (one x hx)]
    exact L.apply_one x

end IndexGeometry.TOP05.Transverse
