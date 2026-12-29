import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DetectorConverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.DetectorConverse
open DetectorConstruction BundleCalculus
variable {n : ℕ} {U : Opens (E n)} (h : Nonempty U)

abbrev chart : OpenPartialHomeomorph U (E n) :=
  let e := U.openPartialHomeomorphSubtypeCoe h
  { e with
    target := U
    map_source' := fun x _ => x.property
    map_target' := fun _ _ => trivial
    right_inv' := fun x hx => e.right_inv (by simpa [e] using hx)
    open_target := U.isOpen
    continuousOn_invFun := by simpa [e] using e.continuousOn_symm }

abbrev atlas : SmoothAtlas n where
  Base := U
  Index := Unit
  chart := fun _ => chart h
  cover := fun _ => ⟨(),trivial⟩
  smooth := fun _ _ => contDiffOn_id.congr fun _ hx => (chart h).right_inv hx.1

def line : FrameBundle (atlas h) 1 where
  S := fun _ _ _ => 1
  smooth := fun _ _ _ _ => contDiffOn_const
  unit := fun _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ => one_mul _

lemma trans_id {x : E n} (hx : x ∈ U) :
    transition (atlas h) () () =ᶠ[𝓝 x] id :=
  (U.isOpen.eventually_mem hx).mono fun _ hy => (chart h).right_inv hy

/-- Regard a scalar kernel as a kernel on the trivial line over the single chart. -/
def liftK (K : Kernel U) : BundleKernel (line h) (line h) where
  val := fun _ _ _ _ => K
  glue := by
    intro i j k l a b φ hs
    refine ⟨fun _ _ => φ,?_,by simp⟩
    intro c d
    funext z
    by_cases hz : z ∈ overlap (atlas h) i k ×ˢ overlap (atlas h) j l
    · rw [Set.indicator_of_mem hz]
      have hx := trans_id h hz.1.1
      have hy := trans_id h hz.2.1
      have hj : absJacobian (transition (atlas h) () ()) z.1 = 1 := by
        rw [absJacobian,hx.fderiv_eq,fderiv_id]
        simp
      have e : a = c := Subsingleton.elim _ _
      have f : d = b := Subsingleton.elim _ _
      cases i; cases j; cases k; cases l
      simp [line,e,f,hx.eq_of_nhds,hy.eq_of_nhds,hj]
    · rw [Set.indicator_of_notMem hz]
      exact image_eq_zero_of_notMem_tsupport fun a => hz (hs a)

abbrev down (K : BundleKernel (line h) (line h)) : Kernel U := K.val () () 0 0

def incl : U × U → E n × E n := Prod.map Subtype.val Subtype.val

lemma support (K : BundleKernel (line h) (line h)) :
    incl '' bundleKernelSupport K = kernelSupport (down h K) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    refine ⟨⟨x.property,y.property⟩,?_⟩
    rintro ⟨W,⟨ho,hw,he⟩,hm⟩
    apply hz
    refine ⟨(),(),W,trivial,trivial,ho,hm,hw,?_⟩
    intro a b
    rw [Subsingleton.elim a (0 : Fin 1),Subsingleton.elim b (0 : Fin 1)]
    exact he
  · intro hz
    refine ⟨(⟨z.1,hz.1.1⟩,⟨z.2,hz.1.2⟩),?_,rfl⟩
    rintro ⟨i,j,W,_,_,ho,hm,hw,he⟩
    cases i; cases j
    exact hz.2 ⟨W,⟨ho,hw,he 0 0⟩,hm⟩


lemma proper_iff (K : BundleKernel (line h) (line h)) :
    BundleProperlySupported K ↔ ProperlySupported (down h K) := by
  have emb : IsEmbedding (incl (U := U)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have eq (C : Set (E n)) (p : U × U → U) (f : E n × E n → E n)
      (e : ∀ z, ↑(p z) = f (incl z)) :
      incl '' (bundleKernelSupport K ∩ p ⁻¹' (Subtype.val ⁻¹' C)) =
        kernelSupport (down h K) ∩ f ⁻¹' C := by
    rw [← support]
    ext z
    constructor
    · rintro ⟨w,⟨hw,hc⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,show f (incl w) ∈ C by rw [← e]; exact hc⟩
    · rintro ⟨⟨w,hw,rfl⟩,hc⟩
      exact ⟨w,⟨hw,show ↑(p w) ∈ C by rw [e]; exact hc⟩,rfl⟩
  constructor
  · intro hp C hu hc
    have hi : IsCompact ((Subtype.val : U → E n) ⁻¹' C) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff,Set.image_preimage_eq_of_subset]
      · exact hc
      · simpa using hu
    rw [← eq C Prod.fst Prod.fst (fun _ => rfl),← eq C Prod.snd Prod.snd (fun _ => rfl)]
    exact ⟨(hp.1 _ hi).image emb.continuous,(hp.2 _ hi).image emb.continuous⟩
  · intro hp
    constructor <;> intro C hc <;>
      have a := hp (Subtype.val '' C) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
        (hc.image continuous_subtype_val)
    · erw [emb.isCompact_iff,← Set.preimage_image_eq C Subtype.val_injective,
        eq _ Prod.fst Prod.fst (fun _ => rfl)]
      exact a.1
    · erw [emb.isCompact_iff,← Set.preimage_image_eq C Subtype.val_injective,
        eq _ Prod.snd Prod.snd (fun _ => rfl)]
      exact a.2

lemma liftProper {K : Kernel U} (hk : IsProperPsi 0 K) :
    BundleCalculus.Proper 0 (liftK h K) := by
  refine ⟨(proper_iff h _).mpr hk.2,?_,fun _ _ _ => hk.1⟩
  intro i j a b
  cases i; cases j
  obtain ⟨k,hk,he⟩ := hk.1.1
  have sub : {z : E n × E n | z ∈ kernelDomain U ∧ (chart h).symm z.1 ≠ (chart h).symm z.2} ⊆
      {z : E n × E n | z ∈ kernelDomain U ∧ z.1 ≠ z.2} :=
    fun _ hz => ⟨hz.1,fun e => hz.2 (congrArg _ e)⟩
  exact ⟨k,hk.mono sub,fun φ ht => he φ (ht.trans sub)⟩

def point (q : E n × E n) (hu : q.1 ∈ U) (hn : q.2 ≠ 0) :
    PuncturedCotangent (atlas h) :=
  ⟨⟨⟨q.1,hu⟩,{
    coord := fun _ _ => q.2
    glue := by
      intro i j _ _
      cases i; cases j
      change q.2 = cotangentTransition (atlas h) () () q.1 q.2
      have e := trans_id h hu
      rw [cotangentTransition,e.eq_of_nhds,show id q.1 = q.1 from rfl,e.fderiv_eq,fderiv_id]
      simp [ContinuousLinearMap.adjoint_id] }⟩,fun _ _ => hn⟩

lemma elliptic {q : E n × E n} (hu : q.1 ∈ U) (hn : q.2 ≠ 0)
    {K : Kernel U} (hk : KernelEllipticAt 0 K q) :
    BundleEllipticAt 0 (liftK h K) (point h q hu hn) := by
  obtain ⟨V,a,hl,ha,G,hg,c,R,hc,hr,he⟩ := hk
  have hv : V ≤ U := hl.choose_spec.1.1
  refine ⟨(),trivial,V,(fun z _ _ => a z),hv,fun _ _ => hl,fun _ _ => ha,
    G,hg,c,R,hc,hr,?_⟩
  intro w hw ht v hv
  have e : Matrix.toEuclideanLin (fun (_ _ : Fin 1) => a w) v = a w • v := by
    ext i
    change (∑ j : Fin 1, a w * v j) = a w * v i
    simp [Subsingleton.elim i (0 : Fin 1)]
  rw [e,norm_smul,hv,mul_one]
  exact he w hw ht

lemma micro {G : Set (PuncturedCotangent (atlas h))} {K : Kernel U}
    (hk : kernelMicrosupport K ⊆ coneChart (atlas h) G ()) :
    bundleMicrosupport (liftK h K) ⊆ G := by
  rintro ⟨⟨x,v⟩,hn⟩ hr
  have hm : (Subtype.val (x : U),v.coord () trivial) ∈ kernelMicrosupport K :=
    ⟨x.property,hn () trivial,fun e => hr ⟨(),trivial,fun _ _ => e⟩⟩
  obtain ⟨⟨⟨y,w⟩,hw⟩,hy,_,eq⟩ := hk hm
  have ex : x = y := Subtype.ext (congrArg Prod.fst eq)
  subst y
  have ev : v = w := by
    cases v; cases w
    congr
    funext i hi
    cases i
    exact congrArg Prod.snd eq
  subst w
  exact hy

lemma action (K : BundleKernel (line h) (line h)) (u v : TestSpace U) :
    bundleKernelAction K () () (fun _ => u) (fun _ => v) = kernelAction (down h K) u v := by
  simp only [bundleKernelAction,Fin.sum_univ_one]
  rfl

lemma component (u : TestSpace U) (x : E n) :
    components (line h) () () (fun _ => u) x 0 = u x := by
  by_cases hx : x ∈ U
  · unfold components; rw [Set.indicator_of_mem (show x ∈ overlap (atlas h) () () from ⟨hx,trivial⟩)]
    simp [line,(trans_id h hx).eq_of_nhds]
  · unfold components; rw [Set.indicator_of_notMem (show x ∉ overlap (atlas h) () () from fun a => hx a.1)]
    exact (image_eq_zero_of_notMem_tsupport fun a => hx (u.tsupport_subset a)).symm

lemma product {K L M : BundleKernel (line h) (line h)} (hp : Product K L M)
    (u v w : TestSpace U) (he : ∀ t, kernelAction (down h L) u t = testPairing w t) :
    kernelAction (down h M) u v = kernelAction (down h K) w v := by
  have out : Output L () (fun _ => u) 1 (fun _ => ()) (fun _ _ => w) := by
    intro i t
    cases i
    have et : t = fun _ => t 0 := funext fun a => congrArg t (Subsingleton.elim _ _)
    erw [et,action,he]
    simp only [Fin.sum_univ_one,component]
  have e := (hp () (fun _ => u)).2 _ _ _ out () (fun _ => v)
  simpa only [Fin.sum_univ_one,action] using e



/-- Only the left error multiplied by a detector is needed. Express the product
on test functions so that we can transpose it without choosing a bundle action. -/
lemma scalarInverse (inv : MicrolocalInverse.Expected.twoSided)
    {K : Kernel U} (hk : IsProperPsi 0 K) {q} (he : KernelEllipticAt 0 K q) :
    ∃ G, ConicNeighborhood U q G ∧ ∃ B : Kernel U, IsProperPsi 0 B ∧
    ∀ D : Kernel U, IsProperPsi 0 D → kernelMicrosupport D ⊆ G →
    ∃ R : Kernel U, IsSmoothingKernel R ∧
      ∀ T V : TestSpace U →L[ℂ] TestSpace U,
      (∀ u v, kernelAction K u v = testPairing (T u) v) →
      (∀ u v, kernelAction B u v = testPairing (V u) v) →
      ∀ u v, kernelAction R u v = kernelAction D (V (T u) - u) v := by
  have hq : q.1 ∈ U ∧ q.2 ≠ 0 := by
    obtain ⟨_,_,⟨_,⟨hv,_⟩,_⟩,_,_,hg,_⟩ := he
    obtain ⟨a,b,_⟩ := hg.1.2 q hg.2
    exact ⟨hv a,b⟩
  let h : Nonempty U := ⟨⟨_,hq.1⟩⟩
  obtain ⟨G,hg,hz,B,hb,_,E,F,⟨M,hm,em⟩,_,_,hs,_⟩ :=
    inv (liftProper h hk) (elliptic h hq.1 hq.2 he)
  rw [neg_zero] at hb
  refine ⟨_,⟨hg (),_,hz,trivial,rfl⟩,down h B,⟨hb.2.2 () 0 0,(proper_iff h B).mp hb.1⟩,?_⟩
  intro D hd hmic
  obtain ⟨R,hr,hsr⟩ := hs.1 _ (liftProper h hd) (micro h hmic)
  refine ⟨down h R,hsr.2 () 0 0,?_⟩
  intro T V ht hv u v
  apply product h hr
  intro t
  have e := em () () (fun _ => u) (fun _ => t)
  simp only [action,Fin.sum_univ_one,component] at e
  rw [e,product h hm u t (T u) (ht u),hv]
  unfold testPairing euclideanVolume
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards with x
    exact (sub_mul _ _ _).symm
  · exact ((V (T u)).continuous.mul t.continuous).integrable_of_hasCompactSupport
      (t.hasCompactSupport.mul_left)
  · exact (u.continuous.mul t.continuous).integrable_of_hasCompactSupport
      (t.hasCompactSupport.mul_left)


open ProperAction
open private decay decayLp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding

lemma lp_iff {s : ℝ} {F : E n → ℂ} (hc : Continuous F) (D : Set (E n)) :
    MemLp (sobolevWeight s F) 2 (volume.restrict D) ↔ weightedSquareFiniteOn s F D := by
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  have hcont : Continuous (sobolevWeight s F) := hw.smul hc
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  unfold weightedSquareFiniteOn IntegrableOn euclideanVolume
  apply iff_of_eq
  congr 1
  funext x
  change ‖sobolevWeight s F x‖ ^ 2 = _
  rw [norm_weight,mul_pow,mul_comm (2:ℝ),Real.rpow_mul (show 0 ≤ rho x from Real.sqrt_nonneg _),
    Real.rpow_two]

def cut (u : DistributionSpace U) (θ : TestSpace U) : DistributionSpace U :=
  P102.U4.distributionMultiplier ⟨θ,θ.contDiff.contDiffOn⟩ u

def whole (χ : TestSpace U) : TestSpace (n := n) ⊤ :=
  ⟨χ,χ.contDiff,χ.hasCompactSupport,Set.subset_univ _⟩

lemma cut_eq (u : DistributionSpace U) (θ χ : TestSpace U) :
    localizedFourier (cut u θ) χ = localizedFourier (JointAnalysis.AN11.localize u θ) (whole χ) := by
  funext ξ
  unfold localizedFourier JointAnalysis.AN11.localizedFourier JointAnalysis.AN11.Expected.localizedFourierValue
  dsimp only
  unfold JointAnalysis.AN11.localize cut
  rw [(JointAnalysis.AN11.localize_spec u θ).2,P102.U4.distributionMultiplier_apply]
  congr 1
  ext x
  exact mul_comm _ _

lemma cut_mem {s : ℝ} {u : DistributionSpace U} {θ : TestSpace U}
    (hm : MemLp (sobolevWeight s (localizedFourier u θ)) 2 volume) :
    memLocalSobolev s (cut u θ) := by
  intro χ
  obtain ⟨hc,he,_,_,_,_,hs,_⟩ := CompactTransform.localized u θ
  obtain ⟨_,_,_,_,_,_,ht,_⟩ := CompactTransform.localized (JointAnalysis.AN11.localize u θ) (whole χ)
  rw [cut_eq,euclideanVolume,← Measure.restrict_univ (μ := volume),lp_iff ht.continuous]
  have ho : JointAnalysis.AN11.IsOpenCone ({0}ᶜ : Set (E n)) :=
    ⟨isClosed_singleton.isOpen_compl,by simp,fun _ hx _ hp => smul_ne_zero hp.ne' hx⟩
  apply (C04_02.shrink _ hc (whole χ) _ Set.univ ho (fun _ _ _ _ => trivial) (by
    rw [Set.univ_inter,Metric.isClosed_sphere.closure_eq]
    rintro x hx (rfl : x = 0)
    simp at hx)).1
  rw [← he,← lp_iff hs.continuous]
  exact hm.mono_measure Measure.restrict_le_self

lemma negative (u : DistributionSpace U) (θ : TestSpace U) :
    ∃ s, memLocalSobolev s (cut u θ) := by
  obtain ⟨_,_,_,_,_,_,hc,M,hm⟩ := CompactTransform.localized u θ
  obtain ⟨C,hC,hf⟩ := hm []
  let t := -(n : ℝ) - 1
  refine ⟨t-M,cut_mem ?_⟩
  have hd := decayLp (n := n) (t := t) (by unfold t; linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hw : Continuous (fun x : E n => rho x ^ (t-M)) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  apply (hd.const_mul C).mono (hw.smul hc.continuous).aestronglyMeasurable
  filter_upwards with x
  have hp : 0 < rho x := by unfold rho; positivity
  change ‖sobolevWeight _ _ x‖ ≤ ‖C * rho x ^ t‖
  rw [norm_weight,Real.norm_of_nonneg (by positivity),Real.rpow_sub hp,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (show ‖localizedFourier u θ x‖ ≤ C * rho x ^ M from hf x)
    (by positivity : 0 ≤ rho x ^ t / rho x ^ M)).trans
  exact le_of_eq (by field_simp)


open private Step step_comp proper_of_steps from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01

abbrev EndTest (U : Opens (E n)) := TestSpace U →L[ℂ] TestSpace U

lemma step_diff {S : EndTest U} (hs : Step S) :
    Step (S - ContinuousLinearMap.id ℂ (TestSpace U)) := by
  intro C hu hc
  obtain ⟨D,hd,hD,h⟩ := hs C hu hc
  refine ⟨D ∪ C,Set.union_subset hd hu,hD.union hc,?_⟩
  intro u hU
  change tsupport (fun x => S u x - u x) ⊆ _
  apply closure_minimal _ (hD.union hc).isClosed
  intro x hx
  by_cases a : x ∈ D
  · exact Or.inl a
  right
  by_contra b
  apply hx
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (S u) from fun e => a (h u hU e)),
    image_eq_zero_of_notMem_tsupport (show x ∉ tsupport u from fun e => b (hU e)),sub_zero]

lemma pair_sub (u v w : TestSpace U) :
    testPairing (u-v : TestSpace U) w = testPairing u w - testPairing v w := by
  unfold testPairing euclideanVolume
  rw [← integral_sub]
  · exact integral_congr_ae (.of_forall fun _ => sub_mul _ _ _)
  · exact (u.continuous.mul w.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left
  · exact (v.continuous.mul w.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left

lemma symm_pair (u v : TestSpace U) : testPairing u v = testPairing v u :=
  integral_congr_ae (.of_forall fun _ => mul_comm _ _)

lemma localized_eq (u v : DistributionSpace U) (χ : TestSpace U)
    (he : ∀ φ : TestSpace U, tsupport φ ⊆ tsupport χ → u φ = v φ) :
    localizedFourier u χ = localizedFourier v χ := by
  funext ξ
  change u _ = v _
  apply he
  exact tsupport_mul_subset_right

/-- On each compact output region the transpose uses a fixed compact input region.
Cut there to put the input in a negative Sobolev space before applying the mapping theorem. -/
lemma smooth_map {R : Kernel U} (hr : IsSmoothingKernel R)
    {S T : EndTest U} (hs : Step S) (ht : Step T)
    (es : ∀ u v, kernelAction R u v = testPairing (S v) u)
    (et : ∀ u v, kernelAction R u v = testPairing (T u) v)
    (u : DistributionSpace U) (s : ℝ) : memLocalSobolev s (S.precomp ℂ u) := by
  have hp : ProperlySupported R := by
    obtain ⟨f,hf,ef⟩ := hr
    have e : R = ProperCalculus.smoothKernel U f :=
      ContinuousLinearMap.ext fun φ => (ef φ).trans (ProperCalculus.smoothKernel_apply hf φ).symm
    rw [e] at es et ⊢
    exact proper_of_steps hf hs ht es et
  intro χ
  obtain ⟨D,hd,hD,hS⟩ := hs _ χ.tsupport_subset χ.hasCompactSupport
  obtain ⟨θ,hθ⟩ := compact_cutoff hD hd
  obtain ⟨t,hm⟩ := negative u θ
  have ha : LocalMapping.DualAction R (S.precomp ℂ) := ⟨S,es,fun _ _ => rfl⟩
  have a := ((LocalMapping.mapping (K := R) (m := t-s)
    ⟨ProperCalculus.psi_of_smooth hr _,hp⟩).2 _ ha).1 t _ hm χ
  rw [sub_sub_cancel] at a
  rw [localized_eq _ (S.precomp ℂ (cut u θ)) χ]
  · exact a
  intro φ hφ
  change u (S φ) = u _
  apply congrArg u
  ext x
  change S φ x = θ x * S φ x
  by_cases hx : x ∈ tsupport (S φ)
  · rw [(hθ x (hS φ hφ hx)).self_of_nhds,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

lemma local_sub {s : ℝ} {u v : DistributionSpace U} (hu : memLocalSobolev s u)
    (hv : memLocalSobolev s v) : memLocalSobolev s (u-v) := by
  intro χ
  have e : sobolevWeight s (localizedFourier (u-v) χ) = sobolevWeight s (localizedFourier u χ) - sobolevWeight s (localizedFourier v χ) := by
    funext x
    exact smul_sub (rho x ^ s : ℝ) (localizedFourier u χ x) (localizedFourier v χ x)
  rw [e]
  exact (hu χ).sub (hv χ)


lemma transfer {K B D R : Kernel U} (hk : IsProperPsi 0 K) (hb : IsProperPsi 0 B)
    (hd : IsProperPsi 0 D) (hr : IsSmoothingKernel R)
    (er : ∀ T V : EndTest U, (∀ u v, kernelAction K u v = testPairing (T u) v) →
      (∀ u v, kernelAction B u v = testPairing (V u) v) →
      ∀ u v, kernelAction R u v = kernelAction D (V (T u) - u) v)
    {A} (ha : LocalMapping.DualAction K A) (u : DistributionSpace U) :
    ∃ L, LocalMapping.DualAction D L ∧
      ∀ s, memLocalSobolev s (A u) → memLocalSobolev s (L u) := by
  obtain ⟨_,_,T,S,ht,hs,_⟩ := actions hk
  obtain ⟨_,_,V,W,hv,hw,_⟩ := actions hb
  obtain ⟨_,_,P,Q,hp,hq,_⟩ := actions hd
  have ea (v : TestSpace U) : A u v = u (S v) := by
    obtain ⟨S',e,e'⟩ := ha
    rw [e']
    exact congrArg u (test_ext fun w => (e w v).symm.trans (hs.1 v w))
  have d : LocalMapping.DualAction D (Q.precomp ℂ) := ⟨Q,fun u v => hq.1 v u,fun _ _ => rfl⟩
  have b : LocalMapping.DualAction B (W.precomp ℂ) := ⟨W,fun u v => hw.1 v u,fun _ _ => rfl⟩
  let Y := ((S.comp W) - ContinuousLinearMap.id ℂ (TestSpace U)).comp Q
  let Z := P.comp ((V.comp T) - ContinuousLinearMap.id ℂ (TestSpace U))
  have ey (w v : TestSpace U) : kernelAction R w v = testPairing (Y v) w := by
    change _ = testPairing (S (W (Q v)) - Q v : TestSpace U) w
    rw [er T V ht.1 hv.1,show kernelAction D _ _ = _ from hq.1 v (V (T w) - w),
      symm_pair, pair_sub,pair_sub,symm_pair w (Q v)]
    congr 1
    exact (hv.1 (T w) (Q v)).symm.trans ((hw.1 (Q v) (T w)).trans
      ((symm_pair _ _).trans ((ht.1 w (W (Q v))).symm.trans (hs.1 _ _))))
  have ez (w v : TestSpace U) : kernelAction R w v = testPairing (Z w) v :=
    (er T V ht.1 hv.1 w v).trans (hp.1 _ _)
  refine ⟨_,d,?_⟩
  intro s hm
  have mb := ((LocalMapping.mapping hb).2 _ b).1 s _ hm
  rw [sub_zero] at mb
  have md := ((LocalMapping.mapping hd).2 _ d).1 s _ mb
  rw [sub_zero] at md
  have mr := smooth_map hr (step_comp (step_diff (step_comp hs.2.2 hw.2.2)) hq.2.2)
    (step_comp hp.2.2 (step_diff (step_comp hv.2.2 ht.2.2))) ey ez u s
  have eq : Q.precomp ℂ u = Q.precomp ℂ (W.precomp ℂ (A u)) - Y.precomp ℂ u := by
    apply ContinuousLinearMap.ext
    intro v
    change u (Q v) = A u (W (Q v)) - u (S (W (Q v)) - Q v)
    rw [ea,map_sub,sub_sub_cancel]
  rw [eq]
  exact local_sub md mr


lemma global_local {s : ℝ} {u : DistributionSpace U} (hu : GlobalHs s u) :
    memLocalSobolev s u := by
  obtain ⟨T,⟨F,hF,hi⟩,θ,hθ,ht⟩ := hu
  obtain ⟨_,_,T',ht',hf,_,hc,_⟩ := CompactTransform.localized u θ
  have e : T' = T := ContinuousLinearMap.ext fun v => (ht' v).trans (ht v).symm
  subst T'
  have loc : LocallyIntegrable F volume := by
    apply locallyIntegrable_iff.mpr
    intro D hD
    obtain ⟨b,hb⟩ := compact_cutoff (U := ⊤) hD (Set.subset_univ _)
    apply (hi (sch b)).1.integrableOn.congr_fun _ hD.measurableSet
    intro x hx
    change F x * b x = F x
    rw [(hb x hx).self_of_nhds,mul_one]
  have ae : F =ᵐ[volume] localizedFourier u θ := by
    apply ae_eq_of_integral_contDiff_smul_eq loc hc.continuous.locallyIntegrable
    intro g hg hcg
    let φ : SchwartzTests n := (hcg.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have a := (hi φ).2.symm.trans (hf φ).2
    change (∫ x, F x * (g x : ℂ)) = ∫ x, localizedFourier u θ x * (g x : ℂ) at a
    simpa only [Complex.real_smul,mul_comm] using a
  have eq : cut u θ = u := by
    apply ContinuousLinearMap.ext
    intro φ
    exact P102.U4.supportCutoffPairing n ℂ U u ⟨θ,θ.contDiff.contDiffOn⟩ φ
      (interior {x | θ x = 1}) isOpen_interior
      (fun x hx => mem_interior_iff_mem_nhds.mpr (hθ x hx)) (fun _ hx => interior_subset (s := {x | θ x = 1}) hx)
  rw [← eq]
  apply cut_mem
  apply MemLp.ae_eq _ hF
  filter_upwards [ae] with x hx
  simp only [sobolevWeight,hx]

open private kernel W tailBound tailWeight tailLp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_02

lemma smooth_local {u : DistributionSpace U} {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (U : Set _)) (he : ∀ φ : TestSpace U,
      Integrable (fun x => f x * φ x) ∧ u φ = testPairing f φ) (s : ℝ) :
    memLocalSobolev s u := by
  intro χ
  let v := P102.U4.coefficientTestProduct ⟨f,hf⟩ χ
  have eq : localizedFourier u χ = ⇑(fourierSchwartz n (sch v)) := by
    rw [TemperedTransform.forward_apply]
    funext ξ
    obtain ⟨_,_,_,_,_,h,_⟩ := CompactTransform.localized u χ
    obtain ⟨e,he',a⟩ := h ξ
    rw [a,(he _).2]
    apply integral_congr_ae
    filter_upwards with x
    change f x * (e.val x * χ x) = Complex.exp _ * (f x * χ x)
    rw [he']
    ring
  rw [eq,euclideanVolume]
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  apply (kernel (fourierSchwartz n (sch v)) s).2.mono
    (hw.smul (fourierSchwartz n (sch v)).continuous).aestronglyMeasurable
  filter_upwards with x
  change ‖sobolevWeight s _ x‖ ≤ _
  rw [norm_weight]
  exact le_abs_self _

lemma smaller {Γ : Set (E n)} (hg : JointAnalysis.AN11.IsOpenCone Γ)
    {ξ : E n} (hx : ξ ∈ Γ) :
    ∃ Δ, JointAnalysis.AN11.IsOpenCone Δ ∧ ξ ∈ Δ ∧ closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ := by
  have hn : ξ ≠ 0 := fun e => hg.2.1 (e ▸ hx)
  obtain ⟨a,ha⟩ := choose_bump (hg.1.mem_nhds (hg.2.2 ξ hx _ (inv_pos.mpr (norm_pos_iff.mpr hn))))
  refine ⟨_,rays_open Metric.isOpen_ball,⟨hn,Metric.mem_ball_self a.rIn_pos⟩,
    (closure_minimal ?_ (isClosed_tsupport a)).trans ha⟩
  rintro x ⟨⟨_,h⟩,hs⟩
  rw [Metric.mem_sphere,dist_zero_right] at hs
  unfold ray at h; rw [hs,inv_one,one_smul] at h
  exact subset_tsupport a (by change a x ≠ 0; rw [a.one_of_mem_closedBall (Metric.ball_subset_closedBall h)]; exact one_ne_zero)


open KernelLimit
open private separation rho_le from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ConeConvolution
open private weightInt weightedBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay

/-- The missing multiplier vanishes at high frequencies in Γ. Angular separation
controls its convolution with a Schwartz function on the smaller cone Δ. -/
lemma remainder {Γ Δ : Set (E n)} (hg : JointAnalysis.AN11.IsOpenCone Γ)
    (hd : JointAnalysis.AN11.IsOpenCone Δ) (hs : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ)
    {γ : E n → ℂ} (hm : Multiplier γ) {R : ℝ} (hr : 0 < R)
    (he : ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → γ ξ = 1)
    (u : DistributionSpace U) (c a : TestSpace U) :
    rapidOn (fun ξ => coeff n * ∫ η, fourier a (ξ-η) *
      ((1-γ η) * localizedFourier u c η)) Δ := by
  let F := fun η => (1-γ η) * localizedFourier u c η
  obtain ⟨_,_,_,_,_,_,hf,m,hf'⟩ := CompactTransform.localized u c
  obtain ⟨A,hA,hg'⟩ := hf' []
  obtain ⟨L,hL⟩ := hm.bound 0
  rw [show coords (0 : MI n) = [] by simp [coords]] at hL
  have hl : ∀ x, ‖γ x‖ ≤ L := hL
  have hl0 := (norm_nonneg _).trans (hl 0)
  have hp (x : E n) : ‖F x‖ ≤ (1+L)*A*(1+‖x‖)^m := by
    unfold F
    rw [norm_mul,mul_assoc]
    apply mul_le_mul _ ((hg' x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (rho_le x) m) hA)) (norm_nonneg _) (by positivity)
    simpa using (norm_sub_le (1 : ℂ) (γ x)).trans (add_le_add le_rfl (hl x))
  have rapid : JointAnalysis.AN11.RapidDecayOn F Γ := by
    intro N
    refine ⟨(1+L)*A*(1+R)^(m+N),fun x hx => ?_⟩
    rcases le_total R ‖x‖ with h|h
    · simp only [F,he x hx h,sub_self,zero_mul,norm_zero]
      positivity
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hp x) (by positivity : 0 ≤ (1+‖x‖)^N)).trans ?_
    rw [mul_assoc _ (_^m),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  intro N
  obtain ⟨B,hB,hsep⟩ := separation hg hd.2.2 hs
  obtain ⟨C,hC⟩ := weightedBound F rapid N m _ B (by positivity) hB hp hsep
  let f := fourierSchwartz n (sch a)
  have hfa : fourier a = ⇑f := (TemperedTransform.forward_apply (sch a)).symm
  let g := fun x => C * ((1 + ‖x‖)^(m+N) * ‖f x‖)
  have hi : Integrable g := by simpa [g] using (weightInt f 0 (m+N)).const_mul C
  refine ⟨‖coeff n‖ * ∫ x, g x,fun ξ hx => ?_⟩
  dsimp only
  rw [norm_mul,mul_assoc,hfa]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ rho ξ from Real.sqrt_nonneg _) (rho_le ξ) N)
    (norm_nonneg _)) ?_
  rw [← le_div_iff₀ (by positivity),div_eq_mul_inv,← integral_sub_left_eq_self g volume ξ,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.comp_sub_left ξ).mul_const _)
  filter_upwards with η
  rw [norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  change ‖f (ξ - η)‖ * ‖F η‖ * _ ≤ g (ξ - η)
  unfold g
  convert! mul_le_mul_of_nonneg_left (hC ξ hx η) (norm_nonneg (f (ξ - η))) using 1 <;> ring


lemma inside {x : E n} (hx : x ∈ U) (b : TestSpace U) (hb : ∀ᶠ y in 𝓝 x, b y = 1) :
    ∃ a : TestSpace U, (∀ᶠ y in 𝓝 x, a y = 1) ∧ ∀ y ∈ tsupport a, b y = 1 := by
  let V : Opens (E n) := ⟨(U : Set _) ∩ interior {y | b y = 1},U.isOpen.inter isOpen_interior⟩
  obtain ⟨a,ha⟩ := compact_cutoff (U := V) (isCompact_singleton (x := x))
    (Set.singleton_subset_iff.mpr ⟨hx,mem_interior_iff_mem_nhds.mpr hb⟩)
  exact ⟨⟨a,a.contDiff,a.hasCompactSupport,fun _ ht => (a.tsupport_subset ht).1⟩,
    ha x rfl,fun _ ht => interior_subset (s := {y | b y = 1}) (a.tsupport_subset ht).2⟩

lemma compare_fourier (u : DistributionSpace U) (b c a : TestSpace U)
    (hb : ∀ x ∈ tsupport a, b x = 1) (hc : ∀ x ∈ tsupport a, c x = 1)
    {γ : E n → ℂ} (hm : Multiplier γ) {K : Kernel U}
    (hk : IsAmplitudeKernel (amp b c γ) K) {A} (ha : LocalMapping.DualAction K A) :
    localizedFourier u a - localizedFourier (A u) a =
    fun ξ => coeff n * ∫ η, fourier a (ξ-η) * ((1-γ η) * localizedFourier u c η) := by
  have ea : times b a = a := by
    ext x
    change a x * b x = a x
    by_cases hx : x ∈ tsupport a
    · rw [hb x hx,mul_one]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have ec : localizedFourier u a = localizedFourier (cut u c) a := by
    apply localized_eq
    intro φ hφ
    change u φ = u _
    apply congrArg u
    ext x
    change φ x = c x * φ x
    by_cases hx : x ∈ tsupport φ
    · rw [hc x (hφ hx),one_mul]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  obtain ⟨h,eq,_⟩ := CompactTransform.localized u c
  obtain ⟨L,hL⟩ := hm.bound 0
  rw [show coords (0 : MI n) = [] by simp [coords]] at hL
  have hl : ∀ x, ‖γ x‖ ≤ L := hL
  funext ξ
  obtain ⟨hi,he⟩ := ConeConvolution.cutoff _ h (whole a) ξ
  rw [← eq] at hi he
  let g := fun η => fourier a (ξ-η) * localizedFourier u c η
  have hi' : Integrable g := hi
  have hj : Integrable (fun η => γ η * g η) :=
    hi'.bdd_mul hm.smooth.continuous.aestronglyMeasurable (.of_forall hl)
  rw [Pi.sub_apply,ec,cut_eq,he,output_formula b c hm hk ha,ea]
  change coeff n * (∫ η, g η) - _ = _
  have e : (∫ η, coeff n * fourier a (ξ-η) * (γ η * localizedFourier u c η)) =
      coeff n * ∫ η, γ η * g η := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    unfold g
    ring
  rw [e,← mul_sub,← integral_sub hi' hj]
  congr 1
  apply integral_congr_ae
  filter_upwards with η
  unfold g
  ring

lemma square_of_diff {s : ℝ} {F H : E n → ℂ} (hf : Continuous F) (hh : Continuous H)
    {Δ : Set (E n)} (hd : MeasurableSet Δ) (hr : rapidOn (F-H) Δ)
    (hm : MemLp (sobolevWeight s H) 2 volume) : weightedSquareFiniteOn s F Δ := by
  obtain ⟨C,hC,hb⟩ := tailBound hr s
  have hw : Continuous (fun x : E n => rho x ^ s) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (by unfold rho; positivity))
  have h : MemLp (sobolevWeight s (F-H)) 2 (volume.restrict Δ) := by
    apply ((tailLp (n := n)).const_mul C).mono_measure Measure.restrict_le_self |>.mono
      (hw.smul (hf.sub hh)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hd] with x hx
    change ‖sobolevWeight s (F-H) x‖ ≤ _
    rw [norm_weight]
    exact (hb x hx).trans (le_abs_self _)
  rw [← lp_iff hf]
  have e : sobolevWeight s F = sobolevWeight s (F-H) + sobolevWeight s H := by
    funext x
    simp [sobolevWeight,smul_sub]
  rw [e]
  exact h.add (hm.mono_measure Measure.restrict_le_self)


/-- The cutoffs are chosen before the Sobolev order. Localizing inside the output
plateau leaves only a rapidly decreasing convolution error on the smaller cone. -/
lemma fixed_cone (inv : MicrolocalInverse.Expected.twoSided)
    (u : DistributionSpace U) {K : Kernel U} (hk : IsProperPsi 0 K)
    {q} (he : KernelEllipticAt 0 K q) {A} (ha : LocalMapping.DualAction K A) :
    ∃ a : TestSpace U, (∀ᶠ x in 𝓝 q.1, a x = 1) ∧
      ∃ Δ, JointAnalysis.AN11.IsOpenCone Δ ∧ q.2 ∈ Δ ∧
      ∀ s, memLocalSobolev s (A u) → weightedSquareFiniteOn s (localizedFourier u a) Δ := by
  obtain ⟨G,hg,B,hb,hi⟩ := scalarInverse inv hk he
  obtain ⟨hu,hn,_⟩ := hg.1.2 q hg.2
  obtain ⟨θ,hθ⟩ := compact_cutoff (U := U) isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  have ho : JointAnalysis.AN11.IsOpenCone ({0}ᶜ : Set (E n)) :=
    ⟨isClosed_singleton.isOpen_compl,by simp,fun _ hx _ hp => smul_ne_zero hp.ne' hx⟩
  obtain ⟨_,_,D,_,_,_,c,b,γ,Γ,hbq,hc,hm,hΓ,hξ,⟨R,hr,hγ,_⟩,hd,_,hp,_,hmic,_⟩ :=
    construct q G hg θ (hθ _ rfl) _ ho hn
  obtain ⟨M,hM,em⟩ := hi D hp hmic
  obtain ⟨L,hL,hl⟩ := transfer hk hb hp hM em ha u
  obtain ⟨a,haq,hab⟩ := inside hu b hbq
  have hac (x) (hx : x ∈ tsupport a) : c x = 1 :=
    (hc x (subset_tsupport b (by change b x ≠ 0; rw [hab x hx]; exact one_ne_zero))).self_of_nhds
  obtain ⟨Δ,hΔ,hx,hs⟩ := smaller hΓ hξ
  refine ⟨a,haq,Δ,hΔ,hx,?_⟩
  have herr : rapidOn (localizedFourier u a - localizedFourier (L u) a) Δ := by
    rw [compare_fourier u b c a hab hac hm hd hL]
    exact remainder hΓ hΔ hs hm hr hγ u c a
  obtain ⟨_,_,_,_,_,_,hf,_⟩ := CompactTransform.localized u a
  obtain ⟨_,_,_,_,_,_,hf',_⟩ := CompactTransform.localized (L u) a
  exact fun s h => square_of_diff hf.continuous hf'.continuous hΔ.1.measurableSet herr (hl s h a)

theorem sobolev_conditional (inv : MicrolocalInverse.Expected.twoSided) : Expected.sobolev := by
  intro n U s u q K hk _ he A ha hu
  obtain ⟨a,haq,Δ,hΔ,hx,hs⟩ := fixed_cone inv u hk he ha
  exact ⟨a,haq,Δ,hΔ,hx,hs s (global_local hu)⟩

theorem smooth_conditional (inv : MicrolocalInverse.Expected.twoSided) : Expected.smooth := by
  intro n U u q K hk _ he A ha hu
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨a,haq,Δ,hΔ,hx,hs⟩ := fixed_cone inv u hk he ha
  have hq := a.tsupport_subset (subset_tsupport a (by
    change a q.1 ≠ 0
    rw [haq.self_of_nhds]
    exact one_ne_zero))
  obtain ⟨b,hb,hba⟩ := inside hq a haq
  obtain ⟨Γ,hΓ,hξ,hsub⟩ := smaller hΔ hx
  obtain ⟨_,_,_,h⟩ := C04_02.changeCutoff u a b (fun x h => (hba x h).symm ▸ one_ne_zero)
  exact ⟨b,hb,Γ,hΓ,hξ,(h Δ Γ hΔ hΓ.2.2 hsub).2 (fun s => hs s (smooth_local hf ef s))⟩

end JointExpansions.AN19.DetectorConverse

theorem _root_.«JointExpansions».«AN19».«DetectorConverse».«smooth» : _root_.«JointExpansions».«AN19».«DetectorConverse».«Expected».«smooth» :=
  @_root_.«JointExpansions».«AN19».«DetectorConverse».«smooth_conditional» (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided»)
theorem _root_.«JointExpansions».«AN19».«DetectorConverse».«sobolev» : _root_.«JointExpansions».«AN19».«DetectorConverse».«Expected».«sobolev» :=
  @_root_.«JointExpansions».«AN19».«DetectorConverse».«sobolev_conditional» (@_root_.«JointExpansions».«AN19».«MicrolocalInverse».«twoSided»)
