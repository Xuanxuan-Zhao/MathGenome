import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixNorm
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.RegularComparison
open MeasureTheory Covariance MatrixNorm.Spec Haar RegularPair
open scoped InnerProductSpace ComplexConjugate CStarAlgebra
open private amplify act_apply from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixNorm
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (π : Star.Spec.Representation A H)
    (f : CompactlySupportedContinuousMap G A) {n : ℕ}

private lemma existsRegular (hp : Star.Spec.Nondegenerate A H π) :
    ∃ T, Spec.Regular α μ hμ π f T := by
  obtain ⟨p,ha,hb,_⟩ := RegularPair.regular α μ hμ π hp
  let D := fun (x : Lp H 2 μ) (s : G) => p.val.1 (f s) (p.val.2.val s x)
  have hi (x) : Integrable (D x) μ := Covariance.integrable μ hμ p f x
  let L : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ := {
    toFun x := ∫ s, D x s ∂μ
    map_add' x y := by rw [← integral_add (hi x) (hi y)]; simp [D]
    map_smul' c x := by simp [D,integral_smul] }
  refine ⟨L.mkContinuous (∫ s, ‖f s‖ ∂μ) ?_,p,ha,hb,fun _ => rfl⟩
  intro x
  change ‖∫ s, D x s ∂μ‖ ≤ _
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hi x).norm
    (((HaarIntegration.vectorIntegral.{v,u,u} μ hμ f f.continuous
      f.hasCompactSupport).1.norm).mul_const _) ?_)
  intro s
  exact ((p.val.1 (f s)).le_opNorm _).trans (mul_le_mul
    (NonUnitalStarAlgHom.norm_apply_le _ _) (le_of_eq ((p.val.2.val s).norm_map x))
    (norm_nonneg _) (norm_nonneg _))

private lemma tensorInner (g k : Lp ℂ 2 μ) (x y : H) :
    ⟪tensor μ g x,tensor μ k y⟫_ℂ = ⟪g,k⟫_ℂ * ⟪x,y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [tensor_ae μ g x,tensor_ae μ k y] with s hx hy
  rw [hx,hy,inner_smul_left,inner_smul_right,RCLike.inner_apply',mul_assoc]

private def embed {g : Fin n → Lp ℂ 2 μ} (hg : Orthonormal ℂ g) :
    Power n H →ₗᵢ[ℂ] Lp H 2 μ :=
  LinearMap.isometryOfInner ({
    toFun x := ∑ i, tensor μ (g i) (x i)
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum] } : Power n H →ₗ[ℂ] Lp H 2 μ) (by
      intro x y
      change ⟪∑ i, tensor μ (g i) (x i),∑ i, tensor μ (g i) (y i)⟫_ℂ = _
      simp only [sum_inner,inner_sum,tensorInner,orthonormal_iff_ite.mp hg,PiLp.inner_apply]
      simp [ite_mul])

private lemma embed_ae {g : Fin n → Lp ℂ 2 μ} (hg : Orthonormal ℂ g)
    {h : Fin n → Cc G} (hh : ∀ i, ⇑(g i) =ᵐ[μ] ⇑(h i)) (x : Power n H) :
    ⇑(embed μ hg x) =ᵐ[μ] fun s => ∑ i, h i s • x i := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => tensor μ (g i) (x i))).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => tensor_ae μ (g i) (x i)),
    ae_all_iff.mpr hh] with s ha hb
  simp only [ha,hb]

variable {α μ hμ π f} {T : Lp H 2 μ →L[ℂ] Lp H 2 μ}
private lemma entryInner (ht : Spec.Regular α μ hμ π f T)
    {g : Fin n → Lp ℂ 2 μ} {h : Fin n → Cc G} (hh : ∀ i, ⇑(g i) =ᵐ[μ] ⇑(h i))
    (i j : Fin n) (x y : H) :
    ⟪tensor μ (g i) x,T (tensor μ (g j) y)⟫_ℂ =
      ⟪x,π (Spec.entries α μ f h i j) y⟫_ℂ := by
  obtain ⟨p,ha,hb,he⟩ := ht
  let K := fun z : G × G =>
    (conj (h i z.1) * h j (z.2⁻¹ * z.1)) • α.val z.1⁻¹ (f z.2)
  have hc : Continuous K :=
    ((Complex.continuous_conj.comp ((h i).continuous.comp continuous_fst)).mul
      ((h j).continuous.comp (continuous_snd.inv.mul continuous_fst))).smul
        ((Twist.joint α).comp (continuous_fst.inv.prodMk (f.continuous.comp continuous_snd)))
  have hk : HasCompactSupport K := by
    apply HasCompactSupport.intro ((h i).hasCompactSupport.prod f.hasCompactSupport)
    rintro ⟨s,t⟩ hz
    by_cases hs : s ∈ tsupport (h i)
    · have ht : t ∉ tsupport f := fun ht => hz ⟨hs,ht⟩
      simp [K,image_eq_zero_of_notMem_tsupport ht]
    · simp [K,image_eq_zero_of_notMem_tsupport hs]
  let L : A →L[ℂ] ℂ := {
    toFun a := ⟪x,π a y⟫_ℂ
    map_add' a b := by simp
    map_smul' c a := by simp
    cont := continuous_const.inner ((map_continuous π).clm_apply continuous_const) }
  have hf := HaarIntegration.fubini μ hμ μ hμ K hc hk
  let X := tensor μ (g i) x
  let Y := tensor μ (g j) y
  have hx : ⇑X =ᵐ[μ] fun s => h i s • x := by
    filter_upwards [tensor_ae μ (g i) x,hh i] with s h1 h2
    simp [X,h1,h2]
  have hy : ⇑Y =ᵐ[μ] fun s => h j s • y := by
    filter_upwards [tensor_ae μ (g j) y,hh j] with s h1 h2
    simp [Y,h1,h2]
  change ⟪X,T Y⟫_ℂ = L (∫ s, ∫ t, K (s,t) ∂μ ∂μ)
  rw [he, hf.2.2.2.2, ← L.integral_comp_comm hf.2.2.2.1]
  unfold Covariance.Spec.integrated
  refine (integral_inner (𝕜 := ℂ) (Covariance.integrable μ hμ p f Y) X).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [← L.integral_comp_comm (hf.2.1 t), L2.inner_def]
  apply integral_congr_ae
  have mp : MeasurePreserving (fun s => t⁻¹ * s) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  filter_upwards [hx,ha (f t) (p.val.2.val t Y),
    (hb t Y).trans (mp.quasiMeasurePreserving.ae_eq_comp hy)] with s h1 h2 h3
  simp [h1,h2,h3,K,L,inner_smul_left,inner_smul_right,mul_assoc]
  exact mul_left_comm _ _ _

private abbrev compress (T : Lp H 2 μ →L[ℂ] Lp H 2 μ)
    (J : Power n H →ₗᵢ[ℂ] Lp H 2 μ) :=
  J.toContinuousLinearMap.adjoint.comp (T.comp J.toContinuousLinearMap)

private lemma compressed (ht : Spec.Regular α μ hμ π f T)
    {g : Fin n → Lp ℂ 2 μ} (hg : Orthonormal ℂ g)
    {h : Fin n → Cc G} (hh : ∀ i, ⇑(g i) =ᵐ[μ] ⇑(h i)) :
    Spec.Acts π (Spec.entries α μ f h) (compress T (embed μ hg)) := by
  intro x i
  apply ext_inner_left ℂ
  intro y
  let J : Power n H →ₗᵢ[ℂ] Lp H 2 μ := embed μ hg
  have hs (z : Power n H) : ⟪PiLp.single 2 i y,z⟫_ℂ = ⟪y,z i⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [← hs]
  change ⟪_, J.toContinuousLinearMap.adjoint (T (J x))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hj : J.toContinuousLinearMap (PiLp.single 2 i y) = tensor μ (g i) y := by
    change ∑ j, tensor μ (g j) (PiLp.single 2 i y j) = _
    simp [PiLp.single_apply,apply_ite]
  rw [hj]
  change ⟪_,T (∑ j, tensor μ (g j) (x j))⟫_ℂ = _
  rw [map_sum,inner_sum,inner_sum]
  exact Finset.sum_congr rfl fun j _ => entryInner ht hh i j y (x j)

private def testSpace (μ : Measure G) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | ∃ h : Cc G, ⇑g =ᵐ[μ] ⇑h}
  zero_mem' := ⟨0,Lp.coeFn_zero ℂ 2 μ⟩
  add_mem' := by
    rintro x y ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨g+h,?_⟩
    filter_upwards [hg,hh,Lp.coeFn_add x y] with s a b c
    rw [c,Pi.add_apply,a,b]; rfl
  smul_mem' := by
    rintro c x ⟨g,hg⟩
    refine ⟨c • g,?_⟩
    filter_upwards [hg,Lp.coeFn_smul c x] with s a b
    simp [a,b]

private def tensors (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ (Lp ℂ 2 μ)) : Submodule ℂ (Lp H 2 μ) :=
  Submodule.span ℂ {x | ∃ g ∈ V, ∃ y : H, x = tensor μ g y}

omit [CompleteSpace H] in
private lemma tensors_mono {V W : Submodule ℂ (Lp ℂ 2 μ)} (h : V ≤ W) :
    tensors H V ≤ tensors H W := by
  apply Submodule.span_mono
  rintro x ⟨g,hg,y,rfl⟩
  exact ⟨g,h hg,y,rfl⟩

private def finiteTensors (μ : Measure G) (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Submodule ℂ (Lp H 2 μ) where
  carrier := {x | ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧
    V ≤ testSpace μ ∧ x ∈ tensors H V}
  zero_mem' := ⟨⊥,inferInstance,bot_le,Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨V,hV,v,hx⟩ ⟨W,hW,w,hy⟩
    exact ⟨V ⊔ W,inferInstance,sup_le v w,Submodule.add_mem _
      (tensors_mono le_sup_left hx) (tensors_mono le_sup_right hy)⟩
  smul_mem' := by
    rintro c x ⟨V,hV,v,hx⟩
    exact ⟨V,hV,v,Submodule.smul_mem _ c hx⟩

include hμ in
private lemma dense : Dense (finiteTensors μ H : Set (Lp H 2 μ)) := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  apply (HaarIntegration.tensorDense μ hμ H).mono
  apply Submodule.span_le.mpr
  rintro x ⟨h,y,hx⟩
  have hm : MemLp h 2 μ := h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport
  let g := hm.toLp h
  have hg : g ∈ testSpace μ := ⟨h,hm.coeFn_toLp⟩
  refine ⟨Submodule.span ℂ {g},inferInstance,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg),Submodule.subset_span
      ⟨g,Submodule.subset_span (Set.mem_singleton _),y,Lp.ext ?_⟩⟩
  filter_upwards [hx,tensor_ae μ g y,hm.coeFn_toLp] with s a b c
  rw [a,b]
  change _ = hm.toLp h s • y
  rw [c]

private lemma contains (V : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ V]
    (b : OrthonormalBasis (Fin n) ℂ V) :
    tensors H V ≤ LinearMap.range
      (embed (H := H) μ (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ)).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro x ⟨g,hg,y,rfl⟩
  let z : V := ⟨g,hg⟩
  let L := (ContinuousLinearMap.toSpanSingleton ℂ y).compLpL 2 μ
  refine ⟨WithLp.toLp 2 (fun i => b.repr z i • y),?_⟩
  change ∑ i, tensor μ (b i : Lp ℂ 2 μ) (b.repr z i • y) = L (V.subtype z)
  have he := congrArg (fun v => L (V.subtype v)) (b.sum_repr z)
  simp only [map_sum,map_smul] at he ⊢
  exact he

private def norms (α : System A G) (μ : Measure G) (π : Star.Spec.Representation A H)
    (f : CompactlySupportedContinuousMap G A) : Set ℝ :=
  {r | ∃ (n : ℕ) (h : Fin n → Cc G), Spec.Frame μ h ∧
    ∃ B, Spec.Acts π (Spec.entries α μ f h) B ∧ r = ‖B‖}

private lemma uniqueAct {X : Mat n A} {B C : Power n H →L[ℂ] Power n H}
    (hb : Spec.Acts π X B) (hc : Spec.Acts π X C) : B = C := by
  ext x i
  rw [hb,hc]

private lemma upper (ht : Spec.Regular α μ hμ π f T) :
    ‖T‖ ∈ upperBounds (norms α μ π f) := by
  rintro _ ⟨n,h,⟨g,hg,hh⟩,B,hb,rfl⟩
  rw [uniqueAct hb (compressed ht hg hh)]
  let J : Power n H →ₗᵢ[ℂ] Lp H 2 μ := embed μ hg
  let L := J.toContinuousLinearMap
  have hl : ‖L‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  refine (L.adjoint.opNorm_comp_le (T.comp L)).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans
    ((T.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg _) hl))

private lemma onFinite (ht : Spec.Regular α μ hμ π f T)
    {r : ℝ} (hr : r ∈ upperBounds (norms α μ π f))
    (V : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ V] (hv : V ≤ testSpace μ) :
    0 ≤ r ∧ ∀ x ∈ tensors H V, ∀ y ∈ tensors H V,
      ‖⟪x,T y⟫_ℂ‖ ≤ ‖x‖ * (r * ‖y‖) := by
  let b := stdOrthonormalBasis ℂ V
  let g := V.subtypeₗᵢ ∘ b
  have hg : Orthonormal ℂ g := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have he (i) : ∃ h : Cc G, ⇑(g i) =ᵐ[μ] ⇑h := hv (b i).property
  choose h hh using he
  let J : Power (Module.finrank ℂ V) H →ₗᵢ[ℂ] Lp H 2 μ := embed μ hg
  have hb : ‖compress T J‖ ≤ r :=
    hr ⟨_,h,⟨g,hg,hh⟩,_,compressed ht hg hh,rfl⟩
  refine ⟨(norm_nonneg _).trans hb,?_⟩
  intro x hx y hy
  obtain ⟨a,rfl⟩ := contains V b hx
  obtain ⟨c,rfl⟩ := contains V b hy
  change ‖⟪J a,T (J c)⟫_ℂ‖ ≤ ‖J a‖ * (r * ‖J c‖)
  rw [J.norm_map,J.norm_map]
  have eq : ⟪J a,T (J c)⟫_ℂ = ⟪a,compress T J c⟫_ℂ :=
    (J.toContinuousLinearMap.adjoint_inner_right a (T (J c))).symm
  rw [eq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((compress T J).le_opNorm c).trans (mul_le_mul_of_nonneg_right hb
      (norm_nonneg _))) (norm_nonneg _))

private lemma lub (ht : Spec.Regular α μ hμ π f T) :
    IsLUB (norms α μ π f) ‖T‖ := by
  refine ⟨upper ht,?_⟩
  intro r hr
  have hn := (onFinite ht hr ⊥ bot_le).1
  let S := {p : Lp H 2 μ × Lp H 2 μ | ‖⟪p.1,T p.2⟫_ℂ‖ ≤ ‖p.1‖ * (r * ‖p.2‖)}
  have hs : IsClosed S := isClosed_le
    (continuous_fst.inner (T.continuous.comp continuous_snd)).norm
    (continuous_fst.norm.mul (continuous_const.mul continuous_snd.norm))
  have hd := dense (H := H) (hμ := hμ)
  have he : (finiteTensors μ H : Set (Lp H 2 μ)) ×ˢ
      (finiteTensors μ H : Set (Lp H 2 μ)) ⊆ S := by
    rintro ⟨x,y⟩ ⟨⟨V,hV,v,hx⟩,⟨W,hW,w,hy⟩⟩
    exact (onFinite ht hr (V ⊔ W) (sup_le v w)).2 x (tensors_mono le_sup_left hx)
      y (tensors_mono le_sup_right hy)
  apply T.opNorm_le_bound hn
  intro y
  by_cases h : T y = 0
  · rw [h,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)
  have hi : ‖⟪T y,T y⟫_ℂ‖ ≤ ‖T y‖ * (r * ‖y‖) :=
    closure_minimal he hs ((hd.prod hd) (T y,y))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_norm,pow_two] at hi
  exact le_of_mul_le_mul_left hi (norm_pos_iff.mpr h)

private lemma domination (ht : Spec.Regular α μ hμ π f T)
    {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ρ : Star.Spec.Representation A K} (hρ : Function.Injective ρ)
    {S : Lp K 2 μ →L[ℂ] Lp K 2 μ} (hs : Spec.Regular α μ hμ ρ f S) : ‖T‖ ≤ ‖S‖ := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  apply (lub ht).2
  rintro _ ⟨n,h,hh,B,hb,rfl⟩
  let X := Spec.entries α μ f h
  have ha : Spec.Acts π X (amplify π n X) := act_apply π X
  obtain ⟨R,_,hR,eR⟩ := MatrixNorm.action A K ρ hρ n
  rw [uniqueAct hb ha]
  refine (NonUnitalStarAlgHom.norm_apply_le (amplify π n) X).trans ?_
  rw [← eR X]
  exact upper hs ⟨n,h,hh,R X,hR X,rfl⟩

theorem comparison : Spec.Comparison.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α H _ _ _ μ hμ π hp f
  refine ⟨existsRegular α μ hμ π f hp,?_⟩
  intro T ht
  refine ⟨?_,lub ht,?_⟩
  · rintro n h ⟨g,hg,hh⟩
    exact ⟨embed μ hg,embed_ae μ hg hh,compressed ht hg hh⟩
  · intro K _ _ _ ρ _ hρ S hs
    exact domination ht hρ hs

end IndexGeometry.AN10.RegularComparison
