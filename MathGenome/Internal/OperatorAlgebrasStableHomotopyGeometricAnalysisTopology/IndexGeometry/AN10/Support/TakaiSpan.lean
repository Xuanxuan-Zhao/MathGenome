import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TakaiSpan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DoubleRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CcApprox
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.TakaiSpan
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
open Filter Topology RegularPair
open scoped CStarAlgebra ZeroAtInfty ComplexConjugate InnerProductSpace
universe u v w z d
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open private compactInt construct from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
open private ampTensor modulation tensors from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DoubleRegular

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] {α : System A G}
  (μ : Measure G) (hμ : LeftHaar μ)
  {B : Type z} [NonUnitalCStarAlgebra B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B) (hj : IsFull α μ hμ j)
local notation "E" => Lp H 2 μ
local notation "X" => PontryaginDual G
local notation "cl(" T ")" => LinearIsometry.toContinuousLinearMap
  (LinearIsometryEquiv.toLinearIsometry T)

private def simple (f : Cc G) (a : A) : CompactlySupportedContinuousMap G A :=
  ⟨⟨fun s => f s • a,f.continuous.smul continuous_const⟩,
    f.hasCompactSupport.smul_right (f' := fun _ => a)⟩

-- A closed linear constraint can be checked on scalar functions times coefficients.
include hj in
private lemma generate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (R : Star.Spec.Representation B H) (L : (H →L[ℂ] H) →L[ℂ] Y)
    (P : Submodule ℂ Y) (hp : IsClosed (P : Set Y))
    (h : ∀ a f, L (R (j (simple f a))) ∈ P) : ∀ b, L (R b) ∈ P := by
  intro b
  refine closure_minimal (s := Set.range j) ?_
    (hp.preimage (L.continuous.comp (map_continuous R))) (hj.2.1 b)
  rintro _ ⟨F,rfl⟩
  obtain ⟨_,_,_,ha⟩ := CcApprox.single μ hμ F F.continuous F.hasCompactSupport
  suffices j F ∈ closure {b | L (R b) ∈ P} from
    closure_minimal (Set.Subset.rfl) (hp.preimage (L.continuous.comp (map_continuous R))) this
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨s,f,_,_,hi⟩ := ha ε he
  refine ⟨j (∑ i ∈ s, simple (f i) (F i)),?_,?_⟩
  · simp only [Set.mem_ofPred_eq,map_sum]
    exact P.sum_mem fun i _ => h _ _
  · rw [dist_eq_norm,← map_sub]
    apply lt_of_le_of_lt (hj.2.2.2.2.2 _)
    simpa [simple, CompactlySupportedContinuousMap.sum_apply] using hi

private lemma factor (p : CovariantPair α H)
    (R : Star.Spec.Representation B H)
    (hr : ∀ f x, R (j f) x = integrated μ hμ p f x)
    (a : A) (f : Cc G) (L : H →L[ℂ] H)
    (hl : ∀ x, L x = ∫ t, f t • p.val.2.val t x ∂μ) :
    R (j (simple f a)) = p.val.1 a * L := by
  ext x
  rw [hr,mul_apply_eq_comp,hl,
    ← (p.val.1 a).integral_comp_comm (compactInt μ hμ _ p.val.2.property f x)]
  simp [integrated,simple]

private lemma operators (U : Haar.Spec.Representation G H) (hμ : LeftHaar μ) :
    ∃ L : Cc G → H →L[ℂ] H, ∀ f x, L f x = ∫ t, f t • U.val t x ∂μ := by
  obtain ⟨L,h,_⟩ := construct μ hμ _ U.property
  refine ⟨fun f => L (Amenability.Spec.ccToLp μ hμ 1 f),?_⟩
  intro f x
  rw [h]
  apply integral_congr_ae
  have he : ⇑(Amenability.Spec.ccToLp μ hμ 1 f) =ᵐ[μ] ⇑f := by unfold Amenability.Spec.ccToLp; apply MemLp.coeFn_toLp
  filter_upwards [he] with t e
  rw [e]

private lemma multipliers :
    ∃ N : C₀(G, ℂ) →L[ℂ] E →L[ℂ] E, ∀ h x, ⇑(N h x) =ᵐ[μ] fun s => h s • x s := by
  have hb (h : C₀(G, ℂ)) (x : E) (s : G) : ‖h s • x s‖ ≤ ‖h‖ * ‖x s‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h.toBCF.norm_coe_le_norm s) (norm_nonneg _)
  have hm (h : C₀(G, ℂ)) (x : E) : MemLp (fun s => h s • x s) 2 μ :=
    (Lp.memLp x).of_le_mul (c := ‖h‖)
      (h.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall (hb h x))
  let J := fun h x => (hm h x).toLp _
  have he (h x) : ⇑(J h x) =ᵐ[μ] fun s => h s • x s := (hm h x).coeFn_toLp
  let L : C₀(G, ℂ) →ₗ[ℂ] E →ₗ[ℂ] E := {
    toFun h := {
      toFun := J h
      map_add' x y := by
        apply Lp.ext
        filter_upwards [he h (x+y),Lp.coeFn_add x y,Lp.coeFn_add (J h x) (J h y),
          he h x,he h y] with s a b c d e
        simp only [a,b,c,Pi.add_apply,d,e,smul_add]
      map_smul' c x := by
        apply Lp.ext
        filter_upwards [he h (c • x),Lp.coeFn_smul c x,Lp.coeFn_smul c (J h x),
          he h x] with s a b d e
        simp only [a,b,RingHom.id_apply,d,Pi.smul_apply,e,smul_comm c] }
    map_add' h k := by
      ext1 x
      change J (h+k) x = J h x + J k x
      apply Lp.ext
      filter_upwards [he (h+k) x,Lp.coeFn_add (J h x) (J k x),he h x,he k x] with s a b c d
      simp only [a,b,Pi.add_apply,c,d,ZeroAtInftyContinuousMap.add_apply,add_smul]
    map_smul' c h := by
      ext1 x
      change J (c • h) x = c • J h x
      apply Lp.ext
      filter_upwards [he (c • h) x,Lp.coeFn_smul c (J h x),he h x] with s a b d
      simp [a,b,d,mul_smul] }
  refine ⟨L.mkContinuous₂ 1 ?_,he⟩
  intro h x
  rw [one_mul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he h x] with s e
  change ‖J h x s‖ ≤ _
  rw [e]
  exact hb h x s

-- Pull back along evaluation at the inverse to cancel the Fourier conjugation.
private lemma positive (m : Measure X) (hm : LeftHaar m) :
    ∃ F : Cc X → C₀(G, ℂ), DenseRange F ∧
      ∀ g s, F g s = ∫ χ, g χ * (χ s : ℂ) ∂m := by
  obtain ⟨_,_,_,_,_,T,_,_,hd,_,ht,_⟩ := FourierLCA.coordinates.2.2.2 m hm
  obtain ⟨e,he⟩ := FourierLCA.coordinates.1 (G := G)
  let b := (Homeomorph.inv G).trans e.toHomeomorph
  let P := fun f : C₀(PontryaginDual X, ℂ) => f.comp b.toCocompactMap
  have hp : Continuous P := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    change ‖(P f - P g).toBCF‖ ≤ _
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      fun s => (f-g).toBCF.norm_coe_le_norm (b s)
  have hs : Function.Surjective P := by
    intro h
    refine ⟨h.comp b.symm.toCocompactMap,?_⟩
    ext s
    change h (b.symm (b s)) = _
    rw [b.symm_apply_apply]
  let i := Amenability.Spec.ccToLp m hm 1
  have hi (f : Cc X) : ⇑(i f) =ᵐ[m] ⇑f := by unfold i Amenability.Spec.ccToLp; apply MemLp.coeFn_toLp
  have di : DenseRange i := by
    apply (HaarIntegration.scalarDense m hm 1 (by simp)).mono
    rintro x ⟨f,hf⟩
    exact ⟨f,Lp.ext ((hi f).trans hf.symm)⟩
  refine ⟨fun g => P (T (i g)),hs.denseRange.comp (hd.comp di T.continuous) hp,?_⟩
  intro g s
  change T (i g) (e s⁻¹) = _
  rw [ht,he]
  apply integral_congr_ae
  filter_upwards [hi g] with χ h
  change i g χ * conj (χ s⁻¹ : ℂ) = _
  rw [h,map_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

private lemma testInner (m : Measure X) (hm : LeftHaar m)
    (U : Haar.Spec.Representation X E)
    (hu : ∀ χ x, ⇑(U.val χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (g : Cc X) (h : C₀(G, ℂ)) (hf : ∀ s, h s = ∫ χ, g χ * (χ s : ℂ) ∂m)
    (N : E →L[ℂ] E) (hn : ∀ x, ⇑(N x) =ᵐ[μ] fun s => h s • x s)
    (hμ : LeftHaar μ)
    (x y : E) (f k : Cc G) (a b : H)
    (hx : ⇑x =ᵐ[μ] fun s => f s • a) (hy : ⇑y =ᵐ[μ] fun s => k s • b) :
    ⟪y,N x⟫_ℂ = ⟪y,∫ χ, g χ • U.val χ x ∂m⟫_ℂ := by
  let D := fun z : X × G => (g z.1 * (z.1 z.2 : ℂ)) * ⟪k z.2 • b,f z.2 • a⟫_ℂ
  have hc : Continuous (fun z : X × G => z.1 z.2) := by
    change Continuous (fun z : (G →ₜ* Circle) × G => z.1 z.2)
    exact continuous_eval
  have cd : Continuous D := ((g.continuous.comp continuous_fst).mul hc.subtype_val).mul
    (((k.continuous.comp continuous_snd).smul continuous_const).inner
      ((f.continuous.comp continuous_snd).smul continuous_const))
  have sd : HasCompactSupport D := by
    apply HasCompactSupport.intro (g.hasCompactSupport.prod f.hasCompactSupport)
    rintro ⟨χ,s⟩ h
    by_cases hi : χ ∈ tsupport g
    · have hj : s ∉ tsupport f := fun j => h ⟨hi,j⟩
      simp [D,image_eq_zero_of_notMem_tsupport hj]
    · simp [D,image_eq_zero_of_notMem_tsupport hi]
  have hi := (innerSL ℂ y).integral_comp_comm (compactInt m hm _ U.property g x)
  simp only [innerSL_apply_apply] at hi
  rw [← hi,L2.inner_def]
  refine Eq.trans ?_ ((HaarIntegration.fubini m hm μ hμ D cd sd).2.2.2.2.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hn x,hx,hy] with s i j l
    simp only [i,j,l,inner_smul_right,hf,D,integral_mul_const]
  · apply integral_congr_ae
    filter_upwards with χ
    rw [inner_smul_right,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu χ x,hx,hy] with s i j l
    simp only [i,j,l,inner_smul_right,D,mul_assoc]

include hμ in
private lemma testAll (P : E → Prop) (hc : IsClosed {x | P x})
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (ht : ∀ (x : E) (f : Cc G) (a : H), (⇑x =ᵐ[μ] fun s => f s • a) → P x) :
    ∀ x, P x := by
  intro x
  refine closure_minimal ?_ hc (HaarIntegration.tensorDense μ hμ H x)
  intro y hy
  change P y
  change y ∈ Submodule.span ℂ {z : E | ∃ (g : Cc G) (ξ : H),
    z =ᵐ[μ] fun s => g s • ξ} at hy
  induction hy using Submodule.span_induction with
  | zero => exact hz
  | add x y _ _ i j => exact ha x y i j
  | smul c x _ i => exact hs c x i
  | mem x h => obtain ⟨f,a,i⟩ := h; exact ht x f a i

include hμ in
private lemma fourierOp (m : Measure X) (hm : LeftHaar m)
    (U : Haar.Spec.Representation X E)
    (hu : ∀ χ x, ⇑(U.val χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (g : Cc X) (h : C₀(G, ℂ)) (hf : ∀ s, h s = ∫ χ, g χ * (χ s : ℂ) ∂m)
    (N : E →L[ℂ] E) (hn : ∀ x, ⇑(N x) =ᵐ[μ] fun s => h s • x s) :
    ∀ x, N x = ∫ χ, g χ • U.val χ x ∂m := by
  obtain ⟨L,hl⟩ := operators m U hm
  suffices ∀ x, N x = L g x from fun x => (this x).trans (hl g x)
  refine testAll μ hμ (fun x => N x = L g x) (isClosed_eq N.continuous (L g).continuous)
    (by simp) (by intro x y i j; simp [i,j]) (by intro c x i; simp [i]) ?_
  intro x f a hx
  apply ext_inner_left ℂ
  refine testAll μ hμ (fun y => ⟪y,N x⟫_ℂ = ⟪y,L g x⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (by simp) (by intro y z i j; simp [inner_add_left,i,j])
    (by intro c y i; simp [inner_smul_left,i]) ?_
  intro y k b hy
  rw [hl]
  exact testInner μ m hm U hu g h hf N hn hμ x y f k a b hx hy

section Amplify
variable {Y : Type*} [TopologicalSpace Y] [CommGroup Y] [IsTopologicalGroup Y]
    [T2Space Y] [LocallyCompactSpace Y] (ν : Measure Y) (hν : LeftHaar ν)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

include hν in
private lemma ampExt (S : H →L[ℂ] H) (T : Lp H 2 ν →L[ℂ] Lp H 2 ν)
    (ht : ∀ (g : Lp ℂ 2 ν) (a : H), T (tensor ν g a) = tensor ν g (S a)) :
    ∀ x, T x = S.compLpL 2 ν x := by
  intro x
  refine closure_minimal ?_ (isClosed_eq T.continuous (S.compLpL 2 ν).continuous)
    (tensors ν hν H x)
  intro y hy
  change y ∈ Submodule.span ℂ (Set.range fun z : Lp ℂ 2 ν × H => tensor ν z.1 z.2) at hy
  change T y = S.compLpL 2 ν y
  induction hy using Submodule.span_induction with
  | mem y h => obtain ⟨⟨g,a⟩,rfl⟩ := h; exact (ht g a).trans (ampTensor ν S g a).symm
  | zero => simp
  | add _ _ _ _ i j => simp [i,j]
  | smul _ _ _ i => simp [i]

-- Check the integral on pure tensors, then use density in both variables.
include hν hj in
private lemma transport (p : CovariantPair α H)
    (R : Star.Spec.Representation B H)
    (hr : ∀ f x, R (j f) x = integrated μ hμ p f x)
    (V : K ≃ₗᵢ[ℂ] Lp H 2 ν)
    (T : B → K →L[ℂ] K) (ht : Continuous T)
    (he : ∀ f x, V (T (j f) x) = ∫ t, (p.val.1 (f t)).compLpL 2 ν
      (cl(p.val.2.val t).compLpL 2 ν (V x)) ∂μ) :
    ∀ b x, V (T b x) = (R b).compLpL 2 ν (V x) := by
  intro b x
  have hc : Continuous (fun b => (R b).compLpL 2 ν (V x)) :=
    (((ContinuousLinearMap.id ℂ (H →L[ℂ] H)).compLpL₂ 2 ν).continuous.comp
      (map_continuous R)).clm_apply continuous_const
  refine closure_minimal (s := Set.range j) ?_
    (isClosed_eq (V.continuous.comp (ht.clm_apply (continuous_const (y := x)))) hc) (hj.2.1 b)
  rintro _ ⟨f,rfl⟩
  let D := cl(V).comp ((T (j f)).comp cl(V.symm))
  have hd : ∀ y, D y = (R (j f)).compLpL 2 ν y := by
    apply ampExt ν hν
    intro g a
    change V (T (j f) (V.symm (tensor ν g a))) = _
    rw [he,V.apply_symm_apply,hr,integrated,
      ← (tensor ν g).integral_comp_comm (Covariance.integrable μ hμ p f a)]
    apply integral_congr_ae
    filter_upwards with t
    rw [ampTensor,ampTensor]
    rfl
  change V (T (j f) x) = _
  rw [← hd]
  change _ = V (T (j f) (V.symm (V x)))
  rw [V.symm_apply_apply]

include hν in
private lemma ampInt (p : CovariantPair α H) (f : CompactlySupportedContinuousMap G A)
    (S : H →L[ℂ] H) (hs : ∀ a, S a = integrated μ hμ p f a) :
    ∀ x, S.compLpL 2 ν x = ∫ t, (p.val.1 (f t)).compLpL 2 ν
      (cl(p.val.2.val t).compLpL 2 ν x) ∂μ := by
  let D := fun t => (p.val.1 (f t)).compLpL 2 ν
  let U := fun t => cl(p.val.2.val t).compLpL 2 ν
  have hd : Continuous D := ((ContinuousLinearMap.id ℂ (H →L[ℂ] H)).compLpL₂ 2 ν).continuous.comp
    ((map_continuous p.val.1).comp f.continuous)
  have hu : Continuous (fun z : Lp H 2 ν × G => U z.2 z.1) := by
    refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
      (tensors ν hν H) ?_ ?_
    · intro x hx
      change Continuous (fun t => U t x)
      change x ∈ Submodule.span ℂ (Set.range fun z : Lp ℂ 2 ν × H => tensor ν z.1 z.2) at hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨⟨g,a⟩,rfl⟩ := h
        simp only [U,ampTensor]
        exact (tensor ν g).continuous.comp (p.val.2.property a)
      | zero => simp only [map_zero]; exact continuous_const
      | add _ _ _ _ i j => simp only [map_add]; exact i.add j
      | smul c _ _ i => simp only [map_smul]; exact i.const_smul c
    · intro t
      apply ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := U t)
      exact (ContinuousLinearMap.norm_compLpL_le _).trans
        (LinearIsometry.norm_toContinuousLinearMap_le _)
  have hi (x) : Integrable (fun t => D t (U t x)) μ := by
    apply (HaarIntegration.vectorIntegral.{v,_,0} μ hμ _
      (hd.clm_apply (hu.comp (continuous_const.prodMk continuous_id))) ?_).1
    apply HasCompactSupport.intro f.hasCompactSupport
    intro t h
    simp [D,image_eq_zero_of_notMem_tsupport h]
    exact Lp.ext (((0 : H →L[ℂ] H).coeFn_compLpL (U t x)).trans (Lp.coeFn_zero _ _ _).symm)
  intro x
  refine closure_minimal ?_ (isClosed_eq (g := fun y => ∫ t, D t (U t y) ∂μ) (S.compLpL 2 ν).continuous ?_) (tensors ν hν H x)
  · intro y hy
    change y ∈ Submodule.span ℂ (Set.range fun z : Lp ℂ 2 ν × H => tensor ν z.1 z.2) at hy
    change S.compLpL 2 ν y = ∫ t, D t (U t y) ∂μ
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨⟨g,a⟩,rfl⟩ := h
      rw [ampTensor,hs,integrated,← (tensor ν g).integral_comp_comm
        (Covariance.integrable μ hμ p f a)]
      simp only [D,U,ampTensor]
      rfl
    | zero => simp
    | add x y _ _ i j => simp only [map_add,integral_add (hi x) (hi y),i,j]
    | smul c x _ i => simp only [map_smul,integral_smul,i]
  · let : IsFiniteMeasureOnCompacts μ := ⟨fun {K} => hμ.2.1.1 K⟩
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (f := fun x t => D t (U t x))
      f.hasCompactSupport ((hd.comp continuous_snd).clm_apply hu).continuousOn
    intro x t _ h
    simp [D,image_eq_zero_of_notMem_tsupport h]
    exact Lp.ext (((0 : H →L[ℂ] H).coeFn_compLpL (U t x)).trans (Lp.coeFn_zero _ _ _).symm)

end Amplify

variable {D : Type d} [NonUnitalCStarAlgebra D] {β : System B (PontryaginDual G)}
    (m : Measure (PontryaginDual G)) (hm : LeftHaar m)
    (k : CompactlySupportedContinuousMap (PontryaginDual G) B →ₗ[ℂ] D) (hk : IsFull β m hm k)

include hj hk in
private lemma spanEq (q : CovariantPair α E) (r : CovariantPair β E)
    (S : Star.Spec.Representation D E)
    (hr : ∀ f x, r.val.1 (j f) x = integrated μ hμ q f x)
    (hs : ∀ g x, S (k g) x = integrated m hm r g x) (hi : Isometry S)
    (L : Cc G → E →L[ℂ] E) (hl : ∀ f x, L f x = ∫ t, f t • q.val.2.val t x ∂μ)
    (N : C₀(G, ℂ) →L[ℂ] E →L[ℂ] E) (F : Cc X → C₀(G, ℂ)) (hd : DenseRange F)
    (hn : ∀ g x, N (F g) x = ∫ χ, g χ • r.val.2.val χ x ∂m) :
    Set.range S = (Submodule.span ℂ {T : E →L[ℂ] E |
      ∃ (a : A) (f : Cc G) (h : C₀(G, ℂ)), T = q.val.1 a * L f * N h}).topologicalClosure := by
  let Z := {T : E →L[ℂ] E | ∃ (a : A) (f : Cc G) (h : C₀(G, ℂ)),
    T = q.val.1 a * L f * N h}
  let P := (Submodule.span ℂ Z).topologicalClosure
  have h1 (a f) := factor μ hμ j q r.val.1 hr a f (L f) (hl f)
  have h2 (b g) := factor m hm k r S hs b g (N (F g)) (hn g)
  apply Set.Subset.antisymm
  · rintro _ ⟨d,rfl⟩
    refine generate m hm k hk S (ContinuousLinearMap.id ℂ _) P
      (Submodule.isClosed_topologicalClosure _) ?_ d
    intro b g
    change S (k (simple g b)) ∈ P
    rw [h2]
    refine generate μ hμ j hj r.val.1 ((ContinuousLinearMap.mul ℂ _).flip (N (F g)))
      P (Submodule.isClosed_topologicalClosure _) ?_ b
    intro a f
    change r.val.1 (j (simple f a)) * N (F g) ∈ P
    rw [h1]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      (show q.val.1 a * L f * N (F g) ∈ Z from ⟨a,f,F g,rfl⟩))
  · have hc : IsClosed (Set.range S) := hi.isClosedEmbedding.isClosed_range
    refine closure_minimal (s := (Submodule.span ℂ Z : Set (E →L[ℂ] E))) ?_ hc
    let SL : D →ₗ[ℂ] E →L[ℂ] E := { toFun := S, map_add' := map_add S, map_smul' := map_smul S }
    change Submodule.span ℂ Z ≤ LinearMap.range SL
    apply Submodule.span_le.mpr
    rintro _ ⟨a,f,h,rfl⟩
    refine closure_minimal (s := Set.range F) ?_
      (hc.preimage (continuous_const.mul N.continuous :
        Continuous (fun h => q.val.1 a * L f * N h))) (hd h)
    rintro _ ⟨g,rfl⟩
    exact ⟨k (simple g (j (simple f a))),by rw [h2,h1]; rfl⟩

include hμ in
private lemma pair (R : Star.Spec.Representation B E) (hn : Star.Spec.Nondegenerate B E R)
    (M : X → E ≃ₗᵢ[ℂ] E)
    (he : ∀ χ x, ⇑(M χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (hc : ∀ χ b x, M χ (R (β.val χ⁻¹ b) x) = R b (M χ x)) :
    ∃ r : CovariantPair β E, r.val.1 = R ∧ ∀ χ, r.val.2.val χ = M χ := by
  let U : UnitaryRep X E := {
    toFun := M
    map_one' := by
      ext1 x
      apply Lp.ext
      refine (he 1 x).trans ?_
      filter_upwards with s
      change ((1 : Circle) : ℂ) • x s = x s
      rw [Circle.coe_one,one_smul]
    map_mul' χ ψ := by
      ext1 x
      change M (χ*ψ) x = M χ (M ψ x)
      apply Lp.ext
      filter_upwards [he (χ*ψ) x,he χ (M ψ x),he ψ x] with s i l o
      rw [i,l,o,← mul_smul,← Circle.coe_mul]
      rfl }
  refine ⟨⟨(R,⟨U,modulation μ hμ M he⟩),hn,?_⟩,rfl,fun _ => rfl⟩
  intro χ b x
  have h := hc χ (β.val χ b) ((M χ).symm x)
  rw [← StarAlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,
    LinearIsometryEquiv.apply_symm_apply] at h
  exact h

private lemma move {I J : Type*} [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    [CompleteSpace I] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (V : I ≃ₗᵢ[ℂ] J) (f : G → I) :
    V (∫ t, f t ∂μ) = ∫ t, V (f t) ∂μ :=
  (V.toLinearIsometry.integral_comp_comm f).symm

-- Intertwine with the faithful iterated regular representation. Equality of
-- operators implies equality of their amplifications, so injectivity descends.
include hj hk in
private lemma faithful [μ.IsHaarMeasure] [μ.Regular] (hc : isCompatibleDualHaarValue μ m)
    (p : CovariantPair α H) (q : CovariantPair α E) (r : CovariantPair β E)
    (ha : ∀ a x, ⇑(q.val.1 a x) =ᵐ[μ] fun s => p.val.1 (α.val s⁻¹ a) (x s))
    (hu : ∀ t x, ⇑(q.val.2.val t x) =ᵐ[μ] fun s => x (t⁻¹*s))
    (he : ∀ χ x, ⇑(r.val.2.val χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (hi : Isometry r.val.1)
    (hr : ∀ f x, r.val.1 (j f) x = integrated μ hμ q f x)
    (S : Star.Spec.Representation D E)
    (hs : ∀ g x, S (k g) x = integrated m hm r g x) : Isometry S := by
  obtain ⟨_,_,stage⟩ := DoubleRegular.realize.{z,v,max v w,d} β m hm k hk
  obtain ⟨T,s,_,_,ht,htj,hsa,hsu,_⟩ := stage r.val.1 r.property.1 hi.injective
  obtain ⟨Q,_,F,C,W,hQ,_,_,_,_,_,hA,hU,hM⟩ :=
    DoubleRegular.changes α μ hμ m hm hc p q r.val.2.val ha hu he
  let V := (F.trans C).trans W
  have hb : ∀ b x, V ((r.val.1 b).compLpL 2 m x) =
      (r.val.1 b).compLpL 2 μ (V x) := by
    refine transport μ hμ j hj μ hμ q r.val.1 hr V (fun b => (r.val.1 b).compLpL 2 m)
      (((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).compLpL₂ 2 m).continuous.comp
        (map_continuous r.val.1)) ?_
    intro f x
    rw [ampInt μ hμ m hm q f _ (hr f)]
    refine (move μ V _).trans ?_
    apply integral_congr_ae
    filter_upwards with t
    exact (hA _ _).trans (congrArg ((q.val.1 (f t)).compLpL 2 μ) (hU t x))
  have hcov (χ : X) (b : B) (x : E) :
      r.val.2.val χ (r.val.1 (β.val χ⁻¹ b) x) = r.val.1 b (r.val.2.val χ x) := by
    have h := r.property.2 χ (β.val χ⁻¹ b) (r.val.2.val χ x)
    rw [LinearIsometryEquiv.symm_apply_apply,← StarAlgEquiv.mul_apply,← map_mul,
      mul_inv_cancel,map_one] at h
    exact h
  have hQb := (DoubleRegular.untwist m β r.val.1 s r.val.2.val Q hsa hcov hQ).1
  let Z := Q.trans V
  have hz : ∀ d x, Z (T d x) = (S d).compLpL 2 μ (Z x) := by
    refine transport m hm k hk μ hμ r S hs Z T ht.continuous ?_
    intro f x
    rw [htj,integrated,move]
    apply integral_congr_ae
    filter_upwards with χ
    change V (Q (s.val.1 (f χ) (s.val.2.val χ x))) = _
    rw [hQb,hb]
    exact congrArg ((r.val.1 (f χ)).compLpL 2 μ) (hM χ x _ (hsu χ x))
  apply C02.Homomorphisms.quotientAndControl.2.2.1 _ _ S
  intro a b h
  apply ht.injective
  ext1 x
  apply Z.injective
  rw [hz,hz,h]

theorem identify : Spec.identify.{u,v,w,z,d} := by
  intro A _ G _ _ _ _ _ α μ hμ _ _ m hm hc B _ j hj β hβ D _ k hk H _ _ _ p hp
  obtain ⟨γ,hγ,stage⟩ := DoubleRegular.realize.{u,v,w,z} α μ hμ j hj
  have eq : γ = β := by
    apply Subtype.ext
    ext χ b
    refine closure_minimal (s := Set.range j) ?_
      (isClosed_eq (map_continuous (γ.val χ)) (map_continuous (β.val χ))) (hj.2.1 b)
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,i⟩ := hγ χ f
    obtain ⟨l,hl,o⟩ := hβ χ f
    have e : g = l := by ext t; rw [hg,hl]
    exact i.trans ((congrArg j e).trans o.symm)
  subst γ
  obtain ⟨R,q,M,hn,hi,hr,ha,hu,he,hcov⟩ := stage p.val.1 p.property.1 hp
  obtain ⟨r,er,eu⟩ := pair μ hμ R hn M he hcov
  have h1 : ∀ f x, r.val.1 (j f) x = integrated μ hμ q f x := by rw [er]; exact hr
  have h2 : ∀ χ x, ⇑(r.val.2.val χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s := by
    intro χ x
    rw [eu]
    exact he χ x
  obtain ⟨S,⟨_,hs,_⟩,_⟩ := FullNorm.extension m hm k hk r
  have hS := faithful μ hμ j hj m hm k hk hc p q r ha hu h2 (er.symm ▸ hi) h1 S hs
  obtain ⟨L,hl⟩ := operators μ q.val.2 hμ
  obtain ⟨N,hN⟩ := multipliers (H := H) μ
  obtain ⟨F,hd,hf⟩ := positive m hm
  have hF (g : Cc (PontryaginDual G)) :=
    fourierOp μ hμ m hm r.val.2 h2 g (F g) (hf g) (N (F g)) (hN (F g))
  exact ⟨q,r,S,L,N,ha,hu,h1,h2,hs,hS,hl,hN,fun g => ⟨F g,hf g,hF g⟩,
    spanEq μ hμ j hj m hm k hk q r S h1 hs hS L hl N F hd hF⟩

end IndexGeometry.AN10.TakaiSpan
