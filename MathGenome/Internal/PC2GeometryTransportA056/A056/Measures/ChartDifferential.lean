import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ChartDifferential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzExtension
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Metric Set Function
open scoped Pointwise Topology NNReal ENNReal InnerProductSpace
namespace A056.ChartDifferential
variable {m n q : ℕ}
open MeasureTheory.Measure

theorem densityDirections : ChartDifferentialSpec.densityDirections := by
  intro m A a h
  have he : tangentConeAt ℝ A a = univ := by
    rw [tangentConeAt_eq_biInter_closure]
    apply eq_univ_of_forall
    intro v
    simp only [mem_iInter]
    intro U hU
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have h₁ := eventually_nonempty_inter_smul_of_density_one volume A a h
      (ball v ε) measurableSet_ball (measure_ball_pos volume v hε).ne'
    have h₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {(0 : E m)} + r • ball v ε ⊆ U :=
      nhdsWithin_le_nhds (eventually_singleton_add_smul_subset isBounded_ball
        (show U ∈ 𝓝 (0 : E m) from hU))
    obtain ⟨r, ⟨y, hy, hy'⟩, hr, hp⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
    rcases hy' with ⟨_, rfl, _, ⟨z,hz,rfl⟩,rfl⟩
    refine ⟨z, ⟨r⁻¹, mem_univ _, r • z, ⟨?_, hy⟩, inv_smul_smul₀
      (show 0 < r from hp).ne' z⟩, by rw [dist_comm]; exact hz⟩
    apply hr
    exact ⟨0,rfl,_,⟨z,hz,rfl⟩,zero_add _⟩
  refine ⟨he, ?_⟩
  intro q p B C hb hc
  exact ContinuousLinearMap.ext fun v => hb.unique_on hc (by rw [he]; trivial)

lemma ae_cone (A : Set (E m)) :
    ∀ᵐ a ∂volume, a ∈ A → tangentConeAt ℝ A a = univ := by
  filter_upwards [ae_imp_of_ae_restrict (Besicovitch.ae_tendsto_measure_inter_div volume A)]
    with a ha h using (densityDirections (ha h)).1

lemma lower {A : Set (E m)} {a : E m} {p : E m → E n} {B : E m →L[ℝ] E n}
    {L : ℝ≥0} (ha : a ∈ A) (ht : tangentConeAt ℝ A a = univ)
    (hl : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ L * dist (p x) (p y))
    (hb : HasFDerivWithinAt p B A a) : Injective B := by
  have bound (v : E m) : ‖v‖ ≤ L * ‖B v‖ := by
    obtain ⟨ι,l,hl',c,d,hd,hs,hcd⟩ := exists_fun_of_mem_tangentConeAt
      (show v ∈ tangentConeAt ℝ A a by rw [ht]; trivial)
    apply le_of_tendsto_of_tendsto hcd.norm ((hb.lim hd hs hcd).norm.const_mul (L : ℝ))
    filter_upwards [hs] with i hi
    have hh := hl _ hi a ha
    rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm] at hh
    simp only [norm_smul]
    rw [mul_left_comm (L : ℝ)]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  intro x y h
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa [map_sub,h] using bound (x-y)

theorem transition : ChartDifferentialSpec.transition := by
  intro m A a p B L ha ht hl hb
  exact ⟨lower ha ht hl hb, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp
    (lower ha ht hl hb)⟩

lemma ae_comp {U : Set (E n)} {f : E n → E q} (hu : IsOpen U)
    (hf : LocallyLipschitzOn U f) {p : E m → E n} {L : ℝ≥0} (hp : LipschitzWith L p) :
    ∀ᵐ a ∂volume, p a ∈ U → DifferentiableAt ℝ (f ∘ p) a := by
  apply ae_imp_of_ae_restrict (s := p ⁻¹' U)
  apply (rademacherPart (hu.preimage hp.continuous) ?_).1
  intro a ha
  obtain ⟨K,t,ht,hk⟩ := hf ha
  rw [hu.nhdsWithin_eq ha] at ht
  exact ⟨K*L,p ⁻¹' t,mem_nhdsWithin_of_mem_nhds (hp.continuous.continuousAt ht),
    hk.comp hp.lipschitzOnWith (fun _ h => h)⟩

open FlatProof
open private A056.FlatProof.normals A056.FlatProof.normal_proj from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP

/-- Recover the second component of the upstream normal equations measurably. -/
lemma inverseField (m n : ℕ) :
    ∃ R : (E m →L[ℝ] E n) → E n →L[ℝ] E m, Measurable R ∧
      ∀ B : E m →L[ℝ] E n, Injective B → B.comp (R B) = B.range.starProjection := by
  have hc : IsClosed {p : (E m →L[ℝ] E n) × (E n →L[ℝ] E m) |
      ∀ y z, ⟪y - p.1 (p.2 y), p.1 z⟫_ℝ = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const
  have hm : MeasurableSet (A056.FlatProof.normals m n) :=
    (ContinuousLinearMap.isOpen_injective.measurableSet.preimage measurable_fst).inter hc.measurableSet
  have := hm.standardBorel
  let π : A056.FlatProof.normals m n → (E m →L[ℝ] E n) := fun p => p.val.1
  have hi : Injective π := by
    rintro ⟨⟨B,R⟩,h⟩ ⟨⟨B',R'⟩,h'⟩ (he : B = B')
    subst B'
    have eq : B.comp R = B.comp R' :=
      (A056.FlatProof.normal_proj ⟨(B,R),h⟩).trans (A056.FlatProof.normal_proj ⟨(B,R'),h'⟩).symm
    have : R = R' := ContinuousLinearMap.ext fun y => h.1 (DFunLike.congr_fun eq y)
    subst R'
    rfl
  have emb := (show Measurable π from measurable_fst.comp measurable_subtype_coe).measurableEmbedding hi
  obtain ⟨R,hR,he⟩ := emb.exists_measurable_extend
    (show Measurable (fun p : A056.FlatProof.normals m n => p.val.2) from
      measurable_snd.comp measurable_subtype_coe) (fun _ => inferInstance)
  refine ⟨R,hR,fun B hb => ?_⟩
  let e := LinearEquiv.ofInjective B.toLinearMap hb
  let r := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B.range.orthogonalProjectionOnto
  have h : ∀ y, B (r y) = B.range.starProjection y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply (B.range.orthogonalProjectionOnto y))
  have hr : (B,r) ∈ A056.FlatProof.normals m n := by
    refine ⟨hb, fun y z => ?_⟩
    change ⟪y - B (r y), B z⟫_ℝ = 0
    rw [h]
    exact Submodule.starProjection_inner_eq_zero _ _ ⟨z,rfl⟩
  rw [show R B = r from congrFun he ⟨(B,r),hr⟩]
  exact ContinuousLinearMap.ext h

lemma invLip {A : Set (E m)} {p : E m → E n} {M : ℝ≥0}
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y)) :
    LeftInvOn (invFunOn p A) p A ∧ LipschitzOnWith M (invFunOn p A) (p '' A) := by
  have hi : InjOn p A := by
    intro x hx y hy h
    exact dist_le_zero.mp (by simpa [h] using hb x hx y hy)
  refine ⟨hi.leftInvOn_invFunOn, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hy]
  exact hb x hx y hy

lemma pull {A : Set (E m)} {p : E m → E n} {M : ℝ≥0}
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y))
    {P : E n → Prop} (h : ∀ᵐ x ∂H m, P x) :
    ∀ᵐ a ∂volume, a ∈ A → P (p a) := by
  obtain ⟨hi,hl⟩ := invLip hb
  have hh := H_image_le_lipschitz (hl.mono (inter_subset_right (s := {x | ¬P x})))
    (Nat.cast_nonneg m)
  rw [H_eq_euclideanVolume, measure_mono_null inter_subset_left (ae_iff.mp h), mul_zero] at hh
  apply ae_iff.mpr
  apply measure_mono_null _ (le_zero_iff.mp hh)
  intro a ha
  change ¬ (a ∈ A → P (p a)) at ha
  push Not at ha
  exact ⟨p a,⟨ha.2,mem_image_of_mem _ ha.1⟩,hi ha.1⟩

variable {S U : Set (E n)} {f : E n → E q} {T : E n → G n m}

/-- Transfer the chart blow-up to the full restriction before comparing planes. -/
lemma range_chart (hm : 1 ≤ m) (hn : m ≤ n) (hs : NullMeasurableSet S (H m))
    [IsLocallyFiniteMeasure ((H m).restrict S)]
    (ht : ∀ᵐ x ∂(H m).restrict S, Good ((H m).restrict S) x (T x))
    {K : Set (E m)} {p : E m → E n} {L M : ℝ≥0}
    (hk : IsCompact K) (hp : LipschitzWith L p)
    (hd : ∀ a ∈ K, DifferentiableAt ℝ p a ∧ Injective (fderiv ℝ p a))
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ M * dist (p x) (p y))
    {g : E n → E m} (hg : LeftInvOn g p K) :
    ∀ᵐ x ∂(H m).restrict S, x ∈ p '' K →
      planeSubspace (T x) = (fderiv ℝ p (g x)).range := by
  obtain ⟨F,_,he⟩ := planes hn
  let V := fun x => F (fderiv ℝ p (g x))
  have hK := (hk.image hp.continuous).measurableSet
  have hv : ∀ᵐ x ∂(H m).restrict S, x ∈ p '' K → Good ((H m).restrict S) x (V x) := by
    apply transfer hm hn hK
    let A := K ∩ p ⁻¹' S
    have eq : p '' A = p '' K ∩ S := image_inter_preimage _ _ _
    rw [Measure.restrict_restrict hK, ← eq]
    have : IsLocallyFiniteMeasure ((H m).restrict (p '' A)) := by
      rw [eq, ← Measure.restrict_restrict hK]
      infer_instance
    have ha : NullMeasurableSet (p '' A) (H m) := eq.symm ▸ hK.nullMeasurableSet.inter hs
    filter_upwards [(chartBlowup hm hn hk hp hd hb (show A ⊆ K from inter_subset_left) ha
      (show Continuous (fun _ : E n => (1 : ℝ)) from continuous_const).locallyIntegrable).2]
      with x hx
    obtain ⟨a,ha',rfl,h⟩ := hx
    intro φ hφ hc
    dsimp [V]
    rw [hg ha'.1,he _ (hd a ha'.1).2]
    have t := h φ hφ hc
    simp only [mul_one,one_mul] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr using (test_eq _ _ m hφ hr).symm
  filter_upwards [ht,hv] with x hx hy h
  have e := (consequences hm hn hx).2.2 (V x)
    (fun a ha _ => (consequences hm hn (hy h)).2.1 a ha)
  rw [← e]
  obtain ⟨a,ha,rfl⟩ := h
  dsimp [V]
  rw [hg ha,he _ (hd a ha).2]
def Fits (f : E n → E q) (T : E n → G n m) (p : E m → E n) (g : E n → E m)
    (x : E n) (D : E n →L[ℝ] E q) : Prop :=
  p (g x) = x ∧ DifferentiableAt ℝ p (g x) ∧ DifferentiableAt ℝ (f ∘ p) (g x) ∧
  planeSubspace (T x) = (fderiv ℝ p (g x)).range ∧
  D.comp (fderiv ℝ p (g x)) = fderiv ℝ (f ∘ p) (g x) ∧ D.comp (T x).val = D

lemma ambient {p : E m → E n} {g : E n → E m} {x : E n} {D : E n →L[ℝ] E q}
    (h : Fits f T p g x D) (hf : DifferentiableAt ℝ f x) :
    D = (fderiv ℝ f x).comp (T x).val := by
  have hh : DifferentiableAt ℝ f (p (g x)) := h.1.symm ▸ hf
  have he := (hh.hasFDerivAt.comp (g x) h.2.1.hasFDerivAt).fderiv
  rw [h.1] at he
  have eq := h.2.2.2.2.1.trans he
  ext1 y
  have hy : (T x).val y ∈ (fderiv ℝ p (g x)).range := by
    rw [← h.2.2.2.1]
    exact ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := hy
  calc
    D y = D ((T x).val y) := (DFunLike.congr_fun h.2.2.2.2.2 y).symm
    _ = fderiv ℝ f x ((T x).val y) := by rw [← hz]; exact DFunLike.congr_fun eq z
    _ = _ := rfl

lemma push {p : E m → E n} {L : ℝ≥0} (hp : LipschitzWith L p)
    {P : E m → Prop} (h : ∀ᵐ a ∂volume, P a) :
    ∀ᵐ x ∂H m, ∀ a, p a = x → P a := by
  have hh := H_image_le_lipschitz (hp.lipschitzOnWith (s := {a | ¬ P a})) (Nat.cast_nonneg m)
  rw [H_eq_euclideanVolume,show euclideanVolume m {a | ¬ P a} = 0 from ae_iff.mp h,mul_zero] at hh
  apply ae_iff.mpr
  apply measure_mono_null _ (le_zero_iff.mp hh)
  intro x hx
  change ¬ ∀ a, p a = x → P a at hx
  push Not at hx
  obtain ⟨a,he,hne⟩ := hx
  exact ⟨a,hne,he⟩
lemma localField (hm : 1 ≤ m) (hn : m ≤ n) (hs : NullMeasurableSet S (H m))
    [IsLocallyFiniteMeasure ((H m).restrict S)]
    (ht : ∀ᵐ x ∂(H m).restrict S, Good ((H m).restrict S) x (T x))
    (hu : IsOpen U) (hsu : S ⊆ U) (hf : LocallyLipschitzOn U f)
    {K : Set (E m)} {p : E m → E n} {L M : ℝ≥0}
    (hk : IsCompact K) (hp : LipschitzWith L p)
    (hd : ∀ a ∈ K, DifferentiableAt ℝ p a ∧ Injective (fderiv ℝ p a))
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ M * dist (p x) (p y)) :
    ∃ (g : E n → E m) (N : ℝ≥0) (D : E n → E n →L[ℝ] E q),
      LipschitzWith N g ∧ Measurable D ∧
      ∀ᵐ x ∂H m, x ∈ S → x ∈ p '' K → Fits f T p g x (D x) := by
  obtain ⟨hi,hl⟩ := invLip hb
  obtain ⟨g,hg,he,_⟩ := LipschitzExtension.extendVector hl
  have hgi : LeftInvOn g p K := fun a ha => (he (mem_image_of_mem _ ha)).trans (hi ha)
  obtain ⟨R,hR,hr⟩ := inverseField m n
  let D := fun x => (fderiv ℝ (f ∘ p) (g x)).comp (R (fderiv ℝ p (g x)))
  refine ⟨g,_,D,hg,?_,?_⟩
  · have hc : Continuous (fun z : (E m →L[ℝ] E q) × (E n →L[ℝ] E m) =>
        z.1.comp z.2) := by fun_prop
    exact hc.measurable.comp (((measurable_fderiv ℝ (f ∘ p)).comp hg.continuous.measurable).prodMk
      (hR.comp ((measurable_fderiv ℝ p).comp hg.continuous.measurable)))
  filter_upwards [ae_imp_of_ae_restrict (range_chart hm hn hs ht hk hp hd hb hgi),
    push hp (ae_comp hu hf hp)] with x hx hy hxs h
  have heq := hx hxs h
  obtain ⟨a,ha,rfl⟩ := h
  rw [hgi ha] at heq
  unfold D Fits
  simp only [hgi ha]
  refine ⟨trivial,(hd a ha).1,hy a rfl (hsu hxs),heq,?_,?_⟩
  · ext1 v
    apply congrArg (fderiv ℝ (f ∘ p) a)
    apply (hd a ha).2
    change ((fderiv ℝ p a).comp (R (fderiv ℝ p a))) (fderiv ℝ p a v) = _
    rw [hr _ (hd a ha).2]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨v,rfl⟩
  · rw [plane_projection,heq,← hr _ (hd a ha).2]
    ext1 v
    apply congrArg (fderiv ℝ (f ∘ p) a)
    apply (hd a ha).2
    let B := fderiv ℝ p a
    change (B.comp (R B)) (B (R B v)) = B (R B v)
    rw [hr _ (hd a ha).2]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨_,rfl⟩

lemma within_comp {p : E m → E n} {A : Set (E m)} {L : ℝ≥0}
    (hp : LipschitzOnWith L p A) (hu : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hpu : MapsTo p A U) :
    ∀ᵐ a ∂volume, a ∈ A →
      DifferentiableWithinAt ℝ p A a ∧ DifferentiableWithinAt ℝ (f ∘ p) A a := by
  obtain ⟨r,hr,he,_⟩ := LipschitzExtension.extendVector hp
  filter_upwards [hr.ae_differentiableAt,ae_comp hu hf hr] with a ha hb h
  have hu' : r a ∈ U := by rw [he h]; exact hpu h
  have eq : EqOn (f ∘ p) (f ∘ r) A := fun _ hx => congrArg f (he hx).symm
  exact ⟨(ha.hasFDerivAt.hasFDerivWithinAt.congr he.symm (he h).symm).differentiableWithinAt,
    ((hb hu').hasFDerivAt.hasFDerivWithinAt.congr eq (eq h)).differentiableWithinAt⟩
/-- On the overlap W, the transition derivative J factors both derivatives.
Injectivity of the new chart derivative forces J to be invertible. -/
lemma compare {p r : E m → E n} {A : Set (E m)} {L M N : ℝ≥0}
    (hp : LipschitzOnWith L p A)
    (hb : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y))
    {g : E n → E m} (hg : LipschitzWith N g) (D : E n → E n →L[ℝ] E q) :
    ∀ᵐ a ∂volume, a ∈ A → Fits f T r g (p a) (D (p a)) →
      ∀ (B : E m →L[ℝ] E n) (C : E m →L[ℝ] E q),
        HasFDerivWithinAt p B A a → HasFDerivWithinAt (f ∘ p) C A a →
        Injective B ∧ B.range = planeSubspace (T (p a)) ∧ (D (p a)).comp B = C := by
  let W := {a ∈ A | Fits f T r g (p a) (D (p a))}
  have hw : W ⊆ A := fun _ h => h.1
  obtain ⟨u,hu,he,_⟩ := LipschitzExtension.extendVector
    ((hg.lipschitzOnWith (s := univ)).comp hp (mapsTo_univ _ _))
  filter_upwards [hu.ae_differentiableAt,ae_cone W,ae_cone A] with a ha hW hA h hfit B C hB hC
  have hi := lower h (hA h) hb hB
  have haW : a ∈ W := ⟨h,hfit⟩
  have ht := hW haW
  let J := fderiv ℝ u a
  have hj : HasFDerivWithinAt (g ∘ p) J W a :=
    (ha.hasFDerivAt.hasFDerivWithinAt.congr he.symm (he h).symm).mono hw
  have eq : EqOn p (r ∘ (g ∘ p)) W := fun _ hx => hx.2.1.symm
  have eq' : EqOn (f ∘ p) ((f ∘ r) ∘ (g ∘ p)) W := fun _ hx => congrArg f (eq hx)
  have eb : B = (fderiv ℝ r (g (p a))).comp J := by
    have H := (hfit.2.1.hasFDerivAt.comp_hasFDerivWithinAt a hj).congr eq (eq haW)
    exact ContinuousLinearMap.ext fun v => (hB.mono hw).unique_on H (by rw [ht]; trivial)
  have ec : C = (fderiv ℝ (f ∘ r) (g (p a))).comp J := by
    have H := (hfit.2.2.1.hasFDerivAt.comp_hasFDerivWithinAt a hj).congr eq' (eq' haW)
    exact ContinuousLinearMap.ext fun v => (hC.mono hw).unique_on H (by rw [ht]; trivial)
  have hji : Injective J := by
    intro v w hv
    apply hi
    rw [eb]
    exact congrArg (fderiv ℝ r (g (p a))) hv
  have hjs := (LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp hji
  refine ⟨hi,?_,?_⟩
  · rw [eb,hfit.2.2.2.1]
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨J z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,rfl⟩ := hjs z
      exact ⟨w,rfl⟩
  · rw [eb,ec,← ContinuousLinearMap.comp_assoc,hfit.2.2.2.2.1]
/-- Choose one chart at each covered point by disjointing the compact images. -/
lemma assemble (hm : 1 ≤ m) (hn : m ≤ n) (hs : NullMeasurableSet S (H m))
    (hr : CountablyRectifiable m S) [IsLocallyFiniteMeasure ((H m).restrict S)]
    (ht : ∀ᵐ x ∂(H m).restrict S, Good ((H m).restrict S) x (T x))
    (hu : IsOpen U) (hsu : S ⊆ U) (hf : LocallyLipschitzOn U f) :
    ∃ (D : E n → E n →L[ℝ] E q) (p : ℕ → E m → E n) (g : ℕ → E n → E m)
        (N : ℕ → ℝ≥0), Measurable D ∧ (∀ i, LipschitzWith (N i) (g i)) ∧
        ∀ᵐ x ∂H m, x ∈ S → ∃ i, Fits f T (p i) (g i) x (D x) := by
  classical
  obtain ⟨C,hC,hcov,hh⟩ := RectifiableStructure.parametrizations hm hn hr 1 one_pos
  obtain ⟨s,he⟩ := (hC.insert ∅).exists_eq_range (insert_nonempty _ _)
  have localData (i : ℕ) : MeasurableSet (s i) ∧
      ∃ (p : E m → E n) (g : E n → E m) (N : ℝ≥0) (D : E n → E n →L[ℝ] E q),
        LipschitzWith N g ∧ Measurable D ∧
        ∀ᵐ x ∂H m, x ∈ S → x ∈ s i → Fits f T p g x (D x) := by
    have hi : s i ∈ insert ∅ C := by rw [he]; exact mem_range_self _
    rcases mem_insert_iff.mp hi with h|h
    · rw [h]
      exact ⟨MeasurableSet.empty,0,fun _ => 0,0,fun _ => 0,LipschitzWith.const 0,
        measurable_const, Eventually.of_forall fun _ _ hx => hx.elim⟩
    obtain ⟨K,p,L,M,hk,hp,heq,hd,hb,_⟩ := hh _ h
    rw [heq]
    exact ⟨(hk.image hp.continuous).measurableSet,p,localField hm hn hs ht hu hsu hf hk hp hd hb⟩
  choose p g N d hg hd hfit using fun i => (localData i).2
  have pair : Pairwise fun i j => EqOn (d i) (d j) (disjointed s i ∩ disjointed s j) := by
    intro i j hij x hx
    exact (Set.disjoint_left.mp (disjoint_disjointed s hij) hx.1 hx.2).elim
  obtain ⟨D,hD,hDe⟩ := exists_measurable_piecewise (disjointed s)
    (MeasurableSet.disjointed fun i => (localData i).1) d hd pair
  refine ⟨D,p,g,N,hD,hg,?_⟩
  have hc : ∀ᵐ x ∂H m, x ∈ S → x ∈ ⋃₀ C := by
    apply ae_iff.mpr
    apply measure_mono_null _ hcov
    intro x hx
    change ¬ (x ∈ S → x ∈ ⋃₀ C) at hx
    exact not_imp.mp hx
  filter_upwards [hc,ae_all_iff.mpr hfit] with x hx hy h
  have hx' : x ∈ ⋃ i, disjointed s i := by
    rw [iUnion_disjointed,← sUnion_range,← he]
    exact sUnion_mono (subset_insert _ _) (hx h)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  refine ⟨i,?_⟩
  rw [hDe i hi]
  exact hy i h (disjointed_le s i hi)

theorem chartDifferential : ChartDifferentialSpec.chartDifferential := by
  intro m n q hm hn S U f hs hr hfin hu hsu hf
  obtain ⟨T,hT,ht,_⟩ := flatBlowup hm hn hs hr hfin
  obtain ⟨D,p,g,N,hD,hg,hfit⟩ := assemble hm hn hs hr
    (T := T) (ht.mono fun _ h => h.1) hu hsu hf
  refine ⟨T,D,hT,hD,?_,?_⟩
  · filter_upwards [ht,(ae_restrict_iff'₀ hs).mpr hfit] with x hx hy
    obtain ⟨i,hi⟩ := hy
    exact ⟨hx.2.2.2.1,hx.2.2.2.2,hi.2.2.2.2.2,ambient hi⟩
  intro A r L M hmap hl hb
  have hc := fun i => compare (f := f) (T := T) (r := p i) hl hb (hg i) D
  filter_upwards [pull hb hfit,ae_all_iff.mpr hc,
    within_comp hl hu hf (fun _ h => hsu (hmap h))] with a ha hcmp hd h
  obtain ⟨i,hi⟩ := ha h (hmap h)
  exact ⟨(hd h).1,(hd h).2,hcmp i h hi⟩

end A056.ChartDifferential
