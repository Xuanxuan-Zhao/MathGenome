import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteinerSymmetry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace A056.Geometry.GSteinerSymmetry
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev steiner (u : V) (P : Set V) := A056.Geometry.steiner u P

private theorem compact (u : V) {P : Set V} (hp : IsCompact P) :
    IsCompact (steiner u P) := by
  let D := (P ×ˢ ((ℝ ∙ u)ᗮ.reflection '' P)) ∩ {p : V × V | p.1 - p.2 ∈ ℝ ∙ u}
  have hd : IsCompact D :=
    (hp.prod (hp.image ((ℝ ∙ u)ᗮ.reflection).continuous)).inter_right
      ((ℝ ∙ u).closed_of_finiteDimensional.preimage
        (continuous_fst.sub continuous_snd))
  suffices steiner u P = (fun p : V × V => (2⁻¹ : ℝ) • (p.1 + p.2)) '' D by
    rw [this]
    exact hd.image (by fun_prop)
  ext z
  constructor
  · rintro ⟨c,h,k⟩
    have e : (ℝ ∙ u)ᗮ.reflection ((ℝ ∙ u)ᗮ.reflection z + c • u) = z - c • u := by
      simp [sub_eq_add_neg, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    refine ⟨(z + c • u, z - c • u), ⟨⟨h, _, k, e⟩, ?_⟩, ?_⟩
    · change z + c • u - (z - c • u) ∈ ℝ ∙ u
      exact Submodule.mem_span_singleton.mpr ⟨2*c, by module⟩
    · dsimp
      module
  · rintro ⟨⟨x,y⟩, ⟨⟨hx,hy⟩,h⟩,rfl⟩
    change x - y ∈ ℝ ∙ u at h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have e : (c/2) • u = (2⁻¹ : ℝ) • (x-y) := by rw [← hc]; module
    have k : (ℝ ∙ u)ᗮ.reflection y ∈ P := by
      obtain ⟨w,hw,he⟩ := hy
      change (ℝ ∙ u)ᗮ.reflection w = y at he
      rw [← he, Submodule.reflection_reflection]
      exact hw
    refine ⟨c/2, ?_, ?_⟩
    · change (2⁻¹ : ℝ) • (x+y) + (c/2) • u ∈ P
      rwa [e, show (2⁻¹ : ℝ) • (x+y) + (2⁻¹ : ℝ) • (x-y) = x by module]
    · have ey : (ℝ ∙ u)ᗮ.reflection ((2⁻¹ : ℝ) • (x+y) - (c/2) • u) = (ℝ ∙ u)ᗮ.reflection y := by
        rw [e, show (2⁻¹ : ℝ) • (x+y) - (2⁻¹ : ℝ) • (x-y) = y by module]
      rw [map_sub, map_smul _ (c/2), Submodule.reflection_orthogonalComplement_singleton_eq_neg,
        smul_neg, sub_neg_eq_add] at ey
      exact ey.symm ▸ k

theorem body :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    IsCompact (steiner u P) ∧ Convex ℝ (steiner u P) ∧ (0 : V) ∈ interior (steiner u P) ∧
    (∀ r : ℝ, closedBall 0 r ⊆ P → closedBall 0 r ⊆ steiner u P) ∧
    (ℝ ∙ u)ᗮ.reflection '' steiner u P = steiner u P := by
  intro V _ _ _ u hu P hp hc ho
  have ball : ∀ r : ℝ, closedBall 0 r ⊆ P → closedBall 0 r ⊆ steiner u P := by
    intro r h z hz
    refine ⟨0, ?_, ?_⟩
    · simpa using h hz
    · simp only [zero_smul, add_zero]
      apply h
      simpa [mem_closedBall] using hz
  refine ⟨compact u hp, ?_, ?_, ball, ?_⟩
  · rintro x ⟨c,h,k⟩ y ⟨d,l,m⟩ a b ha hb hab
    refine ⟨a*c+b*d, ?_, ?_⟩
    · convert hc h l ha hb hab using 1
      module
    · rw [map_add, map_smul, map_smul]
      convert hc k m ha hb hab using 1
      module
  · obtain ⟨r,_,hr,_,hs,_⟩ := (diamondPolar_body hp hc ho).1
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds _ hr) (ball r hs))
  · have H : ∀ z ∈ steiner u P, (ℝ ∙ u)ᗮ.reflection z ∈ steiner u P := by
      rintro z ⟨c,h,k⟩
      exact ⟨c,k, by rwa [Submodule.reflection_reflection]⟩
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun z hz => H z hz)
      (fun z hz => ⟨_, H z hz, Submodule.reflection_reflection _ _⟩)

theorem harmonic :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ x y : (ℝ ∙ u)ᗮ,
    (x : V) + a • u ∈ diamondPolar P → (y : V) + (-b) • u ∈ diamondPolar P →
    (b/(a+b)) • (x : V) + (a/(a+b)) • (y : V) + (2*a*b/(a+b)) • u ∈
      diamondPolar (steiner u P) := by
  intro V _ _ _ u hu P _ _ _ a b ha hb x y hx hy z hz
  obtain ⟨c,h,k⟩ := hz
  have h₁ := hx _ h
  have h₂ := hy _ k
  have hyz : ⟪(y : V), (ℝ ∙ u)ᗮ.reflection z⟫ = ⟪(y : V),z⟫ := by
    rw [← ((ℝ ∙ u)ᗮ.reflection).inner_map_map (y : V) z, Submodule.reflection_mem_subspace_eq_self y.property]
  have huz : ⟪u,(ℝ ∙ u)ᗮ.reflection z⟫ = -⟪u,z⟫ := by
    rw [real_inner_comm, LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right, real_inner_comm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property, hyz, huz] at h₁ h₂ ⊢
  have hab : 0 < a+b := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₂ ha.le]

theorem equivariant :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ v : V, ⟪v,u⟫ = 0 →
    steiner u ((ℝ ∙ v)ᗮ.reflection '' P) = (ℝ ∙ v)ᗮ.reflection '' steiner u P := by
  intro V _ _ _ u _ P _ _ _ v hv
  let T := (ℝ ∙ v)ᗮ.reflection
  have tu : T u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv)
  have h (z : V) : T ((ℝ ∙ u)ᗮ.reflection z) = (ℝ ∙ u)ᗮ.reflection (T z) := by
    have e : ⟪u,T z⟫ = ⟪u,z⟫ := by
      simpa only [tu] using T.inner_map_map u z
    simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      map_neg, map_sub, map_nsmul, map_smul, tu, e]
  have im (Q : Set V) (z : V) : z ∈ T '' Q ↔ T z ∈ Q := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa [T] using hw
    · exact fun hz => ⟨_,hz,Submodule.reflection_reflection _ _⟩
  ext z
  change (∃ c : ℝ, z + c • u ∈ T '' P ∧ (ℝ ∙ u)ᗮ.reflection z + c • u ∈ T '' P) ↔
    z ∈ T '' steiner u P
  simp only [im, map_add, map_smul, tu, h]
  rfl

theorem fibers :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    ∀ w : (ℝ ∙ u)ᗮ,
    let I := fun Q : Set V => {t : ℝ | (w : V) + t • u ∈ Q}
    (I P = ∅ ∧ I (steiner u P) = ∅) ∨
    ∃ l h : ℝ, l ≤ h ∧ I P = Set.Icc l h ∧
      I (steiner u P) = Set.Icc ((l-h)/2) ((h-l)/2) := by
  intro V _ _ _ u hu P hp hc _ w I
  have H (t : ℝ) : t ∈ I (steiner u P) ↔ ∃ c : ℝ, t+c ∈ I P ∧ -t+c ∈ I P := by
    change (∃ c : ℝ, (w : V) + t • u + c • u ∈ P ∧
      (ℝ ∙ u)ᗮ.reflection ((w : V) + t • u) + c • u ∈ P) ↔ _
    simp only [I, Set.mem_ofPred_eq, map_add, map_smul,
      Submodule.reflection_mem_subspace_eq_self w.property,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg,
      add_smul, neg_smul, smul_neg, add_assoc]
  rcases Set.eq_empty_or_nonempty (I P) with he | hn
  · left
    refine ⟨he, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro t ht
    obtain ⟨c,h,_⟩ := (H t).mp ht
    rw [he] at h
    exact h
  right
  have hi : Isometry (fun t : ℝ => (w : V) + t • u) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, dist_eq_norm]
  have hk : IsCompact (I P) := hi.isClosedEmbedding.isCompact_preimage hp
  obtain ⟨l,hl⟩ := hk.exists_isLeast hn
  obtain ⟨h,hh⟩ := hk.exists_isGreatest hn
  have lh := hl.2 hh.1
  have eq : I P = Set.Icc l h := by
    refine Set.Subset.antisymm (fun t ht => ⟨hl.2 ht, hh.2 ht⟩) ?_
    rw [← segment_eq_Icc lh]
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    change (w : V) + (a*l+b*h) • u ∈ P
    have e : (w : V) + (a*l+b*h) • u =
        a • ((w : V) + l • u) + b • ((w : V) + h • u) := by
      calc
        _ = (a+b) • (w : V) + (a*l+b*h) • u := by rw [hab, one_smul]
        _ = _ := by module
    rw [e]
    exact hc hl.1 hh.1 ha hb hab
  refine ⟨l,h,lh,eq,?_⟩
  ext t
  simp only [H,eq,Set.mem_Icc]
  constructor
  · rintro ⟨c,⟨h₁,h₂⟩,h₃,h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨(l+h)/2, by constructor <;> linarith, by constructor <;> linarith⟩

theorem moments :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (u : V) (_hu : ‖u‖ = 1) (P : Set V),
    IsCompact P → Convex ℝ P → (0 : V) ∈ interior P →
    volume (steiner u P) = volume P ∧
    ∀ v : (ℝ ∙ u)ᗮ, (∫ z in steiner u P, ⟪(v : V),z⟫) = ∫ z in P, ⟪(v : V),z⟫ := by
  intro V _ _ _ _ _ u hu P hp hc ho
  have hs := compact u hp
  let L : ℝ →ₗᵢ[ℝ] (ℝ ∙ u) :=
    { toLinearMap := LinearMap.codRestrict (ℝ ∙ u) (LinearMap.toSpanSingleton ℝ V u)
        (fun t => Submodule.mem_span_singleton.mpr ⟨t,rfl⟩)
      norm_map' := by
        intro t
        change ‖t • u‖ = ‖t‖
        rw [norm_smul, hu, mul_one] }
  have sur : Function.Surjective L := by
    intro x
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨t,Subtype.ext ht⟩
  let T := LinearIsometryEquiv.ofSurjective L sur
  let S := fun (Q : Set V) (w : (ℝ ∙ u)ᗮ) =>
    {x : (ℝ ∙ u) | (0 : V) + ((w : V) + (x : V)) ∈ Q}
  have meas (Q : Set V) (hq : IsCompact Q) (w : (ℝ ∙ u)ᗮ) : MeasurableSet (S Q w) :=
    hq.measurableSet.preimage (show Measurable (fun x : (ℝ ∙ u) =>
      (0 : V) + ((w : V) + (x : V))) by fun_prop)
  have eq (w : (ℝ ∙ u)ᗮ) : volume (S (steiner u P) w) = volume (S P w) := by
    rw [← T.measurePreserving.measure_preimage (meas _ hs w).nullMeasurableSet,
      ← T.measurePreserving.measure_preimage (meas _ hp w).nullMeasurableSet]
    let I := fun Q : Set V => {t : ℝ | (w : V) + t • u ∈ Q}
    have pre (Q : Set V) : T ⁻¹' S Q w = I Q := by
      ext t
      change (0 : V) + ((w : V) + t • u) ∈ Q ↔ (w : V) + t • u ∈ Q
      rw [zero_add]
    rw [pre,pre]
    rcases fibers u hu P hp hc ho w with ⟨h,k⟩ | ⟨l,r,_,h,k⟩
    · unfold I
      dsimp only at h k
      rw [h,k]
    · unfold I
      dsimp only at h k
      rw [h,k, Real.volume_Icc, Real.volume_Icc,
        show (r-l)/2 - (l-r)/2 = r-l by ring]
  constructor
  · rw [GOrthogonalSlices.volume_sections (ℝ ∙ u) 0 _ hs.measurableSet.nullMeasurableSet,
      GOrthogonalSlices.volume_sections (ℝ ∙ u) 0 _ hp.measurableSet.nullMeasurableSet]
    exact lintegral_congr eq
  intro v
  have form (Q : Set V) (hq : IsCompact Q) :
      (∫ z in Q, ⟪(v : V),z⟫) =
      ∫ w : (ℝ ∙ u)ᗮ, volume.real (S Q w) • ⟪(v : V),(w : V)⟫ := by
    let f := fun z : V => ⟪(v : V),z⟫
    have hf : Integrable (Q.indicator f) :=
      (integrable_indicator_iff hq.measurableSet).mpr
        (ContinuousOn.integrableOn_compact hq (by unfold f; fun_prop))
    rw [← integral_indicator hq.measurableSet,
      GOrthogonalSlices.integral_sections (ℝ ∙ u) 0 _ hf]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    dsimp only
    rw [← setIntegral_const, ← integral_indicator (meas _ hq w)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hv : ⟪(v : V),(x : V)⟫ = 0 := by
      rw [real_inner_comm]
      exact ((ℝ ∙ u).mem_orthogonal _).mp v.property _ x.property
    simp only [Set.indicator, S, Set.mem_ofPred_eq, f, zero_add, inner_add_right, hv, add_zero]
  rw [form _ hs, form _ hp]
  simp only [Measure.real, eq]

end A056.Geometry.GSteinerSymmetry
