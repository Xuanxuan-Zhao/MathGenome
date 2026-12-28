import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SChartRescale
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace JointTopology.ChartRescale
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

open InnerProductSpace

/-- Construct the positive square root of the Gram operator in an eigenbasis.
Only the sign of the mixed inner product is needed for straight interpolation. -/
theorem polar (A : E ≃L[ℝ] E) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ x, 0 ≤ ⟪A x, Q x⟫ := by
  let L := A.toLinearEquiv.toLinearMap
  let T := LinearMap.adjoint L ∘ₗ L
  have hT : T.IsPositive := LinearMap.isPositive_adjoint_comp_self L
  let b := hT.isSymmetric.eigenvectorBasis rfl
  let d := hT.isSymmetric.eigenvalues rfl
  let P : E →L[ℝ] E := ∑ i, Real.sqrt (d i) • rankOne ℝ (b i) (b i)
  have hP : P.IsPositive := by
    apply ContinuousLinearMap.isPositive_sum
    intro i _
    exact (isPositive_rankOne_self (𝕜 := ℝ) (b i)).smul_of_nonneg (Real.sqrt_nonneg _)
  have eig (i) : P (b i) = Real.sqrt (d i) • b i := by
    simp [P, rankOne_apply, b.inner_eq_ite, ite_smul]
  have sq : P.toLinearMap ∘ₗ P.toLinearMap = T := by
    apply b.toBasis.ext
    intro i
    change P (P (b i)) = T (b i)
    rw [eig, map_smul, eig, smul_smul, Real.mul_self_sqrt (hT.nonneg_eigenvalues rfl i)]
    exact (hT.isSymmetric.apply_eigenvectorBasis rfl i).symm
  have ip (x y) : ⟪P x, P y⟫ = ⟪A x, A y⟫ := by
    have e : P (P x) = T x := DFunLike.congr_fun sq x
    exact (hP.isSymmetric (P x) y).symm.trans (by rw [show P.toLinearMap (P x) = T x from e]; exact LinearMap.adjoint_inner_left L y (L x))
  have hi : Function.Injective P.toLinearMap := by
    intro x y h
    apply A.injective
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← map_sub, ← ip, map_sub, show P x = P y from h, sub_self, inner_zero_left]
  let B := LinearEquiv.ofBijective P.toLinearMap ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let C := B.symm.trans A.toLinearEquiv
  have hc (x y) : ⟪C x, C y⟫ = ⟪x, y⟫ := by
    obtain ⟨x,rfl⟩ := B.surjective x
    obtain ⟨y,rfl⟩ := B.surjective y
    simp only [C, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (ip x y).symm
  let Q := C.isometryOfInner hc
  refine ⟨Q, fun x => ?_⟩
  have e : Q (P x) = A x := by
    change A (B.symm (B x)) = _
    rw [B.symm_apply_apply]
  rw [← e, Q.inner_map_map]
  exact hP.re_inner_nonneg_left x

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ E] in
theorem pushVelocity (f : X → X) (g : X → E) {U K : Set X} (ho : IsOpen U)
    (hi : InjOn f U) (hk : IsCompact K) (hs : K ⊆ U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible ∧
      ContDiffAt ℝ ∞ g x) :
    ∃ V : X → E, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ tsupport V ⊆ f '' U ∧
      ∀ x ∈ K, V (f x) = g x := by
  let w := Function.invFunOn f U
  have inv (x) (hx : x ∈ U) : w (f x) = x := hi.leftInvOn_invFunOn hx
  have aux (x) (hx : x ∈ U) :
      f '' U ∈ 𝓝 (f x) ∧ ContDiffAt ℝ ∞ (g ∘ w) (f x) := by
    obtain ⟨hf,⟨L,hL⟩,hg⟩ := h x hx
    have hd : HasFDerivAt f (L : X →L[ℝ] X) x := hL.symm ▸
      (hf.differentiableAt (by simp)).hasFDerivAt
    have ht := hf.hasStrictFDerivAt' hd (by simp)
    constructor
    · rw [← ht.map_nhds_eq_of_equiv]
      exact image_mem_map (ho.mem_nhds hx)
    · apply ContDiffAt.comp
      · rwa [inv x hx]
      exact (hf.to_localInverse hd (by simp)).congr_of_eventuallyEq
        (ht.localInverse_unique (g := w) ((ho.eventually_mem hx).mono inv))
  have op : IsOpen (f '' U) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact (aux x hx).1)
  have kc := hk.image_of_continuousOn
    (show ContinuousOn f K from fun x hx => (h x (hs hx)).1.continuousAt.continuousWithinAt)
  obtain ⟨O,oO,sO,cO,kO⟩ := exists_open_between_and_isCompact_closure kc op (image_mono hs)
  obtain ⟨b,hb,_,sb,eb⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) oO kc.isClosed sO
  have tb : tsupport b = closure O := by rw [tsupport, sb]
  have cb : HasCompactSupport b := by rwa [HasCompactSupport,tb]
  refine ⟨b • (g ∘ w), contDiff_iff_contDiffAt.mpr ?_, cb.smul_right,
    (tsupport_smul_subset_left b (g ∘ w)).trans (tb.symm ▸ cO), ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · obtain ⟨x,hx,rfl⟩ := cO (tb ▸ hy)
      exact hb.contDiffAt.smul (aux x hx).2
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [hz]
  · intro x hx
    simp [inv x (hs hx), (eb _).mp (mem_image_of_mem f hx)]

theorem invertibleOfInjective (L : X →L[ℝ] X) (h : Function.Injective L) :
    L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv, rfl⟩
end

omit [FiniteDimensional ℝ E] in
theorem mix_injective (A : E ≃L[ℝ] E) (Q : E ≃ₗᵢ[ℝ] E)
    (hp : ∀ x, 0 ≤ ⟪A x,Q x⟫) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fun x => (1-t) • A x + t • Q x) := by
  intro x y he
  by_cases ht0 : t = 0
  · simpa [ht0] using he
  have hz : (1-t) • A (x-y) + t • Q (x-y) = 0 := by
    dsimp only at he
    rw [map_sub,map_sub,smul_sub,smul_sub,sub_add_sub_comm,he,sub_self]
  have hh := congrArg (fun v => ⟪v,Q (x-y)⟫) hz
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    Q.norm_map,inner_zero_left] at hh
  by_contra hne
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp (x-y)))
    (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))).ne' hh


section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Glue the local inverses on a neighborhood of the compact fixed set.
The auxiliary property P records which constraints survive inversion. -/
theorem inverseNearCompact {K : Set X} (hk : IsCompact K) (f : X → X)
    (fix : ∀ x ∈ K, f x = x) (P : X → Prop)
    (h : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ P y) :
    ∃ g : X → X, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ g y ∧
      g (f y) = y ∧ f (g y) = y ∧ P y ∧ P (g y) := by
  have inj : InjOn f K := fun x hx y hy e => (fix x hx).symm.trans (e.trans (fix y hy))
  obtain ⟨U,ho,hs,hi⟩ := inj.exists_isOpen_superset hk
    (fun x hx => (h x hx).2.self_of_nhds.1.continuousAt) (by
      intro x hx
      obtain ⟨⟨L,hL⟩,he⟩ := h x hx
      have hf := he.self_of_nhds.1
      have d : HasFDerivAt f (L : X →L[ℝ] X) x :=
        hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
      let e := hf.toOpenPartialHomeomorph f d (by simp)
      exact ⟨e.source,e.open_source.mem_nhds
        (hf.mem_toOpenPartialHomeomorph_source d (by simp)),e.injOn⟩)
  let g := Function.invFunOn f U
  have inv (x) (hx : x ∈ U) : g (f x) = x := hi.leftInvOn_invFunOn hx
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨hl,he⟩ := h x hx
  have hf := he.self_of_nhds.1
  have ev := (hf.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.eventually
    hl.eventually_nhds
  have eg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ f (g y) = y ∧ P (g y) := by
    have hm : Filter.map f (𝓝 x) = 𝓝 x := by
      obtain ⟨L,hL⟩ := hl
      have d : HasFDerivAt f (L : X →L[ℝ] X) x :=
        hL.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
      exact (hf.hasStrictFDerivAt' d (by simp)).map_nhds_eq_of_equiv.trans (by rw [fix x hx])
    rw [← hm, eventually_map]
    filter_upwards [he,ev,ho.eventually_mem (hs hx)] with y hy hl' hu
    obtain ⟨L,hL⟩ := hl'
    have d : HasFDerivAt f (L : X →L[ℝ] X) y :=
      hL.symm ▸ (hy.1.differentiableAt (by simp)).hasFDerivAt
    rw [inv y hu]
    exact ⟨(hy.1.to_localInverse d (by simp)).congr_of_eventuallyEq
      ((hy.1.hasStrictFDerivAt' d (by simp)).localInverse_unique (g := g)
        ((ho.eventually_mem hu).mono inv)),rfl,hy.2⟩
  filter_upwards [he,eg,ho.eventually_mem (hs hx)] with y a b c
  exact ⟨a.1,b.1,inv y c,b.2.1,a.2,b.2.2⟩

theorem trackInvertible (F : ℝ × X → X) (s : ℝ) (x : X)
    (hf : ContDiffAt ℝ ∞ F (s,x)) (he : ∀ y, F (s,y) = y) :
    (fderiv ℝ (fun p => (p.1,F p)) (s,x)).IsInvertible := by
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have h := d.comp x ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id _))
  have e : F ∘ (fun y => (s,y)) = id := funext he
  rw [e] at h
  have right (y : X) : fderiv ℝ F (s,x) (0,y) = y :=
    DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) y
  rw [(hasFDerivAt_fst.prodMk d).fderiv]
  apply invertibleOfInjective
  intro a b hab
  apply sub_eq_zero.mp
  have hz := (map_sub _ a b).trans (sub_eq_zero.mpr hab)
  have hf' : (a-b).1 = 0 := congrArg Prod.fst hz
  have hs' : fderiv ℝ F (s,x) (a-b) = 0 := congrArg Prod.snd hz
  have heq : a - b = (0,(a-b).2) := Prod.ext hf' rfl
  rw [heq,right] at hs'
  exact Prod.ext hf' hs'
end

def energy (p : ℝ × E) := p.1 ^ 2 + ‖p.2‖ ^ 2

def Good (F G : ℝ × E → ℝ × E) :=
  ∀ p, energy p ≤ 1 → (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q) ∧ energy (F p) = energy p ∧ G (F p) = p

def Rel (a b : E → ℝ × E) :=
  ∃ F G : ℝ × E → ℝ × E, Good F G ∧ Good G F ∧
    ∀ᶠ x in 𝓝 (0:E), F (a x) = b x ∧ G (b x) = a x

omit [FiniteDimensional ℝ E] in
theorem Good.comp {F G F' G' : ℝ × E → ℝ × E} (h : Good F G) (k : Good F' G') :
    Good (F' ∘ F) (G ∘ G') := by
  intro p hp
  obtain ⟨s,e,i⟩ := h p hp
  obtain ⟨t,d,j⟩ := k (F p) (e.le.trans hp)
  refine ⟨?_,d.trans e,by simp [j,i]⟩
  filter_upwards [s,s.self_of_nhds.continuousAt.tendsto.eventually t] with q a b
  exact b.comp q a

omit [FiniteDimensional ℝ E] in
theorem Rel.trans {a b c : E → ℝ × E} (h : Rel a b) (k : Rel b c) : Rel a c := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  obtain ⟨P,Q,hp,hq,hd⟩ := k
  refine ⟨P ∘ F,G ∘ Q,hf.comp hp,hq.comp hg,?_⟩
  filter_upwards [he,hd] with x hx hy
  simp [hx,hy]

omit [FiniteDimensional ℝ E] in
theorem Rel.symm {a b : E → ℝ × E} (h : Rel a b) : Rel b a := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  exact ⟨G,F,hg,hf,he.mono fun _ e => e.symm⟩

/-- Invert the time-preserving map near a compact time slice. A common
time neighborhood for both directions follows from the tube lemma. -/
theorem smallStep (F : ℝ × (ℝ × E) → ℝ × E) (s : ℝ)
    (h : ∀ p, F (s,p) = p)
    (hs : ∀ p, ∀ᶠ q in 𝓝 (s,p), ContDiffAt ℝ ∞ F q ∧ energy (F q) = energy q.2)
    (a : ℝ → E → ℝ × E)
    (ha : ∀ᶠ x in 𝓝 (0:E), energy (a s x) ≤ 1)
    (he : ∀ᶠ t in 𝓝 s, ∀ᶠ x in 𝓝 (0:E), F (t,a s x) = a t x) :
    ∀ᶠ t in 𝓝 s, Rel (a s) (a t) := by
  let K := closedBall (0 : ℝ × E) 1
  have sub (p : ℝ × E) (hp : energy p ≤ 1) : p ∈ K := by
    rw [show K = _ from rfl, mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    unfold energy at hp
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖p.2‖]
    · nlinarith [sq_nonneg p.1]
  let T (q : ℝ × (ℝ × E)) := (q.1,F q)
  obtain ⟨G,hG⟩ := inverseNearCompact (isCompact_singleton (x := s) |>.prod
    (show IsCompact K from isCompact_closedBall _ _)) T (by
      rintro ⟨t,p⟩ ⟨ht,_⟩
      change t = s at ht
      subst t
      simp [T,h]) (fun q => energy (F q) = energy q.2) (by
      rintro ⟨t,p⟩ ⟨ht,_⟩
      change t = s at ht
      subst t
      refine ⟨trackInvertible F s p (hs p).self_of_nhds.1 h,?_⟩
      exact (hs p).mono fun _ e => ⟨contDiffAt_fst.prodMk e.1,e.2⟩)
  rw [← eventually_nhdsSet_iff_forall] at hG
  obtain ⟨U,ho,hu,hu'⟩ := mem_nhdsSet_iff_exists.mp hG
  obtain ⟨u,v,ou,ov,su,sv,uv⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact K from isCompact_closedBall _ _) ho hu
  filter_upwards [he,ou.eventually_mem (su (mem_singleton s))] with t ht et
  have aux (p) (hp : energy p ≤ 1) :=
    hu' (uv (show (t,p) ∈ u ×ˢ v from ⟨et,sv (sub p hp)⟩))
  let f (p : ℝ × E) := F (t,p)
  let g (p : ℝ × E) := (G (t,p)).2
  have smooth (p) (hp : energy p ≤ 1) :
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧ ContDiffAt ℝ ∞ g q := by
    filter_upwards [ov.eventually_mem (sv (sub p hp))] with q hq
    obtain ⟨a,b,_⟩ := hu' (uv (show (t,q) ∈ u ×ˢ v from ⟨et,hq⟩))
    exact ⟨a.snd.comp q (contDiffAt_const.prodMk contDiffAt_id),
      b.snd.comp q (contDiffAt_const.prodMk contDiffAt_id)⟩
  have good : Good f g := by
    intro p hp
    obtain ⟨_,_,i,_,e,_⟩ := aux p hp
    exact ⟨(smooth p hp).mono fun _ h => h.1,e,congrArg Prod.snd i⟩
  refine ⟨f,g,good,?_,?_⟩
  · intro p hp
    obtain ⟨_,_,_,i,_,e⟩ := aux p hp
    have ei : F (G (t,p)) = p := congrArg Prod.snd i
    have ef : (G (t,p)).1 = t := congrArg Prod.fst i
    rw [ei] at e
    refine ⟨(smooth p hp).mono fun _ h => h.2,e.symm,?_⟩
    exact (congrArg F (show (t,g p) = G (t,p) from Prod.ext ef.symm rfl)).trans ei
  filter_upwards [ht,ha] with x hx ha'
  exact ⟨hx,hx ▸ (good _ ha').2.2⟩

omit [FiniteDimensional ℝ E] in
theorem poleSmooth : ContDiff ℝ ∞ (poleChart (E := E)) := by
  have hn : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have hp (x : E) : 1 + ‖x‖^2 ≠ 0 := by positivity
  exact ((contDiff_const.sub hn).div (contDiff_const.add hn) hp).prodMk
    ((contDiff_const.div (contDiff_const.add hn) hp).smul contDiff_id)

omit [FiniteDimensional ℝ E] in
theorem poleEnergy (x : E) : energy (poleChart x) = 1 := by
  simp only [energy,poleChart,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hp : 1 + ‖x‖^2 ≠ 0 := by positivity
  field_simp
  ring

def proj (p : ℝ × E) := (1 + p.1)⁻¹ • p.2

omit [FiniteDimensional ℝ E] in
theorem projPole (x : E) : proj (poleChart x) = x := by
  simp only [proj,poleChart,smul_smul]
  have hp : 1 + ‖x‖^2 ≠ 0 := by positivity
  have e : 1 + (1 - ‖x‖^2)/(1 + ‖x‖^2) = 2/(1 + ‖x‖^2) := by
    field_simp
    ring
  rw [e,inv_mul_cancel₀ (by positivity),one_smul]

theorem bumpOne {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (p : X) {S : Set X} (hs : S ∈ 𝓝 p) :
    ∃ b : X → ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ S ∧ ∀ᶠ x in 𝓝 p, b x = 1 := by
  obtain ⟨U,oU,hU,sU⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (show S ∈ 𝓝ˢ ({p} : Set X) by simpa using hs)
  obtain ⟨V,oV,hV,sV⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (oU.mem_nhdsSet.mpr hU)
  obtain ⟨b,hb,_,sb,eb⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    oU isClosed_closure sV
  refine ⟨b,hb,by rwa [tsupport,sb],?_⟩
  exact (oV.eventually_mem (hV rfl)).mono fun x hx => (eb x).mp (subset_closure hx)

/-- Cut off the tangential displacement near the pole, then recover the
positive first coordinate from the unchanged squared radius. -/
theorem liftStep (a : ℝ → E → ℝ × E) (s : ℝ)
    (ha : a s 0 = (1,0))
    (hc : ContDiffAt ℝ ∞ (Function.uncurry a) (s,0))
    (hn : ∀ t x, energy (a t x) = 1)
    (D : ℝ × (ℝ × E) → E) (h0 : ∀ p, D (s,p) = 0)
    (hd : ∀ᶠ q in 𝓝 (s, (1,(0:E))), ContDiffAt ℝ ∞ D q)
    (he : ∀ᶠ x in 𝓝 (0:E), ∀ t, D (t,a s x) = (a t x).2 - (a s x).2) :
    ∀ᶠ t in 𝓝 s, Rel (a s) (a t) := by
  let N : ℝ × E := (1,0)
  have ev : ∀ᶠ p in 𝓝 N, 0 < p.1 ∧ ∀ᶠ q in 𝓝 (s,p), ContDiffAt ℝ ∞ D q := by
    have cm : ContinuousAt (fun p : ℝ × E => (s,p)) N :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact (continuousAt_fst.tendsto.eventually (lt_mem_nhds (show 0 < N.1 by exact zero_lt_one))).and
      (cm.tendsto.eventually hd.eventually_nhds)
  obtain ⟨b,hb,sb,eb⟩ := bumpOne N ev
  let Y (q : ℝ × (ℝ × E)) := q.2.2 + b q.2 • D q
  let Z (q : ℝ × (ℝ × E)) := energy q.2 - ‖Y q‖^2
  let F (q : ℝ × (ℝ × E)) := if 0 < q.2.1 then (Real.sqrt (Z q),Y q) else q.2
  have eq (q) (h : b q.2 • D q = 0) : F q = q.2 := by
    by_cases hq : 0 < q.2.1
    · simp [F,hq,Z,Y,h,energy,Real.sqrt_sq hq.le]
    · simp [F,hq]
  have fix (p) : F (s,p) = p := eq _ (by simp [h0])
  have pos : ∀ᶠ q in 𝓝 (s,(0:E)), 0 < (a q.1 q.2).1 :=
    (hc.continuousAt.fst).tendsto.eventually
      (lt_mem_nhds (show 0 < (Function.uncurry a (s,0)).1 by simp [ha]))
  apply smallStep F s fix _ a (by simp [hn])
  · have ca : ContinuousAt (a s) (0 : E) :=
      hc.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    have eb' : ∀ᶠ x in 𝓝 (0:E), b (a s x) = 1 :=
      ca.tendsto.eventually (by rw [ha]; exact eb)
    rw [nhds_prod_eq] at pos
    filter_upwards [pos.curry] with t ht
    filter_upwards [ht,he,eb',pos.curry.self_of_nhds] with x hx dx bx px
    have ye : Y (t,a s x) = (a t x).2 := by simp [Y,bx,dx]
    have ze : Z (t,a s x) = (a t x).1 ^ 2 := by
      simp only [Z,ye,hn]
      have e := hn t x
      unfold energy at e
      linarith
    simp only [F,ite_eq_left (show 0 < (a s x).1 from px),ze,ye,Real.sqrt_sq
      (show 0 ≤ (a t x).1 from le_of_lt hx)]
  · intro p
    by_cases hp : p ∈ tsupport b
    · obtain ⟨hp',ds⟩ := sb hp
      have sy (q) (d : ContDiffAt ℝ ∞ D q) : ContDiffAt ℝ ∞ Y q :=
        contDiffAt_snd.snd.add ((hb.contDiffAt.comp q contDiffAt_snd).smul d)
      have sz (q) (d : ContDiffAt ℝ ∞ D q) : ContDiffAt ℝ ∞ Z q :=
        ((contDiffAt_snd.fst.pow 2).add (contDiffAt_snd.snd.norm_sq ℝ)).sub
          ((sy q d).norm_sq ℝ)
      have zp : 0 < Z (s,p) := by simpa [Z,Y,h0,energy] using sq_pos_of_pos hp'
      have p1 : ∀ᶠ q in 𝓝 (s,p), 0 < q.2.1 :=
        continuousAt_snd.fst.tendsto.eventually (lt_mem_nhds hp')
      filter_upwards [ds, (sz _ ds.self_of_nhds).continuousAt.tendsto.eventually
        (lt_mem_nhds zp), p1.eventually_nhds] with q d z hq
      constructor
      · apply (((sz q d).sqrt (ne_of_gt z)).prodMk (sy q d)).congr_of_eventuallyEq
        exact hq.mono fun _ h => ite_eq_left h
      · simp only [F,ite_eq_left hq.self_of_nhds,energy,Real.sq_sqrt (le_of_lt z)]
        unfold Z energy
        ring
    · have e : F =ᶠ[𝓝 (s,p)] Prod.snd := by
        filter_upwards [continuousAt_snd.tendsto.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)] with q h
        exact eq q (by simp [h])
      exact e.eventually_nhds.mono fun q h =>
        ⟨contDiffAt_snd.congr_of_eventuallyEq h,congrArg energy h.self_of_nhds⟩

theorem localRel (H : ℝ × E → E) (s : ℝ) (h0 : H (s,0) = 0)
    (hs : ∀ᶠ p in 𝓝 (s,(0:E)), ContDiffAt ℝ ∞ H p)
    (hi : (fderiv ℝ (fun x => H (s,x)) 0).IsInvertible) :
    ∀ᶠ t in 𝓝 s, Rel (fun x => poleChart (H (s,x))) (fun x => poleChart (H (t,x))) := by
  let a (t : ℝ) (x : E) := poleChart (H (t,x))
  let N : ℝ × E := (1,0)
  have ha : ∀ᶠ q in 𝓝 (s,(0:E)), ContDiffAt ℝ ∞ (Function.uncurry a) q :=
    hs.mono fun q h => poleSmooth.contDiffAt.comp q h
  obtain ⟨w,hw⟩ := inverseNearCompact (isCompact_singleton (x := (0:E)))
    (fun x => H (s,x)) (by simpa using h0) (fun _ => True) (by
      rintro _ rfl
      refine ⟨hi,?_⟩
      have c : ContinuousAt (fun x : E => (s,x)) 0 := continuousAt_const.prodMk continuousAt_id
      exact (c.tendsto.eventually hs).mono fun x h =>
        ⟨h.comp x (contDiffAt_const.prodMk contDiffAt_id),trivial⟩)
  have iw := hw 0 rfl
  have w0 : w 0 = 0 := by simpa [h0] using iw.self_of_nhds.2.2.1
  let W (p : ℝ × E) := w (proj p)
  have p0 : proj N = 0 := by simp [proj,N]
  have ps : ∀ᶠ p in 𝓝 N, ContDiffAt ℝ ∞ proj p := by
    have e : ∀ᶠ p in 𝓝 N, 0 < 1 + p.1 :=
      (continuousAt_const.add continuousAt_fst).tendsto.eventually
        (lt_mem_nhds (show 0 < 1 + N.1 by norm_num [N]))
    exact e.mono fun _ h => ((contDiffAt_const.add contDiffAt_fst).inv h.ne').smul contDiffAt_snd
  have ws : ∀ᶠ p in 𝓝 N, ContDiffAt ℝ ∞ W p := by
    have iw' : ∀ᶠ x in 𝓝 (proj N), ContDiffAt ℝ ∞ w x := by
      rw [p0]
      exact iw.mono fun _ h => h.2.1
    filter_upwards [ps,ps.self_of_nhds.continuousAt.tendsto.eventually iw'] with p hp hw'
    exact hw'.comp p hp
  let D (q : ℝ × (ℝ × E)) := (a q.1 (W q.2)).2 - (a s (W q.2)).2
  refine liftStep a s (by simp [a,h0,poleChart]) ha.self_of_nhds
    (fun _ _ => poleEnergy _) D (by simp [D]) ?_ ?_
  · have wc : ContinuousAt (fun q : ℝ × (ℝ × E) => W q.2) (s,N) :=
      ws.self_of_nhds.continuousAt.comp (f := Prod.snd) (x := (s,N)) continuousAt_snd
    have ew : W N = 0 := by simp [W,p0,w0]
    have ha' : ∀ᶠ q in 𝓝 (s,W N), ContDiffAt ℝ ∞ (Function.uncurry a) q := by rwa [ew]
    have m : ContinuousAt (fun q : ℝ × (ℝ × E) => (q.1,W q.2)) (s,N) :=
      continuousAt_fst.prodMk wc
    have n : ContinuousAt (fun q : ℝ × (ℝ × E) => (s,W q.2)) (s,N) :=
      continuousAt_const.prodMk wc
    filter_upwards [m.tendsto.eventually ha',n.tendsto.eventually ha',
      continuousAt_snd.tendsto.eventually ws] with q u v r
    have j := r.comp q (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
    exact (u.comp q (contDiffAt_fst.prodMk j)).snd.sub
      (v.comp q (contDiffAt_const.prodMk j)).snd
  · filter_upwards [iw] with x hx
    have ex : W (a s x) = x := by
      unfold W a
      rw [projPole]
      exact hx.2.2.1
    simp [D,ex]

omit [FiniteDimensional ℝ E] in
theorem orthogonalRel (Q : E ≃ₗᵢ[ℝ] E) :
    Rel poleChart (fun x => poleChart (Q x)) := by
  let F (L : E ≃ₗᵢ[ℝ] E) (p : ℝ × E) := (p.1,L p.2)
  have good (L : E ≃ₗᵢ[ℝ] E) : Good (F L) (F L.symm) := by
    intro p _
    refine ⟨Eventually.of_forall fun q => ?_,by simp [energy,F],by simp [F]⟩
    exact contDiffAt_fst.prodMk
      (L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp q
        contDiffAt_snd)
  exact ⟨F Q,F Q.symm,good Q,good Q.symm,Eventually.of_forall (fun x => by simp [poleChart,F])⟩

omit [FiniteDimensional ℝ E] in
theorem toBall {J : E → E} (h : Rel poleChart (fun x => poleChart (J x))) :
    ExtendsOverBall J := by
  obtain ⟨F,G,hf,hg,he⟩ := h
  exact ⟨F,G,⟨fun p hp => (hg p hp).2.2, fun p hp => (hf p hp).2.2⟩,
    fun p hp => (hf p hp).2.1.le.trans hp,fun p hp => (hg p hp).2.1.le.trans hp,
    fun p hp => (hf p (le_of_eq hp)).2.1.trans hp,
    fun p hp => (hg p (le_of_eq hp)).2.1.trans hp,
    fun p hp => (hf p hp).1.and (hg p hp).1,he.mono fun _ e => e.1⟩
/-- Interpolate J directly with its orthogonal factor. At zero the derivative
is invertible throughout, so compactness gives one disk for all times.
On the sphere compose local changes using connectedness of the interval. -/
theorem deformation (J : E → E) (A : E ≃L[ℝ] E) (h0 : J 0 = 0)
    (hs : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ J x)
    (hd : HasFDerivAt J (A : E →L[ℝ] E) 0) (R : ℝ) (hR : 0 < R) :
    Deformation J R ∧ ExtendsOverBall J := by
  obtain ⟨Q,hp⟩ := polar A
  let H (p : ℝ × E) := (1-p.1) • J p.2 + p.1 • Q p.2
  let f (p : ℝ × E) := (p.1,H p)
  let g (p : ℝ × E) := Q p.2 - J p.2
  let I := Icc (0 : ℝ) 1
  let K := I ×ˢ ({0} : Set E)
  have kI : IsCompact I := isCompact_Icc
  have kK : IsCompact K := kI.prod isCompact_singleton
  have sm (p : ℝ × E) (h : ContDiffAt ℝ ∞ J p.2) :
      ContDiffAt ℝ ∞ H p ∧ ContDiffAt ℝ ∞ g p := by
    have hj := h.comp p (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
    have hq := Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p
      (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
    exact ⟨((contDiffAt_const.sub contDiffAt_fst).smul hj).add
      (contDiffAt_fst.smul hq), hq.sub hj⟩
  constructor
  case right =>
    let a (t : ℝ) (x : E) := poleChart (H (t,x))
    have path : Rel (a 0) (a 1) := by
      refine isPreconnected_Icc.induction₂ (fun s t => Rel (a s) (a t)) ?_
        (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      intro t ht
      apply Eventually.filter_mono nhdsWithin_le_nhds
      apply localRel H t (by simp [H,h0])
      · exact ((continuousAt_snd (p := (t,(0:E)))).tendsto.eventually hs).mono
          fun _ h => (sm _ h).1
      · have c := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := 0)
        have d := (hd.const_smul (1-t)).add (c.const_smul t)
        rw [show fderiv ℝ (fun x => H (t,x)) 0 = _ from d.fderiv]
        exact invertibleOfInjective _ (mix_injective A Q hp ht)
    apply toBall
    have e : a 1 = fun x => poleChart (Q x) := by ext x <;> simp [a,H]
    have e' : a 0 = fun x => poleChart (J x) := by ext x <;> simp [a,H]
    rw [e,e'] at path
    exact (orthogonalRel Q).trans path.symm
  have sf (p) (h : p ∈ K) : ContDiffAt ℝ ∞ f p := by
    obtain ⟨t,x⟩ := p
    obtain ⟨_,hx⟩ := h
    change x = 0 at hx
    subst x
    exact contDiffAt_fst.prodMk (sm _ hs.self_of_nhds).1
  have inv (t) (ht : t ∈ I) : (fderiv ℝ f (t,0)).IsInvertible := by
    have a := hasFDerivAt_fst (𝕜 := ℝ) (p := (t,(0:E)))
    have b := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,(0:E)))
    have c := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := 0)
    have d := a.prodMk (((a.const_sub 1).smul (hd.comp (t,0) b)).add
      (a.smul (c.comp (t,0) b)))
    rw [show fderiv ℝ f (t,0) = _ from d.fderiv]
    apply invertibleOfInjective
    intro x y he
    have he1 := congrArg Prod.fst he
    refine Prod.ext (show x.1 = y.1 from he1) ?_
    apply mix_injective A Q hp ht
    simpa [h0] using congrArg Prod.snd he
  have ik : InjOn f K := by
    intro x hx y hy he
    have he1 := congrArg Prod.fst he
    exact Prod.ext (show x.1 = y.1 from he1) ((show x.2 = 0 from hx.2).trans
      (show y.2 = 0 from hy.2).symm)
  obtain ⟨U,oU,sU,iU⟩ := ik.exists_isOpen_superset kK
    (fun p h => (sf p h).continuousAt) (by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      change x = 0 at hx
      subst x
      obtain ⟨L,hL⟩ := inv t ht
      have h := sf (t,0) ⟨ht,rfl⟩
      have d : HasFDerivAt f (L : _ →L[ℝ] _) (t,0) :=
        hL.symm ▸ (h.differentiableAt (by simp)).hasFDerivAt
      let e := h.toOpenPartialHomeomorph f d (by simp)
      exact ⟨e.source,e.open_source.mem_nhds
        (h.mem_toOpenPartialHomeomorph_source d (by simp)),e.injOn⟩)
  let W := {p : ℝ × E | p ∈ U ∧ ContDiffAt ℝ ∞ H p ∧ ContDiffAt ℝ ∞ g p ∧
    (fderiv ℝ f p).IsInvertible ∧ H p ∈ ball 0 R}
  have sub : K ⊆ interior W := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x = 0 at hx
    subst x
    have hu := oU.eventually_mem (sU (show (t,(0:E)) ∈ K from ⟨ht,rfl⟩))
    have hf := sf (t,0) ⟨ht,rfl⟩
    have hc := (hf.fderiv_right (m := 0) (by simp)).continuousAt
    have hh := (sm (t,0) hs.self_of_nhds).1.continuousAt
    have hball : H (t,0) ∈ ball 0 R := by simpa [H,h0] using hR
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu, hc.tendsto.eventually (inv t ht).eventually_nhds,
      hh.preimage_mem_nhds (isOpen_ball.mem_nhds hball),
      (continuousAt_snd (p := (t,(0:E)))).tendsto.eventually hs] with p a b c d
    exact ⟨a,(sm p d).1,(sm p d).2,b,c⟩
  obtain ⟨u,v,_,ov,su,sv,suv⟩ := generalized_tube_lemma kI isCompact_singleton
    isOpen_interior sub
  obtain ⟨δ,hδ,hv⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (sv (mem_singleton (0:E))))
  let r := min δ (R/2)
  have hr : 0 < r := lt_min hδ (half_pos hR)
  have sr : I ×ˢ ball (0:E) r ⊆ interior W :=
    (Set.prod_mono su ((ball_subset_ball (min_le_left δ (R/2))).trans hv)).trans suv
  have iu : InjOn f (interior W) := iU.mono (fun _ h => (show _ ∈ W from interior_subset h).1)
  have hK : I ×ˢ closedBall (0:E) (r/2) ⊆ interior W :=
    (Set.prod_mono (Subset.refl I) (closedBall_subset_ball (half_lt_self hr))).trans sr
  obtain ⟨V,hV,cV,sV,eV⟩ := pushVelocity f g isOpen_interior iu
    (kI.prod (isCompact_closedBall _ _)) hK (by
      intro p h
      obtain ⟨_,a,b,c,_⟩ := show p ∈ W from interior_subset h
      exact ⟨contDiffAt_fst.prodMk a,c,b⟩)
  refine ⟨Q,r,H,V,hr,lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR),
    ?_,by simp [H],hV,cV,sV.trans ?_,?_⟩
  · intro t ht
    refine ⟨by simp [H,h0],?_,?_⟩
    · intro x hx y hy he
      have e := iu (sr (show (t,x) ∈ _ from ⟨ht,hx⟩)) (sr (show (t,y) ∈ _ from ⟨ht,hy⟩))
        (show f (t,x) = f (t,y) from Prod.ext rfl he)
      exact (Prod.mk.inj e).2
    intro x hx
    obtain ⟨_,a,_,c,d⟩ := show (t,x) ∈ W from interior_subset (sr ⟨ht,hx⟩)
    refine ⟨d,?_,?_⟩
    · filter_upwards [isOpen_interior.eventually_mem (sr (show (t,x) ∈ _ from ⟨ht,hx⟩))] with q hq
      exact (show q ∈ W from interior_subset hq).2.1
    let L := fderiv ℝ (fun y => H (t,y)) x
    have dl : HasFDerivAt (fun y => H (t,y)) L x :=
      ((a.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt
    have df := ((contDiffAt_fst.prodMk a).differentiableAt (by simp)).hasFDerivAt
    have eq := (df.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id _))).unique
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk dl)
    apply ContinuousLinearMap.IsInvertible.bijective
    apply invertibleOfInjective
    intro y z he
    have e := DFunLike.congr_fun eq y
    have e' := DFunLike.congr_fun eq z
    have yz : fderiv ℝ f (t,x) (0,y) = fderiv ℝ f (t,x) (0,z) :=
      e.trans ((show ((0:ℝ),L y) = (0,L z) from Prod.ext rfl he).trans e'.symm)
    exact (Prod.mk.inj (c.bijective.1 yz)).2
  · rintro _ ⟨p,hp',rfl⟩
    exact ⟨mem_univ _,(show p ∈ W from interior_subset hp').2.2.2.2⟩
  · intro t ht x hx
    rw [show V (t,H (t,x)) = g (t,x) from eV (t,x) ⟨ht,hx⟩]
    simpa [H,g,sub_eq_neg_add,Pi.add_def] using
      ((((hasDerivAt_id' t).const_sub 1).smul_const (J x)).add
        ((hasDerivAt_id' t).smul_const (Q x)))

theorem chartRescale : chartRescaleType := by
  intro E _ _ _ _ J A h0 hs hd
  exact ⟨fun R hR => (deformation J A h0 hs hd R hR).1,
    (deformation J A h0 hs hd 1 zero_lt_one).2⟩

end
end JointTopology.ChartRescale
