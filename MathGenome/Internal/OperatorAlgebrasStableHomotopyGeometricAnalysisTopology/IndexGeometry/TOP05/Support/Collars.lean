import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Embedding
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 Set IndexGeometry.TOP05.CollarSpec
namespace IndexGeometry.TOP05.Collars

theorem collars : CollarSpec.collars :=
  fun W => SmoothManifolds.Collars.collar_exists W.presentation

theorem rounding : CollarSpec.rounding := by
  intro ε h
  let d := fun x : ℝ => ε^2 - x^2
  let q := fun x : ℝ => x^2 + d x * Real.smoothTransition (d x)
  have inside (x : ℝ) (hx : |x| < ε) : x^2 < q x ∧ q x ≤ ε^2 := by
    have hd : 0 < d x := by unfold d; nlinarith [sq_abs x, abs_nonneg x]
    unfold q
    exact ⟨lt_add_of_pos_right _ (mul_pos hd (Real.smoothTransition.pos_of_pos hd)),
      by nlinarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (d x)) hd.le,
        show d x = ε^2 - x^2 from rfl]⟩
  have outside (x : ℝ) (hx : ε ≤ |x|) : q x = x^2 := by
    have hd : d x ≤ 0 := by unfold d; nlinarith [sq_abs x]
    simp [q, Real.smoothTransition.zero_of_nonpos hd]
  have pos (x : ℝ) : 0 < q x := by
    rcases lt_or_ge |x| ε with h'|h'
    · exact (sq_nonneg x).trans_lt (inside x h').1
    rw [outside x h']
    nlinarith [sq_abs x]
  refine ⟨fun x => Real.sqrt (q x), ?_, ?_, ?_⟩
  · have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
    exact ((contDiff_id.pow 2).add (hd.mul (Real.smoothTransition.contDiff.comp hd))).sqrt
      (fun x => (pos x).ne')
  · intro x hx
    dsimp only
    rw [outside x hx, Real.sqrt_sq_eq_abs]
  · intro x hx
    obtain ⟨hl,hu⟩ := inside x hx
    constructor <;> nlinarith [Real.sq_sqrt (pos x).le, sq_abs x, Real.sqrt_nonneg (q x)]

theorem regular_of_recovery {M : Manifold} [CompactSpace M]
    {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : M → V} {g : M → U} (hf : ContMDiff M.model 𝓘(ℝ,V) ∞ f)
    (hg : Regular M g) (L : V →L[ℝ] U) (h : ∀ x, L (f x) = g x) :
    Regular M f := by
  have eq : L ∘ f = g := funext h
  subst g
  refine ⟨hf, (hf.continuous.isClosedEmbedding ?_).isEmbedding, ?_⟩
  · intro x y e
    exact hg.2.1.injective (congrArg L e)
  · intro x
    have hd := hg.2.2 x
    rw [mfderiv_comp x (L.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (hf.mdifferentiable (by simp) _)] at hd
    intro a b e
    apply hd
    simp only [ContinuousLinearMap.comp_apply, e]

theorem rotation : CollarSpec.rotation := by
  intro M _ n m u v hu hv
  refine ⟨⟨?_, ?_⟩, by simp [rotate], by simp [rotate]⟩
  · have C : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (Real.pi*t/2)) := by fun_prop
    have S : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (Real.pi*t/2)) := by fun_prop
    exact ((C.comp_contMDiff contMDiff_fst |>.smul (hu.1.comp contMDiff_snd)).prodMk_space
      (S.comp_contMDiff contMDiff_fst |>.smul (hv.1.comp contMDiff_snd))).contMDiffOn
  · intro t _
    let a := Real.cos (Real.pi*t/2)
    let b := Real.sin (Real.pi*t/2)
    have hf : ContMDiff M.model 𝓘(ℝ,E n × E m) ∞ (rotate M u v t) :=
      ((contMDiff_const (I' := 𝓘(ℝ)) (c := a)).smul hu.1).prodMk_space
        ((contMDiff_const (I' := 𝓘(ℝ)) (c := b)).smul hv.1)
    by_cases h : a = 0
    · have hb : b ≠ 0 := by
        have eq : b^2 + a^2 = 1 := Real.sin_sq_add_cos_sq _
        intro e
        simp [e,h] at eq
      apply regular_of_recovery hf hv (b⁻¹ • ContinuousLinearMap.snd ℝ (E n) (E m))
      intro x
      exact inv_smul_smul₀ hb (v x)
    · apply regular_of_recovery hf hu (a⁻¹ • ContinuousLinearMap.fst ℝ (E n) (E m))
      intro x
      exact inv_smul_smul₀ h (u x)

def blend {n : ℕ} (s : ℝ) (u v : E n) : E n × E n :=
  (u + s • (v - u), (1-s) • (s • (v-u)))

theorem blend_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E n × E n => blend p.1 p.2.1 p.2.2) := by
  unfold blend
  fun_prop

theorem blend_regular {M : Manifold} [CompactSpace M] {n : ℕ}
    (s : ℝ) {u v : M → E n} (hu : Regular M u) (hv : Regular M v) :
    Regular M (fun x => blend s (u x) (v x)) := by
  have hf : ContMDiff M.model 𝓘(ℝ,E n × E n) ∞ (fun x => blend s (u x) (v x)) :=
    (blend_smooth n).comp_contMDiff
      ((contMDiff_const (c := s)).prodMk_space (hu.1.prodMk_space hv.1))
  by_cases hs : s = 1
  · apply regular_of_recovery hf hv (ContinuousLinearMap.fst ℝ (E n) (E n))
    intro x
    simp [hs, blend]
  · apply regular_of_recovery hf hu (ContinuousLinearMap.fst ℝ (E n) (E n) -
      (1-s)⁻¹ • ContinuousLinearMap.snd ℝ (E n) (E n))
    intro x
    simp [blend, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hs))]

theorem relative : CollarSpec.relative := by
  intro M _ n u v hu hv h₀ h₁
  refine ⟨fun s t x => blend s (u t x) (v t x), ?_, ?_, ?_, ?_⟩
  · have h := hu.1.prodMk_space hv.1
    have hs : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod M.model)) 𝓘(ℝ,E n × E n) ∞
        ((fun p : ℝ × M => (u p.1 p.2, v p.1 p.2)) ∘ Prod.snd)
        (Icc (0:ℝ) 1 ×ˢ (Icc 0 1 ×ˢ univ)) :=
      h.comp contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
    exact (blend_smooth n).contMDiff.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk_space hs)
  · intro s _
    refine ⟨?_, fun t ht => blend_regular s (hu.2 t ht) (hv.2 t ht)⟩
    exact (blend_smooth n).contMDiff.comp_contMDiffOn
      ((contMDiff_const (c := s)).contMDiffOn.prodMk_space
        (hu.1.prodMk_space hv.1))
  · intro t x
    simp [blend]
  · intro s x
    simp [blend, h₀, h₁]

open scoped Topology
variable {W : Manifold} {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem immersion_of_local_recovery {f : W → V} {g : W → U} {x : W}
    (hf : ContMDiff W.model 𝓘(ℝ,V) ∞ f)
    (hg : Function.Injective (mfderiv W.model 𝓘(ℝ,U) g x))
    (p : V → U) (hp : DifferentiableAt ℝ p (f x)) (he : g =ᶠ[𝓝 x] p ∘ f) :
    Function.Injective (mfderiv W.model 𝓘(ℝ,V) f x) := by
  rw [he.mfderiv_eq, mfderiv_comp x hp.mdifferentiableAt (hf.mdifferentiable (by simp) x)] at hg
  intro a b h
  apply hg
  simp only [ContinuousLinearMap.comp_apply, h]

/-- Preserve a given map on the zero region and use an auxiliary
embedding to separate all other points and tangent vectors. -/
theorem extend_regular [CompactSpace W] {u : W → U} {j : W → V} {ρ : W → ℝ}
    (hu : ContMDiff W.model 𝓘(ℝ,U) ∞ u) (hj : Regular W j)
    (hr : ContMDiff W.model 𝓘(ℝ) ∞ ρ) (hi : InjOn u {x | ρ x = 0})
    (hd : ∀ x, ρ x = 0 → Function.Injective (mfderiv W.model 𝓘(ℝ,U) u x)) :
    Regular W (fun x => (u x, ρ x, ρ x • j x)) := by
  have hf : ContMDiff W.model 𝓘(ℝ,U × ℝ × V) ∞ (fun x => (u x, ρ x, ρ x • j x)) :=
    hu.prodMk_space (hr.prodMk_space (hr.smul hj.1))
  refine ⟨hf, (hf.continuous.isClosedEmbedding ?_).isEmbedding, ?_⟩
  · intro x y e
    change (u x, ρ x, ρ x • j x) = (u y, ρ y, ρ y • j y) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨eu,er,ej⟩ := e
    by_cases h : ρ x = 0
    · exact hi h (er.symm.trans h) eu
    rw [← er] at ej
    apply hj.2.1.injective
    simpa only [inv_smul_smul₀ h] using congrArg (fun z : V => (ρ x)⁻¹ • z) ej
  · intro x
    by_cases h : ρ x = 0
    · exact immersion_of_local_recovery hf (hd x h) Prod.fst differentiableAt_fst
        (Filter.EventuallyEq.rfl)
    refine immersion_of_local_recovery hf (hj.2.2 x)
      (fun z => z.2.1⁻¹ • z.2.2) ?_ ?_
    · have hn : (u x, ρ x, ρ x • j x).2.1 ≠ 0 := h
      fun_prop (disch := exact hn)
    · filter_upwards [hr.continuous.continuousAt.eventually_ne h] with y hy
      exact (inv_smul_smul₀ hy (j y)).symm

/-- Extend a map defined near a closed set, maintaining a convex range constraint
away from it. The larger closed neighborhood ensures agreement of germs. -/
theorem extend_convex [CompactSpace W] {K O : Set W} (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O) {f : W → U}
    (hf : ContMDiffOn W.model 𝓘(ℝ,U) ∞ f O)
    {D : Set U} (hc : Convex ℝ D) (hne : D.Nonempty)
    (hD : ∀ x ∈ O, x ∉ K → f x ∈ D) :
    ∃ g : W → U, ContMDiff W.model 𝓘(ℝ,U) ∞ g ∧
      (∀ x ∈ K, g =ᶠ[𝓝 x] f) ∧ ∀ x, x ∉ K → g x ∈ D := by
  classical
  obtain ⟨A, ha, hk, ho, _⟩ := exists_open_between_and_isCompact_closure hK.isCompact hO hKO
  let t : W → Set U := fun x => if x ∈ closure A then {f x} else D
  have convex : ∀ x, Convex ℝ (t x) := by
    intro x
    unfold t
    split
    · exact convex_singleton _
    · exact hc
  have loc : ∀ x : W, ∃ S ∈ 𝓝 x, ∃ u : W → U,
      ContMDiffOn W.model 𝓘(ℝ,U) ∞ u S ∧ ∀ y ∈ S, u y ∈ t y := by
    intro x
    by_cases hx : x ∈ closure A
    · refine ⟨O, hO.mem_nhds (ho hx), f, hf, ?_⟩
      intro y hy
      unfold t
      split
      · exact rfl
      · exact hD y hy (fun h => by exact ‹y ∉ closure A› (subset_closure (hk h)))
    · obtain ⟨z,hz⟩ := hne
      refine ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx, fun _ => z,
        contMDiff_const.contMDiffOn, fun y hy => ?_⟩
      simpa only [t, ite_eq_right (show y ∉ closure A from hy)] using hz
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local W.model convex loc
  refine ⟨g, g.contMDiff, ?_, ?_⟩
  · intro x hx
    filter_upwards [ha.mem_nhds (hk hx)] with y hy
    simpa [t, subset_closure hy] using hg y
  · intro x hx
    by_cases h : x ∈ closure A
    · have e : g x = f x := by simpa [t,h] using hg x
      rw [e]
      exact hD x (ho h) hx
    simpa [t,h] using hg x

theorem stabilize_on_closed [CompactSpace W] {K O : Set W} (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O) {f : W → U}
    (hf : ContMDiffOn W.model 𝓘(ℝ,U) ∞ f O)
    {D : Set U} (hc : Convex ℝ D) (hne : D.Nonempty)
    (hD : ∀ x ∈ O, x ∉ K → f x ∈ D) (hi : InjOn f K)
    (hd : ∀ x ∈ K, Function.Injective (mfderiv W.model 𝓘(ℝ,U) f x)) :
    ∃ (k : ℕ) (F : W → U × ℝ × E k), Regular W F ∧
      (∀ x ∈ K, F x = (f x, 0, 0)) ∧ ∀ x, x ∉ K → (F x).1 ∈ D := by
  obtain ⟨g,hg,he,hr⟩ := extend_convex hK hO hKO hf hc hne hD
  obtain ⟨ρ,hs,hρ,_⟩ := hK.isOpen_compl.exists_contMDiff_support_eq (n := ⊤) W.model
  obtain ⟨k,j,hj,hj',hj''⟩ := IndexGeometry.GEO12.Support.existsEuclideanEmbedding W
  have zero (x : W) : ρ x = 0 ↔ x ∈ K := by
    simpa [Function.mem_support] using not_congr (show x ∈ Function.support ρ ↔ x ∈ Kᶜ by rw [hs])
  refine ⟨k, fun x => (g x, ρ x, ρ x • j x),
    extend_regular hg ⟨hj,hj'.isEmbedding,hj''⟩ hρ ?_ ?_, ?_, hr⟩
  · intro x hx y hy eq
    have a := (zero x).mp hx
    have b := (zero y).mp hy
    exact hi a b ((he x a).eq_of_nhds.symm.trans (eq.trans (he y b).eq_of_nhds))
  · intro x hx
    have a := (zero x).mp hx
    rw [(he x a).mfderiv_eq]
    intro u v huv
    exact hd x a huv
  · intro x hx
    simp [(zero x).mpr hx, (he x hx).eq_of_nhds]

/-- Reorder the stabilization so the height remains the last coordinate. -/
theorem stabilize_height [CompactSpace W] {K O : Set W} (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O) {n : ℕ} {f : W → E n × ℝ}
    (hf : ContMDiffOn W.model 𝓘(ℝ,E n × ℝ) ∞ f O)
    (hD : ∀ x ∈ O, x ∉ K → (f x).2 ∈ Ioo 0 1) (hi : InjOn f K)
    (hd : ∀ x ∈ K, Function.Injective (mfderiv W.model 𝓘(ℝ,E n × ℝ) f x)) :
    ∃ (k : ℕ) (F : W → E n × E k × ℝ), Regular W F ∧
      (∀ x ∈ K, F x = ((f x).1, 0, (f x).2)) ∧ ∀ x, x ∉ K → (F x).2.2 ∈ Ioo 0 1 := by
  obtain ⟨m,G,hG,he,ho⟩ := stabilize_on_closed hK hO hKO hf
    ((convex_univ : Convex ℝ (univ : Set (E n))).prod (convex_Ioo (0:ℝ) 1))
    ⟨(0,1/2), trivial, by norm_num, by norm_num⟩
    (fun x hx hy => ⟨trivial,hD x hx hy⟩) hi hd
  let k := Module.finrank ℝ (ℝ × E m)
  let e : (ℝ × E m) ≃L[ℝ] E k :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let P := fun z : (E n × ℝ) × ℝ × E m => (z.1.1, e z.2, z.1.2)
  let L : (E n × E k × ℝ) →L[ℝ] (E n × ℝ) × ℝ × E m :=
    let a := ContinuousLinearMap.fst ℝ (E n) (E k × ℝ)
    let b := ContinuousLinearMap.snd ℝ (E n) (E k × ℝ)
    (a.prod ((ContinuousLinearMap.snd ℝ (E k) ℝ).comp b)).prod
      (e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ (E k) ℝ).comp b))
  have hp : ContDiff ℝ ∞ P := by unfold P; fun_prop
  refine ⟨k, P ∘ G, regular_of_recovery (hp.comp_contMDiff hG.1) hG L ?_, ?_, fun x hx => (ho x hx).2⟩
  · intro x
    exact Prod.ext rfl (e.symm_apply_apply (G x).2)
  · intro x hx
    simp only [Function.comp_apply, he x hx, P]
    exact congrArg (fun v => ((f x).1, v, (f x).2)) (map_zero e)

theorem tangent_stabilization {n k : ℕ} {f : W → E n × ℝ}
    {F : W → E n × E k × ℝ} {x : W}
    (hf : ContMDiffAt W.model 𝓘(ℝ,E n × ℝ) ∞ f x)
    (he : F =ᶠ[𝓝 x] fun w => ((f w).1, 0, (f w).2))
    {S : Set (E n)} (ht : tangents W f x = S ×ˢ univ) :
    tangents W F x = S ×ˢ ({0} ×ˢ univ) := by
  let L : (E n × ℝ) →L[ℝ] E n × E k × ℝ :=
    (ContinuousLinearMap.fst ℝ (E n) ℝ).prod
      ((0 : (E n × ℝ) →L[ℝ] E k).prod (ContinuousLinearMap.snd ℝ (E n) ℝ))
  change F =ᶠ[𝓝 x] L ∘ f at he
  have eq : tangents W F x = L '' tangents W f x := by
    unfold tangents
    rw [he.mfderiv_eq, mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hf.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_, ⟨v,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
  rw [eq, ht]
  ext ⟨a,b,c⟩
  constructor
  · rintro ⟨⟨u,v⟩,hu,h⟩
    rw [← h]
    exact ⟨hu.1,rfl,trivial⟩
  · rintro ⟨ha,hb,_⟩
    change b = 0 at hb
    subst b
    exact ⟨(a,c),⟨ha,trivial⟩,rfl⟩

open SmoothManifolds.CollarData

theorem uniform_width [CompactSpace W] (c : Collar W)
    {A : Set W} (ha : IsOpen A) (h : Boundary W ⊆ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : Boundary W) (t : CollarTime),
      t.val < δ → atTime c q t ∈ A := by
  have hb : IsClosed (Boundary W) := SmoothManifolds.isClosed_intrinsicBoundary W.presentation
  let : CompactSpace (Boundary W) := isCompact_iff_compactSpace.mp hb.isCompact
  let F : Boundary W × CollarTime → W := fun p => (c.toHomeomorph p).val
  have hc : Continuous F := continuous_subtype_val.comp c.toHomeomorph.continuous
  have hz : (univ : Set (Boundary W)) ×ˢ {timeZero} ⊆ F ⁻¹' A := by
    rintro ⟨q,t⟩ ⟨_,ht⟩
    change t = timeZero at ht
    subst t
    change (c.toHomeomorph (q,timeZero)).val ∈ A
    rw [c.zero_section]
    exact h q.property
  obtain ⟨u,v,_,hv,hu,hz',hp⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ha.preimage hc) hz
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hv timeZero (hz' rfl)
  refine ⟨δ,hδ,fun q t ht => hp ⟨hu trivial,hd ?_⟩⟩
  change dist t.val (0:ℝ) < δ
  simpa [Real.dist_eq, abs_of_nonneg t.property.1] using ht

/-- A smooth embedded open collar with interior height extends globally,
preserving all tangent images on a uniform shorter collar. -/
theorem extend_collar [CompactSpace W] (c : Collar W)
    {O : Set W} (hO : IsOpen O) (hb : Boundary W ⊆ O) {n : ℕ} {f : W → E n × ℝ}
    (hf : ContMDiffOn W.model 𝓘(ℝ,E n × ℝ) ∞ f O)
    (hD : ∀ x ∈ O, x ∉ Boundary W → (f x).2 ∈ Ioo 0 1) (hi : InjOn f O)
    (hd : ∀ x ∈ O, Function.Injective (mfderiv W.model 𝓘(ℝ,E n × ℝ) f x)) :
    ∃ (k : ℕ) (F : W → E n × E k × ℝ) (δ : ℝ), 0 < δ ∧ Regular W F ∧
      (∀ x, x ∉ Boundary W → (F x).2.2 ∈ Ioo 0 1) ∧
      ∀ (q : Boundary W) (t : CollarTime), t.val < δ →
        let x := atTime c q t
        x ∈ O ∧ F x = ((f x).1, 0, (f x).2) ∧
        ∀ S : Set (E n), tangents W f x = S ×ˢ univ →
          tangents W F x = S ×ˢ ({0} ×ˢ univ) := by
  have closed : IsClosed (Boundary W) := SmoothManifolds.isClosed_intrinsicBoundary W.presentation
  obtain ⟨A,ha,hba,hc,_⟩ := exists_open_between_and_isCompact_closure closed.isCompact hO hb
  obtain ⟨k,F,hF,he,hh⟩ := stabilize_height isClosed_closure hO hc hf
    (fun x hx h => hD x hx (fun b => h (subset_closure (hba b))))
    (hi.mono hc) (fun x hx => hd x (hc hx))
  obtain ⟨δ,hδ,hw⟩ := uniform_width c ha hba
  refine ⟨k,F,δ,hδ,hF,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ closure A
    · rw [he x h]
      exact hD x (hc h) hx
    exact hh x h
  · intro q t ht
    have h := hw q t ht
    have ho := hc (subset_closure h)
    refine ⟨ho,he _ (subset_closure h),fun S hs =>
      tangent_stabilization (hf.contMDiffAt (hO.mem_nhds ho)) ?_ hs⟩
    filter_upwards [ha.mem_nhds h] with y hy
    exact he y (subset_closure hy)

open SmoothManifolds.ModelData Filter

variable {M : Manifold}

theorem smooth_lift {d : ℕ} (hm : Closed M) (hd : M.dim = d)
    {g : M → Euclidean d} {x : M} (hg : ContMDiffAt M.model 𝓘(ℝ,Euclidean d) ∞ g x)
    (hi : Function.Injective (mfderiv M.model 𝓘(ℝ,Euclidean d) g x))
    {p : W → M} {w : W} (hp : ContinuousAt p w) (hx : p w = x)
    (hs : ContMDiffAt W.model 𝓘(ℝ,Euclidean d) ∞ (g ∘ p) w) :
    ContMDiffAt W.model M.model ∞ p w := by
  subst x
  let x := p w
  let e := extChartAt M.model x
  have hin : M.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ M.model.boundary M
    rw [hm.2]
    simp
  have hn : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hin)
  have he : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt hn
  have hleft : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  let f : Euclidean M.dim → Euclidean d := g ∘ e.symm
  have hf : ContDiffAt ℝ ∞ f (e x) := (hg.comp_of_eq he hleft).contDiffAt
  have inj : Function.Injective (fderiv ℝ f (e x)) := by
    have h : Function.Injective (mfderiv 𝓘(ℝ,Euclidean M.dim) 𝓘(ℝ,Euclidean d) f (e x)) := by
      unfold f
      rw [mfderiv_comp_of_eq (hg.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp)) hleft]
      have hgi : Function.Injective (mfderiv M.model 𝓘(ℝ,Euclidean d) g (e.symm (e x))) := by rw [hleft]; exact hi
      apply hgi.comp
      rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hin),
        mfderivWithin_range_extChartAt_symm]
      exact Function.injective_id
    rw [mfderiv_eq_fderiv] at h
    exact h
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f (e x)).toLinearMap) (by simp [Euclidean,hd])).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hL : HasFDerivAt f L.toContinuousLinearMap (e x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let b := hf.toOpenPartialHomeomorph f hL h0
  have hb : ContMDiffAt 𝓘(ℝ,Euclidean d) 𝓘(ℝ,Euclidean M.dim) ∞ b.symm (f (e x)) :=
    (hf.to_localInverse hL h0).contMDiffAt
  have heq : (g ∘ p) w = f (e x) := by change g x = g (e.symm (e x)); rw [hleft]
  have hbs := hb.comp_of_eq hs heq
  have eq : b.symm ∘ (g ∘ p) =ᶠ[𝓝 w] e ∘ p := by
    have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
    have hdom : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
    have hbdom : b.source ∈ 𝓝 (e x) :=
      b.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hL h0)
    filter_upwards [hp.preimage_mem_nhds hdom, hp.preimage_mem_nhds (hc.preimage_mem_nhds hbdom)]
      with y hy hy'
    change b.symm (g (p y)) = e (p y)
    have hfy : b (e (p y)) = g (p y) := congrArg g (e.left_inv hy)
    rw [← hfy]
    exact b.left_inv hy'
  apply (he.comp w (hbs.congr_of_eventuallyEq eq.symm)).congr_of_eventuallyEq
  filter_upwards [hp.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) x)] with y hy
  exact (e.left_inv hy).symm

open SmoothManifolds.AtlasData

abbrev CSpace (W : Manifold) := ModelSpace W.dim W.kind
abbrev Chart (W : Manifold) := ModelChart W.dim W.kind W.carrier
abbrev Horiz (W : Manifold) := Euclidean (W.dim - 1)

def horizontal (a : Face M W) (e : Chart W) (x : M) : Horiz W :=
  fun i => (e (a.incl x).val).val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩

def joinTime {d : ℕ} (p : Euclidean d × ℝ) : Euclidean (d+1) := Fin.snoc p.1 p.2

theorem joinTime_smooth (d : ℕ) : ContDiff ℝ ∞ (@joinTime d) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simp only [joinTime, Fin.snoc_last]; fun_prop
  | cast i => simp only [joinTime, Fin.snoc_castSucc]; fun_prop

theorem recover_diff {f : W → V} {g : W → U} {x : W}
    (hf : ContMDiffAt W.model 𝓘(ℝ,V) ∞ f x)
    (hg : Function.Injective (mfderiv W.model 𝓘(ℝ,U) g x))
    (p : V → U) (hp : ContDiffAt ℝ ∞ p (f x)) (he : g =ᶠ[𝓝 x] p ∘ f) :
    Function.Injective (mfderiv W.model 𝓘(ℝ,V) f x) := by
  rw [he.mfderiv_eq, mfderiv_comp x (hp.differentiableAt (by simp)).mdifferentiableAt
    (hf.mdifferentiableAt (by simp))] at hg
  intro a b h
  apply hg
  simp only [ContinuousLinearMap.comp_apply, h]

theorem ext_value (z y : W) :
    extChartAt W.model z y = (chartAt (CSpace W) z y).val :=
  W.inclusion _

theorem horizontal_regular (a : Face M W) (c : Collar W) (x : M) :
    let e := chartAt (CSpace W) (a.incl x).val
    ContMDiffAt M.model 𝓘(ℝ,Horiz W) ∞ (horizontal a e) x ∧
    Function.Injective (mfderiv M.model 𝓘(ℝ,Horiz W) (horizontal a e) x) := by
  let z := (a.incl x).val
  let e := chartAt (CSpace W) z
  let i := fun y => (a.incl y).val
  have hsm : ContMDiffAt M.model 𝓘(ℝ,Euclidean W.dim) ∞ (extChartAt W.model z ∘ i) x :=
    contMDiffAt_extChartAt.comp x (a.embed.1.1 x)
  have hs : ContMDiffAt M.model 𝓘(ℝ,Horiz W) ∞ (horizontal a e) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have hh := contMDiffAt_pi_module_iff.mp hsm (⟨j.val,lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩ : Fin W.dim)
    simp only [Function.comp_apply,ext_value] at hh
    exact hh
  refine ⟨hs,?_⟩
  have he := W.compatible (chart_mem_atlas (CSpace W) z)
  have hz : (c.toHomeomorph (a.incl x,timeZero)).val ∈ e.source := by
    rw [c.zero_section]; exact mem_chart_source _ _
  obtain ⟨D,hD,hd,F,hF,hEq⟩ := c.smooth_forward e e he he (a.incl x,timeZero)
    (mem_chart_source _ _) hz
  let b : Horiz W → Euclidean (W.dim-1+1) := fun y => joinTime (y,0)
  have hb : ContDiff ℝ ∞ b := (joinTime_smooth _).comp (contDiff_id.prodMk contDiff_const)
  have hi : Function.Injective (mfderiv M.model 𝓘(ℝ,Euclidean W.dim) (extChartAt W.model z ∘ i) x) := by
    rw [mfderiv_comp x (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp))
      ((a.embed.1.1 x).mdifferentiableAt (by simp)), mfderiv_extChartAt_self]
    exact a.embed.1.2 x
  change b (horizontal a e x) ∈ D at hd
  apply recover_diff hs hi (F ∘ b) ((hF.contDiffAt (hD.mem_nhds hd)).comp _ hb.contDiffAt)
  have hinc : Continuous a.incl := a.embed.2.continuous.subtype_mk _
  have hpair : Continuous (fun y => (a.incl y,timeZero)) := hinc.prodMk continuous_const
  filter_upwards [hpair.continuousAt.eventually hEq] with y hy
  change F (b (horizontal a e y)) = (e (c.toHomeomorph (a.incl y,timeZero)).val).val at hy
  rw [c.zero_section] at hy
  exact (ext_value z (i y)).trans hy.symm

def collarTuple (a : Face M W) (p : W → M) (τ : W → CollarTime) (w : W) :
    CollarSource W.presentation := (a.incl (p w),τ w)

theorem tuple_regular (c : Collar W) {w : W}
    (r : W → CollarSource W.presentation) (hr : ContinuousAt r w)
    (heq : ∀ᶠ y in 𝓝 w, (c.toHomeomorph (r y)).val = y) :
    let e := chartAt (CSpace W) (r w).1.val
    let H := collarCoordinates e ∘ r
    ContMDiffAt W.model 𝓘(ℝ,Euclidean (W.dim-1+1)) ∞ H w ∧
    Function.Injective (mfderiv W.model 𝓘(ℝ,Euclidean (W.dim-1+1)) H w) := by
  let e := chartAt (CSpace W) (r w).1.val
  let d := chartAt (CSpace W) w
  let H := collarCoordinates e ∘ r
  let q := c.toHomeomorph ∘ r
  have hq : ContinuousAt q w := c.toHomeomorph.continuous.continuousAt.comp hr
  have hw : (c.toHomeomorph (r w)).val = w := heq.self_of_nhds
  have hd := W.compatible (chart_mem_atlas (CSpace W) w)
  have he := W.compatible (chart_mem_atlas (CSpace W) (r w).1.val)
  have hw' : (c.toHomeomorph (r w)).val ∈ d.source := hw.symm ▸ mem_chart_source _ _
  obtain ⟨A,ha,hwA,F,hF,heF⟩ := c.smooth_inverse d e hd he (c.toHomeomorph (r w))
    hw' (by rw [c.toHomeomorph.symm_apply_apply]; exact mem_chart_source _ _)
  dsimp only at hwA
  rw [hw] at hwA
  have hc : ContMDiffAt W.model 𝓘(ℝ,Euclidean W.dim) ∞ (extChartAt W.model w) w :=
    contMDiffAt_extChartAt
  have hf : ContDiffAt ℝ ∞ F (extChartAt W.model w w) := by
    rw [ext_value]; exact hF.contDiffAt (ha.mem_nhds hwA)
  have hH : ContMDiffAt W.model 𝓘(ℝ,Euclidean (W.dim-1+1)) ∞ H w := by
    apply (hf.contMDiffAt.comp w hc).congr_of_eventuallyEq
    filter_upwards [hq.eventually heF,heq] with y hy ey
    change F (d (c.toHomeomorph (r y)).val).val =
      collarCoordinates e (c.toHomeomorph.symm (c.toHomeomorph (r y))) at hy
    rw [c.toHomeomorph.symm_apply_apply,ey] at hy
    rw [Function.comp_apply,ext_value]
    exact hy.symm
  refine ⟨hH,?_⟩
  obtain ⟨B,hb,hwB,G,hG,heG⟩ := c.smooth_forward e d he hd (r w) (mem_chart_source _ _) hw'
  have hi : Function.Injective (mfderiv W.model 𝓘(ℝ,Euclidean W.dim)
      (extChartAt W.model w) w) := by rw [mfderiv_extChartAt_self]; exact Function.injective_id
  apply recover_diff hH hi G (hG.contDiffAt (hb.mem_nhds hwB))
  filter_upwards [hr.eventually heG,heq] with y hy ey
  change G (H y) = (d (c.toHomeomorph (r y)).val).val at hy
  rw [ey] at hy
  exact (ext_value w y).trans hy.symm

theorem product_derivative {p : W → M} {t : W → ℝ} {w : W}
    (hp : ContMDiffAt W.model M.model ∞ p w)
    (ht : ContMDiffAt W.model 𝓘(ℝ) ∞ t w)
    {g : M → V} (hg : ContMDiffAt M.model 𝓘(ℝ,V) ∞ g (p w))
    (h : Function.Injective (mfderiv W.model 𝓘(ℝ,V × ℝ)
      (fun y => (g (p y), t y)) w)) :
    Function.Injective (fun v : Tangent W w =>
      (mfderiv W.model M.model p w v, (mfderiv W.model 𝓘(ℝ) t w v : ℝ))) := by
  let P := fun y => (p y, t y)
  let G : M × ℝ → V × ℝ := fun z => (g z.1,z.2)
  have hG : ContMDiffAt (M.model.prod 𝓘(ℝ)) 𝓘(ℝ,V × ℝ) ∞ G (P w) :=
    (hg.comp (P w) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  change Function.Injective (mfderiv W.model 𝓘(ℝ,V × ℝ) (G ∘ P) w) at h
  rw [mfderiv_comp w (hG.mdifferentiableAt (by simp))
    ((hp.prodMk ht).mdifferentiableAt (by simp))] at h
  unfold P at h
  rw [mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))] at h
  intro v u e
  apply h
  exact congrArg (mfderiv (M.model.prod 𝓘(ℝ)) 𝓘(ℝ,V × ℝ) G (P w)) e

theorem marking_regular (a : Face M W) (hm : Closed M) (c : Collar W)
    {w : W} {p : W → M} {τ : W → CollarTime}
    (hp : ContinuousAt p w) (ht : ContinuousAt τ w)
    (heq : ∀ᶠ y in 𝓝 w, atTime c (a.incl (p y)) (τ y) = y) :
    ContMDiffAt W.model M.model ∞ p w ∧
    ContMDiffAt W.model 𝓘(ℝ) ∞ (fun y => (τ y).val) w ∧
    Function.Bijective (fun v : Tangent W w =>
      (mfderiv W.model M.model p w v, (mfderiv W.model 𝓘(ℝ) (fun y => (τ y).val) w v : ℝ))) := by
  have hinc : Continuous a.incl := a.embed.2.continuous.subtype_mk _
  let r := collarTuple a p τ
  have hr : ContinuousAt r w := (hinc.continuousAt.comp hp).prodMk ht
  let e := chartAt (CSpace W) (a.incl (p w)).val
  let g := horizontal a e
  let t := fun y => (τ y).val
  let H := fun y => (g (p y),t y)
  obtain ⟨hs,hi⟩ := tuple_regular c r hr heq
  change ContMDiffAt W.model 𝓘(ℝ,Euclidean (W.dim-1+1)) ∞ (joinTime ∘ H) w at hs
  change Function.Injective (mfderiv W.model 𝓘(ℝ,Euclidean (W.dim-1+1)) (joinTime ∘ H) w) at hi
  have hg : ContMDiffAt W.model 𝓘(ℝ,Horiz W) ∞ (g ∘ p) w := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have h := contMDiffAt_pi_module_iff.mp hs (Fin.castSucc i)
    simp only [Function.comp_apply,joinTime, Fin.snoc_castSucc] at h
    exact h
  have hτ : ContMDiffAt W.model 𝓘(ℝ) ∞ t w := by
    have h := contMDiffAt_pi_module_iff.mp hs (Fin.last _)
    simp only [Function.comp_apply,joinTime, Fin.snoc_last] at h
    exact h
  obtain ⟨hgs,hgi⟩ := horizontal_regular a c (p w)
  have hps := smooth_lift hm (by rw [a.dim]; simp) hgs hgi hp rfl hg
  refine ⟨hps,hτ,?_⟩
  have hHi : Function.Injective (mfderiv W.model 𝓘(ℝ,Horiz W × ℝ) H w) :=
    recover_diff (hg.prodMk_space hτ) hi joinTime (joinTime_smooth _).contDiffAt .rfl
  have hin := product_derivative hps hτ hgs hHi
  refine ⟨hin,?_⟩
  let L := (mfderiv W.model M.model p w).prod (mfderiv W.model 𝓘(ℝ) t w)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).mp hin
  change Module.finrank ℝ (Euclidean W.dim) = Module.finrank ℝ (Euclidean M.dim × ℝ)
  simp [Module.finrank_prod, Euclidean, a.dim]

theorem proj_diff {f : W → V} {x : W} (hf : ContMDiffAt W.model 𝓘(ℝ,V) ∞ f x)
    (L : V →L[ℝ] U) (v : Tangent W x) :
    (mfderiv W.model 𝓘(ℝ,U) (L ∘ f) x v : U) =
      L (mfderiv W.model 𝓘(ℝ,V) f x v) := by
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  rfl

theorem involution_diff {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hh : Function.Involutive h)
    (x : ℝ) : Function.Bijective (fderiv ℝ h x) := by
  have he : h ∘ h = id := funext hh
  have hi : Function.Injective (fderiv ℝ (h ∘ h) x) := by rw [he,fderiv_id]; exact Function.injective_id
  rw [fderiv_comp x (hs.differentiable (by simp) _) (hs.differentiable (by simp) _)] at hi
  have hin : Function.Injective (fderiv ℝ h x) := fun _ _ e => hi (congrArg (fderiv ℝ h (h x)) e)
  exact ⟨hin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ h x).toLinearMap) rfl).mp hin⟩

theorem local_end {w : W} {p : W → M} {τ : W → CollarTime}
    (a : Face M W) (hm : Closed M) (c : Collar W)
    (hp : ContinuousAt p w) (ht : ContinuousAt τ w)
    (heq : ∀ᶠ y in 𝓝 w, atTime c (a.incl (p y)) (τ y) = y)
    {u : M → V} (hu : Regular M u) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hh : Function.Involutive h)
    {f : W → V × ℝ} (he : ∀ᶠ y in 𝓝 w, f y = (u (p y), h (τ y).val)) :
    ContMDiffAt W.model 𝓘(ℝ,V × ℝ) ∞ f w ∧
    Function.Injective (mfderiv W.model 𝓘(ℝ,V × ℝ) f w) ∧
    tangents W f w = tangents M u (p w) ×ˢ univ := by
  obtain ⟨hP,hT,hb⟩ := marking_regular a hm c hp ht heq
  let t := fun y => (τ y).val
  have hf := ((hu.1 (p w)).comp w hP).prodMk_space ((hs.contMDiff _).comp w hT)
  have hf' : ContMDiffAt W.model 𝓘(ℝ,V × ℝ) ∞ f w := hf.congr_of_eventuallyEq he
  let D := mfderiv W.model M.model p w
  let T := mfderiv W.model 𝓘(ℝ) t w
  let A := mfderiv M.model 𝓘(ℝ,V) u (p w)
  let B := fderiv ℝ h (t w)
  have hb' : Function.Bijective B := involution_diff hs hh _
  have key (v : Tangent W w) : (mfderiv W.model 𝓘(ℝ,V × ℝ) f w v : V × ℝ) =
      ((A (D v) : V), B (T v)) := by
    apply Prod.ext
    · have eq : u ∘ p =ᶠ[𝓝 w] (ContinuousLinearMap.fst ℝ V ℝ) ∘ f := by
        filter_upwards [he] with y hy
        simp [hy]
      have z := proj_diff hf' (ContinuousLinearMap.fst ℝ V ℝ) v
      have q := eq.mfderiv_eq (I := W.model) (I' := 𝓘(ℝ,V))
      rw [mfderiv_comp w ((hu.1 _).mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))] at q
      exact z.symm.trans (congrArg (fun L => L v) q.symm)
    · have eq : h ∘ t =ᶠ[𝓝 w] (ContinuousLinearMap.snd ℝ V ℝ) ∘ f := by
        filter_upwards [he] with y hy
        simp [t,hy]
      have z := proj_diff hf' (ContinuousLinearMap.snd ℝ V ℝ) v
      have q := eq.mfderiv_eq (I := W.model) (I' := 𝓘(ℝ,ℝ))
      rw [mfderiv_comp w (hs.contMDiff.mdifferentiable (by simp) _)
        (hT.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at q
      exact z.symm.trans (congrArg (fun L => L v) q.symm)
  refine ⟨hf',?_,?_⟩
  · intro v v' eq
    have h := (key v).symm.trans (eq.trans (key v'))
    exact hb.1 (Prod.ext (hu.2.2 _ (congrArg Prod.fst h)) (hb'.1 (congrArg Prod.snd h)))
  · ext ⟨y,s⟩
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨⟨D v,congrArg Prod.fst ((key v).symm.trans hv)⟩,trivial⟩
    · rintro ⟨⟨z,hz⟩,_⟩
      obtain ⟨b,rfl⟩ := hb'.2 s
      obtain ⟨v,hv⟩ := hb.2 (z,b)
      have h1 : D v = z := congrArg Prod.fst hv
      have h2 : (T v : ℝ) = b := congrArg Prod.snd hv
      refine ⟨v,(key v).trans ?_⟩
      rw [h1,h2]
      exact Prod.ext hz rfl

def marked (a : Face M W) (c : Collar W) (z : M × CollarTime) :=
  atTime c (a.incl z.1) z.2

theorem marked_open (a : Face M W) (c : Collar W) :
    Topology.IsOpenEmbedding (marked a c) := by
  have h : Topology.IsOpenEmbedding a.incl :=
    ⟨a.embed.2.codRestrict _ (fun x => (a.incl x).property), a.clopen.isOpen⟩
  exact c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp
    (c.toHomeomorph.isOpenEmbedding.comp (h.prodMap Topology.IsOpenEmbedding.id))

theorem marked_local (a : Face M W) (hm : Closed M) (c : Collar W)
    {u : M → V} (hu : Regular M u) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hh : Function.Involutive h)
    {f : W → V × ℝ} (he : ∀ z, f (marked a c z) = (u z.1,h z.2.val))
    (z : M × CollarTime) :
    ContMDiffAt W.model 𝓘(ℝ,V × ℝ) ∞ f (marked a c z) ∧
    Function.Injective (mfderiv W.model 𝓘(ℝ,V × ℝ) f (marked a c z)) ∧
    tangents W f (marked a c z) = tangents M u z.1 ×ˢ univ := by
  let : Nonempty (M × CollarTime) := ⟨z⟩
  have hE := marked_open a c
  let e := hE.toOpenPartialHomeomorph (marked a c)
  have hz : marked a c z ∈ e.target := by
    rw [show e.target = range (marked a c) from hE.toOpenPartialHomeomorph_target _]
    exact mem_range_self _
  have hc := e.symm.continuousAt hz
  have eq : ∀ᶠ y in 𝓝 (marked a c z), marked a c (e.symm y) = y := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact e.right_inv hy
  have H := local_end a hm c hc.fst hc.snd eq hu hs hh (f := f) (by
    filter_upwards [eq] with y hy
    exact (congrArg f hy.symm).trans (he (e.symm y)))
  have hez : e.symm (marked a c z) = z := hE.toOpenPartialHomeomorph_left_inv _
  simpa only [hez] using H

variable {N : Manifold}

omit [NormedSpace ℝ V] in
theorem prescribed (a : Face M W) (b : Face N W)
    (dis : Disjoint (range a.incl) (range b.incl)) (c : Collar W)
    (u : M → V) (v : N → V) :
    ∃ f : W → V × ℝ, (∀ z, f (marked a c z) = (u z.1,z.2.val)) ∧
      ∀ z, f (marked b c z) = (v z.1,1-z.2.val) := by
  let F := Sum.elim (marked a c) (marked b c)
  let G := Sum.elim (fun z : M × CollarTime => (u z.1,z.2.val))
    (fun z : N × CollarTime => (v z.1,1-z.2.val))
  have diff (x : M × CollarTime) (y : N × CollarTime) : marked a c x ≠ marked b c y := by
    intro eq
    have h : (a.incl x.1,x.2) = (b.incl y.1,y.2) := c.toHomeomorph.injective (Subtype.ext eq)
    exact Set.disjoint_left.mp dis (mem_range_self x.1) ⟨y.1,(congrArg Prod.fst h).symm⟩
  have hin : Function.Injective F := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl ((marked_open a c).injective eq)
    · exact (diff x y eq).elim
    · exact (diff y x eq.symm).elim
    · exact congrArg Sum.inr ((marked_open b c).injective eq)
  exact ⟨Function.extend F G 0,fun z => hin.extend_apply G 0 (.inl z),
    fun z => hin.extend_apply G 0 (.inr z)⟩

def short (M : Manifold) : Set (M × CollarTime) := {z | z.2.val < 1/3}

theorem short_open (M : Manifold) : IsOpen (short M) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

theorem positive_time (a : Face M W) (c : Collar W) (z : M × CollarTime)
    (hz : marked a c z ∉ Boundary W) : 0 < z.2.val := by
  refine lt_of_le_of_ne z.2.property.1 ?_
  intro h
  have he : z.2 = timeZero := Subtype.ext h.symm
  apply hz
  unfold marked atTime
  rw [he,c.zero_section]
  exact (a.incl z.1).property

theorem neat : CollarSpec.neat := by
  intro W _ M N hm hn a b dis cover c n u v hu hv
  obtain ⟨f,ha,hb⟩ := prescribed a b dis c u v
  have hA := marked_local a hm c hu (h := id) contDiff_id (fun _ => rfl) ha
  have hB := marked_local b hn c hv (h := fun t => 1-t)
    (contDiff_const.sub contDiff_id) (fun t => by simp) hb
  let O := marked a c '' short M ∪ marked b c '' short N
  have ho : IsOpen O := ((marked_open a c).isOpenMap _ (short_open M)).union
    ((marked_open b c).isOpenMap _ (short_open N))
  have hcover : Boundary W ⊆ O := by
    intro w hw
    have hmem : (⟨w,hw⟩ : Boundary W) ∈ range a.incl ∪ range b.incl := by rw [cover]; trivial
    rcases hmem with ⟨x,hx⟩ | ⟨y,hy⟩
    · left
      refine ⟨(x,timeZero),by change (0:ℝ) < 1/3; norm_num,?_⟩
      exact (c.zero_section _).trans (congrArg Subtype.val hx)
    · right
      refine ⟨(y,timeZero),by change (0:ℝ) < 1/3; norm_num,?_⟩
      exact (c.zero_section _).trans (congrArg Subtype.val hy)
  have hs : ContMDiffOn W.model 𝓘(ℝ,E n × ℝ) ∞ f O := by
    rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩)
    · exact (hA x).1.contMDiffWithinAt
    · exact (hB x).1.contMDiffWithinAt
  have hd : ∀ w ∈ O, Function.Injective (mfderiv W.model 𝓘(ℝ,E n × ℝ) f w) := by
    rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩)
    · exact (hA x).2.1
    · exact (hB x).2.1
  have ht : ∀ w ∈ O, w ∉ Boundary W → (f w).2 ∈ Ioo 0 1 := by
    rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩) hw
    · rw [ha]
      exact ⟨positive_time _ _ _ hw,x.2.property.2⟩
    · rw [hb]
      exact ⟨sub_pos.mpr x.2.property.2,sub_lt_self _ (positive_time _ _ _ hw)⟩
  have sep (x : M × CollarTime) (y : N × CollarTime) (hx : x ∈ short M)
      (hy : y ∈ short N) : f (marked a c x) ≠ f (marked b c y) := by
    rw [ha,hb]
    intro eq
    have e : x.2.val = 1 - y.2.val := congrArg Prod.snd eq
    change x.2.val < 1/3 at hx
    change y.2.val < 1/3 at hy
    linarith
  have hi : InjOn f O := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) eq
    · rw [ha,ha,Prod.mk.injEq] at eq
      exact congrArg _ (Prod.ext (hu.2.1.injective eq.1) (Subtype.ext eq.2))
    · exact (sep x y hx hy eq).elim
    · exact (sep y x hy hx eq.symm).elim
    · rw [hb,hb,Prod.mk.injEq] at eq
      exact congrArg _ (Prod.ext (hv.2.1.injective eq.1) (Subtype.ext (sub_right_inj.mp eq.2)))
  obtain ⟨k,F,δ,hδ,hF,hint,he⟩ := extend_collar c ho hcover hs ht hi hd
  refine ⟨k,F,δ,hδ,hF,hint,?_,?_⟩
  · intro x t h
    obtain ⟨_,eq,htan⟩ := he (a.incl x) t h
    exact ⟨eq.trans (congrArg (fun z => (z.1,(0 : E k),z.2)) (ha (x,t))),
      htan _ (hA (x,t)).2.2⟩
  · intro x t h
    obtain ⟨_,eq,htan⟩ := he (b.incl x) t h
    exact ⟨eq.trans (congrArg (fun z => (z.1,(0 : E k),z.2)) (hb (x,t))),
      htan _ (hB (x,t)).2.2⟩

section Gluing
variable {A B : Manifold}

def faceMap (a : Face M A) (x : M) : A := (a.incl x).val

theorem face_closed [CompactSpace M] (a : Face M A) :
    Topology.IsClosedEmbedding (faceMap a) :=
  a.embed.2.continuous.isClosedEmbedding a.embed.2.injective

theorem ambient_coordinates (A : Manifold) [CompactSpace A] :
    ∃ (d : ℕ) (f : A → Euclidean d), Continuous f ∧ Function.Injective f := by
  obtain ⟨d,f,_,he,_⟩ := IndexGeometry.GEO12.Support.existsEuclideanEmbedding A
  exact ⟨d,fun x i => f x i,continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp he.continuous,
    fun x y h => he.injective (by ext i; exact congrFun h i)⟩

structure Joined (a : Face M A) (b : Face M B) where
  space : Type
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [haus : T2Space space]
  [count : SecondCountableTopology space]
  left : A → space
  right : B → space
  left_closed : Topology.IsClosedEmbedding left
  right_closed : Topology.IsClosedEmbedding right
  cover : range left ∪ range right = univ
  seam : ∀ x y, left x = right y ↔ ∃ z, faceMap a z = x ∧ faceMap b z = y

attribute [instance] Joined.top Joined.compact Joined.haus Joined.count

theorem joined_exists [CompactSpace M] [CompactSpace A] [CompactSpace B]
    (a : Face M A) (b : Face M B) : Nonempty (Joined a b) := by
  obtain ⟨m,u,hu,hi⟩ := ambient_coordinates A
  obtain ⟨n,v,hv,hj⟩ := ambient_coordinates B
  obtain ⟨U,hU⟩ := ContinuousMap.exists_extension' (face_closed b)
    (⟨u ∘ faceMap a,hu.comp (face_closed a).continuous⟩ : C(M, Euclidean m))
  obtain ⟨V,hV⟩ := ContinuousMap.exists_extension' (face_closed a)
    (⟨v ∘ faceMap b,hv.comp (face_closed b).continuous⟩ : C(M, Euclidean n))
  obtain ⟨ρ,hr,hs,_⟩ := (face_closed a).isClosed_range.isOpen_compl.exists_contMDiff_support_eq
    (n := ⊤) A.model
  have hz (x : A) : ρ x = 0 ↔ x ∈ range (faceMap a) := by
    simpa [Function.mem_support] using not_congr
      (show x ∈ Function.support ρ ↔ x ∈ (range (faceMap a))ᶜ by rw [hr])
  let i := fun x => (u x,V x,ρ x)
  let j := fun y => (U y,v y,(0:ℝ))
  have ci : Continuous i := hu.prodMk (V.continuous.prodMk hs.continuous)
  have cj : Continuous j := U.continuous.prodMk (hv.prodMk continuous_const)
  let S := range i ∪ range j
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp ((isCompact_range ci).union (isCompact_range cj))
  let l := fun x => (⟨i x,Or.inl (mem_range_self x)⟩ : S)
  let r := fun y => (⟨j y,Or.inr (mem_range_self y)⟩ : S)
  have cl : Continuous l := ci.subtype_mk _
  have cr : Continuous r := cj.subtype_mk _
  have il : Function.Injective l := fun x y h => hi (congrArg (fun p : S => p.val.1) h)
  have ir : Function.Injective r := fun x y h => hj (congrArg (fun p : S => p.val.2.1) h)
  refine ⟨⟨S,l,r,cl.isClosedEmbedding il,cr.isClosedEmbedding ir,?_,?_⟩⟩
  · apply eq_univ_of_forall
    rintro ⟨z,hz'⟩
    rcases hz' with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨y,rfl⟩
  · have h (z : M) : l (faceMap a z) = r (faceMap b z) := by
      apply Subtype.ext
      exact Prod.ext (congrFun hU z).symm
        (Prod.ext (congrFun hV z) ((hz _).mpr (mem_range_self _)))
    intro x y
    constructor
    · intro e
      obtain ⟨z,rfl⟩ := (hz x).mp (congrArg (fun p : S => p.val.2.2) e)
      exact ⟨z,rfl,ir ((h z).symm.trans e)⟩
    · rintro ⟨z,rfl,rfl⟩
      exact h z

abbrev Band := ↥(Ioo (-1:ℝ) 1)
abbrev Strip (M : Manifold) := M × Band

def minus (t : CollarTime) : Band :=
  ⟨-t.val,neg_lt_neg t.property.2,by linarith [t.property.1]⟩
def plus (t : CollarTime) : Band :=
  ⟨t.val,by linarith [t.property.1],t.property.2⟩

def negHalf (z : M × CollarTime) : Strip M := (z.1,minus z.2)
def posHalf (z : M × CollarTime) : Strip M := (z.1,plus z.2)

theorem half_cover (z : Strip M) :
    (∃ x : M × CollarTime, negHalf x = z) ∨ ∃ x : M × CollarTime, posHalf x = z := by
  rcases le_total z.2.val 0 with h|h
  · exact Or.inl ⟨(z.1,⟨-z.2.val,neg_nonneg.mpr h, by linarith [z.2.property.1]⟩),
      Prod.ext rfl (Subtype.ext (neg_neg _))⟩
  · exact Or.inr ⟨(z.1,⟨z.2.val,h,z.2.property.2⟩),rfl⟩

theorem neg_closed (M : Manifold) : Topology.IsClosedEmbedding (@negHalf M) := by
  have h : Topology.IsEmbedding minus :=
    ((Homeomorph.neg ℝ).isEmbedding.comp (Topology.IsEmbedding.subtypeVal
      (p := fun t => t ∈ Ico (0:ℝ) 1))).codRestrict _ (fun t => (minus t).property)
  have hc : IsClosed (range minus) := by
    have eq : range minus = {s | s.val ≤ 0} := by
      ext s
      constructor
      · rintro ⟨t,rfl⟩
        exact neg_nonpos.mpr t.property.1
      · intro hs
        exact ⟨⟨-s.val,neg_nonneg.mpr hs,by linarith [s.property.1]⟩,Subtype.ext (neg_neg _)⟩
    rw [eq]
    exact isClosed_le continuous_subtype_val continuous_const
  exact Topology.IsClosedEmbedding.id.prodMap (show Topology.IsClosedEmbedding minus from ⟨h,hc⟩)

theorem pos_closed (M : Manifold) : Topology.IsClosedEmbedding (@posHalf M) := by
  have h : Topology.IsEmbedding plus :=
    (Topology.IsEmbedding.subtypeVal (p := fun t => t ∈ Ico (0:ℝ) 1)).codRestrict _
      (fun t => (plus t).property)
  have hc : IsClosed (range plus) := by
    have eq : range plus = {s | 0 ≤ s.val} := by
      ext s
      constructor
      · rintro ⟨t,rfl⟩
        exact t.property.1
      · intro hs
        exact ⟨⟨s.val,hs,s.property.2⟩,rfl⟩
    rw [eq]
    exact isClosed_le continuous_const continuous_subtype_val
  exact Topology.IsClosedEmbedding.id.prodMap (show Topology.IsClosedEmbedding plus from ⟨h,hc⟩)

theorem open_by_sides {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {i : X → Z} {j : Y → Z} (hi : Topology.IsClosedEmbedding i)
    (hj : Topology.IsClosedEmbedding j) (hc : ∀ z, z ∈ range i ∨ z ∈ range j)
    {S : Set Z} (hl : IsOpen (i ⁻¹' S)) (hr : IsOpen (j ⁻¹' S)) : IsOpen S := by
  have eq : Sᶜ = i '' (i ⁻¹' S)ᶜ ∪ j '' (j ⁻¹' S)ᶜ := by
    ext z
    constructor
    · intro h
      rcases hc z with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact Or.inl ⟨x,h,rfl⟩
      · exact Or.inr ⟨y,h,rfl⟩
    · rintro (⟨_,h,rfl⟩|⟨_,h,rfl⟩) <;> exact h
  rw [← isClosed_compl_iff,eq]
  exact (hi.isClosedMap _ hl.isClosed_compl).union (hj.isClosedMap _ hr.isClosed_compl)

variable {a : Face M A} {b : Face M B}

theorem Joined.matches (J : Joined a b) (c : Collar A) (d : Collar B)
    (x y : M × CollarTime) :
    J.left (marked a c x) = J.right (marked b d y) ↔ negHalf x = posHalf y := by
  rw [J.seam]
  constructor
  · rintro ⟨z,hx,hy⟩
    have h1 : (z,timeZero) = x := (marked_open a c).injective ((c.zero_section _).trans hx)
    have h2 : (z,timeZero) = y := (marked_open b d).injective ((d.zero_section _).trans hy)
    subst x; subst y
    exact Prod.ext rfl (Subtype.ext (neg_zero : -(0:ℝ) = 0))
  · intro h
    have e : -x.2.val = y.2.val := congrArg (fun z : Strip M => z.2.val) h
    have ex : x.2 = timeZero := Subtype.ext (show x.2.val = 0 by
      linarith [x.2.property.1,y.2.property.1])
    have ey : y.2 = timeZero := Subtype.ext (show y.2.val = 0 by
      linarith [x.2.property.1,y.2.property.1])
    have exy : x.1 = y.1 := congrArg (fun z : Strip M => z.1) h
    refine ⟨x.1,?_,?_⟩
    · unfold marked atTime
      rw [ex,c.zero_section]; rfl
    · unfold marked atTime
      rw [ey,d.zero_section,exy]; rfl

theorem Joined.bicollar (J : Joined a b) (c : Collar A) (d : Collar B) :
    ∃ f : Strip M → J.space, Topology.IsOpenEmbedding f ∧
      (∀ x, f (negHalf x) = J.left (marked a c x)) ∧
      (∀ y, f (posHalf y) = J.right (marked b d y)) := by
  have hl := neg_closed M
  have hr := pos_closed M
  have HA := marked_open a c
  have HB := marked_open b d
  have ex (z : Strip M) : ∃ w : J.space,
      (∀ x, negHalf x = z → w = J.left (marked a c x)) ∧
      (∀ y, posHalf y = z → w = J.right (marked b d y)) := by
    rcases half_cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,fun x' h => by rw [hl.injective h],fun y h => (J.matches c d x y).mpr h.symm⟩
    · exact ⟨J.right (marked b d y),fun x h => ((J.matches c d x y).mpr h).symm,
        fun y' h => by rw [hr.injective h]⟩
  choose f hf using ex
  have l (x) := (hf (negHalf x)).1 x rfl
  have r (y) := (hf (posHalf y)).2 y rfl
  refine ⟨f,?_,l,r⟩
  have ci : Continuous f := by
    apply continuous_def.mpr
    intro S hS
    apply open_by_sides hl hr half_cover
    · rw [← preimage_comp, show f ∘ negHalf = J.left ∘ marked a c from funext l]
      exact hS.preimage (J.left_closed.continuous.comp HA.continuous)
    · rw [← preimage_comp, show f ∘ posHalf = J.right ∘ marked b d from funext r]
      exact hS.preimage (J.right_closed.continuous.comp HB.continuous)
  have inj : Function.Injective f := by
    intro z w
    rcases half_cover z with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases half_cover w with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [l,r] <;> intro h
    · exact congrArg negHalf (HA.injective (J.left_closed.injective h))
    · exact (J.matches c d x y).mp h
    · exact ((J.matches c d y x).mp h.symm).symm
    · exact congrArg posHalf (HB.injective (J.right_closed.injective h))
  have op : IsOpenMap f := by
    intro S hS
    apply open_by_sides J.left_closed J.right_closed (fun z => by
      change z ∈ range J.left ∪ range J.right
      rw [J.cover]; trivial)
    · have e : J.left ⁻¹' (f '' S) = marked a c '' (negHalf ⁻¹' S) := by
        ext z
        constructor
        · rintro ⟨p,hp,h⟩
          rcases half_cover p with ⟨x,rfl⟩|⟨y,rfl⟩
          · exact ⟨x,hp,J.left_closed.injective ((l x).symm.trans h)⟩
          · obtain ⟨u,hu,_⟩ := (J.seam z _).mp (h.symm.trans (r y))
            have hz : marked a c (u,timeZero) = z := (c.zero_section _).trans hu
            have he : negHalf (u,timeZero) = posHalf y := inj ((l _).trans
              ((congrArg J.left hz).trans h.symm))
            exact ⟨_,show negHalf (u,timeZero) ∈ S from he.symm ▸ hp,hz⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨_,hx,l x⟩
      rw [e]
      exact HA.isOpenMap _ (hS.preimage hl.continuous)
    · have e : J.right ⁻¹' (f '' S) = marked b d '' (posHalf ⁻¹' S) := by
        ext z
        constructor
        · rintro ⟨p,hp,h⟩
          rcases half_cover p with ⟨x,rfl⟩|⟨y,rfl⟩
          · obtain ⟨u,_,hu⟩ := (J.seam _ z).mp ((l x).symm.trans h)
            have hz : marked b d (u,timeZero) = z := (d.zero_section _).trans hu
            have he : posHalf (u,timeZero) = negHalf x := inj ((r _).trans
              ((congrArg J.right hz).trans h.symm))
            exact ⟨_,show posHalf (u,timeZero) ∈ S from he.symm ▸ hp,hz⟩
          · exact ⟨y,hp,J.right_closed.injective ((r y).symm.trans h)⟩
        · rintro ⟨y,hy,rfl⟩
          exact ⟨_,hy,r y⟩
      rw [e]
      exact HB.isOpenMap _ (hS.preimage hr.continuous)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ci inj op

def stripIn (z : Strip M) : M × ℝ := (z.1,z.2.val)

theorem strip_open (M : Manifold) : Topology.IsOpenEmbedding (@stripIn M) :=
  Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

theorem strip_range (M : Manifold) :
    range (@stripIn M) = univ ×ˢ Ioo (-1) 1 := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨trivial,p.2.property⟩
  · exact fun hz => ⟨(z.1,⟨z.2,hz.2⟩),rfl⟩

theorem Joined.signed (J : Joined a b) (c : Collar A) (d : Collar B) :
    ∃ f : M × ℝ → J.space,
      (∀ x t, f (x, -(t : CollarTime).val) = J.left (atTime c (a.incl x) t)) ∧
      (∀ x t, f (x, (t : CollarTime).val) = J.right (atTime d (b.incl x) t)) ∧
      Topology.IsOpenEmbedding (f ∘ stripIn) ∧
      ContinuousOn f (univ ×ˢ Ioo (-1) 1) ∧
      IsOpen (f '' (univ ×ˢ Ioo (-1) 1)) := by
  obtain ⟨g,hg,hl,hr⟩ := J.bicollar c d
  let zero : M × ℝ → J.space := fun z => J.left (faceMap a z.1)
  let f := Function.extend (@stripIn M) g zero
  have eq : f ∘ stripIn = g := funext ((strip_open M).injective.extend_apply g zero)
  refine ⟨f,fun x t => (congrFun eq (negHalf (x,t))).trans (hl _),
    fun x t => (congrFun eq (posHalf (x,t))).trans (hr _),eq.symm ▸ hg,?_,?_⟩
  · rw [← strip_range]
    rintro _ ⟨z,rfl⟩
    apply ContinuousAt.continuousWithinAt
    change Tendsto f (𝓝 (stripIn z)) (𝓝 (f (stripIn z)))
    rw [← (strip_open M).map_nhds_eq z, tendsto_map'_iff]
    exact (show Continuous (f ∘ stripIn) by rw [eq]; exact hg.continuous).continuousAt
  · rw [← strip_range, ← range_comp, eq]
    exact hg.isOpen_range

theorem Joined.left_open (J : Joined a b) {S : Set A} (hs : IsOpen S)
    (h : ∀ z, faceMap a z ∉ S) : IsOpen (J.left '' S) := by
  apply open_by_sides J.left_closed J.right_closed (fun z => by
    change z ∈ range J.left ∪ range J.right
    rw [J.cover]; trivial)
  · rwa [J.left_closed.injective.preimage_image]
  · convert isOpen_empty (X := B.carrier) using 1
    apply eq_empty_of_forall_notMem
    rintro y ⟨x,hx,e⟩
    obtain ⟨z,rfl,_⟩ := (J.seam _ _).mp e
    exact h z hx

def Joined.swap (J : Joined a b) : Joined b a where
  space := J.space
  left := J.right
  right := J.left
  left_closed := J.right_closed
  right_closed := J.left_closed
  cover := (union_comm _ _).trans J.cover
  seam := fun x y => by rw [eq_comm,J.seam]; simp only [and_comm]

end Gluing

section Atlas
variable {n : ℕ} {k : SmoothManifolds.ModelKind}

theorem transition_smooth {I : ModelWithCorners ℝ (Euclidean n) (ModelSpace n k)}
    (inc : ∀ x, I x = x.val) {f : ModelSpace n k → ModelSpace n k} {s : Set (ModelSpace n k)}
    (hf : ContDiffOnModel ⊤ f s) :
    ContDiffOn ℝ ∞ (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro _ ⟨hx,⟨x,rfl⟩⟩
  change I.symm (I x) ∈ s at hx
  rw [I.left_inv] at hx
  obtain ⟨U,hu,hxU,F,hF,h⟩ := hf x hx
  refine ⟨U,hu,by rw [inc]; exact hxU,(hF.mono inter_subset_right).congr ?_⟩
  rintro _ ⟨⟨hy,⟨y,rfl⟩⟩,hU⟩
  change I.symm (I y) ∈ s at hy
  rw [I.left_inv] at hy
  rw [inc] at hU
  simp only [Function.comp_apply,I.left_inv,inc (f y)]
  rw [inc y,h y hy hU]

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]

@[instance_reducible] def gluedCharts (S : Set (ModelChart n k X))
    (hs : IsContDiffAtlas ⊤ S) : ChartedSpace (ModelSpace n k) X := {
    atlas := S
    chartAt := fun x => (hs.1 x).choose
    mem_chart_source := fun x => (hs.1 x).choose_spec.2
    chart_mem_atlas := fun x => (hs.1 x).choose_spec.1 }

def fromAtlas (I : ModelWithCorners ℝ (Euclidean n) (ModelSpace n k))
    (inc : ∀ x, I x = x.val) (S : Set (ModelChart n k X))
    (hs : IsContDiffAtlas ⊤ S) : Manifold where
  dim := n
  kind := k
  carrier := X
  presentation := ⟨⟨inferInstance,inferInstance,S,hs.1⟩,
    ⟨maximalExtension ⊤ S, SmoothManifolds.maximalExtension_isMaximal hs⟩⟩
  model := I
  inclusion := inc
  charts := gluedCharts S hs
  compatible := SmoothManifolds.subset_maximalExtension hs
  regular := by
    refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ I ∞ X _ (gluedCharts S hs) ?_
    intro e e' he he'
    have h := hs.2 e he e' he'
    exact transition_smooth inc h.1

theorem fromAtlas_boundary (I : ModelWithCorners ℝ (Euclidean n) (ModelSpace n k))
    (inc : ∀ x, I x = x.val) (S : Set (ModelChart n k X))
    (hs : IsContDiffAtlas ⊤ S) {e : ModelChart n k X} (he : e ∈ S) {x : X}
    (hx : x ∈ e.source) :
    x ∈ Boundary (fromAtlas I inc S hs) ↔
      (e x).val ∈ SmoothManifolds.BoundaryData.modelFace n k :=
  SmoothManifolds.intrinsicBoundary_iff_chart (fromAtlas I inc S hs).presentation e
    (SmoothManifolds.subset_maximalExtension hs he) x hx

def lastModel (d : ℕ) : ModelWithCorners ℝ (Euclidean (d+1)) (ModelSpace (d+1) .halfSpace) :=
  let j := Fin.last d
  let P : PartialEquiv (ModelSpace (d+1) .halfSpace) (Euclidean (d+1)) := {
    toFun := Subtype.val
    invFun := fun x => ⟨Function.update x j (max (x j) 0), by
      change 0 ≤ Function.update x j (max (x j) 0) j
      simp⟩
    source := univ
    target := {x | 0 ≤ x j}
    map_source' := fun x _ => x.property
    map_target' := fun _ _ => trivial
    left_inv' := fun x _ => Subtype.ext (by
      change Function.update x.val j (max (x.val j) 0) = x.val
      rw [max_eq_left (show 0 ≤ x.val j from x.property),Function.update_eq_self])
    right_inv' := fun x hx => by
      change Function.update x j (max (x j) 0) = x
      rw [max_eq_left (show 0 ≤ x j from hx),Function.update_eq_self] }
  ModelWithCorners.ofConvexRange P rfl
    (by
      intro x hx y hy a b ha hb _
      change 0 ≤ a * x j + b * y j
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
    continuous_subtype_val
    (by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      by_cases e : i = j
      · subst i; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne e]; fun_prop)
    (by
      refine ⟨fun _ => 1,mem_interior_iff_mem_nhds.mpr ?_⟩
      have h := isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_apply (A := fun _ : Fin (d+1) => ℝ) j)
      change {x : Euclidean (d+1) | 0 ≤ x j} ∈ 𝓝 (fun _ => 1)
      exact Filter.mem_of_superset (h.mem_nhds (x := fun _ => 1) (show (0:ℝ) < 1 from zero_lt_one)) (fun x he => show 0 ≤ x j from (show 0 < x j from he).le))

theorem lastModel_val (d : ℕ) (x : ModelSpace (d+1) .halfSpace) :
    lastModel d x = x.val := rfl

/-- Local coordinate changes can be checked in the underlying space
without first choosing charts for the glued space. -/
def ExtendsAt (e d : ModelChart n k X) (x : X) :=
  ∃ U : Set (Euclidean n), IsOpen U ∧ (e x).val ∈ U ∧
    ∃ g : Euclidean n → Euclidean n, ContDiffOn ℝ ∞ g U ∧
      ∀ᶠ y in 𝓝 x, g (e y).val = (d y).val

omit [T2Space X] [SecondCountableTopology X] in
theorem change_of_extends (e d : ModelChart n k X)
    (h : ∀ x ∈ e.source, x ∈ d.source → ExtendsAt e d x) :
    ContDiffOnModel ⊤ (e.symm.trans d) (e.symm.trans d).source := by
  intro z hz
  obtain ⟨U,hU,hzU,g,hg,he⟩ := h (e.symm z) (e.map_target hz.1) hz.2
  rw [e.right_inv hz.1] at hzU
  have hnear : ∀ᶠ t in 𝓝 z, g t.val = (d (e.symm t)).val := by
    filter_upwards [(e.symm.continuousAt hz.1).eventually he,e.open_target.mem_nhds hz.1]
      with y hy hyt
    rwa [e.right_inv hyt] at hy
  rw [nhds_subtype (modelSet n k) z] at hnear
  obtain ⟨S,hS,hs⟩ := hnear
  obtain ⟨D,hD,hd,hzD⟩ := mem_nhds_iff.mp hS
  refine ⟨U ∩ D,hU.inter hd,⟨hzU,hzD⟩,g,hg.mono inter_subset_left,?_⟩
  intro t _ ht
  exact hs (hD ht.2)

omit [T2Space X] [SecondCountableTopology X] in
theorem atlas_of_extends (S : Set (ModelChart n k X)) (cover : IsAtlas S)
    (h : ∀ e ∈ S, ∀ d ∈ S, ∀ x ∈ e.source, x ∈ d.source → ExtendsAt e d x) :
    IsContDiffAtlas ⊤ S := by
  refine ⟨cover,fun e he d hd => ⟨change_of_extends e d (h e he d hd),?_⟩⟩
  exact change_of_extends d e (h d hd e he)
end Atlas

section SeamCharts
def fullChart (h : Closed M) (x : M) : OpenPartialHomeomorph M (Euclidean M.dim) where
  toPartialEquiv := extChartAt M.model x
  open_source := isOpen_extChartAt_source _
  open_target := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let e := extChartAt M.model x
    have hi : M.model.IsInteriorPoint (e.symm z) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      change e.symm z ∉ M.model.boundary M
      simp [h.2]
    have hs : e.symm z ∈ (chartAt (CSpace M) x).source := by
      rw [← extChartAt_source M.model]
      exact e.map_target hz
    have ht : e (e.symm z) ∈ interior e.target :=
      (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model)
        (n := ∞) (by simp) (chart_mem_atlas (CSpace M) x) hs).mp hi
    rw [e.right_inv hz] at ht
    exact mem_interior_iff_mem_nhds.mp ht
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

def joinHomeo (d : ℕ) : (Euclidean d × ℝ) ≃ₜ Euclidean (d+1) where
  toFun := joinTime
  invFun z := (Fin.init z,z (Fin.last d))
  left_inv := by rintro ⟨u,v⟩; simp [joinTime]
  right_inv := Fin.snoc_init_self
  continuous_toFun := (joinTime_smooth _).continuous
  continuous_invFun := (continuous_pi (fun i => continuous_apply i.castSucc)).prodMk
    (continuous_apply _)

abbrev Half (d : ℕ) := ModelSpace (d+1) .halfSpace

def liftTime {d : ℕ} (z : Euclidean d × Band) : Half d :=
  ⟨joinTime (z.1,2+z.2.val),by
    change 0 ≤ joinTime (z.1,2+z.2.val) (Fin.last d)
    simp only [joinTime,Fin.snoc_last]
    linarith [z.2.property.1]⟩

theorem liftTime_open (d : ℕ) : Topology.IsOpenEmbedding (@liftTime d) := by
  have ht : Topology.IsOpenEmbedding (fun t : Band => 2+t.val) :=
    (Homeomorph.addLeft (2:ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hj := (joinHomeo d).isOpenEmbedding.comp
    (Topology.IsOpenEmbedding.id.prodMap ht)
  exact ⟨hj.isEmbedding.codRestrict _ (fun z => (liftTime z).property),
    by
      have h : IsOpenMap (@liftTime d) :=
        hj.isOpenMap.codRestrict (fun z => (liftTime z).property)
      exact h.isOpen_range⟩

local instance half_nonempty (d : ℕ) : Nonempty (Half d) :=
  ⟨liftTime (0,⟨0,by norm_num⟩)⟩

local instance band_nonempty : Nonempty Band := ⟨⟨0,by norm_num⟩⟩

def bandChart (hm : Closed M) (x : M) :
    OpenPartialHomeomorph (Strip M) (Half M.dim) :=
  ((fullChart hm x).prod (OpenPartialHomeomorph.refl Band)).trans
    ((liftTime_open _).toOpenPartialHomeomorph liftTime)

variable {X : Type} [TopologicalSpace X] {f : Strip M → X}

def seamChart (hf : Topology.IsOpenEmbedding f) (hm : Closed M) (x : M) :
    ModelChart (M.dim+1) .halfSpace X :=
  (bandChart hm x).lift_openEmbedding hf

theorem seamChart_apply (hf : Topology.IsOpenEmbedding f) (hm : Closed M)
    (x : M) (z : Strip M) : (seamChart hf hm x (f z)).val =
      joinTime (extChartAt M.model x z.1,2+z.2.val) := by
  unfold seamChart
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem seamChart_source (hf : Topology.IsOpenEmbedding f) (hm : Closed M)
    (x : M) (z : Strip M) : f z ∈ (seamChart hf hm x).source ↔
      z.1 ∈ (extChartAt M.model x).source := by
  unfold seamChart
  rw [OpenPartialHomeomorph.lift_openEmbedding_source,hf.injective.mem_set_image]
  exact ⟨fun h => h.1.1,fun h => ⟨⟨h,trivial⟩,trivial⟩⟩

theorem seamChart_interior (hf : Topology.IsOpenEmbedding f) (hm : Closed M)
    (x : M) {y : X} (hy : y ∈ (seamChart hf hm x).source) :
    (seamChart hf hm x y).val ∉ SmoothManifolds.BoundaryData.modelFace (M.dim+1) .halfSpace := by
  obtain ⟨z,_,rfl⟩ := hy
  rw [seamChart_apply]
  change joinTime _ (Fin.last M.dim) ≠ 0
  simp only [joinTime,Fin.snoc_last]
  linarith [z.2.property.1]

theorem full_change (hm : Closed M) (x y : M) :
    let e := fullChart hm x
    let d := fullChart hm y
    ContDiffOn ℝ ∞ (d ∘ e.symm) (e.symm.trans d).source := by
  intro e d z hz
  have he : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (e.open_target.mem_nhds hz.1)
  have hd : ContMDiffAt M.model 𝓘(ℝ,Euclidean M.dim) ∞ d (e.symm z) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source M.model]; exact hz.2)
  exact (hd.comp z he).contDiffAt.contDiffWithinAt

theorem seam_change (hf : Topology.IsOpenEmbedding f) (hm : Closed M)
    (x y : M) {q : X} (hx : q ∈ (seamChart hf hm x).source)
    (hy : q ∈ (seamChart hf hm y).source) :
    ExtendsAt (seamChart hf hm x) (seamChart hf hm y) q := by
  obtain ⟨z,hz,rfl⟩ := hx
  let e := fullChart hm x
  let d := fullChart hm y
  have hs : z.1 ∈ e.source := hz.1.1
  have ht : z.1 ∈ d.source := (seamChart_source hf hm y z).mp hy
  let P : Euclidean (M.dim+1) → Euclidean M.dim := fun w => Fin.init w
  have hp : ContDiff ℝ ∞ P := contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (M.dim+1) => ℝ) i.castSucc)
  let U := P ⁻¹' (e.symm.trans d).source
  have hu : IsOpen U := (e.symm.trans d).open_source.preimage hp.continuous
  have hzu : (seamChart hf hm x (f z)).val ∈ U := by
    rw [seamChart_apply]
    change Fin.init (α := fun _ : Fin (M.dim+1) => ℝ) (Fin.snoc (α := fun _ : Fin (M.dim+1) => ℝ) (e z.1) (2+z.2.val)) ∈ (e.symm.trans d).source
    rw [Fin.init_snoc]
    exact ⟨e.map_source hs,by change e.symm (e z.1) ∈ d.source; rwa [e.left_inv hs]⟩
  let G := fun w : Euclidean (M.dim+1) =>
    joinTime (d (e.symm (P w)),w (Fin.last M.dim))
  have hG : ContDiffOn ℝ ∞ G U :=
    (joinTime_smooth _).comp_contDiffOn
      (((full_change hm x y).comp hp.contDiffOn (mapsTo_preimage _ _)).prodMk
        (contDiff_apply ℝ (fun _ : Fin (M.dim+1) => ℝ) (Fin.last M.dim)).contDiffOn)
  refine ⟨U,hu,hzu,G,hG,?_⟩
  rw [← hf.map_nhds_eq z,eventually_map]
  filter_upwards [(e.open_source.preimage (continuous_fst (Y := Band))).mem_nhds hs] with w hw
  rw [seamChart_apply,seamChart_apply]
  change joinTime (d (e.symm (Fin.init (α := fun _ : Fin (M.dim+1) => ℝ) (Fin.snoc (α := fun _ : Fin (M.dim+1) => ℝ) (e w.1) (2+w.2.val)))),
    Fin.snoc (α := fun _ : Fin (M.dim+1) => ℝ) (e w.1) (2+w.2.val) (Fin.last M.dim)) = joinTime (d w.1,2+w.2.val)
  rw [Fin.init_snoc, Fin.snoc_last, e.left_inv hw]
end SeamCharts

section Criterion
variable {D H X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ D H} [IsManifold I ∞ X]

omit [IsManifold I ∞ X] in
theorem chart_criterion (Y : Manifold) {f : X → Y} {x : X} (hc : ContinuousAt f x)
    {e : Chart Y} (he : e ∈ atlas (CSpace Y) Y.carrier) (hx : f x ∈ e.source)
    {g : X → Euclidean Y.dim} (hg : ContMDiffAt I 𝓘(ℝ,Euclidean Y.dim) ∞ g x)
    (hge : ∀ᶠ y in 𝓝 x, (e (f y)).val = g y)
    (hi : Function.Injective (mfderiv I 𝓘(ℝ,Euclidean Y.dim) g x)) :
    ContMDiffAt I Y.model ∞ f x ∧ Function.Injective (mfderiv I Y.model f x) := by
  have hem : e ∈ IsManifold.maximalAtlas Y.model ∞ Y.carrier := IsManifold.subset_maximalAtlas he
  let E := e.extend Y.model
  have heq : g =ᶠ[𝓝 x] E ∘ f := by
    filter_upwards [hge] with y hy
    exact hy.symm.trans (Y.inclusion (e (f y))).symm
  have hn : f ⁻¹' e.source ∈ 𝓝 x := hc.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have maps : MapsTo (E ∘ f) (f ⁻¹' e.source) (Y.model '' e.target) :=
    fun _ hy => ⟨_,e.map_source hy,rfl⟩
  have hinv := contMDiffOn_extend_symm hem (E (f x)) (maps hx)
  have hf : ContMDiffAt I Y.model ∞ f x := by
    apply ((hinv.comp x (hg.congr_of_eventuallyEq heq.symm).contMDiffWithinAt maps).contMDiffAt
      hn).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact (e.extend_left_inv (I := Y.model) hy).symm
  refine ⟨hf,?_⟩
  rw [heq.mfderiv_eq, mfderiv_comp x ((e.contMDiffAt_extend hem hx).mdifferentiableAt
    (by simp)) (hf.mdifferentiableAt (by simp))] at hi
  intro v u eq
  apply hi
  simp only [ContinuousLinearMap.comp_apply,eq]

theorem regular_reparam {x : X} {g : D → V} (hg : ContDiff ℝ ∞ g)
    {h : V → D} (hh : ContDiff ℝ ∞ h) (hl : Function.LeftInverse h g) :
    ContMDiffAt I 𝓘(ℝ,V) ∞ (g ∘ extChartAt I x) x ∧
    Function.Injective (mfderiv I 𝓘(ℝ,V) (g ∘ extChartAt I x) x) := by
  have hs := (hg.contMDiff _).comp x (contMDiffAt_extChartAt (I := I) (x := x))
  refine ⟨hs,?_⟩
  have hi : Function.Injective (mfderiv I 𝓘(ℝ,D) (extChartAt I x) x) := by
    rw [mfderiv_extChartAt_self]; exact Function.injective_id
  have he : (extChartAt I x : X → D) = h ∘ (g ∘ extChartAt I x) := funext fun _ => (hl _).symm
  have hd := congrArg (fun f : X → D => Function.Injective (mfderiv I 𝓘(ℝ,D) f x)) he
  have hu := hd.mp hi
  change Function.Injective (mfderiv I 𝓘(ℝ,D) (h ∘ (g ∘ extChartAt I x)) x) at hu
  rw [mfderiv_comp x (hh.contMDiff.mdifferentiable (by simp) _)
    (hs.mdifferentiableAt (by simp))] at hu
  intro v u e
  apply hu
  simp only [ContinuousLinearMap.comp_apply,e]
end Criterion

def seamVector {d : ℕ} (p : Euclidean d × ℝ) : Euclidean (d+1) := joinTime (p.1,2+p.2)

theorem seamVector_smooth (d : ℕ) : ContDiff ℝ ∞ (@seamVector d) :=
  (joinTime_smooth d).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

theorem seamVector_recover (d : ℕ) : ∃ h : Euclidean (d+1) → Euclidean d × ℝ,
    ContDiff ℝ ∞ h ∧ Function.LeftInverse h seamVector := by
  refine ⟨fun z => (Fin.init z,z (Fin.last d) - 2),?_,?_⟩
  · exact (contDiff_pi.mpr (fun i : Fin d =>
      contDiff_apply ℝ (fun _ : Fin (d+1) => ℝ) i.castSucc)).prodMk
      ((contDiff_apply ℝ (fun _ : Fin (d+1) => ℝ) (Fin.last d)).sub contDiff_const)
  · rintro ⟨x,t⟩
    simp [seamVector,joinTime]

theorem seam_regular {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (S : Set (ModelChart (M.dim+1) .halfSpace X)) (hs : IsContDiffAtlas ⊤ S)
    (hm : Closed M) {f : M × ℝ → X} (hf : Topology.IsOpenEmbedding (f ∘ stripIn))
    (hc : ContinuousOn f (univ ×ˢ Ioo (-1) 1))
    (hchart : ∀ x : M, seamChart hf hm x ∈ S) :
    let Y := fromAtlas (lastModel M.dim) (lastModel_val _) S hs
    let g : M × ℝ → Y := f
    ContMDiffOn (M.model.prod 𝓘(ℝ)) Y.model ∞ g (univ ×ˢ Ioo (-1) 1) ∧
    ∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
      (mfderiv (M.model.prod 𝓘(ℝ)) Y.model g p) := by
  intro Y g
  have ho : IsOpen ((univ : Set M) ×ˢ Ioo (-1:ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have h (p : M × ℝ) (hp : p ∈ univ ×ˢ Ioo (-1) 1) :
      ContMDiffAt (M.model.prod 𝓘(ℝ)) Y.model ∞ g p ∧
      Function.Injective (mfderiv (M.model.prod 𝓘(ℝ)) Y.model g p) := by
    obtain ⟨r,hr,hl⟩ := seamVector_recover M.dim
    obtain ⟨hsm,hin⟩ := regular_reparam (I := M.model.prod 𝓘(ℝ)) (x := p)
      (seamVector_smooth _) hr hl
    have hx : f p ∈ (seamChart hf hm p.1).source :=
      (seamChart_source hf hm p.1 (p.1,⟨p.2,hp.2⟩)).mpr (mem_extChartAt_source _)
    refine chart_criterion Y (f := g) (hc.continuousAt (ho.mem_nhds hp))
      (e := seamChart hf hm p.1) (hchart p.1) hx hsm ?_ hin
    filter_upwards [ho.mem_nhds hp] with q hq
    rw [Function.comp_apply, extChartAt_prod]
    exact seamChart_apply hf hm p.1 (q.1,⟨q.2,hq.2⟩)
  refine ⟨fun p hp => (h p hp).1.contMDiffWithinAt, fun p hp => ⟨(h p hp).2,?_⟩⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (M.model.prod 𝓘(ℝ)) Y.model g p).toLinearMap) ?_).mp (h p hp).2
  change Module.finrank ℝ (Euclidean M.dim × ℝ) = Module.finrank ℝ (Euclidean (M.dim+1))
  simp [Module.finrank_prod,Euclidean]

theorem inclusion_at_seam (a : Face M W) (hm : Closed M) (c : Collar W)
    (Y : Manifold) {f : M × ℝ → Y}
    (hf : ContMDiffOn (M.model.prod 𝓘(ℝ)) Y.model ∞ f (univ ×ˢ Ioo (-1) 1))
    (hi : ∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
      (mfderiv (M.model.prod 𝓘(ℝ)) Y.model f p))
    (j : W → Y) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (hsi : Function.Involutive s)
    (h0 : s 0 = 0) (he : ∀ x t, f (x,s (t : CollarTime).val) = j (atTime c (a.incl x) t))
    (x : M) :
    ContMDiffAt W.model Y.model ∞ j (faceMap a x) ∧
    Function.Injective (mfderiv W.model Y.model j (faceMap a x)) := by
  let w := faceMap a x
  let z : M × CollarTime := (x,timeZero)
  let : Nonempty (M × CollarTime) := ⟨z⟩
  have hE := marked_open a c
  let e := hE.toOpenPartialHomeomorph (marked a c)
  have hzw : marked a c z = w := c.zero_section _
  have hw : w ∈ e.target := by
    rw [show e.target = range (marked a c) from hE.toOpenPartialHomeomorph_target _]
    exact ⟨z,hzw⟩
  have hc := e.symm.continuousAt hw
  have eq : ∀ᶠ y in 𝓝 w, marked a c (e.symm y) = y := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    exact e.right_inv hy
  obtain ⟨hp,ht,hb⟩ := marking_regular a hm c hc.fst hc.snd eq
  let p := fun y => (e.symm y).1
  let t := fun y => (e.symm y).2.val
  let P := fun y => (p y,(s ∘ t) y)
  have hp' : ContMDiffAt W.model M.model ∞ p w := hp
  have ht' : ContMDiffAt W.model 𝓘(ℝ) ∞ t w := ht
  have hP : ContMDiffAt W.model (M.model.prod 𝓘(ℝ)) ∞ P w :=
    hp'.prodMk ((hs.contMDiff _).comp w ht')
  have hz : e.symm w = z := by rw [← hzw]; exact hE.toOpenPartialHomeomorph_left_inv _
  have hmP : P w ∈ univ ×ˢ Ioo (-1) 1 := by
    refine ⟨trivial,?_⟩
    change s (e.symm w).2.val ∈ Ioo (-1) 1
    rw [hz]
    change s 0 ∈ Ioo (-1) 1
    rw [h0]; norm_num
  have hPi : Function.Injective (mfderiv W.model (M.model.prod 𝓘(ℝ)) P w) := by
    unfold P
    rw [mfderiv_prodMk (hp'.mdifferentiableAt (by simp))
      (((hs.contMDiff _).comp w ht').mdifferentiableAt (by simp)),
      mfderiv_comp w (hs.contMDiff.mdifferentiable (by simp) _) (ht'.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    intro v u huv
    apply hb.1
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    exact Prod.ext h1 ((involution_diff hs hsi (t w)).1 h2)
  have hj : j =ᶠ[𝓝 w] f ∘ P := by
    filter_upwards [eq] with y hy
    exact (congrArg j hy.symm).trans (he (p y) (e.symm y).2).symm
  have hf' := hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmP)
  refine ⟨(hf'.comp w hP).congr_of_eventuallyEq hj,?_⟩
  change Function.Injective (mfderiv W.model Y.model j w)
  rw [hj.mfderiv_eq,mfderiv_comp w (hf'.mdifferentiableAt (by simp))
    (hP.mdifferentiableAt (by simp))]
  intro v u h
  exact hPi ((hi _ hmP).1 h)

section Assembly
variable {A B : Manifold} {X : Type} [TopologicalSpace X]
variable {a : Face M A} {b : Face M B}

def SideCovered (a : Face M A) (i : A → X)
    (S : Set (ModelChart (M.dim+1) .halfSpace X)) :=
  ∀ x ∉ range (faceMap a), ∃ e ∈ S, i x ∈ e.source ∧
    (x ∈ Boundary A ↔ (e (i x)).val ∈ SmoothManifolds.BoundaryData.modelFace (M.dim+1) .halfSpace) ∧
    ∃ (g : Euclidean A.dim → Euclidean (M.dim+1)) (h : Euclidean (M.dim+1) → Euclidean A.dim),
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ Function.LeftInverse h g ∧
      ∀ᶠ y in 𝓝 x, (e (i y)).val = g (extChartAt A.model x y)

variable [T2Space X] [SecondCountableTopology X]

theorem side_regular (a : Face M A) (i : A → X) (hi : Topology.IsClosedEmbedding i)
    {S : Set (ModelChart (M.dim+1) .halfSpace X)} (hs : IsContDiffAtlas ⊤ S)
    (hc : SideCovered a i S) (x : A) (hx : x ∉ range (faceMap a)) :
    let Y := fromAtlas (lastModel M.dim) (lastModel_val _) S hs
    let j : A → Y := i
    ContMDiffAt A.model Y.model ∞ j x ∧ Function.Injective (mfderiv A.model Y.model j x) ∧
      (j x ∈ Boundary Y ↔ x ∈ Boundary A) := by
  intro Y j
  obtain ⟨e,he,hxe,hb,g,h,hg,hh,hl,heq⟩ := hc x hx
  obtain ⟨hm,hin⟩ := regular_reparam (I := A.model) (x := x) hg hh hl
  have H := chart_criterion Y (f := j) (x := x) hi.continuous.continuousAt (e := e)
    he hxe hm heq hin
  exact ⟨H.1,H.2,(fromAtlas_boundary _ _ S hs he hxe).trans hb.symm⟩

theorem assembly_side (a : Face M A) (c : Collar A) (i : A → X)
    (hi : Topology.IsClosedEmbedding i) (hm : Closed M)
    {S : Set (ModelChart (M.dim+1) .halfSpace X)} (hs : IsContDiffAtlas ⊤ S)
    (hc : SideCovered a i S)
    (f : M × ℝ → X) (hf : Topology.IsOpenEmbedding (f ∘ stripIn))
    (hfc : ContinuousOn f (univ ×ˢ Ioo (-1) 1))
    (hchart : ∀ x : M, seamChart hf hm x ∈ S)
    (s : ℝ → ℝ) (hsm : ContDiff ℝ ∞ s) (hsi : Function.Involutive s)
    (h0 : s 0 = 0) (he : ∀ x t, f (x,s (t : CollarTime).val) = i (atTime c (a.incl x) t)) :
    let Y := fromAtlas (lastModel M.dim) (lastModel_val _) S hs
    let j : A → Y := i
    Embedding A Y j ∧ j ⁻¹' Boundary Y = Boundary A \ range (faceMap a) := by
  intro Y j
  have H (x : A) : ContMDiffAt A.model Y.model ∞ j x ∧
      Function.Injective (mfderiv A.model Y.model j x) ∧
      (j x ∈ Boundary Y ↔ x ∈ Boundary A \ range (faceMap a)) := by
    by_cases hx : x ∈ range (faceMap a)
    · obtain ⟨z,rfl⟩ := hx
      have hF := seam_regular S hs hm hf hfc hchart
      have hi' := inclusion_at_seam a hm c Y (f := f) hF.1 hF.2 j s hsm hsi h0 he z
      refine ⟨hi'.1,hi'.2,iff_of_false ?_ (fun h => h.2 (mem_range_self _))⟩
      have eq : i (faceMap a z) = f (z,0) := by
        have hz := he z timeZero
        change f (z,s 0) = i (c.toHomeomorph (a.incl z,timeZero)).val at hz
        rw [h0,c.zero_section] at hz
        exact hz.symm
      have mem : i (faceMap a z) ∈ (seamChart hf hm z).source := by
        rw [eq]
        exact (seamChart_source hf hm z (z,⟨0,by norm_num⟩)).mpr (mem_extChartAt_source _)
      exact fun h => seamChart_interior hf hm z mem
        ((fromAtlas_boundary (lastModel _) (lastModel_val _) S hs (hchart z) mem).mp h)
    · obtain ⟨h1,h2,h3⟩ := side_regular a i hi hs hc x hx
      exact ⟨h1,h2,h3.trans (iff_of_eq (by simp [hx]))⟩
  exact ⟨⟨⟨fun x => (H x).1,fun x => (H x).2.1⟩,hi.isEmbedding⟩,
    Set.ext fun x => (H x).2.2⟩

def AtlasConstruction : Prop :=
  ∀ {M A B : Manifold} [CompactSpace A] [CompactSpace B] (hm : Closed M)
    {a : Face M A} {b : Face M B} (J : Joined a b) (c : Collar A) (d : Collar B)
    {F : Strip M → J.space} (hf : Topology.IsOpenEmbedding F),
    (∀ z, F (negHalf z) = J.left (marked a c z)) →
    (∀ z, F (posHalf z) = J.right (marked b d z)) →
    ∃ S : Set (ModelChart (M.dim+1) .halfSpace J.space), IsContDiffAtlas ⊤ S ∧
      SideCovered a J.left S ∧ SideCovered b J.right S ∧
      ∀ x : M, seamChart hf hm x ∈ S

theorem glue_of_atlas (H : AtlasConstruction) : CollarSpec.glue := by
  intro A B M _ _ hm a b c d
  let : CompactSpace M := hm.1
  obtain ⟨J⟩ := joined_exists a b
  obtain ⟨f,hl,hr,hf,hc,ho⟩ := J.signed c d
  obtain ⟨S,hs,hA,hB,hS⟩ := H hm J c d hf (fun z => hl z.1 z.2) (fun z => hr z.1 z.2)
  let Y := fromAtlas (lastModel M.dim) (lastModel_val _) S hs
  let i : A → Y := J.left
  let j : B → Y := J.right
  have h1 := assembly_side a c J.left J.left_closed hm hs hA f hf hc hS
    (fun t => -t) contDiff_id.neg neg_neg neg_zero hl
  have h2 := assembly_side b d J.right J.right_closed hm hs hB f hf hc hS
    id contDiff_id (fun _ => rfl) rfl hr
  have h3 := seam_regular S hs hm hf hc hS
  refine ⟨Y,J.compact,i,j,a.dim.symm,h1.1,h2.1,J.cover,J.seam,?_,f,hl,hr,h3.1,ho,h3.2⟩
  change Boundary Y = i '' (Boundary A \ range (faceMap a)) ∪ j '' (Boundary B \ range (faceMap b))
  have hL : i ⁻¹' Boundary Y = Boundary A \ range (faceMap a) := h1.2
  have hR : j ⁻¹' Boundary Y = Boundary B \ range (faceMap b) := h2.2
  have hC : range i ∪ range j = univ := J.cover
  rw [← hL,← hR,image_preimage_eq_inter_range,image_preimage_eq_inter_range,
    ← inter_union_distrib_left,hC,inter_univ]

end Assembly

section Sides
open SmoothManifolds.BoundaryData

theorem recenter {n d : ℕ} {k : SmoothManifolds.ModelKind} (hn : n = d+1)
    (x : ModelSpace n k) :
    ∃ (e : OpenPartialHomeomorph (ModelSpace n k) (Half d))
      (g : Euclidean n → Euclidean (d+1)) (h : Euclidean (d+1) → Euclidean n),
      x ∈ e.source ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ Function.LeftInverse h g ∧
      (x.val ∈ modelFace n k ↔ (e x).val ∈ modelFace (d+1) .halfSpace) ∧
      ∀ y ∈ e.source, (e y).val = g y.val := by
  subst n
  cases k with
  | halfSpace =>
    exact ⟨OpenPartialHomeomorph.refl _,id,id,trivial,contDiff_id,contDiff_id,
      fun _ => rfl,Iff.rfl,fun _ _ => rfl⟩
  | euclidean =>
    let j := Fin.last d
    let v : Euclidean (d+1) := fun _ => 1 - x.val j
    let g := fun y : Euclidean (d+1) => y + v
    let h := fun y : Euclidean (d+1) => y - v
    have hg : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
    have hh : ContDiff ℝ ∞ h := contDiff_id.sub contDiff_const
    let P := lastModel d
    have hp (y : Euclidean (d+1)) (hy : 0 < y j) : (P.symm y).val = y :=
        congrArg Subtype.val (P.left_inv (⟨y,hy.le⟩ : Half d))
    let e : OpenPartialHomeomorph (ModelSpace (d+1) .euclidean) (Half d) := {
      toFun := fun z => P.symm (g z.val)
      invFun := fun z => ⟨h z.val,trivial⟩
      source := {z | 0 < g z.val j}
      target := {z | 0 < z.val j}
      map_source' := fun z hz => by
        change 0 < (P.symm (g z.val)).val j
        rwa [hp _ hz]
      map_target' := fun z hz => by
        change 0 < (z.val - v + v) j
        rw [sub_add_cancel]; exact hz
      left_inv' := fun z hz => Subtype.ext (by
        change (P.symm (g z.val)).val - v = z.val
        rw [hp _ hz]; exact add_sub_cancel_right _ _)
      right_inv' := fun z _ => by
        change P.symm (z.val - v + v) = z
        rw [sub_add_cancel]; exact P.left_inv z
      open_source := isOpen_lt continuous_const
        ((continuous_apply j).comp (hg.continuous.comp continuous_subtype_val))
      open_target := isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)
      continuousOn_toFun := (P.continuous_symm.comp
        (hg.continuous.comp continuous_subtype_val)).continuousOn
      continuousOn_invFun := ((hh.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn }
    have hx : 0 < g x.val j := by change 0 < x.val j + (1-x.val j); linarith
    refine ⟨e,g,h,hx,hg,hh,fun y => add_sub_cancel_right _ _,?_,fun z hz => hp _ hz⟩
    change x.val ∈ (∅ : Set _) ↔ (P.symm (g x.val)).val j = 0
    rw [hp _ hx]
    exact iff_of_false (notMem_empty _) (ne_of_gt hx)

variable {A : Manifold} {X : Type} [TopologicalSpace X]
def SidePatch (a : Face M A) (i : A → X) (e : ModelChart (M.dim+1) .halfSpace X) :=
  e.source ⊆ i '' (range (faceMap a))ᶜ ∧
  ∃ (z : A) (g : Euclidean A.dim → Euclidean (M.dim+1)) (h : Euclidean (M.dim+1) → Euclidean A.dim),
    ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ Function.LeftInverse h g ∧
    ∀ y, i y ∈ e.source → y ∈ (extChartAt A.model z).source ∧
      (e (i y)).val = g (extChartAt A.model z y)

theorem side_patches [CompactSpace M] (a : Face M A) (i : A → X)
    (hi : Topology.IsClosedEmbedding i)
    (ho : ∀ U, IsOpen U → (∀ z, faceMap a z ∉ U) → IsOpen (i '' U)) :
    SideCovered a i {e | SidePatch a i e} := by
  intro x hx
  let : Nonempty A := ⟨x⟩
  let U := (range (faceMap a))ᶜ
  have hu : IsOpen U := (face_closed a).isClosed_range.isOpen_compl
  have hop : IsOpenMap (U.domRestrict i) := by
    intro s hs
    rw [show U.domRestrict i = i ∘ Subtype.val from rfl,image_comp]
    apply ho _ (hu.isOpenEmbedding_subtypeVal.isOpenMap s hs)
    rintro z ⟨y,_,hy⟩
    exact y.property ⟨z,hy.symm⟩
  let q := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i U) hi.continuous.continuousOn hop hu
  let C := chartAt (CSpace A) x
  obtain ⟨D,g,h,hxD,hg,hh,hl,hface,he⟩ := recenter a.dim (C x)
  let e := q.symm.trans (C.trans D)
  have m (y : A) (hy : i y ∈ e.source) : y ∈ U ∧ y ∈ C.source ∧ C y ∈ D.source := by
    have hy' : i y ∈ i '' U := hy.1
    have hu' : y ∈ U := hi.injective.mem_set_image.mp hy'
    have hy'' : q.symm (q y) ∈ (C.trans D).source := hy.2
    rw [q.left_inv hu'] at hy''
    exact ⟨hu',hy''⟩
  have hx' : i x ∈ e.source := by
    change q x ∈ (q.symm.trans (C.trans D)).source
    refine ⟨q.map_source hx,?_⟩
    change q.symm (q x) ∈ (C.trans D).source
    rw [q.left_inv hx]
    exact ⟨mem_chart_source _ _,hxD⟩
  have form (y : A) (hy : i y ∈ e.source) : e (i y) = D (C y) := by
    change D (C (q.symm (q y))) = _
    rw [q.left_inv (m y hy).1]
  have eq (y : A) (hy : i y ∈ e.source) : (e (i y)).val = g (extChartAt A.model x y) := by
    rw [form y hy,he _ (m y hy).2.2,ext_value]
  refine ⟨e,⟨fun _ hy => hy.1,x,g,h,hg,hh,hl,fun y hy =>
    ⟨by rw [extChartAt_source]; exact (m y hy).2.1,eq y hy⟩⟩,hx',?_,g,h,hg,hh,hl,?_⟩
  · rw [form x hx']
    exact (SmoothManifolds.intrinsicBoundary_iff_chart A.presentation C
      (A.compatible (chart_mem_atlas _ _)) x (mem_chart_source _ _)).trans hface
  · filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx')]
      with y hy
    exact eq y hy

abbrev Change {Z : Type} [TopologicalSpace Z] {n m : ℕ}
    (u : Z → Euclidean n) (v : Z → Euclidean m) (x : Z) :=
  SmoothManifolds.MapData.LocalCoordinateExtension ⊤ u v x

abbrev coords {n : ℕ} {k : SmoothManifolds.ModelKind} (e : ModelChart n k X) :=
  fun x => (e x).val

namespace Change
variable {n m l : ℕ} {x : X} {u : X → Euclidean n} {v : X → Euclidean m}
  {w : X → Euclidean l}

theorem trans (hu : Change u v x) (hv : Change v w x) : Change u w x :=
  SmoothManifolds.LocalCoordinateExtension.comp hv hu

theorem by_map {g : Euclidean n → Euclidean m} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ y in 𝓝 x, g (u y) = v y) : Change u v x :=
  ⟨univ,isOpen_univ,trivial,g,hg.contDiffOn,he⟩

theorem pull {Y : Type} [TopologicalSpace Y] {f : Y → X} {y : Y} (hu : Change u v x)
    (hf : ContinuousAt f y) (he : f y = x) : Change (u ∘ f) (v ∘ f) y :=
  SmoothManifolds.LocalCoordinateExtension.precomp hu hf he

theorem descend {Y : Type} [TopologicalSpace Y] {f : Y → X} {y : Y}
    (hf : map f (𝓝 y) = 𝓝 (f y)) (hu : Change (u ∘ f) (v ∘ f) y) :
    Change u v (f y) := by
  obtain ⟨U,hU,hz,g,hg,he⟩ := hu
  refine ⟨U,hU,hz,g,hg,?_⟩
  rw [← hf]
  exact he
end Change

theorem near_side {a : Face M A} {i : A → X} (hi : Topology.IsClosedEmbedding i)
    {e : ModelChart (M.dim+1) .halfSpace X} (he : SidePatch a i e) {x : A}
    (hx : i x ∈ e.source) : map i (𝓝 x) = 𝓝 (i x) := by
  rw [hi.isEmbedding.map_nhds_eq]
  apply nhdsWithin_eq_nhds.mpr
  exact mem_of_superset (e.open_source.mem_nhds hx) (he.1.trans (image_subset_range _ _))

theorem side_param {a : Face M A} {i : A → X} (hi : Topology.IsClosedEmbedding i)
    {e : ModelChart (M.dim+1) .halfSpace X} (he : SidePatch a i e) {x : A}
    (hx : i x ∈ e.source) :
    Change (coords e ∘ i) (extChartAt A.model x) x ∧
    Change (extChartAt A.model x) (coords e ∘ i) x := by
  obtain ⟨_,z,g,h,hg,hh,hl,hform⟩ := he
  have heq : ∀ᶠ y in 𝓝 x, (e (i y)).val = g (extChartAt A.model z y) := by
    filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)]
      with y hy
    exact (hform y hy).2
  have H (p q : A) (hp : x ∈ (extChartAt A.model p).source)
      (hq : x ∈ (extChartAt A.model q).source) :
      Change (extChartAt A.model p) (extChartAt A.model q) x := by
    have hc := A.presentation.smoothStructure.property.1.2 _
      (A.compatible (chart_mem_atlas (CSpace A) p)) _ (A.compatible (chart_mem_atlas (CSpace A) q))
    rw [extChartAt_source] at hp hq
    have ht := SmoothManifolds.chartContDiffAt_of_compatible hc hp hq
    rw [show (extChartAt A.model p : A → Euclidean A.dim) = coords (chartAt (CSpace A) p)
      from funext (ext_value p),show (extChartAt A.model q : A → Euclidean A.dim) =
        coords (chartAt (CSpace A) q) from funext (ext_value q)]
    exact ht
  have hz := (hform x hx).1
  refine ⟨Change.trans (Change.by_map hh ?_) (H z x hz (mem_extChartAt_source _)),
    Change.trans (H x z (mem_extChartAt_source _) hz) (Change.by_map hg (heq.mono fun _ hh => hh.symm))⟩
  filter_upwards [heq] with y hy
  exact (congrArg h hy).trans (hl _)

theorem side_change {a : Face M A} {i : A → X} (hi : Topology.IsClosedEmbedding i)
    {e d : ModelChart (M.dim+1) .halfSpace X} (he : SidePatch a i e) (hd : SidePatch a i d)
    {q : X} (hx : q ∈ e.source) (hy : q ∈ d.source) : ExtendsAt e d q := by
  obtain ⟨x,_,rfl⟩ := he.1 hx
  exact Change.descend (u := coords e) (v := coords d) (near_side hi he hx)
    ((side_param hi he hx).1.trans (side_param hi hd hy).2)

theorem interior_coord {x : A} (hx : x ∉ Boundary A) : A.model.IsInteriorPoint x := by
  have hr : range A.model = modelSet A.dim A.kind := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      rw [A.inclusion]
      exact q.property
    · exact fun h => ⟨⟨p,h⟩,A.inclusion _⟩
  unfold ModelWithCorners.IsInteriorPoint
  rw [hr,ext_value]
  by_contra h
  exact hx ⟨_,A.compatible (chart_mem_atlas _ x),mem_chart_source _ _,
    (SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr h⟩

theorem change_of_smooth {x z : A} (hx : x ∈ (extChartAt A.model z).source)
    (hi : A.model.IsInteriorPoint x) {d : ℕ} {f : A → Euclidean d}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt A.model 𝓘(ℝ,Euclidean d) ∞ f y) :
    Change (extChartAt A.model z) f x := by
  let e := extChartAt A.model z
  have ht : e x ∈ interior e.target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := A.model) (n := ∞)
      (by simp) (chart_mem_atlas (CSpace A) z) (by rwa [← extChartAt_source A.model])).mp hi
  have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm' hx
  have hfn : ∀ᶠ y in 𝓝 (e x), ContMDiffAt A.model 𝓘(ℝ,Euclidean d) ∞ f (e.symm y) :=
    hc.eventually (by rwa [e.left_inv hx])
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hfn
  refine ⟨V ∩ interior e.target,ho.inter isOpen_interior,⟨hv,ht⟩,f ∘ e.symm,?_,?_⟩
  · intro y hy
    have h1 : ContMDiffAt 𝓘(ℝ,Euclidean A.dim) A.model ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm z).contMDiffAt (mem_interior_iff_mem_nhds.mp hy.2)
    have h2 : ContMDiffAt A.model 𝓘(ℝ,Euclidean d) ∞ f (e.symm y) := hV hy.1
    exact (h2.comp y h1).contDiffAt.contDiffWithinAt
  · filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact congrArg f (e.left_inv hy)

theorem tuple_change (a : Face M A) (c : Collar A) (z : M × CollarTime) :
    let y := marked a c z
    let e := chartAt (CSpace A) (a.incl z.1).val
    let T := fun w : M × CollarTime => joinTime (horizontal a e w.1,w.2.val)
    Change T (extChartAt A.model y ∘ marked a c) z := by
  intro y e T
  let d := chartAt (CSpace A) y
  have he := A.compatible (chart_mem_atlas (CSpace A) (a.incl z.1).val)
  have hd := A.compatible (chart_mem_atlas (CSpace A) y)
  have H := c.smooth_forward e d he hd (a.incl z.1,z.2)
    (mem_chart_source _ _) (mem_chart_source _ _)
  have hinc : Continuous a.incl := a.embed.2.continuous.subtype_mk _
  let r := fun w : M × CollarTime => (a.incl w.1,w.2)
  have hr : Continuous r := (hinc.comp continuous_fst).prodMk continuous_snd
  have h := SmoothManifolds.LocalCoordinateExtension.precomp H
    (hr.continuousAt (x := z)) rfl
  apply SmoothManifolds.LocalCoordinateExtension.congr h
  exact Eventually.of_forall (fun w => (ext_value y (marked a c w)).symm)

def signedCoord (x : M) (s : ℝ → ℝ) (z : M × CollarTime) :=
  joinTime (extChartAt M.model x z.1,2+s z.2.val)

theorem horizontal_change (a : Face M A) (hm : Closed M) (x z : M)
    (hx : z ∈ (extChartAt M.model x).source) :
    Change (extChartAt M.model x)
      (horizontal a (chartAt (CSpace A) (a.incl z).val)) z := by
  have hi : M.model.IsInteriorPoint z := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change z ∉ M.model.boundary M
    simp [hm.2]
  apply change_of_smooth hx hi
  let e := chartAt (CSpace A) (a.incl z).val
  have hc : Continuous (faceMap a) := a.embed.2.continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds (x := faceMap a z) (mem_chart_source _ _))] with y hy
  have he : ContMDiffAt A.model 𝓘(ℝ,Euclidean A.dim) ∞
      (extChartAt A.model (a.incl z).val) (faceMap a y) := contMDiffAt_extChartAt' hy
  have hsm := he.comp y (show ContMDiffAt M.model A.model ∞ (faceMap a) y from a.embed.1.1 y)
  apply contMDiffAt_pi_module_iff.mpr
  intro j
  have hh := contMDiffAt_pi_module_iff.mp hsm
    (⟨j.val,lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩ : Fin A.dim)
  simp only [Function.comp_apply,ext_value] at hh
  exact hh

theorem signed_to_side (a : Face M A) (hm : Closed M) (c : Collar A)
    (x : M) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (hs' : Function.Involutive s)
    (z : M × CollarTime) (hx : z.1 ∈ (extChartAt M.model x).source) :
    Change (signedCoord x s) (extChartAt A.model (marked a c z) ∘ marked a c) z := by
  apply Change.trans _ (tuple_change a c z)
  obtain ⟨U,hU,hu,G,hG,hg⟩ := horizontal_change a hm x z.1 hx
  let P : Euclidean (M.dim+1) → Euclidean M.dim := fun v => Fin.init v
  let t : Euclidean (M.dim+1) → ℝ := fun v => v (Fin.last M.dim)
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr (fun i =>
    contDiff_apply ℝ (fun _ : Fin (M.dim+1) => ℝ) i.castSucc)
  have ht : ContDiff ℝ ∞ t := contDiff_apply ℝ (fun _ : Fin (M.dim+1) => ℝ) _
  let F := fun v => joinTime (G (P v),s (t v - 2))
  have hF : ContDiffOn ℝ ∞ F (P ⁻¹' U) := (joinTime_smooth _).comp_contDiffOn
    ((hG.comp hP.contDiffOn (mapsTo_preimage P U)).prodMk
      (hs.comp (ht.sub contDiff_const)).contDiffOn)
  refine ⟨P ⁻¹' U,hU.preimage hP.continuous,?_,F,hF,?_⟩
  · change P (signedCoord x s z) ∈ U
    simpa only [P,signedCoord,joinTime,Fin.init_snoc] using hu
  · filter_upwards [(continuous_fst (Y := CollarTime)).continuousAt.eventually hg] with w hw
    simp only [F,P,t,signedCoord,joinTime,Fin.init_snoc,Fin.snoc_last,add_sub_cancel_left,
      hs' _,hw]

theorem side_to_signed (a : Face M A) (hm : Closed M) (c : Collar A)
    (x : M) (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s)
    (z : M × CollarTime) (hx : z.1 ∈ (extChartAt M.model x).source)
    (hy : marked a c z ∉ Boundary A) :
    Change (extChartAt A.model (marked a c z) ∘ marked a c) (signedCoord x s) z := by
  let : Nonempty (M × CollarTime) := ⟨z⟩
  let i := marked a c
  have hi := marked_open a c
  let e := hi.toOpenPartialHomeomorph i
  have hl (w) : e.symm (i w) = w := hi.toOpenPartialHomeomorph_left_inv _
  have hz : i z ∈ e.target := e.map_source (show z ∈ e.source from trivial)
  have hdom : (e.symm (i z)).1 ∈ (extChartAt M.model x).source := by rwa [hl]
  have hsm : ∀ᶠ y in 𝓝 (i z), ContMDiffAt A.model 𝓘(ℝ,Euclidean (M.dim+1)) ∞
      (signedCoord x s ∘ e.symm) y := by
    have hn := (e.symm.continuousAt hz).fst.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hdom)
    filter_upwards [hn,e.open_target.mem_nhds hz] with y h1 h2
    have hc := e.symm.continuousAt h2
    have eq : ∀ᶠ y' in 𝓝 y, i (e.symm y') = y' := by
      filter_upwards [e.open_target.mem_nhds h2] with w hw
      exact e.right_inv hw
    obtain ⟨hp,ht,_⟩ := marking_regular a hm c hc.fst hc.snd eq
    have hE : ContMDiffAt M.model 𝓘(ℝ,Euclidean M.dim) ∞ (extChartAt M.model x)
        (e.symm y).1 := contMDiffAt_extChartAt' (by rw [← extChartAt_source M.model]; exact h1)
    have ht' : ContMDiffAt A.model 𝓘(ℝ) ∞ (fun w => 2+s (e.symm w).2.val) y :=
      (contMDiffAt_const (c := (2:ℝ))).add ((hs.contMDiff _).comp y ht)
    exact ((joinTime_smooth _).contMDiff _).comp y ((hE.comp y hp).prodMk_space ht')
  have H := change_of_smooth (mem_extChartAt_source (i z)) (interior_coord hy) hsm
  have q := H.pull (hi.continuous.continuousAt (x := z)) rfl
  apply SmoothManifolds.LocalCoordinateExtension.congr q
  exact Eventually.of_forall fun w => congrArg (signedCoord x s) (hl w)

theorem marked_interior (a : Face M A) (c : Collar A) (z : M × CollarTime)
    (hz : marked a c z ∉ range (faceMap a)) : marked a c z ∉ Boundary A := by
  intro hb
  let q : Boundary A := ⟨marked a c z,hb⟩
  have h : (q,timeZero) = (a.incl z.1,z.2) :=
    c.toHomeomorph.injective (Subtype.ext (c.zero_section q))
  have eq : q = a.incl z.1 := congrArg (fun p : CollarSource A.presentation => p.1) h
  exact hz ⟨z.1,congrArg Subtype.val eq.symm⟩

theorem mixed_change {a : Face M A} (hm : Closed M) (c : Collar A)
    {i : A → X} (hi : Topology.IsClosedEmbedding i)
    {F : Strip M → X} (hf : Topology.IsOpenEmbedding F)
    (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (hs' : Function.Involutive s)
    (ht : ∀ t : CollarTime, s t.val ∈ Ioo (-1) 1)
    (heq : ∀ z : M × CollarTime, F (z.1,⟨s z.2.val,ht z.2⟩) = i (marked a c z))
    (hr : ∀ y, y ∉ range (faceMap a) → i y ∈ range F → y ∈ range (marked a c))
    {e : ModelChart (M.dim+1) .halfSpace X} (he : SidePatch a i e)
    (x : M) {q : X} (h1 : q ∈ e.source) (h2 : q ∈ (seamChart hf hm x).source) :
    ExtendsAt e (seamChart hf hm x) q ∧ ExtendsAt (seamChart hf hm x) e q := by
  obtain ⟨y,hy,rfl⟩ := he.1 h1
  have hmem : i y ∈ range F := by obtain ⟨w,_,hw⟩ := h2; exact ⟨w,hw⟩
  obtain ⟨z,rfl⟩ := hr y hy hmem
  let j := i ∘ marked a c
  have hx : z.1 ∈ (extChartAt M.model x).source :=
    (seamChart_source hf hm x (z.1,⟨s z.2.val,ht z.2⟩)).mp (by rwa [heq])
  have hj : map j (𝓝 z) = 𝓝 (j z) := by
    rw [show j = i ∘ marked a c from rfl,← map_map,(marked_open a c).map_nhds_eq]
    exact near_side hi he h1
  have he' : coords (seamChart hf hm x) ∘ j = signedCoord x s := by
    funext w
    change (seamChart hf hm x (i (marked a c w))).val = _
    rw [← heq]
    exact seamChart_apply hf hm x (w.1,⟨s w.2.val,ht w.2⟩)
  have h := side_param hi he h1
  have hc := (marked_open a c).continuous.continuousAt (x := z)
  constructor
  · apply Change.descend (u := coords e) (v := coords (seamChart hf hm x)) hj
    rw [he']
    exact (h.1.pull hc rfl).trans (side_to_signed a hm c x s hs z hx (marked_interior a c z hy))
  · apply Change.descend (u := coords (seamChart hf hm x)) (v := coords e) hj
    rw [he']
    exact (signed_to_side a hm c x s hs hs' z hx).trans (h.2.pull hc rfl)
end Sides

/-- Glue the two old atlases away from the identified face, adding
signed product coordinates throughout the open bicollar. -/
theorem construct_atlas : AtlasConstruction := by
  intro M A B _ _ hm a b J c d F hf hl hr
  let : CompactSpace M := hm.1
  let S : Set (ModelChart (M.dim+1) .halfSpace J.space) :=
    {e | SidePatch a J.left e ∨ SidePatch b J.right e ∨ ∃ x, seamChart hf hm x = e}
  have hS (x : M) : seamChart hf hm x ∈ S := Or.inr (Or.inr ⟨x,rfl⟩)
  have ha : SideCovered a J.left S := by
    intro x hx
    obtain ⟨e,h,h'⟩ := side_patches a J.left J.left_closed (fun _ => J.left_open) x hx
    exact ⟨e,Or.inl h,h'⟩
  have hb : SideCovered b J.right S := by
    intro x hx
    obtain ⟨e,h,h'⟩ := side_patches b J.right J.right_closed (fun _ => J.swap.left_open) x hx
    exact ⟨e,Or.inr (Or.inl h),h'⟩
  have cover : IsAtlas S := by
    intro q
    have hq : q ∈ range J.left ∪ range J.right := by rw [J.cover]; trivial
    rcases hq with ⟨x,rfl⟩|⟨y,rfl⟩
    · by_cases hx : x ∈ range (faceMap a)
      · obtain ⟨z,rfl⟩ := hx
        refine ⟨_,hS z,?_⟩
        have eq : F (negHalf (z,timeZero)) = J.left (faceMap a z) :=
          (hl _).trans (congrArg J.left (c.zero_section _))
        rw [← eq,seamChart_source]
        exact mem_extChartAt_source _
      · obtain ⟨e,h,hx',_⟩ := ha x hx
        exact ⟨e,h,hx'⟩
    · by_cases hy : y ∈ range (faceMap b)
      · obtain ⟨z,rfl⟩ := hy
        refine ⟨_,hS z,?_⟩
        have eq : F (posHalf (z,timeZero)) = J.right (faceMap b z) :=
          (hr _).trans (congrArg J.right (d.zero_section _))
        rw [← eq,seamChart_source]
        exact mem_extChartAt_source _
      · obtain ⟨e,h,hy',_⟩ := hb y hy
        exact ⟨e,h,hy'⟩
  have sep {e e' : ModelChart (M.dim+1) .halfSpace J.space} (he : SidePatch a J.left e)
      (he' : SidePatch b J.right e') {q : J.space} (h : q ∈ e.source) (h' : q ∈ e'.source) :
      False := by
    obtain ⟨x,hx,rfl⟩ := he.1 h
    obtain ⟨y,_,hy⟩ := he'.1 h'
    obtain ⟨z,hz,_⟩ := (J.seam x y).mp hy.symm
    exact hx ⟨z,hz⟩
  have lmem (x : A) (hx : x ∉ range (faceMap a)) (h : J.left x ∈ range F) :
      x ∈ range (marked a c) := by
    obtain ⟨p,hp⟩ := h
    rcases half_cover p with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact ⟨z,J.left_closed.injective ((hl _).symm.trans hp)⟩
    · obtain ⟨u,hu,_⟩ := (J.seam _ _).mp (hp.symm.trans (hr _))
      exact (hx ⟨u,hu⟩).elim
  have rmem (y : B) (hy : y ∉ range (faceMap b)) (h : J.right y ∈ range F) :
      y ∈ range (marked b d) := by
    obtain ⟨p,hp⟩ := h
    rcases half_cover p with ⟨z,rfl⟩|⟨z,rfl⟩
    · obtain ⟨u,_,hu⟩ := (J.seam _ _).mp ((hl _).symm.trans hp)
      exact (hy ⟨u,hu⟩).elim
    · exact ⟨z,J.right_closed.injective ((hr _).symm.trans hp)⟩
  have left {e : ModelChart (M.dim+1) .halfSpace J.space} := mixed_change hm c J.left_closed hf (fun t => -t) contDiff_id.neg neg_neg
    (fun t => (minus t).property) hl lmem (e := e)
  have right {e : ModelChart (M.dim+1) .halfSpace J.space} := mixed_change hm d J.right_closed hf id contDiff_id (fun _ => rfl)
    (fun t => (plus t).property) hr rmem (e := e)
  refine ⟨S,atlas_of_extends S cover ?_,ha,hb,hS⟩
  intro e he e' he' q h h'
  rcases he with he|he|⟨x,rfl⟩ <;> rcases he' with he'|he'|⟨y,rfl⟩
  · exact side_change J.left_closed he he' h h'
  · exact (sep he he' h h').elim
  · exact (left he y h h').1
  · exact (sep he' he h' h).elim
  · exact side_change J.right_closed he he' h h'
  · exact (right he y h h').1
  · exact (left he' x h' h).2
  · exact (right he' x h' h).2
  · exact seam_change hf hm x y h h'

theorem glue : CollarSpec.glue := glue_of_atlas construct_atlas


open scoped InnerProductSpace in
/-- For the orthogonal block metric, the tangent identity in `neat`
identifies the normal fibers by the same coordinate inclusion at every
collar time. The added spatial coordinates are free and height is zero. -/
theorem collar_normal {n k : ℕ} (f : W → E n × E k × ℝ) (u : M → E n)
    (w : W) (x : M) (ht : tangents W f w = tangents M u x ×ˢ ({0} ×ˢ univ))
    (v : E n) (b : E k) (s : ℝ) :
    (∀ z ∈ tangents W f w, ⟪v,z.1⟫_ℝ + ⟪b,z.2.1⟫_ℝ + s * z.2.2 = 0) ↔
      (∀ a ∈ tangents M u x, ⟪v,a⟫_ℝ = 0) ∧ s = 0 := by
  rw [ht]
  constructor
  · intro h
    have h0 : 0 ∈ tangents M u x := ⟨0,map_zero _⟩
    exact ⟨fun a ha => by simpa using h (a,0,0) ⟨ha,rfl,trivial⟩,
      by simpa using h (0,0,1) ⟨h0,rfl,trivial⟩⟩
  · rintro ⟨h,rfl⟩ ⟨a,c,t⟩ ⟨ha,hc,_⟩
    change c = 0 at hc
    simp [hc,h a ha]

/-- Vertical translation identifies the original and rounded quadrants
in the coordinates (difference, sum). It fixes the complement of the strip. -/
theorem rounding_homeomorph {ε : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, ε ≤ |x| → g x = |x|) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ p, (e p).1 = p.1 ∧ (e p).2 - g (e p).1 = p.2 - |p.1|) ∧
      ∀ p, ε ≤ |p.1| → e p = p := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun p => (p.1,p.2 - |p.1| + g p.1)
    invFun := fun p => (p.1,p.2 - g p.1 + |p.1|)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp
    continuous_toFun := by have := hg.continuous; fun_prop
    continuous_invFun := by have := hg.continuous; fun_prop }
  refine ⟨e,fun p => ⟨rfl,add_sub_cancel_right _ _⟩,?_⟩
  rintro ⟨x,y⟩ h
  exact Prod.ext rfl (show y - |x| + g x = y by rw [he x h,sub_add_cancel])

end IndexGeometry.TOP05.Collars
