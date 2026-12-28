import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProductChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameInterior
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace JointTopology.DProductChart
open SmoothManifolds ModelData PairData DiskCollar DiskFill FrameBoundary Set Filter Topology RegularLevelData
open ProductChart DDiskCollar DDiskFill Module
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)}
  {f : M → W d} {g h : SmoothMaps L S} {ψ : Plane → W d}
  {A B : Plane → Columns d} {Φ : Box d → W d} {U : Set Plane}

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : E → H} {x : E}

theorem inverseGerm (hs : ContDiffAt ℝ ∞ F x)
    (hi : Function.Bijective (fderiv ℝ F x)) :
    map F (𝓝 x) = 𝓝 (F x) ∧ ∀ J : H → E, (∀ᶠ y in 𝓝 x, J (F y) = y) →
      ContDiffAt ℝ ∞ J (F x) := by
  let := FiniteDimensional.complete ℝ E
  let e := (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hi).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : E →L[ℝ] H) x :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hh := hs.hasStrictFDerivAt' he (by simp)
  exact ⟨hh.map_nhds_eq_of_equiv, fun _ hj =>
    (hs.to_localInverse he (by simp)).congr_of_eventuallyEq (hh.localInverse_unique hj)⟩

theorem invertibleNear (hs : ContDiffAt ℝ ∞ F x)
    (hi : Function.Bijective (fderiv ℝ F x)) :
    ∀ᶠ y in 𝓝 x, Function.Bijective (fderiv ℝ F y) := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hi).toContinuousLinearEquiv
  have h : (fderiv ℝ F x).IsInvertible := ⟨e,rfl⟩
  filter_upwards [(hs.continuousAt_fderiv (by simp)).eventually h.eventually_nhds] with y hy
  obtain ⟨l,hl⟩ := hy
  rw [← hl]
  exact l.bijective
end

/-- Central values and normal derivatives, expressed along the two families of coordinate lines. -/
def JetsAt (ψ : Plane → W d) (A B : Plane → Columns d) (Φ : Box d → W d) (p : Plane) :=
  (∀ᶠ z in 𝓝 ((p,0) : Box d), ContDiffAt ℝ ∞ Φ z) ∧ Φ (p,0) = ψ p ∧
  ∀ i, HasDerivAt (fun t : ℝ => Φ (p,t • Pi.single i 1,0)) (A p i) 0 ∧
    HasDerivAt (fun t : ℝ => Φ (p,0,t • Pi.single i 1)) (B p i) 0

def thick (ψ : Plane → W d) (A B : Plane → Columns d) (z : Box d) :=
  ψ z.1 + (∑ i, z.2.1 i • A z.1 i) + ∑ i, z.2.2 i • B z.1 i

theorem thickJets (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ ψ U)
    (ha : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ B U) {p : Plane} (hp : p ∈ U) :
    JetsAt ψ A B (thick ψ A B) p := by
  refine ⟨?_,by simp [thick],?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds hp)] with z hz
    have a := (ha.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst
    have b := (hb.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst
    have c := (hs.contDiffAt (ho.mem_nhds hz)).comp z contDiffAt_fst
    unfold thick
    refine (c.add (ContDiffAt.sum fun i _ => ?_)).add (ContDiffAt.sum fun i _ => ?_)
    · exact ContDiffAt.smul (show ContDiffAt ℝ ∞ (fun z : Box d => z.2.1 i) z by fun_prop) (contDiffAt_pi.mp a i)
    · exact ContDiffAt.smul (show ContDiffAt ℝ ∞ (fun z : Box d => z.2.2 i) z by fun_prop) (contDiffAt_pi.mp b i)
  intro i
  constructor
  · simpa [thick,Pi.single_apply,ite_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (A p i))
  · simpa [thick,Pi.single_apply,ite_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (B p i))

theorem vertical {p : Plane} (hj : JetsAt ψ A B Φ p) (i : Fin d) :
    fderiv ℝ Φ (p,0) (0,Pi.single i 1,0) = A p i ∧
    fderiv ℝ Φ (p,0) (0,0,Pi.single i 1) = B p i := by
  have hd := (hj.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hu : HasDerivAt (fun t : ℝ => t • (Pi.single i 1 : N d)) (Pi.single i 1) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : N d)
  have hc := hasDerivAt_const (0:ℝ) (0 : N d)
  have hp := hasDerivAt_const (0:ℝ) p
  exact ⟨(hd.comp_hasDerivAt_of_eq 0 (hp.prodMk (hu.prodMk hc)) (by simp; rfl)).unique (hj.2.2 i).1,
    (hd.comp_hasDerivAt_of_eq 0 (hp.prodMk (hc.prodMk hu)) (by simp; rfl)).unique (hj.2.2 i).2⟩

/-- Replace the thickening near one corner, leaving the other germ unchanged. The cutoff depends only on the base, so it is constant along each normal line. -/
theorem patch {C : Box d → W d} {p q : Plane} (hne : p ≠ q)
    (hj : ∀ x ∈ U, JetsAt ψ A B Φ x)
    (hc : ∀ᶠ x in 𝓝 p, JetsAt ψ A B C x) :
    ∃ F, (∀ x ∈ U, JetsAt ψ A B F x) ∧ F =ᶠ[𝓝 (p,0)] C ∧ F =ᶠ[𝓝 (q,0)] Φ := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.and (isOpen_ne.eventually_mem hne))
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have outside (x : Plane) (hx : ¬ (JetsAt ψ A B C x ∧ x ≠ q)) :
      b =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    rw [b.tsupport_eq]
    exact mt (@hs x) hx
  let F := fun z : Box d => Φ z + b z.1 • (C z - Φ z)
  have zero (x : Plane) (hx : b =ᶠ[𝓝 x] 0) : F =ᶠ[𝓝 (x,0)] Φ := by
    filter_upwards [(continuous_fst.tendsto ((x,0) : Box d)).eventually hx] with z hz
    simp [F,hz]
  refine ⟨F,?_,?_,zero q (outside q (by simp))⟩
  · intro x hx
    have h := hj x hx
    by_cases H : JetsAt ψ A B C x
    · refine ⟨?_,by simp [F,H.2.1,h.2.1],fun i => ⟨?_,?_⟩⟩
      · filter_upwards [h.1,H.1] with z a c
        exact a.add ((b.contDiff.contDiffAt.comp z contDiffAt_fst).smul (c.sub a))
      · simpa only [sub_self,smul_zero,add_zero] using!
          (h.2.2 i).1.add (((H.2.2 i).1.sub (h.2.2 i).1).const_smul (b x))
      · simpa only [sub_self,smul_zero,add_zero] using!
          (h.2.2 i).2.add (((H.2.2 i).2.sub (h.2.2 i).2).const_smul (b x))
    · have he := outside x (fun a => H a.1)
      refine ⟨?_,(zero x he).eq_of_nhds.trans h.2.1,?_⟩
      · filter_upwards [h.1,(zero x he).eventuallyEq_nhds] with z a e
        exact a.congr_of_eventuallyEq e
      · simpa [F,show b x = 0 from he.eq_of_nhds] using h.2.2
  · filter_upwards [(continuous_fst.tendsto ((p,0) : Box d)).eventually b.eventuallyEq_one] with z hz
    simp [F,hz]

/-- Pull the signed sheet charts back by the planar inverse and check their prescribed normal derivatives. -/
theorem localCorner {r : ℝ} (hr : r = 0 ∨ r = 1)
    (hc : cornerFrames f g h ψ A B r)
    (hb : Function.Bijective (fderiv ℝ (planar r) (r,r)))
    (hj : ∃ j : Plane → Plane, (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ j p) ∧
      ∀ᶠ q in 𝓝 ((r,r) : Plane), j (planar r q) = q) :
    ∃ C, (∀ᶠ p in 𝓝 (alpha r), JetsAt ψ A B C p) ∧
      ∀ F, F =ᶠ[𝓝 (alpha r,0)] C → signedCorner f (arc g) (arc h) F r := by
  obtain ⟨X,Y,hx,hy,ha,hs,_,ε,δ,he,hd,hg⟩ := hc
  obtain ⟨j,hjs,hji⟩ := hj
  let P := productMap f X Y (f (arc g r))
  let K := fun z : Box d => (((j z.1).1,ε * z.2.1),((j z.1).2,δ * z.2.2))
  have ep : planar r (r,r) = alpha r := by
    rcases hr with rfl|rfl <;> ext <;> norm_num [planar,alpha,beta,height]
  have cp : ContDiff ℝ ∞ (planar r) := by unfold planar alpha beta height; fun_prop
  have tp : Tendsto (planar r) (𝓝 (r,r)) (𝓝 (alpha r)) := ep ▸ cp.continuous.tendsto _
  refine ⟨P ∘ K,?_,?_⟩
  · have eq := (inverseGerm cp.contDiffAt hb).1
    rw [ep] at eq
    rw [← eq,eventually_map]
    have hq : Continuous (fun p : Plane => ((p.1,(0:N d)),(p.2,(0:N d)))) := by fun_prop
    filter_upwards [hji,hg,tp.eventually (eventually_eventually_nhds.mpr hjs),
      (hq.tendsto (r,r)).eventually (eventually_eventually_nhds.mpr hs)] with p ej eg sj sp
    let q : Row d × Row d := ((p.1,0),(p.2,0))
    have ek : K (planar r p,0) = q := by simp [K,q,ej]
    have sk : ∀ᶠ z in 𝓝 ((planar r p,0) : Box d), ContDiffAt ℝ ∞ K z := by
      filter_upwards [continuous_fst.continuousAt.eventually sj] with z hz
      have s := hz.comp z (contDiffAt_fst (𝕜 := ℝ) (n := ∞))
      unfold K
      exact (s.fst.prodMk (contDiffAt_const.mul contDiffAt_snd.fst)).prodMk
        (s.snd.prodMk (contDiffAt_const.mul contDiffAt_snd.snd))
    refine ⟨?_,by rw [Function.comp_apply,ek]; exact eg.1.symm,?_⟩
    · have t : Tendsto K (𝓝 (planar r p,0)) (𝓝 q) := ek ▸ sk.self_of_nhds.continuousAt.tendsto
      filter_upwards [sk,t.eventually sp] with z h1 h2
      exact h2.comp z h1
    intro i
    have dp := (sp.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have du (u : N d) : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
    have em (u : N d) (t : ℝ) : u * (t • Pi.single i 1) = t • u i • Pi.single i 1 := by
      ext k
      by_cases e : k = i <;> simp [e]
      ring
    constructor
    · have D := dp.comp_hasDerivAt_of_eq 0 (((hasDerivAt_const (0:ℝ) p.1).prodMk
        (du (ε i • Pi.single i 1))).prodMk (hasDerivAt_const (0:ℝ) ((p.2,0) : Row d))) (by simp)
      rw [(eg.2 i).1, ← map_smul]
      simpa only [Function.comp_def,K,ej,em,mul_zero,Prod.smul_mk,smul_zero,P] using! D
    · have D := dp.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℝ) ((p.1,0) : Row d)).prodMk
        ((hasDerivAt_const (0:ℝ) p.2).prodMk (du (δ i • Pi.single i 1)))) (by simp)
      rw [(eg.2 i).2, ← map_smul]
      simpa only [Function.comp_def,K,ej,em,mul_zero,Prod.smul_mk,smul_zero,P] using! D
  · intro F hF
    refine ⟨X,Y,hx,hy,ha,ε,δ,he,hd,?_⟩
    have t := (tp.comp (continuous_fst.tendsto ((r,r),(0:N d × N d)))).prodMk_nhds
      (continuous_snd.tendsto ((r,r),(0:N d × N d)))
    filter_upwards [t.eventually hF,(continuous_fst.tendsto ((r,r),(0:N d × N d))).eventually hji]
      with z hz e
    exact hz.trans (by simp only [Function.comp_apply,K,e,P,productMap])

/-- The derivative range contains the tangent plane. Its image in the normal quotient contains a basis. -/
theorem fullRank {p : Plane} (hj : ∀ᶠ x in 𝓝 p, JetsAt ψ A B Φ x)
    (hi : Function.Injective (fderiv ℝ ψ p))
    (hn : LinearIndependent ℝ (normalMap ψ p ∘ Sum.elim (A p) (B p))) :
    Function.Bijective (fderiv ℝ Φ (p,0)) := by
  let D := (fderiv ℝ Φ (p,0)).toLinearMap
  let R := LinearMap.range D
  let J : Plane →L[ℝ] Box d := (ContinuousLinearMap.id ℝ Plane).prod 0
  have he : ψ =ᶠ[𝓝 p] Φ ∘ J := hj.mono fun _ h => h.2.1.symm
  have df := hj.self_of_nhds.1.self_of_nhds.differentiableAt (by simp)
  have de := (df.hasFDerivAt.comp p J.hasFDerivAt).congr_of_eventuallyEq he
  let K := LinearMap.range (fderiv ℝ ψ p).toLinearMap
  have hk : K ≤ R := by
    rintro _ ⟨v,rfl⟩
    exact ⟨J v,by simp only [de.fderiv]; rfl⟩
  let C := Sum.elim (A p) (B p)
  have hC : ∀ i, C i ∈ R := by
    rintro (i|i)
    · exact ⟨_,(vertical hj.self_of_nhds i).1⟩
    · exact ⟨_,(vertical hj.self_of_nhds i).2⟩
  have span : Submodule.span ℝ (range (normalMap ψ p ∘ C)) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_span_eq_card hn,finrank_top]
    have h := Submodule.finrank_quotient_add_finrank K
    rw [show finrank ℝ K = finrank ℝ Plane from LinearMap.finrank_range_of_inj hi] at h
    have hs : finrank ℝ Plane = 2 := by simp [Plane]
    have ht : finrank ℝ (W d) = (d+1)+(d+1) := by simp [W,World,ModelData.Euclidean]
    rw [hs,ht] at h
    simp only [Fintype.card_sum,Fintype.card_fin]
    change _ = finrank ℝ (W d ⧸ K)
    omega
  have hr : Function.Surjective D := by
    intro y
    have h : normalMap ψ p y ∈ R.map (normalMap ψ p) := by
      have le : Submodule.span ℝ (range (normalMap ψ p ∘ C)) ≤ R.map (normalMap ψ p) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact ⟨_,hC i,rfl⟩
      rw [span] at le
      exact le trivial
    obtain ⟨x,hx,he⟩ := h
    have hxy : y - x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp (by
      change normalMap ψ p (y - x) = 0
      rw [map_sub,he,sub_self])
    exact show y ∈ R by simpa using R.add_mem (hk hxy) hx
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D) (by simp [Box,N,Plane,W,World,ModelData.Euclidean]; omega)).mpr hr,hr⟩

theorem uniform {V : Set (Box d)} (ho : IsOpen U) (hl : lens ⊆ U)
    (hv : V ∈ 𝓝ˢ (lens ×ˢ ({0} : Set (N d × N d))))
    (hk : IsCompact lens) :
    ∃ D : Set Plane, ∃ ρ : ℝ, IsOpen D ∧ lens ⊆ D ∧ D ⊆ U ∧ 0 < ρ ∧
      D ×ˢ Metric.ball (0 : N d × N d) ρ ⊆ V := by
  rw [hk.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton,mem_prod_iff] at hv
  obtain ⟨X,hx,Y,hy,h⟩ := hv
  obtain ⟨ρ,hr,hb⟩ := Metric.mem_nhds_iff.mp hy
  exact ⟨interior X ∩ U,ρ,isOpen_interior.inter ho,
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr hx) hl,inter_subset_right,hr,
    fun _ hz => h ⟨interior_subset hz.1.1,hb hz.2⟩⟩

/-- Local injectivity and compactness give one injective neighborhood. Restrict it to a product before constructing the smooth inverse on the image. -/
theorem neighborhood (ho : IsOpen U) (hl : lens ⊆ U)
    (hi : IsEmbedding (U.domRestrict ψ)) (hd : ∀ p ∈ U, Function.Injective (fderiv ℝ ψ p))
    (hn : ∀ p ∈ U, LinearIndependent ℝ (normalMap ψ p ∘ Sum.elim (A p) (B p)))
    (hj : ∀ p ∈ U, JetsAt ψ A B Φ p) :
    ∃ (D : Set Plane) (ρ : ℝ) (J : W d → Box d),
      IsOpen D ∧ lens ⊆ D ∧ D ⊆ U ∧ 0 < ρ ∧
      let V := D ×ˢ Metric.ball (0 : N d × N d) ρ
      ContDiffOn ℝ ∞ Φ V ∧ IsOpen (Φ '' V) ∧ LeftInvOn J Φ V ∧ ContDiffOn ℝ ∞ J (Φ '' V) := by
  let K := lens ×ˢ ({0} : Set (N d × N d))
  have hk : IsCompact K := compactLens.prod isCompact_singleton
  have hreg : ∀ z ∈ K, ContDiffAt ℝ ∞ Φ z ∧ Function.Bijective (fderiv ℝ Φ z) := by
    rintro ⟨p,n⟩ ⟨hp,hn'⟩
    obtain rfl : n = 0 := hn'
    have hu := hl hp
    exact ⟨(hj p hu).1.self_of_nhds, fullRank ((ho.eventually_mem hu).mono hj) (hd p hu) (hn p hu)⟩
  have inj : InjOn Φ K := by
    rintro ⟨p,n⟩ ⟨hp,hp'⟩ ⟨q,m⟩ ⟨hq,hq'⟩ e
    obtain rfl : n = 0 := hp'
    obtain rfl : m = 0 := hq'
    have H : (⟨p,hl hp⟩ : U) = ⟨q,hl hq⟩ := hi.injective
      ((hj p (hl hp)).2.1.symm.trans (e.trans (hj q (hl hq)).2.1))
    exact congrArg (fun x : U => (x.val,(0:N d × N d))) H
  obtain ⟨Z,hz,iz⟩ := injective_near hk inj (fun z h => (hreg z h).1.continuousAt)
    (fun z h => locally_inj (hreg z h).1 (hreg z h).2.1)
  have hs : {z | ContDiffAt ℝ ∞ Φ z ∧ Function.Bijective (fderiv ℝ Φ z)} ∈ 𝓝ˢ K := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨p,n⟩ ⟨hp,hp'⟩
    obtain rfl : n = 0 := hp'
    have h := hreg (p,0) ⟨hp,rfl⟩
    exact (hj p (hl hp)).1.and (invertibleNear h.1 h.2)
  obtain ⟨D,ρ,hD,hL,hU,hρ,hV⟩ := uniform ho hl (inter_mem hz hs) compactLens
  let V := D ×ˢ Metric.ball (0 : N d × N d) ρ
  have vo : IsOpen V := hD.prod Metric.isOpen_ball
  have le : LeftInvOn (Function.invFunOn Φ Z) Φ V :=
    fun _ h => iz.leftInvOn_invFunOn (hV h).1
  refine ⟨D,ρ,_,hD,hL,hU,hρ,fun z h => (hV h).2.1.contDiffWithinAt,?_,le,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,h,rfl⟩
    rw [← (inverseGerm (hV h).2.1 (hV h).2.2).1]
    exact image_mem_map (vo.mem_nhds h)
  · rintro _ ⟨z,h,rfl⟩
    exact ((inverseGerm (hV h).2.1 (hV h).2.2).2 _
      ((vo.eventually_mem h).mono fun _ hy => le hy)).contDiffWithinAt

variable {V : Set (Box d)} {J : W d → Box d} {P : Row d → Box d} {π : Box d → Row d}

def Good (H : M → Box d) (π : Box d → Row d) (x : M) : Prop :=
  map (π ∘ H) (𝓝 x) = 𝓝 (π (H x)) ∧
  ∀ G : Row d → Box d, (∀ᶠ y in 𝓝 x, G (π (H y)) = H y) → ContDiffAt ℝ ∞ G (π (H x))

/-- Use the tangent inclusion to show that projection in sheet coordinates has surjective derivative. The same lifts of tangent vectors identify the derivative of every local graph. -/
theorem projection {H : M → Box d} {z : Row d}
    (X : OpenPartialHomeomorph (Row d) M) (hx : z ∈ X.source)
    (hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (H ∘ X) w)
    (hp : ContDiff ℝ ∞ P) (hπ : ContDiff ℝ ∞ π) (hid : Function.LeftInverse π P)
    (he : H (X z) = P z)
    (hr : LinearMap.range (fderiv ℝ P z).toLinearMap ≤
      LinearMap.range (fderiv ℝ (H ∘ X) z).toLinearMap) :
    (∃ W ∈ 𝓝 (X z), InjOn (π ∘ H) W) ∧ (∀ᶠ x in 𝓝 (X z), Good H π x) ∧
      ∀ G : Row d → Box d, ContDiffAt ℝ ∞ G z → (∀ᶠ y in 𝓝 (X z), G (π (H y)) = H y) →
        fderiv ℝ G z = fderiv ℝ P z := by
  let Q := π ∘ H ∘ X
  have e : Q z = z := (congrArg π he).trans (hid z)
  have sq : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ Q w := hs.mono fun w hw => hπ.contDiffAt.comp w hw
  have eq : ∀ v, ∃ w, fderiv ℝ (H ∘ X) z w = fderiv ℝ P z v ∧ fderiv ℝ Q z w = v := by
    intro v
    obtain ⟨w,hw⟩ := hr (show fderiv ℝ P z v ∈ LinearMap.range (fderiv ℝ P z).toLinearMap from ⟨v,rfl⟩)
    change fderiv ℝ (H ∘ X) z w = _ at hw
    refine ⟨w,hw,?_⟩
    have dp := hπ.differentiable (by simp)
    have di := fderiv_comp z (dp (P z)) (hp.differentiable (by simp) z)
    rw [hid.comp_eq_id,fderiv_id] at di
    unfold Q
    rw [fderiv_comp z (dp _) (hs.self_of_nhds.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hw,Function.comp_apply,he,← ContinuousLinearMap.comp_apply,← di]
    rfl
  have sur : Function.Surjective (fderiv ℝ Q z) := fun v =>
    let ⟨w,_,h⟩ := eq v
    ⟨w,h⟩
  have bij : Function.Bijective (fderiv ℝ Q z) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Q z).toLinearMap) rfl).mpr sur,sur⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨W,hw,hi⟩ := locally_inj sq.self_of_nhds bij.1
    refine ⟨X '' W,?_,?_⟩
    · rw [← X.map_nhds_eq hx]
      exact image_mem_map hw
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    exact congrArg X (hi hu hv h)
  · rw [← X.map_nhds_eq hx,eventually_map]
    filter_upwards [hs,sq,invertibleNear sq.self_of_nhds bij,X.open_source.eventually_mem hx]
      with w h s b m
    obtain ⟨mapQ,invQ⟩ := inverseGerm s b
    constructor
    · rw [← X.map_nhds_eq m,map_map]
      exact mapQ
    intro G hg
    rw [← X.map_nhds_eq m,eventually_map] at hg
    obtain ⟨W,hw,hi⟩ := locally_inj s b.1
    let L := Function.invFunOn Q W
    have le : ∀ᶠ y in 𝓝 w, L (Q y) = y :=
      (show ∀ᶠ y in 𝓝 w, y ∈ W from hw).mono fun _ hy => hi.leftInvOn_invFunOn hy
    have il := invQ L le
    have sm : ContDiffAt ℝ ∞ ((H ∘ X) ∘ L) (Q w) :=
      (show ContDiffAt ℝ ∞ (H ∘ X) (L (Q w)) by rw [le.self_of_nhds]; exact h).comp _ il
    apply sm.congr_of_eventuallyEq
    rw [← mapQ]
    exact (hg.and le).mono fun y hy => by
      change G (Q y) = H (X (L (Q y)))
      rw [hy.2]
      exact hy.1
  · intro G hG h
    rw [← X.map_nhds_eq hx,eventually_map] at h
    have eg : G ∘ Q =ᶠ[𝓝 z] H ∘ X := h
    have dg := fderiv_comp z (show DifferentiableAt ℝ G (Q z) by
      rw [e]; exact hG.differentiableAt (by simp)) (sq.self_of_nhds.differentiableAt (by simp))
    rw [eg.fderiv_eq,e] at dg
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,hw,hq⟩ := eq v
    rw [← hw,dg,ContinuousLinearMap.comp_apply,hq]

theorem tangent {t : ℝ} {F : Row d → W d} {C : Columns d}
    (hp : ContDiff ℝ ∞ P) (hf : ContDiffAt ℝ ∞ F (t,0))
    (he : ∀ᶠ s in 𝓝 t, P (s,0) = J (F (s,0)))
    (hi : ContDiffAt ℝ ∞ J (F (t,0)))
    (hl : ∀ᶠ z in 𝓝 ((t,0) : Row d), J (Φ (P z)) = P z)
    (hz : Φ (P (t,0)) = F (t,0))
    (hc : ∀ i, C i ∈ LinearMap.range (fderiv ℝ F (t,0)).toLinearMap)
    (hv : ∀ i, HasDerivAt (fun u : ℝ => Φ (P (t,u • Pi.single i 1))) (C i) 0) :
    LinearMap.range (fderiv ℝ P (t,0)).toLinearMap ≤
      LinearMap.range (fderiv ℝ (J ∘ F) (t,0)).toLinearMap := by
  let R := LinearMap.range (fderiv ℝ (J ∘ F) (t,0)).toLinearMap
  let D := fderiv ℝ P (t,0)
  have dp := (hp.differentiable (by simp) (t,0)).hasFDerivAt
  have base : D (1,0) ∈ R := by
    have dl := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : N d))
    have a := dp.comp_hasDerivAt t dl
    have b := (((hi.comp _ hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dl)
    exact ⟨(1,0), b.unique (a.congr_of_eventuallyEq (he.mono fun _ h => h.symm))⟩
  have edge (i : Fin d) : D (0,Pi.single i 1) ∈ R := by
    obtain ⟨v,hv'⟩ := hc i
    have du : HasDerivAt (fun u : ℝ => u • (Pi.single i 1 : N d)) (Pi.single i 1) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : N d)
    have dl := (hasDerivAt_const (0:ℝ) t).prodMk du
    have a := dp.comp_hasDerivAt_of_eq 0 dl (by simp)
    have b := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hv i)
      (by simp [hz])
    refine ⟨v,?_⟩
    change fderiv ℝ (J ∘ F) (t,0) v = _
    rw [fderiv_comp _ (hi.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,show fderiv ℝ F (t,0) v = C i from hv']
    have ht : Tendsto (fun u : ℝ => (t,u • (Pi.single i 1 : N d))) (𝓝 0) (𝓝 (t,0)) := by
      simpa using dl.continuousAt.tendsto
    exact b.unique (a.congr_of_eventuallyEq (ht.eventually hl))
  rintro _ ⟨⟨x,u⟩,rfl⟩
  change D (x,u) ∈ R
  have e : (x,u) = x • ((1,0) : Row d) + ∑ i, u i • ((0,Pi.single i 1) : Row d) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [e,map_add,map_smul,map_sum]
  exact R.add_mem (R.smul_mem x base) (R.sum_mem fun i _ => by rw [map_smul]; exact R.smul_mem _ (edge i))

def LocalGraph (H : M → Box d) (a : ℝ → M) (P : Row d → Box d)
    (π : Box d → Row d) (t : ℝ) : Prop :=
  H (a t) = P (t,0) ∧ (∃ W ∈ 𝓝 (a t), InjOn (π ∘ H) W) ∧
  (∀ᶠ x in 𝓝 (a t), Good H π x) ∧
  ∀ G : Row d → Box d, ContDiffAt ℝ ∞ G (t,0) →
    (∀ᶠ y in 𝓝 (a t), G (π (H y)) = H y) → fderiv ℝ G (t,0) = fderiv ℝ P (t,0)

/-- Shrink around the compact source arc until projection is injective. Its inverse then defines one graph, whose image is the entire selected sheet. -/
theorem graphOfLocal {b : ℝ → M} (cb : Continuous b) (cf : Continuous f)
    (hp : ContDiff ℝ ∞ P) (hπ : ContDiff ℝ ∞ π) (hid : Function.LeftInverse π P)
    (vo : IsOpen V) (im : IsOpen (Φ '' V)) (li : LeftInvOn J Φ V)
    (sj : ContDiffOn ℝ ∞ J (Φ '' V))
    (ha : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), f (b t) ∈ Φ '' V ∧ LocalGraph (J ∘ f) b P π t)
    (he : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ O ∈ 𝓝 (b r), ∀ᶠ z in 𝓝 (r,0), Φ (P z) ∈ f '' O) :
    graph f b Φ V P π := by
  let H := J ∘ f
  let Q := π ∘ H
  let K := b '' Icc 0 1
  have h : ∀ t ∈ Icc (0:ℝ) 1, f (b t) ∈ Φ '' V ∧ LocalGraph H b P π t :=
    fun _ ht => subset_of_mem_nhdsSet ha ht
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Q (b t) = (t,0) :=
    (congrArg π (h t ht).2.1).trans (hid _)
  have iq : InjOn Q K := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ a
    exact congrArg b (congrArg Prod.fst ((e s hs).symm.trans (a.trans (e t ht))))
  have cq : ∀ x ∈ K, ContinuousAt Q x := by
    rintro _ ⟨s,hs,rfl⟩
    exact hπ.continuous.continuousAt.comp
      ((sj.contDiffAt (im.mem_nhds (h s hs).1)).continuousAt.comp cf.continuousAt)
  obtain ⟨W,hw,hi⟩ := injective_near (isCompact_Icc.image cb) iq cq (by
    rintro _ ⟨s,hs,rfl⟩
    exact (h s hs).2.2.1)
  let O := interior W ∩ (f ⁻¹' (Φ '' V)) ∩ interior {x | Good H π x}
  have ho : IsOpen O := (isOpen_interior.inter (im.preimage cf)).inter isOpen_interior
  have mo : MapsTo b (Icc 0 1) O := fun t ht =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.mpr hw ⟨t,ht,rfl⟩,(h t ht).1⟩,
      mem_interior_iff_mem_nhds.mpr (h t ht).2.2.2.1⟩
  have io : InjOn Q O := hi.mono fun _ hx => interior_subset hx.1.1
  have good : ∀ x ∈ O, Good H π x := fun _ hx => (interior_subset (s := {x | Good H π x})) hx.2
  let R := Q '' O
  have ro : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [show Q x = π (H x) from rfl,← (good x hx).1]
    exact image_mem_map (ho.mem_nhds hx)
  let : Nonempty M := ⟨b 0⟩
  let G := H ∘ Function.invFunOn Q O
  have eg (x : M) (hx : x ∈ O) : G (Q x) = H x := congrArg H (io.leftInvOn_invFunOn hx)
  have ev (x : M) (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, G (π (H y)) = H y :=
    (ho.eventually_mem hx).mono eg
  have sg (x : M) (hx : x ∈ O) : ContDiffAt ℝ ∞ G (Q x) := (good x hx).2 G (ev x hx)
  have mv (x : M) (hx : x ∈ O) : H x ∈ V ∧ Φ (H x) = f x := by
    obtain ⟨z,hz,ez⟩ := show f x ∈ Φ '' V from hx.1.2
    simp only [H,Function.comp_apply,← ez,li hz,hz,and_self]
  refine ⟨O,R,G,ho,mo,ro,?_,?_,?_,?_,fun x hx y hy eq => io hx hy (congrArg (π ∘ J) eq),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (sg x hx).contDiffWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    rw [eg x hx]; exact (mv x hx).1
  · rintro _ ⟨x,hx,rfl⟩
    rw [eg x hx]; rfl
  · rw [show R = Q '' O from rfl,image_image,image_image]
    exact image_congr fun x hx => by rw [eg x hx]; exact (mv x hx).2
  · have hO : b ⁻¹' O ∈ 𝓝ˢ (Icc (0:ℝ) 1) := (ho.preimage cb).mem_nhdsSet.mpr mo
    filter_upwards [ha,hO] with t ht hm
    have eq : Q (b t) = (t,0) := (congrArg π ht.2.1).trans (hid _)
    refine ⟨⟨_,hm,eq⟩,(congrArg G eq.symm).trans ((eg _ hm).trans ht.2.1),ht.2.2.2.2 G ?_ (ev _ hm)⟩
    rw [← eq]; exact sg _ hm
  · intro r hr
    have m := mo (show r ∈ Icc (0:ℝ) 1 by rcases hr with rfl|rfl <;> simp)
    have vp : P (r,0) ∈ V := (h r (by rcases hr with rfl|rfl <;> simp)).2.1 ▸ (mv _ m).1
    filter_upwards [he r hr O (ho.mem_nhds m),hp.continuous.continuousAt.eventually
      (vo.eventually_mem vp)] with z hz hv
    obtain ⟨x,hx,ex⟩ := hz
    have eh : H x = P z := (congrArg J ex).trans (li hv)
    have eq : Q x = z := (congrArg π eh).trans (hid _)
    exact (congrArg G eq.symm).trans ((eg x hx).trans eh)

theorem sheetGraph (hS : IsClosedManifold S) (hd : 2 ≤ d) (hl : HasStandardEuclideanChart L)
    (ht : HasStandardEuclideanChart T) (hf : IsSmoothImmersion S T f)
    (hg : IsSmoothImmersion L S g.val)
    (hp : ContDiff ℝ ∞ P) (hπ : ContDiff ℝ ∞ π) (hid : Function.LeftInverse π P)
    (vo : IsOpen V) (im : IsOpen (Φ '' V)) (li : LeftInvOn J Φ V)
    (sj : ContDiffOn ℝ ∞ J (Φ '' V))
    (ha : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), P (t,0) ∈ V ∧ Φ (P (t,0)) = f (arc g t) ∧
      ∃ (K : Submodule ℝ (W d)) (C : Columns d), sheetRange S T f (arc g t) K ∧
      (∀ i, C i ∈ K) ∧ ∀ i, HasDerivAt (fun u : ℝ => Φ (P (t,u • Pi.single i 1))) (C i) 0)
    (he : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ O ∈ 𝓝 (arc g r), ∀ᶠ z in 𝓝 (r,0), Φ (P z) ∈ f '' O) :
    graph f (arc g) Φ V P π := by
  apply graphOfLocal (arc_continuous g) (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1)
    hp hπ hid vo im li sj _ he
  have ax : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), J (f (arc g t)) = P (t,0) := by
    filter_upwards [ha] with t h
    rw [← h.2.1,li h.1]
  have ax' : ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ∀ᶠ s in 𝓝 t, J (f (arc g s)) = P (s,0) :=
    mem_nhdsSet_iff_forall.mpr fun _ ht =>
      eventually_eventually_nhds.mpr (mem_nhdsSet_iff_forall.mp ax _ ht)
  filter_upwards [ha,ax,ax'] with t a e b
  obtain ⟨mv,eq,K,C,hk,hc,hv⟩ := a
  have mi : f (arc g t) ∈ Φ '' V := ⟨_,mv,eq⟩
  refine ⟨mi,e,?_⟩
  obtain ⟨X,hx,ex,sx,_,kx⟩ := sheet_chart (by omega) hS.2 hl ht hf hg t
  have ex0 := ex.self_of_nhds
  have si : ContDiffAt ℝ ∞ J ((f ∘ X) (t,0)) := by
    rw [Function.comp_apply,ex0]
    exact sj.contDiffAt (im.mem_nhds mi)
  have st : ∀ᶠ w in 𝓝 ((t,0) : Row d), ContDiffAt ℝ ∞ ((J ∘ f) ∘ X) w := by
    have m : (f ∘ X) (t,0) ∈ Φ '' V := by rw [Function.comp_apply,ex0]; exact mi
    filter_upwards [sx,sx.self_of_nhds.continuousAt.eventually (im.eventually_mem m)] with w sw mw
    exact (sj.contDiffAt (im.mem_nhds mw)).comp w sw
  have hr := tangent (F := f ∘ X) (J := J) hp sx.self_of_nhds
    (show ∀ᶠ s in 𝓝 t, P (s,0) = J ((f ∘ X) (s,0)) from
      (ex.and b).mono fun s h => by rw [Function.comp_apply,h.1,h.2])
    si ((hp.continuous.continuousAt.eventually (vo.eventually_mem mv)).mono fun _ h => li h)
    (by rw [eq,Function.comp_apply,ex0]) (C := C)
    (by rw [← DFrameBoundary.sheet_unique hf.1 hk kx]; exact hc) hv
  have H := projection (H := J ∘ f) X hx st hp hπ hid (by rw [ex0]; exact e) hr
  rw [ex0] at H
  exact H

/-- On either coordinate axis of the signed product chart the other sheet contributes just the common value. -/
theorem exactEnds {b c : ℝ → M} {r : ℝ} (hr : r = 0 ∨ r = 1)
    (he : f (b r) = f (c r)) (hs : signedCorner f b c Φ r) :
    (∀ O ∈ 𝓝 (b r), ∀ᶠ z in 𝓝 (r,0), Φ (first z) ∈ f '' O) ∧
    (∀ O ∈ 𝓝 (c r), ∀ᶠ z in 𝓝 (r,0), Φ (second z) ∈ f '' O) := by
  obtain ⟨X,Y,hx,hy,ha,ε,δ,_,_,hc⟩ := hs
  obtain ⟨ex,ey⟩ := ha.self_of_nhds
  constructor
  · intro O ho
    have t : Tendsto (fun z : Row d => (((z.1,r),z.2,0) : Box d))
        (𝓝 (r,0)) (𝓝 ((r,r),0)) := by
      exact ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_snd.prodMk continuous_const)).tendsto _
    have a : Tendsto (fun z : Row d => X (z.1,ε * z.2)) (𝓝 (r,0)) (𝓝 (b r)) := by
      rw [← ex]
      have s : Tendsto (fun z : Row d => (z.1,ε * z.2)) (𝓝 (r,0)) (𝓝 (r,0)) := by
        simpa using (show Continuous (fun z : Row d => (z.1,ε * z.2)) by fun_prop).tendsto (r,0)
      exact (X.continuousAt hx).tendsto.comp s
    filter_upwards [t.eventually hc,a.eventually ho] with z h m
    refine ⟨_,m,?_⟩
    simpa [first,planar,← end_eq r hr,ey,← he] using h.symm
  · intro O ho
    have t : Tendsto (fun z : Row d => (((r,z.1),0,z.2) : Box d))
        (𝓝 (r,0)) (𝓝 ((r,r),0)) := by
      exact ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).tendsto _
    have a : Tendsto (fun z : Row d => Y (z.1,δ * z.2)) (𝓝 (r,0)) (𝓝 (c r)) := by
      rw [← ey]
      have s : Tendsto (fun z : Row d => (z.1,δ * z.2)) (𝓝 (r,0)) (𝓝 (r,0)) := by
        simpa using (show Continuous (fun z : Row d => (z.1,δ * z.2)) by fun_prop).tendsto (r,0)
      exact (Y.continuousAt hy).tendsto.comp s
    filter_upwards [t.eventually hc,a.eventually ho] with z h m
    refine ⟨_,m,?_⟩
    simpa [second,planar,ex,add_sub_cancel_left] using h.symm

/-- Product coordinates on a uniform thickening of the lens, with both sheet graphs and their exact corner germs. -/
theorem chart : chartType := by
  intro d a M _ S L T hS hd hl ht f hf g h hg hh U ψ A B col lensU sa sb hn ag ah corners
  obtain ⟨ho,_,ss,emb,inj,ca,cb,_⟩ := col
  obtain ⟨X,hx,ex⟩ := localCorner (.inl rfl) (corners 0 (.inl rfl))
    (planar_bij (.inl rfl)) (planar_inverse (.inl rfl))
  obtain ⟨Y,hy,ey⟩ := localCorner (.inr rfl) (corners 1 (.inr rfl))
    (planar_bij (.inr rfl)) (planar_inverse (.inr rfl))
  have ne : alpha 0 ≠ alpha 1 := by simp [alpha]
  obtain ⟨F,hF,eF,_⟩ := patch ne (fun p hp => thickJets ho ss sa sb hp) hx
  obtain ⟨Φ,hΦ,eY,eX⟩ := patch ne.symm hF hy
  have sc : ∀ r : ℝ, r = 0 ∨ r = 1 → signedCorner f (arc g) (arc h) Φ r := by
    rintro _ (rfl|rfl)
    · exact ex Φ (eX.trans eF)
    · exact ey Φ eY
  obtain ⟨D,ρ,J,od,ld,du,pos,sΦ,im,li,sj⟩ := neighborhood ho lensU emb inj hn hΦ
  let V := D ×ˢ Metric.ball (0 : N d × N d) ρ
  have vo : IsOpen V := od.prod Metric.isOpen_ball
  have ma : MapsTo alpha (Icc 0 1) D := fun t ht => ld (rimLens (.inl ⟨t,ht,rfl⟩))
  have mb : MapsTo beta (Icc 0 1) D := fun t ht => ld (rimLens (.inr ⟨t,ht,rfl⟩))
  have ends (r : ℝ) (hr : r = 0 ∨ r = 1) : f (arc g r) = f (arc h r) := by
    have m : r ∈ Icc (0:ℝ) 1 := by rcases hr with rfl|rfl <;> simp
    rw [← (ca r (du (ma m))).1,← (cb r (du (mb m))).1,end_eq r hr]
  refine ⟨D,ρ,Φ,J,od,ld,du,pos,sΦ,im,li,sj,fun p hp =>
    ⟨(hΦ p (du hp)).2.1,vertical (hΦ p (du hp))⟩,sc,?_,?_⟩
  · apply sheetGraph hS hd hl ht hf hg (by unfold first alpha; fun_prop)
      (by unfold left; fun_prop) (fun _ => rfl) vo im li sj _
      (fun r hr => (exactEnds hr (ends r hr) (sc r hr)).1)
    have m := (od.preimage (show Continuous alpha by unfold alpha; fun_prop)).mem_nhdsSet.mpr
      (show Icc 0 1 ⊆ alpha ⁻¹' D from ma)
    filter_upwards [m,ag] with t mt atg
    obtain ⟨K,hk,hm,_⟩ := atg
    have j := hΦ _ (du mt)
    exact ⟨⟨mt,Metric.mem_ball_self pos⟩,j.2.1.trans (ca t (du mt)).1,
      K,A (alpha t),hk,hm,fun i => (j.2.2 i).1⟩
  · apply sheetGraph hS hd hl ht hf hh (by unfold second beta height; fun_prop)
      (by unfold right; fun_prop) (fun _ => rfl) vo im li sj _
      (fun r hr => (exactEnds hr (ends r hr) (sc r hr)).2)
    have m := (od.preimage (show Continuous beta by unfold beta height; fun_prop)).mem_nhdsSet.mpr
      (show Icc 0 1 ⊆ beta ⁻¹' D from mb)
    filter_upwards [m,ah] with t mt ath
    obtain ⟨K,hk,hm,_⟩ := ath
    have j := hΦ _ (du mt)
    exact ⟨⟨mt,Metric.mem_ball_self pos⟩,j.2.1.trans (cb t (du mt)).1,
      K,B (beta t),hk,hm,fun i => (j.2.2 i).2⟩

end JointTopology.DProductChart
