import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiskFill
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRelativeJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiskCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace JointTopology.DDiskFill
open SmoothManifolds PairData DiskCollar DiskFill Set Filter Topology Metric
open RegularLevelData RelativeJets JetAtlas ModelData
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem compactLens : IsCompact lens := by
  have hc : Continuous (fun p : Plane => height p.1) := by unfold height; fun_prop
  have hcl : IsClosed lens := (isClosed_le hc continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)
  apply (isCompact_Icc (a := ((0,-1) : Plane)) (b := (1,0))).of_isClosed_subset hcl
  rintro ⟨x,y⟩ ⟨h,k⟩
  change x * (x-1) ≤ y at h
  change y ≤ 0 at k
  exact ⟨⟨show 0 ≤ x by nlinarith [sq_nonneg x],show -1 ≤ y by nlinarith [sq_nonneg (x-1/2)]⟩,
    ⟨show x ≤ 1 by nlinarith [sq_nonneg (x-1)],k⟩⟩

theorem convexLens : Convex ℝ lens := by
  rintro ⟨x,y⟩ ⟨h,k⟩ ⟨z,w⟩ ⟨l,n⟩ a b ha hb e
  change x*(x-1) ≤ y at h
  change z*(z-1) ≤ w at l
  change y ≤ 0 at k
  change w ≤ 0 at n
  change (a*x+b*z)*(a*x+b*z-1) ≤ a*y+b*w ∧ a*y+b*w ≤ 0
  constructor
  · calc
      _ = a*(x*(x-1))+b*(z*(z-1))-a*b*(x-z)^2 := by
        rw [show b = 1-a by linarith]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left l hb,
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-z))]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha k,mul_nonpos_of_nonneg_of_nonpos hb n]

theorem rimLens : rim ⊆ lens := by
  rintro _ (⟨x,⟨h,k⟩,rfl⟩|⟨x,⟨h,k⟩,rfl⟩)
  · exact ⟨mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr k),le_rfl⟩
  · exact ⟨le_rfl,mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr k)⟩

theorem openCore : IsOpen core := (isOpen_lt (show Continuous (fun p : Plane => height p.1) by
    unfold height; fun_prop) continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

theorem interiorLens : interior lens = core := by
  have hsub : core ⊆ lens := fun _ hp => ⟨hp.1.le,hp.2.le⟩
  refine subset_antisymm ?_ (interior_maximal hsub openCore)
  rintro ⟨x,y⟩ h
  have hc : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have hy : y ∈ interior (Icc (height x) 0) :=
    mem_interior_iff_mem_nhds.mpr (hc.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp h))
  rw [interior_Icc] at hy
  exact hy

/-- Thicken the lens inside the union of the original collar and the open lens.
A second thickening gives room to keep a neighborhood of the exterior fixed. -/
theorem regions {U : Set Plane} (ho : IsOpen U) (hr : rim ⊆ U) :
    ∃ K C : Set Plane, IsCompact K ∧ Convex ℝ K ∧ lens ⊆ interior K ∧
      K \ core ⊆ interior C ∧ closure (interior C) = C ∧ IsCompact C ∧ C ⊆ U := by
  have hc := openCore
  have hs : lens ⊆ U ∪ core := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    change x*(x-1) ≤ y at h
    change y ≤ 0 at k
    have hx : x ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg (x-1)]⟩
    rcases h.eq_or_lt with rfl|h
    · exact Or.inl (hr (Or.inr ⟨x,hx,rfl⟩))
    rcases k.eq_or_lt with rfl|k
    · exact Or.inl (hr (Or.inl ⟨x,hx,rfl⟩))
    exact Or.inr ⟨h,k⟩
  obtain ⟨r,hr',hsub⟩ := compactLens.exists_cthickening_subset_open (ho.union hc) hs
  let K := cthickening r lens
  have hk : IsCompact K := compactLens.cthickening
  have hd := hk.diff hc
  obtain ⟨s,hp,hu⟩ := hd.exists_cthickening_subset_open ho
    (fun _ hx => (hsub hx.1).resolve_right hx.2)
  let V := thickening s (K \ core)
  have hv : V ⊆ interior (closure V) := interior_maximal subset_closure isOpen_thickening
  refine ⟨K,closure V,hk,convexLens.cthickening r,
    (self_subset_thickening hr' _).trans (thickening_subset_interior_cthickening _ _),
    (self_subset_thickening hp _).trans hv,?_,hd.cthickening.of_isClosed_subset
      isClosed_closure (closure_thickening_subset_cthickening s _),
    (closure_thickening_subset_cthickening s _).trans hu⟩
  exact subset_antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono hv)

theorem cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U C : Set Plane} (ho : IsOpen U) (hc : IsCompact C) (hu : C ⊆ U)
    {ψ : Plane → E} (hd : ContDiffOn ℝ ∞ ψ U) :
    ∃ F : Plane → E, ContDiff ℝ ∞ F ∧ EqOn F ψ C := by
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open ho hu
  obtain ⟨η,hη,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening hc.isClosed (self_subset_thickening hr C)
  refine ⟨fun p => η p • ψ p,contDiff_iff_contDiffAt.mpr ?_,fun p hp => by
    simp only [(h1 p).mp hp,one_smul]⟩
  intro p
  by_cases h : p ∈ U
  · exact hη.contDiffAt.smul (hd.contDiffAt (ho.mem_nhds h))
  have ht : tsupport η ⊆ U := by
    unfold tsupport
    rw [he]
    exact (closure_thickening_subset_cthickening _ _).trans hs
  apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht p) h)] with q hq
  simp [hq]

abbrev E2 := ModelData.Euclidean 2
abbrev R := RegularLevels.standardEuclideanManifold 2

variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {L : Axis} {T : Ambient m}
  {f : M → World m} {g h : SmoothMaps L S}

theorem toSmooth (ht : HasStandardEuclideanChart T) {F : E2 → World m}
    (hF : ContDiff ℝ ∞ F) : IsSmooth R T F := by
  obtain ⟨c,hc,hu,hi⟩ := RegularLevels.standardEuclideanManifold_standard 2
  obtain ⟨d,hd,hv,hj⟩ := ht
  intro x
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ R.smoothStructure.property.1
    T.smoothStructure.property.1 F x).mpr
  refine ⟨hF.continuous.continuousAt,c,hc,d,hd,by rw [hu]; trivial,by rw [hv]; trivial,
    univ,isOpen_univ,trivial,F,hF.contDiffOn,?_⟩
  exact Eventually.of_forall fun y => by simp only [hi,hj]

theorem fromSmooth (ht : HasStandardEuclideanChart T) (F : SmoothMaps R T) :
    ContDiff ℝ ∞ F.val := by
  obtain ⟨c,hc,hu,hi⟩ := RegularLevels.standardEuclideanManifold_standard 2
  obtain ⟨d,hd,hv,hj⟩ := ht
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨U,ho,hx,G,hG,he⟩ := (F.property x).2 _ hc _ hd (by rw [hu]; trivial)
    (by rw [hv]; trivial)
  simp only [hi,hj] at hx he
  exact (hG.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq he.symm

/-- In the two global identity charts the linear part of the jet is the
ordinary derivative. A nontrivial kernel would put the jet in rank zero or one. -/
theorem fullRank (hm : 3 ≤ m) (ht : HasStandardEuclideanChart T) (F : SmoothMaps R T)
    (x : E2) (avoid : ∀ k ≤ min 2 (m+m), 2 < (2-k)*(m+m-k) →
      jetExtension 1 F x ∉ RankJets.locus R T k) :
    Function.Injective (fderiv ℝ F.val x) := by
  obtain ⟨c,hc,hu,hi⟩ := RegularLevels.standardEuclideanManifold_standard 2
  obtain ⟨d,hd,hv,hj⟩ := id ht
  let e : Chart R := ⟨c,hc⟩
  let j : Chart T := ⟨d,hd⟩
  obtain ⟨p,hp⟩ := DJetAtlas.coordinates (intrinsicBoundary_euclidean R) e j
    (z := jetExtension 1 F x) ⟨show x ∈ c.source by rw [hu]; trivial,
      show F.val x ∈ d.source by rw [hv]; trivial⟩
  let b : GermRep R T x := ⟨F.val,F.property x⟩
  have he : ChartExtension c d b.val x F.val :=
    ⟨univ,isOpen_univ,trivial,(fromSmooth ht F).contDiffOn,
      Eventually.of_forall fun y => by simp only [hi,hj,b]⟩
  have ep : RankJets.linearPart p = fderiv ℝ F.val x := by
    rw [RankJets.part_eq (c := e) (d := j) hp (intrinsicBoundary_euclidean R) b rfl he]
    exact congrArg (fderiv ℝ F.val) (hi x)
  let A := (fderiv ℝ F.val x).toLinearMap
  change Function.Injective A
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hdim := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ E2 = 2 by simp [E2,ModelData.Euclidean]] at hdim
  by_contra hn
  have hk : RankJets.rank p ≤ 1 := by
    unfold RankJets.rank
    rw [ep]
    change Module.finrank ℝ (LinearMap.range A) ≤ 1
    omega
  apply avoid (RankJets.rank p) (by omega) _ ⟨e,j,p,hp,rfl⟩
  exact lt_of_lt_of_le (by decide : 2 < 1*5) (Nat.mul_le_mul (by omega) (by omega))

/-- Use a linear change of coordinates to run the relative tests on the entire plane. -/
theorem perturb (hs : IsBoundaryless S) (hm : 3 ≤ m) (ht : HasStandardEuclideanChart T)
    (hf : IsSmooth S T f) {C : Set Plane} (hc : IsClosed C)
    {F : Plane → World m} (hd : ContDiff ℝ ∞ F) :
    ∃ φ : Plane → World m, ContDiff ℝ ∞ φ ∧ EqOn φ F C ∧
      (∀ p ∉ C, Function.Injective (fderiv ℝ φ p)) ∧
      (∀ p q, p ≠ q → (p ∉ C ∨ q ∉ C) → φ p ≠ φ q) ∧
      ∀ p ∉ C, ∀ x, φ p ≠ f x := by
  let e : Plane ≃L[ℝ] E2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Plane,E2,ModelData.Euclidean,Module.finrank_prod])
  let A := e.symm ⁻¹' C
  let G : SmoothMaps R T := ⟨F ∘ e.symm,toSmooth ht (hd.comp e.symm.contDiff)⟩
  let H : SmoothMaps S T := ⟨f,hf⟩
  let := smoothTopology R T
  let b : Fixed R T A G.val := ⟨G,fun _ _ => rfl⟩
  obtain ⟨u,hu,_⟩ := (DRelativeJets.avoidance (intrinsicBoundary_euclidean R)
    (intrinsicBoundary_euclidean T) hs A (hc.preimage e.symm.continuous)
    G.val ∅ countable_empty H).2.inter_nhds_nonempty (univ_mem (f := 𝓝 b))
  change Good A ∅ H u.val at hu
  have ha (p : Plane) : e p ∈ A ↔ p ∈ C := by simp [A]
  have hd' := fromSmooth ht u.val
  refine ⟨u.val.val ∘ e,hd'.comp e.contDiff,?_,?_,?_,?_⟩
  · intro p hp
    exact (u.property ((ha p).mpr hp)).trans (congrArg F (e.symm_apply_apply p))
  · intro p hp
    rw [fderiv_comp p (hd'.differentiable (by simp) _) (e.differentiableAt),
      e.fderiv]
    exact (fullRank hm ht u.val (e p) (fun k hk hk' =>
      hu.1 k hk hk' _ (mt (ha p).mp hp))).comp e.injective
  · exact fun p q ne hn => hu.2.2.1 (by omega) _ _ (mt (fun he => e.injective he) ne)
      (hn.imp (mt (ha p).mp) (mt (ha q).mp))
  · exact fun p hp => hu.2.2.2 (by omega) _ (mt (ha p).mp hp)

theorem fill : fillType := by
  intro m a M _ S L T hs hm ht f hf g h U ψ hψ
  obtain ⟨ho,hr,hd,he,hi,ha,hb,hinc,h0,h1⟩ := hψ
  obtain ⟨K,C,hk,hv,hl,hw,hreg,hc,hu⟩ := regions ho hr
  obtain ⟨F,hF,eF⟩ := cutoff ho hc hu hd
  obtain ⟨φ,hφ,hfix,him,hpair,hmiss⟩ := perturb hs hm ht hf hc.isClosed hF
  have eq := hfix.trans eF
  have germ {p : Plane} (hp : p ∈ interior C) : φ =ᶠ[𝓝 p] ψ :=
    eq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hp)
  have de : EqOn (fderiv ℝ φ) (fderiv ℝ ψ) C := by
    have d : EqOn (fderiv ℝ φ) (fderiv ℝ ψ) (interior C) :=
      fun _ hp => (germ hp).fderiv_eq
    exact d.of_subset_closure
      (fun _ _ => (hφ.contDiffAt.continuousAt_fderiv (by simp)).continuousWithinAt)
      (fun _ hp => ((hd.contDiffAt (ho.mem_nhds (hu hp))).continuousAt_fderiv
        (by simp)).continuousWithinAt) interior_subset hreg.ge
  have inj : InjOn φ K := by
    intro p _ q _ ep
    by_contra ne
    by_cases hn : p ∉ C ∨ q ∉ C
    · exact hpair p q ne hn ep
    push Not at hn
    exact ne ((injOn_iff_injective.mpr he.injective) (hu hn.1) (hu hn.2)
      ((eq hn.1).symm.trans (ep.trans (eq hn.2))))
  let := isCompact_iff_compactSpace.mp hk
  have emb := (continuousOn_iff_continuous_domRestrict.mp
    (hφ.continuous.continuousOn (s := K))).isClosedEmbedding (injOn_iff_injective.mp inj)
  have inc (p : Plane) (x : M) (e : φ p = f x) :
      (p = alpha p.1 ∧ x = arc g p.1) ∨ (p = beta p.1 ∧ x = arc h p.1) := by
    by_cases hp : p ∈ C
    · exact hinc p (hu hp) x ((eq hp).symm.trans e)
    exact (hmiss p hp x e).elim
  have ac (t : ℝ) (hp : alpha t ∈ interior K) : alpha t ∈ interior C :=
    hw ⟨interior_subset hp,fun h => lt_irrefl (0 : ℝ) h.2⟩
  have bc (t : ℝ) (hp : beta t ∈ interior K) : beta t ∈ interior C :=
    hw ⟨interior_subset hp,fun h => lt_irrefl (height t) h.1⟩
  have rr := rimLens.trans hl
  refine ⟨K,C,φ,hk,hv,hl,hw,hreg,hu,eq,
    ⟨isOpen_interior,rr,hφ.contDiffOn,emb.isEmbedding.comp (IsEmbedding.inclusion interior_subset),
      ?_,?_,?_,fun p _ => inc p,?_,?_⟩,?_⟩
  · intro p _
    by_cases hp : p ∈ C
    · rw [de hp]
      exact hi _ (hu hp)
    exact him p hp
  · intro t hp
    have h := interior_subset (ac t hp)
    unfold clean
    rw [eq h,de h]
    exact ha t (hu h)
  · intro t hp
    have h := interior_subset (bc t hp)
    unfold clean
    rw [eq h,de h]
    exact hb t (hu h)
  · exact DDiskCollar.corner_congr (Or.inl rfl) h0
      (germ (ac 0 (rr (Or.inl ⟨0,by simp,rfl⟩))))
  · exact DDiskCollar.corner_congr (Or.inr rfl) h1
      (germ (ac 1 (rr (Or.inl ⟨1,by simp,rfl⟩))))
  · rintro p hp ⟨x,hx⟩
    rcases inc p x hx.symm with ⟨e,_⟩|⟨e,_⟩
    · exact hp.2.ne (congrArg Prod.snd e)
    · exact hp.1.ne (congrArg Prod.snd e).symm

end JointTopology.DDiskFill
