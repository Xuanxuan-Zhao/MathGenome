import Mathlib.Analysis.Convex.PathConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollapseSmooth
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Collapse
open SmoothManifolds hiding Euclidean ModelChart SmoothVectorBundle IsSmoothMap ManifoldSmoothOn
open ModelData AtlasData BundleData BundleOperationsData Set Filter Topology
open StableNormalDefs Framed SphereInfinity
open scoped Manifold ContDiff
open private lp pointSmooth pointNe pointMem pointInv pointInj tubeInj radCont localCoord
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollapseSmooth
noncomputable section
set_option maxHeartbeats 600000
variable {m n k : ℕ} {X : Type}
  {p : S n} {L : V n →ₗᵢ[ℝ] V (n+1)} {c : OpenPartialHomeomorph (S n) (V n)}
  {q : S k} {d : OpenPartialHomeomorph (S k) (V k)}

theorem framedCollapse : Specs.JointTopology.framedCollapse := JointTopology.collapseSmooth

private lemma casesPoint (hc : Parametrizes p L c) (y : S n) :
    y = p ∨ ∃ x, y = point c x := by
  by_cases h : y = p
  · exact .inl h
  exact .inr ⟨lp n (c y), (c.left_inv (by rw [hc.1]; exact h)).symm⟩

private lemma extendFamily (hc : Parametrizes p L c)
    (Φ : unitInterval → Euclidean n ≃ Euclidean n)
    (hΦ : Continuous (fun z : unitInterval × Euclidean n => Φ z.1 z.2))
    (hs : ∃ C, IsCompact C ∧ ∀ t x, x ∉ C → Φ t x = x) :
    ∃ G : unitInterval → S n → S n, Continuous (Function.uncurry G) ∧
      ∀ t, G t p = p ∧ ∀ x, G t (point c x) = point c ((Φ t).symm x) := by
  classical
  obtain ⟨C,hC,hfix⟩ := hs
  let A (e : Euclidean n ≃ Euclidean n) (y : S n) :=
    if y = p then p else point c (e (lp n (c y)))
  have ap (e) : A e p = p := ite_eq_left rfl
  have ax (e) (x) : A e (point c x) = point c (e x) := by
    simp only [A,ite_eq_right (pointNe hc x),pointInv hc]
  have inv (e : Euclidean n ≃ Euclidean n) : Function.LeftInverse (A e.symm) (A e) := by
    intro y
    rcases casesPoint hc y with rfl|⟨x,rfl⟩
    · rw [ap,ap]
    · rw [ax,ax,Equiv.symm_apply_apply]
  let E (t) : S n ≃ S n := ⟨A (Φ t),A (Φ t).symm,inv _,inv (Φ t).symm⟩
  have pc := (pointSmooth hc).continuous
  have h : Continuous (fun z : unitInterval × S n => A (Φ z.1) z.2) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,y⟩
    rcases casesPoint hc y with hy|⟨x,rfl⟩
    · subst y
      have hp : p ∉ point c '' C := by
        rintro ⟨x,_,hx⟩
        exact pointNe hc x hx
      apply (continuous_snd.continuousAt).congr
      filter_upwards [continuous_snd.continuousAt.eventually
        ((hC.image pc).isClosed.isOpen_compl.eventually_mem hp)] with z hz
      rcases casesPoint hc z.2 with hy|⟨x,hy⟩
      · rw [hy,ap]
      rw [hy,ax,hfix z.1 x (fun hx => hz ⟨x,hx,hy.symm⟩)]
    · have hcoord : ContinuousAt (fun z : unitInterval × S n => lp n (c z.2)) (t,point c x) :=
        (lp n).continuous.continuousAt.tendsto.comp
          ((c.continuousAt (pointMem hc x)).tendsto.comp (continuous_snd.tendsto (t,point c x)))
      apply (pc.continuousAt.comp (hΦ.continuousAt.comp
        (continuous_fst.continuousAt.prodMk_nhds hcoord))).congr
      filter_upwards [continuous_snd.continuousAt.eventually
        (c.open_source.eventually_mem (pointMem hc x))] with z hz
      rw [hc.1] at hz
      exact (ite_eq_right (show z.2 ≠ p from hz)).symm
  have hE : Continuous (Equiv.prodCongrRight E) := continuous_fst.prodMk h
  exact ⟨fun t => A (Φ t).symm,continuous_snd.comp hE.continuous_symm_of_equiv_compact_to_t2,
    fun t => ⟨ap _,ax _⟩⟩

private lemma uniqueFormula {F : X × Euclidean k → Euclidean n} {f g : S n → S k}
    (h : Formula F c d q f) (h' : Formula F c d q g) : f = g := by
  funext y
  by_cases hy : y ∈ (point c ∘ F) '' {z | radius z.2 < 1}
  · obtain ⟨z,hz,rfl⟩ := hy
    exact (h.1 z hz).trans (h'.1 z hz).symm
  exact (h.2 y hy).trans (h'.2 y hy).symm

theorem transportedCollapse : Specs.JointTopology.transportedCollapse := by
  intro n k X p L c hc F d q f hf hcont Φ h0 hΦ hs
  obtain ⟨G,hG,hg⟩ := extendFamily hc Φ hΦ hs
  refine ⟨G,fun t => f ∘ G t,hG,hcont.comp hG,?_,?_⟩
  · funext y
    change f (G 0 y) = f y
    rcases casesPoint hc y with rfl|⟨x,rfl⟩
    · rw [(hg 0).1]
    rw [(hg 0).2,show (Φ 0).symm x = x from (Φ 0).symm_apply_eq.mpr (h0 x).symm]
  suffices h : ∀ t, G t p = p ∧ (∀ x, G t (point c x) = point c ((Φ t).symm x)) ∧
      f ∘ G t = f ∘ G t ∧ (f ∘ G t) p = q ∧ Formula (Φ t ∘ F) c d q (f ∘ G t) from
    ⟨fun g h' => uniqueFormula (h 1).2.2.2.2 h',h⟩
  intro t
  refine ⟨(hg t).1,(hg t).2,rfl,?_,?_,?_⟩
  · simp only [Function.comp_apply,(hg t).1]
    apply hf.2
    rintro ⟨z,_,hz⟩
    exact pointNe hc _ hz
  · intro z hz
    simp only [Function.comp_apply,(hg t).2,Equiv.symm_apply_apply,hf.1 z hz]
  · intro y hy
    apply hf.2
    rintro ⟨z,hz,he⟩
    apply hy
    refine ⟨z,hz,?_⟩
    change point c (F z) = G t y at he
    rcases casesPoint hc y with rfl|⟨x,rfl⟩
    · rw [(hg t).1] at he
      exact (pointNe hc _ he).elim
    rw [(hg t).2] at he
    exact congrArg (point c) ((Φ t).eq_symm_apply.mp (pointInj hc he))

variable [TopologicalSpace X] {T : Manifold n .euclidean (Euclidean n)}
  {B : Manifold m .euclidean X} {F : X × Euclidean k → Euclidean n}
  {δ : unitInterval → ℝ}

private lemma scaleRad (a : ℝ) (ha : 0 < a) (v : Euclidean k) :
    radius (a • v) = a * radius v := by
  change ‖(lp k).symm (a • v)‖ = a * ‖(lp k).symm v‖
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha]

private lemma openTube (hc : Parametrizes p L c)
    (hT : fiberChart n ∈ T.smoothStructure.val)
    (hδ : Continuous δ) (h : ∀ t, DiskEmbedding B T F (δ t)) :
    IsOpen {u : unitInterval × S n | ∃ z, radius z.2 < δ u.1 ∧ point c (F z) = u.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,y⟩ ⟨z,hz,rfl⟩
  change radius z.2 < δ t at hz
  obtain ⟨v,hv,hv0,hy⟩ := localCoord hT ((h t).2 z hz.le)
  let a := (t,point c (F z))
  let g := fun u : unitInterval × S n => lp n (c u.2)
  have hg : Tendsto g (𝓝 a) (𝓝 (F z)) := by
    have h' : ContinuousAt g a := (lp n).continuous.continuousAt.tendsto.comp
      ((c.continuousAt (pointMem hc (F z))).tendsto.comp (continuous_snd.tendsto a))
    exact (show g a = F z from pointInv hc _ ) ▸ h'.tendsto
  have hr := (radCont.tendsto (v (F z))).comp (hv.continuousAt.tendsto.comp hg)
  rw [hv0] at hr
  filter_upwards [hg.eventually hy,hr.eventually_lt ((hδ.comp continuous_fst).tendsto a) hz,
    (continuous_snd.tendsto a).eventually (c.open_source.eventually_mem (pointMem hc _))]
      with u hu hu' hm
  obtain ⟨x,hx⟩ := hu
  refine ⟨(x,v (g u)),hu',?_⟩
  rw [hx]
  exact c.left_inv hm

private lemma compactGlue {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] [TopologicalSpace W] {D : Set Y} {U : Set Z} (hD : IsCompact D)
    (hU : IsOpen U) (A : Y → Z) (hA : ContinuousOn A D) (cover : U ⊆ A '' D)
    (f : Z → W) (q : W) (hout : ∀ z, z ∉ U → f z = q)
    (hin : ContinuousOn (f ∘ A) D) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hcompact : IsCompact (D ∩ (f ∘ A) ⁻¹' C) := by
    obtain ⟨W,hW,eq⟩ := continuousOn_iff_isClosed.mp hin C hC
    rw [inter_comm,eq,inter_comm]
    exact hD.inter_right hW
  have h : IsClosed (A '' (D ∩ (f ∘ A) ⁻¹' C)) :=
    (hcompact.image_of_continuousOn (hA.mono inter_subset_left)).isClosed
  have eq : f ⁻¹' C = A '' (D ∩ (f ∘ A) ⁻¹' C) ∪ (Uᶜ ∩ (fun _ : Z => q) ⁻¹' C) := by
    ext z
    constructor
    · intro hz
      by_cases hu : z ∈ U
      · obtain ⟨y,hy,rfl⟩ := cover hu
        exact Or.inl ⟨y,⟨hy,hz⟩,rfl⟩
      exact Or.inr ⟨hu,show q ∈ C from hout z hu ▸ (show f z ∈ C from hz)⟩
    rintro (⟨y,⟨_,hy⟩,rfl⟩|⟨hu,hq⟩)
    · exact hy
    · change f z ∈ C
      rw [hout z hu]
      exact hq
  rw [eq]
  exact h.union (hU.isClosed_compl.inter (hC.preimage continuous_const))

private lemma diskCompact [CompactSpace X] :
    IsCompact {z : X × Euclidean k | radius z.2 ≤ 1} := by
  have h := (isCompact_univ (X := X)).prod (isCompact_closedBall (0 : V k) 1)
  convert h.image (continuous_fst.prodMk ((lp k).continuous.comp continuous_snd)) using 1
  ext z
  constructor
  · intro hz
    exact ⟨(z.1,(lp k).symm z.2),⟨trivial,by rw [Metric.mem_closedBall,dist_zero_right]; exact hz⟩,
      Prod.ext rfl ((lp k).apply_symm_apply _)⟩
  rintro ⟨⟨x,v⟩,⟨_,hv⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  exact hv

private lemma sliceValue (hc : Parametrizes p L c)
    (h : DiskEmbedding B T F 1) {f : S n → S k} (hf : Formula F c d q f)
    (z : X × Euclidean k) (hz : radius z.2 ≤ 1) :
    f (point c (F z)) = if radius z.2 < 1 then
      point d (Real.exp (1 / (1 - radius z.2 ^ 2)) • z.2) else q := by
  split
  · exact hf.1 z ‹_›
  next hn =>
    apply hf.2
    rintro ⟨w,hw,he⟩
    have eq : w = z := tubeInj hc h (show radius w.2 < 1 from hw).le hz he
    exact hn (eq ▸ (show radius w.2 < 1 from hw))

private lemma joint [CompactSpace X] (hc : Parametrizes p L c)
    (hT : fiberChart n ∈ T.smoothStructure.val)
    (hδ : Continuous δ) (hp : ∀ t, 0 < δ t)
    (h : ∀ t, DiskEmbedding B T F (δ t))
    (hn : ∀ t, DiskEmbedding B T (fun z => F (z.1,δ t • z.2)) 1)
    (H : unitInterval → S n → S k) (hs : ∀ t, Continuous (H t))
    (hf : ∀ t, Formula (fun z => F (z.1,δ t • z.2)) c d q (H t)) :
    Continuous (Function.uncurry H) := by
  let D := {z : X × Euclidean k | radius z.2 ≤ 1}
  let Vt (u : unitInterval × X × Euclidean k) := (u.2.1,δ u.1 • u.2.2)
  let A (u : unitInterval × X × Euclidean k) := (u.1,point c (F (Vt u)))
  have hV : Continuous Vt := (continuous_fst.comp continuous_snd).prodMk
    ((hδ.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
  have hA : ContinuousOn A (univ ×ˢ D) := by
    intro u hu
    have hr : radius (Vt u).2 ≤ δ u.1 := by
      change radius (δ u.1 • u.2.2) ≤ δ u.1
      rw [scaleRad _ (hp _)]
      exact mul_le_of_le_one_right (hp _).le hu.2
    exact (continuous_fst.continuousAt.prodMk ((pointSmooth hc).continuous.continuousAt.comp
      (((h u.1).2 _ hr).1.comp hV.continuousAt))).continuousWithinAt
  refine compactGlue (isCompact_univ.prod diskCompact) (openTube hc hT hδ h) A hA ?_ _ q ?_ ?_
  · rintro ⟨t,y⟩ ⟨z,hz,rfl⟩
    change radius z.2 < δ t at hz
    refine ⟨(t,z.1,(δ t)⁻¹ • z.2),⟨trivial,?_⟩,?_⟩
    · change radius ((δ t)⁻¹ • z.2) ≤ 1
      rw [scaleRad _ (inv_pos.mpr (hp t)),inv_mul_le_iff₀ (hp t),mul_one]
      exact hz.le
    · simp [A,Vt,smul_inv_smul₀ (hp t).ne']
  · rintro ⟨t,y⟩ hy
    apply (hf t).2
    rintro ⟨z,hz,rfl⟩
    apply hy
    refine ⟨(z.1,δ t • z.2),?_,rfl⟩
    change radius (δ t • z.2) < δ t
    rw [scaleRad _ (hp t)]
    exact mul_lt_of_lt_one_right (hp t) hz
  · have h0 : ContinuousOn (fun u : unitInterval × X × Euclidean k =>
        point c (F (u.2.1,δ 0 • u.2.2))) (univ ×ˢ D) :=
      continuous_snd.comp_continuousOn (hA.comp
        (continuous_const.prodMk continuous_snd).continuousOn (fun u hu => ⟨trivial,hu.2⟩))
    apply ((hs 0).comp_continuousOn h0).congr
    intro u hu
    exact (sliceValue hc (hn u.1) (hf u.1) u.2 hu.2).trans
      (sliceValue hc (hn 0) (hf 0) u.2 hu.2).symm

theorem varyingRadius : Specs.JointTopology.varyingRadius := by
  intro m n X _ _ B T std i hi N D φ hk F R ht p q L K c d e hc hd he δ hδ hr
  have h := fun t => ht.2.2.2.2 (δ t) (hr t).1 (hr t).2
  choose H hH using fun t => JointTopology.collapseSmooth std hi N D φ hk _ _ (h t).2
    p q hc hd he
  obtain ⟨hT,_⟩ := (NormalSplit.split std hi).2
  exact ⟨H,joint hc hT hδ (fun t => (hr t).1) (fun t => (h t).1)
    (fun t => (h t).2.2.2.2.1) H (fun t => (hH t).2.1.continuous) (fun t => (hH t).1),
    fun t => ⟨(hH t).2.2.1,(hH t).1⟩⟩

theorem changeRadius : Specs.JointTopology.changeRadius := by
  intro m n X _ _ B T std i hi N D φ hk F R ht p q L K c d e hc hd he r s hr hs f g hf hg
  obtain ⟨γ,hγ⟩ : JoinedIn (Ioo 0 R) r s :=
    JoinedIn.of_segment_subset ((convex_Ioo (𝕜 := ℝ) 0 R).segment_subset hr hs)
  obtain ⟨H,hH,h⟩ := varyingRadius std hi N D φ hk F R ht p q hc hd he γ γ.continuous hγ
  refine ⟨H,hH,?_,?_,fun t => (h t).1⟩
  · have h0 := (h 0).2
    rw [γ.source] at h0
    exact uniqueFormula h0 hf
  · have h1 := (h 1).2
    rw [γ.target] at h1
    exact uniqueFormula h1 hg

end
end JointTopology.Collapse
