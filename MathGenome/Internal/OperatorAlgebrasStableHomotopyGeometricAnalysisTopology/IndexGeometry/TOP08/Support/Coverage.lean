import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Coverage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PolyMetric
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set Metric Topology Filter Classical
open scoped NNReal
namespace IndexGeometry.TOP08.Coverage
open Structures Refinement PolyMetric

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma Budget.bounds {D : Set E} {u : E → F} {δ : ℝ} (h : Budget D u δ) :
    (∀ x ∈ D, ‖u x‖ ≤ δ) ∧ ∀ x ∈ D, ∀ y ∈ D, dist (u x) (u y) ≤ δ * dist x y := by
  obtain ⟨m,v,b,hb,he,hv⟩ := h
  constructor
  · intro x hx
    rw [he x hx]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (hv i).1 x hx).trans hb)
  · intro x hx y hy
    rw [he x hx, he y hy, dist_eq_norm, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hb dist_nonneg)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by simpa only [dist_eq_norm] using (hv i).2 x hx y hy

private lemma fixed {D : Set F} (hc : IsComplete D) {y : F} (hy : y ∈ D)
    (g : F → F) (hm : MapsTo g D D)
    (hl : ∀ x ∈ D, ∀ z ∈ D, dist (g x) (g z) ≤ 1/2 * dist x z) :
    ∃ x ∈ D, g x = x := by
  have h : ContractingWith (1/2 : ℝ≥0) (hm.restrict g D D) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (g x) (g z) ≤ ((↑(1/2 : ℝ≥0)) : ℝ) * dist (x : F) (z : F)
    simpa using hl x x.property z z.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' hc hm h hy (edist_ne_top _ _)
  exact ⟨x,hx,he⟩

variable {n : ℕ}
private def proj (B : Set (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ B then max (x i) 0 else x i

private lemma proj_dist (B : Set (Fin n)) (x z : Fin n → ℝ) :
    dist (proj B x) (proj B z) ≤ dist x z := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist x z i)
  by_cases hi : i ∈ B
  · simpa [proj, hi, Real.dist_eq] using abs_max_sub_max_le_abs (x i) (z i) 0
  · simp [proj,hi]

theorem cubes : Specs.IndexGeometry.TOP08.Coverage.cubes := by
  intro n B u hu hb y hy
  have hc : IsClosed (cube B 2) := by
    apply isClosed_closedBall.inter
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply i)
  let g := fun x => proj B (y - u x)
  have hm : MapsTo g (cube B 2) (cube B 2) := by
    intro x hx
    constructor
    · have hp := proj_dist B (y - u x) 0
      rw [show proj B 0 = 0 by ext i; simp [proj], dist_zero_right, dist_zero_right] at hp
      have h1 : ‖y‖ ≤ 1 := by simpa using (mem_closedBall.mp hy.1)
      rw [mem_closedBall, dist_zero_right]
      exact hp.trans ((norm_sub_le _ _).trans (by linarith [hu.bounds.1 x hx]))
    · intro i hi
      simp [g,proj,hi]
  have hl : ∀ x ∈ cube B 2, ∀ z ∈ cube B 2, dist (g x) (g z) ≤ 1/2 * dist x z := by
    intro x hx z hz
    apply (proj_dist B _ _).trans
    rw [dist_sub_left]
    exact hu.bounds.2 x hx z hz
  obtain ⟨x,hx,he⟩ := fixed hc.isComplete
    (show y ∈ cube B 2 from ⟨closedBall_subset_closedBall (by norm_num) hy.1,hy.2⟩) g hm hl
  refine ⟨x,hx,?_⟩
  ext i
  have hi := congrFun he i
  simp only [g,proj,Pi.sub_apply] at hi
  change x i + u x i = y i
  split at hi
  next h =>
    rcases le_total 0 (y i - u x i) with hpos|hneg
    · rw [max_eq_left hpos] at hi
      linarith
    · rw [max_eq_right hneg] at hi
      linarith [hb x hx i h hi.symm, hy.2 i h]
  next => linarith

private lemma image_nhds {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P D : Set X} {f : X → Y} (hf : IsEmbedding (P.domRestrict f))
    {x : X} (hx : x ∈ P) (hi : f '' P ∈ 𝓝 (f x)) (hd : D ∈ 𝓝[P] x) :
    f '' D ∈ 𝓝 (f x) := by
  let z : P := ⟨x,hx⟩
  have hz : Subtype.val ⁻¹' D ∈ 𝓝 z := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact preimage_mem_comap hd
  have ht := hf.isInducing.image_mem_nhdsWithin hz
  rw [range_domRestrict] at ht
  change _ ∈ 𝓝[f '' P] (f x) at ht
  rw [nhdsWithin_eq_nhds.mpr hi] at ht
  exact mem_of_superset ht fun _ ⟨p,hp,he⟩ => ⟨p.val,hp,he⟩

private lemma ball_cover [CompleteSpace F] {D : Set E} {v u : E → F}
    {p : F} {r c δ : ℝ} (hr : 0 < r)
    (hd : closedBall p r ⊆ v '' D)
    (hl : ∀ x ∈ D, ∀ z ∈ D, c * dist x z ≤ dist (v x) (v z))
    (hu : Budget D u δ) (hs : δ ≤ min (r/2) (c/2)) :
    closedBall p (r/2) ⊆ (fun x => v x + u x) '' D := by
  intro y hy
  let j := Function.invFunOn v D
  have hj : ∀ x ∈ closedBall p r, j x ∈ D ∧ v (j x) = x :=
    fun _ hx => ⟨Function.invFunOn_mem (hd hx), Function.invFunOn_eq (hd hx)⟩
  let g := fun x => y - u (j x)
  have hm : MapsTo g (closedBall p r) (closedBall p r) := by
    intro x hx
    apply mem_closedBall.mpr
    apply (dist_triangle _ y _).trans
    have he : dist (g x) y = ‖u (j x)‖ := by simp [g]
    rw [he]
    linarith [mem_closedBall.mp hy, hu.bounds.1 _ (hj x hx).1, (le_min_iff.mp hs).1]
  have hb : ∀ x ∈ closedBall p r, ∀ z ∈ closedBall p r,
      dist (g x) (g z) ≤ 1/2 * dist x z := by
    intro x hx z hz
    obtain ⟨h1,h2⟩ := hj x hx
    obtain ⟨h3,h4⟩ := hj z hz
    have h := hl _ h1 _ h3
    rw [h2,h4] at h
    dsimp [g]
    rw [dist_sub_left]
    apply (hu.bounds.2 _ h1 _ h3).trans
    apply (mul_le_mul_of_nonneg_right (le_min_iff.mp hs).2 dist_nonneg).trans
    linarith
  obtain ⟨x,hx,he⟩ := fixed isClosed_closedBall.isComplete
    (mem_closedBall_self hr.le) g hm hb
  refine ⟨j x,(hj x hx).1,?_⟩
  change v (j x) + u (j x) = y
  rw [(hj x hx).2]
  exact (sub_eq_iff_eq_add.mp he).symm

lemma Budget.mono {D : Set E} {u : E → F} {δ ε : ℝ} (h : Budget D u δ)
    (hle : δ ≤ ε) : Budget D u ε := by
  obtain ⟨m,v,b,hb,he,hv⟩ := h
  exact ⟨m,v,b,hb.trans hle,he,hv⟩

private def Retains {X : Type} (A : Set (Patch X F)) (P : Set E) (f : E → X)
    (S : Set X) : Prop :=
  ∃ (W : Set (Patch X F × Set E)) (δ : ℝ), W.Finite ∧ 0 < δ ∧
    (∀ w ∈ W, w.1 ∈ A ∧ IsCompact w.2 ∧ w.2 ⊆ P ∩ f ⁻¹' w.1.dom) ∧
    ∀ h : E → X, (∀ w ∈ W, MapsTo h w.2 w.1.dom ∧
      Budget w.2 (fun x => w.1.coord (h x) - w.1.coord (f x)) δ) →
      S ⊆ h '' P

theorem compact : Specs.IndexGeometry.TOP08.Coverage.compact := by
  intro E _ _ _ F _ _ _ X _ _ A hA K f hf S hs hi ha
  refine hs.induction_on (p := Retains A (space K) f) ?_ ?_ ?_ ?_
  · exact ⟨∅,1,finite_empty,one_pos,by simp,fun _ _ => empty_subset _⟩
  · rintro s t hst ⟨W,d,hw,hd,hg,h⟩
    exact ⟨W,d,hw,hd,hg,fun g hg' => hst.trans (h g hg')⟩
  · rintro s t ⟨W,d,hw,hd,hg,h⟩ ⟨V,e,hv,he,hj,k⟩
    refine ⟨W ∪ V,min d e,hw.union hv,lt_min hd he,?_,?_⟩
    · exact fun w hw' => hw'.elim (hg w) (hj w)
    · intro g hg'
      apply union_subset
      · apply h g
        intro w hw'
        obtain ⟨h1,h2⟩ := hg' w (Or.inl hw')
        exact ⟨h1,h2.mono (min_le_left _ _)⟩
      · apply k g
        intro w hw'
        obtain ⟨h1,h2⟩ := hg' w (Or.inr hw')
        exact ⟨h1,h2.mono (min_le_right _ _)⟩
  intro y hy
  obtain ⟨a,ham,hay,hao⟩ := ha y hy
  have hyi := hi hy
  obtain ⟨x,hx,rfl⟩ := interior_subset hyi
  obtain ⟨U,hu,c,b,hc,_,hl⟩ := (hf.2 a ham).1 x hx hay
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  have hn : U ∩ f ⁻¹' a.dom ∈ 𝓝[space K] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hu)
      ((cf x hx).preimage_mem_nhdsWithin ((hA.2.1 a ham).1.mem_nhds hay))
  obtain ⟨L,hL,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨s,hsp,hsL⟩ := nhds_basis_closedBall.mem_iff.mp hL
  let D := closedBall x s ∩ space K
  have hD : D ⊆ U ∩ f ⁻¹' a.dom := (inter_subset_inter hsL Subset.rfl).trans hsub
  have hDc : IsCompact D :=
    (compact_poly (P := space K) ⟨K.faces,K.fin,rfl⟩).inter_left isClosed_closedBall
  have hDn : D ∈ 𝓝[space K] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hsp)) self_mem_nhdsWithin
  have hfD := image_nhds hf.1 hx (mem_interior_iff_mem_nhds.mp hyi) hDn
  have hv := image_nhds (hA.2.1 a ham).2 hay hao (mem_nhdsWithin_of_mem_nhds hfD)
  rw [image_image] at hv
  obtain ⟨r,hr,hrD⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let T := a.dom ∩ a.coord ⁻¹' closedBall (a.coord (f x)) (r/2)
  have ht : T ∈ 𝓝 (f x) := inter_mem ((hA.2.1 a ham).1.mem_nhds hay)
    ((coord_cont hA ham hay).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)))
  refine ⟨T,mem_nhdsWithin_of_mem_nhds ht,{(a,D)},min (r/2) (c/2),
    finite_singleton _,lt_min (half_pos hr) (half_pos hc),?_,?_⟩
  · rintro w (rfl : w = (a,D))
    exact ⟨ham,hDc,fun z hz => ⟨hz.2,(hD hz).2⟩⟩
  intro h hW z hz
  obtain ⟨hm,hb⟩ := hW (a,D) (mem_singleton _)
  have lower : ∀ i ∈ D, ∀ j ∈ D, c * dist i j ≤ dist (a.coord (f i)) (a.coord (f j)) :=
    fun i hi j hj => (hl i ⟨hi.2,(hD hi).1⟩ j ⟨hj.2,(hD hj).1⟩).1
  obtain ⟨i,hi,he⟩ := ball_cover hr hrD lower hb le_rfl hz.2
  refine ⟨i,hi.2,injOn_iff_injective.mpr (hA.2.1 a ham).2.injective (hm hi) hz.1 ?_⟩
  change a.coord (f i) + (a.coord (h i) - a.coord (f i)) = a.coord z at he
  simpa using he

end IndexGeometry.TOP08.Coverage
