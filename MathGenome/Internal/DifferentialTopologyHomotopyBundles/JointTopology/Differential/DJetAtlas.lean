import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Jets
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JointTopology.DJetAtlas
open SmoothManifolds Filter Topology JetAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {m n r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

theorem verticalLaw : verticalType := by
  intro m n r
  refine ⟨contDiff_fst, ?_⟩
  rintro p ⟨x,y⟩
  rw [fderiv_fst (𝕜 := ℝ) (p := p)]
  simp

theorem splitLaw : splitType := by
  intro k r h m n
  let L : JetCoordinates m n r →ₗ[ℝ] JetCoordinates m n k :=
    { toFun := forget h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let C : JetCoordinates m n r →L[ℝ] JetCoordinates m n k := ⟨L, by change Continuous (forget h (m := m) (n := n)); unfold forget; fun_prop⟩
  change ContDiff ℝ _ C ∧ ∀ p, Function.Surjective (fderiv ℝ C p)
  refine ⟨ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := JetCoordinates m n r) (F := JetCoordinates m n k) C, fun p => ?_⟩
  rw [ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := JetCoordinates m n r) (F := JetCoordinates m n k) C]
  rintro ⟨x,y,A⟩
  refine ⟨(x,y,fun i => if hi : i.val < k then A ⟨i.val,hi⟩ else 0), ?_⟩
  change (x,y,fun i : Fin k => if hi : (Fin.castLE h i).val < k then A ⟨(Fin.castLE h i).val,hi⟩ else 0) = (x,y,A)
  congr 2
  funext i
  simp [Fin.castLE]

theorem truncationLaw : truncationType.{u,v} := by
  intro m n r k a b M N _ _ S T h
  let π (z : Jet S T r) : Jet S T k := ⟨z.1, Quotient.map (sa := jetSetoid S T r z.1) (sb := jetSetoid S T k z.1) id
    (fun _ _ e => ⟨e.1, fun c hc d hd hx hy i => e.2 c hc d hd hx hy (Fin.castLE h i)⟩) z.2⟩
  refine ⟨π, fun x f => rfl, ?_⟩
  rintro c d ⟨x,z⟩ p
  induction z using Quotient.inductionOn with
  | _ f =>
    rintro ⟨hc,hd,hx,hy,h1,h2,hA⟩
    refine ⟨hc,hd,hx,hy,h1,h2,fun g hg i => ?_⟩
    have e : (jetSetoid S T k x).r g f := Quotient.exact hg
    exact (hA f rfl (Fin.castLE h i)).trans
      (e.2 _ hc _ hd hx (e.1.symm ▸ (show f.val x ∈ d.val.source from hy)) i).symm

def series (p : JetCoordinates m n r) : FormalMultilinearSeries ℝ (Euclidean m) (Euclidean n)
  | 0 => (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).symm p.2.1
  | k+1 => if hk : k < r then ((Nat.factorial (k+1) : ℝ)⁻¹) • (p.2.2 ⟨k,hk⟩).val else 0

theorem expansion (p : JetCoordinates m n r) :
    HasFPowerSeriesOnBall (polynomial p) (series p) p.1 ⊤ := by
  have hz : ∀ k, series p (k + (r+1)) = 0 := by
    intro k
    simp [series, Nat.not_lt.mpr (Nat.le_add_left r k)]
  refine ⟨((series p).radius_eq_top_of_forall_image_add_eq_zero _ hz).ge, by simp, ?_⟩
  intro y _
  have hs : ∀ k ∉ Finset.range (r+1), series p k (fun _ => y) = 0 := by
    intro k hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk))
    rw [hz]
    rfl
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hs using 1
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp [polynomial, series, add_comm]

theorem polynomialLaw : polynomialType := by
  intro m n r p
  have hp := expansion p
  refine ⟨?_, ?_, ?_⟩
  · apply contDiff_const.add
    apply ContDiff.sum
    intro i _
    apply ContDiff.const_smul
    exact (p.2.2 i).val.contDiff.comp (contDiff_pi.mpr fun j => contDiff_id.sub contDiff_const)
  · simpa [series] using (hp.coeff_zero (fun _ => 0)).symm
  · intro i
    ext1 v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
    have he (σ : Equiv.Perm (Fin (i.val+1))) :
        series p (i.val+1) (fun j => v (σ j)) =
        (↑(i.val+1).factorial : ℝ)⁻¹ • (p.2.2 i).val v := by
      simp only [series, dite_eq_left i.isLt, smul_apply]; exact congrArg (_ • ·) ((p.2.2 i).property σ v)
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity : (↑(i.val+1).factorial : ℝ) ≠ 0)]

section calculus
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Local (f : E → F) (x : E) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U

theorem Local.atPoint {f : E → F} {x : E} (h : Local f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) f x := by
  obtain ⟨_,ho,hx,hf⟩ := h
  exact hf.contDiffAt (ho.mem_nhds hx)

theorem Local.compose {f : E → F} {g : F → G} {x : E} (hg : Local g (f x))
    (hf : Local f x) : Local (g ∘ f) x := by
  obtain ⟨U,hu,hx,hf⟩ := hf
  obtain ⟨V,hv,hy,hg⟩ := hg
  exact ⟨U ∩ f ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hu hv,
    ⟨hx,hy⟩, hg.comp (hf.mono Set.inter_subset_left) (fun _ h => h.2)⟩

theorem compose_eq {f f' : E → F} {g g' : F → G} {x x' : E}
    (hf : Local f x) (hf' : Local f' x') (hg : Local g (f x)) (hg' : Local g' (f' x'))
    (ef : ∀ i, 0 < i → i ≤ r → iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i f' x')
    (eg : ∀ i, 0 < i → i ≤ r → iteratedFDeriv ℝ i g (f x) = iteratedFDeriv ℝ i g' (f' x'))
    (i : ℕ) (hi : 0 < i) (hir : i ≤ r) :
    iteratedFDeriv ℝ i (g ∘ f) x = iteratedFDeriv ℝ i (g' ∘ f') x' := by
  have hle : (i : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
  rw [iteratedFDeriv_comp hg.atPoint hf.atPoint hle, iteratedFDeriv_comp hg'.atPoint hf'.atPoint hle]
  apply Finset.sum_congr rfl
  intro c _
  ext1 v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  have H : (fun j => ftaylorSeries ℝ f x (c.partSize j)) =
      fun j => ftaylorSeries ℝ f' x' (c.partSize j) := by
    funext j
    exact ef _ (c.partSize_pos j) ((c.partSize_le j).trans hir)
  have K : ftaylorSeries ℝ g (f x) c.length = ftaylorSeries ℝ g' (f' x') c.length :=
    eg _ (c.length_pos hi) (c.length_le.trans hir)
  rw [H,K]
end calculus

theorem extension {x : M} (f : GermRep S T x) (c : Chart S) (d : Chart T)
    (hx : x ∈ c.val.source) (hy : f.val x ∈ d.val.source) :
    ∃ G, ChartExtension c.val d.val f.val x G := by
  obtain ⟨U,ho,hu,G,hG,e⟩ := f.property.2 _ c.property _ d.property hx hy
  exact ⟨G,U,ho,hu,hG,e⟩

theorem transition (c c' : Chart S) {x : M} (hx : x ∈ c.val.source) (hx' : x ∈ c'.val.source) :
    ∃ G, ChartExtension c.val c'.val id x G := by
  obtain ⟨U,ho,hu,G,hG,e⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 _ c.property _ c'.property) hx hx'
  exact ⟨G,U,ho,hu,hG,e⟩

theorem unpack {c : ModelChart m a M} {d : ModelChart n b N} {x : M}
    {f : M → N} {G : Euclidean m → Euclidean n} (h : ChartExtension c d f x G) :
    Local G (c x).val ∧ (fun y => G (c y).val) =ᶠ[𝓝 x] (fun y => (d (f y)).val) := by
  obtain ⟨U,ho,hu,hG,e⟩ := h
  exact ⟨⟨U,ho,hu,hG⟩,e⟩

theorem chain {l : ℕ} {j : ModelKind} {P : Type w} [TopologicalSpace P]
    {c : ModelChart m a M} {d : ModelChart n b N} {e : ModelChart l j P}
    {f : M → N} {g : N → P} {x : M} {G : Euclidean m → Euclidean n}
    {H : Euclidean n → Euclidean l} (hf : ContinuousAt f x)
    (h : ChartExtension c d f x G) (k : ChartExtension d e g (f x) H) :
    ChartExtension c e (g ∘ f) x (H ∘ G) := by
  obtain ⟨hG,eg⟩ := unpack h
  obtain ⟨hH,eh⟩ := unpack k
  have h0 : G (c x).val = (d (f x)).val := eg.eq_of_nhds
  obtain ⟨U,ho,hx,hu⟩ := Local.compose (g := H) (by rw [h0]; exact hH) hG
  refine ⟨U,ho,hx,hu,?_⟩
  filter_upwards [eg,hf.eventually eh] with y hy ey
  exact (congrArg H hy).trans ey
theorem coord_nhds (hS : IsBoundaryless S) (c : Chart S) {x : M} (hx : x ∈ c.val.source) :
    map (fun y => (c.val y).val) (𝓝 x) = 𝓝 (c.val x).val := by
  have hi : (c.val x).val ∈ interior (modelSet m a) := by
    by_contra he
    have hh : x ∈ boundary S := ⟨_,c.property,hx,(mem_modelFace_iff_not_mem_interior _).mpr he⟩
    rw [hS] at hh
    exact hh
  rw [← Function.comp_def, ← Filter.map_map, c.val.map_nhds_eq hx, map_nhds_subtype_val,
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]

theorem deriv_eq (hS : IsBoundaryless S) (c : Chart S) {d : ModelChart n b N} {x : M}
    {f : M → N} {G : Euclidean m → Euclidean n} (hx : x ∈ c.val.source)
    (h : ChartExtension c.val d f x G) (j : ℕ) :
    chartDerivative c.val d f x j = iteratedFDeriv ℝ j G (c.val x).val := by
  classical
  have ex : ∃ H, ChartExtension c.val d f x H := ⟨G,h⟩
  unfold chartDerivative
  rw [dite_eq_left ex]
  have he : ex.choose =ᶠ[𝓝 (c.val x).val] G := by
    rw [← coord_nhds hS c hx]
    exact (unpack ex.choose_spec).2.trans (unpack h).2.symm
  exact (he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds

def Same (r : ℕ) (c c₀ : Chart S) (d : Chart T) {x y : M} (f : GermRep S T x) (g : GermRep S T y) :=
  ∀ i : Fin r, chartDerivative c.val d.val f.val x (i.val+1) =
    chartDerivative c₀.val d.val g.val y (i.val+1)

theorem post (hS : IsBoundaryless S) (c c₀ : Chart S) (d e : Chart T)
    {x y : M} {f : GermRep S T x} {g : GermRep S T y}
    (hx : x ∈ c.val.source) (hy : y ∈ c₀.val.source)
    (hd : f.val x ∈ d.val.source) (he : f.val x ∈ e.val.source)
    (hv : f.val x = g.val y) (h : Same r c c₀ d f g) : Same r c c₀ e f g := by
  obtain ⟨F,hF⟩ := extension f c d hx hd
  obtain ⟨G,hG⟩ := extension g c₀ d hy (hv ▸ hd)
  obtain ⟨H,hH⟩ := transition d e hd he
  have hH' : ChartExtension d.val e.val id (g.val y) H := hv ▸ hH
  have aF : F (c.val x).val = (d.val (f.val x)).val := (unpack hF).2.eq_of_nhds
  have aG : G (c₀.val y).val = (d.val (g.val y)).val := (unpack hG).2.eq_of_nhds
  intro i
  erw [deriv_eq hS c hx (chain f.property.1 hF hH), deriv_eq hS c₀ hy (chain g.property.1 hG hH')]
  apply compose_eq (r := r) (unpack hF).1 (unpack hG).1 _ _ _ _ _ (Nat.succ_pos _) i.isLt
  · rw [aF]; exact (unpack hH).1
  · rw [aG]; exact (unpack hH').1
  · rintro (_|j) hj hr
    · omega
    exact (deriv_eq hS c hx hF _).symm.trans ((h ⟨j,hr⟩).trans (deriv_eq hS c₀ hy hG _))
  · intros; rw [aF,aG,hv]

theorem independentLaw : independentType.{u,v} := by
  intro m n r a b M N _ _ S T hS _ c d x f g hx hd hv h
  apply Quotient.sound
  refine ⟨hv,?_⟩
  intro c' hc' e he hx' hy
  let C : Chart S := ⟨c',hc'⟩
  apply post hS C C d ⟨e,he⟩ hx' hx' hd hy hv
  obtain ⟨F,hF⟩ := extension f c d hx hd
  obtain ⟨G,hG⟩ := extension g c d hx (hv ▸ hd)
  obtain ⟨H,hH⟩ := transition C c hx' hx
  have eH : H (C.val x).val = (c.val x).val := (unpack hH).2.eq_of_nhds
  intro i
  erw [deriv_eq hS C hx' (chain continuousAt_id hH hF),
      deriv_eq hS C hx' (chain continuousAt_id hH hG)]
  apply compose_eq (r := r) (unpack hH).1 (unpack hH).1 _ _ (fun _ _ _ => rfl) _ _
    (Nat.succ_pos _) i.isLt
  · rw [eH]; exact (unpack hF).1
  · rw [eH]; exact (unpack hG).1
  · rintro (_|j) hj hr
    · omega
    rw [eH]
    exact (deriv_eq hS c hx hF _).symm.trans ((h ⟨j,hr⟩).trans (deriv_eq hS c hx hG _))

theorem decode (hS : IsBoundaryless S) (c : Chart S) {x : M} (hx : x ∈ c.val.source) :
    ∃ D : Euclidean m → M, D (c.val x).val = x ∧ ContinuousAt D (c.val x).val ∧
      ∀ᶠ u in 𝓝 (c.val x).val, D u ∈ c.val.source ∧ (c.val (D u)).val = u := by
  classical
  let D (u : Euclidean m) := if h : u ∈ modelSet m a then c.val.symm ⟨u,h⟩ else x
  have inv (y : M) (hy : y ∈ c.val.source) : D (c.val y).val = y := by
    simp only [D, dite_eq_left (c.val y).property, Subtype.coe_eta, c.val.left_inv hy]
  refine ⟨D,inv x hx,?_,?_⟩
  · unfold ContinuousAt
    rw [inv x hx, ← coord_nhds hS c hx]
    apply tendsto_map'_iff.mpr
    exact tendsto_id.congr' (by filter_upwards [c.val.open_source.mem_nhds hx] with y hy using (inv y hy).symm)
  · rw [← coord_nhds hS c hx, eventually_map]
    filter_upwards [c.val.open_source.mem_nhds hx] with y hy
    rw [inv y hy]
    exact ⟨hy,rfl⟩

theorem germ_of_extension (hT : IsBoundaryless T) (c : Chart S) (d : Chart T)
    {x : M} {y : N} (hx : x ∈ c.val.source) (hy : y ∈ d.val.source)
    {G : Euclidean m → Euclidean n} (hG : Local G (c.val x).val)
    (hv : G (c.val x).val = (d.val y).val) :
    ∃ f : GermRep S T x, f.val x = y ∧ ChartExtension c.val d.val f.val x G := by
  obtain ⟨D,hD,hd,he⟩ := decode hT d hy
  let f (z : M) := D (G (c.val z).val)
  have hf : f x = y := by simp only [f,hv,hD]
  have hcont : ContinuousAt (fun z => G (c.val z).val) x :=
    hG.atPoint.continuousAt.comp (f := fun z => (c.val z).val) (continuous_subtype_val.continuousAt.comp (f := c.val) (c.val.continuousAt hx))
  rw [← hv] at hd he
  have eq : (fun z => G (c.val z).val) =ᶠ[𝓝 x] (fun z => (d.val (f z)).val) := by
    filter_upwards [hcont.eventually he] with z hz using hz.2.symm
  obtain ⟨U,ho,hu,hs⟩ := hG
  refine ⟨⟨f,?_⟩,hf,U,ho,hu,hs,eq⟩
  exact (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    T.smoothStructure.property.1 f x).mpr
    ⟨hd.comp (f := fun z => G (c.val z).val) hcont,_,c.property,_,d.property,hx,hf.symm ▸ hy,U,ho,hu,G,hs,eq⟩

theorem graph {x : M} (f : GermRep S T x) (c : Chart S) (d : Chart T)
    (hx : x ∈ c.val.source) (hy : f.val x ∈ d.val.source)
    (p : JetCoordinates m n r) (h1 : p.1 = (c.val x).val) (h2 : p.2.1 = (d.val (f.val x)).val)
    (hA : ∀ i : Fin r, (p.2.2 i).val = chartDerivative c.val d.val f.val x (i.val+1)) :
    HasJetCoordinates c.val d.val (S := S) (T := T) (r := r)
      ⟨x,Quotient.mk (jetSetoid S T r x) f⟩ p := by
  refine ⟨c.property,d.property,hx,hy,h1,h2,?_⟩
  intro g hg i
  have h : (jetSetoid S T r x).r f g := Quotient.exact hg.symm
  exact (hA i).trans (h.2 _ c.property _ d.property hx hy i)

theorem realizeLaw : realizeType.{u,v} := by
  intro m n r a b M N _ _ S T hS hT c d p hp
  obtain ⟨⟨u,hu,h1⟩,v,hv,h2⟩ := hp
  have e1 : (c.val (c.val.symm u)).val = p.1 := by rw [c.val.right_inv hu,h1]
  have e2 : (d.val (d.val.symm v)).val = p.2.1 := by rw [d.val.right_inv hv,h2]
  obtain ⟨hs,he,hA⟩ := polynomialLaw p
  obtain ⟨f,hf,hG⟩ := germ_of_extension hT c d (c.val.map_target hu) (d.val.map_target hv)
    (G := polynomial p) ⟨Set.univ,isOpen_univ,Set.mem_univ _,hs.contDiffOn⟩ (by rw [e1,e2,he])
  refine ⟨_,f,hG,graph f c d (c.val.map_target hu) (hf.symm ▸ d.val.map_target hv) p e1.symm
    (by rw [hf,e2]) ?_⟩
  intro i
  rw [deriv_eq hS c (c.val.map_target hu) hG,e1,hA]

section symmetry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem Local.eventually (h : Local f x) : ∀ᶠ y in 𝓝 x, Local f y := by
  obtain ⟨U,ho,hx,hf⟩ := h
  filter_upwards [ho.mem_nhds hx] with y hy using ⟨U,ho,hy,hf⟩

theorem Local.deriv (h : Local f x) (k : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) x :=
  h.atPoint.iteratedFDeriv_right (by simp)

theorem left (h : Local f x) {k : ℕ} (w : Fin (k+1) → E) :
    iteratedFDeriv ℝ (k+1) f x w =
      fderiv ℝ (fun y => iteratedFDeriv ℝ k f y (Fin.tail w)) x (w 0) :=
  ((h.deriv k).differentiableAt (by simp)).iteratedFDeriv_succ_apply_left'

theorem twice (h : Local f x) {k : ℕ} (w : Fin (k+2) → E) :
    iteratedFDeriv ℝ (k+2) f x w =
      fderiv ℝ (fderiv ℝ (fun y => iteratedFDeriv ℝ k f y (Fin.tail (Fin.tail w)))) x
        (w 0) (w 1) := by
  let g := fun y => iteratedFDeriv ℝ k f y (Fin.tail (Fin.tail w))
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (Fin.tail (Fin.tail w))).contDiff.contDiffAt.comp x
      (h.deriv k)
  have he : (fun y => iteratedFDeriv ℝ (k+1) f y (Fin.tail w)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y (w 1) := by
    filter_upwards [h.eventually] with y hy using left hy (Fin.tail w)
  rw [left h, he.fderiv_eq, fderiv_clm_apply]
  · simp [g]
  · exact (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  · exact differentiableAt_const _

theorem adjacent (k : ℕ) (h : Local f x) (i : Fin k) (w : Fin (k+1) → E) :
    iteratedFDeriv ℝ (k+1) f x (w ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (k+1) f x w := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have ht : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 (1 : Fin (k+2)))) = Fin.tail (Fin.tail w) := by
        funext j
        have hj : j.succ.succ ≠ (1 : Fin (k+2)) := by rw [← Fin.succ_zero_eq_one]; exact fun h => Fin.succ_ne_zero j (Fin.succ_inj.mp h)
        simp [Fin.tail,Equiv.swap_apply_def,hj]
      have hg : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y => iteratedFDeriv ℝ k f y (Fin.tail (Fin.tail w))) x :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (Fin.tail (Fin.tail w))).contDiff.contDiffAt.comp x
          (h.deriv k)
      rw [twice h,twice h,Fin.castSucc_zero,Fin.succ_zero_eq_one,ht]
      simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
    | succ j =>
      have ht : Fin.tail (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
          Fin.tail w ∘ Equiv.swap j.castSucc j.succ := by
        funext l
        simp only [Fin.tail, Function.comp_apply, ← Fin.succ_castSucc, Equiv.swap_apply_def, Fin.succ_inj]
        split_ifs <;> rfl
      rw [left h,left h,ht]
      have he : (fun y => iteratedFDeriv ℝ (k+1) f y (Fin.tail w ∘ Equiv.swap j.castSucc j.succ)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ (k+1) f y (Fin.tail w) := by
        filter_upwards [h.eventually] with y hy using ih hy j (Fin.tail w)
      rw [he.fderiv_eq]
      simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero j.castSucc), Ne.symm (Fin.succ_ne_zero j.succ)]

theorem permute (k : ℕ) (h : Local f x) (σ : Equiv.Perm (Fin (k+1))) :
    ∀ w, iteratedFDeriv ℝ (k+1) f x (w ∘ σ) = iteratedFDeriv ℝ (k+1) f x w := by
  have hs : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hs using Submonoid.closure_induction with
  | mem _ ha => obtain ⟨i,rfl⟩ := ha; exact adjacent k h i
  | one => exact fun _ => rfl
  | mul a b _ _ ha hb => exact fun w => (hb (w ∘ a)).trans (ha w)
end symmetry

theorem coordinates (hS : IsBoundaryless S) (c : Chart S) (d : Chart T)
    {z : Jet S T r} (hz : z ∈ domain c d r) :
    ∃ p, HasJetCoordinates c.val d.val z p := by
  obtain ⟨x,z⟩ := z
  induction z using Quotient.inductionOn with
  | _ f =>
    obtain ⟨hx,hy⟩ := hz
    obtain ⟨G,hG⟩ := extension f c d hx hy
    let A : Arrays m n r := fun i =>
      ⟨iteratedFDeriv ℝ (i.val+1) G (c.val x).val, permute i.val (unpack hG).1⟩
    exact ⟨(_,_,A),graph f c d hx hy _ rfl rfl (fun _ => (deriv_eq hS c hx hG _).symm)⟩

theorem coord_unique {c : Chart S} {d : Chart T} {z : Jet S T r} {p q : JetCoordinates m n r}
    (hp : HasJetCoordinates c.val d.val z p) (hq : HasJetCoordinates c.val d.val z q) : p = q := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep z.2
  exact Prod.ext (hp.2.2.2.2.1.trans hq.2.2.2.2.1.symm)
    (Prod.ext (hp.2.2.2.2.2.1.trans hq.2.2.2.2.2.1.symm)
      (funext fun i => Subtype.ext ((hp.2.2.2.2.2.2 f hf i).trans (hq.2.2.2.2.2.2 f hf i).symm)))

theorem chart_inj {c : Chart S} {x y : M} (hx : x ∈ c.val.source) (hy : y ∈ c.val.source)
    (he : (c.val x).val = (c.val y).val) : x = y :=
  c.val.injOn hx hy (Subtype.ext he)

theorem jet_unique (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    {c : Chart S} {d : Chart T} {z z' : Jet S T r} {p : JetCoordinates m n r}
    (hp : HasJetCoordinates c.val d.val z p) (hq : HasJetCoordinates c.val d.val z' p) : z = z' := by
  obtain ⟨x,z⟩ := z
  obtain ⟨y,z'⟩ := z'
  have hxy : x = y := chart_inj (c := c) hp.2.2.1 hq.2.2.1 (hp.2.2.2.2.1.symm.trans hq.2.2.2.2.1)
  subst y
  induction z using Quotient.inductionOn with
  | _ f =>
    induction z' using Quotient.inductionOn with
    | _ g =>
      have hv : f.val x = g.val x := chart_inj (c := d) hp.2.2.2.1 hq.2.2.2.1
        (hp.2.2.2.2.2.1.symm.trans hq.2.2.2.2.2.1)
      exact congrArg (Sigma.mk x) (independentLaw hS hT c d x f g hp.2.2.1 hp.2.2.2.1 hv
        (fun i => (hp.2.2.2.2.2.2 f rfl i).symm.trans (hq.2.2.2.2.2.2 g rfl i)))

def Parallel (c c₀ : Chart S) (z w : Jet S T r) : Prop :=
  jetTarget z = jetTarget w ∧ ∀ (d : Chart T) (v : Euclidean n × Arrays m n r),
    HasJetCoordinates c.val d.val z ((c.val (jetSource z)).val,v) ↔
    HasJetCoordinates c₀.val d.val w ((c₀.val (jetSource w)).val,v)

theorem transfer (hS : IsBoundaryless S) {c c₀ : Chart S} {d : Chart T}
    {z w : Jet S T r} {v : Euclidean n × Arrays m n r}
    (hz : HasJetCoordinates c.val d.val z ((c.val (jetSource z)).val,v))
    (hw : HasJetCoordinates c₀.val d.val w ((c₀.val (jetSource w)).val,v))
    (e : Chart T) (u : Euclidean n × Arrays m n r)
    (hu : HasJetCoordinates c.val e.val z ((c.val (jetSource z)).val,u)) :
    HasJetCoordinates c₀.val e.val w ((c₀.val (jetSource w)).val,u) := by
  obtain ⟨x,z⟩ := z
  obtain ⟨y,w⟩ := w
  induction z using Quotient.inductionOn with
  | _ f =>
    induction w using Quotient.inductionOn with
    | _ g =>
      have hv : f.val x = g.val y := chart_inj (c := d) hz.2.2.2.1 hw.2.2.2.1
        (hz.2.2.2.2.2.1.symm.trans hw.2.2.2.2.2.1)
      have hy : f.val x ∈ e.val.source := hu.2.2.2.1
      have h2 : u.1 = (e.val (f.val x)).val := hu.2.2.2.2.2.1
      have h : Same r c c₀ d f g := fun i =>
        (hz.2.2.2.2.2.2 f rfl i).symm.trans (hw.2.2.2.2.2.2 g rfl i)
      exact graph g c₀ e hw.2.2.1 (hv ▸ hy) _ rfl (hv ▸ h2) (fun i =>
        (hu.2.2.2.2.2.2 f rfl i).trans (post hS c c₀ d e hz.2.2.1 hw.2.2.1 hz.2.2.2.1 hy hv h i))

theorem has_block (hS : IsBoundaryless S) (c : Chart S) (z : Jet S T r)
    (hz : jetSource z ∈ c.val.source) :
    ∃ (d : Chart T) (v : Euclidean n × Arrays m n r),
      HasJetCoordinates c.val d.val z ((c.val (jetSource z)).val,v) := by
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 (jetTarget z)
  obtain ⟨⟨u,v⟩,h⟩ := coordinates hS c ⟨d,hd⟩ (z := z) ⟨hz,hy⟩
  have hu : u = (c.val (jetSource z)).val := h.2.2.2.2.1
  subst u
  exact ⟨⟨d,hd⟩,v,h⟩

theorem move_exists (hS : IsBoundaryless S) (hT : IsBoundaryless T) (c c₀ : Chart S)
    (z : Jet S T r) (hz : jetSource z ∈ c.val.source) (x : M) (hx : x ∈ c₀.val.source) :
    ∃ w : Jet S T r, jetSource w = x ∧ Parallel c c₀ z w := by
  obtain ⟨d,v,h⟩ := has_block hS c z hz
  obtain ⟨y,f,_,hw⟩ := realizeLaw hS hT c₀ d ((c₀.val x).val,v)
    ⟨⟨_,c₀.val.map_source hx,rfl⟩,_,d.val.map_source h.2.2.2.1,h.2.2.2.2.2.1.symm⟩
  let w : Jet S T r := ⟨y,Quotient.mk (jetSetoid S T r y) f⟩
  have he : x = jetSource w := chart_inj (c := c₀) hx hw.2.2.1 hw.2.2.2.2.1
  refine ⟨w,he.symm,chart_inj (c := d) h.2.2.2.1 hw.2.2.2.1
    (h.2.2.2.2.2.1.symm.trans hw.2.2.2.2.2.1),?_⟩
  rw [he] at hw
  exact fun e u => ⟨transfer hS h hw e u,transfer hS hw h e u⟩

theorem return_eq (hS : IsBoundaryless S) (hT : IsBoundaryless T) {c c₀ : Chart S}
    {z w t : Jet S T r} (hz : jetSource z ∈ c.val.source) (he : jetSource t = jetSource z)
    (h : Parallel c c₀ z w) (k : Parallel c₀ c w t) : t = z := by
  obtain ⟨d,v,hv⟩ := has_block hS c z hz
  have ht := (k.2 d v).mp ((h.2 d v).mp hv)
  rw [he] at ht
  exact jet_unique hS hT ht hv

theorem bundleLaw : bundleType.{u,v} := by
  intro m n r a b M N _ _ S T hS hT c c₀ x hx
  choose move src par using (move_exists (r := r) hS hT c c₀)
  choose back srcB parB using (move_exists (r := r) hS hT c₀ c)
  let e : {z : Jet S T r // jetSource z ∈ c.val.source} ≃
      (↥c.val.source × {z : Jet S T r // jetSource z = x}) :=
    { toFun := fun z => (⟨_,z.property⟩,⟨move z.val z.property x hx,src ..⟩)
      invFun := fun p => ⟨back p.2.val (p.2.property.symm ▸ hx) p.1.val p.1.property,
        (srcB ..).symm ▸ p.1.property⟩
      left_inv := by
        intro z
        exact Subtype.ext (return_eq hS hT z.property (srcB ..) (par ..) (parB ..))
      right_inv := by
        rintro ⟨y,z⟩
        exact Prod.ext (Subtype.ext (srcB ..)) (Subtype.ext
          (return_eq hS hT (z.property.symm ▸ hx) ((src ..).trans z.property.symm) (parB ..) (par ..))) }
  refine ⟨e, fun z => ⟨rfl,(par z.val z.property x hx).1.symm,?_⟩⟩
  intro d v
  have H := (par z.val z.property x hx).2 d v
  rw [src] at H
  exact H


instance finiteTerm (m n k : ℕ) : FiniteDimensional ℝ (Euclidean m [×k]→L[ℝ] Euclidean n) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Euclidean m)
      (Euclidean n)).symm.toLinearEquiv.finiteDimensional

def retract {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ V) : V →L[ℝ] W := W.subtype.leftInverse.toContinuousLinearMap
def project (m n k : ℕ) : (Euclidean m [×k]→L[ℝ] Euclidean n) →L[ℝ] ↥(symmetricTerm m n k) :=
  retract (symmetricTerm m n k)

theorem project_eq {k : ℕ} {A : Euclidean m [×k]→L[ℝ] Euclidean n}
    (h : A ∈ symmetricTerm m n k) : (project m n k A).val = A :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj
    (symmetricTerm m n k).ker_subtype (⟨A,h⟩ : ↥(symmetricTerm m n k)))

section prolongation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slice (G : E × Euclidean m → Euclidean n) (k : ℕ) (z : E × Euclidean m) :=
  iteratedFDeriv ℝ k (fun y => G (z.1,y)) z.2

theorem smooth_slice {G : E × Euclidean m → Euclidean n} {U} (ho : IsOpen U)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (slice G k) U := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).symm.contDiff.comp_contDiffOn hG
  | succ k ih =>
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Euclidean m)
      (Euclidean n)).symm
    let L := ContinuousLinearMap.inr ℝ E (Euclidean m)
    have hd := (ih.fderiv_of_isOpen ho (m := (⊤ : ℕ∞)) (by simp)).clm_comp
      (contDiffOn_const (c := L))
    apply (C.contDiff.comp_contDiffOn hd).congr
    intro z hz
    have h : HasFDerivAt (fun y => (z.1,y)) L z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have he := ((ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hh := HasFDerivAt.comp (g := slice G k) (f := fun y => (z.1,y)) z.2 he h
    exact congrArg C hh.fderiv

def pack (r : ℕ) (G : Euclidean m → Euclidean n) (x : Euclidean m) : JetCoordinates m n r :=
  (x,G x,fun i => project m n _ (iteratedFDeriv ℝ (i.val+1) G x))

theorem pack_graph (hS : IsBoundaryless S) (c : Chart S) (d : Chart T)
    {x : M} (f : GermRep S T x) (hx : x ∈ c.val.source) (hy : f.val x ∈ d.val.source)
    {G} (hG : ChartExtension c.val d.val f.val x G) :
    HasJetCoordinates c.val d.val (S := S) (T := T) (r := r)
      ⟨x,Quotient.mk (jetSetoid S T r x) f⟩ (pack r G (c.val x).val) := by
  apply graph f c d hx hy _ rfl (unpack hG).2.eq_of_nhds
  intro i
  rw [deriv_eq hS c hx hG]
  exact project_eq (permute i.val (unpack hG).1)

def prolong (r : ℕ) (G : E × Euclidean m → Euclidean n) (z : E × Euclidean m) :=
  pack r (fun y => G (z.1,y)) z.2

theorem smooth_prolong (r : ℕ) {G : E × Euclidean m → Euclidean n} {U} (ho : IsOpen U)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (prolong r G) U := by
  refine contDiff_snd.contDiffOn.prodMk (hG.prodMk (contDiffOn_pi.mpr ?_))
  intro i
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Euclidean m [×i.val+1]→L[ℝ] Euclidean n) (F := ↥(symmetricTerm m n (i.val+1))) (project m n (i.val+1))).comp_contDiffOn (smooth_slice ho hG _)

theorem smooth_pack (r : ℕ) {G : Euclidean m → Euclidean n} {U} (ho : IsOpen U)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pack r G) U := by
  refine contDiff_id.contDiffOn.prodMk (hG.prodMk (contDiffOn_pi.mpr ?_))
  intro i
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (i.val+1) G) U :=
    fun x hx => (Local.deriv (f := G) (x := x) ⟨U,ho,hx,hG⟩ _).contDiffWithinAt
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Euclidean m [×i.val+1]→L[ℝ] Euclidean n) (F := ↥(symmetricTerm m n (i.val+1))) (project m n (i.val+1))).comp_contDiffOn hd
end prolongation

theorem sectionLaw : sectionType.{u,v} := by
  intro m n a b M N _ _ S T hS _ r f
  refine ⟨fun _ => rfl,?_⟩
  intro c d x hx hy
  obtain ⟨G,U,ho,hu,hs,he⟩ := extension (x := x) ⟨f.val,f.property x⟩ c d hx hy
  refine ⟨pack r G,U,ho,hu,smooth_pack r ho hs,?_⟩
  have hc : ContinuousAt (fun y => (c.val y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)
  filter_upwards [c.val.open_source.mem_nhds hx,
    (f.property x).1.eventually (d.val.open_source.eventually_mem hy),
    hc.eventually (ho.eventually_mem hu), eventually_eventually_nhds.mpr he] with y h1 h2 h3 h4
  exact pack_graph hS c d (x := y) ⟨f.val,f.property y⟩ h1 h2 ⟨U,ho,h3,hs,h4⟩

section families
variable {l : ℕ} {j : ModelKind} {P : Type w} [TopologicalSpace P]
  {A : Manifold l j P} {F : P × M → N}

theorem slice_extension {e : Chart A} {c : Chart S} {d : Chart T}
    {z : P × M} {G : Euclidean l × Euclidean m → Euclidean n} {U}
    (ho : IsOpen U) (hu : ((e.val z.1).val,(c.val z.2).val) ∈ U)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (he : ∀ᶠ y in 𝓝 z, G ((e.val y.1).val,(c.val y.2).val) = (d.val (F y)).val) :
    ChartExtension c.val d.val (fun y => F (z.1,y)) z.2 (fun u => G ((e.val z.1).val,u)) := by
  let I (u : Euclidean m) := ((e.val z.1).val,u)
  have hi : ContDiff ℝ (⊤ : ℕ∞) I := contDiff_const.prodMk contDiff_id
  refine ⟨I ⁻¹' U,ho.preimage hi.continuous,hu,hs.comp hi.contDiffOn (fun _ h => h),?_⟩
  have ht : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ht.eventually he

theorem family_maps (h : IsSmoothFamily A S T F) (p : P) : IsSmooth S T (fun x => F (p,x)) := by
  intro x
  refine ⟨(h.1.comp (continuous_const.prodMk continuous_id)).continuousAt,?_⟩
  intro c hc d hd hx hy
  obtain ⟨e,he,hp⟩ := A.smoothStructure.property.1.1 p
  obtain ⟨U,ho,hu,G,hs,eq⟩ := h.2 (p,x) e he c hc d hd hp hx hy
  obtain ⟨V,hv,hxv,hg,eg⟩ := slice_extension (e := ⟨e,he⟩) (c := ⟨c,hc⟩) (d := ⟨d,hd⟩)
    (z := (p,x)) (F := F) ho hu hs eq
  exact ⟨V,hv,hxv,_,hg,eg⟩
end families

theorem familyLaw : familyType.{u,v,w} := by
  intro l m n j a b P M N _ _ _ A S T hS _ F h
  refine ⟨fun p => ⟨_,family_maps h p⟩,fun _ _ => rfl,?_⟩
  intro r e c d z hp hx hy
  obtain ⟨U,ho,hu,G,hs,eq⟩ := h.2 z _ e.property _ c.property _ d.property hp hx hy
  refine ⟨prolong r G,U,ho,hu,smooth_prolong r ho hs,?_⟩
  have hc : ContinuousAt (fun y : P × M => ((e.val y.1).val,(c.val y.2).val)) z :=
    (continuous_subtype_val.continuousAt.comp ((e.val.continuousAt hp).comp continuousAt_fst)).prodMk
      (continuous_subtype_val.continuousAt.comp ((c.val.continuousAt hx).comp continuousAt_snd))
  filter_upwards [hc.eventually (ho.eventually_mem hu),
    continuousAt_snd.eventually (c.val.open_source.eventually_mem hx),
    h.1.continuousAt.eventually (d.val.open_source.eventually_mem hy),
    eventually_eventually_nhds.mpr eq] with y h1 h2 h3 h4
  exact pack_graph hS c d (x := y.2) ⟨_,family_maps h y.1 y.2⟩ h2 h3
    (slice_extension (e := e) (c := c) (d := d) (z := y) (F := F) ho h1 hs h4)

theorem smooth_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : E → Euclidean m [×k]→L[ℝ] Euclidean n} {v : E → Euclidean m}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => f z (fun _ => v z)) := by
  induction k with
  | zero =>
    convert (continuousMultilinearCurryFin0 ℝ (Euclidean m) (Euclidean n)).contDiff.comp hf using 1
    funext z
    simp only [Function.comp_apply,continuousMultilinearCurryFin0_apply]
    exact congrArg (f z) (Subsingleton.elim _ _)
  | succ k ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Euclidean m) (Euclidean n)
    convert ih ((C.contDiff.comp hf).clm_apply hv) using 1
    funext z
    simp only [C,Function.comp_apply,continuousMultilinearCurryLeftEquiv_apply]
    apply congrArg (f z)
    funext i
    cases i using Fin.cases <;> simp

theorem smooth_poly :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : JetCoordinates m n r × Euclidean m => polynomial z.1 z.2) := by
  unfold polynomial
  apply ContDiff.add
  · fun_prop
  apply ContDiff.sum
  intro i _
  apply ContDiff.const_smul
  apply smooth_eval
  · let L := (symmetricTerm m n (i.val+1)).subtypeL
    exact L.contDiff.comp (show ContDiff ℝ (⊤ : ℕ∞)
      (fun z : JetCoordinates m n r × Euclidean m => z.1.2.2 i) by fun_prop)
  · fun_prop

def Good (i : Index S T) (e : PartialEquiv (Jet S T r) (JetCoordinates m n r)) : Prop :=
  e.source = domain i.1 i.2 r ∧ e.target = region i.1 i.2 r ∧
  ∀ z p, HasJetCoordinates i.1.val i.2.val z p ↔ z ∈ e.source ∧ e z = p

theorem model_point (c : Chart S) : Nonempty M := by
  apply Nonempty.intro
  refine c.val.symm ?_
  refine ⟨0,?_⟩
  cases a <;> cases m <;> simp [ModelData.modelSet,ModelData.halfSpaceSet]

theorem constant_jet (x : M) (y : N) : Nonempty (Jet S T r) := by
  refine ⟨⟨x,Quotient.mk (jetSetoid S T r x) ⟨fun _ => y, continuousAt_const,?_⟩⟩⟩
  intro c hc d hd hx hy
  exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ => (d y).val,contDiffOn_const,EventuallyEq.rfl⟩

theorem make_chart (hS : IsBoundaryless S) (hT : IsBoundaryless T) (i : Index S T) :
    ∃ e : PartialEquiv (Jet S T r) (JetCoordinates m n r), Good i e := by
  classical
  let R := HasJetCoordinates (S := S) (T := T) (r := r) i.1.val i.2.val
  have he : ∀ z ∈ domain i.1 i.2 r, ∃ p, R z p := fun _ h => coordinates hS _ _ h
  have hi : ∀ p ∈ region i.1 i.2 r, ∃ z, R z p := by
    intro p hp
    obtain ⟨x,f,_,h⟩ := realizeLaw hS hT _ _ p hp
    exact ⟨_,h⟩
  let f (z : Jet S T r) := if h : z ∈ domain i.1 i.2 r then (he z h).choose else 0
  let z₀ : Jet S T r := Classical.choice (constant_jet (Classical.choice (model_point i.1))
    (Classical.choice (model_point i.2)))
  let g (p : JetCoordinates m n r) := if h : p ∈ region i.1 i.2 r then (hi p h).choose else z₀
  have hf (z) (h : z ∈ domain i.1 i.2 r) : R z (f z) := by
    simpa only [f,dite_eq_left h] using (he z h).choose_spec
  have hg (p) (h : p ∈ region i.1 i.2 r) : R (g p) p := by
    simpa only [g,dite_eq_left h] using (hi p h).choose_spec
  have hm (z) (h : z ∈ domain i.1 i.2 r) : f z ∈ region i.1 i.2 r :=
    ⟨⟨_,i.1.val.map_source h.1,(hf z h).2.2.2.2.1.symm⟩,
      _,i.2.val.map_source h.2,(hf z h).2.2.2.2.2.1.symm⟩
  have hn (p) (h : p ∈ region i.1 i.2 r) : g p ∈ domain i.1 i.2 r :=
    ⟨(hg p h).2.2.1,(hg p h).2.2.2.1⟩
  refine ⟨⟨f,g,domain i.1 i.2 r,region i.1 i.2 r,hm,hn,
    fun z h => jet_unique hS hT (hg _ (hm z h)) (hf z h),
    fun p h => coord_unique (hf _ (hn p h)) (hg p h)⟩,rfl,rfl,?_⟩
  intro z p
  change R z p ↔ z ∈ domain i.1 i.2 r ∧ f z = p
  constructor
  · intro h
    have hz : z ∈ domain i.1 i.2 r := ⟨h.2.2.1,h.2.2.2.1⟩
    exact ⟨hz,coord_unique (hf z hz) h⟩
  · rintro ⟨hz,rfl⟩
    exact hf _ hz

section atlas
variable {i j : Index S T} {e e' : PartialEquiv (Jet S T r) (JetCoordinates m n r)}

theorem Good.inv (h : Good i e) {p} (hp : p ∈ e.target) :
    HasJetCoordinates i.1.val i.2.val (e.symm p) p :=
  (h.2.2 _ _).mpr ⟨e.map_target hp,e.right_inv hp⟩

theorem Good.tendsto (h : Good i e) (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    {p} (hp : p ∈ e.target) :
    e.target ∈ 𝓝 p ∧
    Tendsto (fun q => jetSource (e.symm q)) (𝓝 p) (𝓝 (jetSource (e.symm p))) ∧
    Tendsto (fun q => jetTarget (e.symm q)) (𝓝 p) (𝓝 (jetTarget (e.symm p))) := by
  have g := h.inv hp
  obtain ⟨C,hC,hc,ec⟩ := decode hS i.1 g.2.2.1
  obtain ⟨D,hD,hd,ed⟩ := decode hT i.2 g.2.2.2.1
  rw [← g.2.2.2.2.1] at hC hc ec
  rw [← g.2.2.2.2.2.1] at hD hd ed
  have tc : Tendsto (fun q : JetCoordinates m n r => q.1) (𝓝 p) (𝓝 p.1) := continuousAt_fst
  have td : Tendsto (fun q : JetCoordinates m n r => q.2.1) (𝓝 p) (𝓝 p.2.1) :=
    continuousAt_fst.comp continuousAt_snd
  have ht : e.target ∈ 𝓝 p := by
    rw [h.2.1]
    filter_upwards [tc.eventually ec,td.eventually ed] with q hc' hd'
    exact ⟨⟨_,i.1.val.map_source hc'.1,hc'.2⟩,_,i.2.val.map_source hd'.1,hd'.2⟩
  refine ⟨ht,?_,?_⟩
  · have t := hc.tendsto.comp tc
    rw [hC] at t
    apply t.congr'
    filter_upwards [ht,tc.eventually ec] with q hq he
    exact chart_inj (c := i.1) he.1 (h.inv hq).2.2.1 (he.2.trans (h.inv hq).2.2.2.2.1)
  · have t := hd.tendsto.comp td
    rw [hD] at t
    apply t.congr'
    filter_upwards [ht,td.eventually ed] with q hq he
    exact chart_inj (c := i.2) he.1 (h.inv hq).2.2.2.1 (he.2.trans (h.inv hq).2.2.2.2.2.1)

theorem overlap (hS : IsBoundaryless S) (hT : IsBoundaryless T) (h : Good i e) (k : Good j e') :
    IsOpen (e.symm.trans e').source := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨ht,tc,td⟩ := h.tendsto hS hT hp.1
  have hz : e.symm p ∈ domain j.1 j.2 r := k.1 ▸ (show e.symm p ∈ e'.source from hp.2)
  rw [PartialEquiv.trans_source,k.1]
  exact inter_mem ht (inter_mem (tc (j.1.val.open_source.mem_nhds hz.1))
    (td (j.2.val.open_source.mem_nhds hz.2)))

theorem Good.rep (h : Good i e) (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    {p} (hp : p ∈ e.target) :
    ∃ (x : M) (f : GermRep S T x), e.symm p = ⟨x,Quotient.mk (jetSetoid S T r x) f⟩ ∧
      ChartExtension i.1.val i.2.val f.val x (polynomial p) := by
  obtain ⟨x,f,hg,ha⟩ := realizeLaw hS hT i.1 i.2 p (h.2.1 ▸ hp)
  exact ⟨x,f,jet_unique hS hT (h.inv hp) ha,hg⟩

theorem Local.pair {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} (hf : Local f x) (hg : Local g x) :
    Local (fun y => (f y,g y)) x := by
  obtain ⟨U,hu,hx,hs⟩ := hf
  obtain ⟨V,hv,hy,ht⟩ := hg
  exact ⟨U ∩ V,hu.inter hv,⟨hx,hy⟩,(hs.mono Set.inter_subset_left).prodMk (ht.mono Set.inter_subset_right)⟩

theorem local_of_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} : Local f x := ⟨Set.univ,isOpen_univ,Set.mem_univ _,h.contDiffOn⟩

theorem nearby {c : ModelChart m a M} {d : ModelChart n b N} {x : M}
    {f : M → N} {G : Euclidean m → Euclidean n} (hx : x ∈ c.source)
    (h : ChartExtension c d f x G) : ∀ᶠ y in 𝓝 x, ChartExtension c d f y G := by
  obtain ⟨U,ho,hu,hs,he⟩ := h
  have hc : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  filter_upwards [hc.eventually (ho.eventually_mem hu),eventually_eventually_nhds.mpr he]
    with y hy ey using ⟨U,ho,hy,hs,ey⟩

theorem change_formula (hS : IsBoundaryless S) (hT : IsBoundaryless T) (h : Good i e) (k : Good j e')
    {p} (hp : p ∈ (e.symm.trans e').source)
    {A C : Euclidean m → Euclidean m} {B : Euclidean n → Euclidean n}
    (hA : ChartExtension j.1.val i.1.val id (jetSource (e.symm p)) A)
    (hC : ChartExtension i.1.val j.1.val id (jetSource (e.symm p)) C)
    (hB : ChartExtension i.2.val j.2.val id (jetTarget (e.symm p)) B) :
    e' (e.symm p) = pack r (B ∘ polynomial p ∘ A) (C p.1) := by
  have hi := h.inv hp.1
  have hj : e.symm p ∈ domain j.1 j.2 r := k.1 ▸ (show e.symm p ∈ e'.source from hp.2)
  have eq : C p.1 = (j.1.val (jetSource (e.symm p))).val := by
    rw [hi.2.2.2.2.1]
    exact (unpack hC).2.eq_of_nhds
  obtain ⟨x,f,he,hf⟩ := h.rep hS hT hp.1
  rw [eq,he]
  rw [he] at hj hA hB
  apply ((k.2.2 _ _).mp _).2
  exact pack_graph hS j.1 j.2 f hj.1 hj.2
    (chain (f := f.val) f.property.1 (chain continuousAt_id hA hf) hB)

theorem smooth_change (hS : IsBoundaryless S) (hT : IsBoundaryless T) (h : Good i e) (k : Good j e') :
    ContDiffOn ℝ (⊤ : ℕ∞) (e' ∘ e.symm) (e.symm.trans e').source := by
  intro p hp
  obtain ⟨_,tc,td⟩ := h.tendsto hS hT hp.1
  have hi := h.inv hp.1
  have hj : e.symm p ∈ domain j.1 j.2 r := k.1 ▸ (show e.symm p ∈ e'.source from hp.2)
  obtain ⟨A,hA⟩ := transition j.1 i.1 hj.1 hi.2.2.1
  obtain ⟨C,hC⟩ := transition i.1 j.1 hi.2.2.1 hj.1
  obtain ⟨B,hB⟩ := transition i.2 j.2 hi.2.2.2.1 hj.2
  have eq : C p.1 = (j.1.val (jetSource (e.symm p))).val := by
    rw [hi.2.2.2.2.1]
    exact (unpack hC).2.eq_of_nhds
  have ea : A (C p.1) = p.1 := by
    rw [eq]
    exact (unpack hA).2.eq_of_nhds.trans hi.2.2.2.2.1.symm
  let G (z : JetCoordinates m n r × Euclidean m) := B (polynomial z.1 (A z.2))
  let I (q : JetCoordinates m n r) := (q,C q.1)
  have ha : Local A (C p.1) := eq.symm ▸ (unpack hA).1
  have hc : Local C p.1 := hi.2.2.2.2.1.symm ▸ (unpack hC).1
  have hb : Local B (polynomial p (A (C p.1))) := by
    rw [ea,(polynomialLaw p).2.1,hi.2.2.2.2.2.1]
    exact (unpack hB).1
  have hI : Local I p := (local_of_smooth contDiff_id).pair (hc.compose (local_of_smooth contDiff_fst))
  have hJ : Local (fun z : JetCoordinates m n r × Euclidean m => (z.1,A z.2)) (I p) :=
    (local_of_smooth contDiff_fst).pair (ha.compose (f := Prod.snd) (x := I p) (local_of_smooth contDiff_snd))
  have hP₀ : Local (fun z : JetCoordinates m n r × Euclidean m => polynomial z.1 (A z.2)) (I p) :=
    Local.compose (g := fun z : JetCoordinates m n r × Euclidean m => polynomial z.1 z.2)
      (local_of_smooth smooth_poly) hJ
  have hG : Local G (I p) := Local.compose (g := B) (f := fun z : JetCoordinates m n r × Euclidean m => polynomial z.1 (A z.2)) (x := I p) hb hP₀
  obtain ⟨U,ho,hu,hs⟩ := hG
  have hP : Local (prolong r G) (I p) := ⟨U,ho,hu,smooth_prolong r ho hs⟩
  apply ContDiffAt.contDiffWithinAt
  apply (hP.compose hI).atPoint.congr_of_eventuallyEq
  filter_upwards [(overlap hS hT h k).mem_nhds hp,tc.eventually (nearby hj.1 hA),
    tc.eventually (nearby hi.2.2.1 hC),td.eventually (nearby hi.2.2.2.1 hB)] with q hq a c b
  exact change_formula hS hT h k hq a c b
end atlas

open TopologicalSpace

theorem open_tuples {X : Type*} [TopologicalSpace X] [T2Space M] {f : X → M}
    (hf : Continuous f) (q : ℕ) :
    IsOpen {z : Fin q → X | Function.Injective (fun i => f (z i))} := by
  classical
  let D := {p : Fin q × Fin q // p.1 ≠ p.2}
  have he : {z : Fin q → X | Function.Injective (fun i => f (z i))} =
      ⋂ p : D, {z | f (z p.val.1) ≠ f (z p.val.2)} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun hz p h => p.property (hz h),fun h i j e => by
      by_contra hn
      exact h ⟨(i,j),hn⟩ e⟩
  rw [he]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_ne_fun (hf.comp (continuous_apply _)) (hf.comp (continuous_apply _))

theorem base_cover (S : Manifold m a M) (T : Manifold n b N) (x : M) (y : N) :
    ∃ i : Index S T, x ∈ i.1.val.source ∧ y ∈ i.2.val.source := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := T.smoothStructure.property.1.1 y
  exact ⟨(⟨c,hc⟩,⟨d,hd⟩),hx,hy⟩


theorem finite_second (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SecondCountableTopology E :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology

section topology
variable [TopologicalSpace (Jet S T r)]
  (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r))
  (h : ∀ i, Good i (e i).toPartialEquiv)
include h


theorem countable_charts : SecondCountableTopology (Jet S T r) := by
  let : SecondCountableTopology (JetCoordinates m n r) := finite_second (JetCoordinates m n r)
  let := S.topologicalManifold.secondCountable
  let := T.topologicalManifold.secondCountable
  let B (i : Index S T) := i.1.val.source ×ˢ i.2.val.source
  obtain ⟨s,hs,hu⟩ := isOpen_iUnion_countable B
    (fun i => i.1.val.open_source.prod i.2.val.open_source)
  let := hs.to_subtype
  let (i : s) : SecondCountableTopology (e i.val).source :=
    (e i.val).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := fun i : s => (e i.val).source)
    (fun i => (e i.val).open_source)
  apply Set.eq_univ_of_forall
  intro z
  have hz : (jetSource z,jetTarget z) ∈ ⋃ i ∈ s, B i := by
    rw [hu]
    obtain ⟨i,hx,hy⟩ := base_cover S T (jetSource z) (jetTarget z)
    exact Set.mem_iUnion.mpr ⟨i,hx,hy⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨his,hb⟩ := Set.mem_iUnion.mp hi
  refine Set.mem_iUnion.mpr ⟨⟨i,his⟩,?_⟩
  change z ∈ (e i).toPartialEquiv.source
  rw [(h i).1]
  exact hb

theorem hausdorff_charts (cs : Continuous (jetSource (S := S) (T := T) (r := r)))
    (ct : Continuous (jetTarget (S := S) (T := T) (r := r))) : T2Space (Jet S T r) := by
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  rw [t2Space_iff_disjoint_nhds]
  intro z w hne
  rw [disjoint_iff]
  by_contra hn
  have : (𝓝 z ⊓ 𝓝 w).NeBot := ⟨hn⟩
  have hx : jetSource z = jetSource w := tendsto_nhds_unique
    ((cs.continuousAt (x := z)).tendsto.mono_left inf_le_left)
    ((cs.continuousAt (x := w)).tendsto.mono_left inf_le_right)
  have hy : jetTarget z = jetTarget w := tendsto_nhds_unique
    ((ct.continuousAt (x := z)).tendsto.mono_left inf_le_left)
    ((ct.continuousAt (x := w)).tendsto.mono_left inf_le_right)
  obtain ⟨i,h1,h2⟩ := base_cover S T (jetSource z) (jetTarget z)
  have hs : (e i).source = domain i.1 i.2 r := (h i).1
  have hz : z ∈ (e i).source := hs.symm ▸ (show z ∈ domain i.1 i.2 r from ⟨h1,h2⟩)
  have hw : w ∈ (e i).source := hs.symm ▸ (show w ∈ domain i.1 i.2 r from ⟨hx ▸ h1,hy ▸ h2⟩)
  exact hne ((e i).injOn hz hw (tendsto_nhds_unique
    (((e i).continuousAt hz).tendsto.mono_left inf_le_left)
    (((e i).continuousAt hw).tendsto.mono_left inf_le_right)))
end topology

theorem smooth_products {X : Type*} [TopologicalSpace X] {I : Type*}
    (e : I → OpenPartialHomeomorph X (JetCoordinates m n r))
    (cov : ∀ x, ∃ i, x ∈ (e i).source)
    (tr : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) ((e j) ∘ (e i).symm) ((e i).symm.trans (e j)).source)
    (q : ℕ) : ProductCharts e q := by
  intro U ho P
  constructor
  · intro z hz
    choose i hi using fun a => cov (z a)
    exact ⟨i,fun a _ => hi a,hz⟩
  intro i j
  apply contDiffOn_pi.mpr
  intro a
  apply (tr (i a) (j a)).comp (contDiff_apply ℝ (fun _ : Fin q => JetCoordinates m n r) a).contDiffOn
  intro z hz
  exact ⟨hz.1.1 a trivial,hz.2.1 a trivial⟩

theorem atlasLaw : atlasType.{u,v} := by
  intro m n a b M N _ _ S T hS hT r
  classical
  choose e he using (make_chart (r := r) hS hT)
  have cov (z : Jet S T r) : ∃ i, z ∈ (e i).source := by
    obtain ⟨i,hx,hy⟩ := base_cover S T (jetSource z) (jetTarget z)
    exact ⟨i,by rw [(he i).1]; exact ⟨hx,hy⟩⟩
  let D : ChartedSpaceCore (JetCoordinates m n r) (Jet S T r) :=
    { atlas := Set.range e
      chartAt := fun z => e (cov z).choose
      mem_chart_source := fun z => (cov z).choose_spec
      chart_mem_atlas := fun z => ⟨_,rfl⟩
      open_source := by
        rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        exact overlap hS hT (he i) (he j)
      continuousOn_toFun := by
        rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        exact (smooth_change hS hT (he i) (he j)).continuousOn }
  let := D.toTopologicalSpace
  let E (i : Index S T) := D.openPartialHomeomorph (e i) ⟨i,rfl⟩
  have hE : ∀ i, Good i (E i).toPartialEquiv := he
  have base (z : Jet S T r) : ContinuousAt jetSource z ∧ ContinuousAt jetTarget z := by
    obtain ⟨i,hi⟩ := cov z
    have hz : z ∈ (E i).source := hi
    obtain ⟨_,hs,ht⟩ := (hE i).tendsto hS hT ((E i).map_source hz)
    change Tendsto (jetSource ∘ (E i).symm) _ (𝓝 (jetSource ((E i).symm (E i z)))) at hs
    change Tendsto (jetTarget ∘ (E i).symm) _ (𝓝 (jetTarget ((E i).symm (E i z)))) at ht
    rw [(E i).left_inv hz] at hs ht
    unfold ContinuousAt
    rw [← (E i).symm_map_nhds_eq hz]
    exact ⟨tendsto_map'_iff.mpr hs,tendsto_map'_iff.mpr ht⟩
  have cs : Continuous (jetSource (S := S) (T := T) (r := r)) :=
    continuous_iff_continuousAt.mpr fun z => (base z).1
  have ct : Continuous (jetTarget (S := S) (T := T) (r := r)) :=
    continuous_iff_continuousAt.mpr fun z => (base z).2
  refine ⟨D.toTopologicalSpace,by infer_instance,hausdorff_charts E hE cs ct,countable_charts E hE,cs,ct,E,cov,
    he,fun i j => smooth_change hS hT (he i) (he j),?_,?_⟩
  · intro i j k z hi hj _
    rw [(E i).left_inv hi,(E j).left_inv hj]
  · let := S.topologicalManifold.hausdorff
    exact fun q => ⟨smooth_products E cov (fun i j => smooth_change hS hT (he i) (he j)) q,open_tuples cs q,open_tuples (M := M) continuous_id q⟩

end
end JointTopology.DJetAtlas
