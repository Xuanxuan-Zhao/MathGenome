import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerTransverseInverseImage
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.LocalAtTarget

namespace Geo06.CornerTransverseInverseImage

open Set Filter
open scoped Topology ContDiff
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerDepth (depth Stratum IsStratumChart inactivePositive)
open Specs.Geo06.ResolvedCornerBoundary
open Specs.Geo06.CornerTransverseInverseImage

universe u v w

private theorem mem_active {n : ℕ} {k : Fin (n + 1)} (x : Orthant n k) (i : Fin n) :
    i ∈ activeCoordinates x ↔ i.val < k.val ∧ x.val i = 0 := by
  classical
  simp [activeCoordinates]

private theorem chart_domain_open {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (a : CornerChart n M) {V : Set N}
    (hV : IsOpen V) {f : M → N} (hf : Continuous f) :
    IsOpen (cornerDomain a V f) :=
  a.2.symm.isOpen_inter_preimage (hV.preimage hf)

private theorem mem_chart_domain {n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (a : CornerChart n M) {V : Set N}
    {f : M → N} {x : M} (hx : x ∈ a.2.source) (hfx : f x ∈ V) :
    a.2 x ∈ cornerDomain a V f :=
  ⟨a.2.map_source hx, by rwa [a.2.left_inv hx]⟩

private theorem extend_comp {n m : ℕ} {k : Fin (n + 1)} {l : Fin (m + 1)}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞}
    {s : Set (Orthant n k)} {t : Set (Orthant m l)} {f : Orthant n k → Orthant m l}
    {g : Orthant m l → F} (hft : MapsTo f s t)
    (hf : OrthantMapContDiffOn r s (fun z => f z.val))
    (hg : OrthantContDiffOn r t (fun z => g z.val)) :
    OrthantContDiffOn r s (fun z => g (f z.val)) := by
  intro x
  obtain ⟨U, hU, hxU, f', hf', hfeq⟩ := hf x
  obtain ⟨V, hV, hxV, g', hg', hgeq⟩ := hg ⟨f x.val, hft x.property⟩
  have hUV : IsOpen (U ∩ f' ⁻¹' V) := hf'.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨_, hUV, ⟨hxU, ?_⟩, g' ∘ f', hg'.comp (hf'.mono inter_subset_left) inter_subset_right, ?_⟩
  · change f' x.val.val ∈ V
    rwa [hfeq x hxU]
  · intro y hy
    change g' (f' y.val.val) = g (f y.val)
    rw [hfeq y hy.1]
    exact hgeq ⟨f y.val, hft y.property⟩ (by
      have hyV := hy.2
      change f' y.val.val ∈ V at hyV
      rwa [hfeq y hy.1] at hyV)

private theorem extend_mono {n : ℕ} {k : Fin (n + 1)}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞}
    {s t : Set (Orthant n k)} (hst : s ⊆ t) {f g : Orthant n k → F}
    (hfg : EqOn f g s) (hg : OrthantContDiffOn r t (fun z => g z.val)) :
    OrthantContDiffOn r s (fun z => f z.val) := by
  intro x
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ := hg ⟨x.val, hst x.property⟩
  exact ⟨U, hU, hxU, G, hG, fun y hy =>
    (hEq ⟨y.val, hst y.property⟩ hy).trans (hfg y.property).symm⟩

private theorem derivative_comp {n m : ℕ} {k : Fin (n + 1)} {l : Fin (m + 1)}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞} (hr : 1 ≤ r)
    {s : Set (Orthant n k)} {t : Set (Orthant m l)}
    {f : Orthant n k → Orthant m l} {g : Orthant m l → F}
    (hs : IsOpen s) (ht : IsOpen t) {x : Orthant n k} (hx : x ∈ s)
    (hft : MapsTo f s t) (hf : OrthantMapContDiffOn r s (fun z => f z.val))
    (hg : OrthantContDiffOn r t (fun z => g z.val)) :
    orthantDerivative s (g ∘ f) x =
      (orthantDerivative t g (f x)).comp (orthantDerivative s (fun z => (f z).val) x) := by
  obtain ⟨U, hU, hxU, f', hf', hfeq⟩ := hf ⟨x, hx⟩
  obtain ⟨V, hV, hxV, g', hg', hgeq⟩ := hg ⟨f x, hft hx⟩
  have hfr : DifferentiableAt ℝ f' x.val :=
    (hf'.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hgr : DifferentiableAt ℝ g' (f x).val :=
    (hg'.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hfval : f' x.val = (f x).val := hfeq ⟨x, hx⟩ hxU
  have hgr' : DifferentiableAt ℝ g' (f' x.val) := hfval ▸ hgr
  have hUV : IsOpen (U ∩ f' ⁻¹' V) := hf'.continuousOn.isOpen_inter_preimage hU hV
  have hxUV : x.val ∈ U ∩ f' ⁻¹' V := ⟨hxU, by change f' x.val ∈ V; rwa [hfval]⟩
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hx hU hxU hfr
      (fun y hy hyU => hfeq ⟨y, hy⟩ hyU),
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv ht (hft hx) hV hxV hgr
      (fun y hy hyV => hgeq ⟨y, hy⟩ hyV),
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hx hUV hxUV (hgr'.comp x.val hfr)
      (fun y hy hyUV => ?_), fderiv_comp x.val hgr' hfr, hfval]
  change g' (f' y.val) = g (f y)
  rw [hfeq ⟨y, hy⟩ hyUV.1]
  exact hgeq ⟨f y, hft hy⟩ (by
    have hyV := hyUV.2
    change f' y.val ∈ V at hyV
    rwa [hfeq ⟨y, hy⟩ hyUV.1] at hyV)

private theorem derivative_restrict {n : ℕ} {k : Fin (n + 1)}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞} (hr : 1 ≤ r)
    {s t : Set (Orthant n k)} (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t)
    {x : Orthant n k} (hx : x ∈ s) {f g : Orthant n k → F}
    (hfg : EqOn f g s) (hg : OrthantContDiffOn r t (fun z => g z.val)) :
    orthantDerivative s f x = orthantDerivative t g x := by
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ := hg ⟨x, hst hx⟩
  have hG' : DifferentiableAt ℝ G x.val :=
    (hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hx hU hxU hG'
      (fun y hy hyU => (hEq ⟨y, hst hy⟩ hyU).trans (hfg hy).symm),
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv ht (hst hx) hU hxU hG'
      (fun y hy hyU => hEq ⟨y, hy⟩ hyU)]

private theorem coordinate_derivative_comp
    {n m k : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r)
    (a : CornerChart n M) (e : CornerChart m N)
    (Y : Set P) (hY : IsOpen Y) (coord : P → Euclidean k)
    {g : M → N} {f : N → P} (hg : Continuous g) (hf : Continuous f)
    (hge : OrthantMapContDiffOn r (cornerDomain a e.2.source g)
      (fun z => e.2 (g (a.2.symm z.val))))
    (hfe : OrthantContDiffOn r (cornerDomain e Y f)
      (fun z => coord (f (e.2.symm z.val))))
    {x : M} (ha : x ∈ a.2.source) (he : g x ∈ e.2.source)
    (hd : f (g x) ∈ Y) :
    orthantDerivative (cornerDomain a Y (f ∘ g)) (fun z => coord (f (g (a.2.symm z)))) (a.2 x) =
      (orthantDerivative (cornerDomain e Y f) (fun z => coord (f (e.2.symm z)))
        (e.2 (g x))).comp (cornerChartDerivative a e g x) := by
  let s := cornerDomain a e.2.source g
  let t := cornerDomain e Y f
  let v := cornerDomain a Y (f ∘ g)
  let G (z : Orthant n a.1) : Orthant m e.1 := e.2 (g (a.2.symm z))
  let F (z : Orthant m e.1) : Euclidean k := coord (f (e.2.symm z))
  let H (z : Orthant n a.1) : Euclidean k := coord (f (g (a.2.symm z)))
  have hs : IsOpen s := chart_domain_open a e.2.open_source hg
  have ht : IsOpen t := chart_domain_open e hY hf
  have hv : IsOpen v := chart_domain_open a hY (hf.comp hg)
  have hx : a.2 x ∈ s ∩ v := ⟨mem_chart_domain a ha he, mem_chart_domain a ha hd⟩
  have hGt : MapsTo G (s ∩ v) t := by
    intro z hz
    exact mem_chart_domain e hz.1.2 hz.2.2
  have hge' : OrthantContDiffOn r s (fun z => (G z.val).val) := hge
  have hG : OrthantMapContDiffOn r (s ∩ v) (fun z => G z.val) :=
    extend_mono (f := fun z => (G z).val) (g := fun z => (G z).val)
      inter_subset_left (fun _ _ => rfl) hge'
  have heq : EqOn (F ∘ G) H (s ∩ v) := by
    intro z hz
    change coord (f (e.2.symm (e.2 (g (a.2.symm z))))) = _
    rw [e.2.left_inv hz.1.2]
  have hH : OrthantContDiffOn r (s ∩ v) (fun z => H z.val) :=
    extend_mono (Subset.rfl) (fun _ hz => (heq hz).symm) (extend_comp hGt hG hfe)
  have hrestrict : orthantDerivative v H (a.2 x) = orthantDerivative (s ∩ v) H (a.2 x) := by
    obtain ⟨U, hU, hxU, T, hT, hTeq⟩ := hH ⟨a.2 x, hx⟩
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hs
    have hxW : (a.2 x).val ∈ W := by
      change a.2 x ∈ Subtype.val ⁻¹' W
      rw [hWeq]
      exact hx.1
    have hTd : DifferentiableAt ℝ T (a.2 x).val :=
      (hT.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
    rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv hv hx.2 (hU.inter hW)
        ⟨hxU, hxW⟩ hTd (fun y hy hyUW => ?_),
      Geo06.CornerManifolds.orthantDerivative_eq_fderiv (hs.inter hv) hx hU hxU hTd
        (fun y hy hyU => hTeq ⟨y, hy⟩ hyU)]
    exact hTeq ⟨y, ⟨by rw [← hWeq]; exact hyUW.2, hy⟩⟩ hyUW.1
  change orthantDerivative v H (a.2 x) =
    (orthantDerivative t F (e.2 (g x))).comp
      (orthantDerivative s (fun z => (G z).val) (a.2 x))
  rw [hrestrict, ← derivative_restrict hr (hs.inter hv) (hs.inter hv) Subset.rfl hx heq hH,
    derivative_comp hr (hs.inter hv) ht hx hGt hG hfe,
    derivative_restrict hr (hs.inter hv) hs inter_subset_left hx (fun _ _ => rfl) hge']
  dsimp [G]
  rw [a.2.left_inv ha]

private theorem ordinary_derivative_comp
    {n m k : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {b : ModelKind} {r : ℕ∞} (hr : 1 ≤ r)
    (a : CornerChart n M) (e : CornerChart m N) (d : ModelChart k b P)
    {g : M → N} {f : N → P} (hg : Continuous g) (hf : Continuous f)
    (hge : OrthantMapContDiffOn r (cornerDomain a e.2.source g)
      (fun z => e.2 (g (a.2.symm z.val))))
    (hfe : OrthantContDiffOn r (cornerDomain e d.source f)
      (fun z => (d (f (e.2.symm z.val))).val))
    {x : M} (ha : x ∈ a.2.source) (he : g x ∈ e.2.source)
    (hd : f (g x) ∈ d.source) :
    ordinaryChartDerivative a d (f ∘ g) x =
      (ordinaryChartDerivative e d f (g x)).comp (cornerChartDerivative a e g x) :=
  coordinate_derivative_comp hr a e d.source d.open_source (fun p => (d p).val)
    hg hf hge hfe ha he hd

open private face_atlas from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
open private succAbove_lt_constraint from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry

private theorem no_resolved_face_zero {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart 0 M)} (x : ResolvedFaceSpace A) : False := by
  obtain ⟨_, _, _, i, _, _⟩ := x.2.property
  exact i.elim0

private theorem resolvedAtlas_isAtlas {r : ℕ∞} {n : ℕ} {M : Type u}
    [TopologicalSpace M] {A : Set (CornerChart (n + 1) M)} (hA : IsCornerAtlas r A) :
    IsCornerAtlas r (resolvedAtlas r A) :=
  (Geo06.CornerManifolds.maximalExtensionAt_isMaximal (face_atlas hA)).1.1

private theorem basic_mem_resolvedAtlas {r : ℕ∞} {n : ℕ} {M : Type u}
    [TopologicalSpace M] {A : Set (CornerChart (n + 1) M)} (hA : IsCornerAtlas r A)
    {e : CornerChart n (ResolvedFaceSpace A)} (he : IsResolvedFaceChart A e) :
    e ∈ resolvedAtlas r A :=
  fun d hd => (face_atlas hA).2 e he d hd

private theorem faceChart_at {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart (n + 1) M)} (x : ResolvedFaceSpace A) :
    ∃ (c : CornerChart (n + 1) M) (_hc : c ∈ A) (i : Fin (n + 1))
      (_hi : i.val < c.1.val) (e : CornerChart n (ResolvedFaceSpace A)),
      e.1 = faceConstraintCount c.1 ∧ e.2.source = faceSheet A c i univ ∧
      x ∈ e.2.source ∧
      (∀ y ∈ e.2.source, (e.2 y).val = i.removeNth (c.2 y.1).val) ∧
      ∀ z ∈ e.2.target, (c.2 (faceProjection A (e.2.symm z))).val = i.insertNth 0 z.val := by
  obtain ⟨c, hc, hxc, i, hi, hx0, hxg⟩ := x.2.property
  obtain ⟨e, he, hes, heval, heinv⟩ := Geo06.ResolvedCornerBoundary.exists_face_chart
    c hc i hi ⟨⟨x.1, hxc, hx0⟩⟩
  exact ⟨c, hc, i, hi, e, he, hes, by rw [hes]; exact ⟨trivial, hxc, hx0, hxg⟩, heval, heinv⟩

private noncomputable def faceInsertion {n : ℕ} (i : Fin (n + 1)) :
    Euclidean n →L[ℝ] Euclidean (n + 1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => i.insertNth (α := fun _ => ℝ) 0 x
    map_add' := fun x y => funext fun j => Fin.succAboveCases i
      (by simp only [Fin.insertNth_apply_same, Pi.add_apply, add_zero])
      (fun k => by simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]) j
    map_smul' := fun t x => funext fun j => Fin.succAboveCases i
      (by simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_zero])
      (fun k => by simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, RingHom.id_apply]) j }

private theorem faceInsertion_lineality {n : ℕ} {k : Fin (n + 2)} (i : Fin (n + 1))
    (hi : i.val < k.val) {x : Orthant (n + 1) k}
    {l : Fin (n + 1)} {y : Orthant n l} (hl : l = faceConstraintCount k) (hxy : x.val = i.insertNth (0 : ℝ) y.val) :
    Submodule.map (faceInsertion i).toLinearMap (modelLineality y) = modelLineality x := by
  subst l
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change ∀ j, j.val < k.val → x.val j = 0 → i.insertNth (α := fun _ => ℝ) 0 w j = 0
    intro j
    refine Fin.succAboveCases i (fun _ _ => Fin.insertNth_apply_same i _ _) ?_ j
    intro l hl hzero
    rw [hxy, Fin.insertNth_apply_succAbove] at hzero
    rw [Fin.insertNth_apply_succAbove]
    exact hw l ((succAbove_lt_constraint k i hi l).mp hl) hzero
  · intro hv
    refine ⟨i.removeNth v, ?_, ?_⟩
    · intro j hj hy
      apply hv (i.succAbove j) ((succAbove_lt_constraint k i hi j).mpr hj)
      rwa [hxy, Fin.insertNth_apply_succAbove]
    · change i.insertNth (α := fun _ => ℝ) 0 (i.removeNth v) = v
      refine Fin.insertNth_eq_iff.mpr ⟨?_, rfl⟩
      exact (hv i hi (by rw [hxy, Fin.insertNth_apply_same])).symm

private theorem faceInsertion_chartDerivative {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart (n + 1) M)} (c : CornerChart (n + 1) M) (i : Fin (n + 1))
    (e : CornerChart n (ResolvedFaceSpace A)) {x : ResolvedFaceSpace A}
    (hx : x ∈ e.2.source) (hxc : x.1 ∈ c.2.source)
    (heinv : ∀ z ∈ e.2.target,
      (c.2 (faceProjection A (e.2.symm z))).val = i.insertNth (0 : ℝ) z.val)
    (hp : Continuous (faceProjection A)) :
    cornerChartDerivative e c (faceProjection A) x = faceInsertion i := by
  rw [cornerChartDerivative, Geo06.CornerManifolds.orthantDerivative_eq_fderiv
    (g := faceInsertion i)
    (chart_domain_open e c.2.open_source hp) (mem_chart_domain e hx hxc)
    isOpen_univ (mem_univ _) (faceInsertion i).differentiableAt
    (fun y hy _ => (heinv y hy.1).symm)]
  exact (faceInsertion i).hasFDerivAt.fderiv

private theorem transition_lineality {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    {a e : CornerChart n M} (ha : a ∈ A) (he : e ∈ A)
    {x : M} (hx : x ∈ a.2.source) (hxe : x ∈ e.2.source) :
    Submodule.map (transitionDerivative a e x).toLinearMap (modelLineality (a.2 x)) =
      modelLineality (e.2 x) := by
  obtain ⟨L, hL, _, hcone⟩ := Geo06.CornerDepth.transition_cone hr hA ha he hx hxe
  have hmem (v : Euclidean n) : L v ∈ modelCone (e.2 x) ↔ v ∈ modelCone (a.2 x) := by
    rw [← hcone]
    exact ⟨fun ⟨w, hw, h⟩ => L.injective h ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  rw [← hL]
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases ((Geo06.CornerDepth.model_lineality _).1 _).mp hv with ⟨h, h'⟩
    apply ((Geo06.CornerDepth.model_lineality _).1 _).mpr
    change L v ∈ _ ∧ -L v ∈ _
    rw [← map_neg, hmem, hmem]
    exact ⟨h, h'⟩
  · intro hz
    refine ⟨L.symm z, ((Geo06.CornerDepth.model_lineality _).1 _).mpr ?_, L.apply_symm_apply z⟩
    rw [← hmem (L.symm z), ← hmem (-L.symm z), map_neg, L.apply_symm_apply]
    exact ((Geo06.CornerDepth.model_lineality _).1 _).mp hz

private theorem proj_lineality {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hr : 1 ≤ r) {A : Set (CornerChart (n + 1) M)} (hA : IsCornerAtlas r A)
    {a : CornerChart n (ResolvedFaceSpace A)} (ha : a ∈ resolvedAtlas r A)
    {x : ResolvedFaceSpace A} (hx : x ∈ a.2.source) :
    ∃ c ∈ A, x.1 ∈ c.2.source ∧
      Submodule.map (cornerChartDerivative a c (faceProjection A) x).toLinearMap
        (modelLineality (a.2 x)) = modelLineality (c.2 x.1) := by
  obtain ⟨c, hc, i, hi, e, he, hes, hxe, heval, heinv⟩ := faceChart_at x
  rw [hes] at hxe
  have hxc := hxe.2.1
  have hxe' : x ∈ e.2.source := hes ▸ hxe
  have hem : e ∈ resolvedAtlas r A :=
    basic_mem_resolvedAtlas hA ⟨c, hc, i, hi, he, hes, heval⟩
  have hproj := Geo06.ResolvedCornerBoundary.face_projection_contDiff hr hA
  refine ⟨c, hc, hxc, ?_⟩
  have hme := faceInsertion_chartDerivative c i e hxe' hxc heinv hproj.1
  have heq : (c.2 x.1).val = i.insertNth (0 : ℝ) (e.2 x).val := by
    simpa only [e.2.left_inv hxe', Specs.Geo06.ResolvedCornerBoundary.faceProjection] using heinv _ (e.2.map_source hxe')
  have hchange := (resolvedAtlas_isAtlas hA).2 a ha e hem
  have hchain := coordinate_derivative_comp hr a e c.2.source c.2.open_source
    (fun y => (c.2 y).val) (g := id) (f := faceProjection A) continuous_id hproj.1
    hchange.1 (hproj.2 e hem c hc) hx hxe' hxc
  change cornerChartDerivative a c (faceProjection A) x =
    (cornerChartDerivative e c (faceProjection A) x).comp (transitionDerivative a e x) at hchain
  rw [hchain, hme, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp,
    transition_lineality hr (resolvedAtlas_isAtlas hA) ha hem hx hxe']
  exact faceInsertion_lineality i hi he heq

private theorem corner_ordinary_comp {n k m : ℕ} {b : ModelKind}
    {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] {r : ℕ∞}
    {A : Set (CornerChart n M)} {B : Set (CornerChart k N)} {C : Set (ModelChart m b P)}
    (hB : IsCornerAtlas r B) {g : M → N} {f : N → P}
    (hg : CornerMapContDiffIn r A B g) (hf : CornerOrdinaryContDiff r B C f) :
    CornerOrdinaryContDiff r A C (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun a ha d hd x => ?_⟩
  obtain ⟨c, hc, hxc⟩ := hB.1 (g (a.2.symm x.val))
  let s := cornerDomain a c.2.source g
  let t := cornerDomain a d.source (f ∘ g)
  let G (y : Orthant n a.1) := c.2 (g (a.2.symm y))
  let F (y : Orthant k c.1) := (d (f (c.2.symm y))).val
  have hs : IsOpen s := chart_domain_open a c.2.open_source hg.1
  have hmaps : MapsTo G (s ∩ t) (cornerDomain c d.source f) :=
    fun _ hy => mem_chart_domain c hy.1.2 hy.2.2
  have hG : OrthantContDiffOn r s (fun y => (G y.val).val) := hg.2 a ha c hc
  have hG' : OrthantMapContDiffOn r (s ∩ t) (fun y => G y.val) :=
    extend_mono (f := fun y => (G y).val) (g := fun y => (G y).val)
      inter_subset_left (fun _ _ => rfl) hG
  have hF : OrthantContDiffOn r (cornerDomain c d.source f) (fun y => F y.val) :=
    hf.2 c hc d hd
  obtain ⟨U, hU, hxU, H, hH, hHeq⟩ := extend_comp hmaps hG' hF
    ⟨x.val, ⟨x.property.1, hxc⟩, x.property⟩
  obtain ⟨V, hV, hVs⟩ := isOpen_induced_iff.mp hs
  have hxV : x.val.val ∈ V := (Set.ext_iff.mp hVs x.val).mpr ⟨x.property.1, hxc⟩
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, H, hH.mono inter_subset_left, ?_⟩
  intro y hy
  have hys : y.val ∈ s := (Set.ext_iff.mp hVs y.val).mp hy.2
  have h := hHeq ⟨y.val, hys, y.property⟩ hy.1
  change H y.val.val = (d (f (c.2.symm (c.2 (g (a.2.symm y.val)))))).val at h
  rwa [c.2.left_inv hys.2] at h

theorem resolved_transverse : resolved_transverseType.{u,v} := by
  intro n m k b q M P _ _ S A hA B C f hf htrans
  cases n with
  | zero =>
    refine ⟨⟨continuous_iff_continuousAt.mpr fun x => (no_resolved_face_zero x).elim,
      fun a ha d hd x => (no_resolved_face_zero (a.2.symm x.val)).elim⟩,
      fun x => (no_resolved_face_zero x).elim⟩
  | succ n =>
    have hr : (1 : ℕ∞) ≤ ⊤ := le_top
    have hp := Geo06.ResolvedCornerBoundary.face_projection_contDiff hr hA
    refine ⟨corner_ordinary_comp hA hp hf, ?_⟩
    intro x hx a ha hxa d hd hxd e he hxe
    obtain ⟨c, hc, hxc, hlin⟩ := proj_lineality hr hA ha hxa
    have hchain := ordinary_derivative_comp hr a c d hp.1 hf.1
      (hp.2 a ha c hc) (hf.2 c hc d hd) hxa hxc hxd
    rw [hchain, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hlin]
    exact htrans x.1 hx c hc hxc d hd hxd e he hxe

private theorem face_active_above {n : ℕ} {k : Fin (n + 2)} (i : Fin (n + 1))
    (hi : i.val < k.val) {l : Fin (n + 1)} (hl : l = faceConstraintCount k)
    {x : Orthant (n + 1) k} {y : Orthant n l}
    (hxy : x.val = i.insertNth (0 : ℝ) y.val) (j : Fin n) :
    i.succAbove j ∈ activeCoordinates x ↔ j ∈ activeCoordinates y := by
  subst l
  rw [mem_active, mem_active, hxy, Fin.insertNth_apply_succAbove,
    succAbove_lt_constraint k i hi j]

private theorem face_modelDepth {n : ℕ} {k : Fin (n + 2)} (i : Fin (n + 1))
    (hi : i.val < k.val) {l : Fin (n + 1)} (hl : l = faceConstraintCount k)
    {x : Orthant (n + 1) k} {y : Orthant n l}
    (hxy : x.val = i.insertNth (0 : ℝ) y.val) :
    modelDepth x = modelDepth y + 1 := by
  classical
  let E : Fin n ↪ Fin (n + 1) := ⟨i.succAbove, fun _ _ h => (finSuccAboveEquiv i).injective (Subtype.ext h)⟩
  have hnot : i ∉ (activeCoordinates y).map E := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact i.succAbove_ne j hj
  have hactive : activeCoordinates x = insert i ((activeCoordinates y).map E) := by
    ext j
    refine Fin.succAboveCases i ?_ ?_ j
    · exact iff_of_true ((mem_active x i).mpr ⟨hi, by rw [hxy, Fin.insertNth_apply_same]⟩)
        (Finset.mem_insert_self _ _)
    · intro a
      rw [face_active_above i hi hl hxy a, Finset.mem_insert, or_iff_right (i.succAbove_ne a)]
      exact ⟨fun h => Finset.mem_map.mpr ⟨a, h, rfl⟩, fun h => by
        obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp h
        rwa [E.injective heq] at hb⟩
  simp [modelDepth, hactive, Finset.card_insert_of_notMem hnot]

private theorem face_inactivePositive {n : ℕ} {k : Fin (n + 2)} (i : Fin (n + 1))
    (hi : i.val < k.val) {l : Fin (n + 1)} (hl : l = faceConstraintCount k)
    {x x' : Orthant (n + 1) k} {y y' : Orthant n l}
    (hxy : x.val = i.insertNth (0 : ℝ) y.val)
    (hxy' : x'.val = i.insertNth (0 : ℝ) y'.val)
    (h : inactivePositive y y') : inactivePositive x x' := by
  subst l
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · intro _ h'
    exact (h' ((mem_active x i).mpr ⟨hi, by rw [hxy, Fin.insertNth_apply_same]⟩)).elim
  · intro a ha h'
    rw [hxy', Fin.insertNth_apply_succAbove]
    exact h a ((succAbove_lt_constraint k i hi a).mp ha)
      (fun ha' => h' ((face_active_above i hi rfl hxy a).mpr ha'))

private noncomputable def face_complement_equiv {n : ℕ} {k : Fin (n + 2)} (i : Fin (n + 1))
    (hi : i.val < k.val) {l : Fin (n + 1)} (hl : l = faceConstraintCount k)
    {x : Orthant (n + 1) k} {y : Orthant n l}
    (hxy : x.val = i.insertNth (0 : ℝ) y.val) :
    {j : Fin n // j ∉ activeCoordinates y} ≃ {j : Fin (n + 1) // j ∉ activeCoordinates x} :=
  Equiv.ofBijective
    (fun j => ⟨i.succAbove j.val, fun h => j.property ((face_active_above i hi hl hxy _).mp h)⟩)
    ⟨fun _ _ h => Subtype.ext (i.succAbove_right_injective
      (congrArg (fun v : {j : Fin (n + 1) // j ∉ activeCoordinates x} => v.val) h)),
      fun ⟨a, ha⟩ => by
        have hai : a ≠ i := fun he => ha ((mem_active x a).mpr
          ⟨he ▸ hi, by rw [he, hxy, Fin.insertNth_apply_same]⟩)
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hai
        refine ⟨⟨b, fun h => ha (hb ▸ (face_active_above i hi hl hxy _).mpr h)⟩,
          Subtype.ext hb⟩⟩

private def zeroOrthantChange {n m : ℕ} {k : Fin (n + 1)} {l : Fin (m + 1)}
    (h : n = m) (hk : k = 0) (hl : l = 0) : Orthant n k ≃ₜ Orthant m l := by
  subst k
  subst l
  subst m
  exact Homeomorph.refl _

private theorem zeroOrthantChange_apply {n m : ℕ} {k : Fin (n + 1)} {l : Fin (m + 1)}
    (h : n = m) (hk : k = 0) (hl : l = 0) (x : Orthant n k)
    (i : Fin n) (i' : Fin m) (hi : i.val = i'.val) :
    (zeroOrthantChange h hk hl x).val i' = x.val i := by
  subst k
  subst l
  subst m
  rw [Fin.ext hi]
  rfl

theorem resolved_projection_stratum : resolved_projection_stratumType.{u} := by
  classical
  intro n M _ r hr A hA j x
  cases n with
  | zero => exact (no_resolved_face_zero x.val).elim
  | succ n =>
    obtain ⟨c, hc, i, hi, e, he, hes, hxe, heval, heinv⟩ := faceChart_at x.val
    have hxeA := basic_mem_resolvedAtlas hA (show IsResolvedFaceChart A e from
      ⟨c, hc, i, hi, he, hes, heval⟩)
    have hR := resolvedAtlas_isAtlas hA
    have hsheet (y : ResolvedFaceSpace A) (hy : y ∈ e.2.source) :
        y ∈ faceSheet A c i univ := by rwa [← hes]
    have hfin (y : ResolvedFaceSpace A) (hy : y ∈ e.2.source) :
        (c.2 y.1).val = i.insertNth (0 : ℝ) (e.2 y).val := by
      have h := heinv (e.2 y) (e.2.map_source hy)
      rwa [e.2.left_inv hy] at h
    have hpval (y : Stratum (resolvedAtlas r A) j) (hy : y.val ∈ e.2.source) :
        depth A y.val.1 = j + 1 := by
      have hx1 := Geo06.CornerDepth.depth_eq_chart hr hA hc (hsheet y.val hy).2.1
      have hx2 := Geo06.CornerDepth.depth_eq_chart hr hR hxeA hy
      exact hx1.trans ((face_modelDepth i hi he (hfin y.val hy)).trans
        (congrArg (· + 1) (hx2.symm.trans y.property)))
    let p : Stratum A (j + 1) := ⟨x.val.1, hpval x hxe⟩
    refine ⟨p, rfl, ?_⟩
    have hcard : (activeCoordinates (e.2 x.val)).card = j :=
      (Geo06.CornerDepth.depth_eq_chart hr hR hxeA hxe).symm.trans x.property
    let E : Fin (n - j) ≃ {a : Fin n // a ∉ activeCoordinates (e.2 x.val)} :=
      (Fintype.equivFinOfCardEq (by
        calc
          Fintype.card {a : Fin n // a ∉ activeCoordinates (e.2 x.val)} =
              (activeCoordinates (e.2 x.val))ᶜ.card :=
            Fintype.card_of_subtype _ (by simp)
          _ = n - j := by simp [Finset.card_compl, hcard])).symm
    have hd : n - j = n + 1 - (j + 1) := by omega
    let T : Fin (n + 1 - (j + 1)) ≃ {a : Fin (n + 1) // a ∉ activeCoordinates (c.2 p.val)} :=
      ((finCongr hd.symm).trans E).trans (face_complement_equiv i hi he (hfin x.val hxe))
    obtain ⟨b, hb0, hbs, hxb, hb⟩ := Geo06.CornerDepth.exists_stratumChart hr hR hxeA x hxe E
    obtain ⟨a, ha0, has, hpa, ha⟩ :=
      Geo06.CornerDepth.exists_stratumChart hr hA hc p (hsheet x.val hxe).2.1 T
    let L := zeroOrthantChange hd hb0 ha0
    have hcoords (y : Stratum (resolvedAtlas r A) j) (hy : y ∈ b.2.source) :
        ∃ p' : Stratum A (j + 1), p'.val = faceProjection A y.val ∧
          p' ∈ a.2.source ∧ L (b.2 y) = a.2 p' := by
      have hy' := hy
      rw [hbs] at hy'
      let p' : Stratum A (j + 1) := ⟨y.val.1, hpval y hy'.1⟩
      have hp' : p' ∈ a.2.source := by
        rw [has]
        exact ⟨(hsheet y.val hy'.1).2.1,
          face_inactivePositive i hi he (hfin x.val hxe) (hfin y.val hy'.1) hy'.2⟩
      refine ⟨p', rfl, hp', Subtype.ext (funext fun a' => ?_)⟩
      rw [zeroOrthantChange_apply hd hb0 ha0 (b.2 y) (Fin.cast hd.symm a') a' rfl,
        hb y hy, ha p' hp']
      change (e.2 y.val).val (E (Fin.cast hd.symm a')).val =
        (c.2 y.val.1).val (i.succAbove (E (Fin.cast hd.symm a')).val)
      rw [hfin y.val hy'.1, Fin.insertNth_apply_succAbove]
    let H := (b.2.trans L.toOpenPartialHomeomorph).trans a.2.symm
    have hHsrc {y : Stratum (resolvedAtlas r A) j} (hy : y ∈ b.2.source) :
        y ∈ H.source := by
      obtain ⟨p', _, hp', hL⟩ := hcoords y hy
      refine ⟨⟨hy, trivial⟩, ?_⟩
      change L (b.2 y) ∈ a.2.target
      exact hL ▸ a.2.map_source hp'
    have hHmap {y : Stratum (resolvedAtlas r A) j} (hy : y ∈ b.2.source) :
        (H y).val = faceProjection A y.val ∧ a.2 (H y) = L (b.2 y) := by
      obtain ⟨p', hp, hp', hL⟩ := hcoords y hy
      have hm : H y = p' := by
        change a.2.symm (L (b.2 y)) = p'
        rw [hL, a.2.left_inv hp']
      rw [hm]
      exact ⟨hp, hL.symm⟩
    have hxH := hHsrc hxb
    have hpH : H x = p := Subtype.ext (hHmap hxb).1
    refine ⟨b, a, H.source, H.target, H,
      ⟨hb0, e, x, hxeA, hxe, E, hbs, hb⟩, ⟨ha0, c, p, hc, (hsheet x.val hxe).2.1, T, has, ha⟩,
      hxH, hpH ▸ H.map_source hxH, rfl, rfl, fun _ hy => hy.1.1, fun _ hy => hy.1, ?_⟩
    intro y hy
    have h := hHmap hy.1.1
    refine ⟨h.1, fun t t' ht => ?_⟩
    rw [h.2, zeroOrthantChange_apply hd hb0 ha0 (b.2 y) t t' ht]

private def keepLeading {n d : ℕ} (hd : d ≤ n) (x : Euclidean n) : Euclidean d :=
  fun i => x (Fin.castLE hd i)

private def insertLeading {n d : ℕ} (y : Euclidean d) : Euclidean n :=
  fun i => if h : i.val < d then y ⟨i.val, h⟩ else 0

private theorem contDiff_keepLeading {n d : ℕ} (hd : d ≤ n) (r : ℕ∞ω) :
    ContDiff ℝ r (keepLeading hd) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin n => ℝ) (Fin.castLE hd i)

private theorem contDiff_insertLeading {n d : ℕ} (r : ℕ∞ω) :
    ContDiff ℝ r (insertLeading : Euclidean d → Euclidean n) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i.val < d
  · simpa only [insertLeading, dite_eq_left hi] using
      (contDiff_apply ℝ (fun _ : Fin d => ℝ) ⟨i.val, hi⟩ : ContDiff ℝ r _)
  · simpa only [insertLeading, dite_eq_right hi] using
      (contDiff_const : ContDiff ℝ r (fun _ : Euclidean d => (0 : ℝ)))

private theorem keep_insertLeading {n d : ℕ} (hd : d ≤ n) (y : Euclidean d) :
    keepLeading hd (insertLeading (n := n) y) = y := by
  funext i
  simp [keepLeading, insertLeading, i.isLt]

private theorem insert_keepLeading {n d : ℕ} (hd : d ≤ n) {x : Euclidean n}
    (hx : ∀ i : Fin n, d ≤ i.val → x i = 0) :
    insertLeading (keepLeading hd x) = x := by
  funext i
  by_cases hi : i.val < d
  · simp [keepLeading, insertLeading, hi]
  · simp [insertLeading, hi, hx i (Nat.le_of_not_lt hi)]

private theorem slice_coord_formula {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (h : IsCornerSlice Z a b) {z : Z} (hz : z ∈ b.2.source) :
    insertLeading ((b.2 z).val) = (a.2 z.val).val := by
  obtain ⟨hd, _, hs, hzero, hcoord⟩ := h
  have hza : z.val ∈ a.2.source := by rwa [hs] at hz
  have heq : (b.2 z).val = keepLeading hd (a.2 z.val).val := funext (hcoord z hz)
  rw [heq, insert_keepLeading hd ((hzero z.val hza).mp z.property)]

private theorem slice_transition {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a a' : CornerChart n M} {b b' : CornerChart d Z} {r : ℕ∞}
    (h : IsCornerSlice Z a b) (h' : IsCornerSlice Z a' b')
    (hAA' : CornerCompatibleAt r a a') :
    OrthantMapContDiffOn r (b.2.symm.trans b'.2).source
      (fun z => (b.2.symm.trans b'.2) z.val) := by
  obtain ⟨hd', _, hs', _, hcoords'⟩ := h'
  have hcopy := h
  obtain ⟨_, _, hs, _, _⟩ := hcopy
  let t := b.2.symm.trans b'.2
  let T := a.2.symm.trans a'.2
  have hcoord (z : Orthant d b.1) (hz : z ∈ t.source) :
      (b.2.symm z).val ∈ a.2.source ∧ (b.2.symm z).val ∈ a'.2.source ∧
      insertLeading z.val = (a.2 (b.2.symm z).val).val := by
    have hza := b.2.map_target hz.1
    have hEq := slice_coord_formula h hza
    rw [b.2.right_inv hz.1] at hEq
    have hza' : b.2.symm z ∈ b'.2.source := hz.2
    exact ⟨by rwa [hs] at hza, by rwa [hs'] at hza', hEq⟩
  intro z
  obtain ⟨hz, hz', hzval⟩ := hcoord z.val z.property
  obtain ⟨U, hU, hzU, F, hF, hFeq⟩ := hAA'.1
    ⟨a.2 (b.2.symm z.val).val, mem_chart_domain (f := id) a hz hz'⟩
  let I : Euclidean d → Euclidean n := insertLeading
  let L := keepLeading hd'
  refine ⟨I ⁻¹' U, hU.preimage (contDiff_insertLeading (r : ℕ∞ω)).continuous, ?_,
    L ∘ F ∘ I, (contDiff_keepLeading hd' (r : ℕ∞ω)).comp_contDiffOn
      (hF.comp (contDiff_insertLeading (r : ℕ∞ω)).contDiffOn (fun _ hy => hy)), ?_⟩
  · change insertLeading z.val.val ∈ U
    rwa [hzval]
  · intro y hy
    obtain ⟨hya, hya', hyval⟩ := hcoord y.val y.property
    have hyU : (a.2 (b.2.symm y.val).val).val ∈ U := by
      change I y.val.val ∈ U at hy
      rwa [← hyval]
    have hs := hFeq ⟨a.2 (b.2.symm y.val).val, mem_chart_domain (f := id) a hya hya'⟩ hyU
    change F (a.2 (b.2.symm y.val).val).val =
      (a'.2 (a.2.symm (a.2 (b.2.symm y.val).val))).val at hs
    rw [a.2.left_inv hya] at hs
    change L (F (insertLeading y.val.val)) = (b'.2 (b.2.symm y.val)).val
    rw [hyval, hs]
    exact (funext (hcoords' _ y.property.2)).symm

open private symm_transition from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds

private theorem slice_atlas {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    (hSlices : ∀ z : Z, ∃ (a : CornerChart n M) (b : CornerChart d Z),
      z ∈ b.2.source ∧ a ∈ maximalExtensionAt r A ∧ IsCornerSlice Z a b) :
    IsCornerAtlas r {b : CornerChart d Z | ∃ a ∈ maximalExtensionAt r A, IsCornerSlice Z a b} := by
  let B := {b : CornerChart d Z | ∃ a ∈ maximalExtensionAt r A, IsCornerSlice Z a b}
  let hMax := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA).1.1
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨a, b, hz, ha, h⟩ := hSlices z
    exact ⟨b, ⟨a, ha, h⟩, hz⟩
  · rintro b ⟨a, ha, h⟩ b' ⟨a', ha', h'⟩
    refine ⟨slice_transition h h' (hMax.2 a ha a' ha'), ?_⟩
    rw [← symm_transition]
    exact slice_transition h' h (hMax.2 a' ha' a ha)

open private coordinate_of_cover from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

private theorem slice_inclusion_basic {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} {a e : CornerChart n M} {b : CornerChart d Z}
    (h : IsCornerSlice Z a b) (he : CornerCompatibleAt r a e) :
    OrthantMapContDiffOn r (cornerDomain b e.2.source (Subtype.val : Z → M))
      (fun z => e.2 (b.2.symm z.val).val) := by
  have hcopy := h
  obtain ⟨_, _, hs, _, _⟩ := hcopy
  let U := cornerDomain b e.2.source (Subtype.val : Z → M)
  have hdata (x : U) :
      (b.2.symm x.val).val ∈ a.2.source ∧
      insertLeading x.val.val = (a.2 (b.2.symm x.val).val).val := by
    have hx := b.2.map_target x.property.1
    have hE := slice_coord_formula h hx
    rw [b.2.right_inv x.property.1] at hE
    exact ⟨by rwa [hs] at hx, hE⟩
  intro x
  obtain ⟨V, hV, hxV, F, hF, hFeq⟩ := he.1 ⟨a.2 (b.2.symm x.val).val,
    mem_chart_domain (f := id) a (hdata x).1 x.property.2⟩
  let I : Euclidean d → Euclidean n := insertLeading
  have hI := contDiff_insertLeading (n := n) (d := d) (r : ℕ∞ω)
  refine ⟨I ⁻¹' V, hV.preimage hI.continuous, ?_, F ∘ I,
    hF.comp hI.contDiffOn (fun _ h => h), ?_⟩
  · change insertLeading x.val.val ∈ V
    rwa [(hdata x).2]
  · intro y hy
    change insertLeading y.val.val ∈ V at hy
    rw [(hdata y).2] at hy
    have ht := hFeq ⟨a.2 (b.2.symm y.val).val,
      mem_chart_domain (f := id) a (hdata y).1 y.property.2⟩ hy
    change F (a.2 (b.2.symm y.val).val).val =
      (e.2 (a.2.symm (a.2 (b.2.symm y.val).val))).val at ht
    change F (insertLeading y.val.val) = (e.2 (b.2.symm y.val).val).val
    rw [(hdata y).2]
    rwa [a.2.left_inv (hdata y).1] at ht

private theorem slice_model_depth {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (h : IsCornerSlice Z a b) {z : Z} (hz : z ∈ b.2.source) :
    modelDepth (b.2 z) = modelDepth (a.2 z.val) := by
  classical
  obtain ⟨hd, hcount, _, _, hcoord⟩ := h
  let E : Fin d ↪ Fin n := ⟨Fin.castLE hd, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  have hmem (i : Fin d) :
      i ∈ activeCoordinates (b.2 z) ↔ E i ∈ activeCoordinates (a.2 z.val) := by
    rw [mem_active, mem_active, hcoord z hz i]
    change (i.val < b.1.val ∧ _) ↔ (i.val < a.1.val ∧ _)
    rw [hcount]
    rfl
  have hset : (activeCoordinates (b.2 z)).map E = activeCoordinates (a.2 z.val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact (hmem j).mp hj
    · intro hi
      have hi' : i.val < d := ((mem_active (a.2 z.val) i).mp hi).1.trans_le
        (hcount.symm ▸ Nat.le_of_lt_succ b.1.isLt)
      let j : Fin d := ⟨i.val, hi'⟩
      have hej : E j = i := rfl
      exact Finset.mem_map.mpr ⟨j, (hmem j).mpr (hej.symm ▸ hi), hej⟩
  rw [modelDepth, modelDepth, ← hset, Finset.card_map]

private theorem embedded_subset_of_slices {n d : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    (hSlices : ∀ z : Z, ∃ (a : CornerChart n M) (b : CornerChart d Z),
      z ∈ b.2.source ∧ a ∈ maximalExtensionAt r A ∧ IsCornerSlice Z a b) :
    ∃ E : EmbeddedCornerSubset r A Z d,
      CornerMapContDiffIn r E.manifold.atlas (maximalExtensionAt r A) (Subtype.val : Z → M) ∧
      (∀ a ∈ maximalExtensionAt r A, ∀ b, IsCornerSlice Z a b → b ∈ E.manifold.atlas) ∧
      ∀ z : Z, depth E.manifold.atlas z = depth A z.val := by
  let B := {b : CornerChart d Z | ∃ a ∈ maximalExtensionAt r A, IsCornerSlice Z a b}
  have hB : IsCornerAtlas r B := slice_atlas hA hSlices
  have hBM := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hB
  let T : CornerManifoldAt r d Z := ⟨inferInstance, inferInstance, _, hBM.1⟩
  have hAM := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA
  have hI : CornerMapContDiffIn r T.atlas (maximalExtensionAt r A) (Subtype.val : Z → M) := by
    refine ⟨continuous_subtype_val, fun b hb e he => coordinate_of_cover hB.1 b hb e
      (Subtype.val : Z → M) ?_⟩
    rintro b' ⟨a, ha, h⟩
    exact slice_inclusion_basic h (hAM.1.1.2 a ha e he)
  have hS : ∀ z : Z, ∃ a : CornerChart n M, ∃ b ∈ T.atlas,
      z ∈ b.2.source ∧ (∀ e ∈ A, CornerCompatibleAt r a e) ∧ IsCornerSlice Z a b := by
    intro z
    obtain ⟨a, b, hz, ha, hs⟩ := hSlices z
    exact ⟨a, b, hBM.2 ⟨a, ha, hs⟩, hz, ha, hs⟩
  have hI' : CornerMapContDiffIn r T.atlas A (Subtype.val : Z → M) :=
    ⟨hI.1, fun c hc e he => hI.2 c hc e (hAM.2 he)⟩
  refine ⟨⟨T, hI', hS⟩, hI, fun a ha b h => hBM.2 ⟨a, ha, h⟩, ?_⟩
  intro z
  obtain ⟨a, b, hb, hz, ha, hs⟩ := hS z
  have hcopy := hs
  obtain ⟨_, _, hsource, _, _⟩ := hcopy
  have hza : z.val ∈ a.2.source := by rwa [hsource] at hz
  have hdepthA : depth (maximalExtensionAt r A) z.val = depth A z.val := by
    obtain ⟨c, hc, hzc⟩ := hA.1 z.val
    rw [Geo06.CornerDepth.depth_eq_chart hr hAM.1.1 (hAM.2 hc) hzc,
      Geo06.CornerDepth.depth_eq_chart hr hA hc hzc]
  rw [Geo06.CornerDepth.depth_eq_chart hr hBM.1.1 hb hz, ← hdepthA,
    Geo06.CornerDepth.depth_eq_chart hr hAM.1.1 ha hza]
  exact slice_model_depth hs hz

theorem codimension_le_remaining_dimension
    {n m c : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P}
    {A : Set (CornerChart n M)} {B : Set (ModelChart m b P)}
    {C : Set (ModelChart (m - c) q S)} (hA : IsCornerAtlas ⊤ A)
    (hB : IsAtlas B) (hC : IsAtlas C) (hc : c ≤ m) {f : M → P}
    (htrans : StratumwiseTransverse A B C f) {x : M} (hx : f x ∈ S) :
    c + depth A x ≤ n := by
  obtain ⟨a, ha, hxa⟩ := hA.1 x
  obtain ⟨b, hb, hxb⟩ := hB (f x)
  obtain ⟨e, he, hxe⟩ := hC ⟨f x, hx⟩
  let D := modelLineality (a.2 x)
  let L := (ordinaryChartDerivative a b f x).toLinearMap
  let J := (chartDerivative e b (Subtype.val : S → P) ⟨f x, hx⟩).toLinearMap
  have htop : D.map L ⊔ LinearMap.range J = ⊤ := htrans x hx a ha hxa b hb hxb e he hxe
  have rankE (d : ℕ) : Module.finrank ℝ (Euclidean d) = d := by
    simp [Euclidean, Module.finrank_fintype_fun_eq_card]
  have hd := D.finrank_quotient_add_finrank
  rw [rankE, Geo06.CornerDepth.model_lineality_codimension] at hd
  have hJ := J.finrank_range_le
  rw [rankE] at hJ
  have hL := Submodule.finrank_map_le L D
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (D.map L) (LinearMap.range J)
  rw [htop, finrank_top, rankE] at hsup
  rw [Geo06.CornerDepth.depth_eq_chart (show (1 : ℕ∞) ≤ ⊤ from le_top) hA ha hxa]
  omega

/-- Complete a surjective normal derivative by tangential coordinates while
keeping a prescribed independent family of boundary coordinates. -/
private theorem split_normal_linear {n j c : ℕ}
    (C : Euclidean n →L[ℝ] Euclidean j) (D : Euclidean n →L[ℝ] Euclidean c)
    (hC : Function.Surjective C)
    (hD : ∀ z : Euclidean c, ∃ x : Euclidean n, C x = 0 ∧ D x = z) :
    ∃ (V : Euclidean n →L[ℝ] Euclidean (n - (j + c))),
      j + (n - (j + c)) + c = n ∧ Function.Bijective (fun x => (C x, V x, D x)) := by
  let L := C.toLinearMap.prod D.toLinearMap
  have hL : Function.Surjective L := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hC a
    obtain ⟨y, hy, hy'⟩ := hD (b - D x)
    exact ⟨x + y, Prod.ext (by change C (x + y) = a; rw [map_add, hx, hy, add_zero])
      (by change D (x + y) = b; rw [map_add, hy', add_sub_cancel])⟩
  have hdim (m : ℕ) : Module.finrank ℝ (Euclidean m) = m := by
    simp [Euclidean, Module.finrank_fintype_fun_eq_card]
  have hker := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_prod, hdim, hdim, hdim] at hker
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hRL (p : Euclidean j × Euclidean c) : L (R p) = p :=
    DFunLike.congr_fun hR p
  let P : Euclidean n →ₗ[ℝ] L.ker := (LinearMap.id - R.comp L).codRestrict L.ker
    (fun x => by
      change L (x - R (L x)) = 0
      rw [map_sub, hRL, sub_self])
  let K : L.ker ≃ₗ[ℝ] Euclidean (n - (j + c)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim]; omega)
  let V := (K.toLinearMap.comp P).toContinuousLinearMap
  refine ⟨V, by omega, ?_, ?_⟩
  · intro x y hxy
    have hLX : L x = L y :=
      Prod.ext (congrArg (fun t : Euclidean j × Euclidean (n - (j + c)) × Euclidean c => t.1) hxy)
        (congrArg (fun t : Euclidean j × Euclidean (n - (j + c)) × Euclidean c => t.2.2) hxy)
    have hPX : P x = P y := K.injective (congrArg (fun t : Euclidean j × Euclidean (n - (j + c)) × Euclidean c => t.2.1) hxy)
    have hval : x - R (L x) = y - R (L y) := congrArg (fun x : L.ker => x.val) hPX
    rw [hLX] at hval
    exact sub_left_injective hval
  · rintro ⟨a, v, b⟩
    let w := K.symm v
    let x := R (a, b) + w.val
    have hw : L w.val = 0 := w.property
    have hLx : L x = (a, b) := by dsimp only [x]; rw [map_add, hRL, hw, add_zero]
    have hPx : P x = w := by
      apply Subtype.ext
      change x - R (L x) = w.val
      rw [hLx]
      exact add_sub_cancel_left _ _
    exact ⟨x, Prod.ext (congrArg (fun t : Euclidean j × Euclidean c => t.1) hLx)
      (Prod.ext (by change K (P x) = v; rw [hPx, K.apply_symm_apply])
        (congrArg (fun t : Euclidean j × Euclidean c => t.2) hLx))⟩

private def joinCoordinates {n m : ℕ} :
    (Euclidean n × Euclidean m) ≃ₗ[ℝ] Euclidean (n + m) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j))
  left_inv x := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Fin.append_left _ _ _
    · intro j
      exact Fin.append_right _ _ _
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left, Fin.append_right]
  map_smul' t x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left, Fin.append_right]

private def reindexCoordinates {n m : ℕ} (h : n = m) :
    Euclidean n ≃ₗ[ℝ] Euclidean m := by
  subst m
  exact LinearEquiv.refl _ _

private theorem reindexCoordinates_apply {n m : ℕ} (h : n = m) (x : Euclidean n)
    (i : Fin n) (i' : Fin m) (hi : i.val = i'.val) : reindexCoordinates h x i' = x i := by
  subst m
  rw [Fin.ext hi]
  rfl

private def joinSliceCoordinates {n j v c : ℕ} (hdim : j + v + c = n) :
    (Euclidean j × Euclidean v × Euclidean c) ≃ₗ[ℝ] Euclidean n :=
  ((LinearEquiv.prodAssoc ℝ (Euclidean j) (Euclidean v) (Euclidean c)).symm.trans
    ((joinCoordinates.prodCongr (LinearEquiv.refl ℝ (Euclidean c))).trans
      joinCoordinates)).trans (reindexCoordinates hdim)

private theorem joinSliceCoordinates_leading {n j v c : ℕ} (hdim : j + v + c = n)
    (x : Euclidean j × Euclidean v × Euclidean c) (i : Fin n) (hi : i.val < j) :
    joinSliceCoordinates hdim x i = x.1 ⟨i.val, hi⟩ := by
  rw [show joinSliceCoordinates hdim x i =
    reindexCoordinates hdim (Fin.append (Fin.append x.1 x.2.1) x.2.2) i from rfl,
    reindexCoordinates_apply hdim _ (Fin.castAdd c (Fin.castAdd v ⟨i.val, hi⟩)) i rfl,
    Fin.append_left, Fin.append_left]

private theorem joinSliceCoordinates_tail {n j v c : ℕ} (hdim : j + v + c = n)
    (x : Euclidean j × Euclidean v × Euclidean c) (i : Fin n) (hi : j + v ≤ i.val) :
    joinSliceCoordinates hdim x i = x.2.2 ⟨i.val - (j + v), by have := i.isLt; omega⟩ := by
  rw [show joinSliceCoordinates hdim x i =
    reindexCoordinates hdim (Fin.append (Fin.append x.1 x.2.1) x.2.2) i from rfl,
    reindexCoordinates_apply hdim _ (Fin.natAdd (j + v) ⟨i.val - (j + v), by
      have := i.isLt; omega⟩) i (by simp; omega), Fin.append_right]

private noncomputable def activeProjection {n j : ℕ} (I : Finset (Fin n))
    (e : Fin j ≃ I) : Euclidean n →L[ℝ] Euclidean j :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e i).val)

private theorem activeProjection_surjective {n j : ℕ} (I : Finset (Fin n)) (e : Fin j ≃ I) :
    Function.Surjective (activeProjection I e) := by
  classical
  intro x
  refine ⟨fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else 0, ?_⟩
  funext i
  change (if hi : (e i).val ∈ I then x (e.symm ⟨(e i).val, hi⟩) else 0) = x i
  rw [dite_eq_left (e i).property, e.symm_apply_apply]

private theorem activeProjection_eq_zero {n j : ℕ} {k : Fin (n + 1)} (x : Orthant n k)
    (e : Fin j ≃ activeCoordinates x) (v : Euclidean n) :
    activeProjection (activeCoordinates x) e v = 0 ↔ v ∈ modelLineality x := by
  constructor
  · intro h i hi h0
    have hm : i ∈ activeCoordinates x := (mem_active x i).2 ⟨hi, h0⟩
    have h' := congrFun h (e.symm ⟨i, hm⟩)
    change v (e (e.symm ⟨i, hm⟩)).val = 0 at h'
    rwa [e.apply_symm_apply] at h'
  · intro h
    funext i
    have hi := (mem_active x _).mp (e i).property
    exact h _ hi.1 hi.2

open private isOpen_positive center_positive active_subset from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth

/-- Straighten a regular level on a relatively open orthant patch. Every active
coordinate is carried to a corresponding constraint in the target patch. -/
theorem regular_orthant_level_coordinates {n c : ℕ} {k : Fin (n + 1)} {r : ℕ∞}
    (hr : 1 ≤ r) {U : Set (Orthant n k)} (hU : IsOpen U) {x : Orthant n k} (hx : x ∈ U)
    {W : Set (Euclidean n)} (hW : IsOpen W) (hxW : x.val ∈ W)
    (h : Euclidean n → Euclidean c) (hreg : ContDiffOn ℝ r h W)
    (hsurj : ∀ a : Euclidean c, ∃ v ∈ modelLineality x, fderiv ℝ h x.val v = a) :
    ∃ (l : Fin (n + 1)) (labels : Fin l.val ≃ activeCoordinates x),
      l.val ≤ n - c ∧
      ∃ e : OpenPartialHomeomorph (Orthant n k) (Orthant n l),
        x ∈ e.source ∧ e.source ⊆ U ∧ MapsTo Subtype.val e.source W ∧
        OrthantMapContDiffOn r e.source (fun z => e z.val) ∧
        OrthantMapContDiffOn r e.target (fun z => e.symm z.val) ∧
        ∀ z ∈ e.source,
          (∀ (i : Fin n) (hi : i.val < l.val), (e z).val i = z.val (labels ⟨i.val, hi⟩).val) ∧
          ((∀ i : Fin n, n - c ≤ i.val → (e z).val i = 0) ↔ h z.val = 0) := by
  classical
  let I := activeCoordinates x
  let j := I.card
  have hj : j ≤ n := by simpa [j] using Finset.card_le_univ I
  let l : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let labels : Fin j ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let C := activeProjection I labels
  let D := fderiv ℝ h x.val
  obtain ⟨V, hdim, hbij⟩ := split_normal_linear C D (activeProjection_surjective I labels)
    (fun a => by
      obtain ⟨v, hv, hval⟩ := hsurj a
      exact ⟨v, (activeProjection_eq_zero x labels v).mpr hv, hval⟩)
  let v := n - (j + c)
  have hjv : n - c = j + v := by dsimp [v]; omega
  let L := (joinSliceCoordinates hdim).toContinuousLinearEquiv
  let H : Euclidean n → Euclidean n := fun z => L (C z, V z, h z)
  have hH : ContDiffOn ℝ r H W :=
    L.toContinuousLinearMap.contDiff.comp_contDiffOn
      (C.contDiff.contDiffOn.prodMk (V.contDiff.contDiffOn.prodMk hreg))
  have hdiff := (hreg.contDiffAt (hW.mem_nhds hxW)).differentiableAt
    (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hder : HasFDerivAt H (L.toContinuousLinearMap.comp (C.prod (V.prod D))) x.val :=
    L.toContinuousLinearMap.hasFDerivAt.comp x.val
      (C.hasFDerivAt.prodMk (V.hasFDerivAt.prodMk hdiff.hasFDerivAt))
  have hlead (z : Euclidean n) (i : Fin n) (hi : i.val < j) :
      H z i = z (labels ⟨i.val, hi⟩).val :=
    joinSliceCoordinates_leading hdim (C z, V z, h z) i hi
  have htail (z : Euclidean n) (i : Fin n) (hi : j + v ≤ i.val) :
      H z i = h z ⟨i.val - (j + v), by have := i.isLt; omega⟩ :=
    joinSliceCoordinates_tail hdim (C z, V z, h z) i hi
  let G (z : Orthant n k) : Orthant n l :=
    ⟨H z.val, fun i hi => by
      rw [hlead z.val i hi]
      exact z.property _ ((mem_active x _).mp (labels ⟨i.val, hi⟩).property).1⟩
  let U' : Set (Orthant n k) :=
    (U ∩ Subtype.val ⁻¹' W) ∩ {z | inactivePositive x z}
  have hU' : IsOpen U' := (hU.inter (hW.preimage continuous_subtype_val)).inter
    ((isOpen_positive k I).preimage continuous_subtype_val)
  have hx' : x ∈ U' := ⟨⟨hx, hxW⟩, center_positive x⟩
  have hreg' : OrthantMapContDiffOn r U' (fun z => G z.val) :=
    fun z => ⟨W, hW, z.property.1.2, H, hH, fun _ _ => rfl⟩
  have hpos (z : Orthant n k) (hz : z ∈ U') (hdepth : 0 < modelDepth z) :
      0 < modelDepth (G z) := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hdepth
    have haI : a ∈ I := active_subset hz.2 ha
    let d := labels.symm ⟨a, haI⟩
    let i : Fin n := ⟨d.val, d.isLt.trans_le hj⟩
    have hi : i.val < l.val := d.isLt
    apply Finset.card_pos.mpr
    refine ⟨i, (mem_active (G z) i).mpr ⟨hi, ?_⟩⟩
    change H z.val i = 0
    rw [hlead z.val i hi]
    change z.val (labels (labels.symm ⟨a, haI⟩)).val = 0
    rw [labels.apply_symm_apply]
    exact ((mem_active z a).mp ha).2
  have hderG : orthantDerivative U' (fun z => (G z).val) x =
      L.toContinuousLinearMap.comp (C.prod (V.prod D)) :=
    (Geo06.CornerManifolds.orthantDerivative_eq_fderiv hU' hx' hW hxW hder.differentiableAt
      (fun _ _ _ => rfl)).trans hder.fderiv
  have hbij' : Function.Bijective (orthantDerivative U' (fun z => (G z).val) x) := by
    rw [hderG]
    exact L.bijective.comp hbij
  obtain ⟨e, he, _, heU, _, heq, hforward, hbackward, _⟩ :=
    Geo06.CornerInverseFunction.relative_inverse r hr hU' isOpen_univ G
      (fun _ _ => trivial) hreg' x hx'
      (Filter.mem_of_superset self_mem_nhdsWithin (fun z hz => hpos z hz)) hbij'
  refine ⟨l, labels, by change j ≤ n - c; omega, e, he,
    fun z hz => (heU hz).1.1, fun z hz => (heU hz).1.2, hforward, hbackward,
    fun z hz => ?_⟩
  rw [heq hz]
  refine ⟨hlead z.val, ?_⟩
  constructor
  · intro ht
    funext i
    let a : Fin n := ⟨j + v + i.val, by have := i.isLt; omega⟩
    have hzero := ht a (by change n - c ≤ j + v + i.val; omega)
    change H z.val a = 0 at hzero
    rw [htail z.val a (by change j + v ≤ j + v + i.val; omega)] at hzero
    have ha : (⟨a.val - (j + v), by dsimp [a]; have := i.isLt; omega⟩ : Fin c) = i := by
      apply Fin.ext
      change j + v + i.val - (j + v) = i.val
      omega
    rwa [ha] at hzero
  · intro hh i hi
    have hi' : j + v ≤ i.val := by omega
    change H z.val i = 0
    rw [htail z.val i hi', hh]
    rfl

/-- Restrict a straightened ambient chart to its actual zero slice. -/
private theorem slice_chart_of_zero_tail {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} (a : CornerChart n M) (hd : d ≤ n) (hk : a.1.val ≤ d)
    (hm : ∀ p ∈ a.2.source, p ∈ Z ↔ ∀ i : Fin n, d ≤ i.val → (a.2 p).val i = 0)
    (z : Z) (hz : z.val ∈ a.2.source) :
    ∃ b : CornerChart d Z, z ∈ b.2.source ∧ IsCornerSlice Z a b := by
  classical
  let k : Fin (d + 1) := ⟨a.1.val, Nat.lt_succ_of_le hk⟩
  let drop (y : Orthant n a.1) : Orthant d k :=
    ⟨keepLeading hd y.val, fun i hi => y.property (Fin.castLE hd i) hi⟩
  let ins (y : Orthant d k) : Orthant n a.1 :=
    ⟨insertLeading y.val, fun i hi => by
      have h : i.val < d := hi.trans_le hk
      simpa only [insertLeading, dite_eq_left h] using y.property ⟨i.val, h⟩ hi⟩
  have hdrop (y : Orthant d k) : drop (ins y) = y :=
    Subtype.ext (keep_insertLeading hd y.val)
  let U : Set Z := Subtype.val ⁻¹' a.2.source
  let V : Set (Orthant d k) := ins ⁻¹' a.2.target
  have hIns (y : Z) (hy : y ∈ U) : ins (drop (a.2 y.val)) = a.2 y.val :=
    Subtype.ext (insert_keepLeading hd ((hm y.val hy).mp y.property))
  let back (y : V) : Z :=
    ⟨a.2.symm (ins y.val),
      (hm _ (a.2.map_target y.property)).mpr (fun i hi => by
        rw [a.2.right_inv y.property]
        exact dite_eq_right (Nat.not_lt.mpr hi))⟩
  let backTotal (y : Orthant d k) : Z := if hy : y ∈ V then back ⟨y, hy⟩ else z
  have hback (y : V) : backTotal y.val = back y := dite_eq_left y.property
  have hInsCont : Continuous ins :=
    ((contDiff_insertLeading (0 : ℕ∞ω)).continuous.comp continuous_subtype_val).subtype_mk _
  have hDropCont : Continuous drop :=
    ((contDiff_keepLeading hd (0 : ℕ∞ω)).continuous.comp continuous_subtype_val).subtype_mk _
  let b : CornerChart d Z := ⟨k, {
    toFun := fun y => drop (a.2 y.val)
    invFun := backTotal
    source := U
    target := V
    map_source' := fun y hy => by
      change ins (drop (a.2 y.val)) ∈ a.2.target
      rw [hIns y hy]
      exact a.2.map_source hy
    map_target' := fun y hy => by
      rw [hback ⟨y, hy⟩]
      exact a.2.map_target hy
    left_inv' := fun y hy => by
      have hy' : drop (a.2 y.val) ∈ V := by
        change ins (drop (a.2 y.val)) ∈ a.2.target
        rw [hIns y hy]
        exact a.2.map_source hy
      rw [hback ⟨_, hy'⟩]
      apply Subtype.ext
      change a.2.symm (ins (drop (a.2 y.val))) = y.val
      rw [hIns y hy, a.2.left_inv hy]
    right_inv' := fun y hy => by
      rw [hback ⟨y, hy⟩]
      change drop (a.2 (a.2.symm (ins y))) = y
      rw [a.2.right_inv hy, hdrop]
    open_source := a.2.open_source.preimage continuous_subtype_val
    open_target := a.2.open_target.preimage hInsCont
    continuousOn_toFun := hDropCont.comp_continuousOn
      (a.2.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy))
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun y : V => backTotal y.val)
      simp only [hback]
      apply Continuous.subtype_mk
      exact a.2.continuousOn_symm.comp_continuous (hInsCont.comp continuous_subtype_val)
        (fun y => y.property)
  }⟩
  exact ⟨b, hz, hd, rfl, rfl, hm, fun _ _ _ => rfl⟩

open _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.FiniteRegularity (chartDerivative_comp coordinateDerivative_eq)
open Specs.Geo06.EmbeddedSubmanifoldSlices (CompatibleChartValue normalCoordinatesValue)
open private atlas_mono normalLinear standardChart mem_full_slice_iff slice_preimage_iff
  normal_chart_surjective normal_coordinate_germ
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

private theorem normal_annihilates_inclusion {k m : ℕ} {P : Type v} [TopologicalSpace P]
    {S : Set P} {b q : ModelKind} {r : ℕ∞} (hr : 1 ≤ r)
    {d : ModelChart m .euclidean P} {e : ModelChart m b P} {s : ModelChart k q S}
    (hkm : k ≤ m) (p : S) (hps : p ∈ s.source) (hpd : p.val ∈ d.source)
    (hS : _root_.SmoothManifolds.SliceData.IsSliceChart S k .euclidean d)
    (hInc : ChartContDiffAt r s e (Subtype.val : S → P) p)
    (hChange : ChartContDiffAt r e d id p.val) :
    let g : P → Euclidean (m - k) := fun y => normalCoordinatesValue hkm (d y).val
    (chartDerivative e (standardChart (m - k)) g p.val).comp
      (chartDerivative s e (Subtype.val : S → P) p) = 0 := by
  let g : P → Euclidean (m - k) := fun y => normalCoordinatesValue hkm (d y).val
  have hg := _root_.SmoothManifolds.LocalCoordinateExtension.comp
    (normal_coordinate_germ hkm r d p.val) hChange
  have hcomp := chartDerivative_comp r hr s e (standardChart (m - k))
    (Subtype.val : S → P) g p hps continuous_subtype_val.continuousAt hInc hg
  have hzero : chartDerivative s (standardChart (m - k)) (g ∘ Subtype.val) p = 0 := by
    apply coordinateDerivative_eq s _ p hps
    refine ⟨fun _ => 0, hasFDerivAt_const 0 _, ?_⟩
    filter_upwards [(d.open_source.preimage continuous_subtype_val).mem_nhds hpd] with y hy
    change 0 = g y.val
    exact ((mem_full_slice_iff hkm _).mp ((slice_preimage_iff hS hy).mp y.property)).symm
  exact hcomp.symm.trans hzero

private theorem normal_extension {n k m : ℕ} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P]
    {S : Set P} {b q : ModelKind} {r : ℕ∞} (hr : 1 ≤ r) (hkm : k ≤ m)
    {A : Set (CornerChart n M)} {B : Set (ModelChart m b P)} {C : Set (ModelChart k q S)}
    (hB : IsContDiffAtlas r B) (hC : IsContDiffAtlas r C)
    {f : M → P} (hf : CornerOrdinaryContDiff ⊤ A B f)
    (hInc : Specs.Geo06.ManifoldMapClasses.IsContDiffEmbeddedInclusionValue C B r)
    (htrans : StratumwiseTransverse A B C f)
    {a : CornerChart n M} (ha : a ∈ A) {x : M} (hxa : x ∈ a.2.source)
    (hx : f x ∈ S) {d : ModelChart m .euclidean P} (hxd : f x ∈ d.source)
    (hd : CompatibleChartValue r B d)
    (hSlice : _root_.SmoothManifolds.SliceData.IsSliceChart S k .euclidean d)
    (b' : ModelChart m b P) (hb : b' ∈ B) (hxb : f x ∈ b'.source)
    (s : ModelChart k q S) (hs : s ∈ C) (hxs : (⟨f x, hx⟩ : S) ∈ s.source) :
    ∃ (U : Set (Orthant n a.1)) (W : Set (Euclidean n)) (H : Euclidean n → Euclidean (m - k)),
      IsOpen U ∧ IsOpen W ∧ a.2 x ∈ U ∧ (a.2 x).val ∈ W ∧
      U ⊆ a.2.target ∧ (∀ y ∈ U, y.val ∈ W) ∧ ContDiffOn ℝ r H W ∧
      (∀ y ∈ U, f (a.2.symm y) ∈ S ↔ H y.val = 0) ∧
      (∀ z : Euclidean (m - k), ∃ v ∈ modelLineality (a.2 x),
        fderiv ℝ H (a.2 x).val v = z) ∧
      ∀ v : Euclidean n, fderiv ℝ H (a.2 x).val v = 0 ↔
        ordinaryChartDerivative a b' f x v ∈
          LinearMap.range (chartDerivative s b' (Subtype.val : S → P) ⟨f x, hx⟩).toLinearMap := by
  let g : P → Euclidean (m - k) := fun y => normalCoordinatesValue hkm (d y).val
  let J := chartDerivative s b' (Subtype.val : S → P) ⟨f x, hx⟩
  let L := ordinaryChartDerivative a b' f x
  let K := chartDerivative b' (standardChart (m - k)) g (f x)
  have hsmooth := (hInc.2 ⟨f x, hx⟩).2 s hs b' hb hxs hxb
  have hchange := (hd b' hb (f x) hxd hxb).2
  have hK : Function.Surjective K := normal_chart_surjective hkm hr hd hxd hb hxb
  have hKJ : K.comp J = 0 := normal_annihilates_inclusion hr hkm ⟨f x, hx⟩ hxs hxd
    hSlice hsmooth hchange
  have hJ : Function.Injective J := by
    have hB₁ := atlas_mono hB hr
    have hC₁ := atlas_mono hC hr
    have hsm : ManifoldContDiffAt 1 C B (Subtype.val : S → P) ⟨f x, hx⟩ :=
      ⟨continuous_subtype_val.continuousAt, fun s hs b hb hps hpb =>
        _root_.SmoothManifolds.LocalCoordinateExtension.of_le
          ((hInc.2 ⟨f x, hx⟩).2 s hs b hb hps hpb) hr⟩
    exact (Geo06.ManifoldMapClasses.chart_invariants hC₁ hB₁ (Subtype.val : S → P)
      ⟨f x, hx⟩ hsm s b' hs hb hxs hxb).2.1.mp (hInc.1.1 ⟨f x, hx⟩)
  have hdim (d : ℕ) : Module.finrank ℝ (Euclidean d) = d := by
    simp [Euclidean, Module.finrank_fintype_fun_eq_card]
  have hker : LinearMap.ker K.toLinearMap = LinearMap.range J.toLinearMap := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hKJ z)
    · have h₂ := K.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hK, finrank_top, hdim, hdim] at h₂
      rw [LinearMap.finrank_range_of_inj hJ, hdim]
      omega
  obtain ⟨T, hT, hxT, F, hF, hFeq⟩ := hf.2 a ha b' hb
    ⟨a.2 x, mem_chart_domain a hxa hxb⟩
  have hFa : F (a.2 x).val = (b' (f x)).val := by
    have hEq := hFeq ⟨a.2 x, mem_chart_domain a hxa hxb⟩ hxT
    change F (a.2 x).val = (b' (f (a.2.symm (a.2 x)))).val at hEq
    simpa only [a.2.left_inv hxa] using hEq
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ :=
    (_root_.SmoothManifolds.LocalCoordinateExtension.comp
      (normal_coordinate_germ hkm r d (f x)) hchange :
      ChartContDiffAt r b' (standardChart (m - k)) g (f x))
  have hGeq' : (fun y => G (b' y).val) =ᶠ[𝓝 (f x)] g := hGeq
  obtain ⟨O, hOeq, hO, hxO⟩ := eventually_nhds_iff.mp hGeq'
  let W := T ∩ F ⁻¹' V
  let H := G ∘ F
  let U := cornerDomain a (b'.source ∩ (d.source ∩ O)) f ∩ Subtype.val ⁻¹' W
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hT hV
  have hU : IsOpen U := (chart_domain_open a
    (b'.open_source.inter (d.open_source.inter hO)) hf.1).inter
      (hW.preimage continuous_subtype_val)
  have hxW : (a.2 x).val ∈ W := ⟨hxT, by change F (a.2 x).val ∈ V; rwa [hFa]⟩
  have hxU : a.2 x ∈ U := ⟨mem_chart_domain a hxa ⟨hxb, hxd, hxO⟩, hxW⟩
  have hFd : DifferentiableAt ℝ F (a.2 x).val :=
    (hF.contDiffAt (hT.mem_nhds hxT)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G (b' (f x)).val :=
    (hG.contDiffAt (hV.mem_nhds hxV)).differentiableAt
      (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hLeq : L = fderiv ℝ F (a.2 x).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv
      (chart_domain_open a b'.open_source hf.1) (mem_chart_domain a hxa hxb) hT hxT hFd
      (fun y hy hyT => hFeq ⟨y, hy⟩ hyT)
  have hKeq : K = fderiv ℝ G (b' (f x)).val :=
    coordinateDerivative_eq b' _ (f x) hxb _ ⟨G, hGd.hasFDerivAt, hGeq⟩
  have hHderiv : fderiv ℝ H (a.2 x).val = K.comp L := by
    have hGd' : DifferentiableAt ℝ G (F (a.2 x).val) := hFa ▸ hGd
    rw [fderiv_comp _ hGd' hFd, hFa, hKeq, hLeq]
  refine ⟨U, W, H, hU, hW, hxU, hxW, fun _ hy => hy.1.1, fun _ hy => hy.2,
    hG.comp ((hF.of_le (by exact_mod_cast (show r ≤ (⊤ : ℕ∞) from le_top))).mono
      inter_subset_left) inter_subset_right, ?_, ?_, ?_⟩
  · intro y hy
    have hFy := hFeq ⟨y, hy.1.1, hy.1.2.1⟩ hy.2.1
    change F y.val = (b' (f (a.2.symm y))).val at hFy
    change f (a.2.symm y) ∈ S ↔ G (F y.val) = 0
    have he := hOeq _ hy.1.2.2.2
    change G (b' (f (a.2.symm y))).val = g (f (a.2.symm y)) at he
    rw [hFy, he]
    exact (slice_preimage_iff hSlice hy.1.2.2.1).trans (mem_full_slice_iff hkm _)
  · intro y
    obtain ⟨z, hz⟩ := hK y
    have htop : Submodule.map L.toLinearMap (modelLineality (a.2 x)) ⊔
        LinearMap.range J.toLinearMap = ⊤ := htrans x hx a ha hxa b' hb hxb s hs hxs
    have hz' : z ∈ Submodule.map L.toLinearMap (modelLineality (a.2 x)) ⊔
        LinearMap.range J.toLinearMap := htop ▸ trivial
    obtain ⟨u, ⟨v, hv, rfl⟩, w, ⟨t, rfl⟩, heq⟩ := Submodule.mem_sup.mp hz'
    have hzero : K (J t) = 0 := DFunLike.congr_fun hKJ t
    refine ⟨v, hv, ?_⟩
    rw [hHderiv]
    change K (L v) = y
    rw [← hz, ← heq]
    change K (L v) = K (L v + J t)
    rw [map_add, hzero, add_zero]

  · intro v
    rw [hHderiv]
    change K (L v) = 0 ↔ L v ∈ LinearMap.range J.toLinearMap
    rw [← hker, LinearMap.mem_ker]
    rfl

private theorem extend_orthant_le {n m : ℕ} {k : Fin (n + 1)} {l : Fin (m + 1)}
    {r s : ℕ∞} (hrs : r ≤ s)
    {U : Set (Orthant n k)} {f : U → Orthant m l} (h : OrthantMapContDiffOn s U f) :
    OrthantMapContDiffOn r U f := by
  intro x
  obtain ⟨V, hV, hx, F, hF, hEq⟩ := h x
  exact ⟨V, hV, hx, F, hF.of_le (by exact_mod_cast hrs), hEq⟩

private theorem orthant_transition_comp {n j m : ℕ}
    {k : Fin (n + 1)} {l : Fin (j + 1)} {i : Fin (m + 1)} {r : ℕ∞}
    (a : OpenPartialHomeomorph (Orthant n k) (Orthant j l))
    (b : OpenPartialHomeomorph (Orthant j l) (Orthant m i))
    (ha : OrthantMapContDiffOn r a.source (fun z => a z.val))
    (hb : OrthantMapContDiffOn r b.source (fun z => b z.val)) :
    OrthantMapContDiffOn r (a.trans b).source (fun z => (a.trans b) z.val) := by
  have ha' : OrthantContDiffOn r a.source (fun z => (a z.val).val) := ha
  have hmaps : MapsTo a (a.trans b).source b.source := fun _ hy => hy.2
  have hA : OrthantMapContDiffOn r (a.trans b).source (fun z => a z.val) :=
    extend_mono (f := fun z => (a z).val) (g := fun z => (a z).val)
      (fun _ hy => hy.1) (fun _ _ => rfl) ha'
  exact extend_comp (g := fun z => (b z).val) hmaps hA hb

private theorem composed_chart_compatible {n : ℕ} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    {a : CornerChart n M} (ha : a ∈ A) {l : Fin (n + 1)}
    (E : OpenPartialHomeomorph (Orthant n a.1) (Orthant n l))
    (hE : OrthantMapContDiffOn r E.source (fun z => E z.val))
    (hE' : OrthantMapContDiffOn r E.target (fun z => E.symm z.val)) :
    (⟨l, a.2.trans E⟩ : CornerChart n M) ∈ maximalExtensionAt r A := by
  intro b hb
  constructor
  · change OrthantMapContDiffOn r ((a.2.trans E).symm.trans b.2).source
      (fun z => ((a.2.trans E).symm.trans b.2) z.val)
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact orthant_transition_comp _ _ hE' (hA.2 a ha b hb).1
  · change OrthantMapContDiffOn r ((a.2.trans E).symm.trans b.2).symm.source
      (fun z => ((a.2.trans E).symm.trans b.2).symm z.val)
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      ← OpenPartialHomeomorph.trans_assoc]
    rw [← symm_transition]
    exact orthant_transition_comp _ _ (hA.2 a ha b hb).2 hE

open private interior_of_empty_boundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddedInclusionValue)

private theorem exists_transverse_slice {n m c : ℕ} {b q : ModelKind}
    {M : Type u} {P : Type v} [TopologicalSpace M] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r) (hc : c ≤ m)
    {A : Set (CornerChart n M)} {S : Set P}
    {B : Set (ModelChart m b P)} {C : Set (ModelChart (m - c) q S)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsContDiffAtlas ⊤ B) (hC : IsContDiffAtlas r C)
    (hPB : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    (hSB : mixedIntrinsicBoundaryValue (asMixed C) = ∅)
    (hincl : IsContDiffEmbeddedInclusionValue C B r)
    {f : M → P} (hf : CornerOrdinaryContDiff ⊤ A B f)
    (htrans : StratumwiseTransverse A B C f) (z : f ⁻¹' S) :
    ∃ (a : CornerChart n M) (e : CornerChart (n - c) (f ⁻¹' S)),
      z ∈ e.2.source ∧ a ∈ maximalExtensionAt r A ∧ IsCornerSlice (f ⁻¹' S) a e := by
  let p : S := ⟨f z.val, z.property⟩
  have hBr := atlas_mono hB (show r ≤ ⊤ from le_top)
  obtain ⟨d, hd, hxd, hs⟩ := Geo06.EmbeddedSubmanifoldSlices.interior_slice r hr hC hBr hPB
    (Subtype.val : S → P) hincl p (interior_of_empty_boundary hC hSB p)
  have hRange : range (Subtype.val : S → P) = S := Subtype.range_coe
  rw [hRange] at hs
  obtain ⟨a, ha, hza⟩ := hA.1 z.val
  have hmc : m - c ≤ m := Nat.sub_le _ _
  obtain ⟨b', hb, hxb⟩ := hB.1 (f z.val)
  obtain ⟨s, hs', hxs⟩ := hC.1 p
  obtain ⟨U, W, H, hU, hW, hxU, hxW, hUsub, _, hH, hzero, hHs, _⟩ :=
    normal_extension hr hmc hBr hC hf hincl htrans ha hza z.property hxd hd hs b' hb hxb s hs' hxs
  have hdim : m - (m - c) = c := by omega
  obtain ⟨l, _, hl, E, hxE, hEU, _, hE, hE', hEform⟩ :=
    regular_orthant_level_coordinates hr hU hxU hW hxW H hH hHs
  rw [hdim] at hl
  let a' : CornerChart n M := ⟨l, a.2.trans E⟩
  have ha' : a' ∈ maximalExtensionAt r A :=
    composed_chart_compatible (Geo06.CornerManifolds.isCornerAtlas_of_le le_top hA) ha E hE hE'
  have hSlice (y : M) (hy : y ∈ a'.2.source) :
      y ∈ f ⁻¹' S ↔ ∀ i : Fin n, n - c ≤ i.val → (a'.2 y).val i = 0 := by
    have h := hzero (a.2 y) (hEU hy.2)
    rw [a.2.left_inv hy.1] at h
    have hf := (hEform _ hy.2).2
    rw (occs := .pos [1]) [hdim] at hf
    exact h.trans hf.symm
  obtain ⟨e, he, hpair⟩ := slice_chart_of_zero_tail a' (Nat.sub_le _ _) hl hSlice z ⟨hza, hxE⟩
  exact ⟨a', e, he, ha', hpair⟩

private noncomputable def insertLeadingLinear {n d : ℕ} :
    Euclidean d →L[ℝ] Euclidean n :=
  LinearMap.toContinuousLinearMap {
    toFun := insertLeading
    map_add' := fun x y => by
      funext i
      by_cases hi : i.val < d <;> simp [insertLeading, hi]
    map_smul' := fun t y => by
      funext i
      by_cases hi : i.val < d <;> simp [insertLeading, hi] }

private theorem slice_inclusion_derivative {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (h : IsCornerSlice Z a b) {z : Z} (hz : z ∈ b.2.source) :
    cornerChartDerivative b a (Subtype.val : Z → M) z = insertLeadingLinear := by
  have hcopy := h
  obtain ⟨_, _, hsource, _, _⟩ := hcopy
  have hza : z.val ∈ a.2.source := by rwa [hsource] at hz
  rw [cornerChartDerivative, Geo06.CornerManifolds.orthantDerivative_eq_fderiv
    (g := insertLeadingLinear)
    (chart_domain_open b a.2.open_source continuous_subtype_val)
    (mem_chart_domain b hz hza) isOpen_univ (mem_univ _) insertLeadingLinear.differentiableAt
      (fun y hy _ => ?_), insertLeadingLinear.hasFDerivAt.fderiv]
  have hys : b.2.symm y ∈ b.2.source := b.2.map_target hy.1
  have hy' := slice_coord_formula h hys
  rwa [b.2.right_inv hy.1] at hy'

private theorem all_slice_inclusion_injective {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    (E : EmbeddedCornerSubset r A Z d)
    (hI : CornerMapContDiffIn r E.manifold.atlas (maximalExtensionAt r A) (Subtype.val : Z → M))
    {z : Z} {e : CornerChart d Z} (he : e ∈ E.manifold.atlas) (hez : z ∈ e.2.source)
    {a : CornerChart n M} (ha : a ∈ A) (haz : z.val ∈ a.2.source) :
    Function.Injective (cornerChartDerivative e a (Subtype.val : Z → M) z) := by
  have hA' := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA
  have hD := E.manifold.maximal.1
  obtain ⟨b, g, hg, hzg, hb, hslice⟩ := E.slices z
  have hcopy := hslice
  obtain ⟨hd, _, hsource, _, _⟩ := hcopy
  have hzb : z.val ∈ b.2.source := by rwa [hsource] at hzg
  have ht := coordinate_derivative_comp hr e g b.2.source b.2.open_source (fun p => (b.2 p).val)
    (g := id) (f := (Subtype.val : Z → M)) continuous_id continuous_subtype_val
    (hD.2 e he g hg).1 (hI.2 g hg b hb) hez hzg hzb
  have ht' := coordinate_derivative_comp hr e b a.2.source a.2.open_source
    (fun p => (a.2 p).val) (g := (Subtype.val : Z → M)) (f := id)
    continuous_subtype_val continuous_id (hI.2 e he b hb)
    (hA'.1.1.2 b hb a (hA'.2 ha)).1 hez hzb haz
  change cornerChartDerivative e b (Subtype.val : Z → M) z =
    (cornerChartDerivative g b (Subtype.val : Z → M) z).comp (transitionDerivative e g z) at ht
  change cornerChartDerivative e a (Subtype.val : Z → M) z =
    (transitionDerivative b a z.val).comp (cornerChartDerivative e b (Subtype.val : Z → M) z)
    at ht'
  obtain ⟨L, hL, _, _⟩ := Geo06.CornerDepth.transition_cone hr hD he hg hez hzg
  obtain ⟨R, hR, _, _⟩ := Geo06.CornerDepth.transition_cone hr hA'.1.1 hb (hA'.2 ha) hzb haz
  rw [ht', ht, slice_inclusion_derivative hslice hzg, ← hL, ← hR]
  have hIns : Function.Injective (insertLeadingLinear (n := n) (d := d)) := by
    intro v w hv
    exact (keep_insertLeading hd v).symm.trans
      ((congrArg (keepLeading hd) hv).trans (keep_insertLeading hd w))
  exact R.injective.comp (hIns.comp L.injective)

private theorem derivative_zero_on_preimage {n d k : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {e : CornerChart d Z} {r : ℕ∞} (hr : 1 ≤ r)
    {z : Z} (he : z ∈ e.2.source) (ha : z.val ∈ a.2.source)
    (hI : OrthantMapContDiffOn r (cornerDomain e a.2.source (Subtype.val : Z → M))
      (fun z => a.2 (e.2.symm z.val).val))
    {U : Set (Orthant n a.1)} (hU : IsOpen U) (hxU : a.2 z.val ∈ U)
    {H : Euclidean n → Euclidean k} (hH : DifferentiableAt ℝ H (a.2 z.val).val)
    (hzero : ∀ y ∈ U, a.2.symm y ∈ Z → H y.val = 0) :
    (fderiv ℝ H (a.2 z.val).val).comp (cornerChartDerivative e a (Subtype.val : Z → M) z) = 0 := by
  let V := a.2.source ∩ a.2 ⁻¹' U
  let v := cornerDomain e V (Subtype.val : Z → M)
  let s := cornerDomain e a.2.source (Subtype.val : Z → M)
  have hv : IsOpen v := chart_domain_open e (a.2.isOpen_inter_preimage hU) continuous_subtype_val
  have hs : IsOpen s := chart_domain_open e a.2.open_source continuous_subtype_val
  have hxv : e.2 z ∈ v := mem_chart_domain e he ⟨ha, hxU⟩
  have hxs : e.2 z ∈ s := mem_chart_domain e he ha
  obtain ⟨W, hW, hxW, F, hF, hFeq⟩ := hI ⟨e.2 z, hxs⟩
  have hFd : DifferentiableAt ℝ F (e.2 z).val :=
    (hF.contDiffAt (hW.mem_nhds hxW)).differentiableAt
      (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  have hFa : F (e.2 z).val = (a.2 z.val).val := by
    have h := hFeq ⟨e.2 z, hxs⟩ hxW
    change F (e.2 z).val = (a.2 (e.2.symm (e.2 z)).val).val at h
    simpa only [e.2.left_inv he] using h
  have hHd : DifferentiableAt ℝ H (F (e.2 z).val) := hFa ▸ hH
  have hFderiv : cornerChartDerivative e a (Subtype.val : Z → M) z = fderiv ℝ F (e.2 z).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hxs hW hxW hFd
      (fun y hy hyW => hFeq ⟨y, hy⟩ hyW)
  have hzero' : orthantDerivative v (fun _ => (0 : Euclidean k)) (e.2 z) =
      fderiv ℝ (H ∘ F) (e.2 z).val := by
    apply Geo06.CornerManifolds.orthantDerivative_eq_fderiv hv hxv hW hxW
      (hHd.comp (e.2 z).val hFd)
    intro y hy hyW
    have hEq := hFeq ⟨y, hy.1, hy.2.1⟩ hyW
    change F y.val = (a.2 (e.2.symm y).val).val at hEq
    change H (F y.val) = 0
    rw [hEq]
    apply hzero _ hy.2.2
    rw [a.2.left_inv hy.2.1]
    exact (e.2.symm y).property
  have hzero'' : orthantDerivative v (fun _ => (0 : Euclidean k)) (e.2 z) = 0 :=
    (Geo06.CornerManifolds.orthantDerivative_eq_fderiv hv hxv isOpen_univ (mem_univ _)
      (differentiableAt_const (0 : Euclidean k)) (fun _ _ _ => rfl)).trans (hasFDerivAt_const (0 : Euclidean k) (e.2 z).val).fderiv
  rw [fderiv_comp _ hHd hFd, hFa, ← hFderiv, hzero''] at hzero'
  exact hzero'.symm

private theorem transverse_preimage_tangent {n m c : ℕ} {b q : ModelKind}
    {M : Type u} {P : Type v} [TopologicalSpace M] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r) (hc : c ≤ m)
    {A : Set (CornerChart n M)} {S : Set P}
    {B : Set (ModelChart m b P)} {C : Set (ModelChart (m - c) q S)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsContDiffAtlas ⊤ B) (hC : IsContDiffAtlas r C)
    (hPB : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    (hSB : mixedIntrinsicBoundaryValue (asMixed C) = ∅)
    (hincl : IsContDiffEmbeddedInclusionValue C B r)
    {f : M → P} (hf : CornerOrdinaryContDiff ⊤ A B f)
    (htrans : StratumwiseTransverse A B C f) (E : EmbeddedCornerSubset r A (f ⁻¹' S) (n - c))
    (hI : CornerMapContDiffIn r E.manifold.atlas (maximalExtensionAt r A)
      (Subtype.val : (f ⁻¹' S) → M)) :
    HasPreimageTangent f A B C E.manifold.atlas := by
  intro z e he hze a ha hza b' hb' hxb s hs hxs
  dsimp only
  have hAr := Geo06.CornerManifolds.isCornerAtlas_of_le (show r ≤ ⊤ from le_top) hA
  have hBr := atlas_mono hB (show r ≤ ⊤ from le_top)
  have hInj := all_slice_inclusion_injective hr hAr E hI he hze ha hza
  refine ⟨hInj, ?_⟩
  let p : S := ⟨f z.val, z.property⟩
  obtain ⟨d, hd, hxd, hs'⟩ := Geo06.EmbeddedSubmanifoldSlices.interior_slice r hr hC hBr hPB
    (Subtype.val : S → P) hincl p (interior_of_empty_boundary hC hSB p)
  rw [show range (Subtype.val : S → P) = S from Subtype.range_coe] at hs'
  obtain ⟨U, W, H, hU, hW, hxU, hxW, hUt, _, hH, hzero, hsurj, hkernel⟩ :=
    normal_extension hr (Nat.sub_le _ _) hBr hC hf hincl htrans ha hza z.property hxd
      hd hs' b' hb' hxb s hs hxs
  have hHd : DifferentiableAt ℝ H (a.2 z.val).val :=
    (hH.contDiffAt (hW.mem_nhds hxW)).differentiableAt
      (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr)))
  let I := cornerChartDerivative e a (Subtype.val : (f ⁻¹' S) → M) z
  let D := fderiv ℝ H (a.2 z.val).val
  have hDsurj : Function.Surjective D := fun v =>
    let ⟨w, _, hw⟩ := hsurj v
    ⟨w, hw⟩
  have hDI : D.comp I = 0 := derivative_zero_on_preimage hr hze hza (E.inclusion.2 e he a ha)
    hU hxU hHd (fun y hy hy' => (hzero y hy).mp hy')
  have hdim (t : ℕ) : Module.finrank ℝ (Euclidean t) = t := by
    simp [Euclidean, Module.finrank_fintype_fun_eq_card]
  have hIK : LinearMap.range I.toLinearMap = LinearMap.ker D.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hDI v)
    · have hn := D.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hDsurj, finrank_top, hdim, hdim] at hn
      rw [LinearMap.finrank_range_of_inj hInj, hdim]
      omega
  rw [hIK]
  ext v
  exact hkernel v

/-- The exact inverse image has an embedded class-r atlas and the same depth
at every point as the original manifold. -/
theorem transverse_preimage_structure {n m c : ℕ} {b q : ModelKind}
    {M : Type u} {P : Type v} [TopologicalSpace M] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r) (hc : c ≤ m)
    (M' : CornerManifoldAt ⊤ n M) {S : Set P}
    {B : Set (ModelChart m b P)} {C : Set (ModelChart (m - c) q S)}
    (hB : IsContDiffAtlas ⊤ B) (hC : IsContDiffAtlas r C)
    (hPB : mixedIntrinsicBoundaryValue (asMixed B) = ∅)
    (hSB : mixedIntrinsicBoundaryValue (asMixed C) = ∅)
    (hincl : IsContDiffEmbeddedInclusionValue C B r)
    {f : M → P} (hf : CornerOrdinaryContDiff ⊤ M'.atlas B f)
    (htrans : StratumwiseTransverse M'.atlas B C f) :
    ∃ E : EmbeddedCornerSubset r M'.atlas (f ⁻¹' S) (n - c),
      (∀ z : f ⁻¹' S, c + depth M'.atlas z.val ≤ n) ∧
      HasPreimageTangent f M'.atlas B C E.manifold.atlas ∧
      ∀ z : f ⁻¹' S, depth E.manifold.atlas z = depth M'.atlas z.val := by
  let := M'.hausdorff
  let := M'.secondCountable
  have hA := M'.maximal.1
  obtain ⟨E, hI, _, hdepth⟩ := embedded_subset_of_slices hr
    (Geo06.CornerManifolds.isCornerAtlas_of_le le_top hA)
    (exists_transverse_slice hr hc hA hB hC hPB hSB hincl hf htrans)
  exact ⟨E, fun z => codimension_le_remaining_dimension hA hB.1 hC.1 hc htrans z.property,
    transverse_preimage_tangent hr hc hA hB hC hPB hSB hincl hf htrans E hI, hdepth⟩

open private chartFaceLift_isOpenEmbedding from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

private def enlargeFace {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} (h : A ⊆ B) :
    ResolvedFaceSpace A → ResolvedFaceSpace B := fun x =>
  ⟨x.1, ⟨x.2.val, by
    obtain ⟨c, hc, hxc, i, hi, hzero, hg⟩ := x.2.property
    exact ⟨c, h hc, hxc, i, hi, hzero, hg⟩⟩⟩

private theorem face_eq {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart n M)} {x y : ResolvedFaceSpace A} (h : x.1 = y.1)
    (hg : h ▸ x.2.val = y.2.val) : x = y := by
  cases x
  cases y
  cases h
  exact congrArg (Sigma.mk _) (Subtype.ext hg)

private theorem face_enlarge_bijective {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} {r : ℕ∞} (hr : 1 ≤ r)
    (hA : IsCornerAtlas r A) (hB : IsCornerAtlas r B) (h : A ⊆ B) :
    Function.Bijective (enlargeFace h) := by
  constructor
  · intro ⟨p, g⟩ ⟨p', g'⟩ h'
    have hp : p = p' := congrArg Sigma.fst h'
    subst p'
    obtain ⟨_, h'⟩ := Sigma.mk.inj_iff.mp h'
    have hg := congrArg (fun x : LocalFaceGerm B p => x.val) (eq_of_heq h')
    exact congrArg (Sigma.mk p) (Subtype.ext hg)
  · intro x
    obtain ⟨c, hc, hxc⟩ := hA.1 x.1
    obtain ⟨i, hi⟩ := (Geo06.ResolvedCornerBoundary.chart_face_germs hr hB
      c (h hc) x.1 hxc).2 x.2
    refine ⟨⟨x.1, chartFaceAt A c hc x.1 hxc i⟩, ?_⟩
    exact congrArg (Sigma.mk x.1) (Subtype.ext (congrArg Subtype.val hi))

private theorem face_enlarge_nhds {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} (h : A ⊆ B) (x : ResolvedFaceSpace A) :
    Filter.map (enlargeFace h) (𝓝 x) = 𝓝 (enlargeFace h x) := by
  obtain ⟨c, hc, hxc, i, hi, hx0, hxg⟩ := x.2.property
  let p : ChartFacePatch c i := ⟨x.1, hxc, hx0⟩
  let f := chartFaceLift A c hc i hi
  let g := chartFaceLift B c (h hc) i hi
  have hfx : f p = x := by
    have hg' : (f p).2.val = x.2.val := hxg.symm
    exact face_eq rfl hg'
  have hnhds₁ := (chartFaceLift_isOpenEmbedding A c hc i hi).map_nhds_eq p
  have hnhds₂ := (chartFaceLift_isOpenEmbedding B c (h hc) i hi).map_nhds_eq p
  rw [← hfx, ← hnhds₁, Filter.map_map]
  exact hnhds₂

private noncomputable def face_enlarge_homeomorph {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart n M)} {r : ℕ∞} (hr : 1 ≤ r)
    (hA : IsCornerAtlas r A) (hB : IsCornerAtlas r B) (h : A ⊆ B) :
    ResolvedFaceSpace A ≃ₜ ResolvedFaceSpace B :=
  let e := Equiv.ofBijective (enlargeFace h) (face_enlarge_bijective hr hA hB h)
  { toEquiv := e
    continuous_toFun := continuous_iff_continuousAt.mpr fun x => (face_enlarge_nhds h x).le
    continuous_invFun := e.continuous_symm_iff.mpr
      (IsOpenMap.of_nhds_le fun x => (face_enlarge_nhds h x).ge) }

private def transportChart {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y) (e : CornerChart n Y) :
    CornerChart n X :=
  ⟨e.1, H.toOpenPartialHomeomorph.trans e.2⟩

private theorem transportChart_transition {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y) (e d : CornerChart n Y) :
    (transportChart H e).2.symm.trans (transportChart H d).2 = e.2.symm.trans d.2 := by
  change (H.toOpenPartialHomeomorph.trans e.2).symm.trans
    (H.toOpenPartialHomeomorph.trans d.2) = _
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc H.toOpenPartialHomeomorph.symm,
    H.toOpenPartialHomeomorph_symm_trans_self, OpenPartialHomeomorph.refl_trans]

private theorem transportChart_compatible {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y) (e d : CornerChart n Y) (r : ℕ∞) :
    CornerCompatibleAt r (transportChart H e) (transportChart H d) ↔ CornerCompatibleAt r e d := by
  unfold CornerCompatibleAt
  rw [transportChart_transition]
  rfl

private theorem transportChart_symm {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y) (e : CornerChart n X) :
    transportChart H (transportChart H.symm e) = e := by
  cases e with
  | mk k e =>
    apply Sigma.ext (x := transportChart H (transportChart H.symm ⟨k, e⟩)) (y := ⟨k, e⟩) rfl
    apply heq_of_eq
    change H.toOpenPartialHomeomorph.trans (H.toOpenPartialHomeomorph.symm.trans e) = _
    rw [← OpenPartialHomeomorph.trans_assoc, H.toOpenPartialHomeomorph_trans_symm_self,
      OpenPartialHomeomorph.refl_trans]

private theorem original_face_germ_membership {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart (n + 1) M)} {r : ℕ∞} (hr : 1 ≤ r)
    (hA : IsCornerAtlas r A) (hB : IsCornerAtlas r B) (h : A ⊆ B)
    {e : CornerChart n (ResolvedFaceSpace A)} (he : IsResolvedFaceChart A e) :
    IsResolvedFaceChart B (transportChart (face_enlarge_homeomorph hr hA hB h).symm e) := by
  rcases he with ⟨c, hc, i, hi, hek, hes, hecoord⟩
  let H := face_enlarge_homeomorph hr hA hB h
  have hmem (x : ResolvedFaceSpace A) : x ∈ faceSheet A c i univ ↔
      H x ∈ faceSheet B c i univ := Iff.rfl
  refine ⟨c, h hc, i, hi, hek, ?_, ?_⟩
  · ext x
    change (x ∈ univ ∧ H.symm x ∈ e.2.source) ↔ x ∈ faceSheet B c i univ
    rw [hes, hmem, H.apply_symm_apply]
    simp
  · intro x hx
    have hs : H.symm x ∈ e.2.source := hx.2
    change (e.2 (H.symm x)).val = i.removeNth (c.2 x.1).val
    rw [hecoord _ hs]
    have hbase : (H.symm x).1 = x.1 := congrArg Sigma.fst (H.apply_symm_apply x)
    rw [hbase]

private theorem transport_extended_face_chart {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A B : Set (CornerChart (n + 1) M)} {r : ℕ∞} (hr : 1 ≤ r)
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas r B) (h : A ⊆ B)
    {e : CornerChart n (ResolvedFaceSpace B)} (he : IsResolvedFaceChart B e) :
    transportChart (face_enlarge_homeomorph hr
      (Geo06.CornerManifolds.isCornerAtlas_of_le le_top hA) hB h) e ∈
        maximalExtensionAt r (resolvedAtlas ⊤ A) := by
  let hAr := Geo06.CornerManifolds.isCornerAtlas_of_le (show r ≤ ⊤ from le_top) hA
  let H := face_enlarge_homeomorph hr hAr hB h
  let F := {b : CornerChart n (ResolvedFaceSpace A) | IsResolvedFaceChart A b}
  have hF : IsCornerAtlas r F := face_atlas hAr
  have hMax := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hF
  have hmem : transportChart H e ∈ maximalExtensionAt r F := by
    intro d hd
    have hd' := original_face_germ_membership hr hAr hB h hd
    have hcompat := (face_atlas hB).2 e he _ hd'
    have h := (transportChart_compatible H e (transportChart H.symm d) r).2 hcompat
    rwa [transportChart_symm] at h
  intro d hd
  have hd' : d ∈ maximalExtensionAt r F := fun b hb =>
    ⟨extend_orthant_le le_top (hd b hb).1, extend_orthant_le le_top (hd b hb).2⟩
  exact hMax.1.1.2 _ hmem _ hd'

private def restrictGerm {M : Type u} [TopologicalSpace M] {Z : Set M} {z : Z}
    (g : Filter.Germ (𝓝 z.val) Prop) : Filter.Germ (𝓝 z) Prop :=
  g.compTendsto (Subtype.val : Z → M) continuous_subtype_val.continuousAt

private theorem restrict_chartFaceGerm {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (hd : d ≤ n) (hsource : b.2.source = Subtype.val ⁻¹' a.2.source)
    (hcoord : ∀ z ∈ b.2.source, ∀ i : Fin d,
      (b.2 z).val i = (a.2 z.val).val (Fin.castLE hd i))
    (z : Z) (i : Fin d) :
    restrictGerm (chartFaceGerm a z.val (Fin.castLE hd i)) = chartFaceGerm b z i := by
  change Filter.Germ.ofFun (fun z' : Z =>
    z'.val ∈ a.2.source ∧ (a.2 z'.val).val (Fin.castLE hd i) = 0) =
    Filter.Germ.ofFun (fun z' : Z => z' ∈ b.2.source ∧ (b.2 z').val i = 0)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [] with z'
  apply propext
  constructor
  · rintro ⟨hz, hzero⟩
    have hzb : z' ∈ b.2.source := (Set.ext_iff.mp hsource z').mpr hz
    exact ⟨hzb, (hcoord z' hzb i).trans hzero⟩
  · rintro ⟨hz, hzero⟩
    exact ⟨(Set.ext_iff.mp hsource z').mp hz, (hcoord z' hz i).symm.trans hzero⟩

private theorem slice_face_equiv {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (hd : d ≤ n) (hk : a.1.val = b.1.val)
    (hcoord : ∀ z ∈ b.2.source, ∀ i : Fin d,
      (b.2 z).val i = (a.2 z.val).val (Fin.castLE hd i))
    {z : Z} (hz : z ∈ b.2.source) :
    ∃ L : activeCoordinates (b.2 z) ≃ activeCoordinates (a.2 z.val),
      ∀ i, (L i).val = Fin.castLE hd i.val := by
  let F (i : activeCoordinates (b.2 z)) : activeCoordinates (a.2 z.val) :=
    ⟨Fin.castLE hd i.val, by
      obtain ⟨hi, hi0⟩ := (mem_active (b.2 z) i.val).mp i.property
      exact (mem_active (a.2 z.val) _).mpr ⟨hk.symm ▸ hi, (hcoord z hz i.val).symm.trans hi0⟩⟩
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro u v h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun x : activeCoordinates (a.2 z.val) => x.val.val) h
  · intro i
    obtain ⟨hi, hi0⟩ := (mem_active (a.2 z.val) i.val).mp i.property
    let k : Fin d := ⟨i.val.val, (hk ▸ hi).trans_le (Nat.le_of_lt_succ b.1.isLt)⟩
    have hk' : Fin.castLE hd k = i.val := rfl
    refine ⟨⟨k, (mem_active (b.2 z) k).mpr ⟨hk ▸ hi, ?_⟩⟩, Subtype.ext hk'⟩
    rw [hcoord z hz, hk', hi0]

private theorem slice_germ_bijection {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (hA : IsCornerAtlas r A) (hD : IsCornerAtlas r D)
    {a : CornerChart n M} {b : CornerChart d Z} (ha : a ∈ A) (hb : b ∈ D)
    (h : IsCornerSlice Z a b) {z : Z} (hz : z ∈ b.2.source) :
    ∃ L : LocalFaceGerm D z ≃ LocalFaceGerm A z.val,
      ∀ g, g.val = restrictGerm (L g).val := by
  obtain ⟨hd, hk, hsource, _, hcoord⟩ := h
  have hza : z.val ∈ a.2.source := (Set.ext_iff.mp hsource z).mp hz
  obtain ⟨L₀, hL₀⟩ := slice_face_equiv hd hk hcoord hz
  let L₁ := Equiv.ofBijective (chartFaceAt D b hb z hz)
    (Geo06.ResolvedCornerBoundary.chart_face_germs hr hD b hb z hz)
  let L₂ := Equiv.ofBijective (chartFaceAt A a ha z.val hza)
    (Geo06.ResolvedCornerBoundary.chart_face_germs hr hA a ha z.val hza)
  refine ⟨L₁.symm.trans (L₀.trans L₂), ?_⟩
  intro g
  obtain ⟨i, rfl⟩ := L₁.surjective g
  change (L₁ i).val = restrictGerm (L₂ (L₀ (L₁.symm (L₁ i)))).val
  rw [L₁.symm_apply_apply]
  change chartFaceGerm b z i.val = restrictGerm (chartFaceGerm a z.val (L₀ i).val)
  rw [hL₀]
  exact (restrict_chartFaceGerm hd hsource hcoord z i.val).symm

private theorem all_slice_germ_bijection {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    (E : EmbeddedCornerSubset r A Z d) (z : Z) :
    ∃ L : LocalFaceGerm E.manifold.atlas z ≃ LocalFaceGerm (maximalExtensionAt r A) z.val,
      ∀ g, g.val = restrictGerm (L g).val := by
  obtain ⟨a, b, hb, hz, ha, hpair⟩ := E.slices z
  exact slice_germ_bijection hr (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA).1.1
    E.manifold.maximal.1 ha hb hpair hz

private noncomputable def resolvedSliceEquiv {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm A z.val) :
    ResolvedFaceSpace D ≃ (faceProjection A ⁻¹' Z : Set (ResolvedFaceSpace A)) where
  toFun z := ⟨⟨z.1.val, L z.1 z.2⟩, z.1.property⟩
  invFun p := ⟨⟨p.val.1, p.property⟩, (L ⟨p.val.1, p.property⟩).symm p.val.2⟩
  left_inv := by rintro ⟨⟨z, hz⟩, g⟩; simp
  right_inv := by rintro ⟨⟨z, g⟩, hz⟩; simp

private theorem resolvedSliceEquiv_germ {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm A z.val)
    (hL : ∀ z g, g.val = restrictGerm (L z g).val)
    (z : ResolvedFaceSpace D) (p : (faceProjection A ⁻¹' Z : Set (ResolvedFaceSpace A))) :
    resolvedSliceEquiv L z = p ↔ IsRestrictedFace z p.val := by
  constructor
  · intro hp
    rw [← hp]
    exact ⟨rfl, hL _ _⟩
  · rcases z with ⟨⟨z, hz⟩, g⟩
    rcases p with ⟨⟨y, p⟩, hy⟩
    rintro ⟨h, hp⟩
    change z = y at h
    subst y
    have h' : g.val = restrictGerm p.val := hp
    have h2 : g = (L ⟨z, hz⟩).symm p := by
      apply Subtype.ext
      rw [hL ⟨z, hz⟩ ((L ⟨z, hz⟩).symm p), Equiv.apply_symm_apply]
      exact h'
    apply Subtype.ext
    apply congrArg (Sigma.mk z)
    change L ⟨z, hz⟩ g = p
    rw [h2, Equiv.apply_symm_apply]

private def sliceFacePatchHomeomorph {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {a : CornerChart n M} {b : CornerChart d Z}
    (hd : d ≤ n) (hsource : b.2.source = Subtype.val ⁻¹' a.2.source)
    (hcoord : ∀ z ∈ b.2.source, ∀ i : Fin d,
      (b.2 z).val i = (a.2 z.val).val (Fin.castLE hd i)) (i : Fin d) :
    ChartFacePatch b i ≃ₜ {y : ChartFacePatch a (Fin.castLE hd i) // y.val ∈ Z} where
  toFun z :=
    ⟨⟨z.val.val, (Set.ext_iff.mp hsource z.val).mp z.property.1,
      (hcoord z.val z.property.1 i).symm.trans z.property.2⟩, z.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩,
    (Set.ext_iff.mp hsource ⟨y.val.val, y.property⟩).mpr y.val.property.1, (hcoord _ ((Set.ext_iff.mp hsource ⟨y.val.val, y.property⟩).mpr y.val.property.1) i).trans
      y.val.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

private theorem resolvedSlice_sheet {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm A z.val)
    (hL : ∀ z g, g.val = restrictGerm (L z g).val)
    {a : CornerChart n M} {b : CornerChart d Z} (ha : a ∈ A)
    (hd : d ≤ n) (hk : a.1.val = b.1.val) (hsource : b.2.source = Subtype.val ⁻¹' a.2.source)
    (hcoord : ∀ z ∈ b.2.source, ∀ i : Fin d,
      (b.2 z).val i = (a.2 z.val).val (Fin.castLE hd i))
    (i : Fin d) (hi : i.val < b.1.val) (z : ResolvedFaceSpace D) :
    z ∈ faceSheet D b i univ ↔
      (resolvedSliceEquiv L z).val ∈ faceSheet A a (Fin.castLE hd i) univ := by
  change (_ ∧ z.1 ∈ b.2.source ∧ (b.2 z.1).val i = 0 ∧
    z.2.val = chartFaceGerm b z.1 i) ↔
    (_ ∧ z.1.val ∈ a.2.source ∧ (a.2 z.1.val).val (Fin.castLE hd i) = 0 ∧
    (L z.1 z.2).val = chartFaceGerm a z.1.val (Fin.castLE hd i))
  constructor
  · rintro ⟨_, hzb, hz0, hzg⟩
    have hza : z.1.val ∈ a.2.source := (Set.ext_iff.mp hsource z.1).mp hzb
    have hz0' : (a.2 z.1.val).val (Fin.castLE hd i) = 0 := (hcoord _ hzb i).symm.trans hz0
    let g' : LocalFaceGerm A z.1.val := ⟨_, a, ha, hza, Fin.castLE hd i, hk.symm ▸ hi, hz0', rfl⟩
    have hzg' : (L z.1).symm g' = z.2 := by
      apply Subtype.ext
      rw [hL z.1 ((L z.1).symm g'), Equiv.apply_symm_apply, hzg]
      exact restrict_chartFaceGerm hd hsource hcoord z.1 i
    have h := congrArg (fun g => (L z.1 g).val) hzg'
    rw [Equiv.apply_symm_apply] at h
    exact ⟨trivial, hza, hz0', h.symm⟩
  · rintro ⟨_, hza, hz0, hzg⟩
    have hzb : z.1 ∈ b.2.source := (Set.ext_iff.mp hsource z.1).mpr hza
    refine ⟨trivial, hzb, (hcoord _ hzb i).trans hz0, ?_⟩
    rw [hL z.1 z.2, hzg]
    exact restrict_chartFaceGerm hd hsource hcoord z.1 i

open Topology in
private theorem resolvedSlice_nhds {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (hD : IsCornerAtlas r D)
    (hSlices : ∀ z : Z, ∃ a ∈ A, ∃ b ∈ D, z ∈ b.2.source ∧ IsCornerSlice Z a b)
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm A z.val)
    (hL : ∀ z g, g.val = restrictGerm (L z g).val) (z : ResolvedFaceSpace D) :
    Filter.map (resolvedSliceEquiv L) (𝓝 z) = 𝓝 (resolvedSliceEquiv L z) := by
  obtain ⟨a, ha, b, hb, hzb, hd, hk, hsource, _, hcoord⟩ := hSlices z.1
  obtain ⟨i, hi⟩ := (Geo06.ResolvedCornerBoundary.chart_face_germs hr hD b hb z.1 hzb).2 z.2
  have hi' := (mem_active (b.2 z.1) i.val).mp i.property
  let J := ChartFacePatch b i.val
  let K := ChartFacePatch a (Fin.castLE hd i.val)
  let j : J := ⟨z.1, hzb, hi'.2⟩
  let liftD := chartFaceLift D b hb i.val hi'.1
  let liftA := chartFaceLift A a ha (Fin.castLE hd i.val) (hk.symm ▸ hi'.1)
  let W : Set (ResolvedFaceSpace A) := faceProjection A ⁻¹' Z
  let transport : J ≃ₜ (liftA ⁻¹' W : Set K) :=
    sliceFacePatchHomeomorph hd hsource hcoord i.val
  let liftW := (W.restrictPreimage liftA) ∘ transport
  have hW : IsOpenEmbedding liftW :=
    ((chartFaceLift_isOpenEmbedding A a ha (Fin.castLE hd i.val) (hk.symm ▸ hi'.1)).restrictPreimage W).comp
      transport.isOpenEmbedding
  have hj : liftD j = z := face_eq rfl (congrArg Subtype.val hi)
  have heq : (resolvedSliceEquiv L) ∘ liftD = liftW := by
    funext y
    let p := liftW y
    refine (resolvedSliceEquiv_germ L hL (liftD y) p).mpr ⟨rfl, ?_⟩
    exact (restrict_chartFaceGerm hd hsource hcoord y.val i.val).symm
  have hmap := (chartFaceLift_isOpenEmbedding D b hb i.val hi'.1).map_nhds_eq j
  rw [← hj, ← hmap, Filter.map_map, heq]
  rw [show resolvedSliceEquiv L (liftD j) = liftW j from congrFun heq j]
  exact hW.map_nhds_eq j

private noncomputable def resolvedSlice_homeomorph {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (hD : IsCornerAtlas r D)
    (hSlices : ∀ z : Z, ∃ a ∈ A, ∃ b ∈ D, z ∈ b.2.source ∧ IsCornerSlice Z a b)
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm A z.val)
    (hL : ∀ z g, g.val = restrictGerm (L z g).val) :
    ResolvedFaceSpace D ≃ₜ (faceProjection A ⁻¹' Z : Set (ResolvedFaceSpace A)) where
  toEquiv := resolvedSliceEquiv L
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    (resolvedSlice_nhds hr hD hSlices L hL x).le
  continuous_invFun := (resolvedSliceEquiv L).continuous_symm_iff.mpr
    (IsOpenMap.of_nhds_le fun x => (resolvedSlice_nhds hr hD hSlices L hL x).ge)

private theorem succAbove_castLE {n d : ℕ} (hd : d ≤ n) (hD : d + 1 ≤ n + 1)
    (i : Fin (d + 1)) (j : Fin d) :
    (Fin.castLE hD i).succAbove (Fin.castLE hd j) = Fin.castLE hD (i.succAbove j) := by
  by_cases h : j.val < i.val
  · have h' : (Fin.castLE hd j).castSucc < Fin.castLE hD i := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · have h' : Fin.castLE hD i ≤ (Fin.castLE hd j).castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc _ _ h',
      Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h)]
    rfl

private theorem zero_tail_removeNth {n d : ℕ} (i : Fin (n + 1)) (hi : i.val ≤ d)
    (x : Euclidean (n + 1)) :
    (∀ j : Fin (n + 1), d + 1 ≤ j.val → x j = 0) ↔
    ∀ j : Fin n, d ≤ j.val → i.removeNth x j = 0 := by
  constructor
  · intro h j hj
    rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ (show i.val ≤ j.val from hi.trans hj)]
    exact h j.succ (Nat.succ_le_succ hj)
  · intro h j hj
    let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hk : d ≤ k.val := by dsimp [k]; omega
    have h' := h k hk
    rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ (show i.val ≤ k.val from hi.trans hk)] at h'
    have heq : k.succ = j := by apply Fin.ext; change j.val - 1 + 1 = j.val; omega
    rwa [heq] at h'

private theorem resolved_slice_chart_pair {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r)
    {A B : Set (CornerChart (n + 1) M)} {D : Set (CornerChart (d + 1) Z)}
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas r B) (hD : IsCornerAtlas r D) (hAB : A ⊆ B)
    (L : ∀ z : Z, LocalFaceGerm D z ≃ LocalFaceGerm B z.val)
    (hL : ∀ z g, g.val = restrictGerm (L z g).val)
    (H : ResolvedFaceSpace D ≃ₜ (faceProjection A ⁻¹' Z : Set (ResolvedFaceSpace A)))
    (hH : ∀ z, enlargeFace hAB (H z).val = (resolvedSliceEquiv L z).val)
    {a : CornerChart (n + 1) M} {b : CornerChart (d + 1) Z} (ha : a ∈ B) (hb : b ∈ D)
    (hpair : IsCornerSlice Z a b) (z : ResolvedFaceSpace D) (hz : z.1 ∈ b.2.source) :
    ∃ (aW : CornerChart n (ResolvedFaceSpace A)) (e : CornerChart d (ResolvedFaceSpace D)),
      aW ∈ maximalExtensionAt r (resolvedAtlas ⊤ A) ∧ e ∈ resolvedAtlas r D ∧
      z ∈ e.2.source ∧ IsCornerSlice (faceProjection A ⁻¹' Z) aW (transportChart H.symm e) := by
  obtain ⟨hd, hk, hsource, hzero, hcoords⟩ := hpair
  have hd' : d ≤ n := Nat.le_of_succ_le_succ hd
  obtain ⟨i, hi⟩ := (Geo06.ResolvedCornerBoundary.chart_face_germs hr hD b hb z.1 hz).2 z.2
  have hi' := (mem_active (b.2 z.1) i.val).mp i.property
  let j := Fin.castLE hd i.val
  have hj : j.val < a.1.val := hk.symm ▸ hi'.1
  have hsheet := resolvedSlice_sheet L hL ha hd hk hsource hcoords i.val hi'.1
  have hzb : z ∈ faceSheet D b i.val univ := ⟨trivial, hz, hi'.2, (congrArg Subtype.val hi).symm⟩
  have hza : (resolvedSliceEquiv L z).val ∈ faceSheet B a j univ := (hsheet z).mp hzb
  obtain ⟨a₀, hak, has, hac, _⟩ := Geo06.ResolvedCornerBoundary.exists_face_chart a ha j hj
    ⟨⟨z.1.val, hza.2.1, hza.2.2.1⟩⟩
  obtain ⟨e, hek, hes, hec, _⟩ := Geo06.ResolvedCornerBoundary.exists_face_chart b hb i.val hi'.1
    ⟨⟨z.1, hz, hi'.2⟩⟩
  let K := face_enlarge_homeomorph hr (Geo06.CornerManifolds.isCornerAtlas_of_le le_top hA) hB hAB
  let aW := transportChart K a₀
  have haW : aW ∈ maximalExtensionAt r (resolvedAtlas ⊤ A) :=
    transport_extended_face_chart hr hA hB hAB ⟨a, ha, j, hj, hak, has, hac⟩
  have hem : e ∈ resolvedAtlas r D :=
    basic_mem_resolvedAtlas hD ⟨b, hb, i.val, hi'.1, hek, hes, hec⟩
  refine ⟨aW, e, haW, hem, by rwa [hes], hd', ?_, ?_, ?_, ?_⟩
  · change a₀.1.val = e.1.val
    rw [hak, hek]
    change a.1.val - 1 = b.1.val - 1
    rw [hk]
  · ext y
    change (y ∈ univ ∧ H.symm y ∈ e.2.source) ↔
      (y.val ∈ univ ∧ K y.val ∈ a₀.2.source)
    rw [hes, has, hsheet]
    have hy := hH (H.symm y)
    rw [H.apply_symm_apply] at hy
    rw [← hy]
    rfl
  · intro y hy
    have hy' : K y ∈ a₀.2.source := hy.2
    have hya : y.1 ∈ a.2.source := by rw [has] at hy'; exact hy'.2.1
    have hcert := hac (K y) hy'
    change (aW.2 y).val = j.removeNth (a.2 y.1).val at hcert
    exact (hzero y.1 hya).trans ((zero_tail_removeNth j (Nat.le_of_lt_succ i.val.isLt) _).trans
      (by rw [hcert]))
  · intro y hy j'
    let x := H.symm y
    have hx : x ∈ e.2.source := hy.2
    have hx' : x ∈ faceSheet D b i.val univ := hes ▸ hx
    have hy' : K y.val ∈ a₀.2.source := by
      have h := (hsheet x).mp hx'
      have hxy : K y.val = (resolvedSliceEquiv L x).val := by
        change enlargeFace hAB y.val = (resolvedSliceEquiv L x).val
        rw [← hH x]
        simp [x]
      rw [has, hxy]
      exact h
    have hxy : x.1.val = y.val.1 := by
      have h := congrArg Sigma.fst (hH x)
      change (H x).val.1 = x.1.val at h
      rw [show H x = y from H.apply_symm_apply y] at h
      exact h.symm
    change (e.2 x).val j' = (a₀.2 (K y.val)).val (Fin.castLE hd' j')
    rw [hec x hx, hac (K y.val) hy']
    change (b.2 x.1).val (i.val.succAbove j') =
      (a.2 y.val.1).val (j.succAbove (Fin.castLE hd' j'))
    rw [hcoords _ hx'.2.1, hxy, succAbove_castLE hd' hd]

open private resolved_hausdorff resolved_secondCountable smooth_of_matching_charts
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

private theorem resolvedAtlas_isAtlas_all {r : ℕ∞} {n : ℕ} {M : Type u}
    [TopologicalSpace M] {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A) :
    IsCornerAtlas r (resolvedAtlas r A) := by
  cases n with
  | zero =>
    apply (Geo06.CornerManifolds.maximalExtensionAt_isMaximal _).1.1
    exact ⟨fun x => (no_resolved_face_zero x).elim, fun _ hx => hx.elim⟩
  | succ n => exact resolvedAtlas_isAtlas hA

private theorem actual_resolved_preimage {n d : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M]
    {Z : Set M} {r : ℕ∞} (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas ⊤ A)
    (E : EmbeddedCornerSubset r A Z d) :
    let D := E.manifold.atlas
    let W := faceProjection A ⁻¹' Z
    ∃ F : EmbeddedCornerSubset r (resolvedAtlas ⊤ A) W (d - 1),
      ∃ H : ResolvedFaceSpace D ≃ₜ W,
        CornerMapContDiffIn r (resolvedAtlas r D) F.manifold.atlas H ∧
        CornerMapContDiffIn r F.manifold.atlas (resolvedAtlas r D) H.symm ∧
        ∀ (z : ResolvedFaceSpace D) (p : W), H z = p ↔ IsRestrictedFace z p.val := by
  classical
  let hAr := Geo06.CornerManifolds.isCornerAtlas_of_le (show r ≤ ⊤ from le_top) hA
  let B := maximalExtensionAt r A
  let D := E.manifold.atlas
  have ⟨hB, hAB⟩ := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hAr
  have hD : IsCornerAtlas r D := E.manifold.maximal.1
  choose L hL using all_slice_germ_bijection hr hAr E
  let W : Set (ResolvedFaceSpace A) := faceProjection A ⁻¹' Z
  let W' : Set (ResolvedFaceSpace B) := faceProjection B ⁻¹' Z
  have hSlices (z : Z) : ∃ a ∈ B, ∃ b ∈ D, z ∈ b.2.source ∧ IsCornerSlice Z a b := by
    obtain ⟨a, b, hb, hz, ha, hpair⟩ := E.slices z
    exact ⟨a, ha, b, hb, hz, hpair⟩
  let H₀ := resolvedSlice_homeomorph hr hD hSlices L hL
  let K := face_enlarge_homeomorph hr hAr hB.1 hAB
  let K' : W ≃ₜ W' := K.subtype (fun _ => Iff.rfl)
  let H := H₀.trans K'.symm
  have hH (z : ResolvedFaceSpace D) :
      enlargeFace hAB (H z).val = (resolvedSliceEquiv L z).val := by
    change (K' (K'.symm (H₀ z))).val = (resolvedSliceEquiv L z).val
    rw [K'.apply_symm_apply]
    rfl
  have hMatches (z : ResolvedFaceSpace D) :
      ∃ (a : CornerChart (n - 1) (ResolvedFaceSpace A))
        (e : CornerChart (d - 1) (ResolvedFaceSpace D)),
        a ∈ maximalExtensionAt r (resolvedAtlas ⊤ A) ∧ e ∈ resolvedAtlas r D ∧
        z ∈ e.2.source ∧ IsCornerSlice W a (transportChart H.symm e) := by
    cases n with
    | zero => exact (no_resolved_face_zero (H z).val).elim
    | succ n =>
      cases d with
      | zero => exact (no_resolved_face_zero z).elim
      | succ d =>
        obtain ⟨a, ha, b, hb, hz, hpair⟩ := hSlices z.1
        exact resolved_slice_chart_pair hr hA hB.1 hD hAB L hL H hH ha hb hpair z hz
  let : T2Space (ResolvedFaceSpace A) :=
    resolved_hausdorff Geo06.CornerDepth.transition_cone (show (1 : ℕ∞) ≤ ⊤ from le_top) hA
  let : SecondCountableTopology (ResolvedFaceSpace A) :=
    resolved_secondCountable Geo06.CornerDepth.transition_cone (show (1 : ℕ∞) ≤ ⊤ from le_top) hA
  have hRA := Geo06.CornerManifolds.isCornerAtlas_of_le (show r ≤ ⊤ from le_top)
    (resolvedAtlas_isAtlas_all hA)
  obtain ⟨F, _, hAll, _⟩ := embedded_subset_of_slices hr hRA
    (fun y : W => by
      obtain ⟨a, e, ha, he, hx, hSlice⟩ := hMatches (H.symm y)
      exact ⟨a, transportChart H.symm e, ⟨trivial, hx⟩, ha, hSlice⟩)
  have hR := resolvedAtlas_isAtlas_all hD
  have hsource (e : CornerChart (d - 1) (ResolvedFaceSpace D)) :
      H '' e.2.source = (transportChart H.symm e).2.source := by
    rw [H.image_eq_preimage_symm]
    ext y
    change (H.symm y ∈ e.2.source) ↔ y ∈ univ ∧ H.symm y ∈ e.2.source
    simp
  refine ⟨F, H, ?_, ?_, ?_⟩
  · apply smooth_of_matching_charts hR F.manifold.maximal.1 H H.continuous
    intro z
    obtain ⟨a, e, ha, he, hz, hs⟩ := hMatches z
    exact ⟨e, he, hz, transportChart H.symm e, hAll _ ha _ hs, hsource e, id, contDiff_id,
      fun y _ => by change (e.2 (H.symm (H y))).val = (e.2 y).val; rw [H.symm_apply_apply]⟩
  · apply smooth_of_matching_charts F.manifold.maximal.1 hR H.symm H.symm.continuous
    intro y
    obtain ⟨a, e, ha, he, hy, hs⟩ := hMatches (H.symm y)
    refine ⟨transportChart H.symm e, hAll _ ha _ hs, ⟨trivial, hy⟩, e, he, ?_,
      id, contDiff_id, fun _ _ => rfl⟩
    rw [← hsource e, ← image_comp, H.symm_comp_self, image_id]
  · intro z p
    have heq : H z = p ↔ H₀ z = K' p := by
      change K'.symm (H₀ z) = p ↔ H₀ z = K' p
      exact K'.toEquiv.symm_apply_eq
    rw [heq]
    exact resolvedSliceEquiv_germ L hL z (K' p)

open private insertZeros deleteCoords insert_delete delete_insert slice_active from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth

private noncomputable def insertZerosLinear {n m : ℕ} {I : Finset (Fin n)}
    (e : Fin m ≃ {i : Fin n // i ∉ I}) : Euclidean m →L[ℝ] Euclidean n := by
  classical
  exact LinearMap.toContinuousLinearMap {
    toFun := insertZeros e
    map_add' := fun x y => by
      funext i
      by_cases hi : i ∈ I <;> simp [insertZeros, hi]
    map_smul' := fun t x => by
      funext i
      by_cases hi : i ∈ I <;> simp [insertZeros, hi] }

theorem stratum_tangent_image : stratum_tangent_imageType.{u} := by
  classical
  intro n M _ r hr A hA j p a ha hp
  let I := activeCoordinates (a.2 p.val)
  have hcard : I.card = j := (Geo06.CornerDepth.depth_eq_chart hr hA ha hp).symm.trans p.property
  let E : Fin (n - j) ≃ {i : Fin n // i ∉ I} := (Fintype.equivFinOfCardEq (by
    calc
      Fintype.card {i : Fin n // i ∉ I} = Iᶜ.card := Fintype.card_of_subtype _ (by simp)
      _ = n - j := by simp [Finset.card_compl, hcard])).symm
  obtain ⟨e, he0, hes, hpe, hec⟩ := Geo06.CornerDepth.exists_stratumChart hr hA ha p hp E
  refine ⟨e, ⟨he0, a, p, ha, hp, E, hes, hec⟩, hpe, ?_⟩
  let K := insertZerosLinear E
  have hK : cornerChartDerivative e a (Subtype.val : Stratum A j → M) p = K := by
    rw [cornerChartDerivative, Geo06.CornerManifolds.orthantDerivative_eq_fderiv
      (g := K) (chart_domain_open e a.2.open_source continuous_subtype_val)
      (mem_chart_domain e hpe hp) isOpen_univ (mem_univ _) K.differentiableAt
        (fun y hy _ => ?_), K.hasFDerivAt.fderiv]
    have hq : e.2.symm y ∈ e.2.source := e.2.map_target hy.1
    have hq' := (Set.ext_iff.mp hes (e.2.symm y)).mp hq
    have hactive := slice_active hr hA ha hp hq'.1 hq'.2
    have hIns : insertZeros E (deleteCoords E (a.2 (e.2.symm y).val).val) =
        (a.2 (e.2.symm y).val).val :=
      insert_delete E (fun i hi => ((mem_active _ i).mp (hactive.symm ▸ hi)).2)
    have hy' : y.val = deleteCoords E (a.2 (e.2.symm y).val).val := by
      have h := funext (hec _ hq)
      rwa [e.2.right_inv hy.1] at h
    change insertZeros E y.val = _
    rw [hy', hIns]
  change Function.Injective (cornerChartDerivative e a Subtype.val p) ∧
    LinearMap.range (cornerChartDerivative e a Subtype.val p).toLinearMap = _
  rw [hK]
  constructor
  · intro v w h
    exact (delete_insert E v).symm.trans ((congrArg (deleteCoords E) h).trans (delete_insert E w))
  · ext v
    constructor
    · rintro ⟨w, rfl⟩ i hi hi0
      have hmem : i ∈ I := (mem_active (a.2 p.val) i).mpr ⟨hi, hi0⟩
      change insertZeros E w i = 0
      simp [insertZeros, hmem]
    · intro hv
      exact ⟨deleteCoords E v, insert_delete E (fun i hi => hv i
        ((mem_active _ i).mp hi).1 ((mem_active _ i).mp hi).2)⟩

private theorem ordinary_derivative_change_target {n m : ℕ} {b : ModelKind}
    {M : Type u} {P : Type v} [TopologicalSpace M] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} {B : Set (ModelChart m b P)} {f : M → P}
    (hf : CornerOrdinaryContDiff r A B f) (hB : IsContDiffAtlas r B)
    {a : CornerChart n M} (ha : a ∈ A) {x : M} (hxa : x ∈ a.2.source)
    {b₀ b₁ : ModelChart m b P} (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B)
    (hx₀ : f x ∈ b₀.source) (hx₁ : f x ∈ b₁.source) :
    ordinaryChartDerivative a b₁ f x =
      (chartDerivative b₀ b₁ id (f x)).comp (ordinaryChartDerivative a b₀ f x) := by
  let s := cornerDomain a b₀.source f
  let t := cornerDomain a b₁.source f
  have hs : IsOpen s := chart_domain_open a b₀.open_source hf.1
  have ht : IsOpen t := chart_domain_open a b₁.open_source hf.1
  have hxs : a.2 x ∈ s := mem_chart_domain a hxa hx₀
  have hxt : a.2 x ∈ t := mem_chart_domain a hxa hx₁
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := hf.2 a ha b₀ hb₀ ⟨a.2 x, hxs⟩
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := _root_.SmoothManifolds.chartContDiffAt_of_compatible
    (hB.2 b₀ hb₀ b₁ hb₁) hx₀ hx₁
  obtain ⟨O, hOeq, hO, hxO⟩ := eventually_nhds_iff.mp hGeq
  let s' := s ∩ (t ∩ cornerDomain a O f)
  have hs' : IsOpen s' := hs.inter (ht.inter (chart_domain_open a hO hf.1))
  have hxs' : a.2 x ∈ s' := ⟨hxs, hxt, mem_chart_domain a hxa hxO⟩
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hr))
  have hFd := (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt hr0
  have hGd := (hG.contDiffAt (hV.mem_nhds hxV)).differentiableAt hr0
  have hFx : F (a.2 x).val = (b₀ (f x)).val := by
    have h := hFeq ⟨a.2 x, hxs⟩ hxU
    change F (a.2 x).val = (b₀ (f (a.2.symm (a.2 x)))).val at h
    rwa [a.2.left_inv hxa] at h
  have hGd' : DifferentiableAt ℝ G (F (a.2 x).val) := hFx ▸ hGd
  have hFderiv : ordinaryChartDerivative a b₀ f x = fderiv ℝ F (a.2 x).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs hxs hU hxU hFd
      (fun y hy hyU => hFeq ⟨y, hy⟩ hyU)
  have hGderiv : chartDerivative b₀ b₁ id (f x) = fderiv ℝ G (b₀ (f x)).val :=
    coordinateDerivative_eq b₀ _ (f x) hx₀ _ ⟨G, hGd.hasFDerivAt, hGeq⟩
  let Q (y : Orthant n a.1) := (b₁ (f (a.2.symm y))).val
  have hQ : OrthantContDiffOn r t (fun y => Q y.val) := hf.2 a ha b₁ hb₁
  change orthantDerivative t Q (a.2 x) = _
  rw [← derivative_restrict hr hs' ht (fun _ hy => hy.2.1) hxs' (fun _ _ => rfl) hQ,
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs' hxs' hU hxU
      (hGd'.comp (a.2 x).val hFd) (fun y hy hyU => ?_),
    fderiv_comp _ hGd' hFd, hFx, hFderiv, hGderiv]
  have hFE := hFeq ⟨y, hy.1⟩ hyU
  change F y.val = (b₀ (f (a.2.symm y))).val at hFE
  have hGE := hOeq _ hy.2.2.2
  change G (b₀ (f (a.2.symm y))).val = Q y at hGE
  change G (F y.val) = Q y
  rwa [hFE]

private theorem corner_derivative_change {n d : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart d X)} {B : Set (CornerChart n Y)}
    (hA : IsCornerAtlas r A) (hB : IsCornerAtlas r B)
    {f : X → Y} (hf : CornerMapContDiffIn r A B f)
    {z : X} (e e' : CornerChartAt A z) (a a' : CornerChartAt B (f z)) :
    cornerChartDerivative e.val a.val f z =
      (transitionDerivative a'.val a.val (f z)).comp
        ((cornerChartDerivative e'.val a'.val f z).comp (transitionDerivative e.val e'.val z)) := by
  have h₁ := coordinate_derivative_comp hr e.val e'.val a'.val.2.source a'.val.2.open_source
    (fun y => (a'.val.2 y).val) (g := id) (f := f) continuous_id hf.1
    (hA.2 _ e.property.1 _ e'.property.1).1 (hf.2 _ e'.property.1 _ a'.property.1)
    e.property.2 e'.property.2 a'.property.2
  have h₂ := coordinate_derivative_comp hr e.val a'.val a.val.2.source a.val.2.open_source
    (fun y => (a.val.2 y).val) (g := f) (f := id) hf.1 continuous_id
    (hf.2 _ e.property.1 _ a'.property.1) (hB.2 _ a'.property.1 _ a.property.1).1
    e.property.2 a'.property.2 a.property.2
  change cornerChartDerivative e.val a'.val f z = _ at h₁
  change cornerChartDerivative e.val a.val f z = _ at h₂
  rw [h₂]
  change _ = (transitionDerivative a'.val a.val (f z)).comp _
  rw [h₁]
  rfl

open _root_.SmoothManifolds.FiniteRegularity (fiber_coordinates_change)
open private mapAt_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent

theorem intrinsic_preimage_tangent : intrinsic_preimage_tangentType.{u,v} := by
  intro n m d k b q M P _ _ S r hr f A B C D hA hB hC hD hf hInc hIncl hT z F G
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  obtain ⟨⟨e⟩, he⟩ := Geo06.CornerManifolds.tangentFiber_coordinates hr hD z
  obtain ⟨⟨a⟩, ha⟩ := Geo06.CornerManifolds.tangentFiber_coordinates hr hA z.val
  obtain ⟨E, hE, hEs⟩ := he e
  obtain ⟨A₀, hA₀, hA₀s⟩ := ha a
  obtain ⟨b₀, hb₀, hxb₀⟩ := hB.1 (f z.val)
  let p : S := ⟨f z.val, z.property⟩
  obtain ⟨c, hc, hpc⟩ := hC.1 p
  let B₀ := G.coordinates b₀ hb₀ hxb₀
  let I₀ := cornerChartDerivative e.val a.val (Subtype.val : (f ⁻¹' S) → M) z
  let L₀ := ordinaryChartDerivative a.val b₀ f z.val
  let I := A₀.symm.toLinearMap.comp (I₀.toLinearMap.comp E.toLinearMap)
  let L := B₀.symm.toLinearMap.comp (L₀.toLinearMap.comp A₀.toLinearMap)
  let J := Specs.Geo06.FiniteRegularityTangent.coordinateDifferential hC.1 hB.1
    (Subtype.val : S → P) p F G
  have hJ := (Geo06.FiniteRegularityTangent.coordinateDifferential_spec
    (atlas_mono hC hr) (atlas_mono hB hr) (Subtype.val : S → P) p
    (mapAt_mono (hIncl.2 p) hr) F G).1
  have hT₀ := hT z e.val e.property.1 e.property.2 a.val a.property.1 a.property.2
    b₀ hb₀ hxb₀ c hc hpc
  refine ⟨I, L, ?_, ?_, ?_, ?_⟩
  · intro e' a' v
    have hChange := corner_derivative_change hr hD hA hInc e' e a' a
    rw [hChange]
    change (A₀.symm (I₀ (E v))).val a' = transitionDerivative a.val a'.val z.val
      (I₀ (transitionDerivative e'.val e.val z (v.val e')))
    rw [hA₀s, hE]
    have hV := v.property e' e
    rw [hV]
  · intro a' b' hb' hxb' v
    have htarget := ordinary_derivative_change_target hr hf hB a'.property.1 a'.property.2
      hb₀ hb' hxb₀ hxb'
    have hSource := ordinary_derivative_comp hr a'.val a.val b₀ (g := id) (f := f)
      continuous_id hf.1 (hA.2 _ a'.property.1 _ a.property.1).1
      (hf.2 _ a.property.1 _ hb₀) a'.property.2 a.property.2 hxb₀
    have hCO := fiber_coordinates_change r hr B (f z.val) G b₀ b' hb₀ hb' hxb₀ hxb' (L v)
    have hBase : G.coordinates b₀ hb₀ hxb₀ (L v) = L₀ (v.val a) := by
      change B₀ (B₀.symm (L₀ (A₀ v))) = _
      rw [B₀.apply_symm_apply, hA₀]
    change ordinaryChartDerivative a'.val b₀ f z.val = _ at hSource
    rw [hCO, hBase, htarget, hSource]
    change chartDerivative b₀ b' id (f z.val) (L₀ (v.val a)) =
      chartDerivative b₀ b' id (f z.val)
        (L₀ (transitionDerivative a'.val a.val z.val (v.val a')))
    rw [v.property a' a]
  · exact A₀.symm.injective.comp (hT₀.1.comp E.injective)
  · ext v
    change v ∈ LinearMap.range I ↔ L v ∈ LinearMap.range J
    have hIv (w : tangentFiber D z) : A₀ (I w) = I₀ (E w) := A₀.apply_symm_apply _
    have hLv : B₀ (L v) = L₀ (A₀ v) := B₀.apply_symm_apply _
    have hcoordJ (u : CoordinateTangent C p) :
        B₀ (J u) = chartDerivative c b₀ (Subtype.val : S → P) p (F.coordinates c hc hpc u) :=
      hJ c b₀ hc hb₀ hpc hxb₀ u
    constructor
    · rintro ⟨w, rfl⟩
      have hmem : I₀ (E w) ∈ LinearMap.range I₀.toLinearMap := ⟨E w, rfl⟩
      rw [hT₀.2] at hmem
      obtain ⟨u, hu⟩ := hmem
      refine ⟨(F.coordinates c hc hpc).symm u, B₀.injective ?_⟩
      rw [hcoordJ, LinearEquiv.apply_symm_apply, hLv, hIv w]
      exact hu
    · rintro ⟨u, hu⟩
      have hmem : L₀ (A₀ v) ∈ LinearMap.range
          (chartDerivative c b₀ (Subtype.val : S → P) p).toLinearMap := by
        refine ⟨F.coordinates c hc hpc u, ?_⟩
        have h := hcoordJ u
        rw [hu, hLv] at h
        exact h.symm
      have hmem' : A₀ v ∈ LinearMap.range I₀.toLinearMap := by
        rw [hT₀.2]
        exact hmem
      obtain ⟨w, hw⟩ := hmem'
      refine ⟨E.symm w, A₀.injective ?_⟩
      rwa [hIv, E.apply_symm_apply]

theorem transverse_inverse_image : transverse_inverse_imageType.{u,v} := by
  intro n m c b q M P _ _ _ _ r hr hc M' S B C hB hC hPB hSB hinc f hf ht
  let := M'.hausdorff
  let := M'.secondCountable
  obtain ⟨E, hdim, htan, hdepth⟩ :=
    transverse_preimage_structure hr hc M' hB hC hPB hSB hinc hf ht
  have hAr := Geo06.CornerManifolds.isCornerAtlas_of_le (show r ≤ ⊤ from le_top) M'.maximal.1
  have hBr := atlas_mono hB (show r ≤ ⊤ from le_top)
  have hfr : CornerOrdinaryContDiff r M'.atlas B f := by
    refine ⟨hf.1, fun a ha b hb x => ?_⟩
    obtain ⟨U, hU, hx, F, hF, heq⟩ := hf.2 a ha b hb x
    exact ⟨U, hU, hx, F, hF.of_le (by exact_mod_cast (show r ≤ (⊤ : ℕ∞) from le_top)), heq⟩
  have hintr := intrinsic_preimage_tangent r hr hAr hBr hC E.manifold.maximal.1 hfr
    E.inclusion hinc htan
  exact ⟨E, fun z => (Nat.le_add_right c _).trans (hdim z), htan, hintr, hdepth,
    actual_resolved_preimage hr M'.maximal.1 E⟩

private theorem stratum_inclusion_contDiff {n : ℕ} {M : Type u}
    [TopologicalSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A) (j : ℕ) :
    CornerMapContDiffIn r {e | IsStratumChart A j e} A (Subtype.val : Stratum A j → M) := by
  refine ⟨continuous_subtype_val, ?_⟩
  rintro e ⟨_, c, p, hc, hp, E, hes, hec⟩ a ha
  let V := cornerDomain e a.2.source (Subtype.val : Stratum A j → M)
  have hData (y : V) :
      (e.2.symm y.val).val ∈ c.2.source ∧
        insertZeros E y.val.val = (c.2 (e.2.symm y.val).val).val := by
    have hy : e.2.symm y.val ∈ e.2.source := e.2.map_target y.property.1
    have hy' := (Set.ext_iff.mp hes _).mp hy
    have hact := slice_active hr hA hc hp hy'.1 hy'.2
    have he : y.val.val = deleteCoords E (c.2 (e.2.symm y.val).val).val := by
      have h := funext (hec _ hy)
      rwa [e.2.right_inv y.property.1] at h
    refine ⟨hy'.1, he ▸ ?_⟩
    exact insert_delete E (fun i hi => ((mem_active _ _).mp (hact.symm ▸ hi)).2)
  intro x
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := (hA.2 c hc a ha).1
    ⟨c.2 (e.2.symm x.val).val, mem_chart_domain (f := id) c (hData x).1 x.property.2⟩
  let I := insertZeros E
  have hI := (insertZerosLinear E).contDiff (n := (r : ℕ∞ω))
  refine ⟨I ⁻¹' U, hU.preimage hI.continuous, ?_, F ∘ I,
    hF.comp hI.contDiffOn (fun _ hi => hi), ?_⟩
  · change insertZeros E x.val.val ∈ U
    rwa [(hData x).2]
  · intro y hy
    change insertZeros E y.val.val ∈ U at hy
    rw [(hData y).2] at hy
    have h := hFeq ⟨c.2 (e.2.symm y.val).val, mem_chart_domain (f := id) c
      (hData y).1 y.property.2⟩ hy
    change F (c.2 (e.2.symm y.val).val).val =
      (a.2 (c.2.symm (c.2 (e.2.symm y.val).val))).val at h
    change F (insertZeros E y.val.val) = (a.2 (e.2.symm y.val).val).val
    rw [(hData y).2]
    rwa [c.2.left_inv (hData y).1] at h

private theorem stratum_restriction_range {n m : ℕ} {b : ModelKind}
    {M : Type u} {P : Type v} [TopologicalSpace M] [TopologicalSpace P]
    {r : ℕ∞} (hr : 1 ≤ r) {A : Set (CornerChart n M)} (hA : IsCornerAtlas r A)
    {B : Set (ModelChart m b P)} {f : M → P} (hf : CornerOrdinaryContDiff r A B f)
    {j : ℕ} {x : Stratum A j} {e : CornerChart (n - j) (Stratum A j)}
    (he : IsStratumChart A j e) (hxe : x ∈ e.2.source)
    {a : CornerChart n M} (ha : a ∈ A) (hxa : x.val ∈ a.2.source)
    {d : ModelChart m b P} (hd : d ∈ B) (hxd : f x.val ∈ d.source) :
    LinearMap.range (ordinaryChartDerivative e d (f ∘ Subtype.val) x).toLinearMap =
      Submodule.map (ordinaryChartDerivative a d f x.val).toLinearMap (modelLineality (a.2 x.val)) := by
  let D := {e | IsStratumChart A j e}
  have hD : IsCornerAtlas r D := Geo06.CornerDepth.isCornerAtlas_stratum hr hA j
  have hI := stratum_inclusion_contDiff hr hA j
  obtain ⟨e₀, he₀, hxe₀, _, hRange⟩ := stratum_tangent_image hr hA ha hxa
  have hChange := corner_derivative_change hr hD hA hI (z := x)
    ⟨e, he, hxe⟩ ⟨e₀, he₀, hxe₀⟩ ⟨a, ha, hxa⟩ ⟨a, ha, hxa⟩
  rw [Geo06.CornerManifolds.transitionDerivative_id a x.val hxa, ContinuousLinearMap.id_comp] at hChange
  obtain ⟨L, hL, _, _⟩ := Geo06.CornerDepth.transition_cone hr hD he he₀ hxe hxe₀
  have hL' : Function.Surjective (transitionDerivative e e₀ x) := hL ▸ L.surjective
  have hIrange : LinearMap.range
      (cornerChartDerivative e a (Subtype.val : Stratum A j → M) x).toLinearMap =
        modelLineality (a.2 x.val) := by
    change cornerChartDerivative e a Subtype.val x = _ at hChange
    rw [hChange, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hL', Submodule.map_top]
    exact hRange
  rw [ordinary_derivative_comp hr e a d continuous_subtype_val hf.1
    (hI.2 _ he _ ha) (hf.2 _ ha _ hd) hxe hxa hxd,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hIrange]

theorem stratum_transverse_iff : stratum_transverse_iffType.{u,v} := by
  intro n k m b q M P _ _ S r hr A hA B C f hf
  constructor
  · intro h j x hx e he hxe d hd hxd s hs hxs
    obtain ⟨a, ha, hxa⟩ := hA.1 x.val
    rw [stratum_restriction_range hr hA hf he hxe ha hxa hd hxd]
    exact h x.val hx a ha hxa d hd hxd s hs hxs
  · intro h x hx a ha hxa d hd hxd s hs hxs
    let p : Stratum A (depth A x) := ⟨x, rfl⟩
    obtain ⟨e, he, hpe, _, _⟩ := stratum_tangent_image hr hA (p := p) ha hxa
    rw [← stratum_restriction_range hr hA hf he hpe ha hxa hd hxd]
    exact h _ p hx e he hpe d hd hxd s hs hxs

end Geo06.CornerTransverseInverseImage
