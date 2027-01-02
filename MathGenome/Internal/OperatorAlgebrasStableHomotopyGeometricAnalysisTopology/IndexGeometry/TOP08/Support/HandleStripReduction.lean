import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceRimFit
import MathGenome.Internal.MultivariableAnalysis.D04.C05.Morse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripReduction

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData

section Extension
variable {X : Type} [TopologicalSpace X] {S : Set X}

def paste (e : S ≃ₜ S) (x : X) : X :=
  if hx : x ∈ S then (e ⟨x,hx⟩).val else x

lemma paste_in (e : S ≃ₜ S) (x : S) : paste e x.val = (e x).val :=
  dite_eq_left x.property

lemma paste_inv (e : S ≃ₜ S) : Function.LeftInverse (paste e.symm) (paste e) := by
  intro x
  by_cases h : x ∈ S
  · rw [paste_in e ⟨x,h⟩, paste_in, e.symm_apply_apply]
  · simp [paste, h]

lemma paste_germ (e : S ≃ₜ S) (x : S) (h : e =ᶠ[𝓝 x] id) :
    paste e =ᶠ[𝓝 x.val] id := by
  have h' : ∀ᶠ y in 𝓝[S] x.val, paste e y = y := by
    apply (eventually_nhds_subtype_iff S x (fun y => paste e y = y)).mp
    filter_upwards [h] with y hy
    rw [paste_in, hy, id]
  filter_upwards [eventually_nhdsWithin_iff.mp h'] with y hy
  by_cases m : y ∈ S
  · exact hy m
  · exact dite_eq_right m

variable {d : X → ℝ} {u : ℝ}

lemma paste_cont (hd : Continuous d) (e : {x | d x ≤ u} ≃ₜ {x | d x ≤ u})
    (h : ∀ x, d x.val = u → e x = x) : Continuous (paste e) := by
  have h₁ : ContinuousOn (paste e) {x | d x ≤ u} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (paste_in e x).symm
  have h₂ : ContinuousOn (paste e) {x | u ≤ d x} := by
    apply continuousOn_id.congr
    intro x hx
    by_cases m : d x ≤ u
    · rw [paste_in e ⟨x,m⟩, h ⟨x,m⟩ (le_antisymm m hx)]
      rfl
    · exact dite_eq_right m
  have cover : {x | d x ≤ u} ∪ {x | u ≤ d x} = univ :=
    eq_univ_of_forall fun x => le_total (d x) u
  exact continuousOn_univ.mp (cover ▸ h₁.union_of_isClosed h₂
    (isClosed_le hd continuous_const) (isClosed_le continuous_const hd) :
    ContinuousOn (paste e) univ)

def extend (hd : Continuous d) (e : {x | d x ≤ u} ≃ₜ {x | d x ≤ u})
    (h : ∀ x, d x.val = u → e x = x) : X ≃ₜ X where
  toFun := paste e
  invFun := paste e.symm
  left_inv := paste_inv e
  right_inv := paste_inv e.symm
  continuous_toFun := paste_cont hd e h
  continuous_invFun := paste_cont hd e.symm fun x hx => e.symm_apply_eq.mpr (h x hx).symm

end Extension

variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u : ℝ}

/-- The relative classification problem with two included edges. -/
def Standard (f : U → B) (d : U → ℝ) (u : ℝ) : Prop :=
  ∃ e : Core d u ≃ₜ Core d u,
    (∀ x : Core d u, d x.val = u → e =ᶠ[𝓝 x] id) ∧
    ∀ x : Core d u, matchesAt (ambient (fun z : Core d u => z.val.val))
      (ambient Subtype.val) (fun z => f (e z).val) x

private lemma plot_cont {n : ℕ} {s : Set (Euclidean n)} {x : s} {q : s → U}
    (h : ambient Subtype.val s q x) : ContinuousAt q x := by
  obtain ⟨V,o,m,g,a,b⟩ := h
  exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_congr b).mp ((a.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt))

private lemma plot_eq {n : ℕ} {s : Set (Euclidean n)} {x : s} {q r : s → U}
    (h : q =ᶠ[𝓝 x] r) : ambient Subtype.val s q x ↔ ambient Subtype.val s r x :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => (h.fun_comp Subtype.val).congr_right

lemma of_standard (hf : IsEmbedding f) (hd : Continuous d)
    (outside : ∀ x, u ≤ d x → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (hs : Standard f d u) :
    ∃ g : U ≃ₜ U, (∀ x, u ≤ d x → g x = x) ∧
      ∀ x, matchesAt (ambient Subtype.val) (ambient Subtype.val) (f ∘ g) x := by
  obtain ⟨e,edge,inside⟩ := hs
  let g := extend hd e (fun x hx => (edge x hx).eq_of_nhds)
  have germ (x : U) (hx : u ≤ d x) : ⇑g =ᶠ[𝓝 x] id := by
    rcases hx.eq_or_lt with h|h
    · exact paste_germ e ⟨x,h.ge⟩ (edge ⟨x,h.ge⟩ h.symm)
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact dite_eq_right (show y ∉ Core d u from not_le.mpr hy)
  refine ⟨g, fun x hx => (germ x hx).eq_of_nhds, ?_⟩
  rintro _ n s q z rfl
  by_cases c : ContinuousAt q z
  · rcases le_or_gt u (d (q z)) with h|h
    · exact (outside _ h n s q z rfl).trans
        (plot_eq (((germ _ h).comp_tendsto c).fun_comp f).symm)
    let t : s → Core d u := fun y =>
      if m : d (q y) ≤ u then ⟨q y,m⟩ else ⟨q z,h.le⟩
    have ht : (Subtype.val ∘ t) =ᶠ[𝓝 z] q := by
      filter_upwards [(hd.continuousAt.comp c).eventually (gt_mem_nhds h)] with y hy
      exact congrArg Subtype.val (show t y = ⟨q y,le_of_lt hy⟩ from dite_eq_left _)
    have eq : (fun y => f (e (t y)).val) =ᶠ[𝓝 z] (f ∘ g) ∘ q := by
      filter_upwards [ht] with y hy
      change (t y).val = q y at hy
      change f (e (t y)).val = f (paste e (q y))
      rw [← hy, paste_in]
    exact (plot_eq ht.symm).trans ((inside _ n s t z rfl).trans (plot_eq eq))
  exact iff_of_false (fun a => c (plot_cont a))
    (fun a => c ((hf.comp g.isEmbedding).continuousAt_iff.mpr (plot_cont a)))

/-- The remaining closed-strip classification problem only needs edge germs. -/
def Classification : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v u : ℝ), 0 < u → u < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      (∀ x : U, |p x.val - c| = u → ∀ᶠ y in 𝓝 x,
        matchesAt (ambient Subtype.val) (ambient Subtype.val) f y) →
      Standard f (fun x => |p x.val - c|) u

theorem reduce_to_classification (step : Classification) : plane_strip_smoothingSpec := by
  intro l r a b hl ha U B f hf p c v w hw hv axes regular
  obtain ⟨u,hu,huv⟩ := exists_between hv
  have hp : Continuous p := by
    rcases axes with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
    · exact continuous_fst
    · exact continuous_snd
  let D : U → ℝ := fun x => |p x.val - c|
  have hd : Continuous D := ((hp.comp continuous_subtype_val).sub continuous_const).abs
  have hs : Standard f D u := by
    apply step l r a b hl ha B f hf p c v u (hw.trans hu) huv axes
    intro x hx
    have h : w < D x := hu.trans_eq hx.symm
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact regular _ (le_of_lt hy)
  obtain ⟨g,fix,good⟩ := of_standard hf hd (fun x hx => regular x (hu.le.trans hx)) hs
  exact ⟨g,u,hu,huv,fix,good⟩

/-- A proper local homeomorphism with one singleton fiber has one sheet
everywhere on a connected target. -/
lemma one_sheet {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [PreconnectedSpace Y] {k : X → Y} (hk : IsLocalHomeomorph k)
    (hc : IsClosedMap k) (a : X) (ha : ∀ b, k b = k a → b = a) :
    Function.Bijective k := by
  let S : Set Y := {y | ∃! x, k x = y}
  have surj : Function.Surjective k := by
    have H : IsClopen (range k) := ⟨hc.isClosed_range,hk.isOpenMap.isOpen_range⟩
    exact range_eq_univ.mp (H.eq_univ ⟨k a,a,rfl⟩)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl,hx⟩
    obtain ⟨V,o,m,i⟩ := hk.isLocallyInjective x
    have h : k x ∉ k '' Vᶜ := by
      rintro ⟨z,hz,he⟩
      exact hz ((hx z he).symm ▸ m)
    filter_upwards [(hc _ o.isClosed_compl).isOpen_compl.mem_nhds h] with y hy
    have inside (z : X) (hz : k z = y) : z ∈ V := by
      by_contra hn
      exact hy ⟨z,hn,hz⟩
    obtain ⟨z,hz⟩ := surj y
    exact ⟨z,hz,fun b hb => i (inside b hb) (inside z hz) (hb.trans hz.symm)⟩
  have hcl : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := surj y
    have h : ∃ z, k z = k x ∧ z ≠ x := by
      by_contra! h
      exact hy ⟨x,rfl,h⟩
    obtain ⟨z,hz,ne⟩ := h
    obtain ⟨V,W,o,p,m,n,dis⟩ := t2_separation ne
    filter_upwards [(hk.isOpenMap V o).mem_nhds ⟨z,m,hz⟩,
      (hk.isOpenMap W p).mem_nhds ⟨x,n,rfl⟩] with b hV hW
    rintro ⟨t,_,uniq⟩
    obtain ⟨v,hv,ev⟩ := hV
    obtain ⟨w,hw,ew⟩ := hW
    exact Set.disjoint_left.mp dis ((uniq v ev) ▸ hv : t ∈ V) ((uniq w ew) ▸ hw)
  have allS : S = univ := IsClopen.eq_univ ⟨hcl,ho⟩ ⟨k a,a,rfl,ha⟩
  refine ⟨fun x y h => ?_,surj⟩
  have hm : k y ∈ S := allS.symm ▸ mem_univ _
  exact ExistsUnique.unique hm h rfl

abbrev coord (x : Core d u) : Plane := x.val.val

/-- Coordinates run from the pulled-back structure to the usual one.
A proper scalar height suffices. No global bijectivity is needed as input. -/
lemma standard_of_height [PreconnectedSpace (Core d u)] (k : Core d u → Core d u)
    (hk : IsLocalHomeomorph k) (T : Core d u → ℝ) (ht : Continuous T)
    (hp : IsProperMap (T ∘ k))
    (edge : ∀ x : Core d u, d x.val = u → k =ᶠ[𝓝 x] id)
    (interiorMap : ∀ x : Core d u, d x.val < u → d (k x).val < u)
    (a : Core d u) (ha : d a.val = u)
    (smooth : IsEmbedding k → ∀ x : Core d u, matchesAt (ambient (fun z : Core d u => (f z.val).val))
      (ambient coord) k x) : Standard f d u := by
  have hc := isProperMap_of_comp_of_t2 hk.continuous ht hp
  have single (b : Core d u) (hb : k b = k a) : b = a := by
    have eq : k b = a := hb.trans (edge a ha).eq_of_nhds
    rcases lt_or_eq_of_le (show d b.val ≤ u from b.property) with lt|he
    · have h := interiorMap b lt
      rw [eq,ha] at h
      exact (lt_irrefl u h).elim
    exact (edge b he).eq_of_nhds.symm.trans eq
  let e := hk.toHomeomorphOfBijective (one_sheet hk hc.isClosedMap a single)
  refine ⟨e.symm, ?_, ?_⟩
  · intro x hx
    filter_upwards [edge x hx] with y hy
    exact e.symm_apply_eq.mpr (show y = e y from hy.symm)
  rintro _ n s q z rfl
  have h := (smooth e.isEmbedding _ n s (e.symm ∘ q) z rfl).symm
  change ambient coord s (e ∘ e.symm ∘ q) z ↔ _ at h
  rw [show (e ∘ e.symm ∘ q) = q by funext y; exact e.apply_symm_apply _] at h
  exact h


/-- Invariance of domain in product coordinates and in arbitrary open charts. -/
lemma planar_open {X : Type} [TopologicalSpace X] {i : X → Plane}
    (hi : IsOpenEmbedding i) {j : X → Plane} (hj : Continuous j)
    (inj : Function.Injective j) : IsOpenEmbedding j := by
  let L : Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane)
      (F := EuclideanSpace ℝ (Fin 2)) (by simp [Plane,Module.finrank_prod])).toHomeomorph
  have h := L.isOpenEmbedding.comp hi
  let e := h.isEmbedding.toHomeomorph
  have o := (P202.InvarianceDomain.invarianceDomain 2 (by decide) _ h.isOpen_range
    (L ∘ j ∘ e.symm) (L.continuous.comp (hj.comp e.symm.continuous))
    (L.injective.comp (inj.comp e.symm.injective))).1
  have op : IsOpenMap (L ∘ j) := by
    convert o.comp e.isOpenMap using 1
    funext x
    simp
  exact .of_continuous_injective_isOpenMap hj inj (L.isOpenEmbedding.isOpenMap_iff.mpr op)

lemma coord_embedding : IsEmbedding (coord (d := d) (u := u)) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

lemma coord_open {V : Set (Core d u)} (hU : IsOpen U) (hd : Continuous d)
    (o : IsOpen V) (m : ∀ x ∈ V, d x.val < u) :
    IsOpenEmbedding (V.domRestrict coord) := by
  refine ⟨coord_embedding.comp (IsEmbedding.subtypeVal), ?_⟩
  rw [Set.range_domRestrict]
  change IsOpen ((Subtype.val ∘ Subtype.val) '' V : Set Plane)
  rw [image_comp]
  apply hU.isOpenEmbedding_subtypeVal.isOpenMap
  obtain ⟨W,hW,hw⟩ := isOpen_induced_iff.mp o
  have eq : Subtype.val '' V = W ∩ {x | d x < u} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨show x ∈ Subtype.val ⁻¹' W from hw.symm ▸ hx,m x hx⟩
    · rintro ⟨hy,hlt⟩
      exact ⟨⟨y,le_of_lt (show d y < u from hlt)⟩,by rw [← hw]; exact hy,rfl⟩
  rw [eq]
  exact hW.inter (isOpen_lt hd continuous_const)

open scoped ContDiff

def ChartAt (f : U → B) (k : Core d u → Core d u) (x : Core d u) : Prop :=
  ∃ A : OpenPartialHomeomorph Plane Plane, (f x.val).val ∈ A.source ∧
    ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
    ∀ᶠ y in 𝓝 x, coord (k y) = A (f y.val).val

lemma local_of_chart (hU : IsOpen U) (hd : Continuous d) (hf : IsEmbedding f)
    {k : Core d u → Core d u}
    (edge : ∀ x : Core d u, d x.val = u → k =ᶠ[𝓝 x] id)
    (charts : ∀ x : Core d u, d x.val < u → ChartAt f k x) :
    IsLocalHomeomorph k := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  rcases lt_or_eq_of_le (show d x.val ≤ u from x.property) with lt|he
  · obtain ⟨A,hA,_,_,eq⟩ := charts x lt
    let j : Core d u → Plane := fun y => (f y.val).val
    have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp (hf.comp IsEmbedding.subtypeVal)
    have mem : ∀ᶠ y in 𝓝 x, d y.val < u ∧ j y ∈ A.source ∧ coord (k y) = A (j y) :=
      ((hd.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds lt)).and
        ((hj.continuous.continuousAt.eventually (A.open_source.mem_nhds hA)).and eq)
    obtain ⟨V,hV,o,m⟩ := mem_nhds_iff.mp mem
    refine ⟨V,o.mem_nhds m,?_⟩
    have hi := coord_open hU hd o (fun y hy => (hV hy).1)
    have hj' := hj.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ V))
    have hc : Continuous (coord ∘ V.domRestrict k) := by
      have heq : coord ∘ V.domRestrict k = A ∘ (V.domRestrict j) :=
        funext fun y => (hV y.property).2.2
      rw [heq]
      exact A.continuousOn.comp_continuous hj'.continuous (fun y => (hV y.property).2.1)
    have inj : Function.Injective (coord ∘ V.domRestrict k) := by
      intro y z e
      apply hj'.injective
      apply A.injOn (hV y.property).2.1 (hV z.property).2.1
      exact (hV y.property).2.2.symm.trans (e.trans (hV z.property).2.2)
    have emb := planar_open hi hc inj
    refine .of_continuous_injective_isOpenMap
      (coord_embedding.continuous_iff.mpr hc) inj.of_comp ?_
    intro W hw
    have eqW : V.domRestrict k '' W = coord ⁻¹' ((coord ∘ V.domRestrict k) '' W) := by
      rw [image_comp, preimage_image_eq _ coord_embedding.injective]
    rw [eqW]
    exact coord_embedding.continuous.isOpen_preimage _ (emb.isOpenMap _ hw)
  obtain ⟨V,hV,o,m⟩ := mem_nhds_iff.mp (edge x he)
  refine ⟨V,o.mem_nhds m,?_⟩
  rw [show V.domRestrict k = Subtype.val from funext fun y => hV y.property]
  exact o.isOpenEmbedding_subtypeVal

lemma chart_tests (hf : IsEmbedding f) {k : Core d u → Core d u}
    (hk : IsEmbedding k) {x : Core d u} (ch : ChartAt f k x) :
    matchesAt (ambient (fun z : Core d u => (f z.val).val)) (ambient coord) k x := by
  obtain ⟨A,m,a,b,e⟩ := ch
  rintro n s q z rfl
  let r : s → B := fun y => f (q y).val
  let t : s → U := fun y => (k (q y)).val
  have cq (h : ContinuousAt (k ∘ q) z) : ContinuousAt q z := by
    exact hk.continuousAt_iff.mpr h
  constructor
  · intro h
    have c : ContinuousAt q z :=
      (hf.comp IsEmbedding.subtypeVal).continuousAt_iff.mpr (plot_cont (q := r) h)
    obtain ⟨V,o,l,g,dg,eg⟩ := Surgery.Radial.ambient_comp
      (i := Subtype.val) (f := r) h A.open_source m a
    refine ⟨V,o,l,g,dg,?_⟩
    filter_upwards [eg,c.eventually e] with y hy ey
    exact hy.trans ey.symm
  · intro h
    have c : ContinuousAt q z := cq (IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (plot_cont (q := t) h))
    have mt : (t z).val ∈ A.target := by
      change coord (k (q z)) ∈ A.target
      rw [e.self_of_nhds]
      exact A.map_source m
    obtain ⟨V,o,l,g,dg,eg⟩ := Surgery.Radial.ambient_comp
      (i := Subtype.val) (f := t) h A.open_target mt b
    have cr : ContinuousAt (fun y => (r y).val) z :=
      (continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val)).continuousAt.comp c
    refine ⟨V,o,l,g,dg,?_⟩
    filter_upwards [eg,c.eventually e,cr.eventually (A.open_source.mem_nhds m)] with y hy ey my
    exact hy.trans ((congrArg A.symm ey).trans (A.left_inv my))

lemma standard_of_charts [PreconnectedSpace (Core d u)] (hU : IsOpen U)
    (hd : Continuous d) (hf : IsEmbedding f)
    (regular : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (a : Core d u) (ha : d a.val = u)
    (k : Core d u → Core d u) (T : Core d u → ℝ) (ht : Continuous T)
    (hp : IsProperMap (T ∘ k))
    (edge : ∀ x : Core d u, d x.val = u → k =ᶠ[𝓝 x] id)
    (interiorMap : ∀ x : Core d u, d x.val < u → d (k x).val < u)
    (charts : ∀ x : Core d u, d x.val < u → ChartAt f k x) :
    Standard f d u := by
  apply standard_of_height k (local_of_chart hU hd hf edge charts) T ht hp edge interiorMap a ha
  intro hk x
  rcases lt_or_eq_of_le (show d x.val ≤ u from x.property) with lt|he
  · exact chart_tests hf hk (charts x lt)
  rintro n s q z rfl
  have rel := (regular _ he n s (Subtype.val ∘ q) z rfl).symm
  refine rel.trans ?_
  by_cases c : ContinuousAt q z
  · have heq : k ∘ q =ᶠ[𝓝 z] q := (edge _ he).comp_tendsto c
    exact plot_eq (heq.symm.fun_comp Subtype.val)
  exact iff_of_false
    (fun h => c (IsEmbedding.subtypeVal.continuousAt_iff.mpr (plot_cont h)))
    (fun h => c ((IsEmbedding.subtypeVal.comp hk).continuousAt_iff.mpr
      (plot_cont (q := Subtype.val ∘ k ∘ q) h)))


lemma core_connected {p : Plane → ℝ} {c : ℝ}
    (hU : Convex ℝ U) (hp : p = Prod.fst ∨ p = Prod.snd) :
    PreconnectedSpace (Core (fun x : U => |p x.val - c|) u) := by
  let D := fun x : U => |p x.val - c|
  let e := (coord_embedding (d := D) (u := u)).toHomeomorph
  have hr : range (coord (d := D) (u := u)) = U ∩ p ⁻¹' Icc (c-u) (c+u) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have h := abs_le.mp (show |p (coord y) - c| ≤ u from y.property)
      exact ⟨y.val.property,show p (coord y) ∈ Icc (c-u) (c+u) from
        ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    · rintro ⟨hx,h⟩
      change c-u ≤ p x ∧ p x ≤ c+u at h
      exact ⟨⟨⟨x,hx⟩,show |p x - c| ≤ u from abs_le.mpr ⟨by linarith,by linarith⟩⟩,rfl⟩
  have hc : Convex ℝ (range (coord (d := D) (u := u))) := by
    rw [hr]
    apply hU.inter
    rcases hp with rfl|rfl
    · exact (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    · exact (convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  let := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

/-- A map into the ordinary closed strip can be constructed locally in the
image of the embedding. Only the height is required to be proper. -/
def Coordinates (f : U → B) (d : U → ℝ) (u : ℝ) : Prop :=
  ∃ (k : Core d u → Core d u) (T : Core d u → ℝ), Continuous T ∧
    IsProperMap (T ∘ k) ∧
    (∀ x : Core d u, d x.val = u → k =ᶠ[𝓝 x] id) ∧
    (∀ x : Core d u, d x.val < u → d (k x).val < u) ∧
    ∀ x : Core d u, d x.val < u → ChartAt f k x

def CoordinateConstruction : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v u : ℝ), 0 < u → u < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      (∀ x : U, |p x.val - c| = u → ∀ᶠ y in 𝓝 x,
        matchesAt (ambient Subtype.val) (ambient Subtype.val) f y) →
      Coordinates f (fun x => |p x.val - c|) u

theorem reduce_to_coordinates (step : CoordinateConstruction) : plane_strip_smoothingSpec := by
  apply reduce_to_classification
  intro l r a b hl ha U B f hf p c v u hu hv axes reg
  obtain ⟨k,T,ht,hp,edge,into,charts⟩ := step l r a b hl ha B f hf p c v u hu hv axes reg
  have haxes : p = Prod.fst ∨ p = Prod.snd := axes.imp And.left And.left
  have hc : Continuous p := by
    rcases haxes with rfl|rfl
    · exact continuous_fst
    · exact continuous_snd
  let D : U → ℝ := fun x => |p x.val - c|
  have hd : Continuous D := ((hc.comp continuous_subtype_val).sub continuous_const).abs
  let : PreconnectedSpace (Core D u) :=
    core_connected ((convex_Ioo l r).prod (convex_Ioo a b)) haxes
  have hex : ∃ x : U, D x = u := by
    rcases axes with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
    · obtain ⟨y,m,n⟩ := exists_between ha
      refine ⟨⟨(c+u,y),⟨show l < c+u by linarith,show c+u < r by linarith⟩,m,n⟩,?_⟩
      change |c+u-c| = u
      rw [add_sub_cancel_left,abs_of_pos hu]
    · obtain ⟨y,m,n⟩ := exists_between hl
      refine ⟨⟨(y,c+u),⟨m,n⟩,show a < c+u by linarith,show c+u < b by linarith⟩,?_⟩
      change |c+u-c| = u
      rw [add_sub_cancel_left,abs_of_pos hu]
  obtain ⟨x,hx⟩ := hex
  exact standard_of_charts (isOpen_Ioo.prod isOpen_Ioo) hd hf
    (fun x h => (reg x h).self_of_nhds) ⟨x,hx.le⟩ hx k T ht hp edge into charts


lemma middle_open (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) :
    IsOpen (middleImage f d u) :=
  (planar_open hU.isOpenEmbedding_subtypeVal (continuous_subtype_val.comp hf.continuous)
    (Subtype.val_injective.comp hf.injective)).isOpenMap _ (isOpen_lt hd continuous_const)

lemma chart_of_derivative (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    {k : Core d u → Core d u} (F : Plane → Plane)
    (hk : ∀ x : Core d u, coord (k x) = F (f x.val).val)
    (hs : ContDiffOn ℝ ∞ F (middleImage f d u))
    (hi : ∀ y ∈ middleImage f d u, ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt F (L : Plane →L[ℝ] Plane) y)
    (x : Core d u) (hx : d x.val < u) : ChartAt f k x := by
  have ho := middle_open (u := u) hU hf hd
  have m : (f x.val).val ∈ middleImage f d u := ⟨x.val,hx,rfl⟩
  obtain ⟨L,hL⟩ := hi _ m
  have h := hs.contDiffAt (ho.mem_nhds m)
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let A := (h.toOpenPartialHomeomorph F hL n).restrOpen _ ho
  refine ⟨A,⟨h.mem_toOpenPartialHomeomorph_source hL n,m⟩,
    hs.mono inter_subset_right,?_,Eventually.of_forall hk⟩
  intro y hy
  have hm : A.symm y ∈ middleImage f d u := (A.map_target hy).2
  obtain ⟨D,hD⟩ := hi _ hm
  exact (A.contDiffAt_symm (f₀' := D) hy hD
    (hs.contDiffAt (ho.mem_nhds hm))).contDiffWithinAt

/-- A forward map defined in ambient coordinates suffices. The first two
conditions concern values only, even on the two edges. -/
def Forward (f : U → B) (d : U → ℝ) (u : ℝ) : Prop :=
  ∃ F : Plane → Plane,
    (∀ x : Core d u, ∃ y : Core d u, coord y = F (f x.val).val ∧
      (d x.val < u → d y.val < u)) ∧
    (∀ x : Core d u, d x.val = u → ∀ᶠ y in 𝓝 x, F (f y.val).val = coord y) ∧
    (∃ H : Plane → ℝ, ContinuousOn H (range (coord (d := d) (u := u))) ∧
      IsProperMap (fun x : Core d u => H (F (f x.val).val))) ∧
    ContDiffOn ℝ ∞ F (middleImage f d u) ∧
    ∀ y ∈ middleImage f d u, ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt F (L : Plane →L[ℝ] Plane) y

lemma coordinates_of_forward (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (h : Forward f d u) : Coordinates f d u := by
  obtain ⟨F,values,edge,⟨H,hH,prop⟩,hs,hi⟩ := h
  choose k hk hm using values
  refine ⟨k,H ∘ coord,hH.comp_continuous coord_embedding.continuous (fun x => mem_range_self x),
    ?_,?_,hm,chart_of_derivative hU hf hd F hk hs hi⟩
  · convert prop using 1
    funext x
    exact congrArg H (hk x)
  intro x hx
  filter_upwards [edge x hx] with y hy
  exact coord_embedding.injective ((hk y).trans hy)


/-- A single Euclidean test extracts an ambient representative at a point.
The input set need not be compact. -/
lemma representative {X : Type} [TopologicalSpace X] {i j : X → Plane}
    (hi : IsEmbedding i) (x : X)
    (h : ∀ (n : ℕ) (s : Set (Euclidean n)) (p : s → X) (z : s), p z = x →
      ambient i s p z → ambient j s p z) :
    ∃ (V : Set Plane) (G : Plane → Plane), IsOpen V ∧ i x ∈ V ∧
      ContDiffOn ℝ ∞ G V ∧ ∀ᶠ y in 𝓝 x, G (i y) = j y := by
  let L : Plane ≃L[ℝ] Euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane, Euclidean, Module.finrank_prod])
  let e := (L.toHomeomorph.isEmbedding.comp hi).toHomeomorph
  have test : ambient i _ e.symm (e x) := by
    refine ⟨univ,isOpen_univ,mem_univ _,L.symm,L.symm.contDiff.contDiffOn,?_⟩
    filter_upwards with y
    apply L.injective
    rw [L.apply_symm_apply]
    exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
  obtain ⟨V,o,m,g,dg,eq⟩ := h 2 _ e.symm (e x) (e.symm_apply_apply x) test
  refine ⟨L ⁻¹' V,g ∘ L,o.preimage L.continuous,m,
    dg.comp L.contDiff.contDiffOn (fun y hy => hy),?_⟩
  filter_upwards [e.continuous.continuousAt.eventually eq] with y hy
  exact hy.trans (congrArg j (e.symm_apply_apply y))

/-- Ordinary inverse charts at the prescribed edges, obtained directly from
the unrestricted plot equivalence. -/
lemma inverse_chart (hU : IsOpen U) (hf : IsEmbedding f) {x : U}
    (hx : matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    ∃ A : OpenPartialHomeomorph Plane Plane, (f x).val ∈ A.source ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      ∀ᶠ y in 𝓝 x, A (f y).val = y.val := by
  let j : U → Plane := Subtype.val ∘ f
  have hj : IsOpenEmbedding j :=
    planar_open hU.isOpenEmbedding_subtypeVal (continuous_subtype_val.comp hf.continuous)
      (Subtype.val_injective.comp hf.injective)
  obtain ⟨V,F,o,m,dF,eF⟩ := representative (j := j) IsEmbedding.subtypeVal x
    (fun n s p z hz => (hx n s p z hz).mp)
  obtain ⟨W,G,b,n,dG,eG⟩ := representative (j := Subtype.val) hj.isEmbedding x
    (fun n s p z hz => (hx n s p z hz).mpr)
  have eq : F ∘ G =ᶠ[𝓝 (j x)] id := by
    rw [← hj.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [eF,eG] with y hy gy
    exact (congrArg F gy).trans hy
  have dg := ((dG.contDiffAt (b.mem_nhds n)).differentiableAt (by simp)).hasFDerivAt
  have mg : G (j x) ∈ V := by rw [eG.self_of_nhds]; exact m
  have df := ((dF.contDiffAt (o.mem_nhds mg)).differentiableAt (by simp)).hasFDerivAt
  have lin := (df.comp (j x) dg).unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)
  have inj : Function.Injective (fderiv ℝ G (j x)) := by
    intro y z h
    have w := congrArg (fderiv ℝ F (G (j x))) h
    exact (DFunLike.congr_fun lin y).symm.trans (w.trans (DFunLike.congr_fun lin z))
  obtain ⟨A,hA,hg,da⟩ := Surgery.Radial.smoothInverse b dG n inj
  refine ⟨A.restrOpen W b,⟨hA,n⟩,?_,da.mono inter_subset_left,?_⟩
  · rw [OpenPartialHomeomorph.coe_restrOpen,hg]
    exact dG.mono inter_subset_right
  · rw [OpenPartialHomeomorph.coe_restrOpen,hg]
    exact eG


def RelativeForwardConstruction : Prop :=
  ∀ (l r a b : ℝ), l < r → a < b →
    let U : Set Plane := Ioo l r ×ˢ Ioo a b
    ∀ (B : Set Plane) (f : U → B), IsEmbedding f →
    ∀ (p : Plane → ℝ) (c v u : ℝ), 0 < u → u < v →
      ((p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) →
      (∀ x : U, |p x.val - c| = u →
        ∃ A : OpenPartialHomeomorph Plane Plane, (f x).val ∈ A.source ∧
          ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
          ∀ᶠ y in 𝓝 x, A (f y).val = y.val) →
      Forward f (fun x => |p x.val - c|) u

theorem reduce_to_forward (step : RelativeForwardConstruction) : plane_strip_smoothingSpec := by
  apply reduce_to_coordinates
  intro l r a b hl ha U B f hf p c v u hu hv axes reg
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hc : Continuous p := by
    rcases axes with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact continuous_fst
    · exact continuous_snd
  exact coordinates_of_forward hU hf ((hc.comp continuous_subtype_val).sub continuous_const).abs
    (step l r a b hl ha B f hf p c v u hu hv axes
      (fun x hx => inverse_chart hU hf (reg x hx).self_of_nhds))


open scoped Manifold

section Approximation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth approximation on an open image, relative to closed subsets of the
source on which local smooth representatives are prescribed. -/
lemma relative_approx {X : Type} [TopologicalSpace X] {j : X → Plane}
    (hj : IsOpenEmbedding j) {g : X → E} (hg : Continuous g)
    {S : Set X} (hs : IsClosed S)
    (loc : ∀ x ∈ S, ∃ G : Plane → E, ContDiffAt ℝ ∞ G (j x) ∧
      (G ∘ j) =ᶠ[𝓝 x] g ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G (j y))
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Plane → E, ContDiffOn ℝ ∞ F (range j) ∧
      (∀ x, dist (F (j x)) (g x) < ε) ∧ EqOn (F ∘ j) g S := by
  let V : TopologicalSpace.Opens Plane := ⟨range j,hj.isOpen_range⟩
  let e : X ≃ₜ V := hj.isEmbedding.toHomeomorph
  let h : V → E := g ∘ e.symm
  let W : Set V := {x | ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,E) ∞ h x}
  have hw : W ∈ 𝓝ˢ (e.symm ⁻¹' S) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨G,_,eg,cg⟩ := loc (e.symm x) hx
    have eq : (fun z : V => G z.val) =ᶠ[𝓝 x] h := by
      filter_upwards [e.symm.continuous.continuousAt.eventually eg] with z hz
      have ez : j (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
      exact (congrArg G ez.symm).trans hz
    filter_upwards [eq.eventuallyEq_nhds,e.symm.continuous.continuousAt.eventually cg] with z ez cz
    have zj : j (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    rw [zj] at cz
    exact (contMDiffAt_subtype_iff (U := V) (x := z) (f := G) |>.mpr
      (contMDiffAt_iff_contDiffAt.mpr cz)).congr_of_eventuallyEq ez.symm
  let _ : LocallyCompactSpace V := hj.isOpen_range.locallyCompactSpace
  obtain ⟨F,close,fix,_⟩ := (show Continuous h from hg.comp e.symm.continuous
    ).exists_contMDiff_approx_and_eqOn 𝓘(ℝ,Plane) ⊤ (continuous_const (y := ε))
      (fun _ => he) (hs.preimage e.symm.continuous) hw
      (fun z hz => ContMDiffAt.contMDiffWithinAt hz)
  let A := Function.extend (Subtype.val : V → Plane) (⇑F) 0
  have ea : (fun z : V => A z.val) = ⇑F := Function.extend_comp Subtype.val_injective _ _
  have ev (x : X) : A (j x) = F (e x) := congrFun ea (e x)
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    have hA : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,E) ∞ (fun z : V => A z.val) := ea.symm ▸ F.contMDiff
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_subtype_iff (U := V) (f := A)).mp (hA ⟨x,hx⟩))).contDiffWithinAt
  · intro x
    rw [ev]
    simpa [h] using close (e x)
  · intro x hx
    change A (j x) = g x
    rw [ev,fix (show e x ∈ e.symm ⁻¹' S by simpa using hx)]
    simp [h]
end Approximation

lemma approx_inverse (hU : IsOpen U) (hf : IsEmbedding f)
    {S : Set U} (hs : IsClosed S)
    (reg : ∀ x ∈ S, matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {G : Plane → Plane} (hG : ContDiffOn ℝ ∞ G U) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Plane → Plane, ContDiffOn ℝ ∞ F (range (Subtype.val ∘ f)) ∧
      (∀ x : U, dist (F (f x).val) (G x.val) < ε) ∧
      ∀ x ∈ S, F (f x).val = G x.val := by
  let j : U → Plane := Subtype.val ∘ f
  have hj : IsOpenEmbedding j :=
    planar_open hU.isOpenEmbedding_subtypeVal (continuous_subtype_val.comp hf.continuous)
      (Subtype.val_injective.comp hf.injective)
  apply relative_approx (g := G ∘ Subtype.val) hj
    (hG.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)) hs _ ε he
  intro x hx
  obtain ⟨A,m,dA,_,eq⟩ := inverse_chart hU hf (reg x hx)
  have sm : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (G ∘ A) (j y) := by
    filter_upwards [eq,hj.continuous.continuousAt.eventually (A.open_source.mem_nhds m)]
      with y hy my
    have mem : A (j y) ∈ U := hy.symm ▸ y.property
    exact (hG.contDiffAt (hU.mem_nhds mem)).comp _ (dA.contDiffAt (A.open_source.mem_nhds my))
  exact ⟨G ∘ A,sm.self_of_nhds,eq.mono (fun y hy => congrArg G hy),sm⟩

lemma proper_near {X : Type} [TopologicalSpace X] {g h : X → ℝ}
    (hg : IsProperMap g) (ch : Continuous h) (ε : ℝ) (he : ∀ x, dist (h x) (g x) < ε) :
    IsProperMap h := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨ch,fun K hK => ?_⟩
  apply (hg.isCompact_preimage (hK.cthickening (r := ε))).of_isClosed_subset
    (hK.isClosed.preimage ch)
  intro x hx
  exact Metric.mem_cthickening_of_dist_le (g x) (h x) ε K hx
    (by rw [dist_comm]; exact (he x).le)

def logit (a b t : ℝ) : ℝ := Real.log ((t-a)/(b-t))

def logistic (a b t : ℝ) : ℝ := (a + b * Real.exp t) / (1 + Real.exp t)

lemma logistic_mem {a b : ℝ} (hab : a < b) (t : ℝ) : logistic a b t ∈ Ioo a b := by
  have h := Real.exp_pos t
  exact ⟨(lt_div_iff₀ (by positivity : 0 < 1 + Real.exp t)).mpr (by nlinarith),
    (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp t)).mpr (by nlinarith)⟩

lemma logistic_logit {a b t : ℝ} (ht : t ∈ Ioo a b) : logistic a b (logit a b t) = t := by
  have l := sub_pos.mpr ht.1
  have r := sub_pos.mpr ht.2
  unfold logistic logit
  rw [Real.exp_log (by positivity)]
  apply (div_eq_iff (by positivity)).mpr
  field_simp
  ring

lemma logit_logistic {a b : ℝ} (hab : a < b) (t : ℝ) : logit a b (logistic a b t) = t := by
  have m := logistic_mem hab t
  unfold logit
  rw [show (logistic a b t - a) / (b - logistic a b t) = Real.exp t from
    (div_eq_iff (sub_pos.mpr m.2).ne').mpr (by unfold logistic; field_simp; ring)]
  exact Real.log_exp t

lemma smooth_logistic (a b : ℝ) : ContDiff ℝ ∞ (logistic a b) := by
  unfold logistic
  fun_prop (disch := intros; positivity)

lemma smooth_logit (a b : ℝ) : ContDiffOn ℝ ∞ (logit a b) (Ioo a b) := by
  intro t ht
  have l := sub_pos.mpr ht.1
  have r := sub_pos.mpr ht.2
  unfold logit
  fun_prop (disch := positivity)

variable {v : ℝ}

lemma band_chart {l r a b c : ℝ} (hl : l < r) (ha : a < b)
    {p : Plane → ℝ}
    (axes : (p = Prod.fst ∧ l = c - v ∧ r = c + v) ∨
       (p = Prod.snd ∧ a = c - v ∧ b = c + v)) :
    Nonempty (BandChart (Ioo l r ×ˢ Ioo a b) (fun x => |p x.val - c|) v) := by
  rcases axes with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨⟨fun x => (x.1-c,logit a b x.2), fun y => (y.1+c,logistic a b y.2),
      ?_,?_,fun _ => rfl,?_,?_,?_⟩⟩
    · exact (contDiffOn_fst.sub contDiffOn_const).prodMk
        ((smooth_logit a b).comp contDiffOn_snd (fun _ h => h.2))
    · exact (contDiff_fst.add contDiff_const).prodMk ((smooth_logistic a b).comp contDiff_snd)
    · intro x
      exact Prod.ext (sub_add_cancel _ _) (logistic_logit x.property.2)
    · intro y
      exact Prod.ext (add_sub_cancel_right _ _) (logit_logistic ha _)
    · intro y hy
      obtain ⟨m,n⟩ := abs_lt.mp hy
      exact ⟨show y.1+c ∈ Ioo (c-v) (c+v) from ⟨by linarith,by linarith⟩,logistic_mem ha _⟩
  · refine ⟨⟨fun x => (x.2-c,logit l r x.1), fun y => (logistic l r y.2,y.1+c),
      ?_,?_,fun _ => rfl,?_,?_,?_⟩⟩
    · exact (contDiffOn_snd.sub contDiffOn_const).prodMk
        ((smooth_logit l r).comp contDiffOn_fst (fun _ h => h.1))
    · exact ((smooth_logistic l r).comp contDiff_snd).prodMk (contDiff_fst.add contDiff_const)
    · intro x
      exact Prod.ext (logistic_logit x.property.1) (sub_add_cancel _ _)
    · intro y
      exact Prod.ext (add_sub_cancel_right _ _) (logit_logistic hl _)
    · intro y hy
      obtain ⟨m,n⟩ := abs_lt.mp hy
      exact ⟨logistic_mem hl _,show y.1+c ∈ Ioo (c-v) (c+v) from ⟨by linarith,by linarith⟩⟩

namespace BandChart

variable (C : BandChart U d v)

def height (x : Core d u) := (C.toBand (coord x)).2

lemma proper_height (hu : u < v) : IsProperMap (C.height (u := u)) := by
  have cont : Continuous (C.height (u := u)) :=
    (C.to_smooth.continuousOn.comp_continuous coord_embedding.continuous
      (fun x => x.val.property)).snd
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cont,fun K hK => ?_⟩
  rw [coord_embedding.isCompact_iff]
  have eq : coord '' ((C.height (u := u)) ⁻¹' K) =
      C.fromBand '' (Icc (-u) u ×ˢ K) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨C.toBand (coord x),⟨?_,hx⟩,C.left x.val⟩
      exact abs_le.mp ((C.width x.val).le.trans x.property)
    · rintro ⟨y,⟨hy,my⟩,rfl⟩
      have h : |y.1| ≤ u := abs_le.mpr hy
      let x : U := ⟨C.fromBand y,C.inside y (h.trans_lt hu)⟩
      have e : C.toBand x.val = y := C.right y
      have m : d x ≤ u := by rw [← C.width x,e]; exact h
      refine ⟨⟨x,m⟩,?_,rfl⟩
      change (C.toBand x.val).2 ∈ K
      rwa [e]
  rw [eq]
  exact (isCompact_Icc.prod hK).image C.from_smooth.continuous
end BandChart

theorem smooth_band_approximation (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (C : BandChart U d v) {w : ℝ} (hw : w < u) (hu : u < v)
    (reg : ∀ x : U, w ≤ d x → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {ε : ℝ} (he : 0 < ε) (small : ε ≤ u - w) :
    ∃ A : BandMap f C u, (∀ x : U, dist (A.map (f x).val) (C.toBand x.val) < ε) ∧
      ∀ x : U, w ≤ d x → A.map (f x).val = C.toBand x.val := by
  obtain ⟨F,smooth,close,fix⟩ :=
    approx_inverse hU hf (isClosed_le (continuous_const (y := w)) hd) reg C.to_smooth ε he
  have bound (x : U) : dist (F (f x).val).1 (C.toBand x.val).1 < ε ∧
      dist (F (f x).val).2 (C.toBand x.val).2 < ε := max_lt_iff.mp (close x)
  refine ⟨⟨F,smooth,?_,?_,?_⟩,close,fix⟩
  · intro x hx
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (hw.trans_eq hx.symm))] with y hy
    exact fix y (le_of_lt hy)
  · intro x hx
    rcases le_or_gt w (d x) with h|h
    · rw [fix x h,C.width]
      exact hx
    have b := (bound x).1
    rw [Real.dist_eq] at b
    have tri := abs_add_le ((F (f x).val).1 - (C.toBand x.val).1) (C.toBand x.val).1
    rw [sub_add_cancel,C.width] at tri
    linarith
  · have c : Continuous (fun x : Core d u => (F (f x.val).val).2) :=
      (smooth.continuousOn.comp_continuous
        (continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val))
        (fun x => mem_range_self (f := Subtype.val ∘ f) x.val)).snd
    exact proper_near (C.proper_height hu) c ε fun x => (bound x.val).2

lemma BandChart.regular_inverse (C : BandChart U d v) (hU : IsOpen U)
    (y : Plane) (hy : |y.1| < v) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt C.fromBand (L : Plane →L[ℝ] Plane) y := by
  have m := C.inside y hy
  have df := (C.from_smooth.differentiable (by simp) y).hasFDerivAt
  have dg := ((C.to_smooth.contDiffAt (hU.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have lin := (dg.comp y df).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    (Eventually.of_forall C.right))
  let D := fderiv ℝ C.fromBand y
  have inj : Function.Injective D := by
    intro a b h
    have w := congrArg (fderiv ℝ C.toBand (C.fromBand y)) h
    exact (DFunLike.congr_fun lin a).symm.trans (w.trans (DFunLike.congr_fun lin b))
  have bij : Function.Bijective D :=
    ⟨inj,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,df⟩

lemma BandMap.forward {C : BandChart U d v} (A : BandMap f C u)
    (hU : IsOpen U) (hu : u < v) (reg : RegularOn A.map (middleImage f d u)) :
    Forward f d u := by
  refine ⟨C.fromBand ∘ A.map,?_,?_,⟨fun z => (C.toBand z).2,?_,?_⟩,?_,?_⟩
  · intro x
    rcases lt_or_eq_of_le (show d x.val ≤ u from x.property) with h|h
    · let y := A.map (f x.val).val
      have m : |y.1| < u := A.inside _ h
      let z : U := ⟨C.fromBand y,C.inside y (m.trans hu)⟩
      have dz : d z < u := by
        rw [← C.width,show C.toBand z.val = y from C.right y]
        exact m
      exact ⟨⟨z,dz.le⟩,rfl,fun _ => dz⟩
    · exact ⟨x,((congrArg C.fromBand (A.fixed _ h).self_of_nhds).trans (C.left _)).symm,id⟩
  · intro x hx
    filter_upwards [continuous_subtype_val.continuousAt.eventually (A.fixed x.val hx)] with y hy
    exact (congrArg C.fromBand hy).trans (C.left y.val)
  · exact C.to_smooth.snd.continuousOn.mono (by rintro _ ⟨x,rfl⟩; exact x.val.property)
  · simpa only [Function.comp_apply,C.right] using A.proper
  · exact C.from_smooth.comp_contDiffOn (A.smooth.mono (image_subset_range _ _))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨L,hL⟩ := reg _ ⟨x,hx,rfl⟩
    obtain ⟨D,hD⟩ := C.regular_inverse hU _ ((A.inside x hx).trans hu)
    exact ⟨L.trans D,hD.comp _ hL⟩

open MeasureTheory

/-- A version of Euclidean Sard that accepts product coordinates. -/
lemma regular_in_open {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {Ω : Set E} (ho : IsOpen Ω)
    {g : E → G} (hg : ContDiffOn ℝ ∞ g Ω) {W : Set G} (hw : IsOpen W) (ne : W.Nonempty) :
    ∃ t ∈ W, ∀ x ∈ Ω, g x = t → Function.Surjective (fderiv ℝ g x) := by
  let m := Module.finrank ℝ E
  let n := Module.finrank ℝ G
  let L : E ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let R : G ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let D := L.symm ⁻¹' Ω
  let F := R ∘ g ∘ L.symm
  have hs : ContDiffOn ℝ ∞ F D :=
    R.contDiff.comp_contDiffOn (hg.comp L.symm.contDiff.contDiffOn (fun _ h => h))
  have null := SmoothManifolds.Ch04.euclidean_sard m n D F
    (ho.preimage L.symm.continuous) hs
  have pos := (R.isOpenMap W hw).measure_pos volume (ne.image R)
  obtain ⟨t,ht,out⟩ := not_subset.mp (show ¬ R '' W ⊆
      F '' SmoothManifolds.Ch04.criticalSet D F from
    fun inc => pos.ne' (measure_mono_null inc null))
  obtain ⟨w,hw,rfl⟩ := ht
  refine ⟨w,hw,?_⟩
  rintro x hx rfl
  have hmem : L x ∈ D := by simp [D,hx]
  have sur : Function.Surjective (fderiv ℝ F (L x)) := by
    by_contra h
    exact out ⟨L x,⟨hmem,h⟩,by simp [F]⟩
  have der := ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dex := L.symm.hasFDerivAt (x := L x)
  have der' : HasFDerivAt g (fderiv ℝ g x) (L.symm (L x)) := by simpa using der
  have chain := (R.hasFDerivAt.comp (L x) (der'.comp _ dex)).fderiv
  intro v
  obtain ⟨z,hz⟩ := sur (R v)
  unfold F at hz
  rw [chain] at hz
  exact ⟨L.symm z,R.injective hz⟩

namespace BandMap
variable {C : BandChart U d v} (A : BandMap f C u)

def Good (t : ℝ) := ∀ y ∈ range (Subtype.val ∘ f), A.level y = t →
    Function.Surjective (fderiv ℝ A.level y)

lemma cut (hU : IsOpen U) (hf : IsEmbedding f) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Ioo a b, A.Good t := by
  have hj := planar_open hU.isOpenEmbedding_subtypeVal
    (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective)
  exact regular_in_open hj.isOpen_range A.smooth.snd isOpen_Ioo (nonempty_Ioo.mpr h)

lemma regular_cuts (hU : IsOpen U) (hf : IsEmbedding f) :
    ∃ t : ℤ → ℝ, StrictMono t ∧ (∀ i, ↑i < t i ∧ t i < ↑i + 1) ∧ ∀ i, A.Good (t i) := by
  choose t ht good using fun i : ℤ => A.cut hU hf (show (i : ℝ) < ↑i + 1 by linarith)
  refine ⟨t,?_,ht,good⟩
  intro i j h
  have lt : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  exact (ht i).2.trans (lt.trans_lt (ht j).1)

def slab (a b : ℝ) : Set (Core d u) :=
  (fun x : Core d u => A.level (f x.val).val) ⁻¹' Icc a b

lemma compact_slab (a b : ℝ) : IsCompact (A.slab a b) :=
  A.proper.isCompact_preimage isCompact_Icc
end BandMap

namespace Tilt
abbrev Cov := Plane →L[ℝ] ℝ
abbrev Param := ℝ × Cov

def affine (p : Param) (x : Plane) := p.1 + p.2 x
def perturb (h ρ : Plane → ℝ) (p : Param) (x : Plane) :=
  h x + ρ x * affine p x

def slope (h ρ : Plane → ℝ) (z : Plane × ℝ) : Cov :=
  -(ρ z.1)⁻¹ • (fderiv ℝ h z.1 + z.2 • fderiv ℝ ρ z.1)

def params (h ρ : Plane → ℝ) (z : Plane × ℝ) : Param :=
  (z.2 - slope h ρ z z.1, slope h ρ z)

variable {Ω : Set Plane} {h ρ : Plane → ℝ}

lemma smooth_params (ho : IsOpen Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    (hr : ContDiff ℝ ∞ ρ) (nz : ∀ x ∈ Ω, ρ x ≠ 0) :
    ContDiffOn ℝ ∞ (params h ρ) (Ω ×ˢ (univ : Set ℝ)) := by
  have dh : ContDiffOn ℝ ∞ (fderiv ℝ h) Ω := hh.fderiv_of_isOpen ho (by simp)
  have dr : ContDiff ℝ ∞ (fderiv ℝ ρ) := hr.fderiv_right (by simp)
  have ds : ContDiffOn ℝ ∞ (slope h ρ) (Ω ×ˢ (univ : Set ℝ)) := by
    exact (((hr.comp contDiff_fst).contDiffOn.inv (fun z hz => nz _ hz.1)).neg).smul
      ((dh.comp contDiffOn_fst (fun _ hz => hz.1)).add
        (contDiffOn_snd.smul (dr.comp contDiff_fst).contDiffOn))
  exact (contDiffOn_snd.sub (ds.clm_apply contDiffOn_fst)).prodMk ds

lemma smooth_perturb (hh : ContDiffOn ℝ ∞ h Ω) (hr : ContDiff ℝ ∞ ρ) (p : Param) :
    ContDiffOn ℝ ∞ (perturb h ρ p) Ω :=
  hh.add (hr.contDiffOn.mul (contDiffOn_const.add p.2.contDiff.contDiffOn))

def lift (p : Param) (x : Plane) := (x,affine p x)

lemma param_identity (p : Param) (x : Plane) (hh : DifferentiableAt ℝ h x)
    (hr : DifferentiableAt ℝ ρ x) (m : ρ x ≠ 0) :
    let r := (ρ x)⁻¹ • fderiv ℝ (perturb h ρ p) x
    params h ρ (lift p x) = (p.1 + r x, p.2 - r) := by
  have da : HasFDerivAt (affine p) p.2 x := p.2.hasFDerivAt.const_add p.1
  have de : fderiv ℝ (perturb h ρ p) x =
      fderiv ℝ h x + (ρ x • p.2 + affine p x • fderiv ℝ ρ x) :=
    (hh.hasFDerivAt.add (hr.hasFDerivAt.mul da)).fderiv
  have es : slope h ρ (lift p x) = p.2 - (ρ x)⁻¹ • fderiv ℝ (perturb h ρ p) x := by
    rw [de]
    apply ContinuousLinearMap.ext
    intro y
    simp [slope,lift]
    field_simp
    ring
  dsimp only [params]
  rw [es]
  apply Prod.ext
  · simp [lift,affine]; ring
  · rfl

lemma param_rank : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ Param := by
  have he : (Plane →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cov := LinearMap.toContinuousLinearMap
  unfold Param
  rw [Module.finrank_prod,Module.finrank_prod (M := ℝ) (M' := Cov),← he.finrank_eq,Module.finrank_linearMap]
  simp [add_comm]

set_option maxHeartbeats 800000 in
lemma morse_of_regular (ho : IsOpen Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    (hr : ContDiff ℝ ∞ ρ) (nz : ∀ x ∈ Ω, ρ x ≠ 0) (p : Param)
    (hp : ∀ z ∈ Ω ×ˢ (univ : Set ℝ), params h ρ z = p →
      Function.Surjective (fderiv ℝ (params h ρ) z)) : MorseOn (perturb h ρ p) Ω := by
  intro x hx crit
  let g := perturb h ρ p
  let r : Plane → Cov := fun y => (ρ y)⁻¹ • fderiv ℝ g y
  have er : r x = 0 := by simp [r,g,crit]
  have eq : params h ρ ∘ lift p =ᶠ[𝓝 x] fun y => (p.1 + r y y,p.2 - r y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact param_identity p y (hh.differentiableOn (by simp) |>.differentiableAt (ho.mem_nhds hy))
      (hr.differentiable (by simp) y) (nz y hy)
  have m : lift p x ∈ Ω ×ˢ (univ : Set ℝ) := ⟨hx,mem_univ _⟩
  have val : params h ρ (lift p x) = p := by
    simpa [er] using eq.eq_of_nhds
  have inj : Function.Injective (fderiv ℝ (params h ρ) (lift p x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank param_rank
      (f := (fderiv ℝ (params h ρ) (lift p x)).toLinearMap)).mpr (hp _ m val)
  have a := ((smooth_params ho hh hr nz).contDiffAt
    ((ho.prod isOpen_univ).mem_nhds m)).differentiableAt (by simp)
  have dl := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (p.2.hasFDerivAt.const_add p.1)
  have dg : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω :=
    (smooth_perturb hh hr p).fderiv_of_isOpen ho (by simp)
  have b := ((dg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have c := ((hr.differentiable (by simp) x).inv (nz x hx)).hasFDerivAt
  have dr := (c.smul b)
  have de := ((dr.clm_apply (hasFDerivAt_id x)).const_add p.1).prodMk (dr.const_sub p.2)
  have lin := (a.hasFDerivAt.comp x dl).unique (de.congr_of_eventuallyEq eq)
  intro y z he
  change fderiv ℝ g x = 0 at crit
  change fderiv ℝ (fderiv ℝ g) x y = fderiv ℝ (fderiv ℝ g) x z at he
  have w := congrArg Prod.fst (inj (a₁ := (ContinuousLinearMap.id ℝ Plane).prod p.2 y)
    (a₂ := (ContinuousLinearMap.id ℝ Plane).prod p.2 z) (by
      rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,lin]
      simp [ContinuousLinearMap.flip_apply, crit, he, show (ρ⁻¹ • fderiv ℝ g) x = 0 from er]))
  exact w

lemma weight (ho : IsOpen Ω) :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ Function.support ρ = Ω ∧ (∀ x, 0 ≤ ρ x) ∧
      ∀ x, |ρ x| * (1 + ‖x‖) ≤ 2 := by
  obtain ⟨b,hb,sb,ib⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  let D := fun x : Plane => (1 + x.1^2 + x.2^2)
  have pos (x) : 0 < D x := by unfold D; positivity
  refine ⟨fun x => b x / D x, sb.div (by unfold D; fun_prop) (fun x => (pos x).ne'),?_,
    fun x => div_nonneg (ib (mem_range_self x)).1 (pos x).le,?_⟩
  · rw [← hb]
    ext x
    simp [Function.mem_support,(pos x).ne']
  intro x
  have m : b x ∈ Icc (0 : ℝ) 1 := ib (mem_range_self x)
  rw [abs_div,abs_of_pos (pos x),abs_of_nonneg m.1,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pos x)).mpr
  apply (mul_le_mul_of_nonneg_right m.2 (show 0 ≤ 1 + ‖x‖ by positivity)).trans
  rw [one_mul,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold D
  rw [add_comm,← le_sub_iff_add_le,max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;>
    nlinarith [sq_nonneg (x.1-1),sq_nonneg (x.1+1),sq_nonneg (x.2-1),sq_nonneg (x.2+1)]



abbrev Space := Plane × ℝ

def nonsingular (P : Space → Param) (x : Space) :=
  ∃ L : Space ≃L[ℝ] Param, (L : Space →L[ℝ] Param) = fderiv ℝ P x

lemma nonsingular_iff (P : Space → Param) (x : Space) :
    nonsingular P x ↔ Function.Surjective (fderiv ℝ P x) := by
  constructor
  · rintro ⟨L,hL⟩
    rw [← hL]
    exact L.surjective
  · intro h
    let D := fderiv ℝ P x
    have bij : Function.Bijective D := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      param_rank (f := D.toLinearMap)).mpr h,h⟩
    exact ⟨(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

lemma generic_regular {S : Set Space} (ho : IsOpen S) {P : Space → Param}
    (hp : ContDiffOn ℝ ∞ P S) :
    ∀ᶠ p in residual Param, ∀ x ∈ S, P x = p → nonsingular P x := by
  let bad : Set S := {x | ¬ nonsingular P x.val}
  have closed : IsClosed bad := by
    have c : Continuous (fun x : S => fderiv ℝ P x.val) :=
      (hp.continuousOn_fderiv_of_isOpen ho (by simp)).comp_continuous continuous_subtype_val
        (fun x => x.property)
    exact (ContinuousLinearEquiv.isOpen.preimage c).isClosed_compl
  let _ : LocallyCompactSpace S := ho.locallyCompactSpace
  let K := fun n => (compactCovering S n ∩ bad)
  let V := fun n => (P ∘ Subtype.val) '' K n
  have gen : ∀ᶠ p in residual Param, ∀ n : ℕ, p ∉ V n := by
    apply eventually_countable_forall.mpr
    intro n
    have hv : IsCompact (V n) := ((isCompact_compactCovering S n).inter_right closed).image
      (hp.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property))
    apply residual_of_dense_open hv.isClosed.isOpen_compl
    apply dense_iff_inter_open.mpr
    intro W hw hn
    obtain ⟨p,hp,reg⟩ := regular_in_open ho hp hw hn
    refine ⟨p,hp,?_⟩
    rintro ⟨x,⟨_,hx⟩,eq⟩
    exact hx ((nonsingular_iff _ _).mpr (reg _ x.property eq))
  filter_upwards [gen] with p h
  rintro x hx rfl
  obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hx⟩ : S)
  exact of_not_not fun b => h n ⟨⟨x,hx⟩,⟨hn,b⟩,rfl⟩

/-- Generically any two critical value functions agreeing at a parameter
have the same derivative there, provided they are continuous nearby. -/
lemma generic_coincidence (g h : Param → ℝ) :
    ∀ᶠ p in residual Param, (∀ᶠ q in 𝓝 p, ContinuousAt g q ∧ ContinuousAt h q) →
      g p = h p → g =ᶠ[𝓝 p] h := by
  let S := {p | g p = h p}
  have nd : IsNowhereDense (frontier (closure S)) := by
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro p hp hn
    rw [isClosed_frontier.closure_eq] at hn
    exact hp.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hn (frontier_subset_closure.trans_eq isClosed_closure.closure_eq)))
  filter_upwards [show (frontier (closure S))ᶜ ∈ residual Param from nd.isMeagre] with p hp
  intro c eq
  have hm : p ∈ interior (closure S) := by
    by_contra n
    exact hp ⟨subset_closure (subset_closure (show p ∈ S from eq)),n⟩
  filter_upwards [c,mem_interior_iff_mem_nhds.mp hm] with q cq mq
  have : (𝓝[S] q).NeBot := mem_closure_iff_clusterPt.mp mq
  exact tendsto_nhds_unique_of_eventuallyEq
    (cq.1.continuousWithinAt (s := S)) (cq.2.continuousWithinAt (s := S))
    (eventually_mem_nhdsWithin.mono fun _ h => h)

def value (h ρ : Plane → ℝ) (s : Param → Space) (p : Param) := perturb h ρ p (s p).1



lemma value_cont {s : Param → Space} {p : Param} (cs : ContinuousAt s p)
    (ch : ContinuousAt h (s p).1) (cr : Continuous ρ) :
    ContinuousAt (value h ρ s) p := by
  have c : ContinuousAt (fun q => (s q).1) p := cs.fst
  exact (ch.comp (f := fun q => (s q).1) c).add ((cr.continuousAt.comp c).mul
    (continuous_fst.continuousAt.add (continuous_snd.continuousAt.clm_apply c)))

lemma value_derivative {s : Param → Space} {p : Param} (ds : DifferentiableAt ℝ s p)
    (dh : DifferentiableAt ℝ h (s p).1) (dr : DifferentiableAt ℝ ρ (s p).1)
    (crit : fderiv ℝ (perturb h ρ p) (s p).1 = 0) (v : Param) :
    fderiv ℝ (value h ρ s) p v = ρ (s p).1 * affine v (s p).1 := by
  have df : DifferentiableAt ℝ (perturb h ρ p) (s p).1 :=
    dh.add (dr.mul (p.2.differentiableAt.const_add _))
  have a := ds.hasFDerivAt.fst
  have b := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const p
  have c := b.fst.add (b.snd.clm_apply a)
  have d := (df.hasFDerivAt.comp p a).add ((dr.hasFDerivAt.comp p a).mul c)
  have eq : value h ρ s =ᶠ[𝓝 p] fun q =>
      perturb h ρ p (s q).1 + ρ (s q).1 * affine (q-p) (s q).1 := by
    filter_upwards with q
    simp [value,perturb,affine]
    ring
  have w := (d.congr_of_eventuallyEq (f₁ := value h ρ s) eq).fderiv
  rw [w,crit]
  simp [affine,ContinuousLinearMap.flip_apply,mul_add]

lemma value_separates {x y : Plane} (hx : ρ x ≠ 0)
    (eq : ∀ v : Param, ρ x * affine v x = ρ y * affine v y) : x = y := by
  have e : ρ x = ρ y := by simpa [affine] using eq (1,0)
  have l (L : Cov) : L x = L y := by
    have a := eq (0,L)
    rw [← e] at a
    exact mul_left_cancel₀ hx (by simpa [affine] using a)
  exact Prod.ext (l (ContinuousLinearMap.fst ℝ ℝ ℝ)) (l (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma branch_exists {S : Set Space} (ho : IsOpen S) {P : Space → Param}
    (hp : ContDiffOn ℝ ∞ P S) :
    ∃ T : Set (OpenPartialHomeomorph Space Param), T.Countable ∧
    ∀ z ∈ S, nonsingular P z → ∃ e ∈ T, z ∈ e.source ∧ (e : Space → Param) = P := by
  let I := {z : Space // z ∈ S ∧ nonsingular P z}
  have ex (z : I) : ∃ e : OpenPartialHomeomorph Space Param,
      z.val ∈ e.source ∧ (e : Space → Param) = P := by
    obtain ⟨L,hL⟩ := z.property.2
    have hs := hp.contDiffAt (ho.mem_nhds z.property.1)
    have hd : HasFDerivAt P (L : Space →L[ℝ] Param) z.val := by
      rw [hL]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    exact ⟨hs.toOpenPartialHomeomorph P hd n,hs.mem_toOpenPartialHomeomorph_source hd n,rfl⟩
  choose e m he using ex
  obtain ⟨T,c,cover⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z => (e z).source)
    (fun _ => OpenPartialHomeomorph.open_source _)
  refine ⟨e '' T,c.image _,?_⟩
  intro z hz nz
  have mem : z ∈ ⋃ i ∈ T, (e i).source := cover.symm ▸ mem_iUnion.mpr ⟨⟨z,hz,nz⟩,m _⟩
  obtain ⟨i,mi,mz⟩ := mem_iUnion₂.mp mem
  exact ⟨e i,mem_image_of_mem e mi,mz,he i⟩

set_option maxHeartbeats 800000 in
theorem generic_tilt (ho : IsOpen Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    (hr : ContDiff ℝ ∞ ρ) (nz : ∀ x ∈ Ω, ρ x ≠ 0) :
    ∀ᶠ p in residual Param, MorseOn (perturb h ρ p) Ω ∧ Distinct (perturb h ρ p) Ω := by
  let P := params h ρ
  let S := Ω ×ˢ (univ : Set ℝ)
  have os : IsOpen S := ho.prod isOpen_univ
  have sm : ContDiffOn ℝ ∞ P S := smooth_params ho hh hr nz
  obtain ⟨T,ct,cov⟩ := branch_exists os sm
  let W := fun e : OpenPartialHomeomorph Space Param => value h ρ e.symm
  have common : ∀ᶠ p in residual Param, ∀ e ∈ T, ∀ b ∈ T,
      (∀ᶠ q in 𝓝 p, ContinuousAt (W e) q ∧ ContinuousAt (W b) q) →
      W e p = W b p → W e =ᶠ[𝓝 p] W b :=
    (eventually_countable_ball ct).mpr fun e _ => (eventually_countable_ball ct).mpr
      fun b _ => generic_coincidence _ _
  filter_upwards [common,generic_regular os sm] with p cp rp
  refine ⟨morse_of_regular ho hh hr nz p (fun z m e => (nonsingular_iff _ _).mp (rp z m e)),?_⟩
  have branch (x : Plane) (m : x ∈ Ω) (crit : fderiv ℝ (perturb h ρ p) x = 0) :
      ∃ e ∈ T, W e p = perturb h ρ p x ∧
        (∀ᶠ q in 𝓝 p, ContinuousAt (W e) q) ∧
        ∀ v : Param, fderiv ℝ (W e) p v = ρ x * affine v x := by
    let z := lift p x
    have mz : z ∈ S := ⟨m,mem_univ _⟩
    have dh := ((hh.contDiffAt (ho.mem_nhds m)).differentiableAt (by simp))
    have dr := hr.differentiable (by simp) x
    have val : P z = p := by
      simpa [crit] using param_identity p x dh dr (nz x m)
    have ns := rp z mz val
    obtain ⟨e,me,src,he⟩ := cov z mz ns
    have ev : e z = p := (congrFun he z).trans val
    have inv : e.symm p = z := ev ▸ e.left_inv src
    have tgt : p ∈ e.target := ev ▸ e.map_source src
    obtain ⟨L,der⟩ := ns
    have d : HasFDerivAt e (L : Space →L[ℝ] Param) (e.symm p) := by
      rw [inv,he,der]
      exact ((sm.contDiffAt (os.mem_nhds mz)).differentiableAt (by simp)).hasFDerivAt
    have ds := (e.hasFDerivAt_symm tgt d).differentiableAt
    have mx : (e.symm p).1 = x := congrArg Prod.fst inv
    refine ⟨e,me,congrArg (perturb h ρ p) mx,?_,?_⟩
    · have mp : (e.symm p).1 ∈ Ω := mx.symm ▸ m
      filter_upwards [e.open_target.mem_nhds tgt,ds.continuousAt.fst.eventually (ho.mem_nhds mp)]
        with q hq mq
      exact value_cont (e.symm.continuousAt hq) (hh.continuousOn.continuousAt
        (ho.mem_nhds mq)) hr.continuous
    · intro v
      rw [← mx] at dh dr crit ⊢
      exact value_derivative ds dh dr crit v
  intro x mx cx y my cy eq
  obtain ⟨e,me,ex,ce,de⟩ := branch x mx cx
  obtain ⟨b,mb,ey,cb,db⟩ := branch y my cy
  have w := cp e me b mb (ce.and cb) (ex.trans (eq.trans ey.symm))
  apply value_separates (nz _ mx)
  intro v
  rw [← de,← db,w.fderiv_eq]

theorem relative_morse (ho : IsOpen Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    {V : Set Plane} (hv : ContDiffOn ℝ ∞ h V) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g V ∧ EqOn g h Ωᶜ ∧
      (∀ x ∈ Ωᶜ, DifferentiableAt ℝ h x → fderiv ℝ g x = fderiv ℝ h x) ∧
      (∀ x, dist (g x) (h x) < 3) ∧ MorseOn g Ω ∧ Distinct g Ω := by
  obtain ⟨ρ,hr,supp,nn,bnd⟩ := weight ho
  have nz (x) (m : x ∈ Ω) : ρ x ≠ 0 := (show x ∈ Function.support ρ by rwa [supp])
  have gen := generic_tilt ho hh hr nz
  obtain ⟨p,hp,⟨morse,distinct⟩⟩ := (dense_of_mem_residual gen).inter_open_nonempty
    _ (Metric.isOpen_ball (x := (0 : Param)) (ε := 1)) ⟨0,Metric.mem_ball_self one_pos⟩
  refine ⟨perturb h ρ p,smooth_perturb hv hr p,?_,?_,?_,morse,distinct⟩
  · intro x hx
    have hz : ρ x = 0 := Function.notMem_support.mp (by rwa [supp])
    simp [perturb,hz]
  · intro x hx dh
    have hz : ρ x = 0 := Function.notMem_support.mp (by rwa [supp])
    have hm : IsLocalMin ρ x := Eventually.of_forall fun y => hz.le.trans (nn y)
    have da : HasFDerivAt (affine p) p.2 x := p.2.hasFDerivAt.const_add p.1
    have de := (dh.hasFDerivAt.add ((hr.differentiable (by simp) x).hasFDerivAt.mul da)).fderiv
    rw [hz,hm.fderiv_eq_zero,zero_smul,smul_zero,add_zero,add_zero] at de
    exact de
  intro x
  have m : ‖p‖ < 1 := by simpa [Metric.mem_ball] using hp
  have l : ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := max_lt_iff.mp m
  have b : |affine p x| ≤ 1 + ‖x‖ := by
    apply (abs_add_le _ _).trans
    apply add_le_add (show |p.1| ≤ 1 from l.1.le)
    simpa [Real.norm_eq_abs] using (p.2.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right l.2.le (norm_nonneg x))
  rw [Real.dist_eq,perturb,add_sub_cancel_left,abs_mul]
  exact ((mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans (bnd x)).trans_lt (by norm_num)
end Tilt

namespace BandMap

variable {C : BandChart U d v} (A : BandMap f C u)

/-- At any point with a prescribed band germ, the height is a submersion. -/
lemma regular_at_fixed (hU : IsOpen U) (hf : IsEmbedding f) (x : U)
    (reg : matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (fix : ∀ᶠ y in 𝓝 x, A.map (f y).val = C.toBand y.val) :
    fderiv ℝ A.level (f x).val ≠ 0 := by
  let j : U → Plane := Subtype.val ∘ f
  have hj : IsOpenEmbedding j := planar_open hU.isOpenEmbedding_subtypeVal
    (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective)
  obtain ⟨V,G,o,m,dG,e⟩ := representative (j := j) IsEmbedding.subtypeVal x
    (fun n s p z hz => (reg n s p z hz).mp)
  let z := C.toBand x.val
  have eq : A.level ∘ G =ᶠ[𝓝 x.val] Prod.snd ∘ C.toBand := by
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq x]
    apply eventually_map.mpr
    filter_upwards [fix,e] with y hy gy
    exact (congrArg A.level gy).trans (congrArg Prod.snd hy)
  have dz : C.fromBand z = x.val := C.left x
  have pre : Tendsto C.fromBand (𝓝 z) (𝓝 x.val) :=
    dz ▸ C.from_smooth.continuous.tendsto z
  have iden : A.level ∘ G ∘ C.fromBand =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [pre.eventually eq] with y hy
    exact hy.trans (congrArg Prod.snd (C.right y))
  have d := ((A.smooth.snd.contDiffAt
    (hj.isOpen_range.mem_nhds (mem_range_self (f := j) x))).differentiableAt
      (by simp)).hasFDerivAt
  have df : HasFDerivAt A.level (fderiv ℝ A.level (f x).val) ((G ∘ C.fromBand) z) := by
    rw [Function.comp_apply,dz,e.self_of_nhds]
    exact d
  have dg := ((dG.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  rw [← dz] at dg
  have lin := (df.comp z (dg.comp z (C.from_smooth.differentiable
    (by simp) z).hasFDerivAt)).unique ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).congr_of_eventuallyEq iden)
  intro h
  rw [h] at lin
  have w := DFunLike.congr_fun lin (0,1)
  simp at w

lemma replace_level (hf : IsEmbedding f) (g : Plane → ℝ)
    (dg : ContDiffOn ℝ ∞ g (range (Subtype.val ∘ f)))
    (close : ∀ y, dist (g y) (A.level y) < 3)
    (eq : ∀ x : U, d x = u → ∀ᶠ y in 𝓝 x, g (f y).val = A.level (f y).val) :
    ∃ D : BandMap f C u, D.map = fun y => ((A.map y).1,g y) := by
  refine ⟨⟨_,A.smooth.fst.prodMk dg,?_,A.inside,?_⟩,rfl⟩
  · intro x hx
    filter_upwards [eq x hx,A.fixed x hx] with y hy fy
    exact (Prod.ext rfl hy : ((A.map (f y).val).1,g (f y).val) = A.map (f y).val).trans fy
  · refine proper_near A.proper ?_ 3 (fun x => close _)
    exact dg.continuousOn.comp_continuous
      (continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val))
      (fun x => mem_range_self (f := Subtype.val ∘ f) x.val)
end BandMap

theorem morse_band (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (C : BandChart U d v) {w : ℝ} (hw : w < u) (hu : u < v)
    (reg : ∀ x : U, w ≤ d x → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    ∃ A : BandMap f C u, Tilt.MorseOn A.level (range (Subtype.val ∘ f)) ∧
      Tilt.Distinct A.level (range (Subtype.val ∘ f)) ∧
      ∀ x : U, u ≤ d x → A.map (f x).val = C.toBand x.val := by
  obtain ⟨t,ht,htu⟩ := exists_between hw
  obtain ⟨A,_,fix⟩ := smooth_band_approximation hU hf hd C hw hu
    reg (sub_pos.mpr hw) le_rfl
  let j : U → Plane := Subtype.val ∘ f
  have hj : IsOpenEmbedding j := planar_open hU.isOpenEmbedding_subtypeVal
    (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective)
  have out (x : U) (hx : t ≤ d x) : j x ∈ (middleImage f d t)ᶜ := by
    rintro ⟨y,hy,ey⟩
    exact (not_lt.mpr hx) (hj.injective ey ▸ (show d y < t from hy))
  have smooth : ContDiffOn ℝ ∞ A.level (range j) := A.smooth.snd
  obtain ⟨g,dg,eq,der,close,morse,distinct⟩ := Tilt.relative_morse (middle_open (u := t) hU hf hd)
    (smooth.mono (image_subset_range _ _)) smooth
  have outside (x : U) (hx : t < d x) : ∀ᶠ y in 𝓝 x, g (j y) = A.level (j y) := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact eq (out y (le_of_lt hy))
  obtain ⟨D,hD⟩ := A.replace_level hf g dg close (fun x hx => outside x (htu.trans_eq hx.symm))
  have lev : D.level = g := by funext y; unfold BandMap.level; rw [hD]
  have fixed (x : U) (hx : t ≤ d x) : D.map (f x).val = C.toBand x.val := by
    rw [hD]
    exact (Prod.ext rfl (eq (out x hx)) :
      ((A.map (f x).val).1,g (f x).val) = A.map (f x).val).trans (fix x (ht.le.trans hx))
  have inner : ∀ y ∈ range j, fderiv ℝ g y = 0 → y ∈ middleImage f d t := by
    rintro _ ⟨x,rfl⟩ crit
    rcases lt_or_ge (d x) t with lt|ge
    · exact ⟨x,lt,rfl⟩
    have ne := A.regular_at_fixed hU hf x (reg x (ht.le.trans ge)) (by
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (ht.trans_le ge))] with y hy
      exact fix y (le_of_lt hy))
    have nz : fderiv ℝ g (j x) = fderiv ℝ A.level (j x) := by
      exact der _ (out x ge) ((smooth.contDiffAt
        (hj.isOpen_range.mem_nhds (mem_range_self x))).differentiableAt (by simp))
    exact (ne (nz.symm.trans crit)).elim
  refine ⟨D,?_,?_,fun x hx => fixed x (htu.le.trans hx)⟩
  · rw [lev]
    exact fun y m c => morse y (inner y m c) c
  · rw [lev]
    exact fun x mx cx y my cy => distinct x (inner x mx cx) cx y (inner y my cy) cy

namespace BandMap
variable {C : BandChart U d v} (A : BandMap f C u)

lemma critical_finite (hU : IsOpen U) (hf : IsEmbedding f)
    (morse : Tilt.MorseOn A.level (range (Subtype.val ∘ f))) (a b : ℝ) :
    (A.slab a b ∩ A.critical).Finite := by
  let j : U → Plane := Subtype.val ∘ f
  let i : Core d u → Plane := j ∘ Subtype.val
  have hj : IsOpenEmbedding j := planar_open hU.isOpenEmbedding_subtypeVal
    (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective)
  have hi : IsEmbedding i := hj.isEmbedding.comp IsEmbedding.subtypeVal
  have mem (x : Core d u) : i x ∈ range j := mem_range_self x.val
  let G := fderiv ℝ A.level
  have smooth : ContDiffOn ℝ ∞ G (range j) :=
    A.smooth.snd.fderiv_of_isOpen hj.isOpen_range (by simp)
  have closed : IsClosed A.critical :=
    isClosed_eq (smooth.continuousOn.comp_continuous hi.continuous mem) continuous_const
  refine ((A.compact_slab a b).inter_right closed).finite
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro x hx
  let D := fderiv ℝ G (i x)
  have inj : Function.Injective D := morse _ (mem x) hx.2
  have rank : Module.finrank ℝ Plane = Module.finrank ℝ Tilt.Cov := by
    have he : (Plane →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Tilt.Cov := LinearMap.toContinuousLinearMap
    rw [← he.finrank_eq,Module.finrank_linearMap]
    simp
  have bij : Function.Bijective D :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank
      (f := D.toLinearMap)).mp inj⟩
  let L := (LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv
  have sm := smooth.contDiffAt (hj.isOpen_range.mem_nhds (mem x))
  have der : HasFDerivAt G (L : Plane →L[ℝ] Tilt.Cov) (i x) :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := sm.toOpenPartialHomeomorph G der n
  have m : i x ∈ e.source := sm.mem_toOpenPartialHomeomorph_source der n
  refine ⟨i ⁻¹' e.source,e.open_source.preimage hi.continuous,?_⟩
  ext y
  constructor
  · rintro ⟨hy,_,cy⟩
    exact hi.injective (e.injOn hy m ((show G (i y) = 0 from cy).trans
      (show G (i x) = 0 from hx.2).symm))
  · rintro rfl
    exact ⟨m,hx⟩

lemma critical_interior (hU : IsOpen U) (hf : IsEmbedding f)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    ∀ x ∈ A.critical, d x.val < u := by
  intro x hx
  refine lt_of_le_of_ne x.property (fun h => ?_)
  exact A.regular_at_fixed hU hf x.val (reg _ h) (A.fixed _ h) hx

/-- Bounds of the slabs are regular and go to both ends. -/
lemma slab_cover {t : ℤ → ℝ} (bounds : ∀ i, ↑i < t i ∧ t i < ↑i + 1) (x : Core d u) :
    ∃ i, x ∈ A.slab (t i) (t (i+1)) := by
  let y := A.level (f x.val).val
  let n := ⌊y⌋
  have lo : t (n-1) < y := by
    apply (bounds _).2.trans_le
    rw [Int.cast_sub,Int.cast_one,sub_add_cancel]
    exact Int.floor_le y
  have hi : y < t (n+1) := by
    apply lt_trans _ (bounds _).1
    rw [Int.cast_add,Int.cast_one]
    exact Int.lt_floor_add_one y
  rcases le_total y (t n) with h|h
  · exact ⟨n-1,lo.le,by rw [sub_add_cancel]; exact h⟩
  · exact ⟨n,h,hi.le⟩
end BandMap

theorem reduce_to_morse (step : MorseStraightening) : plane_strip_smoothingSpec := by
  intro l r a b hl ha U B f hf p c v w hw hv axes regular
  obtain ⟨u,hu,huv⟩ := exists_between hv
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let d : U → ℝ := fun x => |p x.val - c|
  have hp : Continuous p := by
    rcases axes with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact continuous_fst
    · exact continuous_snd
  have hd : Continuous d := ((hp.comp continuous_subtype_val).sub continuous_const).abs
  obtain ⟨C⟩ := band_chart hl ha axes
  obtain ⟨A,morse,distinct,fix⟩ := morse_band hU hf hd C hu huv regular
  obtain ⟨D,rank⟩ := step l r a b hl ha B f hf p c v w u hw hu huv axes regular C A morse distinct fix
  obtain ⟨k,T,ht,prop,edge,into,charts⟩ :=
    coordinates_of_forward hU hf hd (D.forward hU huv rank)
  have haxes : p = Prod.fst ∨ p = Prod.snd := axes.imp And.left And.left
  let _ : PreconnectedSpace (Core d u) :=
    core_connected ((convex_Ioo l r).prod (convex_Ioo a b)) haxes
  let x : U := ⟨C.fromBand (u,0),C.inside _ (by
    change |u| < v
    rw [abs_of_pos (hw.trans hu)]
    exact huv)⟩
  have hx : d x = u := by
    have h : |(C.toBand x.val).1| = d x := C.width x
    rw [← h,show C.toBand x.val = (u,0) from C.right _]
    exact abs_of_pos (hw.trans hu)
  have hs := standard_of_charts hU hd hf (fun y h => regular y (hu.le.trans h.ge))
    ⟨x,hx.le⟩ hx k T ht prop edge into charts
  obtain ⟨g,supp,good⟩ := of_standard hf hd (fun y h => regular y (hu.le.trans h)) hs
  exact ⟨g,u,hu,huv,supp,good⟩


namespace BandMap
variable {C : BandChart U d v} (A : BandMap f C u)

/-- To prove a gluing-stable statement on a compact slab, one may cut down
to slabs containing at most one critical point. Every inserted cut is regular. -/
theorem slab_induction (hU : IsOpen U) (hf : IsEmbedding f)
    (morse : Tilt.MorseOn A.level (range (Subtype.val ∘ f)))
    (distinct : Tilt.Distinct A.level (range (Subtype.val ∘ f)))
    (P : ℝ → ℝ → Prop)
    (basic : ∀ a b, a < b → A.Good a → A.Good b →
      (A.slab a b ∩ A.critical).Subsingleton → P a b)
    (glue : ∀ a t b, a < t → t < b → A.Good a → A.Good t → A.Good b →
      P a t → P t b → P a b)
    (a b : ℝ) (lt : a < b) (ha : A.Good a) (hb : A.Good b) : P a b := by
  let H := fun x : Core d u => A.level (f x.val).val
  let S := fun a b => A.slab a b ∩ A.critical
  suffices aux : ∀ n : ℕ, ∀ a b, a < b → A.Good a → A.Good b →
      (S a b).ncard ≤ n → P a b from aux _ a b lt ha hb le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab ga gb size
    by_cases small : (S a b).Subsingleton
    · exact basic a b hab ga gb small
    obtain ⟨x,mx,y,my,ne⟩ := Set.not_subsingleton_iff.mp small
    have diff : H x ≠ H y := by
      intro e
      apply ne
      apply Subtype.ext
      apply hf.injective
      apply Subtype.ext
      exact distinct _ (mem_range_self x.val) mx.2 _ (mem_range_self y.val) my.2 e
    wlog order : H x < H y generalizing x y
    · exact this y my x mx ne.symm diff.symm (lt_of_le_of_ne (not_lt.mp order) diff.symm)
    obtain ⟨t,⟨xt,ty⟩,gt⟩ := A.cut hU hf order
    have at' := (show a ≤ H x from mx.1.1).trans_lt xt
    have tb := ty.trans_le (show H y ≤ b from my.1.2)
    have left : S a t ⊂ S a b := by
      refine ⟨fun z hz => ⟨⟨hz.1.1,hz.1.2.trans tb.le⟩,hz.2⟩,?_⟩
      exact fun sub => ty.not_ge (sub my).1.2
    have right : S t b ⊂ S a b := by
      refine ⟨fun z hz => ⟨⟨at'.le.trans hz.1.1,hz.1.2⟩,hz.2⟩,?_⟩
      exact fun sub => xt.not_ge (sub mx).1.1
    have fin := A.critical_finite hU hf morse a b
    exact glue a t b at' tb ga gt gb
      (ih _ ((Set.ncard_lt_ncard left fin).trans_le size) a t at' ga gt le_rfl)
      (ih _ ((Set.ncard_lt_ncard right fin).trans_le size) t b tb gt gb le_rfl)

end BandMap

namespace Quadratic
abbrev Coord := EuclideanSpace ℝ (Fin 2)
open Specs.D04.C05.Morse
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.Symmetry.Model

lemma nondegenerate {V : Set Coord} (ho : IsOpen V) {g : Coord → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) (m : (0 : Coord) ∈ V)
    (inj : Function.Injective (fderiv ℝ (fderiv ℝ g) 0)) :
    (hessian g 0).det ≠ 0 := by
  have cr := (D04.crOn_iff_contDiffOn 2 V g ho).mpr (hg.of_le (by simp))
  have h := D04.crOn_timesDifferentiableAt 2 V g ho cr 0 m
  apply Matrix.separatingLeft_iff_det_ne_zero.mp
  intro v hv
  obtain ⟨x,rfl⟩ := (coordinates 2).surjective v
  suffices x = 0 by rw [this,map_zero]
  apply inj
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [Subsingleton.elim (Fintype.ofFinite (Fin 2)) (Fin.fintype 2)] at hv
  have eq := (D04.higherDifferential_two_hessian V g 0 h x y).trans (hv (coordinates 2 y))
  change iteratedFDeriv ℝ 2 g 0 ![x,y] = 0 at eq
  rw [iteratedFDeriv_two_apply] at eq
  exact eq

def linear : Coord ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Coord,Plane,Module.finrank_prod])

lemma transported {h : Plane → ℝ} {x : Plane}
    (inj : Function.Injective (fderiv ℝ (fderiv ℝ h) x)) :
    Function.Injective (fderiv ℝ (fderiv ℝ (fun y : Coord => h (x + linear y))) 0) := by
  let f := fun y : Plane => h (x + y)
  have H := linear.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := 0) (mem_univ _) 2
  simp only [preimage_univ,iteratedFDerivWithin_univ,map_zero] at H
  have form (a b : Coord) :
      fderiv ℝ (fderiv ℝ (fun y : Coord => h (x + linear y))) 0 a b =
      fderiv ℝ (fderiv ℝ h) x (linear a) (linear b) := by
    have e := DFunLike.congr_fun H ![a,b]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at e
    unfold f at e
    rw [iteratedFDeriv_comp_add_left,add_zero,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply] at e
    exact e
  intro a b he
  apply linear.injective
  apply inj
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := linear.surjective w
  rw [← form,← form,he]

/-- A single smooth change of coordinates and its inverse, with exact
quadratic height in a neighborhood of a nondegenerate critical point. -/
lemma normal_form {Ω : Set Plane} {h : Plane → ℝ} (ho : IsOpen Ω)
    (hs : ContDiffOn ℝ ∞ h Ω) (morse : Tilt.MorseOn h Ω)
    {x : Plane} (m : x ∈ Ω) (crit : fderiv ℝ h x = 0) :
    ∃ p : ℕ, NormalForm ∞ ((fun y : Coord => x + linear y) ⁻¹' Ω)
      (fun y : Coord => h (x + linear y)) 0 p := by
  let j := fun y : Coord => x + linear y
  let V := j ⁻¹' Ω
  have dj : ContDiff ℝ ∞ j := contDiff_const.add linear.contDiff
  have ov : IsOpen V := ho.preimage dj.continuous
  have ez : j 0 = x := by simp [j]
  have z : (0 : Coord) ∈ V := by change j 0 ∈ Ω; rwa [ez]
  have dg : ContDiffOn ℝ ∞ (h ∘ j) V := hs.comp dj.contDiffOn (fun _ hy => hy)
  have dd := nondegenerate ov dg z (transported (morse x m crit))
  have dh := ((hs.contDiffAt (ho.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have de : fderiv ℝ (h ∘ j) 0 = 0 := by
    have h' : HasFDerivAt h (fderiv ℝ h x) (j 0) := by rw [ez]; exact dh
    rw [(h'.comp 0 (dj.differentiable (by simp) 0).hasFDerivAt).fderiv,crit]
    simp
  exact ⟨_,D04.Morse.morse_centered_smooth V (h ∘ j) ov z
    ((D04.smoothOn_iff_contDiffOn V _ ov).mpr dg) de dd⟩


/-- Each interior critical point has coordinates of one of the three
planar Morse types. The chart stays strictly inside the strip. -/
theorem critical_chart {C : BandChart U d v} (A : BandMap f C u)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (morse : Tilt.MorseOn A.level (range (Subtype.val ∘ f)))
    (x : Core d u) (hx : x ∈ A.critical) :
    ∃ (p : ℕ) (e : OpenPartialHomeomorph Coord Plane), p ≤ 2 ∧ 0 ∈ e.source ∧
      e 0 = (f x.val).val ∧ e.target ⊆ middleImage f d u ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, A.level (e y) = A.level (f x.val).val + standardQuadratic p y := by
  let z := (f x.val).val
  have m : z ∈ middleImage f d u := ⟨x.val,A.critical_interior hU hf reg x hx,rfl⟩
  have sub : middleImage f d u ⊆ range (Subtype.val ∘ f) := image_subset_range _ _
  obtain ⟨p,X,Y,χ,ψ,ox,oy,mx,my,sx,bij,maps,left,right,_,ez,dχ,dψ,formula⟩ :=
    normal_form (middle_open hU hf hd) (h := A.level) (A.smooth.snd.mono sub)
      (fun a ma => morse a (sub ma)) m hx
  let j : Coord → Plane := fun a => z + linear a
  let k : Plane → Coord := fun y => linear.symm (y - z)
  have dj : ContDiff ℝ ∞ j := contDiff_const.add linear.contDiff
  have dk : ContDiff ℝ ∞ k := linear.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have kj (a : Coord) : k (j a) = a := by simp [j,k]
  have jk (y : Plane) : j (k y) = y := by simp [j,k]
  have ds := dj.comp_contDiffOn dψ
  have dt : ContDiffOn ℝ ∞ (χ ∘ k) (k ⁻¹' X) :=
    dχ.comp dk.contDiffOn (fun _ h => h)
  let e : OpenPartialHomeomorph Coord Plane := {
    toFun := j ∘ ψ
    invFun := χ ∘ k
    source := Y
    target := k ⁻¹' X
    map_source' := fun y hy => show k (j (ψ y)) ∈ X by rw [kj]; exact maps hy
    map_target' := fun y hy => bij.mapsTo hy
    left_inv' := fun y hy => show χ (k (j (ψ y))) = y by rw [kj]; exact right hy
    right_inv' := fun y hy => show j (ψ (χ (k y))) = y by
      rw [left (show k y ∈ X from hy),jk]
    open_source := oy
    open_target := ox.preimage dk.continuous
    continuousOn_toFun := ds.continuousOn
    continuousOn_invFun := dt.continuousOn }
  refine ⟨min p 2,e,min_le_right _ _,my,?_,?_,ds,dt,?_⟩
  · change j (ψ 0) = z
    simp [ez,j]
  · intro y hy
    have h : j (k y) ∈ middleImage f d u := sx (show k y ∈ X from hy)
    rwa [jk] at h
  · intro y hy
    have clamp : standardQuadratic (min p 2) y = standardQuadratic p y := by
      unfold standardQuadratic
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split_ifs <;> first | rfl | omega
    rw [clamp]
    change A.level (z + linear (ψ y)) = A.level z + standardQuadratic p y
    simpa only [map_zero,add_zero] using formula y hy
end Quadratic
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff Manifold
open JointTopology.CollarComparison
namespace Transport
open JointTopology.TraceCompare.Resolution.RimExtension (compact_inverse)

/-- Chords are selected by a symmetric transverse condition. Swapping
the endpoints changes both equations by a sign. -/
abbrev Fst : Tilt.Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev Snd : Tilt.Cov := ContinuousLinearMap.snd ℝ ℝ ℝ

def normal (h b : Plane → ℝ) (x : Plane) : Tilt.Cov :=
  b x • ((tangent h x).1 • Fst + (tangent h x).2 • Snd)

def chord (h r b : Plane → ℝ) (x y : Plane) : ℝ :=
  (normal h b x + normal h b y) (y - x) +
    (coeff h r x + coeff h r y) * (r y - r x)

def equations (h r b : Plane → ℝ) (z : Plane × Plane) : Plane × Plane :=
  (z.1,chord h r b z.1 z.2,h z.2 - h z.1)

variable {h r b : Plane → ℝ} {V K E : Set Plane} {x : Plane}

lemma chord_self (h r b : Plane → ℝ) (x : Plane) : chord h r b x x = 0 := by
  simp [chord]

lemma chord_swap (h r b : Plane → ℝ) (x y : Plane) :
    chord h r b y x = -chord h r b x y := by
  unfold chord
  rw [add_comm (normal h b y),add_comm (coeff h r y),← neg_sub y x,map_neg]
  ring

lemma equations_self (h r b : Plane → ℝ) (x : Plane) :
    equations h r b (x,x) = (x,0) := by simp [equations,chord_self]

lemma cov_apply (L : Tilt.Cov) (y : Plane) :
    L y = y.1 * L (1,0) + y.2 * L (0,1) := by
  have eq : y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) = y := by ext <;> simp
  exact (congrArg L eq.symm).trans (by rw [map_add,map_smul,map_smul]; rfl)

lemma tangent_ne (reg : fderiv ℝ h x ≠ 0) : tangent h x ≠ 0 := by
  intro eq
  have a : fderiv ℝ h x (0,1) = 0 := by simpa [tangent] using congrArg Prod.fst eq
  have c : fderiv ℝ h x (1,0) = 0 := congrArg Prod.snd eq
  apply reg
  apply ContinuousLinearMap.ext
  intro y
  rw [cov_apply,a,c]
  simp

lemma tangent_ker (h : Plane → ℝ) (x : Plane) : fderiv ℝ h x (tangent h x) = 0 := by
  rw [cov_apply]
  simp only [tangent]
  ring

lemma multiple (reg : fderiv ℝ h x ≠ 0) (y : Plane) (hy : fderiv ℝ h x y = 0) :
    ∃ a : ℝ, y = a • tangent h x := by
  rw [cov_apply] at hy
  let L := fderiv ℝ h x
  change y.1 * L (1,0) + y.2 * L (0,1) = 0 at hy
  change ∃ a : ℝ, y = a • (-L (0,1),L (1,0))
  by_cases m : L (1,0) = 0
  · have n : L (0,1) ≠ 0 := fun e => tangent_ne reg (by
      change (-L (0,1),L (1,0)) = (0,0)
      rw [e,m,neg_zero])
    have z := (mul_eq_zero.mp (show y.2 * L (0,1) = 0 by simpa [m] using hy)).resolve_right n
    refine ⟨-y.1 / L (0,1),Prod.ext ?_ ?_⟩ <;> simp [m,z] ; field_simp
  refine ⟨y.2 / L (1,0),Prod.ext ?_ ?_⟩ <;> simp <;> field_simp ; nlinarith

lemma smooth_data (o : IsOpen V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (db : ContDiff ℝ ∞ b) :
    ContDiffOn ℝ ∞ (normal h b) V ∧ ContDiffOn ℝ ∞ (coeff h r) V := by
  have a : ContDiffOn ℝ ∞ (fderiv ℝ h) V := dh.fderiv_of_isOpen o (by simp)
  have t : ContDiffOn ℝ ∞ (tangent h) V :=
    (a.clm_apply contDiffOn_const).neg.prodMk (a.clm_apply contDiffOn_const)
  exact ⟨db.contDiffOn.smul ((t.fst.smul contDiffOn_const).add (t.snd.smul contDiffOn_const)),
    (dr.fderiv_of_isOpen o (by simp)).clm_apply t⟩

lemma smooth_eqns (o : IsOpen V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (db : ContDiff ℝ ∞ b) :
    ContDiffOn ℝ ∞ (equations h r b) (V ×ˢ V) := by
  obtain ⟨a,c⟩ := smooth_data o dh dr db
  have l : MapsTo Prod.fst (V ×ˢ V) V := fun _ h => h.1
  have m : MapsTo Prod.snd (V ×ˢ V) V := fun _ h => h.2
  exact contDiffOn_fst.prodMk
    ((((a.comp contDiffOn_fst l).add (a.comp contDiffOn_snd m)).clm_apply
      (contDiffOn_snd.sub contDiffOn_fst)).add
        (((c.comp contDiffOn_fst l).add (c.comp contDiffOn_snd m)).mul
          ((dr.comp contDiffOn_snd m).sub (dr.comp contDiffOn_fst l))) |>.prodMk
            ((dh.comp contDiffOn_snd m).sub (dh.comp contDiffOn_fst l)))

lemma chord_deriv (o : IsOpen V) (m : x ∈ V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (db : ContDiff ℝ ∞ b) (y : Plane) :
    fderiv ℝ (chord h r b x) x y =
      2 * normal h b x y + 2 * coeff h r x * fderiv ℝ r x y := by
  obtain ⟨a,c⟩ := smooth_data o dh dr db
  have da := ((a.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have dc := ((c.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have d := ((dr.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have lin := (((da.const_add (normal h b x)).clm_apply
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).add
      ((dc.const_add (coeff h r x)).mul (d.sub_const (r x)))).fderiv
  change fderiv ℝ (chord h r b x) x = _ at lin
  rw [lin]
  simp
  ring

lemma positive (o : IsOpen V) (m : x ∈ V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (db : ContDiff ℝ ∞ b)
    (reg : fderiv ℝ h x ≠ 0) (nn : 0 ≤ b x) (gate : b x = 0 → coeff h r x ≠ 0) :
    0 < fderiv ℝ (chord h r b x) x (tangent h x) := by
  rw [chord_deriv o m dh dr db]
  let t := tangent h x
  have nt : 0 < t.1 ^ 2 + t.2 ^ 2 := by
    by_contra! neg
    apply tangent_ne reg
    exact Prod.ext (show t.1 = 0 by nlinarith [sq_nonneg t.2])
      (show t.2 = 0 by nlinarith [sq_nonneg t.1])
  have e : normal h b x t = b x * (t.1^2 + t.2^2) := by
    simp [normal,Fst,Snd,t,pow_two,mul_add]
  change 0 < 2 * normal h b x t + 2 * coeff h r x * coeff h r x
  rw [e]
  rcases nn.eq_or_lt with eq|lt
  · nlinarith [sq_pos_of_ne_zero (gate eq.symm)]
  · nlinarith [mul_pos lt nt,sq_nonneg (coeff h r x)]

lemma nonsingular (o : IsOpen V) (m : x ∈ V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (db : ContDiff ℝ ∞ b)
    (reg : fderiv ℝ h x ≠ 0) (nn : 0 ≤ b x) (gate : b x = 0 → coeff h r x ≠ 0) :
    Function.Injective (fderiv ℝ (equations h r b) (x,x)) := by
  let D := fderiv ℝ (equations h r b) (x,x)
  have a : HasFDerivAt (equations h r b) D (x,x) := (((smooth_eqns o dh dr db).contDiffAt
    ((o.prod o).mem_nhds ⟨m,m⟩)).differentiableAt (by simp)).hasFDerivAt
  have first := a.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,x)))
  have s := a.comp x ((hasFDerivAt_const x x (𝕜 := ℝ)).prodMk (hasFDerivAt_id _))
  have z := s.snd.fst.fderiv
  change fderiv ℝ (chord h r b x) x = _ at z
  have u := s.snd.snd.unique
    ((((dh.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt).sub_const (h x))
  have ker (w : Plane × Plane) (hw : D w = 0) : w = 0 := by
    have p : w.1 = 0 := (DFunLike.congr_fun first w).symm.trans (congrArg Prod.fst hw)
    have e : D (0,w.2) = 0 := by rwa [← p,Prod.mk.eta]
    have q : fderiv ℝ h x w.2 = 0 := (DFunLike.congr_fun u w.2).symm.trans
      (congrArg (fun l : Plane × Plane => l.2.2) e)
    have t : fderiv ℝ (chord h r b x) x w.2 = 0 := by
      rw [z]
      exact congrArg (fun l : Plane × Plane => l.2.1) e
    obtain ⟨c,hc⟩ := multiple reg _ q
    rw [hc,map_smul,smul_eq_mul] at t
    have cz := (mul_eq_zero.mp t).resolve_right (positive o m dh dr db reg nn gate).ne'
    exact Prod.ext p (hc.trans (by rw [cz,zero_smul]; rfl))
  intro y z hy
  exact sub_eq_zero.mp (ker (y-z) (by rw [map_sub,show D y = D z from hy,sub_self]))

/-- A reversible displacement by the difference in heights. All identities
hold as ambient germs, including at the boundary of the compact set. -/
structure Motion (h r : Plane → ℝ) (K E : Set Plane) where
  move : ℝ × Plane → Plane
  smooth : ∀ x ∈ K, Nice move (0,x)
  zero : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, move (0,y) = y
  shift : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), h (move z) = h z.2 + z.1
  undo : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), move (-z.1,move z) = z.2
  side : ∀ x ∈ E, ∀ᶠ z in 𝓝 ((0:ℝ),x), r (move z) = r z.2

lemma gate_function (o : IsOpen V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (closed : IsClosed E) (sub : E ⊆ V)
    (edge : ∀ x ∈ E, coeff h r x ≠ 0) :
    ∃ b : Plane → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x) ∧
      (∀ x, b x = 0 → coeff h r x ≠ 0) ∧ ∀ x ∈ E, ∀ᶠ y in 𝓝 x, b y = 0 := by
  let O := V ∩ (coeff h r) ⁻¹' {0}ᶜ
  have c := (smooth_data o dh dr (contDiff_const (c := (0:ℝ)))).2.continuousOn
  have op : IsOpen O := c.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  obtain ⟨g,one,zero,rng⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,Plane) (n := ⊤) (t := O)
      closed (by rw [op.interior_eq]; exact fun x hx => ⟨sub hx,edge x hx⟩)
  refine ⟨fun x => 1 - g x,contDiff_const.sub (contMDiff_iff_contDiff.mp g.contMDiff),
    fun x => sub_nonneg.mpr (rng x).2,?_,?_⟩
  · intro x hx he
    have hz := zero x (fun m => m.2 he)
    simp [hz] at hx
  intro x hx
  filter_upwards [mem_nhdsSet_iff_forall.mp one x hx] with y hy
  exact sub_eq_zero.mpr (Eq.symm hy)

lemma motion_exists (o : IsOpen V) (dh : ContDiffOn ℝ ∞ h V)
    (dr : ContDiffOn ℝ ∞ r V) (compact : IsCompact K) (sub : K ⊆ V)
    (reg : ∀ x ∈ K, fderiv ℝ h x ≠ 0)
    (closed : IsClosed E) (inc : E ⊆ K) (edge : ∀ x ∈ E, coeff h r x ≠ 0) :
    Nonempty (Motion h r K E) := by
  obtain ⟨b,db,nn,gate,van⟩ := gate_function o dh dr closed (inc.trans sub) edge
  let D := equations h r b
  let L : Set (Plane × Plane) := (fun x => (x,x)) '' K
  have cl : IsCompact L := compact.image (continuous_id.prodMk continuous_id)
  have i : InjOn D L := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg (fun x => (x,x)) (show x = y from congrArg Prod.fst e)
  have sm : ∀ x ∈ L, Nice D x := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,o.prod o,⟨sub hx,sub hx⟩,smooth_eqns o dh dr db⟩
  have di : ∀ x ∈ L, Function.Injective (fderiv ℝ D x) := by
    rintro _ ⟨x,hx,rfl⟩
    exact nonsingular o (sub hx) dh dr db (reg x hx) (nn x) (gate x)
  obtain ⟨g,inv⟩ := compact_inverse cl i sm di
  let J := fun z : ℝ × Plane => (z.2,((0,z.1) : Plane))
  let M := fun z => (g (J z)).2
  have j : ContDiff ℝ ∞ J := contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)
  have data (x : Plane) (m : x ∈ K) : Nice g (J (0,x)) ∧
      (∀ᶠ y in 𝓝 (x,x), g (D y) = y) ∧ ∀ᶠ y in 𝓝 (J (0,x)), D (g y) = y := by
    have e : J (0,x) = D (x,x) := (equations_self _ _ _ _).symm
    rw [e]
    exact inv (x,x) ⟨x,m,rfl⟩
  have smooth (x) (m : x ∈ K) : Nice M (0,x) :=
    (Nice.of_global contDiff_snd).comp ((data x m).1.comp (Nice.of_global j))
  have zero (x) (m : x ∈ K) : M (0,x) = x := by
    have e : J (0,x) = D (x,x) := (equations_self _ _ _ _).symm
    exact congrArg Prod.snd ((congrArg g e).trans (data x m).2.1.self_of_nhds)
  have zeroGerm (x) (m : x ∈ K) : ∀ᶠ y in 𝓝 x, M (0,y) = y := by
    have t : ContinuousAt (fun y : Plane => (y,y)) x := by fun_prop
    filter_upwards [t.eventually (data x m).2.1] with y hy
    have e : J (0,y) = D (y,y) := (equations_self _ _ _ _).symm
    exact congrArg Prod.snd ((congrArg g e).trans hy)
  have sol (x) (m : x ∈ K) : ∀ᶠ z in 𝓝 ((0:ℝ),x),
      chord h r b z.2 (M z) = 0 ∧ h (M z) = h z.2 + z.1 := by
    filter_upwards [j.continuous.continuousAt.eventually (data x m).2.2] with z hz
    have a : (g (J z)).1 = z.2 := congrArg Prod.fst hz
    have w : (chord h r b (g (J z)).1 (M z),h (M z) - h (g (J z)).1) = (0,z.1) :=
      congrArg Prod.snd hz
    rw [a] at w
    exact ⟨(Prod.mk.inj w).1,by linarith [(Prod.mk.inj w).2]⟩
  have tend (x) (m : x ∈ K) : Tendsto M (𝓝 (0,x)) (𝓝 x) := by
    simpa only [zero x m] using (smooth x m).diff.continuousAt.tendsto
  refine ⟨⟨M,smooth,zeroGerm,fun x m => (sol x m).mono fun _ e => e.2,?_,?_⟩⟩
  · intro x m
    have t : Tendsto (fun z => (M z,z.2)) (𝓝 ((0:ℝ),x)) (𝓝 (x,x)) :=
      (tend x m).prodMk_nhds continuousAt_snd
    filter_upwards [t.eventually (data x m).2.1,sol x m] with z hz ez
    have e : J (-z.1,M z) = D (M z,z.2) := by
      change (M z,(0,-z.1)) = (M z,chord h r b (M z) z.2,h z.2 - h (M z))
      rw [chord_swap,ez.1,ez.2]
      simp
    exact congrArg Prod.snd ((congrArg g e).trans hz)
  intro x m
  have c := (smooth_data o dh dr db).2.continuousOn.continuousAt (o.mem_nhds (sub (inc m)))
  have ne : coeff h r x + coeff h r x ≠ 0 := fun he => edge x m (by linarith)
  have cm : ContinuousAt (coeff h r) (M (0,x)) := by rw [zero _ (inc m)]; exact c
  have ev := ((c.comp (continuousAt_snd (p := ((0:ℝ),x)))).add
    (cm.comp (show ContinuousAt M (0,x) from (smooth _ (inc m)).diff.continuousAt)))
  filter_upwards [sol x (inc m),continuousAt_snd.eventually (van x m),
    (tend x (inc m)).eventually (van x m),
    ev.eventually_ne (by simpa only [Pi.add_apply,Function.comp_apply,zero x (inc m)] using ne)] with z e a b' n
  have w := e.1
  simp only [chord,normal,a,b',zero_smul,add_zero,zero_apply,zero_add] at w
  exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left n)

/-- Inside the closed strip, away from its sides all points are interior.
At the sides membership is locally detected by the horizontal coordinate. -/
structure Region (r : Plane → ℝ) (Z S : Set Plane) (u : ℝ) : Prop where
  closed : ∀ x ∈ Z, x ∈ S ↔ |r x| = u
  interior : ∀ x ∈ Z, x ∉ S → Z ∈ 𝓝 x
  side : ∀ x ∈ Z, x ∈ S → ∀ᶠ y in 𝓝 x, y ∈ Z ↔ |r y| ≤ u

abbrev Family := ℝ × Plane → Plane

structure Valid (h r : Plane → ℝ) (Z S : Set Plane) (M : Family) (t : ℝ) (x : Plane) : Prop where
  nice : Nice M (t,x)
  stays : M (t,x) ∈ Z
  shift : ∀ᶠ z in 𝓝 (t,x), h (M z) = h z.2 + z.1
  undo : ∀ᶠ z in 𝓝 (t,x), M (-z.1,M z) = z.2
  side : x ∈ S → M (t,x) ∈ S ∧ ∀ᶠ z in 𝓝 (t,x), r (M z) = r z.2

variable {Z S : Set Plane} {u : ℝ}

lemma Motion.uniform (M : Motion h r K (K ∩ S)) (compact : IsCompact K)
    (R : Region r Z S u) (sub : K ⊆ Z) (es : IsClosed (K ∩ S)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → ∀ x ∈ K, Valid h r Z S M.move t x := by
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, x ∈ K → Valid h r Z S M.move t x := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    have cont : Tendsto M.move (𝓝 (0,x)) (𝓝 x) := by
      simpa only [ (M.zero x hx).self_of_nhds] using (M.smooth x hx).diff.continuousAt.tendsto
    have m := sub hx
    by_cases s : x ∈ S
    · have side := M.side x ⟨hx,s⟩
      filter_upwards [(M.smooth x hx).near,(M.shift x hx).eventually_nhds,
        (M.undo x hx).eventually_nhds,side.eventually_nhds,
        cont.eventually (R.side x m s),continuousAt_snd.eventually (R.side x m s)]
        with z smooth sh un hz out inn
      -- Uniformity is only required on K.
      intro zk
      have keep : M.move z ∈ Z := out.mpr (by rw [hz.self_of_nhds]; exact inn.mp (sub zk))
      exact ⟨smooth,keep,sh,un,fun h => ⟨(R.closed _ keep).mpr
        (by rw [hz.self_of_nhds]; exact (R.closed _ (sub zk)).mp h),hz⟩⟩
    · have away : ∀ᶠ y in 𝓝 x, y ∉ K ∩ S := es.isOpen_compl.eventually_mem (show x ∉ K ∩ S from fun h => s h.2)
      filter_upwards [(M.smooth x hx).near,(M.shift x hx).eventually_nhds,
        (M.undo x hx).eventually_nhds,cont.eventually (R.interior x m s),
        continuousAt_snd.eventually away] with z smooth sh un keep off
      exact fun zk => ⟨smooth,keep,sh,un,fun h => (off ⟨zk,h⟩).elim⟩
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨δ,hδ,fun t ht x hx => h (show t ∈ Metric.ball (0:ℝ) δ by simpa using ht) x hx hx⟩

def twice (M : Family) : Family := fun z => M (z.1/2,M (z.1/2,z.2))

lemma Valid.twice {M : Family} {t : ℝ} (a : Valid h r Z S M (t/2) x)
    (b : Valid h r Z S M (t/2) (M (t/2,x))) :
    Valid h r Z S (Transport.twice M) t x := by
  let P := fun z : ℝ × Plane => (z.1/2,z.2)
  let Q := fun z : ℝ × Plane => (z.1/2,M (P z))
  have dp : Nice P (t,x) := Nice.of_global (by unfold P; fun_prop)
  have dq : Nice Q (t,x) := (Nice.of_global (by change ContDiff ℝ ∞ (fun z : ℝ × Plane => z.1/2); fun_prop)).pair
    (a.nice.comp (f := P) (x := (t,x)) dp)
  have cp := dp.diff.continuousAt
  have cq := dq.diff.continuousAt
  refine ⟨b.nice.comp (f := Q) (x := (t,x)) dq,b.stays,?_,?_,?_⟩
  · filter_upwards [cp.eventually a.shift,cq.eventually b.shift] with z hz ez
    change h (M (Q z)) = _
    rw [ez]
    change h (M (P z)) + z.1/2 = _
    rw [hz]
    dsimp [P]
    ring
  · filter_upwards [cp.eventually a.undo,cq.eventually b.undo] with z hz ez
    change M (-z.1/2,M (-z.1/2,M (Q z))) = z.2
    rw [neg_div,show M (-(z.1/2),M (Q z)) = M (P z) from ez]
    exact hz
  · intro hx
    obtain ⟨k,l⟩ := a.side hx
    obtain ⟨m,n⟩ := b.side k
    refine ⟨m,?_⟩
    filter_upwards [cp.eventually l,cq.eventually n] with z e w
    exact w.trans e

def full (h : Plane → ℝ) (Z : Set Plane) (a b : ℝ) :=
  Z ∩ h ⁻¹' Icc a b

structure Passage (h r : Plane → ℝ) (Z S : Set Plane) (a b : ℝ) where
  move : Family
  zero : ∀ x ∈ full h Z a b, ∀ᶠ y in 𝓝 x, move (0,y) = y
  valid : ∀ t x, x ∈ full h Z a b → h x + t ∈ Icc a b → Valid h r Z S move t x

lemma passage_exists {a b : ℝ} (M : Motion h r (full h Z a b) (full h Z a b ∩ S))
    (compact : IsCompact (full h Z a b)) (R : Region r Z S u)
    (es : IsClosed (full h Z a b ∩ S)) :
    Nonempty (Passage h r Z S a b) := by
  obtain ⟨δ,hδ,uniform⟩ := M.uniform compact R inter_subset_left es
  have iter (n : ℕ) : ∃ F : Family, (∀ x ∈ full h Z a b, ∀ᶠ y in 𝓝 x, F (0,y) = y) ∧
      ∀ t x, x ∈ full h Z a b → h x + t ∈ Icc a b → |t| < 2^n * δ →
        Valid h r Z S F t x := by
    induction n with
    | zero =>
      exact ⟨M.move,M.zero,fun t x m _ lt => uniform t (by simpa using lt) x m⟩
    | succ n ih =>
      obtain ⟨F,z,f⟩ := ih
      refine ⟨twice F,fun x hx => ?_,?_⟩
      · filter_upwards [z x hx] with y hy
        simp only [twice,zero_div,hy]
      intro t x m e lt
      have l : |t/2| < 2^n * δ := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [pow_succ] at lt
        linarith
      have k : h x ∈ Icc a b := m.2
      have mid : h x + t/2 ∈ Icc a b :=
        ⟨by linarith [k.1,e.1],by linarith [k.2,e.2]⟩
      have c := f (t/2) x m mid l
      have eq : h (F (t/2,x)) = h x + t/2 := c.shift.self_of_nhds
      exact c.twice (f _ _ ⟨c.stays,show h (F (t/2,x)) ∈ Icc a b by rwa [eq]⟩ (by
        rw [eq,show h x + t/2 + t/2 = h x + t by ring]; exact e) l)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨F,z,f⟩ := iter n
  refine ⟨⟨F,z,fun t x m e => f _ _ m e ?_⟩⟩
  have k : h x ∈ Icc a b := m.2
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [k.2,e.1],by linarith [k.1,e.2]⟩)
    ((div_lt_iff₀ hδ).mp hn)

end Transport

namespace BandMap
open Transport
variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
variable {C : BandChart U d v} (A : BandMap f C u)

lemma range_open (hU : IsOpen U) (hf : IsEmbedding f) :
    IsOpenEmbedding (Subtype.val ∘ f) := planar_open hU.isOpenEmbedding_subtypeVal
      (continuous_subtype_val.comp hf.continuous) (Subtype.val_injective.comp hf.injective)

lemma image_region (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) :
    Region A.horizontal (imageCore f d u) (sides f d u) u := by
  have hj := range_open hU hf
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [sides,hj.injective.mem_set_image]
    change d x = u ↔ |(A.map (f x).val).1| = u
    rcases lt_or_eq_of_le (show d x ≤ u from hx) with lt|eq
    · exact iff_of_false lt.ne (A.inside _ lt).ne
    · rw [(A.fixed _ eq).self_of_nhds,C.width]
  · rintro _ ⟨x,hx,rfl⟩ off
    have h : d x < u := lt_of_le_of_ne hx (fun e => off ⟨x,e,rfl⟩)
    exact mem_of_superset ((middle_open hU hf hd).mem_nhds ⟨x,h,rfl⟩)
      (image_mono (fun y (m : d y < u) => show d y ≤ u from m.le))
  · rintro _ _ ⟨x,hx,rfl⟩
    rw [← hj.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [A.fixed _ hx] with y hy
    rw [imageCore,hj.injective.mem_set_image]
    change d y ≤ u ↔ |(A.map (f y).val).1| ≤ u
    rw [hy,C.width]

lemma image_slab (a b : ℝ) :
    full A.level (imageCore f d u) a b =
      (fun x : Core d u => (f x.val).val) '' A.slab a b := by
  ext y
  constructor
  · rintro ⟨⟨x,m,rfl⟩,k⟩
    exact ⟨⟨x,m⟩,k,rfl⟩
  · rintro ⟨x,k,rfl⟩
    exact ⟨⟨x.val,x.property,rfl⟩,k⟩

lemma edge_rank (hU : IsOpen U) (hf : IsEmbedding f) (x : U)
    (reg : matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (fix : ∀ᶠ y in 𝓝 x, A.map (f y).val = C.toBand y.val) :
    Function.Injective (fderiv ℝ A.map (f x).val) := by
  let j : U → Plane := Subtype.val ∘ f
  have hj := range_open hU hf
  obtain ⟨V,G,o,m,dG,e⟩ := representative (j := j) IsEmbedding.subtypeVal x
    (fun n s p z hz => (reg n s p z hz).mp)
  have eq : G ∘ C.fromBand ∘ A.map =ᶠ[𝓝 (j x)] id := by
    rw [← hj.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [fix,e] with y hy gy
    change G (C.fromBand (A.map (f y).val)) = j y
    rw [hy,C.left,gy]
  have a := ((A.smooth.contDiffAt (hj.isOpen_range.mem_nhds
    (mem_range_self (f := j) x))).differentiableAt (by simp)).hasFDerivAt
  have k : C.fromBand (A.map (j x)) ∈ V := by
    change C.fromBand (A.map (f x).val) ∈ V
    rw [fix.self_of_nhds,C.left]
    exact m
  have dg := ((dG.contDiffAt (o.mem_nhds k)).differentiableAt (by simp)).hasFDerivAt
  have lin := (dg.comp (j x) ((C.from_smooth.differentiable (by simp) (A.map (j x))).hasFDerivAt.comp
    _ a)).unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)
  intro y z h
  have w := (DFunLike.congr_fun lin y).symm
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at w
  change fderiv ℝ A.map (j x) y = fderiv ℝ A.map (j x) z at h
  rw [h] at w
  exact w.trans (DFunLike.congr_fun lin z)

lemma edge_coeff (hU : IsOpen U) (hf : IsEmbedding f)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    ∀ x ∈ sides f d u, coeff A.level A.horizontal x ≠ 0 := by
  rintro _ ⟨x,m,rfl⟩ bad
  have a := ((A.smooth.contDiffAt ((range_open hU hf).isOpen_range.mem_nhds
    (mem_range_self (f := Subtype.val ∘ f) x))).differentiableAt (by simp)).hasFDerivAt
  apply tangent_ne (A.regular_at_fixed hU hf x (reg x m) (A.fixed _ m))
  apply A.edge_rank hU hf x (reg x m) (A.fixed _ m)
  rw [map_zero]
  apply Prod.ext
  · exact (DFunLike.congr_fun a.fst.fderiv _).symm.trans bad
  · exact (DFunLike.congr_fun a.snd.fderiv _).symm.trans (tangent_ker A.level _)

lemma regular_passage (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {a b : ℝ} (free : ∀ x ∈ A.slab a b, x ∉ A.critical) :
    Nonempty (Passage A.level A.horizontal (imageCore f d u) (sides f d u) a b) := by
  let K := full A.level (imageCore f d u) a b
  have hj := range_open hU hf
  have c : IsCompact K := by
    rw [show K = _ from A.image_slab a b]
    exact (A.compact_slab a b).image (hj.continuous.comp continuous_subtype_val)
  have sub : K ⊆ range (Subtype.val ∘ f) := fun _ hx => image_subset_range _ _ hx.1
  have cs : IsClosed (K ∩ sides f d u) := by
    have eq : K ∩ sides f d u = (fun x : Core d u => (f x.val).val) ''
        (A.slab a b ∩ {x : Core d u | d x.val = u}) := by
      ext y
      constructor
      · rintro ⟨k,x,m,rfl⟩
        exact ⟨⟨x,le_of_eq m⟩,⟨k.2,m⟩,rfl⟩
      · rintro ⟨x,⟨k,m⟩,rfl⟩
        exact ⟨⟨⟨x.val,x.property,rfl⟩,k⟩,x.val,m,rfl⟩
    rw [eq]
    exact (((A.compact_slab a b).inter_right (isClosed_eq (hd.comp continuous_subtype_val)
      continuous_const)).image (hj.continuous.comp continuous_subtype_val)).isClosed
  have nz : ∀ x ∈ K, fderiv ℝ A.level x ≠ 0 := by
    rw [show K = _ from A.image_slab a b]
    rintro _ ⟨x,hx,rfl⟩
    exact free x hx
  obtain ⟨M⟩ := motion_exists hj.isOpen_range A.smooth.snd A.smooth.fst c sub nz cs
    inter_subset_left (fun x hx => A.edge_coeff hU hf reg x hx.2)
  exact passage_exists M c (A.image_region hU hf hd) cs

end BandMap

namespace Transport
namespace Passage
variable {h r : Plane → ℝ} {Z S : Set Plane} {a b c : ℝ} {x : Plane}
    (P : Passage h r Z S a b)

def project (c : ℝ) (x : Plane) := P.move (c - h x,x)

lemma to_level (hc : c ∈ Icc a b) (m : x ∈ full h Z a b) :
    Valid h r Z S P.move (c - h x) x :=
  P.valid _ _ m (by rwa [add_sub_cancel])

lemma lands (hc : c ∈ Icc a b) (m : x ∈ full h Z a b) :
    P.project c x ∈ fiber h Z c := by
  have v := P.to_level hc m
  exact ⟨v.stays,show h (P.project c x) = c from
    v.shift.self_of_nhds.trans (add_sub_cancel _ _)⟩

lemma reverse (hc : c ∈ Icc a b) (m : x ∈ full h Z a b) :
    P.project (h x) (P.project c x) = x := by
  have e : h (P.project c x) = c := (P.lands hc m).2
  unfold project
  unfold project at e
  rw [e,← neg_sub c]
  exact (P.to_level hc m).undo.self_of_nhds

lemma germs (hc : c ∈ Icc a b) (m : x ∈ full h Z a b) (dh : Nice h x) :
    Nice (P.project c) x ∧ (∀ᶠ y in 𝓝 x, h (P.project c y) = c) ∧
    (∀ᶠ y in 𝓝 x, P.move (h y - c,P.project c y) = y) ∧
    (x ∈ S → P.project c x ∈ S ∧ r ∘ P.project c =ᶠ[𝓝 x] r) := by
  let Q := fun y => (c - h y,y)
  have dq : Nice Q x := by
    obtain ⟨V,o,mv,d⟩ := dh
    exact ⟨V,o,mv,(contDiffOn_const.sub d).prodMk contDiffOn_id⟩
  have v := P.to_level hc m
  have cq := dq.diff.continuousAt
  refine ⟨v.nice.comp (f := Q) dq,?_,?_,fun s => ⟨(v.side s).1,cq.eventually (v.side s).2⟩⟩
  · filter_upwards [cq.eventually v.shift] with y hy
    exact hy.trans (add_sub_cancel _ _)
  · filter_upwards [cq.eventually v.undo] with y hy
    rw [← neg_sub c]
    exact hy

def product (hc : c ∈ Icc a b) (dh : ∀ x ∈ full h Z a b, Nice h x) :
    (Icc a b × fiber h Z c) ≃ₜ full h Z a b := by
  have mem (y : fiber h Z c) : y.val ∈ full h Z a b :=
    ⟨y.property.1,show h y.val ∈ Icc a b by rw [show h y.val = c from y.property.2]; exact hc⟩
  refine {
    toFun := fun z => ⟨P.project z.1.val z.2.val,(P.lands z.1.property (mem z.2)).1,
      show h (P.project z.1.val z.2.val) ∈ Icc a b by
        rw [show h _ = _ from (P.lands z.1.property (mem z.2)).2]; exact z.1.property⟩
    invFun := fun y => (⟨h y.val,y.property.2⟩,⟨P.project c y.val,P.lands hc y.property⟩)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    refine Prod.ext (Subtype.ext (P.lands z.1.property (mem z.2)).2) (Subtype.ext ?_)
    have e := P.reverse z.1.property (mem z.2)
    rwa [show h z.2.val = c from z.2.property.2] at e
  · intro y
    exact Subtype.ext (P.reverse hc y.property)
  · apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have y : ContinuousAt (fun w : Icc a b × fiber h Z c => w.2.val) z := by fun_prop
    have t : ContinuousAt (fun w : Icc a b × fiber h Z c => w.1.val) z := by fun_prop
    exact (P.to_level z.1.property (mem z.2)).nice.diff.continuousAt.comp
      (f := fun w : Icc a b × fiber h Z c => (w.1.val - h w.2.val,w.2.val)) (x := z)
      ((t.sub ((dh _ (mem z.2)).diff.continuousAt.comp (f := fun w : Icc a b × fiber h Z c => w.2.val) (x := z) y)).prodMk_nhds y)
  · apply Continuous.prodMk <;> apply Continuous.subtype_mk <;>
      apply continuous_iff_continuousAt.mpr <;> intro y
    · exact (dh _ y.property).diff.continuousAt.comp continuousAt_subtype_val
    · exact (P.germs hc y.property (dh _ y.property)).1.diff.continuousAt.comp continuousAt_subtype_val

/-- The target height can vary smoothly with the initial height. In particular
a smooth cutoff can interpolate between the identity and projection. -/
def adjust (τ : ℝ → ℝ) (y : Plane) := P.project (τ (h y)) y

lemma adjustment (τ : ℝ → ℝ) (dt : ContDiff ℝ ∞ τ) (hc : τ (h x) ∈ Icc a b)
    (m : x ∈ full h Z a b) (dh : Nice h x) :
    Nice (P.adjust τ) x ∧ h ∘ P.adjust τ =ᶠ[𝓝 x] τ ∘ h ∧
    (∀ᶠ y in 𝓝 x, P.move (h y - τ (h y),P.adjust τ y) = y) ∧
    (x ∈ S → P.adjust τ x ∈ S ∧ r ∘ P.adjust τ =ᶠ[𝓝 x] r) := by
  let Q := fun y => (τ (h y) - h y,y)
  have dq : Nice Q x := by
    obtain ⟨V,o,mv,d⟩ := dh
    exact ⟨V,o,mv,((dt.comp_contDiffOn d).sub d).prodMk contDiffOn_id⟩
  have v := P.to_level hc m
  have cq := dq.diff.continuousAt
  refine ⟨v.nice.comp (f := Q) dq,?_,?_,fun s => ⟨(v.side s).1,cq.eventually (v.side s).2⟩⟩
  · filter_upwards [cq.eventually v.shift] with y hy
    exact hy.trans (add_sub_cancel _ _)
  · filter_upwards [cq.eventually v.undo] with y hy
    rw [← neg_sub (τ (h y))]
    exact hy

lemma adjust_coeff (τ : ℝ → ℝ) (dt : ContDiff ℝ ∞ τ) (hc : τ (h x) ∈ Icc a b)
    (m : x ∈ full h Z a b) (dh : Nice h x) (reg : fderiv ℝ h x ≠ 0)
    {g : Plane → ℝ} (dg : Nice g (P.adjust τ x)) (dy : Nice h (P.adjust τ x))
    (rank : coeff h g (P.adjust τ x) ≠ 0) :
    coeff h (g ∘ P.adjust τ) x ≠ 0 := by
  obtain ⟨smooth,level,undo,_⟩ := P.adjustment τ dt hc m dh
  let D := P.adjust τ
  let T := tangent h x
  have hd := smooth.diff.hasFDerivAt
  have hh := dh.diff.hasFDerivAt
  have ht := ((dt.differentiable (by simp) (h x)).hasFDerivAt.comp x hh)
  have z : fderiv ℝ h x T = 0 := tangent_ker _ _
  have eq := (dy.diff.hasFDerivAt.comp x hd).unique (ht.congr_of_eventuallyEq level)
  have ker : fderiv ℝ h (D x) (fderiv ℝ D x T) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,eq,ContinuousLinearMap.comp_apply,z,map_zero]
  have rgy : fderiv ℝ h (D x) ≠ 0 := by
    intro e
    apply rank
    change fderiv ℝ g (D x) (tangent h (D x)) = 0
    simp [tangent,e]; exact map_zero _
  obtain ⟨s,hs⟩ := multiple rgy _ ker
  intro bad
  unfold coeff at bad
  rw [(dg.diff.hasFDerivAt.comp x hd).fderiv,ContinuousLinearMap.comp_apply,hs,
    map_smul,smul_eq_mul] at bad
  have kill : fderiv ℝ D x T = 0 := hs.trans (by rw [(mul_eq_zero.mp bad).resolve_right rank,zero_smul])
  have yl : h (D x) = τ (h x) := level.self_of_nhds
  have my : D x ∈ full h Z a b := ⟨(P.lands hc m).1,show h (D x) ∈ Icc a b by rwa [yl]⟩
  have rev := (P.to_level (show h x ∈ Icc a b from m.2) my).nice
  rw [yl] at rev
  have ider := (rev.diff.hasFDerivAt.comp x ((hh.sub ht).prodMk hd)).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq undo)
  have van := (DFunLike.congr_fun ider T).symm
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,sub_apply,z,map_zero,sub_zero] at van
  apply tangent_ne reg
  exact van.trans (by rw [kill]; exact map_zero _)

end Passage

variable {h r g : Plane → ℝ} {Z S : Set Plane} {u a b : ℝ} {x : Plane}

lemma Good.congr {G : Plane → ℝ} (m : Good h r S u g x) (e : G =ᶠ[𝓝 x] g) :
    Good h r S u G x := by
  refine ⟨?_,?_,fun s => e.trans (m.fixed s),fun s => by rw [e.self_of_nhds]; exact m.inside s⟩
  · obtain ⟨V,o,k,d⟩ := m.smooth
    obtain ⟨W,sub,op,mem⟩ := mem_nhds_iff.mp e
    exact ⟨V ∩ W,o.inter op,⟨k,mem⟩,(d.mono inter_subset_left).congr (fun _ hw => sub hw.2)⟩
  · unfold coeff
    rw [e.fderiv_eq]
    exact m.rank

lemma Passage.pull (P : Passage h r Z S a b) (τ : ℝ → ℝ) (dt : ContDiff ℝ ∞ τ)
    (hc : τ (h x) ∈ Icc a b) (m : x ∈ full h Z a b)
    (dh : ∀ y ∈ Z, Nice h y) (reg : fderiv ℝ h x ≠ 0)
    (good : Good h r S u g (P.adjust τ x)) :
    Good h r S u (g ∘ P.adjust τ) x := by
  obtain ⟨smooth,level,_,side⟩ := P.adjustment τ dt hc m (dh x m.1)
  have l := P.lands hc m
  refine ⟨good.smooth.comp smooth,
    P.adjust_coeff τ dt hc m (dh x m.1) reg good.smooth (dh _ l.1) good.rank,?_,?_⟩
  · intro s
    exact ((good.fixed (side s).1).comp_tendsto smooth.diff.continuousAt).trans (side s).2
  · intro s
    apply good.inside
    intro e
    have my : P.adjust τ x ∈ full h Z a b :=
      ⟨l.1,show h (P.adjust τ x) ∈ Icc a b by rw [show h (P.adjust τ x) = τ (h x) from l.2]; exact hc⟩
    have rev := ((P.to_level (show h x ∈ Icc a b from m.2) my).side e).1
    change P.project (h x) (P.project (τ (h x)) x) ∈ S at rev
    exact s ((P.reverse hc m) ▸ rev)

def cutoff (n : ℕ) (t : ℝ) := (1 - Real.smoothTransition (t^2 - (n:ℝ)^2)) * t

lemma smooth_cutoff (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.pow 2).sub contDiff_const))).mul contDiff_id

lemma cutoff_eq (n : ℕ) (t : ℝ) (m : |t| ≤ n) : cutoff n t = t := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t,abs_nonneg t]),sub_zero,one_mul]

lemma cutoff_bound (n : ℕ) (t : ℝ) : |cutoff n t| ≤ (n:ℝ) + 1 := by
  unfold cutoff
  by_cases k : |t| ≤ (n:ℝ) + 1
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))) k
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t]),sub_self,zero_mul,abs_zero]
  positivity

def expand (P : Passage h r Z S a b) (n : ℕ) (g : Plane → ℝ) (x : Plane) :=
  if |h x| ≤ n then g x else g (P.adjust (cutoff n) x)

lemma expand_germ (P : Passage h r Z S a b) (n : ℕ) (m : x ∈ full h Z a b) :
    expand P n g =ᶠ[𝓝 x] g ∘ P.adjust (cutoff n) := by
  filter_upwards [P.zero x m] with y hy
  unfold expand
  split_ifs with k
  · simp only [Function.comp_apply,Passage.adjust,Passage.project,cutoff_eq n _ k,sub_self,hy]
  · rfl

/-- Propagate one regular coordinate over the whole strip by extending
over successively larger slabs. Each step stabilizes on a smaller slab. -/
lemma propagate (pass : ∀ a b, Nonempty (Passage h r Z S a b))
    (dh : ∀ y ∈ Z, Nice h y) (reg : ∀ y ∈ Z, fderiv ℝ h y ≠ 0)
    (seed : ∀ x ∈ fiber h Z 0, Good h r S u g x) :
    ∃ G, ∀ x ∈ Z, Good h r S u G x := by
  let P (n : ℕ) := (pass (-((n:ℝ)+2)) ((n:ℝ)+2)).some
  let F : ℕ → Plane → ℝ := Nat.rec (g ∘ (P 0).project 0)
    (fun n G => expand (P n) n G)
  have good (n : ℕ) : ∀ x ∈ Z, |h x| ≤ (n:ℝ)+1 → Good h r S u (F n) x := by
    induction n with
    | zero =>
      intro y my k
      have m : y ∈ full h Z (-((0:ℕ):ℝ)-2) ((0:ℕ)+2:ℝ) := by
        refine ⟨my,show h y ∈ Icc _ _ from ?_⟩
        constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2]
      have m' : y ∈ full h Z (-(((0:ℕ):ℝ)+2)) (((0:ℕ):ℝ)+2) := by simpa using m
      have l : (0:ℝ) ∈ Icc (-(((0:ℕ):ℝ)+2)) (((0:ℕ):ℝ)+2) := by norm_num
      exact (P 0).pull (fun _ => 0) contDiff_const l m' dh (reg _ my) (seed _ ((P 0).lands l m'))
    | succ n ih =>
      intro y my k
      push_cast at k
      have m : y ∈ full h Z (-((n:ℝ)+2)) ((n:ℝ)+2) :=
        ⟨my,abs_le.mp (by linarith)⟩
      have l : cutoff n (h y) ∈ Icc (-((n:ℝ)+2)) ((n:ℝ)+2) :=
        abs_le.mp (by linarith [cutoff_bound n (h y)])
      have mem := (P n).lands l m
      have w := ih _ mem.1 (by rw [show h _ = _ from mem.2]; exact cutoff_bound _ _)
      exact ((P n).pull (cutoff n) (smooth_cutoff _) l m dh (reg _ my) w).congr
        (expand_germ (P n) n m)
  have stable (y : Plane) (n k : ℕ) (l : n ≤ k) (b : |h y| ≤ n) : F k y = F n y := by
    induction k, l using Nat.le_induction with
    | base => rfl
    | succ k l ih =>
      change expand (P k) k (F k) y = _
      rw [expand,ite_eq_left (b.trans (Nat.cast_le.mpr l)),ih]
  refine ⟨fun y => F ⌈|h y|⌉₊ y,fun y my => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt |h y|
  apply (good n y my (by linarith)).congr
  filter_upwards [(dh y my).diff.continuousAt.abs.eventually (gt_mem_nhds hn)] with z hz
  exact (stable z _ n (Nat.ceil_le.mpr (le_of_lt hz)) (Nat.le_ceil _)).symm
end Transport

namespace BandMap
open Transport
variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
variable {C : BandChart U d v} (A : BandMap f C u)

lemma regular_pair {h g : Plane → ℝ} {x : Plane}
    (dh : Nice h x) (dg : Nice g x) (reg : fderiv ℝ h x ≠ 0)
    (rank : coeff h g x ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (fun y => (g y,h y)) (L : Plane →L[ℝ] Plane) x := by
  let D := (fderiv ℝ g x).prod (fderiv ℝ h x)
  have ker (y : Plane) (e : D y = 0) : y = 0 := by
    obtain ⟨s,rfl⟩ := multiple reg y (congrArg Prod.snd e)
    have t : fderiv ℝ g x (s • tangent h x) = 0 := congrArg Prod.fst e
    rw [map_smul,smul_eq_mul] at t
    rw [(mul_eq_zero.mp t).resolve_right rank,zero_smul]
  have inj : Function.Injective D :=
    fun y z e => sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  have bij : Function.Bijective D :=
    ⟨inj,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv,
    dg.diff.hasFDerivAt.prodMk dh.diff.hasFDerivAt⟩

/-- When the height has no critical points, it suffices to supply
a horizontal function of full rank on a single level. -/
theorem regular_of_fiber (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (free : ∀ x : Core d u, x ∉ A.critical)
    {g : Plane → ℝ} (seed : ∀ x ∈ fiber A.level (imageCore f d u) 0,
      Transport.Good A.level A.horizontal (sides f d u) u g x) :
    ∃ D : BandMap f C u, RegularOn D.map (middleImage f d u) := by
  let Z := imageCore f d u
  let S := sides f d u
  let j : U → Plane := Subtype.val ∘ f
  have hj := range_open hU hf
  have dh : ∀ y ∈ Z, Nice A.level y := fun _ m =>
    ⟨range j,hj.isOpen_range,image_subset_range _ _ m,A.smooth.snd⟩
  have nz : ∀ y ∈ Z, fderiv ℝ A.level y ≠ 0 := by
    rintro _ ⟨x,m,rfl⟩
    exact free ⟨x,m⟩
  obtain ⟨G,good⟩ := propagate (fun _ _ => A.regular_passage hU hf hd reg
    (fun x _ => free x)) dh nz seed
  let H := fun y => if y ∈ Z then G y else A.horizontal y
  have inside (x : U) (hx : d x < u) : H =ᶠ[𝓝 (j x)] G := by
    filter_upwards [(middle_open hU hf hd).eventually_mem
      (show j x ∈ middleImage f d u from ⟨x,hx,rfl⟩)] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ite_eq_left (show j z ∈ Z from ⟨z,le_of_lt (show d z < u from hz),rfl⟩)
  have outer (x : U) (hx : u ≤ d x) : H =ᶠ[𝓝 (j x)] A.horizontal := by
    rcases eq_or_lt_of_le hx with e|l
    · have eq := (good (j x) ⟨x,e.ge,rfl⟩).fixed ⟨x,e.symm,rfl⟩
      filter_upwards [eq] with y hy
      simp [H,hy]
    · rw [← hj.map_nhds_eq]
      apply eventually_map.mpr
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds l)] with z hz
      have off : j z ∉ Z := by
        rw [show Z = j '' {y | d y ≤ u} from rfl,hj.injective.mem_set_image]
        exact not_le.mpr hz
      exact ite_eq_right off
  have goodH (x : U) (hx : d x < u) :
      Transport.Good A.level A.horizontal S u H (j x) :=
    (good _ ⟨x,hx.le,rfl⟩).congr (inside x hx)
  have sm : ContDiffOn ℝ ∞ H (range j) := by
    rintro _ ⟨x,rfl⟩
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_ge (d x) u with m|m
    · obtain ⟨W,o,k,w⟩ := (goodH x m).smooth
      exact w.contDiffAt (o.mem_nhds k)
    · exact (A.smooth.fst.contDiffAt (hj.isOpen_range.mem_nhds
        (mem_range_self (f := j) x))).congr_of_eventuallyEq (outer _ m)
  refine ⟨⟨fun y => (H y,A.level y),sm.prodMk A.smooth.snd,?_,?_,A.proper⟩,?_⟩
  · intro x hx
    filter_upwards [A.fixed x hx,hj.continuous.continuousAt.eventually (outer _ hx.ge)]
      with y hy ey
    exact (Prod.ext ey rfl : (H (j y),A.level (j y)) = A.map (j y)).trans hy
  · intro x hx
    apply (goodH x hx).inside
    rintro ⟨z,hz,e⟩
    exact hx.ne ((hj.injective e) ▸ hz)
  · rintro _ ⟨x,hx,rfl⟩
    have m : j x ∈ Z := ⟨x,le_of_lt (show d x < u from hx),rfl⟩
    exact regular_pair (dh _ m) (goodH x hx).smooth (nz _ m) (goodH x hx).rank

end BandMap
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff Manifold
open JointTopology.CollarComparison
namespace BandMap
open Transport
variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
variable {C : BandChart U d v} (A : BandMap f C u)

lemma bridge (C : BandChart U d v) (hu : u < v) (hf : IsEmbedding f)
    {x y : Plane} (mx : x ∈ imageCore f d u) (my : y ∈ imageCore f d u) :
    ∃ K ⊆ imageCore f d u, x ∈ K ∧ y ∈ K ∧ IsCompact K ∧ IsPreconnected K := by
  obtain ⟨p,hp,rfl⟩ := mx
  obtain ⟨q,hq,rfl⟩ := my
  let I := segment ℝ (C.toBand p.val) (C.toBand q.val)
  have bound (z : I) : |z.val.1| ≤ u := by
    have cv : Convex ℝ {t : Plane | t.1 ∈ Icc (-u) u} :=
      (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    exact abs_le.mpr (cv.segment_subset (x := C.toBand p.val) (y := C.toBand q.val)
      (abs_le.mp (by rw [C.width]; exact hp)) (abs_le.mp (by rw [C.width]; exact hq)) z.property)
  let k : I → U := fun z => ⟨C.fromBand z.val,C.inside _ ((bound z).trans_lt hu)⟩
  let j := Subtype.val ∘ f ∘ k
  have cj : Continuous j := continuous_subtype_val.comp (hf.continuous.comp
    ((C.from_smooth.continuous.comp continuous_subtype_val).subtype_mk _))
  have ci : IsCompact I := by
    unfold I
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have pi : IsPreconnected I := (convex_segment _ _).isPreconnected
  let := isCompact_iff_compactSpace.mp ci
  let := isPreconnected_iff_preconnectedSpace.mp pi
  refine ⟨range j,?_,?_,?_,isCompact_range cj,isPreconnected_range cj⟩
  · rintro _ ⟨z,rfl⟩
    refine ⟨k z,show d (k z) ≤ u from ?_,rfl⟩
    rw [← C.width]
    change |(C.toBand (C.fromBand z.val)).1| ≤ u
    rw [C.right]
    exact bound z
  · exact ⟨⟨_,left_mem_segment ℝ _ _⟩,congrArg (Subtype.val ∘ f) (Subtype.ext (C.left p))⟩
  · exact ⟨⟨_,right_mem_segment ℝ _ _⟩,congrArg (Subtype.val ∘ f) (Subtype.ext (C.left q))⟩

lemma fiber_preconnected (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (hu : u < v)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (free : ∀ x : Core d u, x ∉ A.critical) (t : ℝ) :
    IsPreconnected (fiber A.level (imageCore f d u) t) := by
  apply isPreconnected_of_forall_pair
  intro x mx y my
  obtain ⟨K,sub,hx,hy,c,p⟩ := bridge C hu hf mx.1 my.1
  have dh (z) (hz : z ∈ K) : Nice A.level z :=
    ⟨_,(range_open hU hf).isOpen_range,image_subset_range _ _ (sub hz),A.smooth.snd⟩
  have cc : IsCompact (A.level '' K) :=
    c.image_of_continuousOn (fun z hz => (dh z hz).diff.continuousAt.continuousWithinAt)
  obtain ⟨a,ha⟩ := cc.bddBelow
  obtain ⟨b,hb⟩ := cc.bddAbove
  have m (z) (hz : z ∈ K) : z ∈ full A.level (imageCore f d u) a b :=
    ⟨sub hz,ha (mem_image_of_mem _ hz),hb (mem_image_of_mem _ hz)⟩
  have mt : t ∈ Icc a b := by rw [← show A.level x = t from mx.2]; exact (m x hx).2
  obtain ⟨P⟩ := A.regular_passage hU hf hd reg (a := a) (b := b) (fun x _ => free x)
  have fix (z) (hz : z ∈ K) (eq : A.level z = t) : P.project t z = z := by
    rw [Passage.project,eq,sub_self]
    exact (P.zero _ (m z hz)).self_of_nhds
  refine ⟨P.project t '' K,?_,⟨x,hx,fix x hx mx.2⟩,⟨y,hy,fix y hy my.2⟩,
    p.image _ (fun z hz => (P.germs mt (m z hz) (dh z hz)).1.diff.continuousAt.continuousWithinAt)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact P.lands mt (m z hz)

lemma compact_fiber (hf : IsEmbedding f) (t : ℝ) :
    IsCompact (fiber A.level (imageCore f d u) t) := by
  have c := (A.compact_slab t t).image
    (continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val))
  rw [fiber,← Icc_self,← full,A.image_slab t t]
  exact c

lemma fiber_edge (hu : u < v) (t s : ℝ) (hs : |s| = u) :
    ∃! y, y ∈ fiber A.level (imageCore f d u) t ∧ y ∈ sides f d u ∧ A.horizontal y = s := by
  let x : U := ⟨C.fromBand (s,t),C.inside _ (hs.trans_lt hu)⟩
  have eq : C.toBand x.val = (s,t) := C.right _
  have dx : d x = u := by rw [← C.width,eq]; exact hs
  have e := (A.fixed x dx).self_of_nhds.trans eq
  refine ⟨(f x).val,⟨⟨⟨x,dx.le,rfl⟩,congrArg Prod.snd e⟩,⟨x,dx,rfl⟩,congrArg Prod.fst e⟩,?_⟩
  rintro _ ⟨m,⟨z,dz,rfl⟩,a⟩
  have l : C.toBand z.val = C.toBand x.val :=
    (A.fixed z dz).self_of_nhds.symm.trans ((Prod.ext a (show A.level (f z).val = t from m.2)).trans eq.symm)
  exact congrArg (Subtype.val ∘ f) (show z = x from Subtype.ext
    ((C.left z).symm.trans ((congrArg C.fromBand l).trans (C.left x))))

end BandMap
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
