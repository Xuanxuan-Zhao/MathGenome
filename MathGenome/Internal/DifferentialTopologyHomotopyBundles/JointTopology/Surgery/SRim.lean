import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRim
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace JointTopology.Surgery
open HandleData SurgeryData RimData Topology Filter Set
open SmoothManifolds ModelData AtlasData MapData RelativeManifoldApproximation
  RelativeManifoldApproximationData
open scoped ContDiff Manifold
universe u
set_option maxHeartbeats 800000
variable {d k q : ℕ} {L : Closed.{u} d}

theorem extend_of_family (hf : extendFamilyType.{u}) : extendType.{u} := by
  intro d k q L hq a
  have ha : Family L (r := 1) (fun _ => a.a) := by
    intro n s f x h
    apply (a.smooth (f x).2 n s (Prod.snd ∘ f) x rfl).mp
    obtain ⟨U,ho,hx,g,hg,he⟩ := h
    refine ⟨U,ho,hx,Prod.snd ∘ g,hg.snd,?_⟩
    exact he.mono fun y hy => congrArg Prod.snd hy
  obtain ⟨r,hr,b,_,hb⟩ := hf hq (fun _ => a) ha
  exact ⟨r,hr,b 0,hb 0⟩

namespace Radial

structure Presentation (L : Closed.{u} d) (m : ℕ) where
  j : L.X → ModelData.Euclidean m
  emb : IsEmbedding j
  W : Set (ModelData.Euclidean m)
  ho : IsOpen W
  mem : ∀ x, j x ∈ W
  r : W → L.X
  cr : Continuous r
  ret : ∀ x, r ⟨j x, mem x⟩ = x
  push : ∀ {n} {s : Set (ModelData.Euclidean n)} {f : s → L.X} {x : s},
    charts L.smooth s f x → ambient j s f x
  pull : ∀ {n} {s : Set (ModelData.Euclidean n)} {f : s → W} {x : s},
    ambient Subtype.val s f x → charts L.smooth s (r ∘ f) x

theorem presentation (L : Closed.{u} d) : Nonempty (Presentation L (2*d+1)) := by
  obtain ⟨S,hLS,hSL⟩ := exists_boundaryless_euclidean_smoothManifold L.smooth L.closed.2
  obtain ⟨j, hj, hi, _, h, hh⟩ := ProperWhitney.exists_proper_embedding S
  let S' := transportedManifold S h
  have hj' := euclideanImmersion_transport S h j hj
  have he : IsEmbedding (j ∘ h.symm) := by
    have e : j ∘ h.symm = (Subtype.val : range j → _) := by
      funext y
      simpa only [Function.comp_apply,h.apply_symm_apply] using (hh (h.symm y)).symm
    rw [e]
    exact IsEmbedding.subtypeVal
  obtain ⟨R'⟩ := retraction_of_tubular EuclideanTubular.euclidean_tubular S' _ hj'
    (hi.comp h.symm.injective) ⟨he.toHomeomorph, fun _ => rfl⟩
  obtain ⟨R⟩ := retraction_transport_back S h j R'
  have je : IsEmbedding j := by
    have e : j = Subtype.val ∘ h := funext fun x => (hh x).symm
    rw [e]
    exact IsEmbedding.subtypeVal.comp h.isEmbedding
  refine ⟨j, je, R.domain, R.open_domain, R.image_mem, R.retract, R.continuous_retract,
    R.retracts, ?_, ?_⟩
  · intro n s f x hf
    obtain ⟨c,hc,hx⟩ := L.smooth.smoothStructure.property.1.1 (f x)
    have hs := smoothEuclideanAt_comp L.smooth S (hLS (f x)) (hj.1 (f x))
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (hs.2 c hc hx) hf.1 rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (c (f y)).val) x from
        hf.2 c hc hx)
  · intro n s f x hf
    have hc : ContinuousAt f x := by
      obtain ⟨U,o,hx,g,hg,e⟩ := hf
      apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
      exact ((hg.continuousOn.continuousAt (o.mem_nhds hx)).comp
        continuous_subtype_val.continuousAt).congr e
    have hr := R.continuous_retract.continuousAt.comp hc
    refine ⟨hr, ?_⟩
    intro c hcm hx
    obtain ⟨b,hb,hy⟩ := S.smoothStructure.property.1.1 (R.retract (f x))
    have h1 := LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (R.smooth_germs (f x) b hb hy) hc rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (Subtype.val ∘ f) x from hf)
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp ((hSL _).2 b hb c hcm hy hx) hr rfl) h1

section Extension
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem patch {s : Set E} (hs : IsClosed s) (f : s → F)
    (hf : ∀ x : s, ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧
      ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ (fun y : s => g y.val) =ᶠ[𝓝 x] f) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x : s, g x.val = f x := by
  let t : E → Set F := fun x => {v | ∀ h : x ∈ s, v = f ⟨x,h⟩}
  have ht (x) : Convex ℝ (t x) := by
    intro a ha b hb u v hu hv huv h
    rw [ha h,hb h,← add_smul,huv,one_smul]
  suffices h : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y by
    obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) (n := ⊤) ht
      (fun x => by
        obtain ⟨U,hu,g,hg,e⟩ := h x
        exact ⟨U,hu,g,contMDiffOn_iff_contDiffOn.mpr hg,e⟩)
    exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x => hg _ x.property⟩
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨U,ho,hU,g,hg,e⟩ := hf ⟨x,hx⟩
    rw [nhds_subtype_eq_comap] at e
    obtain ⟨V,hV,h⟩ := Filter.mem_comap.mp e
    exact ⟨U ∩ V, inter_mem (ho.mem_nhds hU) hV,g,hg.mono inter_subset_left,
      fun y hy hys => h (a := ⟨y,hys⟩) hy.2⟩
  exact ⟨sᶜ,hs.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,
    fun y hy hys => (hy hys).elim⟩

theorem extendPlot [TopologicalSpace X] [CompactSpace X] (i : X → E)
    (hi : Continuous i) (inj : Function.Injective i) (f : X → F)
    (hf : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → X) x,
      ambient i s p x → ambient f s p x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, g (i x) = f x := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] ModelData.Euclidean n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean,n])
  let j := e ∘ i
  let a := Equiv.ofInjective j (e.injective.comp inj)
  have hc : IsClosed (range j) := (isCompact_range (e.continuous.comp hi)).isClosed
  have H (x : range j) := hf n _ a.symm x (by
    refine ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,?_⟩
    filter_upwards with y
    exact e.injective (by rw [e.apply_symm_apply]; exact
      (congrArg Subtype.val (a.apply_symm_apply y)).symm))
  obtain ⟨g,hg,he⟩ := patch hc (f ∘ a.symm) H
  exact ⟨g ∘ e,hg.comp e.contDiff,fun x => (he (a x)).trans (congrArg f (a.symm_apply_apply x))⟩

end Extension

abbrev Space (k q : ℕ) := ℝ × V k × V q
abbrev Block (k q : ℕ) (r : ℝ) := unitInterval × Wide k q r
def coord {r : ℝ} (x : Block k q r) : Space k q := (x.1.val,x.2.1.val,x.2.2.val)

theorem coord_inj {r : ℝ} : Function.Injective (@coord k q r) := by
  rintro ⟨t,u,v⟩ ⟨t',u',v'⟩ h
  simp only [coord,Prod.mk.injEq,Subtype.val_inj] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem coord_cont {r : ℝ} : Continuous (@coord k q r) := by unfold coord; fun_prop

local instance sphereCompact : CompactSpace (HandleData.Sphere k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1

local instance ballCompact {r : ℝ} : CompactSpace {x : V q // ‖x‖ ≤ r} := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall] using! isCompact_closedBall (0 : V q) r

variable {m : ℕ}
abbrev Euc := ModelData.Euclidean

theorem Presentation.reflect (P : Presentation L m) {n} {s : Set (Euc n)}
    {f : s → L.X} {x : s} (h : ambient P.j s f x) : charts L.smooth s f x := by
  let g : s → P.W := fun y => ⟨P.j (f y),P.mem _⟩
  have e : P.r ∘ g = f := funext fun y => P.ret _
  exact e ▸ (P.pull (f := g) (x := x) h : charts L.smooth s (P.r ∘ g) x)

theorem inverseOnWall (P : Presentation L m) (a : Framing L k q) :
    ∃ G : Euc m → V k × V q, ContDiff ℝ ∞ G ∧
      ∀ x, G (P.j (a.a x)) = (x.1.val,x.2.val) := by
  exact extendPlot (P.j ∘ a.a) (P.emb.continuous.comp a.emb.continuous)
    (P.emb.injective.comp a.emb.injective) _ (fun n s f x h =>
      (a.smooth (f x) n s f x rfl).mpr (P.reflect (f := a.a ∘ f) h))

theorem ambient_comp {E F : Type} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : X → E} {n} {s : Set (Euc n)} {f : s → X} {x : s} (h : ambient i s f x)
    {g : E → F} {U : Set E} (ho : IsOpen U) (hx : i (f x) ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) : ambient (g ∘ i) s f x := by
  obtain ⟨V,hV,hy,l,hl,he⟩ := h
  refine ⟨V ∩ l ⁻¹' U,hl.continuousOn.isOpen_inter_preimage hV ho,
    ⟨hy,show l x.val ∈ U from he.eq_of_nhds.symm ▸ hx⟩,g ∘ l,
    hg.comp (hl.mono inter_subset_left) (fun _ h => h.2),?_⟩
  exact he.mono fun y hy => congrArg g hy

theorem extension (P : Presentation L m) (a : unitInterval → Framing L k q)
    (ha : Family L (r := 1) (fun t => (a t).a)) :
    ∃ H : Space k q → Euc m, ContDiff ℝ ∞ H ∧
      (∀ x : Block k q 1, H (coord x) = P.j ((a x.1).a x.2)) ∧
      ∀ x : Block k q 1, ∀ᶠ z in 𝓝 (coord x), H z ∈ range P.j := by
  obtain ⟨g,hg,he⟩ := extendPlot (@coord k q 1) coord_cont coord_inj
    (fun x => P.j ((a x.1).a x.2)) (fun n s f x h => P.push (ha n s f x h))
  let K := range (@coord k q 1)
  have hc : IsCompact K := isCompact_range coord_cont
  have hs : K ⊆ g ⁻¹' P.W := by
    rintro _ ⟨x,rfl⟩
    exact mem_preimage.mpr ((he x).symm ▸ P.mem _)
  obtain ⟨C,hC,hKC,hsub⟩ := exists_compact_between hc (P.ho.preimage hg.continuous) hs
  let := isCompact_iff_compactSpace.mp hC
  let f : C → P.W := fun y => ⟨g y.val,hsub y.property⟩
  obtain ⟨H,hH,h⟩ := extendPlot (Subtype.val : C → _) continuous_subtype_val
    Subtype.val_injective (P.j ∘ P.r ∘ f) (fun n s p x hp =>
      P.push (P.pull (f := f ∘ p) (ambient_comp hp isOpen_univ (mem_univ _) hg.contDiffOn)))
  refine ⟨H,hH,fun x => ?_,fun x => ?_⟩
  · let y : C := ⟨coord x,interior_subset (hKC (mem_range_self x))⟩
    have ey : f y = ⟨_,P.mem ((a x.1).a x.2)⟩ := Subtype.ext (he x)
    exact (h y).trans (congrArg P.j ((congrArg P.r ey).trans (P.ret _)))
  · filter_upwards [mem_interior_iff_mem_nhds.mp (hKC (mem_range_self x))] with z hz
    exact ⟨P.r (f ⟨z,hz⟩),(h ⟨z,hz⟩).symm⟩

section Inversion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restrict the inverse chart so its inverse is smooth throughout the target. -/
theorem smoothInverse {T : E → E} {U : Set E} (ho : IsOpen U)
    (ht : ContDiffOn ℝ ∞ T U) {x : E} (hx : x ∈ U)
    (hinj : Function.Injective (fderiv ℝ T x)) :
    ∃ j : OpenPartialHomeomorph E E, x ∈ j.source ∧ (j : E → E) = T ∧
      ContDiffOn ℝ ∞ j.symm j.target := by
  let D := fderiv ℝ T x
  have hb : Function.Bijective D := ⟨hinj,
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have hs := ht.contDiffAt (ho.mem_nhds hx)
  have hd : HasFDerivAt T (e : E →L[ℝ] E) x := (hs.differentiableAt (by simp)).hasFDerivAt
  let j := hs.toOpenPartialHomeomorph T hd (by simp)
  let V := U ∩ fderiv ℝ T ⁻¹' range (fun l : E ≃L[ℝ] E => (l : E →L[ℝ] E))
  have hv : IsOpen V := (ht.continuousOn_fderiv_of_isOpen ho (by simp)).isOpen_inter_preimage
    ho ContinuousLinearEquiv.isOpen
  let g := j.restrOpen V hv
  refine ⟨g,⟨hs.mem_toOpenPartialHomeomorph_source hd (by simp),hx,e,rfl⟩,rfl,?_⟩
  intro y hy
  have h := g.map_target hy
  obtain ⟨l,hl⟩ := h.2.2
  have hs' := ht.contDiffAt (ho.mem_nhds h.2.1)
  have hd' : HasFDerivAt T (l : E →L[ℝ] E) (g.symm y) := by
    change (l : E →L[ℝ] E) = fderiv ℝ T (g.symm y) at hl
    rw [hl]
    exact (hs'.differentiableAt (by simp)).hasFDerivAt
  exact (g.contDiffAt_symm hy hd' hs').contDiffWithinAt

/-- The spatial differential is the identity on the fixed time slice.
The upper row of the full derivative just projects to time. -/
theorem sliceInverse (F : ℝ × E → E) {U : Set (ℝ × E)} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ F U) {t : ℝ} {x : E} (hx : (t,x) ∈ U)
    {C : Set E} (hc : UniqueDiffWithinAt ℝ C x) (hxc : x ∈ C)
    (he : (fun y => F (t,y)) =ᶠ[𝓝[C] x] id) :
    ∃ j : OpenPartialHomeomorph (ℝ × E) (ℝ × E), (t,x) ∈ j.source ∧
      (j : ℝ × E → ℝ × E) = (fun z => (z.1,F z)) ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  have hd := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hslice := hd.comp x (hasFDerivAt_prodMk_right t x)
  have hI := hc.eq hslice.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq he
      (he.eq_of_nhdsWithin hxc))
  apply smoothInverse ho (contDiffOn_fst.prodMk hf) hx
  rw [(hasFDerivAt_fst.prodMk hd).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,y⟩ h
  have h0 : s = 0 := congrArg Prod.fst h
  subst s
  have hy : fderiv ℝ F (t,x) (0,y) = y := DFunLike.congr_fun hI y
  exact Prod.ext rfl (hy.symm.trans (congrArg Prod.snd h))
end Inversion

def normalizeV (x : V k) := ‖x‖⁻¹ • x

theorem normalizeV_unit {x : V k} (hx : ‖x‖ = 1) : normalizeV x = x := by
  simp [normalizeV,hx]

theorem normalizeV_norm {x : V k} (hx : x ≠ 0) : ‖normalizeV x‖ = 1 := by
  simp [normalizeV,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def adjust (H : Space k q → Euc m) (G : Euc m → V k × V q) (z : Space k q) :=
  G (H (z.1, normalizeV z.2.1, z.2.2)) + (z.2.1 - normalizeV z.2.1,0)

theorem adjust_inverse (H : Space k q → Euc m) (hH : ContDiff ℝ ∞ H)
    (G : Euc m → V k × V q) (hG : ContDiff ℝ ∞ G) (x : Block k q 1)
    (h : ∀ y : Wall k q, G (H (coord (x.1,y))) = (y.1.val,y.2.val)) :
    ∃ j : OpenPartialHomeomorph (Space k q) (Space k q), coord x ∈ j.source ∧
      (j : Space k q → Space k q) = (fun z => (z.1,adjust H G z)) ∧
      ContDiffOn ℝ ∞ j.symm j.target := by
  let U : Set (Space k q) := {z | z.2.1 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
  have hx : x.2.1.val ≠ 0 := norm_ne_zero_iff.mp (by rw [x.2.1.property]; norm_num)
  have hn : ContDiffOn ℝ ∞ (fun z : Space k q => normalizeV z.2.1) U := by
    have hu : ContDiffOn ℝ ∞ (fun z : Space k q => z.2.1) U := by fun_prop
    exact ((hu.norm ℝ (fun _ hz => hz)).inv (fun _ hz => norm_ne_zero_iff.mpr hz)).smul hu
  have hf : ContDiffOn ℝ ∞ (adjust H G) U := by
    unfold adjust
    fun_prop
  have hc : UniqueDiffOn ℝ (Metric.closedBall (0 : V q) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr
      (Metric.closedBall_mem_nhds _ one_pos)⟩
  let C := (univ : Set (V k)) ×ˢ Metric.closedBall (0 : V q) 1
  have hm : (x.2.1.val,x.2.2.val) ∈ C :=
    ⟨mem_univ _,by simpa [Metric.mem_closedBall] using x.2.2.property⟩
  apply sliceInverse _ ho hf (show coord x ∈ U from hx) ((uniqueDiffOn_univ.prod hc) _ hm) hm
  have he : ∀ᶠ y : V k × V q in 𝓝 (x.2.1.val,x.2.2.val), y.1 ≠ 0 :=
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y hy hnz
  have h' := h (⟨_,normalizeV_norm hnz⟩,⟨y.2,by simpa [Metric.mem_closedBall] using hy.2⟩)
  change G (H (x.1.val,normalizeV y.1,y.2)) = (normalizeV y.1,y.2) at h'
  simp [adjust,h']

def K (k q : ℕ) (r : ℝ) : Set (Space k q) := range (@coord k q r)

theorem K_mono {z : Space k q} {s r : ℝ} (hz : z ∈ K k q s) (h : ‖z.2.2‖ ≤ r) :
    z ∈ K k q r := by
  obtain ⟨x,rfl⟩ := hz
  exact ⟨(x.1,x.2.1,⟨_,h⟩),rfl⟩

theorem K_norm {z : Space k q} {r : ℝ} (hz : z ∈ K k q r) :
    ‖z.2.2‖ ≤ r ∧ ‖z.2.1‖ = 1 := by
  obtain ⟨x,rfl⟩ := hz
  exact ⟨x.2.2.property,x.2.1.property⟩

/-- Minimize the larger disk radius on the compact complement of a neighborhood
of the original pairs. This also covers the empty attaching sphere. -/
theorem uniformRadius (A : Set (Space k q × Space k q))
    (ha : ∀ x ∈ K k q 1, ∀ y ∈ K k q 1, A ∈ 𝓝 (x,y)) :
    ∃ r : ℝ, 1 < r ∧ K k q r ×ˢ K k q r ⊆ A := by
  let B := K k q 2 ×ˢ K k q 2
  have hc : IsCompact (K k q 2) := isCompact_range coord_cont
  have hb : IsCompact (B \ interior A) := (hc.prod hc).diff isOpen_interior
  let f := fun z : Space k q × Space k q => max ‖z.1.2.2‖ ‖z.2.2.2‖
  by_cases h : (B \ interior A).Nonempty
  · obtain ⟨p,hp,hm⟩ := hb.exists_isMinOn h (show Continuous f by unfold f; fun_prop).continuousOn
    have h1 : 1 < f p := by
      by_contra! he
      obtain ⟨hx,hy⟩ := max_le_iff.mp he
      exact hp.2 (mem_interior_iff_mem_nhds.mpr
        (ha _ (K_mono hp.1.1 hx) _ (K_mono hp.1.2 hy)))
    obtain ⟨r,hr,hrp⟩ := exists_between h1
    have h2 : r ≤ 2 := hrp.le.trans (max_le (K_norm hp.1.1).1 (K_norm hp.1.2).1)
    refine ⟨r,hr,?_⟩
    intro z hz
    have hzr : f z ≤ r := max_le (K_norm hz.1).1 (K_norm hz.2).1
    have hzb : z ∈ B := ⟨K_mono hz.1 ((K_norm hz.1).1.trans h2),
      K_mono hz.2 ((K_norm hz.2).1.trans h2)⟩
    by_contra hza
    exact hrp.not_ge ((hm (show z ∈ B \ interior A from
      ⟨hzb,fun h => hza (interior_subset h)⟩)).trans hzr)
  refine ⟨2,by norm_num,fun z hz => ?_⟩
  by_contra he
  exact h ⟨z,hz,fun hi => he (interior_subset hi)⟩

def Good (H : Space k q → Euc m) (z : Space k q) : Prop :=
  ∃ G : Euc m → V k × V q, ContDiff ℝ ∞ G ∧
    ∃ j : OpenPartialHomeomorph (Space k q) (Space k q), z ∈ j.source ∧
      (j : Space k q → Space k q) = (fun w => (w.1,adjust H G w)) ∧
      ContDiffOn ℝ ∞ j.symm j.target

theorem adjust_eq {H : Space k q → Euc m} {G : Euc m → V k × V q}
    {j : OpenPartialHomeomorph (Space k q) (Space k q)}
    (hj : (j : Space k q → Space k q) = (fun w => (w.1,adjust H G w)))
    {z : Space k q} (hz : ‖z.2.1‖ = 1) : j z = (z.1,G (H z)) := by
  rw [hj]
  simp [adjust,normalizeV_unit hz]

theorem uniformExtension (P : Presentation L m) (a : unitInterval → Framing L k q)
    (ha : Family L (r := 1) (fun t => (a t).a)) :
    ∃ (H : Space k q → Euc m) (r : ℝ), 1 < r ∧ ContDiff ℝ ∞ H ∧
      (∀ x : Block k q 1, H (coord x) = P.j ((a x.1).a x.2)) ∧
      (∀ z ∈ K k q r, H z ∈ range P.j ∧ Good H z) ∧
      InjOn (fun z => (z.1,H z)) (K k q r) := by
  obtain ⟨H,hH,he,hm⟩ := extension P a ha
  let F := fun z : Space k q => (z.1,H z)
  have hf : Continuous F := continuous_fst.prodMk hH.continuous
  have inj : InjOn F (K k q 1) := by
    rintro _ ⟨⟨t,x⟩,rfl⟩ _ ⟨⟨s,y⟩,rfl⟩ e
    have et : t = s := Subtype.ext (congrArg Prod.fst e)
    subst s
    have e' := (he (t,x)).symm.trans ((congrArg Prod.snd e).trans (he (t,y)))
    have ex : x = y := (a t).emb.injective (P.emb.injective e')
    rw [ex]
  let A : Set (Space k q × Space k q) := {p | H p.1 ∈ range P.j ∧ Good H p.1 ∧
    (‖p.1.2.1‖ = 1 → ‖p.2.2.1‖ = 1 → F p.1 = F p.2 → p.1 = p.2)}
  suffices ha' : ∀ x ∈ K k q 1, ∀ y ∈ K k q 1, A ∈ 𝓝 (x,y) by
    obtain ⟨r,hr,h⟩ := uniformRadius A ha'
    refine ⟨H,r,hr,hH,he,fun z hz => ?_,fun x hx y hy => ?_⟩
    · have hp := h (show (z,z) ∈ K k q r ×ˢ K k q r from ⟨hz,hz⟩)
      exact ⟨hp.1,hp.2.1⟩
    · exact (h (show (x,y) ∈ K k q r ×ˢ K k q r from ⟨hx,hy⟩)).2.2
        (K_norm hx).2 (K_norm hy).2
  rintro _ ⟨x,rfl⟩ y hy
  obtain ⟨G,hG,eg⟩ := inverseOnWall P (a x.1)
  obtain ⟨j,hx,hj,hj'⟩ := adjust_inverse H hH G hG x (fun y => by rw [he]; exact eg y)
  have h1 : ∀ᶠ p : Space k q × Space k q in 𝓝 (coord x,y),
      H p.1 ∈ range P.j ∧ Good H p.1 := by
    have hz : ∀ᶠ z in 𝓝 (coord x), H z ∈ range P.j ∧ Good H z := by
      filter_upwards [hm x,j.open_source.mem_nhds hx] with z hz hzs
      exact ⟨hz,G,hG,j,hzs,hj,hj'⟩
    exact (continuous_fst.tendsto (coord x,y)).eventually hz
  by_cases hxy : F (coord x) = F y
  · have e := inj (show coord x ∈ K k q 1 from mem_range_self x) hy hxy
    subst y
    have hs := j.open_source.mem_nhds hx
    filter_upwards [h1,(continuous_fst.tendsto (coord x,coord x)) hs,
      (continuous_snd.tendsto (coord x,coord x)) hs] with p hp hu hv
    refine ⟨hp.1,hp.2,fun h₁ h₂ heq => j.injOn hu hv ?_⟩
    rw [adjust_eq hj h₁,adjust_eq hj h₂]
    exact congrArg (fun w : ℝ × Euc m => (w.1,G w.2)) heq
  · have hne := (isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)).mem_nhds
      (show (coord x,y) ∈ {p | F p.1 ≠ F p.2} from hxy)
    filter_upwards [h1,hne] with p hp hn
    exact ⟨hp.1,hp.2,fun _ _ e => (hn e).elim⟩

variable {r : ℝ}
def atTime (t : unitInterval) (y : Wide k q r) : Space k q := coord (t,y)

theorem atTime_cont (t : unitInterval) : Continuous (@atTime k q r t) :=
  coord_cont.comp (continuous_const.prodMk continuous_id)

theorem recoverPlot (P : Presentation L m) (H : Space k q → Euc m)
    (t : unitInterval) (b : Wide k q r → L.X) (hb : IsEmbedding b)
    (he : ∀ y, P.j (b y) = H (atTime t y))
    {n} {s : Set (Euc n)} (f : s → Wide k q r) (x : s)
    (h : Good H (atTime t (f x))) (hp : charts L.smooth s (b ∘ f) x) :
    ambient (fun z => (z.1.val,z.2.val)) s f x := by
  obtain ⟨G,hG,j,hx,hj,hs⟩ := h
  let g := fun v : Euc m => (t.val,G v)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk hG
  have h₁ := ambient_comp (P.push hp) isOpen_univ (mem_univ _) hg.contDiffOn
  have ej (y : Wide k q r) : j (atTime t y) = g (P.j (b y)) := by
    rw [adjust_eq hj (show ‖(atTime t y).2.1‖ = 1 from y.1.property), he]
    rfl
  have ht : g (P.j (b (f x))) ∈ j.target := (ej (f x)) ▸ j.map_source hx
  obtain ⟨U,ho,hx',l,hl,el⟩ := ambient_comp h₁ j.open_target ht hs
  refine ⟨U,ho,hx',Prod.snd ∘ l,hl.snd,?_⟩
  have hc := (atTime_cont t).continuousAt.comp (hb.continuousAt_iff.mpr hp.1)
  have hev : ∀ᶠ y in 𝓝 x, atTime t (f y) ∈ j.source :=
    hc.preimage_mem_nhds (j.open_source.mem_nhds hx)
  filter_upwards [el,hev] with y hy hy'
  change l y.val = j.symm (g (P.j (b (f y)))) at hy
  rw [← ej,j.left_inv hy'] at hy
  exact congrArg Prod.snd hy

end Radial

open Radial
attribute [local instance] Radial.sphereCompact Radial.ballCompact

theorem extendFamily : extendFamilyType.{u} := by
  intro d k q L _ a ha
  obtain ⟨P⟩ := presentation L
  obtain ⟨H,r,hr,hH,he,hm,hi⟩ := uniformExtension P a ha
  have hmem (t : unitInterval) (y : Wide k q r) : H (atTime t y) ∈ range P.j :=
    (hm _ (show atTime t y ∈ K k q r from ⟨(t,y),rfl⟩)).1
  choose b hb using hmem
  have hfamily : Family L b := by
    intro n s f x h
    apply P.reflect
    have e : P.j ∘ (fun y => b (f y).1 (f y).2) = (H ∘ coord) ∘ f :=
      funext fun y => hb _ _
    exact (show ambient (H ∘ coord) s f x from
      ambient_comp (i := coord) h isOpen_univ (mem_univ _) hH.contDiffOn).imp
      (fun U hu => by
        obtain ⟨ho,hx,g,hg,heq⟩ := hu
        exact ⟨ho,hx,g,hg,e.symm ▸ heq⟩)
  refine ⟨r,hr,b,hfamily,fun t => ?_⟩
  have hc : Continuous (b t) := by
    apply P.emb.continuous_iff.mpr
    rw [show P.j ∘ b t = H ∘ atTime t from funext (hb t)]
    exact hH.continuous.comp (atTime_cont t)
  have hi' : Function.Injective (b t) := by
    intro y z h
    have e : H (atTime t y) = H (atTime t z) := by rw [← hb,← hb,h]
    have eq := hi (show atTime t y ∈ K k q r from ⟨(t,y),rfl⟩)
      (show atTime t z ∈ K k q r from ⟨(t,z),rfl⟩) (Prod.ext rfl e)
    exact congrArg Prod.snd (coord_inj (show coord (t,y) = coord (t,z) from eq))
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have emb := (hc.isClosedEmbedding hi').isEmbedding
  refine ⟨⟨emb,?_⟩,fun p => P.emb.injective ((hb t (includeWall hr p)).trans (he (t,p)))⟩
  intro z n s f x _
  constructor
  · intro h
    apply hfamily n s (fun y => (t,f y)) x
    obtain ⟨U,ho,hx,g,hg,eg⟩ := h
    refine ⟨U,ho,hx,fun y => (t.val,g y),contDiffOn_const.prodMk hg,?_⟩
    exact eg.mono fun y hy => congrArg (Prod.mk t.val) hy
  · exact recoverPlot P H t (b t) emb (hb t) f x
      (hm _ (show atTime t (f x) ∈ K k q r from ⟨(t,f x),rfl⟩)).2

theorem extend : extendType.{u} := extend_of_family extendFamily

end JointTopology.Surgery
