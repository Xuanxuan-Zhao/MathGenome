import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryInverse
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps

/-!
## Comparing collars (TOP-02-02, lines 4835–4846)

We use local changes of isotopy time instead of integrating the velocity.
The lemmas through `extendRegular` globalize such changes. The definition
`path` interpolates the two coordinate maps. The proof of `normal_positive`
tests the inverse in a quadrant to detect the normal derivative.

In ambient charts, `transverse_bijective` and `deformation_derivative`
provide the differential for the inverse theorem. The parameter is retained
as the first coordinate in `track`, so `track_sign` controls both sides of
the boundary uniformly near the current time. The calculation in
`regular_of_pair` applies the inverse theorem again after the cutoff.
Finally `path_regular` transports this back to collar coordinates.
-/

namespace JointTopology.CollarComparison
open HandleData SmoothManifolds Set Filter Topology
universe u v

variable {m : ℕ} {W : Body.{v} m}

abbrev SmoothAt (W : Body m) (f : W.X → W.X) :=
  ManifoldSmoothAt W.smooth.smoothStructure.val W.smooth.smoothStructure.val f

theorem smoothId (W : Body m) : IsSmooth W.smooth W.smooth id :=
  manifoldContDiff_id _ _ W.smooth.smoothStructure.property.1

/-- A parameter-preserving local inverse at a point of the central slice.
Only smoothness in the spatial variable is needed on the nearby slices. -/
def InversePatch (W : Body m) (f : ℝ → W.X → W.X) (a : ℝ) (x : W.X) : Prop :=
  ContinuousAt (fun z : ℝ × W.X => f z.1 z.2) (a,x) ∧
    ∃ g : ℝ → W.X → W.X,
      (∀ᶠ z : ℝ × W.X in 𝓝 (a,x), g z.1 (f z.1 z.2) = z.2 ∧ SmoothAt W (f z.1) z.2) ∧
      (∀ᶠ z : ℝ × W.X in 𝓝 (a,x), f z.1 (g z.1 z.2) = z.2 ∧ SmoothAt W (g z.1) z.2)

/-- Local inverses around a compact support suffice for a uniform time step.
A collision with a stationary point is also ruled out, by controlling both
the support and its image inside the neighborhood of injectivity. -/
theorem smallStep {A : Set W.X} (hA : IsCompact A)
    {f : ℝ → W.X → W.X} {a : ℝ} (ha : ∀ x, f a x = x)
    (hout : ∀ t x, x ∉ A → f t x = x)
    (h : ∀ x ∈ A, InversePatch W f a x) :
    ∀ᶠ t in 𝓝 a, IsDiffeomorphism W.smooth W.smooth (f t) := by
  classical
  let := W.smooth.topologicalManifold.hausdorff
  let T : ℝ × W.X → ℝ × W.X := fun z => (z.1, f z.1 z.2)
  have ct (x) (hx : x ∈ A) : ContinuousAt T (a,x) :=
    continuousAt_fst.prodMk (h x hx).1
  have inj : InjOn T ({a} ×ˢ A) := by
    rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨t,y⟩ ⟨ht,_⟩
    change s = a at hs
    change t = a at ht
    subst s t
    simp [T, ha]
  obtain ⟨V, vo, sub, iv⟩ := inj.exists_isOpen_superset (isCompact_singleton.prod hA)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = a at ht; subst t; exact ct x hx)
    (by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      change t = a at ht; subst t
      obtain ⟨g,hg,_⟩ := (h x hx).2
      refine ⟨_, hg, ?_⟩
      rintro ⟨s,y⟩ ⟨hy,_⟩ ⟨r,z⟩ ⟨hz,_⟩ he
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact Prod.ext rfl (hy.symm.trans ((congrArg (g s) he').trans hz)))
  have step : ∀ᶠ t in 𝓝 a, ∀ x ∈ A, (t,x) ∈ V ∧ (t,f t x) ∈ V ∧
      SmoothAt W (f t) x ∧ ∃ g : W.X → W.X, SmoothAt W g x ∧
        ∀ᶠ y in 𝓝 x, f t (g y) = y := by
    apply hA.eventually_forall_of_forall_eventually
    intro x hx
    have hv := vo.mem_nhds (sub (show (a,x) ∈ {a} ×ˢ A from ⟨rfl,hx⟩))
    have hv' : V ∈ 𝓝 (T (a,x)) := by simpa [T, ha] using hv
    obtain ⟨g,hg,hf⟩ := (h x hx).2
    filter_upwards [hv, ct x hx hv', hg, eventually_eventually_nhds.mpr hf] with z hz ht hg' hf'
    refine ⟨hz, ht, hg'.2, g z.1, hf'.self_of_nhds.2, ?_⟩
    have hc : ContinuousAt (fun y : W.X => (z.1,y)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    exact (hc.eventually hf').mono fun _ hy => hy.1
  filter_upwards [step] with t ht
  have hi : Function.Injective (f t) := by
    intro x y he
    by_cases hx : x ∈ A
    · have hy : (t,y) ∈ V := by
        by_cases hy : y ∈ A
        · exact (ht y hy).1
        · rw [← hout t y hy, ← he]; exact (ht x hx).2.1
      exact congrArg Prod.snd (iv (ht x hx).1 hy (Prod.ext rfl he))
    by_cases hy : y ∈ A
    · have hv : (t,x) ∈ V := by rw [← hout t x hx, he]; exact (ht y hy).2.1
      exact congrArg Prod.snd (iv hv (ht y hy).1 (Prod.ext rfl he))
    rwa [hout t x hx, hout t y hy] at he
  have localInv (x : W.X) : SmoothAt W (f t) x ∧
      ∃ g : W.X → W.X, SmoothAt W g x ∧ ∀ᶠ y in 𝓝 x, f t (g y) = y := by
    by_cases hx : x ∈ A
    · exact (ht x hx).2.2
    have e : f t =ᶠ[𝓝 x] id :=
      (hA.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => hout t y hy
    exact ⟨manifoldContDiffAt_congr (smoothId W x) e.symm, id, smoothId W x, e⟩
  choose g hg he using fun x => (localInv x).2
  let G := fun x => g x x
  have hG : Function.RightInverse G (f t) := fun x => (he x).self_of_nhds
  refine ⟨fun x => (localInv x).1, G, ?_, fun x => hi (hG _), hG⟩
  intro x
  exact manifoldContDiffAt_congr (hg x) ((he x).mono fun y hy => hi (hy.trans (hG y).symm))

variable {P : Type u} [TopologicalSpace P] {L : Set P} {U : Set W.X}
  {j k l : P → W.X}

/-- Agreement of germs up to a change of ambient coordinates. -/
def Related (W : Body m) (U : Set W.X) (L : Set P) (j k : P → W.X) : Prop :=
  ∃ F : W.X → W.X, IsDiffeomorphism W.smooth W.smooth F ∧
    closure {x | F x ≠ x} ⊆ U ∧ ∀ p ∈ L, F ∘ j =ᶠ[𝓝 p] k

theorem Related.refl : Related W U L j j :=
  ⟨id, ⟨smoothId W, id, smoothId W, fun _ => rfl, fun _ => rfl⟩,
   by simp, fun _ _ => .rfl⟩

theorem Related.symm (h : Related W U L j k) : Related W U L k j := by
  obtain ⟨F,⟨hf,G,hg,hl,hr⟩,hs,he⟩ := h
  refine ⟨G,⟨hg,F,hf,hr,hl⟩,Subset.trans (closure_mono ?_) hs, ?_⟩
  · exact fun x hx hfx => hx ((congrArg G hfx).symm.trans (hl x))
  · intro p hp
    exact (he p hp).mono fun y hy => (congrArg G hy).symm.trans (hl (j y))

theorem Related.trans (h : Related W U L j k) (h' : Related W U L k l) :
    Related W U L j l := by
  obtain ⟨F,⟨hf,G,hg,hl,hr⟩,hs,he⟩ := h
  obtain ⟨F',⟨hf',G',hg',hl',hr'⟩,hs',he'⟩ := h'
  have comp {f g : W.X → W.X} (h₁ : IsSmooth W.smooth W.smooth f)
      (h₂ : IsSmooth W.smooth W.smooth g) : IsSmooth W.smooth W.smooth (g ∘ f) :=
    manifoldContDiff_comp _ _ _ _ W.smooth.smoothStructure.property.1.1 f g h₁ h₂
  refine ⟨F' ∘ F, ⟨comp hf hf', G ∘ G', comp hg' hg, hl'.comp hl, hr'.comp hr⟩, ?_, ?_⟩
  · have sub : {x | (F' ∘ F) x ≠ x} ⊆ {x | F x ≠ x} ∪ {x | F' x ≠ x} := by
      intro x hx
      by_cases h : F x = x
      · exact Or.inr fun e => hx ((congrArg F' h).trans e)
      exact Or.inl h
    apply (closure_mono sub).trans
    rw [closure_union]
    exact union_subset hs hs'
  · exact fun p hp => ((he p hp).fun_comp F').trans (he' p hp)

/-- Propagate local changes of coordinates along the whole parameter interval.
No uniform subdivision or smooth dependence of the chosen global extensions
on their starting times is required. -/
theorem relatedEndpoints (H : ℝ → P → W.X)
    (step : ∀ a : unitInterval, ∀ᶠ t in 𝓝 a, Related W U L (H a) (H t.val)) :
    Related W U L (H 0) (H 1) := by
  let D : Set unitInterval := {t | Related W U L (H 0) (H t.val)}
  have hc : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      exact (step a).mono fun t ht h => ha (Related.trans h ht.symm)
    · refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      exact (step a).mono fun t ht => Related.trans ha ht
  have h0 : (0 : unitInterval) ∈ D := Related.refl
  have h1 : (1 : unitInterval) ∈ D := hc.eq_univ ⟨_,h0⟩ ▸ mem_univ _
  exact h1

theorem extendFamily (H : ℝ → P → W.X)
    (patch : ∀ a : unitInterval, ∃ (A : Set W.X) (f : ℝ → W.X → W.X),
      IsCompact A ∧ A ⊆ U ∧ (∀ x, f a x = x) ∧
      (∀ t x, x ∉ A → f t x = x) ∧ (∀ x ∈ A, InversePatch W f a x) ∧
      ∀ᶠ t in 𝓝 a, ∀ p ∈ L, f t.val ∘ H a =ᶠ[𝓝 p] H t.val) :
    Related W U L (H 0) (H 1) := by
  let := W.smooth.topologicalManifold.hausdorff
  apply relatedEndpoints H
  intro a
  obtain ⟨A,f,hA,hU,hid,ho,hp,he⟩ := patch a
  filter_upwards [continuous_subtype_val.continuousAt.eventually (smallStep hA hid ho hp),
    he] with t ht ht'
  exact ⟨f t.val, ht, (closure_minimal (fun x hx => by
    by_contra hn
    exact hx (ho _ _ hn)) hA.isClosed).trans hU, ht'⟩

open PartitionData

/-- Local check for a path of full-dimensional parametrizations. The last
clause is the local inverse problem for the time change in source coordinates.
At t = a the change is the identity in space. -/
def RegularAt (W : Body m) (H : ℝ → P → W.X) (a : ℝ) (p : P) : Prop :=
  map (H a) (𝓝 p) = 𝓝 (H a p) ∧
  (∃ V ∈ 𝓝 p, InjOn (H a) V) ∧
  ∀ χ : W.X → ℝ, PartitionData.ScalarSmooth W.smooth.smoothStructure.val χ →
    ∀ f : ℝ → W.X → W.X, (∀ᶠ q in 𝓝 p, ∀ t,
      f t (H a q) = H (a + χ (H a q) * (t-a)) q) →
      InversePatch W f a (H a p)

/-- Cut the change in time off inside U, using the image coordinates of the
current slice. Injectivity is only needed near the compact marked subset. -/
theorem extendRegular (H : ℝ → P → W.X) (hL : IsCompact L) (hU : IsOpen U)
    (hsub : ∀ a : unitInterval, H a '' L ⊆ U)
    (hinj : ∀ a : unitInterval, InjOn (H a) L)
    (reg : ∀ a : unitInterval, ∀ p ∈ L, ∀ᶠ q in 𝓝 p, RegularAt W H a q) :
    Related W U L (H 0) (H 1) := by
  classical
  let := W.smooth.topologicalManifold.hausdorff
  apply extendFamily H
  intro a
  have r p hp := (reg a p hp).self_of_nhds
  have hc : ∀ p ∈ L, ContinuousAt (H a) p := fun p hp => (r p hp).1.le
  obtain ⟨B,bo,bl,bi⟩ := (hinj a).exists_isOpen_superset hL hc fun p hp => (r p hp).2.1
  let V := B ∩ interior {q | RegularAt W H a q}
  have vo : IsOpen V := bo.inter isOpen_interior
  have vl : L ⊆ V := fun p hp => ⟨bl hp, mem_interior_iff_mem_nhds.mpr (reg a p hp)⟩
  have vi : InjOn (H a) V := bi.mono inter_subset_left
  have vr : ∀ p ∈ V, RegularAt W H a p := fun _ hp => (show interior {q | RegularAt W H a q} ⊆ {q | RegularAt W H a q} from interior_subset) hp.2
  have io : IsOpen (H a '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [← (vr p hp).1]
    exact image_mem_map (vo.mem_nhds hp)
  obtain ⟨η,hs,hk,hu,D,hD,hld,hd⟩ := Differential.fixedCutoff W.smooth (H a '' L)
    (U ∩ (H a '' V)) (hL.image_of_continuousOn fun p hp => (hc p hp).continuousWithinAt)
    (hU.inter io) (subset_inter (hsub a) (image_mono vl))
  let χ := fun x => (η x).val
  let f := fun (t : ℝ) (x : W.X) =>
    if hx : x ∈ H a '' V then H (a.val + χ x * (t - a.val)) hx.choose else x
  have formula (p) (hp : p ∈ V) (t) :
      f t (H a p) = H (a.val + χ (H a p) * (t-a.val)) p := by
    have h : H a p ∈ H a '' V := ⟨p,hp,rfl⟩
    dsimp only [f]
    rw [dite_eq_left h, vi h.choose_spec.1 hp h.choose_spec.2]
  refine ⟨tsupport χ, f, hk, hu.trans inter_subset_left, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ H a '' V
    · obtain ⟨p,hp,rfl⟩ := h
      simp [formula p hp]
    · exact dite_eq_right h
  · intro t x hx
    have e : χ x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support χ from hn))
    by_cases h : x ∈ H a '' V
    · obtain ⟨p,hp,rfl⟩ := h
      simp [formula p hp,e]
    · exact dite_eq_right h
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := (hu hx).2
    exact (vr p hp).2.2 χ hs f ((vo.eventually_mem hp).mono formula)
  · apply Eventually.of_forall
    intro t p hp
    filter_upwards [vo.mem_nhds (vl hp), hc p hp (hD.mem_nhds (hld ⟨p,hp,rfl⟩))] with q hq hq'
    have eq : χ (H a q) = 1 := hd _ hq'
    simp [Function.comp_apply, formula q hq, eq]

section Collars

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
  {S : Manifold n b X} {M : Body.{v} (n+1)} {i : X → M.X}
  (c d : Collar S M i)

abbrev Height := Ici (0 : ℝ)
abbrev foot : Height := ⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩

noncomputable def atHeight (x : X) (s : ℝ) : M.X :=
  if h : s ∈ Ico (0 : ℝ) c.width then c.j (x,⟨s,h⟩) else i x

@[simp] theorem atHeight_zero (x : X) : atHeight c x 0 = i x := by
  rw [atHeight, dite_eq_left (show (0 : ℝ) ∈ Ico 0 c.width from ⟨le_rfl,c.pos⟩)]
  exact c.base x

noncomputable def coords (x : X) (s : ℝ) : X × Ico (0 : ℝ) d.width := by
  classical
  exact if h : atHeight c x s ∈ range d.j then h.choose else (x,⟨0,le_rfl,d.pos⟩)

theorem coords_apply (x : X) (s : ℝ) (h : atHeight c x s ∈ range d.j) :
    d.j (coords c d x s) = atHeight c x s := by
  rw [coords, dite_eq_left h]
  exact h.choose_spec

@[simp] theorem coords_zero (x : X) : coords c d x 0 = (x,⟨0,le_rfl,d.pos⟩) := by
  apply d.product.1.injective
  have h : atHeight c x 0 ∈ range d.j := ⟨_, (d.base x).trans (atHeight_zero c x).symm⟩
  rw [coords_apply c d x 0 h, atHeight_zero, d.base]

/-- Tangentially contract the height argument to zero, and independently
interpolate normal heights. The square keeps the argument nonnegative for
parameters on both sides of 1. Only the germ along height zero matters. -/
noncomputable def path (t : ℝ) (p : X × Height) : M.X :=
  atHeight d (coords c d p.1 ((1-t)^2 * p.2.val)).1
    ((1-t)^2 * (coords c d p.1 p.2.val).2.val + t^2 * p.2.val)

@[simp] theorem path_base (t : ℝ) (x : X) : path c d t (x,foot) = i x := by
  simp [path]

@[simp] theorem path_one (p : X × Height) :
    path c d 1 p = atHeight d p.1 p.2.val := by
  simp [path]

theorem path_zero (p : X × Height) (h : atHeight c p.1 p.2.val ∈ range d.j) :
    path c d 0 p = atHeight c p.1 p.2.val := by
  simp only [path, sub_zero, one_pow, one_mul, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero]
  rw [atHeight, dite_eq_left (coords c d p.1 p.2.val).2.property]
  exact coords_apply c d _ _ h

theorem start_mem (x : X) :
    ∀ᶠ p : X × Height in 𝓝 (x,foot), atHeight c p.1 p.2.val ∈ range d.j := by
  have hm : c.j (x,⟨0,le_rfl,c.pos⟩) ∈ range d.j := by
    rw [c.base]
    exact ⟨_,d.base x⟩
  obtain ⟨A,ha,B,hb,hsub⟩ := mem_nhds_prod_iff.mp
    (c.product.1.continuous.continuousAt (d.product.1.isOpen_range.mem_nhds hm))
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hb
  have hw : ∀ᶠ s : Height in 𝓝 foot, s.val < c.width :=
    continuous_subtype_val.continuousAt (gt_mem_nhds (show foot.val < c.width from c.pos))
  filter_upwards [prod_mem_nhds ha (inter_mem (Metric.ball_mem_nhds foot hε) hw)]
    with p hp
  have h : p.2.val ∈ Ico (0 : ℝ) c.width := ⟨p.2.property, hp.2.2⟩
  rw [atHeight, dite_eq_left h]
  exact hsub (show (p.1,⟨p.2.val,h⟩) ∈ A ×ˢ B from ⟨hp.1,hB hp.2.1⟩)

theorem compare_of_regular (K : Set X) (hk : IsCompact K)
    (U : Set M.X) (hu : IsOpen U) (hi : i '' K ⊆ U)
    (h : ∀ a : unitInterval, ∀ x ∈ K, ∀ᶠ p in 𝓝 (x,foot), RegularAt M (path c d) a p) :
    ∃ (F : M.X → M.X) (r : ℝ), IsDiffeomorphism M.smooth M.smooth F ∧
      closure {y | F y ≠ y} ⊆ U ∧ EqOn F id (i '' K) ∧
      0 < r ∧ r ≤ c.width ∧ r ≤ d.width ∧
      ∀ x ∈ K, ∀ s : Ico (0 : ℝ) c.width, ∀ t : Ico (0 : ℝ) d.width,
        s.val = t.val → s.val < r → F (c.j (x,s)) = d.j (x,t) := by
  have ii : Function.Injective i := by
    intro x y e
    exact congrArg Prod.fst (c.product.1.injective
      ((c.base x).trans (e.trans (c.base y).symm)))
  have rel : Related M U (K ×ˢ {foot}) (path c d 0) (path c d 1) := by
    apply extendRegular (path c d) (hk.prod isCompact_singleton) hu
    · rintro a _ ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩
      obtain rfl : s = foot := hs
      rw [path_base]
      exact hi ⟨x,hx,rfl⟩
    · rintro a ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ e
      obtain rfl : s = foot := hs
      obtain rfl : t = foot := ht
      rw [path_base,path_base] at e
      exact Prod.ext (ii e) rfl
    · rintro a ⟨x,s⟩ ⟨hx,hs⟩
      obtain rfl : s = foot := hs
      exact h a x hx
  obtain ⟨F,hf,hs,he⟩ := rel
  have near (x) (hx : x ∈ K) : ∀ᶠ p : X × Height in 𝓝 (x,foot),
      F (atHeight c p.1 p.2.val) = atHeight d p.1 p.2.val := by
    filter_upwards [he (x,foot) ⟨hx,rfl⟩, start_mem c d x] with p ep mp
    simpa only [Function.comp_apply, path_zero c d p mp, path_one] using ep
  have uniform : ∀ᶠ s : Height in 𝓝 foot, ∀ x ∈ K,
      F (atHeight c x s.val) = atHeight d x s.val := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuous_swap.continuousAt (x := (foot,x))).eventually (near x hx)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨F,min ε (min c.width d.width),hf,hs,?_,lt_min hε (lt_min c.pos d.pos),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa using (near x hx).self_of_nhds
  · intro x hx s t e lt
    have hb : (⟨s.val,s.property.1⟩ : Height) ∈ Metric.ball foot ε := by
      change dist s.val (0:ℝ) < ε
      rw [Real.dist_eq,sub_zero,abs_of_nonneg s.property.1]
      exact lt_of_lt_of_le lt (min_le_left _ _)
    have eq : F (atHeight c x s.val) = atHeight d x s.val := hball hb x hx
    rw [atHeight, dite_eq_left s.property, congrArg (atHeight d x) e, atHeight, dite_eq_left t.property] at eq
    exact eq

variable {k : ℕ} {D : Set (Euclidean k)} {p : D}

theorem charts_congr {Y : Type*} [TopologicalSpace Y] {l : ℕ} {a : ModelKind}
    {R : Manifold l a Y} {f g : D → Y} (h : charts R D f p) (e : f =ᶠ[𝓝 p] g) :
    charts R D g p := by
  refine ⟨h.1.congr e, ?_⟩
  intro r hr hg
  obtain ⟨V,vo,hp,F,hF,he⟩ := h.2 r hr (by rwa [e.eq_of_nhds])
  exact ⟨V,vo,hp,F,hF,he.trans (e.fun_comp _)⟩

theorem scalar_cont {f : D → ℝ} (h : ambient id D f p) : ContinuousAt f p := by
  obtain ⟨V,vo,hp,F,hF,he⟩ := h
  exact ((hF.continuousOn.continuousAt (vo.mem_nhds hp)).comp
    continuous_subtype_val.continuousAt).congr he

theorem scalar_weight {t s : D → ℝ} (ht : ambient id D t p) (hs : ambient id D s p) :
    ambient id D (fun z => (1-t z)^2 * s z) p ∧
    ambient id D (fun z => (t z)^2 * s z) p := by
  obtain ⟨U,uo,up,T,hT,eT⟩ := ht
  obtain ⟨V,vo,vp,F,hF,eF⟩ := hs
  have a := hT.mono (inter_subset_left (s := U) (t := V))
  have b := hF.mono (inter_subset_right (s := U) (t := V))
  constructor
  · refine ⟨U ∩ V, uo.inter vo, ⟨up,vp⟩, fun x => (1-T x)^2 * F x,
      ((contDiffOn_const.sub a).pow 2).mul b, ?_⟩
    filter_upwards [eT,eF] with x h g
    exact congrArg₂ (fun r s : ℝ => (1-r)^2 * s) h g
  · refine ⟨U ∩ V, uo.inter vo, ⟨up,vp⟩, fun x => (T x)^2 * F x,
      (a.pow 2).mul b, ?_⟩
    filter_upwards [eT,eF] with x h g
    exact congrArg₂ (fun r s : ℝ => r^2 * s) h g

theorem scalar_sum {t s : D → ℝ} (ht : ambient id D t p) (hs : ambient id D s p) :
    ambient id D (fun z => t z + s z) p := by
  obtain ⟨U,uo,up,T,hT,eT⟩ := ht
  obtain ⟨V,vo,vp,F,hF,eF⟩ := hs
  refine ⟨U ∩ V,uo.inter vo,⟨up,vp⟩,T + F,
    (hT.mono inter_subset_left).add (hF.mono inter_subset_right),?_⟩
  exact eT.add eF

theorem atHeight_plot {x : D → X} {s : D → ℝ} (hx : charts S D x p)
    (hs : ambient id D s p) (hn : ∀ z, 0 ≤ s z) (hz : s p = 0) :
    charts M.smooth D (fun z => atHeight c (x z) (s z)) p := by
  classical
  let r := fun z => if h : s z < c.width then (⟨s z,hn z,h⟩ : Ico (0:ℝ) c.width)
    else ⟨0,le_rfl,c.pos⟩
  have small : ∀ᶠ z in 𝓝 p, s z < c.width :=
    (scalar_cont hs).eventually (gt_mem_nhds (by rw [hz]; exact c.pos))
  have hplot : ambient Subtype.val D r p := by
    obtain ⟨V,vo,hp,F,hF,he⟩ := hs
    refine ⟨V,vo,hp,F,hF,he.trans ?_⟩
    filter_upwards [small] with z h
    simp only [Function.comp_apply,r,dite_eq_left h,id_eq]
  let q := fun z => (x z,r z)
  apply charts_congr ((c.product.2 (q p) k D q p rfl).mp ⟨hx,hplot⟩)
  filter_upwards [small] with z h
  simp only [Function.comp_apply,q,r,dite_eq_left h,atHeight,
    dite_eq_left (show s z ∈ Ico (0:ℝ) c.width from ⟨hn z,h⟩)]

theorem coords_plot {x : D → X} {s : D → ℝ} (hx : charts S D x p)
    (hs : ambient id D s p) (hn : ∀ z, 0 ≤ s z) (hz : s p = 0) :
    charts S D (fun z => (coords c d (x z) (s z)).1) p ∧
    ambient id D (fun z => (coords c d (x z) (s z)).2.val) p := by
  let q := fun z => coords c d (x z) (s z)
  apply (d.product.2 (q p) k D q p rfl).mpr
  have h := atHeight_plot c hx hs hn hz
  apply charts_congr h
  have hm : atHeight c (x p) (s p) ∈ range d.j := by
    rw [hz,atHeight_zero]
    exact ⟨_,d.base _⟩
  exact (h.1.eventually (d.product.1.isOpen_range.eventually_mem hm)).mono
    fun z he => (coords_apply c d _ _ he).symm

/-- Joint smoothness on arbitrary test germs through the zero section.
Time is unrestricted, including germs crossing either endpoint. -/
theorem path_plot {x : D → X} {s t : D → ℝ} (hx : charts S D x p)
    (hs : ambient id D s p) (hn : ∀ z, 0 ≤ s z) (hz : s p = 0)
    (ht : ambient id D t p) :
    charts M.smooth D (fun z => path c d (t z) (x z,⟨s z,hn z⟩)) p := by
  have h₁ := (coords_plot c d hx (scalar_weight ht hs).1
    (fun z => mul_nonneg (sq_nonneg _) (hn z)) (by simp [hz])).1
  have h₂ := (coords_plot c d hx hs hn hz).2
  have h₃ := scalar_sum (scalar_weight ht h₂).1 (scalar_weight ht hs).2
  apply atHeight_plot d h₁ h₃
  · exact fun z => add_nonneg (mul_nonneg (sq_nonneg _) (coords c d _ _).2.property.1)
      (mul_nonneg (sq_nonneg _) (hn z))
  · simp [hz]

abbrev quadrantDomain := {z : Euclidean 2 | 0 ≤ z 0 ∧ 0 ≤ z 1}
abbrev origin : quadrantDomain := ⟨0,by constructor <;> exact le_rfl⟩
noncomputable def ray (s : ℝ → ℝ) (r : ℝ) : Euclidean 2 :=
  r • Pi.single 0 (1:ℝ) + s r • Pi.single 1 (1:ℝ)

@[simp] lemma ray_first (s : ℝ → ℝ) (r : ℝ) : ray s r 0 = r := by simp [ray]
@[simp] lemma ray_second (s : ℝ → ℝ) (r : ℝ) : ray s r 1 = s r := by simp [ray]

lemma ray_deriv {s : ℝ → ℝ} (hs : HasDerivWithinAt s 0 Height 0) :
    HasDerivWithinAt (ray s) (Pi.single 0 1) Height 0 := by
  have h := ((hasDerivWithinAt_id (0:ℝ) Height).smul_const
    (Pi.single (0:Fin 2) (1:ℝ) : Euclidean 2)).add (hs.smul_const (Pi.single (1:Fin 2) (1:ℝ) : Euclidean 2))
  simpa [ray,id] using! h

lemma along_ray {g : quadrantDomain → ℝ} {G : Euclidean 2 → ℝ}
    (he : (fun z : quadrantDomain => G z.val) =ᶠ[𝓝 origin] g)
    {s : ℝ → ℝ} {a : ℝ} (hs : HasDerivWithinAt s a Height 0) (hz : s 0 = 0)
    (hn : ∀ r, 0 ≤ r → 0 ≤ s r) :
    ∀ᶠ r in 𝓝[Height] (0:ℝ), ∃ z : quadrantDomain,
      z.val 0 = r ∧ z.val 1 = s r ∧ G (ray s r) = g z := by
  let f : Height → quadrantDomain := fun r =>
    ⟨ray s r,by simp only [quadrantDomain,mem_ofPred_eq,ray_first,ray_second]
                exact ⟨r.property, hn r r.property⟩⟩
  rw [nhdsWithin_eq_map_subtype_coe (show (0:ℝ) ∈ Height from self_mem_Ici)]
  have ht : Tendsto f (𝓝 foot) (𝓝 origin) := by
    apply tendsto_subtype_rng.mpr
    have h : Tendsto Subtype.val (𝓝 foot) (𝓝[Height] (0:ℝ)) := by
      rw [nhdsWithin_eq_map_subtype_coe (show (0:ℝ) ∈ Height from self_mem_Ici)]
      exact le_rfl
    have h' := hs.continuousWithinAt.tendsto.comp h
    rw [hz] at h'
    have hc : Tendsto (fun z : Height => z.val) (𝓝 foot) (𝓝 (0:ℝ)) :=
      continuous_subtype_val.continuousAt
    simpa [f,ray,origin,Function.comp_def] using
      ((hc.smul (tendsto_const_nhds (x := Pi.single (0:Fin 2) (1:ℝ)))).add
        (h'.smul (tendsto_const_nhds (x := Pi.single (1:Fin 2) (1:ℝ)))))
  apply eventually_map.mpr
  filter_upwards [ht.eventually he] with r hr
  exact ⟨f r,ray_first _ _,ray_second _ _,hr⟩

lemma normal_recover (x : X) :
    ∀ᶠ r in 𝓝[Height] (0:ℝ),
      (coords d c (coords c d x r).1 (coords c d x r).2.val).2.val = r := by
  rw [nhdsWithin_eq_map_subtype_coe (show (0:ℝ) ∈ Height from self_mem_Ici)]
  apply eventually_map.mpr
  have h : ContinuousAt (fun r : Height => (x,r)) foot :=
    continuousAt_const.prodMk continuousAt_id
  have hw : ∀ᶠ s : Height in 𝓝 foot, s.val < c.width :=
    continuous_subtype_val.continuousAt (gt_mem_nhds (show foot.val < c.width from c.pos))
  filter_upwards [h.eventually (start_mem c d x), hw] with r hm hr
  have e : atHeight d (coords c d x r).1 (coords c d x r).2.val =
      c.j (x,⟨r.val,r.property,hr⟩) := by
    rw [atHeight,dite_eq_left (coords c d x r).2.property]
    exact (coords_apply c d x r hm).trans (dite_eq_left
      (show r.val ∈ Ico (0:ℝ) c.width from ⟨r.property,hr⟩))
  exact congrArg (fun z => z.2.val) (c.product.1.injective
    ((coords_apply d c _ _ ⟨_,e.symm⟩).trans e))

theorem normal_positive (x : X) :
    ∃ a : ℝ, 0 < a ∧ HasDerivWithinAt (fun r => (coords c d x r).2.val) a Height 0 := by
  let s := fun r => (coords c d x r).2.val
  have hz : s 0 = 0 := by simp [s]
  have hn (r) : 0 ≤ s r := (coords c d x r).2.property.1
  have hx : charts S quadrantDomain (fun _ => x) origin := by
    refine ⟨continuousAt_const, fun e _ _ => ?_⟩
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (e x).val,contDiffOn_const,.rfl⟩
  have pr (i : Fin 2) : ambient id quadrantDomain (fun z => z.val i) origin :=
    ⟨univ,isOpen_univ,mem_univ _,fun y => y i,contDiffOn_apply ℝ _ _ _,.rfl⟩
  obtain ⟨hb,hs⟩ := coords_plot c d hx (pr 0) (fun z => z.property.1) rfl
  obtain ⟨U,uo,hu,F,hF,eF⟩ := hs
  have df := ((hF.contDiffAt (uo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  let z : ℝ → ℝ := fun _ => 0
  have dz : HasDerivWithinAt z 0 Height 0 := hasDerivWithinAt_const _ _ _
  have z0 : ray z 0 = origin.val := by simp [z,ray]
  have ez := along_ray eF dz rfl (fun _ _ => le_rfl)
  rw [← z0] at df
  let a := fderiv ℝ F (ray z 0) (Pi.single 0 1)
  have ds : HasDerivWithinAt s a Height 0 := by
    apply (df.comp_hasDerivWithinAt 0 (ray_deriv dz)).congr_of_eventuallyEq
    · filter_upwards [ez] with r hr
      obtain ⟨q,hq,_,e⟩ := hr
      change F (ray z r) = s (q.val 0) at e
      rw [hq] at e
      exact e.symm
    · rw [Function.comp_apply,z0]
      exact eF.eq_of_nhds.symm
  refine ⟨a,?_,ds⟩
  have ha : 0 ≤ a := by
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp ds
    change Tendsto _ (𝓝[Ici (0:ℝ) \ {0}] 0) _ at hlim
    rw [Ici_sdiff_left] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_field,hz,sub_zero,sub_zero]
    exact div_nonneg (hn _) (le_of_lt hr)
  apply ha.lt_of_ne
  intro hzero
  rw [← hzero] at ds
  obtain ⟨V,vo,hv,G,hG,eG⟩ := (coords_plot d c hb (pr 1) (fun q => q.property.2) rfl).2
  have dg := ((hG.contDiffAt (vo.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have s0 : ray s 0 = origin.val := by simp [ray,hz]
  let b := fderiv ℝ G origin.val (Pi.single 0 1)
  have d₀ : HasDerivWithinAt (fun _ => (0:ℝ)) b Height 0 := by
    have hG0 := dg
    rw [← z0] at hG0
    have d0 := hG0.comp_hasDerivWithinAt 0 (ray_deriv dz)
    rw [z0] at d0
    apply d0.congr_of_eventuallyEq
    · filter_upwards [along_ray eG dz rfl (fun _ _ => le_rfl)] with r hr
      obtain ⟨q,_,hq,e⟩ := hr
      simpa [Function.comp_def,hq,z] using e.symm
    · simpa [Function.comp_def,z0,origin] using eG.eq_of_nhds.symm
  have d₁ : HasDerivWithinAt id b Height 0 := by
    have hG1 := dg
    rw [← s0] at hG1
    have d1 := hG1.comp_hasDerivWithinAt 0 (ray_deriv ds)
    rw [s0] at d1
    apply d1.congr_of_eventuallyEq
    · filter_upwards [along_ray eG ds hz (fun r _ => hn r),normal_recover c d x] with r hr he
      obtain ⟨q,hq,hq',e⟩ := hr
      simp only [Function.comp_apply,id_eq,hq,hq'] at e
      exact (e.trans he).symm
    · simpa [Function.comp_def,s0,origin] using eG.eq_of_nhds.symm
  have eq0 := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ d₀ dz
  have eq1 := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ d₁ (hasDerivWithinAt_id _ _)
  exact zero_ne_one (eq0.symm.trans eq1)

theorem interpolated_normal_positive (x : X) (t : ℝ) :
    ∃ b : ℝ, 0 < b ∧ HasDerivWithinAt
      (fun r => (1-t)^2 * (coords c d x r).2.val + t^2 * r) b Height 0 := by
  obtain ⟨a,ha,h⟩ := normal_positive c d x
  refine ⟨(1-t)^2 * a + t^2 * 1, ?_,
    (h.const_mul _).add ((hasDerivWithinAt_id _ _).const_mul _)⟩
  by_cases ht : t = 0
  · simpa [ht]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ha.le)
      (mul_pos (sq_pos_of_ne_zero ht) one_pos)

/-- Use a point of the face for the irrelevant values outside the chart. -/
noncomputable def readCollar (x : X) (y : M.X) : X × Ico (0:ℝ) c.width := by
  classical
  exact if h : y ∈ range c.j then h.choose else (x,⟨0,le_rfl,c.pos⟩)

theorem readCollar_right (x : X) {y : M.X} (h : y ∈ range c.j) :
    c.j (readCollar c x y) = y := by
  rw [readCollar,dite_eq_left h]
  exact h.choose_spec

@[simp] theorem readCollar_left (x : X) (q : X × Ico (0:ℝ) c.width) :
    readCollar c x (c.j q) = q :=
  c.product.1.injective (readCollar_right c x (mem_range_self q))

theorem readCollar_plot (x : X) {y : D → M.X} (hy : charts M.smooth D y p)
    (hm : y p ∈ range c.j) :
    charts S D (fun z => (readCollar c x (y z)).1) p ∧
    ambient id D (fun z => (readCollar c x (y z)).2.val) p := by
  let q := readCollar c x ∘ y
  apply (c.product.2 (q p) k D q p rfl).mpr
  apply charts_congr hy
  exact (hy.1.eventually (c.product.1.isOpen_range.eventually_mem hm)).mono
    fun z he => (readCollar_right c x he).symm

noncomputable def deformation (x : X) (t : ℝ) (y : M.X) : M.X :=
  let q := readCollar c x y
  path c d t (q.1,⟨q.2.val,q.2.property.1⟩)

theorem deformation_fixed (x : X) (t : ℝ) {y : M.X} (hm : y ∈ range c.j)
    (hb : y ∈ boundary M.smooth) : deformation c d x t y = y := by
  obtain ⟨q,rfl⟩ := hm
  have e := (c.inward q).mp hb
  have he : q.2 = ⟨0,le_rfl,c.pos⟩ := Subtype.ext e
  have he' : (⟨q.2.val,q.2.property.1⟩ : Height) = foot := Subtype.ext e
  simp only [deformation, readCollar_left,he',path_base]
  exact (c.base q.1).symm.trans (congrArg c.j (Prod.ext rfl he.symm))

theorem deformation_plot (x : X) {y : D → M.X} {t : D → ℝ}
    (hy : charts M.smooth D y p) (hm : y p ∈ range c.j)
    (hb : y p ∈ boundary M.smooth) (ht : ambient id D t p) :
    charts M.smooth D (fun z => deformation c d x (t z) (y z)) p := by
  obtain ⟨h₁,h₂⟩ := readCollar_plot c x hy hm
  apply path_plot c d h₁ h₂ (fun z => (readCollar c x (y z)).2.property.1) _ ht
  exact (c.inward _).mp (by rw [readCollar_right c x hm]; exact hb)

theorem height_deformation (x : X) (t : ℝ) :
    ∃ b : ℝ, 0 < b ∧ HasDerivWithinAt
      (fun r => (readCollar d x (deformation c d x t (atHeight c x r))).2.val) b Height 0 := by
  obtain ⟨b,hb,hd⟩ := interpolated_normal_positive c d x t
  let h := fun r => (1-t)^2 * (coords c d x r).2.val + t^2 * r
  have h0 : h 0 = 0 := by simp [h]
  have near : ∀ᶠ r in 𝓝[Height] (0:ℝ), h r < d.width :=
    hd.continuousWithinAt.eventually (gt_mem_nhds
      (show h 0 < d.width from h0.symm ▸ d.pos))
  have small : ∀ᶠ r in 𝓝[Height] (0:ℝ), r < c.width :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds c.pos)
  have eq : (fun r => (readCollar d x (deformation c d x t (atHeight c x r))).2.val)
      =ᶠ[𝓝[Height] (0:ℝ)] h := by
    filter_upwards [small,near,self_mem_nhdsWithin] with r hr hs hn
    have hmem : h r ∈ Ico (0:ℝ) d.width :=
      ⟨add_nonneg (mul_nonneg (sq_nonneg _) (coords c d _ _).2.property.1)
        (mul_nonneg (sq_nonneg _) hn),hs⟩
    simp only [atHeight, dite_eq_left (show r ∈ Ico (0:ℝ) c.width from ⟨hn,hr⟩),
      deformation,readCollar_left,path,h,dite_eq_left hmem]
  exact ⟨b,hb,hd.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin self_mem_Ici)⟩

end Collars

section Coordinates
variable {n k : ℕ} {a : ModelKind} {Y : Type v} [TopologicalSpace Y]
    {R : Manifold n a Y} {D : Set (Euclidean k)} {p : D}

theorem chart_symm_plot {e : ModelChart n a Y} (he : e ∈ R.smoothStructure.val)
    {q : D → ModelSpace n a} (hq : ambient Subtype.val D q p)
    (hp : q p ∈ e.target) : charts R D (e.symm ∘ q) p := by
  obtain ⟨U,uo,up,F,hF,ef⟩ := hq
  have cq : ContinuousAt q p := by
    apply tendsto_subtype_rng.mpr
    exact ((hF.continuousOn.continuousAt (uo.mem_nhds up)).comp
      continuous_subtype_val.continuousAt).congr ef
  refine ⟨(e.symm.continuousAt hp).comp cq,?_⟩
  intro d hd hd'
  have ht : q p ∈ (e.symm.trans d).source := ⟨hp,hd'⟩
  obtain ⟨V,vo,vp,G,hG,eg⟩ := (R.smoothStructure.property.1.2 e he d hd).1 (q p) ht
  have hv : F p.val ∈ V := by rw [ef.eq_of_nhds]; exact vp
  have ho := hF.continuousOn.isOpen_inter_preimage uo vo
  refine ⟨_,ho,⟨up,hv⟩,G ∘ F,hG.comp (hF.mono inter_subset_left)
    (fun _ hz => hz.2),?_⟩
  filter_upwards [ef,cq ((e.symm.trans d).open_source.mem_nhds ht),
    continuous_subtype_val.continuousAt (ho.mem_nhds (show p.val ∈ U ∩ F ⁻¹' V from ⟨up,hv⟩))]
    with z ez hzt hz
  change F z.val = (q z).val at ez
  have hm : F z.val ∈ V := hz.2
  rw [ez] at hm
  exact (congrArg G ez).trans (eg _ hzt hm)

theorem chart_symm_identity_plot {e : ModelChart n a Y} (he : e ∈ R.smoothStructure.val)
    {z : ModelSpace n a} (hz : z ∈ e.target) :
    charts R (ModelData.modelSet n a) e.symm z :=
  chart_symm_plot he (q := id) ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,.rfl⟩ hz

end Coordinates
section Differential
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compute the tangential restriction of a differential by testing straight
lines in the zero face. -/
theorem face_derivative {g : Euclidean (n+1) → E} {z : Euclidean (n+1)}
    {L : Euclidean (n+1) →L[ℝ] E} (hd : HasFDerivAt g L z)
    (hz : z (Fin.last n) = 0)
    (hg : ∀ᶠ y in 𝓝 z, y (Fin.last n) = 0 → g y = 0)
    (v : Euclidean (n+1)) (hv : v (Fin.last n) = 0) : L v = 0 := by
  let l : ℝ → Euclidean (n+1) := fun r => z + r • v
  have h : HasDerivAt l v 0 := by
    simpa [l] using! (((hasDerivAt_id (0:ℝ)).smul_const v).const_add z)
  have h0 : l 0 = z := by simp [l]
  rw [← h0] at hd hg
  have he : g ∘ l =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.continuousAt.eventually hg] with r hr
    exact hr (by simp [l,hz,hv])
  exact ((hd.comp_hasDerivAt 0 h).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const _ _)

/-- A height detector on the target vanishing on the face suffices to
certify invertibility. Neither a preferred trivialization of the tangent
bundle nor an identification of a unit normal is needed. -/
theorem transverse_bijective {F : Euclidean (n+1) → Euclidean (n+1)}
    {z v : Euclidean (n+1)} {L : Euclidean (n+1) →L[ℝ] Euclidean (n+1)}
    (hd : HasFDerivAt F L z) (hz : z (Fin.last n) = 0)
    (hf : ∀ᶠ y in 𝓝 z, y (Fin.last n) = 0 → F y = y)
    {G : Euclidean (n+1) → ℝ} {B : Euclidean (n+1) →L[ℝ] ℝ}
    (hg : HasFDerivAt G B z)
    (hg0 : ∀ᶠ y in 𝓝 z, y (Fin.last n) = 0 → G y = 0)
    (hv : B (L v) ≠ 0) : Function.Bijective L := by
  have tangent (w : Euclidean (n+1)) (hw : w (Fin.last n) = 0) : L w = w := by
    have h := face_derivative (hd.sub (hasFDerivAt_id z)) hz
      (hf.mono fun y hy h => sub_eq_zero.mpr (hy h)) w hw
    exact sub_eq_zero.mp h
  have van (w : Euclidean (n+1)) (hw : w (Fin.last n) = 0) : B (L w) = 0 := by
    rw [tangent w hw]
    exact face_derivative hg hz hg0 w hw
  have ker (w : Euclidean (n+1)) (h : L w = 0) : w = 0 := by
    let j := Fin.last n
    have h' := van (w j • v - v j • w) (by simp [j,mul_comm])
    simp only [map_sub,map_smul,h,smul_zero,sub_zero,smul_eq_mul] at h'
    have hw : w j = 0 := (mul_eq_zero.mp h').resolve_right hv
    exact (tangent w hw).symm.trans h
  have inj : Function.Injective L := by
    intro u w e
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  exact ⟨inj,LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from inj)⟩

end Differential

section ChartCalculation
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
  {S : Manifold n b X} {M : Body.{v} (n+1)} {i : X → M.X}
  (c d : Collar S M i)

theorem collar_curve (x : X) (e : ModelChart (n+1) M.kind M.X)
    (he : e ∈ M.smooth.smoothStructure.val) (hx : i x ∈ e.source) :
    ContinuousWithinAt (atHeight c x) Height 0 ∧
    ∃ v, HasDerivWithinAt (fun r => (e (atHeight c x r)).val) v Height 0 := by
  have h : charts S quadrantDomain (fun _ => x) origin := by
    refine ⟨continuousAt_const, fun a _ _ => ?_⟩
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (a x).val,contDiffOn_const,.rfl⟩
  have pr : ambient id quadrantDomain (fun z => z.val 0) origin :=
    ⟨univ,isOpen_univ,mem_univ _,fun y => y 0,contDiffOn_apply ℝ _ _ _,.rfl⟩
  have hc := atHeight_plot c h pr (fun z => z.property.1) rfl
  obtain ⟨U,uo,hu,F,hF,ef⟩ := hc.2 e he (by simpa using hx)
  let z : ℝ → ℝ := fun _ => 0
  let q : Height → quadrantDomain := fun r =>
    ⟨ray z r,by simp [quadrantDomain,z,show 0 ≤ r.val from r.property]⟩
  have hq : ContinuousAt q foot := by
    have ht : Continuous q := by unfold q ray z; fun_prop
    exact ht.continuousAt
  have h0 : q foot = origin := Subtype.ext (by simp [q,z,ray])
  rw [← h0] at hc ef hu
  have dz := ray_deriv (show HasDerivWithinAt z 0 Height 0 from hasDerivWithinAt_const _ _ _)
  have df := ((hF.contDiffAt (uo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · unfold ContinuousWithinAt
    rw [nhdsWithin_eq_map_subtype_coe (show (0:ℝ) ∈ Height from self_mem_Ici), tendsto_map'_iff]
    simpa [Function.comp_def,q] using (hc.1.comp hq).tendsto
  · refine ⟨_, (df.comp_hasDerivWithinAt 0 dz).congr_of_eventuallyEq ?_ ?_⟩
    · rw [nhdsWithin_eq_map_subtype_coe (show (0:ℝ) ∈ Height from self_mem_Ici)]
      apply eventually_map.mpr
      filter_upwards [hq.eventually ef] with r hr
      simpa [Function.comp_def,q] using hr.symm
    · simpa [Function.comp_def,q] using ef.eq_of_nhds.symm

theorem deformation_derivative (x : X) (t : ℝ) (e : ModelChart (n+1) M.kind M.X)
    (he : e ∈ M.smooth.smoothStructure.val) (hx : i x ∈ e.source)
    (hz : (e (i x)).val (Fin.last n) = 0)
    (hface : ∀ y ∈ e.source, (e y).val (Fin.last n) = 0 → y ∈ boundary M.smooth)
    {F : Euclidean (n+1) → Euclidean (n+1)}
    (hf : DifferentiableAt ℝ F (e (i x)).val)
    (ef : ∀ᶠ y in 𝓝 (i x), F (e y).val = (e (deformation c d x t y)).val) :
    Function.Bijective (fderiv ℝ F (e (i x)).val) := by
  let z := e (i x)
  have et := e.map_source hx
  have hp := chart_symm_identity_plot (R := M.smooth) he et
  have mc : i x ∈ range c.j := ⟨_,c.base x⟩
  have md : i x ∈ range d.j := ⟨_,d.base x⟩
  have mb : i x ∈ boundary M.smooth := by
    rw [← c.base x]
    exact (c.inward _).mpr rfl
  have hr := readCollar_plot d x hp (by rw [e.left_inv hx]; exact md)
  obtain ⟨V,vo,vp,G,hG,eg⟩ := hr.2
  have dg := ((hG.contDiffAt (vo.mem_nhds vp)).differentiableAt (by simp)).hasFDerivAt
  have es : Tendsto e.symm (𝓝 z) (𝓝 (i x)) := by
    simpa only [z,e.left_inv hx] using (e.symm.continuousAt et).tendsto
  have gchart : ∀ᶠ y in 𝓝 (i x), G (e y).val = (readCollar d x y).2.val := by
    filter_upwards [(e.continuousAt hx).eventually eg,e.open_source.mem_nhds hx] with y hy h
    simpa only [Function.comp_apply,e.left_inv h,id_eq] using hy
  have face : ∀ᶠ y in 𝓝 z.val, y (Fin.last n) = 0 → F y = y ∧ G y = 0 := by
    have inside : ∀ᶠ y in 𝓝[ModelData.modelSet (n+1) M.kind] z.val,
        y (Fin.last n) = 0 → F y = y ∧ G y = 0 := by
      rw [nhdsWithin_eq_map_subtype_coe z.property]
      apply eventually_map.mpr
      filter_upwards [es.eventually ef,eg,e.open_target.mem_nhds et,
        es (c.product.1.isOpen_range.mem_nhds mc),es (d.product.1.isOpen_range.mem_nhds md)]
        with y fy gy hy cy dy
      intro h
      have hb := hface _ (e.map_target hy) (by rwa [e.right_inv hy])
      rw [deformation_fixed c d x t cy hb,e.right_inv hy] at fy
      exact ⟨fy,gy.trans ((d.inward _).mp (by rw [readCollar_right d x dy]; exact hb))⟩
    rw [eventually_nhdsWithin_iff] at inside
    exact inside.mono fun y hy h => hy (by
      cases M.kind
      · exact le_of_eq h.symm
      · exact mem_univ _) h
  obtain ⟨cc,v,dv⟩ := collar_curve c x e he hx
  have defc := (deformation_plot c d x hp
    (by rwa [e.left_inv hx]) (by rwa [e.left_inv hx])
    (t := fun _ => t) ⟨univ,isOpen_univ,mem_univ _,fun _ => t,contDiffOn_const,.rfl⟩).1
  have cdef : ContinuousAt (deformation c d x t) (i x) := by
    have ct := defc.comp (e.continuousAt hx)
    apply ct.congr
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,e.left_inv hy]
  have ca : Tendsto (atHeight c x) (𝓝[Height] 0) (𝓝 (i x)) := by
    simpa only [atHeight_zero] using cc.tendsto
  obtain ⟨a,ha,da⟩ := height_deformation c d x t
  have dF := hf.hasFDerivAt
  refine transverse_bijective dF hz (face.mono fun _ h e => (h e).1) dg
    (face.mono fun _ h e => (h e).2) (v := v) ?_
  have e0 : F (e (i x)).val = (e (i x)).val := (face.self_of_nhds hz).1
  have dg' : HasFDerivAt G (fderiv ℝ G z.val) (F (e (i x)).val) := by rw [e0]; exact dg
  have comp := dg'.comp (e (i x)).val dF
  have de : HasDerivWithinAt (fun r => G (F (e (atHeight c x r)).val))
      (fderiv ℝ G z.val (fderiv ℝ F z.val v)) Height 0 := by
    have h0 := atHeight_zero c x
    have h := comp
    rw [← h0] at h
    simpa only [Function.comp_def,h0] using! h.comp_hasDerivWithinAt 0 dv
  have ey : (fun r => G (F (e (atHeight c x r)).val)) =ᶠ[𝓝[Height] (0:ℝ)]
      fun r => (readCollar d x (deformation c d x t (atHeight c x r))).2.val := by
    have hc := cdef.tendsto.comp ca
    rw [deformation_fixed c d x t mc mb] at hc
    filter_upwards [ca.eventually ef,hc.eventually gchart] with r he hg
    rw [he]; exact hg
  exact ((uniqueDiffWithinAt_Ici _).eq_deriv _ (de.congr_of_eventuallyEq ey.symm
    (ey.symm.eq_of_nhdsWithin self_mem_Ici)) da).trans_ne ha.ne'

end ChartCalculation
section Track
variable {n : ℕ}
noncomputable def pack (n : ℕ) : (ℝ × Euclidean n) ≃L[ℝ] Euclidean (n+1) :=
  Fin.consEquivL ℝ (fun _ : Fin (n+1) => ℝ)

lemma pack_last (z : ℝ × Euclidean (n+1)) :
    pack _ z (Fin.last (n+1)) = z.2 (Fin.last n) := by
  exact Fin.cons_succ (α := fun _ => ℝ) z.1 z.2 (Fin.last n)

def Nice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U

namespace Nice
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}

lemma of_global (h : ContDiff ℝ (⊤ : ℕ∞) f) : Nice f x :=
  ⟨univ,isOpen_univ,mem_univ _,h.contDiffOn⟩
lemma diff (h : Nice f x) : DifferentiableAt ℝ f x := by
  obtain ⟨_,ho,hx,hf⟩ := h
  exact (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
lemma near (h : Nice f x) : ∀ᶠ y in 𝓝 x, Nice f y := by
  obtain ⟨U,ho,hx,hf⟩ := h
  exact (ho.eventually_mem hx).mono fun y hy => ⟨U,ho,hy,hf⟩
lemma comp (hg : Nice g (f x)) (hf : Nice f x) : Nice (g ∘ f) x := by
  obtain ⟨U,uo,ux,hf⟩ := hf
  obtain ⟨V,vo,vx,hg⟩ := hg
  exact ⟨_,hf.continuousOn.isOpen_inter_preimage uo vo,⟨ux,vx⟩,
    hg.comp (hf.mono inter_subset_left) fun _ hz => hz.2⟩
lemma pair {h : E → G} (hf : Nice f x) (hh : Nice h x) :
    Nice (fun y => (f y,h y)) x := by
  obtain ⟨U,uo,ux,hf⟩ := hf
  obtain ⟨V,vo,vx,hh⟩ := hh
  exact ⟨_,uo.inter vo,⟨ux,vx⟩,(hf.mono inter_subset_left).prodMk (hh.mono inter_subset_right)⟩
end Nice

def track (F : ℝ × Euclidean n → Euclidean n) (z : ℝ × Euclidean n) := (z.1,F z)

theorem track_bijective {F : ℝ × Euclidean n → Euclidean n} {p : ℝ × Euclidean n}
    (hf : Nice F p) (hb : Function.Bijective (fderiv ℝ (fun x => F (p.1,x)) p.2)) :
    Function.Bijective (fderiv ℝ (track F) p) := by
  let L := fderiv ℝ F p
  have d : HasFDerivAt F L p := hf.diff.hasFDerivAt
  have dt := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk d
  have ds := d.comp p.2 ((hasFDerivAt_const p.1 p.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id _))
  change Function.Bijective (fderiv ℝ (F ∘ fun x => (p.1,id x)) p.2) at hb
  rw [ds.fderiv] at hb
  rw [show fderiv ℝ (track F) p = _ from dt.fderiv]
  have inj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ (Euclidean n)).prod L) := by
    rintro ⟨t,u⟩ ⟨s,v⟩ h
    obtain ⟨rfl,e⟩ : t = s ∧ L (t,u) = L (s,v) := Prod.mk.inj h
    refine Prod.ext rfl ?_
    apply hb.1
    change L (0,u) = L (0,v)
    simpa using (show L ((t,u) - (t,0)) = L ((t,v) - (t,0)) by rw [map_sub,map_sub,e])
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩


noncomputable def packed (F : ℝ × Euclidean n → Euclidean n) :=
  pack n ∘ track F ∘ (pack n).symm

theorem packed_data {F : ℝ × Euclidean n → Euclidean n} {p : ℝ × Euclidean n}
    (hf : Nice F p) (hb : Function.Bijective (fderiv ℝ (fun x => F (p.1,x)) p.2)) :
    Nice (packed F) (pack n p) ∧
    Function.Bijective (fderiv ℝ (packed F) (pack n p)) := by
  have nice : Nice (track F) p := (Nice.of_global contDiff_fst).pair hf
  have nt : Nice (track F) ((pack n).symm (pack n p)) := by simpa
  refine ⟨(Nice.of_global (pack n).contDiff).comp
    (nt.comp (Nice.of_global (pack n).symm.contDiff)),?_⟩
  have d := nt.diff.hasFDerivAt.comp _ (pack n).symm.hasFDerivAt
  unfold packed
  rw [((pack n).hasFDerivAt.comp _ d).fderiv]
  have bi : Function.Bijective (fderiv ℝ (track F) ((pack n).symm (pack n p))) := by
    simpa using track_bijective hf hb
  exact (pack n).bijective.comp (bi.comp (pack n).symm.bijective)

theorem track_sign {F : ℝ × Euclidean (n+1) → Euclidean (n+1)} {p : ℝ × Euclidean (n+1)}
    (hf : Nice F p) (hb : Function.Bijective (fderiv ℝ (fun x => F (p.1,x)) p.2))
    (hz : p.2 (Fin.last n) = 0)
    (face : ∀ᶠ y in 𝓝 p, y.2 (Fin.last n) = 0 → F y (Fin.last n) = 0)
    (half : ∀ᶠ y in 𝓝 p, 0 ≤ y.2 (Fin.last n) → 0 ≤ F y (Fin.last n)) :
    ∀ᶠ y in 𝓝 p, 0 ≤ F y (Fin.last n) ↔ 0 ≤ y.2 (Fin.last n) := by
  obtain ⟨⟨U,uo,up,hu⟩,bi⟩ := packed_data hf hb
  have ht : Tendsto (pack _).symm (𝓝 (pack _ p)) (𝓝 p) := by
    simpa using (pack _).symm.continuous.continuousAt (x := pack _ p) |>.tendsto
  have sign := BoundaryInverse.normal_sign_near (⊤ : ℕ∞) (by simp) (packed F)
    U uo hu (pack _ p) up ((pack_last p).trans hz) bi.2
    (by
      filter_upwards [ht.eventually face] with y hy
      have eq := pack_last ((pack _).symm y)
      rw [ContinuousLinearEquiv.apply_symm_apply] at eq
      rw [eq]
      exact fun h => (pack_last _).trans (hy h))
    (by
      filter_upwards [ht.eventually half] with y hy
      have eq := pack_last ((pack _).symm y)
      rw [ContinuousLinearEquiv.apply_symm_apply] at eq
      rw [eq]
      simp only [packed,Function.comp_apply,pack_last,track]
      exact hy)
  filter_upwards [(pack _).continuous.continuousAt.eventually sign] with y hy
  simpa [packed,pack_last,track] using hy


theorem track_inverse {F : ℝ × Euclidean n → Euclidean n} {p : ℝ × Euclidean n}
    (hf : Nice F p) (hb : Function.Bijective (fderiv ℝ (fun x => F (p.1,x)) p.2)) :
    ∃ G : ℝ × Euclidean n → Euclidean n, Nice G (track F p) ∧
      (∀ᶠ y in 𝓝 p, G (track F y) = y.2) ∧
      ∀ᶠ z in 𝓝 (track F p), F (track G z) = z.2 := by
  obtain ⟨⟨U,uo,up,hu⟩,bi⟩ := packed_data hf hb
  obtain ⟨j,hp,hj,hi⟩ := InteriorInverse.euclidean_inverse (⊤ : ℕ∞) (by simp) _ U uo hu
    (pack _ p) up _ ((hu.contDiffAt (uo.mem_nhds up)).differentiableAt
      (by simp)).hasFDerivAt bi
  have jm (x) : j (pack n x) = pack n (track F x) := by simp [hj,packed]
  have hq := j.map_source hp
  rw [jm] at hq
  let J := (pack n).symm ∘ j.symm ∘ pack n
  have ni : Nice j.symm (pack n (track F p)) := ⟨_,j.open_target,hq,hi⟩
  have hn : Nice J (track F p) :=
    (Nice.of_global (pack n).symm.contDiff).comp (ni.comp (Nice.of_global (pack n).contDiff))
  refine ⟨Prod.snd ∘ J,(Nice.of_global contDiff_snd).comp hn,?_,?_⟩
  · filter_upwards [(pack _).continuous.continuousAt (j.open_source.mem_nhds hp)] with y hy
    simp only [Function.comp_apply,J,← jm,j.left_inv hy,ContinuousLinearEquiv.symm_apply_apply]
  · filter_upwards [(pack _).continuous.continuousAt (j.open_target.mem_nhds hq)] with y hy
    have h : track F (J y) = y := by
      apply (pack _).injective
      rw [← jm]
      simp only [J,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,j.right_inv hy]
    have e := congrArg Prod.fst h.symm
    have h' : track (Prod.snd ∘ J) y = J y := Prod.ext (show y.1 = (J y).1 from e) rfl
    rw [h']
    exact congrArg Prod.snd h


variable {Y : Type v} [TopologicalSpace Y] {b : ModelKind}
  {e : ModelChart n b Y} {f : ℝ → Y → Y} {F : ℝ × Euclidean n → Euclidean n}
  {t : ℝ} {x : Y}

def coord (e : ModelChart n b Y) (z : ℝ × Y) := (z.1,(e z.2).val)
def Represents (e : ModelChart n b Y) (f : ℝ → Y → Y)
    (F : ℝ × Euclidean n → Euclidean n) (t : ℝ) (x : Y) : Prop :=
  x ∈ e.source ∧ Nice F (t,(e x).val) ∧
    ∀ᶠ z : ℝ × Y in 𝓝 (t,x), f z.1 z.2 ∈ e.source ∧
      F (coord e z) = (e (f z.1 z.2)).val

theorem coord_cont (hx : x ∈ e.source) : ContinuousAt (coord e) (t,x) :=
  continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
    ((e.continuousAt hx).comp continuousAt_snd))

theorem Represents.cont (h : Represents e f F t x) :
    ContinuousAt (fun z : ℝ × Y => f z.1 z.2) (t,x) := by
  have he := h.2.2.self_of_nhds
  have ct : Tendsto (fun z : ℝ × Y => e (f z.1 z.2)) (𝓝 (t,x)) (𝓝 (e (f t x))) := by
    apply tendsto_subtype_rng.mpr
    have hc := h.2.1.diff.continuousAt.tendsto.comp (coord_cont (t := t) h.1).tendsto
    change Tendsto (F ∘ coord e) (𝓝 (t,x)) (𝓝 (F (coord e (t,x)))) at hc
    rw [he.2] at hc
    exact hc.congr' (h.2.2.mono fun _ hz => hz.2)
  have hd := (e.symm.continuousAt (e.map_source he.1)).tendsto.comp ct
  rw [e.left_inv he.1] at hd
  exact hd.congr' (h.2.2.mono fun _ hz => e.left_inv hz.1)

theorem Represents.near (h : Represents e f F t x) :
    ∀ᶠ z : ℝ × Y in 𝓝 (t,x), Represents e f F z.1 z.2 := by
  filter_upwards [continuous_snd.continuousAt (e.open_source.mem_nhds h.1),
    (coord_cont (t := t) h.1).eventually h.2.1.near,
    eventually_eventually_nhds.mpr h.2.2] with z hz hn he
  exact ⟨hz,hn,he⟩

theorem Represents.smooth {R : Manifold n b Y} (h : Represents e f F t x)
    (he : e ∈ R.smoothStructure.val) :
    ManifoldSmoothAt R.smoothStructure.val R.smoothStructure.val (f t) x := by
  have ht : ContinuousAt (fun y : Y => (t,y)) x := continuousAt_const.prodMk continuousAt_id
  refine (manifoldContDiffAt_iff_oneChart _ _ _ R.smoothStructure.property.1
    R.smoothStructure.property.1 _ _).mpr ⟨h.cont.comp ht,e,he,e,he,h.1,
      h.2.2.self_of_nhds.1,?_⟩
  have hn : Nice (fun y => F (t,y)) (e x).val :=
    h.2.1.comp ((Nice.of_global contDiff_const).pair (Nice.of_global contDiff_id))
  obtain ⟨U,ho,hu,hf⟩ := hn
  exact ⟨U,ho,hu,_,hf,(ht.eventually h.2.2).mono fun _ hz => hz.2⟩


theorem Represents.inverse (h : Represents e f F t x)
    (bi : Function.Bijective (fderiv ℝ (fun y => F (t,y)) (e x).val))
    (sign : ∀ᶠ z in 𝓝 (t,(e x).val),
      F z ∈ ModelData.modelSet n b ↔ z.2 ∈ ModelData.modelSet n b) :
    ∃ (g : ℝ → Y → Y) (G : ℝ × Euclidean n → Euclidean n),
      Represents e g G t (f t x) ∧
      (∀ᶠ z : ℝ × Y in 𝓝 (t,x), g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ z : ℝ × Y in 𝓝 (t,f t x), f z.1 (g z.1 z.2) = z.2) ∧
      (∀ᶠ z in 𝓝 (t,(e (f t x)).val), F (track G z) = z.2) := by
  classical
  let p := (t,(e x).val)
  obtain ⟨G,hn,hl,hr⟩ := track_inverse h.2.1 bi
  have hf := h.2.2.self_of_nhds
  have eq : track F p = (t,(e (f t x)).val) := Prod.ext rfl hf.2
  have hg : G (track F p) = (e x).val := hl.self_of_nhds
  have eg : G (t,(e (f t x)).val) = (e x).val := eq ▸ hg
  let q : ℝ × Y → ModelSpace n b := fun z =>
    if hm : G (coord e z) ∈ ModelData.modelSet n b then ⟨_,hm⟩ else e x
  let g := fun a y => e.symm (q (a,y))
  have cg := (coord_cont (t := t) hf.1).tendsto
  have hn' : Nice G (t,(e (f t x)).val) := by rw [← eq]; exact hn
  have ct : Tendsto (G ∘ coord e) (𝓝 (t,f t x)) (𝓝 (e x).val) := by
    have cc := hn'.diff.continuousAt.tendsto.comp cg
    rw [eg] at cc
    exact cc
  have cr : ∀ᶠ z in 𝓝 (t,f t x), F (track G (coord e z)) = (coord e z).2 :=
    cg.eventually (show ∀ᶠ z in 𝓝 (t,(e (f t x)).val), F (track G z) = z.2 by rw [← eq]; exact hr)
  have cm : ∀ᶠ z in 𝓝 (t,f t x), (q z).val = G (coord e z) := by
    have ctr : Tendsto (fun z => track G (coord e z)) (𝓝 (t,f t x)) (𝓝 p) :=
      continuousAt_fst.tendsto.prodMk_nhds ct
    filter_upwards [cr,ctr.eventually sign] with z hz hs
    have hm : G (coord e z) ∈ ModelData.modelSet n b :=
      hs.mp (by rw [hz]; exact (e z.2).property)
    simp [q,hm]
  have cq : Tendsto q (𝓝 (t,f t x)) (𝓝 (e x)) :=
    tendsto_subtype_rng.mpr (ct.congr' (cm.mono fun _ h => h.symm))
  have rep : Represents e g G t (f t x) := by
    refine ⟨hf.1,hn',?_⟩
    filter_upwards [cm,cq (e.open_target.mem_nhds (e.map_source h.1))] with z hz ht
    exact ⟨e.map_target ht,hz.symm.trans (congrArg Subtype.val (e.right_inv ht).symm)⟩
  have g0 : g t (f t x) = x := by
    have eq' : q (t,f t x) = e x := Subtype.ext (cm.self_of_nhds.trans eg)
    simp only [g,eq',e.left_inv h.1]
  refine ⟨g,G,rep,?_,?_,by rw [← eq]; exact hr⟩
  · have cf : Tendsto (fun z : ℝ × Y => (z.1,f z.1 z.2)) (𝓝 (t,x)) (𝓝 (t,f t x)) :=
      continuousAt_fst.tendsto.prodMk_nhds h.cont
    filter_upwards [h.2.2,cf.eventually rep.2.2,(coord_cont (t := t) h.1).eventually hl,
      continuous_snd.continuousAt (e.open_source.mem_nhds h.1)] with z hz hu hv hw
    have eq' : track F (coord e z) = coord e (z.1,f z.1 z.2) := Prod.ext rfl hz.2
    rw [eq'] at hv
    exact e.injOn hu.1 hw (Subtype.ext (hu.2.symm.trans hv))
  · have cf : Tendsto (fun z : ℝ × Y => (z.1,g z.1 z.2)) (𝓝 (t,f t x)) (𝓝 (t,x)) := by
      have c := continuousAt_fst.tendsto.prodMk_nhds rep.cont.tendsto
      rw [g0] at c
      exact c
    filter_upwards [rep.2.2,cf.eventually h.2.2,cr,
      continuous_snd.continuousAt (e.open_source.mem_nhds hf.1)] with z hz hu hv hw
    have eq' : track G (coord e z) = coord e (z.1,g z.1 z.2) := Prod.ext rfl hz.2
    rw [eq'] at hv
    exact e.injOn hu.1 hw (Subtype.ext (hu.2.symm.trans hv))


theorem Represents.slice (h : Represents e f F t x) :
    ∀ᶠ y in 𝓝 x, f t y ∈ e.source ∧ F (t,(e y).val) = (e (f t y)).val :=
  (show ContinuousAt (fun y : Y => (t,y)) x from
    continuousAt_const.prodMk continuousAt_id).eventually h.2.2

lemma slice_event {A : Type*} [TopologicalSpace A] {x : A}
    {P : ℝ × A → Prop} (h : ∀ᶠ z in 𝓝 (t,x), P z) :
    ∀ᶠ y in 𝓝 x, P (t,y) :=
  (show ContinuousAt (fun y : A => (t,y)) x from
    continuousAt_const.prodMk continuousAt_id).eventually h

variable {M : Body.{v} n} {j : ModelChart n M.kind M.X}
  {H : ℝ → M.X → M.X} {y : M.X}

lemma make_patch (hj : j ∈ M.smooth.smoothStructure.val)
    (h : Represents j H F t y) (hid : ∀ᶠ x in 𝓝 (j y).val, F (t,x) = x)
    (hs : ∀ᶠ z in 𝓝 (t,(j y).val),
      F z ∈ ModelData.modelSet n M.kind ↔ z.2 ∈ ModelData.modelSet n M.kind) :
    InversePatch M H t y := by
  have eq : H t y = y :=
    j.injOn h.slice.self_of_nhds.1 h.1
      (Subtype.ext (h.slice.self_of_nhds.2.symm.trans hid.self_of_nhds))
  have bF : Function.Bijective (fderiv ℝ (fun x => F (t,x)) (j y).val) := by
    rw [show fderiv ℝ (fun x => F (t,x)) (j y).val = fderiv ℝ id (j y).val from
      Filter.EventuallyEq.fderiv_eq (show (fun x => F (t,x)) =ᶠ[𝓝 (j y).val] id from hid),
      fderiv_id]
    exact Function.bijective_id
  obtain ⟨g,G,r,l,m,_⟩ := h.inverse bF hs
  rw [eq] at r m
  exact ⟨h.cont,g,l.and (h.near.mono fun _ h' => h'.smooth hj),
    m.and (r.near.mono fun _ h' => h'.smooth hj)⟩

lemma cutoff_nice {χ : M.X → ℝ} (hj : j ∈ M.smooth.smoothStructure.val)
    (h : PartitionData.ScalarSmooth M.smooth.smoothStructure.val χ)
    (hy : y ∈ j.source) :
    ∃ C : Euclidean n → ℝ, Nice C (j y).val ∧ ∀ᶠ z in 𝓝 y, C (j z).val = χ z := by
  obtain ⟨U,ho,hu,C,hc,ec⟩ := (h y).2 j hj hy
  refine ⟨fun w => C w 0,⟨U,ho,hu,(contDiff_apply ℝ _ 0).comp_contDiffOn hc⟩,?_⟩
  exact ec.mono fun _ h => congrFun h 0


lemma regular_of_pair (hj : j ∈ M.smooth.smoothStructure.val)
    (h : Represents j H F t y)
    {g : ℝ → M.X → M.X} {G : ℝ × Euclidean n → Euclidean n}
    (hg : Represents j g G t (H t y)) (hl : ∀ᶠ x in 𝓝 y, g t (H t x) = x)
    (hr : ∀ᶠ x in 𝓝 (H t y), H t (g t x) = x)
    (hG : ∀ᶠ x in 𝓝 (j (H t y)).val, F (t,G (t,x)) = x)
    (hs : ∀ᶠ z in 𝓝 (t,(j y).val),
      F z ∈ ModelData.modelSet n M.kind ↔ z.2 ∈ ModelData.modelSet n M.kind) :
    RegularAt M H t y := by
  have ch : ContinuousAt (H t) y :=
    h.cont.comp (continuousAt_const.prodMk continuousAt_id)
  have cg : Tendsto (g t) (𝓝 (H t y)) (𝓝 y) := by
    have ht : ContinuousAt (g t) (H t y) :=
      hg.cont.comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [hl.self_of_nhds] using ht.tendsto
  refine ⟨le_antisymm ch ?_, ⟨_,hl,?_⟩,?_⟩
  · intro A hA
    filter_upwards [cg hA,hr] with x hx ex
    rw [← ex]; exact hx
  · intro x hx x' hx' e
    exact Eq.trans (Eq.symm hx) ((congrArg (g t) e).trans hx')
  intro χ hχ f he
  obtain ⟨C,nc,ec⟩ := cutoff_nice hj hχ hg.1
  let T := fun z : ℝ × Euclidean n => (t + C z.2 * (z.1-t), G (t,z.2))
  let p := (t,(j (H t y)).val)
  have g0 : G p = (j y).val := hg.slice.self_of_nhds.2.trans
    (congrArg (fun u => (j u).val) hl.self_of_nhds)
  have tp : T p = (t,(j y).val) := by
    have e : G (t,(j (H t y)).val) = (j y).val := g0
    simp [T,p,e]
  have nt : Nice T p := by
    have nt₁ : Nice (fun z : ℝ × Euclidean n => t + C z.2 * (z.1-t)) p := by
      obtain ⟨U,uo,up,hC⟩ := Nice.comp (x := p) (f := Prod.snd) nc (Nice.of_global (x := p) contDiff_snd)
      exact ⟨U,uo,up,contDiffOn_const.add
        (hC.mul (contDiffOn_fst.sub contDiffOn_const))⟩
    exact nt₁.pair (Nice.comp (x := p) (f := fun z : ℝ × Euclidean n => (t,z.2)) hg.2.1 ((Nice.of_global contDiff_const).pair (Nice.of_global contDiff_snd)))
  have ns : ∀ᶠ z in 𝓝 p, F (T z) ∈ ModelData.modelSet n M.kind ↔
      z.2 ∈ ModelData.modelSet n M.kind := by
    have hT := nt.diff.continuousAt.tendsto
    rw [tp] at hT
    have cg' : ContinuousAt G p := hg.2.1.diff.continuousAt
    have c : Tendsto (fun z : ℝ × Euclidean n => (t,G (t,z.2))) (𝓝 p) (𝓝 (t,(j y).val)) := by
      rw [← g0]
      exact continuousAt_const.tendsto.prodMk_nhds
        (cg'.tendsto.comp (continuousAt_const.prodMk continuousAt_snd).tendsto)
    filter_upwards [hT.eventually hs,c.eventually hs,continuous_snd.continuousAt.eventually hG]
      with z h₁ h₂ h₃
    rw [h₁,← h₃]
    exact h₂.symm
  apply make_patch (F := F ∘ T) hj _ _ ns
  swap
  · filter_upwards [hG] with w hw
    simp [T,hw]
  · have hn : Nice F (T p) := by rw [tp]; exact h.2.1
    refine ⟨hg.1,hn.comp nt,?_⟩
    have cs : Tendsto (fun z : ℝ × M.X => g t z.2) (𝓝 (t,H t y)) (𝓝 y) :=
      cg.comp continuousAt_snd
    have ct : Tendsto (fun z : ℝ × M.X => (t + C (j z.2).val * (z.1-t),g t z.2))
        (𝓝 (t,H t y)) (𝓝 (t,y)) := by
      have hT := nt.diff.continuousAt.tendsto.comp (coord_cont (t := t) hg.1).tendsto
      rw [tp] at hT
      exact (continuousAt_fst.tendsto.comp hT).prodMk_nhds cs
    filter_upwards [cs.eventually he,ct.eventually h.2.2,
      continuous_snd.continuousAt.eventually (hr.and (ec.and hg.slice))] with z hz hu hv
    obtain ⟨er,ec',_,eg⟩ := hv
    have e := hz z.1
    rw [er,← ec'] at e
    simp only [Function.comp_apply,coord,T,eg,e]
    exact hu


theorem regular_near (hj : j ∈ M.smooth.smoothStructure.val)
    (h : Represents j H F t y)
    (bi : Function.Bijective (fderiv ℝ (fun x => F (t,x)) (j y).val))
    (hs : ∀ᶠ z in 𝓝 (t,(j y).val),
      F z ∈ ModelData.modelSet n M.kind ↔ z.2 ∈ ModelData.modelSet n M.kind) :
    ∀ᶠ w in 𝓝 y, RegularAt M H t w := by
  obtain ⟨g,G,hg,hl,hr,hG⟩ := h.inverse bi hs
  have ct : ContinuousAt (H t) y :=
    h.cont.comp (continuousAt_const.prodMk continuousAt_id)
  have cj := continuous_subtype_val.continuousAt.comp (j.continuousAt h.1)
  have ck := continuous_subtype_val.continuousAt.comp (j.continuousAt hg.1)
  have h' : ∀ᶠ w in 𝓝 y, Represents j H F t w := slice_event h.near
  have g' : ∀ᶠ w in 𝓝 (H t y), Represents j g G t w := slice_event hg.near
  have l' : ∀ᶠ w in 𝓝 y, g t (H t w) = w := slice_event hl
  have r' : ∀ᶠ w in 𝓝 (H t y), H t (g t w) = w := slice_event hr
  have G' : ∀ᶠ w in 𝓝 (j (H t y)).val, F (t,G (t,w)) = w := slice_event hG
  have s' : ∀ᶠ w in 𝓝 (j y).val, ∀ᶠ z in 𝓝 (t,w),
      F z ∈ ModelData.modelSet n M.kind ↔ z.2 ∈ ModelData.modelSet n M.kind :=
    slice_event (eventually_eventually_nhds.mpr hs)
  filter_upwards [h',ct.eventually g',eventually_eventually_nhds.mpr l',
    ct.eventually (eventually_eventually_nhds.mpr r'),
    (ck.comp ct).eventually (eventually_eventually_nhds.mpr G'),
    cj.eventually s'] with w hw gw lw rw Gw sw
  exact regular_of_pair hj hw gw lw rw Gw sw

theorem regular_reparam {Q : Type u} [TopologicalSpace Q] {p : Q} {m : Q → M.X}
    {J : ℝ → Q → M.X} (hm : map m (𝓝 p) = 𝓝 (m p))
    (hi : ∃ A ∈ 𝓝 p, InjOn m A) (he : ∀ᶠ q in 𝓝 p, ∀ s, H s (m q) = J s q)
    (h : RegularAt M H t (m p)) : RegularAt M J t p := by
  obtain ⟨A,ha,ia⟩ := hi
  obtain ⟨B,hb,ib⟩ := h.2.1
  have ct : ContinuousAt m p := hm.le
  have eq := he.self_of_nhds t
  refine ⟨?_,?_,?_⟩
  · rw [← eq,← h.1,← hm,map_map]
    exact map_congr (he.mono fun _ e => (e t).symm)
  · refine ⟨_,inter_mem (inter_mem ha (ct hb)) he,?_⟩
    rintro x ⟨⟨hx,bx⟩,ex⟩ y ⟨⟨hy,by'⟩,ey⟩ e
    exact ia hx hy (ib bx by' ((ex t).trans (e.trans (ey t).symm)))
  · intro χ hχ f hf
    rw [← eq]
    apply h.2.2 χ hχ f
    rw [← hm]
    apply eventually_map.mpr
    filter_upwards [he,hf] with q hq hq'
    intro s
    simp only [hq,hq']


theorem represents_of_plots (hj : j ∈ M.smooth.smoothStructure.val)
    (hy : y ∈ j.source) (hm : H t y ∈ j.source)
    (hp : ∀ (D : Set (Euclidean (n+1))) (q : D) (u : D → ℝ) (v : D → M.X),
      u q = t → v q = y → ambient id D u q → charts M.smooth D v q →
      charts M.smooth D (fun z => H (u z) (v z)) q) :
    ∃ F, Represents j H F t y := by
  let D := {w : Euclidean (n+1) | ((pack n).symm w).2 ∈ ModelData.modelSet n M.kind}
  let p : D := ⟨pack n (t,(j y).val),by
    simp only [D,mem_ofPred_eq,ContinuousLinearEquiv.symm_apply_apply]
    exact (j y).property⟩
  let u := fun z : D => ((pack n).symm z.val).1
  let w := fun z : D => (⟨((pack n).symm z.val).2,z.property⟩ : ModelSpace n M.kind)
  have up : u p = t := by simp [u,p]
  have wp : w p = j y := Subtype.ext (by simp [w,p])
  have hu : ambient id D u p :=
    ⟨univ,isOpen_univ,mem_univ _,_,((pack n).symm.contDiff.fst).contDiffOn,.rfl⟩
  have hw : ambient Subtype.val D w p :=
    ⟨univ,isOpen_univ,mem_univ _,_,((pack n).symm.contDiff.snd).contDiffOn,.rfl⟩
  have v := chart_symm_plot (R := M.smooth) hj hw (by rw [wp]; exact j.map_source hy)
  have vp : (j.symm ∘ w) p = y := by rw [Function.comp_apply,wp,j.left_inv hy]
  have hp' := hp D p u _ up vp hu v
  have h0 : H (u p) ((j.symm ∘ w) p) ∈ j.source := by rwa [up,vp]
  obtain ⟨U,uo,hu,F,hF,ef⟩ := hp'.2 j hj h0
  have hn : Nice F (pack n (t,(j y).val)) := ⟨_,uo,hu,hF⟩
  refine ⟨F ∘ pack n,hy,Nice.comp (f := pack n) hn (Nice.of_global (pack n).contDiff),?_⟩
  let r := fun z : ℝ × M.X => (⟨pack n (coord j z),by
    simp only [D,mem_ofPred_eq,ContinuousLinearEquiv.symm_apply_apply]
    exact (j z.2).property⟩ : D)
  have cr : Tendsto r (𝓝 (t,y)) (𝓝 p) :=
    tendsto_subtype_rng.mpr ((pack n).continuous.continuousAt.tendsto.comp
      (coord_cont (t := t) hy).tendsto)
  filter_upwards [cr.eventually ef,cr (hp'.1 (j.open_source.mem_nhds h0)),
    continuous_snd.continuousAt (j.open_source.mem_nhds hy)] with z hz hz' hy'
  have ew : w (r z) = j z.2 := Subtype.ext (by simp [w,r,coord])
  have eu : u (r z) = z.1 := by simp [u,r,coord]
  change H (u (r z)) ((j.symm ∘ w) (r z)) ∈ j.source at hz'
  change F (pack n (coord j z)) = (j (H (u (r z)) ((j.symm ∘ w) (r z)))).val at hz
  simp only [eu,Function.comp_apply,ew,j.left_inv hy'] at hz hz'
  exact ⟨hz',hz⟩


theorem represents_model (h : Represents j H F t y) {A : Set M.X} (ha : A ∈ 𝓝 y)
    (fix : ∀ s w, w ∈ A → w ∈ boundary M.smooth → H s w = w)
    (face : ∀ w ∈ j.source, (j w).val ∈ ModelData.halfSpaceFace n → w ∈ boundary M.smooth) :
    ∀ᶠ z in 𝓝 (t,(j y).val), z.2 ∈ ModelData.modelSet n M.kind →
      F z ∈ ModelData.modelSet n M.kind ∧
      (z.2 ∈ ModelData.halfSpaceFace n → F z = z.2) := by
  let D := {z : ℝ × Euclidean n | z.2 ∈ ModelData.modelSet n M.kind}
  let p : D := ⟨(t,(j y).val),(j y).property⟩
  let w := fun z : D => (⟨z.val.2,z.property⟩ : ModelSpace n M.kind)
  have cw : Tendsto w (𝓝 p) (𝓝 (j y)) :=
    tendsto_subtype_rng.mpr (continuous_snd.comp continuous_subtype_val).continuousAt
  have cs : Tendsto (j.symm ∘ w) (𝓝 p) (𝓝 y) := by
    have c := (j.symm.continuousAt (j.map_source h.1)).tendsto.comp cw
    rwa [j.left_inv h.1] at c
  have ct : Tendsto (fun z : D => (z.val.1,j.symm (w z))) (𝓝 p) (𝓝 (t,y)) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.prodMk_nhds cs
  apply (eventually_nhdsWithin_iff (s := D)).mp
  rw [nhdsWithin_eq_map_subtype_coe p.property]
  apply eventually_map.mpr
  filter_upwards [ct.eventually h.2.2,cs ha,cw (j.open_target.mem_nhds (j.map_source h.1))]
    with z hz hA ht
  have he : coord j (z.val.1,j.symm (w z)) = z.val :=
    Prod.ext rfl (congrArg Subtype.val (j.right_inv ht))
  have eq : F z.val = (j (H z.val.1 (j.symm (w z)))).val := (congrArg F he.symm).trans hz.2
  rw [eq]
  refine ⟨Subtype.property _,fun hf => ?_⟩
  have hb := face _ (j.map_target ht) (by rw [j.right_inv ht]; exact hf)
  rw [fix _ (j.symm (w z)) hA hb,j.right_inv ht]


end Track
section Conclusion
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {b : ModelKind}
  {S : Manifold n b X} {M : Body.{v} (n+1)} {i : X → M.X}
  (c d : Collar S M i)

theorem deformation_regular (x : X) (t : ℝ) :
    ∀ᶠ y in 𝓝 (i x), RegularAt M (deformation c d x) t y := by
  have mc : i x ∈ range c.j := ⟨_,c.base x⟩
  have mb : i x ∈ boundary M.smooth := by
    rw [← c.base x]
    exact (c.inward _).mpr rfl
  obtain ⟨j,hj,hx,hz⟩ := mb
  have hk : M.kind = ModelKind.halfSpace := by
    cases e : M.kind
    · rfl
    · have hh : ∀ k, ∀ z ∈ BoundaryData.modelFace (n+1) k, k = ModelKind.halfSpace := by
        intro k z h
        cases k
        · rfl
        · exact False.elim h
      exact e.symm.trans (hh _ _ hz)
  have face (w) (hw : w ∈ j.source) (h : (j w).val (Fin.last n) = 0) :
      w ∈ boundary M.smooth := by
    refine ⟨j,hj,hw,?_⟩
    have e : BoundaryData.modelFace (n+1) M.kind = ModelData.halfSpaceFace (n+1) := by
      rw [hk]; rfl
    rw [e]; exact h
  have hz' : (j (i x)).val (Fin.last n) = 0 := by
    have e : BoundaryData.modelFace (n+1) M.kind = ModelData.halfSpaceFace (n+1) := by
      rw [hk]; rfl
    rw [e] at hz; exact hz
  have hbd : i x ∈ boundary M.smooth := face _ hx hz'
  obtain ⟨F,h⟩ := represents_of_plots (H := deformation c d x) (M := M) (t := t) hj hx
    (by rw [deformation_fixed c d x t mc hbd]; exact hx)
    (fun _ _ _ _ _ ev ht hv => deformation_plot c d x hv (ev.symm ▸ mc) (ev.symm ▸ hbd) ht)
  have ns : Nice (fun y => F (t,y)) (j (i x)).val :=
    h.2.1.comp ((Nice.of_global contDiff_const).pair (Nice.of_global contDiff_id))
  have bi := deformation_derivative c d x t j hj hx hz' face ns.diff
    (h.slice.mono fun _ h' => h'.2)
  have hm := represents_model h (c.product.1.isOpen_range.mem_nhds mc)
    (fun s w hw hb => deformation_fixed c d x s hw hb) face
  have eq : ModelData.modelSet (n+1) M.kind = ModelData.halfSpaceSet (n+1) := by
    rw [hk]; rfl
  simp only [eq] at hm
  apply regular_near hj h bi
  simp only [eq]
  exact track_sign h.2.1 bi hz'
    (hm.mono fun z he h0 => by rw [(he (le_of_eq h0.symm)).2 h0]; exact h0)
    (hm.mono fun z he h0 => (he h0).1)

theorem path_regular (x : X) (t : ℝ) :
    ∀ᶠ p in 𝓝 (x,foot), RegularAt M (path c d) t p := by
  let sub : Ico (0:ℝ) c.width ⊆ Height := fun _ h => h.1
  have op : IsOpenEmbedding (inclusion sub) := by
    apply IsOpenEmbedding.inclusion
    have eq : ((Subtype.val : Height → ℝ) ⁻¹' Ico (0:ℝ) c.width) =
        (Subtype.val : Height → ℝ) ⁻¹' Iio c.width := by
      ext r
      exact ⟨fun h => h.2,fun h => ⟨r.property,h⟩⟩
    rw [eq]
    exact isOpen_Iio.preimage continuous_subtype_val
  let inc := Prod.map (id : X → X) (inclusion sub)
  have oi : IsOpenEmbedding inc := IsOpenEmbedding.id.prodMap op
  let m := fun p : X × Height => atHeight c p.1 p.2.val
  have eq : m ∘ inc = c.j := by
    funext p
    exact dite_eq_left p.2.property
  have mi (p) : m (inc p) = c.j p := congrFun eq p
  let p₀ : X × Ico (0:ℝ) c.width := (x,⟨0,le_rfl,c.pos⟩)
  change ∀ᶠ p in 𝓝 (inc p₀), RegularAt M (path c d) t p
  rw [← oi.map_nhds_eq]
  apply eventually_map.mpr
  have ct : Tendsto c.j (𝓝 p₀) (𝓝 (i x)) := by
    rw [← c.base x]
    exact c.product.1.continuous.continuousAt
  filter_upwards [ct.eventually (deformation_regular c d x t)] with p hp
  apply regular_reparam (H := deformation c d x) (m := m)
  · rw [← oi.map_nhds_eq,map_map,eq,mi]
    exact c.product.1.map_nhds_eq _
  · refine ⟨range inc,oi.isOpen_range.mem_nhds (mem_range_self _),?_⟩
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ h
    rw [mi,mi] at h
    exact congrArg inc (c.product.1.injective h)
  · rw [← oi.map_nhds_eq]
    apply eventually_map.mpr
    apply Eventually.of_forall
    intro q s
    rw [mi]
    exact congrArg (path c d s ∘ inc) (readCollar_left c x q)
  · rw [mi]; exact hp

end Conclusion

/-- Comparison of inward collars, relative to the compact face and the
complement of the prescribed neighborhood. -/
theorem compareCollars : compareType.{u,v} := by
  intro n X inst b S M i c d K hk U hu hi
  exact compare_of_regular c d K hk U hu hi (fun a x _ => path_regular c d x a)

end JointTopology.CollarComparison
