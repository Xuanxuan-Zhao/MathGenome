import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.LoopHomologyWhitehead
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomologyComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open CategoryTheory P202Specs.Topology
open scoped Topology unitInterval

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.LoopHomologyWhitehead

open TopologyModelSpec

section DeckAction

open ContinuousMap

/-- Lifting the loop of left translations from a connected cover makes
each deck map homotopic to the identity. -/
theorem deckMap_homotopic_id {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [HSpace X] [PathConnectedSpace E] (p : C(E, X)) (hp : IsCoveringMap p)
    (e : E) (he : p e = (HSpace.e : X)) (d : C(E, E)) (hd : p.comp d = p) :
    d.Homotopic (ContinuousMap.id E) := by
  let x : X := HSpace.e
  let l : C(X, X) := HSpace.hmul.comp ((ContinuousMap.const X x).prodMk (ContinuousMap.id X))
  let r : C(X, X) := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X x))
  let L : l.HomotopyRel (ContinuousMap.id X) {x} := HSpace.eHmul
  let R : r.HomotopyRel (ContinuousMap.id X) {x} := HSpace.hmulE
  let a : Path e (d e) := PathConnectedSpace.somePath e (d e)
  have hde : p (d e) = x := (DFunLike.congr_fun hd e).trans he
  let γ : Path x x := (a.map p.continuous).cast he.symm hde.symm
  let P := L.toHomotopy.compContinuousMap p
  have hPzero (z : E) : P.symm (0, z) = p z := P.symm.apply_zero z
  let K₀ := hp.liftHomotopy P.symm.toContinuousMap (ContinuousMap.id E) hPzero
  let k₀ : C(E, E) := K₀.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E))
  have h₀ (z : E) : p (k₀ z) = l (p z) :=
    (congrFun (hp.liftHomotopy_lifts P.symm.toContinuousMap (ContinuousMap.id E) hPzero) (1, z)).trans (P.symm.apply_one z)
  have hFixed (t : I) : p (K₀ (t, e)) = x := by
    refine (congrFun (hp.liftHomotopy_lifts P.symm.toContinuousMap (ContinuousMap.id E) hPzero) (t, e)).trans ?_
    change L.symm (t, p e) = x
    rw [he]
    exact L.symm.eq_fst t (Set.mem_singleton x)
  have h₀e : k₀ e = e := by
    refine (hp.const_of_comp (K₀.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t ↦ (hFixed s).trans (hFixed t).symm) 1 0).trans ?_
    exact hp.liftHomotopy_zero P.symm.toContinuousMap (ContinuousMap.id E) hPzero e
  let G : C(I × E, X) := HSpace.hmul.comp
    ((γ.toContinuousMap.comp ContinuousMap.fst).prodMk (p.comp ContinuousMap.snd))
  have hG₀ (z : E) : G (0, z) = p (k₀ z) := by
    change HSpace.hmul (γ 0, p z) = _
    rw [γ.source]
    exact (h₀ z).symm
  let K := hp.liftHomotopy G k₀ hG₀
  let k : C(E, E) := K.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E))
  have hk (z : E) : p (k z) = l (p z) := by
    refine (congrFun (hp.liftHomotopy_lifts G k₀ hG₀) (1, z)).trans ?_
    change HSpace.hmul (γ 1, p z) = _
    rw [γ.target]
    rfl
  have hR : (r.comp γ.toContinuousMap).HomotopicRel γ.toContinuousMap {0,1} := by
    refine ⟨{ toHomotopy := (R.toHomotopy.compContinuousMap γ.toContinuousMap).cast rfl (id_comp _)
              prop' := ?_ }⟩
    intro s t ht
    change R (s, γ t) = r (γ t)
    apply R.eq_fst
    change γ t = x
    rcases ht with h | h
    · have ht₀ : t = 0 := h
      rw [ht₀, γ.source]
    · have ht₁ : t = 1 := h
      rw [ht₁, γ.target]
  let trace : C(I, E) := K.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I e))
  have htrace : p ∘ trace = r.comp γ.toContinuousMap := by
    funext t
    refine (congrFun (hp.liftHomotopy_lifts G k₀ hG₀) (t, e)).trans ?_
    change HSpace.hmul (γ t, p e) = HSpace.hmul (γ t, x)
    rw [he]
  have htrace₀ : trace 0 = e := (hp.liftHomotopy_zero G k₀ hG₀ e).trans h₀e
  have heγ : γ.toContinuousMap 0 = p e := γ.source.trans he.symm
  have her : (r.comp γ.toContinuousMap) 0 = p e := by
    change HSpace.hmul (γ 0, x) = p e
    rw [γ.source, he]
    exact HSpace.hmul_e_e
  have ht := (hp.eq_liftPath_iff' (Γ := trace) her).mpr ⟨htrace, htrace₀⟩
  have ha := (hp.eq_liftPath_iff' (Γ := a.toContinuousMap) heγ).mpr
    ⟨funext fun _ ↦ rfl, a.source⟩
  have hke : k e = d e :=
    (DFunLike.congr_fun ht 1).trans
      ((hp.liftPath_apply_one_eq_of_homotopicRel hR e her heγ).trans
        ((DFunLike.congr_fun ha 1).symm.trans a.target))
  have hP₀ (z : E) : P (0, z) = p (k z) := (P.apply_zero z).trans (hk z).symm
  let K₁ := hp.liftHomotopy P.toContinuousMap k hP₀
  let k₁ : C(E, E) := K₁.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E))
  have hk₁ (z : E) : p (k₁ z) = p z :=
    (congrFun (hp.liftHomotopy_lifts P.toContinuousMap k hP₀) (1, z)).trans (P.apply_one z)
  have hRFixed (t : I) : p (K₁ (t, e)) = x := by
    refine (congrFun (hp.liftHomotopy_lifts P.toContinuousMap k hP₀) (t, e)).trans ?_
    change L (t, p e) = x
    rw [he]
    exact L.eq_snd t (Set.mem_singleton x)
  have hk₁e : k₁ e = d e := by
    refine (hp.const_of_comp (K₁.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t ↦ (hRFixed s).trans (hRFixed t).symm) 1 0).trans ?_
    exact (hp.liftHomotopy_zero P.toContinuousMap k hP₀ e).trans hke
  have hkd : k₁ = d := DFunLike.ext'_iff.mpr
    (hp.eq_of_comp_eq k₁.continuous d.continuous
      (funext fun z ↦ (hk₁ z).trans (DFunLike.congr_fun hd z).symm) e hk₁e)
  have H0 : (ContinuousMap.id E).Homotopic k₀ := ⟨⟨K₀, hp.liftHomotopy_zero P.symm.toContinuousMap (ContinuousMap.id E) hPzero, fun _ ↦ rfl⟩⟩
  have H : k₀.Homotopic k := ⟨⟨K, hp.liftHomotopy_zero G k₀ hG₀, fun _ ↦ rfl⟩⟩
  have H1 : k.Homotopic k₁ := ⟨⟨K₁, hp.liftHomotopy_zero P.toContinuousMap k hP₀, fun _ ↦ rfl⟩⟩
  rw [hkd] at H1
  exact (H0.trans (H.trans H1)).symm

open P202.Cellular CoverSpec CoverHomologyComparisonSpec

/-- The connected CW H-space has trivial deck action on the universal
cover based at its unit. -/
theorem hspace_trivialUniversalDeckAction (X : TopCat.{u}) [CWStructure X]
    [ConnectedSpace X] [HSpace X] :
    TrivialUniversalDeckAction (X := X) (HSpace.e : X) := by
  intro d n
  let x : X := HSpace.e
  let E := TopCat.of (UniversalCover x)
  obtain ⟨hc, hs⟩ := Topology.universalCovering X x
  let : SimplyConnectedSpace E := hs
  have hp : IsCoveringMap (universalEndpoint x) :=
    ((P202.Topology.coveringBridge E X (universalEndpoint x)).mp hc).1
  let p : C(E, X) := ⟨universalEndpoint x, hp.continuous⟩
  let f : C(E, E) := ⟨d.val, d.val.continuous⟩
  have hpf : p.comp f = p := DFunLike.ext _ _ (congrFun d.property)
  have H : TopCat.Homotopy (TopCat.ofHom f) (𝟙 E) :=
    (deckMap_homotopic_id p hp (universalPoint x) rfl f hpf).some
  exact (P202.PrismHomotopy.homology ℤ ℤ H n).1.trans ((integralHomology n).map_id E)

end DeckAction

section FundamentalGroup

open ContinuousMap P202Specs.Topology.BasicFundamentalGroups
open P202.Topology (induced_comp induced_id inducedFormula fundamentalGroupProdEquiv)

private theorem fundamentalGroup_const {X : Type u} [TopologicalSpace X] (x : X) (a : Pi1 X x) :
    (⟨ContinuousMap.const X x, rfl⟩ : PointedMap X X x x).induced a = 1 := by
  obtain ⟨p, rfl⟩ := P202.Topology.loopClass_surjective a
  rw [inducedFormula]
  have h : ((p.map (continuous_const (y := x))).cast rfl rfl) = Path.refl x := by
    ext t
    rfl
  change loopClass ((p.map (continuous_const (y := x))).cast rfl rfl) = 1
  rw [h]
  rfl

/-- The fundamental group of an H-space at its unit is abelian. -/
theorem hspace_fundamentalGroup_commute (X : Type u) [TopologicalSpace X] [HSpace X]
    (a b : Pi1 X (HSpace.e : X)) : a * b = b * a := by
  let x : X := HSpace.e
  let l : PointedMap X (X × X) x (x, x) :=
    ⟨(ContinuousMap.const X x).prodMk (ContinuousMap.id X), rfl⟩
  let r : PointedMap X (X × X) x (x, x) :=
    ⟨(ContinuousMap.id X).prodMk (ContinuousMap.const X x), rfl⟩
  let m : PointedMap (X × X) X (x, x) x := ⟨HSpace.hmul, HSpace.hmul_e_e⟩
  let e := fundamentalGroupProdEquiv X X x x
  have hL : e (l.induced b) = (1, b) := by
    apply Prod.ext
    · change (first X X x x).induced (l.induced b) = _
      rw [← MonoidHom.comp_apply, ← induced_comp]
      exact fundamentalGroup_const x b
    · change (second X X x x).induced (l.induced b) = _
      rw [← MonoidHom.comp_apply, ← induced_comp]
      exact DFunLike.congr_fun (induced_id x) b
  have hR : e (r.induced a) = (a, 1) := by
    apply Prod.ext
    · change (first X X x x).induced (r.induced a) = _
      rw [← MonoidHom.comp_apply, ← induced_comp]
      exact DFunLike.congr_fun (induced_id x) a
    · change (second X X x x).induced (r.induced a) = _
      rw [← MonoidHom.comp_apply, ← induced_comp]
      exact fundamentalGroup_const x a
  have hl : m.induced (l.induced b) = b := by
    rw [← MonoidHom.comp_apply, ← induced_comp,
      P202.Topology.basedHomotopy X X x x (m.comp l) (PointedMap.id x) ⟨HSpace.eHmul⟩]
    exact DFunLike.congr_fun (induced_id x) b
  have hr : m.induced (r.induced a) = a := by
    rw [← MonoidHom.comp_apply, ← induced_comp,
      P202.Topology.basedHomotopy X X x x (m.comp r) (PointedMap.id x) ⟨HSpace.hmulE⟩]
    exact DFunLike.congr_fun (induced_id x) a
  have hc : r.induced a * l.induced b = l.induced b * r.induced a := by
    apply e.injective
    rw [map_mul, map_mul, hR, hL]
    exact Prod.ext ((mul_one a).trans (one_mul a).symm) ((one_mul b).trans (mul_one b).symm)
  have h := congrArg m.induced hc
  simpa only [map_mul, hl, hr] using h

end FundamentalGroup

section Components

open Set ContinuousMap P202.Cellular

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

private theorem cell_mem_component [CWStructure A] (a : A) (n : ℕ) (c : Cell A n)
    (z w : Disk n) (hz : characteristic A n c z ∈ pathComponent a) :
    characteristic A n c w ∈ pathComponent a := by
  let : PathConnectedSpace (Disk n) :=
    isPathConnected_iff_pathConnectedSpace.mp (Metric.isPathConnected_closedBall (by norm_num))
  exact hz.trans ((PathConnectedSpace.joined z w).map (characteristic A n c).continuous)

private theorem component_isClopen [CWStructure A] (a : A) : IsClopen (pathComponent a) := by
  have h (n : ℕ) (c : Cell A n) :
      characteristic A n c ⁻¹' pathComponent a = ∅ ∨
        characteristic A n c ⁻¹' pathComponent a = univ := by
    by_cases hs : (characteristic A n c ⁻¹' pathComponent a).Nonempty
    · obtain ⟨z, hz⟩ := hs
      exact Or.inr (eq_univ_of_forall fun w ↦ cell_mem_component a n c z w hz)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hs)
  refine ⟨(CWStructure.weak_topology _).mpr ?_, isClosed_compl_iff.mp
    ((CWStructure.weak_topology _).mpr ?_)⟩
  · intro n c
    rcases h n c with hc | hc
    · rw [hc]; exact isClosed_empty
    · rw [hc]; exact isClosed_univ
  · intro n c
    rw [preimage_compl]
    rcases h n c with hc | hc
    · rw [hc, compl_empty]; exact isClosed_univ
    · rw [hc, compl_univ]; exact isClosed_empty

/-- Retain the cells whose characteristic disks lie in the component. -/
@[instance_reducible] private def componentCells [CWStructure A] (a : A) : CellStructure (pathComponent a) where
  Cell n := {c : Cell A n // ∀ z : Disk n, characteristic A n c z ∈ pathComponent a}
  characteristic n c :=
    ⟨fun z ↦ ⟨characteristic A n c.val z, c.property z⟩,
      (characteristic A n c.val).continuous.subtype_mk _⟩

@[instance_reducible] private def componentCW [CWStructure A] (a : A) : CWStructure (pathComponent a) := by
  classical
  letI := componentCells a
  let forget : (Σ k, Cell (pathComponent a) k) → (Σ k, Cell A k) :=
    fun d ↦ ⟨d.1, d.2.val⟩
  have hfgt : Function.Injective forget := by
    rintro ⟨i, d⟩ ⟨j, e⟩ h
    obtain rfl := congrArg Sigma.fst h
    exact congrArg (Sigma.mk i) (Subtype.ext (Sigma.mk.inj h).2.eq)
  have forget_mem (n : ℕ) (c : Cell (pathComponent a) n) {z : pathComponent a}
      (h : z ∈ openCell (pathComponent a) n c) : z.val ∈ openCell A n c.val := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, congrArg Subtype.val hw⟩
  have lift_mem (n : ℕ) (c : Cell A n) {z : pathComponent a}
      (hz : z.val ∈ openCell A n c) :
      ∃ d : Cell (pathComponent a) n, d.val = c ∧ z ∈ openCell (pathComponent a) n d := by
    obtain ⟨w, hw⟩ := hz
    let d : Cell (pathComponent a) n :=
      ⟨c, fun t ↦ cell_mem_component a n c (interiorInclusion n w) t (show interiorMap A n c w ∈ pathComponent a by rw [hw]; exact z.property)⟩
    exact ⟨d, rfl, w, Subtype.ext hw⟩
  apply P202.Topology.cwStructureOfWeak
  · intro n c
    exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp (CWStructure.interior_embedding n c.val)
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hd := (CWStructure.disjoint_interiors (X := A)) (mem_univ _) (mem_univ _)
      (fun h ↦ hij (hfgt h))
    exact Set.disjoint_left.mp hd (forget_mem _ _ hi) (forget_mem _ _ hj)
  · apply eq_univ_of_forall
    intro z
    obtain ⟨n, c, hc⟩ : ∃ n, ∃ c : Cell A n, z.val ∈ openCell A n c := by
      have h : z.val ∈ ⋃ (n : ℕ) (c : Cell A n), openCell A n c := by rw [CWStructure.cover]; trivial
      simpa only [mem_iUnion] using h
    obtain ⟨d, _, hd⟩ := lift_mem n c hc
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨d, hd⟩⟩
  · intro n c w _
    have h := CWStructure.boundary_lands n c.val (mem_univ w)
    obtain ⟨m, hm, d, hd⟩ : ∃ m, m < n ∧ ∃ d : Cell A m, boundaryMap A n c.val w ∈
        openCell A m d := by simpa only [skeletonLT, mem_iUnion, exists_prop] using h
    obtain ⟨e, _, he⟩ := lift_mem m d (z := boundaryMap (pathComponent a) n c w) hd
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨e, he⟩⟩⟩
  · intro n c
    obtain ⟨F, hF⟩ := CWStructure.closure_finite n c.val
    refine ⟨F.preimage forget (fun _ _ _ _ h ↦ hfgt h), ?_⟩
    intro z hz
    have hza : z.val ∈ closedCell A n c.val :=
      ⟨hz.choose, congrArg Subtype.val hz.choose_spec⟩
    obtain ⟨d, hdF, hd⟩ : ∃ d ∈ F, z.val ∈ openCell A d.1 d.2 := by
      simpa only [mem_iUnion, exists_prop] using hF hza
    obtain ⟨e, he, hz'⟩ := lift_mem d.1 d.2 hd
    refine mem_iUnion.mpr ⟨⟨d.1, e⟩, mem_iUnion.mpr ⟨?_, hz'⟩⟩
    exact Finset.mem_preimage.mpr (show forget ⟨d.1, e⟩ ∈ F by change ⟨d.1, e.val⟩ ∈ F; rwa [he])
  · intro S
    refine ⟨fun h n c ↦ h.preimage (characteristic _ n c).continuous, ?_⟩
    intro hs
    have hS : IsClosed ((Subtype.val : pathComponent a → A) '' S) := by
      apply (CWStructure.weak_topology _).mpr
      intro n c
      by_cases hc : ∀ z : Disk n, characteristic A n c z ∈ pathComponent a
      · let d : Cell (pathComponent a) n := ⟨c, hc⟩
        have he : characteristic A n c ⁻¹' ((Subtype.val : pathComponent a → A) '' S) =
            characteristic (pathComponent a) n d ⁻¹' S := by
          ext z
          exact ⟨fun ⟨w, hw, he⟩ ↦ by
            change characteristic _ n d z ∈ S
            rwa [← (Subtype.ext he : w = characteristic _ n d z)],
            fun h ↦ ⟨characteristic _ n d z, h, rfl⟩⟩
        rw [he]
        exact hs n d
      · have he : characteristic A n c ⁻¹' ((Subtype.val : pathComponent a → A) '' S) = ∅ := by
          apply not_nonempty_iff_eq_empty.mp
          rintro ⟨z, w, _, hw⟩
          exact hc (fun t ↦ cell_mem_component a n c z t (hw ▸ w.property))
        rw [he]
        exact isClosed_empty
    have hpre := hS.preimage (continuous_subtype_val : Continuous (Subtype.val : pathComponent a → A))
    rwa [preimage_image_eq _ Subtype.val_injective] at hpre

private abbrev componentPoint (a : A) : pathComponent a := ⟨a, Joined.refl a⟩

private def restrictToComponent {a : A} {b : B} (f : BasedMap a b) :
    BasedMap (componentPoint a) (componentPoint b) := by
  let g : C(A, B) := f.map
  have h (z : pathComponent a) : Joined b (g z) := by
    have h₁ : Joined (g a) (g z) := z.property.map g.continuous
    have h₂ : g a = b := f.point
    rwa [h₂] at h₁
  exact ⟨⟨fun z ↦ ⟨g z, h z⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    Subtype.ext f.point⟩

private def componentInclusion (a : A) : BasedMap (componentPoint a) a :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

/-- In a CW space the component inclusion has a continuous retraction
which takes the other components to the chosen point. -/
private def componentRetraction [CWStructure A] (a : A) : BasedMap a (componentPoint a) := by
  classical
  let r : A → A := (pathComponent a).piecewise id (fun _ ↦ a)
  have hc : Continuous r := continuous_id.piecewise
    (fun z hz ↦ by rw [(component_isClopen a).frontier_eq] at hz; exact hz.elim)
    continuous_const
  have hr (z : A) : r z ∈ pathComponent a := by
    by_cases hz : z ∈ pathComponent a
    · simp [r, hz]
    · simp [r, hz, show a ∈ pathComponent a from Joined.refl a]
  exact ⟨⟨fun z ↦ ⟨r z, hr z⟩, hc.subtype_mk _⟩,
    Subtype.ext (by simp [r, show a ∈ pathComponent a from Joined.refl a])⟩

private theorem componentRetraction_inclusion [CWStructure A] (a : A) :
    (componentRetraction a).map.comp (componentInclusion a).map =
      ContinuousMap.id (pathComponent a) := by
  classical
  ext z
  change (pathComponent a).piecewise id (fun _ ↦ a) z.val = z.val
  exact Set.piecewise_eq_of_mem _ _ _ z.property

private theorem componentRetraction_naturality [CWStructure A] [CWStructure B]
    {a : A} {b : B} (f : BasedMap a b) (hf : Function.Injective (piZeroMap f.map)) :
    (componentRetraction b).map.comp f.map =
      (restrictToComponent f).map.comp (componentRetraction a).map := by
  ext z
  have eq : f.map z ∈ pathComponent b ↔ z ∈ pathComponent a := by
    constructor
    · intro hz
      have he : ZerothHomotopy.mk b = ZerothHomotopy.mk (f.map z) := Quotient.sound hz
      exact Quotient.exact (hf ((congrArg ZerothHomotopy.mk f.point).trans he))
    · intro hz
      exact ((restrictToComponent f).map ⟨z, hz⟩).property
  classical
  change (pathComponent b).piecewise id (fun _ ↦ b) (f.map z) =
    f.map ((pathComponent a).piecewise id (fun _ ↦ a) z)
  by_cases hz : z ∈ pathComponent a
  · rw [Set.piecewise_eq_of_mem _ _ _ hz, Set.piecewise_eq_of_mem _ _ _ (eq.mpr hz)]
    rfl
  · rw [Set.piecewise_eq_of_notMem _ _ _ hz,
      Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hz (eq.mp h))]
    exact f.point.symm

private theorem componentHomology_isIso [CWStructure A] [CWStructure B]
    {a : A} {b : B} (f : BasedMap a b) (hf : Function.Injective (piZeroMap f.map))
    (n : ℤ) [IsIso ((integralHomology n).map (TopCat.ofHom f.map))] :
    IsIso ((integralHomology n).map (TopCat.ofHom (restrictToComponent f).map)) := by
  let F := integralHomology.{u} n
  let i := F.map (TopCat.ofHom (componentInclusion a).map)
  let j := F.map (TopCat.ofHom (componentInclusion b).map)
  let r := F.map (TopCat.ofHom (componentRetraction a).map)
  let s := F.map (TopCat.ofHom (componentRetraction b).map)
  let h := F.map (TopCat.ofHom f.map)
  let k := F.map (TopCat.ofHom (restrictToComponent f).map)
  have hir : i ≫ r = 𝟙 _ := by
    rw [← F.map_comp]
    change F.map (TopCat.ofHom ((componentRetraction a).map.comp (componentInclusion a).map)) = _
    rw [componentRetraction_inclusion]
    exact F.map_id _
  have hjs : j ≫ s = 𝟙 _ := by
    rw [← F.map_comp]
    change F.map (TopCat.ofHom ((componentRetraction b).map.comp (componentInclusion b).map)) = _
    rw [componentRetraction_inclusion]
    exact F.map_id _
  have hik : k ≫ j = i ≫ h := by
    rw [← F.map_comp, ← F.map_comp]
    rfl
  have hrs : r ≫ k = h ≫ s := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun m ↦ F.map (TopCat.ofHom m)) (componentRetraction_naturality f hf).symm
  refine ⟨j ≫ inv h ≫ r, ?_, ?_⟩
  · rw [← Category.assoc k, hik, Category.assoc, IsIso.hom_inv_id_assoc, hir]
  · rw [Category.assoc j, Category.assoc, hrs, IsIso.inv_hom_id_assoc, hjs]

/-- Transport the multiplication and its based unit homotopies along
a pointed homotopy equivalence. -/
@[instance_reducible] private def transferHSpace [HSpace A] {b : B}
    (e : BasedHomotopyEquiv (HSpace.e : A) b) : HSpace B := by
  let j := e.backward.map
  let i := e.forward.map
  let m : C(B × B, B) := i.comp (HSpace.hmul.comp (j.prodMap j))
  have he : m (b, b) = b := by
    change i (HSpace.hmul (j b, j b)) = b
    rw [e.backward.point, HSpace.hmul_e_e]
    exact e.forward.point
  refine ⟨m, b, he, ?_, ?_⟩
  · let H := (ContinuousMap.Homotopy.refl i).comp (HSpace.eHmul.toHomotopy.compContinuousMap j)
    have hstart : i.comp (((HSpace.hmul : C(A × A, A)).comp
        ((ContinuousMap.const A HSpace.e).prodMk (ContinuousMap.id A))).comp j) =
        m.comp ((ContinuousMap.const B b).prodMk (ContinuousMap.id B)) := by
      ext z
      change i (HSpace.hmul (HSpace.e, j z)) = i (HSpace.hmul (j b, j z))
      rw [e.backward.point]
    refine ⟨(H.cast hstart (by ext; rfl)).trans e.right.toHomotopy, ?_⟩
    intro t z hz
    have hz' : z = b := mem_singleton_iff.mp hz
    subst z
    change ((H.cast hstart (by ext; rfl)).trans e.right.toHomotopy) (t, b) = m (b, b)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change i (HSpace.eHmul (_, j b)) = m (b, b)
      rw [e.backward.point, he]
      exact (congrArg i (HSpace.eHmul.eq_snd _ (mem_singleton _))).trans e.forward.point
    · rw [he]
      exact e.right.eq_snd _ (mem_singleton b)
  · let H := (ContinuousMap.Homotopy.refl i).comp (HSpace.hmulE.toHomotopy.compContinuousMap j)
    have hstart : i.comp (((HSpace.hmul : C(A × A, A)).comp
        ((ContinuousMap.id A).prodMk (ContinuousMap.const A HSpace.e))).comp j) =
        m.comp ((ContinuousMap.id B).prodMk (ContinuousMap.const B b)) := by
      ext z
      change i (HSpace.hmul (j z, HSpace.e)) = i (HSpace.hmul (j z, j b))
      rw [e.backward.point]
    refine ⟨(H.cast hstart (by ext; rfl)).trans e.right.toHomotopy, ?_⟩
    intro t z hz
    have hz' : z = b := mem_singleton_iff.mp hz
    subst z
    change ((H.cast hstart (by ext; rfl)).trans e.right.toHomotopy) (t, b) = m (b, b)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change i (HSpace.hmulE (_, j b)) = m (b, b)
      rw [e.backward.point, he]
      exact (congrArg i (HSpace.hmulE.eq_snd _ (mem_singleton _))).trans e.forward.point
    · rw [he]
      exact e.right.eq_snd _ (mem_singleton b)

@[instance_reducible] private def componentHSpace [HSpace A] : HSpace (pathComponent (HSpace.e : A)) := by
  let a : A := HSpace.e
  let E := pathComponent a
  let incl : C(E, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(E × E, A) := HSpace.hmul.comp (incl.prodMap incl)
  have hg (p : E × E) : g p ∈ E := by
    obtain ⟨d⟩ := p.1.property
    obtain ⟨e⟩ := p.2.property
    have he : HSpace.hmul (a, a) = a := HSpace.hmul_e_e
    have h := Joined.map (show Joined (a, a) (p.1.val, p.2.val) from ⟨d.prod e⟩)
      (HSpace.hmul : C(A × A, A)).continuous
    change Joined a (HSpace.hmul (p.1.val, p.2.val))
    rwa [he] at h
  let m : C(E × E, E) := ⟨fun p ↦ ⟨g p, hg p⟩, g.continuous.subtype_mk hg⟩
  let e := componentPoint a
  have hm : m (e, e) = e := Subtype.ext HSpace.hmul_e_e
  have restrict (f : C(E, E)) (H : (incl.comp f).Homotopy incl)
      (h : ∀ t : unitInterval, H (t, e) = a) : f.HomotopyRel (ContinuousMap.id E) {e} := by
    let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    have hmem (q : unitInterval × E) : H q ∈ E := by
      have hj := (PathConnectedSpace.joined (1 : unitInterval) q.1).map
        (H.continuous.comp (continuous_id.prodMk continuous_const) :
          Continuous (fun t ↦ H (t, q.2)))
      change Joined (H (1, q.2)) (H q) at hj
      rw [H.apply_one] at hj
      exact q.2.property.trans hj
    refine ⟨⟨⟨fun q ↦ ⟨H q, hmem q⟩, H.continuous.subtype_mk _⟩,
      fun z ↦ Subtype.ext (H.apply_zero z), fun z ↦ Subtype.ext (H.apply_one z)⟩, ?_⟩
    intro t z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact Subtype.ext ((h t).trans ((h 0).symm.trans (H.apply_zero e)))
  refine ⟨m, e, hm, ?_, ?_⟩
  · exact restrict _ (HSpace.eHmul.toHomotopy.compContinuousMap incl)
      (fun t ↦ HSpace.eHmul.eq_snd t (mem_singleton a))
  · exact restrict _ (HSpace.hmulE.toHomotopy.compContinuousMap incl)
      (fun t ↦ HSpace.hmulE.eq_snd t (mem_singleton a))

end Components

section HomologyZero

open CategoryTheory.Limits AlgebraicTopology P202Specs.SingularChains Opposite
open scoped Simplicial

private def freeDesc {ι : Type u} {M : ModuleCat.{u} ℤ} (f : ι → M) :
    (finsuppFunctor ℤ ℤ).obj ι ⟶ M :=
  ModuleCat.ofHom (Finsupp.lift M ℤ ι f)

@[simp]
private theorem freeDesc_single {ι : Type u} {M : ModuleCat.{u} ℤ}
    (f : ι → M) (i : ι) : freeDesc f (Finsupp.single i 1) = f i := by
  change (Finsupp.lift M ℤ ι f) (Finsupp.single i 1) = f i
  rw [Finsupp.lift_apply, Finsupp.sum_single_index]
  · exact @MulAction.one_smul ℤ M _ M.isModule.toMulAction (f i)
  · exact @Module.zero_smul ℤ M _ _ M.isModule (f i)

private theorem free_hom_ext {ι : Type u} {M : ModuleCat.{u} ℤ}
    {f g : (finsuppFunctor ℤ ℤ).obj ι ⟶ M}
    (h : ∀ (i : ι), f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' (fun i ↦ LinearMap.ext_ring (h i)))

private def freeAdjunction : finsuppFunctor ℤ ℤ ⊣ forget (ModuleCat.{u} ℤ) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun ι M ↦
        { toFun := fun f ↦ ↾fun i ↦ f (Finsupp.single i 1)
          invFun := fun f ↦ freeDesc f
          left_inv := fun f ↦ free_hom_ext (fun i ↦ freeDesc_single _ _)
          right_inv := fun f ↦ by ext i; exact freeDesc_single _ _ }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply free_hom_ext
        intro i
        change freeDesc (g ∘ f) (Finsupp.single i 1) =
          freeDesc g (Finsupp.mapDomain f (Finsupp.single i 1))
        rw [Finsupp.mapDomain_single, freeDesc_single, freeDesc_single]
        rfl }

private abbrev componentChains (X : TopCat.{u}) :=
  (finsuppFunctor ℤ ℤ).obj (TopCat.toSSet.obj X).π₀

private abbrev componentProjection (X : TopCat.{u}) :
    (complex ℤ ℤ X).X 0 ⟶ componentChains X :=
  (finsuppFunctor ℤ ℤ).map (↾SSet.π₀.mk)

private theorem zeroBoundary (X : TopCat.{u}) :
    (complex ℤ ℤ X).d 1 0 =
      (finsuppFunctor ℤ ℤ).map ((TopCat.toSSet.obj X).δ (0 : Fin 2)) -
      (finsuppFunctor ℤ ℤ).map ((TopCat.toSSet.obj X).δ (1 : Fin 2)) := by
  change ((alternatingFaceMapComplex _).obj (simplicialChains ℤ ℤ X)).d (0 + 1) 0 = _
  rw [alternatingFaceMapComplex_obj_d]
  simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, simplicialChains, sub_eq_add_neg]

private theorem zeroBoundary_projection (X : TopCat.{u}) :
    (complex ℤ ℤ X).d 1 0 ≫ componentProjection X = 0 := by
  rw [zeroBoundary]
  unfold componentProjection
  rw [Preadditive.sub_comp, ← Functor.map_comp, ← Functor.map_comp, sub_eq_zero]
  congr 1
  ext s
  exact SSet.π₀.sound (SSet.Edge.mk' s) |>.symm

private def componentProjection_isCokernel (X : TopCat.{u}) :
    IsColimit (CokernelCofork.ofπ _ (zeroBoundary_projection X)) := by
  let S := TopCat.toSSet.obj X
  let F : Type u ⥤ ModuleCat.{u} ℤ := finsuppFunctor ℤ ℤ
  letI : F.IsLeftAdjoint := freeAdjunction.isLeftAdjoint
  have h := Preadditive.isColimitCokernelCoforkOfCofork
    ((isColimitMapCoconeCoforkEquiv F _).1 (isColimitOfPreserves F S.isColimitCoforkπ₀))
  refine (IsColimit.equivOfNatIsoOfIso ?_ _ _ ?_).1 h
  · refine parallelPair.ext (-Iso.refl _) (Iso.refl _) ?_ (by simp)
    change (F.map (S.δ (1 : Fin 2)) - F.map (S.δ (0 : Fin 2))) ≫ 𝟙 _ =
      (-𝟙 _) ≫ (complex ℤ ℤ X).d 1 0
    rw [zeroBoundary]
    change (_ - _) ≫ 𝟙 _ = (-𝟙 _) ≫ (F.map (S.δ (0 : Fin 2)) - F.map (S.δ (1 : Fin 2)))
    simp [sub_eq_add_neg, add_comm]
  · refine Cofork.ext (Iso.refl _) ?_
    simp [componentProjection, F, S]
    exact Category.id_comp _

private def componentHomologyIso (X : TopCat.{u}) :
    (complex ℤ ℤ X).homology 0 ≅ componentChains X :=
  (complex ℤ ℤ X).isoHomologyι₀ ≪≫
    ((complex ℤ ℤ X).opcyclesIsCokernel (i := 1) (j := 0) (by simp)).coconePointUniqueUpToIso
      (componentProjection_isCokernel X)

@[reassoc]
private theorem componentHomologyIso_ι (X : TopCat.{u}) :
    (complex ℤ ℤ X).pOpcycles 0 ≫ ((complex ℤ ℤ X).isoHomologyι₀).inv ≫
        (componentHomologyIso X).hom = componentProjection X := by
  simp only [componentHomologyIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((complex ℤ ℤ X).opcyclesIsCokernel (i := 1) (j := 0) (by simp))
    (componentProjection_isCokernel X) WalkingParallelPair.one

private theorem componentHomologyIso_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap (chainMap ℤ ℤ f) 0 ≫ (componentHomologyIso Y).hom =
      (componentHomologyIso X).hom ≫
        (finsuppFunctor ℤ ℤ).map (SSet.π₀Functor.map (TopCat.toSSet.map f)) := by
  let K := complex ℤ ℤ X
  rw [← cancel_epi K.isoHomologyι₀.inv, ← cancel_epi (K.pOpcycles 0)]
  simp only [ChainComplex.isoHomologyι₀_inv_naturality_assoc,
    HomologicalComplex.p_opcyclesMap_assoc]
  rw [componentHomologyIso_ι, componentHomologyIso_ι_assoc]
  change (finsuppFunctor ℤ ℤ).map ((TopCat.toSSet.map f).app (op ⦋0⦌)) ≫ _ = _
  unfold componentProjection
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- A free abelian group map induced by a function detects its bijectivity. -/
private theorem bijective_of_finsupp_map {ι κ : Type u} (f : ι → κ)
    (h : Function.Bijective (Finsupp.mapDomain f : (ι →₀ ℤ) → κ →₀ ℤ)) :
    Function.Bijective f := by
  classical
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · have he : (Finsupp.single i (1 : ℤ)) = Finsupp.single j 1 :=
      h.1 (by simp only [Finsupp.mapDomain_single, hij])
    by_contra hne
    have hev := congrArg (fun z : ι →₀ ℤ ↦ z i) he
    simp [Ne.symm hne] at hev
  · obtain ⟨w, hw⟩ := h.2 (Finsupp.single j 1)
    have hm : j ∈ (Finsupp.mapDomain f w).support := by simp [hw]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    exact ⟨i, hi⟩

private theorem component_bijective_of_homologyIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    [IsIso ((integralHomology 0).map f)] : Function.Bijective (piZeroMap f.hom) := by
  let S := TopCat.toSSet.map f
  let s := SSet.π₀Functor.map S
  let e := (complex ℤ ℤ X).extendHomologyIso (degreeEmbedding 0) (j := 0) (j' := 0) (by rfl)
  have he := HomologicalComplex.extendHomologyIso_hom_naturality (chainMap ℤ ℤ f)
    (degreeEmbedding 0) (j := 0) (j' := 0) (by rfl)
  have hS : IsIso (HomologicalComplex.homologyMap (chainMap ℤ ℤ f) 0) := by
    rw [← isIso_comp_left_iff e.hom]
    change IsIso (_ ≫ HomologicalComplex.homologyMap (chainMap ℤ ℤ f) 0)
    rw [← he]
    change IsIso ((integralHomology 0).map f ≫ _)
    infer_instance
  have hf : IsIso ((finsuppFunctor ℤ ℤ).map s) := by
    rw [← isIso_comp_left_iff (componentHomologyIso X).hom,
      ← componentHomologyIso_naturality f]
    infer_instance
  have hmap : Function.Bijective s := bijective_of_finsupp_map s
    (ConcreteCategory.bijective_of_isIso ((finsuppFunctor ℤ ℤ).map s))
  have hn : (TopCat.zerothHomotopyEquiv (X := Y)) ∘ piZeroMap f.hom =
      s ∘ (TopCat.zerothHomotopyEquiv (X := X)) := by
    funext x
    induction x using ZerothHomotopy.rec with
    | mk x =>
      change SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (f x)) =
        SSet.π₀.mk (S.app _ (TopCat.toSSetObj₀Equiv.symm x))
      congr 1

  exact (TopCat.zerothHomotopyEquiv.bijective.of_comp_iff' _).mp
    (hn ▸ hmap.comp TopCat.zerothHomotopyEquiv.bijective)

end HomologyZero

section HomologyOne

open P202Specs.HurewiczOne P202Specs.SingularChains HomologicalComplex
open P202.Topology (inducedFormula loopClass_surjective)
open P202.HurewiczOne (hurewiczFunction hurewiczFunction_loop)

private abbrev degreeOneComparison (X : TopCat.{u}) :
    (integralHomology 1).obj X ≅ (complex ℤ ℤ X).homology 1 :=
  (complex ℤ ℤ X).extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := 1) (by rfl)

private theorem oneCycleClass_comparison (X : TopCat.{u}) (c : Chains ℤ X 1)
    (hc : boundary ℤ ℤ X 0 c = 0) :
    (degreeOneComparison X).hom (cycleClass X c hc) =
      (complex ℤ ℤ X).homologyπ 1 ((complex ℤ ℤ X).cyclesMk c 0 (by simp) hc) := by
  let K := complex ℤ ℤ X
  let S := K.sc' 2 1 0
  let e := K.isoSc' 2 1 0 (by simp) (by simp)
  let z := K.cyclesMk c 0 (by simp) hc
  have hz : ShortComplex.cyclesMap e.hom z = S.moduleCatCyclesIso.inv ⟨c, hc⟩ := by
    apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
    have hz₁ := congrArg (fun k ↦ k z) (ShortComplex.cyclesMap_i e.hom)
    have hz₂ := congrArg (fun k ↦ k ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
    change S.iCycles (ShortComplex.cyclesMap e.hom z) = (K.iCycles 1) z at hz₁
    change S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c at hz₂
    rw [hz₁, hz₂]
    exact K.i_cyclesMk _ _ _ _
  let e' := ShortComplex.homologyMapIso e ≪≫ S.moduleCatHomologyIso
  apply (e'.toLinearEquiv.injective)
  change (homologyQuotientEquiv X) (cycleClass X c hc) =
    S.moduleCatHomologyIso.hom ((ShortComplex.homologyMap e.hom) ((K.homologyπ 1) z))
  rw [cycleClass, LinearEquiv.apply_symm_apply]
  have hn := congrArg (fun k ↦ k z) (ShortComplex.homologyπ_naturality e.hom)
  change (ShortComplex.homologyMap e.hom) ((K.homologyπ 1) z) =
    S.homologyπ (ShortComplex.cyclesMap e.hom z) at hn
  rw [hn, hz]
  have hπ := congrArg (fun k ↦ k ⟨c, hc⟩) S.moduleCatCyclesIso_inv_π
  change S.homologyπ (S.moduleCatCyclesIso.inv ⟨c, hc⟩) =
    S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π ⟨c, hc⟩) at hπ
  rw [hπ]
  simp
  rfl

private theorem oneCycleClass_naturality {X Y : TopCat.{u}} (f : X ⟶ Y)
    (c : Chains ℤ X 1) (d : Chains ℤ Y 1)
    (hc : boundary ℤ ℤ X 0 c = 0) (hd : boundary ℤ ℤ Y 0 d = 0)
    (hcd : (chainMap ℤ ℤ f).f 1 c = d) :
    (integralHomology 1).map f (cycleClass X c hc) = cycleClass Y d hd := by
  apply (degreeOneComparison Y).toLinearEquiv.injective
  have he := congrArg (fun k ↦ k (cycleClass X c hc))
    (extendHomologyIso_hom_naturality (chainMap ℤ ℤ f) (degreeEmbedding 0)
      (j := 1) (j' := 1) (by rfl))
  change (degreeOneComparison Y).hom ((integralHomology 1).map f (cycleClass X c hc)) =
    homologyMap (chainMap ℤ ℤ f) 1 ((degreeOneComparison X).hom (cycleClass X c hc)) at he
  change (degreeOneComparison Y).hom _ = (degreeOneComparison Y).hom _
  rw [he, oneCycleClass_comparison, oneCycleClass_comparison]
  let K := complex ℤ ℤ X
  let L := complex ℤ ℤ Y
  let φ := chainMap ℤ ℤ f
  let z := K.cyclesMk c 0 (by simp) hc
  let w := L.cyclesMk d 0 (by simp) hd
  have hz : cyclesMap φ 1 z = w := by
    apply (ModuleCat.mono_iff_injective (L.iCycles 1)).mp inferInstance
    have h := congrArg (fun k ↦ k z) (cyclesMap_i φ 1)
    change L.iCycles 1 (cyclesMap φ 1 z) = φ.f 1 (K.iCycles 1 z) at h
    have hx : K.iCycles 1 z = c := K.i_cyclesMk _ _ _ _
    have hy : L.iCycles 1 w = d := L.i_cyclesMk _ _ _ _
    rwa [h, hx, hy]
  have h := congrArg (fun k ↦ k z) (homologyπ_naturality φ 1)
  change homologyMap φ 1 (K.homologyπ 1 z) = L.homologyπ 1 (cyclesMap φ 1 z) at h
  exact h.trans (congrArg (L.homologyπ 1) hz)

private theorem hurewiczFunction_naturality {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (p : Pi1 X x) :
    (integralHomology 1).map (TopCat.ofHom f.map) (hurewiczFunction x p) =
      hurewiczFunction y (f.induced p) := by
  obtain ⟨a, rfl⟩ := loopClass_surjective p
  rw [inducedFormula, hurewiczFunction_loop, hurewiczFunction_loop]
  apply oneCycleClass_naturality
  change Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f.map)).app _)
    (Finsupp.single (pathSimplex a) 1) = _
  rw [Finsupp.mapDomain_single]
  rfl

private theorem hurewiczFunction_bijective (X : TopCat.{u}) [PathConnectedSpace X]
    (x : X) (hc : ∀ a b : Pi1 X x, a * b = b * a) :
    Function.Bijective (hurewiczFunction x) := by
  let : CommGroup (Pi1 X x) := { (inferInstance : Group (Pi1 X x)) with mul_comm := hc }
  obtain ⟨e, he⟩ := P202.HurewiczOne.hurewiczOne X x
  have h (p : Pi1 X x) :
      e (Additive.ofMul (Abelianization.equivOfComm p)) = hurewiczFunction x p := by
    obtain ⟨a, rfl⟩ := loopClass_surjective p
    obtain ⟨ha, h⟩ := he a
    exact h.trans (hurewiczFunction_loop x a).symm
  have hh : hurewiczFunction x =
      e ∘ (Additive.ofMul ∘ (Abelianization.equivOfComm : Pi1 X x ≃* _)) :=
    funext fun p ↦ (h p).symm
  rw [hh]
  exact e.bijective.comp ((Additive.ofMul : _ ≃ _).bijective.comp
    Abelianization.equivOfComm.bijective)

private theorem hspace_induced_bijective (X Y : TopCat.{u})
    [PathConnectedSpace X] [PathConnectedSpace Y] [HSpace X] [HSpace Y]
    (f : BasedMap (HSpace.e : X) (HSpace.e : Y))
    [IsIso ((integralHomology 1).map (TopCat.ofHom f.map))] : Function.Bijective f.induced := by
  have hx := hurewiczFunction_bijective X (HSpace.e : X) (hspace_fundamentalGroup_commute X)
  have hy := hurewiczFunction_bijective Y (HSpace.e : Y) (hspace_fundamentalGroup_commute Y)
  have hz := (ConcreteCategory.bijective_of_isIso
    ((integralHomology 1).map (TopCat.ofHom f.map))).comp hx
  have h : hurewiczFunction (HSpace.e : Y) ∘ f.induced =
      ((integralHomology 1).map (TopCat.ofHom f.map)) ∘ hurewiczFunction (HSpace.e : X) :=
    funext fun p ↦ (hurewiczFunction_naturality f p).symm
  exact (hy.of_comp_iff' f.induced).mp (h ▸ hz)

end HomologyOne

section HigherHomotopy

open P202.Topology (higherInduced_comp higherInduced_id higherUnbasedHomotopy
  higherBasepointTransport cubeClass_surjective higherComponents componentMap_id componentMap_comp)

variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

private abbrev higherAt (n : ℕ) (f : C(A, B)) (a : A) :=
  higherInduced n (⟨f, rfl⟩ : BasedMap a (f a))

private theorem higherAt_comp (n : ℕ) (f : C(A, B)) (g : C(B, C)) (a : A) :
    higherAt n (g.comp f) a = (higherAt n g (f a)).comp (higherAt n f a) :=
  higherInduced_comp n (⟨f, rfl⟩ : BasedMap a (f a)) (⟨g, rfl⟩ : BasedMap (f a) (g (f a)))

private theorem higherAt_homotopic_bijective (n : ℕ) {f g : C(A, B)} (H : f.Homotopic g)
    (a : A) : Function.Bijective (higherAt n f a) ↔ Function.Bijective (higherAt n g a) := by
  obtain ⟨H⟩ := H
  obtain ⟨E, _, hE⟩ := higherUnbasedHomotopy n A B f g H a
  change E.toMonoidHom.comp (higherAt n f a) = higherAt n g a at hE
  rw [← hE]
  exact (E.bijective.of_comp_iff' _).symm

private theorem homotopyInverse_weak {f : C(A, B)} (h : HasHomotopyInverse f) :
    IsWeakHomotopyEquivalence f := by
  obtain ⟨g, hl, hr⟩ := h
  constructor
  · have h₁ := higherComponents.2 A A _ _ hl
    have h₂ := higherComponents.2 B B _ _ hr
    rw [componentMap_comp, componentMap_id] at h₁ h₂
    exact ⟨(show Function.LeftInverse (componentMap g) (componentMap f) from
      congrFun h₁).injective,
      (show Function.RightInverse (componentMap g) (componentMap f) from
        congrFun h₂).surjective⟩
  · intro n a
    have h₁ := (higherAt_homotopic_bijective n hl a).mpr (by
      change Function.Bijective (higherInduced n (PointedMap.id a))
      rw [higherInduced_id]; exact Function.bijective_id)
    have h₂ := (higherAt_homotopic_bijective n hr (f a)).mpr (by
      change Function.Bijective (higherInduced n (PointedMap.id (f a)))
      rw [higherInduced_id]; exact Function.bijective_id)
    rw [higherAt_comp] at h₁ h₂
    change Function.Bijective (higherAt n g (f a) ∘ higherAt n f a) at h₁
    change Function.Bijective (higherAt n f (g (f a)) ∘ higherAt n g (f a)) at h₂
    exact h₁.of_comp_left h₂.1.of_comp

private theorem higherAt_along_path (n : ℕ) (f : C(A, B)) {a b : A} (d : Path a b)
    (h : Function.Bijective (higherAt n f a)) : Function.Bijective (higherAt n f b) := by
  obtain ⟨E, hE⟩ := higherBasepointTransport n A a b d
  obtain ⟨F, hF⟩ := higherBasepointTransport n B (f a) (f b) (d.map f.continuous)
  have he : F ∘ higherAt n f a = higherAt n f b ∘ E := by
    funext p
    obtain ⟨c, rfl⟩ := cubeClass_surjective p
    obtain ⟨c', ⟨H⟩⟩ := P202.Topology.movingCubeLift n A a b d c
    let fa : BasedMap a (f a) := ⟨f, rfl⟩
    let fb : BasedMap b (f b) := ⟨f, rfl⟩
    have hmap : MovingCubeHomotopy (d.map f.continuous) (cubeMap fa c) (cubeMap fb c') :=
      { toHomotopy := (ContinuousMap.Homotopy.refl f).comp H.toHomotopy
        boundary := fun t z hz ↦ congrArg f (H.boundary t z hz) }
    change F (cubeClass (cubeMap fa c)) = higherAt n f b (E (cubeClass c))
    rw [hF _ _ ⟨hmap⟩, hE _ _ ⟨H⟩]
    rfl
  apply (Function.Bijective.of_comp_iff _ E.bijective).mp
  rw [← he]
  exact F.bijective.comp h

private theorem componentInclusion_higher_bijective {a : A} (n : ℕ) :
    Function.Bijective (higherInduced n (componentInclusion a)) := by
  let i := componentInclusion a
  let e := componentPoint a
  let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have basedCube_mem {N : ℕ} (p : CubeMap N a) (t : UnitCube N)
      (z : UnitCube N) (hz : z ∈ CubeBoundary N) : p t ∈ pathComponent a := by
    have h := (PathConnectedSpace.joined z t).map p.val.continuous
    change Joined (p z) (p t) at h
    rwa [GenLoop.boundary p z hz] at h
  constructor
  · intro p q he
    obtain ⟨p, rfl⟩ := cubeClass_surjective p
    obtain ⟨q, rfl⟩ := cubeClass_surjective q
    change cubeClass (cubeMap i p) = cubeClass (cubeMap i q) at he
    obtain ⟨H⟩ := (P202.Topology.higherClassEquality _ _ _ _ _).mp he
    have hmem (v : unitInterval × UnitCube (n + 1)) : H v ∈ pathComponent a := by
      have hj := (PathConnectedSpace.joined (0 : unitInterval) v.1).map
        (H.continuous.comp (continuous_id.prodMk continuous_const) :
          Continuous (fun s ↦ H (s, v.2)))
      change Joined (H (0, v.2)) (H v) at hj
      have h₀ : H (0, v.2) = (p v.2).val := H.apply_zero v.2
      rw [h₀] at hj
      exact (p v.2).property.trans hj
    apply (P202.Topology.higherClassEquality _ _ _ _ _).mpr
    exact ⟨⟨⟨⟨fun v ↦ ⟨H v, hmem v⟩, H.continuous.subtype_mk hmem⟩,
      fun t ↦ Subtype.ext (H.apply_zero t), fun t ↦ Subtype.ext (H.apply_one t)⟩,
      fun s t ht ↦ Subtype.ext (H.eq_fst s ht)⟩⟩
  · intro q
    obtain ⟨q, rfl⟩ := cubeClass_surjective q
    let z : UnitCube (n + 1) := fun _ ↦ 0
    have hz : z ∈ CubeBoundary (n + 1) := ⟨0, Or.inl rfl⟩
    let p : CubeMap (n + 1) e :=
      ⟨⟨fun t ↦ ⟨q t, basedCube_mem q t z hz⟩, q.val.continuous.subtype_mk _⟩,
        fun t ht ↦ Subtype.ext (GenLoop.boundary q t ht)⟩
    refine ⟨cubeClass p, congrArg cubeClass ?_⟩
    exact Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

private theorem higherAt_bijective_iff {a : A} {b : B} (f : BasedMap a b) (n : ℕ) :
    Function.Bijective (higherAt n f.map a) ↔ Function.Bijective (higherInduced n f) := by
  obtain ⟨g, hg⟩ := f
  subst b
  rfl

private theorem induced_bijective_iff {a : A} {b : B} (f : BasedMap a b) :
    Function.Bijective (⟨f.map, rfl⟩ : BasedMap a (f.map a)).induced ↔
      Function.Bijective f.induced := by
  obtain ⟨g, hg⟩ := f
  subst b
  rfl

private theorem higherAt_of_component {a : A} {b : B} (f : BasedMap a b)
    (h : IsWeakEquivalence (restrictToComponent f).map) (n : ℕ) :
    Function.Bijective (higherInduced n f) := by
  let f₀ := restrictToComponent f
  have h' := ((Topology.whiteheadCompatibility _).mp h).2 n (componentPoint a)
  have hb := (higherAt_bijective_iff f₀ n).mp h'
  have he : f.comp (componentInclusion a) = (componentInclusion b).comp f₀ := by
    change PointedMap.mk _ _ = PointedMap.mk _ _
    congr 1
  have hs := (componentInclusion_higher_bijective (a := b) n).comp hb
  rw [← MonoidHom.coe_comp, ← higherInduced_comp, ← he, higherInduced_comp] at hs
  exact (Function.Bijective.of_comp_iff (higherInduced n f)
    (componentInclusion_higher_bijective (a := a) n)).mp hs

end HigherHomotopy

section LoopTranslation

open ContinuousMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private def translateLoop (a : Loops x) : C(Loops x, Loops x) :=
  ⟨a.trans, Path.continuous_trans.comp (continuous_const.prodMk continuous_id)⟩

private def associationHomotopy (a b : Loops x) :
    (translateLoop (a.trans b)).Homotopy ((translateLoop a).comp (translateLoop b)) where
  toFun p := (Path.Homotopy.transAssoc a b p.2).eval p.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    let reparam : unitInterval → unitInterval :=
      fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
    have hr : Continuous reparam := Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _
    let param (p : (unitInterval × Loops x) × unitInterval) : unitInterval :=
      ⟨(unitInterval.symm p.1.1 : ℝ) * p.2 + (p.1.1 : ℝ) * reparam p.2,
        (convex_Icc (0 : ℝ) 1) p.2.2 (reparam p.2).2
          (unitInterval.symm p.1.1).2.1 p.1.1.2.1 (by simp)⟩
    have hparam : Continuous param := by
      unfold param
      fun_prop
    have hpath : Continuous (fun p : (unitInterval × Loops x) × unitInterval ↦
        a.trans (b.trans p.1.2)) :=
      ((translateLoop a).continuous.comp (translateLoop b).continuous).comp
        (continuous_snd.comp continuous_fst)
    change Continuous (fun p : (unitInterval × Loops x) × unitInterval ↦
      (a.trans (b.trans p.1.2)) (param ((unitInterval.symm p.1.1, p.1.2), p.2)))
    exact hpath.eval (hparam.comp
      (((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  map_zero_left p := Path.Homotopy.eval_zero _
  map_one_left p := Path.Homotopy.eval_one _

private theorem translateLoop_homotopic {a b : Loops x} (H : a.Homotopy b) :
    (translateLoop a).Homotopic (translateLoop b) := by
  have hH : Continuous H.eval := by
    apply Path.continuous_uncurry_iff.mp
    exact H.continuous
  exact ⟨⟨⟨fun p ↦ (H.eval p.1).trans p.2,
    Path.continuous_trans.comp ((hH.comp continuous_fst).prodMk continuous_snd)⟩,
    fun p ↦ by change (H.eval 0).trans p = a.trans p; rw [H.eval_zero],
    fun p ↦ by change (H.eval 1).trans p = b.trans p; rw [H.eval_one]⟩⟩

private theorem translateLoop_inverse (a : Loops x) :
    HasHomotopyInverse (translateLoop a) := by
  have hu : (translateLoop (Path.refl x)).Homotopic (ContinuousMap.id (Loops x)) :=
    ⟨(HSpace.eHmul (X := Loops x)).toHomotopy⟩
  have hl : ((translateLoop a.symm).comp (translateLoop a)).Homotopic
      (translateLoop (a.symm.trans a)) := ⟨(associationHomotopy a.symm a).symm⟩
  have hr : ((translateLoop a).comp (translateLoop a.symm)).Homotopic
      (translateLoop (a.trans a.symm)) := ⟨(associationHomotopy a a.symm).symm⟩
  exact ⟨translateLoop a.symm,
    hl.trans ((translateLoop_homotopic (Path.Homotopy.reflSymmTrans a).symm).trans hu),
    hr.trans ((translateLoop_homotopic (Path.Homotopy.reflTransSymm a).symm).trans hu)⟩

private theorem loopMap_translate (f : BasedMap x y) (a : Loops x) :
    (loopMap f).map.comp (translateLoop a) =
      (translateLoop ((loopMap f).map a)).comp (loopMap f).map := by
  ext p t
  change f.map ((a.trans p) t) =
    (((loopMap f).map a).trans ((loopMap f).map p)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private theorem loopMap_higher_bijective (f : BasedMap x y)
    (h : ∀ n, Function.Bijective (higherInduced n (loopMap f))) :
    ∀ (n : ℕ) (a : Loops x), Function.Bijective (higherAt n (loopMap f).map a) := by
  intro n a
  let l := (loopMap f).map
  let e := loopBasepoint x
  have h₀ : Function.Bijective (higherAt n l e) :=
    (higherAt_bijective_iff (loopMap f) n).mpr (h n)
  have h₁ := (homotopyInverse_weak (translateLoop_inverse (l a))).2 n (l e)
  have h₂ := (homotopyInverse_weak (translateLoop_inverse a)).2 n e
  change Function.Bijective (higherAt n (translateLoop (l a)) (l e)) at h₁
  change Function.Bijective (higherAt n (translateLoop a) e) at h₂
  have h₃ : Function.Bijective (higherAt n ((translateLoop (l a)).comp l) e) := by
    rw [higherAt_comp]
    exact h₁.comp h₀
  rw [← loopMap_translate f a, higherAt_comp] at h₃
  have ht := (Function.Bijective.of_comp_iff (higherAt n l (translateLoop a e)) h₂).mp h₃
  let H := Path.Homotopy.transRefl a
  have hH : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact higherAt_along_path n l ⟨⟨H.eval, hH⟩, H.eval_zero, H.eval_one⟩ ht

end LoopTranslation

section Comparison

open P202.Cellular CoverHomologyComparisonSpec
open P202.Topology (higherInduced_comp higherPointedEquivalence)

private theorem homologyIso_of_homotopyInverse {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
    (h : HasHomotopyInverse f) (n : ℤ) :
    IsIso ((integralHomology n).map (TopCat.ofHom f)) := by
  obtain ⟨g, ⟨hl⟩, ⟨hr⟩⟩ := h
  exact (P202.PrismHomotopy.homologyIso ℤ ℤ (TopCat.ofHom f) (TopCat.ofHom g) hl hr n).1

/-- An integral homology equivalence induced on actual based loop spaces
is a weak equivalence when the loop spaces have pointed CW models. -/
theorem loopMap_weakEquivalence_of_homologyIso :
    LoopHomologyWhiteheadSpec.loopMap_weakEquivalence_of_homologyIso.{u} := by
  intro X Y _ _ x y f A B _ _ _ _ a b eX eY hf
  let l := loopMap f
  let m := eY.forward.comp (l.comp eX.backward)
  have hx : HasHomotopyInverse eX.backward.map :=
    ⟨eX.forward.map, ⟨eX.right.toHomotopy⟩, ⟨eX.left.toHomotopy⟩⟩
  have hy : HasHomotopyInverse eY.forward.map :=
    ⟨eY.backward.map, ⟨eY.left.toHomotopy⟩, ⟨eY.right.toHomotopy⟩⟩
  have hm (n : ℤ) : IsIso ((integralHomology n).map (TopCat.ofHom m.map)) := by
    change IsIso ((integralHomology n).map
      (TopCat.ofHom eX.backward.map ≫ TopCat.ofHom l.map ≫ TopCat.ofHom eY.forward.map))
    have := homologyIso_of_homotopyInverse hx n
    have := homologyIso_of_homotopyInverse hy n
    have := hf n
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hcomp := component_bijective_of_homologyIso (TopCat.ofHom m.map)
  let : HSpace A := transferHSpace eX
  let : HSpace B := transferHSpace eY
  let A₀ := TopCat.of (pathComponent a)
  let B₀ := TopCat.of (pathComponent b)
  let : CWStructure A₀ := componentCW a
  let : CWStructure B₀ := componentCW b
  let : PathConnectedSpace A₀ := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  let : PathConnectedSpace B₀ := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  let : HSpace A₀ := componentHSpace
  let : HSpace B₀ := componentHSpace
  let m₀ := restrictToComponent m
  have hm₀ (n : ℤ) : IsIso ((integralHomology n).map (TopCat.ofHom m₀.map)) :=
    componentHomology_isIso m hcomp.1 n
  have h₁ : Function.Bijective m₀.induced := hspace_induced_bijective A₀ B₀ m₀
  have hweak := CoverHomologyComparison.coverHomologyComparison A₀ B₀
    (TopCat.ofHom m₀.map) (componentPoint a)
    ((induced_bijective_iff m₀).mpr h₁)
    hm₀ (hspace_trivialUniversalDeckAction A₀)
    (by change TrivialUniversalDeckAction (X := B₀) (m₀.map (componentPoint a))
        exact m₀.point.symm ▸ (hspace_trivialUniversalDeckAction B₀ :
          TrivialUniversalDeckAction (X := B₀) (componentPoint b)))
  have hmodel (n : ℕ) : Function.Bijective (higherInduced n m) :=
    higherAt_of_component m hweak n
  have hloop (n : ℕ) : Function.Bijective (higherInduced n l) := by
    obtain ⟨F, hF, _⟩ := higherPointedEquivalence n _ _ _ _ eY
    obtain ⟨G, _, hG⟩ := higherPointedEquivalence n _ _ _ _ eX
    have hfwd : Function.Bijective (higherInduced n eY.forward) :=
      (funext hF) ▸ F.bijective
    have hbwd : Function.Bijective (higherInduced n eX.backward) :=
      (funext hG) ▸ G.symm.bijective
    have hb := hmodel n
    dsimp only [m] at hb
    rw [higherInduced_comp, higherInduced_comp] at hb
    change Function.Bijective (higherInduced n eY.forward ∘
      (higherInduced n l ∘ higherInduced n eX.backward)) at hb
    exact (Function.Bijective.of_comp_iff (higherInduced n l) hbwd).mp
      ((hfwd.of_comp_iff' _).mp hb)
  apply (Topology.whiteheadCompatibility _).mpr
  exact ⟨component_bijective_of_homologyIso (TopCat.ofHom l.map),
    loopMap_higher_bijective f hloop⟩

end Comparison

end KTheoryFoundations.LoopHomologyWhitehead
