import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutPL
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutTriangulation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_2

noncomputable section
open SmoothManifolds.ModelData Set
namespace IndexGeometry.TOP08.CutPL
open RegularNeighborhood Structures Refinement Links
variable {m : ℕ} {M : Model m} {c : ℝ}
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def GraphOn (D : Set ↥(cut M c)) (u : ↥(cut M c) → A) : Prop :=
  ∃ (P : Set (E m × A)) (G : Tests (E m × A)),
    Refinement.Poly P ∧ G.Finite ∧ InjOn Prod.fst P ∧ InjOn Prod.snd P ∧
    Bands.region P G = (fun x => (x.val, u x)) '' D

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

/-- Match the ambient points before projecting to the two coordinate systems.
The strict tests restrict the closed product slice to the actual overlap. -/
private lemma compareGraphs {U V : Set ↥(cut M c)} {u : ↥(cut M c) → A}
    {v : ↥(cut M c) → B} (hu : GraphOn U u) (hv : GraphOn V v)
    {X : Type} (t : X → ↥(cut M c)) {D : Set X} (ht : t '' D = U ∩ V) :
    PLOn D (fun x => u (t x)) (fun x => v (t x)) := by
  obtain ⟨P,G,hP,hG,_,hi,hU⟩ := hu
  obtain ⟨Q,H,hQ,hH,hj,_,hV⟩ := hv
  let R := {z ∈ P ×ˢ Q | z.1.1 = z.2.1}
  let L : ((E m × A) × (E m × B)) →ᵃ[ℝ] E m :=
    (AffineMap.fst.comp AffineMap.fst) - (AffineMap.fst.comp AffineMap.snd)
  have hR : Refinement.Poly R := by
    have e : R = (P ×ˢ Q) ∩ L ⁻¹' {0} := by
      ext z
      change (_ ∧ z.1.1 = z.2.1) ↔ _ ∧ z.1.1 - z.2.1 = 0
      rw [sub_eq_zero]
    rw [e]
    apply inverseImage _ _ _ _ L
    · obtain ⟨S,hS,hs⟩ := polyProd hP hQ
      exact ⟨S,hS,hs,fun _ _ => ⟨L,Set.eqOn_refl _ _⟩⟩
    · simpa [hull] using (poly_hull ({0} : Finset (E m)))
  let a : ((E m × A) × (E m × B)) →ᵃ[ℝ] A := AffineMap.snd.comp AffineMap.fst
  let b : ((E m × A) × (E m × B)) →ᵃ[ℝ] B := AffineMap.snd.comp AffineMap.snd
  have inj : InjOn a R := by
    intro x hx y hy he
    have e := hi hx.1.1 hy.1.1 he
    exact Prod.ext e (hj hx.1.2 hy.1.2 (hx.2.symm.trans ((congrArg Prod.fst e).trans hy.2)))
  let T : Tests ((E m × A) × (E m × B)) :=
    ((fun g => g.comp AffineMap.fst) '' G) ∪ ((fun g => g.comp AffineMap.snd) '' H)
  have hT : T.Finite := (hG.image _).union (hH.image _)
  have mem (z) : z ∈ Bands.region R T ↔
      z.1 ∈ Bands.region P G ∧ z.2 ∈ Bands.region Q H ∧ z.1.1 = z.2.1 := by
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,e⟩,h⟩
      exact ⟨⟨hp,fun g hg => h _ (Or.inl ⟨g,hg,rfl⟩)⟩,
        ⟨hq,fun g hg => h _ (Or.inr ⟨g,hg,rfl⟩)⟩,e⟩
    · rintro ⟨⟨hp,hg⟩,⟨hq,hh⟩,e⟩
      refine ⟨⟨⟨hp,hq⟩,e⟩,?_⟩
      rintro _ (⟨g,h,rfl⟩ | ⟨g,h,rfl⟩)
      · exact hg g h
      · exact hh g h
  refine Bands.plOn hR hT a b a.continuous_of_finiteDimensional inj ?_ ?_
  · intro x hx
    have h : t x ∈ U ∩ V := ht ▸ mem_image_of_mem t hx
    refine ⟨(((t x).val,u (t x)),((t x).val,v (t x))), (mem _).mpr ?_,rfl,rfl⟩
    rw [hU,hV]
    exact ⟨⟨t x,h.1,rfl⟩,⟨t x,h.2,rfl⟩,rfl⟩
  · rintro ⟨p,q⟩ hz
    rw [mem,hU,hV] at hz
    obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,e⟩ := hz
    have exy : x = y := Subtype.ext e
    subst y
    obtain ⟨w,hw,rfl⟩ := ht.symm.subset (show x ∈ U ∩ V from ⟨hx,hy⟩)
    exact ⟨w,hw,rfl⟩

private lemma triGraph {V : Type} [Fintype V] {K : Complex V}
    (h : Triangulation K ↥(cut M c))
    (hp : Refinement.Poly (range (fun x : ↥(realization K) => (x.val, (h x).val)))) :
    GraphOn univ (fun y => (h.symm y).val) := by
  let S : ((V → ℝ) × E m) →ᵃ[ℝ] (E m × (V → ℝ)) := AffineMap.snd.prod AffineMap.fst
  let P := range (fun x : ↥(realization K) => ((h x).val, x.val))
  have hP : Refinement.Poly P := by
    have e : P = S '' range (fun x : ↥(realization K) => (x.val, (h x).val)) := by
      rw [← Set.range_comp]
      rfl
    rw [e]
    obtain ⟨T,hT,ht⟩ := hp
    exact Refinement.Poly.image ⟨T,hT,ht,fun _ _ => ⟨S,Set.eqOn_refl _ _⟩⟩
  refine ⟨P,∅,hP,finite_empty,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    obtain rfl : x = y := h.injective (Subtype.ext e)
    rfl
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    obtain rfl : x = y := Subtype.ext e
    rfl
  · simp only [Bands.region,mem_empty_iff_false,IsEmpty.forall_iff,implies_true,
      sep_true,image_univ]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨h x, by simp⟩
    · rintro ⟨y,rfl⟩
      exact ⟨h.symm y, by simp⟩

theorem exists_structure {m : ℕ} (hm : 3 ≤ m) (M : Model m) {c : ℝ}
    (h0 : 0 < c) (h1 : c < 1) :
    ∃ d : TopologicalManifold m .halfSpace ↥(cut M c), ∃ pl : PLAtlas d.atlas,
      let P : PLManifold :=
        { dim := m, kind := .halfSpace, carrier := ↥(cut M c),
          top := inferInstance, data := d, pl := pl }
      DualCells.bd P = {x : ↥(cut M c) | x.val ∈ level M c} ∧
      ∃ (V : Type) (K : Complex V), K.faces.Finite ∧
        ∃ h : Triangulation K P, PLTriangulation (patches d.atlas) K h := by
  obtain ⟨d,hd⟩ := CutCharts.exists_atlas hm M h0 h1
  have graph (a) (ha : a ∈ d.atlas) :
      GraphOn a.source (fun x => (a x).val) := (hd a ha).1
  have pl : PLAtlas d.atlas := by
    refine ⟨d.covers,?_⟩
    intro a ha b hb
    exact compareGraphs (graph a ha) (graph b hb) id (by rw [image_id])
  refine ⟨d,pl,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨a,ha,hx,hb⟩
      exact ((hd a ha).2 x hx).mp hb
    · intro hx
      obtain ⟨a,ha,hxa⟩ := d.covers x
      exact ⟨a,ha,hxa,((hd a ha).2 x hxa).mpr hx⟩
  · obtain ⟨V,inst,K,hK,h,hp⟩ := CutTriangulation.exists_graph m hm M c h0 h1
    have gh := triGraph h hp
    refine ⟨V,K,hK,h,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    constructor
    · have e : h '' (h ⁻¹' a.source) = univ ∩ a.source := by
        rw [univ_inter, image_preimage_eq _ h.surjective]
      simpa only [Homeomorph.symm_apply_apply, Function.comp_def] using
        compareGraphs gh (graph a ha) h e
    · exact compareGraphs (graph a ha) gh id (by rw [image_id, inter_univ])

end IndexGeometry.TOP08.CutPL
