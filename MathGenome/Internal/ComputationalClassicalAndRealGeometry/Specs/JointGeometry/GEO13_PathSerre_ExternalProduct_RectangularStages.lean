import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set

universe u

namespace JointGeometry.PathSerre.RectangularStageSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs (Cochains)
open JointGeometry.PathSerre.ProductDiagonalSpecs (productStage endpointProductStage)
open JointGeometry.PathSerre.ExternalProductSpecs

/-- The closed rectangle in the layer of total index p + q. -/
def stageRectangle {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space)
    (p q : ℕ) : Set (X × X) :=
  stageSet f (p+1) ×ˢ stageSet f (q+1)

theorem stageSet_mono {B : BasedCW.{u}} {X : TopCat.{u}}
    (f : X ⟶ B.space) : Monotone (stageSet f) :=
  fun _ _ h => preimage_mono (skeletonBelow_mono B h)

theorem stageRectangle_subset {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space} {p q r : ℕ} (h : p+q<r) :
    stageRectangle f p q ⊆ productStage f r := fun _ hz =>
  mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨h, hz⟩⟩⟩

/-- There are finitely many rectangles at each specified total stage, even
when a given skeleton contains infinitely many cells. -/
theorem productStage_succ_eq_iUnion {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (r : ℕ) :
    productStage f (r+1) = ⋃ p : Fin (r+1), stageRectangle f p (r-p) := by
  ext z
  constructor
  · intro hz
    simp only [productStage, mem_iUnion] at hz
    obtain ⟨p,q,hpq,hz⟩ := hz
    let i : Fin (r+1) := ⟨p, by omega⟩
    refine mem_iUnion.mpr ⟨i, hz.1, stageSet_mono _ ?_ hz.2⟩
    change q + 1 ≤ r - p + 1
    omega
  · intro hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    exact stageRectangle_subset (p := p) (q := r-p) (by have := p.isLt; omega) hp

/-- Two different rectangles of a fixed total index meet inside the previous stage. -/
theorem stageRectangle_inter_subset {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space} {p q i j : ℕ}
    (hs : p+q=i+j) (hp : p ≠ i) :
    stageRectangle f p q ∩ stageRectangle f i j ⊆ productStage f (p+q) := by
  intro z hz
  rcases lt_or_gt_of_ne hp with h | h
  · exact stageRectangle_subset (p := p) (q := j) (by omega) ⟨hz.1.1, hz.2.2⟩
  · exact stageRectangle_subset (p := i) (q := q) (by omega) ⟨hz.2.1, hz.1.2⟩

theorem stageSet_zero {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) :
    stageSet f 0 = ∅ := by
  simp [stageSet, skeletonBelow, Topology.CWComplex.skeletonLT_zero_eq_empty]

/-- The smaller product stage cuts out precisely the two lower faces of a
rectangle at the next stage. -/
theorem stageRectangle_inter_previous {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p q : ℕ) :
    stageRectangle f p q ∩ productStage f (p+q) =
      (stageSet f p ×ˢ stageSet f (q+1)) ∪
      (stageSet f (p+1) ×ˢ stageSet f q) := by
  ext z
  constructor
  · rintro ⟨hz, hprev⟩
    change z ∈ productStage f (p+q) at hprev
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hprev
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    obtain ⟨hij,hijz⟩ := Set.mem_iUnion.mp hj
    by_cases h : i < p
    · exact Or.inl ⟨stageSet_mono _ (by omega) hijz.1, hz.2⟩
    · exact Or.inr ⟨hz.1, stageSet_mono _ (by omega) hijz.2⟩
  · intro hz
    rcases hz with h | h
    · refine ⟨⟨stageSet_mono _ (Nat.le_succ p) h.1, h.2⟩, ?_⟩
      cases p with
      | zero => exact False.elim (by simpa only [stageSet_zero, mem_empty_iff_false] using h.1)
      | succ p => exact stageRectangle_subset (p := p) (q := q) (by omega) h
    · refine ⟨⟨h.1, stageSet_mono _ (Nat.le_succ q) h.2⟩, ?_⟩
      cases q with
      | zero => exact False.elim (by simpa only [stageSet_zero, mem_empty_iff_false] using h.2)
      | succ q => exact stageRectangle_subset (p := p) (q := q) (by omega) h

theorem stageSet_isClosed {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ) :
    IsClosed (stageSet f p) := by
  let := B.hausdorff
  let := B.cells
  exact (Topology.RelCWComplex.skeletonLT (univ : Set B.toBasedSpace) p).closed.preimage
    f.hom.continuous

theorem productStage_isClosed {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ) :
    IsClosed (productStage f p) := by
  cases p with
  | zero =>
    have h : productStage f 0 = ∅ := by
      ext z
      simp [productStage]
    rw [h]
    exact isClosed_empty
  | succ p =>
    rw [productStage_succ_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (stageSet_isClosed f _).prod
      (stageSet_isClosed f _)

private theorem point_mem_skeleton (B : BasedCW.{u}) (x : B.toBasedSpace) :
    ∃ n, x ∈ skeletonBelow B n := by
  let := B.hausdorff
  let := B.cells
  have h := Topology.RelCWComplex.iUnion_skeletonLT_eq_complex
    (C := (univ : Set B.toBasedSpace))
  exact mem_iUnion.mp (h.symm ▸ mem_univ x)

private theorem finite_subset_skeleton (B : BasedCW.{u}) {S : Set B.toBasedSpace}
    (hS : S.Finite) : ∃ n, S ⊆ skeletonBelow B n := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x S _ _ h =>
    obtain ⟨n,hn⟩ := point_mem_skeleton B x
    obtain ⟨m,hm⟩ := h
    exact ⟨max n m, insert_subset (skeletonBelow_mono B (le_max_left _ _) hn)
      (hm.trans (skeletonBelow_mono B (le_max_right _ _)))⟩

/-- A compact subset of the base has a bound on the dimensions of the cells
it meets. The argument applies to an arbitrary CW base in its weak topology. -/
theorem compact_subset_skeleton (B : BasedCW.{u}) {S : Set B.toBasedSpace}
    (hS : IsCompact S) : ∃ n, S ⊆ skeletonBelow B n := by
  classical
  let := B.hausdorff
  let := B.cells
  by_contra! h
  have hh (n : ℕ) : ∃ x ∈ S, x ∉ skeletonBelow B n := by
    simpa [Set.not_subset] using h n
  choose x hx hn using hh
  have hclosed (A : Set B.toBasedSpace) (hA : A ⊆ range x) : IsClosed A := by
    apply Topology.CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell
      (subset_univ A)
    intro n _ c
    right
    refine Set.Finite.isClosed (((finite_lt_nat (n+1)).image x).subset ?_)
    rintro y ⟨hy, hyc⟩
    obtain ⟨j,rfl⟩ := hA hy
    exact ⟨j, lt_of_not_ge fun hj => hn j
      (skeletonBelow_mono B hj
        (Topology.RelCWComplex.closedCell_subset_skeletonLT n c hyc)), rfl⟩
  have hcompact : IsCompact (range x) := hS.of_isClosed_subset (hclosed _ Subset.rfl)
    (range_subset_iff.mpr hx)
  have hdiscrete : IsDiscrete (range x) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr fun A hA =>
      ⟨A, hclosed A hA, inter_eq_left.mpr hA⟩
  obtain ⟨n,hbound⟩ := finite_subset_skeleton B (hcompact.finite hdiscrete)
  exact hn n (hbound (mem_range_self n))

/-- In particular, each singular simplex of the ordinary product lies in a
finite stage of the sum filtration. -/
theorem compact_subset_productStage (B : BasedCW.{u}) {S : Set (total B)}
    (hS : IsCompact S) : ∃ n, S ⊆ endpointProductStage B n := by
  let f : total B → B.toBasedSpace := fun z => endpoint B z.1
  let g : total B → B.toBasedSpace := fun z => endpoint B z.2
  obtain ⟨p,hp⟩ := compact_subset_skeleton B
    (hS.image ((endpoint B).hom.continuous.comp continuous_fst : Continuous f))
  obtain ⟨q,hq⟩ := compact_subset_skeleton B
    (hS.image ((endpoint B).hom.continuous.comp continuous_snd : Continuous g))
  refine ⟨p+q+1, ?_⟩
  intro z hz
  exact stageRectangle_subset (f := endpoint B) (p := p) (q := q) (Nat.lt_succ_self _) ⟨
    skeletonBelow_mono B (Nat.le_succ p) (hp (mem_image_of_mem f hz)),
    skeletonBelow_mono B (Nat.le_succ q) (hq (mem_image_of_mem g hz))⟩

section RectangularChains

open P202Specs.SingularChains (Simplex simplexEquiv face faceInclusion boundary)
open scoped Simplicial

/-- A simplex in the rectangular subcomplex factors through one rectangle of
the specified sum stage. -/
def IsRectangularSimplex (B : BasedCW.{u}) (p n : ℕ) (s : Simplex (total B) n) : Prop :=
  ∃ i j : ℕ, i+j < p ∧ range (simplexEquiv (total B) n s) ⊆ stageRectangle (endpoint B) i j

theorem isRectangularSimplex_face {B : BasedCW.{u}} {p n : ℕ} {s : Simplex (total B) (n+1)}
    (hs : IsRectangularSimplex B p (n+1) s) (k : Fin (n+2)) :
    IsRectangularSimplex B p n (face k s) := by
  obtain ⟨i,j,hij,hs⟩ := hs
  refine ⟨i,j,hij,?_⟩
  rw [P202.SingularChains.simplexEquiv_face]
  rintro x ⟨z,rfl⟩
  exact hs ⟨faceInclusion k z,rfl⟩

theorem simplex_eventually_rectangular (B : BasedCW.{u}) (n : ℕ) (s : Simplex (total B) n) :
    ∃ p, IsRectangularSimplex B p n s := by
  let f := simplexEquiv (total B) n s
  have hS : IsCompact (range f) := isCompact_range f.continuous
  let f₁ : total B → B.toBasedSpace := fun z => endpoint B z.1
  let f₂ : total B → B.toBasedSpace := fun z => endpoint B z.2
  obtain ⟨i,hi⟩ := compact_subset_skeleton B
    (hS.image ((endpoint B).hom.continuous.comp continuous_fst : Continuous f₁))
  obtain ⟨j,hj⟩ := compact_subset_skeleton B
    (hS.image ((endpoint B).hom.continuous.comp continuous_snd : Continuous f₂))
  exact ⟨i+j+1,i,j,Nat.lt_succ_self _,fun _ hz =>
    ⟨skeletonBelow_mono B (Nat.le_succ i) (hi (mem_image_of_mem f₁ hz)),
     skeletonBelow_mono B (Nat.le_succ j) (hj (mem_image_of_mem f₂ hz))⟩⟩

/-- The actual submodule of singular chains generated by the rectangular simplices. -/
def rectangularChains (B : BasedCW.{u}) (p n : ℕ) :
    Submodule F₂ (P202Specs.SingularChains.Chains F₂ (total B) n) :=
  Finsupp.supported F₂ F₂ {s | IsRectangularSimplex B p n s}

theorem boundary_mem_rectangularChains (B : BasedCW.{u}) (p n : ℕ)
    {x : P202Specs.SingularChains.Chains F₂ (total B) (n+1)}
    (hx : x ∈ rectangularChains B p (n+1)) :
    boundary F₂ F₂ (total B) n x ∈ rectangularChains B p n := by
  classical
  change x ∈ Finsupp.supported F₂ F₂ _ at hx
  rw [Finsupp.supported_eq_span_single] at hx
  apply (Submodule.image_span_subset (boundary F₂ F₂ (total B) n) _
    (rectangularChains B p n)).mpr _ (mem_image_of_mem _ hx)
  rintro y ⟨s,hs,rfl⟩
  rw [P202.SingularChains.boundary_single]
  change (∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • Finsupp.single (face k s) (1 : F₂)) ∈
    rectangularChains B p n
  refine Submodule.sum_mem (rectangularChains B p n) (fun k _ =>
    (rectangularChains B p n).toAddSubgroup.zsmul_mem ?_ _)
  change Finsupp.single (face k s) 1 ∈ Finsupp.supported F₂ F₂ _
  rw [Finsupp.supported_eq_span_single]
  exact Submodule.subset_span ⟨face k s, isRectangularSimplex_face hs k, rfl⟩

/-- The rectangle-supported chains, with the ordinary singular differential. -/
def rectangularComplex (B : BasedCW.{u}) (p : ℕ) : ChainComplex (ModuleCat.{u} F₂) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of F₂ (rectangularChains B p n))
    (fun n => ModuleCat.ofHom (((boundary F₂ F₂ (total B) n).comp
      (rectangularChains B p (n+1)).subtype).codRestrict (rectangularChains B p n)
        (fun c => boundary_mem_rectangularChains B p n c.property)))
    (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact congrArg (fun f => f c.val)
        ((P202Specs.SingularChains.complex F₂ F₂ (total B)).d_comp_d (n+2) (n+1) n))

def rectangularInclusion (B : BasedCW.{u}) (p : ℕ) :
    rectangularComplex B p ⟶ P202Specs.SingularChains.complex F₂ F₂ (total B) :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (rectangularChains B p n).subtype)
    (by intro n; simp only [rectangularComplex, ChainComplex.of_d]; rfl)


/-- A simplex supported in one top rectangle already lies in the rectangular
chains one stage lower exactly when its entire image lies in a single lower
face of that rectangle. -/
theorem isRectangularSimplex_previous_iff {B : BasedCW.{u}} {i j n : ℕ}
    {s : Simplex (total B) n}
    (hs : range (simplexEquiv (total B) n s) ⊆ stageRectangle (endpoint B) i j) :
    IsRectangularSimplex B (i+j) n s ↔
      range (simplexEquiv (total B) n s) ⊆
          stageSet (endpoint B) i ×ˢ stageSet (endpoint B) (j+1) ∨
      range (simplexEquiv (total B) n s) ⊆
          stageSet (endpoint B) (i+1) ×ˢ stageSet (endpoint B) j := by
  constructor
  · rintro ⟨a,b,hab,hr⟩
    by_cases ha : a < i
    · exact Or.inl (fun x hx =>
        ⟨stageSet_mono (endpoint B) (Nat.succ_le_of_lt ha) (hr hx).1,(hs hx).2⟩)
    · have hb : b < j := by omega
      exact Or.inr (fun x hx =>
        ⟨(hs hx).1,stageSet_mono (endpoint B) (Nat.succ_le_of_lt hb) (hr hx).2⟩)
  · rintro (hl | hr)
    · cases i with
      | zero =>
        have he := (hl (mem_range_self (Convexity.StdSimplex.single (0 : Fin (n+1))))).1
        rw [stageSet_zero] at he
        exact he.elim
      | succ i =>
        exact ⟨i,j,by omega,hl⟩
    · cases j with
      | zero =>
        have he := (hr (mem_range_self (Convexity.StdSimplex.single (0 : Fin (n+1))))).2
        rw [stageSet_zero] at he
        exact he.elim
      | succ j =>
        exact ⟨i,j,by omega,hr⟩

/-- A simplex supported in two distinct top rectangles belongs to a rectangle
of strictly smaller sum index. -/
theorem isRectangularSimplex_of_two_rectangles {B : BasedCW.{u}} {i j a b n : ℕ}
    {s : Simplex (total B) n} (hij : i+j = a+b) (hne : i ≠ a)
    (hs : range (simplexEquiv (total B) n s) ⊆ stageRectangle (endpoint B) i j)
    (ht : range (simplexEquiv (total B) n s) ⊆ stageRectangle (endpoint B) a b) :
    IsRectangularSimplex B (i+j) n s := by
  rcases lt_or_gt_of_ne hne with h | h
  · have : b < j := by omega
    exact ⟨i,b,by omega, fun _ hx => ⟨(hs hx).1,(ht hx).2⟩⟩
  · have : j < b := by omega
    exact ⟨a,j,by omega,fun _ hx => ⟨(ht hx).1,(hs hx).2⟩⟩

/-- Any rectangular simplex at a successor stage lies in a rectangle of the
top sum index. -/
theorem isRectangularSimplex_succ_iff {B : BasedCW.{u}} {p n : ℕ}
    {s : Simplex (total B) n} :
    IsRectangularSimplex B (p+1) n s ↔
      ∃ i : Fin (p+1), range (simplexEquiv (total B) n s) ⊆
        stageRectangle (endpoint B) i (p-i) := by
  constructor
  · rintro ⟨a,b,hab,hs⟩
    refine ⟨⟨a,by omega⟩,fun _ hz => ⟨(hs hz).1,?_⟩⟩
    exact stageSet_mono (endpoint B) (show b+1 ≤ p-a+1 by omega) (hs hz).2
  · rintro ⟨i,hi⟩
    exact ⟨i,p-i,by have := i.isLt; omega,hi⟩


/-- Singular chains of an actual stage, viewed by their support in the
ambient simplex basis. -/
def fullStageChains (B : BasedCW.{u}) (p n : ℕ) :
    Submodule F₂ (P202Specs.SingularChains.Chains F₂ (total B) n) :=
  Finsupp.supported F₂ F₂
    {s | range (simplexEquiv (total B) n s) ⊆ endpointProductStage B p}

theorem rectangularChains_le_fullStageChains (B : BasedCW.{u}) (p n : ℕ) :
    rectangularChains B p n ≤ fullStageChains B p n := by
  intro c hc t ht
  obtain ⟨i,j,hij,hr⟩ := hc ht
  exact hr.trans (stageRectangle_subset hij)

open P202Specs.SingularChains (chainMap complex)

theorem productStageInclusion_range (B : BasedCW.{u}) (p n : ℕ) :
    ((chainMap F₂ F₂ (productStageInclusion B p)).f n).hom.range =
      fullStageChains B p n := by
  let Q : Pair := ⟨total B,endpointProductStage B p⟩
  let f : Simplex Q.sub n → Simplex (total B) n :=
    (TopCat.toSSet.map Q.inclusion).app (op ⦋n⦌)
  change (Finsupp.lmapDomain F₂ F₂ f).range = fullStageChains B p n
  rw [Finsupp.range_lmapDomain, fullStageChains, Finsupp.supported_eq_span_single]
  congr 1
  have hf : range f =
      {s | range (simplexEquiv (total B) n s) ⊆ (endpointProductStage B p : Set (total B))} := by
    ext t
    exact (P202.RelativeSingularChains.simplex_image Q n t).trans (by
      constructor
      · intro ht
        rintro _ ⟨x,rfl⟩
        exact ht x
      · intro ht x
        exact ht (mem_range_self x))
  have him : range (fun x => Finsupp.single (f x) (1 : F₂)) =
      (fun t => Finsupp.single t (1 : F₂)) '' range f := by
    ext c
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨f t,mem_range_self t,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact mem_range_self t
  exact him.trans (congrArg (Set.image (fun t => Finsupp.single t (1 : F₂))) hf)

/-- Chain inclusion into the full stage, obtained by factoring through the
injective simplex-basis map of the full stage into ambient chains. -/
def rectangularToFullStage (B : BasedCW.{u}) (p : ℕ) :
    rectangularComplex B p ⟶ complex F₂ F₂ (productStageSpace B p) := by
  let f := chainMap F₂ F₂ (productStageInclusion B p)
  have hf (n : ℕ) : Function.Injective (f.f n) :=
    P202.RelativeSingularChains.inclusion_injective F₂ F₂
      (⟨total B,endpointProductStage B p⟩ : Pair) n
  let r (n : ℕ) := LinearEquiv.ofInjective (f.f n).hom (hf n)
  let g (n : ℕ) : (rectangularComplex B p).X n ⟶ (complex F₂ F₂ (productStageSpace B p)).X n :=
    ModuleCat.ofHom ((r n).symm.toLinearMap.comp
      ((rectangularChains B p n).subtype.codRestrict _ (fun c => by
        rw [show (f.f n).hom.range = fullStageChains B p n from productStageInclusion_range B p n]
        exact rectangularChains_le_fullStageChains B p n c.property)))
  have hg (n : ℕ) (x : (rectangularComplex B p).X n) :
      f.f n (g n x) = x.val := by
    exact congrArg Subtype.val ((r n).apply_symm_apply
      ⟨x.val, by
        rw [show (f.f n).hom.range = fullStageChains B p n from productStageInclusion_range B p n]
        exact rectangularChains_le_fullStageChains B p n x.property⟩)
  refine ChainComplex.ofHom g ?_
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply hf n
  change f.f n (((complex F₂ F₂ (productStageSpace B p)).d (n+1) n) (g (n+1) x)) =
    f.f n (g n ((rectangularComplex B p).d (n+1) n x))
  have hcomm := congrArg (fun t => t (g (n+1) x)) (f.comm (n+1) n)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hg] at hcomm
  rw [hg, ← hcomm]
  simp only [rectangularComplex, P202Specs.SingularChains.complex,
    P202Specs.SingularChains.chainFunctor, ChainComplex.of_d]
  rfl

theorem rectangularToFullStage_comp (B : BasedCW.{u}) (p : ℕ) :
    rectangularToFullStage B p ≫ chainMap F₂ F₂ (productStageInclusion B p) =
      rectangularInclusion B p := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f := (chainMap F₂ F₂ (productStageInclusion B p)).f n
  let r := LinearEquiv.ofInjective f.hom (P202.RelativeSingularChains.inclusion_injective F₂ F₂
    (⟨total B,endpointProductStage B p⟩ : Pair) n)
  have hx : x.val ∈ f.hom.range := by
    rw [show f.hom.range = fullStageChains B p n from productStageInclusion_range B p n]
    exact rectangularChains_le_fullStageChains B p n x.property
  change f (r.symm ⟨x.val,hx⟩) = x.val
  exact congrArg Subtype.val (r.apply_symm_apply ⟨x.val,hx⟩)

end RectangularChains


namespace Expected

def stageRectangle_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.stageRectangle.{u}
def IsRectangularSimplex_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.IsRectangularSimplex.{u}
def rectangularChains_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularChains.{u}
def fullStageChains_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.fullStageChains.{u}
def rectangularComplex_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularComplex.{u}
def rectangularInclusion_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularInclusion.{u}
def rectangularToFullStage_type := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularToFullStage.{u}
def rectangularToFullStage_comp : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularToFullStage_comp.{u}
def rectangularToFullStage_quasiIso : Prop := ∀ (B : BasedCW.{u}) (p : ℕ), QuasiIso (rectangularToFullStage B p)
def isRectangularSimplex_face : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_face.{u}
def simplex_eventually_rectangular : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.simplex_eventually_rectangular.{u}
def rectangularChains_le_fullStageChains : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularChains_le_fullStageChains.{u}
def productStageInclusion_range : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.productStageInclusion_range.{u}
def isRectangularSimplex_previous_iff : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_previous_iff.{u}
def isRectangularSimplex_of_two_rectangles : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_of_two_rectangles.{u}
def isRectangularSimplex_succ_iff : Prop := type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_succ_iff.{u}

end Expected
end JointGeometry.PathSerre.RectangularStageSpecs
